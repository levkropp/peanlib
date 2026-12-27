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
s 359
* 360 4
s 361
= 24 362
imp 363 8
all 364
imp 365 8
* 2 362
+ 367 22
= 12 368
imp 369 8
all 370
imp 371 8
imp 372 8
imp 366 373
imp 374 8
= 43 359
imp 376 8
all 377
imp 378 8
v n14
* 66 380
s 381
= 50 382
imp 383 8
all 384
imp 385 8
v n15
* 2 382
+ 388 12
= 387 389
imp 390 8
all 391
imp 392 8
imp 393 8
imp 386 394
imp 395 8
+ 360 2
= 397 44
imp 398 8
all 399
imp 400 8
imp 401 91
= 93 359
imp 403 8
all 404
imp 405 8
= 99 359
= 50 359
imp 408 8
all 409
imp 410 8
imp 411 155
all 412
all 413
= 159 362
imp 415 8
all 416
imp 417 8
+ 367 44
= 12 419
imp 420 8
all 421
imp 422 8
imp 423 8
imp 418 424
imp 425 8
imp 426 8
imp 414 427
imp 428 8
imp 429 8
imp 115 430
imp 431 8
imp 432 8
all 433
imp 434 8
imp 435 8
all 436
imp 437 8
imp 438 270
imp 439 8
imp 440 8
imp 407 441
imp 442 8
imp 443 8
all 444
imp 445 8
imp 446 8
all 447
imp 448 8
imp 449 8
all 450
imp 451 8
imp 452 8
all 453
imp 454 8
imp 406 455
imp 456 8
imp 402 457
imp 458 8
imp 459 293
imp 460 8
imp 461 8
imp 396 462
imp 463 8
imp 464 8
all 465
imp 466 8
imp 467 8
all 468
imp 469 8
imp 470 324
imp 471 8
imp 472 8
imp 65 473
imp 474 8
imp 475 8
all 476
imp 477 8
imp 478 8
all 479
imp 480 8
imp 379 481
all 482
imp 483 8
imp 375 484
imp 485 8
imp 486 8
imp 21 487
imp 488 8
imp 489 8
all 490
imp 491 8
imp 492 8
all 493
imp 494 8
+ 233 2
v n7
* 1 497
s 498
= 496 499
imp 500 8
all 501
imp 502 8
* 2 499
+ 504 232
= 98 505
imp 506 8
all 507
imp 508 8
imp 509 8
imp 503 510
imp 511 8
* 102 497
s 513
= 159 514
imp 515 8
all 516
imp 517 8
* 2 514
+ 519 44
= 98 520
imp 521 8
all 522
imp 523 8
imp 524 8
imp 518 525
imp 526 8
* 357 497
s 528
= 196 529
imp 530 8
all 531
imp 532 8
* 2 529
+ 534 25
= 98 535
imp 536 8
all 537
imp 538 8
imp 539 8
imp 533 540
imp 541 8
* 358 497
s 543
= 24 544
imp 545 8
all 546
imp 547 8
* 2 544
+ 549 22
= 98 550
imp 551 8
all 552
imp 553 8
imp 554 8
imp 548 555
imp 556 8
* 359 497
s 558
= 50 559
imp 560 8
all 561
imp 562 8
* 2 559
+ 564 12
= 98 565
imp 566 8
all 567
imp 568 8
imp 569 8
imp 563 570
imp 571 8
* 1 44
+ 0 573
* 359 25
+ 574 575
s 360
s 577
s 578
s 579
* 580 22
+ 576 581
* 580 12
+ 582 583
* 359 4
+ 584 585
= 2 586
imp 572 587
imp 557 588
imp 542 589
imp 527 590
imp 512 591
imp 495 592
all 593
all 594
all 595
all 596
all 597
all 598
all 599
all 600
+ 22 2
= 602 359
imp 603 8
all 604
imp 605 8
* 66 4
s 607
= 196 608
imp 609 8
all 610
imp 611 8
* 2 608
+ 613 25
= 12 614
imp 615 8
all 616
imp 617 8
imp 618 8
imp 612 619
imp 620 8
= 43 232
imp 622 8
all 623
imp 624 8
v n24
* 66 626
s 627
= 50 628
imp 629 8
all 630
imp 631 8
v n25
* 2 628
+ 634 12
= 633 635
imp 636 8
all 637
imp 638 8
imp 639 8
imp 632 640
imp 641 8
imp 642 296
imp 643 8
imp 644 8
all 645
imp 646 8
imp 647 8
all 648
imp 649 8
imp 650 324
imp 651 8
imp 652 8
imp 65 653
imp 654 8
imp 655 8
all 656
imp 657 8
imp 658 8
all 659
imp 660 8
imp 625 661
all 662
imp 663 8
imp 621 664
imp 665 8
imp 666 8
imp 21 667
imp 668 8
imp 669 8
all 670
imp 671 8
imp 672 8
all 673
imp 674 8
= 24 608
imp 676 8
all 677
imp 678 8
+ 613 22
= 12 680
imp 681 8
all 682
imp 683 8
imp 684 8
imp 679 685
imp 686 8
v n22
* 66 688
s 689
= 50 690
imp 691 8
all 692
imp 693 8
v n23
* 2 690
+ 696 12
= 695 697
imp 698 8
all 699
imp 700 8
imp 701 8
imp 694 702
imp 703 8
imp 704 296
imp 705 8
imp 706 8
all 707
imp 708 8
imp 709 8
all 710
imp 711 8
imp 712 324
imp 713 8
imp 714 8
imp 65 715
imp 716 8
imp 717 8
all 718
imp 719 8
imp 720 8
all 721
imp 722 8
imp 625 723
all 724
imp 725 8
imp 687 726
imp 727 8
imp 728 8
imp 21 729
imp 730 8
imp 731 8
all 732
imp 733 8
imp 734 8
all 735
imp 736 8
* 12 100
+ 2 738
= 4 739
imp 737 740
imp 675 741
imp 606 742
all 743
all 744
all 745
* 1 380
s 747
= 86 748
imp 749 8
all 750
imp 751 8
* 2 748
+ 753 84
= 387 754
imp 755 8
all 756
imp 757 8
imp 758 8
imp 752 759
imp 760 8
v n9
s 762
+ 763 2
* 102 380
s 765
= 764 766
imp 767 8
all 768
imp 769 8
* 2 766
+ 771 762
= 387 772
imp 773 8
all 774
imp 775 8
imp 776 8
imp 770 777
imp 778 8
s 98
+ 780 2
* 357 380
s 782
= 781 783
imp 784 8
all 785
imp 786 8
* 2 783
+ 788 98
= 387 789
imp 790 8
all 791
imp 792 8
imp 793 8
imp 787 794
imp 795 8
s 497
+ 797 2
* 358 380
s 799
= 798 800
imp 801 8
all 802
imp 803 8
* 2 800
+ 805 497
= 387 806
imp 807 8
all 808
imp 809 8
imp 810 8
imp 804 811
imp 812 8
* 359 380
s 814
= 496 815
imp 816 8
all 817
imp 818 8
* 2 815
+ 820 232
= 387 821
imp 822 8
all 823
imp 824 8
imp 825 8
imp 819 826
imp 827 8
* 1 74
s 829
= 159 830
imp 831 8
all 832
imp 833 8
* 2 830
+ 835 44
= 100 836
imp 837 8
all 838
imp 839 8
imp 840 8
imp 834 841
imp 842 8
* 102 74
s 844
= 196 845
imp 846 8
all 847
imp 848 8
* 2 845
+ 850 25
= 100 851
imp 852 8
all 853
imp 854 8
imp 855 8
imp 849 856
imp 857 8
* 357 74
s 859
= 24 860
imp 861 8
all 862
imp 863 8
* 2 860
+ 865 22
= 100 866
imp 867 8
all 868
imp 869 8
imp 870 8
imp 864 871
imp 872 8
* 358 74
s 874
= 50 875
imp 876 8
all 877
imp 878 8
* 2 875
+ 880 12
= 100 881
imp 882 8
all 883
imp 884 8
imp 885 8
imp 879 886
imp 887 8
* 359 74
s 889
= 43 890
imp 891 8
all 892
imp 893 8
* 2 890
+ 895 4
= 100 896
imp 897 8
all 898
imp 899 8
imp 900 8
imp 894 901
imp 902 8
* 1 762
+ 0 904
* 359 98
+ 905 906
* 580 497
+ 907 908
* 580 232
+ 909 910
* 359 44
+ 911 912
* 1 25
+ 0 914
* 359 22
+ 915 916
+ 917 583
* 580 4
+ 918 919
* 359 2
+ 920 921
* 359 84
+ 922 923
= 913 924
imp 903 925
imp 888 926
imp 873 927
imp 858 928
imp 843 929
imp 828 930
imp 813 931
imp 796 932
imp 779 933
imp 761 934
imp 746 935
all 936
all 937
all 938
all 939
all 940
all 941
all 942
all 943
all 944
all 945
all 946
all 947
all 948
all 949
all 950
imp 601 951
imp 356 952"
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
s 367
* 368 1
s 369
= 32 370
imp 371 17
all 372
imp 373 17
* 3 370
+ 375 30
= 0 376
imp 377 17
all 378
imp 379 17
imp 380 17
imp 374 381
imp 382 17
= 51 367
imp 384 17
all 385
imp 386 17
v n14
* 74 388
s 389
= 58 390
imp 391 17
all 392
imp 393 17
v n15
* 3 390
+ 396 0
= 395 397
imp 398 17
all 399
imp 400 17
imp 401 17
imp 394 402
imp 403 17
+ 368 3
= 405 52
imp 406 17
all 407
imp 408 17
imp 409 99
= 101 367
imp 411 17
all 412
imp 413 17
= 107 367
= 58 367
imp 416 17
all 417
imp 418 17
imp 419 163
all 420
all 421
= 167 370
imp 423 17
all 424
imp 425 17
+ 375 52
= 0 427
imp 428 17
all 429
imp 430 17
imp 431 17
imp 426 432
imp 433 17
imp 434 17
imp 422 435
imp 436 17
imp 437 17
imp 123 438
imp 439 17
imp 440 17
all 441
imp 442 17
imp 443 17
all 444
imp 445 17
imp 446 278
imp 447 17
imp 448 17
imp 415 449
imp 450 17
imp 451 17
all 452
imp 453 17
imp 454 17
all 455
imp 456 17
imp 457 17
all 458
imp 459 17
imp 460 17
all 461
imp 462 17
imp 414 463
imp 464 17
imp 410 465
imp 466 17
imp 467 301
imp 468 17
imp 469 17
imp 404 470
imp 471 17
imp 472 17
all 473
imp 474 17
imp 475 17
all 476
imp 477 17
imp 478 331
imp 479 17
imp 480 17
imp 73 481
imp 482 17
imp 483 17
all 484
imp 485 17
imp 486 17
all 487
imp 488 17
imp 387 489
all 490
imp 491 17
imp 383 492
imp 493 17
imp 494 17
imp 29 495
imp 496 17
imp 497 17
all 498
imp 499 17
imp 500 17
all 501
imp 502 17
+ 241 3
v n7
* 12 505
s 506
= 504 507
imp 508 17
all 509
imp 510 17
* 3 507
+ 512 240
= 106 513
imp 514 17
all 515
imp 516 17
imp 517 17
imp 511 518
imp 519 17
* 110 505
s 521
= 167 522
imp 523 17
all 524
imp 525 17
* 3 522
+ 527 52
= 106 528
imp 529 17
all 530
imp 531 17
imp 532 17
imp 526 533
imp 534 17
* 365 505
s 536
= 204 537
imp 538 17
all 539
imp 540 17
* 3 537
+ 542 33
= 106 543
imp 544 17
all 545
imp 546 17
imp 547 17
imp 541 548
imp 549 17
* 366 505
s 551
= 32 552
imp 553 17
all 554
imp 555 17
* 3 552
+ 557 30
= 106 558
imp 559 17
all 560
imp 561 17
imp 562 17
imp 556 563
imp 564 17
* 367 505
s 566
= 58 567
imp 568 17
all 569
imp 570 17
* 3 567
+ 572 0
= 106 573
imp 574 17
all 575
imp 576 17
imp 577 17
imp 571 578
imp 579 17
* 12 52
+ 11 581
* 367 33
+ 582 583
s 368
s 585
s 586
s 587
* 588 30
+ 584 589
* 588 0
+ 590 591
* 367 1
+ 592 593
= 3 594
imp 580 595
imp 565 596
imp 550 597
imp 535 598
imp 520 599
imp 503 600
all 601
all 602
all 603
all 604
all 605
all 606
all 607
all 608
imp 609 609
v n22
* 74 611
s 612
= 58 613
imp 614 17
all 615
imp 616 17
v n23
* 3 613
+ 619 0
= 618 620
imp 621 17
all 622
imp 623 17
imp 624 17
imp 617 625
imp 626 17
imp 627 470
imp 628 17
imp 629 17
all 630
imp 631 17
imp 632 17
all 633
imp 634 17
imp 635 331
imp 636 17
imp 637 17
imp 73 638
imp 639 17
imp 640 17
all 641
imp 642 17
imp 643 17
all 644
imp 645 17
imp 387 646
all 647
imp 648 17
imp 383 649
imp 650 17
imp 651 17
imp 29 652
imp 653 17
imp 654 17
all 655
imp 656 17
imp 657 17
all 658
imp 659 17
imp 660 17
all 661
* 74 618
s 663
= 58 664
imp 665 17
all 666
imp 667 17
v n24
* 3 664
+ 670 0
= 669 671
imp 672 17
all 673
imp 674 17
imp 675 17
imp 668 676
imp 677 17
imp 678 470
imp 679 17
imp 680 17
all 681
imp 682 17
imp 683 17
all 684
imp 685 17
imp 686 331
imp 687 17
imp 688 17
imp 73 689
imp 690 17
imp 691 17
all 692
imp 693 17
imp 694 17
all 695
imp 696 17
imp 56 697
all 698
imp 699 17
imp 49 700
imp 701 17
imp 702 17
imp 29 703
imp 704 17
imp 705 17
all 706
imp 707 17
imp 708 17
all 709
imp 710 17
imp 711 17
all 712
imp 713 17
* 74 669
s 715
= 58 716
imp 717 17
all 718
imp 719 17
v n25
* 3 716
+ 722 0
= 721 723
imp 724 17
all 725
imp 726 17
imp 727 17
imp 720 728
imp 729 17
imp 730 304
imp 731 17
imp 732 17
all 733
imp 734 17
imp 735 17
all 736
imp 737 17
imp 738 331
imp 739 17
imp 740 17
imp 73 741
imp 742 17
imp 743 17
all 744
imp 745 17
imp 746 17
all 747
imp 748 17
imp 56 749
all 750
imp 751 17
imp 49 752
imp 753 17
imp 754 17
imp 29 755
imp 756 17
imp 757 17
all 758
imp 759 17
imp 760 17
all 761
imp 762 17
imp 763 17
all 764
imp 765 17
all 766
v n26
= 768 84
imp 769 17
all 770
imp 771 17
imp 772 17
imp 81 773
imp 774 17
imp 775 304
imp 776 17
imp 777 17
all 778
imp 779 17
imp 780 17
all 781
imp 782 17
imp 783 331
imp 784 17
imp 785 17
imp 73 786
imp 787 17
imp 788 17
all 789
imp 790 17
imp 791 17
all 792
imp 793 17
imp 56 794
all 795
imp 796 17
imp 49 797
imp 798 17
imp 799 17
imp 29 800
imp 801 17
imp 802 17
all 803
imp 804 17
imp 805 17
all 806
imp 807 17
imp 808 17
all 809
imp 810 17
all 811
all 812
hyp
mp 363 814 814
spec 362 388 815
spec 813 108 816
spec 767 367 817
spec 714 367 818
* 12 92
+ 11 820
v n9
* 367 822
+ 821 823
* 588 106
+ 824 825
* 588 505
+ 826 827
* 367 240
+ 828 829
* 367 75
+ 594 831
= 830 832
v n21
* 74 834
s 835
= 58 836
imp 837 17
all 838
imp 839 17
* 3 836
+ 841 0
= 611 842
imp 843 17
all 844
imp 845 17
imp 846 17
imp 840 847
imp 848 17
imp 849 470
imp 850 17
imp 851 17
all 852
imp 853 17
imp 854 17
all 855
imp 856 17
imp 857 331
imp 858 17
imp 859 17
imp 73 860
imp 861 17
imp 862 17
all 863
imp 864 17
imp 865 17
all 866
imp 867 17
imp 387 868
all 869
imp 870 17
imp 383 871
imp 872 17
imp 873 17
imp 29 874
imp 875 17
imp 876 17
all 877
imp 878 17
imp 879 17
all 880
imp 881 17
imp 882 17
all 883
imp 56 646
all 885
imp 886 17
imp 49 887
imp 888 17
imp 889 17
imp 29 890
imp 891 17
imp 892 17
all 893
imp 894 17
imp 895 17
all 896
imp 897 17
imp 898 17
all 899
imp 900 17
imp 678 304
imp 902 17
imp 903 17
all 904
imp 905 17
imp 906 17
all 907
imp 908 17
imp 909 331
imp 910 17
imp 911 17
imp 73 912
imp 913 17
imp 914 17
all 915
imp 916 17
imp 917 17
all 918
imp 919 17
imp 56 920
all 921
imp 922 17
imp 49 923
imp 924 17
imp 925 17
imp 29 926
imp 927 17
imp 928 17
all 929
imp 930 17
imp 931 17
all 932
imp 933 17
imp 934 17
all 935
imp 936 17
all 937
= 721 84
imp 939 17
all 940
imp 941 17
imp 942 17
imp 81 943
imp 944 17
imp 945 304
imp 946 17
imp 947 17
all 948
imp 949 17
imp 950 17
all 951
imp 952 17
imp 953 331
imp 954 17
imp 955 17
imp 73 956
imp 957 17
imp 958 17
all 959
imp 960 17
imp 961 17
all 962
imp 963 17
imp 56 964
all 965
imp 966 17
imp 49 967
imp 968 17
imp 969 17
imp 29 970
imp 971 17
imp 972 17
all 973
imp 974 17
imp 975 17
all 976
imp 977 17
imp 978 17
all 979
imp 980 17
all 981
all 982
spec 362 108 815
spec 983 82 984
spec 938 367 985
spec 901 367 986
* 12 75
+ 11 988
* 367 92
+ 989 990
* 588 822
+ 991 992
+ 993 825
+ 994 566
* 12 240
+ 11 996
* 367 52
+ 997 998
* 588 33
+ 999 1000
+ 1001 589
* 367 0
+ 1002 1003
* 367 82
+ 1004 1005
= 995 1006
* 12 82
+ 11 1008
+ 1009 831
* 588 92
+ 1010 1011
+ 1012 992
* 367 106
+ 1013 1014
= 1015 3
= 0 3
+ 3 1005
* 367 108
+ 3 1019
+ 11 506
+ 1021 829
* 588 52
+ 1022 1023
+ 1024 1000
* 367 30
+ 1025 1026
+ 1027 1019
= 1020 1028
= 3 1
* 367 388
s 1031
= 32 1032
imp 1033 17
all 1034
imp 1035 17
* 3 1032
+ 1037 30
= 395 1038
imp 1039 17
all 1040
imp 1041 17
imp 1042 17
imp 1036 1043
imp 1044 17
* 366 388
s 1046
= 204 1047
imp 1048 17
all 1049
imp 1050 17
* 3 1047
+ 1052 33
= 395 1053
imp 1054 17
all 1055
imp 1056 17
imp 1057 17
imp 1051 1058
imp 1059 17
* 365 388
s 1061
= 167 1062
imp 1063 17
all 1064
imp 1065 17
* 3 1062
+ 1067 52
= 395 1068
imp 1069 17
all 1070
imp 1071 17
imp 1072 17
imp 1066 1073
imp 1074 17
* 110 388
s 1076
= 504 1077
imp 1078 17
all 1079
imp 1080 17
* 3 1077
+ 1082 240
= 395 1083
imp 1084 17
all 1085
imp 1086 17
imp 1087 17
imp 1081 1088
imp 1089 17
s 505
+ 1091 3
* 12 388
s 1093
= 1092 1094
imp 1095 17
all 1096
imp 1097 17
* 3 1094
+ 1099 505
= 395 1100
imp 1101 17
all 1102
imp 1103 17
imp 1104 17
imp 1098 1105
imp 1106 17
s 106
+ 1108 3
* 12 395
s 1110
= 1109 1111
imp 1112 17
all 1113
imp 1114 17
* 3 1111
+ 1116 106
= 168 1117
imp 1118 17
all 1119
imp 1120 17
imp 1121 17
imp 1115 1122
imp 1123 17
* 110 395
s 1125
= 1092 1126
imp 1127 17
all 1128
imp 1129 17
* 3 1126
+ 1131 505
= 168 1132
imp 1133 17
all 1134
imp 1135 17
imp 1136 17
imp 1130 1137
imp 1138 17
* 365 395
s 1140
= 504 1141
imp 1142 17
all 1143
imp 1144 17
* 3 1141
+ 1146 240
= 168 1147
imp 1148 17
all 1149
imp 1150 17
imp 1151 17
imp 1145 1152
imp 1153 17
* 366 395
s 1155
= 167 1156
imp 1157 17
all 1158
imp 1159 17
* 3 1156
+ 1161 52
= 168 1162
imp 1163 17
all 1164
imp 1165 17
imp 1166 17
imp 1160 1167
imp 1168 17
* 367 395
s 1170
= 204 1171
imp 1172 17
all 1173
imp 1174 17
* 3 1171
+ 1176 33
= 168 1177
imp 1178 17
all 1179
imp 1180 17
imp 1181 17
imp 1175 1182
imp 1183 17
= 3 1027
imp 1184 1185
imp 1169 1186
imp 1154 1187
imp 1139 1188
imp 1124 1189
imp 660 1190
imp 387 697
all 1192
imp 1193 17
imp 383 1194
imp 1195 17
imp 1196 17
imp 29 1197
imp 1198 17
imp 1199 17
all 1200
imp 1201 17
imp 1202 17
all 1203
imp 1204 17
s 822
+ 1206 3
* 12 168
s 1208
= 1207 1209
imp 1210 17
all 1211
imp 1212 17
v n17
* 3 1209
+ 1215 822
= 1214 1216
imp 1217 17
all 1218
imp 1219 17
imp 1220 17
imp 1213 1221
imp 1222 17
* 110 168
s 1224
= 1109 1225
imp 1226 17
all 1227
imp 1228 17
* 3 1225
+ 1230 106
= 1214 1231
imp 1232 17
all 1233
imp 1234 17
imp 1235 17
imp 1229 1236
imp 1237 17
* 365 168
s 1239
= 1092 1240
imp 1241 17
all 1242
imp 1243 17
* 3 1240
+ 1245 505
= 1214 1246
imp 1247 17
all 1248
imp 1249 17
imp 1250 17
imp 1244 1251
imp 1252 17
* 366 168
s 1254
= 504 1255
imp 1256 17
all 1257
imp 1258 17
* 3 1255
+ 1260 240
= 1214 1261
imp 1262 17
all 1263
imp 1264 17
imp 1265 17
imp 1259 1266
imp 1267 17
* 367 168
s 1269
= 58 1270
imp 1271 17
all 1272
imp 1273 17
* 3 1270
+ 1275 0
= 1214 1276
imp 1277 17
all 1278
imp 1279 17
imp 1280 17
imp 1274 1281
imp 1282 17
* 12 106
+ 11 1284
+ 1285 566
* 588 240
+ 1286 1287
+ 1288 1023
+ 1289 593
= 3 1290
imp 1283 1291
imp 1268 1292
imp 1253 1293
imp 1238 1294
imp 1223 1295
imp 1205 1296
all 1297
imp 730 470
imp 1299 17
imp 1300 17
all 1301
imp 1302 17
imp 1303 17
all 1304
imp 1305 17
imp 1306 331
imp 1307 17
imp 1308 17
imp 73 1309
imp 1310 17
imp 1311 17
all 1312
imp 1313 17
imp 1314 17
all 1315
imp 1316 17
imp 387 1317
all 1318
imp 1319 17
imp 383 1320
imp 1321 17
imp 1322 17
imp 29 1323
imp 1324 17
imp 1325 17
all 1326
imp 1327 17
imp 1328 17
all 1329
imp 1330 17
* 12 1214
s 1332
= 94 1333
imp 1334 17
all 1335
imp 1336 17
* 3 1333
+ 1338 92
= 124 1339
imp 1340 17
all 1341
imp 1342 17
imp 1343 17
imp 1337 1344
imp 1345 17
* 110 1214
s 1347
= 1207 1348
imp 1349 17
all 1350
imp 1351 17
* 3 1348
+ 1353 822
= 124 1354
imp 1355 17
all 1356
imp 1357 17
imp 1358 17
imp 1352 1359
imp 1360 17
* 365 1214
s 1362
= 1109 1363
imp 1364 17
all 1365
imp 1366 17
* 3 1363
+ 1368 106
= 124 1369
imp 1370 17
all 1371
imp 1372 17
imp 1373 17
imp 1367 1374
imp 1375 17
* 366 1214
s 1377
= 32 1378
imp 1379 17
all 1380
imp 1381 17
* 3 1378
+ 1383 30
= 124 1384
imp 1385 17
all 1386
imp 1387 17
imp 1388 17
imp 1382 1389
imp 1390 17
* 367 1214
s 1392
= 58 1393
imp 1394 17
all 1395
imp 1396 17
* 3 1393
+ 1398 0
= 124 1399
imp 1400 17
all 1401
imp 1402 17
imp 1403 17
imp 1397 1404
imp 1405 17
* 12 822
+ 11 1407
+ 1408 1014
+ 1409 827
+ 1410 591
+ 1411 593
= 3 1412
imp 1406 1413
imp 1391 1414
imp 1376 1415
imp 1361 1416
imp 1346 1417
imp 1331 1418
all 1419
all 1420
* 74 721
s 1422
= 58 1423
imp 1424 17
all 1425
imp 1426 17
* 3 1423
+ 1428 0
= 768 1429
imp 1430 17
all 1431
imp 1432 17
imp 1433 17
imp 1427 1434
imp 1435 17
imp 1436 470
imp 1437 17
imp 1438 17
all 1439
imp 1440 17
imp 1441 17
all 1442
imp 1443 17
imp 1444 331
imp 1445 17
imp 1446 17
imp 73 1447
imp 1448 17
imp 1449 17
all 1450
imp 1451 17
imp 1452 17
all 1453
imp 1454 17
imp 387 1455
all 1456
imp 1457 17
imp 383 1458
imp 1459 17
imp 1460 17
imp 29 1461
imp 1462 17
imp 1463 17
all 1464
imp 1465 17
imp 1466 17
all 1467
imp 1468 17
+ 205 3
* 12 124
s 1471
= 1470 1472
imp 1473 17
all 1474
imp 1475 17
v n19
* 3 1472
+ 1478 75
= 1477 1479
imp 1480 17
all 1481
imp 1482 17
imp 1483 17
imp 1476 1484
imp 1485 17
* 110 124
s 1487
= 94 1488
imp 1489 17
all 1490
imp 1491 17
* 3 1488
+ 1493 92
= 1477 1494
imp 1495 17
all 1496
imp 1497 17
imp 1498 17
imp 1492 1499
imp 1500 17
* 365 124
s 1502
= 204 1503
imp 1504 17
all 1505
imp 1506 17
* 3 1503
+ 1508 33
= 1477 1509
imp 1510 17
all 1511
imp 1512 17
imp 1513 17
imp 1507 1514
imp 1515 17
* 366 124
s 1517
= 32 1518
imp 1519 17
all 1520
imp 1521 17
* 3 1518
+ 1523 30
= 1477 1524
imp 1525 17
all 1526
imp 1527 17
imp 1528 17
imp 1522 1529
imp 1530 17
* 367 124
s 1532
= 58 1533
imp 1534 17
all 1535
imp 1536 17
* 3 1533
+ 1538 0
= 1477 1539
imp 1540 17
all 1541
imp 1542 17
imp 1543 17
imp 1537 1544
imp 1545 17
+ 824 589
+ 1547 591
+ 1548 593
= 3 1549
imp 1546 1550
imp 1531 1551
imp 1516 1552
imp 1501 1553
imp 1486 1554
imp 1469 1555
all 1556
all 1557
all 1558
* 74 768
s 1560
= 58 1561
imp 1562 17
all 1563
imp 1564 17
v n27
* 3 1561
+ 1567 0
= 1566 1568
imp 1569 17
all 1570
imp 1571 17
imp 1572 17
imp 1565 1573
imp 1574 17
imp 1575 470
imp 1576 17
imp 1577 17
all 1578
imp 1579 17
imp 1580 17
all 1581
imp 1582 17
imp 1583 331
imp 1584 17
imp 1585 17
imp 73 1586
imp 1587 17
imp 1588 17
all 1589
imp 1590 17
imp 1591 17
all 1592
imp 1593 17
imp 387 1594
all 1595
imp 1596 17
imp 383 1597
imp 1598 17
imp 1599 17
imp 29 1600
imp 1601 17
imp 1602 17
all 1603
imp 1604 17
imp 1605 17
all 1606
imp 1607 17
s 82
+ 1609 3
* 12 1477
s 1611
= 1610 1612
imp 1613 17
all 1614
imp 1615 17
v n20
* 3 1612
+ 1618 82
= 1617 1619
imp 1620 17
all 1621
imp 1622 17
imp 1623 17
imp 1616 1624
imp 1625 17
* 110 1477
s 1627
= 167 1628
imp 1629 17
all 1630
imp 1631 17
* 3 1628
+ 1633 52
= 1617 1634
imp 1635 17
all 1636
imp 1637 17
imp 1638 17
imp 1632 1639
imp 1640 17
* 365 1477
s 1642
= 204 1643
imp 1644 17
all 1645
imp 1646 17
* 3 1643
+ 1648 33
= 1617 1649
imp 1650 17
all 1651
imp 1652 17
imp 1653 17
imp 1647 1654
imp 1655 17
* 366 1477
s 1657
= 32 1658
imp 1659 17
all 1660
imp 1661 17
* 3 1658
+ 1663 30
= 1617 1664
imp 1665 17
all 1666
imp 1667 17
imp 1668 17
imp 1662 1669
imp 1670 17
* 367 1477
s 1672
= 58 1673
imp 1674 17
all 1675
imp 1676 17
* 3 1673
+ 1678 0
= 1617 1679
imp 1680 17
all 1681
imp 1682 17
imp 1683 17
imp 1677 1684
imp 1685 17
+ 989 583
+ 1687 589
+ 1688 591
+ 1689 593
= 3 1690
imp 1686 1691
imp 1671 1692
imp 1656 1693
imp 1641 1694
imp 1626 1695
imp 1608 1696
all 1697
all 1698
all 1699
all 1700
* 74 1566
s 1702
= 58 1703
imp 1704 17
all 1705
imp 1706 17
v n28
* 3 1703
+ 1709 0
= 1708 1710
imp 1711 17
all 1712
imp 1713 17
imp 1714 17
imp 1707 1715
imp 1716 17
imp 1717 470
imp 1718 17
imp 1719 17
all 1720
imp 1721 17
imp 1722 17
all 1723
imp 1724 17
imp 1725 331
imp 1726 17
imp 1727 17
imp 73 1728
imp 1729 17
imp 1730 17
all 1731
imp 1732 17
imp 1733 17
all 1734
imp 1735 17
imp 387 1736
all 1737
imp 1738 17
imp 383 1739
imp 1740 17
imp 1741 17
imp 29 1742
imp 1743 17
imp 1744 17
all 1745
imp 1746 17
imp 1747 17
all 1748
imp 1749 17
* 12 1617
s 1751
= 504 1752
imp 1753 17
all 1754
imp 1755 17
* 3 1752
+ 1757 240
= 834 1758
imp 1759 17
all 1760
imp 1761 17
imp 1762 17
imp 1756 1763
imp 1764 17
* 110 1617
s 1766
= 167 1767
imp 1768 17
all 1769
imp 1770 17
* 3 1767
+ 1772 52
= 834 1773
imp 1774 17
all 1775
imp 1776 17
imp 1777 17
imp 1771 1778
imp 1779 17
* 365 1617
s 1781
= 204 1782
imp 1783 17
all 1784
imp 1785 17
* 3 1782
+ 1787 33
= 834 1788
imp 1789 17
all 1790
imp 1791 17
imp 1792 17
imp 1786 1793
imp 1794 17
* 366 1617
s 1796
= 32 1797
imp 1798 17
all 1799
imp 1800 17
* 3 1797
+ 1802 30
= 834 1803
imp 1804 17
all 1805
imp 1806 17
imp 1807 17
imp 1801 1808
imp 1809 17
* 367 1617
s 1811
= 58 1812
imp 1813 17
all 1814
imp 1815 17
* 3 1812
+ 1817 0
= 834 1818
imp 1819 17
all 1820
imp 1821 17
imp 1822 17
imp 1816 1823
imp 1824 17
imp 1825 595
imp 1810 1826
imp 1795 1827
imp 1780 1828
imp 1765 1829
imp 1750 1830
all 1831
all 1832
all 1833
all 1834
all 1835
v n29
= 1837 397
imp 1838 17
all 1839
imp 1840 17
imp 1841 17
imp 394 1842
imp 1843 17
imp 1844 470
imp 1845 17
imp 1846 17
all 1847
imp 1848 17
imp 1849 17
all 1850
imp 1851 17
imp 1852 331
imp 1853 17
imp 1854 17
imp 73 1855
imp 1856 17
imp 1857 17
all 1858
imp 1859 17
imp 1860 17
all 1861
imp 1862 17
imp 387 1863
all 1864
imp 1865 17
imp 383 1866
imp 1867 17
imp 1868 17
imp 29 1869
imp 1870 17
imp 1871 17
all 1872
imp 1873 17
imp 1874 17
all 1875
imp 1876 17
= 611 513
imp 1878 17
all 1879
imp 1880 17
imp 1881 17
imp 511 1882
imp 1883 17
= 611 528
imp 1885 17
all 1886
imp 1887 17
imp 1888 17
imp 526 1889
imp 1890 17
= 611 543
imp 1892 17
all 1893
imp 1894 17
imp 1895 17
imp 541 1896
imp 1897 17
= 611 558
imp 1899 17
all 1900
imp 1901 17
imp 1902 17
imp 556 1903
imp 1904 17
= 611 573
imp 1906 17
all 1907
imp 1908 17
imp 1909 17
imp 571 1910
imp 1911 17
imp 1912 595
imp 1905 1913
imp 1898 1914
imp 1891 1915
imp 1884 1916
imp 1877 1917
all 1918
all 1919
all 1920
all 1921
all 1922
all 1923
mp 609 814 814
spec 608 388 1925
spec 1924 108 1926
spec 1836 240 1927
spec 1701 52 1928
spec 1559 33 1929
spec 1421 30 1930
spec 1298 0 1931
spec 1191 3 1932
mp 882 1933 814
mp 1107 1934 814
mp 1090 1935 814
mp 1075 1936 814
mp 1060 1937 814
mp 1045 1938 814
refl 3
law 1940
subst 1030 3 1004 1939 1941
refl 1006
law 1943
subst 1029 1004 3 1942 1944
= 204 370
imp 1946 17
all 1947
imp 1948 17
+ 375 33
= 0 1950
imp 1951 17
all 1952
imp 1953 17
imp 1954 17
imp 1949 1955
imp 1956 17
imp 1957 1194
imp 1958 17
imp 1959 17
imp 29 1960
imp 1961 17
imp 1962 17
all 1963
imp 1964 17
imp 1965 17
all 1966
imp 1967 17
+ 367 3
= 1969 367
imp 1970 17
all 1971
imp 1972 17
imp 434 1320
imp 1974 17
imp 1975 17
imp 29 1976
imp 1977 17
imp 1978 17
all 1979
imp 1980 17
imp 1981 17
all 1982
imp 1983 17
= 0 1020
imp 660 1985
imp 1984 1986
imp 1973 1987
imp 1957 1458
imp 1989 17
imp 1990 17
imp 29 1991
imp 1992 17
imp 1993 17
all 1994
imp 1995 17
imp 1996 17
all 1997
imp 1998 17
+ 3 1031
= 1 2000
imp 1205 2001
imp 1999 2002
imp 1973 2003
all 2004
+ 30 3
= 2006 367
imp 2007 17
all 2008
imp 2009 17
* 74 1
s 2011
= 204 2012
imp 2013 17
all 2014
imp 2015 17
* 3 2012
+ 2017 33
= 0 2018
imp 2019 17
all 2020
imp 2021 17
imp 2022 17
imp 2016 2023
imp 2024 17
= 51 240
imp 2026 17
all 2027
imp 2028 17
imp 1575 304
imp 2030 17
imp 2031 17
all 2032
imp 2033 17
imp 2034 17
all 2035
imp 2036 17
imp 2037 331
imp 2038 17
imp 2039 17
imp 73 2040
imp 2041 17
imp 2042 17
all 2043
imp 2044 17
imp 2045 17
all 2046
imp 2047 17
imp 2029 2048
all 2049
imp 2050 17
imp 2025 2051
imp 2052 17
imp 2053 17
imp 29 2054
imp 2055 17
imp 2056 17
all 2057
imp 2058 17
imp 2059 17
all 2060
imp 2061 17
= 32 2012
imp 2063 17
all 2064
imp 2065 17
+ 2017 30
= 0 2067
imp 2068 17
all 2069
imp 2070 17
imp 2071 17
imp 2066 2072
imp 2073 17
imp 2029 749
all 2075
imp 2076 17
imp 2074 2077
imp 2078 17
imp 2079 17
imp 29 2080
imp 2081 17
imp 2082 17
all 2083
imp 2084 17
imp 2085 17
all 2086
imp 2087 17
* 0 395
+ 3 2089
= 1 2090
imp 2088 2091
imp 2062 2092
imp 2010 2093
all 2094
all 2095
spec 2096 367 814
spec 2005 1 2097
spec 1988 3 2098
+ 367 11
= 2100 367
spec 1971 11 814
= 2100 3
+ 12 12
+ 12 2104
+ 12 2105
+ 12 2106
= 3 367
= 367 3
+ 2106 12
= 2110 3
+ 2105 12
+ 12 2112
= 2113 13
= 2112 3
+ 2104 12
+ 12 2116
= 2117 13
+ 2104 3
+ 12 13
= 2119 2120
+ 12 1
+ 2122 3
+ 12 5
= 2123 2124
all 2125
spec 9 12 814
spec 2126 12 2127
spec 2121 12 2128
refl 2117
law 2130
subst 2118 2116 2105 2129 2131
+ 2105 3
+ 12 2119
= 2133 2134
spec 2126 2104 2127
spec 2135 12 2136
subst 2115 2117 2106 2132 2137
refl 2113
law 2139
subst 2114 2112 2106 2138 2140
+ 2106 3
+ 12 2133
= 2142 2143
spec 2126 2105 2127
spec 2144 12 2145
subst 2111 2113 2107 2141 2146
s 2106
= 3 2110
+ 2106 11
s 2150
s 3
= 2151 2152
add0 2106
law 2154
refl 2151
law 2156
subst 2153 2150 2106 2155 2157
addS 2106 11
law 2159
subst 2111 2151 2148 2158 2160
refl 2110
law 2162
subst 2149 2110 2148 2161 2163
= 367 2152
= 366 3
s 2105
= 3 2112
+ 2105 11
s 2169
= 2170 2152
add0 2105
law 2172
refl 2170
law 2174
subst 2171 2169 2105 2173 2175
addS 2105 11
law 2177
subst 2115 2170 2167 2176 2178
refl 2112
law 2180
subst 2168 2112 2167 2179 2181
= 366 2152
= 365 3
s 2104
= 3 2116
= 2116 3
+ 2104 11
s 2188
= 2189 2152
add0 2104
law 2191
refl 2189
law 2193
subst 2190 2188 2104 2192 2194
addS 2104 11
law 2196
subst 2187 2189 2185 2195 2197
refl 2116
law 2199
subst 2186 2116 2185 2198 2200
= 365 2152
= 3 2104
= 2104 3
+ 12 11
s 2205
= 2206 2152
add0 12
law 2208
refl 2206
law 2210
subst 2207 2205 12 2209 2211
addS 12 11
law 2213
subst 2204 2206 110 2212 2214
refl 2104
law 2216
subst 2203 2104 110 2215 2217
refl 365
law 2219
subst 2202 110 2104 2218 2220
subst 2184 2185 2116 2201 2221
subst 2184 2116 2105 2129 2222
refl 366
law 2224
subst 2183 365 2105 2223 2225
subst 2166 2167 2112 2182 2226
subst 2166 2112 2106 2138 2227
refl 367
law 2229
subst 2165 366 2106 2228 2230
subst 2109 2148 2110 2164 2231
subst 2109 2110 2107 2147 2232
subst 2108 367 2107 2233 2230
+ 2107 11
add0 2107
law 2236
+ 3 11
= 2100 2238
refl 2100
law 2240
subst 2239 367 2107 2233 2241
subst 2103 2235 2107 2237 2242
subst 2103 2107 367 2234 2243
mp 2101 2102 2244
intro 2245
mp 1973 2099 2246
mp 1968 2247 814
mp 882 2248 814
subst 1017 1018 1006 1945 2249
= 3 0
= 1109 1270
imp 2252 17
all 2253
imp 2254 17
+ 1275 106
= 1214 2256
imp 2257 17
all 2258
imp 2259 17
imp 2260 17
imp 2255 2261
imp 2262 17
= 1207 1255
imp 2264 17
all 2265
imp 2266 17
+ 1260 822
= 1214 2268
imp 2269 17
all 2270
imp 2271 17
imp 2272 17
imp 2267 2273
imp 2274 17
= 94 1240
imp 2276 17
all 2277
imp 2278 17
+ 1245 92
= 1214 2280
imp 2281 17
all 2282
imp 2283 17
imp 2284 17
imp 2279 2285
imp 2286 17
= 1470 1225
imp 2288 17
all 2289
imp 2290 17
+ 1230 75
= 1214 2292
imp 2293 17
all 2294
imp 2295 17
imp 2296 17
imp 2291 2297
imp 2298 17
= 1610 1209
imp 2300 17
all 2301
imp 2302 17
+ 1215 82
= 1214 2304
imp 2305 17
all 2306
imp 2307 17
imp 2308 17
imp 2303 2309
imp 2310 17
s 108
+ 2312 3
= 2313 1333
imp 2314 17
all 2315
imp 2316 17
+ 1338 108
= 124 2318
imp 2319 17
all 2320
imp 2321 17
imp 2322 17
imp 2317 2323
imp 2324 17
= 1610 1348
imp 2326 17
all 2327
imp 2328 17
+ 1353 82
= 124 2330
imp 2331 17
all 2332
imp 2333 17
imp 2334 17
imp 2329 2335
imp 2336 17
= 1470 1363
imp 2338 17
all 2339
imp 2340 17
+ 1368 75
= 124 2342
imp 2343 17
all 2344
imp 2345 17
imp 2346 17
imp 2341 2347
imp 2348 17
= 94 1378
imp 2350 17
all 2351
imp 2352 17
+ 1383 92
= 124 2354
imp 2355 17
all 2356
imp 2357 17
imp 2358 17
imp 2353 2359
imp 2360 17
= 1207 1393
imp 2362 17
all 2363
imp 2364 17
+ 1398 822
= 124 2366
imp 2367 17
all 2368
imp 2369 17
imp 2370 17
imp 2365 2371
imp 2372 17
= 3 1015
imp 2373 2374
imp 2361 2375
imp 2349 2376
imp 2337 2377
imp 2325 2378
imp 1331 2379
s 388
+ 2381 3
= 2382 1472
imp 2383 17
all 2384
imp 2385 17
+ 1478 388
= 1477 2387
imp 2388 17
all 2389
imp 2390 17
imp 2391 17
imp 2386 2392
imp 2393 17
= 2313 1488
imp 2395 17
all 2396
imp 2397 17
+ 1493 108
= 1477 2399
imp 2400 17
all 2401
imp 2402 17
imp 2403 17
imp 2398 2404
imp 2405 17
= 1610 1503
imp 2407 17
all 2408
imp 2409 17
+ 1508 82
= 1477 2411
imp 2412 17
all 2413
imp 2414 17
imp 2415 17
imp 2410 2416
imp 2417 17
= 1470 1518
imp 2419 17
all 2420
imp 2421 17
+ 1523 75
= 1477 2423
imp 2424 17
all 2425
imp 2426 17
imp 2427 17
imp 2422 2428
imp 2429 17
* 12 108
+ 11 2431
+ 2432 1005
* 588 75
+ 2433 2434
+ 2435 1011
+ 2436 593
= 3 2437
imp 1546 2438
imp 2430 2439
imp 2418 2440
imp 2406 2441
imp 2394 2442
imp 1469 2443
all 2444
s 395
+ 2446 3
= 2447 1612
imp 2448 17
all 2449
imp 2450 17
+ 1618 395
= 1617 2452
imp 2453 17
all 2454
imp 2455 17
imp 2456 17
imp 2451 2457
imp 2458 17
= 2382 1628
imp 2460 17
all 2461
imp 2462 17
+ 1633 388
= 1617 2464
imp 2465 17
all 2466
imp 2467 17
imp 2468 17
imp 2463 2469
imp 2470 17
= 2313 1643
imp 2472 17
all 2473
imp 2474 17
+ 1648 108
= 1617 2476
imp 2477 17
all 2478
imp 2479 17
imp 2480 17
imp 2475 2481
imp 2482 17
+ 11 1093
+ 2484 1019
* 588 82
+ 2485 2486
+ 2487 591
+ 2488 593
= 3 2489
imp 1686 2490
imp 1671 2491
imp 2483 2492
imp 2471 2493
imp 2459 2494
imp 1608 2495
all 2496
all 2497
+ 169 3
= 2499 1752
imp 2500 17
all 2501
imp 2502 17
+ 1757 168
= 834 2504
imp 2505 17
all 2506
imp 2507 17
imp 2508 17
imp 2503 2509
imp 2510 17
= 2447 1767
imp 2512 17
all 2513
imp 2514 17
+ 1772 395
= 834 2516
imp 2517 17
all 2518
imp 2519 17
imp 2520 17
imp 2515 2521
imp 2522 17
+ 11 1110
+ 2524 1031
+ 2525 589
+ 2526 591
+ 2527 593
= 3 2528
imp 1825 2529
imp 1810 2530
imp 1795 2531
imp 2523 2532
imp 2511 2533
imp 1750 2534
all 2535
all 2536
all 2537
* 74 1708
s 2539
= 58 2540
imp 2541 17
all 2542
imp 2543 17
* 3 2540
+ 2545 0
= 1837 2546
imp 2547 17
all 2548
imp 2549 17
imp 2550 17
imp 2544 2551
imp 2552 17
imp 2553 470
imp 2554 17
imp 2555 17
all 2556
imp 2557 17
imp 2558 17
all 2559
imp 2560 17
imp 2561 331
imp 2562 17
imp 2563 17
imp 73 2564
imp 2565 17
imp 2566 17
all 2567
imp 2568 17
imp 2569 17
all 2570
imp 2571 17
imp 387 2572
all 2573
imp 2574 17
imp 383 2575
imp 2576 17
imp 2577 17
imp 29 2578
imp 2579 17
imp 2580 17
all 2581
imp 2582 17
imp 2583 17
all 2584
imp 2585 17
s 1214
+ 2587 3
* 12 834
s 2589
= 2588 2590
imp 2591 17
all 2592
imp 2593 17
* 3 2590
+ 2595 1214
= 611 2596
imp 2597 17
all 2598
imp 2599 17
imp 2600 17
imp 2594 2601
imp 2602 17
* 110 834
s 2604
= 167 2605
imp 2606 17
all 2607
imp 2608 17
* 3 2605
+ 2610 52
= 611 2611
imp 2612 17
all 2613
imp 2614 17
imp 2615 17
imp 2609 2616
imp 2617 17
* 365 834
s 2619
= 204 2620
imp 2621 17
all 2622
imp 2623 17
* 3 2620
+ 2625 33
= 611 2626
imp 2627 17
all 2628
imp 2629 17
imp 2630 17
imp 2624 2631
imp 2632 17
* 366 834
s 2634
= 32 2635
imp 2636 17
all 2637
imp 2638 17
* 3 2635
+ 2640 30
= 611 2641
imp 2642 17
all 2643
imp 2644 17
imp 2645 17
imp 2639 2646
imp 2647 17
* 367 834
s 2649
= 58 2650
imp 2651 17
all 2652
imp 2653 17
* 3 2650
+ 2655 0
= 611 2656
imp 2657 17
all 2658
imp 2659 17
imp 2660 17
imp 2654 2661
imp 2662 17
+ 11 1208
+ 2664 583
+ 2665 589
+ 2666 591
+ 2667 593
= 3 2668
imp 2663 2669
imp 2648 2670
imp 2633 2671
imp 2618 2672
imp 2603 2673
imp 2586 2674
all 2675
all 2676
all 2677
all 2678
* 74 1837
s 2680
= 58 2681
imp 2682 17
all 2683
imp 2684 17
v n30
* 3 2681
+ 2687 0
= 2686 2688
imp 2689 17
all 2690
imp 2691 17
imp 2692 17
imp 2685 2693
imp 2694 17
imp 2695 470
imp 2696 17
imp 2697 17
all 2698
imp 2699 17
imp 2700 17
all 2701
imp 2702 17
imp 2703 331
imp 2704 17
imp 2705 17
imp 73 2706
imp 2707 17
imp 2708 17
all 2709
imp 2710 17
imp 2711 17
all 2712
imp 2713 17
imp 387 2714
all 2715
imp 2716 17
imp 383 2717
imp 2718 17
imp 2719 17
imp 29 2720
imp 2721 17
imp 2722 17
all 2723
imp 2724 17
imp 2725 17
all 2726
imp 2727 17
* 12 611
s 2729
= 504 2730
imp 2731 17
all 2732
imp 2733 17
* 3 2730
+ 2735 240
= 618 2736
imp 2737 17
all 2738
imp 2739 17
imp 2740 17
imp 2734 2741
imp 2742 17
* 110 611
s 2744
= 167 2745
imp 2746 17
all 2747
imp 2748 17
* 3 2745
+ 2750 52
= 618 2751
imp 2752 17
all 2753
imp 2754 17
imp 2755 17
imp 2749 2756
imp 2757 17
* 365 611
s 2759
= 204 2760
imp 2761 17
all 2762
imp 2763 17
* 3 2760
+ 2765 33
= 618 2766
imp 2767 17
all 2768
imp 2769 17
imp 2770 17
imp 2764 2771
imp 2772 17
* 366 611
s 2774
= 32 2775
imp 2776 17
all 2777
imp 2778 17
* 3 2775
+ 2780 30
= 618 2781
imp 2782 17
all 2783
imp 2784 17
imp 2785 17
imp 2779 2786
imp 2787 17
* 367 611
s 2789
= 58 2790
imp 2791 17
all 2792
imp 2793 17
* 3 2790
+ 2795 0
= 618 2796
imp 2797 17
all 2798
imp 2799 17
imp 2800 17
imp 2794 2801
imp 2802 17
imp 2803 595
imp 2788 2804
imp 2773 2805
imp 2758 2806
imp 2743 2807
imp 2728 2808
all 2809
all 2810
all 2811
all 2812
all 2813
v n31
= 2815 397
imp 2816 17
all 2817
imp 2818 17
imp 2819 17
imp 394 2820
imp 2821 17
imp 2822 470
imp 2823 17
imp 2824 17
all 2825
imp 2826 17
imp 2827 17
all 2828
imp 2829 17
imp 2830 331
imp 2831 17
imp 2832 17
imp 73 2833
imp 2834 17
imp 2835 17
all 2836
imp 2837 17
imp 2838 17
all 2839
imp 2840 17
imp 387 2841
all 2842
imp 2843 17
imp 383 2844
imp 2845 17
imp 2846 17
imp 29 2847
imp 2848 17
imp 2849 17
all 2850
imp 2851 17
imp 2852 17
all 2853
imp 2854 17
= 669 513
imp 2856 17
all 2857
imp 2858 17
imp 2859 17
imp 511 2860
imp 2861 17
= 669 528
imp 2863 17
all 2864
imp 2865 17
imp 2866 17
imp 526 2867
imp 2868 17
= 669 543
imp 2870 17
all 2871
imp 2872 17
imp 2873 17
imp 541 2874
imp 2875 17
= 669 558
imp 2877 17
all 2878
imp 2879 17
imp 2880 17
imp 556 2881
imp 2882 17
= 669 573
imp 2884 17
all 2885
imp 2886 17
imp 2887 17
imp 571 2888
imp 2889 17
imp 2890 595
imp 2883 2891
imp 2876 2892
imp 2869 2893
imp 2862 2894
imp 2855 2895
all 2896
all 2897
all 2898
all 2899
all 2900
all 2901
spec 608 168 1925
spec 2902 395 2903
spec 2814 75 2904
spec 2679 92 2905
spec 2538 822 2906
spec 2498 106 2907
spec 2445 505 2908
spec 2380 1 2909
mp 1968 2910 814
mp 2311 2911 814
mp 2299 2912 814
mp 2287 2913 814
mp 2275 2914 814
mp 2263 2915 814
refl 1
law 2917
subst 2251 1 995 2916 2918
subst 1016 1 1006 2250 2919
mp 1007 814 2920
intro 2921
gen 2922
mp 884 987 2923
intro 2924
dne 2925
mp 833 814 2926
intro 2927
gen 2928
mp 662 819 2929
intro 2930
dne 2931
intro 2932
intro 2933
intro 2934
intro 2935
intro 2936
intro 2937
intro 2938
intro 2939
intro 2940
intro 2941
intro 2942
gen 2943
gen 2944
gen 2945
gen 2946
gen 2947
gen 2948
gen 2949
gen 2950
gen 2951
gen 2952
gen 2953
gen 2954
gen 2955
gen 2956
gen 2957
intro 2958
intro 2959
intro 2960
intro 814
mp 610 2961 2962
intro 2963
mp 364 2964 2962
intro 2965
+ 2 2152
+ 1 2152
+ 0 2968
= 2967 2969
imp 7 2970
all 2971
+ 5 11
+ 1 2238
= 2973 2974
ind 7
+ 2 11
= 2977 3
+ 0 3
= 2 2979
+ 1 11
= 3 2981
add0 3
law 2983
refl 2238
law 2985
subst 2982 2238 3 2984 2986
refl 5
law 2988
subst 2980 3 2238 2987 2989
add0 5
law 2991
subst 2978 5 2974 2990 2992
mp 2975 2976 2993
+ 30 0
+ 2995 50
= 2996 3
s 4
+ 2995 1
s 2999
= 3000 3
s 6
+ 30 2
s 3003
= 3004 3
s 5
+ 0 3006
+ 30 313
= 3008 2006
+ 0 50
= 3 3010
addS 1 3
law 3012
refl 2968
law 3014
subst 3011 2968 3006 3013 3015
refl 3007
law 3017
subst 3009 3006 2968 3016 3018
= 3 3008
addS 0 5
law 3021
subst 3020 3007 3002 3022 3018
subst 3005 3007 2969 3019 3023
= 3000 2152
refl 2998
law 3026
subst 3025 4 6 814 3027
subst 3001 3002 2969 3024 3028
addS 2 3
law 3030
subst 2997 2998 2969 3029 3031
intro 3032
gen 3033
mp 2972 2994 3034
gen 3035
gen 3036
mp 10 2966 3037"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n13)) → False)) → False) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n15) = n10) → False)) → False) → (n14 = 0)) → ((((∀ n15 : Nat, (((n10 + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n10 + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n10) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n10) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n10) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n14) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n12 = (n13 * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n1))) + n6)) → False)) → False) → False)) → False) → (n7 = (((((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n4)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n5)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n6))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, (((n15 + n18) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n15) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n15) * n19))) + n16)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n20) + n21) = n15) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n20) * n1))) → False)) → False) → (((∀ n25 : Nat, ((n0 = ((n25 * (Nat.succ ((Nat.succ n20) * n1))) + n23)) → False)) → False) → False)) → False) → ((((((((∀ n25 : Nat, ((((Nat.succ n15) + n25) = n20) → False)) → False) → (n24 = 0)) → ((((∀ n25 : Nat, (((n20 + n25) = n15) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((((n20 + n25) = n15) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((((((∀ n31 : Nat, ((((Nat.succ (Nat.succ 0)) + n31) = (Nat.succ ((Nat.succ 0) * n30))) → False)) → False) → (((∀ n31 : Nat, ((n29 = ((n31 * (Nat.succ ((Nat.succ 0) * n30))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, (∀ n32 : Nat, (((∀ n33 : Nat, ((((Nat.succ n31) + n33) = n15) → False)) → False) → (((((∀ n33 : Nat, ((((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ n31) * n30))) → False)) → False) → (((∀ n33 : Nat, ((n29 = ((n33 * (Nat.succ ((Nat.succ n31) * n30))) + n32)) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, ((((Nat.succ ((Nat.succ n31) * n32)) + n33) = (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) → False)) → False) → (((∀ n33 : Nat, ((n29 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) + ((Nat.succ n31) * n32))) → False)) → False) → False)) → False))))) → (((((∀ n31 : Nat, ((((Nat.succ n26) + n31) = (Nat.succ ((Nat.succ n15) * n30))) → False)) → False) → (((∀ n31 : Nat, ((n29 = ((n31 * (Nat.succ ((Nat.succ n15) * n30))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((((((∀ n31 : Nat, ((((Nat.succ (Nat.succ 0)) + n31) = (Nat.succ ((Nat.succ 0) * n30))) → False)) → False) → (((∀ n31 : Nat, ((n29 = ((n31 * (Nat.succ ((Nat.succ 0) * n30))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, (∀ n32 : Nat, (((∀ n33 : Nat, ((((Nat.succ n31) + n33) = n20) → False)) → False) → (((((∀ n33 : Nat, ((((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ n31) * n30))) → False)) → False) → (((∀ n33 : Nat, ((n29 = ((n33 * (Nat.succ ((Nat.succ n31) * n30))) + n32)) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, ((((Nat.succ ((Nat.succ n31) * n32)) + n33) = (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) → False)) → False) → (((∀ n33 : Nat, ((n29 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) + ((Nat.succ n31) * n32))) → False)) → False) → False)) → False))))) → (((((∀ n31 : Nat, ((((Nat.succ n27) + n31) = (Nat.succ ((Nat.succ n20) * n30))) → False)) → False) → (((∀ n31 : Nat, ((n29 = ((n31 * (Nat.succ ((Nat.succ n20) * n30))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((((((∀ n31 : Nat, ((((Nat.succ (Nat.succ 0)) + n31) = (Nat.succ ((Nat.succ 0) * n30))) → False)) → False) → (((∀ n31 : Nat, ((n29 = ((n31 * (Nat.succ ((Nat.succ 0) * n30))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, (∀ n32 : Nat, (((∀ n33 : Nat, ((((Nat.succ n31) + n33) = n25) → False)) → False) → (((((∀ n33 : Nat, ((((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ n31) * n30))) → False)) → False) → (((∀ n33 : Nat, ((n29 = ((n33 * (Nat.succ ((Nat.succ n31) * n30))) + n32)) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, ((((Nat.succ ((Nat.succ n31) * n32)) + n33) = (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) → False)) → False) → (((∀ n33 : Nat, ((n29 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) + ((Nat.succ n31) * n32))) → False)) → False) → False)) → False))))) → (((((∀ n31 : Nat, ((((Nat.succ n28) + n31) = (Nat.succ ((Nat.succ n25) * n30))) → False)) → False) → (((∀ n31 : Nat, ((n29 = ((n31 * (Nat.succ ((Nat.succ n25) * n30))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n27 * n28) * n24) = n26) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n22 = (n23 * n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ (n21 + n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + (n21 + n22))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n15) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n15) * n19))) + n17)) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n20) + n21) = n15) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n20) * n3))) → False)) → False) → (((∀ n25 : Nat, ((n2 = ((n25 * (Nat.succ ((Nat.succ n20) * n3))) + n23)) → False)) → False) → False)) → False) → ((((((((∀ n25 : Nat, ((((Nat.succ n15) + n25) = n20) → False)) → False) → (n24 = 0)) → ((((∀ n25 : Nat, (((n20 + n25) = n15) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((((n20 + n25) = n15) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((((((∀ n31 : Nat, ((((Nat.succ (Nat.succ 0)) + n31) = (Nat.succ ((Nat.succ 0) * n30))) → False)) → False) → (((∀ n31 : Nat, ((n29 = ((n31 * (Nat.succ ((Nat.succ 0) * n30))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, (∀ n32 : Nat, (((∀ n33 : Nat, ((((Nat.succ n31) + n33) = n15) → False)) → False) → (((((∀ n33 : Nat, ((((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ n31) * n30))) → False)) → False) → (((∀ n33 : Nat, ((n29 = ((n33 * (Nat.succ ((Nat.succ n31) * n30))) + n32)) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, ((((Nat.succ ((Nat.succ n31) * n32)) + n33) = (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) → False)) → False) → (((∀ n33 : Nat, ((n29 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) + ((Nat.succ n31) * n32))) → False)) → False) → False)) → False))))) → (((((∀ n31 : Nat, ((((Nat.succ n26) + n31) = (Nat.succ ((Nat.succ n15) * n30))) → False)) → False) → (((∀ n31 : Nat, ((n29 = ((n31 * (Nat.succ ((Nat.succ n15) * n30))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((((((∀ n31 : Nat, ((((Nat.succ (Nat.succ 0)) + n31) = (Nat.succ ((Nat.succ 0) * n30))) → False)) → False) → (((∀ n31 : Nat, ((n29 = ((n31 * (Nat.succ ((Nat.succ 0) * n30))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, (∀ n32 : Nat, (((∀ n33 : Nat, ((((Nat.succ n31) + n33) = n20) → False)) → False) → (((((∀ n33 : Nat, ((((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ n31) * n30))) → False)) → False) → (((∀ n33 : Nat, ((n29 = ((n33 * (Nat.succ ((Nat.succ n31) * n30))) + n32)) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, ((((Nat.succ ((Nat.succ n31) * n32)) + n33) = (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) → False)) → False) → (((∀ n33 : Nat, ((n29 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) + ((Nat.succ n31) * n32))) → False)) → False) → False)) → False))))) → (((((∀ n31 : Nat, ((((Nat.succ n27) + n31) = (Nat.succ ((Nat.succ n20) * n30))) → False)) → False) → (((∀ n31 : Nat, ((n29 = ((n31 * (Nat.succ ((Nat.succ n20) * n30))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n29 : Nat, (((∀ n30 : Nat, (((((((∀ n31 : Nat, ((((Nat.succ (Nat.succ 0)) + n31) = (Nat.succ ((Nat.succ 0) * n30))) → False)) → False) → (((∀ n31 : Nat, ((n29 = ((n31 * (Nat.succ ((Nat.succ 0) * n30))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, (∀ n32 : Nat, (((∀ n33 : Nat, ((((Nat.succ n31) + n33) = n25) → False)) → False) → (((((∀ n33 : Nat, ((((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ n31) * n30))) → False)) → False) → (((∀ n33 : Nat, ((n29 = ((n33 * (Nat.succ ((Nat.succ n31) * n30))) + n32)) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, ((((Nat.succ ((Nat.succ n31) * n32)) + n33) = (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) → False)) → False) → (((∀ n33 : Nat, ((n29 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) + ((Nat.succ n31) * n32))) → False)) → False) → False)) → False))))) → (((((∀ n31 : Nat, ((((Nat.succ n28) + n31) = (Nat.succ ((Nat.succ n25) * n30))) → False)) → False) → (((∀ n31 : Nat, ((n29 = ((n31 * (Nat.succ ((Nat.succ n25) * n30))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n27 * n28) * n24) = n26) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n22 = (n23 * n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ (n21 + n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + (n21 + n22))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n16 = (n17 + (n15 * n4))))))))) → (((((∀ n15 : Nat, ((((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ 0) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ 0) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3))) + n14)) → False)) → False) → False)) → False) → ((((((0 + ((Nat.succ 0) * n5)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n6)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n7)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n8)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n9)) = ((((((0 + ((Nat.succ 0) * n10)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n11)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n12)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n13)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n14)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n4))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9)))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n13)))) ∧ ((((∃ n15 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n15) = n10)) → (n14 = 0)) ∧ ((∃ n15 : Nat, ((n10 + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n10 + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n10)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n10) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n10) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n14) = n16))))))))))) ∧ (n12 = (n13 * n14)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → (((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)))) → (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n5)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n1))) + n6)))) → (n7 = (((((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n4)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n5)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n6))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, ((n15 + n18) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + 0)))) ∧ (((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n15) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n15) * n19))) + n16)))) ∧ (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n20) + n21) = n15)) → (∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n20) * n1)))) ∧ (∃ n25 : Nat, (n0 = ((n25 * (Nat.succ ((Nat.succ n20) * n1))) + n23)))) ∧ ((((∃ n25 : Nat, (((Nat.succ n15) + n25) = n20)) → (n24 = 0)) ∧ ((∃ n25 : Nat, ((n20 + n25) = n15)) → (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (((n20 + n25) = n15) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (((∃ n31 : Nat, (((Nat.succ (Nat.succ 0)) + n31) = (Nat.succ ((Nat.succ 0) * n30)))) ∧ (∃ n31 : Nat, (n29 = ((n31 * (Nat.succ ((Nat.succ 0) * n30))) + (Nat.succ 0))))) ∧ ((∀ n31 : Nat, (∀ n32 : Nat, ((∃ n33 : Nat, (((Nat.succ n31) + n33) = n15)) → (((∃ n33 : Nat, (((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ n31) * n30)))) ∧ (∃ n33 : Nat, (n29 = ((n33 * (Nat.succ ((Nat.succ n31) * n30))) + n32)))) → ((∃ n33 : Nat, (((Nat.succ ((Nat.succ n31) * n32)) + n33) = (Nat.succ ((Nat.succ (Nat.succ n31)) * n30)))) ∧ (∃ n33 : Nat, (n29 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) + ((Nat.succ n31) * n32))))))))) ∧ ((∃ n31 : Nat, (((Nat.succ n26) + n31) = (Nat.succ ((Nat.succ n15) * n30)))) ∧ (∃ n31 : Nat, (n29 = ((n31 * (Nat.succ ((Nat.succ n15) * n30))) + n26)))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (((∃ n31 : Nat, (((Nat.succ (Nat.succ 0)) + n31) = (Nat.succ ((Nat.succ 0) * n30)))) ∧ (∃ n31 : Nat, (n29 = ((n31 * (Nat.succ ((Nat.succ 0) * n30))) + (Nat.succ 0))))) ∧ ((∀ n31 : Nat, (∀ n32 : Nat, ((∃ n33 : Nat, (((Nat.succ n31) + n33) = n20)) → (((∃ n33 : Nat, (((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ n31) * n30)))) ∧ (∃ n33 : Nat, (n29 = ((n33 * (Nat.succ ((Nat.succ n31) * n30))) + n32)))) → ((∃ n33 : Nat, (((Nat.succ ((Nat.succ n31) * n32)) + n33) = (Nat.succ ((Nat.succ (Nat.succ n31)) * n30)))) ∧ (∃ n33 : Nat, (n29 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) + ((Nat.succ n31) * n32))))))))) ∧ ((∃ n31 : Nat, (((Nat.succ n27) + n31) = (Nat.succ ((Nat.succ n20) * n30)))) ∧ (∃ n31 : Nat, (n29 = ((n31 * (Nat.succ ((Nat.succ n20) * n30))) + n27)))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (((∃ n31 : Nat, (((Nat.succ (Nat.succ 0)) + n31) = (Nat.succ ((Nat.succ 0) * n30)))) ∧ (∃ n31 : Nat, (n29 = ((n31 * (Nat.succ ((Nat.succ 0) * n30))) + (Nat.succ 0))))) ∧ ((∀ n31 : Nat, (∀ n32 : Nat, ((∃ n33 : Nat, (((Nat.succ n31) + n33) = n25)) → (((∃ n33 : Nat, (((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ n31) * n30)))) ∧ (∃ n33 : Nat, (n29 = ((n33 * (Nat.succ ((Nat.succ n31) * n30))) + n32)))) → ((∃ n33 : Nat, (((Nat.succ ((Nat.succ n31) * n32)) + n33) = (Nat.succ ((Nat.succ (Nat.succ n31)) * n30)))) ∧ (∃ n33 : Nat, (n29 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) + ((Nat.succ n31) * n32))))))))) ∧ ((∃ n31 : Nat, (((Nat.succ n28) + n31) = (Nat.succ ((Nat.succ n25) * n30)))) ∧ (∃ n31 : Nat, (n29 = ((n31 * (Nat.succ ((Nat.succ n25) * n30))) + n28)))))))) ∧ (((n27 * n28) * n24) = n26))))))))))) ∧ (n22 = (n23 * n24)))))) ∧ ((∃ n23 : Nat, (((Nat.succ (n21 + n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + (n21 + n22))))))))))))))) → ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ 0) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + 0)))) ∧ (((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n15) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n15) * n19))) + n17)))) ∧ (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n20) + n21) = n15)) → (∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n20) * n3)))) ∧ (∃ n25 : Nat, (n2 = ((n25 * (Nat.succ ((Nat.succ n20) * n3))) + n23)))) ∧ ((((∃ n25 : Nat, (((Nat.succ n15) + n25) = n20)) → (n24 = 0)) ∧ ((∃ n25 : Nat, ((n20 + n25) = n15)) → (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (((n20 + n25) = n15) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (((∃ n31 : Nat, (((Nat.succ (Nat.succ 0)) + n31) = (Nat.succ ((Nat.succ 0) * n30)))) ∧ (∃ n31 : Nat, (n29 = ((n31 * (Nat.succ ((Nat.succ 0) * n30))) + (Nat.succ 0))))) ∧ ((∀ n31 : Nat, (∀ n32 : Nat, ((∃ n33 : Nat, (((Nat.succ n31) + n33) = n15)) → (((∃ n33 : Nat, (((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ n31) * n30)))) ∧ (∃ n33 : Nat, (n29 = ((n33 * (Nat.succ ((Nat.succ n31) * n30))) + n32)))) → ((∃ n33 : Nat, (((Nat.succ ((Nat.succ n31) * n32)) + n33) = (Nat.succ ((Nat.succ (Nat.succ n31)) * n30)))) ∧ (∃ n33 : Nat, (n29 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) + ((Nat.succ n31) * n32))))))))) ∧ ((∃ n31 : Nat, (((Nat.succ n26) + n31) = (Nat.succ ((Nat.succ n15) * n30)))) ∧ (∃ n31 : Nat, (n29 = ((n31 * (Nat.succ ((Nat.succ n15) * n30))) + n26)))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (((∃ n31 : Nat, (((Nat.succ (Nat.succ 0)) + n31) = (Nat.succ ((Nat.succ 0) * n30)))) ∧ (∃ n31 : Nat, (n29 = ((n31 * (Nat.succ ((Nat.succ 0) * n30))) + (Nat.succ 0))))) ∧ ((∀ n31 : Nat, (∀ n32 : Nat, ((∃ n33 : Nat, (((Nat.succ n31) + n33) = n20)) → (((∃ n33 : Nat, (((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ n31) * n30)))) ∧ (∃ n33 : Nat, (n29 = ((n33 * (Nat.succ ((Nat.succ n31) * n30))) + n32)))) → ((∃ n33 : Nat, (((Nat.succ ((Nat.succ n31) * n32)) + n33) = (Nat.succ ((Nat.succ (Nat.succ n31)) * n30)))) ∧ (∃ n33 : Nat, (n29 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) + ((Nat.succ n31) * n32))))))))) ∧ ((∃ n31 : Nat, (((Nat.succ n27) + n31) = (Nat.succ ((Nat.succ n20) * n30)))) ∧ (∃ n31 : Nat, (n29 = ((n31 * (Nat.succ ((Nat.succ n20) * n30))) + n27)))))))) ∧ ((∃ n29 : Nat, (∃ n30 : Nat, (((∃ n31 : Nat, (((Nat.succ (Nat.succ 0)) + n31) = (Nat.succ ((Nat.succ 0) * n30)))) ∧ (∃ n31 : Nat, (n29 = ((n31 * (Nat.succ ((Nat.succ 0) * n30))) + (Nat.succ 0))))) ∧ ((∀ n31 : Nat, (∀ n32 : Nat, ((∃ n33 : Nat, (((Nat.succ n31) + n33) = n25)) → (((∃ n33 : Nat, (((Nat.succ n32) + n33) = (Nat.succ ((Nat.succ n31) * n30)))) ∧ (∃ n33 : Nat, (n29 = ((n33 * (Nat.succ ((Nat.succ n31) * n30))) + n32)))) → ((∃ n33 : Nat, (((Nat.succ ((Nat.succ n31) * n32)) + n33) = (Nat.succ ((Nat.succ (Nat.succ n31)) * n30)))) ∧ (∃ n33 : Nat, (n29 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n31)) * n30))) + ((Nat.succ n31) * n32))))))))) ∧ ((∃ n31 : Nat, (((Nat.succ n28) + n31) = (Nat.succ ((Nat.succ n25) * n30)))) ∧ (∃ n31 : Nat, (n29 = ((n31 * (Nat.succ ((Nat.succ n25) * n30))) + n28)))))))) ∧ (((n27 * n28) * n24) = n26))))))))))) ∧ (n22 = (n23 * n24)))))) ∧ ((∃ n23 : Nat, (((Nat.succ (n21 + n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + (n21 + n22))))))))))))))) → (n16 = (n17 + (n15 * n4))))))))) → (((∃ n15 : Nat, (((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ 0) * n1))) + n5)))) → (((∃ n15 : Nat, (((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n6)))) → (((∃ n15 : Nat, (((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n7)))) → (((∃ n15 : Nat, (((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n8)))) → (((∃ n15 : Nat, (((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n1))) + n9)))) → (((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ 0) * n3))) + n10)))) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3))) + n14)))) → ((((((0 + ((Nat.succ 0) * n5)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n6)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n7)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n8)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n9)) = ((((((0 + ((Nat.succ 0) * n10)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n11)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n12)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n13)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n14)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n4))))))))))))))))))))))))))))))) :=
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
