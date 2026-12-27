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
z
s 4
s 5
s 6
s 7
s 8
= 3 9
bot
imp 10 11
all 12
imp 13 11
v n2
s 15
+ 16 2
v n6
* 1 18
s 19
= 17 20
imp 21 11
all 22
imp 23 11
v n7
* 2 20
+ 26 15
= 25 27
imp 28 11
all 29
imp 30 11
imp 31 11
imp 24 32
imp 33 11
v n1
s 35
+ 36 2
v n4
* 1 38
s 39
= 37 40
imp 41 11
all 42
imp 43 11
v n5
* 2 40
+ 46 35
= 45 47
imp 48 11
all 49
imp 50 11
imp 51 11
imp 44 52
imp 53 11
* 35 2
= 55 4
+ 6 2
* 5 35
s 58
= 57 59
imp 60 11
all 61
imp 62 11
* 2 59
+ 64 5
= 15 65
imp 66 11
all 67
imp 68 11
imp 69 11
imp 63 70
imp 71 11
v n10
s 73
= 17 74
imp 75 11
all 76
imp 77 11
* 16 0
s 79
= 37 80
imp 81 11
all 82
imp 83 11
* 2 80
+ 85 35
= 38 86
imp 87 11
all 88
imp 89 11
imp 90 11
imp 84 91
imp 92 11
* 16 35
s 94
+ 95 2
s 16
* 97 0
s 98
= 96 99
imp 100 11
all 101
imp 102 11
* 2 99
+ 104 94
= 38 105
imp 106 11
all 107
imp 108 11
imp 109 11
imp 103 110
imp 111 11
imp 93 112
imp 78 113
all 114
all 115
s 45
+ 117 2
v n8
s 119
s 120
* 121 35
s 122
= 118 123
imp 124 11
all 125
imp 126 11
* 2 123
+ 128 45
= 15 129
imp 130 11
all 131
imp 132 11
imp 133 11
imp 127 134
imp 135 11
imp 136 11
imp 116 137
imp 138 11
imp 139 11
imp 72 140
imp 141 11
imp 142 11
all 143
imp 144 11
imp 145 11
all 146
imp 147 11
+ 5 2
= 149 59
imp 150 11
all 151
imp 152 11
+ 64 4
= 15 154
imp 155 11
all 156
imp 157 11
imp 158 11
imp 153 159
imp 160 11
s 38
+ 162 2
* 120 35
s 164
= 163 165
imp 166 11
all 167
imp 168 11
* 2 165
+ 170 38
= 15 171
imp 172 11
all 173
imp 174 11
imp 175 11
imp 169 176
imp 177 11
v n9
= 37 179
imp 180 11
all 181
imp 182 11
= 17 40
imp 184 11
all 185
imp 186 11
+ 46 15
= 45 188
imp 189 11
all 190
imp 191 11
imp 192 11
imp 187 193
imp 194 11
v n16
* 117 196
s 197
= 17 198
imp 199 11
all 200
imp 201 11
v n17
* 2 198
+ 204 15
= 203 205
imp 206 11
all 207
imp 208 11
imp 209 11
imp 202 210
imp 211 11
v n21
= 17 213
imp 214 11
all 215
imp 216 11
imp 217 113
all 218
all 219
s 18
+ 221 2
v n19
s 223
* 224 35
s 225
= 222 226
imp 227 11
all 228
imp 229 11
* 2 226
+ 231 18
= 15 232
imp 233 11
all 234
imp 235 11
imp 236 11
imp 230 237
imp 238 11
imp 239 11
imp 220 240
imp 241 11
imp 242 11
imp 72 243
imp 244 11
imp 245 11
all 246
imp 247 11
imp 248 11
all 249
imp 250 11
v n13
s 252
= 17 253
imp 254 11
all 255
imp 256 11
imp 257 113
all 258
all 259
v n11
s 261
s 262
* 263 35
s 264
= 118 265
imp 266 11
all 267
imp 268 11
* 2 265
+ 270 45
= 15 271
imp 272 11
all 273
imp 274 11
imp 275 11
imp 269 276
imp 277 11
imp 278 11
imp 260 279
imp 280 11
imp 281 11
imp 72 282
imp 283 11
imp 284 11
all 285
imp 286 11
imp 287 11
all 288
imp 289 11
= 15 4
= 35 4
imp 291 292
= 149 0
imp 294 11
all 295
imp 296 11
= 37 38
imp 298 11
all 299
imp 300 11
* 0 15
+ 302 2
= 303 38
imp 304 11
imp 301 305
imp 306 11
imp 307 11
all 308
imp 309 11
imp 297 310
imp 311 11
imp 293 312
imp 313 11
s 203
s 315
+ 316 2
= 317 179
imp 318 11
all 319
imp 320 11
= 2 4
imp 321 322
+ 179 2
= 324 315
imp 325 11
all 326
imp 327 11
v n12
+ 329 0
v n20
s 331
= 330 332
v n25
s 334
= 17 335
imp 336 11
all 337
imp 338 11
imp 339 113
all 340
all 341
v n23
s 343
s 344
* 345 35
s 346
= 118 347
imp 348 11
all 349
imp 350 11
* 2 347
+ 352 45
= 15 353
imp 354 11
all 355
imp 356 11
imp 357 11
imp 351 358
imp 359 11
imp 360 11
imp 342 361
imp 362 11
imp 363 11
imp 72 364
imp 365 11
imp 366 11
all 367
imp 368 11
imp 369 11
all 370
imp 371 11
= 17 203
imp 373 11
all 374
imp 375 11
imp 376 113
all 377
all 378
v n15
s 380
* 381 35
s 382
= 163 383
imp 384 11
all 385
imp 386 11
* 2 383
+ 388 38
= 15 389
imp 390 11
all 391
imp 392 11
imp 393 11
imp 387 394
imp 395 11
imp 396 11
imp 379 397
imp 398 11
imp 399 11
imp 72 400
imp 401 11
imp 402 11
all 403
imp 404 11
imp 405 11
all 406
imp 407 11
= 17 119
imp 409 11
all 410
imp 411 11
imp 412 113
all 413
all 414
* 221 35
s 416
= 3 417
imp 418 11
all 419
imp 420 11
* 2 417
+ 422 0
= 15 423
imp 424 11
all 425
imp 426 11
imp 427 11
imp 421 428
imp 429 11
imp 430 11
imp 415 431
imp 432 11
imp 433 11
imp 72 434
imp 435 11
imp 436 11
all 437
imp 438 11
imp 439 11
all 440
imp 441 11
* 55 38
= 443 15
imp 444 11
imp 442 445
imp 446 11
imp 447 11
imp 408 448
imp 449 11
imp 450 11
imp 372 451
imp 452 11
imp 453 11
imp 333 454
imp 455 11
imp 456 11
all 457
imp 458 11
imp 459 11
all 460
imp 461 11
imp 462 11
all 463
imp 464 11
imp 465 11
all 466
imp 467 11
imp 328 468
imp 469 11
imp 323 470
imp 471 11
= 38 55
imp 473 11
imp 472 474
imp 475 11
imp 476 11
imp 314 477
imp 478 11
imp 479 11
imp 290 480
imp 481 11
imp 482 11
imp 251 483
imp 484 11
imp 485 11
all 486
imp 487 11
imp 488 11
all 489
imp 490 11
imp 491 11
all 492
imp 493 11
imp 494 11
all 495
imp 496 11
* 2 35
= 15 498
imp 499 11
imp 497 500
imp 501 11
imp 502 11
imp 212 503
imp 504 11
imp 505 11
all 506
imp 507 11
imp 508 11
all 509
imp 510 11
+ 15 35
s 512
+ 513 2
s 1
* 515 38
s 516
= 514 517
imp 518 11
all 519
imp 520 11
* 2 517
+ 522 512
= 45 523
imp 524 11
all 525
imp 526 11
imp 527 11
imp 521 528
imp 529 11
imp 530 11
imp 511 531
imp 532 11
imp 533 11
imp 195 534
imp 535 11
imp 536 11
all 537
imp 538 11
imp 539 11
all 540
imp 541 11
imp 183 542
all 543
imp 544 11
imp 178 545
imp 546 11
imp 547 11
imp 161 548
imp 549 11
imp 550 11
all 551
imp 552 11
imp 553 11
all 554
imp 555 11
= 3 165
imp 557 11
all 558
imp 559 11
+ 170 0
= 15 561
imp 562 11
all 563
imp 564 11
imp 565 11
imp 560 566
imp 567 11
v n14
* 117 569
s 570
= 17 571
imp 572 11
all 573
imp 574 11
* 2 571
+ 576 15
= 380 577
imp 578 11
all 579
imp 580 11
imp 581 11
imp 575 582
imp 583 11
imp 584 503
imp 585 11
imp 586 11
all 587
imp 588 11
imp 589 11
all 590
imp 591 11
imp 592 531
imp 593 11
imp 594 11
imp 195 595
imp 596 11
imp 597 11
all 598
imp 599 11
imp 600 11
all 601
imp 602 11
imp 183 603
all 604
imp 605 11
imp 568 606
imp 607 11
imp 608 11
imp 161 609
imp 610 11
imp 611 11
all 612
imp 613 11
imp 614 11
all 615
imp 616 11
+ 38 35
+ 15 2
+ 0 619
= 618 620
imp 621 11
imp 617 622
imp 623 11
imp 624 11
imp 556 625
imp 626 11
imp 627 11
imp 148 628
imp 629 11
imp 630 11
all 631
imp 632 11
imp 633 11
all 634
imp 635 11
imp 636 11
all 637
imp 638 11
imp 639 11
imp 56 640
imp 641 11
imp 54 642
imp 34 643
imp 14 644
all 645
all 646
all 647
= 17 9
imp 649 11
all 650
imp 651 11
* 16 223
s 653
= 37 654
imp 655 11
all 656
imp 657 11
* 2 654
+ 659 35
= 331 660
imp 661 11
all 662
imp 663 11
imp 664 11
imp 658 665
imp 666 11
imp 652 113
all 668
all 669
s 25
+ 671 2
s 9
* 673 35
s 674
= 672 675
imp 676 11
all 677
imp 678 11
* 2 675
+ 680 25
= 15 681
imp 682 11
all 683
imp 684 11
imp 685 11
imp 679 686
imp 687 11
imp 688 11
imp 670 689
imp 690 11
imp 691 11
imp 72 692
imp 693 11
imp 694 11
all 695
imp 696 11
imp 697 11
all 698
imp 699 11
= 17 262
imp 701 11
all 702
imp 703 11
imp 704 113
all 705
all 706
s 179
s 708
* 709 35
s 710
= 222 711
imp 712 11
all 713
imp 714 11
* 2 711
+ 716 18
= 15 717
imp 718 11
all 719
imp 720 11
imp 721 11
imp 715 722
imp 723 11
imp 724 11
imp 707 725
imp 726 11
imp 727 11
imp 72 728
imp 729 11
imp 730 11
all 731
imp 732 11
imp 733 11
all 734
imp 735 11
= 0 4
imp 737 291
= 149 38
imp 739 11
all 740
imp 741 11
= 37 45
imp 743 11
all 744
imp 745 11
* 38 0
+ 747 2
= 748 45
imp 749 11
imp 746 750
imp 751 11
imp 752 11
all 753
imp 754 11
imp 742 755
imp 756 11
imp 738 757
imp 758 11
= 672 25
imp 760 11
all 761
imp 762 11
imp 763 292
+ 25 2
= 765 25
imp 766 11
all 767
imp 768 11
+ 73 0
= 770 73
= 17 380
imp 772 11
all 773
imp 774 11
imp 775 113
all 776
all 777
* 253 35
s 779
= 118 780
imp 781 11
all 782
imp 783 11
* 2 780
+ 785 45
= 15 786
imp 787 11
all 788
imp 789 11
imp 790 11
imp 784 791
imp 792 11
imp 793 11
imp 778 794
imp 795 11
imp 796 11
imp 72 797
imp 798 11
imp 799 11
all 800
imp 801 11
imp 802 11
all 803
imp 804 11
= 163 780
imp 806 11
all 807
imp 808 11
+ 785 38
= 15 810
imp 811 11
all 812
imp 813 11
imp 814 11
imp 809 815
imp 816 11
imp 817 11
imp 778 818
imp 819 11
imp 820 11
imp 72 821
imp 822 11
imp 823 11
all 824
imp 825 11
imp 826 11
all 827
imp 828 11
* 55 45
= 830 15
imp 831 11
imp 442 832
imp 833 11
imp 834 11
imp 829 835
imp 836 11
imp 837 11
imp 805 838
imp 839 11
imp 840 11
imp 771 841
imp 842 11
imp 843 11
all 844
imp 845 11
imp 846 11
all 847
imp 848 11
imp 849 11
all 850
imp 851 11
imp 852 11
all 853
imp 854 11
imp 769 855
imp 856 11
imp 764 857
imp 858 11
* 671 73
s 860
= 37 861
imp 862 11
all 863
imp 864 11
* 2 861
+ 866 35
= 261 867
imp 868 11
all 869
imp 870 11
imp 871 11
imp 865 872
imp 873 11
* 15 35
* 875 2
= 45 876
imp 877 11
imp 874 878
imp 879 11
imp 880 11
imp 859 881
imp 882 11
imp 883 11
imp 759 884
imp 885 11
imp 886 11
imp 736 887
imp 888 11
imp 889 11
imp 700 890
imp 891 11
imp 892 11
all 893
imp 894 11
imp 895 11
all 896
imp 897 11
imp 898 11
all 899
imp 900 11
imp 901 11
all 902
imp 903 11
imp 904 11
all 905
imp 906 11
imp 667 907
imp 652 908
all 909
all 910
* 16 203
s 912
= 37 913
imp 914 11
all 915
imp 916 11
v n18
* 2 913
+ 919 35
= 918 920
imp 921 11
all 922
imp 923 11
imp 924 11
imp 917 925
imp 926 11
* 671 119
s 928
= 37 929
imp 930 11
all 931
imp 932 11
* 2 929
+ 934 35
= 179 935
imp 936 11
all 937
imp 938 11
imp 939 11
imp 933 940
imp 941 11
imp 942 878
imp 943 11
imp 944 11
imp 859 945
imp 946 11
imp 947 11
imp 759 948
imp 949 11
imp 950 11
imp 736 951
imp 952 11
imp 953 11
imp 700 954
imp 955 11
imp 956 11
all 957
imp 958 11
imp 959 11
all 960
imp 961 11
imp 962 11
all 963
imp 964 11
imp 965 11
all 966
imp 967 11
imp 968 11
all 969
imp 970 11
imp 927 971
imp 652 972
all 973
all 974
s 213
+ 976 2
= 977 675
imp 978 11
all 979
imp 980 11
+ 680 213
= 15 982
imp 983 11
all 984
imp 985 11
imp 986 11
imp 981 987
imp 988 11
imp 989 11
imp 670 990
imp 991 11
imp 992 11
imp 72 993
imp 994 11
imp 995 11
all 996
imp 997 11
imp 998 11
all 999
imp 1000 11
+ 0 2
= 1002 9
imp 1003 11
all 1004
imp 1005 11
* 117 35
s 1007
= 163 1008
imp 1009 11
all 1010
imp 1011 11
* 2 1008
+ 1013 38
= 15 1014
imp 1015 11
all 1016
imp 1017 11
imp 1018 11
imp 1012 1019
imp 1020 11
= 37 18
imp 1022 11
all 1023
imp 1024 11
v n27
* 117 1026
s 1027
= 17 1028
imp 1029 11
all 1030
imp 1031 11
v n28
* 2 1028
+ 1034 15
= 1033 1035
imp 1036 11
all 1037
imp 1038 11
imp 1039 11
imp 1032 1040
imp 1041 11
+ 74 2
= 1043 45
imp 1044 11
all 1045
imp 1046 11
imp 1047 322
+ 45 2
= 1049 73
imp 1050 11
all 1051
imp 1052 11
+ 119 0
= 1054 252
= 17 918
imp 1056 11
all 1057
imp 1058 11
imp 1059 113
all 1060
all 1061
s 196
* 1063 35
s 1064
= 118 1065
imp 1066 11
all 1067
imp 1068 11
* 2 1065
+ 1070 45
= 15 1071
imp 1072 11
all 1073
imp 1074 11
imp 1075 11
imp 1069 1076
imp 1077 11
imp 1078 11
imp 1062 1079
imp 1080 11
imp 1081 11
imp 72 1082
imp 1083 11
imp 1084 11
all 1085
imp 1086 11
imp 1087 11
all 1088
imp 1089 11
= 17 252
imp 1091 11
all 1092
imp 1093 11
imp 1094 113
all 1095
all 1096
* 262 35
s 1098
= 163 1099
imp 1100 11
all 1101
imp 1102 11
* 2 1099
+ 1104 38
= 15 1105
imp 1106 11
all 1107
imp 1108 11
imp 1109 11
imp 1103 1110
imp 1111 11
imp 1112 11
imp 1097 1113
imp 1114 11
imp 1115 11
imp 72 1116
imp 1117 11
imp 1118 11
all 1119
imp 1120 11
imp 1121 11
all 1122
imp 1123 11
imp 1124 448
imp 1125 11
imp 1126 11
imp 1090 1127
imp 1128 11
imp 1129 11
imp 1055 1130
imp 1131 11
imp 1132 11
all 1133
imp 1134 11
imp 1135 11
all 1136
imp 1137 11
imp 1138 11
all 1139
imp 1140 11
imp 1141 11
all 1142
imp 1143 11
imp 1053 1144
imp 1145 11
imp 1048 1146
imp 1147 11
= 15 55
imp 1149 11
imp 1148 1150
imp 1151 11
imp 1152 11
imp 1042 1153
imp 1154 11
imp 1155 11
all 1156
imp 1157 11
imp 1158 11
all 1159
imp 1160 11
imp 1161 531
imp 1162 11
imp 1163 11
imp 195 1164
imp 1165 11
imp 1166 11
all 1167
imp 1168 11
imp 1169 11
all 1170
imp 1171 11
imp 1025 1172
all 1173
imp 1174 11
imp 1021 1175
imp 1176 11
imp 1177 11
imp 161 1178
imp 1179 11
imp 1180 11
all 1181
imp 1182 11
imp 1183 11
all 1184
imp 1185 11
= 3 1008
imp 1187 11
all 1188
imp 1189 11
+ 1013 0
= 15 1191
imp 1192 11
all 1193
imp 1194 11
imp 1195 11
imp 1190 1196
imp 1197 11
* 117 334
s 1199
= 17 1200
imp 1201 11
all 1202
imp 1203 11
v n26
* 2 1200
+ 1206 15
= 1205 1207
imp 1208 11
all 1209
imp 1210 11
imp 1211 11
imp 1204 1212
imp 1213 11
imp 1214 1153
imp 1215 11
imp 1216 11
all 1217
imp 1218 11
imp 1219 11
all 1220
imp 1221 11
imp 1222 531
imp 1223 11
imp 1224 11
imp 195 1225
imp 1226 11
imp 1227 11
all 1228
imp 1229 11
imp 1230 11
all 1231
imp 1232 11
imp 1025 1233
all 1234
imp 1235 11
imp 1198 1236
imp 1237 11
imp 1238 11
imp 161 1239
imp 1240 11
imp 1241 11
all 1242
imp 1243 11
imp 1244 11
all 1245
imp 1246 11
* 15 213
+ 2 1248
= 35 1249
imp 1247 1250
imp 1186 1251
imp 1006 1252
all 1253
all 1254
all 1255
imp 1256 11
imp 1001 1257
imp 1258 11
imp 1259 11
imp 975 1260
imp 1261 11
imp 1262 11
imp 911 1263
imp 1264 11
imp 1265 11
imp 648 1266
imp 1267 11
imp 1268 11
all 1269
imp 1270 11
imp 1271 11
all 1272
imp 1273 11
imp 1274 11
all 1275
imp 1276 11
imp 1277 11
all 1278
imp 1279 11
* 5 252
s 1281
= 1043 1282
imp 1283 11
all 1284
imp 1285 11
* 2 1282
+ 1287 73
= 569 1288
imp 1289 11
all 1290
imp 1291 11
imp 1292 11
imp 1286 1293
imp 1294 11
+ 708 2
* 6 252
s 1297
= 1296 1298
imp 1299 11
all 1300
imp 1301 11
* 2 1298
+ 1303 179
= 569 1304
imp 1305 11
all 1306
imp 1307 11
imp 1308 11
imp 1302 1309
imp 1310 11
+ 120 2
* 7 252
s 1313
= 1312 1314
imp 1315 11
all 1316
imp 1317 11
* 2 1314
+ 1319 119
= 569 1320
imp 1321 11
all 1322
imp 1323 11
imp 1324 11
imp 1318 1325
imp 1326 11
* 8 252
s 1328
= 672 1329
imp 1330 11
all 1331
imp 1332 11
* 2 1329
+ 1334 25
= 569 1335
imp 1336 11
all 1337
imp 1338 11
imp 1339 11
imp 1333 1340
imp 1341 11
* 9 252
s 1343
= 222 1344
imp 1345 11
all 1346
imp 1347 11
* 2 1344
+ 1349 18
= 569 1350
imp 1351 11
all 1352
imp 1353 11
imp 1354 11
imp 1348 1355
imp 1356 11
* 5 261
s 1358
= 118 1359
imp 1360 11
all 1361
imp 1362 11
* 2 1359
+ 1364 45
= 329 1365
imp 1366 11
all 1367
imp 1368 11
imp 1369 11
imp 1363 1370
imp 1371 11
* 6 261
s 1373
= 163 1374
imp 1375 11
all 1376
imp 1377 11
* 2 1374
+ 1379 38
= 329 1380
imp 1381 11
all 1382
imp 1383 11
imp 1384 11
imp 1378 1385
imp 1386 11
* 7 261
s 1388
= 3 1389
imp 1390 11
all 1391
imp 1392 11
* 2 1389
+ 1394 0
= 329 1395
imp 1396 11
all 1397
imp 1398 11
imp 1399 11
imp 1393 1400
imp 1401 11
* 8 261
s 1403
= 17 1404
imp 1405 11
all 1406
imp 1407 11
* 2 1404
+ 1409 15
= 329 1410
imp 1411 11
all 1412
imp 1413 11
imp 1414 11
imp 1408 1415
imp 1416 11
* 9 261
s 1418
= 37 1419
imp 1420 11
all 1421
imp 1422 11
* 2 1419
+ 1424 35
= 329 1425
imp 1426 11
all 1427
imp 1428 11
imp 1429 11
imp 1423 1430
imp 1431 11
+ 38 569
= 179 1433
* 6 119
* 6 0
+ 1436 569
= 1435 1437
* 673 25
* 673 15
+ 1440 569
= 1439 1441
= 18 35
s 673
s 1444
s 1445
s 1446
s 1447
s 1448
s 1449
s 1450
s 1451
s 1452
s 1453
s 1454
s 1455
s 1456
s 1457
s 1458
s 1459
s 1460
s 1461
s 1462
s 1463
s 1464
s 1465
s 1466
* 1467 45
+ 1468 569
* 1467 2
= 1469 1470
imp 1471 11
imp 1443 1472
imp 1473 11
imp 1474 11
imp 1442 1475
imp 1476 11
imp 1477 11
imp 1438 1478
imp 1479 11
imp 1480 11
imp 1434 1481
imp 1482 11
imp 1483 11
imp 1432 1484
imp 1485 11
imp 1486 11
imp 1417 1487
imp 1488 11
imp 1489 11
imp 1402 1490
imp 1491 11
imp 1492 11
imp 1387 1493
imp 1494 11
imp 1495 11
imp 1372 1496
imp 1497 11
imp 1498 11
imp 1357 1499
imp 1500 11
imp 1501 11
imp 1342 1502
imp 1503 11
imp 1504 11
imp 1327 1505
imp 1506 11
imp 1507 11
imp 1311 1508
imp 1509 11
imp 1510 11
imp 1295 1511
imp 1512 11
imp 1513 11
imp 1280 1514
imp 1515 11
imp 1516 11
all 1517
imp 1518 11
imp 1519 11
all 1520
imp 1521 11
imp 1522 11
all 1523
imp 1524 11
imp 1525 11
all 1526
imp 1527 11
imp 1528 11
all 1529
imp 1530 11
imp 1531 11
all 1532
imp 1533 11
imp 1534 11
all 1535
imp 1536 11
imp 1537 11
all 1538
imp 1539 11
imp 1540 11
all 1541
imp 1542 11
imp 1543 11
all 1544
imp 1545 11
imp 1546 11
all 1547
imp 1548 11
imp 1549 11
all 1550
imp 1551 11
imp 1552 11
all 1553
imp 1554 11
imp 1555 11
all 1556
imp 1557 11
imp 1558 11
all 1559
imp 1560 11
= 17 45
imp 1562 11
all 1563
imp 1564 11
* 162 73
s 1566
= 17 1567
imp 1568 11
all 1569
imp 1570 11
* 2 1567
+ 1572 15
= 261 1573
imp 1574 11
all 1575
imp 1576 11
imp 1577 11
imp 1571 1578
imp 1579 11
* 162 119
s 1581
= 37 1582
imp 1583 11
all 1584
imp 1585 11
* 2 1582
+ 1587 35
= 179 1588
imp 1589 11
all 1590
imp 1591 11
imp 1592 11
imp 1586 1593
imp 1594 11
+ 2 2
= 38 1596
imp 1597 11
all 1598
imp 1599 11
= 15 35
imp 1600 1601
imp 1600 11
= 15 2
imp 1603 1604
imp 1605 11
imp 1602 1606
imp 1607 11
imp 1608 11
imp 1595 1609
imp 1610 11
imp 1611 11
imp 1580 1612
imp 1613 11
imp 1614 11
all 1615
imp 1616 11
imp 1617 11
all 1618
imp 1619 11
imp 93 1620
imp 1565 1621
all 1622
all 1623
imp 1624 11
all 1625
imp 1626 11
imp 1627 11
all 1628
imp 1629 11
all 1630
all 1631
all 1632
all 1633
all 1634
* 16 179
s 1636
= 37 1637
imp 1638 11
all 1639
imp 1640 11
* 2 1637
+ 1642 35
= 73 1643
imp 1644 11
all 1645
imp 1646 11
imp 1647 11
imp 1641 1648
imp 1649 11
* 162 380
s 1651
= 17 1652
imp 1653 11
all 1654
imp 1655 11
* 2 1652
+ 1657 15
= 196 1658
imp 1659 11
all 1660
imp 1661 11
imp 1662 11
imp 1656 1663
imp 1664 11
* 162 252
s 1666
= 37 1667
imp 1668 11
all 1669
imp 1670 11
* 2 1667
+ 1672 35
= 569 1673
imp 1674 11
all 1675
imp 1676 11
imp 1677 11
imp 1671 1678
imp 1679 11
imp 1680 1609
imp 1681 11
imp 1682 11
imp 1665 1683
imp 1684 11
imp 1685 11
all 1686
imp 1687 11
imp 1688 11
all 1689
imp 1690 11
imp 1650 1691
imp 652 1692
all 1693
all 1694
* 16 25
s 1696
= 37 1697
imp 1698 11
all 1699
imp 1700 11
* 2 1697
+ 1702 35
= 119 1703
imp 1704 11
all 1705
imp 1706 11
imp 1707 11
imp 1701 1708
imp 1709 11
= 17 1667
imp 1711 11
all 1712
imp 1713 11
+ 1672 15
= 569 1715
imp 1716 11
all 1717
imp 1718 11
imp 1719 11
imp 1714 1720
imp 1721 11
= 37 1652
imp 1723 11
all 1724
imp 1725 11
+ 1657 35
= 196 1727
imp 1728 11
all 1729
imp 1730 11
imp 1731 11
imp 1726 1732
imp 1733 11
imp 1734 1609
imp 1735 11
imp 1736 11
imp 1722 1737
imp 1738 11
imp 1739 11
all 1740
imp 1741 11
imp 1742 11
all 1743
imp 1744 11
imp 1710 1745
imp 652 1746
all 1747
all 1748
= 163 1359
imp 1750 11
all 1751
imp 1752 11
+ 1364 38
= 329 1754
imp 1755 11
all 1756
imp 1757 11
imp 1758 11
imp 1753 1759
imp 1760 11
* 5 179
s 1762
= 3 1763
imp 1764 11
all 1765
imp 1766 11
* 2 1763
+ 1768 0
= 73 1769
imp 1770 11
all 1771
imp 1772 11
imp 1773 11
imp 1767 1774
imp 1775 11
* 5 25
s 1777
= 17 1778
imp 1779 11
all 1780
imp 1781 11
* 2 1778
+ 1783 15
= 119 1784
imp 1785 11
all 1786
imp 1787 11
imp 1788 11
imp 1782 1789
imp 1790 11
* 5 45
s 1792
= 37 1793
imp 1794 11
all 1795
imp 1796 11
* 2 1793
+ 1798 35
= 18 1799
imp 1800 11
all 1801
imp 1802 11
imp 1803 11
imp 1797 1804
imp 1805 11
+ 15 329
= 0 1807
+ 2 329
= 35 1809
imp 1808 1810
imp 1806 1811
imp 1791 1812
imp 1776 1813
imp 1761 1814
imp 1749 1815
imp 1695 1816
all 1817
all 1818
all 1819
all 1820
all 1821
all 1822
all 1823
all 1824
all 1825
all 1826
all 1827
all 1828
all 1829
* 6 179
s 1831
= 3 1832
imp 1833 11
all 1834
imp 1835 11
* 2 1832
+ 1837 0
= 73 1838
imp 1839 11
all 1840
imp 1841 11
imp 1842 11
imp 1836 1843
imp 1844 11
* 6 25
s 1846
= 17 1847
imp 1848 11
all 1849
imp 1850 11
* 2 1847
+ 1852 15
= 119 1853
imp 1854 11
all 1855
imp 1856 11
imp 1857 11
imp 1851 1858
imp 1859 11
* 6 45
s 1861
= 37 1862
imp 1863 11
all 1864
imp 1865 11
* 2 1862
+ 1867 35
= 18 1868
imp 1869 11
all 1870
imp 1871 11
imp 1872 11
imp 1866 1873
imp 1874 11
* 6 15
+ 1876 329
= 1436 1877
* 6 35
+ 1879 329
* 6 2
= 1880 1881
imp 1878 1882
imp 1875 1883
imp 1860 1884
imp 1845 1885
imp 1387 1886
imp 1749 1887
imp 1695 1888
all 1889
all 1890
all 1891
all 1892
all 1893
all 1894
all 1895
all 1896
all 1897
all 1898
all 1899
all 1900
all 1901
= 163 1389
imp 1903 11
all 1904
imp 1905 11
+ 1394 38
= 329 1907
imp 1908 11
all 1909
imp 1910 11
imp 1911 11
imp 1906 1912
imp 1913 11
* 7 179
s 1915
= 3 1916
imp 1917 11
all 1918
imp 1919 11
* 2 1916
+ 1921 0
= 73 1922
imp 1923 11
all 1924
imp 1925 11
imp 1926 11
imp 1920 1927
imp 1928 11
* 7 25
s 1930
= 17 1931
imp 1932 11
all 1933
imp 1934 11
* 2 1931
+ 1936 15
= 119 1937
imp 1938 11
all 1939
imp 1940 11
imp 1941 11
imp 1935 1942
imp 1943 11
* 7 45
s 1945
= 37 1946
imp 1947 11
all 1948
imp 1949 11
* 2 1946
+ 1951 35
= 18 1952
imp 1953 11
all 1954
imp 1955 11
imp 1956 11
imp 1950 1957
imp 1958 11
* 673 0
+ 1440 329
= 1960 1961
* 673 2
+ 1963 329
= 674 1964
imp 1962 1965
imp 1959 1966
imp 1944 1967
imp 1929 1968
imp 1914 1969
imp 1749 1970
imp 1695 1971
all 1972
all 1973
all 1974
all 1975
all 1976
all 1977
all 1978
all 1979
all 1980
all 1981
all 1982
all 1983
all 1984
* 16 261
s 1986
= 37 1987
imp 1988 11
all 1989
imp 1990 11
* 2 1987
+ 1992 35
= 329 1993
imp 1994 11
all 1995
imp 1996 11
imp 1997 11
imp 1991 1998
imp 1999 11
* 162 203
s 2001
= 17 2002
imp 2003 11
all 2004
imp 2005 11
* 2 2002
+ 2007 15
= 918 2008
imp 2009 11
all 2010
imp 2011 11
imp 2012 11
imp 2006 2013
imp 2014 11
imp 2015 1737
imp 2016 11
imp 2017 11
all 2018
imp 2019 11
imp 2020 11
all 2021
imp 2022 11
imp 2000 2023
imp 652 2024
all 2025
all 2026
= 37 2002
imp 2028 11
all 2029
imp 2030 11
+ 2007 35
= 918 2032
imp 2033 11
all 2034
imp 2035 11
imp 2036 11
imp 2031 2037
imp 2038 11
imp 2039 1609
imp 2040 11
imp 2041 11
imp 1665 2042
imp 2043 11
imp 2044 11
all 2045
imp 2046 11
imp 2047 11
all 2048
imp 2049 11
imp 1650 2050
imp 652 2051
all 2052
all 2053
= 222 1763
imp 2055 11
all 2056
imp 2057 11
+ 1768 18
= 73 2059
imp 2060 11
all 2061
imp 2062 11
imp 2063 11
imp 2058 2064
imp 2065 11
= 118 1832
imp 2067 11
all 2068
imp 2069 11
+ 1837 45
= 73 2071
imp 2072 11
all 2073
imp 2074 11
imp 2075 11
imp 2070 2076
imp 2077 11
= 163 1916
imp 2079 11
all 2080
imp 2081 11
+ 1921 38
= 73 2083
imp 2084 11
all 2085
imp 2086 11
imp 2087 11
imp 2082 2088
imp 2089 11
= 3 1778
imp 2091 11
all 2092
imp 2093 11
+ 1783 0
= 119 2095
imp 2096 11
all 2097
imp 2098 11
imp 2099 11
imp 2094 2100
imp 2101 11
= 37 1931
imp 2103 11
all 2104
imp 2105 11
+ 1936 35
= 119 2107
imp 2108 11
all 2109
imp 2110 11
imp 2111 11
imp 2106 2112
imp 2113 11
+ 15 569
= 45 2115
* 6 38
+ 2117 569
= 2118 1879
+ 1963 569
= 1960 2120
imp 2121 11
imp 2119 2122
imp 2123 11
imp 2124 11
imp 2116 2125
imp 2126 11
imp 2127 11
imp 2114 2128
imp 2129 11
imp 2130 11
imp 1860 2131
imp 2132 11
imp 2133 11
imp 2102 2134
imp 2135 11
imp 2136 11
imp 2090 2137
imp 2138 11
imp 2139 11
imp 2078 2140
imp 2141 11
imp 2142 11
imp 2066 2143
imp 2144 11
imp 2145 11
imp 2054 2146
imp 2147 11
imp 2148 11
imp 2027 2149
imp 2150 11
imp 2151 11
imp 1280 2152
imp 2153 11
imp 2154 11
all 2155
imp 2156 11
imp 2157 11
all 2158
imp 2159 11
imp 2160 11
all 2161
imp 2162 11
imp 2163 11
all 2164
imp 2165 11
imp 2166 11
all 2167
imp 2168 11
imp 2169 11
all 2170
imp 2171 11
imp 2172 11
all 2173
imp 2174 11
imp 2175 11
all 2176
imp 2177 11
imp 2178 11
all 2179
imp 2180 11
imp 2181 11
all 2182
imp 2183 11
imp 2184 11
all 2185
imp 2186 11
imp 2187 11
all 2188
imp 2189 11
imp 2190 11
all 2191
imp 2192 11
imp 2193 11
all 2194
imp 2195 11
imp 2196 11
all 2197
imp 2198 11
imp 1985 2199
imp 1902 2200
imp 1830 2201
imp 1635 2202
imp 1561 2203"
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
s 39
s 117
s 118
s 119
= 116 120
imp 121 77
all 122
imp 123 77
v n6
* 115 125
s 126
= 87 127
imp 128 77
all 129
imp 130 77
v n7
* 1 127
+ 133 17
= 132 134
imp 135 77
all 136
imp 137 77
imp 138 77
imp 131 139
imp 140 77
v n4
* 115 142
s 143
= 7 144
imp 145 77
all 146
imp 147 77
v n5
* 1 144
+ 150 5
= 149 151
imp 152 77
all 153
imp 154 77
imp 155 77
imp 148 156
imp 157 77
= 47 0
+ 117 1
* 39 5
s 161
= 160 162
imp 163 77
all 164
imp 165 77
* 1 162
+ 167 39
= 17 168
imp 169 77
all 170
imp 171 77
imp 172 77
imp 166 173
imp 174 77
v n10
s 176
= 87 177
imp 178 77
all 179
imp 180 77
* 86 114
s 182
= 7 183
imp 184 77
all 185
imp 186 77
* 1 183
+ 188 5
= 142 189
imp 190 77
all 191
imp 192 77
imp 193 77
imp 187 194
imp 195 77
* 86 5
s 197
+ 198 1
s 86
* 200 114
s 201
= 199 202
imp 203 77
all 204
imp 205 77
* 1 202
+ 207 197
= 142 208
imp 209 77
all 210
imp 211 77
imp 212 77
imp 206 213
imp 214 77
imp 196 215
imp 181 216
all 217
all 218
s 149
+ 220 1
v n8
s 222
s 223
* 224 5
s 225
= 221 226
imp 227 77
all 228
imp 229 77
* 1 226
+ 231 149
= 17 232
imp 233 77
all 234
imp 235 77
imp 236 77
imp 230 237
imp 238 77
imp 239 77
imp 219 240
imp 241 77
imp 242 77
imp 175 243
imp 244 77
imp 245 77
all 246
imp 247 77
imp 248 77
all 249
imp 250 77
+ 39 1
= 252 162
imp 253 77
all 254
imp 255 77
+ 167 0
= 17 257
imp 258 77
all 259
imp 260 77
imp 261 77
imp 256 262
imp 263 77
s 142
+ 265 1
* 223 5
s 267
= 266 268
imp 269 77
all 270
imp 271 77
* 1 268
+ 273 142
= 17 274
imp 275 77
all 276
imp 277 77
imp 278 77
imp 272 279
imp 280 77
v n9
= 7 282
imp 283 77
all 284
imp 285 77
= 87 144
imp 287 77
all 288
imp 289 77
+ 150 17
= 149 291
imp 292 77
all 293
imp 294 77
imp 295 77
imp 290 296
imp 297 77
v n16
* 220 299
s 300
= 87 301
imp 302 77
all 303
imp 304 77
v n17
* 1 301
+ 307 17
= 306 308
imp 309 77
all 310
imp 311 77
imp 312 77
imp 305 313
imp 314 77
v n21
= 87 316
imp 317 77
all 318
imp 319 77
imp 320 216
all 321
all 322
s 125
+ 324 1
v n19
s 326
* 327 5
s 328
= 325 329
imp 330 77
all 331
imp 332 77
* 1 329
+ 334 125
= 17 335
imp 336 77
all 337
imp 338 77
imp 339 77
imp 333 340
imp 341 77
imp 342 77
imp 323 343
imp 344 77
imp 345 77
imp 175 346
imp 347 77
imp 348 77
all 349
imp 350 77
imp 351 77
all 352
imp 353 77
v n13
s 355
= 87 356
imp 357 77
all 358
imp 359 77
imp 360 216
all 361
all 362
v n11
s 364
s 365
* 366 5
s 367
= 221 368
imp 369 77
all 370
imp 371 77
* 1 368
+ 373 149
= 17 374
imp 375 77
all 376
imp 377 77
imp 378 77
imp 372 379
imp 380 77
imp 381 77
imp 363 382
imp 383 77
imp 384 77
imp 175 385
imp 386 77
imp 387 77
all 388
imp 389 77
imp 390 77
all 391
imp 392 77
= 17 0
= 5 0
imp 394 395
= 252 114
imp 397 77
all 398
imp 399 77
= 7 142
imp 401 77
all 402
imp 403 77
* 114 17
+ 405 1
= 406 142
imp 407 77
imp 404 408
imp 409 77
imp 410 77
all 411
imp 412 77
imp 400 413
imp 414 77
imp 396 415
imp 416 77
s 306
s 418
+ 419 1
= 420 282
imp 421 77
all 422
imp 423 77
imp 424 95
+ 282 1
= 426 418
imp 427 77
all 428
imp 429 77
v n12
+ 431 114
v n20
s 433
= 432 434
v n25
s 436
= 87 437
imp 438 77
all 439
imp 440 77
imp 441 216
all 442
all 443
v n23
s 445
s 446
* 447 5
s 448
= 221 449
imp 450 77
all 451
imp 452 77
* 1 449
+ 454 149
= 17 455
imp 456 77
all 457
imp 458 77
imp 459 77
imp 453 460
imp 461 77
imp 462 77
imp 444 463
imp 464 77
imp 465 77
imp 175 466
imp 467 77
imp 468 77
all 469
imp 470 77
imp 471 77
all 472
imp 473 77
= 87 306
imp 475 77
all 476
imp 477 77
imp 478 216
all 479
all 480
v n15
s 482
* 483 5
s 484
= 266 485
imp 486 77
all 487
imp 488 77
* 1 485
+ 490 142
= 17 491
imp 492 77
all 493
imp 494 77
imp 495 77
imp 489 496
imp 497 77
imp 498 77
imp 481 499
imp 500 77
imp 501 77
imp 175 502
imp 503 77
imp 504 77
all 505
imp 506 77
imp 507 77
all 508
imp 509 77
= 87 222
imp 511 77
all 512
imp 513 77
imp 514 216
all 515
all 516
* 324 5
s 518
= 116 519
imp 520 77
all 521
imp 522 77
* 1 519
+ 524 114
= 17 525
imp 526 77
all 527
imp 528 77
imp 529 77
imp 523 530
imp 531 77
imp 532 77
imp 517 533
imp 534 77
imp 535 77
imp 175 536
imp 537 77
imp 538 77
all 539
imp 540 77
imp 541 77
all 542
imp 543 77
* 47 142
= 545 17
imp 546 77
imp 544 547
imp 548 77
imp 549 77
imp 510 550
imp 551 77
imp 552 77
imp 474 553
imp 554 77
imp 555 77
imp 435 556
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
imp 567 77
all 568
imp 569 77
imp 430 570
imp 571 77
imp 425 572
imp 573 77
= 142 47
imp 575 77
imp 574 576
imp 577 77
imp 578 77
imp 417 579
imp 580 77
imp 581 77
imp 393 582
imp 583 77
imp 584 77
imp 354 585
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
imp 596 77
all 597
imp 598 77
= 17 52
imp 600 77
imp 599 601
imp 602 77
imp 603 77
imp 315 604
imp 605 77
imp 606 77
all 607
imp 608 77
imp 609 77
all 610
imp 611 77
s 18
+ 613 1
s 115
* 615 142
s 616
= 614 617
imp 618 77
all 619
imp 620 77
* 1 617
+ 622 18
= 149 623
imp 624 77
all 625
imp 626 77
imp 627 77
imp 621 628
imp 629 77
imp 630 77
imp 612 631
imp 632 77
imp 633 77
imp 298 634
imp 635 77
imp 636 77
all 637
imp 638 77
imp 639 77
all 640
imp 641 77
imp 286 642
all 643
imp 644 77
imp 281 645
imp 646 77
imp 647 77
imp 264 648
imp 649 77
imp 650 77
all 651
imp 652 77
imp 653 77
all 654
imp 655 77
= 116 268
imp 657 77
all 658
imp 659 77
+ 273 114
= 17 661
imp 662 77
all 663
imp 664 77
imp 665 77
imp 660 666
imp 667 77
v n14
* 220 669
s 670
= 87 671
imp 672 77
all 673
imp 674 77
* 1 671
+ 676 17
= 482 677
imp 678 77
all 679
imp 680 77
imp 681 77
imp 675 682
imp 683 77
imp 684 604
imp 685 77
imp 686 77
all 687
imp 688 77
imp 689 77
all 690
imp 691 77
imp 692 631
imp 693 77
imp 694 77
imp 298 695
imp 696 77
imp 697 77
all 698
imp 699 77
imp 700 77
all 701
imp 702 77
imp 286 703
all 704
imp 705 77
imp 668 706
imp 707 77
imp 708 77
imp 264 709
imp 710 77
imp 711 77
all 712
imp 713 77
imp 714 77
all 715
imp 716 77
+ 142 5
+ 114 25
= 718 719
imp 720 77
imp 717 721
imp 722 77
imp 723 77
imp 656 724
imp 725 77
imp 726 77
imp 251 727
imp 728 77
imp 729 77
all 730
imp 731 77
imp 732 77
all 733
imp 734 77
imp 735 77
all 736
imp 737 77
imp 738 77
imp 159 739
imp 740 77
imp 158 741
imp 141 742
imp 124 743
all 744
all 745
all 746
= 87 120
imp 748 77
all 749
imp 750 77
* 86 326
s 752
= 7 753
imp 754 77
all 755
imp 756 77
* 1 753
+ 758 5
= 433 759
imp 760 77
all 761
imp 762 77
imp 763 77
imp 757 764
imp 765 77
imp 751 216
all 767
all 768
s 132
+ 770 1
s 120
* 772 5
s 773
= 771 774
imp 775 77
all 776
imp 777 77
* 1 774
+ 779 132
= 17 780
imp 781 77
all 782
imp 783 77
imp 784 77
imp 778 785
imp 786 77
imp 787 77
imp 769 788
imp 789 77
imp 790 77
imp 175 791
imp 792 77
imp 793 77
all 794
imp 795 77
imp 796 77
all 797
imp 798 77
= 87 365
imp 800 77
all 801
imp 802 77
imp 803 216
all 804
all 805
s 282
s 807
* 808 5
s 809
= 325 810
imp 811 77
all 812
imp 813 77
* 1 810
+ 815 125
= 17 816
imp 817 77
all 818
imp 819 77
imp 820 77
imp 814 821
imp 822 77
imp 823 77
imp 806 824
imp 825 77
imp 826 77
imp 175 827
imp 828 77
imp 829 77
all 830
imp 831 77
imp 832 77
all 833
imp 834 77
= 114 0
imp 836 394
= 252 142
imp 838 77
all 839
imp 840 77
= 7 149
imp 842 77
all 843
imp 844 77
* 142 114
+ 846 1
= 847 149
imp 848 77
imp 845 849
imp 850 77
imp 851 77
all 852
imp 853 77
imp 841 854
imp 855 77
imp 837 856
imp 857 77
= 771 132
imp 859 77
all 860
imp 861 77
imp 862 395
+ 132 1
= 864 132
imp 865 77
all 866
imp 867 77
+ 176 114
= 869 176
= 87 482
imp 871 77
all 872
imp 873 77
imp 874 216
all 875
all 876
* 356 5
s 878
= 221 879
imp 880 77
all 881
imp 882 77
* 1 879
+ 884 149
= 17 885
imp 886 77
all 887
imp 888 77
imp 889 77
imp 883 890
imp 891 77
imp 892 77
imp 877 893
imp 894 77
imp 895 77
imp 175 896
imp 897 77
imp 898 77
all 899
imp 900 77
imp 901 77
all 902
imp 903 77
= 266 879
imp 905 77
all 906
imp 907 77
+ 884 142
= 17 909
imp 910 77
all 911
imp 912 77
imp 913 77
imp 908 914
imp 915 77
imp 916 77
imp 877 917
imp 918 77
imp 919 77
imp 175 920
imp 921 77
imp 922 77
all 923
imp 924 77
imp 925 77
all 926
imp 927 77
* 47 149
= 929 17
imp 930 77
imp 544 931
imp 932 77
imp 933 77
imp 928 934
imp 935 77
imp 936 77
imp 904 937
imp 938 77
imp 939 77
imp 870 940
imp 941 77
imp 942 77
all 943
imp 944 77
imp 945 77
all 946
imp 947 77
imp 948 77
all 949
imp 950 77
imp 951 77
all 952
imp 953 77
imp 868 954
imp 955 77
imp 863 956
imp 957 77
* 770 176
s 959
= 7 960
imp 961 77
all 962
imp 963 77
* 1 960
+ 965 5
= 364 966
imp 967 77
all 968
imp 969 77
imp 970 77
imp 964 971
imp 972 77
= 149 70
imp 974 77
imp 973 975
imp 976 77
imp 977 77
imp 958 978
imp 979 77
imp 980 77
imp 858 981
imp 982 77
imp 983 77
imp 835 984
imp 985 77
imp 986 77
imp 799 987
imp 988 77
imp 989 77
all 990
imp 991 77
imp 992 77
all 993
imp 994 77
imp 995 77
all 996
imp 997 77
imp 998 77
all 999
imp 1000 77
imp 1001 77
all 1002
imp 1003 77
imp 766 1004
imp 751 1005
all 1006
all 1007
* 86 306
s 1009
= 7 1010
imp 1011 77
all 1012
imp 1013 77
v n18
* 1 1010
+ 1016 5
= 1015 1017
imp 1018 77
all 1019
imp 1020 77
imp 1021 77
imp 1014 1022
imp 1023 77
* 770 222
s 1025
= 7 1026
imp 1027 77
all 1028
imp 1029 77
* 1 1026
+ 1031 5
= 282 1032
imp 1033 77
all 1034
imp 1035 77
imp 1036 77
imp 1030 1037
imp 1038 77
imp 1039 975
imp 1040 77
imp 1041 77
imp 958 1042
imp 1043 77
imp 1044 77
imp 858 1045
imp 1046 77
imp 1047 77
imp 835 1048
imp 1049 77
imp 1050 77
imp 799 1051
imp 1052 77
imp 1053 77
all 1054
imp 1055 77
imp 1056 77
all 1057
imp 1058 77
imp 1059 77
all 1060
imp 1061 77
imp 1062 77
all 1063
imp 1064 77
imp 1065 77
all 1066
imp 1067 77
imp 1024 1068
imp 751 1069
all 1070
all 1071
s 316
+ 1073 1
= 1074 774
imp 1075 77
all 1076
imp 1077 77
+ 779 316
= 17 1079
imp 1080 77
all 1081
imp 1082 77
imp 1083 77
imp 1078 1084
imp 1085 77
imp 1086 77
imp 769 1087
imp 1088 77
imp 1089 77
imp 175 1090
imp 1091 77
imp 1092 77
all 1093
imp 1094 77
imp 1095 77
all 1096
imp 1097 77
+ 114 1
= 1099 120
imp 1100 77
all 1101
imp 1102 77
* 220 5
s 1104
= 266 1105
imp 1106 77
all 1107
imp 1108 77
* 1 1105
+ 1110 142
= 17 1111
imp 1112 77
all 1113
imp 1114 77
imp 1115 77
imp 1109 1116
imp 1117 77
= 7 125
imp 1119 77
all 1120
imp 1121 77
v n27
* 220 1123
s 1124
= 87 1125
imp 1126 77
all 1127
imp 1128 77
v n28
* 1 1125
+ 1131 17
= 1130 1132
imp 1133 77
all 1134
imp 1135 77
imp 1136 77
imp 1129 1137
imp 1138 77
+ 177 1
= 1140 149
imp 1141 77
all 1142
imp 1143 77
imp 1144 95
+ 149 1
= 1146 176
imp 1147 77
all 1148
imp 1149 77
+ 222 114
= 1151 355
= 87 1015
imp 1153 77
all 1154
imp 1155 77
imp 1156 216
all 1157
all 1158
s 299
* 1160 5
s 1161
= 221 1162
imp 1163 77
all 1164
imp 1165 77
* 1 1162
+ 1167 149
= 17 1168
imp 1169 77
all 1170
imp 1171 77
imp 1172 77
imp 1166 1173
imp 1174 77
imp 1175 77
imp 1159 1176
imp 1177 77
imp 1178 77
imp 175 1179
imp 1180 77
imp 1181 77
all 1182
imp 1183 77
imp 1184 77
all 1185
imp 1186 77
= 87 355
imp 1188 77
all 1189
imp 1190 77
imp 1191 216
all 1192
all 1193
* 365 5
s 1195
= 266 1196
imp 1197 77
all 1198
imp 1199 77
* 1 1196
+ 1201 142
= 17 1202
imp 1203 77
all 1204
imp 1205 77
imp 1206 77
imp 1200 1207
imp 1208 77
imp 1209 77
imp 1194 1210
imp 1211 77
imp 1212 77
imp 175 1213
imp 1214 77
imp 1215 77
all 1216
imp 1217 77
imp 1218 77
all 1219
imp 1220 77
imp 1221 550
imp 1222 77
imp 1223 77
imp 1187 1224
imp 1225 77
imp 1226 77
imp 1152 1227
imp 1228 77
imp 1229 77
all 1230
imp 1231 77
imp 1232 77
all 1233
imp 1234 77
imp 1235 77
all 1236
imp 1237 77
imp 1238 77
all 1239
imp 1240 77
imp 1150 1241
imp 1242 77
imp 1145 1243
imp 1244 77
= 17 47
imp 1246 77
imp 1245 1247
imp 1248 77
imp 1249 77
imp 1139 1250
imp 1251 77
imp 1252 77
all 1253
imp 1254 77
imp 1255 77
all 1256
imp 1257 77
imp 1258 631
imp 1259 77
imp 1260 77
imp 298 1261
imp 1262 77
imp 1263 77
all 1264
imp 1265 77
imp 1266 77
all 1267
imp 1268 77
imp 1122 1269
all 1270
imp 1271 77
imp 1118 1272
imp 1273 77
imp 1274 77
imp 264 1275
imp 1276 77
imp 1277 77
all 1278
imp 1279 77
imp 1280 77
all 1281
imp 1282 77
= 116 1105
imp 1284 77
all 1285
imp 1286 77
+ 1110 114
= 17 1288
imp 1289 77
all 1290
imp 1291 77
imp 1292 77
imp 1287 1293
imp 1294 77
* 220 436
s 1296
= 87 1297
imp 1298 77
all 1299
imp 1300 77
v n26
* 1 1297
+ 1303 17
= 1302 1304
imp 1305 77
all 1306
imp 1307 77
imp 1308 77
imp 1301 1309
imp 1310 77
imp 1311 1250
imp 1312 77
imp 1313 77
all 1314
imp 1315 77
imp 1316 77
all 1317
imp 1318 77
imp 1319 631
imp 1320 77
imp 1321 77
imp 298 1322
imp 1323 77
imp 1324 77
all 1325
imp 1326 77
imp 1327 77
all 1328
imp 1329 77
imp 1122 1330
all 1331
imp 1332 77
imp 1295 1333
imp 1334 77
imp 1335 77
imp 264 1336
imp 1337 77
imp 1338 77
all 1339
imp 1340 77
imp 1341 77
all 1342
imp 1343 77
* 17 316
+ 1 1345
= 5 1346
imp 1344 1347
imp 1283 1348
imp 1103 1349
all 1350
all 1351
all 1352
imp 1353 77
imp 1098 1354
imp 1355 77
imp 1356 77
imp 1072 1357
imp 1358 77
imp 1359 77
imp 1008 1360
imp 1361 77
imp 1362 77
imp 747 1363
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
* 39 355
s 1378
= 1140 1379
imp 1380 77
all 1381
imp 1382 77
* 1 1379
+ 1384 176
= 669 1385
imp 1386 77
all 1387
imp 1388 77
imp 1389 77
imp 1383 1390
imp 1391 77
+ 807 1
* 117 355
s 1394
= 1393 1395
imp 1396 77
all 1397
imp 1398 77
* 1 1395
+ 1400 282
= 669 1401
imp 1402 77
all 1403
imp 1404 77
imp 1405 77
imp 1399 1406
imp 1407 77
+ 223 1
* 118 355
s 1410
= 1409 1411
imp 1412 77
all 1413
imp 1414 77
* 1 1411
+ 1416 222
= 669 1417
imp 1418 77
all 1419
imp 1420 77
imp 1421 77
imp 1415 1422
imp 1423 77
* 119 355
s 1425
= 771 1426
imp 1427 77
all 1428
imp 1429 77
* 1 1426
+ 1431 132
= 669 1432
imp 1433 77
all 1434
imp 1435 77
imp 1436 77
imp 1430 1437
imp 1438 77
* 120 355
s 1440
= 325 1441
imp 1442 77
all 1443
imp 1444 77
* 1 1441
+ 1446 125
= 669 1447
imp 1448 77
all 1449
imp 1450 77
imp 1451 77
imp 1445 1452
imp 1453 77
* 39 364
s 1455
= 221 1456
imp 1457 77
all 1458
imp 1459 77
* 1 1456
+ 1461 149
= 431 1462
imp 1463 77
all 1464
imp 1465 77
imp 1466 77
imp 1460 1467
imp 1468 77
* 117 364
s 1470
= 266 1471
imp 1472 77
all 1473
imp 1474 77
* 1 1471
+ 1476 142
= 431 1477
imp 1478 77
all 1479
imp 1480 77
imp 1481 77
imp 1475 1482
imp 1483 77
* 118 364
s 1485
= 116 1486
imp 1487 77
all 1488
imp 1489 77
* 1 1486
+ 1491 114
= 431 1492
imp 1493 77
all 1494
imp 1495 77
imp 1496 77
imp 1490 1497
imp 1498 77
* 119 364
s 1500
= 87 1501
imp 1502 77
all 1503
imp 1504 77
* 1 1501
+ 1506 17
= 431 1507
imp 1508 77
all 1509
imp 1510 77
imp 1511 77
imp 1505 1512
imp 1513 77
* 120 364
s 1515
= 7 1516
imp 1517 77
all 1518
imp 1519 77
* 1 1516
+ 1521 5
= 431 1522
imp 1523 77
all 1524
imp 1525 77
imp 1526 77
imp 1520 1527
imp 1528 77
+ 142 669
= 282 1530
* 117 222
* 117 114
+ 1533 669
= 1532 1534
* 772 132
* 772 17
+ 1537 669
= 1536 1538
= 125 5
s 772
s 1541
s 1542
s 1543
s 1544
s 1545
s 1546
s 1547
s 1548
s 1549
s 1550
s 1551
s 1552
s 1553
s 1554
s 1555
s 1556
s 1557
s 1558
s 1559
s 1560
s 1561
s 1562
s 1563
* 1564 149
+ 1565 669
* 1564 1
= 1566 1567
imp 1568 77
imp 1540 1569
imp 1570 77
imp 1571 77
imp 1539 1572
imp 1573 77
imp 1574 77
imp 1535 1575
imp 1576 77
imp 1577 77
imp 1531 1578
imp 1579 77
imp 1580 77
imp 1529 1581
imp 1582 77
imp 1583 77
imp 1514 1584
imp 1585 77
imp 1586 77
imp 1499 1587
imp 1588 77
imp 1589 77
imp 1484 1590
imp 1591 77
imp 1592 77
imp 1469 1593
imp 1594 77
imp 1595 77
imp 1454 1596
imp 1597 77
imp 1598 77
imp 1439 1599
imp 1600 77
imp 1601 77
imp 1424 1602
imp 1603 77
imp 1604 77
imp 1408 1605
imp 1606 77
imp 1607 77
imp 1392 1608
imp 1609 77
imp 1610 77
imp 1377 1611
imp 1612 77
imp 1613 77
all 1614
imp 1615 77
imp 1616 77
all 1617
imp 1618 77
imp 1619 77
all 1620
imp 1621 77
imp 1622 77
all 1623
imp 1624 77
imp 1625 77
all 1626
imp 1627 77
imp 1628 77
all 1629
imp 1630 77
imp 1631 77
all 1632
imp 1633 77
imp 1634 77
all 1635
imp 1636 77
imp 1637 77
all 1638
imp 1639 77
imp 1640 77
all 1641
imp 1642 77
imp 1643 77
all 1644
imp 1645 77
imp 1646 77
all 1647
imp 1648 77
imp 1649 77
all 1650
imp 1651 77
imp 1652 77
all 1653
imp 1654 77
imp 1655 77
all 1656
imp 1657 77
imp 1658 1658
= 87 149
imp 1660 77
all 1661
imp 1662 77
* 265 176
s 1664
= 87 1665
imp 1666 77
all 1667
imp 1668 77
* 1 1665
+ 1670 17
= 364 1671
imp 1672 77
all 1673
imp 1674 77
imp 1675 77
imp 1669 1676
imp 1677 77
* 265 222
s 1679
= 7 1680
imp 1681 77
all 1682
imp 1683 77
* 1 1680
+ 1685 5
= 282 1686
imp 1687 77
all 1688
imp 1689 77
imp 1690 77
imp 1684 1691
imp 1692 77
+ 1 1
= 142 1694
imp 1695 77
all 1696
imp 1697 77
= 17 5
imp 1698 1699
imp 1698 77
= 17 1
imp 1701 1702
imp 1703 77
imp 1700 1704
imp 1705 77
imp 1706 77
imp 1693 1707
imp 1708 77
imp 1709 77
imp 1678 1710
imp 1711 77
imp 1712 77
all 1713
imp 1714 77
imp 1715 77
all 1716
imp 1717 77
imp 196 1718
imp 1663 1719
all 1720
all 1721
imp 1722 77
all 1723
imp 1724 77
imp 1725 77
all 1726
imp 1727 77
all 1728
all 1729
all 1730
all 1731
all 1732
imp 1733 1733
= 252 6
imp 1735 77
all 1736
imp 1737 77
all 1738
= 7 115
imp 1740 77
all 1741
imp 1742 77
* 115 1
+ 1744 5
= 1745 17
imp 1746 77
all 1747
imp 1748 77
imp 1749 77
imp 1743 1750
imp 1751 77
imp 1752 77
all 1753
imp 1754 77
all 1755
all 1756
* 183 1
+ 1758 5
= 1759 142
imp 1760 77
all 1761
imp 1762 77
imp 1763 77
imp 187 1764
imp 1765 77
imp 1766 196
all 1767
all 1768
all 1769
all 1770
imp 196 77
all 1772
imp 1773 77
all 1774
all 1775
all 1776
* 86 282
s 1778
= 7 1779
imp 1780 77
all 1781
imp 1782 77
* 1 1779
+ 1784 5
= 176 1785
imp 1786 77
all 1787
imp 1788 77
imp 1789 77
imp 1783 1790
imp 1791 77
* 265 482
s 1793
= 87 1794
imp 1795 77
all 1796
imp 1797 77
* 1 1794
+ 1799 17
= 299 1800
imp 1801 77
all 1802
imp 1803 77
imp 1804 77
imp 1798 1805
imp 1806 77
* 265 355
s 1808
= 7 1809
imp 1810 77
all 1811
imp 1812 77
* 1 1809
+ 1814 5
= 669 1815
imp 1816 77
all 1817
imp 1818 77
imp 1819 77
imp 1813 1820
imp 1821 77
imp 1822 1707
imp 1823 77
imp 1824 77
imp 1807 1825
imp 1826 77
imp 1827 77
all 1828
imp 1829 77
imp 1830 77
all 1831
imp 1832 77
imp 1792 1833
imp 751 1834
all 1835
all 1836
* 86 132
s 1838
= 7 1839
imp 1840 77
all 1841
imp 1842 77
* 1 1839
+ 1844 5
= 222 1845
imp 1846 77
all 1847
imp 1848 77
imp 1849 77
imp 1843 1850
imp 1851 77
= 87 1809
imp 1853 77
all 1854
imp 1855 77
+ 1814 17
= 669 1857
imp 1858 77
all 1859
imp 1860 77
imp 1861 77
imp 1856 1862
imp 1863 77
= 7 1794
imp 1865 77
all 1866
imp 1867 77
+ 1799 5
= 299 1869
imp 1870 77
all 1871
imp 1872 77
imp 1873 77
imp 1868 1874
imp 1875 77
imp 1876 1707
imp 1877 77
imp 1878 77
imp 1864 1879
imp 1880 77
imp 1881 77
all 1882
imp 1883 77
imp 1884 77
all 1885
imp 1886 77
imp 1852 1887
imp 751 1888
all 1889
all 1890
= 266 1456
imp 1892 77
all 1893
imp 1894 77
+ 1461 142
= 431 1896
imp 1897 77
all 1898
imp 1899 77
imp 1900 77
imp 1895 1901
imp 1902 77
* 39 282
s 1904
= 116 1905
imp 1906 77
all 1907
imp 1908 77
* 1 1905
+ 1910 114
= 176 1911
imp 1912 77
all 1913
imp 1914 77
imp 1915 77
imp 1909 1916
imp 1917 77
* 39 132
s 1919
= 87 1920
imp 1921 77
all 1922
imp 1923 77
* 1 1920
+ 1925 17
= 222 1926
imp 1927 77
all 1928
imp 1929 77
imp 1930 77
imp 1924 1931
imp 1932 77
* 39 149
s 1934
= 7 1935
imp 1936 77
all 1937
imp 1938 77
* 1 1935
+ 1940 5
= 125 1941
imp 1942 77
all 1943
imp 1944 77
imp 1945 77
imp 1939 1946
imp 1947 77
+ 17 431
= 114 1949
+ 1 431
= 5 1951
imp 1950 1952
imp 1948 1953
imp 1933 1954
imp 1918 1955
imp 1903 1956
imp 1891 1957
imp 1837 1958
all 1959
all 1960
all 1961
all 1962
all 1963
all 1964
all 1965
all 1966
all 1967
all 1968
all 1969
all 1970
all 1971
imp 1972 1972
* 117 282
s 1974
= 116 1975
imp 1976 77
all 1977
imp 1978 77
* 1 1975
+ 1980 114
= 176 1981
imp 1982 77
all 1983
imp 1984 77
imp 1985 77
imp 1979 1986
imp 1987 77
* 117 132
s 1989
= 87 1990
imp 1991 77
all 1992
imp 1993 77
* 1 1990
+ 1995 17
= 222 1996
imp 1997 77
all 1998
imp 1999 77
imp 2000 77
imp 1994 2001
imp 2002 77
* 117 149
s 2004
= 7 2005
imp 2006 77
all 2007
imp 2008 77
* 1 2005
+ 2010 5
= 125 2011
imp 2012 77
all 2013
imp 2014 77
imp 2015 77
imp 2009 2016
imp 2017 77
* 117 17
+ 2019 431
= 1533 2020
* 117 5
+ 2022 431
* 117 1
= 2023 2024
imp 2021 2025
imp 2018 2026
imp 2003 2027
imp 1988 2028
imp 1484 2029
imp 1891 2030
imp 1837 2031
all 2032
all 2033
all 2034
all 2035
all 2036
all 2037
all 2038
all 2039
all 2040
all 2041
all 2042
all 2043
all 2044
imp 2045 2045
= 266 1486
imp 2047 77
all 2048
imp 2049 77
+ 1491 142
= 431 2051
imp 2052 77
all 2053
imp 2054 77
imp 2055 77
imp 2050 2056
imp 2057 77
* 118 282
s 2059
= 116 2060
imp 2061 77
all 2062
imp 2063 77
* 1 2060
+ 2065 114
= 176 2066
imp 2067 77
all 2068
imp 2069 77
imp 2070 77
imp 2064 2071
imp 2072 77
* 118 132
s 2074
= 87 2075
imp 2076 77
all 2077
imp 2078 77
* 1 2075
+ 2080 17
= 222 2081
imp 2082 77
all 2083
imp 2084 77
imp 2085 77
imp 2079 2086
imp 2087 77
* 118 149
s 2089
= 7 2090
imp 2091 77
all 2092
imp 2093 77
* 1 2090
+ 2095 5
= 125 2096
imp 2097 77
all 2098
imp 2099 77
imp 2100 77
imp 2094 2101
imp 2102 77
* 772 114
+ 1537 431
= 2104 2105
* 772 1
+ 2107 431
= 773 2108
imp 2106 2109
imp 2103 2110
imp 2088 2111
imp 2073 2112
imp 2058 2113
imp 1891 2114
imp 1837 2115
all 2116
all 2117
all 2118
all 2119
all 2120
all 2121
all 2122
all 2123
all 2124
all 2125
all 2126
all 2127
all 2128
imp 2129 2129
hyp
mp 1658 2131 2131
* 86 364
s 2133
= 7 2134
imp 2135 77
all 2136
imp 2137 77
* 1 2134
+ 2139 5
= 431 2140
imp 2141 77
all 2142
imp 2143 77
imp 2144 77
imp 2138 2145
imp 2146 77
* 265 306
s 2148
= 87 2149
imp 2150 77
all 2151
imp 2152 77
* 1 2149
+ 2154 17
= 1015 2155
imp 2156 77
all 2157
imp 2158 77
imp 2159 77
imp 2153 2160
imp 2161 77
imp 2162 1879
imp 2163 77
imp 2164 77
all 2165
imp 2166 77
imp 2167 77
all 2168
imp 2169 77
imp 2147 2170
imp 751 2171
all 2172
all 2173
= 7 2149
imp 2175 77
all 2176
imp 2177 77
+ 2154 5
= 1015 2179
imp 2180 77
all 2181
imp 2182 77
imp 2183 77
imp 2178 2184
imp 2185 77
imp 2186 1707
imp 2187 77
imp 2188 77
imp 1807 2189
imp 2190 77
imp 2191 77
all 2192
imp 2193 77
imp 2194 77
all 2195
imp 2196 77
imp 1792 2197
imp 751 2198
all 2199
all 2200
= 325 1905
imp 2202 77
all 2203
imp 2204 77
+ 1910 125
= 176 2206
imp 2207 77
all 2208
imp 2209 77
imp 2210 77
imp 2205 2211
imp 2212 77
= 221 1975
imp 2214 77
all 2215
imp 2216 77
+ 1980 149
= 176 2218
imp 2219 77
all 2220
imp 2221 77
imp 2222 77
imp 2217 2223
imp 2224 77
= 266 2060
imp 2226 77
all 2227
imp 2228 77
+ 2065 142
= 176 2230
imp 2231 77
all 2232
imp 2233 77
imp 2234 77
imp 2229 2235
imp 2236 77
= 116 1920
imp 2238 77
all 2239
imp 2240 77
+ 1925 114
= 222 2242
imp 2243 77
all 2244
imp 2245 77
imp 2246 77
imp 2241 2247
imp 2248 77
= 7 2075
imp 2250 77
all 2251
imp 2252 77
+ 2080 5
= 222 2254
imp 2255 77
all 2256
imp 2257 77
imp 2258 77
imp 2253 2259
imp 2260 77
+ 17 669
= 149 2262
* 117 142
+ 2264 669
= 2265 2022
+ 2107 669
= 2104 2267
imp 2268 77
imp 2266 2269
imp 2270 77
imp 2271 77
imp 2263 2272
imp 2273 77
imp 2274 77
imp 2261 2275
imp 2276 77
imp 2277 77
imp 2003 2278
imp 2279 77
imp 2280 77
imp 2249 2281
imp 2282 77
imp 2283 77
imp 2237 2284
imp 2285 77
imp 2286 77
imp 2225 2287
imp 2288 77
imp 2289 77
imp 2213 2290
imp 2291 77
imp 2292 77
imp 2201 2293
imp 2294 77
imp 2295 77
imp 2174 2296
imp 2297 77
imp 2298 77
imp 1377 2299
imp 2300 77
imp 2301 77
all 2302
imp 2303 77
imp 2304 77
all 2305
imp 2306 77
imp 2307 77
all 2308
imp 2309 77
imp 2310 77
all 2311
imp 2312 77
imp 2313 77
all 2314
imp 2315 77
imp 2316 77
all 2317
imp 2318 77
imp 2319 77
all 2320
imp 2321 77
imp 2322 77
all 2323
imp 2324 77
imp 2325 77
all 2326
imp 2327 77
imp 2328 77
all 2329
imp 2330 77
imp 2331 77
all 2332
imp 2333 77
imp 2334 77
all 2335
imp 2336 77
imp 2337 77
all 2338
imp 2339 77
imp 2340 77
all 2341
imp 2342 77
imp 2343 77
all 2344
imp 2345 77
* 265 326
s 2347
= 87 2348
imp 2349 77
all 2350
imp 2351 77
* 1 2348
+ 2353 17
= 433 2354
imp 2355 77
all 2356
imp 2357 77
imp 2358 77
imp 2352 2359
imp 2360 77
imp 2361 2189
imp 2362 77
imp 2363 77
all 2364
imp 2365 77
imp 2366 77
all 2367
imp 2368 77
imp 196 2369
imp 751 2370
all 2371
all 2372
imp 2373 77
all 2374
imp 2375 77
imp 2376 77
all 2377
* 265 433
s 2379
= 87 2380
imp 2381 77
all 2382
imp 2383 77
* 1 2380
+ 2385 17
= 316 2386
imp 2387 77
all 2388
imp 2389 77
imp 2390 77
imp 2384 2391
imp 2392 77
* 265 1015
s 2394
= 7 2395
imp 2396 77
all 2397
imp 2398 77
* 1 2395
+ 2400 5
= 326 2401
imp 2402 77
all 2403
imp 2404 77
imp 2405 77
imp 2399 2406
imp 2407 77
imp 2408 1707
imp 2409 77
imp 2410 77
imp 2393 2411
imp 2412 77
imp 2413 77
all 2414
imp 2415 77
imp 2416 77
all 2417
imp 2418 77
imp 196 2419
imp 1663 2420
all 2421
all 2422
imp 2423 77
all 2424
imp 2425 77
imp 2426 77
all 2427
imp 2428 77
* 265 316
s 2430
= 87 2431
imp 2432 77
all 2433
imp 2434 77
v n22
* 1 2431
+ 2437 17
= 2436 2438
imp 2439 77
all 2440
imp 2441 77
imp 2442 77
imp 2435 2443
imp 2444 77
= 433 1686
imp 2446 77
all 2447
imp 2448 77
imp 2449 77
imp 1684 2450
imp 2451 77
imp 2452 1707
imp 2453 77
imp 2454 77
imp 2445 2455
imp 2456 77
imp 2457 77
all 2458
imp 2459 77
imp 2460 77
all 2461
imp 2462 77
imp 196 2463
imp 1663 2464
all 2465
all 2466
imp 2467 77
all 2468
imp 2469 77
imp 2470 77
all 2471
imp 2472 77
all 2473
* 265 2436
s 2475
= 87 2476
imp 2477 77
all 2478
imp 2479 77
* 1 2476
+ 2481 17
= 445 2482
imp 2483 77
all 2484
imp 2485 77
imp 2486 77
imp 2480 2487
imp 2488 77
imp 2489 1710
imp 2490 77
imp 2491 77
all 2492
imp 2493 77
imp 2494 77
all 2495
imp 2496 77
imp 196 2497
imp 1663 2498
all 2499
all 2500
imp 2501 77
all 2502
imp 2503 77
imp 2504 77
all 2505
imp 2506 77
all 2507
all 2508
v n24
= 2510 1671
imp 2511 77
all 2512
imp 2513 77
imp 2514 77
imp 1669 2515
imp 2516 77
imp 2517 1710
imp 2518 77
imp 2519 77
all 2520
imp 2521 77
imp 2522 77
all 2523
imp 2524 77
imp 196 2525
imp 1663 2526
all 2527
all 2528
imp 2529 77
all 2530
imp 2531 77
imp 2532 77
all 2533
imp 2534 77
all 2535
all 2536
all 2537
mp 1733 2131 2131
spec 1732 355 2539
spec 2538 431 2540
spec 2509 364 2541
spec 2474 176 2542
spec 2429 120 2543
= 7 2431
imp 2545 77
all 2546
imp 2547 77
+ 2437 5
= 2436 2549
imp 2550 77
all 2551
imp 2552 77
imp 2553 77
imp 2548 2554
imp 2555 77
imp 2556 1707
imp 2557 77
imp 2558 77
imp 2361 2559
imp 2560 77
imp 2561 77
all 2562
imp 2563 77
imp 2564 77
all 2565
imp 2566 77
imp 196 2567
imp 751 2568
all 2569
all 2570
imp 2571 77
all 2572
imp 2573 77
imp 2574 77
all 2575
= 7 2476
imp 2577 77
all 2578
imp 2579 77
+ 2481 5
= 445 2581
imp 2582 77
all 2583
imp 2584 77
imp 2585 77
imp 2580 2586
imp 2587 77
imp 2588 1707
imp 2589 77
imp 2590 77
imp 2393 2591
imp 2592 77
imp 2593 77
all 2594
imp 2595 77
imp 2596 77
all 2597
imp 2598 77
imp 196 2599
imp 1663 2600
all 2601
all 2602
imp 2603 77
all 2604
imp 2605 77
imp 2606 77
all 2607
imp 2608 77
= 2510 1686
imp 2610 77
all 2611
imp 2612 77
imp 2613 77
imp 1684 2614
imp 2615 77
imp 2616 1707
imp 2617 77
imp 2618 77
imp 2445 2619
imp 2620 77
imp 2621 77
all 2622
imp 2623 77
imp 2624 77
all 2625
imp 2626 77
imp 196 2627
imp 1663 2628
all 2629
all 2630
imp 2631 77
all 2632
imp 2633 77
imp 2634 77
all 2635
imp 2636 77
all 2637
spec 2509 482 2541
spec 2638 669 2639
spec 2609 120 2640
* 39 142
s 2642
= 7 2643
imp 2644 77
all 2645
imp 2646 77
* 1 2643
+ 2648 5
= 149 2649
imp 2650 77
all 2651
imp 2652 77
imp 2653 77
imp 2647 2654
imp 2655 77
imp 2656 77
all 2657
* 86 149
s 2659
= 7 2660
imp 2661 77
all 2662
imp 2663 77
* 1 2660
+ 2665 5
= 125 2666
imp 2667 77
all 2668
imp 2669 77
imp 2670 77
imp 2664 2671
imp 2672 77
imp 2673 77
all 2674
imp 2675 77
= 132 189
imp 2677 77
all 2678
imp 2679 77
imp 2680 77
imp 187 2681
imp 2682 77
imp 2683 77
all 2684
imp 2685 77
all 2686
spec 1776 114 2131
spec 2687 17 2688
spec 2676 0 2689
* 39 114
s 2691
= 7 2692
imp 2693 77
all 2694
imp 2695 77
* 1 2692
+ 2697 5
= 142 2698
imp 2699 77
all 2700
imp 2701 77
imp 2702 77
imp 2696 2703
imp 2704 77
imp 2705 77
all 2706
* 86 142
s 2708
= 7 2709
imp 2710 77
all 2711
imp 2712 77
* 1 2709
+ 2714 5
= 149 2715
imp 2716 77
all 2717
imp 2718 77
imp 2719 77
imp 2713 2720
imp 2721 77
imp 2722 77
all 2723
imp 2724 77
= 125 189
imp 2726 77
all 2727
imp 2728 77
imp 2729 77
imp 187 2730
imp 2731 77
imp 2732 77
all 2733
imp 2734 77
all 2735
spec 1776 17 2131
spec 2736 5 2737
spec 2725 0 2738
* 117 125
s 2740
= 7 2741
imp 2742 77
all 2743
imp 2744 77
* 1 2741
+ 2746 5
= 132 2747
imp 2748 77
all 2749
imp 2750 77
imp 2751 77
imp 2745 2752
imp 2753 77
imp 2754 77
all 2755
imp 1852 77
all 2757
imp 2758 77
= 282 189
imp 2760 77
all 2761
imp 2762 77
imp 2763 77
imp 187 2764
imp 2765 77
imp 2766 77
all 2767
imp 2768 77
all 2769
spec 1776 149 2131
spec 2770 142 2771
spec 2759 39 2772
imp 2018 77
all 2774
* 86 125
s 2776
= 7 2777
imp 2778 77
all 2779
imp 2780 77
* 1 2777
+ 2782 5
= 132 2783
imp 2784 77
all 2785
imp 2786 77
imp 2787 77
imp 2781 2788
imp 2789 77
imp 2790 77
all 2791
imp 2792 77
= 222 189
imp 2794 77
all 2795
imp 2796 77
imp 2797 77
imp 187 2798
imp 2799 77
imp 2800 77
all 2801
imp 2802 77
all 2803
spec 1776 142 2131
spec 2804 114 2805
spec 2793 39 2806
* 118 222
s 2808
= 7 2809
imp 2810 77
all 2811
imp 2812 77
* 1 2809
+ 2814 5
= 282 2815
imp 2816 77
all 2817
imp 2818 77
imp 2819 77
imp 2813 2820
imp 2821 77
imp 2822 77
all 2823
imp 1792 77
all 2825
imp 2826 77
= 364 189
imp 2828 77
all 2829
imp 2830 77
imp 2831 77
imp 187 2832
imp 2833 77
imp 2834 77
all 2835
imp 2836 77
all 2837
spec 1776 132 2131
spec 2838 125 2839
spec 2827 117 2840
imp 2261 77
all 2842
* 86 222
s 2844
= 7 2845
imp 2846 77
all 2847
imp 2848 77
* 1 2845
+ 2850 5
= 282 2851
imp 2852 77
all 2853
imp 2854 77
imp 2855 77
imp 2849 2856
imp 2857 77
imp 2858 77
all 2859
imp 2860 77
= 176 189
imp 2862 77
all 2863
imp 2864 77
imp 2865 77
imp 187 2866
imp 2867 77
imp 2868 77
all 2869
imp 2870 77
all 2871
spec 1776 125 2131
spec 2872 149 2873
spec 2861 117 2874
+ 142 2510
= 149 2876
+ 1533 2510
= 2878 2019
+ 2107 2510
= 773 2880
v n45
s 2882
+ 2883 1
= 2884 774
imp 2885 77
all 2886
imp 2887 77
+ 779 2882
= 17 2889
imp 2890 77
all 2891
imp 2892 77
imp 2893 77
imp 2888 2894
imp 2895 77
imp 2896 77
imp 769 2897
imp 2898 77
imp 2899 77
imp 175 2900
imp 2901 77
imp 2902 77
all 2903
imp 2904 77
imp 2905 77
all 2906
imp 2907 77
* 17 2882
+ 1 2909
= 5 2910
imp 1344 2911
imp 1283 2912
imp 1103 2913
all 2914
all 2915
all 2916
imp 2917 77
imp 2908 2918
imp 2919 77
imp 2920 77
imp 1072 2921
imp 2922 77
imp 2923 77
imp 1008 2924
imp 2925 77
imp 2926 77
imp 747 2927
imp 2928 77
imp 2929 77
all 2930
imp 2931 77
imp 2932 77
all 2933
imp 2934 77
imp 2935 77
all 2936
imp 2937 77
imp 2938 77
all 2939
imp 2940 77
v n38
+ 17 2942
= 149 2943
+ 2264 2942
= 2945 2022
+ 2107 2942
= 2104 2947
imp 2948 77
imp 2946 2949
imp 2950 77
imp 2951 77
imp 2944 2952
imp 2953 77
imp 2954 77
imp 2261 2955
imp 2956 77
imp 2957 77
imp 2003 2958
imp 2959 77
imp 2960 77
imp 2249 2961
imp 2962 77
imp 2963 77
imp 2237 2964
imp 2965 77
imp 2966 77
imp 2225 2967
imp 2968 77
imp 2969 77
imp 2213 2970
imp 2971 77
imp 2972 77
imp 2201 2973
imp 2974 77
imp 2975 77
imp 2174 2976
imp 2977 77
imp 2978 77
imp 2941 2979
imp 2980 77
imp 2981 77
all 2982
imp 2983 77
imp 2984 77
all 2985
imp 2986 77
imp 2987 77
all 2988
imp 2989 77
imp 2990 77
all 2991
imp 2992 77
imp 2993 77
all 2994
imp 2995 77
imp 2996 77
all 2997
imp 2998 77
imp 2999 77
all 3000
imp 3001 77
imp 3002 77
all 3003
imp 3004 77
imp 3005 77
all 3006
imp 3007 77
imp 3008 77
all 3009
imp 3010 77
imp 3011 77
all 3012
imp 3013 77
imp 3014 77
all 3015
imp 3016 77
imp 3017 77
all 3018
imp 3019 77
imp 3020 77
all 3021
imp 3022 77
spec 2344 2510 2131
v n43
= 3025 759
imp 3026 77
all 3027
imp 3028 77
imp 3029 77
imp 757 3030
imp 3031 77
imp 3032 1004
imp 751 3033
all 3034
all 3035
v n44
s 3037
+ 3038 1
= 3039 774
imp 3040 77
all 3041
imp 3042 77
+ 779 3037
= 17 3044
imp 3045 77
all 3046
imp 3047 77
imp 3048 77
imp 3043 3049
imp 3050 77
imp 3051 77
imp 769 3052
imp 3053 77
imp 3054 77
imp 175 3055
imp 3056 77
imp 3057 77
all 3058
imp 3059 77
imp 3060 77
all 3061
imp 3062 77
v n51
= 3064 1132
imp 3065 77
all 3066
imp 3067 77
imp 3068 77
imp 1129 3069
imp 3070 77
imp 3071 1250
imp 3072 77
imp 3073 77
all 3074
imp 3075 77
imp 3076 77
all 3077
imp 3078 77
imp 3079 631
imp 3080 77
imp 3081 77
imp 298 3082
imp 3083 77
imp 3084 77
all 3085
imp 3086 77
imp 3087 77
all 3088
imp 3089 77
imp 1122 3090
all 3091
imp 3092 77
imp 1118 3093
imp 3094 77
imp 3095 77
imp 264 3096
imp 3097 77
imp 3098 77
all 3099
imp 3100 77
imp 3101 77
all 3102
imp 3103 77
* 17 3037
+ 1 3105
= 5 3106
imp 1344 3107
imp 3104 3108
imp 1103 3109
all 3110
all 3111
all 3112
imp 3113 77
imp 3063 3114
imp 3115 77
imp 3116 77
imp 1072 3117
imp 3118 77
imp 3119 77
imp 3036 3120
imp 3121 77
imp 3122 77
imp 747 3123
imp 3124 77
imp 3125 77
all 3126
imp 3127 77
imp 3128 77
all 3129
imp 3130 77
imp 3131 77
all 3132
imp 3133 77
imp 3134 77
all 3135
imp 3136 77
v n41
= 3138 2155
imp 3139 77
all 3140
imp 3141 77
imp 3142 77
imp 2153 3143
imp 3144 77
imp 3145 1879
imp 3146 77
imp 3147 77
all 3148
imp 3149 77
imp 3150 77
all 3151
imp 3152 77
imp 2147 3153
imp 751 3154
all 3155
all 3156
= 3138 2179
imp 3158 77
all 3159
imp 3160 77
imp 3161 77
imp 2178 3162
imp 3163 77
imp 3164 1707
imp 3165 77
imp 3166 77
imp 1807 3167
imp 3168 77
imp 3169 77
all 3170
imp 3171 77
imp 3172 77
all 3173
imp 3174 77
imp 1792 3175
imp 751 3176
all 3177
all 3178
v n37
+ 17 3180
= 149 3181
+ 2264 3180
= 3183 2022
+ 2107 3180
= 2104 3185
imp 3186 77
imp 3184 3187
imp 3188 77
imp 3189 77
imp 3182 3190
imp 3191 77
imp 3192 77
imp 2261 3193
imp 3194 77
imp 3195 77
imp 2003 3196
imp 3197 77
imp 3198 77
imp 2249 3199
imp 3200 77
imp 3201 77
imp 2237 3202
imp 3203 77
imp 3204 77
imp 2225 3205
imp 3206 77
imp 3207 77
imp 2213 3208
imp 3209 77
imp 3210 77
imp 3179 3211
imp 3212 77
imp 3213 77
imp 3157 3214
imp 3215 77
imp 3216 77
imp 3137 3217
imp 3218 77
imp 3219 77
all 3220
imp 3221 77
imp 3222 77
all 3223
imp 3224 77
imp 3225 77
all 3226
imp 3227 77
imp 3228 77
all 3229
imp 3230 77
imp 3231 77
all 3232
imp 3233 77
imp 3234 77
all 3235
imp 3236 77
imp 3237 77
all 3238
imp 3239 77
imp 3240 77
all 3241
imp 3242 77
imp 3243 77
all 3244
imp 3245 77
imp 3246 77
all 3247
imp 3248 77
imp 3249 77
all 3250
imp 3251 77
imp 3252 77
all 3253
imp 3254 77
imp 3255 77
all 3256
imp 3257 77
spec 3021 445 2131
* 86 3138
s 3260
= 7 3261
imp 3262 77
all 3263
imp 3264 77
v n42
* 1 3261
+ 3267 5
= 3266 3268
imp 3269 77
all 3270
imp 3271 77
imp 3272 77
imp 3265 3273
imp 3274 77
imp 3275 1004
imp 751 3276
all 3277
all 3278
s 3025
+ 3280 1
= 3281 774
imp 3282 77
all 3283
imp 3284 77
+ 779 3025
= 17 3286
imp 3287 77
all 3288
imp 3289 77
imp 3290 77
imp 3285 3291
imp 3292 77
imp 3293 77
imp 769 3294
imp 3295 77
imp 3296 77
imp 175 3297
imp 3298 77
imp 3299 77
all 3300
imp 3301 77
imp 3302 77
all 3303
imp 3304 77
v n49
* 220 3306
s 3307
= 87 3308
imp 3309 77
all 3310
imp 3311 77
v n50
* 1 3308
+ 3314 17
= 3313 3315
imp 3316 77
all 3317
imp 3318 77
imp 3319 77
imp 3312 3320
imp 3321 77
imp 3322 1250
imp 3323 77
imp 3324 77
all 3325
imp 3326 77
imp 3327 77
all 3328
imp 3329 77
imp 3330 631
imp 3331 77
imp 3332 77
imp 298 3333
imp 3334 77
imp 3335 77
all 3336
imp 3337 77
imp 3338 77
all 3339
imp 3340 77
imp 1122 3341
all 3342
imp 3343 77
imp 1118 3344
imp 3345 77
imp 3346 77
imp 264 3347
imp 3348 77
imp 3349 77
all 3350
imp 3351 77
imp 3352 77
all 3353
imp 3354 77
* 17 3025
+ 1 3356
= 5 3357
imp 1344 3358
imp 3355 3359
imp 1103 3360
all 3361
all 3362
all 3363
imp 3364 77
imp 3305 3365
imp 3366 77
imp 3367 77
imp 1072 3368
imp 3369 77
imp 3370 77
imp 3279 3371
imp 3372 77
imp 3373 77
imp 747 3374
imp 3375 77
imp 3376 77
all 3377
imp 3378 77
imp 3379 77
all 3380
imp 3381 77
imp 3382 77
all 3383
imp 3384 77
imp 3385 77
all 3386
imp 3387 77
v n39
* 265 3389
s 3390
= 87 3391
imp 3392 77
all 3393
imp 3394 77
v n40
* 1 3391
+ 3397 17
= 3396 3398
imp 3399 77
all 3400
imp 3401 77
imp 3402 77
imp 3395 3403
imp 3404 77
imp 3405 1879
imp 3406 77
imp 3407 77
all 3408
imp 3409 77
imp 3410 77
all 3411
imp 3412 77
imp 2147 3413
imp 751 3414
all 3415
all 3416
= 7 3391
imp 3418 77
all 3419
imp 3420 77
+ 3397 5
= 3396 3422
imp 3423 77
all 3424
imp 3425 77
imp 3426 77
imp 3421 3427
imp 3428 77
imp 3429 1707
imp 3430 77
imp 3431 77
imp 1807 3432
imp 3433 77
imp 3434 77
all 3435
imp 3436 77
imp 3437 77
all 3438
imp 3439 77
imp 1792 3440
imp 751 3441
all 3442
all 3443
v n36
+ 17 3445
= 149 3446
+ 2264 3445
= 3448 2022
+ 2107 3445
= 2104 3450
imp 3451 77
imp 3449 3452
imp 3453 77
imp 3454 77
imp 3447 3455
imp 3456 77
imp 3457 77
imp 2261 3458
imp 3459 77
imp 3460 77
imp 2003 3461
imp 3462 77
imp 3463 77
imp 2249 3464
imp 3465 77
imp 3466 77
imp 2237 3467
imp 3468 77
imp 3469 77
imp 2225 3470
imp 3471 77
imp 3472 77
imp 2213 3473
imp 3474 77
imp 3475 77
imp 3444 3476
imp 3477 77
imp 3478 77
imp 3417 3479
imp 3480 77
imp 3481 77
imp 3388 3482
imp 3483 77
imp 3484 77
all 3485
imp 3486 77
imp 3487 77
all 3488
imp 3489 77
imp 3490 77
all 3491
imp 3492 77
imp 3493 77
all 3494
imp 3495 77
imp 3496 77
all 3497
imp 3498 77
imp 3499 77
all 3500
imp 3501 77
imp 3502 77
all 3503
imp 3504 77
imp 3505 77
all 3506
imp 3507 77
imp 3508 77
all 3509
imp 3510 77
imp 3511 77
all 3512
imp 3513 77
imp 3514 77
all 3515
imp 3516 77
imp 3517 77
all 3518
imp 3519 77
spec 3256 2436 2131
* 86 3396
s 3522
= 7 3523
imp 3524 77
all 3525
imp 3526 77
* 1 3523
+ 3528 5
= 3138 3529
imp 3530 77
all 3531
imp 3532 77
imp 3533 77
imp 3527 3534
imp 3535 77
imp 3536 1004
imp 751 3537
all 3538
all 3539
= 3389 1017
imp 3541 77
all 3542
imp 3543 77
imp 3544 77
imp 1014 3545
imp 3546 77
imp 3547 1068
imp 751 3548
all 3549
all 3550
s 3266
+ 3552 1
= 3553 774
imp 3554 77
all 3555
imp 3556 77
+ 779 3266
= 17 3558
imp 3559 77
all 3560
imp 3561 77
imp 3562 77
imp 3557 3563
imp 3564 77
imp 3565 77
imp 769 3566
imp 3567 77
imp 3568 77
imp 175 3569
imp 3570 77
imp 3571 77
all 3572
imp 3573 77
imp 3574 77
all 3575
imp 3576 77
v n48
* 220 3578
s 3579
= 87 3580
imp 3581 77
all 3582
imp 3583 77
* 1 3580
+ 3585 17
= 3306 3586
imp 3587 77
all 3588
imp 3589 77
imp 3590 77
imp 3584 3591
imp 3592 77
imp 3593 1250
imp 3594 77
imp 3595 77
all 3596
imp 3597 77
imp 3598 77
all 3599
imp 3600 77
imp 3601 631
imp 3602 77
imp 3603 77
imp 298 3604
imp 3605 77
imp 3606 77
all 3607
imp 3608 77
imp 3609 77
all 3610
imp 3611 77
imp 1122 3612
all 3613
imp 3614 77
imp 1118 3615
imp 3616 77
imp 3617 77
imp 264 3618
imp 3619 77
imp 3620 77
all 3621
imp 3622 77
imp 3623 77
all 3624
imp 3625 77
v n47
= 3627 1304
imp 3628 77
all 3629
imp 3630 77
imp 3631 77
imp 1301 3632
imp 3633 77
imp 3634 1250
imp 3635 77
imp 3636 77
all 3637
imp 3638 77
imp 3639 77
all 3640
imp 3641 77
imp 3642 631
imp 3643 77
imp 3644 77
imp 298 3645
imp 3646 77
imp 3647 77
all 3648
imp 3649 77
imp 3650 77
all 3651
imp 3652 77
imp 1122 3653
all 3654
imp 3655 77
imp 1295 3656
imp 3657 77
imp 3658 77
imp 264 3659
imp 3660 77
imp 3661 77
all 3662
imp 3663 77
imp 3664 77
all 3665
imp 3666 77
* 17 3266
+ 1 3668
= 5 3669
imp 3667 3670
imp 3626 3671
imp 1103 3672
all 3673
all 3674
all 3675
imp 3676 77
imp 3577 3677
imp 3678 77
imp 3679 77
imp 3551 3680
imp 3681 77
imp 3682 77
imp 3540 3683
imp 3684 77
imp 3685 77
imp 747 3686
imp 3687 77
imp 3688 77
all 3689
imp 3690 77
imp 3691 77
all 3692
imp 3693 77
imp 3694 77
all 3695
imp 3696 77
imp 3697 77
all 3698
imp 3699 77
* 265 2942
s 3701
= 87 3702
imp 3703 77
all 3704
imp 3705 77
* 1 3702
+ 3707 17
= 3389 3708
imp 3709 77
all 3710
imp 3711 77
imp 3712 77
imp 3706 3713
imp 3714 77
= 3180 1869
imp 3716 77
all 3717
imp 3718 77
imp 3719 77
imp 1868 3720
imp 3721 77
imp 3722 1707
imp 3723 77
imp 3724 77
imp 3715 3725
imp 3726 77
imp 3727 77
all 3728
imp 3729 77
imp 3730 77
all 3731
imp 3732 77
imp 2147 3733
imp 751 3734
all 3735
all 3736
= 3180 1800
imp 3738 77
all 3739
imp 3740 77
imp 3741 77
imp 1798 3742
imp 3743 77
= 7 3702
imp 3745 77
all 3746
imp 3747 77
+ 3707 5
= 3389 3749
imp 3750 77
all 3751
imp 3752 77
imp 3753 77
imp 3748 3754
imp 3755 77
imp 3756 1707
imp 3757 77
imp 3758 77
imp 3744 3759
imp 3760 77
imp 3761 77
all 3762
imp 3763 77
imp 3764 77
all 3765
imp 3766 77
imp 1792 3767
imp 751 3768
all 3769
all 3770
v n35
+ 17 3772
= 149 3773
+ 2264 3772
= 3775 2022
+ 2107 3772
= 2104 3777
imp 3778 77
imp 3776 3779
imp 3780 77
imp 3781 77
imp 3774 3782
imp 3783 77
imp 3784 77
imp 2261 3785
imp 3786 77
imp 3787 77
imp 2003 3788
imp 3789 77
imp 3790 77
imp 2249 3791
imp 3792 77
imp 3793 77
imp 2237 3794
imp 3795 77
imp 3796 77
imp 2225 3797
imp 3798 77
imp 3799 77
imp 2213 3800
imp 3801 77
imp 3802 77
imp 3771 3803
imp 3804 77
imp 3805 77
imp 3737 3806
imp 3807 77
imp 3808 77
imp 3700 3809
imp 3810 77
imp 3811 77
all 3812
imp 3813 77
imp 3814 77
all 3815
imp 3816 77
imp 3817 77
all 3818
imp 3819 77
imp 3820 77
all 3821
imp 3822 77
imp 3823 77
all 3824
imp 3825 77
imp 3826 77
all 3827
imp 3828 77
imp 3829 77
all 3830
imp 3831 77
imp 3832 77
all 3833
imp 3834 77
imp 3835 77
all 3836
imp 3837 77
imp 3838 77
all 3839
imp 3840 77
imp 3841 77
all 3842
imp 3843 77
spec 3518 316 2131
* 86 3389
s 3846
= 7 3847
imp 3848 77
all 3849
imp 3850 77
* 1 3847
+ 3852 5
= 3396 3853
imp 3854 77
all 3855
imp 3856 77
imp 3857 77
imp 3851 3858
imp 3859 77
imp 3860 1004
imp 751 3861
all 3862
all 3863
* 86 3180
s 3865
= 7 3866
imp 3867 77
all 3868
imp 3869 77
* 1 3866
+ 3871 5
= 2942 3872
imp 3873 77
all 3874
imp 3875 77
imp 3876 77
imp 3870 3877
imp 3878 77
imp 3879 1068
imp 751 3880
all 3881
all 3882
s 3138
+ 3884 1
= 3885 774
imp 3886 77
all 3887
imp 3888 77
+ 779 3138
= 17 3890
imp 3891 77
all 3892
imp 3893 77
imp 3894 77
imp 3889 3895
imp 3896 77
imp 3897 77
imp 769 3898
imp 3899 77
imp 3900 77
imp 175 3901
imp 3902 77
imp 3903 77
all 3904
imp 3905 77
imp 3906 77
all 3907
imp 3908 77
* 220 3627
s 3910
= 87 3911
imp 3912 77
all 3913
imp 3914 77
* 1 3911
+ 3916 17
= 3578 3917
imp 3918 77
all 3919
imp 3920 77
imp 3921 77
imp 3915 3922
imp 3923 77
imp 3924 1250
imp 3925 77
imp 3926 77
all 3927
imp 3928 77
imp 3929 77
all 3930
imp 3931 77
imp 3932 631
imp 3933 77
imp 3934 77
imp 298 3935
imp 3936 77
imp 3937 77
all 3938
imp 3939 77
imp 3940 77
all 3941
imp 3942 77
imp 1122 3943
all 3944
imp 3945 77
imp 1118 3946
imp 3947 77
imp 3948 77
imp 264 3949
imp 3950 77
imp 3951 77
all 3952
imp 3953 77
imp 3954 77
all 3955
imp 3956 77
* 220 2882
s 3958
= 87 3959
imp 3960 77
all 3961
imp 3962 77
v n46
* 1 3959
+ 3965 17
= 3964 3966
imp 3967 77
all 3968
imp 3969 77
imp 3970 77
imp 3963 3971
imp 3972 77
imp 3973 1250
imp 3974 77
imp 3975 77
all 3976
imp 3977 77
imp 3978 77
all 3979
imp 3980 77
imp 3981 631
imp 3982 77
imp 3983 77
imp 298 3984
imp 3985 77
imp 3986 77
all 3987
imp 3988 77
imp 3989 77
all 3990
imp 3991 77
imp 1122 3992
all 3993
imp 3994 77
imp 1295 3995
imp 3996 77
imp 3997 77
imp 264 3998
imp 3999 77
imp 4000 77
all 4001
imp 4002 77
imp 4003 77
all 4004
imp 4005 77
* 17 3138
+ 1 4007
= 5 4008
imp 4006 4009
imp 3957 4010
imp 1103 4011
all 4012
all 4013
all 4014
imp 4015 77
imp 3909 4016
imp 4017 77
imp 4018 77
imp 3883 4019
imp 4020 77
imp 4021 77
imp 3864 4022
imp 4023 77
imp 4024 77
imp 747 4025
imp 4026 77
imp 4027 77
all 4028
imp 4029 77
imp 4030 77
all 4031
imp 4032 77
imp 4033 77
all 4034
imp 4035 77
imp 4036 77
all 4037
imp 4038 77
* 265 3180
s 4040
= 87 4041
imp 4042 77
all 4043
imp 4044 77
* 1 4041
+ 4046 17
= 2942 4047
imp 4048 77
all 4049
imp 4050 77
imp 4051 77
imp 4045 4052
imp 4053 77
* 265 3772
s 4055
= 7 4056
imp 4057 77
all 4058
imp 4059 77
* 1 4056
+ 4061 5
= 3445 4062
imp 4063 77
all 4064
imp 4065 77
imp 4066 77
imp 4060 4067
imp 4068 77
imp 4069 1707
imp 4070 77
imp 4071 77
imp 4054 4072
imp 4073 77
imp 4074 77
all 4075
imp 4076 77
imp 4077 77
all 4078
imp 4079 77
imp 2147 4080
imp 751 4081
all 4082
all 4083
= 87 4056
imp 4085 77
all 4086
imp 4087 77
+ 4061 17
= 3445 4089
imp 4090 77
all 4091
imp 4092 77
imp 4093 77
imp 4088 4094
imp 4095 77
= 7 4041
imp 4097 77
all 4098
imp 4099 77
+ 4046 5
= 2942 4101
imp 4102 77
all 4103
imp 4104 77
imp 4105 77
imp 4100 4106
imp 4107 77
imp 4108 1707
imp 4109 77
imp 4110 77
imp 4096 4111
imp 4112 77
imp 4113 77
all 4114
imp 4115 77
imp 4116 77
all 4117
imp 4118 77
imp 1792 4119
imp 751 4120
all 4121
all 4122
v n34
+ 17 4124
= 149 4125
+ 2264 4124
= 4127 2022
+ 2107 4124
= 2104 4129
imp 4130 77
imp 4128 4131
imp 4132 77
imp 4133 77
imp 4126 4134
imp 4135 77
imp 4136 77
imp 2261 4137
imp 4138 77
imp 4139 77
imp 2003 4140
imp 4141 77
imp 4142 77
imp 2249 4143
imp 4144 77
imp 4145 77
imp 2237 4146
imp 4147 77
imp 4148 77
imp 2225 4149
imp 4150 77
imp 4151 77
imp 2213 4152
imp 4153 77
imp 4154 77
imp 4123 4155
imp 4156 77
imp 4157 77
imp 4084 4158
imp 4159 77
imp 4160 77
imp 4039 4161
imp 4162 77
imp 4163 77
all 4164
imp 4165 77
imp 4166 77
all 4167
imp 4168 77
imp 4169 77
all 4170
imp 4171 77
imp 4172 77
all 4173
imp 4174 77
imp 4175 77
all 4176
imp 4177 77
imp 4178 77
all 4179
imp 4180 77
imp 4181 77
all 4182
imp 4183 77
imp 4184 77
all 4185
imp 4186 77
imp 4187 77
all 4188
imp 4189 77
imp 4190 77
all 4191
imp 4192 77
spec 3842 433 2131
* 86 2942
s 4195
= 7 4196
imp 4197 77
all 4198
imp 4199 77
* 1 4196
+ 4201 5
= 3389 4202
imp 4203 77
all 4204
imp 4205 77
imp 4206 77
imp 4200 4207
imp 4208 77
imp 4209 1004
imp 751 4210
all 4211
all 4212
* 86 3445
s 4214
= 7 4215
imp 4216 77
all 4217
imp 4218 77
* 1 4215
+ 4220 5
= 3180 4221
imp 4222 77
all 4223
imp 4224 77
imp 4225 77
imp 4219 4226
imp 4227 77
imp 4228 1068
imp 751 4229
all 4230
all 4231
s 3396
+ 4233 1
= 4234 774
imp 4235 77
all 4236
imp 4237 77
+ 779 3396
= 17 4239
imp 4240 77
all 4241
imp 4242 77
imp 4243 77
imp 4238 4244
imp 4245 77
imp 4246 77
imp 769 4247
imp 4248 77
imp 4249 77
imp 175 4250
imp 4251 77
imp 4252 77
all 4253
imp 4254 77
imp 4255 77
all 4256
imp 4257 77
* 220 3964
s 4259
= 87 4260
imp 4261 77
all 4262
imp 4263 77
* 1 4260
+ 4265 17
= 3627 4266
imp 4267 77
all 4268
imp 4269 77
imp 4270 77
imp 4264 4271
imp 4272 77
imp 4273 1250
imp 4274 77
imp 4275 77
all 4276
imp 4277 77
imp 4278 77
all 4279
imp 4280 77
imp 4281 631
imp 4282 77
imp 4283 77
imp 298 4284
imp 4285 77
imp 4286 77
all 4287
imp 4288 77
imp 4289 77
all 4290
imp 4291 77
imp 1122 4292
all 4293
imp 4294 77
imp 1118 4295
imp 4296 77
imp 4297 77
imp 264 4298
imp 4299 77
imp 4300 77
all 4301
imp 4302 77
imp 4303 77
all 4304
imp 4305 77
* 220 3037
s 4307
= 87 4308
imp 4309 77
all 4310
imp 4311 77
* 1 4308
+ 4313 17
= 2882 4314
imp 4315 77
all 4316
imp 4317 77
imp 4318 77
imp 4312 4319
imp 4320 77
imp 4321 1250
imp 4322 77
imp 4323 77
all 4324
imp 4325 77
imp 4326 77
all 4327
imp 4328 77
imp 4329 631
imp 4330 77
imp 4331 77
imp 298 4332
imp 4333 77
imp 4334 77
all 4335
imp 4336 77
imp 4337 77
all 4338
imp 4339 77
imp 1122 4340
all 4341
imp 4342 77
imp 1295 4343
imp 4344 77
imp 4345 77
imp 264 4346
imp 4347 77
imp 4348 77
all 4349
imp 4350 77
imp 4351 77
all 4352
imp 4353 77
* 17 3396
+ 1 4355
= 5 4356
imp 4354 4357
imp 4306 4358
imp 1103 4359
all 4360
all 4361
all 4362
imp 4363 77
imp 4258 4364
imp 4365 77
imp 4366 77
imp 4232 4367
imp 4368 77
imp 4369 77
imp 4213 4370
imp 4371 77
imp 4372 77
imp 747 4373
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
= 316 2140
imp 4388 77
all 4389
imp 4390 77
imp 4391 77
imp 2138 4392
imp 4393 77
* 265 3445
s 4395
= 87 4396
imp 4397 77
all 4398
imp 4399 77
* 1 4396
+ 4401 17
= 3180 4402
imp 4403 77
all 4404
imp 4405 77
imp 4406 77
imp 4400 4407
imp 4408 77
* 265 4124
s 4410
= 7 4411
imp 4412 77
all 4413
imp 4414 77
* 1 4411
+ 4416 5
= 3772 4417
imp 4418 77
all 4419
imp 4420 77
imp 4421 77
imp 4415 4422
imp 4423 77
imp 4424 1707
imp 4425 77
imp 4426 77
imp 4409 4427
imp 4428 77
imp 4429 77
all 4430
imp 4431 77
imp 4432 77
all 4433
imp 4434 77
imp 4394 4435
imp 751 4436
all 4437
all 4438
= 87 4411
imp 4440 77
all 4441
imp 4442 77
+ 4416 17
= 3772 4444
imp 4445 77
all 4446
imp 4447 77
imp 4448 77
imp 4443 4449
imp 4450 77
= 7 4396
imp 4452 77
all 4453
imp 4454 77
+ 4401 5
= 3180 4456
imp 4457 77
all 4458
imp 4459 77
imp 4460 77
imp 4455 4461
imp 4462 77
imp 4463 1707
imp 4464 77
imp 4465 77
imp 4451 4466
imp 4467 77
imp 4468 77
all 4469
imp 4470 77
imp 4471 77
all 4472
imp 4473 77
imp 1792 4474
imp 751 4475
all 4476
all 4477
= 326 2206
imp 4479 77
all 4480
imp 4481 77
imp 4482 77
imp 2205 4483
imp 4484 77
= 326 2218
imp 4486 77
all 4487
imp 4488 77
imp 4489 77
imp 2217 4490
imp 4491 77
= 326 2230
imp 4493 77
all 4494
imp 4495 77
imp 4496 77
imp 2229 4497
imp 4498 77
v n33
+ 17 4500
= 149 4501
+ 2264 4500
= 4503 2022
+ 2107 4500
= 2104 4505
imp 4506 77
imp 4504 4507
imp 4508 77
imp 4509 77
imp 4502 4510
imp 4511 77
imp 4512 77
imp 2261 4513
imp 4514 77
imp 4515 77
imp 2003 4516
imp 4517 77
imp 4518 77
imp 2249 4519
imp 4520 77
imp 4521 77
imp 4499 4522
imp 4523 77
imp 4524 77
imp 4492 4525
imp 4526 77
imp 4527 77
imp 4485 4528
imp 4529 77
imp 4530 77
imp 4478 4531
imp 4532 77
imp 4533 77
imp 4439 4534
imp 4535 77
imp 4536 77
imp 4387 4537
imp 4538 77
imp 4539 77
all 4540
imp 4541 77
imp 4542 77
all 4543
imp 4544 77
imp 4545 77
all 4546
imp 4547 77
imp 4548 77
all 4549
imp 4550 77
imp 4551 77
all 4552
imp 4553 77
imp 4554 77
all 4555
imp 4556 77
imp 4557 77
all 4558
imp 4559 77
imp 4560 77
all 4561
imp 4562 77
imp 4563 77
all 4564
imp 4565 77
spec 4191 282 2131
imp 3879 1004
imp 751 4568
all 4569
all 4570
* 86 3772
s 4572
= 7 4573
imp 4574 77
all 4575
imp 4576 77
* 1 4573
+ 4578 5
= 3445 4579
imp 4580 77
all 4581
imp 4582 77
imp 4583 77
imp 4577 4584
imp 4585 77
imp 4586 1068
imp 751 4587
all 4588
all 4589
s 3389
+ 4591 1
= 4592 774
imp 4593 77
all 4594
imp 4595 77
+ 779 3389
= 17 4597
imp 4598 77
all 4599
imp 4600 77
imp 4601 77
imp 4596 4602
imp 4603 77
imp 4604 77
imp 769 4605
imp 4606 77
imp 4607 77
imp 175 4608
imp 4609 77
imp 4610 77
all 4611
imp 4612 77
imp 4613 77
all 4614
imp 4615 77
imp 1118 3995
imp 4617 77
imp 4618 77
imp 264 4619
imp 4620 77
imp 4621 77
all 4622
imp 4623 77
imp 4624 77
all 4625
imp 4626 77
* 220 3025
s 4628
= 87 4629
imp 4630 77
all 4631
imp 4632 77
* 1 4629
+ 4634 17
= 3037 4635
imp 4636 77
all 4637
imp 4638 77
imp 4639 77
imp 4633 4640
imp 4641 77
imp 4642 1250
imp 4643 77
imp 4644 77
all 4645
imp 4646 77
imp 4647 77
all 4648
imp 4649 77
imp 4650 631
imp 4651 77
imp 4652 77
imp 298 4653
imp 4654 77
imp 4655 77
all 4656
imp 4657 77
imp 4658 77
all 4659
imp 4660 77
imp 1122 4661
all 4662
imp 4663 77
imp 1295 4664
imp 4665 77
imp 4666 77
imp 264 4667
imp 4668 77
imp 4669 77
all 4670
imp 4671 77
imp 4672 77
all 4673
imp 4674 77
* 17 3389
+ 1 4676
= 5 4677
imp 4675 4678
imp 4627 4679
imp 1103 4680
all 4681
all 4682
all 4683
imp 4684 77
imp 4616 4685
imp 4686 77
imp 4687 77
imp 4590 4688
imp 4689 77
imp 4690 77
imp 4571 4691
imp 4692 77
imp 4693 77
imp 747 4694
imp 4695 77
imp 4696 77
all 4697
imp 4698 77
imp 4699 77
all 4700
imp 4701 77
imp 4702 77
all 4703
imp 4704 77
imp 4705 77
all 4706
imp 4707 77
* 265 4500
s 4709
= 7 4710
imp 4711 77
all 4712
imp 4713 77
* 1 4710
+ 4715 5
= 4124 4716
imp 4717 77
all 4718
imp 4719 77
imp 4720 77
imp 4714 4721
imp 4722 77
imp 4723 1707
imp 4724 77
imp 4725 77
imp 4096 4726
imp 4727 77
imp 4728 77
all 4729
imp 4730 77
imp 4731 77
all 4732
imp 4733 77
imp 766 4734
imp 751 4735
all 4736
all 4737
= 87 4710
imp 4739 77
all 4740
imp 4741 77
+ 4715 17
= 4124 4743
imp 4744 77
all 4745
imp 4746 77
imp 4747 77
imp 4742 4748
imp 4749 77
imp 4750 4072
imp 4751 77
imp 4752 77
all 4753
imp 4754 77
imp 4755 77
all 4756
imp 4757 77
imp 1792 4758
imp 751 4759
all 4760
all 4761
* 39 306
s 4763
= 325 4764
imp 4765 77
all 4766
imp 4767 77
* 1 4764
+ 4769 125
= 1015 4770
imp 4771 77
all 4772
imp 4773 77
imp 4774 77
imp 4768 4775
imp 4776 77
* 117 306
s 4778
= 221 4779
imp 4780 77
all 4781
imp 4782 77
* 1 4779
+ 4784 149
= 1015 4785
imp 4786 77
all 4787
imp 4788 77
imp 4789 77
imp 4783 4790
imp 4791 77
* 118 306
s 4793
= 266 4794
imp 4795 77
all 4796
imp 4797 77
* 1 4794
+ 4799 142
= 1015 4800
imp 4801 77
all 4802
imp 4803 77
imp 4804 77
imp 4798 4805
imp 4806 77
v n32
+ 17 4808
= 149 4809
+ 2264 4808
= 4811 2022
+ 2107 4808
= 2104 4813
imp 4814 77
imp 4812 4815
imp 4816 77
imp 4817 77
imp 4810 4818
imp 4819 77
imp 4820 77
imp 2261 4821
imp 4822 77
imp 4823 77
imp 2003 4824
imp 4825 77
imp 4826 77
imp 2249 4827
imp 4828 77
imp 4829 77
imp 4807 4830
imp 4831 77
imp 4832 77
imp 4792 4833
imp 4834 77
imp 4835 77
imp 4777 4836
imp 4837 77
imp 4838 77
imp 4762 4839
imp 4840 77
imp 4841 77
imp 4738 4842
imp 4843 77
imp 4844 77
imp 4708 4845
imp 4846 77
imp 4847 77
all 4848
imp 4849 77
imp 4850 77
all 4851
imp 4852 77
imp 4853 77
all 4854
imp 4855 77
imp 4856 77
all 4857
imp 4858 77
imp 4859 77
all 4860
imp 4861 77
imp 4862 77
all 4863
imp 4864 77
imp 4865 77
all 4866
imp 4867 77
imp 4868 77
all 4869
imp 4870 77
spec 4564 222 2131
imp 4228 1004
imp 751 4873
all 4874
all 4875
* 86 4124
s 4877
= 7 4878
imp 4879 77
all 4880
imp 4881 77
* 1 4878
+ 4883 5
= 3772 4884
imp 4885 77
all 4886
imp 4887 77
imp 4888 77
imp 4882 4889
imp 4890 77
imp 4891 1068
imp 751 4892
all 4893
all 4894
s 2942
+ 4896 1
= 4897 774
imp 4898 77
all 4899
imp 4900 77
+ 779 2942
= 17 4902
imp 4903 77
all 4904
imp 4905 77
imp 4906 77
imp 4901 4907
imp 4908 77
imp 4909 77
imp 769 4910
imp 4911 77
imp 4912 77
imp 175 4913
imp 4914 77
imp 4915 77
all 4916
imp 4917 77
imp 4918 77
all 4919
imp 4920 77
imp 1118 4343
imp 4922 77
imp 4923 77
imp 264 4924
imp 4925 77
imp 4926 77
all 4927
imp 4928 77
imp 4929 77
all 4930
imp 4931 77
* 220 3266
s 4933
= 87 4934
imp 4935 77
all 4936
imp 4937 77
* 1 4934
+ 4939 17
= 3025 4940
imp 4941 77
all 4942
imp 4943 77
imp 4944 77
imp 4938 4945
imp 4946 77
imp 4947 1250
imp 4948 77
imp 4949 77
all 4950
imp 4951 77
imp 4952 77
all 4953
imp 4954 77
imp 4955 631
imp 4956 77
imp 4957 77
imp 298 4958
imp 4959 77
imp 4960 77
all 4961
imp 4962 77
imp 4963 77
all 4964
imp 4965 77
imp 1122 4966
all 4967
imp 4968 77
imp 1295 4969
imp 4970 77
imp 4971 77
imp 264 4972
imp 4973 77
imp 4974 77
all 4975
imp 4976 77
imp 4977 77
all 4978
imp 4979 77
* 17 2942
+ 1 4981
= 5 4982
imp 4980 4983
imp 4932 4984
imp 1103 4985
all 4986
all 4987
all 4988
imp 4989 77
imp 4921 4990
imp 4991 77
imp 4992 77
imp 4895 4993
imp 4994 77
imp 4995 77
imp 4876 4996
imp 4997 77
imp 4998 77
imp 747 4999
imp 5000 77
imp 5001 77
all 5002
imp 5003 77
imp 5004 77
all 5005
imp 5006 77
imp 5007 77
all 5008
imp 5009 77
imp 5010 77
all 5011
imp 5012 77
* 86 1015
s 5014
= 7 5015
imp 5016 77
all 5017
imp 5018 77
* 1 5015
+ 5020 5
= 326 5021
imp 5022 77
all 5023
imp 5024 77
imp 5025 77
imp 5019 5026
imp 5027 77
* 265 4808
s 5029
= 7 5030
imp 5031 77
all 5032
imp 5033 77
* 1 5030
+ 5035 5
= 4500 5036
imp 5037 77
all 5038
imp 5039 77
imp 5040 77
imp 5034 5041
imp 5042 77
imp 5043 1707
imp 5044 77
imp 5045 77
imp 4451 5046
imp 5047 77
imp 5048 77
all 5049
imp 5050 77
imp 5051 77
all 5052
imp 5053 77
imp 5028 5054
imp 751 5055
all 5056
all 5057
= 306 1785
imp 5059 77
all 5060
imp 5061 77
imp 5062 77
imp 1783 5063
imp 5064 77
= 87 5030
imp 5066 77
all 5067
imp 5068 77
+ 5035 17
= 4500 5070
imp 5071 77
all 5072
imp 5073 77
imp 5074 77
imp 5069 5075
imp 5076 77
imp 5077 4427
imp 5078 77
imp 5079 77
all 5080
imp 5081 77
imp 5082 77
all 5083
imp 5084 77
imp 5065 5085
imp 751 5086
all 5087
all 5088
* 39 299
s 5090
= 325 5091
imp 5092 77
all 5093
imp 5094 77
* 1 5091
+ 5096 125
= 306 5097
imp 5098 77
all 5099
imp 5100 77
imp 5101 77
imp 5095 5102
imp 5103 77
* 117 299
s 5105
= 221 5106
imp 5107 77
all 5108
imp 5109 77
* 1 5106
+ 5111 149
= 306 5112
imp 5113 77
all 5114
imp 5115 77
imp 5116 77
imp 5110 5117
imp 5118 77
* 118 299
s 5120
= 266 5121
imp 5122 77
all 5123
imp 5124 77
* 1 5121
+ 5126 142
= 306 5127
imp 5128 77
all 5129
imp 5130 77
imp 5131 77
imp 5125 5132
imp 5133 77
= 482 2242
imp 5135 77
all 5136
imp 5137 77
imp 5138 77
imp 2241 5139
imp 5140 77
= 482 1996
imp 5142 77
all 5143
imp 5144 77
imp 5145 77
imp 1994 5146
imp 5147 77
= 482 2254
imp 5149 77
all 5150
imp 5151 77
imp 5152 77
imp 2253 5153
imp 5154 77
v n31
+ 17 5156
= 149 5157
+ 2264 5156
= 5159 2022
+ 2107 5156
= 2104 5161
imp 5162 77
imp 5160 5163
imp 5164 77
imp 5165 77
imp 5158 5166
imp 5167 77
imp 5168 77
imp 5155 5169
imp 5170 77
imp 5171 77
imp 5148 5172
imp 5173 77
imp 5174 77
imp 5141 5175
imp 5176 77
imp 5177 77
imp 5134 5178
imp 5179 77
imp 5180 77
imp 5119 5181
imp 5182 77
imp 5183 77
imp 5104 5184
imp 5185 77
imp 5186 77
imp 5089 5187
imp 5188 77
imp 5189 77
imp 5058 5190
imp 5191 77
imp 5192 77
imp 5013 5193
imp 5194 77
imp 5195 77
all 5196
imp 5197 77
imp 5198 77
all 5199
imp 5200 77
imp 5201 77
all 5202
imp 5203 77
imp 5204 77
all 5205
imp 5206 77
imp 5207 77
all 5208
imp 5209 77
imp 5210 77
all 5211
imp 5212 77
imp 5213 77
all 5214
imp 5215 77
spec 4869 132 2131
imp 4586 1004
imp 751 5218
all 5219
all 5220
* 86 4500
s 5222
= 7 5223
imp 5224 77
all 5225
imp 5226 77
* 1 5223
+ 5228 5
= 4124 5229
imp 5230 77
all 5231
imp 5232 77
imp 5233 77
imp 5227 5234
imp 5235 77
imp 5236 1068
imp 751 5237
all 5238
all 5239
s 3180
+ 5241 1
= 5242 774
imp 5243 77
all 5244
imp 5245 77
+ 779 3180
= 17 5247
imp 5248 77
all 5249
imp 5250 77
imp 5251 77
imp 5246 5252
imp 5253 77
imp 5254 77
imp 769 5255
imp 5256 77
imp 5257 77
imp 175 5258
imp 5259 77
imp 5260 77
all 5261
imp 5262 77
imp 5263 77
all 5264
imp 5265 77
imp 1118 4664
imp 5267 77
imp 5268 77
imp 264 5269
imp 5270 77
imp 5271 77
all 5272
imp 5273 77
imp 5274 77
all 5275
imp 5276 77
* 220 3138
s 5278
= 87 5279
imp 5280 77
all 5281
imp 5282 77
* 1 5279
+ 5284 17
= 3266 5285
imp 5286 77
all 5287
imp 5288 77
imp 5289 77
imp 5283 5290
imp 5291 77
imp 5292 1250
imp 5293 77
imp 5294 77
all 5295
imp 5296 77
imp 5297 77
all 5298
imp 5299 77
imp 5300 631
imp 5301 77
imp 5302 77
imp 298 5303
imp 5304 77
imp 5305 77
all 5306
imp 5307 77
imp 5308 77
all 5309
imp 5310 77
imp 1122 5311
all 5312
imp 5313 77
imp 1295 5314
imp 5315 77
imp 5316 77
imp 264 5317
imp 5318 77
imp 5319 77
all 5320
imp 5321 77
imp 5322 77
all 5323
imp 5324 77
* 17 3180
+ 1 5326
= 5 5327
imp 5325 5328
imp 5277 5329
imp 1103 5330
all 5331
all 5332
all 5333
imp 5334 77
imp 5266 5335
imp 5336 77
imp 5337 77
imp 5240 5338
imp 5339 77
imp 5340 77
imp 5221 5341
imp 5342 77
imp 5343 77
imp 747 5344
imp 5345 77
imp 5346 77
all 5347
imp 5348 77
imp 5349 77
all 5350
imp 5351 77
imp 5352 77
all 5353
imp 5354 77
imp 5355 77
all 5356
imp 5357 77
* 265 5156
s 5359
= 7 5360
imp 5361 77
all 5362
imp 5363 77
* 1 5360
+ 5365 5
= 4808 5366
imp 5367 77
all 5368
imp 5369 77
imp 5370 77
imp 5364 5371
imp 5372 77
imp 5373 1707
imp 5374 77
imp 5375 77
imp 4750 5376
imp 5377 77
imp 5378 77
all 5379
imp 5380 77
imp 5381 77
all 5382
imp 5383 77
imp 1024 5384
imp 751 5385
all 5386
all 5387
* 86 482
s 5389
= 7 5390
imp 5391 77
all 5392
imp 5393 77
* 1 5390
+ 5395 5
= 299 5396
imp 5397 77
all 5398
imp 5399 77
imp 5400 77
imp 5394 5401
imp 5402 77
= 87 5360
imp 5404 77
all 5405
imp 5406 77
+ 5365 17
= 4808 5408
imp 5409 77
all 5410
imp 5411 77
imp 5412 77
imp 5407 5413
imp 5414 77
imp 5415 4726
imp 5416 77
imp 5417 77
all 5418
imp 5419 77
imp 5420 77
all 5421
imp 5422 77
imp 5403 5423
imp 751 5424
all 5425
all 5426
* 39 482
s 5428
= 325 5429
imp 5430 77
all 5431
imp 5432 77
* 1 5429
+ 5434 125
= 299 5435
imp 5436 77
all 5437
imp 5438 77
imp 5439 77
imp 5433 5440
imp 5441 77
* 117 482
s 5443
= 221 5444
imp 5445 77
all 5446
imp 5447 77
* 1 5444
+ 5449 149
= 299 5450
imp 5451 77
all 5452
imp 5453 77
imp 5454 77
imp 5448 5455
imp 5456 77
* 118 482
s 5458
= 266 5459
imp 5460 77
all 5461
imp 5462 77
* 1 5459
+ 5464 142
= 299 5465
imp 5466 77
all 5467
imp 5468 77
imp 5469 77
imp 5463 5470
imp 5471 77
= 116 1379
imp 5473 77
all 5474
imp 5475 77
+ 1384 114
= 669 5477
imp 5478 77
all 5479
imp 5480 77
imp 5481 77
imp 5476 5482
imp 5483 77
= 87 1395
imp 5485 77
all 5486
imp 5487 77
+ 1400 17
= 669 5489
imp 5490 77
all 5491
imp 5492 77
imp 5493 77
imp 5488 5494
imp 5495 77
= 7 1411
imp 5497 77
all 5498
imp 5499 77
+ 1416 5
= 669 5501
imp 5502 77
all 5503
imp 5504 77
imp 5505 77
imp 5500 5506
imp 5507 77
v n30
+ 17 5509
= 149 5510
+ 2264 5509
= 5512 2022
+ 2107 5509
= 2104 5514
imp 5515 77
imp 5513 5516
imp 5517 77
imp 5518 77
imp 5511 5519
imp 5520 77
imp 5521 77
imp 5508 5522
imp 5523 77
imp 5524 77
imp 5496 5525
imp 5526 77
imp 5527 77
imp 5484 5528
imp 5529 77
imp 5530 77
imp 5472 5531
imp 5532 77
imp 5533 77
imp 5457 5534
imp 5535 77
imp 5536 77
imp 5442 5537
imp 5538 77
imp 5539 77
imp 5427 5540
imp 5541 77
imp 5542 77
imp 5388 5543
imp 5544 77
imp 5545 77
imp 5358 5546
imp 5547 77
imp 5548 77
all 5549
imp 5550 77
imp 5551 77
all 5552
imp 5553 77
imp 5554 77
all 5555
imp 5556 77
imp 5557 77
all 5558
imp 5559 77
imp 5560 77
all 5561
imp 5562 77
imp 5563 77
all 5564
imp 5565 77
spec 5214 125 2131
imp 4891 1004
imp 751 5568
all 5569
all 5570
* 86 4808
s 5572
= 7 5573
imp 5574 77
all 5575
imp 5576 77
* 1 5573
+ 5578 5
= 4500 5579
imp 5580 77
all 5581
imp 5582 77
imp 5583 77
imp 5577 5584
imp 5585 77
imp 5586 1068
imp 751 5587
all 5588
all 5589
s 3445
+ 5591 1
= 5592 774
imp 5593 77
all 5594
imp 5595 77
+ 779 3445
= 17 5597
imp 5598 77
all 5599
imp 5600 77
imp 5601 77
imp 5596 5602
imp 5603 77
imp 5604 77
imp 769 5605
imp 5606 77
imp 5607 77
imp 175 5608
imp 5609 77
imp 5610 77
all 5611
imp 5612 77
imp 5613 77
all 5614
imp 5615 77
imp 1118 4969
imp 5617 77
imp 5618 77
imp 264 5619
imp 5620 77
imp 5621 77
all 5622
imp 5623 77
imp 5624 77
all 5625
imp 5626 77
* 220 3396
s 5628
= 87 5629
imp 5630 77
all 5631
imp 5632 77
* 1 5629
+ 5634 17
= 3138 5635
imp 5636 77
all 5637
imp 5638 77
imp 5639 77
imp 5633 5640
imp 5641 77
imp 5642 1250
imp 5643 77
imp 5644 77
all 5645
imp 5646 77
imp 5647 77
all 5648
imp 5649 77
imp 5650 631
imp 5651 77
imp 5652 77
imp 298 5653
imp 5654 77
imp 5655 77
all 5656
imp 5657 77
imp 5658 77
all 5659
imp 5660 77
imp 1122 5661
all 5662
imp 5663 77
imp 1295 5664
imp 5665 77
imp 5666 77
imp 264 5667
imp 5668 77
imp 5669 77
all 5670
imp 5671 77
imp 5672 77
all 5673
imp 5674 77
* 17 3445
+ 1 5676
= 5 5677
imp 5675 5678
imp 5627 5679
imp 1103 5680
all 5681
all 5682
all 5683
imp 5684 77
imp 5616 5685
imp 5686 77
imp 5687 77
imp 5590 5688
imp 5689 77
imp 5690 77
imp 5571 5691
imp 5692 77
imp 5693 77
imp 747 5694
imp 5695 77
imp 5696 77
all 5697
imp 5698 77
imp 5699 77
all 5700
imp 5701 77
imp 5702 77
all 5703
imp 5704 77
imp 5705 77
all 5706
imp 5707 77
* 86 299
s 5709
= 7 5710
imp 5711 77
all 5712
imp 5713 77
* 1 5710
+ 5715 5
= 306 5716
imp 5717 77
all 5718
imp 5719 77
imp 5720 77
imp 5714 5721
imp 5722 77
* 265 5509
s 5724
= 7 5725
imp 5726 77
all 5727
imp 5728 77
* 1 5725
+ 5730 5
= 5156 5731
imp 5732 77
all 5733
imp 5734 77
imp 5735 77
imp 5729 5736
imp 5737 77
imp 5738 1707
imp 5739 77
imp 5740 77
imp 5077 5741
imp 5742 77
imp 5743 77
all 5744
imp 5745 77
imp 5746 77
all 5747
imp 5748 77
imp 5723 5749
imp 751 5750
all 5751
all 5752
* 86 669
s 5754
= 7 5755
imp 5756 77
all 5757
imp 5758 77
* 1 5755
+ 5760 5
= 482 5761
imp 5762 77
all 5763
imp 5764 77
imp 5765 77
imp 5759 5766
imp 5767 77
= 87 5725
imp 5769 77
all 5770
imp 5771 77
+ 5730 17
= 5156 5773
imp 5774 77
all 5775
imp 5776 77
imp 5777 77
imp 5772 5778
imp 5779 77
imp 5780 5046
imp 5781 77
imp 5782 77
all 5783
imp 5784 77
imp 5785 77
all 5786
imp 5787 77
imp 5768 5788
imp 751 5789
all 5790
all 5791
+ 365 1
* 39 669
s 5794
= 5793 5795
imp 5796 77
all 5797
imp 5798 77
* 1 5795
+ 5800 364
= 482 5801
imp 5802 77
all 5803
imp 5804 77
imp 5805 77
imp 5799 5806
imp 5807 77
* 117 669
s 5809
= 221 5810
imp 5811 77
all 5812
imp 5813 77
* 1 5810
+ 5815 149
= 482 5816
imp 5817 77
all 5818
imp 5819 77
imp 5820 77
imp 5814 5821
imp 5822 77
* 118 669
s 5824
= 266 5825
imp 5826 77
all 5827
imp 5828 77
* 1 5825
+ 5830 142
= 482 5831
imp 5832 77
all 5833
imp 5834 77
imp 5835 77
imp 5829 5836
imp 5837 77
* 39 431
s 5839
= 116 5840
imp 5841 77
all 5842
imp 5843 77
* 1 5840
+ 5845 114
= 355 5846
imp 5847 77
all 5848
imp 5849 77
imp 5850 77
imp 5844 5851
imp 5852 77
* 117 431
s 5854
= 87 5855
imp 5856 77
all 5857
imp 5858 77
* 1 5855
+ 5860 17
= 355 5861
imp 5862 77
all 5863
imp 5864 77
imp 5865 77
imp 5859 5866
imp 5867 77
* 118 431
s 5869
= 7 5870
imp 5871 77
all 5872
imp 5873 77
* 1 5870
+ 5875 5
= 355 5876
imp 5877 77
all 5878
imp 5879 77
imp 5880 77
imp 5874 5881
imp 5882 77
v n29
+ 17 5884
= 176 5885
+ 2264 5884
= 5887 2022
+ 2107 5884
= 2104 5889
imp 5890 77
imp 5888 5891
imp 5892 77
imp 5893 77
imp 5886 5894
imp 5895 77
imp 5896 77
imp 5883 5897
imp 5898 77
imp 5899 77
imp 5868 5900
imp 5901 77
imp 5902 77
imp 5853 5903
imp 5904 77
imp 5905 77
imp 5838 5906
imp 5907 77
imp 5908 77
imp 5823 5909
imp 5910 77
imp 5911 77
imp 5808 5912
imp 5913 77
imp 5914 77
imp 5792 5915
imp 5916 77
imp 5917 77
imp 5753 5918
imp 5919 77
imp 5920 77
imp 5708 5921
imp 5922 77
imp 5923 77
all 5924
imp 5925 77
imp 5926 77
all 5927
imp 5928 77
imp 5929 77
all 5930
imp 5931 77
imp 5932 77
all 5933
imp 5934 77
imp 5935 77
all 5936
imp 5937 77
spec 5564 149 2131
imp 5236 1004
imp 751 5940
all 5941
all 5942
* 86 5156
s 5944
= 7 5945
imp 5946 77
all 5947
imp 5948 77
* 1 5945
+ 5950 5
= 4808 5951
imp 5952 77
all 5953
imp 5954 77
imp 5955 77
imp 5949 5956
imp 5957 77
imp 5958 1068
imp 751 5959
all 5960
all 5961
s 3772
+ 5963 1
= 5964 774
imp 5965 77
all 5966
imp 5967 77
+ 779 3772
= 17 5969
imp 5970 77
all 5971
imp 5972 77
imp 5973 77
imp 5968 5974
imp 5975 77
imp 5976 77
imp 769 5977
imp 5978 77
imp 5979 77
imp 175 5980
imp 5981 77
imp 5982 77
all 5983
imp 5984 77
imp 5985 77
all 5986
imp 5987 77
imp 1118 5314
imp 5989 77
imp 5990 77
imp 264 5991
imp 5992 77
imp 5993 77
all 5994
imp 5995 77
imp 5996 77
all 5997
imp 5998 77
* 220 3389
s 6000
= 87 6001
imp 6002 77
all 6003
imp 6004 77
* 1 6001
+ 6006 17
= 3396 6007
imp 6008 77
all 6009
imp 6010 77
imp 6011 77
imp 6005 6012
imp 6013 77
imp 6014 1250
imp 6015 77
imp 6016 77
all 6017
imp 6018 77
imp 6019 77
all 6020
imp 6021 77
imp 6022 631
imp 6023 77
imp 6024 77
imp 298 6025
imp 6026 77
imp 6027 77
all 6028
imp 6029 77
imp 6030 77
all 6031
imp 6032 77
imp 1122 6033
all 6034
imp 6035 77
imp 1295 6036
imp 6037 77
imp 6038 77
imp 264 6039
imp 6040 77
imp 6041 77
all 6042
imp 6043 77
imp 6044 77
all 6045
imp 6046 77
* 17 3772
+ 1 6048
= 5 6049
imp 6047 6050
imp 5999 6051
imp 1103 6052
all 6053
all 6054
all 6055
imp 6056 77
imp 5988 6057
imp 6058 77
imp 6059 77
imp 5962 6060
imp 6061 77
imp 6062 77
imp 5943 6063
imp 6064 77
imp 6065 77
imp 747 6066
imp 6067 77
imp 6068 77
all 6069
imp 6070 77
imp 6071 77
all 6072
imp 6073 77
imp 6074 77
all 6075
imp 6076 77
imp 6077 77
all 6078
imp 6079 77
* 265 5884
s 6081
= 7 6082
imp 6083 77
all 6084
imp 6085 77
* 1 6082
+ 6087 5
= 5509 6088
imp 6089 77
all 6090
imp 6091 77
imp 6092 77
imp 6086 6093
imp 6094 77
imp 6095 1707
imp 6096 77
imp 6097 77
imp 5415 6098
imp 6099 77
imp 6100 77
all 6101
imp 6102 77
imp 6103 77
all 6104
imp 6105 77
imp 5403 6106
imp 751 6107
all 6108
all 6109
* 86 355
s 6111
= 7 6112
imp 6113 77
all 6114
imp 6115 77
* 1 6112
+ 6117 5
= 669 6118
imp 6119 77
all 6120
imp 6121 77
imp 6122 77
imp 6116 6123
imp 6124 77
= 87 6082
imp 6126 77
all 6127
imp 6128 77
+ 6087 17
= 5509 6130
imp 6131 77
all 6132
imp 6133 77
imp 6134 77
imp 6129 6135
imp 6136 77
imp 6137 5376
imp 6138 77
imp 6139 77
all 6140
imp 6141 77
imp 6142 77
all 6143
imp 6144 77
imp 6125 6145
imp 751 6146
all 6147
all 6148
= 1409 1395
imp 6150 77
all 6151
imp 6152 77
+ 1400 222
= 669 6154
imp 6155 77
all 6156
imp 6157 77
imp 6158 77
imp 6153 6159
imp 6160 77
= 266 1411
imp 6162 77
all 6163
imp 6164 77
+ 1416 142
= 669 6166
imp 6167 77
all 6168
imp 6169 77
imp 6170 77
imp 6165 6171
imp 6172 77
= 116 1456
imp 6174 77
all 6175
imp 6176 77
+ 1461 114
= 431 6178
imp 6179 77
all 6180
imp 6181 77
imp 6182 77
imp 6177 6183
imp 6184 77
= 87 1471
imp 6186 77
all 6187
imp 6188 77
+ 1476 17
= 431 6190
imp 6191 77
all 6192
imp 6193 77
imp 6194 77
imp 6189 6195
imp 6196 77
= 7 1486
imp 6198 77
all 6199
imp 6200 77
+ 1491 5
= 431 6202
imp 6203 77
all 6204
imp 6205 77
imp 6206 77
imp 6201 6207
imp 6208 77
+ 17 1130
= 282 6210
+ 1989 1130
= 6212 2022
+ 2107 1130
= 2104 6214
imp 6215 77
imp 6213 6216
imp 6217 77
imp 6218 77
imp 6211 6219
imp 6220 77
imp 6221 77
imp 6209 6222
imp 6223 77
imp 6224 77
imp 6197 6225
imp 6226 77
imp 6227 77
imp 6185 6228
imp 6229 77
imp 6230 77
imp 6173 6231
imp 6232 77
imp 6233 77
imp 6161 6234
imp 6235 77
imp 6236 77
imp 1392 6237
imp 6238 77
imp 6239 77
imp 6149 6240
imp 6241 77
imp 6242 77
imp 6110 6243
imp 6244 77
imp 6245 77
imp 6080 6246
imp 6247 77
imp 6248 77
all 6249
imp 6250 77
imp 6251 77
all 6252
imp 6253 77
imp 6254 77
all 6255
imp 6256 77
imp 6257 77
all 6258
imp 6259 77
spec 5936 114 2131
imp 5586 1004
imp 751 6262
all 6263
all 6264
* 86 5509
s 6266
= 7 6267
imp 6268 77
all 6269
imp 6270 77
* 1 6267
+ 6272 5
= 5156 6273
imp 6274 77
all 6275
imp 6276 77
imp 6277 77
imp 6271 6278
imp 6279 77
imp 6280 1068
imp 751 6281
all 6282
all 6283
s 4124
+ 6285 1
= 6286 774
imp 6287 77
all 6288
imp 6289 77
+ 779 4124
= 17 6291
imp 6292 77
all 6293
imp 6294 77
imp 6295 77
imp 6290 6296
imp 6297 77
imp 6298 77
imp 769 6299
imp 6300 77
imp 6301 77
imp 175 6302
imp 6303 77
imp 6304 77
all 6305
imp 6306 77
imp 6307 77
all 6308
imp 6309 77
imp 1118 5664
imp 6311 77
imp 6312 77
imp 264 6313
imp 6314 77
imp 6315 77
all 6316
imp 6317 77
imp 6318 77
all 6319
imp 6320 77
* 220 2942
s 6322
= 87 6323
imp 6324 77
all 6325
imp 6326 77
* 1 6323
+ 6328 17
= 3389 6329
imp 6330 77
all 6331
imp 6332 77
imp 6333 77
imp 6327 6334
imp 6335 77
imp 6336 1250
imp 6337 77
imp 6338 77
all 6339
imp 6340 77
imp 6341 77
all 6342
imp 6343 77
imp 6344 631
imp 6345 77
imp 6346 77
imp 298 6347
imp 6348 77
imp 6349 77
all 6350
imp 6351 77
imp 6352 77
all 6353
imp 6354 77
imp 1122 6355
all 6356
imp 6357 77
imp 1295 6358
imp 6359 77
imp 6360 77
imp 264 6361
imp 6362 77
imp 6363 77
all 6364
imp 6365 77
imp 6366 77
all 6367
imp 6368 77
* 17 4124
+ 1 6370
= 5 6371
imp 6369 6372
imp 6321 6373
imp 1103 6374
all 6375
all 6376
all 6377
imp 6378 77
imp 6310 6379
imp 6380 77
imp 6381 77
imp 6284 6382
imp 6383 77
imp 6384 77
imp 6265 6385
imp 6386 77
imp 6387 77
imp 747 6388
imp 6389 77
imp 6390 77
all 6391
imp 6392 77
imp 6393 77
all 6394
imp 6395 77
imp 6396 77
all 6397
imp 6398 77
imp 6399 77
all 6400
imp 6401 77
* 265 1130
s 6403
= 7 6404
imp 6405 77
all 6406
imp 6407 77
* 1 6404
+ 6409 5
= 5884 6410
imp 6411 77
all 6412
imp 6413 77
imp 6414 77
imp 6408 6415
imp 6416 77
imp 6417 1707
imp 6418 77
imp 6419 77
imp 5780 6420
imp 6421 77
imp 6422 77
all 6423
imp 6424 77
imp 6425 77
all 6426
imp 6427 77
imp 5768 6428
imp 751 6429
all 6430
all 6431
* 86 431
s 6433
= 7 6434
imp 6435 77
all 6436
imp 6437 77
* 1 6434
+ 6439 5
= 355 6440
imp 6441 77
all 6442
imp 6443 77
imp 6444 77
imp 6438 6445
imp 6446 77
= 87 6404
imp 6448 77
all 6449
imp 6450 77
+ 6409 17
= 5884 6452
imp 6453 77
all 6454
imp 6455 77
imp 6456 77
imp 6451 6457
imp 6458 77
imp 6459 5741
imp 6460 77
imp 6461 77
all 6462
imp 6463 77
imp 6464 77
all 6465
imp 6466 77
imp 6447 6467
imp 751 6468
all 6469
all 6470
= 1393 5840
imp 6472 77
all 6473
imp 6474 77
+ 5845 282
= 355 6476
imp 6477 77
all 6478
imp 6479 77
imp 6480 77
imp 6475 6481
imp 6482 77
= 771 5855
imp 6484 77
all 6485
imp 6486 77
+ 5860 132
= 355 6488
imp 6489 77
all 6490
imp 6491 77
imp 6492 77
imp 6487 6493
imp 6494 77
= 221 5870
imp 6496 77
all 6497
imp 6498 77
+ 5875 149
= 355 6500
imp 6501 77
all 6502
imp 6503 77
imp 6504 77
imp 6499 6505
imp 6506 77
* 39 176
s 6508
= 116 6509
imp 6510 77
all 6511
imp 6512 77
* 1 6509
+ 6514 114
= 364 6515
imp 6516 77
all 6517
imp 6518 77
imp 6519 77
imp 6513 6520
imp 6521 77
* 117 176
s 6523
= 87 6524
imp 6525 77
all 6526
imp 6527 77
* 1 6524
+ 6529 17
= 364 6530
imp 6531 77
all 6532
imp 6533 77
imp 6534 77
imp 6528 6535
imp 6536 77
* 118 176
s 6538
= 7 6539
imp 6540 77
all 6541
imp 6542 77
* 1 6539
+ 6544 5
= 364 6545
imp 6546 77
all 6547
imp 6548 77
imp 6549 77
imp 6543 6550
imp 6551 77
+ 17 1123
= 222 6553
+ 2740 1123
= 6555 2022
* 772 142
+ 2107 1123
= 6557 6558
imp 6559 77
imp 6556 6560
imp 6561 77
imp 6562 77
imp 6554 6563
imp 6564 77
imp 6565 77
imp 6552 6566
imp 6567 77
imp 6568 77
imp 6537 6569
imp 6570 77
imp 6571 77
imp 6522 6572
imp 6573 77
imp 6574 77
imp 6507 6575
imp 6576 77
imp 6577 77
imp 6495 6578
imp 6579 77
imp 6580 77
imp 6483 6581
imp 6582 77
imp 6583 77
imp 6471 6584
imp 6585 77
imp 6586 77
imp 6432 6587
imp 6588 77
imp 6589 77
imp 6402 6590
imp 6591 77
imp 6592 77
all 6593
imp 6594 77
imp 6595 77
all 6596
imp 6597 77
imp 6598 77
all 6599
imp 6600 77
spec 6258 5 2131
imp 5958 1004
imp 751 6603
all 6604
all 6605
* 86 5884
s 6607
= 7 6608
imp 6609 77
all 6610
imp 6611 77
* 1 6608
+ 6613 5
= 5509 6614
imp 6615 77
all 6616
imp 6617 77
imp 6618 77
imp 6612 6619
imp 6620 77
imp 6621 1068
imp 751 6622
all 6623
all 6624
s 4500
+ 6626 1
= 6627 774
imp 6628 77
all 6629
imp 6630 77
+ 779 4500
= 17 6632
imp 6633 77
all 6634
imp 6635 77
imp 6636 77
imp 6631 6637
imp 6638 77
imp 6639 77
imp 769 6640
imp 6641 77
imp 6642 77
imp 175 6643
imp 6644 77
imp 6645 77
all 6646
imp 6647 77
imp 6648 77
all 6649
imp 6650 77
imp 1118 6036
imp 6652 77
imp 6653 77
imp 264 6654
imp 6655 77
imp 6656 77
all 6657
imp 6658 77
imp 6659 77
all 6660
imp 6661 77
* 220 3180
s 6663
= 87 6664
imp 6665 77
all 6666
imp 6667 77
* 1 6664
+ 6669 17
= 2942 6670
imp 6671 77
all 6672
imp 6673 77
imp 6674 77
imp 6668 6675
imp 6676 77
imp 6677 1250
imp 6678 77
imp 6679 77
all 6680
imp 6681 77
imp 6682 77
all 6683
imp 6684 77
imp 6685 631
imp 6686 77
imp 6687 77
imp 298 6688
imp 6689 77
imp 6690 77
all 6691
imp 6692 77
imp 6693 77
all 6694
imp 6695 77
imp 1122 6696
all 6697
imp 6698 77
imp 1295 6699
imp 6700 77
imp 6701 77
imp 264 6702
imp 6703 77
imp 6704 77
all 6705
imp 6706 77
imp 6707 77
all 6708
imp 6709 77
* 17 4500
+ 1 6711
= 5 6712
imp 6710 6713
imp 6662 6714
imp 1103 6715
all 6716
all 6717
all 6718
imp 6719 77
imp 6651 6720
imp 6721 77
imp 6722 77
imp 6625 6723
imp 6724 77
imp 6725 77
imp 6606 6726
imp 6727 77
imp 6728 77
imp 747 6729
imp 6730 77
imp 6731 77
all 6732
imp 6733 77
imp 6734 77
all 6735
imp 6736 77
imp 6737 77
all 6738
imp 6739 77
imp 6740 77
all 6741
imp 6742 77
* 265 1123
s 6744
= 7 6745
imp 6746 77
all 6747
imp 6748 77
* 1 6745
+ 6750 5
= 1130 6751
imp 6752 77
all 6753
imp 6754 77
imp 6755 77
imp 6749 6756
imp 6757 77
imp 6758 1707
imp 6759 77
imp 6760 77
imp 6137 6761
imp 6762 77
imp 6763 77
all 6764
imp 6765 77
imp 6766 77
all 6767
imp 6768 77
imp 6125 6769
imp 751 6770
all 6771
all 6772
= 87 6745
imp 6774 77
all 6775
imp 6776 77
+ 6750 17
= 1130 6778
imp 6779 77
all 6780
imp 6781 77
imp 6782 77
imp 6777 6783
imp 6784 77
imp 6785 6098
imp 6786 77
imp 6787 77
all 6788
imp 6789 77
imp 6790 77
all 6791
imp 6792 77
imp 2147 6793
imp 751 6794
all 6795
all 6796
= 1409 1456
imp 6798 77
all 6799
imp 6800 77
+ 1461 222
= 431 6802
imp 6803 77
all 6804
imp 6805 77
imp 6806 77
imp 6801 6807
imp 6808 77
= 325 1471
imp 6810 77
all 6811
imp 6812 77
+ 1476 125
= 431 6814
imp 6815 77
all 6816
imp 6817 77
imp 6818 77
imp 6813 6819
imp 6820 77
= 771 1905
imp 6822 77
all 6823
imp 6824 77
+ 1910 132
= 176 6826
imp 6827 77
all 6828
imp 6829 77
imp 6830 77
imp 6825 6831
imp 6832 77
= 87 1975
imp 6834 77
all 6835
imp 6836 77
+ 1980 17
= 176 6838
imp 6839 77
all 6840
imp 6841 77
imp 6842 77
imp 6837 6843
imp 6844 77
= 7 2060
imp 6846 77
all 6847
imp 6848 77
+ 2065 5
= 176 6850
imp 6851 77
all 6852
imp 6853 77
imp 6854 77
imp 6849 6855
imp 6856 77
+ 125 1302
= 132 6858
+ 2004 1302
= 6860 2022
+ 2107 1302
= 2104 6862
imp 6863 77
imp 6861 6864
imp 6865 77
imp 6866 77
imp 6859 6867
imp 6868 77
imp 6869 77
imp 6857 6870
imp 6871 77
imp 6872 77
imp 6845 6873
imp 6874 77
imp 6875 77
imp 6833 6876
imp 6877 77
imp 6878 77
imp 2058 6879
imp 6880 77
imp 6881 77
imp 6821 6882
imp 6883 77
imp 6884 77
imp 6809 6885
imp 6886 77
imp 6887 77
imp 6797 6888
imp 6889 77
imp 6890 77
imp 6773 6891
imp 6892 77
imp 6893 77
imp 6743 6894
imp 6895 77
imp 6896 77
all 6897
imp 6898 77
imp 6899 77
all 6900
imp 6901 77
spec 6599 142 2131
imp 6280 1004
imp 751 6904
all 6905
all 6906
* 86 1130
s 6908
= 7 6909
imp 6910 77
all 6911
imp 6912 77
* 1 6909
+ 6914 5
= 5884 6915
imp 6916 77
all 6917
imp 6918 77
imp 6919 77
imp 6913 6920
imp 6921 77
imp 6922 1068
imp 751 6923
all 6924
all 6925
s 4808
+ 6927 1
= 6928 774
imp 6929 77
all 6930
imp 6931 77
+ 779 4808
= 17 6933
imp 6934 77
all 6935
imp 6936 77
imp 6937 77
imp 6932 6938
imp 6939 77
imp 6940 77
imp 769 6941
imp 6942 77
imp 6943 77
imp 175 6944
imp 6945 77
imp 6946 77
all 6947
imp 6948 77
imp 6949 77
all 6950
imp 6951 77
imp 1118 6358
imp 6953 77
imp 6954 77
imp 264 6955
imp 6956 77
imp 6957 77
all 6958
imp 6959 77
imp 6960 77
all 6961
imp 6962 77
* 220 3445
s 6964
= 87 6965
imp 6966 77
all 6967
imp 6968 77
* 1 6965
+ 6970 17
= 3180 6971
imp 6972 77
all 6973
imp 6974 77
imp 6975 77
imp 6969 6976
imp 6977 77
imp 6978 1250
imp 6979 77
imp 6980 77
all 6981
imp 6982 77
imp 6983 77
all 6984
imp 6985 77
imp 6986 631
imp 6987 77
imp 6988 77
imp 298 6989
imp 6990 77
imp 6991 77
all 6992
imp 6993 77
imp 6994 77
all 6995
imp 6996 77
imp 1122 6997
all 6998
imp 6999 77
imp 1295 7000
imp 7001 77
imp 7002 77
imp 264 7003
imp 7004 77
imp 7005 77
all 7006
imp 7007 77
imp 7008 77
all 7009
imp 7010 77
* 17 4808
+ 1 7012
= 5 7013
imp 7011 7014
imp 6963 7015
imp 1103 7016
all 7017
all 7018
all 7019
imp 7020 77
imp 6952 7021
imp 7022 77
imp 7023 77
imp 6926 7024
imp 7025 77
imp 7026 77
imp 6907 7027
imp 7028 77
imp 7029 77
imp 747 7030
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
* 265 1302
s 7045
= 7 7046
imp 7047 77
all 7048
imp 7049 77
* 1 7046
+ 7051 5
= 1123 7052
imp 7053 77
all 7054
imp 7055 77
imp 7056 77
imp 7050 7057
imp 7058 77
imp 7059 1707
imp 7060 77
imp 7061 77
imp 6459 7062
imp 7063 77
imp 7064 77
all 7065
imp 7066 77
imp 7067 77
all 7068
imp 7069 77
imp 6447 7070
imp 751 7071
all 7072
all 7073
* 86 176
s 7075
= 7 7076
imp 7077 77
all 7078
imp 7079 77
* 1 7076
+ 7081 5
= 364 7082
imp 7083 77
all 7084
imp 7085 77
imp 7086 77
imp 7080 7087
imp 7088 77
= 87 7046
imp 7090 77
all 7091
imp 7092 77
+ 7051 17
= 1123 7094
imp 7095 77
all 7096
imp 7097 77
imp 7098 77
imp 7093 7099
imp 7100 77
imp 7101 6420
imp 7102 77
imp 7103 77
all 7104
imp 7105 77
imp 7106 77
all 7107
imp 7108 77
imp 7089 7109
imp 751 7110
all 7111
all 7112
= 771 6509
imp 7114 77
all 7115
imp 7116 77
+ 6514 132
= 364 7118
imp 7119 77
all 7120
imp 7121 77
imp 7122 77
imp 7117 7123
imp 7124 77
= 221 6524
imp 7126 77
all 7127
imp 7128 77
+ 6529 149
= 364 7130
imp 7131 77
all 7132
imp 7133 77
imp 7134 77
imp 7129 7135
imp 7136 77
= 116 6539
imp 7138 77
all 7139
imp 7140 77
+ 6544 114
= 364 7142
imp 7143 77
all 7144
imp 7145 77
imp 7146 77
imp 7141 7147
imp 7148 77
* 39 222
s 7150
= 325 7151
imp 7152 77
all 7153
imp 7154 77
* 1 7151
+ 7156 125
= 282 7157
imp 7158 77
all 7159
imp 7160 77
imp 7161 77
imp 7155 7162
imp 7163 77
s 1532
= 266 7165
imp 7166 77
all 7167
imp 7168 77
* 1 7165
+ 7170 142
= 282 7171
imp 7172 77
all 7173
imp 7174 77
imp 7175 77
imp 7169 7176
imp 7177 77
+ 149 436
= 125 7179
+ 2264 436
= 7181 1533
+ 2107 436
= 1537 7183
imp 7184 77
imp 7182 7185
imp 7186 77
imp 7187 77
imp 7180 7188
imp 7189 77
imp 7190 77
imp 2822 7191
imp 7192 77
imp 7193 77
imp 7178 7194
imp 7195 77
imp 7196 77
imp 7164 7197
imp 7198 77
imp 7199 77
imp 7149 7200
imp 7201 77
imp 7202 77
imp 7137 7203
imp 7204 77
imp 7205 77
imp 7125 7206
imp 7207 77
imp 7208 77
imp 7113 7209
imp 7210 77
imp 7211 77
imp 7074 7212
imp 7213 77
imp 7214 77
imp 7044 7215
imp 7216 77
imp 7217 77
all 7218
imp 7219 77
spec 6900 17 2131
imp 6621 1004
imp 751 7222
all 7223
all 7224
* 86 1123
s 7226
= 7 7227
imp 7228 77
all 7229
imp 7230 77
* 1 7227
+ 7232 5
= 1130 7233
imp 7234 77
all 7235
imp 7236 77
imp 7237 77
imp 7231 7238
imp 7239 77
imp 7240 1068
imp 751 7241
all 7242
all 7243
s 5156
+ 7245 1
= 7246 774
imp 7247 77
all 7248
imp 7249 77
+ 779 5156
= 17 7251
imp 7252 77
all 7253
imp 7254 77
imp 7255 77
imp 7250 7256
imp 7257 77
imp 7258 77
imp 769 7259
imp 7260 77
imp 7261 77
imp 175 7262
imp 7263 77
imp 7264 77
all 7265
imp 7266 77
imp 7267 77
all 7268
imp 7269 77
imp 1118 6699
imp 7271 77
imp 7272 77
imp 264 7273
imp 7274 77
imp 7275 77
all 7276
imp 7277 77
imp 7278 77
all 7279
imp 7280 77
* 220 3772
s 7282
= 87 7283
imp 7284 77
all 7285
imp 7286 77
* 1 7283
+ 7288 17
= 3445 7289
imp 7290 77
all 7291
imp 7292 77
imp 7293 77
imp 7287 7294
imp 7295 77
imp 7296 1250
imp 7297 77
imp 7298 77
all 7299
imp 7300 77
imp 7301 77
all 7302
imp 7303 77
imp 7304 631
imp 7305 77
imp 7306 77
imp 298 7307
imp 7308 77
imp 7309 77
all 7310
imp 7311 77
imp 7312 77
all 7313
imp 7314 77
imp 1122 7315
all 7316
imp 7317 77
imp 1295 7318
imp 7319 77
imp 7320 77
imp 264 7321
imp 7322 77
imp 7323 77
all 7324
imp 7325 77
imp 7326 77
all 7327
imp 7328 77
* 17 5156
+ 1 7330
= 5 7331
imp 7329 7332
imp 7281 7333
imp 1103 7334
all 7335
all 7336
all 7337
imp 7338 77
imp 7270 7339
imp 7340 77
imp 7341 77
imp 7244 7342
imp 7343 77
imp 7344 77
imp 7225 7345
imp 7346 77
imp 7347 77
imp 747 7348
imp 7349 77
imp 7350 77
all 7351
imp 7352 77
imp 7353 77
all 7354
imp 7355 77
imp 7356 77
all 7357
imp 7358 77
imp 7359 77
all 7360
imp 7361 77
* 265 436
s 7363
= 7 7364
imp 7365 77
all 7366
imp 7367 77
* 1 7364
+ 7369 5
= 1302 7370
imp 7371 77
all 7372
imp 7373 77
imp 7374 77
imp 7368 7375
imp 7376 77
imp 7377 1707
imp 7378 77
imp 7379 77
imp 6785 7380
imp 7381 77
imp 7382 77
all 7383
imp 7384 77
imp 7385 77
all 7386
imp 7387 77
imp 2147 7388
imp 751 7389
all 7390
all 7391
= 87 7364
imp 7393 77
all 7394
imp 7395 77
+ 7369 17
= 1302 7397
imp 7398 77
all 7399
imp 7400 77
imp 7401 77
imp 7396 7402
imp 7403 77
imp 7404 6761
imp 7405 77
imp 7406 77
all 7407
imp 7408 77
imp 7409 77
all 7410
imp 7411 77
imp 1792 7412
imp 751 7413
all 7414
all 7415
= 266 1975
imp 7417 77
all 7418
imp 7419 77
+ 1980 142
= 176 7421
imp 7422 77
all 7423
imp 7424 77
imp 7425 77
imp 7420 7426
imp 7427 77
= 87 2060
imp 7429 77
all 7430
imp 7431 77
+ 2065 17
= 176 7433
imp 7434 77
all 7435
imp 7436 77
imp 7437 77
imp 7432 7438
imp 7439 77
= 221 1920
imp 7441 77
all 7442
imp 7443 77
+ 1925 149
= 222 7445
imp 7446 77
all 7447
imp 7448 77
imp 7449 77
imp 7444 7450
imp 7451 77
= 116 1990
imp 7453 77
all 7454
imp 7455 77
+ 1995 114
= 222 7457
imp 7458 77
all 7459
imp 7460 77
imp 7461 77
imp 7456 7462
imp 7463 77
imp 2881 77
imp 2879 7465
imp 7466 77
imp 7467 77
imp 2877 7468
imp 7469 77
imp 7470 77
imp 2261 7471
imp 7472 77
imp 7473 77
imp 7464 7474
imp 7475 77
imp 7476 77
imp 7452 7477
imp 7478 77
imp 7479 77
imp 7440 7480
imp 7481 77
imp 7482 77
imp 7428 7483
imp 7484 77
imp 7485 77
imp 2213 7486
imp 7487 77
imp 7488 77
imp 7416 7489
imp 7490 77
imp 7491 77
imp 7392 7492
imp 7493 77
imp 7494 77
imp 7362 7495
imp 7496 77
spec 7218 1 2131
mp 7362 2131 2131
mp 7392 2131 2131
mp 7416 2131 2131
mp 2213 2131 2131
mp 7428 2131 2131
mp 7440 2131 2131
mp 7452 2131 2131
mp 7464 2131 2131
mp 2261 2131 2131
mp 2877 2131 2131
mp 2879 2131 2131
mp 2881 7509 2131
intro 7510
mp 7467 7508 7511
intro 7512
mp 7470 7507 7513
intro 7514
mp 7473 7506 7515
intro 7516
mp 7476 7505 7517
intro 7518
mp 7479 7504 7519
intro 7520
mp 7482 7503 7521
intro 7522
mp 7485 7502 7523
intro 7524
mp 7488 7501 7525
intro 7526
mp 7491 7500 7527
intro 7528
mp 7494 7499 7529
intro 7530
mp 7497 7498 7531
intro 7532
mp 7220 7221 7533
intro 7534
mp 6902 6903 7535
intro 7536
mp 6601 6602 7537
intro 7538
mp 6260 6261 7539
intro 7540
mp 5938 5939 7541
intro 7542
mp 5566 5567 7543
intro 7544
mp 5216 5217 7545
intro 7546
mp 4871 4872 7547
intro 7548
mp 4566 4567 7549
intro 7550
mp 4193 4194 7551
intro 7552
mp 3844 3845 7553
intro 7554
mp 3520 3521 7555
intro 7556
mp 3258 3259 7557
intro 7558
mp 3023 3024 7559
intro 7560
intro 7561
* 772 306
* 772 431
+ 7564 2510
= 7563 7565
+ 356 1
* 118 316
s 7568
= 7567 7569
imp 7570 77
all 7571
imp 7572 77
* 1 7569
+ 7574 355
= 2436 7575
imp 7576 77
all 7577
imp 7578 77
imp 7579 77
imp 7573 7580
imp 7581 77
s 1015
+ 7583 1
* 118 445
s 7585
= 7584 7586
imp 7587 77
all 7588
imp 7589 77
* 1 7586
+ 7591 1015
= 2510 7592
imp 7593 77
all 7594
imp 7595 77
imp 7596 77
imp 7590 7597
imp 7598 77
+ 327 1
* 118 2510
s 7601
= 7600 7602
imp 7603 77
all 7604
imp 7605 77
* 1 7602
+ 7607 326
= 436 7608
imp 7609 77
all 7610
imp 7611 77
imp 7612 77
imp 7606 7613
imp 7614 77
s 669
+ 7616 1
* 118 2436
s 7618
= 7617 7619
imp 7620 77
all 7621
imp 7622 77
* 1 7619
+ 7624 669
= 445 7625
imp 7626 77
all 7627
imp 7628 77
imp 7629 77
imp 7623 7630
imp 7631 77
* 772 1015
* 772 355
+ 7634 436
= 7633 7635
imp 7636 7184
imp 2822 7637
imp 7149 7638
imp 7632 7639
imp 7615 7640
imp 7113 7641
imp 7074 7642
+ 434 1
* 118 436
s 7645
= 7644 7646
imp 7647 77
all 7648
imp 7649 77
* 1 7646
+ 7651 433
= 1302 7652
imp 7653 77
all 7654
imp 7655 77
imp 7656 77
imp 7650 7657
imp 7658 77
+ 483 1
= 7660 7586
imp 7661 77
all 7662
imp 7663 77
+ 7591 482
= 2510 7665
imp 7666 77
all 7667
imp 7668 77
imp 7669 77
imp 7664 7670
imp 7671 77
= 87 1486
imp 7673 77
all 7674
imp 7675 77
+ 1491 17
= 431 7677
imp 7678 77
all 7679
imp 7680 77
imp 7681 77
imp 7676 7682
imp 7683 77
* 772 326
* 772 669
+ 7686 1302
= 7685 7687
= 773 6862
imp 7688 7689
imp 6857 7690
imp 7684 7691
imp 7672 7692
imp 7659 7693
imp 6797 7694
imp 6773 7695
all 7696
* 118 1302
s 7698
= 1074 7699
imp 7700 77
all 7701
imp 7702 77
* 1 7699
+ 7704 316
= 1123 7705
imp 7706 77
all 7707
imp 7708 77
imp 7709 77
imp 7703 7710
imp 7711 77
= 116 7602
imp 7713 77
all 7714
imp 7715 77
+ 7607 114
= 436 7717
imp 7718 77
all 7719
imp 7720 77
imp 7721 77
imp 7716 7722
imp 7723 77
= 87 5870
imp 7725 77
all 7726
imp 7727 77
+ 5875 17
= 355 7729
imp 7730 77
all 7731
imp 7732 77
imp 7733 77
imp 7728 7734
imp 7735 77
* 772 433
+ 1537 1123
= 7737 7738
= 773 6558
imp 7739 7740
imp 6552 7741
imp 7736 7742
imp 7724 7743
imp 7712 7744
imp 6471 7745
imp 6432 7746
all 7747
all 7748
* 118 1123
s 7750
= 266 7751
imp 7752 77
all 7753
imp 7754 77
* 1 7751
+ 7756 142
= 1130 7757
imp 7758 77
all 7759
imp 7760 77
imp 7761 77
imp 7755 7762
imp 7763 77
= 116 7646
imp 7765 77
all 7766
imp 7767 77
+ 7651 114
= 1302 7769
imp 7770 77
all 7771
imp 7772 77
imp 7773 77
imp 7768 7774
imp 7775 77
= 87 1411
imp 7777 77
all 7778
imp 7779 77
+ 1416 17
= 669 7781
imp 7782 77
all 7783
imp 7784 77
imp 7785 77
imp 7780 7786
imp 7787 77
+ 1537 1130
= 2104 7789
= 773 6214
imp 7790 7791
imp 6209 7792
imp 7788 7793
imp 7776 7794
imp 7764 7795
imp 6149 7796
imp 6110 7797
all 7798
all 7799
all 7800
= 482 1845
imp 7802 77
all 7803
imp 7804 77
imp 7805 77
imp 1843 7806
imp 7807 77
imp 7808 5788
imp 751 7809
all 7810
all 7811
* 118 1130
s 7813
= 266 7814
imp 7815 77
all 7816
imp 7817 77
* 1 7814
+ 7819 142
= 5884 7820
imp 7821 77
all 7822
imp 7823 77
imp 7824 77
imp 7818 7825
imp 7826 77
= 116 7699
imp 7828 77
all 7829
imp 7830 77
+ 7704 114
= 1123 7832
imp 7833 77
all 7834
imp 7835 77
imp 7836 77
imp 7831 7837
imp 7838 77
= 87 5825
imp 7840 77
all 7841
imp 7842 77
+ 5830 17
= 482 7844
imp 7845 77
all 7846
imp 7847 77
imp 7848 77
imp 7843 7849
imp 7850 77
= 355 2096
imp 7852 77
all 7853
imp 7854 77
imp 7855 77
imp 2094 7856
imp 7857 77
+ 1537 5884
= 2104 7859
= 773 5889
imp 7860 7861
imp 7858 7862
imp 7851 7863
imp 7839 7864
imp 7827 7865
imp 7812 7866
imp 5753 7867
all 7868
all 7869
all 7870
all 7871
imp 1852 5423
imp 751 7873
all 7874
all 7875
* 118 5884
s 7877
= 266 7878
imp 7879 77
all 7880
imp 7881 77
* 1 7878
+ 7883 142
= 5509 7884
imp 7885 77
all 7886
imp 7887 77
imp 7888 77
imp 7882 7889
imp 7890 77
= 116 7751
imp 7892 77
all 7893
imp 7894 77
+ 7756 114
= 1130 7896
imp 7897 77
all 7898
imp 7899 77
imp 7900 77
imp 7895 7901
imp 7902 77
= 87 5459
imp 7904 77
all 7905
imp 7906 77
+ 5464 17
= 299 7908
imp 7909 77
all 7910
imp 7911 77
imp 7912 77
imp 7907 7913
imp 7914 77
+ 1537 5509
= 2104 7916
= 773 5514
imp 7917 7918
imp 2103 7919
imp 7915 7920
imp 7903 7921
imp 7891 7922
imp 7876 7923
imp 5388 7924
all 7925
all 7926
all 7927
all 7928
all 7929
= 326 1785
imp 7931 77
all 7932
imp 7933 77
imp 7934 77
imp 1783 7935
imp 7936 77
imp 7937 5054
imp 751 7938
all 7939
all 7940
imp 1852 5085
imp 751 7942
all 7943
all 7944
* 118 5509
s 7946
= 266 7947
imp 7948 77
all 7949
imp 7950 77
* 1 7947
+ 7952 142
= 5156 7953
imp 7954 77
all 7955
imp 7956 77
imp 7957 77
imp 7951 7958
imp 7959 77
= 116 7814
imp 7961 77
all 7962
imp 7963 77
+ 7819 114
= 5884 7965
imp 7966 77
all 7967
imp 7968 77
imp 7969 77
imp 7964 7970
imp 7971 77
= 306 2081
imp 7973 77
all 7974
imp 7975 77
imp 7976 77
imp 2079 7977
imp 7978 77
+ 1537 5156
= 2104 7980
= 773 5161
imp 7981 7982
imp 2103 7983
imp 7979 7984
imp 7972 7985
imp 7960 7986
imp 7945 7987
imp 7941 7988
all 7989
all 7990
all 7991
all 7992
all 7993
all 7994
imp 1792 4734
imp 751 7996
all 7997
all 7998
imp 1852 4758
imp 751 8000
all 8001
all 8002
* 118 5156
s 8004
= 266 8005
imp 8006 77
all 8007
imp 8008 77
* 1 8005
+ 8010 142
= 4808 8011
imp 8012 77
all 8013
imp 8014 77
imp 8015 77
imp 8009 8016
imp 8017 77
= 116 7878
imp 8019 77
all 8020
imp 8021 77
+ 7883 114
= 5509 8023
imp 8024 77
all 8025
imp 8026 77
imp 8027 77
imp 8022 8028
imp 8029 77
+ 1537 4808
= 2104 8031
= 773 4813
imp 8032 8033
imp 2103 8034
imp 2088 8035
imp 8030 8036
imp 8018 8037
imp 8003 8038
imp 7999 8039
all 8040
all 8041
all 8042
all 8043
all 8044
all 8045
all 8046
= 3772 1815
imp 8048 77
all 8049
imp 8050 77
imp 8051 77
imp 1813 8052
imp 8053 77
imp 8054 1707
imp 8055 77
imp 8056 77
imp 4409 8057
imp 8058 77
imp 8059 77
all 8060
imp 8061 77
imp 8062 77
all 8063
imp 8064 77
imp 1792 8065
imp 751 8066
all 8067
all 8068
= 3772 1857
imp 8070 77
all 8071
imp 8072 77
imp 8073 77
imp 1856 8074
imp 8075 77
imp 8076 4466
imp 8077 77
imp 8078 77
all 8079
imp 8080 77
imp 8081 77
all 8082
imp 8083 77
imp 1852 8084
imp 751 8085
all 8086
all 8087
* 118 4808
s 8089
= 266 8090
imp 8091 77
all 8092
imp 8093 77
* 1 8090
+ 8095 142
= 4500 8096
imp 8097 77
all 8098
imp 8099 77
imp 8100 77
imp 8094 8101
imp 8102 77
= 5156 2066
imp 8104 77
all 8105
imp 8106 77
imp 8107 77
imp 2064 8108
imp 8109 77
+ 1537 4500
= 2104 8111
= 773 4505
imp 8112 8113
imp 2103 8114
imp 2088 8115
imp 8110 8116
imp 8103 8117
imp 8088 8118
imp 8069 8119
all 8120
all 8121
all 8122
all 8123
all 8124
all 8125
all 8126
all 8127
imp 4054 1825
imp 8129 77
imp 8130 77
all 8131
imp 8132 77
imp 8133 77
all 8134
imp 8135 77
imp 1792 8136
imp 751 8137
all 8138
all 8139
imp 1864 4111
imp 8141 77
imp 8142 77
all 8143
imp 8144 77
imp 8145 77
all 8146
imp 8147 77
imp 1852 8148
imp 751 8149
all 8150
all 8151
* 118 4500
s 8153
= 266 8154
imp 8155 77
all 8156
imp 8157 77
* 1 8154
+ 8159 142
= 4124 8160
imp 8161 77
all 8162
imp 8163 77
imp 8164 77
imp 8158 8165
imp 8166 77
+ 1537 4124
= 2104 8168
= 773 4129
imp 8169 8170
imp 2103 8171
imp 2088 8172
imp 2073 8173
imp 8167 8174
imp 8152 8175
imp 8140 8176
all 8177
all 8178
all 8179
all 8180
all 8181
all 8182
all 8183
all 8184
all 8185
= 3389 1800
imp 8187 77
all 8188
imp 8189 77
imp 8190 77
imp 1798 8191
imp 8192 77
imp 8193 1825
imp 8194 77
imp 8195 77
all 8196
imp 8197 77
imp 8198 77
all 8199
imp 8200 77
imp 1792 8201
imp 751 8202
all 8203
all 8204
= 3389 1869
imp 8206 77
all 8207
imp 8208 77
imp 8209 77
imp 1868 8210
imp 8211 77
imp 8212 1707
imp 8213 77
imp 8214 77
imp 1864 8215
imp 8216 77
imp 8217 77
all 8218
imp 8219 77
imp 8220 77
all 8221
imp 8222 77
imp 1852 8223
imp 751 8224
all 8225
all 8226
= 3772 2051
imp 8228 77
all 8229
imp 8230 77
imp 8231 77
imp 2050 8232
imp 8233 77
+ 1537 3772
= 2104 8235
= 773 3777
imp 8236 8237
imp 2103 8238
imp 2088 8239
imp 2073 8240
imp 8234 8241
imp 8227 8242
imp 8205 8243
all 8244
all 8245
all 8246
all 8247
all 8248
all 8249
all 8250
all 8251
all 8252
all 8253
+ 1537 3445
= 2104 8255
= 773 3450
imp 8256 8257
imp 2103 8258
imp 2088 8259
imp 2073 8260
imp 2058 8261
imp 1891 8262
imp 1837 8263
all 8264
all 8265
all 8266
all 8267
all 8268
all 8269
all 8270
all 8271
all 8272
all 8273
all 8274
mp 2129 2131 2131
spec 2128 2510 8276
spec 8275 445 8277
spec 8254 2436 8278
spec 8186 316 8279
spec 8128 433 8280
spec 8047 282 8281
spec 7995 222 8282
spec 7930 132 8283
spec 7872 125 8284
spec 7801 306 8285
spec 7749 431 8286
spec 7697 5 8287
spec 7643 1 8288
mp 7392 8289 2131
mp 7416 8290 2131
mp 7599 8291 2131
mp 7582 8292 2131
mp 7440 8293 2131
mp 2261 8294 2131
mp 7566 8295 2131
mp 2881 7562 8296
intro 8297
* 117 1015
+ 1394 2510
= 8299 8300
* 117 316
s 8302
= 7617 8303
imp 8304 77
all 8305
imp 8306 77
* 1 8303
+ 8308 669
= 2436 8309
imp 8310 77
all 8311
imp 8312 77
imp 8313 77
imp 8307 8314
imp 8315 77
* 117 445
s 8317
= 7600 8318
imp 8319 77
all 8320
imp 8321 77
* 1 8318
+ 8323 326
= 2510 8324
imp 8325 77
all 8326
imp 8327 77
imp 8328 77
imp 8322 8329
imp 8330 77
* 117 2510
s 8332
= 7644 8333
imp 8334 77
all 8335
imp 8336 77
* 1 8333
+ 8338 433
= 436 8339
imp 8340 77
all 8341
imp 8342 77
imp 8343 77
imp 8337 8344
imp 8345 77
* 117 2436
s 8347
= 7660 8348
imp 8349 77
all 8350
imp 8351 77
* 1 8348
+ 8353 482
= 445 8354
imp 8355 77
all 8356
imp 8357 77
imp 8358 77
imp 8352 8359
imp 8360 77
= 7 7165
imp 8362 77
all 8363
imp 8364 77
+ 7170 5
= 282 8366
imp 8367 77
all 8368
imp 8369 77
imp 8370 77
imp 8365 8371
imp 8372 77
* 117 326
+ 5809 436
= 8374 8375
= 7181 2024
imp 8376 8377
imp 8373 8378
imp 7137 8379
imp 8361 8380
imp 8346 8381
imp 7113 8382
imp 7074 8383
* 117 436
s 8385
= 1074 8386
imp 8387 77
all 8388
imp 8389 77
* 1 8386
+ 8391 316
= 1302 8392
imp 8393 77
all 8394
imp 8395 77
imp 8396 77
imp 8390 8397
imp 8398 77
+ 1160 1
= 8400 8318
imp 8401 77
all 8402
imp 8403 77
+ 8323 299
= 2510 8405
imp 8406 77
all 8407
imp 8408 77
imp 8409 77
imp 8404 8410
imp 8411 77
= 7 1975
imp 8413 77
all 8414
imp 8415 77
+ 1980 5
= 176 8417
imp 8418 77
all 8419
imp 8420 77
imp 8421 77
imp 8416 8422
imp 8423 77
* 117 433
+ 5443 1302
= 8425 8426
+ 2022 1302
= 8428 2024
imp 8427 8429
imp 8424 8430
imp 6197 8431
imp 8412 8432
imp 8399 8433
imp 6797 8434
imp 6773 8435
all 8436
s 2436
+ 8438 1
* 117 1302
s 8440
= 8439 8441
imp 8442 77
all 8443
imp 8444 77
* 1 8441
+ 8446 2436
= 1123 8447
imp 8448 77
all 8449
imp 8450 77
imp 8451 77
imp 8445 8452
imp 8453 77
= 116 8333
imp 8455 77
all 8456
imp 8457 77
+ 8338 114
= 436 8459
imp 8460 77
all 8461
imp 8462 77
imp 8463 77
imp 8458 8464
imp 8465 77
= 7 6524
imp 8467 77
all 8468
imp 8469 77
+ 6529 5
= 364 8471
imp 8472 77
all 8473
imp 8474 77
imp 8475 77
imp 8470 8476
imp 8477 77
+ 2019 1123
= 8302 8479
+ 2022 1123
= 8481 2024
imp 8480 8482
imp 8478 8483
imp 5868 8484
imp 8466 8485
imp 8454 8486
imp 6471 8487
imp 6432 8488
all 8489
all 8490
* 117 1123
s 8492
= 266 8493
imp 8494 77
all 8495
imp 8496 77
* 1 8493
+ 8498 142
= 1130 8499
imp 8500 77
all 8501
imp 8502 77
imp 8503 77
imp 8497 8504
imp 8505 77
= 116 8386
imp 8507 77
all 8508
imp 8509 77
+ 8391 114
= 1302 8511
imp 8512 77
all 8513
imp 8514 77
imp 8515 77
imp 8510 8516
imp 8517 77
= 7 1471
imp 8519 77
all 8520
imp 8521 77
+ 1476 5
= 431 8523
imp 8524 77
all 8525
imp 8526 77
imp 8527 77
imp 8522 8528
imp 8529 77
+ 2019 1130
= 1533 8531
+ 2022 1130
= 8533 2024
imp 8532 8534
imp 8530 8535
imp 5496 8536
imp 8518 8537
imp 8506 8538
imp 6149 8539
imp 6110 8540
all 8541
all 8542
all 8543
* 117 1130
s 8545
= 266 8546
imp 8547 77
all 8548
imp 8549 77
* 1 8546
+ 8551 142
= 5884 8552
imp 8553 77
all 8554
imp 8555 77
imp 8556 77
imp 8550 8557
imp 8558 77
= 116 8441
imp 8560 77
all 8561
imp 8562 77
+ 8446 114
= 1123 8564
imp 8565 77
all 8566
imp 8567 77
imp 8568 77
imp 8563 8569
imp 8570 77
= 87 5810
imp 8572 77
all 8573
imp 8574 77
+ 5815 17
= 482 8576
imp 8577 77
all 8578
imp 8579 77
imp 8580 77
imp 8575 8581
imp 8582 77
= 355 2011
imp 8584 77
all 8585
imp 8586 77
imp 8587 77
imp 2009 8588
imp 8589 77
+ 2019 5884
= 1533 8591
+ 2022 5884
= 8593 2024
imp 8592 8594
imp 8590 8595
imp 8583 8596
imp 8571 8597
imp 8559 8598
imp 7812 8599
imp 5753 8600
all 8601
all 8602
all 8603
all 8604
* 117 5884
s 8606
= 266 8607
imp 8608 77
all 8609
imp 8610 77
* 1 8607
+ 8612 142
= 5509 8613
imp 8614 77
all 8615
imp 8616 77
imp 8617 77
imp 8611 8618
imp 8619 77
= 116 8493
imp 8621 77
all 8622
imp 8623 77
+ 8498 114
= 1130 8625
imp 8626 77
all 8627
imp 8628 77
imp 8629 77
imp 8624 8630
imp 8631 77
= 87 5444
imp 8633 77
all 8634
imp 8635 77
+ 5449 17
= 299 8637
imp 8638 77
all 8639
imp 8640 77
imp 8641 77
imp 8636 8642
imp 8643 77
+ 2019 5509
= 1533 8645
+ 2022 5509
= 8647 2024
imp 8646 8648
imp 2018 8649
imp 8644 8650
imp 8632 8651
imp 8620 8652
imp 7876 8653
imp 5388 8654
all 8655
all 8656
all 8657
all 8658
all 8659
* 117 5509
s 8661
= 266 8662
imp 8663 77
all 8664
imp 8665 77
* 1 8662
+ 8667 142
= 5156 8668
imp 8669 77
all 8670
imp 8671 77
imp 8672 77
imp 8666 8673
imp 8674 77
= 116 8546
imp 8676 77
all 8677
imp 8678 77
+ 8551 114
= 5884 8680
imp 8681 77
all 8682
imp 8683 77
imp 8684 77
imp 8679 8685
imp 8686 77
= 306 1996
imp 8688 77
all 8689
imp 8690 77
imp 8691 77
imp 1994 8692
imp 8693 77
+ 2019 5156
= 1533 8695
+ 2022 5156
= 8697 2024
imp 8696 8698
imp 2018 8699
imp 8694 8700
imp 8687 8701
imp 8675 8702
imp 7945 8703
imp 7941 8704
all 8705
all 8706
all 8707
all 8708
all 8709
all 8710
* 117 5156
s 8712
= 266 8713
imp 8714 77
all 8715
imp 8716 77
* 1 8713
+ 8718 142
= 4808 8719
imp 8720 77
all 8721
imp 8722 77
imp 8723 77
imp 8717 8724
imp 8725 77
= 116 8607
imp 8727 77
all 8728
imp 8729 77
+ 8612 114
= 5509 8731
imp 8732 77
all 8733
imp 8734 77
imp 8735 77
imp 8730 8736
imp 8737 77
+ 2019 4808
= 1533 8739
+ 2022 4808
= 8741 2024
imp 8740 8742
imp 2018 8743
imp 2003 8744
imp 8738 8745
imp 8726 8746
imp 8003 8747
imp 7999 8748
all 8749
all 8750
all 8751
all 8752
all 8753
all 8754
all 8755
* 117 4808
s 8757
= 266 8758
imp 8759 77
all 8760
imp 8761 77
* 1 8758
+ 8763 142
= 4500 8764
imp 8765 77
all 8766
imp 8767 77
imp 8768 77
imp 8762 8769
imp 8770 77
= 5156 1981
imp 8772 77
all 8773
imp 8774 77
imp 8775 77
imp 1979 8776
imp 8777 77
+ 2019 4500
= 1533 8779
+ 2022 4500
= 8781 2024
imp 8780 8782
imp 2018 8783
imp 2003 8784
imp 8778 8785
imp 8771 8786
imp 8088 8787
imp 8069 8788
all 8789
all 8790
all 8791
all 8792
all 8793
all 8794
all 8795
all 8796
* 117 4500
s 8798
= 266 8799
imp 8800 77
all 8801
imp 8802 77
* 1 8799
+ 8804 142
= 4124 8805
imp 8806 77
all 8807
imp 8808 77
imp 8809 77
imp 8803 8810
imp 8811 77
+ 2019 4124
= 1533 8813
+ 2022 4124
= 8815 2024
imp 8814 8816
imp 2018 8817
imp 2003 8818
imp 1988 8819
imp 8812 8820
imp 8152 8821
imp 8140 8822
all 8823
all 8824
all 8825
all 8826
all 8827
all 8828
all 8829
all 8830
all 8831
= 3772 1477
imp 8833 77
all 8834
imp 8835 77
imp 8836 77
imp 1475 8837
imp 8838 77
+ 2019 3772
= 1533 8840
+ 2022 3772
= 8842 2024
imp 8841 8843
imp 2018 8844
imp 2003 8845
imp 1988 8846
imp 8839 8847
imp 8227 8848
imp 8205 8849
all 8850
all 8851
all 8852
all 8853
all 8854
all 8855
all 8856
all 8857
all 8858
all 8859
+ 2019 3445
= 1533 8861
+ 2022 3445
= 8863 2024
imp 8862 8864
imp 2018 8865
imp 2003 8866
imp 1988 8867
imp 1484 8868
imp 1891 8869
imp 1837 8870
all 8871
all 8872
all 8873
all 8874
all 8875
all 8876
all 8877
all 8878
all 8879
all 8880
all 8881
mp 2045 2131 2131
spec 2044 2510 8883
spec 8882 445 8884
spec 8860 2436 8885
spec 8832 316 8886
spec 8797 433 8887
spec 8756 282 8888
spec 8711 222 8889
spec 8660 132 8890
spec 8605 125 8891
spec 8544 1015 8892
spec 8491 355 8893
spec 8437 114 8894
spec 8384 17 8895
mp 7392 8896 2131
mp 7416 8897 2131
mp 8331 8898 2131
mp 8316 8899 2131
mp 7428 8900 2131
mp 7464 8901 2131
mp 8301 8902 2131
mp 2879 8298 8903
intro 8904
+ 669 2510
= 326 8906
* 39 316
s 8908
= 7660 8909
imp 8910 77
all 8911
imp 8912 77
* 1 8909
+ 8914 482
= 2436 8915
imp 8916 77
all 8917
imp 8918 77
imp 8919 77
imp 8913 8920
imp 8921 77
* 39 445
s 8923
= 7644 8924
imp 8925 77
all 8926
imp 8927 77
* 1 8924
+ 8929 433
= 2510 8930
imp 8931 77
all 8932
imp 8933 77
imp 8934 77
imp 8928 8935
imp 8936 77
* 39 2510
s 8938
= 1074 8939
imp 8940 77
all 8941
imp 8942 77
* 1 8939
+ 8944 316
= 436 8945
imp 8946 77
all 8947
imp 8948 77
imp 8949 77
imp 8943 8950
imp 8951 77
* 39 2436
s 8953
= 8400 8954
imp 8955 77
all 8956
imp 8957 77
* 1 8954
+ 8959 299
= 445 8960
imp 8961 77
all 8962
imp 8963 77
imp 8964 77
imp 8958 8965
imp 8966 77
= 7 7151
imp 8968 77
all 8969
imp 8970 77
+ 7156 5
= 282 8972
imp 8973 77
all 8974
imp 8975 77
imp 8976 77
imp 8971 8977
imp 8978 77
+ 482 436
= 433 8980
+ 1 436
= 125 8982
imp 8981 8983
imp 8979 8984
imp 7125 8985
imp 8967 8986
imp 8952 8987
imp 7113 8988
imp 7074 8989
* 39 436
s 8991
= 8439 8992
imp 8993 77
all 8994
imp 8995 77
* 1 8992
+ 8997 2436
= 1302 8998
imp 8999 77
all 9000
imp 9001 77
imp 9002 77
imp 8996 9003
imp 9004 77
+ 418 1
= 9006 8924
imp 9007 77
all 9008
imp 9009 77
+ 8929 306
= 2510 9011
imp 9012 77
all 9013
imp 9014 77
imp 9015 77
imp 9010 9016
imp 9017 77
= 87 1456
imp 9019 77
all 9020
imp 9021 77
+ 1461 17
= 431 9023
imp 9024 77
all 9025
imp 9026 77
imp 9027 77
imp 9022 9028
imp 9029 77
= 7 1905
imp 9031 77
all 9032
imp 9033 77
+ 1910 5
= 176 9035
imp 9036 77
all 9037
imp 9038 77
imp 9039 77
imp 9034 9040
imp 9041 77
+ 299 1302
= 316 9043
+ 1 1302
= 5 9045
imp 9044 9046
imp 9042 9047
imp 9030 9048
imp 9018 9049
imp 9005 9050
imp 6797 9051
imp 6773 9052
all 9053
+ 446 1
* 39 1302
s 9056
= 9055 9057
imp 9058 77
all 9059
imp 9060 77
* 1 9057
+ 9062 445
= 1123 9063
imp 9064 77
all 9065
imp 9066 77
imp 9067 77
imp 9061 9068
imp 9069 77
= 116 8939
imp 9071 77
all 9072
imp 9073 77
+ 8944 114
= 436 9075
imp 9076 77
all 9077
imp 9078 77
imp 9079 77
imp 9074 9080
imp 9081 77
= 87 5840
imp 9083 77
all 9084
imp 9085 77
+ 5845 17
= 355 9087
imp 9088 77
all 9089
imp 9090 77
imp 9091 77
imp 9086 9092
imp 9093 77
= 7 6509
imp 9095 77
all 9096
imp 9097 77
+ 6514 5
= 364 9099
imp 9100 77
all 9101
imp 9102 77
imp 9103 77
imp 9098 9104
imp 9105 77
= 2436 6553
+ 1 1123
= 5 9108
imp 9107 9109
imp 9106 9110
imp 9094 9111
imp 9082 9112
imp 9070 9113
imp 6471 9114
imp 6432 9115
all 9116
all 9117
* 39 1123
s 9119
= 266 9120
imp 9121 77
all 9122
imp 9123 77
* 1 9120
+ 9125 142
= 1130 9126
imp 9127 77
all 9128
imp 9129 77
imp 9130 77
imp 9124 9131
imp 9132 77
= 116 8992
imp 9134 77
all 9135
imp 9136 77
+ 8997 114
= 1302 9138
imp 9139 77
all 9140
imp 9141 77
imp 9142 77
imp 9137 9143
imp 9144 77
= 87 1379
imp 9146 77
all 9147
imp 9148 77
+ 1384 17
= 669 9150
imp 9151 77
all 9152
imp 9153 77
imp 9154 77
imp 9149 9155
imp 9156 77
= 7 1456
imp 9158 77
all 9159
imp 9160 77
+ 1461 5
= 431 9162
imp 9163 77
all 9164
imp 9165 77
imp 9166 77
imp 9161 9167
imp 9168 77
= 114 6210
+ 1 1130
= 5 9171
imp 9170 9172
imp 9169 9173
imp 9157 9174
imp 9145 9175
imp 9133 9176
imp 6149 9177
imp 6110 9178
all 9179
all 9180
all 9181
* 39 1130
s 9183
= 266 9184
imp 9185 77
all 9186
imp 9187 77
* 1 9184
+ 9189 142
= 5884 9190
imp 9191 77
all 9192
imp 9193 77
imp 9194 77
imp 9188 9195
imp 9196 77
= 116 9057
imp 9198 77
all 9199
imp 9200 77
+ 9062 114
= 1123 9202
imp 9203 77
all 9204
imp 9205 77
imp 9206 77
imp 9201 9207
imp 9208 77
= 87 5795
imp 9210 77
all 9211
imp 9212 77
+ 5800 17
= 482 9214
imp 9215 77
all 9216
imp 9217 77
imp 9218 77
imp 9213 9219
imp 9220 77
= 355 1941
imp 9222 77
all 9223
imp 9224 77
imp 9225 77
imp 1939 9226
imp 9227 77
= 114 5885
+ 1 5884
= 5 9230
imp 9229 9231
imp 9228 9232
imp 9221 9233
imp 9209 9234
imp 9197 9235
imp 7812 9236
imp 5753 9237
all 9238
all 9239
all 9240
all 9241
* 39 5884
s 9243
= 266 9244
imp 9245 77
all 9246
imp 9247 77
* 1 9244
+ 9249 142
= 5509 9250
imp 9251 77
all 9252
imp 9253 77
imp 9254 77
imp 9248 9255
imp 9256 77
= 116 9120
imp 9258 77
all 9259
imp 9260 77
+ 9125 114
= 1130 9262
imp 9263 77
all 9264
imp 9265 77
imp 9266 77
imp 9261 9267
imp 9268 77
= 87 5429
imp 9270 77
all 9271
imp 9272 77
+ 5434 17
= 299 9274
imp 9275 77
all 9276
imp 9277 77
imp 9278 77
imp 9273 9279
imp 9280 77
= 114 5510
+ 1 5509
= 5 9283
imp 9282 9284
imp 1948 9285
imp 9281 9286
imp 9269 9287
imp 9257 9288
imp 7876 9289
imp 5388 9290
all 9291
all 9292
all 9293
all 9294
all 9295
* 39 5509
s 9297
= 266 9298
imp 9299 77
all 9300
imp 9301 77
* 1 9298
+ 9303 142
= 5156 9304
imp 9305 77
all 9306
imp 9307 77
imp 9308 77
imp 9302 9309
imp 9310 77
= 116 9184
imp 9312 77
all 9313
imp 9314 77
+ 9189 114
= 5884 9316
imp 9317 77
all 9318
imp 9319 77
imp 9320 77
imp 9315 9321
imp 9322 77
= 306 1926
imp 9324 77
all 9325
imp 9326 77
imp 9327 77
imp 1924 9328
imp 9329 77
= 114 5157
+ 1 5156
= 5 9332
imp 9331 9333
imp 1948 9334
imp 9330 9335
imp 9323 9336
imp 9311 9337
imp 7945 9338
imp 7941 9339
all 9340
all 9341
all 9342
all 9343
all 9344
all 9345
* 39 5156
s 9347
= 266 9348
imp 9349 77
all 9350
imp 9351 77
* 1 9348
+ 9353 142
= 4808 9354
imp 9355 77
all 9356
imp 9357 77
imp 9358 77
imp 9352 9359
imp 9360 77
= 116 9244
imp 9362 77
all 9363
imp 9364 77
+ 9249 114
= 5509 9366
imp 9367 77
all 9368
imp 9369 77
imp 9370 77
imp 9365 9371
imp 9372 77
= 114 4809
+ 1 4808
= 5 9375
imp 9374 9376
imp 1948 9377
imp 1933 9378
imp 9373 9379
imp 9361 9380
imp 8003 9381
imp 7999 9382
all 9383
all 9384
all 9385
all 9386
all 9387
all 9388
all 9389
* 39 4808
s 9391
= 266 9392
imp 9393 77
all 9394
imp 9395 77
* 1 9392
+ 9397 142
= 4500 9398
imp 9399 77
all 9400
imp 9401 77
imp 9402 77
imp 9396 9403
imp 9404 77
= 5156 1911
imp 9406 77
all 9407
imp 9408 77
imp 9409 77
imp 1909 9410
imp 9411 77
= 114 4501
+ 1 4500
= 5 9414
imp 9413 9415
imp 1948 9416
imp 1933 9417
imp 9412 9418
imp 9405 9419
imp 8088 9420
imp 8069 9421
all 9422
all 9423
all 9424
all 9425
all 9426
all 9427
all 9428
all 9429
* 39 4500
s 9431
= 266 9432
imp 9433 77
all 9434
imp 9435 77
* 1 9432
+ 9437 142
= 4124 9438
imp 9439 77
all 9440
imp 9441 77
imp 9442 77
imp 9436 9443
imp 9444 77
= 114 4125
+ 1 4124
= 5 9447
imp 9446 9448
imp 1948 9449
imp 1933 9450
imp 1918 9451
imp 9445 9452
imp 8152 9453
imp 8140 9454
all 9455
all 9456
all 9457
all 9458
all 9459
all 9460
all 9461
all 9462
all 9463
= 3772 1896
imp 9465 77
all 9466
imp 9467 77
imp 9468 77
imp 1895 9469
imp 9470 77
= 114 3773
+ 1 3772
= 5 9473
imp 9472 9474
imp 1948 9475
imp 1933 9476
imp 1918 9477
imp 9471 9478
imp 8227 9479
imp 8205 9480
all 9481
all 9482
all 9483
all 9484
all 9485
all 9486
all 9487
all 9488
all 9489
all 9490
= 114 3446
+ 1 3445
= 5 9493
imp 9492 9494
imp 1948 9495
imp 1933 9496
imp 1918 9497
imp 1903 9498
imp 1891 9499
imp 1837 9500
all 9501
all 9502
all 9503
all 9504
all 9505
all 9506
all 9507
all 9508
all 9509
all 9510
all 9511
mp 1972 2131 2131
spec 1971 2510 9513
spec 9512 445 9514
spec 9491 2436 9515
spec 9464 316 9516
spec 9430 433 9517
spec 9390 282 9518
spec 9346 222 9519
spec 9296 132 9520
spec 9242 125 9521
spec 9182 326 9522
spec 9118 669 9523
spec 9054 149 9524
spec 8990 142 9525
mp 7392 9526 2131
mp 7416 9527 2131
mp 8937 9528 2131
mp 8922 9529 2131
mp 2213 9530 2131
mp 7452 9531 2131
mp 8907 9532 2131
mp 2877 8905 9533
mp 2346 2131 9534
intro 9535
gen 9536
mp 2843 2875 9537
intro 9538
dne 9539
mp 2346 2131 9540
intro 9541
gen 9542
mp 2824 2841 9543
intro 9544
dne 9545
mp 2346 2131 9546
intro 9547
gen 9548
mp 2775 2807 9549
intro 9550
dne 9551
mp 2346 2131 9552
intro 9553
gen 9554
mp 2756 2773 9555
intro 9556
dne 9557
mp 2346 2131 9558
intro 9559
gen 9560
mp 2707 2739 9561
intro 9562
dne 9563
mp 2346 2131 9564
intro 9565
gen 9566
mp 2658 2690 9567
intro 9568
dne 9569
mp 2346 2131 9570
intro 9571
gen 9572
mp 2573 2131 9573
intro 9574
dne 9575
mp 2346 2131 9576
intro 9577
gen 9578
mp 2576 2641 9579
intro 9580
dne 9581
mp 2346 2131 9582
intro 9583
gen 9584
mp 2375 2131 9585
intro 9586
dne 9587
mp 2346 2131 9588
intro 9589
gen 9590
mp 2378 2544 9591
intro 9592
dne 9593
intro 9594
mp 1568 2131 2131
intro 9596
intro 9597
mp 1570 2131 9598
intro 9599
dne 9600
mp 1568 9595 9601
intro 9602
mp 1540 2131 2131
intro 9604
intro 9605
mp 1570 2131 9606
intro 9607
dne 9608
mp 1540 9603 9609
intro 9610
mp 1571 2131 2131
intro 9612
intro 9613
mp 1573 2131 9614
intro 9615
dne 9616
mp 1571 9611 9617
intro 9618
mp 1539 2131 2131
intro 9620
intro 9621
mp 1573 2131 9622
intro 9623
dne 9624
mp 1539 9619 9625
intro 9626
mp 1574 2131 2131
intro 9628
intro 9629
mp 1576 2131 9630
intro 9631
dne 9632
mp 1574 9627 9633
intro 9634
mp 1535 2131 2131
intro 9636
intro 9637
mp 1576 2131 9638
intro 9639
dne 9640
mp 1535 9635 9641
intro 9642
mp 1577 2131 2131
intro 9644
intro 9645
mp 1579 2131 9646
intro 9647
dne 9648
mp 1577 9643 9649
intro 9650
mp 1531 2131 2131
intro 9652
intro 9653
mp 1579 2131 9654
intro 9655
dne 9656
mp 1531 9651 9657
intro 9658
mp 1580 2131 2131
intro 9660
intro 9661
mp 1582 2131 9662
intro 9663
dne 9664
mp 1580 9659 9665
intro 9666
mp 1529 2131 2131
intro 9668
intro 9669
mp 1582 2131 9670
intro 9671
dne 9672
mp 1529 9667 9673
intro 9674
mp 1583 2131 2131
intro 9676
intro 9677
mp 1585 2131 9678
intro 9679
dne 9680
mp 1583 9675 9681
intro 9682
mp 1514 2131 2131
intro 9684
intro 9685
mp 1585 2131 9686
intro 9687
dne 9688
mp 1514 9683 9689
intro 9690
mp 1586 2131 2131
intro 9692
intro 9693
mp 1588 2131 9694
intro 9695
dne 9696
mp 1586 9691 9697
intro 9698
mp 1499 2131 2131
intro 9700
intro 9701
mp 1588 2131 9702
intro 9703
dne 9704
mp 1499 9699 9705
intro 9706
mp 1589 2131 2131
intro 9708
intro 9709
mp 1591 2131 9710
intro 9711
dne 9712
mp 1589 9707 9713
intro 9714
mp 1484 2131 2131
intro 9716
intro 9717
mp 1591 2131 9718
intro 9719
dne 9720
mp 1484 9715 9721
intro 9722
mp 1592 2131 2131
intro 9724
intro 9725
mp 1594 2131 9726
intro 9727
dne 9728
mp 1592 9723 9729
intro 9730
mp 1469 2131 2131
intro 9732
intro 9733
mp 1594 2131 9734
intro 9735
dne 9736
mp 1469 9731 9737
intro 9738
mp 1595 2131 2131
intro 9740
intro 9741
mp 1597 2131 9742
intro 9743
dne 9744
mp 1595 9739 9745
intro 9746
mp 1454 2131 2131
intro 9748
intro 9749
mp 1597 2131 9750
intro 9751
dne 9752
mp 1454 9747 9753
intro 9754
mp 1598 2131 2131
intro 9756
intro 9757
mp 1600 2131 9758
intro 9759
dne 9760
mp 1598 9755 9761
intro 9762
mp 1439 2131 2131
intro 9764
intro 9765
mp 1600 2131 9766
intro 9767
dne 9768
mp 1439 9763 9769
intro 9770
mp 1601 2131 2131
intro 9772
intro 9773
mp 1603 2131 9774
intro 9775
dne 9776
mp 1601 9771 9777
intro 9778
mp 1424 2131 2131
intro 9780
intro 9781
mp 1603 2131 9782
intro 9783
dne 9784
mp 1424 9779 9785
intro 9786
mp 1604 2131 2131
intro 9788
intro 9789
mp 1606 2131 9790
intro 9791
dne 9792
mp 1604 9787 9793
intro 9794
mp 1408 2131 2131
intro 9796
intro 9797
mp 1606 2131 9798
intro 9799
dne 9800
mp 1408 9795 9801
intro 9802
mp 1607 2131 2131
intro 9804
intro 9805
mp 1609 2131 9806
intro 9807
dne 9808
mp 1607 9803 9809
intro 9810
mp 1392 2131 2131
intro 9812
intro 9813
mp 1609 2131 9814
intro 9815
dne 9816
mp 1392 9811 9817
intro 9818
mp 1610 2131 2131
intro 9820
intro 9821
mp 1612 2131 9822
intro 9823
dne 9824
mp 1610 9819 9825
intro 9826
mp 1377 2131 2131
intro 9828
intro 9829
mp 1612 2131 9830
intro 9831
dne 9832
mp 1377 9827 9833
intro 9834
mp 1613 9835 2131
mp 2346 2131 9836
intro 9837
gen 9838
mp 1615 2131 9839
intro 9840
dne 9841
mp 2346 2131 9842
intro 9843
gen 9844
mp 1618 2131 9845
intro 9846
dne 9847
mp 2346 2131 9848
intro 9849
gen 9850
mp 1621 2131 9851
intro 9852
dne 9853
mp 2346 2131 9854
intro 9855
gen 9856
mp 1624 2131 9857
intro 9858
dne 9859
mp 2346 2131 9860
intro 9861
gen 9862
mp 1627 2131 9863
intro 9864
dne 9865
mp 2346 2131 9866
intro 9867
gen 9868
mp 1630 2131 9869
intro 9870
dne 9871
mp 2346 2131 9872
intro 9873
gen 9874
mp 1633 2131 9875
intro 9876
dne 9877
mp 2346 2131 9878
intro 9879
gen 9880
mp 1636 2131 9881
intro 9882
dne 9883
mp 2346 2131 9884
intro 9885
gen 9886
mp 1639 2131 9887
intro 9888
dne 9889
mp 2346 2131 9890
intro 9891
gen 9892
mp 1642 2131 9893
intro 9894
dne 9895
mp 2346 2131 9896
intro 9897
gen 9898
mp 1645 2131 9899
intro 9900
dne 9901
mp 2346 2131 9902
intro 9903
gen 9904
mp 1648 2131 9905
intro 9906
dne 9907
mp 2346 2131 9908
intro 9909
gen 9910
mp 1651 2131 9911
intro 9912
dne 9913
mp 2346 2131 9914
intro 9915
gen 9916
mp 1654 2131 9917
intro 9918
dne 9919
mp 2346 2131 9920
intro 9921
gen 9922
mp 1657 2132 9923
intro 9924
dne 9925
intro 9926
intro 9927
intro 9928
intro 9929
intro 9930
intro 9931
intro 2131
mp 2130 9932 9933
intro 9934
mp 2046 9935 9933
intro 9936
mp 1973 9937 9933
intro 9938
imp 1766 77
all 9940
* 144 1
+ 9942 5
= 9943 17
imp 9944 77
all 9945
imp 9946 77
imp 9947 77
imp 148 9948
imp 9949 77
imp 9950 77
all 9951
imp 9952 77
* 97 5
spec 1756 9954 2131
spec 9953 17 9955
imp 158 77
all 9957
imp 9958 77
spec 9957 1 2131
= 9943 149
imp 9961 77
all 9962
imp 9963 77
imp 9964 77
imp 148 9965
imp 9966 77
imp 9967 158
* 2660 1
+ 9969 5
= 9970 125
imp 9971 77
all 9972
imp 9973 77
imp 9974 77
imp 2664 9975
imp 9976 77
imp 9977 2673
all 9978
= 1759 132
imp 9980 77
all 9981
imp 9982 77
imp 9983 77
imp 187 9984
imp 9985 77
imp 9986 2683
all 9987
all 9988
spec 1770 114 2131
spec 9989 17 9990
spec 9979 5 9991
spec 9968 1 9992
mp 1766 9993 2131
mp 196 9960 9994
intro 9995
mp 9959 2131 9996
intro 9997
gen 9998
mp 9941 9956 9999
intro 10000
dne 10001
gen 10002
gen 10003
gen 10004
mp 1777 9939 10005
intro 10006
mp 187 2131 2131
intro 10008
intro 10009
mp 1765 2131 10010
intro 10011
dne 10012
mp 187 2131 10013
mp 1763 2131 2131
intro 10015
intro 10016
mp 1765 2131 10017
intro 10018
dne 10019
spec 293 1 2131
= 149 1
* 144 5
+ 10023 17
+ 1 17
= 10024 10025
= 9942 150
spec 54 183 2131
spec 10027 1 10028
refl 1759
law 10030
subst 10026 1758 188 10029 10031
= 1 10024
subst 10033 1759 142 2131 10031
subst 10022 1759 189 10032 10034
mp 190 10021 10035
intro 10036
mp 295 2131 10037
intro 10038
gen 10039
mp 1762 10020 10040
intro 10041
dne 10042
mp 193 10014 10043
intro 10044
intro 10045
gen 10046
gen 10047
gen 10048
gen 10049
mp 1771 10007 10050
intro 10051
= 1745 86
imp 10053 77
all 10054
imp 10055 77
imp 10056 77
imp 1743 10057
imp 10058 77
imp 10059 77
all 10060
imp 10061 77
imp 1755 10062
all 10063
= 7 86
imp 10065 77
all 10066
imp 10067 77
* 86 1
+ 10069 5
= 10070 0
imp 10071 77
all 10072
imp 10073 77
imp 10074 77
imp 10068 10075
imp 10076 77
imp 10077 77
all 10078
imp 10079 77
ind 1755
+ 46 0
= 10082 0
imp 10083 77
all 10084
imp 10085 77
imp 10086 77
imp 1738 10087
imp 10088 77
spec 10078 0 2131
spec 1738 1 2131
mp 1738 2131 10091
* 97 0
+ 10093 0
= 10094 0
spec 10084 0 2131
* 6 0
+ 10097 0
= 10098 1
mul0 97
law 10100
add0 10093
law 10102
subst 10099 10093 0 10101 10103
mp 10095 10096 10104
intro 10105
mp 10086 10092 10106
intro 10107
mp 10089 10090 10108
intro 10109
mp 10080 10081 10110
= 7 265
imp 10112 77
all 10113
imp 10114 77
* 265 1
+ 10116 5
= 10117 115
imp 10118 77
all 10119
imp 10120 77
imp 10121 77
imp 10115 10122
imp 10123 77
imp 10124 77
all 10125
imp 10126 77
mp 1749 2131 2131
intro 10128
intro 10129
mp 1751 2131 10130
intro 10131
dne 10132
= 7 220
imp 10134 77
all 10135
imp 10136 77
* 220 1
+ 10138 5
= 10139 265
imp 10140 77
all 10141
imp 10142 77
imp 10143 77
imp 10137 10144
imp 10145 77
imp 10146 77
all 10147
imp 10148 77
= 6 115
imp 10150 77
+ 200 1
= 10152 265
imp 10153 77
all 10154
imp 10155 77
+ 10116 86
= 10157 115
imp 10158 77
all 10159
imp 10160 77
imp 10161 77
imp 10156 10162
imp 10163 77
spec 10147 6 2131
= 87 265
imp 10166 77
all 10167
imp 10168 77
= 116 5
imp 10170 77
all 10171
imp 10172 77
= 86 1
imp 10174 77
+ 615 1
= 10176 5
imp 10177 77
all 10178
imp 10179 77
imp 10175 10180
imp 10173 10181
spec 112 6 2131
spec 10182 115 10183
mp 10169 10184 2131
mp 10151 10185 2131
mp 10156 2131 10186
+ 1744 6
= 10188 86
spec 10159 1 2131
* 265 5
+ 10191 86
= 10192 1
s 1745
+ 10191 17
s 10195
= 10196 97
refl 10194
law 10198
subst 10197 1745 17 2131 10199
addS 1744 5
law 10201
subst 10193 10194 86 10200 10202
mp 10189 10190 10203
intro 10204
mp 10161 10187 10205
intro 10206
mp 10164 10165 10207
intro 10208
mp 10149 2131 10209
intro 10210
= 252 265
imp 10212 77
all 10213
imp 10214 77
+ 10116 0
= 10216 115
imp 10217 77
all 10218
imp 10219 77
imp 10220 77
imp 10215 10221
imp 10222 77
spec 10147 0 2131
spec 1738 114 2131
mp 10215 2131 10225
* 115 97
+ 10227 0
= 10228 86
spec 10218 97 2131
* 265 6
+ 10231 0
= 10232 1
+ 1744 115
+ 10191 265
= 10235 1
+ 52 1
+ 52 86
= 10237 10238
= 1 265
= 1 86
refl 6
law 10242
subst 10241 6 115 2131 10243
refl 115
law 10245
subst 10240 115 6 10244 10246
+ 46 6
refl 10248
law 10249
subst 10239 6 115 10247 10250
subst 10236 10188 86 10203 10251
mulS 115 1
law 10253
add0 10227
law 10255
subst 10233 10227 10234 10254 10256
subst 10233 10234 86 10252 10257
mp 10229 10230 10258
intro 10259
mp 10220 10226 10260
intro 10261
mp 10223 10224 10262
intro 10263
mp 10149 2131 10264
intro 10265
mp 10151 10211 10266
intro 10267
dne 10268
mp 10149 2131 10269
intro 10270
gen 10271
mp 1748 10133 10272
intro 10273
dne 10274
intro 10275
mp 1743 2131 2131
intro 10277
intro 10278
mp 1751 2131 10279
intro 10280
dne 10281
mp 1743 10276 10282
mp 10127 2131 10283
intro 10284
gen 10285
mp 1754 2131 10286
intro 10287
dne 10288
intro 10289
gen 10290
mp 10064 10111 10291
gen 10292
mp 1757 10052 10293
intro 10294
imp 80 1738
spec 93 0 2131
spec 10296 1 10297
spec 80 1 2131
mp 80 10298 10299
gen 10300
mp 1739 10295 10301
intro 10302
mp 1734 10303 9933
intro 10304
mp 1659 10305 9933
intro 10306
= 116 17
imp 10308 77
all 10309
imp 10310 77
spec 102 1 2131
mp 96 10312 2131
= 266 114
imp 10314 77
all 10315
imp 10316 77
spec 10315 1 2131
+ 265 5
= 10319 1
+ 114 5
= 1 114
+ 142 17
= 1 10323
refl 10321
law 10325
subst 10324 10321 17 2131 10326
refl 17
law 10328
subst 10322 17 10321 10327 10329
+ 142 1
= 10319 10331
= 1 17
refl 5
law 10334
subst 10333 5 97 2131 10335
+ 1 114
+ 39 10337
+ 114 97
+ 142 6
= 1 10340
= 10340 1
+ 114 252
+ 39 5
+ 142 10344
= 10345 1
+ 39 1099
+ 39 718
= 10348 252
+ 1 142
= 10331 10350
spec 15 114 2131
spec 10351 1 10352
refl 10347
law 10354
subst 10349 1099 10337 10353 10355
+ 142 252
+ 39 10331
= 10357 10358
+ 149 8
+ 5 1146
= 10360 10361
all 10362
spec 34 114 2131
spec 10363 39 10364
spec 10359 1 10365
subst 10346 10347 10338 10356 10366
= 10340 10331
= 6 1
+ 1 39
spec 15 1 2131
spec 14 39 10371
+ 5 39
= 1 10373
= 10373 1
+ 1 0
s 10376
+ 5 0
s 10378
= 10379 97
add0 1
law 10381
refl 10377
law 10383
subst 10380 10376 1 10382 10384
addS 1 0
law 10386
subst 10375 10377 97 10385 10387
refl 10370
law 10389
subst 10374 10370 97 10388 10390
subst 10369 10370 252 10372 10391
refl 10339
law 10393
subst 10368 97 252 10392 10394
subst 10342 10343 10338 10367 10395
subst 10341 10339 10338 10396 10394
+ 39 114
+ 10398 1
+ 39 142
+ 10400 5
= 10401 1
+ 10400 1
= 10403 10358
+ 10344 1
+ 39 8
= 10405 10406
all 10407
spec 23 39 2131
spec 10408 114 10409
spec 10404 1 10410
subst 10402 10347 10338 10356 10411
= 10319 13
= 265 1
+ 114 39
spec 10351 39 10352
+ 142 39
= 1 10417
= 10417 1
+ 114 0
s 10420
+ 142 0
s 10422
= 10423 97
add0 114
law 10425
refl 10421
law 10427
subst 10424 10420 114 10426 10428
addS 114 0
law 10430
subst 10419 10421 115 10429 10431
refl 10415
law 10433
subst 10418 10415 115 10432 10434
subst 10414 10415 10398 10416 10435
refl 116
law 10437
subst 10413 115 10398 10436 10438
subst 10320 10399 10338 10412 10439
subst 10320 10338 10339 10397 10440
subst 10332 97 5 10336 10441
subst 10320 10321 17 10330 10442
mp 10308 10318 10443
intro 10444
mp 10317 2131 10445
intro 10446
gen 10447
mp 100 10313 10448
intro 10449
dne 10450
mp 10311 2131 10451
intro 10452
= 114 1
= 114 1099
= 1 5
refl 1
law 10457
subst 10456 1 0 2131 10458
= 1 10420
+ 17 0
add0 17
law 10462
refl 10461
law 10464
subst 10460 10461 17 10463 10465
subst 10455 0 1 10459 10466
subst 10454 25 5 2131 10467
mp 1699 2131 10468
intro 10469
dne 10470
mp 10311 2131 10471
intro 10472
mp 96 10453 10473
intro 10474
dne 10475
mp 10311 2131 10476
intro 10477
gen 10478
mp 84 2131 10479
intro 10480
dne 10481
intro 10482
intro 10483
gen 10484
gen 10485
mp 113 10307 10486
intro 10487
= 97 0
imp 10489 77
= 6 97
imp 10491 77
all 10492
imp 10493 77
imp 10490 10494
imp 102 10495
all 10496
= 0 0
imp 10498 77
= 0 97
imp 10500 77
all 10501
imp 10502 77
imp 10499 10503
ind 102
refl 0
law 10506
mp 10498 2131 10507
intro 10508
dne 10509
intro 10510
mp 10504 10505 10511
= 97 97
spec 10492 1 2131
refl 97
law 10515
mp 10513 10514 10516
intro 10517
intro 10518
intro 10519
gen 10520
mp 10497 10512 10521
mp 103 10488 10522
intro 10523
= 116 86
imp 10525 77
all 10526
imp 10527 77
spec 10526 1 2131
+ 115 5
= 10530 97
= 1 10321
refl 25
law 10533
subst 10532 25 5 2131 10534
subst 10333 5 25 10535 10335
= 10530 1
+ 39 10025
s 25
s 10321
= 1 10540
= 10540 1
+ 10025 39
+ 5 114
+ 10544 39
= 10545 1
+ 39 17
+ 1 10547
+ 5 252
= 10549 10406
spec 34 1 2131
spec 33 39 10551
spec 10550 17 10552
+ 17 39
+ 1 10554
+ 5 10415
= 10556 8
= 1099 10337
spec 15 17 2131
spec 10558 39 10559
refl 10555
law 10561
subst 10557 10554 10547 10560 10562
+ 10544 1
+ 5 1099
= 10564 10565
spec 23 1 2131
spec 22 17 10567
spec 10566 39 10568
subst 10546 10555 10548 10563 10569
subst 10546 10548 10538 10553 10570
s 10025
= 1 10545
+ 10025 0
s 10574
+ 10544 0
s 10576
= 10577 97
add0 10025
law 10579
refl 10575
law 10581
subst 10578 10574 10025 10580 10582
addS 10025 0
law 10584
subst 10546 10575 10572 10583 10585
refl 10543
law 10587
subst 10573 10543 10572 10586 10588
= 10540 97
spec 10558 1 10559
refl 10539
law 10592
subst 10590 25 10025 10591 10593
subst 10542 10572 10543 10589 10594
subst 10542 10543 10538 10571 10595
subst 10541 10539 10538 10596 10593
+ 10547 1
+ 10398 5
= 10599 1
+ 39 25
+ 39 10321
= 10602 252
refl 10601
law 10604
subst 10603 25 10025 10591 10605
= 10399 10347
spec 10408 17 10409
spec 10607 1 10608
subst 10600 10601 10538 10606 10609
= 10530 13
= 115 1
= 1 10415
= 10415 1
s 10461
= 10421 97
refl 10615
law 10617
subst 10616 10461 17 10463 10618
addS 17 0
law 10620
subst 10614 10615 86 10619 10621
refl 10554
law 10623
subst 10613 10554 86 10622 10624
subst 10612 10554 10547 10560 10625
refl 87
law 10627
subst 10611 86 10547 10626 10628
subst 10537 10598 10538 10610 10629
subst 10537 10538 10539 10597 10630
subst 10531 25 5 10536 10631
mp 88 10529 10632
intro 10633
mp 10528 2131 10634
intro 10635
gen 10636
mp 84 2131 10637
intro 10638
dne 10639
intro 10640
gen 10641
gen 10642
mp 94 10524 10643
intro 10644
spec 78 1 2131
spec 3 1 2131
mp 3 10646 10647
intro 10648
gen 10649
mp 81 10645 10650
intro 10651
* 57 97
* 5 97
* 17 10654
= 10653 10655
imp 72 10656
all 10657
* 47 0
* 1 0
* 5 10660
= 10659 10661
ind 72
* 57 0
= 10664 1
= 0 1
* 5 0
* 17 0
= 10668 58
= 1 10667
mul0 1
law 10671
refl 10660
law 10673
subst 10670 10660 0 10672 10674
refl 10667
law 10676
subst 10669 0 10660 10675 10677
= 1 10668
mul0 5
law 10680
subst 10679 10667 0 10681 10677
subst 10666 10667 10661 10678 10682
mul0 47
law 10684
subst 10665 0 10661 10683 10685
mp 10662 10663 10686
* 405 6
= 10688 1
+ 70 57
* 405 5
+ 10691 405
= 10692 1
+ 71 57
* 114 57
+ 10695 405
= 10696 1
+ 47 5
* 17 10698
+ 57 17
* 114 10700
* 114 1
= 10701 10702
* 17 6
= 1 10704
mulS 5 1
law 10706
refl 10654
law 10708
subst 10705 10654 10698 10707 10709
refl 10699
law 10711
subst 10703 10698 10654 10710 10712
= 1 10701
+ 57 1
* 114 10715
+ 10695 10702
= 10716 10717
* 142 8
* 142 5
* 142 1
+ 10720 10721
= 10719 10722
all 10723
spec 62 17 2131
spec 10724 47 10725
spec 10718 5 10726
subst 10714 10699 10694 10727 10712
subst 10697 10699 10655 10713 10728
+ 1 405
= 10692 10730
refl 10690
law 10732
subst 10731 70 71 2131 10733
subst 10693 10694 10655 10729 10734
mulS 57 1
law 10736
subst 10689 10690 10655 10735 10737
intro 10738
gen 10739
mp 10658 10687 10740
gen 10741
gen 10742
mp 75 10652 10743
intro 10744
+ 114 17
* 10746 5
= 10747 1
* 1 18
* 5 10746
= 10750 1
* 1 17
+ 10752 52
* 5 114
* 5 17
+ 10754 10755
= 10756 1
+ 58 52
* 114 5
+ 10759 10755
+ 10759 1
= 10760 10761
spec 54 1 2131
spec 53 5 10763
refl 10758
law 10765
subst 10762 52 47 10764 10766
+ 1 10755
= 10756 10768
spec 53 17 10763
refl 10753
law 10771
subst 10769 10752 58 10770 10772
subst 10757 10758 65 10767 10773
* 5 1099
+ 10754 47
= 10775 10776
spec 62 1 2131
spec 61 17 10778
spec 10777 5 10779
subst 10751 10753 65 10774 10780
* 10746 1
* 1 10746
= 10782 10783
spec 54 18 2131
spec 10784 1 10785
subst 10748 10749 65 10781 10786
gen 10787
gen 10788
gen 10789
mp 69 10745 10790
intro 10791
+ 5 97
* 17 10793
* 17 97
+ 57 10795
= 10794 10796
imp 60 10797
all 10798
* 5 10376
+ 47 10667
= 10800 10801
ind 60
* 17 10378
= 10804 1
= 57 1
+ 47 0
+ 57 0
= 10808 10715
refl 10807
law 10810
subst 10809 0 10667 10682 10811
= 1 10808
add0 47
law 10814
subst 10813 10807 47 10815 10811
subst 10806 10807 10801 10812 10816
= 10804 58
refl 10800
law 10819
subst 10818 10376 1 10382 10820
subst 10805 47 10801 10817 10821
mp 10802 10803 10822
+ 17 6
* 114 10824
= 10825 1
* 17 9
* 114 613
= 10828 1
+ 56 17
* 114 18
+ 10831 114
= 10832 1
+ 59 17
+ 405 10759
+ 10835 114
= 10836 1
+ 58 17
+ 57 10838
+ 10759 114
+ 405 10840
= 10841 406
* 114 6
= 1 10843
mulS 17 1
law 10845
refl 10795
law 10847
subst 10844 10795 10838 10846 10848
refl 10839
law 10850
subst 10842 10838 10795 10849 10851
+ 10835 1
+ 405 10761
= 10853 10854
+ 846 5
+ 10856 1
+ 846 8
= 10857 10858
all 10859
spec 23 57 2131
spec 10860 58 10861
spec 10855 17 10862
subst 10837 10839 10796 10852 10863
= 10832 10337
refl 10830
law 10866
subst 10865 56 59 2131 10867
subst 10833 10834 10796 10864 10868
mulS 17 8
law 10870
subst 10829 10830 10796 10869 10871
= 10825 10702
addS 5 1
law 10874
refl 10794
law 10876
subst 10873 10793 9 10875 10877
subst 10826 10827 10796 10872 10878
intro 10879
gen 10880
mp 10799 10823 10881
gen 10882
gen 10883
mp 63 10792 10884
intro 10885
= 10654 9954
imp 53 10887
all 10888
= 10660 36
ind 53
= 10667 1
* 0 5
= 1 10893
spec 37 1 2131
refl 36
law 10896
subst 10894 36 0 10895 10897
subst 10892 0 36 10898 10672
mp 10890 10891 10899
= 10704 1
= 10700 1
+ 52 5
* 6 17
= 1 10904
spec 50 1 2131
spec 49 5 10906
refl 9954
law 10908
subst 10905 9954 10903 10907 10909
= 10700 10025
refl 10698
law 10912
subst 10911 47 52 2131 10913
subst 10902 10903 9954 10910 10914
subst 10901 10698 9954 10915 10707
intro 10916
gen 10917
mp 10889 10900 10918
gen 10919
mp 55 10886 10920
intro 10921
* 6 97
+ 10654 97
= 10923 10924
imp 49 10925
all 10926
+ 10660 0
= 10093 10928
ind 49
= 10097 1
+ 10667 0
= 1 10932
add0 10660
law 10934
refl 10928
law 10936
subst 10933 10928 10660 10935 10937
subst 10666 10660 10928 10938 10675
subst 10931 0 10928 10939 10101
mp 10929 10930 10940
* 86 6
= 10942 1
+ 197 86
= 10944 1
+ 48 6
+ 57 5
+ 10947 86
= 10948 1
+ 48 5
s 10950
+ 10947 17
s 10952
= 10953 1
+ 10698 1
s 10955
+ 10700 5
s 10957
= 10958 1
+ 10698 97
+ 10700 6
+ 1 6
= 10961 10962
refl 10960
law 10964
subst 10963 10698 10654 10710 10965
= 1 10961
addS 10698 1
law 10968
subst 10967 10960 10956 10969 10965
subst 10959 10960 10924 10966 10970
= 10953 97
+ 10947 1
+ 10715 5
= 10973 10974
+ 405 5
+ 10976 1
+ 406 5
= 10977 10978
all 10979
spec 29 47 2131
spec 10980 1 10981
spec 10975 5 10982
refl 10951
law 10984
subst 10972 10950 10955 10983 10985
subst 10954 10956 10924 10971 10986
addS 48 5
law 10988
subst 10949 10951 10924 10987 10989
+ 1 86
= 10944 10991
subst 10992 46 48 2131 10250
subst 10945 10946 10924 10990 10993
mulS 6 1
law 10995
subst 10943 10248 10924 10994 10996
intro 10997
gen 10998
mp 10927 10941 10999
gen 11000
mp 51 10922 11001
intro 11002
* 39 97
= 11004 97
imp 44 11005
all 11006
* 39 0
= 11008 0
ind 44
mul0 39
law 11011
mp 11009 11010 11012
* 39 6
= 11014 1
+ 43 39
+ 161 39
= 11017 1
+ 43 0
s 11019
+ 161 0
s 11021
= 11022 1
s 43
= 162 97
refl 11024
law 11026
subst 11025 43 1 2131 11027
= 11022 97
add0 43
law 11030
refl 11020
law 11032
subst 11029 11019 43 11031 11033
subst 11023 11024 97 11028 11034
addS 43 0
law 11036
subst 11018 11020 97 11035 11037
mulS 39 1
law 11039
subst 11015 11016 97 11038 11040
intro 11041
gen 11042
mp 11007 11013 11043
mp 45 11003 11044
intro 11045
* 5 39
= 11047 1
+ 10660 1
+ 10667 5
= 11050 1
= 11050 13
refl 11049
law 11053
subst 11052 10660 0 10672 11054
subst 11051 2 1 10647 11055
mulS 1 0
law 11057
subst 11048 11049 1 11056 11058
gen 11059
mp 42 11046 11060
intro 11061
* 0 97
= 11063 0
imp 37 11064
all 11065
* 0 0
= 11067 0
ind 37
mul0 0
law 11070
mp 11068 11069 11071
* 0 6
= 11073 1
+ 36 0
+ 10893 0
= 11076 1
add0 36
law 11078
subst 11077 36 0 2131 11079
mulS 0 1
law 11081
subst 11074 11075 0 11080 11082
intro 11083
gen 11084
mp 11066 11072 11085
mp 38 11062 11086
intro 11087
+ 114 18
= 11089 1
+ 10746 5
= 11091 1
+ 5 17
+ 11093 1
+ 17 114
+ 11095 1
+ 17 1099
= 11096 11097
+ 10321 1
+ 114 8
= 11099 11100
all 11101
spec 23 5 2131
spec 11102 17 11103
spec 11098 1 11104
= 11091 13
spec 10558 5 10559
refl 19
law 11108
subst 11106 18 11093 11107 11109
subst 11092 11094 31 11105 11110
= 1 11091
+ 10746 1
= 11113 719
+ 718 1
+ 142 8
= 11115 11116
all 11117
spec 23 17 2131
spec 11118 5 11119
spec 11114 1 11120
subst 11112 19 20 11121 11109
subst 11090 19 31 11111 11122
gen 11123
gen 11124
gen 11125
mp 35 11088 11126
intro 11127
+ 17 13
+ 10321 17
= 1 11130
spec 11118 1 11119
spec 11101 5 11132
refl 26
law 11134
subst 11131 26 11129 11133 11135
= 11089 1099
= 25 10025
spec 15 5 2131
spec 11138 1 11139
refl 20
law 11141
subst 11137 8 13 11140 11142
subst 11090 11129 26 11136 11143
subst 11092 20 26 11144 11121
gen 11145
gen 11146
gen 11147
mp 30 11128 11148
intro 11149
+ 18 97
+ 17 10793
= 11151 11152
imp 21 11153
all 11154
+ 8 0
+ 5 10376
= 11156 11157
ind 21
+ 18 0
= 11160 1
= 18 25
= 1 10378
refl 10376
law 11164
subst 11163 10376 1 10382 11165
refl 8
law 11167
subst 11162 1 10376 11166 11168
add0 8
law 11170
subst 11161 8 11157 11169 11171
mp 11158 11159 11172
+ 10746 6
= 11174 1
s 19
s 11091
= 11177 1
s 20
s 11089
= 11180 1
+ 17 9
+ 114 613
= 11183 1099
= 1 10824
refl 10793
law 11186
subst 11185 10793 9 10875 11187
refl 11182
law 11189
subst 11184 9 10793 11188 11190
= 1 11183
addS 17 8
law 11193
subst 11192 11182 11179 11194 11190
subst 11181 11182 11152 11191 11195
= 11177 97
refl 11176
law 11198
subst 11197 19 20 2131 11199
subst 11178 11179 11152 11196 11200
addS 18 1
law 11202
subst 11175 11176 11152 11201 11203
intro 11204
gen 11205
mp 11155 11173 11206
gen 11207
gen 11208
mp 24 11150 11209
intro 11210
+ 97 5
= 10793 11212
imp 14 11213
all 11214
= 10376 2
ind 14
= 10378 1
+ 0 5
= 1 11219
refl 2
law 11221
subst 11220 2 1 10647 11222
subst 11218 1 2 11223 10382
mp 11216 11217 11224
= 10824 1
= 613 1
s 13
+ 6 17
= 1 11229
spec 11 1 2131
spec 10 5 11231
refl 11212
law 11233
subst 11230 11212 11228 11232 11234
= 613 97
refl 9
law 11237
subst 11236 8 13 2131 11238
subst 11227 11228 11212 11235 11239
subst 11226 9 11212 11240 10875
intro 11241
gen 11242
mp 11215 11225 11243
gen 11244
mp 16 11211 11245
intro 11246
+ 6 97
s 10793
= 11248 11249
imp 10 11250
all 11251
+ 97 0
= 11253 10377
ind 10
+ 6 0
= 11256 1
subst 10491 1 10376 11166 10516
add0 97
law 11259
subst 11257 97 10377 11258 11260
mp 11254 11255 11261
+ 86 6
= 11263 1
s 7
+ 86 5
s 11266
= 11267 1
s 9
s 613
= 11270 97
refl 11269
law 11272
subst 11271 9 10793 11188 11273
= 11267 97
refl 11265
law 11276
subst 11275 7 9 2131 11277
subst 11268 11269 11249 11274 11278
addS 6 1
law 11280
subst 11264 11265 11249 11279 11281
intro 11282
gen 11283
mp 11252 11262 11284
gen 11285
mp 12 11247 11286
intro 11287
+ 0 97
= 11289 97
imp 3 11290
all 11291
+ 0 0
= 11293 0
ind 3
add0 0
law 11296
mp 11294 11295 11297
+ 0 6
= 11299 1
s 2
s 11219
= 11302 97
refl 11301
law 11304
subst 11303 2 1 2131 11305
addS 0 1
law 11307
subst 11300 11301 97 11306 11308
intro 11309
gen 11310
mp 11292 11298 11311
mp 4 11288 11312"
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
