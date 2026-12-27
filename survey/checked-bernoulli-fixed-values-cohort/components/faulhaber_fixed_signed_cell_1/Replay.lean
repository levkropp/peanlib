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
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n8
= 12 13
imp 14 6
all 15
imp 16 6
v n1
s 18
+ 19 2
* 11 4
s 21
= 20 22
imp 23 6
all 24
imp 25 6
v n7
* 2 22
+ 28 18
= 27 29
imp 30 6
all 31
imp 32 6
imp 33 6
imp 26 34
imp 35 6
v n4
s 37
v n13
* 38 39
s 40
= 12 41
imp 42 6
all 43
imp 44 6
v n14
* 2 41
+ 47 10
= 46 48
imp 49 6
all 50
imp 51 6
imp 52 6
imp 45 53
imp 54 6
v n11
* 38 56
s 57
= 20 58
imp 59 6
all 60
imp 61 6
v n12
* 2 58
+ 64 18
= 63 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 62 70
imp 71 6
+ 2 2
= 37 73
imp 74 6
all 75
imp 76 6
= 10 18
imp 77 78
imp 77 6
= 10 2
imp 80 81
imp 82 6
imp 79 83
imp 84 6
imp 85 6
imp 72 86
imp 87 6
imp 88 6
imp 55 89
imp 90 6
imp 91 6
all 92
imp 93 6
imp 94 6
all 95
imp 96 6
imp 36 97
imp 17 98
all 99
all 100
* 1 37
s 102
= 12 103
imp 104 6
all 105
imp 106 6
v n5
* 2 103
+ 109 10
= 108 110
imp 111 6
all 112
imp 113 6
imp 114 6
imp 107 115
imp 116 6
* 1 27
s 118
= 20 119
imp 120 6
all 121
imp 122 6
* 2 119
+ 124 18
= 13 125
imp 126 6
all 127
imp 128 6
imp 129 6
imp 123 130
imp 131 6
= 0 73
imp 133 6
all 134
imp 135 6
imp 136 6
= 18 2
imp 137 138
imp 132 139
imp 117 140
imp 101 141
imp 9 142
all 143
all 144
all 145
all 146
all 147
all 148
all 149
all 150
all 151
all 152
z
s 154
s 155
s 156
s 157
s 158
= 12 159
imp 160 6
all 161
imp 162 6
v n9
* 11 164
s 165
= 20 166
imp 167 6
all 168
imp 169 6
v n10
* 2 166
+ 172 18
= 171 173
imp 174 6
all 175
imp 176 6
imp 177 6
imp 170 178
imp 179 6
v n15
* 38 181
s 182
= 12 183
imp 184 6
all 185
imp 186 6
v n16
* 2 183
+ 189 10
= 188 190
imp 191 6
all 192
imp 193 6
imp 194 6
imp 187 195
imp 196 6
= 20 41
imp 198 6
all 199
imp 200 6
+ 47 18
= 46 202
imp 203 6
all 204
imp 205 6
imp 206 6
imp 201 207
imp 208 6
imp 209 86
imp 210 6
imp 211 6
imp 197 212
imp 213 6
imp 214 6
all 215
imp 216 6
imp 217 6
all 218
imp 219 6
imp 180 220
imp 163 221
all 222
all 223
* 11 27
s 225
= 20 226
imp 227 6
all 228
imp 229 6
* 2 226
+ 231 18
= 13 232
imp 233 6
all 234
imp 235 6
imp 236 6
imp 230 237
imp 238 6
= 20 183
imp 240 6
all 241
imp 242 6
+ 189 18
= 188 244
imp 245 6
all 246
imp 247 6
imp 248 6
imp 243 249
imp 250 6
imp 251 86
imp 252 6
imp 253 6
imp 55 254
imp 255 6
imp 256 6
all 257
imp 258 6
imp 259 6
all 260
imp 261 6
imp 239 262
imp 163 263
all 264
all 265
+ 38 2
* 156 56
s 268
= 267 269
imp 270 6
all 271
imp 272 6
* 2 269
+ 274 37
= 63 275
imp 276 6
all 277
imp 278 6
imp 279 6
imp 273 280
imp 281 6
* 156 164
s 283
= 3 284
imp 285 6
all 286
imp 287 6
* 2 284
+ 289 0
= 171 290
imp 291 6
all 292
imp 293 6
imp 294 6
imp 288 295
imp 296 6
* 156 27
s 298
= 12 299
imp 300 6
all 301
imp 302 6
* 2 299
+ 304 10
= 13 305
imp 306 6
all 307
imp 308 6
imp 309 6
imp 303 310
imp 311 6
* 156 108
s 313
= 20 314
imp 315 6
all 316
imp 317 6
* 2 314
+ 319 18
= 4 320
imp 321 6
all 322
imp 323 6
imp 324 6
imp 318 325
imp 326 6
* 156 0
* 156 10
+ 329 63
= 328 330
* 156 18
+ 332 63
* 156 2
= 333 334
imp 331 335
imp 327 336
imp 312 337
imp 297 338
imp 282 339
imp 266 340
imp 224 341
all 342
all 343
all 344
all 345
all 346
all 347
all 348
all 349
all 350
all 351
all 352
all 353
all 354
imp 153 355"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
imp 172 107
all 215
all 216
+ 51 1
= 218 6
imp 219 83
all 220
imp 221 83
all 222
s 51
= 224 0
= 1 5
imp 225 226
= 218 224
imp 228 83
all 229
imp 230 83
= 7 224
imp 232 83
all 233
imp 234 83
* 224 1
+ 236 5
= 237 17
imp 238 83
all 239
imp 240 83
imp 241 83
imp 235 242
imp 243 83
imp 231 244
imp 245 83
imp 227 246
imp 247 83
= 1 51
imp 191 249
imp 248 250
all 251
all 252
+ 1 1
= 5 254
imp 255 83
all 256
imp 257 83
= 236 5
imp 259 83
all 260
imp 261 83
imp 258 262
imp 262 258
imp 264 83
imp 263 265
imp 266 83
all 267
= 8 0
imp 269 83
all 270
imp 271 83
imp 272 190
all 273
* 111 1
= 275 17
imp 276 83
all 277
imp 278 83
= 275 18
imp 280 83
all 281
imp 282 83
= 275 5
imp 284 83
all 285
imp 286 83
imp 283 287
imp 279 288
all 289
all 290
all 291
imp 283 279
imp 287 293
all 294
all 295
all 296
+ 17 147
+ 0 275
= 298 299
imp 300 83
all 301
imp 302 83
imp 303 83
all 304
imp 305 83
= 70 5
imp 307 83
all 308
imp 309 83
imp 306 310
all 311
all 312
* 126 5
+ 111 314
* 126 1
+ 17 316
= 315 317
imp 318 83
all 319
imp 320 83
imp 321 83
all 322
imp 323 83
+ 17 314
+ 111 316
= 325 326
imp 327 83
all 328
imp 329 83
imp 330 83
all 331
imp 332 83
imp 324 333
all 334
all 335
all 336
= 218 5
imp 338 83
all 339
imp 340 83
imp 341 196
all 342
s 111
= 7 344
imp 345 83
all 346
imp 347 83
* 344 1
+ 349 5
= 350 17
imp 351 83
all 352
imp 353 83
imp 354 83
imp 348 355
imp 356 83
imp 357 83
all 358
imp 359 83
all 360
all 361
= 7 111
imp 363 83
all 364
imp 365 83
+ 69 1
= 367 111
imp 368 83
imp 366 369
imp 370 83
imp 371 83
all 372
imp 373 83
imp 374 83
all 375
imp 376 83
imp 341 377
all 378
all 379
= 17 0
= 5 0
imp 381 382
= 218 111
imp 384 83
all 385
imp 386 83
= 7 126
imp 388 83
all 389
imp 390 83
* 111 17
+ 392 1
= 393 126
imp 394 83
imp 391 395
imp 396 83
imp 397 83
all 398
imp 399 83
imp 387 400
imp 401 83
imp 383 402
imp 403 83
imp 371 404
all 405
all 406
all 407
all 408
imp 382 190
= 218 17
imp 411 83
all 412
imp 413 83
imp 414 374
imp 415 83
imp 410 416
imp 417 83
imp 418 83
all 419
imp 420 83
all 421
all 422
= 7 17
imp 424 83
all 425
imp 426 83
imp 199 427
all 428
all 429
s 126
+ 431 1
v n5
s 433
= 432 434
imp 435 83
all 436
imp 437 83
* 431 5
+ 439 111
= 440 433
* 431 1
+ 442 17
= 443 433
imp 444 203
imp 441 445
imp 438 446
all 447
all 448
all 449
all 450
all 451
all 452
+ 344 1
= 454 433
imp 455 83
all 456
imp 457 83
* 126 111
+ 459 17
= 460 433
imp 461 83
imp 458 462
imp 463 83
= 7 433
imp 465 83
all 466
imp 467 83
+ 314 1
= 469 433
imp 470 83
imp 468 471
imp 472 83
= 111 5
= 17 1
imp 475 83
imp 474 476
imp 477 83
imp 473 478
imp 464 479
all 480
all 481
all 482
all 483
all 484
all 485
= 1 111
imp 381 487
+ 275 5
= 489 126
imp 490 83
all 491
imp 492 83
imp 493 83
imp 366 494
imp 495 83
imp 387 496
imp 497 83
imp 488 498
imp 499 83
imp 500 371
imp 404 501
imp 387 502
all 503
all 504
all 505
all 506
imp 500 368
imp 404 508
all 509
all 510
all 511
all 512
= 1 17
imp 382 514
+ 70 5
= 516 111
imp 517 83
all 518
imp 519 83
imp 520 83
imp 427 521
imp 522 83
imp 414 523
imp 524 83
imp 515 525
imp 526 83
+ 126 275
= 298 528
imp 529 83
all 530
imp 531 83
imp 532 83
all 533
imp 534 83
imp 527 535
all 536
all 537
all 538
imp 371 500
all 540
all 541
all 542
all 543
imp 527 83
all 545
imp 546 83
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 341 553
all 554
all 555
imp 191 107
imp 310 557
all 558
all 559
+ 17 126
* 433 5
+ 561 562
+ 17 111
* 433 1
+ 564 565
= 563 566
imp 567 83
all 568
imp 569 83
imp 570 83
all 571
imp 572 83
+ 126 562
+ 111 565
= 574 575
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 573 582
all 583
all 584
all 585
all 586
imp 582 573
all 588
all 589
all 590
all 591
imp 310 306
all 593
all 594
+ 111 17
+ 596 316
= 315 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 287
imp 287 604
imp 606 83
imp 605 607
imp 608 83
all 609
all 610
all 611
+ 564 1
= 613 5
imp 614 83
all 615
imp 616 83
imp 185 617
imp 324 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 324 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 366 103
imp 636 637
imp 324 638
all 639
all 640
all 641
+ 111 562
+ 17 565
= 643 644
imp 645 83
all 646
imp 647 83
imp 648 83
all 649
imp 650 83
= 574 644
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
imp 651 658
imp 582 659
all 660
all 661
all 662
all 663
+ 17 275
= 298 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 218 433
imp 695 83
all 696
imp 697 83
= 168 433
imp 699 83
all 700
imp 701 83
+ 565 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 514
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 468 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 433 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 381 693
+ 275 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 387 760
imp 761 83
imp 752 762
imp 763 83
imp 500 103
imp 764 765
all 766
all 767
all 768
all 769
= 516 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 427 775
imp 776 83
imp 414 777
imp 778 83
imp 410 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 527 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 382 487
= 516 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 427 812
imp 813 83
imp 414 814
imp 815 83
imp 807 816
imp 817 83
imp 818 514
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 248 190
all 826
imp 258 827
imp 827 258
imp 829 83
imp 828 830
imp 831 83
all 832
imp 258 83
imp 248 249
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
= 51 254
imp 843 83
all 844
imp 845 83
imp 846 83
* 224 5
+ 111 848
+ 17 236
= 849 850
imp 851 83
all 852
imp 853 83
imp 854 83
all 855
imp 856 83
= 17 254
imp 858 83
all 859
imp 860 83
imp 861 258
imp 258 861
imp 863 83
imp 862 864
imp 865 83
imp 857 866
imp 866 857
imp 868 83
imp 867 869
imp 870 83
all 871
all 872
+ 132 562
+ 596 565
= 874 875
imp 876 83
all 877
imp 878 83
imp 879 83
all 880
imp 881 83
imp 882 582
all 883
all 884
all 885
all 886
imp 582 882
all 888
all 889
all 890
all 891
= 18 254
imp 893 83
all 894
imp 895 83
imp 896 866
imp 866 896
imp 898 83
imp 897 899
imp 900 83
all 901
all 902
+ 5 51
= 904 254
imp 905 83
all 906
imp 907 83
imp 908 834
imp 834 908
imp 910 83
imp 909 911
imp 912 83
all 913
= 454 728
imp 915 83
all 916
imp 917 83
v n8
= 168 919
imp 920 83
all 921
imp 922 83
* 167 728
s 924
= 7 925
imp 926 83
all 927
imp 928 83
v n7
* 1 925
+ 931 5
= 930 932
imp 933 83
all 934
imp 935 83
imp 936 83
imp 929 937
imp 938 83
v n13
* 431 940
s 941
= 168 942
imp 943 83
all 944
imp 945 83
v n14
* 1 942
+ 948 17
= 947 949
imp 950 83
all 951
imp 952 83
imp 953 83
imp 946 954
imp 955 83
v n11
* 431 957
s 958
= 7 959
imp 960 83
all 961
imp 962 83
v n12
* 1 959
+ 965 5
= 964 966
imp 967 83
all 968
imp 969 83
imp 970 83
imp 963 971
imp 972 83
= 126 254
imp 974 83
all 975
imp 976 83
imp 977 37
imp 977 83
imp 979 475
imp 980 83
imp 978 981
imp 982 83
imp 983 83
imp 973 984
imp 985 83
imp 986 83
imp 956 987
imp 988 83
imp 989 83
all 990
imp 991 83
imp 992 83
all 993
imp 994 83
imp 939 995
imp 923 996
all 997
all 998
* 344 126
s 1000
= 168 1001
imp 1002 83
all 1003
imp 1004 83
* 1 1001
+ 1006 17
= 433 1007
imp 1008 83
all 1009
imp 1010 83
imp 1011 83
imp 1005 1012
imp 1013 83
* 344 930
s 1015
= 7 1016
imp 1017 83
all 1018
imp 1019 83
* 1 1016
+ 1021 5
= 919 1022
imp 1023 83
all 1024
imp 1025 83
imp 1026 83
imp 1020 1027
imp 1028 83
= 111 254
imp 1030 83
all 1031
imp 1032 83
imp 1033 83
imp 1034 103
imp 1029 1035
imp 1014 1036
imp 999 1037
imp 918 1038
all 1039
all 1040
all 1041
all 1042
all 1043
all 1044
all 1045
all 1046
all 1047
all 1048
imp 1049 1049
+ 236 940
= 1051 848
v n9
* 224 1053
s 1054
= 454 1055
imp 1056 83
all 1057
imp 1058 83
v n10
* 1 1055
+ 1061 111
= 1060 1062
imp 1063 83
all 1064
imp 1065 83
imp 1066 83
imp 1059 1067
imp 1068 83
* 224 930
s 1070
= 168 1071
imp 1072 83
all 1073
imp 1074 83
* 1 1071
+ 1076 17
= 919 1077
imp 1078 83
all 1079
imp 1080 83
imp 1081 83
imp 1075 1082
imp 1083 83
s 224
s 1085
s 1086
= 168 1087
imp 1088 83
all 1089
imp 1090 83
* 167 1053
s 1092
= 7 1093
imp 1094 83
all 1095
imp 1096 83
* 1 1093
+ 1098 5
= 1060 1099
imp 1100 83
all 1101
imp 1102 83
imp 1103 83
imp 1097 1104
imp 1105 83
v n15
* 431 1107
s 1108
= 168 1109
imp 1110 83
all 1111
imp 1112 83
v n16
* 1 1109
+ 1115 17
= 1114 1116
imp 1117 83
all 1118
imp 1119 83
imp 1120 83
imp 1113 1121
imp 1122 83
= 7 942
imp 1124 83
all 1125
imp 1126 83
+ 948 5
= 947 1128
imp 1129 83
all 1130
imp 1131 83
imp 1132 83
imp 1127 1133
imp 1134 83
imp 1135 984
imp 1136 83
imp 1137 83
imp 1123 1138
imp 1139 83
imp 1140 83
all 1141
imp 1142 83
imp 1143 83
all 1144
imp 1145 83
imp 1106 1146
imp 1091 1147
all 1148
all 1149
+ 224 1
= 1151 1087
imp 1152 83
all 1153
imp 1154 83
* 167 1060
s 1156
= 7 1157
imp 1158 83
all 1159
imp 1160 83
* 1 1157
+ 1162 5
= 957 1163
imp 1164 83
all 1165
imp 1166 83
imp 1167 83
imp 1161 1168
imp 1169 83
* 431 1114
s 1171
= 168 1172
imp 1173 83
all 1174
imp 1175 83
v n17
* 1 1172
+ 1178 17
= 1177 1179
imp 1180 83
all 1181
imp 1182 83
imp 1183 83
imp 1176 1184
imp 1185 83
* 431 947
s 1187
= 7 1188
imp 1189 83
all 1190
imp 1191 83
* 1 1188
+ 1193 5
= 1107 1194
imp 1195 83
all 1196
imp 1197 83
imp 1198 83
imp 1192 1199
imp 1200 83
imp 1201 984
imp 1202 83
imp 1203 83
imp 1186 1204
imp 1205 83
imp 1206 83
all 1207
imp 1208 83
imp 1209 83
all 1210
imp 1211 83
imp 1170 1212
imp 1091 1213
all 1214
all 1215
* 224 919
s 1217
= 454 1218
imp 1219 83
all 1220
imp 1221 83
* 1 1218
+ 1223 111
= 1053 1224
imp 1225 83
all 1226
imp 1227 83
imp 1228 83
imp 1222 1229
imp 1230 83
* 224 1060
s 1232
= 7 1233
imp 1234 83
all 1235
imp 1236 83
* 1 1233
+ 1238 5
= 957 1239
imp 1240 83
all 1241
imp 1242 83
imp 1243 83
imp 1237 1244
imp 1245 83
imp 847 475
imp 1246 1247
imp 1231 1248
imp 1216 1249
imp 1155 1250
* 167 957
s 1252
= 7 1253
imp 1254 83
all 1255
imp 1256 83
* 1 1253
+ 1258 5
= 964 1259
imp 1260 83
all 1261
imp 1262 83
imp 1263 83
imp 1257 1264
imp 1265 83
* 431 1177
s 1267
= 168 1268
imp 1269 83
all 1270
imp 1271 83
v n18
* 1 1268
+ 1274 17
= 1273 1275
imp 1276 83
all 1277
imp 1278 83
imp 1279 83
imp 1272 1280
imp 1281 83
= 7 1109
imp 1283 83
all 1284
imp 1285 83
+ 1115 5
= 1114 1287
imp 1288 83
all 1289
imp 1290 83
imp 1291 83
imp 1286 1292
imp 1293 83
imp 1294 984
imp 1295 83
imp 1296 83
imp 1282 1297
imp 1298 83
imp 1299 83
all 1300
imp 1301 83
imp 1302 83
all 1303
imp 1304 83
imp 1266 1305
imp 1091 1306
all 1307
all 1308
= 168 1055
imp 1310 83
all 1311
imp 1312 83
+ 1061 17
= 1060 1314
imp 1315 83
all 1316
imp 1317 83
imp 1318 83
imp 1313 1319
imp 1320 83
* 224 957
s 1322
= 7 1323
imp 1324 83
all 1325
imp 1326 83
* 1 1323
+ 1328 5
= 964 1329
imp 1330 83
all 1331
imp 1332 83
imp 1333 83
imp 1327 1334
imp 1335 83
imp 847 103
imp 1336 1337
imp 1321 1338
imp 1309 1339
imp 1155 1340
all 1341
= 454 1087
imp 1343 83
all 1344
imp 1345 83
* 167 964
s 1347
= 7 1348
imp 1349 83
all 1350
imp 1351 83
* 1 1348
+ 1353 5
= 940 1354
imp 1355 83
all 1356
imp 1357 83
imp 1358 83
imp 1352 1359
imp 1360 83
* 431 1273
s 1362
= 168 1363
imp 1364 83
all 1365
imp 1366 83
v n19
* 1 1363
+ 1369 17
= 1368 1370
imp 1371 83
all 1372
imp 1373 83
imp 1374 83
imp 1367 1375
imp 1376 83
= 7 1172
imp 1378 83
all 1379
imp 1380 83
+ 1178 5
= 1177 1382
imp 1383 83
all 1384
imp 1385 83
imp 1386 83
imp 1381 1387
imp 1388 83
imp 1389 984
imp 1390 83
imp 1391 83
imp 1377 1392
imp 1393 83
imp 1394 83
all 1395
imp 1396 83
imp 1397 83
all 1398
imp 1399 83
imp 1361 1400
imp 1091 1401
all 1402
all 1403
* 344 1060
s 1405
= 168 1406
imp 1407 83
all 1408
imp 1409 83
* 1 1406
+ 1411 17
= 957 1412
imp 1413 83
all 1414
imp 1415 83
imp 1416 83
imp 1410 1417
imp 1418 83
* 344 964
s 1420
= 7 1421
imp 1422 83
all 1423
imp 1424 83
* 1 1421
+ 1426 5
= 940 1427
imp 1428 83
all 1429
imp 1430 83
imp 1431 83
imp 1425 1432
imp 1433 83
imp 1434 1035
imp 1419 1435
imp 1404 1436
imp 1346 1437
all 1438
all 1439
= 947 932
imp 1441 83
all 1442
imp 1443 83
imp 1444 83
imp 929 1445
imp 1446 83
* 431 1368
s 1448
= 168 1449
imp 1450 83
all 1451
imp 1452 83
v n20
* 1 1449
+ 1455 17
= 1454 1456
imp 1457 83
all 1458
imp 1459 83
imp 1460 83
imp 1453 1461
imp 1462 83
= 7 1268
imp 1464 83
all 1465
imp 1466 83
+ 1274 5
= 1273 1468
imp 1469 83
all 1470
imp 1471 83
imp 1472 83
imp 1467 1473
imp 1474 83
imp 1475 984
imp 1476 83
imp 1477 83
imp 1463 1478
imp 1479 83
imp 1480 83
all 1481
imp 1482 83
imp 1483 83
all 1484
imp 1485 83
imp 1447 1486
imp 1091 1487
all 1488
all 1489
= 964 1007
imp 1491 83
all 1492
imp 1493 83
imp 1494 83
imp 1005 1495
imp 1496 83
* 344 940
s 1498
= 7 1499
imp 1500 83
all 1501
imp 1502 83
* 1 1499
+ 1504 5
= 947 1505
imp 1506 83
all 1507
imp 1508 83
imp 1509 83
imp 1503 1510
imp 1511 83
imp 1512 1035
imp 1497 1513
imp 1490 1514
imp 1346 1515
all 1516
all 1517
all 1518
* 431 1454
s 1520
= 168 1521
imp 1522 83
all 1523
imp 1524 83
v n21
* 1 1521
+ 1527 17
= 1526 1528
imp 1529 83
all 1530
imp 1531 83
imp 1532 83
imp 1525 1533
imp 1534 83
= 7 1363
imp 1536 83
all 1537
imp 1538 83
+ 1369 5
= 1368 1540
imp 1541 83
all 1542
imp 1543 83
imp 1544 83
imp 1539 1545
imp 1546 83
imp 1547 984
imp 1548 83
imp 1549 83
imp 1535 1550
imp 1551 83
imp 1552 83
all 1553
imp 1554 83
imp 1555 83
all 1556
imp 1557 83
imp 939 1558
imp 1091 1559
all 1560
all 1561
* 344 947
s 1563
= 7 1564
imp 1565 83
all 1566
imp 1567 83
* 1 1564
+ 1569 5
= 1107 1570
imp 1571 83
all 1572
imp 1573 83
imp 1574 83
imp 1568 1575
imp 1576 83
imp 1577 1035
imp 1014 1578
imp 1562 1579
imp 1346 1580
all 1581
all 1582
all 1583
all 1584
* 431 1526
s 1586
= 168 1587
imp 1588 83
all 1589
imp 1590 83
v n22
* 1 1587
+ 1593 17
= 1592 1594
imp 1595 83
all 1596
imp 1597 83
imp 1598 83
imp 1591 1599
imp 1600 83
= 7 1449
imp 1602 83
all 1603
imp 1604 83
+ 1455 5
= 1454 1606
imp 1607 83
all 1608
imp 1609 83
imp 1610 83
imp 1605 1611
imp 1612 83
imp 1613 984
imp 1614 83
imp 1615 83
imp 1601 1616
imp 1617 83
imp 1618 83
all 1619
imp 1620 83
imp 1621 83
all 1622
imp 1623 83
imp 939 1624
imp 923 1625
all 1626
all 1627
* 344 1107
s 1629
= 7 1630
imp 1631 83
all 1632
imp 1633 83
* 1 1630
+ 1635 5
= 1114 1636
imp 1637 83
all 1638
imp 1639 83
imp 1640 83
imp 1634 1641
imp 1642 83
imp 1643 1035
imp 1014 1644
imp 1628 1645
imp 918 1646
all 1647
all 1648
all 1649
all 1650
all 1651
* 431 1592
s 1653
= 168 1654
imp 1655 83
all 1656
imp 1657 83
v n23
* 1 1654
+ 1660 17
= 1659 1661
imp 1662 83
all 1663
imp 1664 83
imp 1665 83
imp 1658 1666
imp 1667 83
= 1526 966
imp 1669 83
all 1670
imp 1671 83
imp 1672 83
imp 963 1673
imp 1674 83
imp 1675 984
imp 1676 83
imp 1677 83
imp 1668 1678
imp 1679 83
imp 1680 83
all 1681
imp 1682 83
imp 1683 83
all 1684
imp 1685 83
imp 939 1686
imp 923 1687
all 1688
all 1689
= 1177 1022
imp 1691 83
all 1692
imp 1693 83
imp 1694 83
imp 1020 1695
imp 1696 83
imp 1697 1035
imp 1014 1698
imp 1690 1699
imp 918 1700
all 1701
all 1702
all 1703
all 1704
all 1705
all 1706
* 431 1659
s 1708
= 168 1709
imp 1710 83
all 1711
imp 1712 83
v n24
* 1 1709
+ 1715 17
= 1714 1716
imp 1717 83
all 1718
imp 1719 83
imp 1720 83
imp 1713 1721
imp 1722 83
imp 1723 987
imp 1724 83
imp 1725 83
all 1726
imp 1727 83
imp 1728 83
all 1729
imp 1730 83
imp 939 1731
imp 923 1732
all 1733
all 1734
imp 1735 1037
imp 918 1736
all 1737
all 1738
all 1739
all 1740
all 1741
all 1742
all 1743
v n25
= 1745 949
imp 1746 83
all 1747
imp 1748 83
imp 1749 83
imp 946 1750
imp 1751 83
imp 1752 987
imp 1753 83
imp 1754 83
all 1755
imp 1756 83
imp 1757 83
all 1758
imp 1759 83
imp 939 1760
imp 923 1761
all 1762
all 1763
imp 1764 1037
imp 918 1765
all 1766
all 1767
all 1768
all 1769
all 1770
all 1771
all 1772
all 1773
hyp
mp 1049 1775 1775
spec 1048 957 1776
spec 1774 1060 1777
spec 1744 1053 1778
spec 1707 919 1779
spec 1652 1087 1780
spec 1585 930 1781
spec 1519 728 1782
spec 1440 51 1783
spec 1342 5 1784
spec 1251 17 1785
+ 224 1085
= 1787 1087
spec 1153 1085 1775
= 1787 1
+ 51 51
+ 51 1791
+ 51 1792
+ 51 1793
= 1 1087
= 1087 1
+ 1793 51
= 1797 1
+ 1792 51
+ 51 1799
= 1800 218
= 1799 1
+ 1791 51
+ 51 1803
= 1804 218
+ 1791 1
+ 51 218
= 1806 1807
+ 51 5
+ 1809 1
+ 51 8
= 1810 1811
all 1812
spec 23 51 1775
spec 1813 51 1814
spec 1808 51 1815
refl 1804
law 1817
subst 1805 1803 1792 1816 1818
+ 1792 1
+ 51 1806
= 1820 1821
spec 1813 1791 1814
spec 1822 51 1823
subst 1802 1804 1793 1819 1824
refl 1800
law 1826
subst 1801 1799 1793 1825 1827
+ 1793 1
+ 51 1820
= 1829 1830
spec 1813 1792 1814
spec 1831 51 1832
subst 1798 1800 1794 1828 1833
s 1793
= 1 1797
+ 1793 0
s 1837
= 1838 192
add0 1793
law 1840
refl 1838
law 1842
subst 1839 1837 1793 1841 1843
addS 1793 0
law 1845
subst 1798 1838 1835 1844 1846
refl 1797
law 1848
subst 1836 1797 1835 1847 1849
= 1087 192
= 1086 1
s 1792
= 1 1799
+ 1792 0
s 1855
= 1856 192
add0 1792
law 1858
refl 1856
law 1860
subst 1857 1855 1792 1859 1861
addS 1792 0
law 1863
subst 1802 1856 1853 1862 1864
refl 1799
law 1866
subst 1854 1799 1853 1865 1867
= 1086 192
= 1085 1
s 1791
= 1 1803
= 1803 1
+ 1791 0
s 1874
= 1875 192
add0 1791
law 1877
refl 1875
law 1879
subst 1876 1874 1791 1878 1880
addS 1791 0
law 1882
subst 1873 1875 1871 1881 1883
refl 1803
law 1885
subst 1872 1803 1871 1884 1886
= 1085 192
= 1 1791
= 1791 1
+ 51 0
s 1891
= 1892 192
add0 51
law 1894
refl 1892
law 1896
subst 1893 1891 51 1895 1897
addS 51 0
law 1899
subst 1890 1892 224 1898 1900
refl 1791
law 1902
subst 1889 1791 224 1901 1903
refl 1085
law 1905
subst 1888 224 1791 1904 1906
subst 1870 1871 1803 1887 1907
subst 1870 1803 1792 1816 1908
refl 1086
law 1910
subst 1869 1085 1792 1909 1911
subst 1852 1853 1799 1868 1912
subst 1852 1799 1793 1825 1913
refl 1087
law 1915
subst 1851 1086 1793 1914 1916
subst 1796 1835 1797 1850 1917
subst 1796 1797 1794 1834 1918
subst 1795 1087 1794 1919 1916
+ 1791 1792
spec 1808 1792 1815
+ 1791 1085
= 1923 1806
refl 1923
law 1925
subst 1924 1085 1792 1909 1926
+ 1 1085
= 1787 1928
refl 1787
law 1930
subst 1929 224 1791 1904 1931
subst 1790 1923 1921 1927 1932
subst 1790 1921 1794 1922 1933
subst 1790 1794 1087 1920 1934
mp 1788 1789 1935
intro 1936
mp 1155 1786 1937
mp 1150 1938 1775
mp 1084 1939 1775
mp 1069 1940 1775
mp 847 1941 1775
refl 5
law 1943
subst 514 5 17 1942 1944
* 224 111
+ 1946 940
= 1947 236
= 432 1323
imp 1949 83
all 1950
imp 1951 83
+ 1328 126
= 964 1953
imp 1954 83
all 1955
imp 1956 83
imp 1957 83
imp 1952 1958
imp 1959 83
* 224 433
s 1961
= 7 1962
imp 1963 83
all 1964
imp 1965 83
* 1 1962
+ 1967 5
= 728 1968
imp 1969 83
all 1970
imp 1971 83
imp 1972 83
imp 1966 1973
imp 1974 83
* 167 930
s 1976
= 7 1977
imp 1978 83
all 1979
imp 1980 83
* 1 1977
+ 1982 5
= 919 1983
imp 1984 83
all 1985
imp 1986 83
imp 1987 83
imp 1981 1988
imp 1989 83
imp 956 1297
imp 1991 83
imp 1992 83
all 1993
imp 1994 83
imp 1995 83
all 1996
imp 1997 83
imp 1990 1998
imp 1091 1999
all 2000
all 2001
* 167 919
s 2003
= 7 2004
imp 2005 83
all 2006
imp 2007 83
* 1 2004
+ 2009 5
= 1053 2010
imp 2011 83
all 2012
imp 2013 83
imp 2014 83
imp 2008 2015
imp 2016 83
= 168 1188
imp 2018 83
all 2019
imp 2020 83
+ 1193 17
= 1107 2022
imp 2023 83
all 2024
imp 2025 83
imp 2026 83
imp 2021 2027
imp 2028 83
imp 2029 1392
imp 2030 83
imp 2031 83
all 2032
imp 2033 83
imp 2034 83
all 2035
imp 2036 83
imp 2017 2037
imp 1091 2038
all 2039
all 2040
* 224 728
s 2042
= 168 2043
imp 2044 83
all 2045
imp 2046 83
* 1 2043
+ 2048 17
= 930 2049
imp 2050 83
all 2051
imp 2052 83
imp 2053 83
imp 2047 2054
imp 2055 83
* 224 964
s 2057
= 7 2058
imp 2059 83
all 2060
imp 2061 83
* 1 2058
+ 2063 5
= 940 2064
imp 2065 83
all 2066
imp 2067 83
imp 2068 83
imp 2062 2069
imp 2070 83
imp 2071 1337
imp 2056 2072
imp 2041 2073
imp 1155 2074
imp 1123 1478
imp 2076 83
imp 2077 83
all 2078
imp 2079 83
imp 2080 83
all 2081
imp 2082 83
imp 1106 2083
imp 1091 2084
all 2085
all 2086
* 224 940
s 2088
= 7 2089
imp 2090 83
all 2091
imp 2092 83
* 1 2089
+ 2094 5
= 947 2095
imp 2096 83
all 2097
imp 2098 83
imp 2099 83
imp 2093 2100
imp 2101 83
imp 2102 1337
imp 1084 2103
imp 2087 2104
imp 1155 2105
all 2106
imp 1186 1550
imp 2108 83
imp 2109 83
all 2110
imp 2111 83
imp 2112 83
all 2113
imp 2114 83
imp 1170 2115
imp 1091 2116
all 2117
all 2118
* 344 919
s 2120
= 168 2121
imp 2122 83
all 2123
imp 2124 83
* 1 2121
+ 2126 17
= 1053 2127
imp 2128 83
all 2129
imp 2130 83
imp 2131 83
imp 2125 2132
imp 2133 83
imp 2134 1578
imp 2119 2135
imp 1346 2136
all 2137
all 2138
= 964 932
imp 2140 83
all 2141
imp 2142 83
imp 2143 83
imp 929 2144
imp 2145 83
imp 1282 1616
imp 2147 83
imp 2148 83
all 2149
imp 2150 83
imp 2151 83
all 2152
imp 2153 83
imp 2146 2154
imp 1091 2155
all 2156
all 2157
= 1060 1007
imp 2159 83
all 2160
imp 2161 83
imp 2162 83
imp 1005 2163
imp 2164 83
imp 2165 1644
imp 2158 2166
imp 1346 2167
all 2168
all 2169
all 2170
= 7 1521
imp 2172 83
all 2173
imp 2174 83
+ 1527 5
= 1526 2176
imp 2177 83
all 2178
imp 2179 83
imp 2180 83
imp 2175 2181
imp 2182 83
imp 2183 984
imp 2184 83
imp 2185 83
imp 1377 2186
imp 2187 83
imp 2188 83
all 2189
imp 2190 83
imp 2191 83
all 2192
imp 2193 83
imp 939 2194
imp 1091 2195
all 2196
all 2197
* 344 1114
s 2199
= 7 2200
imp 2201 83
all 2202
imp 2203 83
* 1 2200
+ 2205 5
= 1177 2206
imp 2207 83
all 2208
imp 2209 83
imp 2210 83
imp 2204 2211
imp 2212 83
imp 2213 1035
imp 1014 2214
imp 2198 2215
imp 1346 2216
all 2217
all 2218
all 2219
all 2220
= 7 1587
imp 2222 83
all 2223
imp 2224 83
+ 1593 5
= 1592 2226
imp 2227 83
all 2228
imp 2229 83
imp 2230 83
imp 2225 2231
imp 2232 83
imp 2233 984
imp 2234 83
imp 2235 83
imp 1463 2236
imp 2237 83
imp 2238 83
all 2239
imp 2240 83
imp 2241 83
all 2242
imp 2243 83
imp 939 2244
imp 923 2245
all 2246
all 2247
* 344 1177
s 2249
= 7 2250
imp 2251 83
all 2252
imp 2253 83
* 1 2250
+ 2255 5
= 1273 2256
imp 2257 83
all 2258
imp 2259 83
imp 2260 83
imp 2254 2261
imp 2262 83
imp 2263 1035
imp 1014 2264
imp 2248 2265
imp 918 2266
all 2267
all 2268
all 2269
all 2270
all 2271
= 1659 966
imp 2273 83
all 2274
imp 2275 83
imp 2276 83
imp 963 2277
imp 2278 83
imp 2279 984
imp 2280 83
imp 2281 83
imp 1535 2282
imp 2283 83
imp 2284 83
all 2285
imp 2286 83
imp 2287 83
all 2288
imp 2289 83
imp 939 2290
imp 923 2291
all 2292
all 2293
= 1368 1022
imp 2295 83
all 2296
imp 2297 83
imp 2298 83
imp 1020 2299
imp 2300 83
imp 2301 1035
imp 1014 2302
imp 2294 2303
imp 918 2304
all 2305
all 2306
all 2307
all 2308
all 2309
all 2310
imp 1601 987
imp 2312 83
imp 2313 83
all 2314
imp 2315 83
imp 2316 83
all 2317
imp 2318 83
imp 939 2319
imp 923 2320
all 2321
all 2322
imp 2323 1037
imp 918 2324
all 2325
all 2326
all 2327
all 2328
all 2329
all 2330
all 2331
= 1659 949
imp 2333 83
all 2334
imp 2335 83
imp 2336 83
imp 946 2337
imp 2338 83
imp 2339 987
imp 2340 83
imp 2341 83
all 2342
imp 2343 83
imp 2344 83
all 2345
imp 2346 83
imp 939 2347
imp 923 2348
all 2349
all 2350
imp 2351 1037
imp 918 2352
all 2353
all 2354
all 2355
all 2356
all 2357
all 2358
all 2359
all 2360
spec 1048 1053 1776
spec 2361 919 2362
spec 2332 957 2363
spec 2311 1060 2364
spec 2272 1087 2365
spec 2221 433 2366
spec 2171 126 2367
spec 2139 51 2368
spec 2107 1 2369
spec 2075 111 2370
mp 1155 2371 1937
mp 2002 2372 1775
mp 1975 2373 1775
mp 1960 2374 1775
mp 847 2375 1775
refl 1
law 2377
subst 226 1 111 2376 2378
* 224 126
= 1 2380
* 224 17
+ 2382 964
refl 1946
law 2384
subst 2381 1946 2383 1775 2385
subst 1948 111 1 2379 2386
subst 1052 17 5 1945 2387
intro 2388
= 0 254
imp 2390 83
all 2391
imp 2392 83
+ 0 51
= 2394 254
imp 2395 83
all 2396
imp 2397 83
imp 2393 83
imp 2398 2399
imp 2399 2398
imp 2401 83
imp 2400 2402
spec 913 0 1775
mp 2400 1775 1775
intro 2405
intro 2406
mp 2403 2404 2407
intro 2408
dne 2409
= 1 2394
spec 3 51 1775
refl 2394
law 2413
subst 2411 2394 51 2412 2414
subst 258 51 2394 2415 1775
mp 2398 2410 2416
+ 0 0
= 0 2418
spec 2391 0 1775
= 1 2418
add0 0
law 2422
refl 2418
law 2424
subst 2421 2418 0 2423 2425
mp 2419 2420 2426
intro 2427
mp 2393 2417 2428
intro 2429
mp 847 2389 2430
intro 2431
intro 2432
intro 2433
intro 2434
intro 2435
intro 2436
intro 2437
gen 2438
gen 2439
gen 2440
gen 2441
gen 2442
gen 2443
gen 2444
gen 2445
gen 2446
gen 2447
gen 2448
gen 2449
gen 2450
intro 2451
intro 2452
intro 1775
mp 1050 2453 2454
intro 2455
imp 258 846
imp 846 258
imp 2458 83
imp 2457 2459
imp 2460 83
imp 908 2461
imp 2461 908
imp 2463 83
imp 2462 2464
spec 902 1 1775
spec 901 51 2466
mp 2462 1775 1775
intro 2468
intro 2469
mp 2465 2467 2470
intro 2471
dne 2472
mp 908 2473 1775
mp 2457 1775 1775
intro 2475
intro 2476
mp 2460 2474 2477
intro 2478
dne 2479
mp 258 2480 1775
mp 846 1775 2481
intro 2482
intro 2483
mp 909 1775 2484
mp 2463 1775 1775
intro 2486
intro 2487
mp 2465 2467 2488
intro 2489
dne 2490
mp 258 1775 1775
intro 2492
dne 2493
intro 2494
mp 2457 1775 2495
mp 846 1775 1775
intro 2497
dne 2498
intro 2499
mp 2458 2496 2500
intro 2501
mp 2461 2491 2502
intro 2503
mp 910 2485 2504
intro 2505
gen 2506
mp 914 2456 2507
intro 2508
+ 126 848
= 2510 850
imp 2511 83
all 2512
imp 2513 83
imp 2514 83
all 2515
imp 2516 83
imp 1033 258
imp 258 1033
imp 2519 83
imp 2518 2520
imp 2521 83
imp 2517 2522
imp 2522 2517
imp 2524 83
imp 2523 2525
imp 2526 83
spec 872 5 1775
spec 2527 1 2528
mp 867 1775 1775
intro 2530
intro 2531
mp 870 2529 2532
intro 2533
dne 2534
+ 596 848
+ 17 17
+ 2537 236
= 2536 2538
imp 2539 83
all 2540
imp 2541 83
imp 2542 83
all 2543
imp 2544 83
+ 132 848
+ 596 236
= 2546 2547
imp 2548 83
all 2549
imp 2550 83
imp 2551 83
all 2552
imp 2553 83
+ 111 236
= 2510 2555
imp 2556 83
all 2557
imp 2558 83
imp 2559 83
all 2560
imp 2561 83
imp 2554 2562
+ 433 17
+ 2564 848
= 2565 2547
imp 2566 83
all 2567
imp 2568 83
imp 2569 83
all 2570
imp 2571 83
+ 433 848
= 2573 2555
imp 2574 83
all 2575
imp 2576 83
imp 2577 83
all 2578
imp 2579 83
imp 2572 2580
all 2581
all 2563
all 2583
spec 886 224 1775
spec 2584 5 2585
spec 2582 1 2586
spec 2563 1 2587
+ 0 848
= 2589 2538
imp 2590 83
all 2591
imp 2592 83
imp 2593 83
all 2594
imp 2595 83
+ 0 236
= 2536 2597
imp 2598 83
all 2599
imp 2600 83
imp 2601 83
all 2602
imp 2603 83
+ 126 111
+ 2605 848
= 2606 2597
imp 2607 83
all 2608
imp 2609 83
imp 2610 83
all 2611
imp 2612 83
= 2589 850
imp 2614 83
all 2615
imp 2616 83
imp 2617 83
all 2618
imp 2619 83
= 2606 850
imp 2621 83
all 2622
imp 2623 83
imp 2624 83
all 2625
imp 2626 83
imp 2620 2627
imp 2613 2628
+ 433 126
+ 2630 848
= 2631 2555
imp 2632 83
all 2633
imp 2634 83
imp 2635 83
all 2636
imp 2637 83
= 2631 850
imp 2639 83
all 2640
imp 2641 83
imp 2642 83
all 2643
imp 2644 83
imp 857 2645
imp 2638 2646
all 2647
imp 857 2517
imp 2562 2649
all 2650
all 2651
spec 663 224 1775
spec 2652 8 2653
spec 2648 0 2654
spec 2629 254 2655
= 236 18
imp 2657 83
all 2658
imp 2659 83
+ 17 848
= 2661 2597
imp 2662 83
all 2663
imp 2664 83
imp 2665 83
all 2666
imp 2667 83
imp 262 2668
spec 594 224 1775
spec 2669 8 2670
imp 896 2660
imp 2660 896
imp 2673 83
imp 2672 2674
spec 267 8 1775
mp 2672 1775 1775
intro 2677
intro 2678
mp 2675 2676 2679
intro 2680
dne 2681
mp 896 2682 1775
mp 2660 2671 2683
mp 2604 2656 2684
+ 2537 848
= 2686 2597
imp 2687 83
all 2688
imp 2689 83
imp 2690 83
all 2691
imp 2692 83
+ 111 111
+ 2694 848
= 2695 850
imp 2696 83
all 2697
imp 2698 83
imp 2699 83
all 2700
imp 2701 83
+ 2694 236
= 2661 2703
imp 2704 83
all 2705
imp 2706 83
imp 2707 83
all 2708
imp 2709 83
imp 2702 2710
= 2661 2555
imp 2712 83
all 2713
imp 2714 83
imp 2715 83
all 2716
imp 2717 83
imp 857 2718
all 2719
spec 336 224 1775
spec 2720 254 2721
spec 2711 0 2722
+ 5 5
= 236 2724
imp 2725 83
all 2726
imp 2727 83
spec 2669 254 2670
= 2724 254
imp 2730 83
all 2731
imp 2732 83
imp 2733 2728
imp 2728 2733
imp 2735 83
imp 2734 2736
spec 267 254 1775
mp 2734 1775 1775
intro 2739
intro 2740
mp 2737 2738 2741
intro 2742
dne 2743
= 254 254
spec 2731 1 1775
refl 254
law 2747
mp 2745 2746 2748
intro 2749
mp 2733 2744 2750
mp 2728 2729 2751
mp 2693 2723 2752
mp 2596 2685 2753
mp 2545 2588 2754
mp 857 2535 2755
intro 2756
mp 897 1775 2757
mp 2673 1775 1775
intro 2759
intro 2760
mp 2675 2676 2761
intro 2762
dne 2763
imp 2668 262
spec 312 224 1775
spec 2765 8 2766
= 2606 2703
imp 2768 83
all 2769
imp 2770 83
imp 2771 83
all 2772
imp 2773 83
imp 2702 2627
imp 2774 2775
spec 2648 254 2654
spec 2776 0 2777
imp 2562 2554
imp 2580 2572
all 2780
all 2779
all 2782
spec 891 224 1775
spec 2783 5 2784
spec 2781 1 2785
spec 2779 1 2786
mp 868 1775 1775
intro 2788
intro 2789
mp 870 2529 2790
intro 2791
dne 2792
mp 866 2793 1775
mp 857 2787 2794
mp 2545 2778 2795
mp 2693 2796 2752
mp 2604 2767 2797
mp 2660 2764 2798
intro 2799
mp 898 2758 2800
intro 2801
gen 2802
gen 2803
mp 903 2509 2804
intro 2805
+ 433 111
+ 2807 729
+ 2605 731
= 2808 2809
imp 2810 83
all 2811
imp 2812 83
imp 2813 83
all 2814
imp 2815 83
+ 728 126
* 930 5
+ 2817 2818
* 930 1
+ 2630 2820
= 2819 2821
imp 2822 83
all 2823
imp 2824 83
imp 2825 83
all 2826
imp 2827 83
* 728 17
+ 2807 2829
= 2830 2809
imp 2831 83
all 2832
imp 2833 83
spec 2826 5 1775
spec 2832 1 1775
= 2830 1
+ 574 17
+ 433 2829
+ 2839 111
= 2840 1
+ 575 17
+ 126 729
+ 2843 111
= 2844 1
* 1 433
+ 2846 564
+ 2605 729
= 1 2848
= 2848 1
+ 564 2846
+ 111 126
* 5 728
+ 2852 2853
= 2854 1
+ 2846 111
+ 17 2856
+ 2853 1
+ 111 2858
+ 2853 112
= 2859 2860
+ 126 8
+ 5 127
= 2862 2863
all 2864
spec 34 17 1775
spec 2865 2846 2866
spec 2861 111 2867
+ 111 2846
+ 17 2869
+ 126 2853
+ 111 2871
= 2872 112
+ 1 126
= 127 2874
spec 15 111 1775
spec 2875 2846 2876
refl 2870
law 2878
subst 2873 2869 2856 2877 2879
+ 2852 1
+ 111 127
= 2881 2882
+ 126 5
+ 2884 1
= 2885 2862
all 2886
spec 23 17 1775
spec 2887 111 2888
spec 2883 2846 2889
subst 2855 2870 2857 2880 2890
subst 2855 2857 2847 2868 2891
+ 2852 729
= 2893 2881
* 1 728
= 731 2895
spec 66 433 1775
spec 2896 1 2897
refl 566
law 2899
subst 2894 565 2846 2898 2900
+ 1 729
= 2848 2902
spec 2875 17 2876
refl 875
law 2905
subst 2903 596 564 2904 2906
subst 2850 566 2851 2901 2907
subst 2850 2851 2847 2892 2908
subst 2849 875 2847 2909 2906
+ 2856 17
+ 2853 126
+ 2912 111
= 2913 1
+ 2846 596
+ 2853 2605
= 2916 2858
refl 2915
law 2918
subst 2917 596 564 2904 2919
+ 2912 1
+ 2853 127
= 2921 2922
* 17 930
+ 2924 5
+ 2925 1
+ 2924 8
= 2926 2927
all 2928
spec 23 2846 1775
spec 2929 111 2930
spec 2923 17 2931
subst 2914 2915 2847 2920 2932
+ 1 111
= 2844 2934
= 2843 1
= 2843 127
refl 575
law 2938
subst 2937 565 2846 2898 2939
subst 2936 2869 2856 2877 2940
refl 2842
law 2942
subst 2935 575 2856 2941 2943
subst 2845 2911 2847 2933 2944
subst 2845 2847 875 2910 2945
= 2840 2934
refl 2838
law 2948
subst 2947 574 575 1775 2949
subst 2841 2842 875 2946 2950
* 5 433
+ 2952 561
= 1 2840
+ 2952 126
+ 2955 17
* 17 728
+ 2957 433
+ 2958 111
= 2959 1
+ 2952 132
+ 2957 2807
+ 2957 1
= 2962 2963
+ 433 1
+ 1 433
= 2965 2966
spec 15 126 1775
spec 2967 17 2968
refl 2961
law 2970
subst 2964 132 561 2969 2971
+ 2958 1
+ 2957 2965
= 2973 2974
* 111 930
+ 2976 5
+ 2977 1
+ 2976 8
= 2978 2979
all 2980
spec 23 2952 1775
spec 2981 126 2982
spec 2975 17 2983
subst 2960 2961 2953 2972 2984
= 2839 1
+ 126 2952
spec 2967 2952 2968
= 2839 2965
spec 2896 5 2897
refl 574
law 2991
subst 2989 562 2952 2990 2992
subst 2986 2987 2955 2988 2993
subst 2947 574 2955 2994 2949
subst 2841 2956 2953 2985 2995
subst 2954 2838 2953 2996 2949
+ 561 2952
+ 111 433
+ 2999 2957
= 3000 1
+ 17 2955
+ 111 2963
+ 2957 112
= 3003 3004
spec 2865 2952 2866
spec 3005 126 3006
+ 17 2987
+ 433 2957
+ 111 3009
= 3010 112
refl 3008
law 3012
subst 3011 2987 2955 2988 3013
+ 2999 1
+ 111 2965
= 3015 3016
spec 2887 126 2888
spec 3017 2952 3018
subst 3001 3008 3002 3014 3019
subst 3001 3002 2953 3007 3020
+ 2999 2829
= 3022 3015
refl 563
law 3024
subst 3023 562 2952 2990 3025
+ 1 2829
= 2830 3027
refl 874
law 3029
subst 3028 132 561 2969 3030
subst 2837 563 2998 3026 3031
subst 2837 2998 2953 3021 3032
subst 2837 2953 2838 2997 3033
subst 2837 2838 875 2951 3034
mp 876 2836 3035
intro 3036
mp 2834 2835 3037
intro 3038
mp 2828 1775 3039
intro 3040
gen 3041
mp 578 1775 3042
intro 3043
dne 3044
mp 2816 1775 3045
intro 3046
gen 3047
mp 581 1775 3048
intro 3049
dne 3050
intro 3051
gen 3052
gen 3053
gen 3054
gen 3055
mp 892 2806 3056
intro 3057
+ 728 2818
+ 433 2820
= 3059 3060
imp 3061 83
all 3062
imp 3063 83
imp 3064 83
all 3065
imp 3066 83
= 2839 732
imp 3068 83
all 3069
imp 3070 83
spec 3065 5 1775
spec 3069 1 1775
+ 17 574
+ 17 575
= 3074 3075
+ 1 2839
+ 1 2843
= 3077 3078
= 2839 2843
imp 3079 3080
* 930 111
+ 728 3082
+ 1 3083
= 3084 13
= 3083 5
imp 3085 3086
all 3087
spec 46 574 1775
spec 3088 575 3089
spec 3081 17 3090
+ 111 2839
= 3092 1
+ 111 2843
= 1 3094
= 3094 1
= 3094 112
refl 3075
law 3098
subst 3097 575 2856 2941 3099
subst 3096 2857 2847 2868 3100
subst 3095 3075 2847 3101 3099
subst 2850 2847 3075 3102 2909
subst 2837 875 3075 3103 1775
= 1 2830
subst 3105 874 2953 3033 3030
= 3092 112
refl 3074
law 3108
subst 3107 574 2955 2994 3109
subst 3093 3002 2953 3007 3110
subst 3093 2953 874 3106 3111
subst 3093 874 3075 3104 3112
mp 3076 3091 3113
mp 576 3073 3114
intro 3115
mp 3071 3072 3116
intro 3117
mp 3067 1775 3118
intro 3119
gen 3120
mp 878 1775 3121
intro 3122
dne 3123
mp 739 1775 3124
intro 3125
gen 3126
mp 881 1775 3127
intro 3128
dne 3129
intro 3130
gen 3131
gen 3132
gen 3133
gen 3134
mp 887 3058 3135
intro 3136
spec 267 1 1775
mp 264 1775 1775
intro 3139
intro 3140
mp 266 3138 3141
intro 3142
dne 3143
spec 2765 1 2766
= 849 2597
imp 3146 83
all 3147
imp 3148 83
imp 3149 83
all 3150
imp 3151 83
+ 126 236
= 849 3153
imp 3154 83
all 3155
imp 3156 83
imp 3157 83
all 3158
imp 3159 83
imp 2517 857
imp 3160 3161
spec 2652 1 2653
spec 2651 5 3163
spec 3162 0 3164
= 2661 3153
imp 3166 83
all 3167
imp 3168 83
imp 3169 83
all 3170
imp 3171 83
imp 2517 3172
spec 2720 5 2721
spec 3173 1 3174
mp 857 3175 1775
mp 2718 3165 3176
= 236 17
imp 3178 83
all 3179
imp 3180 83
spec 2669 5 2670
imp 861 3181
imp 3181 861
imp 3184 83
imp 3183 3185
spec 267 5 1775
mp 3183 1775 1775
intro 3188
intro 3189
mp 3186 3187 3190
intro 3191
dne 3192
mp 861 3193 1775
mp 3181 3182 3194
mp 3152 3177 3195
mp 2668 3145 3196
mp 262 3144 3197
intro 3198
mp 862 1775 3199
mp 3184 1775 1775
intro 3201
intro 3202
mp 3186 3187 3203
intro 3204
dne 3205
spec 2765 5 2766
= 2573 850
imp 3208 83
all 3209
imp 3210 83
imp 3211 83
all 3212
imp 3213 83
imp 857 3214
imp 2580 3215
all 3216
spec 2652 5 2653
spec 3217 1 3218
spec 2650 0 3219
spec 2720 1 2721
spec 2719 5 3221
mp 2718 3222 3176
mp 857 3220 3223
spec 2669 1 2670
mp 263 1775 1775
intro 3226
intro 3227
mp 266 3138 3228
intro 3229
dne 3230
mp 258 3231 1775
mp 262 3225 3232
mp 2668 3224 3233
mp 3152 3207 3234
mp 3181 3206 3235
intro 3236
mp 863 3200 3237
intro 3238
intro 3239
mp 867 1775 3240
imp 861 83
+ 51 848
= 3243 850
imp 3244 83
all 3245
imp 3246 83
imp 3247 83
all 3248
imp 3249 83
+ 51 236
= 849 3251
imp 3252 83
all 3253
imp 3254 83
imp 3255 83
all 3256
imp 3257 83
= 2510 3251
imp 3259 83
all 3260
imp 3261 83
imp 3262 83
all 3263
imp 3264 83
imp 3250 2517
imp 3265 3266
spec 3217 51 3218
spec 3267 1 3268
imp 225 514
= 237 111
imp 3271 83
all 3272
imp 3273 83
imp 3274 83
imp 235 3275
imp 3276 83
imp 231 3277
imp 3278 83
imp 3270 3279
imp 3280 83
imp 3281 83
all 3282
imp 818 83
all 3284
imp 3285 83
spec 548 5 1775
spec 3286 224 3287
imp 225 487
= 237 126
imp 3290 83
all 3291
imp 3292 83
imp 3293 83
imp 235 3294
imp 3295 83
imp 231 3296
imp 3297 83
imp 3289 3298
imp 3299 83
imp 3300 249
all 3301
imp 1034 3302
imp 3302 1034
imp 3304 83
imp 3303 3305
spec 841 17 1775
mp 3303 1775 1775
intro 3308
intro 3309
mp 3306 3307 3310
intro 3311
dne 3312
mp 1034 3313 1775
spec 3301 1 3314
mp 3281 3315 1775
spec 2719 17 3221
+ 433 236
= 2661 3318
imp 3319 83
all 3320
imp 3321 83
imp 3322 83
all 3323
imp 3324 83
imp 3300 3325
= 1 126
imp 382 3327
= 516 433
imp 3329 83
all 3330
imp 3331 83
imp 3332 83
imp 427 3333
imp 3334 83
imp 414 3335
imp 3336 83
imp 3328 3337
imp 3338 83
+ 728 275
= 298 3340
imp 3341 83
all 3342
imp 3343 83
imp 3344 83
all 3345
imp 3346 83
imp 3339 3347
all 3348
spec 538 17 1775
spec 3349 224 3350
spec 3326 1 3351
mp 3281 3352 1775
mp 3172 3317 3353
subst 3214 1 51 3316 3354
mp 3265 1775 3355
intro 3356
gen 3357
mp 3283 3288 3358
intro 3359
dne 3360
mp 3258 3269 3361
= 2661 3251
imp 3363 83
all 3364
imp 3365 83
imp 3366 83
all 3367
imp 3368 83
spec 2719 51 3221
imp 248 83
all 3371
spec 548 1 1775
spec 547 224 3373
imp 3281 249
all 3375
imp 3242 3376
imp 3376 3242
imp 3378 83
imp 3377 3379
spec 841 5 1775
mp 3377 1775 1775
intro 3382
intro 3383
mp 3380 3381 3384
intro 3385
dne 3386
imp 1033 861
imp 861 1033
imp 3389 83
imp 3388 3390
mp 3389 1775 1775
intro 3392
intro 3393
mp 3391 1775 3394
intro 3395
dne 3396
mp 861 3397 1775
mp 1033 1775 3398
intro 3399
mp 3242 3387 3400
spec 3375 1 3401
mp 248 3402 1775
imp 3281 3172
+ 433 275
= 298 3405
imp 3406 83
all 3407
imp 3408 83
imp 3409 83
all 3410
imp 3411 83
imp 818 3412
all 3413
spec 538 5 1775
spec 3414 224 3415
spec 3404 1 3416
mp 248 3417 1775
mp 2718 3222 3418
subst 2517 1 51 3403 3419
mp 3258 1775 3420
intro 3421
gen 3422
mp 3372 3374 3423
intro 3424
dne 3425
mp 3369 3370 3426
mp 3250 3362 3427
mp 857 1775 3428
intro 3429
= 2510 2597
imp 3431 83
all 3432
imp 3433 83
imp 3434 83
all 3435
imp 3436 83
imp 2620 2517
imp 3437 3438
spec 3217 0 3218
spec 3439 1 3440
mp 3152 3441 3195
spec 2719 0 3221
mp 862 1775 1775
intro 3444
intro 3445
mp 865 1775 3446
intro 3447
dne 3448
mp 861 3449 1775
mp 258 3231 3450
mp 262 3225 3451
mp 2668 3443 3452
mp 2620 3442 3453
mp 857 1775 3454
intro 3455
mp 3242 3430 3456
intro 3457
dne 3458
intro 3459
mp 868 3241 3460
intro 3461
gen 3462
gen 3463
mp 873 3137 3464
intro 3465
imp 225 249
= 237 51
imp 3468 83
all 3469
imp 3470 83
imp 3471 83
imp 235 3472
imp 3473 83
imp 231 3474
imp 3475 83
imp 3467 3476
imp 3477 83
imp 3478 249
all 3479
imp 847 3480
imp 3480 847
imp 3482 83
imp 3481 3483
spec 841 51 1775
mp 3482 1775 1775
intro 3486
intro 3487
mp 3484 3485 3488
intro 3489
dne 3490
= 1151 224
imp 3492 83
all 3493
imp 3494 83
= 3243 3251
imp 3496 83
all 3497
imp 3498 83
imp 3499 83
all 3500
imp 3501 83
+ 51 69
+ 51 70
= 3503 3504
imp 3505 83
all 3506
imp 3507 83
imp 3508 83
all 3509
imp 3510 83
= 1151 5
imp 3512 83
all 3513
imp 3514 83
imp 382 249
= 516 51
imp 3517 83
all 3518
imp 3519 83
imp 3520 83
imp 427 3521
imp 3522 83
imp 414 3523
imp 3524 83
imp 3516 3525
imp 3526 83
imp 3527 249
all 3528
imp 3515 3529
imp 3511 3530
= 3503 799
imp 3532 83
all 3533
imp 3534 83
imp 3535 83
all 3536
imp 3537 83
imp 3527 514
all 3539
imp 185 3540
imp 3538 3541
all 3542
spec 824 51 1775
spec 3543 51 3544
spec 3531 224 3545
= 2661 850
imp 3547 83
all 3548
imp 3549 83
imp 3550 83
all 3551
imp 3552 83
spec 673 224 1775
spec 3553 51 3554
mp 3502 3546 3555
+ 224 0
= 3557 224
spec 3493 0 1775
= 3557 1
= 1 224
refl 224
law 3562
subst 3561 224 1791 1904 3563
+ 1 0
= 3557 3565
refl 3557
law 3567
subst 3566 224 1791 1904 3568
subst 3560 1874 1791 1878 3569
subst 3560 1791 224 3564 3570
mp 3558 3559 3571
intro 3572
mp 3495 3556 3573
mp 3480 3491 3574
mp 847 3466 3575
intro 3576
imp 3281 250
spec 252 5 1775
spec 3578 1 3579
mp 248 3580 1775
imp 190 3181
imp 3181 190
imp 3583 83
imp 3582 3584
= 236 111
imp 3586 83
all 3587
imp 3588 83
imp 190 3589
imp 3589 190
imp 3591 83
imp 3590 3592
imp 3593 83
imp 3281 3594
= 70 126
imp 3596 83
all 3597
imp 3598 83
imp 190 3599
imp 3599 190
imp 3601 83
imp 3600 3602
imp 3603 83
imp 818 3604
all 3605
spec 796 5 1775
spec 3606 224 3607
spec 3595 1 3608
mp 248 3609 1775
mp 3582 1775 1775
intro 3611
intro 3612
mp 3585 3610 3613
intro 3614
dne 3615
mp 190 3616 1775
mp 3181 3206 3617
mp 861 1775 3618
intro 3619
mp 191 3581 3620
intro 3621
gen 3622
intro 3623
mp 837 1775 3624
= 0 51
= 218 51
imp 3627 83
all 3628
imp 3629 83
= 0 1
imp 3631 83
imp 341 3632
spec 188 0 1775
spec 3633 51 3634
spec 222 0 1775
mp 3630 3635 3636
spec 3375 1 1775
mp 248 3638 1775
imp 3281 190
all 3640
imp 861 3641
imp 3641 861
imp 3643 83
imp 3642 3644
spec 832 5 1775
mp 3642 1775 1775
intro 3647
intro 3648
mp 3645 3646 3649
intro 3650
dne 3651
mp 861 3652 1775
spec 3640 1 3653
mp 248 3654 1775
subst 226 1 0 3655 2378
subst 3631 1 51 3639 3656
mp 3626 3637 3657
mp 83 1775 3658
intro 3659
gen 3660
mp 3372 3374 3661
intro 3662
dne 3663
intro 3664
intro 3665
mp 838 3625 3666
intro 3667
gen 3668
mp 842 3577 3669
intro 3670
+ 111 69
+ 0 70
= 3672 3673
imp 3674 83
all 3675
imp 3676 83
imp 3677 83
all 3678
imp 3679 83
imp 527 190
all 3681
imp 341 3682
imp 3680 3683
spec 824 1 1775
spec 823 0 3685
spec 3684 224 3686
mp 2668 3687 3233
= 1791 224
spec 229 51 1775
mp 3689 3690 3564
intro 3691
mp 231 3688 3692
intro 3693
mp 828 1775 3694
spec 3640 1 1775
mp 248 3696 1775
subst 2517 1 0 3697 3419
mp 3152 1775 3698
intro 3699
gen 3700
mp 3372 3374 3701
intro 3702
dne 3703
mp 2668 3145 3704
mp 262 3144 3705
intro 3706
mp 829 3695 3707
intro 3708
gen 3709
mp 833 3671 3710
intro 3711
= 454 17
imp 3713 83
all 3714
imp 3715 83
= 168 126
imp 3717 83
all 3718
imp 3719 83
imp 391 103
imp 3720 3721
imp 651 3722
all 3723
spec 641 5 1775
spec 3724 1 3725
spec 639 17 3726
+ 433 147
= 3728 528
imp 3729 83
all 3730
imp 3731 83
imp 3732 83
all 3733
imp 3734 83
+ 728 316
= 315 3736
imp 3737 83
all 3738
imp 3739 83
imp 3740 83
all 3741
imp 3742 83
+ 728 314
= 3744 317
imp 3745 83
all 3746
imp 3747 83
imp 3748 83
all 3749
imp 3750 83
imp 3751 324
imp 3743 3752
+ 111 731
= 2843 3754
imp 3755 83
all 3756
imp 3757 83
imp 3758 83
all 3759
imp 3760 83
+ 111 729
+ 17 731
= 3762 3763
imp 3764 83
all 3765
imp 3766 83
imp 3767 83
all 3768
imp 3769 83
= 2843 3763
imp 3771 83
all 3772
imp 3773 83
imp 3774 83
all 3775
imp 3776 83
imp 3770 3777
imp 3761 3778
all 3779
all 3780
spec 663 5 1775
spec 3781 1 3782
spec 661 111 3783
spec 3753 17 3784
imp 381 3327
= 489 433
imp 3787 83
all 3788
imp 3789 83
imp 3790 83
imp 366 3791
imp 3792 83
imp 387 3793
imp 3794 83
imp 3786 3795
imp 3796 83
= 325 3736
imp 3798 83
all 3799
imp 3800 83
imp 3801 83
all 3802
imp 3803 83
imp 3797 3804
= 1 433
imp 382 3806
= 516 728
imp 3808 83
all 3809
imp 3810 83
imp 3811 83
imp 427 3812
imp 3813 83
imp 414 3814
imp 3815 83
imp 3807 3816
imp 3817 83
+ 930 275
= 298 3819
imp 3820 83
all 3821
imp 3822 83
imp 3823 83
all 3824
imp 3825 83
imp 3818 3826
all 3827
spec 538 111 1775
spec 3828 5 3829
spec 3805 1 3830
mp 818 3831 1775
mp 3412 3785 3832
mp 3735 3833 1775
mp 535 3727 3834
mp 815 1775 1775
intro 3836
intro 3837
mp 817 1775 3838
intro 3839
dne 3840
= 218 344
imp 3842 83
all 3843
imp 3844 83
= 218 431
imp 3846 83
all 3847
imp 3848 83
= 432 5
imp 3850 83
all 3851
imp 3852 83
imp 3853 341
imp 3849 3854
imp 107 341
imp 414 3856
all 3857
spec 124 51 1775
spec 3858 167 3859
spec 3855 5 3860
= 2 111
imp 3862 83
all 3863
imp 3864 83
imp 96 222
spec 174 0 1775
spec 3866 17 3867
spec 96 17 1775
mp 3865 3868 3869
mp 3845 3861 3870
mp 3716 3871 1775
mp 414 3841 3872
mp 427 1775 1775
intro 3874
intro 3875
mp 813 3873 3876
intro 3877
dne 3878
mp 427 3835 3879
mp 3716 3880 1775
intro 3881
gen 3882
intro 3883
intro 3884
gen 3885
gen 3886
gen 3887
mp 825 3712 3888
intro 3889
+ 126 147
= 3891 299
imp 3892 83
all 3893
imp 3894 83
imp 3895 83
all 3896
imp 3897 83
+ 0 316
= 325 3899
imp 3900 83
all 3901
imp 3902 83
imp 3903 83
all 3904
imp 3905 83
imp 3906 287
spec 312 5 1775
spec 3907 17 3908
+ 433 314
= 3910 317
imp 3911 83
all 3912
imp 3913 83
imp 3914 83
all 3915
imp 3916 83
+ 17 562
= 3918 575
imp 3919 83
all 3920
imp 3921 83
imp 3922 83
all 3923
imp 3924 83
imp 651 3925
all 3926
spec 336 5 1775
spec 3927 1 3928
spec 334 17 3929
+ 433 316
= 325 3931
imp 3932 83
all 3933
imp 3934 83
imp 3935 83
all 3936
imp 3937 83
imp 500 3938
spec 3349 5 3350
spec 3939 1 3940
mp 527 3941 1775
mp 535 3930 3942
subst 3917 1 0 1775 3943
mp 3898 3909 3944
intro 3945
mp 789 1775 3946
imp 381 190
= 489 0
imp 3949 83
all 3950
imp 3951 83
imp 3952 83
imp 366 3953
imp 3954 83
imp 387 3955
imp 3956 83
imp 3948 3957
imp 3958 83
imp 3959 83
all 3960
imp 781 83
all 3962
imp 3963 83
spec 548 0 1775
spec 3964 5 3965
= 111 0
imp 3967 190
= 218 126
imp 3969 83
all 3970
imp 3971 83
+ 316 5
= 3973 0
imp 3974 83
all 3975
imp 3976 83
imp 3977 83
imp 391 3978
imp 3979 83
imp 3972 3980
imp 3981 83
imp 3968 3982
imp 3983 83
imp 3984 190
spec 783 17 1775
spec 3985 1 3986
mp 3959 3987 1775
= 3910 3899
imp 3989 83
all 3990
imp 3991 83
imp 3992 83
all 3993
imp 3994 83
imp 3995 103
imp 103 3995
imp 3997 83
imp 3996 3998
= 17 126
imp 3967 4000
= 454 126
imp 4002 83
all 4003
imp 4004 83
+ 316 111
= 4006 433
imp 4007 83
all 4008
imp 4009 83
imp 4010 83
imp 4005 4011
imp 4012 83
imp 3972 4013
imp 4014 83
imp 4001 4015
imp 4016 83
+ 728 562
+ 0 565
= 4018 4019
imp 4020 83
all 4021
imp 4022 83
imp 4023 83
all 4024
imp 4025 83
imp 4026 475
imp 475 4026
imp 4028 83
imp 4027 4029
imp 4030 83
imp 3984 4031
imp 4017 4032
= 5 433
imp 692 4034
= 703 728
imp 4036 83
all 4037
imp 4038 83
imp 4039 83
imp 702 4040
imp 4041 83
imp 698 4042
imp 4043 83
imp 4035 4044
imp 4045 83
imp 692 190
= 716 0
imp 4048 83
all 4049
imp 4050 83
imp 4051 83
imp 468 4052
imp 4053 83
imp 698 4054
imp 4055 83
imp 4047 4056
imp 4057 83
+ 930 729
+ 0 731
= 4059 4060
imp 4061 83
all 4062
imp 4063 83
imp 4064 83
all 4065
imp 4066 83
imp 4067 103
imp 103 4067
imp 4069 83
imp 4068 4070
imp 4071 83
imp 4058 4072
imp 4046 4073
all 4074
= 433 0
= 5 728
imp 4076 4077
= 218 728
imp 4079 83
all 4080
imp 4081 83
= 168 728
imp 4083 83
all 4084
imp 4085 83
+ 731 17
= 4087 930
imp 4088 83
all 4089
imp 4090 83
imp 4091 83
imp 4086 4092
imp 4093 83
imp 4082 4094
imp 4095 83
imp 4078 4096
imp 4097 83
imp 4076 514
= 7 728
imp 4100 83
all 4101
imp 4102 83
+ 731 5
= 4104 111
imp 4105 83
all 4106
imp 4107 83
imp 4108 83
imp 4103 4109
imp 4110 83
imp 4082 4111
imp 4112 83
imp 4099 4113
imp 4114 83
+ 919 2818
+ 126 2820
= 4116 4117
imp 4118 83
all 4119
imp 4120 83
imp 4121 83
all 4122
imp 4123 83
imp 4124 103
imp 103 4124
imp 4126 83
imp 4125 4127
imp 4128 83
imp 4115 4129
imp 4098 4130
all 4131
all 4132
= 728 0
imp 4134 693
= 218 930
imp 4136 83
all 4137
imp 4138 83
= 168 930
imp 4140 83
all 4141
imp 4142 83
+ 2820 17
= 4144 126
imp 4145 83
all 4146
imp 4147 83
imp 4148 83
imp 4143 4149
imp 4150 83
imp 4139 4151
imp 4152 83
imp 4135 4153
imp 4154 83
imp 4134 514
= 7 930
imp 4157 83
all 4158
imp 4159 83
+ 2820 5
= 4161 111
imp 4162 83
all 4163
imp 4164 83
imp 4165 83
imp 4160 4166
imp 4167 83
imp 4139 4168
imp 4169 83
imp 4156 4170
imp 4171 83
* 919 5
+ 433 4173
* 919 1
+ 126 4175
= 4174 4176
imp 4177 83
all 4178
imp 4179 83
imp 4180 83
all 4181
imp 4182 83
imp 4183 103
imp 103 4183
imp 4185 83
imp 4184 4186
imp 4187 83
imp 4172 4188
imp 4155 4189
all 4190
all 4191
all 4192
spec 750 17 1775
spec 4193 111 4194
spec 4133 0 4195
spec 4075 5 4196
spec 4033 1 4197
mp 764 4198 1775
mp 3959 4199 1775
mp 3996 1775 1775
intro 4201
intro 4202
mp 3999 4200 4203
intro 4204
dne 4205
= 275 126
imp 4207 83
all 4208
imp 4209 83
= 316 5
imp 4211 83
all 4212
imp 4213 83
= 3918 4019
imp 4215 83
all 4216
imp 4217 83
imp 4218 83
all 4219
imp 4220 83
imp 4214 4221
spec 594 17 1775
spec 4222 111 4223
mp 4210 4224 1775
mp 3995 4206 4225
subst 475 1 0 3988 4226
mp 382 1775 4227
intro 4228
gen 4229
mp 3961 3966 4230
intro 4231
dne 4232
intro 4233
mp 790 3947 4234
intro 4235
intro 4236
gen 4237
gen 4238
gen 4239
mp 797 3890 4240
intro 4241
= 0 0
imp 382 4243
+ 70 0
= 4245 0
imp 4246 83
all 4247
imp 4248 83
imp 4249 83
imp 414 4250
imp 4251 83
imp 414 4252
imp 4253 83
imp 4244 4254
imp 4255 83
= 753 0
imp 4257 83
all 4258
imp 4259 83
imp 4260 83
imp 636 4261
imp 4262 83
imp 387 4263
imp 4264 83
imp 383 4265
imp 4266 83
imp 3959 103
imp 4267 4268
imp 3967 382
+ 316 17
= 4271 0
imp 4272 83
all 4273
imp 4274 83
imp 4275 83
imp 3720 4276
imp 4277 83
imp 3972 4278
imp 4279 83
imp 4270 4280
imp 4281 83
imp 3984 103
imp 4282 4283
all 4284
all 4269
all 4286
spec 769 0 1775
spec 4287 5 4288
spec 4285 1 4289
spec 4269 0 4290
mp 781 4291 1775
refl 0
law 4293
intro 4294
mp 4244 1775 4295
mp 414 1775 1775
* 5 0
+ 4298 0
= 4299 0
spec 4247 0 1775
* 17 0
+ 4302 0
= 4303 1
= 4303 3565
mul0 5
law 4306
refl 4299
law 4308
subst 4305 4298 0 4307 4309
subst 4304 2418 0 2423 4310
mp 4300 4301 4311
intro 4312
mp 4249 4297 4313
intro 4314
intro 4315
mp 4253 4296 4316
intro 4317
mp 4256 4292 4318
intro 4319
gen 4320
gen 4321
mp 784 4242 4322
intro 4323
imp 381 83
imp 4005 755
imp 4326 83
= 4271 433
imp 4328 83
all 4329
imp 4330 83
imp 4331 83
imp 3720 4332
imp 4333 83
= 111 17
imp 458 4329
imp 4336 83
imp 4335 83
imp 103 4338
= 432 433
imp 4340 83
all 4341
imp 4342 83
+ 314 111
= 4344 433
imp 4345 83
imp 4343 4346
imp 4347 83
+ 434 1
= 4349 728
imp 4350 83
all 4351
imp 4352 83
* 433 17
+ 4354 126
= 4355 728
imp 4356 83
imp 4353 4357
imp 4358 83
+ 562 1
= 4360 728
imp 4361 83
imp 4103 4362
imp 4363 83
= 126 1
imp 4365 83
imp 37 4366
imp 4367 83
imp 4364 4368
imp 4359 4369
s 728
+ 4371 1
= 4372 930
imp 4373 83
all 4374
imp 4375 83
* 728 111
+ 4377 433
= 4378 930
imp 4379 83
imp 4376 4380
imp 4381 83
+ 729 1
= 4383 930
imp 4384 83
imp 4160 4385
imp 4386 83
= 433 1
imp 4388 83
imp 474 4389
imp 4390 83
imp 4387 4391
imp 4382 4392
all 4393
= 454 919
imp 4395 83
all 4396
imp 4397 83
* 930 126
+ 4399 17
= 4400 919
imp 4401 83
imp 4398 4402
imp 4403 83
= 7 919
imp 4405 83
all 4406
imp 4407 83
+ 2818 1
= 4409 919
imp 4410 83
imp 4408 4411
imp 4412 83
= 126 5
imp 4414 476
imp 4415 83
imp 4413 4416
imp 4404 4417
all 4418
all 4419
= 454 1053
imp 4421 83
all 4422
imp 4423 83
* 919 111
+ 4425 17
= 4426 1053
imp 4427 83
imp 4424 4428
imp 4429 83
= 7 1053
imp 4431 83
all 4432
imp 4433 83
+ 4173 1
= 4435 1053
imp 4436 83
imp 4434 4437
imp 4438 83
imp 4439 478
imp 4430 4440
all 4441
all 4442
all 4443
= 460 1060
imp 4445 83
imp 458 4446
imp 4447 83
= 469 1060
imp 4449 83
imp 468 4450
imp 4451 83
imp 4452 478
imp 4448 4453
all 4454
all 4455
all 4456
all 4457
spec 485 433 1775
spec 4458 126 4459
spec 4444 5 4460
spec 4420 111 4461
spec 4394 1 4462
spec 4370 17 4463
mp 4348 4464 1775
mp 4337 4465 1775
mp 4335 1775 1775
intro 4467
intro 4468
mp 4339 4466 4469
intro 4470
dne 4471
intro 4472
mp 458 1775 1775
mp 4328 4474 1775
intro 4475
mp 4337 4473 4476
mp 4335 1775 4477
intro 4478
gen 4479
mp 4330 1775 4480
intro 4481
dne 4482
intro 4483
mp 4331 1775 1775
intro 4485
intro 4486
mp 4333 1775 4487
intro 4488
dne 4489
mp 4331 4484 4490
intro 4491
mp 3720 1775 1775
intro 4493
intro 4494
mp 4333 1775 4495
intro 4496
dne 4497
mp 3720 4492 4498
intro 4499
= 5 126
imp 3967 4501
imp 3972 4334
imp 4503 83
imp 4502 4504
mp 4503 1775 1775
intro 4506
intro 4507
mp 4505 1775 4508
intro 4509
dne 4510
= 0 111
imp 4512 83
= 2 126
imp 4514 83
all 4515
imp 4516 83
imp 3632 341
imp 96 4518
spec 209 0 1775
spec 4519 111 4520
spec 96 111 1775
mp 4517 4521 4522
subst 190 0 111 1775 4294
mp 3967 1775 4524
intro 4525
mp 4513 4523 4526
mp 3972 4511 4527
mp 4334 4500 4528
intro 4529
mp 4005 1775 1775
mp 754 4531 1775
intro 4532
mp 4327 4530 4533
mp 37 1775 4534
intro 4535
gen 4536
mp 756 1775 4537
intro 4538
dne 4539
intro 4540
mp 757 1775 1775
intro 4542
intro 4543
mp 759 1775 4544
intro 4545
dne 4546
mp 757 4541 4547
intro 4548
mp 636 1775 1775
intro 4550
intro 4551
mp 759 1775 4552
intro 4553
dne 4554
mp 636 4549 4555
intro 4556
mp 761 1775 1775
intro 4558
intro 4559
mp 763 1775 4560
intro 4561
dne 4562
= 0 17
imp 4564 83
spec 4519 17 4520
mp 3865 4566 3869
subst 190 0 17 1775 4294
mp 381 1775 4568
intro 4569
mp 4565 4567 4570
mp 387 4563 4571
mp 760 4557 4572
mp 103 1775 4573
intro 4574
mp 488 1775 1775
intro 4576
intro 4577
mp 499 1775 4578
intro 4579
dne 4580
mp 381 4581 1775
subst 226 1 111 4582 2378
mp 752 1775 1775
intro 4584
intro 4585
mp 763 1775 4586
intro 4587
dne 4588
mp 381 4589 1775
subst 475 111 1 4583 4590
mp 103 1775 4591
intro 4592
mp 4325 4575 4593
intro 4594
dne 4595
intro 4596
intro 4597
gen 4598
gen 4599
gen 4600
gen 4601
mp 770 4324 4602
intro 4603
imp 692 83
+ 126 2818
+ 17 2820
= 4606 4607
imp 4608 83
all 4609
imp 4610 83
imp 4611 83
all 4612
imp 4613 83
imp 4103 475
imp 918 4615
imp 4614 4616
+ 111 4173
+ 17 4175
= 4618 4619
imp 4620 83
all 4621
imp 4622 83
imp 4623 83
all 4624
imp 4625 83
imp 4160 103
imp 4143 4627
imp 4626 4628
all 4629
spec 641 126 1775
spec 4630 5 4631
spec 4617 1 4632
= 730 3763
imp 4634 83
all 4635
imp 4636 83
imp 4637 83
all 4638
imp 4639 83
+ 433 731
= 3762 4641
imp 4642 83
all 4643
imp 4644 83
imp 4645 83
all 4646
imp 4647 83
+ 728 2820
= 4606 4649
imp 4650 83
all 4651
imp 4652 83
imp 4653 83
all 4654
imp 4655 83
= 3059 4607
imp 4657 83
all 4658
imp 4659 83
imp 4660 83
all 4661
imp 4662 83
imp 4663 4614
imp 4656 4664
+ 111 4175
= 4174 4666
imp 4667 83
all 4668
imp 4669 83
imp 4670 83
all 4671
imp 4672 83
= 4174 4619
imp 4674 83
all 4675
imp 4676 83
imp 4677 83
all 4678
imp 4679 83
imp 4626 4680
imp 4673 4681
all 4682
* 1053 5
+ 126 4684
* 1053 1
+ 111 4686
= 4685 4687
imp 4688 83
all 4689
imp 4690 83
imp 4691 83
all 4692
imp 4693 83
+ 111 4684
+ 17 4686
= 4695 4696
imp 4697 83
all 4698
imp 4699 83
imp 4700 83
all 4701
imp 4702 83
= 4685 4696
imp 4704 83
all 4705
imp 4706 83
imp 4707 83
all 4708
imp 4709 83
imp 4703 4710
imp 4694 4711
all 4712
all 4713
spec 663 126 1775
spec 4714 5 4715
spec 4683 111 4716
spec 4665 1 4717
imp 4076 3327
= 4104 433
imp 4720 83
all 4721
imp 4722 83
imp 4723 83
imp 4103 4724
imp 4725 83
imp 4082 4726
imp 4727 83
imp 4719 4728
imp 4729 83
+ 17 2818
= 4731 4649
imp 4732 83
all 4733
imp 4734 83
imp 4735 83
all 4736
imp 4737 83
imp 4730 4738
spec 3828 126 3829
spec 4739 5 4740
mp 714 4741 1775
mp 4648 4718 4742
+ 433 2818
= 4744 4607
imp 4745 83
all 4746
imp 4747 83
imp 4748 83
all 4749
imp 4750 83
imp 4751 4663
imp 3067 4752
+ 930 4173
= 4754 4666
imp 4755 83
all 4756
imp 4757 83
imp 4758 83
all 4759
imp 4760 83
= 4754 4619
imp 4762 83
all 4763
imp 4764 83
imp 4765 83
all 4766
imp 4767 83
imp 4626 4768
imp 4761 4769
all 4770
spec 4714 111 4715
spec 4771 17 4772
spec 4753 1 4773
mp 739 4774 1775
+ 17 729
= 4776 732
imp 4777 83
all 4778
imp 4779 83
imp 4780 83
all 4781
imp 4782 83
+ 111 2818
= 4784 4607
imp 4785 83
all 4786
imp 4787 83
imp 4788 83
all 4789
imp 4790 83
+ 111 2820
= 4731 4792
imp 4793 83
all 4794
imp 4795 83
imp 4796 83
all 4797
imp 4798 83
imp 4791 4799
+ 17 4173
= 4801 4666
imp 4802 83
all 4803
imp 4804 83
imp 4805 83
all 4806
imp 4807 83
imp 4626 4808
all 4809
spec 336 126 1775
spec 4810 1 4811
spec 4800 17 4812
imp 4076 487
= 4104 126
imp 4815 83
all 4816
imp 4817 83
imp 4818 83
imp 4103 4819
imp 4820 83
imp 4082 4821
imp 4822 83
imp 4814 4823
imp 4824 83
= 4731 3060
imp 4826 83
all 4827
imp 4828 83
imp 4829 83
all 4830
imp 4831 83
imp 4825 4832
spec 3349 126 3350
spec 4833 1 4834
mp 727 4835 1775
mp 4783 4813 4836
mp 3777 4775 4837
mp 4640 4743 4838
mp 3770 4633 4839
mp 711 1775 1775
intro 4841
intro 4842
mp 713 1775 4843
intro 4844
dne 4845
= 0 126
imp 4847 83
= 2 433
imp 4849 83
all 4850
imp 4851 83
spec 4519 126 4520
spec 96 126 1775
mp 4852 4853 4854
subst 190 0 126 1775 4294
mp 692 1775 4856
intro 4857
mp 4848 4855 4858
mp 698 4846 4859
mp 702 1775 1775
intro 4861
intro 4862
mp 709 4860 4863
intro 4864
dne 4865
mp 702 4840 4866
mp 724 1775 1775
intro 4868
intro 4869
mp 726 1775 4870
intro 4871
dne 4872
mp 698 4873 4859
mp 468 1775 1775
intro 4875
intro 4876
mp 722 4874 4877
intro 4878
dne 4879
mp 468 4867 4880
mp 103 1775 4881
intro 4882
mp 715 1775 1775
intro 4884
intro 4885
mp 726 1775 4886
intro 4887
dne 4888
mp 692 4889 1775
subst 226 1 17 4890 2378
+ 433 675
+ 126 48
= 4892 4893
imp 4894 83
all 4895
imp 4896 83
imp 4897 83
all 4898
imp 4899 83
imp 4900 4335
imp 4335 4900
imp 4902 83
imp 4901 4903
+ 728 675
= 4905 677
imp 4906 83
all 4907
imp 4908 83
imp 4909 83
all 4910
imp 4911 83
imp 4912 4365
imp 4365 4912
imp 4914 83
imp 4913 4915
imp 4916 83
spec 690 111 1775
spec 4917 17 4918
mp 4901 1775 1775
intro 4920
intro 4921
mp 4904 4919 4922
intro 4923
dne 4924
+ 728 69
+ 433 70
= 4926 4927
imp 4928 83
all 4929
imp 4930 83
imp 4931 83
all 4932
imp 4933 83
subst 4934 126 0 1775 1775
mp 4900 4925 4935
subst 4365 17 1 4891 4936
mp 694 1775 1775
intro 4938
intro 4939
mp 713 1775 4940
intro 4941
dne 4942
mp 692 4943 1775
subst 475 111 1 4937 4944
mp 103 1775 4945
intro 4946
mp 4605 4883 4947
intro 4948
dne 4949
intro 4950
mp 740 1775 4951
= 3762 732
imp 4953 83
all 4954
imp 4955 83
imp 4956 83
all 4957
imp 4958 83
= 730 3754
imp 4960 83
all 4961
imp 4962 83
imp 4963 83
all 4964
imp 4965 83
= 3059 4117
imp 4967 83
all 4968
imp 4969 83
imp 4970 83
all 4971
imp 4972 83
imp 4614 4663
imp 4973 4974
spec 4771 5 4772
spec 4975 17 4976
= 4731 4117
imp 4978 83
all 4979
imp 4980 83
imp 4981 83
all 4982
imp 4983 83
imp 4614 4984
spec 4810 5 4811
spec 4985 111 4986
mp 4648 4987 4742
mp 4966 4977 4988
subst 514 5 1 1775 1944
subst 4832 1 5 4990 4836
mp 4959 4989 4991
intro 4992
mp 741 4952 4993
intro 4994
intro 4995
intro 4996
gen 4997
gen 4998
gen 4999
gen 5000
gen 5001
mp 751 4604 5002
intro 5003
* 0 17
+ 126 5005
= 5006 1
= 676 1
+ 17 0
add0 17
law 5010
= 676 112
spec 49 1 1775
refl 677
law 5014
subst 5012 48 0 5013 5015
subst 5008 5009 17 5011 5016
subst 5007 677 17 5017 1775
= 1 5006
+ 111 0
add0 111
law 5021
= 5006 127
spec 49 5 1775
refl 676
law 5025
subst 5023 675 0 5024 5026
subst 5007 5020 111 5022 5027
subst 5019 676 111 5028 5026
subst 4365 676 17 5018 5029
mp 4335 1775 5030
intro 5031
gen 5032
mp 680 1775 5033
intro 5034
dne 5035
mp 37 1775 5036
intro 5037
gen 5038
mp 683 1775 5039
intro 5040
dne 5041
intro 5042
mp 685 1775 5043
+ 126 675
= 5045 677
imp 5046 83
all 5047
imp 5048 83
imp 5049 83
all 5050
imp 5051 83
+ 17 675
= 5053 677
imp 5054 83
all 5055
imp 5056 83
imp 5057 83
all 5058
imp 5059 83
spec 673 0 1775
spec 5060 5 5061
subst 5052 5 1 1775 5062
intro 5063
mp 686 5044 5064
intro 5065
gen 5066
gen 5067
mp 691 5004 5068
intro 5069
+ 5 4302
+ 5 70
= 5071 5072
imp 5073 83
all 5074
imp 5075 83
spec 670 0 1775
+ 1 4298
= 5078 5078
spec 5074 0 1775
refl 5078
law 5081
mp 5079 5080 5082
intro 5083
mp 5076 5077 5084
intro 5085
gen 5086
gen 5087
mp 674 5070 5088
intro 5089
= 4744 4117
imp 5091 83
all 5092
imp 5093 83
imp 5094 83
all 5095
+ 433 4175
= 4754 5097
imp 5098 83
all 5099
imp 5100 83
imp 5101 83
all 5102
imp 5103 83
+ 919 4684
+ 728 4686
= 5105 5106
imp 5107 83
all 5108
imp 5109 83
imp 5110 83
all 5111
imp 5112 83
* 919 132
+ 930 5114
= 5115 5097
imp 5116 83
all 5117
imp 5118 83
spec 5111 134 1775
* 930 134
+ 728 5121
* 930 25
+ 126 5123
= 5122 5124
spec 5117 25 1775
= 5115 1
+ 3083 2818
* 919 126
+ 930 5129
* 919 17
+ 5130 5131
= 5132 1
* 930 17
+ 433 5134
+ 5135 2818
+ 728 4425
+ 5137 5131
= 5138 1
+ 4744 5134
+ 728 5131
+ 5141 4425
= 5142 1
+ 4117 5134
+ 4174 4425
= 5145 1
* 1 930
+ 2924 126
+ 5147 5148
* 919 134
+ 433 5150
= 1 5151
= 5151 1
+ 5147 2924
+ 126 5154
* 5 919
* 111 919
+ 5156 5157
+ 433 5158
= 5159 1
+ 126 2924
+ 5147 5161
+ 433 5157
+ 5156 5163
+ 5156 1
= 5164 5165
spec 2967 2924 2968
refl 5162
law 5168
subst 5166 5161 5148 5167 5169
+ 433 5165
+ 5156 2965
= 5171 5172
+ 728 8
+ 728 1
+ 5 5175
= 5174 5176
all 5177
spec 34 126 1775
spec 5178 5147 5179
spec 5173 2924 5180
subst 5160 5162 5149 5170 5181
= 5151 2965
= 5150 1
* 930 42
* 919 623
= 5186 1
+ 2820 5134
+ 4173 4425
= 5189 1
+ 5147 5134
+ 5156 4425
= 5192 5165
* 1 919
= 4175 5194
spec 66 930 1775
spec 5195 17 5196
refl 5191
law 5198
subst 5193 5134 2924 5197 5199
+ 1 4425
= 5189 5201
spec 5195 1 5196
refl 5188
law 5204
subst 5202 2820 5147 5203 5205
subst 5190 5191 5154 5200 5206
* 919 8
+ 4173 4175
= 5208 5209
* 1053 8
+ 4684 4686
= 5211 5212
all 5213
spec 74 930 1775
spec 5214 1 5215
spec 5210 17 5216
subst 5187 5188 5154 5207 5217
= 5150 4175
= 112 2934
spec 15 17 1775
spec 5220 1 5221
refl 5123
law 5223
subst 5219 25 42 5222 5224
subst 5184 5185 5154 5218 5225
refl 5124
law 5227
subst 5183 5123 5154 5226 5228
subst 5153 5155 5149 5182 5229
subst 5152 5124 5149 5230 5228
+ 5147 126
+ 5232 2924
+ 5156 433
+ 5234 5157
= 5235 1
+ 5234 1
= 5237 5172
* 17 1053
+ 5239 5
+ 5240 1
+ 5239 8
= 5241 5242
all 5243
spec 23 5147 1775
spec 5244 126 5245
spec 5238 2924 5246
subst 5236 5162 5149 5170 5247
+ 5232 5134
+ 5234 4425
= 5250 5237
refl 5249
law 5252
subst 5251 5134 2924 5197 5253
= 5145 5201
= 4174 1
+ 126 5147
spec 2967 5147 2968
= 4174 2965
refl 4117
law 5260
subst 5259 2820 5147 5203 5261
subst 5256 5257 5232 5258 5262
refl 5144
law 5264
subst 5255 4117 5232 5263 5265
subst 5146 5249 5233 5254 5266
subst 5146 5233 5149 5248 5267
subst 5146 5149 5124 5231 5268
= 5142 5201
refl 5140
law 5271
subst 5270 4744 4117 1775 5272
subst 5143 5144 5124 5269 5273
* 5 930
+ 2924 433
+ 5275 5276
= 1 5142
+ 5275 433
+ 5279 2924
* 17 919
+ 5281 728
+ 5282 5157
= 5283 1
+ 433 2924
+ 5275 5285
+ 728 5157
+ 5281 5287
+ 5281 1
= 5288 5289
+ 1 728
= 5175 5291
spec 15 433 1775
spec 5292 2924 5293
refl 5286
law 5295
subst 5290 5285 5276 5294 5296
+ 5282 1
+ 5281 5175
= 5298 5299
* 111 1053
+ 5301 5
+ 5302 1
+ 5301 8
= 5303 5304
all 5305
spec 23 5275 1775
spec 5306 433 5307
spec 5300 2924 5308
subst 5284 5286 5277 5297 5309
+ 5279 5134
+ 5282 4425
= 5312 5298
refl 5311
law 5314
subst 5313 5134 2924 5197 5315
= 5141 1
+ 433 5275
spec 5292 5275 5293
= 5141 5175
spec 5195 5 5196
refl 4744
law 5322
subst 5320 2818 5275 5321 5323
subst 5317 5318 5279 5319 5324
subst 5270 4744 5279 5325 5272
subst 5143 5311 5280 5316 5326
subst 5143 5280 5277 5310 5327
subst 5278 5140 5277 5328 5272
+ 5276 5275
+ 5157 728
+ 5331 5281
= 5332 1
+ 2924 5279
+ 5157 5289
+ 5157 1
+ 5281 5336
= 5335 5337
* 126 1053
+ 5339 8
+ 5339 1
+ 5 5341
= 5340 5342
all 5343
spec 34 2924 1775
spec 5344 5275 5345
spec 5338 433 5346
+ 2924 5318
+ 728 5281
+ 5157 5349
= 5350 5336
refl 5348
law 5352
subst 5351 5318 5279 5319 5353
+ 5331 1
+ 5157 5175
= 5355 5356
+ 5339 5
+ 5358 1
= 5359 5340
all 5360
spec 23 2924 1775
spec 5361 433 5362
spec 5357 5275 5363
subst 5333 5348 5334 5354 5364
subst 5333 5334 5277 5347 5365
+ 5276 2818
+ 5331 5131
= 5368 5355
refl 5367
law 5370
subst 5369 2818 5275 5321 5371
+ 1 5131
= 5138 5373
= 5137 1
= 5137 5175
refl 5135
law 5377
subst 5376 5134 2924 5197 5378
subst 5375 5285 5276 5294 5379
refl 5136
law 5381
subst 5374 5135 5276 5380 5382
subst 5139 5367 5330 5372 5383
subst 5139 5330 5277 5366 5384
subst 5139 5277 5140 5329 5385
subst 5139 5140 5124 5274 5386
= 5132 5373
refl 5128
law 5389
subst 5388 3083 5135 1775 5390
subst 5133 5136 5124 5387 5391
+ 2976 728
+ 5275 5393
= 1 5132
+ 5393 5275
* 126 919
+ 5397 930
+ 5398 5281
= 5399 1
+ 5275 728
+ 2976 5401
+ 5397 5289
+ 5397 1
+ 5281 5404
= 5403 5405
* 433 1053
+ 5407 8
+ 5407 1
+ 5 5409
= 5408 5410
all 5411
spec 34 2976 1775
spec 5412 5275 5413
spec 5406 728 5414
+ 728 5275
+ 2976 5416
+ 930 5281
+ 5397 5418
= 5419 5404
+ 930 1
+ 1 930
= 5421 5422
spec 15 728 1775
spec 5423 5275 5424
refl 5417
law 5426
subst 5420 5416 5401 5425 5427
+ 5398 1
+ 5397 5421
= 5429 5430
+ 5407 5
+ 5432 1
= 5433 5408
all 5434
spec 23 2976 1775
spec 5435 728 5436
spec 5431 5275 5437
subst 5400 5417 5402 5428 5438
subst 5400 5402 5394 5415 5439
+ 5393 2818
+ 5398 5131
= 5442 5429
refl 5441
law 5444
subst 5443 2818 5275 5321 5445
= 5130 1
+ 728 2976
spec 5423 2976 5424
= 5130 5421
spec 5195 111 5196
refl 3083
law 5452
subst 5450 3082 2976 5451 5453
subst 5447 5448 5393 5449 5454
subst 5388 3083 5393 5455 5390
subst 5133 5441 5396 5446 5456
subst 5133 5396 5394 5440 5457
subst 5395 5128 5394 5458 5390
+ 5275 2976
+ 728 5460
+ 5281 5397
+ 930 5462
= 5463 1
+ 5275 5448
+ 930 5397
+ 5281 5466
= 5467 5289
refl 5465
law 5469
subst 5468 5448 5393 5449 5470
+ 930 5289
+ 5281 5421
= 5472 5473
+ 919 8
+ 919 1
+ 5 5476
= 5475 5477
all 5478
spec 34 728 1775
spec 5479 5275 5480
spec 5474 2976 5481
subst 5464 5465 5394 5471 5482
= 5115 5421
= 5114 1
* 930 623
* 919 561
= 5487 1
+ 2818 3082
+ 5131 5129
= 5490 1
+ 5275 3082
+ 5281 5129
= 5493 5289
refl 5492
law 5495
subst 5494 3082 2976 5451 5496
+ 1 5129
= 5490 5498
refl 5489
law 5500
subst 5499 2818 5275 5321 5501
subst 5491 5492 5460 5497 5502
* 919 25
+ 5131 4175
= 5504 5505
spec 5214 5 5215
spec 5506 111 5507
subst 5488 5489 5460 5503 5508
= 5114 4175
spec 2875 5 2876
refl 5121
law 5512
subst 5510 134 623 5511 5513
subst 5485 5486 5460 5509 5514
refl 5122
law 5516
subst 5484 5121 5460 5515 5517
subst 5127 5461 5394 5483 5518
subst 5127 5394 5128 5459 5519
subst 5127 5128 5124 5392 5520
mp 5125 5126 5521
intro 5522
mp 5119 5120 5523
intro 5524
mp 5113 1775 5525
intro 5526
gen 5527
mp 5093 1775 5528
intro 5529
dne 5530
mp 5104 1775 5531
intro 5532
gen 5533
mp 5096 1775 5534
intro 5535
dne 5536
mp 4973 1775 5537
intro 5538
gen 5539
mp 578 1775 5540
intro 5541
dne 5542
mp 4966 1775 5543
intro 5544
gen 5545
mp 581 1775 5546
intro 5547
dne 5548
intro 5549
intro 5550
gen 5551
gen 5552
gen 5553
gen 5554
mp 664 5090 5555
intro 5556
= 8 111
imp 5558 83
all 5559
imp 5560 83
imp 5561 475
imp 120 5562
spec 213 5 1775
spec 5563 1 5564
+ 5 126
= 454 5566
imp 5567 83
all 5568
imp 5569 83
imp 5570 120
imp 658 5571
+ 5 433
= 168 5573
imp 5574 83
all 5575
imp 5576 83
imp 5577 107
imp 3770 5578
all 5579
spec 631 17 1775
spec 5580 5 5581
spec 5572 1 5582
mp 324 5583 1775
= 112 623
imp 5585 83
all 5586
imp 5587 83
= 127 5
imp 5589 83
all 5590
imp 5591 83
= 454 5
imp 5593 83
all 5594
imp 5595 83
imp 5592 5596
imp 4005 5597
= 432 17
imp 5599 83
all 5600
imp 5601 83
imp 107 3853
imp 5602 5603
all 5604
spec 124 6 1775
spec 5605 17 5606
spec 5598 42 5607
mp 636 5608 1775
= 25 42
spec 5586 1 1775
mp 5610 5611 5222
intro 5612
mp 5588 5609 5613
mp 627 5584 5614
mp 107 5565 5615
= 7 564
imp 5617 83
all 5618
imp 5619 83
= 168 5566
imp 5621 83
all 5622
imp 5623 83
imp 5624 107
imp 651 5625
spec 5580 1 5581
spec 5626 5 5627
+ 126 565
= 3918 5629
imp 5630 83
all 5631
imp 5632 83
imp 5633 83
all 5634
imp 5635 83
imp 658 5636
= 4776 3754
imp 5638 83
all 5639
imp 5640 83
imp 5641 83
all 5642
imp 5643 83
imp 3770 5644
all 5645
spec 336 17 1775
spec 5646 5 5647
spec 5637 1 5648
mp 324 5649 1775
mp 333 5628 5650
= 112 564
imp 5652 83
all 5653
imp 5654 83
imp 5592 185
imp 3720 5656
+ 5 17
imp 107 5596
imp 3716 5659
all 5660
spec 124 192 1775
spec 5661 17 5662
spec 5657 5658 5663
mp 366 5664 1775
= 18 5658
spec 5653 5 1775
spec 5220 5 5221
mp 5666 5667 5668
intro 5669
mp 5655 5665 5670
mp 5620 5651 5671
mp 203 5616 5672
intro 5673
intro 5674
intro 5675
gen 5676
gen 5677
gen 5678
mp 642 5557 5679
intro 5680
= 168 17
imp 5682 83
all 5683
imp 5684 83
spec 180 5 1775
+ 623 1
= 5687 17
imp 5688 83
all 5689
imp 5690 83
= 454 561
imp 5692 83
all 5693
imp 5694 83
+ 561 1
= 5696 5
imp 5697 83
all 5698
imp 5699 83
imp 5700 5596
imp 5695 5701
spec 5605 42 5606
spec 5702 5 5703
mp 627 5704 1775
imp 185 5700
imp 651 5706
+ 17 433
+ 5708 1
= 5709 5
imp 5710 83
all 5711
imp 5712 83
imp 185 5713
imp 3770 5714
all 5715
spec 621 17 1775
spec 5716 1 5717
spec 5707 5 5718
mp 333 5719 5650
imp 120 83
imp 5721 366
spec 429 5 1775
spec 5722 1 5723
mp 199 5724 1775
mp 427 5720 5725
mp 5691 5705 5726
mp 5685 5686 5727
intro 5728
dne 5729
intro 5730
intro 5731
gen 5732
gen 5733
gen 5734
mp 632 5681 5735
intro 5736
= 25 167
imp 5738 83
all 5739
imp 5740 83
= 112 344
imp 5742 83
all 5743
imp 5744 83
imp 5596 120
imp 5745 5746
= 127 17
imp 5748 83
all 5749
imp 5750 83
imp 107 5592
imp 5751 5752
all 5753
spec 124 5 1775
spec 5754 6 5755
spec 5747 1 5756
spec 101 5 1775
mp 5741 5757 5758
mp 185 5759 1775
= 2881 17
imp 5761 83
all 5762
imp 5763 83
= 158 17
imp 5765 83
all 5766
imp 5767 83
= 2881 134
imp 5769 83
all 5770
imp 5771 83
+ 126 433
+ 5773 1
= 5774 132
imp 5775 83
all 5776
imp 5777 83
= 133 5
imp 5779 83
all 5780
imp 5781 83
= 5774 5
imp 5783 83
all 5784
imp 5785 83
imp 5782 5786
imp 5778 5787
+ 433 728
+ 5789 1
= 5790 17
imp 5791 83
all 5792
imp 5793 83
= 5790 5
imp 5795 83
all 5796
imp 5797 83
imp 107 5798
imp 5794 5799
all 5800
spec 124 564 1775
spec 5801 25 5802
spec 5788 5 5803
= 112 111
imp 5805 83
all 5806
imp 5807 83
= 127 126
imp 5809 83
all 5810
imp 5811 83
= 2965 5
imp 5813 83
all 5814
imp 5815 83
= 5774 2884
imp 5817 83
all 5818
imp 5819 83
imp 5816 5820
imp 5812 5821
= 2965 433
imp 5823 83
all 5824
imp 5825 83
+ 2564 1
+ 433 5
= 5827 5828
imp 5829 83
all 5830
imp 5831 83
imp 107 5832
imp 5826 5833
all 5834
= 5175 111
imp 5836 83
all 5837
imp 5838 83
+ 728 17
+ 5840 1
= 5841 134
imp 5842 83
all 5843
imp 5844 83
imp 107 5845
imp 5839 5846
all 5847
all 5848
spec 143 17 1775
spec 5849 17 5850
spec 5835 111 5851
spec 5822 1 5852
spec 91 17 1775
mp 5808 5853 5854
= 565 5
imp 5856 83
all 5857
imp 5858 83
imp 191 5816
imp 5859 5860
spec 559 111 1775
spec 5861 1 5862
+ 132 565
= 574 5864
imp 5865 83
all 5866
imp 5867 83
imp 5868 83
all 5869
imp 5870 83
imp 5871 4214
imp 4214 5871
imp 5873 83
imp 5872 5874
+ 2564 731
= 730 5876
imp 5877 83
all 5878
imp 5879 83
imp 5880 83
all 5881
imp 5882 83
imp 5883 5859
imp 5859 5883
imp 5885 83
imp 5884 5886
imp 5887 83
+ 596 2820
= 4784 5889
imp 5890 83
all 5891
imp 5892 83
imp 5893 83
all 5894
imp 5895 83
= 731 5
imp 5897 83
all 5898
imp 5899 83
imp 5896 5900
imp 5900 5896
imp 5902 83
imp 5901 5903
imp 5904 83
all 5905
spec 611 111 1775
spec 5906 17 5907
spec 5888 1 5908
mp 5872 1775 1775
intro 5910
intro 5911
mp 5875 5909 5912
intro 5913
dne 5914
= 1 134
refl 25
law 5917
subst 5916 25 5 1775 5918
subst 4640 5 25 5919 1775
mp 5871 5915 5920
mp 4214 5863 5921
mp 191 5922 1775
mp 5592 5855 5923
mp 5772 5804 5924
= 134 1
imp 5926 5782
spec 109 25 1775
spec 5927 5 5928
mp 104 5929 1775
mp 5768 5925 5930
intro 5931
= 111 1
imp 5933 83
imp 3853 5934
spec 188 17 1775
spec 5935 5 5936
mp 3716 5937 1775
= 5020 1
= 5020 112
subst 226 1 0 1775 2378
refl 5009
law 5942
subst 5940 0 1 5941 5943
subst 5939 25 5 1775 5944
= 1 5020
subst 5946 5009 17 5011 5943
subst 5933 5009 5 5945 5947
mp 37 5938 5948
intro 5949
mp 191 5932 5950
mp 5764 1775 5951
intro 5952
gen 5953
mp 106 5760 5954
intro 5955
dne 5956
intro 5957
intro 5958
gen 5959
gen 5960
gen 5961
mp 622 5737 5962
intro 5963
imp 4221 4214
spec 312 17 1775
spec 5965 1 5966
+ 596 314
+ 5020 316
= 5968 5969
imp 5970 83
all 5971
imp 5972 83
imp 5973 83
all 5974
imp 5975 83
+ 564 562
+ 5009 565
= 5977 5978
imp 5979 83
all 5980
imp 5981 83
imp 5982 83
all 5983
imp 5984 83
= 643 4019
imp 5986 83
all 5987
imp 5988 83
imp 5989 83
all 5990
imp 5991 83
imp 5985 5992
+ 561 729
+ 564 731
= 5994 5995
imp 5996 83
all 5997
imp 5998 83
imp 5999 83
all 6000
imp 6001 83
imp 6002 3761
all 6003
+ 561 2818
+ 564 2820
= 6005 6006
imp 6007 83
all 6008
imp 6009 83
imp 6010 83
all 6011
imp 6012 83
= 4606 4792
imp 6014 83
all 6015
imp 6016 83
imp 6017 83
all 6018
imp 6019 83
imp 6013 6020
all 6021
all 6022
spec 586 17 1775
spec 6023 1 6024
spec 6004 0 6025
spec 5993 5 6026
+ 2605 562
= 6028 644
imp 6029 83
all 6030
imp 6031 83
imp 6032 83
all 6033
imp 6034 83
+ 5 0
= 1 5009
add0 5
law 6038
refl 6036
law 6040
subst 6037 6036 5 6039 6041
refl 8
law 6043
spec 5637 8 5648
mp 604 6045 1775
subst 5636 8 8 6044 6046
subst 6035 5 6036 6042 6047
mp 5976 6027 6048
mp 3906 5967 6049
intro 6050
mp 605 1775 6051
= 5968 326
imp 6053 83
all 6054
imp 6055 83
imp 6056 83
all 6057
imp 6058 83
+ 2605 565
= 3918 6060
imp 6061 83
all 6062
imp 6063 83
imp 6064 83
all 6065
imp 6066 83
imp 6035 6067
spec 5646 8 5647
spec 6068 5 6069
+ 126 0
+ 6071 565
= 3918 6072
imp 6073 83
all 6074
imp 6075 83
imp 6076 83
all 6077
imp 6078 83
imp 5992 5985
imp 3761 6002
all 6081
imp 6020 6013
all 6083
all 6084
spec 591 17 1775
spec 6085 1 6086
spec 6082 0 6087
spec 6080 5 6088
spec 4222 1 4223
mp 287 6090 1775
mp 3906 6089 6091
subst 6079 8 8 6044 6092
subst 6035 6036 5 6039 6093
mp 6059 6070 6094
intro 6095
mp 606 6052 6096
intro 6097
gen 6098
gen 6099
gen 6100
mp 612 5964 6101
intro 6102
= 315 3899
imp 6104 83
all 6105
imp 6106 83
imp 6107 83
all 6108
imp 6109 83
* 111 0
+ 17 6111
= 6112 299
imp 6113 83
all 6114
imp 6115 83
spec 6108 0 1775
= 5071 3673
spec 6114 1 1775
= 6112 1
= 147 1
* 1 17
+ 0 147
= 1 6123
= 6123 1
+ 0 6122
spec 3 6122 1775
= 6123 2
* 1 111
= 275 6129
spec 66 17 1775
spec 6130 1 6131
refl 3673
law 6133
subst 6128 70 6122 6132 6134
subst 6125 6126 6122 6127 6135
subst 6124 3673 6122 6136 6134
subst 6121 6122 3673 6137 6132
= 1 147
refl 70
law 6140
subst 6139 70 5 1775 6141
subst 475 70 3673 6138 6142
= 6112 25
mul0 17
law 6145
refl 5071
law 6147
subst 6144 4302 0 6146 6148
subst 6120 6036 5 6039 6149
subst 6120 5 3673 6143 6150
mp 6118 6119 6151
intro 6152
mp 6116 6117 6153
intro 6154
mp 6110 1775 6155
intro 6156
gen 6157
mp 309 1775 6158
intro 6159
dne 6160
intro 6161
gen 6162
gen 6163
mp 595 6103 6164
intro 6165
+ 2999 729
+ 2852 731
= 6167 6168
imp 6169 83
all 6170
imp 6171 83
imp 6172 83
all 6173
imp 6174 83
+ 126 728
+ 6176 2818
+ 5773 2820
= 6177 6178
imp 6179 83
all 6180
imp 6181 83
imp 6182 83
all 6183
imp 6184 83
= 3022 6168
imp 6186 83
all 6187
imp 6188 83
spec 6183 5 1775
spec 6187 1 1775
= 3022 1
= 1 2893
= 2893 1
subst 6194 2851 2847 2892 2901
subst 6193 566 2847 6195 2900
subst 3096 2847 566 6196 3101
subst 3107 574 575 1775 3109
subst 3093 3075 566 6197 6198
= 1 3092
subst 6200 3074 2953 3111 3109
subst 6192 2998 2953 3021 3026
subst 6192 2953 3074 6201 6202
subst 6192 3074 566 6199 6203
mp 567 6191 6204
intro 6205
mp 6189 6190 6206
intro 6207
mp 6185 1775 6208
intro 6209
gen 6210
mp 578 1775 6211
intro 6212
dne 6213
mp 6175 1775 6214
intro 6215
gen 6216
mp 581 1775 6217
intro 6218
dne 6219
intro 6220
gen 6221
gen 6222
gen 6223
gen 6224
mp 592 6166 6225
intro 6226
subst 6194 2847 3075 3102 6195
subst 6192 566 3075 6228 1775
= 1 3022
subst 6230 563 2953 6202 3025
subst 3093 2953 563 6231 3111
subst 3093 563 3075 6229 6232
mp 3076 3091 6233
mp 576 3073 6234
intro 6235
mp 3071 3072 6236
intro 6237
mp 3067 1775 6238
intro 6239
gen 6240
mp 569 1775 6241
intro 6242
dne 6243
mp 739 1775 6244
intro 6245
gen 6246
mp 572 1775 6247
intro 6248
dne 6249
intro 6250
gen 6251
gen 6252
gen 6253
gen 6254
mp 587 6227 6255
intro 6256
+ 147 1
= 6258 17
imp 6259 83
all 6260
imp 6261 83
= 112 147
imp 6263 83
all 6264
imp 6265 83
= 127 145
imp 6267 83
all 6268
imp 6269 83
= 146 5
imp 6271 83
all 6272
imp 6273 83
imp 6274 5592
imp 6270 6275
= 2965 17
imp 6277 83
all 6278
imp 6279 83
imp 107 5816
imp 6280 6281
all 6282
spec 124 17 1775
spec 6283 70 6284
spec 6276 5 6285
= 127 314
imp 6287 83
all 6288
imp 6289 83
imp 341 6290
spec 555 17 1775
spec 6291 1 6292
spec 4519 1 4520
spec 96 1 1775
mp 96 6294 6295
subst 190 0 1 1775 4294
mp 190 1775 6297
intro 6298
mp 3632 6296 6299
mp 341 6293 6300
mp 6266 6286 6301
imp 6121 6274
spec 109 70 1775
spec 6303 5 6304
mp 307 6305 1775
mp 6262 6302 6306
intro 6307
= 147 275
subst 6309 1 0 1775 6141
subst 6121 4302 0 6146 6310
subst 475 70 0 6311 6142
mp 382 1775 6312
intro 6313
mp 191 6308 6314
mp 116 1775 6315
intro 6316
gen 6317
mp 309 1775 6318
intro 6319
dne 6320
intro 6321
intro 6322
gen 6323
gen 6324
mp 560 6257 6325
intro 6326
* 17 51
+ 6328 1
= 6329 69
imp 6330 83
all 6331
imp 6332 83
= 25 6328
imp 6334 83
all 6335
imp 6336 83
* 111 51
= 112 6338
imp 6339 83
all 6340
imp 6341 83
+ 6338 1
= 6343 5
imp 6344 83
all 6345
imp 6346 83
imp 6347 120
imp 6342 6348
* 5 51
spec 5754 6350 5755
spec 6349 59 6351
= 5 6350
imp 475 120
spec 109 5 1775
spec 6354 6350 6355
= 1 6328
spec 53 5 1775
refl 6350
law 6359
subst 6357 6350 5 6358 6360
mp 6353 6356 6361
mp 6337 6352 6362
= 25 17
imp 6364 83
all 6365
imp 6366 83
= 6343 147
imp 6368 83
all 6369
imp 6370 83
imp 341 6371
imp 5808 6372
= 146 314
imp 6374 83
all 6375
imp 6376 83
imp 107 6377
imp 5812 6378
all 6379
= 2965 111
imp 6381 83
all 6382
imp 6383 83
+ 4354 1
= 6385 147
imp 6386 83
all 6387
imp 6388 83
imp 107 6389
imp 6384 6390
all 6391
all 6392
spec 156 5 1775
spec 6393 5 6394
spec 6380 51 6395
spec 6373 1 6396
spec 91 5 1775
mp 6367 6397 6398
mp 341 6399 1775
mp 6333 6363 6400
intro 6401
gen 6402
gen 6403
mp 556 6327 6404
intro 6405
= 367 126
imp 6407 83
imp 366 6408
imp 6409 83
imp 6410 83
all 6411
imp 6412 83
imp 6413 83
all 6414
imp 6415 83
imp 341 6416
spec 379 5 1775
spec 6417 1 6418
mp 341 6419 6300
imp 500 83
all 6421
imp 6422 83
imp 3967 3327
= 3973 433
imp 6425 83
all 6426
imp 6427 83
imp 6428 83
imp 391 6429
imp 6430 83
imp 3972 6431
imp 6432 83
imp 6424 6433
imp 6434 83
imp 6435 83
all 6436
imp 6437 83
spec 6436 1 1775
imp 397 6435
imp 692 3806
= 716 728
imp 6442 83
all 6443
imp 6444 83
imp 6445 83
imp 468 6446
imp 6447 83
imp 698 6448
imp 6449 83
imp 6441 6450
imp 6451 83
imp 473 6452
all 6453
= 367 728
imp 6455 83
imp 366 6456
imp 6457 83
= 1 728
imp 381 6459
= 489 930
imp 6461 83
all 6462
imp 6463 83
imp 6464 83
imp 366 6465
imp 6466 83
imp 387 6467
imp 6468 83
imp 6460 6469
imp 6470 83
imp 6458 6471
all 6472
all 6473
spec 543 111 1775
spec 6474 17 6475
spec 6454 5 6476
spec 6440 1 6477
mp 371 6478 1775
mp 500 6439 6479
intro 6480
mp 6438 1775 6481
intro 6482
gen 6483
mp 373 1775 6484
intro 6485
dne 6486
mp 6423 1775 6487
intro 6488
gen 6489
mp 376 6420 6490
intro 6491
dne 6492
mp 547 1775 6493
intro 6494
= 5 5
imp 190 6496
+ 59 17
= 6498 17
imp 6499 83
all 6500
imp 6501 83
imp 6502 83
imp 185 6503
imp 6504 83
imp 341 6505
imp 6506 83
imp 6497 6507
imp 6508 83
spec 545 5 1775
intro 1944
mp 6497 1775 6511
spec 3633 1 3634
mp 341 6513 1775
mp 3631 6514 5941
intro 6515
dne 6516
intro 6517
mp 6506 6512 6518
intro 6519
mp 6509 6510 6520
intro 6521
mp 547 1775 6522
intro 6523
mp 191 6495 6524
intro 6525
dne 6526
gen 6527
gen 6528
mp 549 6406 6529
intro 6530
spec 3633 17 3634
= 218 167
imp 6533 83
all 6534
imp 6535 83
imp 185 341
imp 6536 6537
spec 3858 192 3859
spec 6538 17 6539
spec 3866 1 3867
mp 96 6541 6295
mp 222 6540 6542
mp 366 1775 1775
intro 6544
intro 6545
mp 370 1775 6546
intro 6547
dne 6548
mp 366 6543 6549
mp 387 6532 6550
refl 17
law 6552
subst 487 17 0 1775 6553
mp 4564 6551 6554
intro 6555
dne 6556
intro 6557
mp 488 1775 6558
mp 366 1775 6549
spec 491 5 1775
mp 368 1775 1775
intro 6562
intro 6563
mp 370 1775 6564
intro 6565
dne 6566
mp 368 6561 6567
intro 6568
mp 493 6560 6569
intro 6570
intro 6571
mp 497 6559 6572
intro 6573
intro 6574
gen 6575
gen 6576
gen 6577
gen 6578
mp 544 6531 6579
intro 6580
= 6258 126
imp 6582 83
imp 391 6583
imp 6584 83
imp 6585 83
all 6586
imp 6587 83
imp 387 6588
imp 6589 83
imp 3948 6590
imp 6591 83
imp 6592 83
all 6593
= 367 433
imp 6595 83
imp 366 6596
imp 6597 83
imp 6598 83
all 6599
imp 6600 83
imp 414 6601
imp 6602 83
imp 410 6603
imp 6604 83
imp 6605 83
all 6606
imp 6607 83
spec 422 17 1775
spec 6608 5 6609
= 315 3931
imp 6611 83
all 6612
imp 6613 83
imp 6614 83
all 6615
imp 6616 83
spec 6615 1 1775
+ 111 4302
= 5072 6619
spec 530 0 1775
= 298 1
+ 147 17
= 6623 1
+ 126 6111
= 1 6625
= 6625 1
= 6625 127
refl 6619
law 6629
subst 6628 4302 0 6146 6630
subst 6627 5020 111 5022 6631
subst 6626 6619 111 6632 6630
= 146 433
imp 6634 83
imp 468 6635
imp 6636 83
imp 6637 83
all 6638
imp 6639 83
imp 3972 6640
imp 6641 83
imp 4270 6642
imp 6643 83
imp 6435 6582
imp 6644 6645
imp 692 382
= 6385 728
imp 6648 83
imp 4103 6649
imp 6650 83
imp 6651 83
all 6652
imp 6653 83
imp 698 6654
imp 6655 83
imp 6647 6656
imp 6657 83
imp 6452 470
imp 6658 6659
all 6660
= 393 930
imp 6662 83
imp 391 6663
imp 6664 83
imp 6665 83
all 6666
imp 6667 83
imp 387 6668
imp 6669 83
imp 383 6670
imp 6671 83
imp 6471 6455
imp 6672 6673
all 6674
all 6675
spec 512 111 1775
spec 6676 17 6677
spec 6661 1 6678
spec 6646 5 6679
mp 6592 6680 1775
mp 764 6681 1775
subst 6624 111 6619 6633 6682
+ 6122 5
= 1 6623
= 6623 42
refl 516
law 6687
subst 6686 70 6122 6132 6688
subst 6685 516 6684 6689 6688
+ 5 6122
spec 15 5 1775
spec 5610 6122 6692
= 298 25
refl 5072
law 6695
subst 6694 70 6122 6132 6696
subst 6622 6691 6684 6693 6697
subst 6622 6684 516 6690 6698
subst 6622 516 6619 6683 6699
mp 6620 6621 6700
intro 6701
mp 532 6618 6702
intro 6703
mp 6617 1775 6704
intro 6705
gen 6706
mp 6594 6610 6707
intro 6708
dne 6709
intro 6710
gen 6711
gen 6712
gen 6713
mp 539 6581 6714
intro 6715
imp 3967 381
+ 459 1
= 6718 433
imp 6719 83
imp 468 6720
imp 6721 83
imp 6722 83
all 6723
imp 6724 83
imp 3972 6725
imp 6726 83
imp 6717 6727
imp 6728 83
imp 6435 397
imp 6729 6730
imp 3972 6731
imp 6452 473
imp 6658 6733
imp 698 6734
all 6735
imp 6471 6458
imp 6672 6737
imp 387 6738
all 6739
all 6740
spec 506 111 1775
spec 6741 17 6742
spec 6736 5 6743
spec 6732 1 6744
mp 387 6745 4571
mp 404 6746 1775
mp 500 6747 1775
mp 370 6748 6564
intro 6749
dne 6750
mp 368 1775 6751
intro 6752
+ 392 5
= 6754 1
spec 3 1 1775
= 6754 13
= 392 1
= 392 6122
refl 69
law 6760
subst 6759 17 0 1775 6761
subst 6758 675 0 5024 6762
refl 367
law 6764
subst 6757 69 0 6763 6765
subst 6755 2 1 6756 6766
subst 6755 1 111 4582 6767
mp 368 1775 6768
intro 6769
mp 4325 6753 6770
intro 6771
dne 6772
intro 6773
intro 6774
gen 6775
gen 6776
gen 6777
gen 6778
mp 513 6716 6779
intro 6780
mp 401 1775 1775
intro 6782
intro 6783
mp 403 1775 6784
intro 6785
dne 6786
mp 387 6787 1775
= 6754 126
imp 6789 83
imp 3720 6790
imp 6791 83
* 433 126
+ 6793 1
= 6794 728
imp 6795 83
imp 4103 6796
imp 6797 83
= 5 17
imp 6799 83
imp 5933 6800
+ 459 5
= 6802 433
imp 6803 83
imp 702 6804
imp 6805 83
+ 6793 17
= 6807 728
imp 6808 83
imp 918 6809
imp 6810 83
imp 4364 4416
imp 6811 6812
= 432 930
imp 6814 83
all 6815
imp 6816 83
* 728 433
+ 6818 111
= 6819 930
imp 6820 83
imp 6817 6821
imp 6822 83
= 433 5
imp 6824 5934
imp 6825 83
imp 4387 6826
imp 6823 6827
all 6828
* 930 728
+ 6830 17
= 6831 919
imp 6832 83
imp 4398 6833
imp 6834 83
= 728 5
imp 6836 476
imp 6837 83
imp 4413 6838
imp 6835 6839
all 6840
all 6841
spec 4444 111 4460
spec 6842 5 6843
spec 6829 1 6844
spec 6813 17 6845
mp 6806 6846 1775
mp 4337 6847 1775
mp 6799 1775 1775
intro 6849
intro 6850
mp 6801 6848 6851
intro 6852
dne 6853
subst 6798 5 17 6854 1775
intro 6855
mp 4337 6856 4476
mp 464 1775 6857
intro 6858
gen 6859
mp 4330 1775 6860
intro 6861
dne 6862
intro 6863
mp 4331 6864 4490
intro 6865
mp 3720 6866 4498
intro 6867
mp 3972 4511 1775
mp 4334 6868 6869
intro 6870
mp 394 1775 1775
intro 6872
intro 6873
mp 396 1775 6874
intro 6875
dne 6876
mp 394 6871 6877
intro 6878
mp 391 1775 1775
intro 6880
intro 6881
mp 396 1775 6882
intro 6883
dne 6884
mp 391 6879 6885
intro 6886
mp 397 6887 1775
mp 6792 1775 6888
intro 6889
gen 6890
mp 399 6788 6891
intro 6892
dne 6893
intro 6894
intro 6895
intro 6896
gen 6897
gen 6898
gen 6899
gen 6900
mp 507 6781 6901
intro 6902
= 433 192
imp 6904 83
all 6905
spec 342 126 1775
spec 3855 126 3860
mp 3845 6908 3870
intro 4474
intro 6910
mp 463 1775 6911
intro 6912
dne 6913
mp 458 6909 6914
mp 698 6907 6915
= 126 17
imp 474 83
imp 6917 6918
imp 6919 83
= 432 6
imp 6921 83
all 6922
imp 6923 83
* 192 126
+ 6925 111
= 6926 728
imp 6927 83
imp 6924 6928
imp 6929 83
* 192 17
+ 6931 5
= 6932 728
imp 6933 83
imp 172 6934
imp 6935 83
= 112 433
imp 6937 83
all 6938
imp 6939 83
= 5175 5
imp 6941 83
all 6942
imp 6943 83
= 8 728
imp 6945 83
all 6946
imp 6947 83
imp 6948 4388
imp 6944 6949
spec 213 126 1775
spec 6950 17 6951
= 454 167
imp 6953 83
all 6954
imp 6955 83
* 6 111
+ 6957 17
= 6958 930
+ 58 126
= 6960 930
= 8 126
imp 6962 83
all 6963
imp 6964 83
imp 6961 6965
imp 6959 6966
imp 6956 6967
= 432 344
imp 6969 83
all 6970
imp 6971 83
* 167 5
+ 6973 111
= 6974 919
* 167 1
+ 6976 433
= 6977 919
imp 6978 203
imp 6975 6979
imp 6972 6980
all 6981
= 4349 431
imp 6983 83
all 6984
imp 6985 83
* 344 5
+ 6987 126
= 6988 1053
+ 349 17
= 6990 1053
imp 6991 203
imp 6989 6992
imp 6986 6993
all 6994
all 6995
= 440 1060
= 443 1060
imp 6998 203
imp 6997 6999
imp 438 7000
all 7001
all 7002
all 7003
= 440 957
= 443 957
imp 7006 203
imp 7005 7007
imp 438 7008
all 7009
all 7010
all 7011
all 7012
spec 452 728 1775
spec 7013 1 7014
spec 7004 5 7015
spec 6996 111 7016
spec 6982 17 7017
spec 6968 126 7018
mp 172 7019 1775
mp 6933 7020 1775
mp 6927 7021 1775
mp 6384 6952 7022
= 4349 167
imp 7024 83
all 7025
imp 7026 83
* 6 433
+ 7028 126
= 7029 930
+ 58 17
= 7031 930
imp 7032 6948
imp 7030 7033
imp 7027 7034
= 4372 344
imp 7036 83
all 7037
imp 7038 83
+ 6973 433
= 7040 919
+ 6976 111
= 7042 919
imp 7043 203
imp 7041 7044
imp 7039 7045
all 7046
s 930
+ 7048 1
= 7049 431
imp 7050 83
all 7051
imp 7052 83
+ 6987 728
= 7054 1053
imp 7055 6992
imp 7053 7056
all 7057
all 7058
spec 7004 111 7015
spec 7059 5 7060
spec 7047 126 7061
spec 7035 17 7062
mp 6924 7063 1775
mp 6927 7064 1775
mp 6933 7065 1775
mp 6940 7023 7066
mp 6917 1775 7067
+ 6925 5
= 6926 7069
= 2874 42
imp 7071 6917
= 2966 13
imp 7073 6824
all 7074
spec 46 111 1775
spec 7075 5 7076
spec 7072 6925 7077
= 7029 1
= 930 1
= 6958 7031
refl 126
law 7082
subst 3806 126 17 7067 7083
refl 6932
law 7085
subst 7081 17 126 7084 7086
= 1 6958
subst 7088 6932 728 1775 7086
subst 7080 6932 7069 7087 7089
subst 7079 728 7069 7090 1775
mp 7070 7078 7091
mp 474 7068 7092
intro 7093
intro 7094
mp 6933 1775 1775
intro 7096
intro 7097
mp 6935 1775 7098
intro 7099
dne 7100
mp 6933 7095 7101
intro 7102
mp 172 1775 1775
intro 7104
intro 7105
mp 6935 1775 7106
intro 7107
dne 7108
mp 172 7103 7109
intro 7110
+ 6129 17
= 7112 930
imp 7113 83
imp 5596 7114
imp 7115 83
subst 7116 433 192 1775 1775
mp 6936 7111 7117
intro 7118
mp 6927 1775 1775
intro 7120
intro 7121
mp 6929 1775 7122
intro 7123
dne 7124
mp 6927 7119 7125
intro 7126
mp 6924 1775 1775
intro 7128
intro 7129
mp 6929 1775 7130
intro 7131
dne 7132
mp 6924 7127 7133
intro 7134
= 4349 5
imp 7136 83
all 7137
imp 7138 83
+ 2846 126
= 7140 930
imp 7141 83
imp 7139 7142
imp 7143 83
subst 7144 433 192 1775 1775
mp 6930 7135 7145
mp 6920 1775 7146
intro 7147
gen 7148
mp 6906 6916 7149
intro 7150
dne 7151
intro 7152
intro 7153
gen 7154
gen 7155
gen 7156
gen 7157
gen 7158
gen 7159
mp 486 6903 7160
intro 7161
* 434 17
+ 7163 126
s 7164
+ 7165 1
= 7166 7164
imp 7167 83
all 7168
imp 7169 83
spec 180 440 1775
* 434 5
+ 7172 111
+ 7173 1
= 7174 7164
imp 7175 83
all 7176
imp 7177 83
= 7166 7173
imp 7179 83
all 7180
imp 7181 83
* 4371 111
+ 7183 433
s 7184
+ 7185 1
* 4371 17
+ 7187 126
= 7186 7188
imp 7189 83
all 7190
imp 7191 83
+ 7188 1
= 7193 5
imp 7194 83
all 7195
imp 7196 83
= 7186 5
imp 7198 83
all 7199
imp 7200 83
imp 7197 7201
imp 7192 7202
* 7048 126
+ 7204 728
s 7205
+ 7206 1
= 7207 17
imp 7208 83
all 7209
imp 7210 83
= 7207 5
imp 7212 83
all 7213
imp 7214 83
imp 107 7215
imp 7211 7216
all 7217
s 440
spec 124 7219 1775
spec 7218 443 7220
spec 7203 440 7221
+ 7163 434
+ 7223 1
= 7224 7173
imp 7225 83
all 7226
imp 7227 83
= 7166 7223
imp 7229 83
all 7230
imp 7231 83
+ 7183 4371
= 7186 7233
imp 7234 83
all 7235
imp 7236 83
+ 7233 1
= 7238 5
imp 7239 83
all 7240
imp 7241 83
imp 7242 7201
imp 7237 7243
+ 439 431
spec 7218 7245 7220
spec 7244 443 7246
+ 7163 431
+ 7248 1
= 7249 7223
imp 7250 83
all 7251
imp 7252 83
= 7166 7248
imp 7254 83
all 7255
imp 7256 83
+ 7183 434
= 7186 7258
imp 7259 83
all 7260
imp 7261 83
+ 7258 1
= 7263 5
imp 7264 83
all 7265
imp 7266 83
imp 7267 7201
imp 7262 7268
+ 439 344
spec 7218 7270 7220
spec 7269 7245 7271
= 7219 7270
= 7165 1
imp 7274 7201
spec 109 7219 1775
spec 7275 7270 7276
= 1 7248
addS 439 111
law 7279
refl 7270
law 7281
subst 7278 7270 7219 7280 7282
mp 7273 7277 7283
mp 7257 7272 7284
+ 7163 1
= 7286 7163
imp 7287 83
all 7288
imp 7289 83
+ 7183 1
= 7291 7183
imp 7292 83
all 7293
imp 7294 83
+ 7183 5
= 7263 7296
imp 7297 83
all 7298
imp 7299 83
imp 7139 7300
imp 7295 7301
+ 7204 1
= 7303 7204
imp 7304 83
all 7305
imp 7306 83
+ 7204 17
+ 7308 1
+ 7204 5
= 7309 7310
imp 7311 83
all 7312
imp 7313 83
imp 107 7314
imp 7307 7315
all 7316
s 919
* 7318 433
+ 7319 1
= 7320 111
imp 7321 83
all 7322
imp 7323 83
+ 7319 17
+ 7325 1
= 7326 134
imp 7327 83
all 7328
imp 7329 83
imp 107 7330
imp 7324 7331
all 7332
all 7333
spec 143 439 1775
spec 7334 439 7335
spec 7317 344 7336
spec 7302 431 7337
spec 91 439 1775
mp 7290 7338 7339
mp 438 7340 1775
mp 7253 7285 7341
mp 7232 7247 7342
+ 7172 1
= 7344 7173
imp 7345 83
all 7346
imp 7347 83
= 7224 7172
imp 7349 83
all 7350
imp 7351 83
= 7238 7187
imp 7353 83
all 7354
imp 7355 83
+ 7187 1
= 7357 5
imp 7358 83
all 7359
imp 7360 83
imp 7361 7242
imp 7356 7362
+ 7204 7048
+ 7364 1
= 7365 17
imp 7366 83
all 7367
imp 7368 83
= 7365 5
imp 7370 83
all 7371
imp 7372 83
imp 107 7373
imp 7369 7374
all 7375
spec 124 7245 1775
spec 7376 442 7377
spec 7363 443 7378
* 434 167
+ 7380 1
= 7381 7172
imp 7382 83
all 7383
imp 7384 83
= 7224 7380
imp 7386 83
all 7387
imp 7388 83
* 4371 344
= 7238 7390
imp 7391 83
all 7392
imp 7393 83
+ 7390 1
= 7395 5
imp 7396 83
all 7397
imp 7398 83
imp 7399 7242
imp 7394 7400
* 431 6
spec 7376 7402 7377
spec 7401 442 7403
= 7245 7402
= 7223 1
imp 7406 7242
spec 109 7245 1775
spec 7407 7402 7408
= 1 7380
mulS 431 5
law 7411
refl 7402
law 7413
subst 7410 7402 7245 7412 7414
mp 7405 7409 7415
mp 7389 7404 7416
= 4349 434
imp 7418 83
all 7419
imp 7420 83
= 4372 4371
imp 7422 83
all 7423
imp 7424 83
* 4371 5
= 7395 7426
imp 7427 83
all 7428
imp 7429 83
imp 5596 7430
imp 7425 7431
= 7049 7048
imp 7433 83
all 7434
imp 7435 83
* 7048 17
+ 7437 1
* 7048 5
= 7438 7439
imp 7440 83
all 7441
imp 7442 83
imp 107 7443
imp 7436 7444
all 7445
+ 7318 1
= 7447 111
imp 7448 83
all 7449
imp 7450 83
* 7318 17
+ 7452 1
= 7453 147
imp 7454 83
all 7455
imp 7456 83
imp 107 7457
imp 7451 7458
all 7459
all 7460
spec 156 431 1775
spec 7461 431 7462
spec 7446 6 7463
spec 7432 1 7464
spec 91 431 1775
mp 7421 7465 7466
mp 185 7467 1775
mp 7385 7417 7468
mp 7352 7379 7469
= 443 443
spec 7346 17 1775
refl 443
law 7473
mp 7471 7472 7474
intro 7475
mp 7348 7470 7476
mp 7228 7343 7477
mp 7182 7222 7478
= 443 440
= 7173 1
imp 7481 7197
spec 109 443 1775
spec 7482 440 7483
= 1 7164
refl 440
law 7486
subst 7485 440 433 1775 7487
subst 7481 433 440 7488 1775
mp 7480 7484 7489
mp 7178 7479 7490
mp 7170 7171 7491
intro 7492
imp 203 83
spec 429 1 1775
spec 428 5 7495
mp 7494 7496 1775
mp 185 7493 7497
intro 7498
dne 7499
intro 7500
intro 7501
intro 7502
gen 7503
gen 7504
gen 7505
gen 7506
gen 7507
gen 7508
mp 453 7162 7509
intro 7510
imp 226 83
spec 209 1 1775
spec 208 5 7513
imp 5721 5561
spec 205 5 1775
spec 7515 1 7516
mp 199 7517 1775
mp 203 7514 7518
spec 6354 1 6355
subst 226 1 5 1775 2378
mp 103 7520 7521
mp 107 1775 7522
intro 7523
mp 7512 7519 7524
intro 7525
gen 7526
gen 7527
mp 430 7511 7528
intro 7529
imp 6594 83
imp 473 83
all 7532
imp 7533 83
imp 3972 7534
imp 7535 83
imp 3968 7536
imp 7537 83
imp 7538 83
all 7539
imp 7540 83
spec 7539 5 1775
imp 397 6729
imp 473 6658
all 7544
imp 6458 6672
all 7546
all 7547
spec 408 111 1775
spec 7548 17 7549
spec 7545 5 7550
spec 7543 1 7551
mp 371 7552 1775
mp 404 7542 7553
intro 7554
mp 7541 1775 7555
intro 7556
gen 7557
mp 373 1775 7558
intro 7559
dne 7560
mp 7531 1775 7561
intro 7562
gen 7563
mp 376 6420 7564
intro 7565
dne 7566
mp 421 1775 7567
intro 7568
imp 190 4243
+ 4298 1
= 7571 17
imp 7572 83
imp 427 7573
imp 7574 83
imp 7575 83
all 7576
imp 7577 83
imp 341 7578
imp 7579 83
imp 7570 7580
imp 7581 83
spec 419 0 1775
mp 7570 1775 4295
mp 7579 7584 6518
intro 7585
mp 7582 7583 7586
intro 7587
mp 421 1775 7588
intro 7589
mp 191 7569 7590
intro 7591
dne 7592
gen 7593
gen 7594
mp 423 7530 7595
intro 7596
mp 383 1775 6558
spec 398 1 1775
mp 371 7599 1775
intro 7600
intro 7601
mp 401 7598 7602
intro 7603
intro 7604
gen 7605
gen 7606
gen 7607
gen 7608
mp 409 7597 7609
intro 7610
spec 342 1 1775
mp 341 7612 1775
imp 6588 83
all 7614
imp 7615 83
imp 6601 83
all 7617
imp 7618 83
subst 514 5 192 1775 1944
= 7 167
imp 7621 83
all 7622
imp 7623 83
+ 6976 5
= 7625 126
imp 7626 83
all 7627
imp 7628 83
imp 7629 83
imp 7624 7630
imp 7631 83
imp 7632 83
all 7633
spec 361 1 1775
spec 360 17 7635
= 7 431
imp 7637 83
all 7638
imp 7639 83
+ 6987 1
= 7641 433
imp 7642 83
imp 7640 7643
imp 7644 83
imp 7645 83
all 7646
imp 7647 83
imp 7648 83
all 7649
imp 7650 83
= 7 434
imp 7652 83
all 7653
imp 7654 83
+ 439 1
= 7656 728
imp 7657 83
imp 7655 7658
imp 7659 83
imp 7660 83
all 7661
imp 7662 83
imp 7663 83
all 7664
imp 7665 83
spec 7664 1 1775
= 168 344
imp 7668 83
all 7669
imp 7670 83
imp 7671 7627
imp 7672 83
spec 7646 5 1775
mp 7671 1775 1775
mp 7626 7675 1775
intro 7676
mp 7673 7674 7677
intro 7678
mp 7648 7667 7679
intro 7680
mp 7666 1775 7681
intro 7682
gen 7683
mp 7628 1775 7684
intro 7685
dne 7686
intro 7687
mp 7629 1775 1775
intro 7689
intro 7690
mp 7631 1775 7691
intro 7692
dne 7693
mp 7629 7688 7694
intro 7695
mp 7624 1775 1775
intro 7697
intro 7698
mp 7631 1775 7699
intro 7700
dne 7701
mp 7624 7696 7702
intro 7703
mp 7632 7704 1775
mp 7651 1775 7705
intro 7706
gen 7707
mp 7634 7636 7708
intro 7709
dne 7710
subst 7619 192 5 7620 7711
mp 7616 1775 7712
intro 7713
gen 7714
mp 195 7613 7715
intro 7716
dne 7717
intro 7718
gen 7719
gen 7720
mp 380 7611 7721
intro 7722
= 350 167
imp 7724 83
all 7725
imp 7726 83
imp 7727 83
imp 348 7728
imp 7729 83
imp 7730 83
all 7731
imp 7732 83
imp 360 7733
all 7734
= 7625 0
imp 7736 83
all 7737
imp 7738 83
imp 7739 83
imp 7624 7740
imp 7741 83
imp 7742 83
all 7743
imp 7744 83
ind 360
+ 58 0
= 7747 0
imp 7748 83
all 7749
imp 7750 83
imp 7751 83
imp 222 7752
imp 7753 83
spec 7743 0 1775
spec 222 1 1775
mp 222 1775 7756
* 192 0
+ 7758 0
= 7759 0
spec 7749 0 1775
* 6 0
+ 7762 0
= 7763 1
mul0 192
law 7765
add0 7758
law 7767
subst 7764 7758 0 7766 7768
mp 7760 7761 7769
intro 7770
mp 7751 7757 7771
intro 7772
mp 7754 7755 7773
intro 7774
mp 7745 7746 7775
+ 442 5
= 7777 344
imp 7778 83
all 7779
imp 7780 83
imp 7781 83
imp 7640 7782
imp 7783 83
imp 7784 83
all 7785
imp 7786 83
mp 354 1775 1775
intro 7788
intro 7789
mp 356 1775 7790
intro 7791
dne 7792
* 434 1
+ 7794 5
= 7795 431
imp 7796 83
all 7797
imp 7798 83
imp 7799 83
imp 7655 7800
imp 7801 83
imp 7802 83
all 7803
imp 7804 83
= 6 344
imp 7806 83
s 167
+ 7808 1
= 7809 431
imp 7810 83
all 7811
imp 7812 83
+ 442 167
= 7814 344
imp 7815 83
all 7816
imp 7817 83
imp 7818 83
imp 7813 7819
imp 7820 83
spec 7803 6 1775
= 168 431
imp 7823 83
all 7824
imp 7825 83
= 167 1
imp 7827 83
s 344
+ 7829 1
= 7830 5
imp 7831 83
all 7832
imp 7833 83
imp 7828 7834
imp 5596 7835
spec 209 6 1775
spec 7836 344 7837
mp 7826 7838 1775
mp 7807 7839 1775
mp 7813 1775 7840
+ 349 6
= 7842 167
spec 7816 1 1775
+ 439 167
= 7845 1
s 350
+ 439 17
s 7848
= 7849 192
refl 7847
law 7851
subst 7850 350 17 1775 7852
addS 349 5
law 7854
subst 7846 7847 167 7853 7855
mp 7843 7844 7856
intro 7857
mp 7818 7841 7858
intro 7859
mp 7821 7822 7860
intro 7861
mp 7805 1775 7862
intro 7863
+ 442 0
= 7865 344
imp 7866 83
all 7867
imp 7868 83
imp 7869 83
imp 3849 7870
imp 7871 83
spec 7803 0 1775
spec 222 111 1775
mp 3849 1775 7874
* 344 192
+ 7876 0
= 7877 167
spec 7867 192 1775
+ 7402 0
= 7880 1
+ 349 344
= 7245 1
+ 64 1
+ 64 167
= 7884 7885
= 1 431
= 1 167
refl 6
law 7889
subst 7888 6 344 1775 7890
refl 344
law 7892
subst 7887 344 6 7891 7893
+ 58 6
refl 7895
law 7896
subst 7886 6 344 7894 7897
subst 7883 7842 167 7856 7898
mulS 344 1
law 7900
add0 7876
law 7902
subst 7881 7876 7882 7901 7903
subst 7881 7882 167 7899 7904
mp 7878 7879 7905
intro 7906
mp 7869 7875 7907
intro 7908
mp 7872 7873 7909
intro 7910
mp 7805 1775 7911
intro 7912
mp 7807 7864 7913
intro 7914
dne 7915
mp 7805 1775 7916
intro 7917
gen 7918
mp 353 7793 7919
intro 7920
dne 7921
intro 7922
mp 348 1775 1775
intro 7924
intro 7925
mp 356 1775 7926
intro 7927
dne 7928
mp 348 7923 7929
mp 7787 1775 7930
intro 7931
gen 7932
mp 359 1775 7933
intro 7934
dne 7935
intro 7936
gen 7937
mp 7735 7776 7938
gen 7939
mp 362 7723 7940
intro 7941
spec 197 1 1775
mp 191 7943 6516
intro 7944
gen 7945
mp 343 7942 7946
intro 7947
= 643 5629
imp 7949 83
all 7950
imp 7951 83
imp 7952 83
all 7953
imp 7954 83
= 2843 4641
imp 7956 83
all 7957
imp 7958 83
imp 7959 83
all 7960
imp 7961 83
spec 7960 1 1775
= 317 315
spec 7950 5 1775
+ 126 4354
= 1 7966
refl 315
law 7968
subst 7967 315 317 1775 7969
mp 7964 7965 7970
intro 7971
mp 7952 7963 7972
intro 7973
mp 7962 1775 7974
intro 7975
gen 7976
mp 320 1775 7977
intro 7978
dne 7979
mp 7955 1775 7980
intro 7981
gen 7982
mp 323 1775 7983
intro 7984
dne 7985
intro 7986
gen 7987
gen 7988
gen 7989
mp 337 7948 7990
intro 7991
= 316 111
imp 7993 83
all 7994
imp 7995 83
+ 111 145
= 316 7997
imp 7998 83
all 7999
imp 8000 83
= 316 145
imp 8002 83
all 8003
imp 8004 83
= 565 2884
imp 8006 83
all 8007
imp 8008 83
= 565 126
imp 8010 83
all 8011
imp 8012 83
imp 8009 8013
imp 5859 8014
= 731 18
imp 8016 83
all 8017
imp 8018 83
= 731 17
imp 8020 83
all 8021
imp 8022 83
imp 8019 8023
imp 5900 8024
all 8025
spec 296 111 1775
spec 8026 17 8027
spec 8015 147 8028
= 147 147
spec 8003 5 1775
refl 147
law 8032
mp 8030 8031 8033
intro 8034
mp 8005 8029 8035
= 275 298
spec 7999 1 1775
= 314 1
= 1 7997
refl 298
law 8041
subst 8040 298 299 1775 8042
+ 0 314
= 1 8044
= 8044 1
+ 0 6129
spec 3 6129 1775
= 8044 2
* 1 126
= 316 8050
spec 66 111 1775
spec 8051 1 8052
refl 299
law 8054
subst 8049 275 6129 8053 8055
subst 8046 8047 6129 8048 8056
subst 8045 299 6129 8057 8055
subst 8039 6129 299 8058 8053
subst 8039 299 298 8043 8059
mp 8037 8038 8060
intro 8061
mp 8001 8036 8062
mp 7996 1775 8063
intro 8064
gen 8065
mp 302 1775 8066
intro 8067
dne 8068
mp 279 1775 8069
intro 8070
gen 8071
mp 305 1775 8072
intro 8073
dne 8074
intro 8075
gen 8076
gen 8077
mp 313 7992 8078
intro 8079
= 275 5658
imp 8081 83
all 8082
imp 8083 83
= 316 17
imp 8085 83
all 8086
imp 8087 83
= 316 18
imp 8089 83
all 8090
imp 8091 83
imp 8092 4214
imp 8088 8093
= 565 17
imp 8095 83
all 8096
imp 8097 83
= 565 18
imp 8099 83
all 8100
imp 8101 83
imp 8102 5859
imp 8098 8103
all 8104
spec 291 17 1775
spec 8105 1 8106
spec 8094 5 8107
mp 287 8108 1775
spec 5610 1 6692
subst 4214 8 13 8110 1775
mp 8084 8109 8111
intro 8112
intro 8113
gen 8114
gen 8115
gen 8116
mp 297 8080 8117
intro 8118
= 316 596
imp 8120 83
all 8121
= 565 111
imp 8123 83
all 8124
imp 8125 83
+ 2605 1
= 8127 126
imp 8128 83
all 8129
imp 8130 83
spec 86 126 1775
subst 5900 0 17 6554 8132
intro 8133
= 112 0
imp 8135 83
all 8136
imp 8137 83
spec 273 17 1775
+ 0 126
= 2881 8140
imp 8141 83
all 8142
imp 8143 83
+ 0 5
= 2885 8145
imp 8146 83
all 8147
imp 8148 83
= 127 0
imp 8150 83
all 8151
imp 8152 83
imp 8149 8153
+ 5828 1
= 8155 18
imp 8156 83
all 8157
imp 8158 83
imp 8159 6280
all 8160
spec 165 17 1775
spec 8161 0 8162
spec 8154 111 8163
= 8127 8140
imp 8165 83
all 8166
imp 8167 83
= 2881 2605
imp 8169 83
all 8170
imp 8171 83
= 5774 2630
imp 8173 83
all 8174
imp 8175 83
+ 2630 1
= 8177 5
imp 8178 83
all 8179
imp 8180 83
imp 8181 5786
imp 8176 8182
+ 0 111
spec 5801 596 5802
spec 8183 8184 8185
= 564 596
= 2852 1
imp 8188 5786
spec 109 564 1775
spec 8189 596 8190
= 1 2605
refl 596
law 8193
subst 8192 596 564 2904 8194
mp 8187 8191 8195
mp 8172 8186 8196
= 127 8140
imp 8198 83
all 8199
imp 8200 83
= 8177 433
imp 8202 83
all 8203
imp 8204 83
imp 5816 8181
imp 8205 8206
+ 728 433
+ 8208 1
= 8209 17
imp 8210 83
all 8211
imp 8212 83
= 8209 5
imp 8214 83
all 8215
imp 8216 83
imp 107 8217
imp 8213 8218
all 8219
spec 124 596 1775
spec 8220 111 8221
spec 8207 8184 8222
mp 8131 8223 1775
= 111 8184
imp 4365 5816
spec 109 111 1775
spec 8226 8184 8227
= 1 8140
spec 3 111 1775
refl 8184
law 8231
subst 8229 8184 111 8230 8232
mp 8225 8228 8233
mp 8201 8224 8234
mp 8168 8197 8235
mp 8144 8164 8236
mp 8138 8139 8237
mp 381 8134 8238
intro 8239
= 4360 126
imp 8241 83
all 8242
imp 8243 83
= 8127 562
imp 8245 83
all 8246
imp 8247 83
= 8177 2829
imp 8249 83
all 8250
imp 8251 83
+ 2829 1
= 8253 5
imp 8254 83
all 8255
imp 8256 83
imp 8257 8181
imp 8252 8258
spec 8220 316 8221
spec 8259 111 8260
= 596 316
= 2605 1
imp 8263 8181
spec 109 596 1775
spec 8264 316 8265
= 1 562
refl 316
law 8268
subst 8267 316 596 1775 8269
mp 8262 8266 8270
mp 8248 8261 8271
= 6385 126
imp 8273 83
all 8274
imp 8275 83
= 4360 4354
imp 8277 83
all 8278
imp 8279 83
= 8253 4377
imp 8281 83
all 8282
imp 8283 83
+ 4377 1
= 8285 5
imp 8286 83
all 8287
imp 8288 83
imp 8289 8257
imp 8284 8290
+ 3082 1
= 8292 17
imp 8293 83
all 8294
imp 8295 83
= 8292 5
imp 8297 83
all 8298
imp 8299 83
imp 107 8300
imp 8296 8301
all 8302
spec 124 316 1775
spec 8303 314 8304
spec 8291 111 8305
= 5175 728
imp 8307 83
all 8308
imp 8309 83
= 8253 729
imp 8311 83
all 8312
imp 8313 83
imp 107 8314
imp 8310 8315
= 5421 930
imp 8317 83
all 8318
imp 8319 83
+ 5134 1
= 8321 2818
imp 8322 83
all 8323
imp 8324 83
imp 107 8325
imp 8320 8326
all 8327
= 5476 111
imp 8329 83
all 8330
imp 8331 83
+ 5131 1
= 8333 147
imp 8334 83
all 8335
imp 8336 83
imp 107 8337
imp 8332 8338
all 8339
all 8340
spec 156 126 1775
spec 8341 126 8342
spec 8328 1 8343
spec 8316 5 8344
spec 91 126 1775
mp 5826 8345 8346
mp 203 8347 7518
mp 8280 8306 8348
= 314 111
= 4354 1
imp 8351 8289
spec 109 314 1775
spec 8352 111 8353
mp 8350 8354 1775
mp 8276 8349 8355
mp 8244 8272 8356
mp 8131 8240 8357
mp 8126 1775 8358
intro 8359
= 731 126
imp 8361 83
all 8362
imp 8363 83
spec 8362 1 1775
= 5629 2605
= 2902 2874
= 729 126
imp 8367 8368
+ 1 5134
= 8370 13
= 5134 5
imp 8371 8372
all 8373
spec 46 565 1775
spec 8374 111 8375
spec 8369 126 8376
= 730 1
+ 4354 565
+ 4377 729
= 8380 1
* 433 25
* 728 134
= 8383 1
= 8383 731
refl 8382
law 8386
subst 8385 25 5 1775 8387
subst 8384 562 2605 1775 8388
= 1 8383
* 728 112
+ 4377 731
= 8391 8392
* 930 8
+ 2818 2820
= 8394 8395
all 8396
spec 74 433 1775
spec 8397 17 8398
spec 8393 1 8399
subst 8390 8382 8379 8400 8387
subst 8381 8382 2605 8389 8401
= 730 2902
= 1 4377
refl 4354
law 8405
subst 8404 4354 126 1775 8406
refl 5629
law 8408
subst 8403 126 4354 8407 8409
subst 8378 8379 2605 8402 8410
mp 8366 8377 8411
mp 8123 8365 8412
intro 8413
mp 8364 1775 8414
intro 8415
gen 8416
mp 106 1775 8417
intro 8418
dne 8419
mp 8126 1775 8420
intro 8421
mp 199 8360 8422
intro 8423
dne 8424
mp 8126 1775 8425
intro 8426
gen 8427
mp 8122 1775 8428
intro 8429
dne 8430
mp 8088 1775 8431
intro 8432
gen 8433
mp 278 1775 8434
intro 8435
dne 8436
intro 8437
intro 8438
gen 8439
gen 8440
gen 8441
mp 292 8119 8442
intro 8443
spec 213 1 1775
spec 212 0 8445
mp 272 8446 1775
mp 96 8447 6295
intro 8448
gen 8449
mp 274 8444 8450
intro 8451
spec 3179 1 1775
= 848 1
subst 514 5 254 1775 1944
* 1791 1
* 1791 5
= 8457 1
+ 55 55
* 51 5
+ 8460 8460
= 8461 1
+ 1 55
+ 5 8460
= 8464 8
spec 56 1 1775
refl 8463
law 8467
subst 8465 55 1 8466 8468
+ 1 8460
= 8461 8470
refl 8459
law 8472
subst 8471 55 1 8466 8473
subst 8462 8463 254 8469 8474
= 8456 8459
* 1809 1
+ 55 59
= 8477 8478
all 8479
spec 80 51 1775
spec 8480 51 8481
spec 8476 1 8482
subst 8458 8459 254 8475 8483
= 848 64
refl 236
law 8486
subst 8485 224 1791 1904 8487
subst 8454 8456 254 8484 8488
subst 8454 254 5 8455 8489
mp 259 8453 8490
intro 8491
mp 3181 1775 8492
intro 8493
gen 8494
mp 257 1775 8495
intro 8496
dne 8497
intro 8498
mp 263 1775 8499
spec 859 1 1775
= 1 848
subst 8502 236 5 1775 8487
subst 475 236 254 8489 8503
mp 255 8501 8504
intro 8505
mp 861 1775 8506
intro 8507
gen 8508
mp 261 1775 8509
intro 8510
dne 8511
intro 8512
mp 264 8500 8513
intro 8514
gen 8515
mp 268 8452 8516
intro 8517
= 8 51
imp 8519 83
all 8520
imp 8521 83
spec 212 51 8445
spec 216 1 1775
spec 215 51 8524
mp 245 1775 1775
intro 8526
intro 8527
mp 247 1775 8528
intro 8529
dne 8530
spec 222 51 1775
mp 231 8531 8532
mp 235 1775 1775
intro 8534
intro 8535
mp 243 8533 8536
intro 8537
dne 8538
mp 235 8525 8539
mp 8522 8523 8540
mp 341 8541 6300
intro 8542
intro 8543
gen 8544
gen 8545
mp 253 8518 8546
intro 8547
gen 6542
mp 223 8548 8549
intro 8550
+ 17 51
+ 8552 1
= 8553 904
imp 8554 83
all 8555
imp 8556 83
= 2885 18
imp 8558 83
all 8559
imp 8560 83
imp 8561 5751
all 8562
spec 165 5 1775
spec 8563 1 8564
spec 163 51 8565
= 168 904
imp 8567 83
all 8568
imp 8569 83
= 8553 167
imp 8571 83
all 8572
imp 8573 83
+ 111 51
+ 8575 1
= 8576 344
imp 8577 83
all 8578
imp 8579 83
= 8576 5
imp 8581 83
all 8582
imp 8583 83
imp 5596 8584
imp 8580 8585
+ 1 51
+ 126 51
+ 8588 1
= 8589 17
imp 8590 83
all 8591
imp 8592 83
= 8589 5
imp 8594 83
all 8595
imp 8596 83
imp 107 8597
imp 8593 8598
all 8599
spec 124 904 1775
spec 8600 6 8601
spec 8586 8587 8602
= 904 6
= 8552 1
imp 8605 8584
spec 109 904 1775
spec 8606 6 8607
spec 5610 51 6692
= 1 8552
s 6036
s 5009
= 8612 192
refl 8611
law 8614
subst 8613 6036 5 6039 8615
addS 5 0
law 8617
subst 8605 8611 6 8616 8618
refl 904
law 8620
subst 8610 904 6 8619 8621
subst 7827 904 1809 8609 8622
subst 7888 6 1809 8623 7890
subst 8605 1809 6 8624 8609
mp 8604 8608 8625
mp 8574 8603 8626
= 7 904
imp 8628 83
all 8629
imp 8630 83
imp 185 5596
imp 6956 8632
spec 5605 192 5606
spec 8633 8587 8634
mp 172 8635 1775
= 192 8587
= 6 1
imp 8638 185
spec 109 192 1775
spec 8639 8587 8640
= 1 904
spec 15 1 1775
spec 14 51 8643
refl 8587
law 8645
subst 8642 8587 218 8644 8646
= 904 1
s 3565
= 8611 192
add0 1
law 8651
refl 8649
law 8653
subst 8650 3565 1 8652 8654
addS 1 0
law 8656
subst 8648 8649 192 8655 8657
subst 8642 8587 192 8658 8646
subst 8638 8587 218 8644 8659
subst 8638 218 8587 8647 8660
mp 8637 8641 8661
mp 8631 8636 8662
mp 8570 8627 8663
mp 8557 8566 8664
intro 8665
gen 8666
gen 8667
mp 217 8551 8668
intro 8669
spec 5605 1 5606
spec 5660 5 8671
imp 476 5596
imp 120 8673
spec 209 5 1775
spec 8674 1 8675
mp 107 8676 1775
mp 186 8677 1775
mp 185 8672 8678
mp 203 8679 1775
mp 5685 5686 8680
intro 8681
dne 8682
intro 8683
intro 8684
gen 8685
gen 8686
mp 214 8670 8687
intro 8688
mp 191 7943 1775
= 432 111
imp 8691 83
all 8692
imp 8693 83
spec 8692 1 1775
+ 431 5
= 8696 1
= 1 132
refl 134
law 8699
subst 8698 134 17 1775 8700
subst 487 17 134 8701 6553
= 8696 127
+ 51 2934
+ 111 192
+ 126 6
= 1 8706
= 8706 1
+ 111 218
+ 126 1809
= 8710 1
+ 51 112
+ 51 2884
= 8713 218
spec 2875 1 2876
refl 8712
law 8716
subst 8714 112 2934 8715 8717
+ 126 218
+ 51 127
= 8719 8720
+ 433 8
+ 5 2965
= 8722 8723
all 8724
spec 34 111 1775
spec 8725 51 8726
spec 8721 1 8727
subst 8711 8712 8704 8718 8728
= 8706 127
refl 8705
law 8731
subst 8730 192 218 8660 8732
subst 8708 8709 8704 8729 8733
subst 8707 8705 8704 8734 8732
+ 51 111
+ 8736 1
+ 51 126
+ 8738 5
= 8739 1
+ 8738 1
= 8741 8720
spec 1813 111 1814
spec 8742 1 8743
subst 8740 8712 8704 8718 8744
= 8696 13
= 431 1
spec 2875 51 2876
= 1 8588
= 8588 1
s 5020
s 6071
= 8752 192
refl 8751
law 8754
subst 8753 5020 111 5022 8755
addS 111 0
law 8757
subst 8750 8751 344 8756 8758
refl 8575
law 8760
subst 8749 8575 344 8759 8761
subst 8747 8575 8736 8748 8762
refl 454
law 8764
subst 8746 344 8736 8763 8765
subst 8697 8737 8704 8745 8766
subst 8697 8704 8705 8735 8767
subst 8703 192 5 7620 8768
subst 8697 134 17 8702 8769
mp 3713 8695 8770
intro 8771
mp 8694 1775 8772
intro 8773
gen 8774
mp 195 8690 8775
intro 8776
dne 8777
mp 3716 1775 8778
intro 8779
= 111 112
subst 8781 0 1 5941 5947
subst 5933 25 5 1775 8782
mp 37 1775 8783
intro 8784
dne 8785
mp 3716 1775 8786
intro 8787
mp 191 8780 8788
intro 8789
dne 8790
mp 3716 1775 8791
intro 8792
gen 8793
mp 106 1775 8794
intro 8795
dne 8796
intro 8797
intro 8798
gen 8799
gen 8800
mp 210 8689 8801
intro 8802
imp 185 83
= 8 167
imp 8805 83
all 8806
imp 8807 83
imp 8804 8808
all 8809
imp 205 8810
all 8811
imp 96 83
imp 8813 272
all 8814
ind 205
mp 96 1775 6295
intro 8817
dne 8818
intro 8819
gen 8820
mp 8815 8816 8821
= 25 344
imp 8823 83
all 8824
imp 8825 83
= 8 431
imp 8827 83
all 8828
imp 8829 83
spec 174 1 1775
spec 173 17 8831
imp 5592 83
imp 8833 6965
spec 8834 1 1775
imp 5592 6924
spec 174 17 1775
spec 8836 1 8837
mp 120 8838 1775
subst 3853 192 5 7620 8839
mp 3716 1775 8840
intro 8841
mp 5721 8835 8842
mp 5561 8832 8843
subst 8830 192 5 7620 8844
mp 8826 1775 8845
intro 8846
gen 8847
mp 195 8690 8848
intro 8849
dne 8850
mp 8808 1775 8851
intro 8852
= 8 344
imp 8854 83
all 8855
imp 8856 83
spec 96 6 1775
subst 8857 0 1 5941 8858
mp 8808 1775 8859
intro 8860
mp 191 8853 8861
intro 8862
dne 8863
intro 8864
gen 8865
intro 8866
gen 8867
mp 8812 8822 8868
mp 206 8803 8869
intro 8870
= 192 0
imp 8872 83
= 6 192
imp 8874 83
all 8875
imp 8876 83
imp 8873 8877
imp 197 8878
all 8879
imp 4243 83
= 0 192
imp 8882 83
all 8883
imp 8884 83
imp 8881 8885
ind 197
mp 4243 1775 4294
intro 8888
dne 8889
intro 8890
mp 8886 8887 8891
= 192 192
spec 8875 1 1775
refl 192
law 8895
mp 8893 8894 8896
intro 8897
intro 8898
intro 8899
gen 8900
mp 8880 8892 8901
mp 198 8871 8902
intro 8903
mp 185 8672 1775
spec 109 1 1775
spec 108 5 8906
mp 226 8907 4990
mp 203 8905 8908
mp 5685 5686 8909
intro 8910
intro 8911
gen 8912
gen 8913
mp 189 8904 8914
intro 8915
nz 1
law 8917
+ 5 192
= 8919 6036
+ 1 6
= 8921 3565
= 6 0
imp 8922 8923
+ 1 167
= 8925 13
= 167 5
imp 8926 8927
all 8928
spec 46 192 1775
spec 8929 0 8930
spec 8924 5 8931
+ 17 6
= 8933 1
+ 167 5
= 8935 1
subst 8936 5 6036 6042 1775
+ 51 13
= 1 8935
+ 51 17
+ 8940 5
= 8941 1
+ 51 18
= 8943 218
refl 1811
law 8945
subst 8944 8 13 8110 8946
+ 8940 1
+ 51 25
= 8948 8949
spec 1813 5 1814
spec 8950 1 8951
subst 8942 1811 8938 8947 8952
= 8935 13
refl 7
law 8955
subst 8954 6 1809 8623 8956
subst 8936 1810 8938 8953 8957
subst 8939 7 8938 8958 8956
+ 5 218
+ 17 1809
= 8961 1
+ 17 218
= 8963 8949
+ 111 8
+ 5 112
= 8965 8966
all 8967
spec 34 5 1775
spec 8968 51 8969
spec 8964 1 8970
subst 8962 1811 8938 8947 8971
= 8933 25
refl 8919
law 8974
subst 8973 192 218 8660 8975
subst 8934 8960 8938 8972 8976
subst 8934 8938 7 8959 8977
subst 8934 7 6036 8937 8978
mp 8920 8932 8979
mp 8872 8918 8980
mp 83 1775 8981
intro 8982
gen 8983
mp 178 1775 8984
intro 8985
dne 8986
intro 8987
gen 8988
mp 181 8916 8989
intro 8990
spec 6954 1 1775
+ 344 5
= 8993 192
subst 514 5 25 5919 1944
= 8993 1
+ 51 42
s 25
s 134
= 1 8999
= 8999 1
+ 42 51
+ 623 51
= 9003 1
+ 1 8940
= 8960 1811
spec 34 1 1775
spec 33 51 9007
spec 9006 17 9008
+ 1 8552
+ 5 8575
= 9011 8
spec 5220 51 5221
refl 9010
law 9014
subst 9012 8552 8940 9013 9015
= 5687 8966
spec 23 1 1775
spec 22 17 9018
spec 9017 51 9019
subst 9004 9010 9005 9016 9020
subst 9004 9005 8997 9009 9021
s 42
= 1 9003
+ 42 0
s 9025
+ 623 0
s 9027
= 9028 192
add0 42
law 9030
refl 9026
law 9032
subst 9029 9025 42 9031 9033
addS 42 0
law 9035
subst 9004 9026 9023 9034 9036
refl 9002
law 9038
subst 9024 9002 9023 9037 9039
= 8999 192
refl 8998
law 9042
subst 9041 25 42 5222 9043
subst 9001 9023 9002 9040 9044
subst 9001 9002 8997 9022 9045
subst 9000 8998 8997 9046 9043
+ 8736 5
= 9048 1
+ 51 134
= 9050 218
refl 8949
law 9052
subst 9051 25 42 5222 9053
= 8737 8712
spec 1813 17 1814
spec 9055 1 9056
subst 9049 8949 8997 9054 9057
= 8993 13
= 344 1
= 1 8575
= 8575 1
= 8751 192
refl 8612
law 9064
subst 9063 5009 17 5011 9065
addS 17 0
law 9067
subst 9062 8612 167 9066 9068
refl 8552
law 9070
subst 9061 8552 167 9069 9071
subst 9060 8552 8940 9013 9072
refl 168
law 9074
subst 9059 167 8940 9073 9075
subst 8996 8948 8997 9058 9076
subst 8996 8997 8998 9047 9077
subst 8994 25 5 8995 9078
mp 169 8992 9079
intro 9080
mp 6956 1775 9081
intro 9082
gen 9083
mp 106 1775 9084
intro 9085
dne 9086
intro 9087
gen 9088
gen 9089
mp 175 8991 9090
intro 9091
spec 129 1 1775
+ 112 5
= 9094 18
= 2885 112
= 2884 111
imp 9096 9097
= 5827 8
= 2564 5
imp 9099 9100
all 9101
spec 40 112 1775
spec 9102 17 9103
spec 9098 5 9104
+ 2884 17
= 9106 1
+ 1 623
+ 132 5
= 1 9109
= 9109 1
+ 561 5
= 9112 1
+ 5 2934
spec 8968 1 8969
spec 32 111 9115
+ 17 2884
= 9117 25
refl 8966
law 9119
subst 9118 112 2934 8715 9120
+ 17 127
= 5696 9122
= 158 8965
all 9124
spec 23 5 1775
spec 9125 111 9126
spec 9123 1 9127
subst 9113 8966 9114 9121 9128
subst 9113 9114 9108 9116 9129
= 9109 13
refl 158
law 9132
subst 9131 134 623 5511 9133
subst 9111 5687 9108 9130 9134
subst 9110 158 9108 9135 9133
+ 2934 5
+ 5566 17
= 9138 1
+ 1 134
+ 5 132
= 9141 8
refl 9140
law 9143
subst 9142 134 623 5511 9144
+ 5566 1
= 9146 2863
spec 22 111 9018
spec 9147 5 9148
subst 9139 9140 9108 9145 9149
= 9106 42
refl 9094
law 9152
subst 9151 112 2934 8715 9153
subst 9107 9137 9108 9150 9154
subst 9107 9108 158 9136 9155
subst 9107 158 18 1775 9156
mp 9095 9105 9157
mp 113 9093 9158
intro 9159
mp 131 1775 9160
intro 9161
gen 9162
mp 161 1775 9163
intro 9164
dne 9165
intro 9166
gen 9167
gen 9168
gen 9169
mp 166 9092 9170
intro 9171
* 433 111
+ 9173 1
= 9174 145
imp 9175 83
all 9176
imp 9177 83
* 728 126
+ 9179 1
= 9180 9173
imp 9181 83
all 9182
imp 9183 83
* 5 111
+ 9185 316
+ 9173 9186
= 9187 145
spec 9182 9186 1775
* 17 126
+ 9190 64
+ 9179 9191
= 9192 6129
= 1 5840
refl 5828
law 9195
subst 9194 5828 126 1775 9196
subst 3806 126 5828 9197 7083
* 5840 5
+ 9190 9199
+ 9179 9200
* 5840 1
= 9201 9202
= 1 2884
refl 112
law 9205
subst 9204 112 17 1775 9206
subst 487 17 112 9207 6553
= 9201 1
* 111 433
+ 9185 9210
+ 2846 9211
+ 64 9212
* 5828 112
* 5840 2884
= 1 9215
= 9215 1
* 5573 2934
+ 17 728
* 9219 5566
= 9220 1
+ 64 9185
+ 2846 9210
+ 9222 9223
* 5 17
+ 9225 9190
* 126 728
+ 2853 9227
+ 9226 9228
= 9229 1
+ 9185 9223
+ 64 9231
+ 9190 9228
+ 9225 9233
+ 9225 1
= 9234 9235
+ 9190 2858
+ 9190 1
+ 2853 9238
= 9237 9239
+ 9210 8
+ 9210 1
+ 5 9242
= 9241 9243
all 9244
spec 34 9185 1775
spec 9245 2846 9246
spec 9240 9210 9247
refl 9232
law 9249
subst 9236 9231 9212 9248 9250
+ 9226 1
+ 9225 9238
= 9252 9253
* 17 111
+ 9255 5
+ 9256 1
+ 9255 8
= 9257 9258
all 9259
spec 23 64 1775
spec 9260 9185 9261
spec 9254 9223 9262
subst 9230 9232 9213 9251 9263
* 5 2934
* 433 2934
+ 9265 9266
* 17 5566
* 728 5566
+ 9268 9269
= 9270 1
+ 9222 9266
+ 9226 9269
= 9273 9252
= 9269 1
+ 565 9173
+ 729 9179
= 9277 1
+ 2846 9173
+ 2853 9179
= 9280 2858
spec 2896 111 2897
refl 9279
law 9283
subst 9281 9173 9210 9282 9284
+ 1 9179
= 9277 9286
refl 9276
law 9288
subst 9287 565 2846 2898 9289
subst 9278 9279 9223 9285 9290
* 728 8
+ 729 731
= 9292 9293
spec 8397 1 8398
spec 9294 111 9295
subst 9275 9276 9223 9291 9296
refl 9272
law 9298
subst 9274 9266 9223 9297 9299
+ 1 9269
= 9270 9301
= 9268 1
+ 59 9185
+ 69 9190
+ 1 9190
= 9305 9306
= 70 6122
spec 66 5 1775
spec 9308 1 9309
refl 9304
law 9311
subst 9307 59 64 9310 9312
* 111 8
+ 147 275
= 9314 9315
all 9316
spec 74 5 1775
spec 9317 1 9318
spec 72 111 9319
subst 9303 9304 9222 9313 9320
refl 9267
law 9322
subst 9302 9265 9222 9321 9323
subst 9271 9272 9224 9300 9324
* 9219 1
+ 70 731
= 9326 9327
* 134 1
+ 275 59
= 9329 9330
all 9331
spec 80 5 1775
spec 9332 433 9333
spec 9328 2934 9334
subst 9221 9267 9224 9325 9335
subst 9221 9224 9213 9264 9336
* 5573 112
* 9219 2884
= 9339 9326
refl 9338
law 9341
subst 9340 112 2934 8715 9342
* 1 2884
= 9215 9344
spec 5292 5 5293
refl 9214
law 9347
subst 9345 5828 5573 9346 9348
subst 9217 9338 9218 9343 9349
subst 9217 9218 9213 9337 9350
subst 9216 9214 9213 9351 9348
+ 2846 9185
+ 64 9353
+ 9210 9354
+ 2853 9190
+ 9225 9356
+ 9227 9357
= 9358 1
+ 9210 9353
+ 64 9360
+ 9227 9356
+ 9225 9362
= 9363 9235
= 9362 1
+ 9210 9185
+ 2846 9366
+ 9227 9190
+ 2853 9368
= 9369 2858
+ 9227 1
+ 1 9227
= 9371 9372
spec 15 9210 1775
spec 9373 9185 9374
refl 9367
law 9376
subst 9370 9366 9211 9375 9377
+ 9227 2858
+ 2853 9371
= 9379 9380
* 433 930
+ 9382 8
+ 9382 1
+ 5 9384
= 9383 9385
all 9386
spec 34 9210 1775
spec 9387 2846 9388
spec 9381 9185 9389
subst 9365 9367 9212 9378 9390
refl 9361
law 9392
subst 9364 9360 9212 9391 9393
+ 9227 9235
+ 9225 9371
= 9395 9396
spec 9387 64 9388
spec 9397 9353 9398
subst 9359 9361 9213 9394 9399
* 5828 1
+ 9185 9401
+ 9210 9402
+ 9227 9200
= 9404 9371
= 9200 1
+ 64 2846
+ 9185 9407
+ 9225 2853
+ 9190 9409
= 9410 1
+ 9185 2846
+ 64 9412
+ 9190 2853
+ 9225 9414
= 9415 9235
= 9238 9306
spec 15 9185 1775
spec 9417 2846 9418
refl 9413
law 9420
subst 9416 9412 9353 9419 9421
+ 9190 9235
= 9423 9253
spec 9245 64 9246
spec 9424 2846 9425
subst 9411 9413 9354 9422 9426
= 9200 9238
= 9199 1
* 5573 1
* 9219 5
= 9431 1
+ 59 565
+ 69 729
= 9434 1
+ 64 565
+ 9225 729
= 9437 9235
refl 9436
law 9439
subst 9438 565 2846 2898 9440
= 9434 2902
refl 9433
law 9443
subst 9442 59 64 9310 9444
subst 9435 9436 9407 9441 9445
spec 9328 1 9334
subst 9432 9433 9407 9446 9447
= 9199 64
refl 9401
law 9450
subst 9449 5828 5573 9346 9451
subst 9429 9430 9407 9448 9452
refl 9402
law 9454
subst 9428 9401 9407 9453 9455
subst 9406 9408 9354 9427 9456
refl 9403
law 9458
subst 9405 9402 9354 9457 9459
+ 1 9200
= 9201 9461
+ 9173 9402
refl 9463
law 9464
subst 9462 9173 9210 9282 9465
subst 9209 9403 9355 9460 9466
subst 9209 9355 9213 9400 9467
subst 9209 9213 9214 9352 9468
subst 9203 112 17 9208 9469
subst 9193 5828 126 9198 9470
mp 9188 9189 9471
intro 9472
mp 9184 1775 9473
intro 9474
gen 9475
mp 115 1775 9476
intro 9477
dne 9478
mp 9178 1775 9479
intro 9480
gen 9481
mp 130 1775 9482
intro 9483
dne 9484
intro 9485
intro 9486
gen 9487
gen 9488
gen 9489
gen 9490
mp 157 9172 9491
intro 9492
+ 2807 1
= 9494 132
imp 9495 83
all 9496
imp 9497 83
+ 2817 1
= 9499 2807
imp 9500 83
all 9501
imp 9502 83
+ 2807 8
= 9504 132
spec 9501 8 1775
+ 2817 18
= 9507 2934
= 9507 5841
= 9507 1
+ 5 2999
+ 1 9511
+ 5828 112
+ 5840 2884
= 1 9514
= 9514 1
+ 5573 2934
+ 9219 5566
= 9518 1
+ 1 2999
+ 5 9520
spec 32 2999 9115
+ 433 2934
+ 5 9523
+ 728 5566
+ 17 9525
= 9526 25
= 9525 1
+ 1 2807
+ 5 2817
= 9530 8
spec 5292 111 5293
refl 9529
law 9533
subst 9531 2807 2999 9532 9534
+ 930 8
+ 5 5421
= 9536 9537
all 9538
spec 34 433 1775
spec 9539 1 9540
spec 5177 111 9541
subst 9528 9529 9520 9535 9542
refl 9524
law 9544
subst 9527 9523 9520 9543 9545
+ 9219 1
+ 17 5175
= 9547 9548
spec 9125 433 9126
spec 9549 2934 9550
subst 9519 9524 9521 9546 9551
subst 9519 9521 9512 9522 9552
+ 5573 112
+ 9219 2884
= 9555 9547
refl 9554
law 9557
subst 9556 112 2934 8715 9558
+ 1 2884
= 9514 9560
refl 9513
law 9562
subst 9561 5828 5573 9346 9563
subst 9516 9554 9517 9559 9564
subst 9516 9517 9512 9553 9565
subst 9515 9513 9512 9566 9563
+ 2999 13
+ 6176 5658
= 9569 1
+ 1 5573
+ 111 9571
+ 5 9219
+ 126 9573
= 9574 1
+ 111 5573
+ 1 9576
+ 126 9219
+ 5 9578
= 9579 8
+ 126 25
= 9581 9122
spec 8725 5 8726
spec 9582 433 9583
refl 9577
law 9585
subst 9580 9576 9511 9584 9586
spec 8725 1 8726
spec 2864 5573 9588
subst 9575 9577 9512 9587 9589
+ 433 13
+ 111 9591
+ 728 5658
+ 126 9593
= 9594 127
= 9593 1
+ 1 5828
+ 5 5840
= 9598 8
refl 9597
law 9600
subst 9599 5828 5573 9346 9601
spec 5177 5 9541
subst 9596 9597 9571 9602 9603
refl 9592
law 9605
subst 9595 9591 9571 9604 9606
+ 6176 1
+ 126 5175
= 9608 9609
= 8155 8722
all 9611
spec 23 111 1775
spec 9612 433 9613
spec 9610 13 9614
subst 9570 9592 9572 9607 9615
subst 9570 9572 9512 9590 9616
+ 2999 8
+ 6176 18
= 9619 9608
refl 9618
law 9621
subst 9620 8 13 8110 9622
+ 1 18
= 9507 9624
refl 9504
law 9626
subst 9625 2807 2999 9532 9627
subst 9510 9618 9568 9623 9628
subst 9510 9568 9512 9617 9629
subst 9510 9512 9513 9567 9630
subst 9509 112 17 9208 9631
subst 9508 5828 126 9198 9632
mp 9505 9506 9633
intro 9634
mp 9503 1775 9635
intro 9636
gen 9637
mp 115 1775 9638
intro 9639
dne 9640
mp 9498 1775 9641
intro 9642
gen 9643
mp 130 1775 9644
intro 9645
dne 9646
intro 9647
intro 9648
gen 9649
gen 9650
gen 9651
gen 9652
mp 144 9493 9653
intro 9654
= 2862 17
spec 6382 8 1775
+ 433 18
= 9658 1
= 9658 13
= 1 2564
refl 2884
law 9662
subst 9661 2884 111 1775 9663
refl 111
law 9665
subst 3327 111 2884 9664 9666
+ 1 5566
+ 2564 5
= 1 9669
= 9669 1
+ 5708 5
= 9672 1
+ 5 2874
spec 32 126 9115
+ 17 5828
= 9676 25
spec 2967 1 2968
refl 2863
law 9679
subst 9677 127 2874 9678 9680
+ 17 2965
= 5709 9682
spec 9125 126 9126
spec 9683 1 9684
subst 9673 2863 9674 9681 9685
subst 9673 9674 9668 9675 9686
= 9669 13
spec 2967 5 2968
refl 2885
law 9690
subst 9688 2884 5566 9689 9691
subst 9671 9146 9668 9687 9692
subst 9670 2885 9668 9693 9691
+ 126 13
+ 433 5658
= 9696 1
+ 5 2564
= 9698 8
refl 9560
law 9700
subst 9699 2884 5566 9689 9701
spec 5178 1 5179
spec 8724 5 9703
subst 9697 9560 9668 9702 9704
= 9658 2965
refl 2862
law 9707
subst 9706 8 13 8110 9708
subst 9659 9695 9668 9705 9709
subst 9659 9668 2885 9694 9710
subst 9660 2884 111 9667 9711
subst 9659 112 17 9208 9712
mp 9656 9657 9713
intro 9714
mp 6384 1775 9715
intro 9716
gen 9717
mp 115 1775 9718
intro 9719
dne 9720
mp 5751 1775 9721
intro 9722
gen 9723
mp 115 1775 9724
intro 9725
dne 9726
intro 9727
intro 9728
gen 9729
gen 9730
gen 9731
mp 125 9655 9732
intro 9733
= 6036 1
spec 105 0 1775
= 5009 1
subst 9737 5 1 1775 6039
mp 9735 9736 9738
intro 9739
intro 9740
gen 9741
gen 9742
mp 110 9734 9743
intro 9744
= 8587 192
spec 99 51 1775
= 1 6
subst 9748 192 218 8660 8896
subst 8648 218 192 9749 8644
mp 9746 9747 9750
intro 9751
gen 9752
mp 102 9745 9753
intro 9754
spec 94 1 1775
mp 3 9756 6756
intro 9757
gen 9758
mp 97 9755 9759
intro 9760
= 3565 1
spec 89 0 1775
mp 9762 9763 8652
intro 9764
gen 9765
mp 92 9761 9766
intro 9767
* 1 0
= 9769 0
spec 84 0 1775
mul0 1
law 9772
mp 9770 9771 9773
intro 9774
gen 9775
mp 87 9768 9776
intro 9777
* 596 5
= 9779 1
* 1 18
* 5 596
= 9782 1
+ 6122 64
+ 9185 9225
= 9785 1
+ 70 64
+ 147 9225
= 9788 6258
spec 66 1 1775
spec 65 5 9790
refl 9787
law 9792
subst 9789 64 59 9791 9793
+ 1 9225
= 9785 9795
spec 65 17 9790
refl 9784
law 9798
subst 9796 6122 70 9797 9799
subst 9786 9787 77 9794 9800
* 5 112
+ 9185 59
= 9802 9803
spec 74 1 1775
spec 73 17 9805
spec 9804 5 9806
subst 9783 9784 77 9801 9807
* 596 1
* 1 596
= 9809 9810
spec 66 18 1775
spec 9811 1 9812
subst 9780 9781 77 9808 9813
gen 9814
gen 9815
gen 9816
mp 81 9778 9817
intro 9818
* 17 8919
* 17 192
+ 69 9821
= 9820 9822
imp 72 9823
all 9824
* 5 3565
+ 59 4298
= 9826 9827
ind 72
* 17 6036
= 9830 1
= 69 1
+ 59 0
+ 69 0
= 9834 367
= 1 4302
refl 4298
law 9837
subst 9836 4298 0 4307 9838
refl 9833
law 9840
subst 9835 0 4298 9839 9841
= 1 9834
add0 59
law 9844
subst 9843 9833 59 9845 9841
subst 9832 9833 9827 9842 9846
= 9830 70
refl 9826
law 9849
subst 9848 3565 1 8652 9850
subst 9831 59 9827 9847 9851
mp 9828 9829 9852
* 111 8933
= 9854 1
* 17 9
s 18
* 111 9857
= 9858 1
+ 68 17
* 111 18
+ 9861 111
= 9862 1
+ 71 17
+ 392 147
+ 9865 111
= 9866 1
+ 70 17
+ 69 9868
+ 147 111
+ 392 9870
= 9871 393
* 111 6
= 1 9873
mulS 17 1
law 9875
refl 9821
law 9877
subst 9874 9821 9868 9876 9878
refl 9869
law 9880
subst 9872 9868 9821 9879 9881
+ 9865 1
+ 392 6258
= 9883 9884
+ 6802 1
+ 459 8
= 9886 9887
all 9888
spec 23 69 1775
spec 9889 70 9890
spec 9885 17 9891
subst 9867 9869 9822 9882 9892
= 9862 2934
refl 9860
law 9895
subst 9894 68 71 1775 9896
subst 9863 9864 9822 9893 9897
mulS 17 8
law 9899
subst 9859 9860 9822 9898 9900
= 9854 275
addS 5 1
law 9903
refl 9820
law 9905
subst 9902 8919 9 9904 9906
subst 9855 9856 9822 9901 9907
intro 9908
gen 9909
mp 9825 9853 9910
gen 9911
gen 9912
mp 75 9819 9913
intro 9914
* 5 192
* 192 5
= 9916 9917
imp 65 9918
all 9919
= 9769 48
ind 65
= 4298 1
= 1 675
refl 48
law 9925
subst 9924 48 0 5013 9926
subst 9923 0 48 9927 9773
mp 9921 9922 9928
* 17 6
= 9930 1
+ 59 5
+ 69 17
= 9933 1
+ 64 5
* 6 17
= 1 9936
spec 62 1 1775
spec 61 5 9938
refl 9917
law 9940
subst 9937 9917 9935 9939 9941
= 9933 42
refl 9932
law 9944
subst 9943 59 64 1775 9945
subst 9934 9935 9917 9942 9946
mulS 5 1
law 9948
subst 9931 9932 9917 9947 9949
intro 9950
gen 9951
mp 9920 9929 9952
gen 9953
mp 67 9915 9954
intro 9955
* 6 192
+ 9916 192
= 9957 9958
imp 61 9959
all 9960
+ 9769 0
= 7758 9962
ind 61
= 7762 1
= 1 4299
add0 9769
law 9967
refl 9962
law 9969
subst 9966 9962 9769 9968 9970
= 1 4298
refl 9769
law 9973
subst 9972 9769 0 9773 9974
subst 3631 9769 9962 9971 9975
subst 9965 0 9962 9976 7766
mp 9963 9964 9977
* 167 6
= 9979 1
+ 6973 167
= 9981 1
+ 60 6
+ 69 5
+ 9984 167
= 9985 1
+ 60 5
s 9987
+ 9984 17
s 9989
= 9990 1
+ 9932 1
s 9992
+ 9933 5
s 9994
= 9995 1
+ 9932 192
+ 9933 6
= 9998 8921
= 1 9930
refl 9916
law 10001
subst 10000 9916 9932 9949 10002
refl 9997
law 10004
subst 9999 9932 9916 10003 10005
= 1 9998
addS 9932 1
law 10008
subst 10007 9997 9993 10009 10005
subst 9996 9997 9958 10006 10010
= 9990 192
+ 9984 1
+ 367 5
= 10013 10014
+ 6754 1
+ 393 5
= 10016 10017
all 10018
spec 29 59 1775
spec 10019 1 10020
spec 10015 5 10021
refl 9988
law 10023
subst 10012 9987 9992 10022 10024
subst 9991 9993 9958 10011 10025
addS 60 5
law 10027
subst 9986 9988 9958 10026 10028
= 9981 8925
subst 10030 58 60 1775 7897
subst 9982 9983 9958 10029 10031
mulS 6 1
law 10033
subst 9980 7895 9958 10032 10034
intro 10035
gen 10036
mp 9961 9978 10037
gen 10038
mp 63 9956 10039
intro 10040
* 51 192
= 10042 192
imp 56 10043
all 10044
* 51 0
= 10046 0
ind 56
mul0 51
law 10049
mp 10047 10048 10050
* 51 6
= 10052 1
+ 55 51
+ 8460 51
= 10055 1
+ 55 0
s 10057
+ 8460 0
s 10059
= 10060 1
s 55
s 8460
= 10063 192
refl 10062
law 10065
subst 10064 55 1 1775 10066
= 10060 192
add0 55
law 10069
refl 10058
law 10071
subst 10068 10057 55 10070 10072
subst 10061 10062 192 10067 10073
addS 55 0
law 10075
subst 10056 10058 192 10074 10076
mulS 51 1
law 10078
subst 10053 10054 192 10077 10079
intro 10080
gen 10081
mp 10045 10051 10082
mp 57 10041 10083
intro 10084
= 6350 1
+ 9769 1
+ 4298 5
= 10088 1
= 10088 13
refl 10087
law 10091
subst 10090 9769 0 9773 10092
subst 10089 2 1 6756 10093
mulS 1 0
law 10095
subst 10086 10087 1 10094 10096
gen 10097
mp 54 10085 10098
intro 10099
* 0 192
= 10101 0
imp 49 10102
all 10103
* 0 0
= 10105 0
ind 49
mul0 0
law 10108
mp 10106 10107 10109
* 0 6
= 10111 1
+ 48 0
+ 675 0
= 10114 1
add0 48
law 10116
subst 10115 48 0 1775 10117
mulS 0 1
law 10119
subst 10112 10113 0 10118 10120
intro 10121
gen 10122
mp 10104 10110 10123
mp 50 10100 10124
intro 10125
= 112 25
imp 10127 4335
= 127 8
imp 10129 4414
all 10130
spec 40 17 1775
spec 10131 5 10132
spec 10128 1 10133
= 623 1
spec 14 5 8643
subst 10135 13 8 10136 1775
subst 5926 42 8 10137 5222
mp 36 10134 10138
intro 10139
gen 10140
gen 10141
gen 10142
mp 47 10126 10143
intro 10144
+ 17 192
= 10146 8919
imp 10147 37
imp 38 10148
all 10149
= 6036 3565
imp 10151 103
ind 38
subst 9737 3565 1 8652 1775
subst 475 6036 1 10154 6042
intro 10155
mp 10152 10153 10156
= 8998 9
inj 25 8
law 10159
+ 111 6
= 10161 1
subst 10162 8919 9 9904 1775
= 1 10161
addS 17 1
law 10165
refl 10146
law 10167
subst 10164 10146 8998 10166 10168
subst 9001 10146 9 10163 10169
mp 10158 10160 10170
mp 36 1775 10171
intro 10172
intro 10173
gen 10174
mp 10150 10157 10175
gen 10176
gen 10177
mp 41 10145 10178
intro 10179
+ 111 18
= 10181 1
+ 596 5
= 10183 1
+ 5658 1
+ 17 112
= 613 10186
spec 9125 17 9126
spec 10187 1 10188
= 10183 13
refl 19
law 10191
subst 10190 18 5658 5668 10192
subst 10184 10185 31 10189 10193
= 1 10183
+ 596 1
+ 111 25
= 10196 10197
spec 2887 5 2888
spec 10198 1 10199
subst 10195 19 20 10200 10192
subst 10182 19 31 10194 10201
gen 10202
gen 10203
gen 10204
mp 35 10180 10205
intro 10206
+ 17 13
+ 134 17
= 1 10209
spec 2887 1 2888
spec 9124 5 10211
refl 26
law 10213
subst 10210 26 10208 10212 10214
= 10181 112
refl 20
law 10217
subst 10216 8 13 8110 10218
subst 10182 10208 26 10215 10219
subst 10184 20 26 10220 10200
gen 10221
gen 10222
gen 10223
mp 30 10207 10224
intro 10225
+ 18 192
+ 17 8919
= 10227 10228
imp 21 10229
all 10230
+ 8 0
+ 5 3565
= 10232 10233
ind 21
+ 18 0
= 10236 1
= 18 25
= 1 6036
refl 3565
law 10240
subst 10239 3565 1 8652 10241
subst 10238 1 3565 10242 6044
add0 8
law 10244
subst 10237 8 10233 10243 10245
mp 10234 10235 10246
+ 596 6
= 10248 1
s 19
s 10183
= 10251 1
s 20
s 10181
= 10254 1
+ 17 9
+ 111 9857
= 10257 112
= 1 8933
subst 10259 8919 9 9904 8975
refl 10256
law 10261
subst 10258 9 8919 10260 10262
= 1 10257
addS 17 8
law 10265
subst 10264 10256 10253 10266 10262
subst 10255 10256 10228 10263 10267
= 10251 192
refl 10250
law 10270
subst 10269 19 20 1775 10271
subst 10252 10253 10228 10268 10272
addS 18 1
law 10274
subst 10249 10250 10228 10273 10275
intro 10276
gen 10277
mp 10231 10247 10278
gen 10279
gen 10280
mp 24 10226 10281
intro 10282
+ 192 5
= 8919 10284
imp 14 10285
all 10286
= 3565 2
ind 14
= 1 8145
refl 2
law 10291
subst 10290 2 1 6756 10292
subst 9735 1 2 10293 8652
mp 10288 10289 10294
= 9857 1
s 13
+ 6 17
= 1 10298
spec 11 1 1775
spec 10 5 10300
refl 10284
law 10302
subst 10299 10284 10297 10301 10303
= 9857 192
refl 9
law 10306
subst 10305 8 13 1775 10307
subst 10296 10297 10284 10304 10308
subst 8934 9 10284 10309 9904
intro 10310
gen 10311
mp 10287 10295 10312
gen 10313
mp 16 10283 10314
intro 10315
+ 6 192
s 8919
= 10317 10318
imp 10 10319
all 10320
+ 192 0
= 10322 8649
ind 10
+ 6 0
= 10325 1
subst 8874 1 3565 10242 8896
add0 192
law 10328
subst 10326 192 8649 10327 10329
mp 10323 10324 10330
+ 167 6
= 10332 1
s 7
s 8935
= 10335 1
s 9
s 9857
= 10338 192
refl 10337
law 10340
subst 10339 9 8919 10260 10341
= 10335 192
refl 10334
law 10344
subst 10343 7 9 1775 10345
subst 10336 10337 10318 10342 10346
addS 6 1
law 10348
subst 10333 10334 10318 10347 10349
intro 10350
gen 10351
mp 10321 10331 10352
gen 10353
mp 12 10316 10354
intro 10355
+ 0 192
= 10357 192
imp 3 10358
all 10359
= 2418 0
ind 3
mp 10361 10362 2423
+ 0 6
= 10364 1
s 2
s 8145
= 10367 192
refl 10366
law 10369
subst 10368 2 1 1775 10370
addS 0 1
law 10372
subst 10365 10366 192 10371 10373
intro 10374
gen 10375
mp 10360 10363 10376
mp 4 10356 10377"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → (n11 = n12)) → (((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → False) → (n11 = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((n7 = (n10 + n10)) → False)) → False) → False) → (n8 = n9)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n6))) → False)) → False) → (((∀ n15 : Nat, ((n5 = ((n15 * (Nat.succ ((Nat.succ n13) * n6))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n2))) → False)) → False) → (((∀ n17 : Nat, ((n1 = ((n17 * (Nat.succ ((Nat.succ n13) * n2))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n4))) → False)) → False) → (((∀ n17 : Nat, ((n3 = ((n17 * (Nat.succ ((Nat.succ n13) * n4))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → (n14 = n15)) → (((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → False) → (n14 = n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n8))) → False)) → False) → (((∀ n15 : Nat, ((n7 = ((n15 * (Nat.succ ((Nat.succ n13) * n8))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n4))) → False)) → False) → (((∀ n17 : Nat, ((n3 = ((n17 * (Nat.succ ((Nat.succ n13) * n4))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n2))) → False)) → False) → (((∀ n17 : Nat, ((n1 = ((n17 * (Nat.succ ((Nat.succ n13) * n2))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → (n14 = n15)) → (((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → False) → (n14 = n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n13 : Nat, ((n1 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n13 : Nat, ((n5 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n13 : Nat, ((n7 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + n12)) → False)) → False) → False)) → False) → ((((Nat.succ (Nat.succ 0)) * n9) = (((Nat.succ (Nat.succ 0)) * n10) + n0)) → ((((Nat.succ (Nat.succ 0)) * n11) + n0) = ((Nat.succ (Nat.succ 0)) * n12))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → (n11 = n12)) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → False) → (n11 = n13))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n10 : Nat, (n7 = (n10 + n10))) → False) → (n8 = n9)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n6)))) ∧ (∃ n15 : Nat, (n5 = ((n15 * (Nat.succ ((Nat.succ n13) * n6))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n2)))) ∧ (∃ n17 : Nat, (n1 = ((n17 * (Nat.succ ((Nat.succ n13) * n2))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n4)))) ∧ (∃ n17 : Nat, (n3 = ((n17 * (Nat.succ ((Nat.succ n13) * n4))) + n16)))) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → (n14 = n15)) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → False) → (n14 = n16))))))))))) → ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n8)))) ∧ (∃ n15 : Nat, (n7 = ((n15 * (Nat.succ ((Nat.succ n13) * n8))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n4)))) ∧ (∃ n17 : Nat, (n3 = ((n17 * (Nat.succ ((Nat.succ n13) * n4))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n2)))) ∧ (∃ n17 : Nat, (n1 = ((n17 * (Nat.succ ((Nat.succ n13) * n2))) + n16)))) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → (n14 = n15)) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → False) → (n14 = n16))))))))))) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n13 : Nat, (n1 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n13 : Nat, (n5 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n13 : Nat, (n7 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + n12)))) → ((((Nat.succ (Nat.succ 0)) * n9) = (((Nat.succ (Nat.succ 0)) * n10) + n0)) → ((((Nat.succ (Nat.succ 0)) * n11) + n0) = ((Nat.succ (Nat.succ 0)) * n12))))))))))))))))))))))) :=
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
