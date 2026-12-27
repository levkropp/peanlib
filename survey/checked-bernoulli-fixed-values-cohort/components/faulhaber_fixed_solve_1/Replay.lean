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
v n3
* 1 2
+ 0 3
s 1
v n2
* 5 6
+ 4 7
v n1
* 1 9
+ 0 10
v n0
* 5 12
+ 11 13
v n4
* 5 15
+ 14 16
= 8 17
+ 9 15
= 2 19
+ 13 15
= 7 21
imp 20 22
imp 18 23
all 24
all 25
all 26
all 27
all 28"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
s 51
v n3
* 79 80
= 81 1
* 79 17
v n4
* 0 84
+ 83 85
* 79 1
+ 87 84
v n5
* 0 89
+ 81 90
= 91 1
* 51 84
+ 87 93
* 79 5
* 51 89
+ 95 96
= 97 1
+ 1 84
+ 1 99
+ 95 89
= 1 101
= 101 1
+ 1 1
+ 104 84
+ 5 5
+ 106 1
+ 5 8
= 107 108
hyp
spec 23 1 110
spec 22 1 111
spec 109 84 112
+ 1 89
= 101 114
= 95 1
+ 51 51
* 117 1
* 117 5
= 119 1
+ 52 52
* 51 5
+ 122 122
= 123 1
+ 1 52
+ 5 122
= 126 8
spec 53 1 110
refl 125
law 129
subst 127 52 1 128 130
+ 1 122
= 123 132
refl 121
law 134
subst 133 52 1 128 135
subst 124 125 104 131 136
= 118 121
+ 51 5
* 139 1
+ 52 56
= 140 141
all 142
spec 77 51 110
spec 143 51 144
spec 138 1 145
subst 120 121 104 137 146
= 95 61
= 1 117
= 117 1
+ 51 0
s 151
s 1
= 152 153
add0 51
law 155
refl 152
law 157
subst 154 151 51 156 158
addS 51 0
law 160
subst 150 152 79 159 161
refl 117
law 163
subst 149 117 79 162 164
refl 87
law 166
subst 148 79 117 165 167
subst 116 118 104 147 168
refl 88
law 170
subst 115 87 104 169 171
subst 103 105 100 113 172
subst 102 88 100 173 171
+ 104 93
+ 106 96
= 176 107
spec 53 84 110
refl 175
law 179
subst 177 93 84 178 180
+ 1 96
= 97 182
refl 94
law 184
subst 183 87 104 169 185
subst 98 175 105 181 186
subst 98 105 100 113 187
subst 98 100 88 174 188
+ 0 122
+ 190 93
+ 191 86
+ 191 94
= 192 193
+ 1 91
+ 1 97
= 195 196
= 91 97
imp 197 198
* 79 84
v n6
* 0 201
+ 200 202
+ 1 203
= 204 13
= 203 5
imp 205 206
all 207
spec 46 86 110
spec 208 94 209
spec 199 191 210
* 51 17
+ 0 212
+ 213 96
+ 214 91
= 215 1
* 51 80
+ 0 217
+ 218 83
+ 0 93
+ 220 81
= 221 1
* 51 219
* 51 221
= 224 1
+ 190 87
+ 226 200
* 51 227
+ 213 95
* 79 89
+ 229 230
* 51 231
= 232 1
+ 84 84
+ 5 234
+ 1 235
+ 1 236
+ 214 97
= 1 238
= 238 1
+ 5 84
+ 241 100
+ 17 89
+ 5 89
+ 5 244
+ 243 245
= 246 1
+ 1 234
+ 1 248
+ 5 249
+ 89 89
+ 5 251
+ 5 252
+ 17 253
= 254 1
+ 5 248
+ 1 256
+ 17 252
+ 5 258
= 259 8
+ 80 8
+ 80 1
+ 5 262
= 261 263
all 264
spec 34 5 110
spec 265 1 266
spec 32 234 267
refl 257
law 269
subst 260 256 236 268 270
spec 32 248 267
subst 255 257 237 271 272
+ 84 100
+ 5 274
+ 89 245
+ 17 276
= 277 25
= 276 1
+ 84 99
+ 1 280
+ 89 244
+ 5 282
= 283 8
+ 89 8
+ 89 1
+ 5 286
= 285 287
+ 201 8
+ 201 1
+ 5 290
= 289 291
all 292
spec 34 84 110
spec 293 1 294
spec 288 84 295
refl 281
law 297
subst 284 280 248 296 298
spec 288 99 295
subst 279 281 249 299 300
refl 275
law 302
subst 278 274 249 301 303
+ 243 1
+ 17 286
= 305 306
+ 80 5
+ 308 1
= 309 261
all 310
spec 23 5 110
spec 311 84 312
spec 307 100 313
subst 247 275 250 304 314
subst 247 250 237 273 315
+ 241 94
+ 243 97
= 318 305
refl 317
law 320
subst 319 94 100 188 321
= 238 196
= 214 1
+ 5 93
+ 17 96
= 326 25
refl 325
law 328
subst 327 93 84 178 329
= 214 182
= 213 1
+ 0 5
spec 3 5 110
= 213 2
spec 53 5 110
refl 190
law 337
subst 335 122 5 336 338
subst 332 333 5 334 339
refl 191
law 341
subst 331 190 5 340 342
subst 324 325 241 330 343
refl 193
law 345
subst 323 191 241 344 346
subst 240 317 242 322 347
subst 240 242 237 316 348
subst 239 193 237 349 346
* 51 237
+ 17 251
+ 5 352
+ 5 353
* 51 354
= 355 1
* 51 236
+ 52 357
* 51 353
+ 122 359
= 360 1
+ 1 357
+ 5 359
= 363 8
= 359 1
* 51 235
+ 52 366
* 51 352
+ 122 368
= 369 1
+ 1 366
+ 5 368
= 372 8
= 368 1
* 51 234
+ 122 375
* 51 251
+ 212 377
= 378 1
+ 5 375
+ 17 377
= 381 25
= 377 1
+ 93 93
+ 96 96
= 385 1
+ 84 93
+ 89 96
= 388 286
refl 387
law 390
subst 389 93 84 178 391
= 385 182
refl 384
law 394
subst 393 93 84 178 395
subst 386 387 234 392 396
* 51 286
+ 96 52
= 398 399
* 51 8
+ 122 52
= 401 402
all 403
spec 71 51 110
spec 404 84 405
spec 400 84 406
subst 383 384 234 397 407
refl 380
law 409
subst 382 375 234 408 410
+ 1 377
= 378 412
refl 376
law 414
subst 413 122 5 336 415
subst 379 380 235 411 416
* 51 25
+ 212 52
= 418 419
spec 404 5 405
spec 420 234 421
subst 374 376 235 417 422
refl 371
law 424
subst 373 366 235 423 425
+ 1 368
= 369 427
refl 367
law 429
subst 428 52 1 128 430
subst 370 371 236 426 431
spec 404 1 405
spec 403 235 433
subst 365 367 236 432 434
refl 362
law 436
subst 364 357 236 435 437
+ 1 359
= 360 439
refl 358
law 441
subst 440 52 1 128 442
subst 361 362 237 438 443
spec 403 236 433
subst 356 358 237 444 445
= 232 52
= 231 1
+ 1 13
+ 449 234
+ 5 17
+ 5 451
+ 452 251
= 453 1
+ 13 234
+ 1 455
+ 451 251
+ 5 457
= 458 8
+ 451 1
= 460 31
spec 22 5 111
spec 461 234 462
refl 456
law 464
subst 459 455 236 463 465
+ 452 1
+ 5 460
= 467 468
spec 22 13 111
spec 469 234 470
subst 454 456 237 466 471
+ 449 200
+ 452 230
= 474 467
= 230 1
* 117 84
* 117 89
= 478 1
spec 138 84 145
subst 479 384 234 397 480
* 1 89
= 230 482
refl 200
law 484
subst 483 79 117 165 485
subst 476 477 234 481 486
refl 473
law 488
subst 475 200 234 487 489
+ 1 230
= 231 491
= 229 1
+ 5 104
+ 17 106
= 495 1
+ 1 8
+ 5 18
= 498 8
= 25 42
spec 15 5 110
spec 500 1 501
refl 497
law 503
subst 499 8 13 502 504
spec 32 1 267
subst 496 497 449 505 506
+ 5 87
+ 17 95
= 509 25
refl 508
law 511
subst 510 87 104 169 512
+ 1 95
= 229 514
refl 226
law 516
subst 515 190 5 340 517
subst 493 508 494 513 518
subst 493 494 449 507 519
refl 227
law 521
subst 492 226 449 520 522
subst 448 473 450 490 523
subst 448 450 237 472 524
refl 228
law 526
subst 447 227 237 525 527
subst 233 351 237 446 528
subst 233 237 193 350 529
= 224 52
refl 223
law 532
subst 531 219 227 110 533
subst 225 228 193 530 534
+ 17 80
+ 17 536
= 1 224
* 51 537
+ 80 84
+ 80 540
* 51 541
= 542 1
* 51 536
+ 212 544
* 51 540
+ 217 546
= 547 1
+ 17 544
+ 80 546
= 550 262
= 546 1
+ 212 217
+ 217 93
= 554 1
+ 17 217
+ 80 93
= 557 262
spec 53 80 110
refl 556
law 560
subst 558 217 80 559 561
+ 1 93
= 554 563
spec 53 17 110
refl 553
law 566
subst 564 212 17 565 567
subst 555 556 536 562 568
* 51 262
+ 217 52
= 570 571
spec 404 17 405
spec 572 80 573
subst 552 553 536 569 574
refl 549
law 576
subst 551 544 536 575 577
+ 1 546
= 547 579
refl 545
law 581
subst 580 212 17 565 582
subst 548 549 537 578 583
spec 572 536 573
subst 543 545 537 584 585
+ 17 17
+ 80 587
+ 80 80
+ 84 589
= 590 1
+ 80 17
+ 17 592
+ 84 80
+ 80 594
= 595 262
+ 84 1
= 597 99
spec 15 80 110
spec 598 17 599
refl 593
law 601
subst 596 592 536 600 602
+ 84 262
+ 80 597
= 604 605
all 288
spec 34 80 110
spec 607 17 608
spec 606 17 609
subst 591 593 537 603 610
+ 80 83
+ 84 81
= 613 597
* 117 17
* 117 80
= 616 1
+ 212 212
+ 217 217
= 619 1
+ 17 212
+ 80 217
= 622 262
refl 621
law 624
subst 623 212 17 565 625
+ 1 217
= 619 627
refl 618
law 629
subst 628 212 17 565 630
subst 620 621 587 626 631
spec 138 17 145
subst 617 618 587 632 633
* 1 80
= 81 635
refl 83
law 637
subst 636 79 117 165 638
subst 82 615 587 634 639
refl 612
law 641
subst 614 83 587 640 642
+ 1 81
= 221 644
= 220 1
+ 0 80
spec 3 80 110
= 220 2
refl 218
law 650
subst 649 217 80 559 651
subst 646 647 80 648 652
refl 219
law 654
subst 645 218 80 653 655
subst 222 612 588 643 656
subst 222 588 537 611 657
subst 531 219 537 658 533
subst 225 539 537 586 659
subst 538 223 537 660 533
subst 222 537 223 661 658
subst 222 223 193 535 662
+ 0 52
+ 664 81
= 215 665
= 1 84
refl 80
law 668
subst 667 80 241 110 669
+ 17 84
+ 17 671
+ 5 672
* 51 241
+ 0 674
+ 675 83
* 51 243
+ 0 677
+ 678 81
= 1 679
= 679 1
+ 241 587
+ 243 589
= 683 1
+ 84 587
+ 5 685
+ 89 589
+ 17 687
= 688 25
= 687 1
+ 84 17
+ 17 691
+ 89 80
+ 80 693
= 694 262
= 286 114
spec 15 84 110
spec 696 17 697
refl 692
law 699
subst 695 691 671 698 700
+ 89 262
+ 80 286
= 702 703
spec 293 17 294
spec 704 17 705
subst 690 692 672 701 706
refl 686
law 708
subst 689 685 672 707 709
spec 307 587 313
subst 684 686 673 710 711
+ 241 83
+ 243 81
= 714 305
refl 713
law 716
subst 715 83 587 640 717
= 679 644
= 678 1
+ 0 241
spec 3 241 110
= 678 2
= 677 1
+ 122 93
+ 212 96
= 726 1
= 726 182
refl 725
law 729
subst 728 122 5 336 730
subst 727 325 241 330 731
spec 420 84 421
subst 724 725 241 732 733
refl 675
law 735
subst 723 674 241 734 736
subst 720 721 241 722 737
refl 676
law 739
subst 719 675 241 738 740
subst 681 713 682 718 741
subst 681 682 673 712 742
subst 680 676 673 743 740
+ 241 86
+ 243 91
= 746 305
+ 587 0
add0 587
law 749
+ 587 85
+ 589 90
+ 589 1
= 752 753
spec 49 84 110
refl 751
law 756
subst 754 85 0 755 757
+ 1 90
= 91 759
refl 86
law 761
subst 760 83 587 640 762
subst 92 751 748 758 763
subst 92 748 587 750 764
refl 745
law 766
subst 747 86 587 765 767
= 215 195
refl 192
law 770
subst 769 191 241 344 771
subst 216 745 682 768 772
subst 216 682 673 712 773
subst 216 673 676 744 774
subst 666 241 80 670 775
subst 216 219 193 663 776
mp 194 211 777
subst 92 94 88 189 778
= 1 91
subst 780 86 587 765 762
subst 82 587 86 781 640
subst 82 86 88 779 782
intro 783
intro 784
gen 785
gen 786
gen 787
gen 788
gen 789
intro 790
* 592 5
= 792 1
* 1 18
* 5 592
= 795 1
* 1 17
+ 797 61
* 5 80
* 5 17
+ 799 800
= 801 1
+ 67 61
* 80 5
+ 804 800
+ 804 1
= 805 806
spec 63 1 110
spec 62 5 808
refl 803
law 810
subst 807 61 56 809 811
+ 1 800
= 801 813
spec 62 17 808
refl 798
law 816
subst 814 797 67 815 817
subst 802 803 74 812 818
* 5 262
+ 799 56
= 820 821
spec 71 1 110
spec 70 17 823
spec 822 5 824
subst 796 798 74 819 825
* 592 1
* 1 592
= 827 828
spec 63 18 110
spec 829 1 830
subst 793 794 74 826 831
gen 832
gen 833
gen 834
mp 78 791 835
intro 836
+ 5 153
* 17 838
* 17 153
+ 66 840
= 839 841
imp 69 842
all 843
+ 1 0
* 5 845
* 5 0
+ 56 847
= 846 848
ind 69
+ 5 0
* 17 851
= 852 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 856 857
* 17 0
= 1 859
mul0 5
law 861
refl 847
law 863
subst 860 847 0 862 864
refl 855
law 866
subst 858 0 847 865 867
= 1 856
add0 56
law 870
subst 869 855 56 871 867
subst 854 855 848 868 872
= 852 67
add0 1
law 875
refl 846
law 877
subst 874 845 1 876 878
subst 853 56 848 873 879
mp 849 850 880
+ 17 6
* 80 882
= 883 1
* 17 9
s 18
* 80 886
= 887 1
+ 65 17
* 80 18
+ 890 80
= 891 1
+ 68 17
* 80 17
+ 894 804
+ 895 80
= 896 1
+ 67 17
+ 66 898
+ 804 80
+ 894 900
+ 894 1
= 901 902
* 80 6
= 1 904
mulS 17 1
law 906
refl 840
law 908
subst 905 840 898 907 909
refl 899
law 911
subst 903 898 840 910 912
+ 895 1
+ 894 806
= 914 915
* 84 80
+ 917 5
+ 918 1
+ 917 8
= 919 920
all 921
spec 23 66 110
spec 922 67 923
spec 916 17 924
subst 897 899 841 913 925
+ 1 80
= 891 927
refl 889
law 929
subst 928 65 68 110 930
subst 892 893 841 926 931
mulS 17 8
law 933
subst 888 889 841 932 934
* 80 1
= 883 936
addS 5 1
law 938
refl 839
law 940
subst 937 838 9 939 941
subst 884 885 841 935 942
intro 943
gen 944
mp 844 881 945
gen 946
gen 947
mp 72 837 948
intro 949
* 5 153
* 153 5
= 951 952
imp 62 953
all 954
* 1 0
= 956 48
ind 62
= 847 1
* 0 5
= 1 960
spec 49 1 110
refl 48
law 963
subst 961 48 0 962 964
mul0 1
law 966
subst 959 0 48 965 967
mp 957 958 968
* 17 6
= 970 1
+ 56 5
+ 66 17
= 973 1
+ 61 5
* 6 17
= 1 976
spec 59 1 110
spec 58 5 978
refl 952
law 980
subst 977 952 975 979 981
= 973 42
refl 972
law 984
subst 983 56 61 110 985
subst 974 975 952 982 986
mulS 5 1
law 988
subst 971 972 952 987 989
intro 990
gen 991
mp 955 969 992
gen 993
mp 64 950 994
intro 995
* 6 153
+ 951 153
= 997 998
imp 58 999
all 1000
* 153 0
+ 956 0
= 1002 1003
ind 58
* 6 0
= 1006 1
= 0 1
+ 847 0
= 1 1009
add0 956
law 1011
refl 1003
law 1013
subst 1010 1003 956 1012 1014
= 1 847
refl 956
law 1017
subst 1016 956 0 967 1018
subst 1008 956 1003 1015 1019
mul0 153
law 1021
subst 1007 0 1003 1020 1022
mp 1004 1005 1023
s 17
* 1025 6
= 1026 1
+ 55 6
* 1025 5
+ 1029 1025
= 1030 1
+ 57 6
+ 66 5
+ 1033 1025
= 1034 1
+ 57 5
s 1036
+ 1033 17
s 1038
= 1039 1
+ 972 1
s 1041
+ 973 5
s 1043
= 1044 1
+ 972 153
+ 973 6
+ 1 6
= 1047 1048
= 1 970
refl 951
law 1051
subst 1050 951 972 989 1052
refl 1046
law 1054
subst 1049 972 951 1053 1055
= 1 1047
addS 972 1
law 1058
subst 1057 1046 1042 1059 1055
subst 1045 1046 998 1056 1060
= 1039 153
+ 1033 1
+ 857 5
= 1063 1064
+ 894 5
+ 1066 1
+ 902 5
= 1067 1068
all 1069
spec 29 56 110
spec 1070 1 1071
spec 1065 5 1072
refl 1037
law 1074
subst 1062 1036 1041 1073 1075
subst 1040 1042 998 1061 1076
addS 57 5
law 1078
subst 1035 1037 998 1077 1079
+ 1 1025
= 1030 1081
refl 1028
law 1083
subst 1082 55 57 110 1084
subst 1031 1032 998 1080 1085
mulS 6 1
law 1087
subst 1027 1028 998 1086 1088
intro 1089
gen 1090
mp 1001 1024 1091
gen 1092
mp 60 996 1093
intro 1094
* 51 153
= 1096 153
imp 53 1097
all 1098
* 51 0
= 1100 0
ind 53
mul0 51
law 1103
mp 1101 1102 1104
* 51 6
= 1106 1
+ 52 51
+ 122 51
= 1109 1
+ 52 0
s 1111
+ 122 0
s 1113
= 1114 1
s 52
s 122
= 1117 153
refl 1116
law 1119
subst 1118 52 1 110 1120
= 1114 153
add0 52
law 1123
refl 1112
law 1125
subst 1122 1111 52 1124 1126
subst 1115 1116 153 1121 1127
addS 52 0
law 1129
subst 1110 1112 153 1128 1130
mulS 51 1
law 1132
subst 1107 1108 153 1131 1133
intro 1134
gen 1135
mp 1099 1105 1136
mp 54 1095 1137
intro 1138
* 0 153
= 1140 0
imp 49 1141
all 1142
* 0 0
= 1144 0
ind 49
mul0 0
law 1147
mp 1145 1146 1148
* 0 6
= 1150 1
+ 48 0
+ 960 0
= 1153 1
add0 48
law 1155
subst 1154 48 0 110 1156
mulS 0 1
law 1158
subst 1151 1152 0 1157 1159
intro 1160
gen 1161
mp 1143 1149 1162
mp 50 1139 1163
intro 1164
= 262 25
= 80 17
imp 1166 1167
= 597 8
= 84 5
imp 1169 1170
all 1171
spec 40 17 110
spec 1172 5 1173
spec 1168 1 1174
= 308 1
+ 5 80
= 1177 1
spec 15 1 110
spec 14 5 1179
subst 1178 13 8 1180 110
= 262 927
spec 15 17 110
spec 1182 1 1183
subst 1176 42 8 1181 1184
mp 36 1175 1185
intro 1186
gen 1187
gen 1188
gen 1189
mp 47 1165 1190
intro 1191
+ 17 153
= 1193 838
imp 1194 37
imp 38 1195
all 1196
= 851 845
= 5 1
imp 1198 1199
ind 38
= 17 1
+ 17 0
= 1203 1
subst 1204 845 1 876 110
= 1 1203
add0 5
law 1207
refl 851
law 1209
subst 1206 851 5 1208 1210
subst 1202 851 1 1205 1211
intro 1212
mp 1200 1201 1213
s 25
= 1215 9
inj 25 8
law 1217
s 308
= 1219 1
+ 80 6
= 1221 1
subst 1222 838 9 939 110
= 1 1221
addS 17 1
law 1225
refl 1193
law 1227
subst 1224 1193 1215 1226 1228
subst 1220 1193 9 1223 1229
mp 1216 1218 1230
mp 36 110 1231
intro 1232
intro 1233
gen 1234
mp 1197 1214 1235
gen 1236
gen 1237
mp 41 1192 1238
intro 1239
+ 80 18
= 1241 1
+ 592 5
= 1243 1
+ 536 1
+ 17 262
= 1245 1246
spec 311 17 312
spec 1247 1 1248
= 1243 13
spec 1182 5 1183
refl 19
law 1252
subst 1250 18 451 1251 1253
subst 1244 460 31 1249 1254
= 1 1243
+ 592 1
+ 80 25
= 1257 1258
+ 84 5
+ 1260 1
+ 84 8
= 1261 1262
all 1263
spec 23 17 110
spec 1264 5 1265
spec 1259 1 1266
subst 1256 19 20 1267 1253
subst 1242 19 31 1255 1268
gen 1269
gen 1270
gen 1271
mp 35 1240 1272
intro 1273
+ 17 13
+ 308 17
= 1 1276
spec 1264 1 1265
spec 310 5 1278
refl 26
law 1280
subst 1277 26 1275 1279 1281
= 1241 262
refl 20
law 1284
subst 1283 8 13 502 1285
subst 1242 1275 26 1282 1286
subst 1244 20 26 1287 1267
gen 1288
gen 1289
gen 1290
mp 30 1274 1291
intro 1292
+ 18 153
+ 17 838
= 1294 1295
imp 21 1296
all 1297
+ 8 0
+ 5 845
= 1299 1300
ind 21
+ 18 0
= 1303 1
= 18 25
= 1 851
refl 845
law 1307
subst 1306 845 1 876 1308
refl 8
law 1310
subst 1305 1 845 1309 1311
add0 8
law 1313
subst 1304 8 1300 1312 1314
mp 1301 1302 1315
+ 592 6
= 1317 1
s 19
s 1243
= 1320 1
s 20
s 1241
= 1323 1
+ 17 9
+ 80 886
= 1326 262
= 1 882
refl 838
law 1329
subst 1328 838 9 939 1330
refl 1325
law 1332
subst 1327 9 838 1331 1333
= 1 1326
addS 17 8
law 1336
subst 1335 1325 1322 1337 1333
subst 1324 1325 1295 1334 1338
= 1320 153
refl 1319
law 1341
subst 1340 19 20 110 1342
subst 1321 1322 1295 1339 1343
addS 18 1
law 1345
subst 1318 1319 1295 1344 1346
intro 1347
gen 1348
mp 1298 1316 1349
gen 1350
gen 1351
mp 24 1293 1352
intro 1353
+ 153 5
= 838 1355
imp 14 1356
all 1357
= 845 2
ind 14
= 851 1
= 1 333
spec 3 1 110
refl 2
law 1364
subst 1362 2 1 1363 1365
subst 1361 1 2 1366 876
mp 1359 1360 1367
= 882 1
= 886 1
s 13
+ 6 17
= 1 1372
spec 11 1 110
spec 10 5 1374
refl 1355
law 1376
subst 1373 1355 1371 1375 1377
= 886 153
refl 9
law 1380
subst 1379 8 13 110 1381
subst 1370 1371 1355 1378 1382
subst 1369 9 1355 1383 939
intro 1384
gen 1385
mp 1358 1368 1386
gen 1387
mp 16 1354 1388
intro 1389
+ 6 153
s 838
= 1391 1392
imp 10 1393
all 1394
+ 153 0
s 845
= 1396 1397
ind 10
+ 6 0
= 1400 1
= 6 153
refl 153
law 1403
subst 1402 1 845 1309 1404
add0 153
law 1406
subst 1401 153 1397 1405 1407
mp 1398 1399 1408
+ 1025 6
= 1410 1
s 7
+ 1025 5
s 1413
= 1414 1
s 9
s 886
= 1417 153
refl 1416
law 1419
subst 1418 9 838 1331 1420
= 1414 153
refl 1412
law 1423
subst 1422 7 9 110 1424
subst 1415 1416 1392 1421 1425
addS 6 1
law 1427
subst 1411 1412 1392 1426 1428
intro 1429
gen 1430
mp 1395 1409 1431
gen 1432
mp 12 1390 1433
intro 1434
+ 0 153
= 1436 153
imp 3 1437
all 1438
+ 0 0
= 1440 0
ind 3
add0 0
law 1443
mp 1441 1442 1444
+ 0 6
= 1446 1
s 2
s 333
= 1449 153
refl 1448
law 1451
subst 1450 2 1 110 1452
addS 0 1
law 1454
subst 1447 1448 153 1453 1455
intro 1456
gen 1457
mp 1439 1445 1458
mp 4 1435 1459"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((0 + ((Nat.succ 0) * n1)) + ((Nat.succ (Nat.succ 0)) * n2)) = (((0 + ((Nat.succ 0) * n3)) + ((Nat.succ (Nat.succ 0)) * n4)) + ((Nat.succ (Nat.succ 0)) * n0))) → ((n1 = (n3 + n0)) → (((Nat.succ (Nat.succ 0)) * n2) = (((Nat.succ (Nat.succ 0)) * n4) + n0))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((0 + ((Nat.succ 0) * n1)) + ((Nat.succ (Nat.succ 0)) * n2)) = (((0 + ((Nat.succ 0) * n3)) + ((Nat.succ (Nat.succ 0)) * n4)) + ((Nat.succ (Nat.succ 0)) * n0))) → ((n1 = (n3 + n0)) → (((Nat.succ (Nat.succ 0)) * n2) = (((Nat.succ (Nat.succ 0)) * n4) + n0))))))))) :=
  exportedNegative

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
