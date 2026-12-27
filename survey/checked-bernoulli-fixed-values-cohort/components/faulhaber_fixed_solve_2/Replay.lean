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
v n5
* 1 2
+ 0 3
s 1
s 5
v n4
* 6 7
+ 4 8
v n3
* 6 10
+ 9 11
v n2
* 1 13
+ 0 14
v n1
* 6 16
+ 15 17
v n0
* 6 19
+ 18 20
v n6
* 6 22
+ 21 23
= 12 24
+ 13 22
= 2 26
* 5 7
* 5 16
+ 29 22
= 28 30
s 6
s 32
s 33
* 34 10
* 34 19
+ 36 22
= 35 37
imp 31 38
imp 27 39
imp 25 40
all 41
all 42
all 43
all 44
all 45
all 46
all 47"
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
s 79
s 80
s 81
s 82
v n4
* 83 84
= 85 1
v n3
* 83 87
v n6
* 0 89
+ 88 90
* 83 1
+ 92 89
v n7
* 0 94
+ 85 95
= 96 1
* 51 89
+ 92 98
* 83 5
* 51 94
+ 100 101
= 102 1
+ 1 89
+ 1 104
+ 1 105
+ 1 106
+ 1 107
+ 1 108
+ 100 94
= 1 110
= 110 1
+ 1 1
+ 1 113
+ 1 114
+ 1 115
+ 1 116
+ 117 89
+ 5 5
+ 5 119
+ 5 120
+ 5 121
+ 5 122
+ 123 94
= 124 1
+ 116 89
+ 1 126
+ 122 94
+ 5 128
= 129 8
= 128 1
+ 115 89
+ 1 132
+ 121 94
+ 5 134
= 135 8
= 134 1
+ 114 89
+ 1 138
+ 120 94
+ 5 140
= 141 8
= 140 1
+ 113 89
+ 1 144
+ 119 94
+ 5 146
= 147 8
+ 119 1
+ 5 8
= 149 150
hyp
spec 23 1 152
spec 22 1 153
spec 151 89 154
refl 145
law 156
subst 148 144 105 155 157
+ 120 1
+ 5 149
= 159 160
spec 22 113 153
spec 161 89 162
subst 143 145 106 158 163
refl 139
law 165
subst 142 138 106 164 166
+ 121 1
+ 5 159
= 168 169
spec 22 114 153
spec 170 89 171
subst 137 139 107 167 172
refl 133
law 174
subst 136 132 107 173 175
+ 122 1
+ 5 168
= 177 178
spec 22 115 153
spec 179 89 180
subst 131 133 108 176 181
refl 127
law 183
subst 130 126 108 182 184
+ 123 1
+ 5 177
= 186 187
spec 22 116 153
spec 188 89 189
subst 125 127 109 185 190
+ 1 94
= 110 192
= 100 1
+ 51 51
+ 51 195
+ 51 196
+ 51 197
+ 51 198
* 199 1
* 199 5
= 201 1
* 198 1
+ 52 203
* 51 5
* 198 5
+ 205 206
= 207 1
+ 1 203
+ 5 206
= 210 8
= 206 1
* 197 1
+ 52 213
* 197 5
+ 205 215
= 216 1
+ 1 213
+ 5 215
= 219 8
= 215 1
* 196 1
+ 52 222
* 196 5
+ 205 224
= 225 1
+ 1 222
+ 5 224
= 228 8
= 224 1
* 195 1
+ 52 231
* 195 5
+ 205 233
= 234 1
+ 1 231
+ 5 233
= 237 8
= 233 1
+ 52 52
+ 205 205
= 241 1
+ 1 52
+ 5 205
= 244 8
spec 53 1 152
refl 243
law 247
subst 245 52 1 246 248
+ 1 205
= 241 250
refl 240
law 252
subst 251 52 1 246 253
subst 242 243 113 249 254
= 231 240
+ 51 5
* 257 1
+ 52 56
= 258 259
all 260
spec 77 51 152
spec 261 51 262
spec 256 1 263
subst 239 240 113 255 264
refl 236
law 266
subst 238 231 113 265 267
+ 1 233
= 234 269
refl 232
law 271
subst 270 52 1 246 272
subst 235 236 114 268 273
= 222 232
spec 261 195 262
spec 275 1 276
subst 230 232 114 274 277
refl 227
law 279
subst 229 222 114 278 280
+ 1 224
= 225 282
refl 223
law 284
subst 283 52 1 246 285
subst 226 227 115 281 286
= 213 223
spec 261 196 262
spec 288 1 289
subst 221 223 115 287 290
refl 218
law 292
subst 220 213 115 291 293
+ 1 215
= 216 295
refl 214
law 297
subst 296 52 1 246 298
subst 217 218 116 294 299
= 203 214
spec 261 197 262
spec 301 1 302
subst 212 214 116 300 303
refl 209
law 305
subst 211 203 116 304 306
+ 1 206
= 207 308
refl 204
law 310
subst 309 52 1 246 311
subst 208 209 117 307 312
= 200 204
spec 261 198 262
spec 314 1 315
subst 202 204 117 313 316
= 100 61
= 83 1
+ 198 51
= 320 1
+ 197 51
+ 51 322
+ 51 1
= 323 324
= 322 1
+ 196 51
+ 51 327
= 328 324
= 327 1
+ 195 51
+ 51 331
= 332 324
+ 195 1
+ 51 324
= 334 335
+ 257 1
+ 51 8
= 337 338
all 339
spec 23 51 152
spec 340 51 341
spec 336 51 342
refl 332
law 344
subst 333 331 196 343 345
+ 196 1
+ 51 334
= 347 348
spec 340 195 341
spec 349 51 350
subst 330 332 197 346 351
refl 328
law 353
subst 329 327 197 352 354
+ 197 1
+ 51 347
= 356 357
spec 340 196 341
spec 358 51 359
subst 326 328 198 355 360
refl 323
law 362
subst 325 322 198 361 363
+ 198 1
+ 51 356
= 365 366
spec 340 197 341
spec 367 51 368
subst 321 323 199 364 369
s 198
= 1 320
+ 198 0
s 373
s 1
= 374 375
add0 198
law 377
refl 374
law 379
subst 376 373 198 378 380
addS 198 0
law 382
subst 321 374 371 381 383
refl 320
law 385
subst 372 320 371 384 386
= 83 375
= 82 1
s 197
= 1 322
+ 197 0
s 392
= 393 375
add0 197
law 395
refl 393
law 397
subst 394 392 197 396 398
addS 197 0
law 400
subst 326 393 390 399 401
refl 322
law 403
subst 391 322 390 402 404
= 82 375
= 81 1
s 196
= 1 327
+ 196 0
s 410
= 411 375
add0 196
law 413
refl 411
law 415
subst 412 410 196 414 416
addS 196 0
law 418
subst 330 411 408 417 419
refl 327
law 421
subst 409 327 408 420 422
= 81 375
= 80 1
s 195
= 1 331
= 331 1
+ 195 0
s 429
= 430 375
add0 195
law 432
refl 430
law 434
subst 431 429 195 433 435
addS 195 0
law 437
subst 428 430 426 436 438
refl 331
law 440
subst 427 331 426 439 441
= 80 375
= 1 195
= 195 1
+ 51 0
s 446
= 447 375
add0 51
law 449
refl 447
law 451
subst 448 446 51 450 452
addS 51 0
law 454
subst 445 447 79 453 455
refl 195
law 457
subst 444 195 79 456 458
refl 80
law 460
subst 443 79 195 459 461
subst 425 426 331 442 462
subst 425 331 196 343 463
refl 81
law 465
subst 424 80 196 464 466
subst 407 408 327 423 467
subst 407 327 197 352 468
refl 82
law 470
subst 406 81 197 469 471
subst 389 390 322 405 472
subst 389 322 198 361 473
refl 83
law 475
subst 388 82 198 474 476
subst 319 371 320 387 477
subst 319 320 199 370 478
refl 92
law 480
subst 318 83 199 479 481
subst 194 200 117 317 482
refl 93
law 484
subst 193 92 117 483 485
subst 112 118 109 191 486
subst 111 93 109 487 485
+ 117 98
+ 123 101
= 490 186
spec 53 89 152
refl 489
law 493
subst 491 98 89 492 494
+ 1 101
= 102 496
refl 99
law 498
subst 497 92 117 483 499
subst 103 489 118 495 500
subst 103 118 109 191 501
subst 103 109 93 488 502
* 79 17
+ 0 504
+ 505 100
* 82 89
+ 506 507
+ 508 91
+ 508 99
= 509 510
+ 1 96
+ 1 102
= 512 513
= 96 102
imp 514 515
v n5
* 83 517
v n8
* 0 519
+ 518 520
+ 1 521
= 522 13
= 521 5
imp 523 524
all 525
spec 46 91 152
spec 526 99 527
spec 516 508 528
* 79 87
+ 0 530
* 83 17
+ 531 532
* 82 94
+ 533 534
+ 535 96
= 536 1
* 79 517
+ 0 538
* 79 84
* 80 540
+ 539 541
+ 542 88
* 79 89
+ 0 544
* 80 538
+ 545 546
+ 547 85
= 548 1
* 51 517
+ 0 550
* 80 84
+ 551 552
* 80 87
+ 553 554
* 79 555
+ 0 98
* 80 517
+ 557 558
+ 559 552
* 79 560
= 561 1
* 51 17
+ 0 563
* 80 5
+ 564 565
* 80 1
+ 566 567
* 80 89
+ 568 569
* 79 570
* 51 87
+ 0 572
* 80 17
+ 573 574
+ 575 565
* 80 94
+ 576 577
* 79 578
= 579 1
+ 89 89
+ 89 581
+ 89 582
+ 89 583
+ 89 584
+ 17 585
+ 17 586
+ 5 587
+ 5 588
+ 5 589
+ 5 590
+ 5 591
+ 5 592
+ 1 593
+ 1 594
+ 1 595
+ 1 596
+ 1 597
+ 1 598
+ 535 102
= 1 600
= 600 1
+ 17 584
+ 17 603
+ 5 604
+ 5 605
+ 5 606
+ 5 607
+ 5 608
+ 5 609
+ 610 109
+ 94 94
+ 94 612
+ 94 613
+ 94 614
+ 87 615
+ 87 616
+ 17 617
+ 17 618
+ 17 619
+ 17 620
+ 17 621
+ 17 622
+ 5 94
+ 5 624
+ 5 625
+ 5 626
+ 5 627
+ 5 628
+ 623 629
= 630 1
+ 1 592
+ 1 632
+ 1 633
+ 1 634
+ 1 635
+ 1 636
+ 5 637
+ 94 615
+ 87 639
+ 87 640
+ 17 641
+ 17 642
+ 17 643
+ 17 644
+ 17 645
+ 5 646
+ 5 647
+ 5 648
+ 5 649
+ 5 650
+ 5 651
+ 17 652
= 653 1
+ 5 636
+ 1 655
+ 17 651
+ 5 657
= 658 8
= 657 1
+ 5 635
+ 1 661
+ 17 650
+ 5 663
= 664 8
= 663 1
+ 5 634
+ 1 667
+ 17 649
+ 5 669
= 670 8
= 669 1
+ 5 633
+ 1 673
+ 17 648
+ 5 675
= 676 8
= 675 1
+ 5 632
+ 1 679
+ 17 647
+ 5 681
= 682 8
+ 87 8
+ 87 1
+ 5 685
= 684 686
all 687
spec 34 5 152
spec 688 1 689
spec 32 592 690
refl 680
law 692
subst 683 679 594 691 693
spec 32 632 690
subst 678 680 595 694 695
refl 674
law 697
subst 677 673 595 696 698
spec 32 633 690
subst 672 674 596 699 700
refl 668
law 702
subst 671 667 596 701 703
spec 32 634 690
subst 666 668 597 704 705
refl 662
law 707
subst 665 661 597 706 708
spec 32 635 690
subst 660 662 598 709 710
refl 656
law 712
subst 659 655 598 711 713
spec 32 636 690
subst 654 656 599 714 715
+ 609 109
+ 5 717
+ 622 629
+ 17 719
= 720 25
= 719 1
+ 1 591
+ 1 723
+ 1 724
+ 1 725
+ 1 726
+ 1 727
+ 5 728
+ 5 645
+ 5 730
+ 5 731
+ 5 732
+ 5 733
+ 5 734
+ 17 735
= 736 1
+ 5 727
+ 1 738
+ 17 734
+ 5 740
= 741 8
= 740 1
+ 5 726
+ 1 744
+ 17 733
+ 5 746
= 747 8
= 746 1
+ 5 725
+ 1 750
+ 17 732
+ 5 752
= 753 8
= 752 1
+ 5 724
+ 1 756
+ 17 731
+ 5 758
= 759 8
= 758 1
+ 5 723
+ 1 762
+ 17 730
+ 5 764
= 765 8
spec 32 591 690
refl 763
law 768
subst 766 762 632 767 769
spec 32 723 690
subst 761 763 633 770 771
refl 757
law 773
subst 760 756 633 772 774
spec 32 724 690
subst 755 757 634 775 776
refl 751
law 778
subst 754 750 634 777 779
spec 32 725 690
subst 749 751 635 780 781
refl 745
law 783
subst 748 744 635 782 784
spec 32 726 690
subst 743 745 636 785 786
refl 739
law 788
subst 742 738 636 787 789
spec 32 727 690
subst 737 739 637 790 791
+ 608 109
+ 5 793
+ 621 629
+ 17 795
= 796 25
= 795 1
+ 1 590
+ 1 799
+ 1 800
+ 1 801
+ 1 802
+ 1 803
+ 5 804
+ 5 644
+ 5 806
+ 5 807
+ 5 808
+ 5 809
+ 5 810
+ 17 811
= 812 1
+ 5 803
+ 1 814
+ 17 810
+ 5 816
= 817 8
= 816 1
+ 5 802
+ 1 820
+ 17 809
+ 5 822
= 823 8
= 822 1
+ 5 801
+ 1 826
+ 17 808
+ 5 828
= 829 8
= 828 1
+ 5 800
+ 1 832
+ 17 807
+ 5 834
= 835 8
= 834 1
+ 5 799
+ 1 838
+ 17 806
+ 5 840
= 841 8
spec 32 590 690
refl 839
law 844
subst 842 838 723 843 845
spec 32 799 690
subst 837 839 724 846 847
refl 833
law 849
subst 836 832 724 848 850
spec 32 800 690
subst 831 833 725 851 852
refl 827
law 854
subst 830 826 725 853 855
spec 32 801 690
subst 825 827 726 856 857
refl 821
law 859
subst 824 820 726 858 860
spec 32 802 690
subst 819 821 727 861 862
refl 815
law 864
subst 818 814 727 863 865
spec 32 803 690
subst 813 815 728 866 867
+ 607 109
+ 5 869
+ 620 629
+ 17 871
= 872 25
= 871 1
+ 1 589
+ 1 875
+ 1 876
+ 1 877
+ 1 878
+ 1 879
+ 5 880
+ 5 643
+ 5 882
+ 5 883
+ 5 884
+ 5 885
+ 5 886
+ 17 887
= 888 1
+ 5 879
+ 1 890
+ 17 886
+ 5 892
= 893 8
= 892 1
+ 5 878
+ 1 896
+ 17 885
+ 5 898
= 899 8
= 898 1
+ 5 877
+ 1 902
+ 17 884
+ 5 904
= 905 8
= 904 1
+ 5 876
+ 1 908
+ 17 883
+ 5 910
= 911 8
= 910 1
+ 5 875
+ 1 914
+ 17 882
+ 5 916
= 917 8
spec 32 589 690
refl 915
law 920
subst 918 914 799 919 921
spec 32 875 690
subst 913 915 800 922 923
refl 909
law 925
subst 912 908 800 924 926
spec 32 876 690
subst 907 909 801 927 928
refl 903
law 930
subst 906 902 801 929 931
spec 32 877 690
subst 901 903 802 932 933
refl 897
law 935
subst 900 896 802 934 936
spec 32 878 690
subst 895 897 803 937 938
refl 891
law 940
subst 894 890 803 939 941
spec 32 879 690
subst 889 891 804 942 943
+ 606 109
+ 5 945
+ 619 629
+ 17 947
= 948 25
= 947 1
+ 1 588
+ 1 951
+ 1 952
+ 1 953
+ 1 954
+ 1 955
+ 5 956
+ 5 642
+ 5 958
+ 5 959
+ 5 960
+ 5 961
+ 5 962
+ 17 963
= 964 1
+ 5 955
+ 1 966
+ 17 962
+ 5 968
= 969 8
= 968 1
+ 5 954
+ 1 972
+ 17 961
+ 5 974
= 975 8
= 974 1
+ 5 953
+ 1 978
+ 17 960
+ 5 980
= 981 8
= 980 1
+ 5 952
+ 1 984
+ 17 959
+ 5 986
= 987 8
= 986 1
+ 5 951
+ 1 990
+ 17 958
+ 5 992
= 993 8
spec 32 588 690
refl 991
law 996
subst 994 990 875 995 997
spec 32 951 690
subst 989 991 876 998 999
refl 985
law 1001
subst 988 984 876 1000 1002
spec 32 952 690
subst 983 985 877 1003 1004
refl 979
law 1006
subst 982 978 877 1005 1007
spec 32 953 690
subst 977 979 878 1008 1009
refl 973
law 1011
subst 976 972 878 1010 1012
spec 32 954 690
subst 971 973 879 1013 1014
refl 967
law 1016
subst 970 966 879 1015 1017
spec 32 955 690
subst 965 967 880 1018 1019
+ 605 109
+ 5 1021
+ 618 629
+ 17 1023
= 1024 25
= 1023 1
+ 1 587
+ 1 1027
+ 1 1028
+ 1 1029
+ 1 1030
+ 1 1031
+ 5 1032
+ 5 641
+ 5 1034
+ 5 1035
+ 5 1036
+ 5 1037
+ 5 1038
+ 17 1039
= 1040 1
+ 5 1031
+ 1 1042
+ 17 1038
+ 5 1044
= 1045 8
= 1044 1
+ 5 1030
+ 1 1048
+ 17 1037
+ 5 1050
= 1051 8
= 1050 1
+ 5 1029
+ 1 1054
+ 17 1036
+ 5 1056
= 1057 8
= 1056 1
+ 5 1028
+ 1 1060
+ 17 1035
+ 5 1062
= 1063 8
= 1062 1
+ 5 1027
+ 1 1066
+ 17 1034
+ 5 1068
= 1069 8
spec 32 587 690
refl 1067
law 1072
subst 1070 1066 951 1071 1073
spec 32 1027 690
subst 1065 1067 952 1074 1075
refl 1061
law 1077
subst 1064 1060 952 1076 1078
spec 32 1028 690
subst 1059 1061 953 1079 1080
refl 1055
law 1082
subst 1058 1054 953 1081 1083
spec 32 1029 690
subst 1053 1055 954 1084 1085
refl 1049
law 1087
subst 1052 1048 954 1086 1088
spec 32 1030 690
subst 1047 1049 955 1089 1090
refl 1043
law 1092
subst 1046 1042 955 1091 1093
spec 32 1031 690
subst 1041 1043 956 1094 1095
+ 604 109
+ 5 1097
+ 617 629
+ 17 1099
= 1100 25
= 1099 1
+ 1 586
+ 1 1103
+ 1 1104
+ 1 1105
+ 1 1106
+ 1 1107
+ 17 1108
+ 5 640
+ 5 1110
+ 5 1111
+ 5 1112
+ 5 1113
+ 5 1114
+ 87 1115
= 1116 1
+ 17 1107
+ 1 1118
+ 87 1114
+ 5 1120
= 1121 8
= 1120 1
+ 17 1106
+ 1 1124
+ 87 1113
+ 5 1126
= 1127 8
= 1126 1
+ 17 1105
+ 1 1130
+ 87 1112
+ 5 1132
= 1133 8
= 1132 1
+ 17 1104
+ 1 1136
+ 87 1111
+ 5 1138
= 1139 8
= 1138 1
+ 17 1103
+ 1 1142
+ 87 1110
+ 5 1144
= 1145 8
+ 84 8
+ 84 1
+ 5 1148
= 1147 1149
all 1150
spec 34 17 152
spec 1151 1 1152
spec 687 586 1153
refl 1143
law 1155
subst 1146 1142 1027 1154 1156
spec 687 1103 1153
subst 1141 1143 1028 1157 1158
refl 1137
law 1160
subst 1140 1136 1028 1159 1161
spec 687 1104 1153
subst 1135 1137 1029 1162 1163
refl 1131
law 1165
subst 1134 1130 1029 1164 1166
spec 687 1105 1153
subst 1129 1131 1030 1167 1168
refl 1125
law 1170
subst 1128 1124 1030 1169 1171
spec 687 1106 1153
subst 1123 1125 1031 1172 1173
refl 1119
law 1175
subst 1122 1118 1031 1174 1176
spec 687 1107 1153
subst 1117 1119 1032 1177 1178
+ 603 109
+ 17 1180
+ 616 629
+ 87 1182
= 1183 685
= 1182 1
+ 1 585
+ 1 1186
+ 1 1187
+ 1 1188
+ 1 1189
+ 1 1190
+ 17 1191
+ 5 639
+ 5 1193
+ 5 1194
+ 5 1195
+ 5 1196
+ 5 1197
+ 87 1198
= 1199 1
+ 17 1190
+ 1 1201
+ 87 1197
+ 5 1203
= 1204 8
= 1203 1
+ 17 1189
+ 1 1207
+ 87 1196
+ 5 1209
= 1210 8
= 1209 1
+ 17 1188
+ 1 1213
+ 87 1195
+ 5 1215
= 1216 8
= 1215 1
+ 17 1187
+ 1 1219
+ 87 1194
+ 5 1221
= 1222 8
= 1221 1
+ 17 1186
+ 1 1225
+ 87 1193
+ 5 1227
= 1228 8
spec 687 585 1153
refl 1226
law 1231
subst 1229 1225 1103 1230 1232
spec 687 1186 1153
subst 1224 1226 1104 1233 1234
refl 1220
law 1236
subst 1223 1219 1104 1235 1237
spec 687 1187 1153
subst 1218 1220 1105 1238 1239
refl 1214
law 1241
subst 1217 1213 1105 1240 1242
spec 687 1188 1153
subst 1212 1214 1106 1243 1244
refl 1208
law 1246
subst 1211 1207 1106 1245 1247
spec 687 1189 1153
subst 1206 1208 1107 1248 1249
refl 1202
law 1251
subst 1205 1201 1107 1250 1252
spec 687 1190 1153
subst 1200 1202 1108 1253 1254
+ 584 109
+ 17 1256
+ 615 629
+ 87 1258
= 1259 685
= 1258 1
+ 1 584
+ 1 1262
+ 1 1263
+ 1 1264
+ 1 1265
+ 1 1266
+ 89 1267
+ 5 615
+ 5 1269
+ 5 1270
+ 5 1271
+ 5 1272
+ 5 1273
+ 94 1274
= 1275 1
+ 89 1266
+ 1 1277
+ 94 1273
+ 5 1279
= 1280 8
= 1279 1
+ 89 1265
+ 1 1283
+ 94 1272
+ 5 1285
= 1286 8
= 1285 1
+ 89 1264
+ 1 1289
+ 94 1271
+ 5 1291
= 1292 8
= 1291 1
+ 89 1263
+ 1 1295
+ 94 1270
+ 5 1297
= 1298 8
= 1297 1
+ 89 1262
+ 1 1301
+ 94 1269
+ 5 1303
= 1304 8
+ 94 8
+ 94 1
+ 5 1307
= 1306 1308
+ 519 8
+ 519 1
+ 5 1311
= 1310 1312
all 1313
spec 34 89 152
spec 1314 1 1315
spec 1309 584 1316
refl 1302
law 1318
subst 1305 1301 1186 1317 1319
spec 1309 1262 1316
subst 1300 1302 1187 1320 1321
refl 1296
law 1323
subst 1299 1295 1187 1322 1324
spec 1309 1263 1316
subst 1294 1296 1188 1325 1326
refl 1290
law 1328
subst 1293 1289 1188 1327 1329
spec 1309 1264 1316
subst 1288 1290 1189 1330 1331
refl 1284
law 1333
subst 1287 1283 1189 1332 1334
spec 1309 1265 1316
subst 1282 1284 1190 1335 1336
refl 1278
law 1338
subst 1281 1277 1190 1337 1339
spec 1309 1266 1316
subst 1276 1278 1191 1340 1341
+ 583 109
+ 89 1343
+ 614 629
+ 94 1345
= 1346 1307
= 1345 1
+ 1 583
+ 1 1349
+ 1 1350
+ 1 1351
+ 1 1352
+ 1 1353
+ 89 1354
+ 5 614
+ 5 1356
+ 5 1357
+ 5 1358
+ 5 1359
+ 5 1360
+ 94 1361
= 1362 1
+ 89 1353
+ 1 1364
+ 94 1360
+ 5 1366
= 1367 8
= 1366 1
+ 89 1352
+ 1 1370
+ 94 1359
+ 5 1372
= 1373 8
= 1372 1
+ 89 1351
+ 1 1376
+ 94 1358
+ 5 1378
= 1379 8
= 1378 1
+ 89 1350
+ 1 1382
+ 94 1357
+ 5 1384
= 1385 8
= 1384 1
+ 89 1349
+ 1 1388
+ 94 1356
+ 5 1390
= 1391 8
spec 1309 583 1316
refl 1389
law 1394
subst 1392 1388 1262 1393 1395
spec 1309 1349 1316
subst 1387 1389 1263 1396 1397
refl 1383
law 1399
subst 1386 1382 1263 1398 1400
spec 1309 1350 1316
subst 1381 1383 1264 1401 1402
refl 1377
law 1404
subst 1380 1376 1264 1403 1405
spec 1309 1351 1316
subst 1375 1377 1265 1406 1407
refl 1371
law 1409
subst 1374 1370 1265 1408 1410
spec 1309 1352 1316
subst 1369 1371 1266 1411 1412
refl 1365
law 1414
subst 1368 1364 1266 1413 1415
spec 1309 1353 1316
subst 1363 1365 1267 1416 1417
+ 582 109
+ 89 1419
+ 613 629
+ 94 1421
= 1422 1307
= 1421 1
+ 1 582
+ 1 1425
+ 1 1426
+ 1 1427
+ 1 1428
+ 1 1429
+ 89 1430
+ 5 613
+ 5 1432
+ 5 1433
+ 5 1434
+ 5 1435
+ 5 1436
+ 94 1437
= 1438 1
+ 89 1429
+ 1 1440
+ 94 1436
+ 5 1442
= 1443 8
= 1442 1
+ 89 1428
+ 1 1446
+ 94 1435
+ 5 1448
= 1449 8
= 1448 1
+ 89 1427
+ 1 1452
+ 94 1434
+ 5 1454
= 1455 8
= 1454 1
+ 89 1426
+ 1 1458
+ 94 1433
+ 5 1460
= 1461 8
= 1460 1
+ 89 1425
+ 1 1464
+ 94 1432
+ 5 1466
= 1467 8
spec 1309 582 1316
refl 1465
law 1470
subst 1468 1464 1349 1469 1471
spec 1309 1425 1316
subst 1463 1465 1350 1472 1473
refl 1459
law 1475
subst 1462 1458 1350 1474 1476
spec 1309 1426 1316
subst 1457 1459 1351 1477 1478
refl 1453
law 1480
subst 1456 1452 1351 1479 1481
spec 1309 1427 1316
subst 1451 1453 1352 1482 1483
refl 1447
law 1485
subst 1450 1446 1352 1484 1486
spec 1309 1428 1316
subst 1445 1447 1353 1487 1488
refl 1441
law 1490
subst 1444 1440 1353 1489 1491
spec 1309 1429 1316
subst 1439 1441 1354 1492 1493
+ 581 109
+ 89 1495
+ 612 629
+ 94 1497
= 1498 1307
= 1497 1
+ 1 581
+ 1 1501
+ 1 1502
+ 1 1503
+ 1 1504
+ 1 1505
+ 89 1506
+ 5 612
+ 5 1508
+ 5 1509
+ 5 1510
+ 5 1511
+ 5 1512
+ 94 1513
= 1514 1
+ 89 1505
+ 1 1516
+ 94 1512
+ 5 1518
= 1519 8
= 1518 1
+ 89 1504
+ 1 1522
+ 94 1511
+ 5 1524
= 1525 8
= 1524 1
+ 89 1503
+ 1 1528
+ 94 1510
+ 5 1530
= 1531 8
= 1530 1
+ 89 1502
+ 1 1534
+ 94 1509
+ 5 1536
= 1537 8
= 1536 1
+ 89 1501
+ 1 1540
+ 94 1508
+ 5 1542
= 1543 8
spec 1309 581 1316
refl 1541
law 1546
subst 1544 1540 1425 1545 1547
spec 1309 1501 1316
subst 1539 1541 1426 1548 1549
refl 1535
law 1551
subst 1538 1534 1426 1550 1552
spec 1309 1502 1316
subst 1533 1535 1427 1553 1554
refl 1529
law 1556
subst 1532 1528 1427 1555 1557
spec 1309 1503 1316
subst 1527 1529 1428 1558 1559
refl 1523
law 1561
subst 1526 1522 1428 1560 1562
spec 1309 1504 1316
subst 1521 1523 1429 1563 1564
refl 1517
law 1566
subst 1520 1516 1429 1565 1567
spec 1309 1505 1316
subst 1515 1517 1430 1568 1569
+ 89 109
+ 89 1571
+ 94 629
+ 94 1573
= 1574 1307
= 1573 1
+ 89 108
+ 1 1577
+ 94 628
+ 5 1579
= 1580 8
= 1579 1
+ 89 107
+ 1 1583
+ 94 627
+ 5 1585
= 1586 8
= 1585 1
+ 89 106
+ 1 1589
+ 94 626
+ 5 1591
= 1592 8
= 1591 1
+ 89 105
+ 1 1595
+ 94 625
+ 5 1597
= 1598 8
= 1597 1
+ 89 104
+ 1 1601
+ 94 624
+ 5 1603
= 1604 8
spec 1309 89 1316
refl 1602
law 1607
subst 1605 1601 1501 1606 1608
spec 1309 104 1316
subst 1600 1602 1502 1609 1610
refl 1596
law 1612
subst 1599 1595 1502 1611 1613
spec 1309 105 1316
subst 1594 1596 1503 1614 1615
refl 1590
law 1617
subst 1593 1589 1503 1616 1618
spec 1309 106 1316
subst 1588 1590 1504 1619 1620
refl 1584
law 1622
subst 1587 1583 1504 1621 1623
spec 1309 107 1316
subst 1582 1584 1505 1624 1625
refl 1578
law 1627
subst 1581 1577 1505 1626 1628
spec 1309 108 1316
subst 1576 1578 1506 1629 1630
refl 1572
law 1632
subst 1575 1571 1506 1631 1633
+ 612 1
+ 94 1307
= 1635 1636
+ 519 5
+ 1638 1
= 1639 1310
all 1640
spec 23 89 152
spec 1641 89 1642
spec 1637 109 1643
subst 1500 1572 1507 1634 1644
subst 1500 1507 1430 1570 1645
refl 1496
law 1647
subst 1499 1495 1430 1646 1648
+ 613 1
+ 94 1635
= 1650 1651
spec 1641 581 1642
spec 1652 109 1653
subst 1424 1496 1431 1649 1654
subst 1424 1431 1354 1494 1655
refl 1420
law 1657
subst 1423 1419 1354 1656 1658
+ 614 1
+ 94 1650
= 1660 1661
spec 1641 582 1642
spec 1662 109 1663
subst 1348 1420 1355 1659 1664
subst 1348 1355 1267 1418 1665
refl 1344
law 1667
subst 1347 1343 1267 1666 1668
+ 615 1
+ 94 1660
= 1670 1671
spec 1641 583 1642
spec 1672 109 1673
subst 1261 1344 1268 1669 1674
subst 1261 1268 1191 1342 1675
refl 1257
law 1677
subst 1260 1256 1191 1676 1678
+ 616 1
+ 87 1670
= 1680 1681
+ 84 5
+ 1683 1
= 1684 1147
all 1685
spec 23 17 152
spec 1686 584 1687
spec 1682 109 1688
subst 1185 1257 1192 1679 1689
subst 1185 1192 1108 1255 1690
refl 1181
law 1692
subst 1184 1180 1108 1691 1693
+ 617 1
+ 87 1680
= 1695 1696
spec 1686 603 1687
spec 1697 109 1698
subst 1102 1181 1109 1694 1699
subst 1102 1109 1032 1179 1700
refl 1098
law 1702
subst 1101 1097 1032 1701 1703
+ 618 1
+ 17 1695
= 1705 1706
+ 87 5
+ 1708 1
= 1709 684
all 1710
spec 23 5 152
spec 1711 604 1712
spec 1707 109 1713
subst 1026 1098 1033 1704 1714
subst 1026 1033 956 1096 1715
refl 1022
law 1717
subst 1025 1021 956 1716 1718
+ 619 1
+ 17 1705
= 1720 1721
spec 1711 605 1712
spec 1722 109 1723
subst 950 1022 957 1719 1724
subst 950 957 880 1020 1725
refl 946
law 1727
subst 949 945 880 1726 1728
+ 620 1
+ 17 1720
= 1730 1731
spec 1711 606 1712
spec 1732 109 1733
subst 874 946 881 1729 1734
subst 874 881 804 944 1735
refl 870
law 1737
subst 873 869 804 1736 1738
+ 621 1
+ 17 1730
= 1740 1741
spec 1711 607 1712
spec 1742 109 1743
subst 798 870 805 1739 1744
subst 798 805 728 868 1745
refl 794
law 1747
subst 797 793 728 1746 1748
+ 622 1
+ 17 1740
= 1750 1751
spec 1711 608 1712
spec 1752 109 1753
subst 722 794 729 1749 1754
subst 722 729 637 792 1755
refl 718
law 1757
subst 721 717 637 1756 1758
+ 623 1
+ 17 1750
= 1760 1761
spec 1711 609 1712
spec 1762 109 1763
subst 631 718 638 1759 1764
subst 631 638 599 716 1765
+ 610 99
+ 623 102
= 1768 1760
refl 1767
law 1770
subst 1769 99 109 502 1771
= 600 513
= 535 1
+ 17 17
+ 5 1775
+ 5 1776
+ 5 1777
+ 5 1778
+ 5 1779
+ 5 1780
+ 1781 584
+ 87 87
+ 17 1783
+ 17 1784
+ 17 1785
+ 17 1786
+ 17 1787
+ 17 1788
+ 1789 615
= 1790 1
+ 1780 584
+ 5 1792
+ 1788 615
+ 17 1794
= 1795 25
= 1794 1
+ 1779 584
+ 5 1798
+ 1787 615
+ 17 1800
= 1801 25
= 1800 1
+ 1778 584
+ 5 1804
+ 1786 615
+ 17 1806
= 1807 25
= 1806 1
+ 1777 584
+ 5 1810
+ 1785 615
+ 17 1812
= 1813 25
= 1812 1
+ 1776 584
+ 5 1816
+ 1784 615
+ 17 1818
= 1819 25
= 1818 1
+ 1775 584
+ 5 1822
+ 1783 615
+ 17 1824
= 1825 25
+ 1783 1
+ 87 685
= 1827 1828
spec 1686 17 1687
spec 1829 584 1830
refl 1823
law 1832
subst 1826 1822 604 1831 1833
+ 1784 1
+ 17 1827
= 1835 1836
spec 1711 1775 1712
spec 1837 584 1838
subst 1821 1823 605 1834 1839
refl 1817
law 1841
subst 1820 1816 605 1840 1842
+ 1785 1
+ 17 1835
= 1844 1845
spec 1711 1776 1712
spec 1846 584 1847
subst 1815 1817 606 1843 1848
refl 1811
law 1850
subst 1814 1810 606 1849 1851
+ 1786 1
+ 17 1844
= 1853 1854
spec 1711 1777 1712
spec 1855 584 1856
subst 1809 1811 607 1852 1857
refl 1805
law 1859
subst 1808 1804 607 1858 1860
+ 1787 1
+ 17 1853
= 1862 1863
spec 1711 1778 1712
spec 1864 584 1865
subst 1803 1805 608 1861 1866
refl 1799
law 1868
subst 1802 1798 608 1867 1869
+ 1788 1
+ 17 1862
= 1871 1872
spec 1711 1779 1712
spec 1873 584 1874
subst 1797 1799 609 1870 1875
refl 1793
law 1877
subst 1796 1792 609 1876 1878
+ 1789 1
+ 17 1871
= 1880 1881
spec 1711 1780 1712
spec 1882 584 1883
subst 1791 1793 610 1879 1884
+ 1781 507
+ 1789 534
= 1887 1880
= 534 1
* 198 89
* 198 94
= 1891 1
* 197 89
+ 98 1893
* 197 94
+ 101 1895
= 1896 1
+ 89 1893
+ 94 1895
= 1899 1307
= 1895 1
* 196 89
+ 98 1902
* 196 94
+ 101 1904
= 1905 1
+ 89 1902
+ 94 1904
= 1908 1307
= 1904 1
* 195 89
+ 98 1911
* 195 94
+ 101 1913
= 1914 1
+ 89 1911
+ 94 1913
= 1917 1307
= 1913 1
+ 98 98
+ 101 101
= 1921 1
+ 89 98
+ 94 101
= 1924 1307
refl 1923
law 1926
subst 1925 98 89 492 1927
= 1921 496
refl 1920
law 1930
subst 1929 98 89 492 1931
subst 1922 1923 581 1928 1932
spec 256 89 263
subst 1919 1920 581 1933 1934
refl 1916
law 1936
subst 1918 1911 581 1935 1937
+ 1 1913
= 1914 1939
refl 1912
law 1941
subst 1940 98 89 492 1942
subst 1915 1916 582 1938 1943
spec 275 89 276
subst 1910 1912 582 1944 1945
refl 1907
law 1947
subst 1909 1902 582 1946 1948
+ 1 1904
= 1905 1950
refl 1903
law 1952
subst 1951 98 89 492 1953
subst 1906 1907 583 1949 1954
spec 288 89 289
subst 1901 1903 583 1955 1956
refl 1898
law 1958
subst 1900 1893 583 1957 1959
+ 1 1895
= 1896 1961
refl 1894
law 1963
subst 1962 98 89 492 1964
subst 1897 1898 584 1960 1965
spec 301 89 302
subst 1892 1894 584 1966 1967
* 1 94
= 534 1969
refl 507
law 1971
subst 1970 82 198 474 1972
subst 1889 1890 584 1968 1973
refl 1886
law 1975
subst 1888 507 584 1974 1976
+ 1 534
= 535 1978
= 533 1
+ 1775 123
+ 17 1775
+ 17 1982
+ 17 1983
+ 17 1984
+ 1783 1985
= 1986 1
+ 5 17
+ 5 1988
+ 5 1989
+ 5 1990
+ 5 1991
+ 5 1992
+ 17 1993
+ 17 87
+ 17 1995
+ 17 1996
+ 17 1997
+ 17 1998
+ 17 1999
+ 87 2000
= 2001 1
+ 17 1992
+ 5 2003
+ 87 1999
+ 17 2005
= 2006 25
= 2005 1
+ 17 1991
+ 5 2009
+ 87 1998
+ 17 2011
= 2012 25
= 2011 1
+ 17 1990
+ 5 2015
+ 87 1997
+ 17 2017
= 2018 25
= 2017 1
+ 17 1989
+ 5 2021
+ 87 1996
+ 17 2023
= 2024 25
= 2023 1
+ 17 1988
+ 5 2027
+ 87 1995
+ 17 2029
= 2030 25
+ 87 25
+ 17 685
= 2032 2033
spec 1151 5 1152
spec 2034 17 2035
refl 2028
law 2037
subst 2031 2027 1776 2036 2038
spec 2034 1988 2035
subst 2026 2028 1777 2039 2040
refl 2022
law 2042
subst 2025 2021 1777 2041 2043
spec 2034 1989 2035
subst 2020 2022 1778 2044 2045
refl 2016
law 2047
subst 2019 2015 1778 2046 2048
spec 2034 1990 2035
subst 2014 2016 1779 2049 2050
refl 2010
law 2052
subst 2013 2009 1779 2051 2053
spec 2034 1991 2035
subst 2008 2010 1780 2054 2055
refl 2004
law 2057
subst 2007 2003 1780 2056 2058
spec 2034 1992 2035
subst 2002 2004 1781 2059 2060
+ 17 123
+ 17 2062
+ 87 1985
+ 87 2064
= 2065 685
= 2064 1
+ 17 122
+ 5 2068
+ 87 1984
+ 17 2070
= 2071 25
= 2070 1
+ 17 121
+ 5 2074
+ 87 1983
+ 17 2076
= 2077 25
= 2076 1
+ 17 120
+ 5 2080
+ 87 1982
+ 17 2082
= 2083 25
= 2082 1
+ 17 119
+ 5 2086
+ 87 1775
+ 17 2088
= 2089 25
= 2088 1
+ 5 18
+ 87 17
+ 17 2093
= 2094 25
+ 1 87
= 685 2096
spec 15 17 152
spec 2097 5 2098
refl 2092
law 2100
subst 2095 18 1988 2099 2101
spec 2034 5 2035
subst 2091 2092 1989 2102 2103
refl 2087
law 2105
subst 2090 2086 1989 2104 2106
spec 2034 119 2035
subst 2085 2087 1990 2107 2108
refl 2081
law 2110
subst 2084 2080 1990 2109 2111
spec 2034 120 2035
subst 2079 2081 1991 2112 2113
refl 2075
law 2115
subst 2078 2074 1991 2114 2116
spec 2034 121 2035
subst 2073 2075 1992 2117 2118
refl 2069
law 2120
subst 2072 2068 1992 2119 2121
spec 2034 122 2035
subst 2067 2069 1993 2122 2123
refl 2063
law 2125
subst 2066 2062 1993 2124 2126
spec 1829 123 1830
subst 1987 2063 1994 2127 2128
subst 1987 1994 1781 2061 2129
+ 1775 100
+ 1783 532
= 2132 1827
= 532 1
* 199 17
= 2135 1
* 198 17
+ 563 2137
= 2138 1
+ 17 2137
= 2140 25
= 2137 1
* 197 17
+ 563 2143
= 2144 1
+ 17 2143
= 2146 25
= 2143 1
* 196 17
+ 563 2149
= 2150 1
+ 17 2149
= 2152 25
= 2149 1
* 195 17
+ 563 2155
= 2156 1
+ 17 2155
= 2158 25
= 2155 1
+ 563 563
= 2161 1
+ 17 563
= 2163 25
spec 53 5 152
refl 244
law 2166
subst 2164 205 5 2165 2167
+ 1 563
= 2161 2169
refl 241
law 2171
subst 2170 205 5 2165 2172
subst 2162 244 119 2168 2173
spec 256 5 263
subst 2160 241 119 2174 2175
refl 237
law 2177
subst 2159 233 119 2176 2178
+ 1 2155
= 2156 2180
refl 234
law 2182
subst 2181 205 5 2165 2183
subst 2157 237 120 2179 2184
spec 275 5 276
subst 2154 234 120 2185 2186
refl 228
law 2188
subst 2153 224 120 2187 2189
+ 1 2149
= 2150 2191
refl 225
law 2193
subst 2192 205 5 2165 2194
subst 2151 228 121 2190 2195
spec 288 5 289
subst 2148 225 121 2196 2197
refl 219
law 2199
subst 2147 215 121 2198 2200
+ 1 2143
= 2144 2202
refl 216
law 2204
subst 2203 205 5 2165 2205
subst 2145 219 122 2201 2206
spec 301 5 302
subst 2142 216 122 2207 2208
refl 210
law 2210
subst 2141 206 122 2209 2211
+ 1 2137
= 2138 2213
refl 207
law 2215
subst 2214 205 5 2165 2216
subst 2139 210 123 2212 2217
spec 314 5 315
subst 2136 207 123 2218 2219
* 1 17
= 532 2221
refl 100
law 2223
subst 2222 83 199 479 2224
subst 2134 201 123 2220 2225
refl 2131
law 2227
subst 2133 100 123 2226 2228
+ 1 532
= 533 2230
= 531 1
+ 0 1775
spec 3 1775 152
= 531 2
= 530 1
* 195 87
= 2237 1
+ 572 572
= 2239 1
+ 87 572
= 2241 685
spec 53 17 152
refl 2163
law 2244
subst 2242 563 17 2243 2245
+ 1 572
= 2239 2247
refl 2161
law 2249
subst 2248 563 17 2243 2250
subst 2240 2163 1775 2246 2251
spec 256 17 263
subst 2238 2161 1775 2252 2253
* 1 87
= 530 2255
refl 504
law 2257
subst 2256 79 195 459 2258
subst 2236 2155 1775 2254 2259
refl 505
law 2261
subst 2235 504 1775 2260 2262
subst 2232 2233 1775 2234 2263
refl 506
law 2265
subst 2231 505 1775 2264 2266
subst 1980 2131 1981 2229 2267
subst 1980 1981 1781 2130 2268
refl 508
law 2270
subst 1979 506 1781 2269 2271
subst 1774 1886 1782 1977 2272
subst 1774 1782 610 1885 2273
refl 510
law 2275
subst 1773 508 610 2274 2276
subst 602 1767 611 1772 2277
subst 602 611 599 1766 2278
subst 601 510 599 2279 2276
+ 17 582
+ 5 2281
+ 5 2282
+ 5 2283
+ 1 2284
+ 1 2285
+ 1 2286
* 195 2287
+ 87 613
+ 17 2289
+ 17 2290
+ 17 2291
+ 5 2292
+ 5 2293
+ 5 2294
* 195 2295
= 2296 1
+ 2287 2287
+ 2295 2295
= 2299 1
+ 2286 2287
+ 1 2301
+ 2294 2295
+ 5 2303
= 2304 8
= 2303 1
+ 2285 2287
+ 1 2307
+ 2293 2295
+ 5 2309
= 2310 8
= 2309 1
+ 2284 2287
+ 1 2313
+ 2292 2295
+ 5 2315
= 2316 8
= 2315 1
+ 2283 2287
+ 5 2319
+ 2291 2295
+ 17 2321
= 2322 25
= 2321 1
+ 2282 2287
+ 5 2325
+ 2290 2295
+ 17 2327
= 2328 25
= 2327 1
+ 2281 2287
+ 5 2331
+ 2289 2295
+ 17 2333
= 2334 25
= 2333 1
+ 5 586
+ 5 2337
+ 5 2338
+ 1 2339
+ 1 2340
+ 1 2341
+ 17 2342
+ 17 640
+ 17 2344
+ 17 2345
+ 5 2346
+ 5 2347
+ 5 2348
+ 87 2349
= 2350 1
+ 17 2341
+ 1 2352
+ 87 2348
+ 5 2354
= 2355 8
= 2354 1
+ 17 2340
+ 1 2358
+ 87 2347
+ 5 2360
= 2361 8
= 2360 1
+ 17 2339
+ 1 2364
+ 87 2346
+ 5 2366
= 2367 8
= 2366 1
+ 17 2338
+ 5 2370
+ 87 2345
+ 17 2372
= 2373 25
= 2372 1
+ 17 2337
+ 5 2376
+ 87 2344
+ 17 2378
= 2379 25
spec 2034 586 2035
refl 2377
law 2382
subst 2380 2376 588 2381 2383
spec 2034 2337 2035
subst 2375 2377 589 2384 2385
refl 2371
law 2387
subst 2374 2370 589 2386 2388
spec 2034 2338 2035
subst 2369 2371 590 2389 2390
refl 2365
law 2392
subst 2368 2364 590 2391 2393
spec 687 2339 1153
subst 2363 2365 799 2394 2395
refl 2359
law 2397
subst 2362 2358 799 2396 2398
spec 687 2340 1153
subst 2357 2359 800 2399 2400
refl 2353
law 2402
subst 2356 2352 800 2401 2403
spec 687 2341 1153
subst 2351 2353 801 2404 2405
+ 582 2287
+ 17 2407
+ 613 2295
+ 87 2409
= 2410 685
= 2409 1
+ 5 603
+ 5 2413
+ 5 2414
+ 1 2415
+ 1 2416
+ 1 2417
+ 89 2418
+ 17 616
+ 17 2420
+ 17 2421
+ 5 2422
+ 5 2423
+ 5 2424
+ 94 2425
= 2426 1
+ 89 2417
+ 1 2428
+ 94 2424
+ 5 2430
= 2431 8
= 2430 1
+ 89 2416
+ 1 2434
+ 94 2423
+ 5 2436
= 2437 8
= 2436 1
+ 89 2415
+ 1 2440
+ 94 2422
+ 5 2442
= 2443 8
= 2442 1
+ 89 2414
+ 5 2446
+ 94 2421
+ 17 2448
= 2449 25
= 2448 1
+ 89 2413
+ 5 2452
+ 94 2420
+ 17 2454
= 2455 25
= 2454 1
+ 89 603
+ 5 2458
+ 94 616
+ 17 2460
= 2461 25
+ 94 685
+ 87 1307
= 2463 2464
spec 1314 17 1315
spec 2465 584 2466
refl 2459
law 2468
subst 2462 2458 586 2467 2469
+ 94 25
+ 17 1307
= 2471 2472
spec 1314 5 1315
spec 2473 603 2474
subst 2457 2459 2337 2470 2475
refl 2453
law 2477
subst 2456 2452 2337 2476 2478
spec 2473 2413 2474
subst 2451 2453 2338 2479 2480
refl 2447
law 2482
subst 2450 2446 2338 2481 2483
spec 2473 2414 2474
subst 2445 2447 2339 2484 2485
refl 2441
law 2487
subst 2444 2440 2339 2486 2488
spec 1309 2415 1316
subst 2439 2441 2340 2489 2490
refl 2435
law 2492
subst 2438 2434 2340 2491 2493
spec 1309 2416 1316
subst 2433 2435 2341 2494 2495
refl 2429
law 2497
subst 2432 2428 2341 2496 2498
spec 1309 2417 1316
subst 2427 2429 2342 2499 2500
+ 581 2287
+ 89 2502
+ 612 2295
+ 94 2504
= 2505 1307
= 2504 1
+ 17 583
+ 5 2508
+ 5 2509
+ 5 2510
+ 1 2511
+ 1 2512
+ 1 2513
+ 89 2514
+ 87 614
+ 17 2516
+ 17 2517
+ 17 2518
+ 5 2519
+ 5 2520
+ 5 2521
+ 94 2522
= 2523 1
+ 89 2513
+ 1 2525
+ 94 2521
+ 5 2527
= 2528 8
= 2527 1
+ 89 2512
+ 1 2531
+ 94 2520
+ 5 2533
= 2534 8
= 2533 1
+ 89 2511
+ 1 2537
+ 94 2519
+ 5 2539
= 2540 8
= 2539 1
+ 89 2510
+ 5 2543
+ 94 2518
+ 17 2545
= 2546 25
= 2545 1
+ 89 2509
+ 5 2549
+ 94 2517
+ 17 2551
= 2552 25
= 2551 1
+ 89 2508
+ 5 2555
+ 94 2516
+ 17 2557
= 2558 25
spec 2465 583 2466
refl 2556
law 2561
subst 2559 2555 603 2560 2562
spec 2473 2508 2474
subst 2554 2556 2413 2563 2564
refl 2550
law 2566
subst 2553 2549 2413 2565 2567
spec 2473 2509 2474
subst 2548 2550 2414 2568 2569
refl 2544
law 2571
subst 2547 2543 2414 2570 2572
spec 2473 2510 2474
subst 2542 2544 2415 2573 2574
refl 2538
law 2576
subst 2541 2537 2415 2575 2577
spec 1309 2511 1316
subst 2536 2538 2416 2578 2579
refl 2532
law 2581
subst 2535 2531 2416 2580 2582
spec 1309 2512 1316
subst 2530 2532 2417 2583 2584
refl 2526
law 2586
subst 2529 2525 2417 2585 2587
spec 1309 2513 1316
subst 2524 2526 2418 2588 2589
+ 89 2287
+ 89 2591
+ 94 2295
+ 94 2593
= 2594 1307
= 2593 1
+ 89 2286
+ 1 2597
+ 94 2294
+ 5 2599
= 2600 8
= 2599 1
+ 89 2285
+ 1 2603
+ 94 2293
+ 5 2605
= 2606 8
= 2605 1
+ 89 2284
+ 1 2609
+ 94 2292
+ 5 2611
= 2612 8
= 2611 1
+ 89 2283
+ 5 2615
+ 94 2291
+ 17 2617
= 2618 25
= 2617 1
+ 89 2282
+ 5 2621
+ 94 2290
+ 17 2623
= 2624 25
= 2623 1
+ 89 2281
+ 5 2627
+ 94 2289
+ 17 2629
= 2630 25
spec 2465 582 2466
refl 2628
law 2633
subst 2631 2627 2508 2632 2634
spec 2473 2281 2474
subst 2626 2628 2509 2635 2636
refl 2622
law 2638
subst 2625 2621 2509 2637 2639
spec 2473 2282 2474
subst 2620 2622 2510 2640 2641
refl 2616
law 2643
subst 2619 2615 2510 2642 2644
spec 2473 2283 2474
subst 2614 2616 2511 2645 2646
refl 2610
law 2648
subst 2613 2609 2511 2647 2649
spec 1309 2284 1316
subst 2608 2610 2512 2650 2651
refl 2604
law 2653
subst 2607 2603 2512 2652 2654
spec 1309 2285 1316
subst 2602 2604 2513 2655 2656
refl 2598
law 2658
subst 2601 2597 2513 2657 2659
spec 1309 2286 1316
subst 2596 2598 2514 2660 2661
refl 2592
law 2663
subst 2595 2591 2514 2662 2664
spec 1637 2287 1643
subst 2507 2592 2515 2665 2666
subst 2507 2515 2418 2590 2667
refl 2503
law 2669
subst 2506 2502 2418 2668 2670
spec 1652 2287 1653
subst 2412 2503 2419 2671 2672
subst 2412 2419 2342 2501 2673
refl 2408
law 2675
subst 2411 2407 2342 2674 2676
+ 2289 1
+ 87 1650
= 2678 2679
spec 1686 582 1687
spec 2680 2287 2681
subst 2336 2408 2343 2677 2682
subst 2336 2343 801 2406 2683
refl 2332
law 2685
subst 2335 2331 801 2684 2686
+ 2290 1
+ 17 2678
= 2688 2689
spec 1711 2281 1712
spec 2690 2287 2691
subst 2330 2332 826 2687 2692
subst 2330 826 725 853 2693
refl 2326
law 2695
subst 2329 2325 725 2694 2696
+ 2291 1
+ 17 2688
= 2698 2699
spec 1711 2282 1712
spec 2700 2287 2701
subst 2324 2326 750 2697 2702
subst 2324 750 634 777 2703
refl 2320
law 2705
subst 2323 2319 634 2704 2706
+ 2292 1
+ 17 2698
= 2708 2709
spec 1711 2283 1712
spec 2710 2287 2711
subst 2318 2320 667 2707 2712
subst 2318 667 596 701 2713
refl 2314
law 2715
subst 2317 2313 596 2714 2716
+ 2293 1
+ 5 2708
= 2718 2719
spec 22 2284 153
spec 2720 2287 2721
subst 2312 2314 597 2717 2722
refl 2308
law 2724
subst 2311 2307 597 2723 2725
+ 2294 1
+ 5 2718
= 2727 2728
spec 22 2285 153
spec 2729 2287 2730
subst 2306 2308 598 2726 2731
refl 2302
law 2733
subst 2305 2301 598 2732 2734
+ 2295 1
+ 5 2727
= 2736 2737
spec 22 2286 153
spec 2738 2287 2739
subst 2300 2302 599 2735 2740
* 51 2287
+ 2742 2742
* 51 2295
+ 2744 2744
= 2745 1
+ 2287 2742
+ 2295 2744
= 2748 2736
= 2744 1
* 51 2286
+ 52 2751
* 51 2294
+ 205 2753
= 2754 1
+ 1 2751
+ 5 2753
= 2757 8
= 2753 1
* 51 2285
+ 52 2760
* 51 2293
+ 205 2762
= 2763 1
+ 1 2760
+ 5 2762
= 2766 8
= 2762 1
* 51 2284
+ 52 2769
* 51 2292
+ 205 2771
= 2772 1
+ 1 2769
+ 5 2771
= 2775 8
= 2771 1
* 51 2283
+ 205 2778
* 51 2291
+ 563 2780
= 2781 1
+ 5 2778
+ 17 2780
= 2784 25
= 2780 1
* 51 2282
+ 205 2787
* 51 2290
+ 563 2789
= 2790 1
+ 5 2787
+ 17 2789
= 2793 25
= 2789 1
* 51 2281
+ 205 2796
* 51 2289
+ 563 2798
= 2799 1
+ 5 2796
+ 17 2798
= 2802 25
= 2798 1
* 51 582
+ 563 2805
* 51 613
+ 572 2807
= 2808 1
+ 17 2805
+ 87 2807
= 2811 685
= 2807 1
* 51 581
+ 98 2814
* 51 612
+ 101 2816
= 2817 1
+ 89 2814
+ 94 2816
= 2820 1307
= 2816 1
* 51 1307
+ 101 52
= 2823 2824
* 51 8
+ 205 52
= 2826 2827
all 2828
spec 71 51 152
spec 2829 89 2830
spec 2825 89 2831
subst 2822 1920 581 1933 2832
refl 2819
law 2834
subst 2821 2814 581 2833 2835
+ 1 2816
= 2817 2837
refl 2815
law 2839
subst 2838 98 89 492 2840
subst 2818 2819 582 2836 2841
spec 2825 581 2831
subst 2813 2815 582 2842 2843
refl 2810
law 2845
subst 2812 2805 582 2844 2846
+ 1 2807
= 2808 2848
refl 2806
law 2850
subst 2849 563 17 2243 2851
subst 2809 2810 2281 2847 2852
* 51 685
+ 572 52
= 2854 2855
spec 2829 17 2830
spec 2856 582 2857
subst 2804 2806 2281 2853 2858
refl 2801
law 2860
subst 2803 2796 2281 2859 2861
+ 1 2798
= 2799 2863
refl 2797
law 2865
subst 2864 205 5 2165 2866
subst 2800 2801 2282 2862 2867
* 51 25
+ 563 52
= 2869 2870
spec 2829 5 2830
spec 2871 2281 2872
subst 2795 2797 2282 2868 2873
refl 2792
law 2875
subst 2794 2787 2282 2874 2876
+ 1 2789
= 2790 2878
refl 2788
law 2880
subst 2879 205 5 2165 2881
subst 2791 2792 2283 2877 2882
spec 2871 2282 2872
subst 2786 2788 2283 2883 2884
refl 2783
law 2886
subst 2785 2778 2283 2885 2887
+ 1 2780
= 2781 2889
refl 2779
law 2891
subst 2890 205 5 2165 2892
subst 2782 2783 2284 2888 2893
spec 2871 2283 2872
subst 2777 2779 2284 2894 2895
refl 2774
law 2897
subst 2776 2769 2284 2896 2898
+ 1 2771
= 2772 2900
refl 2770
law 2902
subst 2901 52 1 246 2903
subst 2773 2774 2285 2899 2904
spec 2829 1 2830
spec 2828 2284 2906
subst 2768 2770 2285 2905 2907
refl 2765
law 2909
subst 2767 2760 2285 2908 2910
+ 1 2762
= 2763 2912
refl 2761
law 2914
subst 2913 52 1 246 2915
subst 2764 2765 2286 2911 2916
spec 2828 2285 2906
subst 2759 2761 2286 2917 2918
refl 2756
law 2920
subst 2758 2751 2286 2919 2921
+ 1 2753
= 2754 2923
refl 2752
law 2925
subst 2924 52 1 246 2926
subst 2755 2756 2287 2922 2927
spec 2828 2286 2906
subst 2750 2752 2287 2928 2929
refl 2747
law 2931
subst 2749 2742 2287 2930 2932
+ 1 2744
= 2745 2934
refl 2743
law 2936
subst 2935 2742 2287 2930 2937
subst 2746 2747 2298 2933 2938
spec 256 2287 263
subst 2297 2743 2298 2939 2940
subst 2297 2298 599 2741 2941
* 195 570
* 195 578
= 2944 231
= 578 1
+ 1 1990
+ 1 2947
+ 1 2948
+ 2949 582
+ 5 1997
+ 5 2951
+ 5 2952
+ 2953 613
= 2954 1
+ 2948 582
+ 1 2956
+ 2952 613
+ 5 2958
= 2959 8
= 2958 1
+ 2947 582
+ 1 2962
+ 2951 613
+ 5 2964
= 2965 8
= 2964 1
+ 1990 582
+ 1 2968
+ 1997 613
+ 5 2970
= 2971 8
= 2970 1
+ 1989 582
+ 5 2974
+ 1996 613
+ 17 2976
= 2977 25
= 2976 1
+ 1988 582
+ 5 2980
+ 1995 613
+ 17 2982
= 2983 25
+ 1995 1
= 2985 2033
spec 1711 17 1712
spec 2986 582 2987
refl 2981
law 2989
subst 2984 2980 2282 2988 2990
+ 1996 1
+ 17 2985
= 2992 2993
spec 1711 1988 1712
spec 2994 582 2995
subst 2979 2981 2283 2991 2996
refl 2975
law 2998
subst 2978 2974 2283 2997 2999
+ 1997 1
+ 17 2992
= 3001 3002
spec 1711 1989 1712
spec 3003 582 3004
subst 2973 2975 2284 3000 3005
refl 2969
law 3007
subst 2972 2968 2284 3006 3008
+ 2951 1
+ 5 3001
= 3010 3011
spec 22 1990 153
spec 3012 582 3013
subst 2967 2969 2285 3009 3014
refl 2963
law 3016
subst 2966 2962 2285 3015 3017
+ 2952 1
+ 5 3010
= 3019 3020
spec 22 2947 153
spec 3021 582 3022
subst 2961 2963 2286 3018 3023
refl 2957
law 3025
subst 2960 2956 2286 3024 3026
+ 2953 1
+ 5 3019
= 3028 3029
spec 22 2948 153
spec 3030 582 3031
subst 2955 2957 2287 3027 3032
+ 2949 569
+ 2953 577
= 3035 3028
= 577 1
= 577 1969
refl 569
law 3039
subst 3038 80 196 464 3040
subst 3037 1902 582 1946 3041
refl 3034
law 3043
subst 3036 569 582 3042 3044
+ 1 577
= 578 3046
= 576 1
+ 1990 114
+ 1997 120
= 3050 1
+ 1 1989
+ 1 3052
+ 1 3053
+ 5 3054
+ 5 1996
+ 5 3056
+ 5 3057
+ 17 3058
= 3059 1
+ 5 3053
+ 1 3061
+ 17 3057
+ 5 3063
= 3064 8
= 3063 1
+ 5 3052
+ 1 3067
+ 17 3056
+ 5 3069
= 3070 8
spec 32 1989 690
refl 3068
law 3073
subst 3071 3067 2947 3072 3074
spec 32 3052 690
subst 3066 3068 2948 3075 3076
refl 3062
law 3078
subst 3065 3061 2948 3077 3079
spec 32 3053 690
subst 3060 3062 2949 3080 3081
+ 1989 114
+ 5 3083
+ 1996 120
+ 17 3085
= 3086 25
= 3085 1
+ 1 1988
+ 1 3089
+ 1 3090
+ 5 3091
+ 5 1995
+ 5 3093
+ 5 3094
+ 17 3095
= 3096 1
+ 5 3090
+ 1 3098
+ 17 3094
+ 5 3100
= 3101 8
= 3100 1
+ 5 3089
+ 1 3104
+ 17 3093
+ 5 3106
= 3107 8
spec 32 1988 690
refl 3105
law 3110
subst 3108 3104 3052 3109 3111
spec 32 3089 690
subst 3103 3105 3053 3112 3113
refl 3099
law 3115
subst 3102 3098 3053 3114 3116
spec 32 3090 690
subst 3097 3099 3054 3117 3118
+ 1988 114
+ 5 3120
+ 1995 120
+ 17 3122
= 3123 25
= 3122 1
+ 1 42
+ 1 3126
+ 5 3127
+ 5 87
+ 5 3129
+ 5 3130
+ 17 3131
= 3132 1
+ 5 3126
+ 1 3134
+ 17 3130
+ 5 3136
= 3137 8
= 3136 1
+ 5 42
+ 1 3140
+ 17 3129
+ 5 3142
= 3143 8
spec 32 17 690
refl 3141
law 3146
subst 3144 3140 3089 3145 3147
spec 32 42 690
subst 3139 3141 3090 3148 3149
refl 3135
law 3151
subst 3138 3134 3090 3150 3152
spec 32 3126 690
subst 3133 3135 3091 3153 3154
+ 17 114
+ 5 3156
+ 87 120
+ 17 3158
= 3159 25
= 3158 1
+ 17 113
+ 1 3162
+ 87 119
+ 5 3164
= 3165 8
= 3164 1
+ 1 25
+ 5 1708
= 3169 8
spec 2097 1 2098
refl 3168
law 3172
subst 3170 25 42 3171 3173
spec 687 1 1153
subst 3167 3168 3126 3174 3175
refl 3163
law 3177
subst 3166 3162 3126 3176 3178
spec 687 113 1153
subst 3161 3163 3127 3179 3180
refl 3157
law 3182
subst 3160 3156 3127 3181 3183
spec 2986 114 2987
subst 3125 3157 3128 3184 3185
subst 3125 3128 3091 3155 3186
refl 3121
law 3188
subst 3124 3120 3091 3187 3189
spec 2994 114 2995
subst 3088 3121 3092 3190 3191
subst 3088 3092 3054 3119 3192
refl 3084
law 3194
subst 3087 3083 3054 3193 3195
spec 3003 114 3004
subst 3051 3084 3055 3196 3197
subst 3051 3055 2949 3082 3198
+ 1990 567
+ 1997 565
= 3201 3001
= 565 1
= 565 61
refl 567
law 3205
subst 3204 80 196 464 3206
subst 3203 222 114 278 3207
refl 3200
law 3209
subst 3202 567 114 3208 3210
+ 1 565
= 576 3212
= 575 1
+ 17 565
+ 87 574
= 3216 685
= 574 1
= 574 2221
refl 565
law 3220
subst 3219 80 196 464 3221
subst 3218 224 120 2187 3222
refl 3215
law 3224
subst 3217 565 120 3223 3225
+ 1 574
= 575 3227
= 573 1
+ 0 17
spec 3 17 152
= 573 2
refl 564
law 3233
subst 3232 563 17 2243 3234
subst 3229 3230 17 3231 3235
refl 566
law 3237
subst 3228 564 17 3236 3238
subst 3214 3215 2080 3226 3239
subst 3214 2080 1990 2109 3240
refl 568
law 3242
subst 3213 566 1990 3241 3243
subst 3048 3200 3049 3211 3244
subst 3048 3049 2949 3199 3245
refl 570
law 3247
subst 3047 568 2949 3246 3248
subst 2946 3034 2950 3045 3249
subst 2946 2950 2287 3033 3250
refl 2943
law 3252
subst 2945 570 2287 3251 3253
* 1 578
= 579 3255
refl 571
law 3257
subst 3256 79 195 459 3258
subst 580 2943 2288 3254 3259
subst 580 2288 599 2942 3260
subst 580 599 510 2280 3261
* 79 1
= 561 3263
refl 556
law 3265
subst 3264 555 570 152 3266
subst 562 571 510 3262 3267
+ 517 517
+ 84 3269
+ 84 3270
+ 84 3271
+ 84 3272
+ 84 3273
+ 84 3274
+ 87 3275
+ 87 3276
+ 87 3277
+ 87 3278
+ 87 3279
+ 87 3280
= 1 561
+ 84 517
+ 84 3283
+ 84 3284
+ 87 3285
+ 87 3286
+ 87 3287
* 195 3288
+ 517 89
+ 517 3290
+ 517 3291
+ 84 3292
+ 84 3293
+ 84 3294
* 195 3295
= 3296 1
+ 3288 3288
+ 3295 3295
= 3299 1
+ 3287 3288
+ 87 3301
+ 3294 3295
+ 84 3303
= 3304 1148
= 3303 1
+ 3286 3288
+ 87 3307
+ 3293 3295
+ 84 3309
= 3310 1148
= 3309 1
+ 3285 3288
+ 87 3313
+ 3292 3295
+ 84 3315
= 3316 1148
= 3315 1
+ 87 3274
+ 87 3319
+ 87 3320
+ 84 3321
+ 517 581
+ 517 3323
+ 517 3324
+ 517 3325
+ 517 3326
+ 84 3327
+ 84 3328
+ 84 3329
+ 517 3330
= 3331 1
+ 84 3320
+ 87 3333
+ 517 3329
+ 84 3335
= 3336 1148
= 3335 1
+ 84 3319
+ 87 3339
+ 517 3328
+ 84 3341
= 3342 1148
+ 517 1148
+ 517 1
+ 84 3345
= 3344 3346
+ 89 8
+ 89 1
+ 5 3349
= 3348 3350
all 3351
spec 34 84 152
spec 3352 87 3353
spec 3347 3274 3354
refl 3340
law 3356
subst 3343 3339 3276 3355 3357
spec 3347 3319 3354
subst 3338 3340 3277 3358 3359
refl 3334
law 3361
subst 3337 3333 3277 3360 3362
spec 3347 3320 3354
subst 3332 3334 3278 3363 3364
+ 3284 3288
+ 84 3366
+ 3291 3295
+ 517 3368
= 3369 3345
= 3368 1
+ 87 3273
+ 87 3372
+ 87 3373
+ 84 3374
+ 84 3326
+ 84 3376
+ 84 3377
+ 517 3378
= 3379 1
+ 84 3373
+ 87 3381
+ 517 3377
+ 84 3383
= 3384 1148
= 3383 1
+ 84 3372
+ 87 3387
+ 517 3376
+ 84 3389
= 3390 1148
spec 3347 3273 3354
refl 3388
law 3393
subst 3391 3387 3319 3392 3394
spec 3347 3372 3354
subst 3386 3388 3320 3395 3396
refl 3382
law 3398
subst 3385 3381 3320 3397 3399
spec 3347 3373 3354
subst 3380 3382 3321 3400 3401
+ 3283 3288
+ 84 3403
+ 3290 3295
+ 517 3405
= 3406 3345
= 3405 1
+ 87 3272
+ 87 3409
+ 87 3410
+ 84 3411
+ 84 3325
+ 84 3413
+ 84 3414
+ 517 3415
= 3416 1
+ 84 3410
+ 87 3418
+ 517 3414
+ 84 3420
= 3421 1148
= 3420 1
+ 84 3409
+ 87 3424
+ 517 3413
+ 84 3426
= 3427 1148
spec 3347 3272 3354
refl 3425
law 3430
subst 3428 3424 3372 3429 3431
spec 3347 3409 3354
subst 3423 3425 3373 3432 3433
refl 3419
law 3435
subst 3422 3418 3373 3434 3436
spec 3347 3410 3354
subst 3417 3419 3374 3437 3438
+ 517 3288
+ 84 3440
+ 89 3295
+ 517 3442
= 3443 3345
= 3442 1
+ 517 3287
+ 87 3446
+ 89 3294
+ 84 3448
= 3449 1148
= 3448 1
+ 517 3286
+ 87 3452
+ 89 3293
+ 84 3454
= 3455 1148
= 3454 1
+ 517 3285
+ 87 3458
+ 89 3292
+ 84 3460
= 3461 1148
= 3460 1
+ 517 3284
+ 84 3464
+ 89 3291
+ 517 3466
= 3467 3345
= 3466 1
+ 517 3283
+ 84 3470
+ 89 3290
+ 517 3472
= 3473 3345
+ 89 3345
+ 517 3349
= 3475 3476
all 1309
spec 34 517 152
spec 3478 84 3479
spec 3477 517 3480
refl 3471
law 3482
subst 3474 3470 3270 3481 3483
spec 3477 3283 3480
subst 3469 3471 3271 3484 3485
refl 3465
law 3487
subst 3468 3464 3271 3486 3488
spec 3477 3284 3480
subst 3463 3465 3272 3489 3490
refl 3459
law 3492
subst 3462 3458 3272 3491 3493
+ 89 1148
+ 84 3349
= 3495 3496
spec 3478 87 3479
spec 3497 3285 3498
subst 3457 3459 3409 3494 3499
refl 3453
law 3501
subst 3456 3452 3409 3500 3502
spec 3497 3286 3498
subst 3451 3453 3410 3503 3504
refl 3447
law 3506
subst 3450 3446 3410 3505 3507
spec 3497 3287 3498
subst 3445 3447 3411 3508 3509
refl 3441
law 3511
subst 3444 3440 3411 3510 3512
+ 3290 1
= 3514 3476
+ 89 5
+ 3516 1
= 3517 3348
all 3518
spec 23 84 152
spec 3519 517 3520
spec 3515 3288 3521
subst 3408 3441 3412 3513 3522
subst 3408 3412 3374 3439 3523
refl 3404
law 3525
subst 3407 3403 3374 3524 3526
+ 3291 1
+ 517 3514
= 3528 3529
spec 3519 3283 3520
spec 3530 3288 3531
subst 3371 3404 3375 3527 3532
subst 3371 3375 3321 3402 3533
refl 3367
law 3535
subst 3370 3366 3321 3534 3536
+ 3292 1
+ 517 3528
= 3538 3539
spec 3519 3284 3520
spec 3540 3288 3541
subst 3318 3367 3322 3537 3542
subst 3318 3322 3278 3365 3543
refl 3314
law 3545
subst 3317 3313 3278 3544 3546
+ 3293 1
+ 84 3538
= 3548 3549
+ 517 5
+ 3551 1
+ 517 8
= 3552 3553
all 3554
spec 23 87 152
spec 3555 3285 3556
spec 3550 3288 3557
subst 3312 3314 3279 3547 3558
refl 3308
law 3560
subst 3311 3307 3279 3559 3561
+ 3294 1
+ 84 3548
= 3563 3564
spec 3555 3286 3556
spec 3565 3288 3566
subst 3306 3308 3280 3562 3567
refl 3302
law 3569
subst 3305 3301 3280 3568 3570
+ 3295 1
+ 84 3563
= 3572 3573
spec 3555 3287 3556
spec 3574 3288 3575
subst 3300 3302 3281 3571 3576
* 51 3288
+ 3578 3578
* 51 3295
+ 3580 3580
= 3581 1
+ 3288 3578
+ 3295 3580
= 3584 3572
= 3580 1
* 51 3287
+ 572 3587
* 51 84
* 51 3294
+ 3589 3590
= 3591 1
+ 87 3587
+ 84 3590
= 3594 1148
= 3590 1
* 51 3286
+ 572 3597
* 51 3293
+ 3589 3599
= 3600 1
+ 87 3597
+ 84 3599
= 3603 1148
= 3599 1
* 51 3285
+ 572 3606
* 51 3292
+ 3589 3608
= 3609 1
+ 87 3606
+ 84 3608
= 3612 1148
= 3608 1
* 51 3284
+ 3589 3615
* 51 3291
+ 550 3617
= 3618 1
+ 84 3615
+ 517 3617
= 3621 3345
= 3617 1
* 51 3283
+ 3589 3624
* 51 3290
+ 550 3626
= 3627 1
+ 84 3624
+ 517 3626
= 3630 3345
= 3626 1
+ 3589 550
+ 550 98
= 3634 1
+ 84 550
+ 517 98
= 3637 3345
spec 53 517 152
refl 3636
law 3640
subst 3638 550 517 3639 3641
+ 1 98
= 3634 3643
spec 53 84 152
refl 3633
law 3646
subst 3644 3589 84 3645 3647
subst 3635 3636 3283 3642 3648
* 51 3345
+ 550 52
= 3650 3651
spec 2829 84 2830
spec 3652 517 3653
subst 3632 3633 3283 3649 3654
refl 3629
law 3656
subst 3631 3624 3283 3655 3657
+ 1 3626
= 3627 3659
refl 3625
law 3661
subst 3660 3589 84 3645 3662
subst 3628 3629 3284 3658 3663
spec 3652 3283 3653
subst 3623 3625 3284 3664 3665
refl 3620
law 3667
subst 3622 3615 3284 3666 3668
+ 1 3617
= 3618 3670
refl 3616
law 3672
subst 3671 3589 84 3645 3673
subst 3619 3620 3285 3669 3674
spec 3652 3284 3653
subst 3614 3616 3285 3675 3676
refl 3611
law 3678
subst 3613 3606 3285 3677 3679
+ 1 3608
= 3609 3681
spec 53 87 152
refl 3607
law 3684
subst 3682 572 87 3683 3685
subst 3610 3611 3286 3680 3686
* 51 1148
+ 3589 52
= 3688 3689
spec 2829 87 2830
spec 3690 3285 3691
subst 3605 3607 3286 3687 3692
refl 3602
law 3694
subst 3604 3597 3286 3693 3695
+ 1 3599
= 3600 3697
refl 3598
law 3699
subst 3698 572 87 3683 3700
subst 3601 3602 3287 3696 3701
spec 3690 3286 3691
subst 3596 3598 3287 3702 3703
refl 3593
law 3705
subst 3595 3587 3287 3704 3706
+ 1 3590
= 3591 3708
refl 3588
law 3710
subst 3709 572 87 3683 3711
subst 3592 3593 3288 3707 3712
spec 3690 3287 3691
subst 3586 3588 3288 3713 3714
refl 3583
law 3716
subst 3585 3578 3288 3715 3717
+ 1 3580
= 3581 3719
refl 3579
law 3721
subst 3720 3578 3288 3715 3722
subst 3582 3583 3298 3718 3723
spec 256 3288 263
subst 3297 3579 3298 3724 3725
subst 3297 3298 3281 3577 3726
* 195 555
* 195 560
= 3729 231
= 560 1
+ 87 1783
+ 3285 3732
+ 84 84
+ 84 3734
+ 3292 3735
= 3736 1
+ 87 3284
+ 87 3738
+ 87 3739
+ 84 3740
+ 84 3291
+ 84 3742
+ 84 3743
+ 517 3744
= 3745 1
+ 84 3739
+ 87 3747
+ 517 3743
+ 84 3749
= 3750 1148
= 3749 1
+ 84 3738
+ 87 3753
+ 517 3742
+ 84 3755
= 3756 1148
spec 3347 3284 3354
refl 3754
law 3759
subst 3757 3753 3286 3758 3760
spec 3347 3738 3354
subst 3752 3754 3287 3761 3762
refl 3748
law 3764
subst 3751 3747 3287 3763 3765
spec 3347 3739 3354
subst 3746 3748 3288 3766 3767
+ 3284 3732
+ 84 3769
+ 3291 3735
+ 517 3771
= 3772 3345
= 3771 1
+ 87 3283
+ 87 3775
+ 87 3776
+ 84 3777
+ 84 3290
+ 84 3779
+ 84 3780
+ 517 3781
= 3782 1
+ 84 3776
+ 87 3784
+ 517 3780
+ 84 3786
= 3787 1148
= 3786 1
+ 84 3775
+ 87 3790
+ 517 3779
+ 84 3792
= 3793 1148
spec 3347 3283 3354
refl 3791
law 3796
subst 3794 3790 3738 3795 3797
spec 3347 3775 3354
subst 3789 3791 3739 3798 3799
refl 3785
law 3801
subst 3788 3784 3739 3800 3802
spec 3347 3776 3354
subst 3783 3785 3740 3803 3804
+ 3283 3732
+ 84 3806
+ 3290 3735
+ 517 3808
= 3809 3345
= 3808 1
+ 87 517
+ 87 3812
+ 87 3813
+ 84 3814
+ 84 89
+ 84 3816
+ 84 3817
+ 517 3818
= 3819 1
+ 84 3813
+ 87 3821
+ 517 3817
+ 84 3823
= 3824 1148
= 3823 1
+ 84 3812
+ 87 3827
+ 517 3816
+ 84 3829
= 3830 1148
spec 3347 517 3354
refl 3828
law 3833
subst 3831 3827 3775 3832 3834
spec 3347 3812 3354
subst 3826 3828 3776 3835 3836
refl 3822
law 3838
subst 3825 3821 3776 3837 3839
spec 3347 3813 3354
subst 3820 3822 3777 3840 3841
+ 517 3732
+ 84 3843
+ 89 3735
+ 517 3845
= 3846 3345
= 3845 1
+ 517 1783
+ 87 3849
+ 89 3734
+ 84 3851
= 3852 1148
= 3851 1
+ 517 87
+ 87 3855
+ 89 84
+ 84 3857
= 3858 1148
= 3349 104
spec 15 517 152
spec 3860 87 3861
refl 3856
law 3863
subst 3859 3855 3812 3862 3864
spec 3497 87 3498
subst 3854 3856 3813 3865 3866
refl 3850
law 3868
subst 3853 3849 3813 3867 3869
spec 3497 1783 3498
subst 3848 3850 3814 3870 3871
refl 3844
law 3873
subst 3847 3843 3814 3872 3874
spec 3515 3732 3521
subst 3811 3844 3815 3875 3876
subst 3811 3815 3777 3842 3877
refl 3807
law 3879
subst 3810 3806 3777 3878 3880
spec 3530 3732 3531
subst 3774 3807 3778 3881 3882
subst 3774 3778 3740 3805 3883
refl 3770
law 3885
subst 3773 3769 3740 3884 3886
spec 3540 3732 3541
subst 3737 3770 3741 3887 3888
subst 3737 3741 3288 3768 3889
+ 3285 554
+ 3292 552
= 3892 3538
= 552 1
* 196 87
* 196 84
= 3896 1
+ 572 2237
* 195 84
+ 3589 3899
= 3900 1
+ 87 2237
+ 84 3899
= 3903 1148
= 3899 1
+ 3589 3589
= 3906 1
+ 84 3589
= 3908 1148
refl 2241
law 3910
subst 3909 572 87 3683 3911
+ 1 3589
= 3906 3913
refl 2239
law 3915
subst 3914 572 87 3683 3916
subst 3907 2241 1783 3912 3917
spec 256 87 263
subst 3905 2239 1783 3918 3919
refl 3902
law 3921
subst 3904 2237 1783 3920 3922
+ 1 3899
= 3900 3924
refl 3898
law 3926
subst 3925 572 87 3683 3927
subst 3901 3902 3732 3923 3928
spec 275 87 276
subst 3897 3898 3732 3929 3930
* 1 84
= 552 3932
refl 554
law 3934
subst 3933 80 196 464 3935
subst 3894 3895 3732 3931 3936
refl 3891
law 3938
subst 3893 554 3732 3937 3939
+ 1 552
= 560 3941
= 559 1
+ 517 3735
+ 517 3269
+ 89 3945
= 3946 1
+ 517 3734
+ 84 3948
+ 89 3269
+ 517 3950
= 3951 3345
= 3950 1
+ 517 84
+ 84 3954
+ 89 517
+ 517 3956
= 3957 3345
spec 3860 84 3861
refl 3955
law 3960
subst 3958 3954 3283 3959 3961
spec 3477 84 3480
subst 3953 3955 3284 3962 3963
refl 3949
law 3965
subst 3952 3948 3284 3964 3966
spec 3477 3734 3480
subst 3947 3949 3285 3967 3968
+ 517 552
+ 89 558
= 3971 3349
= 558 1
* 196 517
= 3974 1
* 195 517
+ 550 3976
= 3977 1
+ 517 3976
= 3979 3345
= 3976 1
+ 550 550
= 3982 1
+ 517 550
= 3984 3345
refl 3908
law 3986
subst 3985 3589 84 3645 3987
+ 1 550
= 3982 3989
refl 3906
law 3991
subst 3990 3589 84 3645 3992
subst 3983 3908 3734 3988 3993
spec 256 84 263
subst 3981 3906 3734 3994 3995
refl 3903
law 3997
subst 3980 3899 3734 3996 3998
+ 1 3976
= 3977 4000
refl 3900
law 4002
subst 4001 3589 84 3645 4003
subst 3978 3903 3735 3999 4004
spec 275 84 276
subst 3975 3900 3735 4005 4006
* 1 517
= 558 4008
refl 552
law 4010
subst 4009 80 196 464 4011
subst 3973 3896 3735 4007 4012
refl 3970
law 4014
subst 3972 552 3735 4013 4015
+ 1 558
= 559 4017
= 557 1
+ 0 517
spec 3 517 152
= 557 2
refl 551
law 4023
subst 4022 550 517 3639 4024
subst 4019 4020 517 4021 4025
refl 553
law 4027
subst 4018 551 517 4026 4028
subst 3943 3970 3944 4016 4029
subst 3943 3944 3285 3969 4030
refl 555
law 4032
subst 3942 553 3285 4031 4033
subst 3731 3891 3733 3940 4034
subst 3731 3733 3288 3890 4035
refl 3728
law 4037
subst 3730 555 3288 4036 4038
* 1 560
= 561 4040
subst 4041 79 195 459 3266
subst 562 3728 3289 4039 4042
subst 562 3289 3281 3727 4043
subst 3282 556 3281 4044 3266
+ 87 3732
+ 87 4046
+ 87 4047
+ 3275 4048
+ 517 3327
+ 84 3735
+ 84 4051
+ 84 4052
+ 4050 4053
= 4054 1
+ 87 3321
+ 87 4056
+ 87 4057
+ 84 4058
+ 84 3330
+ 84 4060
+ 84 4061
+ 517 4062
= 4063 1
+ 84 4057
+ 87 4065
+ 517 4061
+ 84 4067
= 4068 1148
= 4067 1
+ 84 4056
+ 87 4071
+ 517 4060
+ 84 4073
= 4074 1148
= 4073 1
+ 87 3322
+ 84 3331
= 4078 1148
refl 4077
law 4080
subst 4079 3322 3278 3365 4081
spec 3347 3321 3354
subst 4076 4077 3279 4082 4083
refl 4072
law 4085
subst 4075 4071 3279 4084 4086
spec 3347 4056 3354
subst 4070 4072 3280 4087 4088
refl 4066
law 4090
subst 4069 4065 3280 4089 4091
spec 3347 4057 3354
subst 4064 4066 3281 4092 4093
+ 3274 4048
+ 84 4095
+ 3327 4053
+ 517 4097
= 4098 3345
= 4097 1
+ 87 3374
+ 87 4101
+ 87 4102
+ 84 4103
+ 84 3378
+ 84 4105
+ 84 4106
+ 517 4107
= 4108 1
+ 84 4102
+ 87 4110
+ 517 4106
+ 84 4112
= 4113 1148
= 4112 1
+ 84 4101
+ 87 4116
+ 517 4105
+ 84 4118
= 4119 1148
= 4118 1
+ 87 3375
+ 84 3379
= 4123 1148
refl 4122
law 4125
subst 4124 3375 3321 3402 4126
spec 3347 3374 3354
subst 4121 4122 4056 4127 4128
refl 4117
law 4130
subst 4120 4116 4056 4129 4131
spec 3347 4101 3354
subst 4115 4117 4057 4132 4133
refl 4111
law 4135
subst 4114 4110 4057 4134 4136
spec 3347 4102 3354
subst 4109 4111 4058 4137 4138
+ 3273 4048
+ 84 4140
+ 3326 4053
+ 517 4142
= 4143 3345
= 4142 1
+ 87 3411
+ 87 4146
+ 87 4147
+ 84 4148
+ 84 3415
+ 84 4150
+ 84 4151
+ 517 4152
= 4153 1
+ 84 4147
+ 87 4155
+ 517 4151
+ 84 4157
= 4158 1148
= 4157 1
+ 84 4146
+ 87 4161
+ 517 4150
+ 84 4163
= 4164 1148
= 4163 1
+ 87 3412
+ 84 3416
= 4168 1148
refl 4167
law 4170
subst 4169 3412 3374 3439 4171
spec 3347 3411 3354
subst 4166 4167 4101 4172 4173
refl 4162
law 4175
subst 4165 4161 4101 4174 4176
spec 3347 4146 3354
subst 4160 4162 4102 4177 4178
refl 4156
law 4180
subst 4159 4155 4102 4179 4181
spec 3347 4147 3354
subst 4154 4156 4103 4182 4183
+ 3272 4048
+ 84 4185
+ 3325 4053
+ 517 4187
= 4188 3345
= 4187 1
+ 87 3271
+ 87 4191
+ 87 4192
+ 87 4193
+ 87 4194
+ 87 4195
+ 84 4196
+ 84 3324
+ 84 4198
+ 84 4199
+ 84 4200
+ 84 4201
+ 84 4202
+ 517 4203
= 4204 1
+ 84 4195
+ 87 4206
+ 517 4202
+ 84 4208
= 4209 1148
= 4208 1
+ 84 4194
+ 87 4212
+ 517 4201
+ 84 4214
= 4215 1148
= 4214 1
+ 84 4193
+ 87 4218
+ 517 4200
+ 84 4220
= 4221 1148
= 4220 1
+ 84 4192
+ 87 4224
+ 517 4199
+ 84 4226
= 4227 1148
= 4226 1
+ 84 4191
+ 87 4230
+ 517 4198
+ 84 4232
= 4233 1148
spec 3347 3271 3354
refl 4231
law 4236
subst 4234 4230 3409 4235 4237
spec 3347 4191 3354
subst 4229 4231 3410 4238 4239
refl 4225
law 4241
subst 4228 4224 3410 4240 4242
spec 3347 4192 3354
subst 4223 4225 3411 4243 4244
refl 4219
law 4246
subst 4222 4218 3411 4245 4247
spec 3347 4193 3354
subst 4217 4219 4146 4248 4249
refl 4213
law 4251
subst 4216 4212 4146 4250 4252
spec 3347 4194 3354
subst 4211 4213 4147 4253 4254
refl 4207
law 4256
subst 4210 4206 4147 4255 4257
spec 3347 4195 3354
subst 4205 4207 4148 4258 4259
+ 3271 4048
+ 84 4261
+ 3324 4053
+ 517 4263
= 4264 3345
= 4263 1
+ 87 3270
+ 87 4267
+ 87 4268
+ 87 4269
+ 87 4270
+ 87 4271
+ 84 4272
+ 84 3323
+ 84 4274
+ 84 4275
+ 84 4276
+ 84 4277
+ 84 4278
+ 517 4279
= 4280 1
+ 84 4271
+ 87 4282
+ 517 4278
+ 84 4284
= 4285 1148
= 4284 1
+ 84 4270
+ 87 4288
+ 517 4277
+ 84 4290
= 4291 1148
= 4290 1
+ 84 4269
+ 87 4294
+ 517 4276
+ 84 4296
= 4297 1148
= 4296 1
+ 84 4268
+ 87 4300
+ 517 4275
+ 84 4302
= 4303 1148
= 4302 1
+ 84 4267
+ 87 4306
+ 517 4274
+ 84 4308
= 4309 1148
spec 3347 3270 3354
refl 4307
law 4312
subst 4310 4306 4191 4311 4313
spec 3347 4267 3354
subst 4305 4307 4192 4314 4315
refl 4301
law 4317
subst 4304 4300 4192 4316 4318
spec 3347 4268 3354
subst 4299 4301 4193 4319 4320
refl 4295
law 4322
subst 4298 4294 4193 4321 4323
spec 3347 4269 3354
subst 4293 4295 4194 4324 4325
refl 4289
law 4327
subst 4292 4288 4194 4326 4328
spec 3347 4270 3354
subst 4287 4289 4195 4329 4330
refl 4283
law 4332
subst 4286 4282 4195 4331 4333
spec 3347 4271 3354
subst 4281 4283 4196 4334 4335
+ 3270 4048
+ 84 4337
+ 3323 4053
+ 517 4339
= 4340 3345
= 4339 1
+ 87 3269
+ 87 4343
+ 87 4344
+ 87 4345
+ 87 4346
+ 87 4347
+ 84 4348
+ 84 581
+ 84 4350
+ 84 4351
+ 84 4352
+ 84 4353
+ 84 4354
+ 517 4355
= 4356 1
+ 84 4347
+ 87 4358
+ 517 4354
+ 84 4360
= 4361 1148
= 4360 1
+ 84 4346
+ 87 4364
+ 517 4353
+ 84 4366
= 4367 1148
= 4366 1
+ 84 4345
+ 87 4370
+ 517 4352
+ 84 4372
= 4373 1148
= 4372 1
+ 84 4344
+ 87 4376
+ 517 4351
+ 84 4378
= 4379 1148
= 4378 1
+ 84 4343
+ 87 4382
+ 517 4350
+ 84 4384
= 4385 1148
spec 3347 3269 3354
refl 4383
law 4388
subst 4386 4382 4267 4387 4389
spec 3347 4343 3354
subst 4381 4383 4268 4390 4391
refl 4377
law 4393
subst 4380 4376 4268 4392 4394
spec 3347 4344 3354
subst 4375 4377 4269 4395 4396
refl 4371
law 4398
subst 4374 4370 4269 4397 4399
spec 3347 4345 3354
subst 4369 4371 4270 4400 4401
refl 4365
law 4403
subst 4368 4364 4270 4402 4404
spec 3347 4346 3354
subst 4363 4365 4271 4405 4406
refl 4359
law 4408
subst 4362 4358 4271 4407 4409
spec 3347 4347 3354
subst 4357 4359 4272 4410 4411
+ 3269 4048
+ 84 4413
+ 581 4053
+ 517 4415
= 4416 3345
= 4415 1
+ 87 3814
+ 87 4419
+ 87 4420
+ 517 4421
+ 84 3818
+ 84 4423
+ 84 4424
+ 89 4425
= 4426 1
+ 517 4420
+ 87 4428
+ 89 4424
+ 84 4430
= 4431 1148
= 4430 1
+ 517 4419
+ 87 4434
+ 89 4423
+ 84 4436
= 4437 1148
= 4436 1
+ 517 3814
+ 87 4440
+ 89 3818
+ 84 4442
= 4443 1148
= 4442 1
+ 517 3813
+ 87 4446
+ 89 3817
+ 84 4448
= 4449 1148
= 4448 1
+ 517 3812
+ 87 4452
+ 89 3816
+ 84 4454
= 4455 1148
spec 3497 517 3498
refl 4453
law 4458
subst 4456 4452 4343 4457 4459
spec 3497 3812 3498
subst 4451 4453 4344 4460 4461
refl 4447
law 4463
subst 4450 4446 4344 4462 4464
spec 3497 3813 3498
subst 4445 4447 4345 4465 4466
refl 4441
law 4468
subst 4444 4440 4345 4467 4469
spec 3497 3814 3498
subst 4439 4441 4346 4470 4471
refl 4435
law 4473
subst 4438 4434 4346 4472 4474
spec 3497 4419 3498
subst 4433 4435 4347 4475 4476
refl 4429
law 4478
subst 4432 4428 4347 4477 4479
spec 3497 4420 3498
subst 4427 4429 4348 4480 4481
+ 517 4048
+ 517 4483
+ 89 4053
+ 89 4485
= 4486 3349
= 4485 1
+ 517 4047
+ 87 4489
+ 89 4052
+ 84 4491
= 4492 1148
= 4491 1
+ 517 4046
+ 87 4495
+ 89 4051
+ 84 4497
= 4498 1148
= 4497 1
+ 87 3843
+ 84 3845
= 4502 1148
refl 4501
law 4504
subst 4503 3843 3814 3872 4505
spec 3497 3732 3498
subst 4500 4501 4419 4506 4507
refl 4496
law 4509
subst 4499 4495 4419 4508 4510
spec 3497 4046 3498
subst 4494 4496 4420 4511 4512
refl 4490
law 4514
subst 4493 4489 4420 4513 4515
spec 3497 4047 3498
subst 4488 4490 4421 4516 4517
refl 4484
law 4519
subst 4487 4483 4421 4518 4520
+ 581 1
+ 89 3349
= 4522 4523
+ 94 5
+ 4525 1
= 4526 1306
all 4527
spec 23 517 152
spec 4528 517 4529
spec 4524 4048 4530
subst 4418 4484 4422 4521 4531
subst 4418 4422 4348 4482 4532
refl 4414
law 4534
subst 4417 4413 4348 4533 4535
+ 3323 1
+ 517 4522
= 4537 4538
spec 3519 3269 3520
spec 4539 4048 4540
subst 4342 4414 4349 4536 4541
subst 4342 4349 4272 4412 4542
refl 4338
law 4544
subst 4341 4337 4272 4543 4545
+ 3324 1
+ 517 4537
= 4547 4548
spec 3519 3270 3520
spec 4549 4048 4550
subst 4266 4338 4273 4546 4551
subst 4266 4273 4196 4336 4552
refl 4262
law 4554
subst 4265 4261 4196 4553 4555
+ 3325 1
+ 517 4547
= 4557 4558
spec 3519 3271 3520
spec 4559 4048 4560
subst 4190 4262 4197 4556 4561
subst 4190 4197 4148 4260 4562
refl 4186
law 4564
subst 4189 4185 4148 4563 4565
+ 3326 1
+ 517 4557
= 4567 4568
spec 3519 3272 3520
spec 4569 4048 4570
subst 4145 4186 4149 4566 4571
subst 4145 4149 4103 4184 4572
refl 4141
law 4574
subst 4144 4140 4103 4573 4575
+ 3327 1
+ 517 4567
= 4577 4578
spec 3519 3273 3520
spec 4579 4048 4580
subst 4100 4141 4104 4576 4581
subst 4100 4104 4058 4139 4582
refl 4096
law 4584
subst 4099 4095 4058 4583 4585
+ 4050 1
+ 517 4577
= 4587 4588
spec 3519 3274 3520
spec 4589 4048 4590
subst 4055 4096 4059 4586 4591
subst 4055 4059 3281 4094 4592
+ 3275 88
+ 4050 85
= 4595 4587
* 199 87
* 199 84
= 4598 1
* 198 87
+ 572 4600
* 198 84
+ 3589 4602
= 4603 1
+ 87 4600
+ 84 4602
= 4606 1148
= 4602 1
* 197 87
+ 572 4609
* 197 84
+ 3589 4611
= 4612 1
+ 87 4609
+ 84 4611
= 4615 1148
= 4611 1
+ 572 3895
+ 3589 3896
= 4619 1
+ 87 3895
+ 84 3896
= 4622 1148
refl 4621
law 4624
subst 4623 3895 3732 3931 4625
+ 1 3896
= 4619 4627
refl 4618
law 4629
subst 4628 572 87 3683 4630
subst 4620 4621 4046 4626 4631
spec 288 87 289
subst 4617 4618 4046 4632 4633
refl 4614
law 4635
subst 4616 4609 4046 4634 4636
+ 1 4611
= 4612 4638
refl 4610
law 4640
subst 4639 572 87 3683 4641
subst 4613 4614 4047 4637 4642
spec 301 87 302
subst 4608 4610 4047 4643 4644
refl 4605
law 4646
subst 4607 4600 4047 4645 4647
+ 1 4602
= 4603 4649
refl 4601
law 4651
subst 4650 572 87 3683 4652
subst 4604 4605 4048 4648 4653
spec 314 87 315
subst 4599 4601 4048 4654 4655
= 85 3932
refl 88
law 4658
subst 4657 83 199 479 4659
subst 86 4597 4048 4656 4660
refl 4594
law 4662
subst 4596 88 4048 4661 4663
+ 1 85
= 548 4665
= 547 1
+ 3269 4053
+ 517 3945
+ 517 4669
+ 517 4670
+ 581 4671
= 4672 1
+ 84 3285
+ 84 4674
+ 84 4675
+ 517 4676
+ 517 3292
+ 517 4678
+ 517 4679
+ 89 4680
= 4681 1
+ 517 4675
+ 84 4683
+ 89 4679
+ 517 4685
= 4686 3345
= 4685 1
+ 517 4674
+ 84 4689
+ 89 4678
+ 517 4691
= 4692 3345
= 4691 1
+ 84 3458
+ 517 3460
= 4696 3345
refl 4695
law 4698
subst 4697 3458 3272 3491 4699
spec 3477 3285 3480
subst 4694 4695 3273 4700 4701
refl 4690
law 4703
subst 4693 4689 3273 4702 4704
spec 3477 4674 3480
subst 4688 4690 3274 4705 4706
refl 4684
law 4708
subst 4687 4683 3274 4707 4709
spec 3477 4675 3480
subst 4682 4684 3275 4710 4711
+ 517 4053
+ 517 4713
+ 89 4671
+ 89 4715
= 4716 3349
= 4715 1
+ 517 4052
+ 84 4719
+ 89 4670
+ 517 4721
= 4722 3345
= 4721 1
+ 517 4051
+ 84 4725
+ 89 4669
+ 517 4727
= 4728 3345
= 4727 1
+ 84 3944
+ 517 3946
= 4732 3345
refl 4731
law 4734
subst 4733 3944 3285 3969 4735
spec 3477 3735 3480
subst 4730 4731 4674 4736 4737
refl 4726
law 4739
subst 4729 4725 4674 4738 4740
spec 3477 4051 3480
subst 4724 4726 4675 4741 4742
refl 4720
law 4744
subst 4723 4719 4675 4743 4745
spec 3477 4052 3480
subst 4718 4720 4676 4746 4747
refl 4714
law 4749
subst 4717 4713 4676 4748 4750
spec 4524 4053 4530
subst 4673 4714 4677 4751 4752
subst 4673 4677 3275 4712 4753
+ 3269 541
+ 581 546
= 4756 4522
= 546 1
* 196 3734
* 196 3269
= 4760 1
+ 3734 4051
+ 3269 1
+ 517 3345
= 4763 4764
spec 3519 84 3520
spec 4765 4051 4766
* 51 3734
* 195 3734
+ 4768 4769
* 51 3269
* 195 3269
+ 4771 4772
= 4773 1
+ 3734 4769
+ 3269 4772
= 4776 4763
= 4772 1
+ 3734 3734
spec 4765 3734 4766
+ 4768 4768
+ 4771 4771
= 4782 1
+ 3734 4768
+ 3269 4771
= 4785 4763
= 4771 1
spec 3652 84 3653
subst 4787 3906 3734 3994 4788
refl 4784
law 4790
subst 4786 4768 3734 4789 4791
+ 1 4771
= 4782 4793
refl 4781
law 4795
subst 4794 4768 3734 4789 4796
subst 4783 4784 4779 4792 4797
spec 256 3734 263
subst 4778 4781 4779 4798 4799
subst 4778 4779 4051 4780 4800
refl 4775
law 4802
subst 4777 4769 4051 4801 4803
+ 1 4772
= 4773 4805
refl 4770
law 4807
subst 4806 4768 3734 4789 4808
subst 4774 4775 4762 4804 4809
spec 275 3734 276
subst 4761 4770 4762 4810 4811
subst 4761 4762 4053 4767 4812
* 196 540
* 196 538
= 4815 222
= 538 1
= 538 4008
refl 540
law 4819
subst 4818 79 195 459 4820
subst 4817 3899 3734 3996 4821
refl 4814
law 4823
subst 4816 540 3734 4822 4824
* 1 538
= 546 4826
refl 541
law 4828
subst 4827 80 196 464 4829
subst 4758 4814 4759 4825 4830
subst 4758 4759 4053 4813 4831
refl 4755
law 4833
subst 4757 541 4053 4832 4834
+ 1 546
= 547 4836
= 545 1
+ 0 3269
spec 3 3269 152
= 545 2
= 544 1
= 1911 1
= 1920 1
= 1923 3349
refl 3984
law 4846
subst 4845 550 517 3639 4847
= 1920 3643
refl 3982
law 4850
subst 4849 550 517 3639 4851
subst 4844 3984 3269 4848 4852
spec 256 517 263
subst 4843 3982 3269 4853 4854
* 1 89
= 544 4856
refl 538
law 4858
subst 4857 79 195 459 4859
subst 4842 3976 3269 4855 4860
refl 539
law 4862
subst 4841 538 3269 4861 4863
subst 4838 4839 3269 4840 4864
refl 542
law 4866
subst 4837 539 3269 4865 4867
subst 4667 4755 4668 4835 4868
subst 4667 4668 3275 4754 4869
refl 543
law 4871
subst 4666 542 3275 4870 4872
subst 549 4594 4049 4664 4873
subst 549 4049 3281 4593 4874
subst 549 3281 556 4045 4875
subst 549 556 510 3268 4876
+ 0 3263
+ 4878 546
+ 4879 85
= 536 4880
+ 17 89
= 1 89
refl 517
law 4884
subst 4883 517 4882 152 4885
+ 87 94
* 79 4887
+ 0 4888
+ 4889 567
+ 4890 85
= 536 4891
* 79 5
+ 4893 89
= 1 538
subst 4895 540 4894 152 4820
+ 87 584
+ 87 4897
+ 87 4898
+ 87 4899
+ 87 4900
+ 87 4901
+ 17 4902
+ 17 4903
+ 5 4904
+ 5 4905
+ 5 4906
+ 5 4907
+ 5 4908
+ 5 4909
* 79 4882
+ 0 4911
* 80 4894
+ 4912 4913
+ 4914 88
+ 504 94
* 80 4916
+ 4889 4917
+ 4918 85
= 1 4919
= 4919 1
+ 610 4048
+ 623 4053
= 4923 1
+ 609 4048
+ 5 4925
+ 622 4053
+ 17 4927
= 4928 25
= 4927 1
+ 608 4048
+ 5 4931
+ 621 4053
+ 17 4933
= 4934 25
= 4933 1
+ 607 4048
+ 5 4937
+ 620 4053
+ 17 4939
= 4940 25
= 4939 1
+ 606 4048
+ 5 4943
+ 619 4053
+ 17 4945
= 4946 25
= 4945 1
+ 605 4048
+ 5 4949
+ 618 4053
+ 17 4951
= 4952 25
= 4951 1
+ 604 4048
+ 5 4955
+ 617 4053
+ 17 4957
= 4958 25
= 4957 1
+ 603 4048
+ 17 4961
+ 616 4053
+ 87 4963
= 4964 685
= 4963 1
+ 584 4048
+ 17 4967
+ 615 4053
+ 87 4969
= 4970 685
= 4969 1
+ 87 583
+ 87 4973
+ 87 4974
+ 87 4975
+ 87 4976
+ 87 4977
+ 89 4978
+ 84 614
+ 84 4980
+ 84 4981
+ 84 4982
+ 84 4983
+ 84 4984
+ 94 4985
= 4986 1
+ 89 4977
+ 87 4988
+ 94 4984
+ 84 4990
= 4991 1148
= 4990 1
+ 89 4976
+ 87 4994
+ 94 4983
+ 84 4996
= 4997 1148
= 4996 1
+ 89 4975
+ 87 5000
+ 94 4982
+ 84 5002
= 5003 1148
= 5002 1
+ 89 4974
+ 87 5006
+ 94 4981
+ 84 5008
= 5009 1148
= 5008 1
+ 89 4973
+ 87 5012
+ 94 4980
+ 84 5014
= 5015 1148
+ 94 1148
+ 84 1307
= 5017 5018
spec 1314 87 1315
spec 5019 583 5020
refl 5013
law 5022
subst 5016 5012 4897 5021 5023
spec 5019 4973 5020
subst 5011 5013 4898 5024 5025
refl 5007
law 5027
subst 5010 5006 4898 5026 5028
spec 5019 4974 5020
subst 5005 5007 4899 5029 5030
refl 5001
law 5032
subst 5004 5000 4899 5031 5033
spec 5019 4975 5020
subst 4999 5001 4900 5034 5035
refl 4995
law 5037
subst 4998 4994 4900 5036 5038
spec 5019 4976 5020
subst 4993 4995 4901 5039 5040
refl 4989
law 5042
subst 4992 4988 4901 5041 5043
spec 5019 4977 5020
subst 4987 4989 4902 5044 5045
+ 583 4048
+ 89 5047
+ 614 4053
+ 94 5049
= 5050 1307
= 5049 1
+ 87 582
+ 87 5053
+ 87 5054
+ 87 5055
+ 87 5056
+ 87 5057
+ 89 5058
+ 84 613
+ 84 5060
+ 84 5061
+ 84 5062
+ 84 5063
+ 84 5064
+ 94 5065
= 5066 1
+ 89 5057
+ 87 5068
+ 94 5064
+ 84 5070
= 5071 1148
= 5070 1
+ 89 5056
+ 87 5074
+ 94 5063
+ 84 5076
= 5077 1148
= 5076 1
+ 89 5055
+ 87 5080
+ 94 5062
+ 84 5082
= 5083 1148
= 5082 1
+ 89 5054
+ 87 5086
+ 94 5061
+ 84 5088
= 5089 1148
= 5088 1
+ 89 5053
+ 87 5092
+ 94 5060
+ 84 5094
= 5095 1148
spec 5019 582 5020
refl 5093
law 5098
subst 5096 5092 4973 5097 5099
spec 5019 5053 5020
subst 5091 5093 4974 5100 5101
refl 5087
law 5103
subst 5090 5086 4974 5102 5104
spec 5019 5054 5020
subst 5085 5087 4975 5105 5106
refl 5081
law 5108
subst 5084 5080 4975 5107 5109
spec 5019 5055 5020
subst 5079 5081 4976 5110 5111
refl 5075
law 5113
subst 5078 5074 4976 5112 5114
spec 5019 5056 5020
subst 5073 5075 4977 5115 5116
refl 5069
law 5118
subst 5072 5068 4977 5117 5119
spec 5019 5057 5020
subst 5067 5069 4978 5120 5121
+ 582 4048
+ 89 5123
+ 613 4053
+ 94 5125
= 5126 1307
= 5125 1
+ 87 581
+ 87 5129
+ 87 5130
+ 87 5131
+ 87 5132
+ 87 5133
+ 89 5134
+ 84 612
+ 84 5136
+ 84 5137
+ 84 5138
+ 84 5139
+ 84 5140
+ 94 5141
= 5142 1
+ 89 5133
+ 87 5144
+ 94 5140
+ 84 5146
= 5147 1148
= 5146 1
+ 89 5132
+ 87 5150
+ 94 5139
+ 84 5152
= 5153 1148
= 5152 1
+ 89 5131
+ 87 5156
+ 94 5138
+ 84 5158
= 5159 1148
= 5158 1
+ 89 5130
+ 87 5162
+ 94 5137
+ 84 5164
= 5165 1148
= 5164 1
+ 89 5129
+ 87 5168
+ 94 5136
+ 84 5170
= 5171 1148
spec 5019 581 5020
refl 5169
law 5174
subst 5172 5168 5053 5173 5175
spec 5019 5129 5020
subst 5167 5169 5054 5176 5177
refl 5163
law 5179
subst 5166 5162 5054 5178 5180
spec 5019 5130 5020
subst 5161 5163 5055 5181 5182
refl 5157
law 5184
subst 5160 5156 5055 5183 5185
spec 5019 5131 5020
subst 5155 5157 5056 5186 5187
refl 5151
law 5189
subst 5154 5150 5056 5188 5190
spec 5019 5132 5020
subst 5149 5151 5057 5191 5192
refl 5145
law 5194
subst 5148 5144 5057 5193 5195
spec 5019 5133 5020
subst 5143 5145 5058 5196 5197
+ 581 4048
+ 89 5199
+ 612 4053
+ 94 5201
= 5202 1307
= 5201 1
+ 87 89
+ 87 5205
+ 87 5206
+ 87 5207
+ 87 5208
+ 87 5209
+ 89 5210
+ 84 94
+ 84 5212
+ 84 5213
+ 84 5214
+ 84 5215
+ 84 5216
+ 94 5217
= 5218 1
+ 89 5209
+ 87 5220
+ 94 5216
+ 84 5222
= 5223 1148
= 5222 1
+ 89 5208
+ 87 5226
+ 94 5215
+ 84 5228
= 5229 1148
= 5228 1
+ 89 5207
+ 87 5232
+ 94 5214
+ 84 5234
= 5235 1148
= 5234 1
+ 89 5206
+ 87 5238
+ 94 5213
+ 84 5240
= 5241 1148
= 5240 1
+ 89 5205
+ 87 5244
+ 94 5212
+ 84 5246
= 5247 1148
spec 5019 89 5020
refl 5245
law 5250
subst 5248 5244 5129 5249 5251
spec 5019 5205 5020
subst 5243 5245 5130 5252 5253
refl 5239
law 5255
subst 5242 5238 5130 5254 5256
spec 5019 5206 5020
subst 5237 5239 5131 5257 5258
refl 5233
law 5260
subst 5236 5232 5131 5259 5261
spec 5019 5207 5020
subst 5231 5233 5132 5262 5263
refl 5227
law 5265
subst 5230 5226 5132 5264 5266
spec 5019 5208 5020
subst 5225 5227 5133 5267 5268
refl 5221
law 5270
subst 5224 5220 5133 5269 5271
spec 5019 5209 5020
subst 5219 5221 5134 5272 5273
+ 89 4048
+ 89 5275
+ 94 4053
+ 94 5277
= 5278 1307
= 5277 1
+ 89 4047
+ 87 5281
+ 94 4052
+ 84 5283
= 5284 1148
= 5283 1
+ 89 4046
+ 87 5287
+ 94 4051
+ 84 5289
= 5290 1148
= 5289 1
+ 89 3732
+ 87 5293
+ 94 3735
+ 84 5295
= 5296 1148
= 5295 1
+ 89 1783
+ 87 5299
+ 94 3734
+ 84 5301
= 5302 1148
= 5301 1
+ 89 87
+ 87 5305
+ 94 84
+ 84 5307
= 5308 1148
= 1307 192
spec 15 89 152
spec 5310 87 5311
refl 5306
law 5313
subst 5309 5305 5205 5312 5314
spec 5019 87 5020
subst 5304 5306 5206 5315 5316
refl 5300
law 5318
subst 5303 5299 5206 5317 5319
spec 5019 1783 5020
subst 5298 5300 5207 5320 5321
refl 5294
law 5323
subst 5297 5293 5207 5322 5324
spec 5019 3732 5020
subst 5292 5294 5208 5325 5326
refl 5288
law 5328
subst 5291 5287 5208 5327 5329
spec 5019 4046 5020
subst 5286 5288 5209 5330 5331
refl 5282
law 5333
subst 5285 5281 5209 5332 5334
spec 5019 4047 5020
subst 5280 5282 5210 5335 5336
refl 5276
law 5338
subst 5279 5275 5210 5337 5339
spec 1637 4048 1643
subst 5204 5276 5211 5340 5341
subst 5204 5211 5134 5274 5342
refl 5200
law 5344
subst 5203 5199 5134 5343 5345
spec 1652 4048 1653
subst 5128 5200 5135 5346 5347
subst 5128 5135 5058 5198 5348
refl 5124
law 5350
subst 5127 5123 5058 5349 5351
spec 1662 4048 1663
subst 5052 5124 5059 5352 5353
subst 5052 5059 4978 5122 5354
refl 5048
law 5356
subst 5051 5047 4978 5355 5357
spec 1672 4048 1673
subst 4972 5048 4979 5358 5359
subst 4972 4979 4902 5046 5360
refl 4968
law 5362
subst 4971 4967 4902 5361 5363
spec 1682 4048 1688
subst 4966 4968 4903 5364 5365
refl 4962
law 5367
subst 4965 4961 4903 5366 5368
spec 1697 4048 1698
subst 4960 4962 4904 5369 5370
refl 4956
law 5372
subst 4959 4955 4904 5371 5373
spec 1707 4048 1713
subst 4954 4956 4905 5374 5375
refl 4950
law 5377
subst 4953 4949 4905 5376 5378
spec 1722 4048 1723
subst 4948 4950 4906 5379 5380
refl 4944
law 5382
subst 4947 4943 4906 5381 5383
spec 1732 4048 1733
subst 4942 4944 4907 5384 5385
refl 4938
law 5387
subst 4941 4937 4907 5386 5388
spec 1742 4048 1743
subst 4936 4938 4908 5389 5390
refl 4932
law 5392
subst 4935 4931 4908 5391 5393
spec 1752 4048 1753
subst 4930 4932 4909 5394 5395
refl 4926
law 5397
subst 4929 4925 4909 5396 5398
spec 1762 4048 1763
subst 4924 4926 4910 5399 5400
+ 610 88
+ 623 85
= 5403 1760
refl 5402
law 5405
subst 5404 88 4048 4661 5406
= 4919 4665
= 4918 1
+ 17 581
+ 17 5410
+ 5 582
+ 5 5412
+ 5 5413
+ 5 5414
+ 5 5415
+ 5 5416
+ 5411 5417
+ 87 612
+ 87 5419
+ 17 613
+ 17 5421
+ 17 5422
+ 17 5423
+ 17 5424
+ 17 5425
+ 5420 5426
= 5427 1
+ 5 2415
+ 5 5429
+ 5 5430
+ 17 5431
+ 17 2422
+ 17 5433
+ 17 5434
+ 87 5435
= 5436 1
+ 17 5430
+ 5 5438
+ 87 5434
+ 17 5440
= 5441 25
= 5440 1
+ 17 5429
+ 5 5444
+ 87 5433
+ 17 5446
= 5447 25
= 5446 1
+ 17 2415
+ 5 5450
+ 87 2422
+ 17 5452
= 5453 25
= 5452 1
+ 17 2414
+ 5 5456
+ 87 2421
+ 17 5458
= 5459 25
= 5458 1
+ 17 2413
+ 5 5462
+ 87 2420
+ 17 5464
= 5465 25
spec 2034 603 2035
refl 5463
law 5468
subst 5466 5462 605 5467 5469
spec 2034 2413 2035
subst 5461 5463 606 5470 5471
refl 5457
law 5473
subst 5460 5456 606 5472 5474
spec 2034 2414 2035
subst 5455 5457 607 5475 5476
refl 5451
law 5478
subst 5454 5450 607 5477 5479
spec 2034 2415 2035
subst 5449 5451 608 5480 5481
refl 5445
law 5483
subst 5448 5444 608 5482 5484
spec 2034 5429 2035
subst 5443 5445 609 5485 5486
refl 5439
law 5488
subst 5442 5438 609 5487 5489
spec 2034 5430 2035
subst 5437 5439 610 5490 5491
+ 5410 5417
+ 17 5493
+ 5419 5426
+ 87 5495
= 5496 685
= 5495 1
+ 5 584
+ 5 5499
+ 5 5500
+ 5 5501
+ 5 5502
+ 5 5503
+ 17 5504
+ 17 615
+ 17 5506
+ 17 5507
+ 17 5508
+ 17 5509
+ 17 5510
+ 87 5511
= 5512 1
+ 17 5503
+ 5 5514
+ 87 5510
+ 17 5516
= 5517 25
= 5516 1
+ 17 5502
+ 5 5520
+ 87 5509
+ 17 5522
= 5523 25
= 5522 1
+ 17 5501
+ 5 5526
+ 87 5508
+ 17 5528
= 5529 25
= 5528 1
+ 17 5500
+ 5 5532
+ 87 5507
+ 17 5534
= 5535 25
= 5534 1
+ 17 5499
+ 5 5538
+ 87 5506
+ 17 5540
= 5541 25
spec 2034 584 2035
refl 5539
law 5544
subst 5542 5538 2413 5543 5545
spec 2034 5499 2035
subst 5537 5539 2414 5546 5547
refl 5533
law 5549
subst 5536 5532 2414 5548 5550
spec 2034 5500 2035
subst 5531 5533 2415 5551 5552
refl 5527
law 5554
subst 5530 5526 2415 5553 5555
spec 2034 5501 2035
subst 5525 5527 5429 5556 5557
refl 5521
law 5559
subst 5524 5520 5429 5558 5560
spec 2034 5502 2035
subst 5519 5521 5430 5561 5562
refl 5515
law 5564
subst 5518 5514 5430 5563 5565
spec 2034 5503 2035
subst 5513 5515 5431 5566 5567
+ 581 5417
+ 17 5569
+ 612 5426
+ 87 5571
= 5572 685
= 5571 1
+ 5 583
+ 5 5575
+ 5 5576
+ 5 5577
+ 5 5578
+ 5 5579
+ 89 5580
+ 17 614
+ 17 5582
+ 17 5583
+ 17 5584
+ 17 5585
+ 17 5586
+ 94 5587
= 5588 1
+ 89 5579
+ 5 5590
+ 94 5586
+ 17 5592
= 5593 25
= 5592 1
+ 89 5578
+ 5 5596
+ 94 5585
+ 17 5598
= 5599 25
= 5598 1
+ 89 5577
+ 5 5602
+ 94 5584
+ 17 5604
= 5605 25
= 5604 1
+ 89 5576
+ 5 5608
+ 94 5583
+ 17 5610
= 5611 25
= 5610 1
+ 89 5575
+ 5 5614
+ 94 5582
+ 17 5616
= 5617 25
spec 2473 583 2474
refl 5615
law 5620
subst 5618 5614 5499 5619 5621
spec 2473 5575 2474
subst 5613 5615 5500 5622 5623
refl 5609
law 5625
subst 5612 5608 5500 5624 5626
spec 2473 5576 2474
subst 5607 5609 5501 5627 5628
refl 5603
law 5630
subst 5606 5602 5501 5629 5631
spec 2473 5577 2474
subst 5601 5603 5502 5632 5633
refl 5597
law 5635
subst 5600 5596 5502 5634 5636
spec 2473 5578 2474
subst 5595 5597 5503 5637 5638
refl 5591
law 5640
subst 5594 5590 5503 5639 5641
spec 2473 5579 2474
subst 5589 5591 5504 5642 5643
+ 89 5417
+ 89 5645
+ 94 5426
+ 94 5647
= 5648 1307
= 5647 1
+ 89 5416
+ 5 5651
+ 94 5425
+ 17 5653
= 5654 25
= 5653 1
+ 89 5415
+ 5 5657
+ 94 5424
+ 17 5659
= 5660 25
= 5659 1
+ 89 5414
+ 5 5663
+ 94 5423
+ 17 5665
= 5666 25
= 5665 1
+ 89 5413
+ 5 5669
+ 94 5422
+ 17 5671
= 5672 25
= 5671 1
+ 89 5412
+ 5 5675
+ 94 5421
+ 17 5677
= 5678 25
spec 2473 582 2474
refl 5676
law 5681
subst 5679 5675 5575 5680 5682
spec 2473 5412 2474
subst 5674 5676 5576 5683 5684
refl 5670
law 5686
subst 5673 5669 5576 5685 5687
spec 2473 5413 2474
subst 5668 5670 5577 5688 5689
refl 5664
law 5691
subst 5667 5663 5577 5690 5692
spec 2473 5414 2474
subst 5662 5664 5578 5693 5694
refl 5658
law 5696
subst 5661 5657 5578 5695 5697
spec 2473 5415 2474
subst 5656 5658 5579 5698 5699
refl 5652
law 5701
subst 5655 5651 5579 5700 5702
spec 2473 5416 2474
subst 5650 5652 5580 5703 5704
refl 5646
law 5706
subst 5649 5645 5580 5705 5707
spec 1637 5417 1643
subst 5574 5646 5581 5708 5709
subst 5574 5581 5504 5644 5710
refl 5570
law 5712
subst 5573 5569 5504 5711 5713
+ 5419 1
+ 87 1635
= 5715 5716
spec 1686 581 1687
spec 5717 5417 5718
subst 5498 5570 5505 5714 5719
subst 5498 5505 5431 5568 5720
refl 5494
law 5722
subst 5497 5493 5431 5721 5723
+ 5420 1
+ 87 5715
= 5725 5726
spec 1686 5410 1687
spec 5727 5417 5728
subst 5428 5494 5432 5724 5729
subst 5428 5432 610 5492 5730
+ 5411 4913
+ 5420 4917
= 5733 5725
= 4917 1
+ 5 89
+ 5 5736
* 196 5737
+ 17 94
+ 17 5739
* 196 5740
= 5741 1
+ 5 581
+ 5 5743
+ 5 5744
+ 5 5745
+ 5737 5746
+ 17 612
+ 17 5748
+ 17 5749
+ 17 5750
+ 5740 5751
= 5752 1
+ 5736 5746
+ 5 5754
+ 5739 5751
+ 17 5756
= 5757 25
= 5756 1
+ 89 5746
+ 5 5760
+ 94 5751
+ 17 5762
= 5763 25
= 5762 1
+ 89 5745
+ 5 5766
+ 94 5750
+ 17 5768
= 5769 25
= 5768 1
+ 89 5744
+ 5 5772
+ 94 5749
+ 17 5774
= 5775 25
= 5774 1
+ 89 5743
+ 5 5778
+ 94 5748
+ 17 5780
= 5781 25
spec 2473 581 2474
refl 5779
law 5784
subst 5782 5778 5412 5783 5785
spec 2473 5743 2474
subst 5777 5779 5413 5786 5787
refl 5773
law 5789
subst 5776 5772 5413 5788 5790
spec 2473 5744 2474
subst 5771 5773 5414 5791 5792
refl 5767
law 5794
subst 5770 5766 5414 5793 5795
spec 2473 5745 2474
subst 5765 5767 5415 5796 5797
refl 5761
law 5799
subst 5764 5760 5415 5798 5800
+ 5739 1
= 5802 2472
spec 1711 89 1712
spec 5803 5746 5804
subst 5759 5761 5416 5801 5805
refl 5755
law 5807
subst 5758 5754 5416 5806 5808
+ 5740 1
+ 17 5802
= 5810 5811
spec 1711 5736 1712
spec 5812 5746 5813
subst 5753 5755 5417 5809 5814
* 51 5737
* 195 5737
+ 5816 5817
* 51 5740
* 195 5740
+ 5819 5820
= 5821 1
+ 5737 5817
+ 5740 5820
= 5824 5810
= 5820 1
+ 5737 5737
+ 5740 5740
= 5828 1
+ 5736 5737
+ 5 5830
+ 5739 5740
+ 17 5832
= 5833 25
= 5832 1
+ 89 5737
+ 5 5836
+ 94 5740
+ 17 5838
= 5839 25
= 5838 1
+ 89 5736
+ 5 5842
+ 94 5739
+ 17 5844
= 5845 25
spec 2473 89 2474
refl 5843
law 5848
subst 5846 5842 5743 5847 5849
spec 2473 5736 2474
subst 5841 5843 5744 5850 5851
refl 5837
law 5853
subst 5840 5836 5744 5852 5854
spec 5803 5737 5804
subst 5835 5837 5745 5855 5856
refl 5831
law 5858
subst 5834 5830 5745 5857 5859
spec 5812 5737 5813
subst 5829 5831 5746 5860 5861
+ 5816 5816
+ 5819 5819
= 5864 1
+ 5737 5816
+ 5740 5819
= 5867 5810
= 5819 1
* 51 5736
+ 205 5870
* 51 5739
+ 563 5872
= 5873 1
+ 5 5870
+ 17 5872
= 5876 25
= 5872 1
+ 205 98
+ 563 101
= 5880 1
+ 5 98
+ 17 101
= 5883 25
refl 5882
law 5885
subst 5884 98 89 492 5886
= 5880 496
refl 5879
law 5889
subst 5888 205 5 2165 5890
subst 5881 5882 5736 5887 5891
spec 2871 89 2872
subst 5878 5879 5736 5892 5893
refl 5875
law 5895
subst 5877 5870 5736 5894 5896
+ 1 5872
= 5873 5898
refl 5871
law 5900
subst 5899 205 5 2165 5901
subst 5874 5875 5737 5897 5902
spec 2871 5736 2872
subst 5869 5871 5737 5903 5904
refl 5866
law 5906
subst 5868 5816 5737 5905 5907
+ 1 5819
= 5864 5909
refl 5863
law 5911
subst 5910 5816 5737 5905 5912
subst 5865 5866 5827 5908 5913
spec 256 5737 263
subst 5826 5863 5827 5914 5915
subst 5826 5827 5746 5862 5916
refl 5823
law 5918
subst 5825 5817 5746 5917 5919
+ 1 5820
= 5821 5921
refl 5818
law 5923
subst 5922 5816 5737 5905 5924
subst 5822 5823 5747 5920 5925
spec 275 5737 276
subst 5742 5818 5747 5926 5927
subst 5742 5747 5417 5815 5928
* 196 4894
* 196 4916
= 5931 222
= 4916 1
+ 119 89
+ 1775 1
+ 17 25
= 5935 5936
spec 1711 5 1712
spec 5937 89 5938
= 4916 192
= 504 1
= 504 2221
refl 4893
law 5943
subst 5942 79 195 459 5944
subst 5941 233 119 2176 5945
refl 4894
law 5947
subst 5940 4893 119 5946 5948
subst 5933 5934 5737 5939 5949
refl 5930
law 5951
subst 5932 4894 5737 5950 5952
* 1 4916
= 4917 5954
refl 4913
law 5956
subst 5955 80 196 464 5957
subst 5735 5930 5738 5953 5958
subst 5735 5738 5417 5929 5959
refl 5732
law 5961
subst 5734 4913 5417 5960 5962
+ 1 4917
= 4918 5964
= 4889 1
+ 0 5411
spec 3 5411 152
= 4889 2
= 4888 1
* 195 4882
* 195 4887
= 5972 1
+ 4882 4882
+ 4887 4887
= 5975 1
+ 89 4882
+ 17 5977
+ 94 4887
+ 87 5979
= 5980 685
spec 2465 89 2466
refl 5978
law 5983
subst 5981 5977 5410 5982 5984
+ 4887 1
= 5986 2464
spec 1686 89 1687
spec 5987 4882 5988
subst 5976 5978 5411 5985 5989
* 51 4882
+ 5991 5991
* 51 4887
+ 5993 5993
= 5994 1
+ 4882 5991
+ 4887 5993
= 5997 5986
= 5993 1
+ 563 98
+ 572 101
= 6001 1
+ 17 98
+ 87 101
= 6004 685
refl 6003
law 6006
subst 6005 98 89 492 6007
= 6001 496
refl 6000
law 6010
subst 6009 563 17 2243 6011
subst 6002 6003 4882 6008 6012
spec 2856 89 2857
subst 5999 6000 4882 6013 6014
refl 5996
law 6016
subst 5998 5991 4882 6015 6017
+ 1 5993
= 5994 6019
refl 5992
law 6021
subst 6020 5991 4882 6015 6022
subst 5995 5996 5974 6018 6023
spec 256 4882 263
subst 5973 5992 5974 6024 6025
subst 5973 5974 5411 5990 6026
* 1 4887
= 4888 6028
refl 4911
law 6030
subst 6029 79 195 459 6031
subst 5970 5971 5411 6027 6032
refl 4912
law 6034
subst 5969 4911 5411 6033 6035
subst 5966 5967 5411 5968 6036
refl 4914
law 6038
subst 5965 4912 5411 6037 6039
subst 5409 5732 5418 5963 6040
subst 5409 5418 610 5731 6041
refl 4915
law 6043
subst 5408 4914 610 6042 6044
subst 4921 5402 4922 5407 6045
subst 4921 4922 4910 5401 6046
subst 4920 4915 4910 6047 6044
+ 610 91
+ 623 96
= 6050 1760
+ 4048 0
add0 4048
law 6053
+ 4048 90
+ 4053 95
+ 4053 1
= 6056 6057
spec 49 89 152
refl 6055
law 6060
subst 6058 90 0 6059 6061
+ 1 95
= 96 6063
refl 91
law 6065
subst 6064 88 4048 4661 6066
subst 97 6055 6052 6062 6067
subst 97 6052 4048 6054 6068
refl 6049
law 6070
subst 6051 91 4048 6069 6071
= 536 512
refl 509
law 6074
subst 6073 508 610 2274 6075
subst 537 6049 4922 6072 6076
subst 537 4922 4910 5401 6077
subst 537 4910 4915 6048 6078
subst 4892 4894 540 4896 6079
subst 4881 4882 517 4886 6080
subst 537 543 510 4877 6081
mp 511 529 6082
subst 97 99 93 503 6083
= 1 96
subst 6085 91 4048 6069 6066
subst 86 4048 91 6086 4661
subst 86 91 93 6084 6087
intro 6088
intro 6089
intro 6090
gen 6091
gen 6092
gen 6093
gen 6094
gen 6095
gen 6096
gen 6097
intro 6098
* 2093 5
= 6100 1
* 1 18
* 5 2093
= 6103 1
+ 2221 61
* 5 87
* 5 17
+ 6106 6107
= 6108 1
+ 67 61
* 87 5
+ 6111 6107
+ 6111 1
= 6112 6113
spec 63 1 152
spec 62 5 6115
refl 6110
law 6117
subst 6114 61 56 6116 6118
+ 1 6107
= 6108 6120
spec 62 17 6115
refl 6105
law 6123
subst 6121 2221 67 6122 6124
subst 6109 6110 74 6119 6125
* 5 685
+ 6106 56
= 6127 6128
spec 71 1 152
spec 70 17 6130
spec 6129 5 6131
subst 6104 6105 74 6126 6132
* 2093 1
* 1 2093
= 6134 6135
spec 63 18 152
spec 6136 1 6137
subst 6101 6102 74 6133 6138
gen 6139
gen 6140
gen 6141
mp 78 6099 6142
intro 6143
+ 5 375
* 17 6145
* 17 375
+ 66 6147
= 6146 6148
imp 69 6149
all 6150
+ 1 0
* 5 6152
* 5 0
+ 56 6154
= 6153 6155
ind 69
+ 5 0
* 17 6158
= 6159 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 6163 6164
* 17 0
= 1 6166
mul0 5
law 6168
refl 6154
law 6170
subst 6167 6154 0 6169 6171
refl 6162
law 6173
subst 6165 0 6154 6172 6174
= 1 6163
add0 56
law 6177
subst 6176 6162 56 6178 6174
subst 6161 6162 6155 6175 6179
= 6159 67
add0 1
law 6182
refl 6153
law 6184
subst 6181 6152 1 6183 6185
subst 6160 56 6155 6180 6186
mp 6156 6157 6187
+ 17 6
* 87 6189
= 6190 1
* 17 9
s 18
* 87 6193
= 6194 1
+ 65 17
* 87 18
+ 6197 87
= 6198 1
+ 68 17
* 87 17
+ 6201 6111
+ 6202 87
= 6203 1
+ 67 17
+ 66 6205
+ 6111 87
+ 6201 6207
+ 6201 1
= 6208 6209
* 87 6
= 1 6211
mulS 17 1
law 6213
refl 6147
law 6215
subst 6212 6147 6205 6214 6216
refl 6206
law 6218
subst 6210 6205 6147 6217 6219
+ 6202 1
+ 6201 6113
= 6221 6222
* 84 87
+ 6224 5
+ 6225 1
+ 6224 8
= 6226 6227
all 6228
spec 23 66 152
spec 6229 67 6230
spec 6223 17 6231
subst 6204 6206 6148 6220 6232
= 6198 2096
refl 6196
law 6235
subst 6234 65 68 152 6236
subst 6199 6200 6148 6233 6237
mulS 17 8
law 6239
subst 6195 6196 6148 6238 6240
* 87 1
= 6190 6242
addS 5 1
law 6244
refl 6146
law 6246
subst 6243 6145 9 6245 6247
subst 6191 6192 6148 6241 6248
intro 6249
gen 6250
mp 6151 6188 6251
gen 6252
gen 6253
mp 72 6144 6254
intro 6255
* 5 375
* 375 5
= 6257 6258
imp 62 6259
all 6260
* 1 0
= 6262 48
ind 62
= 6154 1
* 0 5
= 1 6266
spec 49 1 152
refl 48
law 6269
subst 6267 48 0 6268 6270
mul0 1
law 6272
subst 6265 0 48 6271 6273
mp 6263 6264 6274
* 17 6
= 6276 1
+ 56 5
+ 66 17
= 6279 1
+ 61 5
* 6 17
= 1 6282
spec 59 1 152
spec 58 5 6284
refl 6258
law 6286
subst 6283 6258 6281 6285 6287
= 6279 42
refl 6278
law 6290
subst 6289 56 61 152 6291
subst 6280 6281 6258 6288 6292
mulS 5 1
law 6294
subst 6277 6278 6258 6293 6295
intro 6296
gen 6297
mp 6261 6275 6298
gen 6299
mp 64 6256 6300
intro 6301
* 6 375
+ 6257 375
= 6303 6304
imp 58 6305
all 6306
* 375 0
+ 6262 0
= 6308 6309
ind 58
* 6 0
= 6312 1
= 0 1
+ 6154 0
= 1 6315
add0 6262
law 6317
refl 6309
law 6319
subst 6316 6309 6262 6318 6320
= 1 6154
refl 6262
law 6323
subst 6322 6262 0 6273 6324
subst 6314 6262 6309 6321 6325
mul0 375
law 6327
subst 6313 0 6309 6326 6328
mp 6310 6311 6329
s 17
* 6331 6
= 6332 1
+ 55 6
* 6331 5
+ 6335 6331
= 6336 1
+ 57 6
+ 66 5
+ 6339 6331
= 6340 1
+ 57 5
s 6342
+ 6339 17
s 6344
= 6345 1
+ 6278 1
s 6347
+ 6279 5
s 6349
= 6350 1
+ 6278 375
+ 6279 6
+ 1 6
= 6353 6354
= 1 6276
refl 6257
law 6357
subst 6356 6257 6278 6295 6358
refl 6352
law 6360
subst 6355 6278 6257 6359 6361
= 1 6353
addS 6278 1
law 6364
subst 6363 6352 6348 6365 6361
subst 6351 6352 6304 6362 6366
= 6345 375
+ 6339 1
+ 6164 5
= 6369 6370
+ 6201 5
+ 6372 1
+ 6209 5
= 6373 6374
all 6375
spec 29 56 152
spec 6376 1 6377
spec 6371 5 6378
refl 6343
law 6380
subst 6368 6342 6347 6379 6381
subst 6346 6348 6304 6367 6382
addS 57 5
law 6384
subst 6341 6343 6304 6383 6385
+ 1 6331
= 6336 6387
refl 6334
law 6389
subst 6388 55 57 152 6390
subst 6337 6338 6304 6386 6391
mulS 6 1
law 6393
subst 6333 6334 6304 6392 6394
intro 6395
gen 6396
mp 6307 6330 6397
gen 6398
mp 60 6302 6399
intro 6400
* 51 375
= 6402 375
imp 53 6403
all 6404
* 51 0
= 6406 0
ind 53
mul0 51
law 6409
mp 6407 6408 6410
* 51 6
= 6412 1
+ 52 51
+ 205 51
= 6415 1
+ 52 0
s 6417
+ 205 0
s 6419
= 6420 1
s 52
s 205
= 6423 375
refl 6422
law 6425
subst 6424 52 1 152 6426
= 6420 375
add0 52
law 6429
refl 6418
law 6431
subst 6428 6417 52 6430 6432
subst 6421 6422 375 6427 6433
addS 52 0
law 6435
subst 6416 6418 375 6434 6436
mulS 51 1
law 6438
subst 6413 6414 375 6437 6439
intro 6440
gen 6441
mp 6405 6411 6442
mp 54 6401 6443
intro 6444
* 0 375
= 6446 0
imp 49 6447
all 6448
* 0 0
= 6450 0
ind 49
mul0 0
law 6453
mp 6451 6452 6454
* 0 6
= 6456 1
+ 48 0
+ 6266 0
= 6459 1
add0 48
law 6461
subst 6460 48 0 152 6462
mulS 0 1
law 6464
subst 6457 6458 0 6463 6465
intro 6466
gen 6467
mp 6449 6455 6468
mp 50 6445 6469
intro 6470
= 685 25
= 87 17
imp 6472 6473
= 1148 8
= 84 5
imp 6475 6476
all 6477
spec 40 17 152
spec 6478 5 6479
spec 6474 1 6480
= 1708 1
= 3129 1
spec 15 1 152
spec 14 5 6484
subst 6483 13 8 6485 152
subst 6482 42 8 6486 3171
mp 36 6481 6487
intro 6488
gen 6489
gen 6490
gen 6491
mp 47 6471 6492
intro 6493
+ 17 375
= 6495 6145
imp 6496 37
imp 38 6497
all 6498
= 6158 6152
= 5 1
imp 6500 6501
ind 38
= 17 1
+ 17 0
= 6505 1
subst 6506 6152 1 6183 152
= 1 6505
add0 5
law 6509
refl 6158
law 6511
subst 6508 6158 5 6510 6512
subst 6504 6158 1 6507 6513
intro 6514
mp 6502 6503 6515
s 25
= 6517 9
inj 25 8
law 6519
s 1708
= 6521 1
+ 87 6
= 6523 1
subst 6524 6145 9 6245 152
= 1 6523
addS 17 1
law 6527
refl 6495
law 6529
subst 6526 6495 6517 6528 6530
subst 6522 6495 9 6525 6531
mp 6518 6520 6532
mp 36 152 6533
intro 6534
intro 6535
gen 6536
mp 6499 6516 6537
gen 6538
gen 6539
mp 41 6494 6540
intro 6541
+ 87 18
= 6543 1
+ 2093 5
= 6545 1
+ 1988 1
spec 2986 1 2987
= 6545 13
refl 19
law 6550
subst 6549 18 1988 2099 6551
subst 6546 6547 31 6548 6552
= 1 6545
+ 2093 1
= 6555 2032
spec 1686 5 1687
spec 6556 1 6557
subst 6554 19 20 6558 6551
subst 6544 19 31 6553 6559
gen 6560
gen 6561
gen 6562
mp 35 6542 6563
intro 6564
+ 17 13
+ 1708 17
= 1 6567
spec 1686 1 1687
spec 1710 5 6569
refl 26
law 6571
subst 6568 26 6566 6570 6572
= 6543 685
= 25 42
spec 15 5 152
spec 6575 1 6576
refl 20
law 6578
subst 6574 8 13 6577 6579
subst 6544 6566 26 6573 6580
subst 6546 20 26 6581 6558
gen 6582
gen 6583
gen 6584
mp 30 6565 6585
intro 6586
+ 18 375
+ 17 6145
= 6588 6589
imp 21 6590
all 6591
+ 8 0
+ 5 6152
= 6593 6594
ind 21
+ 18 0
= 6597 1
= 18 25
= 1 6158
refl 6152
law 6601
subst 6600 6152 1 6183 6602
refl 8
law 6604
subst 6599 1 6152 6603 6605
add0 8
law 6607
subst 6598 8 6594 6606 6608
mp 6595 6596 6609
+ 2093 6
= 6611 1
s 19
s 6545
= 6614 1
s 20
s 6543
= 6617 1
+ 17 9
+ 87 6193
= 6620 685
= 1 6189
refl 6145
law 6623
subst 6622 6145 9 6245 6624
refl 6619
law 6626
subst 6621 9 6145 6625 6627
= 1 6620
addS 17 8
law 6630
subst 6629 6619 6616 6631 6627
subst 6618 6619 6589 6628 6632
= 6614 375
refl 6613
law 6635
subst 6634 19 20 152 6636
subst 6615 6616 6589 6633 6637
addS 18 1
law 6639
subst 6612 6613 6589 6638 6640
intro 6641
gen 6642
mp 6592 6610 6643
gen 6644
gen 6645
mp 24 6587 6646
intro 6647
+ 375 5
= 6145 6649
imp 14 6650
all 6651
= 6152 2
ind 14
= 6158 1
+ 0 5
= 1 6656
spec 3 1 152
refl 2
law 6659
subst 6657 2 1 6658 6660
subst 6655 1 2 6661 6183
mp 6653 6654 6662
= 6189 1
= 6193 1
s 13
+ 6 17
= 1 6667
spec 11 1 152
spec 10 5 6669
refl 6649
law 6671
subst 6668 6649 6666 6670 6672
= 6193 375
refl 9
law 6675
subst 6674 8 13 152 6676
subst 6665 6666 6649 6673 6677
subst 6664 9 6649 6678 6245
intro 6679
gen 6680
mp 6652 6663 6681
gen 6682
mp 16 6648 6683
intro 6684
+ 6 375
s 6145
= 6686 6687
imp 10 6688
all 6689
+ 375 0
s 6152
= 6691 6692
ind 10
+ 6 0
= 6695 1
= 6 375
refl 375
law 6698
subst 6697 1 6152 6603 6699
add0 375
law 6701
subst 6696 375 6692 6700 6702
mp 6693 6694 6703
+ 6331 6
= 6705 1
s 7
+ 6331 5
s 6708
= 6709 1
s 9
s 6193
= 6712 375
refl 6711
law 6714
subst 6713 9 6145 6625 6715
= 6709 375
refl 6707
law 6718
subst 6717 7 9 152 6719
subst 6710 6711 6687 6716 6720
addS 6 1
law 6722
subst 6706 6707 6687 6721 6723
intro 6724
gen 6725
mp 6690 6704 6726
gen 6727
mp 12 6685 6728
intro 6729
+ 0 375
= 6731 375
imp 3 6732
all 6733
+ 0 0
= 6735 0
ind 3
add0 0
law 6738
mp 6736 6737 6739
+ 0 6
= 6741 1
s 2
s 6656
= 6744 375
refl 6743
law 6746
subst 6745 2 1 152 6747
addS 0 1
law 6749
subst 6742 6743 375 6748 6750
intro 6751
gen 6752
mp 6734 6740 6753
mp 4 6730 6754"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((0 + ((Nat.succ 0) * n1)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)) = ((((0 + ((Nat.succ 0) * n4)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n0))) → ((n1 = (n4 + n0)) → ((((Nat.succ (Nat.succ 0)) * n2) = (((Nat.succ (Nat.succ 0)) * n5) + n0)) → (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n6) + n0)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((0 + ((Nat.succ 0) * n1)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)) = ((((0 + ((Nat.succ 0) * n4)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n0))) → ((n1 = (n4 + n0)) → ((((Nat.succ (Nat.succ 0)) * n2) = (((Nat.succ (Nat.succ 0)) * n5) + n0)) → (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n6) + n0)))))))))))) :=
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
