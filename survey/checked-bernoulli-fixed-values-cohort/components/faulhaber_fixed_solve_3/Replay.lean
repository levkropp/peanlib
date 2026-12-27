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
v n7
* 1 2
+ 0 3
s 1
s 5
s 6
v n6
* 7 8
+ 4 9
s 7
s 11
v n5
* 12 13
+ 10 14
v n4
* 7 16
+ 15 17
v n3
* 1 19
+ 0 20
v n2
* 7 22
+ 21 23
v n1
* 12 25
+ 24 26
v n0
* 7 28
+ 27 29
v n8
* 7 31
+ 30 32
= 18 33
+ 19 31
= 2 35
* 5 8
* 5 22
+ 38 31
= 37 39
+ 26 31
= 14 41
= 16 28
imp 42 43
imp 40 44
imp 36 45
imp 34 46
all 47
all 48
all 49
all 50
all 51
all 52
all 53
all 54
all 55"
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
= 2 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 1
= 25 5
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 1
= 97 17
imp 98 83
all 99
imp 100 83
= 97 5
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
s 17
+ 111 1
= 112 6
imp 113 83
all 114
imp 115 83
imp 92 116
all 117
all 118
= 7 5
imp 120 83
all 121
imp 122 83
imp 123 83
all 124
= 112 5
imp 126 83
all 127
imp 128 83
imp 88 83
imp 129 130
all 131
all 132
= 1 0
imp 134 83
s 1
= 5 136
imp 137 83
all 138
imp 139 83
imp 135 140
all 141
imp 92 83
= 8 17
imp 144 83
all 145
imp 146 83
imp 143 147
all 148
all 149
= 8 0
imp 151 134
all 152
all 153
* 17 136
* 5 136
= 155 156
imp 157 37
imp 101 158
all 159
all 160
all 161
all 158
all 163
all 164
+ 51 1
= 166 6
imp 167 83
all 168
imp 169 83
all 170
s 51
s 172
s 173
= 174 136
imp 175 83
all 176
= 174 0
imp 178 83
hyp
spec 141 174 180
= 0 174
= 166 174
imp 183 83
all 184
imp 185 83
= 166 5
imp 187 83
all 188
imp 189 83
= 0 1
imp 191 83
imp 190 192
spec 132 0 180
spec 193 174 194
spec 170 173 180
mp 186 195 196
= 1 174
refl 174
law 199
subst 198 174 0 180 200
mp 182 197 201
intro 202
mp 179 181 203
v n5
= 205 5
* 205 136
= 207 156
v n6
* 209 136
= 210 155
= 209 17
imp 211 212
v n7
* 214 136
= 215 156
= 214 5
imp 216 217
all 218
spec 164 205 180
spec 219 5 220
spec 213 1 221
* 209 1
= 223 70
* 209 174
= 225 1
* 174 205
v n9
* 0 228
+ 227 229
* 5 174
* 174 209
v n10
* 0 233
+ 232 234
= 235 1
* 174 5
+ 237 229
* 174 17
+ 239 234
= 240 1
+ 5 5
+ 5 242
+ 5 243
* 17 174
= 1 245
= 245 1
+ 51 51
+ 51 248
+ 51 249
* 5 250
* 17 250
= 252 1
* 5 51
* 5 249
+ 254 255
* 17 51
* 17 249
+ 257 258
= 259 1
+ 5 255
+ 17 258
= 262 25
= 258 1
* 5 248
+ 254 265
* 17 248
+ 257 267
= 268 1
+ 5 265
+ 17 267
= 271 25
= 267 1
+ 254 254
+ 257 257
= 275 1
+ 5 254
+ 17 257
= 278 25
spec 53 5 180
refl 277
law 281
subst 279 254 5 280 282
+ 1 257
= 275 284
refl 274
law 286
subst 285 254 5 280 287
subst 276 277 242 283 288
* 17 166
+ 257 70
= 290 291
* 96 8
* 96 5
* 96 1
+ 294 295
= 293 296
all 297
spec 74 5 180
spec 298 51 299
spec 292 51 300
subst 273 274 242 289 301
refl 270
law 303
subst 272 265 242 302 304
+ 1 267
= 268 306
refl 266
law 308
subst 307 254 5 280 309
subst 269 270 243 305 310
spec 292 248 300
subst 264 266 243 311 312
refl 261
law 314
subst 263 255 243 313 315
+ 1 258
= 259 317
refl 256
law 319
subst 318 254 5 280 320
subst 260 261 244 316 321
spec 292 249 300
subst 253 256 244 322 323
= 245 70
= 174 1
+ 249 51
= 327 1
+ 248 51
+ 51 329
= 330 166
+ 248 1
+ 51 166
= 332 333
+ 51 5
+ 335 1
+ 51 8
= 336 337
all 338
spec 23 51 180
spec 339 51 340
spec 334 51 341
refl 330
law 343
subst 331 329 249 342 344
+ 249 1
+ 51 332
= 346 347
spec 339 248 340
spec 348 51 349
subst 328 330 250 345 350
s 249
= 1 327
+ 249 0
s 354
= 355 136
add0 249
law 357
refl 355
law 359
subst 356 354 249 358 360
addS 249 0
law 362
subst 328 355 352 361 363
refl 327
law 365
subst 353 327 352 364 366
= 173 1
s 248
= 1 329
= 329 1
+ 248 0
s 372
= 373 136
add0 248
law 375
refl 373
law 377
subst 374 372 248 376 378
addS 248 0
law 380
subst 371 373 369 379 381
refl 329
law 383
subst 370 329 369 382 384
= 173 136
= 1 248
= 248 1
+ 51 0
s 389
= 390 136
add0 51
law 392
refl 390
law 394
subst 391 389 51 393 395
addS 51 0
law 397
subst 388 390 172 396 398
refl 248
law 400
subst 387 248 172 399 401
refl 173
law 403
subst 386 172 248 402 404
subst 368 369 329 385 405
subst 368 329 249 342 406
subst 175 173 249 407 200
subst 326 352 327 367 408
subst 326 327 250 351 409
refl 231
law 411
subst 325 174 250 410 412
subst 247 251 244 324 413
subst 246 231 244 414 412
+ 244 0
add0 244
law 417
+ 244 229
+ 17 17
+ 17 420
+ 17 421
+ 422 234
+ 422 1
= 423 424
spec 49 228 180
refl 419
law 427
subst 425 229 0 426 428
+ 1 234
= 240 430
= 239 1
* 250 5
* 250 17
= 434 1
* 51 5
* 249 5
+ 436 437
* 51 17
* 249 17
+ 439 440
= 441 1
+ 5 437
+ 17 440
= 444 25
= 440 1
* 248 5
+ 436 447
* 248 17
+ 439 449
= 450 1
+ 5 447
+ 17 449
= 453 25
= 449 1
+ 436 436
+ 439 439
= 457 1
+ 5 436
+ 17 439
= 460 25
spec 56 5 180
refl 459
law 463
subst 461 436 5 462 464
+ 1 439
= 457 466
refl 456
law 468
subst 467 436 5 462 469
subst 458 459 242 465 470
* 248 1
+ 55 55
= 472 473
* 335 1
+ 55 59
= 475 476
all 477
spec 80 51 180
spec 478 51 479
spec 474 5 480
subst 455 456 242 471 481
refl 452
law 483
subst 454 447 242 482 484
+ 1 449
= 450 486
refl 448
law 488
subst 487 436 5 462 489
subst 451 452 243 485 490
* 249 1
+ 55 472
= 492 493
spec 478 248 479
spec 494 5 495
subst 446 448 243 491 496
refl 443
law 498
subst 445 437 243 497 499
+ 1 440
= 441 501
refl 438
law 503
subst 502 436 5 462 504
subst 442 443 244 500 505
* 250 1
+ 55 492
= 507 508
spec 478 249 479
spec 509 5 510
subst 435 438 244 506 511
* 1 17
= 239 513
refl 237
law 515
subst 514 174 250 410 516
subst 432 433 244 512 517
refl 238
law 519
subst 431 237 244 518 520
subst 241 419 416 429 521
subst 241 416 244 418 522
subst 241 244 231 415 523
v n4
* 51 525
+ 0 526
* 174 96
+ 527 528
s 174
s 530
* 531 17
+ 529 532
* 174 228
+ 533 534
+ 535 230
+ 535 238
= 536 537
+ 1 235
+ 1 240
= 539 540
= 235 240
imp 541 542
* 174 214
v n11
* 0 545
+ 544 546
+ 1 547
= 548 13
= 547 5
imp 549 550
all 551
spec 46 230 180
spec 552 238 553
spec 543 535 554
* 51 205
+ 0 556
* 174 525
+ 557 558
* 531 96
+ 559 560
* 174 233
+ 561 562
+ 563 235
= 564 1
v n8
* 51 566
+ 0 567
* 172 214
* 172 569
+ 568 570
* 531 209
* 51 572
+ 571 573
+ 574 227
* 51 228
+ 0 576
* 172 566
* 172 578
+ 577 579
* 531 214
* 51 581
+ 580 582
+ 583 232
= 584 1
+ 568 544
+ 586 572
+ 587 227
* 51 588
* 174 566
+ 577 590
+ 591 581
+ 592 232
* 51 593
= 594 1
+ 533 237
+ 596 534
* 51 597
+ 561 239
+ 599 562
* 51 600
= 601 1
+ 228 228
+ 228 603
+ 228 604
+ 525 605
+ 96 606
+ 96 607
+ 96 608
+ 96 609
+ 17 610
+ 17 611
+ 17 612
+ 17 613
+ 17 614
+ 17 615
+ 5 616
+ 5 617
+ 5 618
+ 5 619
+ 563 240
= 1 621
= 621 1
+ 616 244
+ 233 233
+ 233 625
+ 233 626
+ 205 627
+ 525 628
+ 525 629
+ 525 630
+ 525 631
+ 96 632
+ 96 633
+ 96 634
+ 96 635
+ 96 636
+ 96 637
+ 638 422
= 639 1
+ 5 615
+ 5 641
+ 5 642
+ 5 643
+ 17 644
+ 17 637
+ 17 646
+ 17 647
+ 17 648
+ 96 649
= 650 1
+ 17 643
+ 5 652
+ 96 648
+ 17 654
= 655 25
= 654 1
+ 17 642
+ 5 658
+ 96 647
+ 17 660
= 661 25
= 660 1
+ 17 641
+ 5 664
+ 96 646
+ 17 666
= 667 25
+ 96 25
+ 17 97
= 669 670
+ 525 8
+ 525 1
+ 5 673
= 672 674
all 675
spec 34 17 180
spec 676 5 677
spec 671 615 678
refl 665
law 680
subst 668 664 617 679 681
spec 671 641 678
subst 663 665 618 682 683
refl 659
law 685
subst 662 658 618 684 686
spec 671 642 678
subst 657 659 619 687 688
refl 653
law 690
subst 656 652 619 689 691
spec 671 643 678
subst 651 653 620 692 693
+ 615 244
+ 17 695
+ 637 422
+ 96 697
= 698 97
= 697 1
+ 5 614
+ 5 701
+ 5 702
+ 5 703
+ 17 704
+ 17 636
+ 17 706
+ 17 707
+ 17 708
+ 96 709
= 710 1
+ 17 703
+ 5 712
+ 96 708
+ 17 714
= 715 25
= 714 1
+ 17 702
+ 5 718
+ 96 707
+ 17 720
= 721 25
= 720 1
+ 17 701
+ 5 724
+ 96 706
+ 17 726
= 727 25
spec 671 614 678
refl 725
law 730
subst 728 724 641 729 731
spec 671 701 678
subst 723 725 642 732 733
refl 719
law 735
subst 722 718 642 734 736
spec 671 702 678
subst 717 719 643 737 738
refl 713
law 740
subst 716 712 643 739 741
spec 671 703 678
subst 711 713 644 742 743
+ 614 244
+ 17 745
+ 636 422
+ 96 747
= 748 97
= 747 1
+ 5 613
+ 5 751
+ 5 752
+ 5 753
+ 17 754
+ 17 635
+ 17 756
+ 17 757
+ 17 758
+ 96 759
= 760 1
+ 17 753
+ 5 762
+ 96 758
+ 17 764
= 765 25
= 764 1
+ 17 752
+ 5 768
+ 96 757
+ 17 770
= 771 25
= 770 1
+ 17 751
+ 5 774
+ 96 756
+ 17 776
= 777 25
spec 671 613 678
refl 775
law 780
subst 778 774 701 779 781
spec 671 751 678
subst 773 775 702 782 783
refl 769
law 785
subst 772 768 702 784 786
spec 671 752 678
subst 767 769 703 787 788
refl 763
law 790
subst 766 762 703 789 791
spec 671 753 678
subst 761 763 704 792 793
+ 613 244
+ 17 795
+ 635 422
+ 96 797
= 798 97
= 797 1
+ 5 612
+ 5 801
+ 5 802
+ 5 803
+ 17 804
+ 17 634
+ 17 806
+ 17 807
+ 17 808
+ 96 809
= 810 1
+ 17 803
+ 5 812
+ 96 808
+ 17 814
= 815 25
= 814 1
+ 17 802
+ 5 818
+ 96 807
+ 17 820
= 821 25
= 820 1
+ 17 801
+ 5 824
+ 96 806
+ 17 826
= 827 25
spec 671 612 678
refl 825
law 830
subst 828 824 751 829 831
spec 671 801 678
subst 823 825 752 832 833
refl 819
law 835
subst 822 818 752 834 836
spec 671 802 678
subst 817 819 753 837 838
refl 813
law 840
subst 816 812 753 839 841
spec 671 803 678
subst 811 813 754 842 843
+ 612 244
+ 17 845
+ 634 422
+ 96 847
= 848 97
= 847 1
+ 5 611
+ 5 851
+ 5 852
+ 5 853
+ 17 854
+ 17 633
+ 17 856
+ 17 857
+ 17 858
+ 96 859
= 860 1
+ 17 853
+ 5 862
+ 96 858
+ 17 864
= 865 25
= 864 1
+ 17 852
+ 5 868
+ 96 857
+ 17 870
= 871 25
= 870 1
+ 17 851
+ 5 874
+ 96 856
+ 17 876
= 877 25
spec 671 611 678
refl 875
law 880
subst 878 874 801 879 881
spec 671 851 678
subst 873 875 802 882 883
refl 869
law 885
subst 872 868 802 884 886
spec 671 852 678
subst 867 869 803 887 888
refl 863
law 890
subst 866 862 803 889 891
spec 671 853 678
subst 861 863 804 892 893
+ 611 244
+ 17 895
+ 633 422
+ 96 897
= 898 97
= 897 1
+ 5 610
+ 5 901
+ 5 902
+ 5 903
+ 17 904
+ 17 632
+ 17 906
+ 17 907
+ 17 908
+ 96 909
= 910 1
+ 17 903
+ 5 912
+ 96 908
+ 17 914
= 915 25
= 914 1
+ 17 902
+ 5 918
+ 96 907
+ 17 920
= 921 25
= 920 1
+ 17 901
+ 5 924
+ 96 906
+ 17 926
= 927 25
spec 671 610 678
refl 925
law 930
subst 928 924 851 929 931
spec 671 901 678
subst 923 925 852 932 933
refl 919
law 935
subst 922 918 852 934 936
spec 671 902 678
subst 917 919 853 937 938
refl 913
law 940
subst 916 912 853 939 941
spec 671 903 678
subst 911 913 854 942 943
+ 610 244
+ 17 945
+ 632 422
+ 96 947
= 948 97
= 947 1
+ 5 609
+ 5 951
+ 5 952
+ 5 953
+ 96 954
+ 17 631
+ 17 956
+ 17 957
+ 17 958
+ 525 959
= 960 1
+ 96 953
+ 5 962
+ 525 958
+ 17 964
= 965 25
= 964 1
+ 96 952
+ 5 968
+ 525 957
+ 17 970
= 971 25
= 970 1
+ 96 951
+ 5 974
+ 525 956
+ 17 976
= 977 25
+ 525 25
+ 17 673
= 979 980
+ 205 8
+ 205 1
+ 5 983
= 982 984
all 985
spec 34 96 180
spec 986 5 987
spec 981 609 988
refl 975
law 990
subst 978 974 901 989 991
spec 981 951 988
subst 973 975 902 992 993
refl 969
law 995
subst 972 968 902 994 996
spec 981 952 988
subst 967 969 903 997 998
refl 963
law 1000
subst 966 962 903 999 1001
spec 981 953 988
subst 961 963 904 1002 1003
+ 609 244
+ 96 1005
+ 631 422
+ 525 1007
= 1008 673
= 1007 1
+ 5 608
+ 5 1011
+ 5 1012
+ 5 1013
+ 96 1014
+ 17 630
+ 17 1016
+ 17 1017
+ 17 1018
+ 525 1019
= 1020 1
+ 96 1013
+ 5 1022
+ 525 1018
+ 17 1024
= 1025 25
= 1024 1
+ 96 1012
+ 5 1028
+ 525 1017
+ 17 1030
= 1031 25
= 1030 1
+ 96 1011
+ 5 1034
+ 525 1016
+ 17 1036
= 1037 25
spec 981 608 988
refl 1035
law 1040
subst 1038 1034 951 1039 1041
spec 981 1011 988
subst 1033 1035 952 1042 1043
refl 1029
law 1045
subst 1032 1028 952 1044 1046
spec 981 1012 988
subst 1027 1029 953 1047 1048
refl 1023
law 1050
subst 1026 1022 953 1049 1051
spec 981 1013 988
subst 1021 1023 954 1052 1053
+ 608 244
+ 96 1055
+ 630 422
+ 525 1057
= 1058 673
= 1057 1
+ 5 607
+ 5 1061
+ 5 1062
+ 5 1063
+ 96 1064
+ 17 629
+ 17 1066
+ 17 1067
+ 17 1068
+ 525 1069
= 1070 1
+ 96 1063
+ 5 1072
+ 525 1068
+ 17 1074
= 1075 25
= 1074 1
+ 96 1062
+ 5 1078
+ 525 1067
+ 17 1080
= 1081 25
= 1080 1
+ 96 1061
+ 5 1084
+ 525 1066
+ 17 1086
= 1087 25
spec 981 607 988
refl 1085
law 1090
subst 1088 1084 1011 1089 1091
spec 981 1061 988
subst 1083 1085 1012 1092 1093
refl 1079
law 1095
subst 1082 1078 1012 1094 1096
spec 981 1062 988
subst 1077 1079 1013 1097 1098
refl 1073
law 1100
subst 1076 1072 1013 1099 1101
spec 981 1063 988
subst 1071 1073 1014 1102 1103
+ 607 244
+ 96 1105
+ 629 422
+ 525 1107
= 1108 673
= 1107 1
+ 5 606
+ 5 1111
+ 5 1112
+ 5 1113
+ 96 1114
+ 17 628
+ 17 1116
+ 17 1117
+ 17 1118
+ 525 1119
= 1120 1
+ 96 1113
+ 5 1122
+ 525 1118
+ 17 1124
= 1125 25
= 1124 1
+ 96 1112
+ 5 1128
+ 525 1117
+ 17 1130
= 1131 25
= 1130 1
+ 96 1111
+ 5 1134
+ 525 1116
+ 17 1136
= 1137 25
spec 981 606 988
refl 1135
law 1140
subst 1138 1134 1061 1139 1141
spec 981 1111 988
subst 1133 1135 1062 1142 1143
refl 1129
law 1145
subst 1132 1128 1062 1144 1146
spec 981 1112 988
subst 1127 1129 1063 1147 1148
refl 1123
law 1150
subst 1126 1122 1063 1149 1151
spec 981 1113 988
subst 1121 1123 1064 1152 1153
+ 606 244
+ 96 1155
+ 628 422
+ 525 1157
= 1158 673
= 1157 1
+ 5 605
+ 5 1161
+ 5 1162
+ 5 1163
+ 525 1164
+ 17 627
+ 17 1166
+ 17 1167
+ 17 1168
+ 205 1169
= 1170 1
+ 525 1163
+ 5 1172
+ 205 1168
+ 17 1174
= 1175 25
= 1174 1
+ 525 1162
+ 5 1178
+ 205 1167
+ 17 1180
= 1181 25
= 1180 1
+ 525 1161
+ 5 1184
+ 205 1166
+ 17 1186
= 1187 25
+ 205 25
+ 17 983
= 1189 1190
+ 209 8
+ 209 1
+ 5 1193
= 1192 1194
all 1195
spec 34 525 180
spec 1196 5 1197
spec 1191 605 1198
refl 1185
law 1200
subst 1188 1184 1111 1199 1201
spec 1191 1161 1198
subst 1183 1185 1112 1202 1203
refl 1179
law 1205
subst 1182 1178 1112 1204 1206
spec 1191 1162 1198
subst 1177 1179 1113 1207 1208
refl 1173
law 1210
subst 1176 1172 1113 1209 1211
spec 1191 1163 1198
subst 1171 1173 1114 1212 1213
+ 605 244
+ 525 1215
+ 627 422
+ 205 1217
= 1218 983
= 1217 1
+ 5 604
+ 5 1221
+ 5 1222
+ 5 1223
+ 228 1224
+ 17 626
+ 17 1226
+ 17 1227
+ 17 1228
+ 233 1229
= 1230 1
+ 228 1223
+ 5 1232
+ 233 1228
+ 17 1234
= 1235 25
= 1234 1
+ 228 1222
+ 5 1238
+ 233 1227
+ 17 1240
= 1241 25
= 1240 1
+ 228 1221
+ 5 1244
+ 233 1226
+ 17 1246
= 1247 25
+ 233 25
+ 233 1
+ 17 1250
= 1249 1251
+ 545 8
+ 545 1
+ 5 1254
= 1253 1255
all 1256
spec 34 228 180
spec 1257 5 1258
spec 1252 604 1259
refl 1245
law 1261
subst 1248 1244 1161 1260 1262
spec 1252 1221 1259
subst 1243 1245 1162 1263 1264
refl 1239
law 1266
subst 1242 1238 1162 1265 1267
spec 1252 1222 1259
subst 1237 1239 1163 1268 1269
refl 1233
law 1271
subst 1236 1232 1163 1270 1272
spec 1252 1223 1259
subst 1231 1233 1164 1273 1274
+ 604 244
+ 228 1276
+ 626 422
+ 233 1278
= 1279 1250
= 1278 1
+ 5 603
+ 5 1282
+ 5 1283
+ 5 1284
+ 228 1285
+ 17 625
+ 17 1287
+ 17 1288
+ 17 1289
+ 233 1290
= 1291 1
+ 228 1284
+ 5 1293
+ 233 1289
+ 17 1295
= 1296 25
= 1295 1
+ 228 1283
+ 5 1299
+ 233 1288
+ 17 1301
= 1302 25
= 1301 1
+ 228 1282
+ 5 1305
+ 233 1287
+ 17 1307
= 1308 25
spec 1252 603 1259
refl 1306
law 1311
subst 1309 1305 1221 1310 1312
spec 1252 1282 1259
subst 1304 1306 1222 1313 1314
refl 1300
law 1316
subst 1303 1299 1222 1315 1317
spec 1252 1283 1259
subst 1298 1300 1223 1318 1319
refl 1294
law 1321
subst 1297 1293 1223 1320 1322
spec 1252 1284 1259
subst 1292 1294 1224 1323 1324
+ 603 244
+ 228 1326
+ 625 422
+ 233 1328
= 1329 1250
= 1328 1
+ 5 228
+ 5 1332
+ 5 1333
+ 5 1334
+ 228 1335
+ 17 233
+ 17 1337
+ 17 1338
+ 17 1339
+ 233 1340
= 1341 1
+ 228 1334
+ 5 1343
+ 233 1339
+ 17 1345
= 1346 25
= 1345 1
+ 228 1333
+ 5 1349
+ 233 1338
+ 17 1351
= 1352 25
= 1351 1
+ 228 1332
+ 5 1355
+ 233 1337
+ 17 1357
= 1358 25
spec 1252 228 1259
refl 1356
law 1361
subst 1359 1355 1282 1360 1362
spec 1252 1332 1259
subst 1354 1356 1283 1363 1364
refl 1350
law 1366
subst 1353 1349 1283 1365 1367
spec 1252 1333 1259
subst 1348 1350 1284 1368 1369
refl 1344
law 1371
subst 1347 1343 1284 1370 1372
spec 1252 1334 1259
subst 1342 1344 1285 1373 1374
+ 228 244
+ 228 1376
+ 233 422
+ 233 1378
= 1379 1250
= 1378 1
+ 228 243
+ 5 1382
+ 233 421
+ 17 1384
= 1385 25
= 1384 1
+ 228 242
+ 5 1388
+ 233 420
+ 17 1390
= 1391 25
= 1390 1
+ 228 5
+ 5 1394
+ 233 17
+ 17 1396
= 1397 25
+ 1 233
= 1250 1399
spec 15 228 180
spec 1400 5 1401
refl 1395
law 1403
subst 1398 1394 1332 1402 1404
spec 1252 5 1259
subst 1393 1395 1333 1405 1406
refl 1389
law 1408
subst 1392 1388 1333 1407 1409
spec 1252 242 1259
subst 1387 1389 1334 1410 1411
refl 1383
law 1413
subst 1386 1382 1334 1412 1414
spec 1252 243 1259
subst 1381 1383 1335 1415 1416
refl 1377
law 1418
subst 1380 1376 1335 1417 1419
+ 625 1
+ 233 1250
= 1421 1422
+ 545 5
+ 1424 1
= 1425 1253
all 1426
spec 23 228 180
spec 1427 228 1428
spec 1423 244 1429
subst 1331 1377 1336 1420 1430
subst 1331 1336 1285 1375 1431
refl 1327
law 1433
subst 1330 1326 1285 1432 1434
+ 626 1
+ 233 1421
= 1436 1437
spec 1427 603 1428
spec 1438 244 1439
subst 1281 1327 1286 1435 1440
subst 1281 1286 1224 1325 1441
refl 1277
law 1443
subst 1280 1276 1224 1442 1444
+ 627 1
+ 233 1436
= 1446 1447
spec 1427 604 1428
spec 1448 244 1449
subst 1220 1277 1225 1445 1450
subst 1220 1225 1164 1275 1451
refl 1216
law 1453
subst 1219 1215 1164 1452 1454
+ 628 1
+ 205 1446
= 1456 1457
+ 209 5
+ 1459 1
= 1460 1192
all 1461
spec 23 525 180
spec 1462 605 1463
spec 1458 244 1464
subst 1160 1216 1165 1455 1465
subst 1160 1165 1114 1214 1466
refl 1156
law 1468
subst 1159 1155 1114 1467 1469
+ 629 1
+ 525 1456
= 1471 1472
+ 205 5
+ 1474 1
= 1475 982
all 1476
spec 23 96 180
spec 1477 606 1478
spec 1473 244 1479
subst 1110 1156 1115 1470 1480
subst 1110 1115 1064 1154 1481
refl 1106
law 1483
subst 1109 1105 1064 1482 1484
+ 630 1
+ 525 1471
= 1486 1487
spec 1477 607 1478
spec 1488 244 1489
subst 1060 1106 1065 1485 1490
subst 1060 1065 1014 1104 1491
refl 1056
law 1493
subst 1059 1055 1014 1492 1494
+ 631 1
+ 525 1486
= 1496 1497
spec 1477 608 1478
spec 1498 244 1499
subst 1010 1056 1015 1495 1500
subst 1010 1015 954 1054 1501
refl 1006
law 1503
subst 1009 1005 954 1502 1504
+ 632 1
+ 525 1496
= 1506 1507
spec 1477 609 1478
spec 1508 244 1509
subst 950 1006 955 1505 1510
subst 950 955 904 1004 1511
refl 946
law 1513
subst 949 945 904 1512 1514
+ 633 1
+ 96 1506
= 1516 1517
+ 525 5
+ 1519 1
= 1520 672
all 1521
spec 23 17 180
spec 1522 610 1523
spec 1518 244 1524
subst 900 946 905 1515 1525
subst 900 905 854 944 1526
refl 896
law 1528
subst 899 895 854 1527 1529
+ 634 1
+ 96 1516
= 1531 1532
spec 1522 611 1523
spec 1533 244 1534
subst 850 896 855 1530 1535
subst 850 855 804 894 1536
refl 846
law 1538
subst 849 845 804 1537 1539
+ 635 1
+ 96 1531
= 1541 1542
spec 1522 612 1523
spec 1543 244 1544
subst 800 846 805 1540 1545
subst 800 805 754 844 1546
refl 796
law 1548
subst 799 795 754 1547 1549
+ 636 1
+ 96 1541
= 1551 1552
spec 1522 613 1523
spec 1553 244 1554
subst 750 796 755 1550 1555
subst 750 755 704 794 1556
refl 746
law 1558
subst 749 745 704 1557 1559
+ 637 1
+ 96 1551
= 1561 1562
spec 1522 614 1523
spec 1563 244 1564
subst 700 746 705 1560 1565
subst 700 705 644 744 1566
refl 696
law 1568
subst 699 695 644 1567 1569
+ 638 1
+ 96 1561
= 1571 1572
spec 1522 615 1523
spec 1573 244 1574
subst 640 696 645 1570 1575
subst 640 645 620 694 1576
+ 616 238
+ 638 240
= 1579 1571
refl 1578
law 1581
subst 1580 238 244 523 1582
= 621 540
= 563 1
+ 96 525
+ 96 1586
+ 96 1587
+ 96 1588
+ 17 1589
+ 17 1590
+ 17 1591
+ 17 1592
+ 17 1593
+ 17 1594
+ 1595 605
+ 525 205
+ 525 1597
+ 525 1598
+ 525 1599
+ 96 1600
+ 96 1601
+ 96 1602
+ 96 1603
+ 96 1604
+ 96 1605
+ 1606 627
= 1607 1
+ 1594 605
+ 17 1609
+ 1605 627
+ 96 1611
= 1612 97
= 1611 1
+ 1593 605
+ 17 1615
+ 1604 627
+ 96 1617
= 1618 97
= 1617 1
+ 1592 605
+ 17 1621
+ 1603 627
+ 96 1623
= 1624 97
= 1623 1
+ 1591 605
+ 17 1627
+ 1602 627
+ 96 1629
= 1630 97
= 1629 1
+ 1590 605
+ 17 1633
+ 1601 627
+ 96 1635
= 1636 97
= 1635 1
+ 1589 605
+ 17 1639
+ 1600 627
+ 96 1641
= 1642 97
= 1641 1
+ 1588 605
+ 96 1645
+ 1599 627
+ 525 1647
= 1648 673
= 1647 1
+ 1587 605
+ 96 1651
+ 1598 627
+ 525 1653
= 1654 673
= 1653 1
+ 1586 605
+ 96 1657
+ 1597 627
+ 525 1659
= 1660 673
+ 1597 1
+ 525 983
= 1662 1663
spec 1477 525 1478
spec 1664 605 1665
refl 1658
law 1667
subst 1661 1657 607 1666 1668
+ 1598 1
+ 525 1662
= 1670 1671
spec 1477 1586 1478
spec 1672 605 1673
subst 1656 1658 608 1669 1674
refl 1652
law 1676
subst 1655 1651 608 1675 1677
+ 1599 1
+ 525 1670
= 1679 1680
spec 1477 1587 1478
spec 1681 605 1682
subst 1650 1652 609 1678 1683
refl 1646
law 1685
subst 1649 1645 609 1684 1686
+ 1600 1
+ 525 1679
= 1688 1689
spec 1477 1588 1478
spec 1690 605 1691
subst 1644 1646 610 1687 1692
refl 1640
law 1694
subst 1643 1639 610 1693 1695
+ 1601 1
+ 96 1688
= 1697 1698
spec 1522 1589 1523
spec 1699 605 1700
subst 1638 1640 611 1696 1701
refl 1634
law 1703
subst 1637 1633 611 1702 1704
+ 1602 1
+ 96 1697
= 1706 1707
spec 1522 1590 1523
spec 1708 605 1709
subst 1632 1634 612 1705 1710
refl 1628
law 1712
subst 1631 1627 612 1711 1713
+ 1603 1
+ 96 1706
= 1715 1716
spec 1522 1591 1523
spec 1717 605 1718
subst 1626 1628 613 1714 1719
refl 1622
law 1721
subst 1625 1621 613 1720 1722
+ 1604 1
+ 96 1715
= 1724 1725
spec 1522 1592 1523
spec 1726 605 1727
subst 1620 1622 614 1723 1728
refl 1616
law 1730
subst 1619 1615 614 1729 1731
+ 1605 1
+ 96 1724
= 1733 1734
spec 1522 1593 1523
spec 1735 605 1736
subst 1614 1616 615 1732 1737
refl 1610
law 1739
subst 1613 1609 615 1738 1740
+ 1606 1
+ 96 1733
= 1742 1743
spec 1522 1594 1523
spec 1744 605 1745
subst 1608 1610 616 1741 1746
+ 1595 534
+ 1606 562
= 1749 1742
= 562 1
* 250 228
* 250 233
= 1753 1
* 249 228
+ 576 1755
* 51 233
* 249 233
+ 1757 1758
= 1759 1
+ 228 1755
+ 233 1758
= 1762 1250
= 1758 1
* 248 228
+ 576 1765
* 248 233
+ 1757 1767
= 1768 1
+ 228 1765
+ 233 1767
= 1771 1250
= 1767 1
+ 576 576
+ 1757 1757
= 1775 1
+ 228 576
+ 233 1757
= 1778 1250
spec 56 228 180
refl 1777
law 1781
subst 1779 576 228 1780 1782
+ 1 1757
= 1775 1784
refl 1774
law 1786
subst 1785 576 228 1780 1787
subst 1776 1777 603 1783 1788
spec 474 228 480
subst 1773 1774 603 1789 1790
refl 1770
law 1792
subst 1772 1765 603 1791 1793
+ 1 1767
= 1768 1795
refl 1766
law 1797
subst 1796 576 228 1780 1798
subst 1769 1770 604 1794 1799
spec 494 228 495
subst 1764 1766 604 1800 1801
refl 1761
law 1803
subst 1763 1755 604 1802 1804
+ 1 1758
= 1759 1806
refl 1756
law 1808
subst 1807 576 228 1780 1809
subst 1760 1761 605 1805 1810
spec 509 228 510
subst 1754 1756 605 1811 1812
* 1 233
= 562 1814
refl 534
law 1816
subst 1815 174 250 410 1817
subst 1751 1752 605 1813 1818
refl 1748
law 1820
subst 1750 534 605 1819 1821
+ 1 562
= 563 1823
= 561 1
+ 17 422
+ 17 1826
+ 1589 1827
+ 96 96
+ 96 1829
+ 96 1830
+ 96 1831
+ 96 1832
+ 1600 1833
= 1834 1
+ 17 1588
+ 17 1836
+ 17 1837
+ 17 1838
+ 17 1839
+ 17 1840
+ 96 1841
+ 96 1599
+ 96 1843
+ 96 1844
+ 96 1845
+ 96 1846
+ 96 1847
+ 525 1848
= 1849 1
+ 96 1840
+ 17 1851
+ 525 1847
+ 96 1853
= 1854 97
= 1853 1
+ 96 1839
+ 17 1857
+ 525 1846
+ 96 1859
= 1860 97
= 1859 1
+ 96 1838
+ 17 1863
+ 525 1845
+ 96 1865
= 1866 97
= 1865 1
+ 96 1837
+ 17 1869
+ 525 1844
+ 96 1871
= 1872 97
= 1871 1
+ 96 1836
+ 17 1875
+ 525 1843
+ 96 1877
= 1878 97
+ 525 97
+ 96 673
= 1880 1881
spec 986 17 987
spec 1882 1588 1883
refl 1876
law 1885
subst 1879 1875 1590 1884 1886
spec 1882 1836 1883
subst 1874 1876 1591 1887 1888
refl 1870
law 1890
subst 1873 1869 1591 1889 1891
spec 1882 1837 1883
subst 1868 1870 1592 1892 1893
refl 1864
law 1895
subst 1867 1863 1592 1894 1896
spec 1882 1838 1883
subst 1862 1864 1593 1897 1898
refl 1858
law 1900
subst 1861 1857 1593 1899 1901
spec 1882 1839 1883
subst 1856 1858 1594 1902 1903
refl 1852
law 1905
subst 1855 1851 1594 1904 1906
spec 1882 1840 1883
subst 1850 1852 1595 1907 1908
+ 1588 1827
+ 96 1910
+ 1599 1833
+ 525 1912
= 1913 673
= 1912 1
+ 17 1587
+ 17 1916
+ 17 1917
+ 17 1918
+ 17 1919
+ 17 1920
+ 96 1921
+ 96 1598
+ 96 1923
+ 96 1924
+ 96 1925
+ 96 1926
+ 96 1927
+ 525 1928
= 1929 1
+ 96 1920
+ 17 1931
+ 525 1927
+ 96 1933
= 1934 97
= 1933 1
+ 96 1919
+ 17 1937
+ 525 1926
+ 96 1939
= 1940 97
= 1939 1
+ 96 1918
+ 17 1943
+ 525 1925
+ 96 1945
= 1946 97
= 1945 1
+ 96 1917
+ 17 1949
+ 525 1924
+ 96 1951
= 1952 97
= 1951 1
+ 96 1916
+ 17 1955
+ 525 1923
+ 96 1957
= 1958 97
spec 1882 1587 1883
refl 1956
law 1961
subst 1959 1955 1836 1960 1962
spec 1882 1916 1883
subst 1954 1956 1837 1963 1964
refl 1950
law 1966
subst 1953 1949 1837 1965 1967
spec 1882 1917 1883
subst 1948 1950 1838 1968 1969
refl 1944
law 1971
subst 1947 1943 1838 1970 1972
spec 1882 1918 1883
subst 1942 1944 1839 1973 1974
refl 1938
law 1976
subst 1941 1937 1839 1975 1977
spec 1882 1919 1883
subst 1936 1938 1840 1978 1979
refl 1932
law 1981
subst 1935 1931 1840 1980 1982
spec 1882 1920 1883
subst 1930 1932 1841 1983 1984
+ 1587 1827
+ 96 1986
+ 1598 1833
+ 525 1988
= 1989 673
= 1988 1
+ 17 1586
+ 17 1992
+ 17 1993
+ 17 1994
+ 17 1995
+ 17 1996
+ 96 1997
+ 96 1597
+ 96 1999
+ 96 2000
+ 96 2001
+ 96 2002
+ 96 2003
+ 525 2004
= 2005 1
+ 96 1996
+ 17 2007
+ 525 2003
+ 96 2009
= 2010 97
= 2009 1
+ 96 1995
+ 17 2013
+ 525 2002
+ 96 2015
= 2016 97
= 2015 1
+ 96 1994
+ 17 2019
+ 525 2001
+ 96 2021
= 2022 97
= 2021 1
+ 96 1993
+ 17 2025
+ 525 2000
+ 96 2027
= 2028 97
= 2027 1
+ 96 1992
+ 17 2031
+ 525 1999
+ 96 2033
= 2034 97
spec 1882 1586 1883
refl 2032
law 2037
subst 2035 2031 1916 2036 2038
spec 1882 1992 1883
subst 2030 2032 1917 2039 2040
refl 2026
law 2042
subst 2029 2025 1917 2041 2043
spec 1882 1993 1883
subst 2024 2026 1918 2044 2045
refl 2020
law 2047
subst 2023 2019 1918 2046 2048
spec 1882 1994 1883
subst 2018 2020 1919 2049 2050
refl 2014
law 2052
subst 2017 2013 1919 2051 2053
spec 1882 1995 1883
subst 2012 2014 1920 2054 2055
refl 2008
law 2057
subst 2011 2007 1920 2056 2058
spec 1882 1996 1883
subst 2006 2008 1921 2059 2060
+ 1586 1827
+ 96 2062
+ 1597 1833
+ 525 2064
= 2065 673
= 2064 1
+ 17 525
+ 17 2068
+ 17 2069
+ 17 2070
+ 17 2071
+ 17 2072
+ 96 2073
+ 96 205
+ 96 2075
+ 96 2076
+ 96 2077
+ 96 2078
+ 96 2079
+ 525 2080
= 2081 1
+ 96 2072
+ 17 2083
+ 525 2079
+ 96 2085
= 2086 97
= 2085 1
+ 96 2071
+ 17 2089
+ 525 2078
+ 96 2091
= 2092 97
= 2091 1
+ 96 2070
+ 17 2095
+ 525 2077
+ 96 2097
= 2098 97
= 2097 1
+ 96 2069
+ 17 2101
+ 525 2076
+ 96 2103
= 2104 97
= 2103 1
+ 96 2068
+ 17 2107
+ 525 2075
+ 96 2109
= 2110 97
spec 1882 525 1883
refl 2108
law 2113
subst 2111 2107 1992 2112 2114
spec 1882 2068 1883
subst 2106 2108 1993 2115 2116
refl 2102
law 2118
subst 2105 2101 1993 2117 2119
spec 1882 2069 1883
subst 2100 2102 1994 2120 2121
refl 2096
law 2123
subst 2099 2095 1994 2122 2124
spec 1882 2070 1883
subst 2094 2096 1995 2125 2126
refl 2090
law 2128
subst 2093 2089 1995 2127 2129
spec 1882 2071 1883
subst 2088 2090 1996 2130 2131
refl 2084
law 2133
subst 2087 2083 1996 2132 2134
spec 1882 2072 1883
subst 2082 2084 1997 2135 2136
+ 525 1827
+ 96 2138
+ 205 1833
+ 525 2140
= 2141 673
= 2140 1
+ 525 1826
+ 17 2144
+ 205 1832
+ 96 2146
= 2147 97
= 2146 1
+ 525 422
+ 17 2150
+ 205 1831
+ 96 2152
= 2153 97
= 2152 1
+ 525 421
+ 17 2156
+ 205 1830
+ 96 2158
= 2159 97
= 2158 1
+ 525 420
+ 17 2162
+ 205 1829
+ 96 2164
= 2165 97
= 2164 1
+ 525 17
+ 17 2168
+ 205 96
+ 96 2170
= 2171 97
+ 1 205
= 983 2173
spec 15 525 180
spec 2174 17 2175
refl 2169
law 2177
subst 2172 2168 2068 2176 2178
+ 205 97
+ 96 983
= 2180 2181
spec 1196 17 1197
spec 2182 17 2183
subst 2167 2169 2069 2179 2184
refl 2163
law 2186
subst 2166 2162 2069 2185 2187
spec 2182 420 2183
subst 2161 2163 2070 2188 2189
refl 2157
law 2191
subst 2160 2156 2070 2190 2192
spec 2182 421 2183
subst 2155 2157 2071 2193 2194
refl 2151
law 2196
subst 2154 2150 2071 2195 2197
spec 2182 422 2183
subst 2149 2151 2072 2198 2199
refl 2145
law 2201
subst 2148 2144 2072 2200 2202
spec 2182 1826 2183
subst 2143 2145 2073 2203 2204
refl 2139
law 2206
subst 2142 2138 2073 2205 2207
spec 1664 1827 1665
subst 2067 2139 2074 2208 2209
subst 2067 2074 1997 2137 2210
refl 2063
law 2212
subst 2066 2062 1997 2211 2213
spec 1672 1827 1673
subst 1991 2063 1998 2214 2215
subst 1991 1998 1921 2061 2216
refl 1987
law 2218
subst 1990 1986 1921 2217 2219
spec 1681 1827 1682
subst 1915 1987 1922 2220 2221
subst 1915 1922 1841 1985 2222
refl 1911
law 2224
subst 1914 1910 1841 2223 2225
spec 1690 1827 1691
subst 1835 1911 1842 2226 2227
subst 1835 1842 1595 1909 2228
+ 1589 532
+ 1600 560
= 2231 1688
= 560 1
+ 51 250
+ 51 2234
* 2235 17
* 2235 96
= 2237 1
* 2234 17
+ 439 2239
* 51 96
* 2234 96
+ 2241 2242
= 2243 1
+ 17 2239
+ 96 2242
= 2246 97
= 2242 1
+ 439 434
* 250 96
+ 2241 2250
= 2251 1
+ 17 434
+ 96 2250
= 2254 97
= 2250 1
* 249 96
+ 2241 2257
= 2258 1
+ 96 2257
= 2260 97
= 2257 1
* 248 96
+ 2241 2263
= 2264 1
+ 96 2263
= 2266 97
= 2263 1
+ 2241 2241
= 2269 1
+ 96 2241
= 2271 97
spec 56 17 180
refl 460
law 2274
subst 2272 439 17 2273 2275
+ 1 2241
= 2269 2277
refl 457
law 2279
subst 2278 439 17 2273 2280
subst 2270 460 420 2276 2281
spec 474 17 480
subst 2268 457 420 2282 2283
refl 453
law 2285
subst 2267 449 420 2284 2286
+ 1 2263
= 2264 2288
refl 450
law 2290
subst 2289 439 17 2273 2291
subst 2265 453 421 2287 2292
spec 494 17 495
subst 2262 450 421 2293 2294
refl 444
law 2296
subst 2261 440 421 2295 2297
+ 1 2257
= 2258 2299
refl 441
law 2301
subst 2300 439 17 2273 2302
subst 2259 444 422 2298 2303
spec 509 17 510
subst 2256 441 422 2304 2305
refl 2253
law 2307
subst 2255 434 422 2306 2308
+ 1 2250
= 2251 2310
refl 2249
law 2312
subst 2311 439 17 2273 2313
subst 2252 2253 1826 2309 2314
* 2234 1
+ 55 507
= 2316 2317
spec 478 250 479
spec 2318 17 2319
subst 2248 2249 1826 2315 2320
refl 2245
law 2322
subst 2247 2239 1826 2321 2323
+ 1 2242
= 2243 2325
refl 2240
law 2327
subst 2326 439 17 2273 2328
subst 2244 2245 1827 2324 2329
* 2235 1
+ 55 2316
= 2331 2332
spec 478 2234 479
spec 2333 17 2334
subst 2238 2240 1827 2330 2335
* 1 96
= 560 2337
= 531 1
+ 2234 51
= 2340 1
+ 250 51
+ 51 2342
= 2343 166
= 2342 1
+ 51 327
= 2346 166
refl 2346
law 2348
subst 2347 327 250 351 2349
+ 250 1
+ 51 346
= 2351 2352
spec 339 249 340
spec 2353 51 2354
subst 2345 2346 2234 2350 2355
refl 2343
law 2357
subst 2344 2342 2234 2356 2358
+ 2234 1
+ 51 2351
= 2360 2361
spec 339 250 340
spec 2362 51 2363
subst 2341 2343 2235 2359 2364
s 2234
= 1 2340
+ 2234 0
s 2368
= 2369 136
add0 2234
law 2371
refl 2369
law 2373
subst 2370 2368 2234 2372 2374
addS 2234 0
law 2376
subst 2341 2369 2366 2375 2377
refl 2340
law 2379
subst 2367 2340 2366 2378 2380
= 531 136
= 530 1
s 250
= 1 2342
+ 250 0
s 2386
= 2387 136
add0 250
law 2389
refl 2387
law 2391
subst 2388 2386 250 2390 2392
addS 250 0
law 2394
subst 2345 2387 2384 2393 2395
refl 2342
law 2397
subst 2385 2342 2384 2396 2398
= 530 136
refl 530
law 2401
subst 2400 174 250 410 2402
subst 2383 2384 2342 2399 2403
subst 2383 2342 2234 2356 2404
refl 531
law 2406
subst 2382 530 2234 2405 2407
subst 2339 2366 2340 2381 2408
subst 2339 2340 2235 2365 2409
refl 532
law 2411
subst 2338 531 2235 2410 2412
subst 2233 2236 1827 2336 2413
refl 2230
law 2415
subst 2232 532 1827 2414 2416
+ 1 560
= 561 2418
= 559 1
+ 525 1831
+ 525 525
+ 525 2422
+ 525 2423
+ 205 2424
= 2425 1
+ 525 1830
+ 96 2427
+ 205 2423
+ 525 2429
= 2430 673
= 2429 1
+ 525 1829
+ 96 2433
+ 205 2422
+ 525 2435
= 2436 673
= 2435 1
+ 525 96
+ 96 2439
+ 205 525
+ 525 2441
= 2442 673
spec 2174 96 2175
refl 2440
law 2445
subst 2443 2439 1586 2444 2446
+ 205 673
= 2448 1663
spec 1196 96 1197
spec 2449 96 2450
subst 2438 2440 1587 2447 2451
refl 2434
law 2453
subst 2437 2433 1587 2452 2454
spec 2449 1829 2450
subst 2432 2434 1588 2455 2456
refl 2428
law 2458
subst 2431 2427 1588 2457 2459
spec 2449 1830 2450
subst 2426 2428 1589 2460 2461
+ 525 528
+ 205 558
= 2464 983
= 558 1
* 250 525
= 2467 1
* 249 525
+ 526 2469
= 2470 1
+ 525 2469
= 2472 673
= 2469 1
* 248 525
+ 526 2475
= 2476 1
+ 525 2475
= 2478 673
= 2475 1
+ 526 526
= 2481 1
+ 525 526
= 2483 673
spec 56 96 180
refl 2271
law 2486
subst 2484 2241 96 2485 2487
+ 1 526
= 2481 2489
refl 2269
law 2491
subst 2490 2241 96 2485 2492
subst 2482 2271 1829 2488 2493
spec 474 96 480
subst 2480 2269 1829 2494 2495
refl 2266
law 2497
subst 2479 2263 1829 2496 2498
+ 1 2475
= 2476 2500
refl 2264
law 2502
subst 2501 2241 96 2485 2503
subst 2477 2266 1830 2499 2504
spec 494 96 495
subst 2474 2264 1830 2505 2506
refl 2260
law 2508
subst 2473 2257 1830 2507 2509
+ 1 2469
= 2470 2511
refl 2258
law 2513
subst 2512 2241 96 2485 2514
subst 2471 2260 1831 2510 2515
spec 509 96 510
subst 2468 2258 1831 2516 2517
* 1 525
= 558 2519
refl 528
law 2521
subst 2520 174 250 410 2522
subst 2466 2250 1831 2518 2523
refl 2463
law 2525
subst 2465 528 1831 2524 2526
+ 1 558
= 559 2528
= 557 1
+ 0 525
spec 3 525 180
= 557 2
spec 56 525 180
refl 527
law 2535
subst 2533 526 525 2534 2536
subst 2530 2531 525 2532 2537
refl 529
law 2539
subst 2529 527 525 2538 2540
subst 2420 2463 2421 2527 2541
subst 2420 2421 1589 2462 2542
refl 533
law 2544
subst 2419 529 1589 2543 2545
subst 1825 2230 1828 2417 2546
subst 1825 1828 1595 2229 2547
refl 535
law 2549
subst 1824 533 1595 2548 2550
subst 1585 1748 1596 1822 2551
subst 1585 1596 616 1747 2552
refl 537
law 2554
subst 1584 535 616 2553 2555
subst 623 1578 624 1583 2556
subst 623 624 620 1577 2557
subst 622 537 620 2558 2555
* 51 620
+ 17 638
+ 17 2561
+ 17 2562
+ 17 2563
* 51 2564
= 2565 1
* 51 619
+ 436 2567
* 51 2563
+ 439 2569
= 2570 1
+ 5 2567
+ 17 2569
= 2573 25
= 2569 1
* 51 618
+ 436 2576
* 51 2562
+ 439 2578
= 2579 1
+ 5 2576
+ 17 2578
= 2582 25
= 2578 1
* 51 617
+ 436 2585
* 51 2561
+ 439 2587
= 2588 1
+ 5 2585
+ 17 2587
= 2591 25
= 2587 1
* 51 616
+ 436 2594
* 51 638
+ 439 2596
= 2597 1
+ 5 2594
+ 17 2596
= 2600 25
= 2596 1
* 51 615
+ 439 2603
* 51 637
+ 2241 2605
= 2606 1
+ 17 2603
+ 96 2605
= 2609 97
= 2605 1
* 51 614
+ 439 2612
* 51 636
+ 2241 2614
= 2615 1
+ 17 2612
+ 96 2614
= 2618 97
= 2614 1
* 51 613
+ 439 2621
* 51 635
+ 2241 2623
= 2624 1
+ 17 2621
+ 96 2623
= 2627 97
= 2623 1
* 51 612
+ 439 2630
* 51 634
+ 2241 2632
= 2633 1
+ 17 2630
+ 96 2632
= 2636 97
= 2632 1
* 51 611
+ 439 2639
* 51 633
+ 2241 2641
= 2642 1
+ 17 2639
+ 96 2641
= 2645 97
= 2641 1
* 51 610
+ 439 2648
* 51 632
+ 2241 2650
= 2651 1
+ 17 2648
+ 96 2650
= 2654 97
= 2650 1
* 51 609
+ 2241 2657
* 51 631
+ 526 2659
= 2660 1
+ 96 2657
+ 525 2659
= 2663 673
= 2659 1
* 51 608
+ 2241 2666
* 51 630
+ 526 2668
= 2669 1
+ 96 2666
+ 525 2668
= 2672 673
= 2668 1
* 51 607
+ 2241 2675
* 51 629
+ 526 2677
= 2678 1
+ 96 2675
+ 525 2677
= 2681 673
= 2677 1
* 51 606
+ 2241 2684
* 51 628
+ 526 2686
= 2687 1
+ 96 2684
+ 525 2686
= 2690 673
= 2686 1
* 51 605
+ 526 2693
* 51 627
+ 556 2695
= 2696 1
+ 525 2693
+ 205 2695
= 2699 983
= 2695 1
* 51 604
+ 576 2702
* 51 626
+ 1757 2704
= 2705 1
+ 228 2702
+ 233 2704
= 2708 1250
= 2704 1
* 51 603
+ 576 2711
* 51 625
+ 1757 2713
= 2714 1
+ 228 2711
+ 233 2713
= 2717 1250
= 2713 1
* 51 1250
+ 1757 55
= 2720 2721
* 51 8
+ 436 55
= 2723 2724
all 2725
spec 74 51 180
spec 2726 228 2727
spec 2722 228 2728
subst 2719 1774 603 1789 2729
refl 2716
law 2731
subst 2718 2711 603 2730 2732
+ 1 2713
= 2714 2734
refl 2712
law 2736
subst 2735 576 228 1780 2737
subst 2715 2716 604 2733 2738
spec 2722 603 2728
subst 2710 2712 604 2739 2740
refl 2707
law 2742
subst 2709 2702 604 2741 2743
+ 1 2704
= 2705 2745
refl 2703
law 2747
subst 2746 576 228 1780 2748
subst 2706 2707 605 2744 2749
spec 2722 604 2728
subst 2701 2703 605 2750 2751
refl 2698
law 2753
subst 2700 2693 605 2752 2754
+ 1 2695
= 2696 2756
refl 2694
law 2758
subst 2757 526 525 2534 2759
subst 2697 2698 606 2755 2760
* 51 983
+ 556 55
= 2762 2763
spec 2726 525 2727
spec 2764 605 2765
subst 2692 2694 606 2761 2766
refl 2689
law 2768
subst 2691 2684 606 2767 2769
+ 1 2686
= 2687 2771
refl 2685
law 2773
subst 2772 2241 96 2485 2774
subst 2688 2689 607 2770 2775
* 51 673
+ 526 55
= 2777 2778
spec 2726 96 2727
spec 2779 606 2780
subst 2683 2685 607 2776 2781
refl 2680
law 2783
subst 2682 2675 607 2782 2784
+ 1 2677
= 2678 2786
refl 2676
law 2788
subst 2787 2241 96 2485 2789
subst 2679 2680 608 2785 2790
spec 2779 607 2780
subst 2674 2676 608 2791 2792
refl 2671
law 2794
subst 2673 2666 608 2793 2795
+ 1 2668
= 2669 2797
refl 2667
law 2799
subst 2798 2241 96 2485 2800
subst 2670 2671 609 2796 2801
spec 2779 608 2780
subst 2665 2667 609 2802 2803
refl 2662
law 2805
subst 2664 2657 609 2804 2806
+ 1 2659
= 2660 2808
refl 2658
law 2810
subst 2809 2241 96 2485 2811
subst 2661 2662 610 2807 2812
spec 2779 609 2780
subst 2656 2658 610 2813 2814
refl 2653
law 2816
subst 2655 2648 610 2815 2817
+ 1 2650
= 2651 2819
refl 2649
law 2821
subst 2820 439 17 2273 2822
subst 2652 2653 611 2818 2823
* 51 97
+ 2241 55
= 2825 2826
spec 2726 17 2727
spec 2827 610 2828
subst 2647 2649 611 2824 2829
refl 2644
law 2831
subst 2646 2639 611 2830 2832
+ 1 2641
= 2642 2834
refl 2640
law 2836
subst 2835 439 17 2273 2837
subst 2643 2644 612 2833 2838
spec 2827 611 2828
subst 2638 2640 612 2839 2840
refl 2635
law 2842
subst 2637 2630 612 2841 2843
+ 1 2632
= 2633 2845
refl 2631
law 2847
subst 2846 439 17 2273 2848
subst 2634 2635 613 2844 2849
spec 2827 612 2828
subst 2629 2631 613 2850 2851
refl 2626
law 2853
subst 2628 2621 613 2852 2854
+ 1 2623
= 2624 2856
refl 2622
law 2858
subst 2857 439 17 2273 2859
subst 2625 2626 614 2855 2860
spec 2827 613 2828
subst 2620 2622 614 2861 2862
refl 2617
law 2864
subst 2619 2612 614 2863 2865
+ 1 2614
= 2615 2867
refl 2613
law 2869
subst 2868 439 17 2273 2870
subst 2616 2617 615 2866 2871
spec 2827 614 2828
subst 2611 2613 615 2872 2873
refl 2608
law 2875
subst 2610 2603 615 2874 2876
+ 1 2605
= 2606 2878
refl 2604
law 2880
subst 2879 439 17 2273 2881
subst 2607 2608 616 2877 2882
spec 2827 615 2828
subst 2602 2604 616 2883 2884
refl 2599
law 2886
subst 2601 2594 616 2885 2887
+ 1 2596
= 2597 2889
refl 2595
law 2891
subst 2890 436 5 462 2892
subst 2598 2599 617 2888 2893
* 51 25
+ 439 55
= 2895 2896
spec 2726 5 2727
spec 2897 616 2898
subst 2593 2595 617 2894 2899
refl 2590
law 2901
subst 2592 2585 617 2900 2902
+ 1 2587
= 2588 2904
refl 2586
law 2906
subst 2905 436 5 462 2907
subst 2589 2590 618 2903 2908
spec 2897 617 2898
subst 2584 2586 618 2909 2910
refl 2581
law 2912
subst 2583 2576 618 2911 2913
+ 1 2578
= 2579 2915
refl 2577
law 2917
subst 2916 436 5 462 2918
subst 2580 2581 619 2914 2919
spec 2897 618 2898
subst 2575 2577 619 2920 2921
refl 2572
law 2923
subst 2574 2567 619 2922 2924
+ 1 2569
= 2570 2926
refl 2568
law 2928
subst 2927 436 5 462 2929
subst 2571 2572 620 2925 2930
spec 2897 619 2898
subst 2566 2568 620 2931 2932
= 601 55
= 600 1
+ 5 1595
+ 5 2936
+ 5 2937
+ 5 2938
+ 2939 605
+ 17 1606
+ 17 2941
+ 17 2942
+ 17 2943
+ 2944 627
= 2945 1
+ 2938 605
+ 5 2947
+ 2943 627
+ 17 2949
= 2950 25
= 2949 1
+ 2937 605
+ 5 2953
+ 2942 627
+ 17 2955
= 2956 25
= 2955 1
+ 2936 605
+ 5 2959
+ 2941 627
+ 17 2961
= 2962 25
= 2961 1
+ 5 1596
+ 17 1607
= 2966 25
refl 2965
law 2968
subst 2967 1596 616 1747 2969
+ 2941 1
+ 17 1742
= 2971 2972
+ 96 5
+ 2974 1
+ 96 8
= 2975 2976
all 2977
spec 23 5 180
spec 2978 1595 2979
spec 2973 605 2980
subst 2964 2965 617 2970 2981
refl 2960
law 2983
subst 2963 2959 617 2982 2984
+ 2942 1
+ 17 2971
= 2986 2987
spec 2978 2936 2979
spec 2988 605 2989
subst 2958 2960 618 2985 2990
refl 2954
law 2992
subst 2957 2953 618 2991 2993
+ 2943 1
+ 17 2986
= 2995 2996
spec 2978 2937 2979
spec 2997 605 2998
subst 2952 2954 619 2994 2999
refl 2948
law 3001
subst 2951 2947 619 3000 3002
+ 2944 1
+ 17 2995
= 3004 3005
spec 2978 2938 2979
spec 3006 605 3007
subst 2946 2948 620 3003 3008
+ 2939 534
+ 2944 562
= 3011 3004
refl 3010
law 3013
subst 3012 534 605 1819 3014
= 600 1823
= 599 1
+ 1595 244
+ 1606 422
= 3019 1
+ 5 1594
+ 5 3021
+ 5 3022
+ 5 3023
+ 17 3024
+ 17 1605
+ 17 3026
+ 17 3027
+ 17 3028
+ 96 3029
= 3030 1
+ 17 3023
+ 5 3032
+ 96 3028
+ 17 3034
= 3035 25
= 3034 1
+ 17 3022
+ 5 3038
+ 96 3027
+ 17 3040
= 3041 25
= 3040 1
+ 17 3021
+ 5 3044
+ 96 3026
+ 17 3046
= 3047 25
spec 671 1594 678
refl 3045
law 3050
subst 3048 3044 2936 3049 3051
spec 671 3021 678
subst 3043 3045 2937 3052 3053
refl 3039
law 3055
subst 3042 3038 2937 3054 3056
spec 671 3022 678
subst 3037 3039 2938 3057 3058
refl 3033
law 3060
subst 3036 3032 2938 3059 3061
spec 671 3023 678
subst 3031 3033 2939 3062 3063
+ 1594 244
+ 17 3065
+ 1605 422
+ 96 3067
= 3068 97
= 3067 1
+ 5 1593
+ 5 3071
+ 5 3072
+ 5 3073
+ 17 3074
+ 17 1604
+ 17 3076
+ 17 3077
+ 17 3078
+ 96 3079
= 3080 1
+ 17 3073
+ 5 3082
+ 96 3078
+ 17 3084
= 3085 25
= 3084 1
+ 17 3072
+ 5 3088
+ 96 3077
+ 17 3090
= 3091 25
= 3090 1
+ 17 3071
+ 5 3094
+ 96 3076
+ 17 3096
= 3097 25
spec 671 1593 678
refl 3095
law 3100
subst 3098 3094 3021 3099 3101
spec 671 3071 678
subst 3093 3095 3022 3102 3103
refl 3089
law 3105
subst 3092 3088 3022 3104 3106
spec 671 3072 678
subst 3087 3089 3023 3107 3108
refl 3083
law 3110
subst 3086 3082 3023 3109 3111
spec 671 3073 678
subst 3081 3083 3024 3112 3113
+ 1593 244
+ 17 3115
+ 1604 422
+ 96 3117
= 3118 97
= 3117 1
+ 5 1592
+ 5 3121
+ 5 3122
+ 5 3123
+ 17 3124
+ 17 1603
+ 17 3126
+ 17 3127
+ 17 3128
+ 96 3129
= 3130 1
+ 17 3123
+ 5 3132
+ 96 3128
+ 17 3134
= 3135 25
= 3134 1
+ 17 3122
+ 5 3138
+ 96 3127
+ 17 3140
= 3141 25
= 3140 1
+ 17 3121
+ 5 3144
+ 96 3126
+ 17 3146
= 3147 25
spec 671 1592 678
refl 3145
law 3150
subst 3148 3144 3071 3149 3151
spec 671 3121 678
subst 3143 3145 3072 3152 3153
refl 3139
law 3155
subst 3142 3138 3072 3154 3156
spec 671 3122 678
subst 3137 3139 3073 3157 3158
refl 3133
law 3160
subst 3136 3132 3073 3159 3161
spec 671 3123 678
subst 3131 3133 3074 3162 3163
+ 1592 244
+ 17 3165
+ 1603 422
+ 96 3167
= 3168 97
= 3167 1
+ 5 1591
+ 5 3171
+ 5 3172
+ 5 3173
+ 17 3174
+ 17 1602
+ 17 3176
+ 17 3177
+ 17 3178
+ 96 3179
= 3180 1
+ 17 3173
+ 5 3182
+ 96 3178
+ 17 3184
= 3185 25
= 3184 1
+ 17 3172
+ 5 3188
+ 96 3177
+ 17 3190
= 3191 25
= 3190 1
+ 17 3171
+ 5 3194
+ 96 3176
+ 17 3196
= 3197 25
spec 671 1591 678
refl 3195
law 3200
subst 3198 3194 3121 3199 3201
spec 671 3171 678
subst 3193 3195 3122 3202 3203
refl 3189
law 3205
subst 3192 3188 3122 3204 3206
spec 671 3172 678
subst 3187 3189 3123 3207 3208
refl 3183
law 3210
subst 3186 3182 3123 3209 3211
spec 671 3173 678
subst 3181 3183 3124 3212 3213
+ 1591 244
+ 17 3215
+ 1602 422
+ 96 3217
= 3218 97
= 3217 1
+ 5 1590
+ 5 3221
+ 5 3222
+ 5 3223
+ 17 3224
+ 17 1601
+ 17 3226
+ 17 3227
+ 17 3228
+ 96 3229
= 3230 1
+ 17 3223
+ 5 3232
+ 96 3228
+ 17 3234
= 3235 25
= 3234 1
+ 17 3222
+ 5 3238
+ 96 3227
+ 17 3240
= 3241 25
= 3240 1
+ 17 3221
+ 5 3244
+ 96 3226
+ 17 3246
= 3247 25
spec 671 1590 678
refl 3245
law 3250
subst 3248 3244 3171 3249 3251
spec 671 3221 678
subst 3243 3245 3172 3252 3253
refl 3239
law 3255
subst 3242 3238 3172 3254 3256
spec 671 3222 678
subst 3237 3239 3173 3257 3258
refl 3233
law 3260
subst 3236 3232 3173 3259 3261
spec 671 3223 678
subst 3231 3233 3174 3262 3263
+ 1590 244
+ 17 3265
+ 1601 422
+ 96 3267
= 3268 97
= 3267 1
+ 5 1589
+ 5 3271
+ 5 3272
+ 5 3273
+ 17 3274
+ 17 1600
+ 17 3276
+ 17 3277
+ 17 3278
+ 96 3279
= 3280 1
+ 17 3273
+ 5 3282
+ 96 3278
+ 17 3284
= 3285 25
= 3284 1
+ 17 3272
+ 5 3288
+ 96 3277
+ 17 3290
= 3291 25
= 3290 1
+ 17 3271
+ 5 3294
+ 96 3276
+ 17 3296
= 3297 25
spec 671 1589 678
refl 3295
law 3300
subst 3298 3294 3221 3299 3301
spec 671 3271 678
subst 3293 3295 3222 3302 3303
refl 3289
law 3305
subst 3292 3288 3222 3304 3306
spec 671 3272 678
subst 3287 3289 3223 3307 3308
refl 3283
law 3310
subst 3286 3282 3223 3309 3311
spec 671 3273 678
subst 3281 3283 3224 3312 3313
+ 1589 244
+ 17 3315
+ 1600 422
+ 96 3317
= 3318 97
= 3317 1
+ 5 1588
+ 5 3321
+ 5 3322
+ 5 3323
+ 96 3324
+ 17 1599
+ 17 3326
+ 17 3327
+ 17 3328
+ 525 3329
= 3330 1
+ 96 3323
+ 5 3332
+ 525 3328
+ 17 3334
= 3335 25
= 3334 1
+ 96 3322
+ 5 3338
+ 525 3327
+ 17 3340
= 3341 25
= 3340 1
+ 96 3321
+ 5 3344
+ 525 3326
+ 17 3346
= 3347 25
spec 981 1588 988
refl 3345
law 3350
subst 3348 3344 3271 3349 3351
spec 981 3321 988
subst 3343 3345 3272 3352 3353
refl 3339
law 3355
subst 3342 3338 3272 3354 3356
spec 981 3322 988
subst 3337 3339 3273 3357 3358
refl 3333
law 3360
subst 3336 3332 3273 3359 3361
spec 981 3323 988
subst 3331 3333 3274 3362 3363
+ 1588 244
+ 96 3365
+ 1599 422
+ 525 3367
= 3368 673
= 3367 1
+ 5 1587
+ 5 3371
+ 5 3372
+ 5 3373
+ 96 3374
+ 17 1598
+ 17 3376
+ 17 3377
+ 17 3378
+ 525 3379
= 3380 1
+ 96 3373
+ 5 3382
+ 525 3378
+ 17 3384
= 3385 25
= 3384 1
+ 96 3372
+ 5 3388
+ 525 3377
+ 17 3390
= 3391 25
= 3390 1
+ 96 3371
+ 5 3394
+ 525 3376
+ 17 3396
= 3397 25
spec 981 1587 988
refl 3395
law 3400
subst 3398 3394 3321 3399 3401
spec 981 3371 988
subst 3393 3395 3322 3402 3403
refl 3389
law 3405
subst 3392 3388 3322 3404 3406
spec 981 3372 988
subst 3387 3389 3323 3407 3408
refl 3383
law 3410
subst 3386 3382 3323 3409 3411
spec 981 3373 988
subst 3381 3383 3324 3412 3413
+ 1587 244
+ 96 3415
+ 1598 422
+ 525 3417
= 3418 673
= 3417 1
+ 5 1586
+ 5 3421
+ 5 3422
+ 5 3423
+ 96 3424
+ 17 1597
+ 17 3426
+ 17 3427
+ 17 3428
+ 525 3429
= 3430 1
+ 96 3423
+ 5 3432
+ 525 3428
+ 17 3434
= 3435 25
= 3434 1
+ 96 3422
+ 5 3438
+ 525 3427
+ 17 3440
= 3441 25
= 3440 1
+ 96 3421
+ 5 3444
+ 525 3426
+ 17 3446
= 3447 25
spec 981 1586 988
refl 3445
law 3450
subst 3448 3444 3371 3449 3451
spec 981 3421 988
subst 3443 3445 3372 3452 3453
refl 3439
law 3455
subst 3442 3438 3372 3454 3456
spec 981 3422 988
subst 3437 3439 3373 3457 3458
refl 3433
law 3460
subst 3436 3432 3373 3459 3461
spec 981 3423 988
subst 3431 3433 3374 3462 3463
+ 1586 244
+ 96 3465
+ 1597 422
+ 525 3467
= 3468 673
= 3467 1
+ 5 525
+ 5 3471
+ 5 3472
+ 5 3473
+ 96 3474
+ 17 205
+ 17 3476
+ 17 3477
+ 17 3478
+ 525 3479
= 3480 1
+ 96 3473
+ 5 3482
+ 525 3478
+ 17 3484
= 3485 25
= 3484 1
+ 96 3472
+ 5 3488
+ 525 3477
+ 17 3490
= 3491 25
= 3490 1
+ 96 3471
+ 5 3494
+ 525 3476
+ 17 3496
= 3497 25
spec 981 525 988
refl 3495
law 3500
subst 3498 3494 3421 3499 3501
spec 981 3471 988
subst 3493 3495 3422 3502 3503
refl 3489
law 3505
subst 3492 3488 3422 3504 3506
spec 981 3472 988
subst 3487 3489 3423 3507 3508
refl 3483
law 3510
subst 3486 3482 3423 3509 3511
spec 981 3473 988
subst 3481 3483 3424 3512 3513
+ 525 244
+ 96 3515
+ 205 422
+ 525 3517
= 3518 673
= 3517 1
+ 525 243
+ 5 3521
+ 205 421
+ 17 3523
= 3524 25
= 3523 1
+ 525 242
+ 5 3527
+ 205 420
+ 17 3529
= 3530 25
= 3529 1
+ 5 1519
+ 205 17
+ 17 3534
= 3535 25
spec 2174 5 2175
refl 3533
law 3538
subst 3536 1519 3471 3537 3539
spec 1191 5 1198
subst 3532 3533 3472 3540 3541
refl 3528
law 3543
subst 3531 3527 3472 3542 3544
spec 1191 242 1198
subst 3526 3528 3473 3545 3546
refl 3522
law 3548
subst 3525 3521 3473 3547 3549
spec 1191 243 1198
subst 3520 3522 3474 3550 3551
refl 3516
law 3553
subst 3519 3515 3474 3552 3554
spec 1664 244 1665
subst 3470 3516 3475 3555 3556
subst 3470 3475 3424 3514 3557
refl 3466
law 3559
subst 3469 3465 3424 3558 3560
spec 1672 244 1673
subst 3420 3466 3425 3561 3562
subst 3420 3425 3374 3464 3563
refl 3416
law 3565
subst 3419 3415 3374 3564 3566
spec 1681 244 1682
subst 3370 3416 3375 3567 3568
subst 3370 3375 3324 3414 3569
refl 3366
law 3571
subst 3369 3365 3324 3570 3572
spec 1690 244 1691
subst 3320 3366 3325 3573 3574
subst 3320 3325 3274 3364 3575
refl 3316
law 3577
subst 3319 3315 3274 3576 3578
spec 1699 244 1700
subst 3270 3316 3275 3579 3580
subst 3270 3275 3224 3314 3581
refl 3266
law 3583
subst 3269 3265 3224 3582 3584
spec 1708 244 1709
subst 3220 3266 3225 3585 3586
subst 3220 3225 3174 3264 3587
refl 3216
law 3589
subst 3219 3215 3174 3588 3590
spec 1717 244 1718
subst 3170 3216 3175 3591 3592
subst 3170 3175 3124 3214 3593
refl 3166
law 3595
subst 3169 3165 3124 3594 3596
spec 1726 244 1727
subst 3120 3166 3125 3597 3598
subst 3120 3125 3074 3164 3599
refl 3116
law 3601
subst 3119 3115 3074 3600 3602
spec 1735 244 1736
subst 3070 3116 3075 3603 3604
subst 3070 3075 3024 3114 3605
refl 3066
law 3607
subst 3069 3065 3024 3606 3608
spec 1744 244 1745
subst 3020 3066 3025 3609 3610
subst 3020 3025 2939 3064 3611
+ 1595 237
+ 1606 239
= 3614 1742
refl 3613
law 3616
subst 3615 237 244 518 3617
+ 1 239
= 599 3619
refl 596
law 3621
subst 3620 533 1595 2548 3622
subst 3017 3613 3018 3618 3623
subst 3017 3018 2939 3612 3624
refl 597
law 3626
subst 3016 596 2939 3625 3627
subst 2935 3010 2940 3015 3628
subst 2935 2940 620 3009 3629
refl 598
law 3631
subst 2934 597 620 3630 3632
subst 602 2560 620 2933 3633
subst 602 620 537 2559 3634
= 594 55
refl 589
law 3637
subst 3636 588 597 180 3638
subst 595 598 537 3635 3639
+ 214 566
+ 214 3641
+ 214 3642
+ 214 3643
+ 209 3644
+ 209 3645
+ 209 3646
+ 209 3647
+ 209 3648
+ 209 3649
+ 205 3650
+ 205 3651
+ 205 3652
+ 205 3653
= 1 594
* 51 3654
+ 566 228
+ 566 3657
+ 566 3658
+ 566 3659
+ 214 3660
+ 214 3661
+ 214 3662
+ 214 3663
+ 214 3664
+ 214 3665
+ 209 3666
+ 209 3667
+ 209 3668
+ 209 3669
* 51 3670
= 3671 1
* 51 3653
+ 556 3673
* 51 209
* 51 3669
+ 3675 3676
= 3677 1
+ 205 3673
+ 209 3676
= 3680 1193
= 3676 1
* 51 3652
+ 556 3683
* 51 3668
+ 3675 3685
= 3686 1
+ 205 3683
+ 209 3685
= 3689 1193
= 3685 1
* 51 3651
+ 556 3692
* 51 3667
+ 3675 3694
= 3695 1
+ 205 3692
+ 209 3694
= 3698 1193
= 3694 1
* 51 3650
+ 556 3701
* 51 3666
+ 3675 3703
= 3704 1
+ 205 3701
+ 209 3703
= 3707 1193
= 3703 1
* 51 3649
+ 3675 3710
* 51 214
* 51 3665
+ 3712 3713
= 3714 1
+ 209 3710
+ 214 3713
+ 214 1
= 3717 3718
= 3713 1
* 51 3648
+ 3675 3721
* 51 3664
+ 3712 3723
= 3724 1
+ 209 3721
+ 214 3723
= 3727 3718
= 3723 1
* 51 3647
+ 3675 3730
* 51 3663
+ 3712 3732
= 3733 1
+ 209 3730
+ 214 3732
= 3736 3718
= 3732 1
* 51 3646
+ 3675 3739
* 51 3662
+ 3712 3741
= 3742 1
+ 209 3739
+ 214 3741
= 3745 3718
= 3741 1
* 51 3645
+ 3675 3748
* 51 3661
+ 3712 3750
= 3751 1
+ 209 3748
+ 214 3750
= 3754 3718
= 3750 1
* 51 3644
+ 3675 3757
* 51 3660
+ 3712 3759
= 3760 1
+ 209 3757
+ 214 3759
= 3763 3718
= 3759 1
* 51 3643
+ 3712 3766
* 51 3659
+ 567 3768
= 3769 1
+ 214 3766
+ 566 3768
+ 566 1
= 3772 3773
= 3768 1
* 51 3642
+ 3712 3776
* 51 3658
+ 567 3778
= 3779 1
+ 214 3776
+ 566 3778
= 3782 3773
= 3778 1
* 51 3641
+ 3712 3785
* 51 3657
+ 567 3787
= 3788 1
+ 214 3785
+ 566 3787
= 3791 3773
= 3787 1
+ 3712 567
+ 567 576
= 3795 1
+ 214 567
+ 566 576
= 3798 3773
spec 56 566 180
refl 3797
law 3801
subst 3799 567 566 3800 3802
+ 1 576
= 3795 3804
spec 56 214 180
refl 3794
law 3807
subst 3805 3712 214 3806 3808
subst 3796 3797 3641 3803 3809
* 51 3773
+ 567 55
= 3811 3812
spec 2726 214 2727
spec 3813 566 3814
subst 3793 3794 3641 3810 3815
refl 3790
law 3817
subst 3792 3785 3641 3816 3818
+ 1 3787
= 3788 3820
refl 3786
law 3822
subst 3821 3712 214 3806 3823
subst 3789 3790 3642 3819 3824
spec 3813 3641 3814
subst 3784 3786 3642 3825 3826
refl 3781
law 3828
subst 3783 3776 3642 3827 3829
+ 1 3778
= 3779 3831
refl 3777
law 3833
subst 3832 3712 214 3806 3834
subst 3780 3781 3643 3830 3835
spec 3813 3642 3814
subst 3775 3777 3643 3836 3837
refl 3771
law 3839
subst 3774 3766 3643 3838 3840
+ 1 3768
= 3769 3842
refl 3767
law 3844
subst 3843 3712 214 3806 3845
subst 3770 3771 3644 3841 3846
spec 3813 3643 3814
subst 3765 3767 3644 3847 3848
refl 3762
law 3850
subst 3764 3757 3644 3849 3851
+ 1 3759
= 3760 3853
spec 56 209 180
refl 3758
law 3856
subst 3854 3675 209 3855 3857
subst 3761 3762 3645 3852 3858
* 51 3718
+ 3712 55
= 3860 3861
spec 2726 209 2727
spec 3862 3644 3863
subst 3756 3758 3645 3859 3864
refl 3753
law 3866
subst 3755 3748 3645 3865 3867
+ 1 3750
= 3751 3869
refl 3749
law 3871
subst 3870 3675 209 3855 3872
subst 3752 3753 3646 3868 3873
spec 3862 3645 3863
subst 3747 3749 3646 3874 3875
refl 3744
law 3877
subst 3746 3739 3646 3876 3878
+ 1 3741
= 3742 3880
refl 3740
law 3882
subst 3881 3675 209 3855 3883
subst 3743 3744 3647 3879 3884
spec 3862 3646 3863
subst 3738 3740 3647 3885 3886
refl 3735
law 3888
subst 3737 3730 3647 3887 3889
+ 1 3732
= 3733 3891
refl 3731
law 3893
subst 3892 3675 209 3855 3894
subst 3734 3735 3648 3890 3895
spec 3862 3647 3863
subst 3729 3731 3648 3896 3897
refl 3726
law 3899
subst 3728 3721 3648 3898 3900
+ 1 3723
= 3724 3902
refl 3722
law 3904
subst 3903 3675 209 3855 3905
subst 3725 3726 3649 3901 3906
spec 3862 3648 3863
subst 3720 3722 3649 3907 3908
refl 3716
law 3910
subst 3719 3710 3649 3909 3911
+ 1 3713
= 3714 3913
refl 3711
law 3915
subst 3914 3675 209 3855 3916
subst 3715 3716 3650 3912 3917
spec 3862 3649 3863
subst 3709 3711 3650 3918 3919
refl 3706
law 3921
subst 3708 3701 3650 3920 3922
+ 1 3703
= 3704 3924
spec 56 205 180
refl 3702
law 3927
subst 3925 556 205 3926 3928
subst 3705 3706 3651 3923 3929
* 51 1193
+ 3675 55
= 3931 3932
spec 2726 205 2727
spec 3933 3650 3934
subst 3700 3702 3651 3930 3935
refl 3697
law 3937
subst 3699 3692 3651 3936 3938
+ 1 3694
= 3695 3940
refl 3693
law 3942
subst 3941 556 205 3926 3943
subst 3696 3697 3652 3939 3944
spec 3933 3651 3934
subst 3691 3693 3652 3945 3946
refl 3688
law 3948
subst 3690 3683 3652 3947 3949
+ 1 3685
= 3686 3951
refl 3684
law 3953
subst 3952 556 205 3926 3954
subst 3687 3688 3653 3950 3955
spec 3933 3652 3934
subst 3682 3684 3653 3956 3957
refl 3679
law 3959
subst 3681 3673 3653 3958 3960
+ 1 3676
= 3677 3962
refl 3674
law 3964
subst 3963 556 205 3926 3965
subst 3678 3679 3654 3961 3966
spec 3933 3653 3934
subst 3672 3674 3654 3967 3968
= 593 1
+ 205 205
+ 205 3971
+ 205 3972
+ 3650 3973
+ 209 209
+ 209 3975
+ 209 3976
+ 3666 3977
= 3978 1
+ 205 3649
+ 205 3980
+ 205 3981
+ 205 3982
+ 209 3983
+ 209 3665
+ 209 3985
+ 209 3986
+ 209 3987
+ 214 3988
= 3989 1
+ 209 3982
+ 205 3991
+ 214 3987
+ 209 3993
= 3994 1193
= 3993 1
+ 209 3981
+ 205 3997
+ 214 3986
+ 209 3999
= 4000 1193
= 3999 1
+ 209 3980
+ 205 4003
+ 214 3985
+ 209 4005
= 4006 1193
+ 214 1193
+ 209 3718
= 4008 4009
+ 566 8
+ 5 3773
= 4011 4012
all 4013
spec 34 209 180
spec 4014 205 4015
spec 4010 3649 4016
refl 4004
law 4018
subst 4007 4003 3651 4017 4019
spec 4010 3980 4016
subst 4002 4004 3652 4020 4021
refl 3998
law 4023
subst 4001 3997 3652 4022 4024
spec 4010 3981 4016
subst 3996 3998 3653 4025 4026
refl 3992
law 4028
subst 3995 3991 3653 4027 4029
spec 4010 3982 4016
subst 3990 3992 3654 4030 4031
+ 3649 3973
+ 209 4033
+ 3665 3977
+ 214 4035
= 4036 3718
= 4035 1
+ 205 3648
+ 205 4039
+ 205 4040
+ 205 4041
+ 209 4042
+ 209 3664
+ 209 4044
+ 209 4045
+ 209 4046
+ 214 4047
= 4048 1
+ 209 4041
+ 205 4050
+ 214 4046
+ 209 4052
= 4053 1193
= 4052 1
+ 209 4040
+ 205 4056
+ 214 4045
+ 209 4058
= 4059 1193
= 4058 1
+ 209 4039
+ 205 4062
+ 214 4044
+ 209 4064
= 4065 1193
spec 4010 3648 4016
refl 4063
law 4068
subst 4066 4062 3980 4067 4069
spec 4010 4039 4016
subst 4061 4063 3981 4070 4071
refl 4057
law 4073
subst 4060 4056 3981 4072 4074
spec 4010 4040 4016
subst 4055 4057 3982 4075 4076
refl 4051
law 4078
subst 4054 4050 3982 4077 4079
spec 4010 4041 4016
subst 4049 4051 3983 4080 4081
+ 3648 3973
+ 209 4083
+ 3664 3977
+ 214 4085
= 4086 3718
= 4085 1
+ 205 3647
+ 205 4089
+ 205 4090
+ 205 4091
+ 209 4092
+ 209 3663
+ 209 4094
+ 209 4095
+ 209 4096
+ 214 4097
= 4098 1
+ 209 4091
+ 205 4100
+ 214 4096
+ 209 4102
= 4103 1193
= 4102 1
+ 209 4090
+ 205 4106
+ 214 4095
+ 209 4108
= 4109 1193
= 4108 1
+ 209 4089
+ 205 4112
+ 214 4094
+ 209 4114
= 4115 1193
spec 4010 3647 4016
refl 4113
law 4118
subst 4116 4112 4039 4117 4119
spec 4010 4089 4016
subst 4111 4113 4040 4120 4121
refl 4107
law 4123
subst 4110 4106 4040 4122 4124
spec 4010 4090 4016
subst 4105 4107 4041 4125 4126
refl 4101
law 4128
subst 4104 4100 4041 4127 4129
spec 4010 4091 4016
subst 4099 4101 4042 4130 4131
+ 3647 3973
+ 209 4133
+ 3663 3977
+ 214 4135
= 4136 3718
= 4135 1
+ 205 3646
+ 205 4139
+ 205 4140
+ 205 4141
+ 209 4142
+ 209 3662
+ 209 4144
+ 209 4145
+ 209 4146
+ 214 4147
= 4148 1
+ 209 4141
+ 205 4150
+ 214 4146
+ 209 4152
= 4153 1193
= 4152 1
+ 209 4140
+ 205 4156
+ 214 4145
+ 209 4158
= 4159 1193
= 4158 1
+ 209 4139
+ 205 4162
+ 214 4144
+ 209 4164
= 4165 1193
spec 4010 3646 4016
refl 4163
law 4168
subst 4166 4162 4089 4167 4169
spec 4010 4139 4016
subst 4161 4163 4090 4170 4171
refl 4157
law 4173
subst 4160 4156 4090 4172 4174
spec 4010 4140 4016
subst 4155 4157 4091 4175 4176
refl 4151
law 4178
subst 4154 4150 4091 4177 4179
spec 4010 4141 4016
subst 4149 4151 4092 4180 4181
+ 3646 3973
+ 209 4183
+ 3662 3977
+ 214 4185
= 4186 3718
= 4185 1
+ 205 3645
+ 205 4189
+ 205 4190
+ 205 4191
+ 209 4192
+ 209 3661
+ 209 4194
+ 209 4195
+ 209 4196
+ 214 4197
= 4198 1
+ 209 4191
+ 205 4200
+ 214 4196
+ 209 4202
= 4203 1193
= 4202 1
+ 209 4190
+ 205 4206
+ 214 4195
+ 209 4208
= 4209 1193
= 4208 1
+ 209 4189
+ 205 4212
+ 214 4194
+ 209 4214
= 4215 1193
spec 4010 3645 4016
refl 4213
law 4218
subst 4216 4212 4139 4217 4219
spec 4010 4189 4016
subst 4211 4213 4140 4220 4221
refl 4207
law 4223
subst 4210 4206 4140 4222 4224
spec 4010 4190 4016
subst 4205 4207 4141 4225 4226
refl 4201
law 4228
subst 4204 4200 4141 4227 4229
spec 4010 4191 4016
subst 4199 4201 4142 4230 4231
+ 3645 3973
+ 209 4233
+ 3661 3977
+ 214 4235
= 4236 3718
= 4235 1
+ 205 3644
+ 205 4239
+ 205 4240
+ 205 4241
+ 209 4242
+ 209 3660
+ 209 4244
+ 209 4245
+ 209 4246
+ 214 4247
= 4248 1
+ 209 4241
+ 205 4250
+ 214 4246
+ 209 4252
= 4253 1193
= 4252 1
+ 209 4240
+ 205 4256
+ 214 4245
+ 209 4258
= 4259 1193
= 4258 1
+ 209 4239
+ 205 4262
+ 214 4244
+ 209 4264
= 4265 1193
spec 4010 3644 4016
refl 4263
law 4268
subst 4266 4262 4189 4267 4269
spec 4010 4239 4016
subst 4261 4263 4190 4270 4271
refl 4257
law 4273
subst 4260 4256 4190 4272 4274
spec 4010 4240 4016
subst 4255 4257 4191 4275 4276
refl 4251
law 4278
subst 4254 4250 4191 4277 4279
spec 4010 4241 4016
subst 4249 4251 4192 4280 4281
+ 3644 3973
+ 209 4283
+ 3660 3977
+ 214 4285
= 4286 3718
= 4285 1
+ 205 3643
+ 205 4289
+ 205 4290
+ 205 4291
+ 214 4292
+ 209 3659
+ 209 4294
+ 209 4295
+ 209 4296
+ 566 4297
= 4298 1
+ 214 4291
+ 205 4300
+ 566 4296
+ 209 4302
= 4303 1193
= 4302 1
+ 214 4290
+ 205 4306
+ 566 4295
+ 209 4308
= 4309 1193
= 4308 1
+ 214 4289
+ 205 4312
+ 566 4294
+ 209 4314
= 4315 1193
+ 566 1193
+ 209 3773
= 4317 4318
+ 228 8
+ 228 1
+ 5 4321
= 4320 4322
all 4323
spec 34 214 180
spec 4324 205 4325
spec 4319 3643 4326
refl 4313
law 4328
subst 4316 4312 4239 4327 4329
spec 4319 4289 4326
subst 4311 4313 4240 4330 4331
refl 4307
law 4333
subst 4310 4306 4240 4332 4334
spec 4319 4290 4326
subst 4305 4307 4241 4335 4336
refl 4301
law 4338
subst 4304 4300 4241 4337 4339
spec 4319 4291 4326
subst 4299 4301 4242 4340 4341
+ 3643 3973
+ 214 4343
+ 3659 3977
+ 566 4345
= 4346 3773
= 4345 1
+ 205 3642
+ 205 4349
+ 205 4350
+ 205 4351
+ 214 4352
+ 209 3658
+ 209 4354
+ 209 4355
+ 209 4356
+ 566 4357
= 4358 1
+ 214 4351
+ 205 4360
+ 566 4356
+ 209 4362
= 4363 1193
= 4362 1
+ 214 4350
+ 205 4366
+ 566 4355
+ 209 4368
= 4369 1193
= 4368 1
+ 214 4349
+ 205 4372
+ 566 4354
+ 209 4374
= 4375 1193
spec 4319 3642 4326
refl 4373
law 4378
subst 4376 4372 4289 4377 4379
spec 4319 4349 4326
subst 4371 4373 4290 4380 4381
refl 4367
law 4383
subst 4370 4366 4290 4382 4384
spec 4319 4350 4326
subst 4365 4367 4291 4385 4386
refl 4361
law 4388
subst 4364 4360 4291 4387 4389
spec 4319 4351 4326
subst 4359 4361 4292 4390 4391
+ 3642 3973
+ 214 4393
+ 3658 3977
+ 566 4395
= 4396 3773
= 4395 1
+ 205 3641
+ 205 4399
+ 205 4400
+ 205 4401
+ 214 4402
+ 209 3657
+ 209 4404
+ 209 4405
+ 209 4406
+ 566 4407
= 4408 1
+ 214 4401
+ 205 4410
+ 566 4406
+ 209 4412
= 4413 1193
= 4412 1
+ 214 4400
+ 205 4416
+ 566 4405
+ 209 4418
= 4419 1193
= 4418 1
+ 214 4399
+ 205 4422
+ 566 4404
+ 209 4424
= 4425 1193
spec 4319 3641 4326
refl 4423
law 4428
subst 4426 4422 4349 4427 4429
spec 4319 4399 4326
subst 4421 4423 4350 4430 4431
refl 4417
law 4433
subst 4420 4416 4350 4432 4434
spec 4319 4400 4326
subst 4415 4417 4351 4435 4436
refl 4411
law 4438
subst 4414 4410 4351 4437 4439
spec 4319 4401 4326
subst 4409 4411 4352 4440 4441
+ 3641 3973
+ 214 4443
+ 3657 3977
+ 566 4445
= 4446 3773
= 4445 1
+ 205 566
+ 205 4449
+ 205 4450
+ 205 4451
+ 214 4452
+ 209 228
+ 209 4454
+ 209 4455
+ 209 4456
+ 566 4457
= 4458 1
+ 214 4451
+ 205 4460
+ 566 4456
+ 209 4462
= 4463 1193
= 4462 1
+ 214 4450
+ 205 4466
+ 566 4455
+ 209 4468
= 4469 1193
= 4468 1
+ 214 4449
+ 205 4472
+ 566 4454
+ 209 4474
= 4475 1193
spec 4319 566 4326
refl 4473
law 4478
subst 4476 4472 4399 4477 4479
spec 4319 4449 4326
subst 4471 4473 4400 4480 4481
refl 4467
law 4483
subst 4470 4466 4400 4482 4484
spec 4319 4450 4326
subst 4465 4467 4401 4485 4486
refl 4461
law 4488
subst 4464 4460 4401 4487 4489
spec 4319 4451 4326
subst 4459 4461 4402 4490 4491
+ 566 3973
+ 214 4493
+ 228 3977
+ 566 4495
= 4496 3773
= 4495 1
+ 566 3972
+ 205 4499
+ 228 3976
+ 209 4501
= 4502 1193
= 4501 1
+ 566 3971
+ 205 4505
+ 228 3975
+ 209 4507
= 4508 1193
= 4507 1
+ 566 205
+ 205 4511
+ 228 209
+ 209 4513
= 4514 1193
+ 1 228
= 4321 4516
spec 15 566 180
spec 4517 205 4518
refl 4512
law 4520
subst 4515 4511 4449 4519 4521
+ 228 1193
+ 209 4321
= 4523 4524
+ 233 8
+ 5 1250
= 4526 4527
all 4528
spec 34 566 180
spec 4529 205 4530
spec 4525 205 4531
subst 4510 4512 4450 4522 4532
refl 4506
law 4534
subst 4509 4505 4450 4533 4535
spec 4525 3971 4531
subst 4504 4506 4451 4536 4537
refl 4500
law 4539
subst 4503 4499 4451 4538 4540
spec 4525 3972 4531
subst 4498 4500 4452 4541 4542
refl 4494
law 4544
subst 4497 4493 4452 4543 4545
+ 3657 1
+ 566 4321
= 4547 4548
+ 1394 1
= 4550 4320
all 4551
spec 23 214 180
spec 4552 566 4553
spec 4549 3973 4554
subst 4448 4494 4453 4546 4555
subst 4448 4453 4402 4492 4556
refl 4444
law 4558
subst 4447 4443 4402 4557 4559
+ 3658 1
+ 566 4547
= 4561 4562
spec 4552 3641 4553
spec 4563 3973 4564
subst 4398 4444 4403 4560 4565
subst 4398 4403 4352 4442 4566
refl 4394
law 4568
subst 4397 4393 4352 4567 4569
+ 3659 1
+ 566 4561
= 4571 4572
spec 4552 3642 4553
spec 4573 3973 4574
subst 4348 4394 4353 4570 4575
subst 4348 4353 4292 4392 4576
refl 4344
law 4578
subst 4347 4343 4292 4577 4579
+ 3660 1
+ 566 4571
= 4581 4582
spec 4552 3643 4553
spec 4583 3973 4584
subst 4288 4344 4293 4580 4585
subst 4288 4293 4242 4342 4586
refl 4284
law 4588
subst 4287 4283 4242 4587 4589
+ 3661 1
+ 214 4581
= 4591 4592
+ 566 5
+ 4594 1
= 4595 4011
all 4596
spec 23 209 180
spec 4597 3644 4598
spec 4593 3973 4599
subst 4238 4284 4243 4590 4600
subst 4238 4243 4192 4282 4601
refl 4234
law 4603
subst 4237 4233 4192 4602 4604
+ 3662 1
+ 214 4591
= 4606 4607
spec 4597 3645 4598
spec 4608 3973 4609
subst 4188 4234 4193 4605 4610
subst 4188 4193 4142 4232 4611
refl 4184
law 4613
subst 4187 4183 4142 4612 4614
+ 3663 1
+ 214 4606
= 4616 4617
spec 4597 3646 4598
spec 4618 3973 4619
subst 4138 4184 4143 4615 4620
subst 4138 4143 4092 4182 4621
refl 4134
law 4623
subst 4137 4133 4092 4622 4624
+ 3664 1
+ 214 4616
= 4626 4627
spec 4597 3647 4598
spec 4628 3973 4629
subst 4088 4134 4093 4625 4630
subst 4088 4093 4042 4132 4631
refl 4084
law 4633
subst 4087 4083 4042 4632 4634
+ 3665 1
+ 214 4626
= 4636 4637
spec 4597 3648 4598
spec 4638 3973 4639
subst 4038 4084 4043 4635 4640
subst 4038 4043 3983 4082 4641
refl 4034
law 4643
subst 4037 4033 3983 4642 4644
+ 3666 1
+ 214 4636
= 4646 4647
spec 4597 3649 4598
spec 4648 3973 4649
subst 3979 4034 3984 4645 4650
subst 3979 3984 3654 4032 4651
+ 3650 227
+ 3666 232
= 4654 4646
= 232 1
* 250 205
* 250 209
= 4658 1
* 249 205
+ 556 4660
* 249 209
+ 3675 4662
= 4663 1
+ 205 4660
+ 209 4662
= 4666 1193
= 4662 1
* 248 205
+ 556 4669
* 248 209
+ 3675 4671
= 4672 1
+ 205 4669
+ 209 4671
= 4675 1193
= 4671 1
+ 556 556
+ 3675 3675
= 4679 1
+ 205 556
+ 209 3675
= 4682 1193
refl 4681
law 4684
subst 4683 556 205 3926 4685
+ 1 3675
= 4679 4687
refl 4678
law 4689
subst 4688 556 205 3926 4690
subst 4680 4681 3971 4686 4691
spec 474 205 480
subst 4677 4678 3971 4692 4693
refl 4674
law 4695
subst 4676 4669 3971 4694 4696
+ 1 4671
= 4672 4698
refl 4670
law 4700
subst 4699 556 205 3926 4701
subst 4673 4674 3972 4697 4702
spec 494 205 495
subst 4668 4670 3972 4703 4704
refl 4665
law 4706
subst 4667 4660 3972 4705 4707
+ 1 4662
= 4663 4709
refl 4661
law 4711
subst 4710 556 205 3926 4712
subst 4664 4665 3973 4708 4713
spec 509 205 510
subst 4659 4661 3973 4714 4715
* 1 209
= 232 4717
refl 227
law 4719
subst 4718 174 250 410 4720
subst 4656 4657 3973 4716 4721
refl 4653
law 4723
subst 4655 227 3973 4722 4724
+ 1 232
= 593 4726
= 592 1
+ 209 3977
+ 209 4729
+ 3644 4730
+ 214 214
+ 214 4732
+ 214 4733
+ 214 4734
+ 214 4735
+ 3660 4736
= 4737 1
+ 209 3643
+ 209 4739
+ 209 4740
+ 209 4741
+ 209 4742
+ 209 4743
+ 214 4744
+ 214 3659
+ 214 4746
+ 214 4747
+ 214 4748
+ 214 4749
+ 214 4750
+ 566 4751
= 4752 1
+ 214 4743
+ 209 4754
+ 566 4750
+ 214 4756
= 4757 3718
= 4756 1
+ 214 4742
+ 209 4760
+ 566 4749
+ 214 4762
= 4763 3718
= 4762 1
+ 214 4741
+ 209 4766
+ 566 4748
+ 214 4768
= 4769 3718
= 4768 1
+ 214 4740
+ 209 4772
+ 566 4747
+ 214 4774
= 4775 3718
= 4774 1
+ 214 4739
+ 209 4778
+ 566 4746
+ 214 4780
= 4781 3718
+ 566 3718
+ 214 3773
= 4783 4784
spec 4324 209 4325
spec 4785 3643 4786
refl 4779
law 4788
subst 4782 4778 3645 4787 4789
spec 4785 4739 4786
subst 4777 4779 3646 4790 4791
refl 4773
law 4793
subst 4776 4772 3646 4792 4794
spec 4785 4740 4786
subst 4771 4773 3647 4795 4796
refl 4767
law 4798
subst 4770 4766 3647 4797 4799
spec 4785 4741 4786
subst 4765 4767 3648 4800 4801
refl 4761
law 4803
subst 4764 4760 3648 4802 4804
spec 4785 4742 4786
subst 4759 4761 3649 4805 4806
refl 4755
law 4808
subst 4758 4754 3649 4807 4809
spec 4785 4743 4786
subst 4753 4755 3650 4810 4811
+ 3643 4730
+ 214 4813
+ 3659 4736
+ 566 4815
= 4816 3773
= 4815 1
+ 209 3642
+ 209 4819
+ 209 4820
+ 209 4821
+ 209 4822
+ 209 4823
+ 214 4824
+ 214 3658
+ 214 4826
+ 214 4827
+ 214 4828
+ 214 4829
+ 214 4830
+ 566 4831
= 4832 1
+ 214 4823
+ 209 4834
+ 566 4830
+ 214 4836
= 4837 3718
= 4836 1
+ 214 4822
+ 209 4840
+ 566 4829
+ 214 4842
= 4843 3718
= 4842 1
+ 214 4821
+ 209 4846
+ 566 4828
+ 214 4848
= 4849 3718
= 4848 1
+ 214 4820
+ 209 4852
+ 566 4827
+ 214 4854
= 4855 3718
= 4854 1
+ 214 4819
+ 209 4858
+ 566 4826
+ 214 4860
= 4861 3718
spec 4785 3642 4786
refl 4859
law 4864
subst 4862 4858 4739 4863 4865
spec 4785 4819 4786
subst 4857 4859 4740 4866 4867
refl 4853
law 4869
subst 4856 4852 4740 4868 4870
spec 4785 4820 4786
subst 4851 4853 4741 4871 4872
refl 4847
law 4874
subst 4850 4846 4741 4873 4875
spec 4785 4821 4786
subst 4845 4847 4742 4876 4877
refl 4841
law 4879
subst 4844 4840 4742 4878 4880
spec 4785 4822 4786
subst 4839 4841 4743 4881 4882
refl 4835
law 4884
subst 4838 4834 4743 4883 4885
spec 4785 4823 4786
subst 4833 4835 4744 4886 4887
+ 3642 4730
+ 214 4889
+ 3658 4736
+ 566 4891
= 4892 3773
= 4891 1
+ 209 3641
+ 209 4895
+ 209 4896
+ 209 4897
+ 209 4898
+ 209 4899
+ 214 4900
+ 214 3657
+ 214 4902
+ 214 4903
+ 214 4904
+ 214 4905
+ 214 4906
+ 566 4907
= 4908 1
+ 214 4899
+ 209 4910
+ 566 4906
+ 214 4912
= 4913 3718
= 4912 1
+ 214 4898
+ 209 4916
+ 566 4905
+ 214 4918
= 4919 3718
= 4918 1
+ 214 4897
+ 209 4922
+ 566 4904
+ 214 4924
= 4925 3718
= 4924 1
+ 214 4896
+ 209 4928
+ 566 4903
+ 214 4930
= 4931 3718
= 4930 1
+ 214 4895
+ 209 4934
+ 566 4902
+ 214 4936
= 4937 3718
spec 4785 3641 4786
refl 4935
law 4940
subst 4938 4934 4819 4939 4941
spec 4785 4895 4786
subst 4933 4935 4820 4942 4943
refl 4929
law 4945
subst 4932 4928 4820 4944 4946
spec 4785 4896 4786
subst 4927 4929 4821 4947 4948
refl 4923
law 4950
subst 4926 4922 4821 4949 4951
spec 4785 4897 4786
subst 4921 4923 4822 4952 4953
refl 4917
law 4955
subst 4920 4916 4822 4954 4956
spec 4785 4898 4786
subst 4915 4917 4823 4957 4958
refl 4911
law 4960
subst 4914 4910 4823 4959 4961
spec 4785 4899 4786
subst 4909 4911 4824 4962 4963
+ 3641 4730
+ 214 4965
+ 3657 4736
+ 566 4967
= 4968 3773
= 4967 1
+ 209 566
+ 209 4971
+ 209 4972
+ 209 4973
+ 209 4974
+ 209 4975
+ 214 4976
+ 214 228
+ 214 4978
+ 214 4979
+ 214 4980
+ 214 4981
+ 214 4982
+ 566 4983
= 4984 1
+ 214 4975
+ 209 4986
+ 566 4982
+ 214 4988
= 4989 3718
= 4988 1
+ 214 4974
+ 209 4992
+ 566 4981
+ 214 4994
= 4995 3718
= 4994 1
+ 214 4973
+ 209 4998
+ 566 4980
+ 214 5000
= 5001 3718
= 5000 1
+ 214 4972
+ 209 5004
+ 566 4979
+ 214 5006
= 5007 3718
= 5006 1
+ 214 4971
+ 209 5010
+ 566 4978
+ 214 5012
= 5013 3718
spec 4785 566 4786
refl 5011
law 5016
subst 5014 5010 4895 5015 5017
spec 4785 4971 4786
subst 5009 5011 4896 5018 5019
refl 5005
law 5021
subst 5008 5004 4896 5020 5022
spec 4785 4972 4786
subst 5003 5005 4897 5023 5024
refl 4999
law 5026
subst 5002 4998 4897 5025 5027
spec 4785 4973 4786
subst 4997 4999 4898 5028 5029
refl 4993
law 5031
subst 4996 4992 4898 5030 5032
spec 4785 4974 4786
subst 4991 4993 4899 5033 5034
refl 4987
law 5036
subst 4990 4986 4899 5035 5037
spec 4785 4975 4786
subst 4985 4987 4900 5038 5039
+ 566 4730
+ 214 5041
+ 228 4736
+ 566 5043
= 5044 3773
= 5043 1
+ 566 4729
+ 209 5047
+ 228 4735
+ 214 5049
= 5050 3718
= 5049 1
+ 566 3977
+ 209 5053
+ 228 4734
+ 214 5055
= 5056 3718
= 5055 1
+ 566 3976
+ 209 5059
+ 228 4733
+ 214 5061
= 5062 3718
= 5061 1
+ 566 3975
+ 209 5065
+ 228 4732
+ 214 5067
= 5068 3718
= 5067 1
+ 566 209
+ 209 5071
+ 228 214
+ 214 5073
= 5074 3718
spec 4517 209 4518
refl 5072
law 5077
subst 5075 5071 4971 5076 5078
+ 228 3718
+ 214 4321
= 5080 5081
spec 4529 209 4530
spec 5082 209 5083
subst 5070 5072 4972 5079 5084
refl 5066
law 5086
subst 5069 5065 4972 5085 5087
spec 5082 3975 5083
subst 5064 5066 4973 5088 5089
refl 5060
law 5091
subst 5063 5059 4973 5090 5092
spec 5082 3976 5083
subst 5058 5060 4974 5093 5094
refl 5054
law 5096
subst 5057 5053 4974 5095 5097
spec 5082 3977 5083
subst 5052 5054 4975 5098 5099
refl 5048
law 5101
subst 5051 5047 4975 5100 5102
spec 5082 4729 5083
subst 5046 5048 4976 5103 5104
refl 5042
law 5106
subst 5045 5041 4976 5105 5107
spec 4549 4730 4554
subst 4970 5042 4977 5108 5109
subst 4970 4977 4900 5040 5110
refl 4966
law 5112
subst 4969 4965 4900 5111 5113
spec 4563 4730 4564
subst 4894 4966 4901 5114 5115
subst 4894 4901 4824 4964 5116
refl 4890
law 5118
subst 4893 4889 4824 5117 5119
spec 4573 4730 4574
subst 4818 4890 4825 5120 5121
subst 4818 4825 4744 4888 5122
refl 4814
law 5124
subst 4817 4813 4744 5123 5125
spec 4583 4730 4584
subst 4738 4814 4745 5126 5127
subst 4738 4745 3650 4812 5128
+ 3644 572
+ 3660 581
= 5131 4581
= 581 1
* 2235 209
* 2235 214
= 5135 1
* 2234 209
+ 3675 5137
* 2234 214
+ 3712 5139
= 5140 1
+ 209 5137
+ 214 5139
= 5143 3718
= 5139 1
+ 3675 4658
* 250 214
+ 3712 5147
= 5148 1
+ 209 4658
+ 214 5147
= 5151 3718
= 5147 1
* 249 214
+ 3712 5154
= 5155 1
+ 214 5154
= 5157 3718
= 5154 1
* 248 214
+ 3712 5160
= 5161 1
+ 214 5160
= 5163 3718
= 5160 1
+ 3712 3712
= 5166 1
+ 214 3712
= 5168 3718
refl 4682
law 5170
subst 5169 3675 209 3855 5171
+ 1 3712
= 5166 5173
refl 4679
law 5175
subst 5174 3675 209 3855 5176
subst 5167 4682 3975 5172 5177
spec 474 209 480
subst 5165 4679 3975 5178 5179
refl 4675
law 5181
subst 5164 4671 3975 5180 5182
+ 1 5160
= 5161 5184
refl 4672
law 5186
subst 5185 3675 209 3855 5187
subst 5162 4675 3976 5183 5188
spec 494 209 495
subst 5159 4672 3976 5189 5190
refl 4666
law 5192
subst 5158 4662 3976 5191 5193
+ 1 5154
= 5155 5195
refl 4663
law 5197
subst 5196 3675 209 3855 5198
subst 5156 4666 3977 5194 5199
spec 509 209 510
subst 5153 4663 3977 5200 5201
refl 5150
law 5203
subst 5152 4658 3977 5202 5204
+ 1 5147
= 5148 5206
refl 5146
law 5208
subst 5207 3675 209 3855 5209
subst 5149 5150 4729 5205 5210
spec 2318 209 2319
subst 5145 5146 4729 5211 5212
refl 5142
law 5214
subst 5144 5137 4729 5213 5215
+ 1 5139
= 5140 5217
refl 5138
law 5219
subst 5218 3675 209 3855 5220
subst 5141 5142 4730 5216 5221
spec 2333 209 2334
subst 5136 5138 4730 5222 5223
* 1 214
= 581 5225
refl 572
law 5227
subst 5226 531 2235 2410 5228
subst 5133 5134 4730 5224 5229
refl 5130
law 5231
subst 5132 572 4730 5230 5232
+ 1 581
= 592 5234
= 591 1
+ 566 4734
+ 566 566
+ 566 5238
+ 566 5239
+ 228 5240
= 5241 1
+ 566 4733
+ 214 5243
+ 228 5239
+ 566 5245
= 5246 3773
= 5245 1
+ 566 4732
+ 214 5249
+ 228 5238
+ 566 5251
= 5252 3773
= 5251 1
+ 566 214
+ 214 5255
+ 228 566
+ 566 5257
= 5258 3773
spec 4517 214 4518
refl 5256
law 5261
subst 5259 5255 3641 5260 5262
+ 228 3773
= 5264 4548
spec 4529 214 4530
spec 5265 214 5266
subst 5254 5256 3642 5263 5267
refl 5250
law 5269
subst 5253 5249 3642 5268 5270
spec 5265 4732 5266
subst 5248 5250 3643 5271 5272
refl 5244
law 5274
subst 5247 5243 3643 5273 5275
spec 5265 4733 5266
subst 5242 5244 3644 5276 5277
+ 566 544
+ 228 590
= 5280 4321
= 590 1
* 250 566
= 5283 1
* 249 566
+ 567 5285
= 5286 1
+ 566 5285
= 5288 3773
= 5285 1
* 248 566
+ 567 5291
= 5292 1
+ 566 5291
= 5294 3773
= 5291 1
+ 567 567
= 5297 1
+ 566 567
= 5299 3773
refl 5168
law 5301
subst 5300 3712 214 3806 5302
+ 1 567
= 5297 5304
refl 5166
law 5306
subst 5305 3712 214 3806 5307
subst 5298 5168 4732 5303 5308
spec 474 214 480
subst 5296 5166 4732 5309 5310
refl 5163
law 5312
subst 5295 5160 4732 5311 5313
+ 1 5291
= 5292 5315
refl 5161
law 5317
subst 5316 3712 214 3806 5318
subst 5293 5163 4733 5314 5319
spec 494 214 495
subst 5290 5161 4733 5320 5321
refl 5157
law 5323
subst 5289 5154 4733 5322 5324
+ 1 5285
= 5286 5326
refl 5155
law 5328
subst 5327 3712 214 3806 5329
subst 5287 5157 4734 5325 5330
spec 509 214 510
subst 5284 5155 4734 5331 5332
* 1 566
= 590 5334
refl 544
law 5336
subst 5335 174 250 410 5337
subst 5282 5147 4734 5333 5338
refl 5279
law 5340
subst 5281 544 4734 5339 5341
+ 1 590
= 591 5343
= 577 1
+ 0 566
spec 3 566 180
= 577 2
refl 568
law 5349
subst 5348 567 566 3800 5350
subst 5345 5346 566 5347 5351
refl 586
law 5353
subst 5344 568 566 5352 5354
subst 5236 5279 5237 5342 5355
subst 5236 5237 3644 5278 5356
refl 587
law 5358
subst 5235 586 3644 5357 5359
subst 4728 5130 4731 5233 5360
subst 4728 4731 3650 5129 5361
refl 588
law 5363
subst 4727 587 3650 5362 5364
subst 3970 4653 3974 4725 5365
subst 3970 3974 3654 4652 5366
subst 3636 588 3654 5367 3638
subst 595 3656 3654 3969 5368
subst 3655 589 3654 5369 3638
= 584 4726
= 583 1
+ 3644 573
+ 3660 582
= 5374 4581
= 582 1
* 51 4730
* 51 4736
= 5378 1
* 51 4729
+ 3675 5380
* 51 4735
+ 3712 5382
= 5383 1
+ 209 5380
+ 214 5382
= 5386 3718
= 5382 1
* 51 3977
+ 3675 5389
* 51 4734
+ 3712 5391
= 5392 1
+ 209 5389
+ 214 5391
= 5395 3718
= 5391 1
* 51 3976
+ 3675 5398
* 51 4733
+ 3712 5400
= 5401 1
+ 209 5398
+ 214 5400
= 5404 3718
= 5400 1
* 51 3975
+ 3675 5407
* 51 4732
+ 3712 5409
= 5410 1
+ 209 5407
+ 214 5409
= 5413 3718
= 5409 1
spec 3862 209 3863
subst 5415 4679 3975 5178 5416
refl 5412
law 5418
subst 5414 5407 3975 5417 5419
+ 1 5409
= 5410 5421
refl 5408
law 5423
subst 5422 3675 209 3855 5424
subst 5411 5412 3976 5420 5425
spec 3862 3975 3863
subst 5406 5408 3976 5426 5427
refl 5403
law 5429
subst 5405 5398 3976 5428 5430
+ 1 5400
= 5401 5432
refl 5399
law 5434
subst 5433 3675 209 3855 5435
subst 5402 5403 3977 5431 5436
spec 3862 3976 3863
subst 5397 5399 3977 5437 5438
refl 5394
law 5440
subst 5396 5389 3977 5439 5441
+ 1 5391
= 5392 5443
refl 5390
law 5445
subst 5444 3675 209 3855 5446
subst 5393 5394 4729 5442 5447
spec 3862 3977 3863
subst 5388 5390 4729 5448 5449
refl 5385
law 5451
subst 5387 5380 4729 5450 5452
+ 1 5382
= 5383 5454
refl 5381
law 5456
subst 5455 3675 209 3855 5457
subst 5384 5385 4730 5453 5458
spec 3862 4729 3863
subst 5379 5381 4730 5459 5460
= 582 55
refl 573
law 5463
subst 5462 572 4730 5230 5464
subst 5376 5377 4730 5461 5465
refl 5373
law 5467
subst 5375 573 4730 5466 5468
+ 1 582
= 583 5470
= 580 1
+ 566 570
+ 228 579
= 5474 4321
= 579 1
* 248 4732
* 248 5238
= 5478 1
+ 4732 4732
+ 5238 1
+ 566 3773
= 5481 5482
spec 4552 214 4553
spec 5483 4732 5484
+ 5409 5409
* 51 5238
+ 5487 5487
= 5488 1
+ 4732 5409
+ 5238 5487
= 5491 5481
= 5487 1
spec 3813 214 3814
subst 5493 5166 4732 5309 5494
refl 5490
law 5496
subst 5492 5409 4732 5495 5497
+ 1 5487
= 5488 5499
refl 5486
law 5501
subst 5500 5409 4732 5495 5502
subst 5489 5490 5480 5498 5503
spec 474 4732 480
subst 5479 5486 5480 5504 5505
subst 5479 5480 4734 5485 5506
* 248 569
* 248 578
= 5509 472
= 578 1
= 578 5334
refl 569
law 5513
subst 5512 172 248 402 5514
subst 5511 5160 4732 5311 5515
refl 5508
law 5517
subst 5510 569 4732 5516 5518
* 1 578
= 579 5520
refl 570
law 5522
subst 5521 172 248 402 5523
subst 5476 5508 5477 5519 5524
subst 5476 5477 4734 5507 5525
refl 5473
law 5527
subst 5475 570 4734 5526 5528
+ 1 579
= 580 5530
refl 571
law 5532
subst 5531 568 566 5352 5533
subst 5472 5473 5237 5529 5534
subst 5472 5237 3644 5278 5535
refl 574
law 5537
subst 5471 571 3644 5536 5538
subst 5372 5373 4731 5469 5539
subst 5372 4731 3650 5129 5540
refl 575
law 5542
subst 5371 574 3650 5541 5543
subst 585 4653 3974 4725 5544
subst 585 3974 3654 4652 5545
subst 585 3654 589 5370 5546
subst 585 589 537 3640 5547
+ 0 55
+ 5549 579
+ 5550 582
+ 5551 232
= 564 5552
+ 525 228
= 1 228
refl 566
law 5556
subst 5555 566 5554 180 5557
+ 205 233
* 51 5559
+ 0 5560
* 172 1
+ 5561 5562
+ 5563 582
+ 5564 232
= 564 5565
* 172 96
+ 5567 228
= 1 578
subst 5569 569 5568 180 5514
* 172 525
+ 5571 233
* 172 5572
+ 5561 5573
+ 5574 55
+ 5575 232
= 564 5576
+ 532 228
= 1 581
subst 5579 572 5578 180 5228
+ 205 605
+ 205 5581
+ 205 5582
+ 205 5583
+ 525 5584
+ 96 5585
+ 96 5586
+ 96 5587
+ 96 5588
+ 17 5589
+ 17 5590
+ 17 5591
+ 17 5592
+ 17 5593
+ 17 5594
* 51 5554
+ 0 5596
* 172 5568
+ 5597 5598
* 51 5578
+ 5599 5600
+ 5601 227
+ 560 233
* 51 5603
+ 5574 5604
+ 5605 232
= 1 5606
= 5606 1
+ 616 3973
+ 638 3977
= 5610 1
+ 615 3973
+ 17 5612
+ 637 3977
+ 96 5614
= 5615 97
= 5614 1
+ 614 3973
+ 17 5618
+ 636 3977
+ 96 5620
= 5621 97
= 5620 1
+ 613 3973
+ 17 5624
+ 635 3977
+ 96 5626
= 5627 97
= 5626 1
+ 612 3973
+ 17 5630
+ 634 3977
+ 96 5632
= 5633 97
= 5632 1
+ 611 3973
+ 17 5636
+ 633 3977
+ 96 5638
= 5639 97
= 5638 1
+ 610 3973
+ 17 5642
+ 632 3977
+ 96 5644
= 5645 97
= 5644 1
+ 609 3973
+ 96 5648
+ 631 3977
+ 525 5650
= 5651 673
= 5650 1
+ 608 3973
+ 96 5654
+ 630 3977
+ 525 5656
= 5657 673
= 5656 1
+ 607 3973
+ 96 5660
+ 629 3977
+ 525 5662
= 5663 673
= 5662 1
+ 606 3973
+ 96 5666
+ 628 3977
+ 525 5668
= 5669 673
= 5668 1
+ 605 3973
+ 525 5672
+ 627 3977
+ 205 5674
= 5675 983
= 5674 1
+ 205 604
+ 205 5678
+ 205 5679
+ 205 5680
+ 228 5681
+ 209 626
+ 209 5683
+ 209 5684
+ 209 5685
+ 233 5686
= 5687 1
+ 228 5680
+ 205 5689
+ 233 5685
+ 209 5691
= 5692 1193
= 5691 1
+ 228 5679
+ 205 5695
+ 233 5684
+ 209 5697
= 5698 1193
= 5697 1
+ 228 5678
+ 205 5701
+ 233 5683
+ 209 5703
= 5704 1193
+ 233 1193
+ 209 1250
= 5706 5707
spec 1257 205 1258
spec 5708 604 5709
refl 5702
law 5711
subst 5705 5701 5581 5710 5712
spec 5708 5678 5709
subst 5700 5702 5582 5713 5714
refl 5696
law 5716
subst 5699 5695 5582 5715 5717
spec 5708 5679 5709
subst 5694 5696 5583 5718 5719
refl 5690
law 5721
subst 5693 5689 5583 5720 5722
spec 5708 5680 5709
subst 5688 5690 5584 5723 5724
+ 604 3973
+ 228 5726
+ 626 3977
+ 233 5728
= 5729 1250
= 5728 1
+ 205 603
+ 205 5732
+ 205 5733
+ 205 5734
+ 228 5735
+ 209 625
+ 209 5737
+ 209 5738
+ 209 5739
+ 233 5740
= 5741 1
+ 228 5734
+ 205 5743
+ 233 5739
+ 209 5745
= 5746 1193
= 5745 1
+ 228 5733
+ 205 5749
+ 233 5738
+ 209 5751
= 5752 1193
= 5751 1
+ 228 5732
+ 205 5755
+ 233 5737
+ 209 5757
= 5758 1193
spec 5708 603 5709
refl 5756
law 5761
subst 5759 5755 5678 5760 5762
spec 5708 5732 5709
subst 5754 5756 5679 5763 5764
refl 5750
law 5766
subst 5753 5749 5679 5765 5767
spec 5708 5733 5709
subst 5748 5750 5680 5768 5769
refl 5744
law 5771
subst 5747 5743 5680 5770 5772
spec 5708 5734 5709
subst 5742 5744 5681 5773 5774
+ 603 3973
+ 228 5776
+ 625 3977
+ 233 5778
= 5779 1250
= 5778 1
+ 205 228
+ 205 5782
+ 205 5783
+ 205 5784
+ 228 5785
+ 209 233
+ 209 5787
+ 209 5788
+ 209 5789
+ 233 5790
= 5791 1
+ 228 5784
+ 205 5793
+ 233 5789
+ 209 5795
= 5796 1193
= 5795 1
+ 228 5783
+ 205 5799
+ 233 5788
+ 209 5801
= 5802 1193
= 5801 1
+ 228 5782
+ 205 5805
+ 233 5787
+ 209 5807
= 5808 1193
spec 5708 228 5709
refl 5806
law 5811
subst 5809 5805 5732 5810 5812
spec 5708 5782 5709
subst 5804 5806 5733 5813 5814
refl 5800
law 5816
subst 5803 5799 5733 5815 5817
spec 5708 5783 5709
subst 5798 5800 5734 5818 5819
refl 5794
law 5821
subst 5797 5793 5734 5820 5822
spec 5708 5784 5709
subst 5792 5794 5735 5823 5824
+ 228 3973
+ 228 5826
+ 233 3977
+ 233 5828
= 5829 1250
= 5828 1
+ 228 3972
+ 205 5832
+ 233 3976
+ 209 5834
= 5835 1193
= 5834 1
+ 228 3971
+ 205 5838
+ 233 3975
+ 209 5840
= 5841 1193
= 5840 1
+ 228 205
+ 205 5844
+ 233 209
+ 209 5846
= 5847 1193
spec 1400 205 1401
refl 5845
law 5850
subst 5848 5844 5782 5849 5851
spec 5708 205 5709
subst 5843 5845 5783 5852 5853
refl 5839
law 5855
subst 5842 5838 5783 5854 5856
spec 5708 3971 5709
subst 5837 5839 5784 5857 5858
refl 5833
law 5860
subst 5836 5832 5784 5859 5861
spec 5708 3972 5709
subst 5831 5833 5785 5862 5863
refl 5827
law 5865
subst 5830 5826 5785 5864 5866
spec 1423 3973 1429
subst 5781 5827 5786 5867 5868
subst 5781 5786 5735 5825 5869
refl 5777
law 5871
subst 5780 5776 5735 5870 5872
spec 1438 3973 1439
subst 5731 5777 5736 5873 5874
subst 5731 5736 5681 5775 5875
refl 5727
law 5877
subst 5730 5726 5681 5876 5878
spec 1448 3973 1449
subst 5677 5727 5682 5879 5880
subst 5677 5682 5584 5725 5881
refl 5673
law 5883
subst 5676 5672 5584 5882 5884
spec 1458 3973 1464
subst 5671 5673 5585 5885 5886
refl 5667
law 5888
subst 5670 5666 5585 5887 5889
spec 1473 3973 1479
subst 5665 5667 5586 5890 5891
refl 5661
law 5893
subst 5664 5660 5586 5892 5894
spec 1488 3973 1489
subst 5659 5661 5587 5895 5896
refl 5655
law 5898
subst 5658 5654 5587 5897 5899
spec 1498 3973 1499
subst 5653 5655 5588 5900 5901
refl 5649
law 5903
subst 5652 5648 5588 5902 5904
spec 1508 3973 1509
subst 5647 5649 5589 5905 5906
refl 5643
law 5908
subst 5646 5642 5589 5907 5909
spec 1518 3973 1524
subst 5641 5643 5590 5910 5911
refl 5637
law 5913
subst 5640 5636 5590 5912 5914
spec 1533 3973 1534
subst 5635 5637 5591 5915 5916
refl 5631
law 5918
subst 5634 5630 5591 5917 5919
spec 1543 3973 1544
subst 5629 5631 5592 5920 5921
refl 5625
law 5923
subst 5628 5624 5592 5922 5924
spec 1553 3973 1554
subst 5623 5625 5593 5925 5926
refl 5619
law 5928
subst 5622 5618 5593 5927 5929
spec 1563 3973 1564
subst 5617 5619 5594 5930 5931
refl 5613
law 5933
subst 5616 5612 5594 5932 5934
spec 1573 3973 1574
subst 5611 5613 5595 5935 5936
+ 616 227
+ 638 232
= 5939 1571
refl 5938
law 5941
subst 5940 227 3973 4722 5942
= 5606 4726
= 5605 1
+ 525 604
+ 96 5946
+ 96 5947
+ 96 5948
+ 96 5949
+ 17 228
+ 17 5951
+ 17 5952
+ 17 5953
+ 17 5954
+ 17 5955
+ 5950 5956
+ 205 626
+ 525 5958
+ 525 5959
+ 525 5960
+ 525 5961
+ 96 233
+ 96 5963
+ 96 5964
+ 96 5965
+ 96 5966
+ 96 5967
+ 5962 5968
= 5969 1
+ 17 609
+ 17 5971
+ 17 5972
+ 17 5973
+ 17 5974
+ 17 5975
+ 96 5976
+ 96 631
+ 96 5978
+ 96 5979
+ 96 5980
+ 96 5981
+ 96 5982
+ 525 5983
= 5984 1
+ 96 5975
+ 17 5986
+ 525 5982
+ 96 5988
= 5989 97
= 5988 1
+ 96 5974
+ 17 5992
+ 525 5981
+ 96 5994
= 5995 97
= 5994 1
+ 96 5973
+ 17 5998
+ 525 5980
+ 96 6000
= 6001 97
= 6000 1
+ 96 5972
+ 17 6004
+ 525 5979
+ 96 6006
= 6007 97
= 6006 1
+ 96 5971
+ 17 6010
+ 525 5978
+ 96 6012
= 6013 97
spec 1882 609 1883
refl 6011
law 6016
subst 6014 6010 611 6015 6017
spec 1882 5971 1883
subst 6009 6011 612 6018 6019
refl 6005
law 6021
subst 6008 6004 612 6020 6022
spec 1882 5972 1883
subst 6003 6005 613 6023 6024
refl 5999
law 6026
subst 6002 5998 613 6025 6027
spec 1882 5973 1883
subst 5997 5999 614 6028 6029
refl 5993
law 6031
subst 5996 5992 614 6030 6032
spec 1882 5974 1883
subst 5991 5993 615 6033 6034
refl 5987
law 6036
subst 5990 5986 615 6035 6037
spec 1882 5975 1883
subst 5985 5987 616 6038 6039
+ 5949 5956
+ 96 6041
+ 5961 5968
+ 525 6043
= 6044 673
= 6043 1
+ 17 608
+ 17 6047
+ 17 6048
+ 17 6049
+ 17 6050
+ 17 6051
+ 96 6052
+ 96 630
+ 96 6054
+ 96 6055
+ 96 6056
+ 96 6057
+ 96 6058
+ 525 6059
= 6060 1
+ 96 6051
+ 17 6062
+ 525 6058
+ 96 6064
= 6065 97
= 6064 1
+ 96 6050
+ 17 6068
+ 525 6057
+ 96 6070
= 6071 97
= 6070 1
+ 96 6049
+ 17 6074
+ 525 6056
+ 96 6076
= 6077 97
= 6076 1
+ 96 6048
+ 17 6080
+ 525 6055
+ 96 6082
= 6083 97
= 6082 1
+ 96 6047
+ 17 6086
+ 525 6054
+ 96 6088
= 6089 97
spec 1882 608 1883
refl 6087
law 6092
subst 6090 6086 5971 6091 6093
spec 1882 6047 1883
subst 6085 6087 5972 6094 6095
refl 6081
law 6097
subst 6084 6080 5972 6096 6098
spec 1882 6048 1883
subst 6079 6081 5973 6099 6100
refl 6075
law 6102
subst 6078 6074 5973 6101 6103
spec 1882 6049 1883
subst 6073 6075 5974 6104 6105
refl 6069
law 6107
subst 6072 6068 5974 6106 6108
spec 1882 6050 1883
subst 6067 6069 5975 6109 6110
refl 6063
law 6112
subst 6066 6062 5975 6111 6113
spec 1882 6051 1883
subst 6061 6063 5976 6114 6115
+ 5948 5956
+ 96 6117
+ 5960 5968
+ 525 6119
= 6120 673
= 6119 1
+ 17 607
+ 17 6123
+ 17 6124
+ 17 6125
+ 17 6126
+ 17 6127
+ 96 6128
+ 96 629
+ 96 6130
+ 96 6131
+ 96 6132
+ 96 6133
+ 96 6134
+ 525 6135
= 6136 1
+ 96 6127
+ 17 6138
+ 525 6134
+ 96 6140
= 6141 97
= 6140 1
+ 96 6126
+ 17 6144
+ 525 6133
+ 96 6146
= 6147 97
= 6146 1
+ 96 6125
+ 17 6150
+ 525 6132
+ 96 6152
= 6153 97
= 6152 1
+ 96 6124
+ 17 6156
+ 525 6131
+ 96 6158
= 6159 97
= 6158 1
+ 96 6123
+ 17 6162
+ 525 6130
+ 96 6164
= 6165 97
spec 1882 607 1883
refl 6163
law 6168
subst 6166 6162 6047 6167 6169
spec 1882 6123 1883
subst 6161 6163 6048 6170 6171
refl 6157
law 6173
subst 6160 6156 6048 6172 6174
spec 1882 6124 1883
subst 6155 6157 6049 6175 6176
refl 6151
law 6178
subst 6154 6150 6049 6177 6179
spec 1882 6125 1883
subst 6149 6151 6050 6180 6181
refl 6145
law 6183
subst 6148 6144 6050 6182 6184
spec 1882 6126 1883
subst 6143 6145 6051 6185 6186
refl 6139
law 6188
subst 6142 6138 6051 6187 6189
spec 1882 6127 1883
subst 6137 6139 6052 6190 6191
+ 5947 5956
+ 96 6193
+ 5959 5968
+ 525 6195
= 6196 673
= 6195 1
+ 17 606
+ 17 6199
+ 17 6200
+ 17 6201
+ 17 6202
+ 17 6203
+ 96 6204
+ 96 628
+ 96 6206
+ 96 6207
+ 96 6208
+ 96 6209
+ 96 6210
+ 525 6211
= 6212 1
+ 96 6203
+ 17 6214
+ 525 6210
+ 96 6216
= 6217 97
= 6216 1
+ 96 6202
+ 17 6220
+ 525 6209
+ 96 6222
= 6223 97
= 6222 1
+ 96 6201
+ 17 6226
+ 525 6208
+ 96 6228
= 6229 97
= 6228 1
+ 96 6200
+ 17 6232
+ 525 6207
+ 96 6234
= 6235 97
= 6234 1
+ 96 6199
+ 17 6238
+ 525 6206
+ 96 6240
= 6241 97
spec 1882 606 1883
refl 6239
law 6244
subst 6242 6238 6123 6243 6245
spec 1882 6199 1883
subst 6237 6239 6124 6246 6247
refl 6233
law 6249
subst 6236 6232 6124 6248 6250
spec 1882 6200 1883
subst 6231 6233 6125 6251 6252
refl 6227
law 6254
subst 6230 6226 6125 6253 6255
spec 1882 6201 1883
subst 6225 6227 6126 6256 6257
refl 6221
law 6259
subst 6224 6220 6126 6258 6260
spec 1882 6202 1883
subst 6219 6221 6127 6261 6262
refl 6215
law 6264
subst 6218 6214 6127 6263 6265
spec 1882 6203 1883
subst 6213 6215 6128 6266 6267
+ 5946 5956
+ 96 6269
+ 5958 5968
+ 525 6271
= 6272 673
= 6271 1
+ 17 605
+ 17 6275
+ 17 6276
+ 17 6277
+ 17 6278
+ 17 6279
+ 525 6280
+ 96 627
+ 96 6282
+ 96 6283
+ 96 6284
+ 96 6285
+ 96 6286
+ 205 6287
= 6288 1
+ 525 6279
+ 17 6290
+ 205 6286
+ 96 6292
= 6293 97
= 6292 1
+ 525 6278
+ 17 6296
+ 205 6285
+ 96 6298
= 6299 97
= 6298 1
+ 525 6277
+ 17 6302
+ 205 6284
+ 96 6304
= 6305 97
= 6304 1
+ 525 6276
+ 17 6308
+ 205 6283
+ 96 6310
= 6311 97
= 6310 1
+ 525 6275
+ 17 6314
+ 205 6282
+ 96 6316
= 6317 97
spec 2182 605 2183
refl 6315
law 6320
subst 6318 6314 6199 6319 6321
spec 2182 6275 2183
subst 6313 6315 6200 6322 6323
refl 6309
law 6325
subst 6312 6308 6200 6324 6326
spec 2182 6276 2183
subst 6307 6309 6201 6327 6328
refl 6303
law 6330
subst 6306 6302 6201 6329 6331
spec 2182 6277 2183
subst 6301 6303 6202 6332 6333
refl 6297
law 6335
subst 6300 6296 6202 6334 6336
spec 2182 6278 2183
subst 6295 6297 6203 6337 6338
refl 6291
law 6340
subst 6294 6290 6203 6339 6341
spec 2182 6279 2183
subst 6289 6291 6204 6342 6343
+ 604 5956
+ 525 6345
+ 626 5968
+ 205 6347
= 6348 983
= 6347 1
+ 17 604
+ 17 6351
+ 17 6352
+ 17 6353
+ 17 6354
+ 17 6355
+ 228 6356
+ 96 626
+ 96 6358
+ 96 6359
+ 96 6360
+ 96 6361
+ 96 6362
+ 233 6363
= 6364 1
+ 228 6355
+ 17 6366
+ 233 6362
+ 96 6368
= 6369 97
= 6368 1
+ 228 6354
+ 17 6372
+ 233 6361
+ 96 6374
= 6375 97
= 6374 1
+ 228 6353
+ 17 6378
+ 233 6360
+ 96 6380
= 6381 97
= 6380 1
+ 228 6352
+ 17 6384
+ 233 6359
+ 96 6386
= 6387 97
= 6386 1
+ 228 6351
+ 17 6390
+ 233 6358
+ 96 6392
= 6393 97
+ 233 97
+ 96 1250
= 6395 6396
spec 1257 17 1258
spec 6397 604 6398
refl 6391
law 6400
subst 6394 6390 6275 6399 6401
spec 6397 6351 6398
subst 6389 6391 6276 6402 6403
refl 6385
law 6405
subst 6388 6384 6276 6404 6406
spec 6397 6352 6398
subst 6383 6385 6277 6407 6408
refl 6379
law 6410
subst 6382 6378 6277 6409 6411
spec 6397 6353 6398
subst 6377 6379 6278 6412 6413
refl 6373
law 6415
subst 6376 6372 6278 6414 6416
spec 6397 6354 6398
subst 6371 6373 6279 6417 6418
refl 6367
law 6420
subst 6370 6366 6279 6419 6421
spec 6397 6355 6398
subst 6365 6367 6280 6422 6423
+ 603 5956
+ 228 6425
+ 625 5968
+ 233 6427
= 6428 1250
= 6427 1
+ 17 603
+ 17 6431
+ 17 6432
+ 17 6433
+ 17 6434
+ 17 6435
+ 228 6436
+ 96 625
+ 96 6438
+ 96 6439
+ 96 6440
+ 96 6441
+ 96 6442
+ 233 6443
= 6444 1
+ 228 6435
+ 17 6446
+ 233 6442
+ 96 6448
= 6449 97
= 6448 1
+ 228 6434
+ 17 6452
+ 233 6441
+ 96 6454
= 6455 97
= 6454 1
+ 228 6433
+ 17 6458
+ 233 6440
+ 96 6460
= 6461 97
= 6460 1
+ 228 6432
+ 17 6464
+ 233 6439
+ 96 6466
= 6467 97
= 6466 1
+ 228 6431
+ 17 6470
+ 233 6438
+ 96 6472
= 6473 97
spec 6397 603 6398
refl 6471
law 6476
subst 6474 6470 6351 6475 6477
spec 6397 6431 6398
subst 6469 6471 6352 6478 6479
refl 6465
law 6481
subst 6468 6464 6352 6480 6482
spec 6397 6432 6398
subst 6463 6465 6353 6483 6484
refl 6459
law 6486
subst 6462 6458 6353 6485 6487
spec 6397 6433 6398
subst 6457 6459 6354 6488 6489
refl 6453
law 6491
subst 6456 6452 6354 6490 6492
spec 6397 6434 6398
subst 6451 6453 6355 6493 6494
refl 6447
law 6496
subst 6450 6446 6355 6495 6497
spec 6397 6435 6398
subst 6445 6447 6356 6498 6499
+ 228 5956
+ 228 6501
+ 233 5968
+ 233 6503
= 6504 1250
= 6503 1
+ 228 5955
+ 17 6507
+ 233 5967
+ 96 6509
= 6510 97
= 6509 1
+ 228 5954
+ 17 6513
+ 233 5966
+ 96 6515
= 6516 97
= 6515 1
+ 228 5953
+ 17 6519
+ 233 5965
+ 96 6521
= 6522 97
= 6521 1
+ 228 5952
+ 17 6525
+ 233 5964
+ 96 6527
= 6528 97
= 6527 1
+ 228 5951
+ 17 6531
+ 233 5963
+ 96 6533
= 6534 97
spec 6397 228 6398
refl 6532
law 6537
subst 6535 6531 6431 6536 6538
spec 6397 5951 6398
subst 6530 6532 6432 6539 6540
refl 6526
law 6542
subst 6529 6525 6432 6541 6543
spec 6397 5952 6398
subst 6524 6526 6433 6544 6545
refl 6520
law 6547
subst 6523 6519 6433 6546 6548
spec 6397 5953 6398
subst 6518 6520 6434 6549 6550
refl 6514
law 6552
subst 6517 6513 6434 6551 6553
spec 6397 5954 6398
subst 6512 6514 6435 6554 6555
refl 6508
law 6557
subst 6511 6507 6435 6556 6558
spec 6397 5955 6398
subst 6506 6508 6436 6559 6560
refl 6502
law 6562
subst 6505 6501 6436 6561 6563
spec 1423 5956 1429
subst 6430 6502 6437 6564 6565
subst 6430 6437 6356 6500 6566
refl 6426
law 6568
subst 6429 6425 6356 6567 6569
spec 1438 5956 1439
subst 6350 6426 6357 6570 6571
subst 6350 6357 6280 6424 6572
refl 6346
law 6574
subst 6349 6345 6280 6573 6575
+ 5958 1
+ 205 1436
= 6577 6578
spec 1462 604 1463
spec 6579 5956 6580
subst 6274 6346 6281 6576 6581
subst 6274 6281 6204 6344 6582
refl 6270
law 6584
subst 6273 6269 6204 6583 6585
+ 5959 1
+ 525 6577
= 6587 6588
spec 1477 5946 1478
spec 6589 5956 6590
subst 6198 6270 6205 6586 6591
subst 6198 6205 6128 6268 6592
refl 6194
law 6594
subst 6197 6193 6128 6593 6595
+ 5960 1
+ 525 6587
= 6597 6598
spec 1477 5947 1478
spec 6599 5956 6600
subst 6122 6194 6129 6596 6601
subst 6122 6129 6052 6192 6602
refl 6118
law 6604
subst 6121 6117 6052 6603 6605
+ 5961 1
+ 525 6597
= 6607 6608
spec 1477 5948 1478
spec 6609 5956 6610
subst 6046 6118 6053 6606 6611
subst 6046 6053 5976 6116 6612
refl 6042
law 6614
subst 6045 6041 5976 6613 6615
+ 5962 1
+ 525 6607
= 6617 6618
spec 1477 5949 1478
spec 6619 5956 6620
subst 5970 6042 5977 6616 6621
subst 5970 5977 616 6040 6622
+ 5950 5600
+ 5962 5604
= 6625 6617
= 5604 1
* 51 5956
* 51 5968
= 6629 1
* 51 5955
+ 439 6631
* 51 5967
+ 2241 6633
= 6634 1
+ 17 6631
+ 96 6633
= 6637 97
= 6633 1
* 51 5954
+ 439 6640
* 51 5966
+ 2241 6642
= 6643 1
+ 17 6640
+ 96 6642
= 6646 97
= 6642 1
* 51 5953
+ 439 6649
* 51 5965
+ 2241 6651
= 6652 1
+ 17 6649
+ 96 6651
= 6655 97
= 6651 1
* 51 5952
+ 439 6658
* 51 5964
+ 2241 6660
= 6661 1
+ 17 6658
+ 96 6660
= 6664 97
= 6660 1
* 51 5951
+ 439 6667
* 51 5963
+ 2241 6669
= 6670 1
+ 17 6667
+ 96 6669
= 6673 97
= 6669 1
+ 439 576
+ 2241 1757
= 6677 1
+ 17 576
+ 96 1757
= 6680 97
refl 6679
law 6682
subst 6681 576 228 1780 6683
= 6677 1784
refl 6676
law 6686
subst 6685 439 17 2273 6687
subst 6678 6679 5951 6684 6688
spec 2827 228 2828
subst 6675 6676 5951 6689 6690
refl 6672
law 6692
subst 6674 6667 5951 6691 6693
+ 1 6669
= 6670 6695
refl 6668
law 6697
subst 6696 439 17 2273 6698
subst 6671 6672 5952 6694 6699
spec 2827 5951 2828
subst 6666 6668 5952 6700 6701
refl 6663
law 6703
subst 6665 6658 5952 6702 6704
+ 1 6660
= 6661 6706
refl 6659
law 6708
subst 6707 439 17 2273 6709
subst 6662 6663 5953 6705 6710
spec 2827 5952 2828
subst 6657 6659 5953 6711 6712
refl 6654
law 6714
subst 6656 6649 5953 6713 6715
+ 1 6651
= 6652 6717
refl 6650
law 6719
subst 6718 439 17 2273 6720
subst 6653 6654 5954 6716 6721
spec 2827 5953 2828
subst 6648 6650 5954 6722 6723
refl 6645
law 6725
subst 6647 6640 5954 6724 6726
+ 1 6642
= 6643 6728
refl 6641
law 6730
subst 6729 439 17 2273 6731
subst 6644 6645 5955 6727 6732
spec 2827 5954 2828
subst 6639 6641 5955 6733 6734
refl 6636
law 6736
subst 6638 6631 5955 6735 6737
+ 1 6633
= 6634 6739
refl 6632
law 6741
subst 6740 439 17 2273 6742
subst 6635 6636 5956 6738 6743
spec 2827 5955 2828
subst 6630 6632 5956 6744 6745
= 5604 55
= 5603 1
+ 1827 228
+ 1833 233
= 6750 1
+ 1826 228
+ 17 6752
+ 1832 233
+ 96 6754
= 6755 97
= 6754 1
+ 422 228
+ 17 6758
+ 1831 233
+ 96 6760
= 6761 97
= 6760 1
+ 421 228
+ 17 6764
+ 1830 233
+ 96 6766
= 6767 97
= 6766 1
+ 420 228
+ 17 6770
+ 1829 233
+ 96 6772
= 6773 97
+ 1829 1
+ 96 97
= 6775 6776
spec 1522 17 1523
spec 6777 228 6778
refl 6771
law 6780
subst 6774 6770 5952 6779 6781
+ 1830 1
+ 96 6775
= 6783 6784
spec 1522 420 1523
spec 6785 228 6786
subst 6769 6771 5953 6782 6787
refl 6765
law 6789
subst 6768 6764 5953 6788 6790
+ 1831 1
+ 96 6783
= 6792 6793
spec 1522 421 1523
spec 6794 228 6795
subst 6763 6765 5954 6791 6796
refl 6759
law 6798
subst 6762 6758 5954 6797 6799
+ 1832 1
+ 96 6792
= 6801 6802
spec 1522 422 1523
spec 6803 228 6804
subst 6757 6759 5955 6800 6805
refl 6753
law 6807
subst 6756 6752 5955 6806 6808
+ 1833 1
+ 96 6801
= 6810 6811
spec 1522 1826 1523
spec 6812 228 6813
subst 6751 6753 5956 6809 6814
= 5603 1399
refl 5578
law 6817
subst 6816 532 1827 2414 6818
subst 6748 6749 5956 6815 6819
refl 5600
law 6821
subst 6747 5578 5956 6820 6822
subst 6627 6628 5956 6746 6823
refl 6624
law 6825
subst 6626 5600 5956 6824 6826
+ 1 5604
= 5605 6828
= 5574 1
+ 96 603
+ 96 6831
+ 96 6832
+ 96 6833
+ 5554 6834
+ 525 625
+ 525 6836
+ 525 6837
+ 525 6838
+ 5559 6839
= 6840 1
+ 96 604
+ 96 6842
+ 96 6843
+ 96 6844
+ 525 6845
+ 525 626
+ 525 6847
+ 525 6848
+ 525 6849
+ 205 6850
= 6851 1
+ 525 6844
+ 96 6853
+ 205 6849
+ 525 6855
= 6856 673
= 6855 1
+ 525 6843
+ 96 6859
+ 205 6848
+ 525 6861
= 6862 673
= 6861 1
+ 525 6842
+ 96 6865
+ 205 6847
+ 525 6867
= 6868 673
spec 2449 604 2450
refl 6866
law 6871
subst 6869 6865 5947 6870 6872
spec 2449 6842 2450
subst 6864 6866 5948 6873 6874
refl 6860
law 6876
subst 6863 6859 5948 6875 6877
spec 2449 6843 2450
subst 6858 6860 5949 6878 6879
refl 6854
law 6881
subst 6857 6853 5949 6880 6882
spec 2449 6844 2450
subst 6852 6854 5950 6883 6884
+ 228 6834
+ 525 6886
+ 233 6839
+ 205 6888
= 6889 983
= 6888 1
+ 228 6833
+ 96 6892
+ 233 6838
+ 525 6894
= 6895 673
= 6894 1
+ 228 6832
+ 96 6898
+ 233 6837
+ 525 6900
= 6901 673
= 6900 1
+ 228 6831
+ 96 6904
+ 233 6836
+ 525 6906
= 6907 673
+ 233 673
+ 525 1250
= 6909 6910
spec 1257 96 1258
spec 6911 603 6912
refl 6905
law 6914
subst 6908 6904 6842 6913 6915
spec 6911 6831 6912
subst 6903 6905 6843 6916 6917
refl 6899
law 6919
subst 6902 6898 6843 6918 6920
spec 6911 6832 6912
subst 6897 6899 6844 6921 6922
refl 6893
law 6924
subst 6896 6892 6844 6923 6925
spec 6911 6833 6912
subst 6891 6893 6845 6926 6927
refl 6887
law 6929
subst 6890 6886 6845 6928 6930
+ 5559 1
+ 205 1250
= 6932 6933
spec 1462 228 1463
spec 6934 6834 6935
subst 6841 6887 6846 6931 6936
subst 6841 6846 5950 6885 6937
+ 5554 5598
+ 5559 5573
= 6940 6932
= 5573 1
+ 96 228
+ 96 6943
* 248 6944
+ 525 233
+ 525 6946
* 248 6947
= 6948 1
+ 6944 6944
+ 6947 6947
= 6951 1
+ 6943 6944
+ 96 6953
+ 6946 6947
+ 525 6955
= 6956 673
= 6955 1
+ 228 6944
+ 96 6959
+ 233 6947
+ 525 6961
= 6962 673
= 6961 1
+ 228 6943
+ 96 6965
+ 233 6946
+ 525 6967
= 6968 673
spec 6911 228 6912
refl 6966
law 6971
subst 6969 6965 6831 6970 6972
spec 6911 6943 6912
subst 6964 6966 6832 6973 6974
refl 6960
law 6976
subst 6963 6959 6832 6975 6977
+ 6946 1
= 6979 6910
spec 1477 228 1478
spec 6980 6944 6981
subst 6958 6960 6833 6978 6982
refl 6954
law 6984
subst 6957 6953 6833 6983 6985
+ 6947 1
+ 525 6979
= 6987 6988
spec 1477 6943 1478
spec 6989 6944 6990
subst 6952 6954 6834 6986 6991
* 51 6944
+ 6993 6993
* 51 6947
+ 6995 6995
= 6996 1
+ 6944 6993
+ 6947 6995
= 6999 6987
= 6995 1
* 51 6943
+ 2241 7002
* 51 6946
+ 526 7004
= 7005 1
+ 96 7002
+ 525 7004
= 7008 673
= 7004 1
+ 2241 576
+ 526 1757
= 7012 1
+ 96 576
+ 525 1757
= 7015 673
refl 7014
law 7017
subst 7016 576 228 1780 7018
= 7012 1784
refl 7011
law 7021
subst 7020 2241 96 2485 7022
subst 7013 7014 6943 7019 7023
spec 2779 228 2780
subst 7010 7011 6943 7024 7025
refl 7007
law 7027
subst 7009 7002 6943 7026 7028
+ 1 7004
= 7005 7030
refl 7003
law 7032
subst 7031 2241 96 2485 7033
subst 7006 7007 6944 7029 7034
spec 2779 6943 2780
subst 7001 7003 6944 7035 7036
refl 6998
law 7038
subst 7000 6993 6944 7037 7039
+ 1 6995
= 6996 7041
refl 6994
law 7043
subst 7042 6993 6944 7037 7044
subst 6997 6998 6950 7040 7045
spec 474 6944 480
subst 6949 6994 6950 7046 7047
subst 6949 6950 6834 6992 7048
* 248 5568
* 248 5572
= 7051 472
= 5572 1
+ 1829 228
+ 2422 1
+ 525 673
= 7055 7056
spec 1477 96 1478
spec 7057 228 7058
= 5572 1399
= 5571 1
= 5571 2519
refl 5567
law 7063
subst 7062 172 248 402 7064
subst 7061 2263 1829 2496 7065
refl 5568
law 7067
subst 7060 5567 1829 7066 7068
subst 7053 7054 6944 7059 7069
refl 7050
law 7071
subst 7052 5568 6944 7070 7072
* 1 5572
= 5573 7074
refl 5598
law 7076
subst 7075 172 248 402 7077
subst 6942 7050 6945 7073 7078
subst 6942 6945 6834 7049 7079
refl 6939
law 7081
subst 6941 5598 6834 7080 7082
+ 1 5573
= 5574 7084
= 5561 1
+ 0 5554
spec 3 5554 180
= 5561 2
= 5560 1
+ 526 576
+ 556 1757
= 7092 1
+ 525 576
+ 205 1757
= 7095 983
refl 7094
law 7097
subst 7096 576 228 1780 7098
= 7092 1784
refl 7091
law 7101
subst 7100 526 525 2534 7102
subst 7093 7094 5554 7099 7103
spec 2764 228 2765
subst 7090 7091 5554 7104 7105
refl 5597
law 7107
subst 7089 5596 5554 7106 7108
subst 7086 7087 5554 7088 7109
refl 5599
law 7111
subst 7085 5597 5554 7110 7112
subst 6830 6939 6835 7083 7113
subst 6830 6835 5950 6938 7114
refl 5601
law 7116
subst 6829 5599 5950 7115 7117
subst 5945 6624 5957 6827 7118
subst 5945 5957 616 6623 7119
refl 5602
law 7121
subst 5944 5601 616 7120 7122
subst 5608 5938 5609 5943 7123
subst 5608 5609 5595 5937 7124
subst 5607 5602 5595 7125 7122
+ 616 230
+ 638 235
= 7128 1571
+ 3973 0
add0 3973
law 7131
+ 3973 229
+ 3977 234
+ 3977 1
= 7134 7135
refl 7133
law 7137
subst 7136 229 0 426 7138
= 235 430
refl 230
law 7141
subst 7140 227 3973 4722 7142
subst 236 7133 7130 7139 7143
subst 236 7130 3973 7132 7144
refl 7127
law 7146
subst 7129 230 3973 7145 7147
= 564 539
refl 536
law 7150
subst 7149 535 616 2553 7151
subst 565 7127 5609 7148 7152
subst 565 5609 5595 5937 7153
subst 565 5595 5602 7126 7154
subst 5577 5578 572 5580 7155
subst 5566 5568 569 5570 7156
subst 5553 5554 566 5558 7157
subst 565 575 537 5548 7158
mp 538 555 7159
subst 236 238 231 524 7160
= 1 235
subst 7162 230 3973 7145 7142
* 205 250
* 209 250
= 7165 1
* 205 51
* 205 249
+ 7167 7168
* 209 51
* 209 249
+ 7170 7171
= 7172 1
+ 205 7168
+ 209 7171
= 7175 1193
= 7171 1
* 205 248
+ 7167 7178
* 209 248
+ 7170 7180
= 7181 1
+ 205 7178
+ 209 7180
= 7184 1193
= 7180 1
+ 7167 7167
+ 7170 7170
= 7188 1
+ 205 7167
+ 209 7170
= 7191 1193
spec 53 205 180
refl 7190
law 7194
subst 7192 7167 205 7193 7195
+ 1 7170
= 7188 7197
refl 7187
law 7199
subst 7198 7167 205 7193 7200
subst 7189 7190 3971 7196 7201
* 209 166
+ 7170 223
= 7203 7204
* 214 8
* 214 5
* 214 1
+ 7207 7208
= 7206 7209
all 7210
spec 74 205 180
spec 7211 51 7212
spec 7205 51 7213
subst 7186 7187 3971 7202 7214
refl 7183
law 7216
subst 7185 7178 3971 7215 7217
+ 1 7180
= 7181 7219
refl 7179
law 7221
subst 7220 7167 205 7193 7222
subst 7182 7183 3972 7218 7223
spec 7205 248 7213
subst 7177 7179 3972 7224 7225
refl 7174
law 7227
subst 7176 7168 3972 7226 7228
+ 1 7171
= 7172 7230
refl 7169
law 7232
subst 7231 7167 205 7193 7233
subst 7173 7174 3973 7229 7234
spec 7205 249 7213
subst 7166 7169 3973 7235 7236
= 225 223
* 205 174
refl 7239
law 7240
subst 7238 174 250 410 7241
subst 226 7164 3973 7237 7242
subst 226 3973 230 7163 7243
subst 226 230 231 7161 7244
subst 224 174 136 180 7245
mp 208 222 7246
mp 206 180 7247
intro 7248
gen 7249
mp 177 204 7250
intro 7251
dne 7252
intro 7253
intro 7254
intro 7255
intro 7256
gen 7257
gen 7258
gen 7259
gen 7260
gen 7261
gen 7262
gen 7263
gen 7264
gen 7265
intro 7266
imp 86 170
spec 118 0 180
spec 7268 1 7269
spec 86 1 180
mp 86 7270 7271
gen 7272
mp 171 7267 7273
intro 7274
imp 101 83
= 1 17
= 156 155
= 25 96
imp 7279 83
all 7280
imp 7281 83
= 97 525
imp 7283 83
all 7284
imp 7285 83
* 96 136
= 155 7287
= 17 96
imp 7288 7289
imp 7286 7290
= 673 17
imp 7292 83
all 7293
imp 7294 83
= 7287 156
= 96 5
imp 7296 7297
imp 7295 7298
all 7299
spec 161 5 180
spec 7300 17 7301
spec 7291 1 7302
= 673 5
imp 7304 83
all 7305
imp 7306 83
imp 7307 83
= 8 525
imp 7309 83
all 7310
imp 7311 83
imp 7308 7312
spec 149 17 180
spec 7313 5 7314
mp 7276 7315 180
mp 7282 7303 7316
* 96 6
= 1 7318
refl 155
law 7320
subst 7319 155 156 180 7321
mp 7278 7317 7322
refl 5
law 7324
subst 7277 5 17 7323 7325
mp 37 180 7326
intro 7327
= 673 96
imp 7329 83
all 7330
imp 7331 83
= 7287 155
= 96 17
imp 7333 7334
imp 7332 7335
= 983 17
imp 7337 83
all 7338
imp 7339 83
* 525 136
= 7341 156
= 525 5
imp 7342 7343
imp 7340 7344
all 7345
spec 161 17 180
spec 7346 5 7347
spec 7336 1 7348
mp 101 7349 180
mp 157 7350 180
mp 37 180 7351
intro 7352
mp 7276 7328 7353
intro 7354
dne 7355
intro 7356
gen 7357
gen 7358
gen 7359
mp 165 7275 7360
intro 7361
* 1 6
= 7363 0
= 525 1
= 525 673
= 1 5
refl 1
law 7368
subst 7367 1 0 180 7369
+ 525 0
= 1 7371
+ 96 0
add0 96
law 7374
refl 7373
law 7376
subst 7372 7373 96 7375 7377
subst 7366 0 1 7370 7378
subst 7365 97 17 180 7379
intro 7380
+ 64 1
= 7382 0
* 5 17
+ 7384 1
= 7385 0
imp 7386 134
spec 153 64 180
spec 7387 1 7388
+ 7384 5
= 7390 1
* 5 111
= 1 7392
mulS 1 5
law 7394
refl 7363
law 7396
subst 7393 7363 7382 7395 7397
subst 7391 7363 0 180 7398
mp 7383 7389 7399
mp 134 7381 7400
intro 7401
+ 7318 7363
+ 7318 0
= 7403 7404
+ 1 7392
+ 1 0
= 7406 7407
= 7392 0
imp 7408 7409
s 96
* 17 7411
+ 1 7412
= 7413 13
= 7412 5
imp 7414 7415
all 7416
spec 46 7363 180
spec 7417 0 7418
spec 7410 7318 7419
* 525 111
+ 7421 7392
= 7422 1
* 97 6
* 1519 111
= 7425 1
* 17 6
* 96 111
= 7428 1
+ 7421 0
= 1 7430
add0 7318
law 7432
refl 7404
law 7434
subst 7431 7404 7318 7433 7435
= 1 7421
refl 7318
law 7438
subst 7437 7318 7427 180 7439
subst 7429 7318 7404 7436 7440
* 1 111
= 7425 7442
refl 7424
law 7444
subst 7443 97 17 180 7445
subst 7426 7427 7404 7441 7446
* 5 96
+ 7448 96
+ 64 7449
+ 1 7450
= 1 7425
+ 1 96
* 7453 335
+ 51 17
* 3471 7455
= 7456 1
+ 1 64
+ 7458 7449
+ 5 7384
+ 7460 1
+ 5 7385
= 7461 7462
spec 23 1 180
spec 22 64 7464
spec 7463 7449 7465
* 1 335
* 96 335
+ 7467 7468
* 5 7455
* 525 7455
+ 7470 7471
= 7472 1
+ 7458 7468
+ 7460 7471
= 7475 7461
= 7471 1
+ 96 7448
+ 1 525
= 673 7479
spec 15 96 180
spec 7480 7448 7481
* 96 51
+ 7483 294
* 525 51
* 525 17
+ 7485 7486
= 7487 1
+ 96 294
+ 525 7486
= 7490 673
* 525 1
= 7492 2519
spec 66 96 180
spec 7493 5 7494
refl 7489
law 7496
subst 7491 294 7448 7495 7497
+ 1 7486
= 7487 7499
spec 53 96 180
refl 7484
law 7502
subst 7500 7483 96 7501 7503
subst 7488 7489 7478 7498 7504
* 525 166
+ 7485 7492
= 7506 7507
* 205 8
* 205 5
* 205 1
+ 7510 7511
= 7509 7512
all 7513
spec 74 96 180
spec 7514 51 7515
spec 7508 5 7516
subst 7477 7484 7478 7505 7517
subst 7477 7478 7449 7482 7518
refl 7474
law 7520
subst 7476 7468 7449 7519 7521
+ 1 7471
= 7472 7523
= 7470 1
+ 52 64
+ 254 7384
+ 1 7384
= 7527 7528
spec 53 1 180
refl 7526
law 7531
subst 7529 52 1 7530 7532
* 5 166
+ 254 59
= 7534 7535
spec 74 1 180
spec 73 51 7537
spec 7536 5 7538
subst 7525 7526 7458 7533 7539
refl 7469
law 7541
subst 7524 7467 7458 7540 7542
subst 7473 7474 7459 7522 7543
* 3471 1
+ 59 7492
= 7545 7546
spec 80 1 180
spec 79 96 7548
spec 7547 335 7549
subst 7457 7469 7459 7544 7550
subst 7457 7459 7451 7466 7551
* 7453 6
* 3471 111
= 7554 7545
= 111 1
+ 5 51
= 25 42
spec 15 5 180
spec 7558 51 7559
+ 17 51
= 1 7561
= 7561 1
+ 5 0
s 7564
+ 17 0
s 7566
= 7567 136
add0 5
law 7569
refl 7565
law 7571
subst 7568 7564 5 7570 7572
addS 5 0
law 7574
subst 7563 7565 6 7573 7575
refl 7557
law 7577
subst 7562 7557 6 7576 7578
subst 7556 7557 335 7560 7579
refl 7553
law 7581
subst 7555 6 335 7580 7582
spec 7480 1 7481
subst 7443 97 7453 7584 7445
subst 7426 7553 7454 7583 7585
subst 7426 7454 7451 7552 7586
subst 7452 7424 7451 7587 7445
+ 7449 7458
* 17 525
+ 7590 525
+ 7591 7460
= 7592 1
+ 64 96
+ 1 7594
+ 7448 7595
+ 7384 525
+ 5 7597
+ 7590 7598
= 7599 1
+ 7448 7594
+ 1 7601
+ 7590 7597
+ 5 7603
= 7604 8
+ 7590 7385
+ 7590 1
+ 7384 7607
= 7606 7608
* 96 205
+ 7610 8
+ 7610 1
+ 5 7612
= 7611 7613
all 7614
spec 34 7448 180
spec 7615 64 7616
spec 7609 96 7617
refl 7602
law 7619
subst 7605 7601 7450 7618 7620
+ 7590 8
+ 5 7607
= 7622 7623
spec 7615 1 7616
spec 7624 7594 7625
subst 7600 7602 7451 7621 7626
+ 96 7458
+ 7448 7628
+ 525 7460
+ 7590 7630
= 7631 7607
= 7630 1
+ 96 64
+ 1 7634
+ 525 7384
+ 5 7636
= 7637 8
spec 7480 64 7481
refl 7635
law 7640
subst 7638 7634 7594 7639 7641
spec 986 1 987
spec 675 64 7643
subst 7633 7635 7595 7642 7644
refl 7629
law 7646
subst 7632 7628 7595 7645 7647
+ 7591 1
+ 7590 673
= 7649 7650
+ 7610 5
+ 7652 1
= 7653 7611
all 7654
spec 23 7448 180
spec 7655 96 7656
spec 7651 7458 7657
subst 7593 7629 7596 7648 7658
subst 7593 7596 7451 7627 7659
+ 7449 7363
+ 7591 7392
= 7662 7649
= 7392 1
= 7392 59
subst 7665 6 335 7580 7397
subst 7664 7467 7458 7540 7666
refl 7661
law 7668
subst 7663 7363 7458 7667 7669
= 7422 7406
= 7421 1
= 7421 7492
subst 7673 6 335 7580 7439
subst 7672 7468 7449 7519 7674
refl 7403
law 7676
subst 7671 7318 7449 7675 7677
subst 7423 7661 7589 7670 7678
subst 7423 7589 7451 7660 7679
subst 7423 7451 7424 7588 7680
subst 7423 7424 7404 7447 7681
mp 7405 7420 7682
mp 7364 7402 7683
mp 7334 180 7684
intro 7685
gen 7686
mp 100 180 7687
intro 7688
dne 7689
intro 7690
intro 7691
gen 7692
gen 7693
gen 7694
mp 162 7362 7695
intro 7696
+ 5 136
= 7698 0
= 136 0
imp 7699 7700
imp 152 7701
all 7702
= 7407 0
= 0 0
imp 7704 7705
ind 152
refl 0
law 7708
intro 7709
mp 7706 7707 7710
= 9 0
nz 8
law 7713
s 18
= 7715 1
+ 17 6
= 1 7717
addS 5 1
law 7719
refl 7698
law 7721
subst 7718 7698 9 7720 7722
subst 7716 7698 0 180 7723
mp 7712 7714 7724
intro 7725
dne 7726
intro 7727
intro 7728
gen 7729
mp 7703 7711 7730
gen 7731
mp 154 7697 7732
intro 7733
imp 129 83
= 8 111
imp 7736 83
all 7737
imp 7738 83
imp 7735 7739
all 7740
imp 149 7741
all 7742
imp 86 83
imp 151 83
all 7745
imp 7746 83
imp 7744 7747
all 7748
ind 149
mp 86 180 7271
intro 7751
dne 7752
intro 7753
gen 7754
mp 7749 7750 7755
spec 141 1 180
mp 135 7757 180
= 25 7411
imp 7759 83
all 7760
imp 7761 83
s 525
= 8 7763
imp 7764 83
all 7765
imp 7766 83
subst 7277 5 136 180 7325
= 8 96
imp 7769 83
all 7770
imp 7771 83
spec 118 1 180
spec 117 17 7773
imp 105 83
spec 7313 1 180
+ 7411 1
= 7777 17
imp 7778 83
all 7779
imp 7780 83
+ 7763 1
= 7782 5
imp 7783 83
all 7784
imp 7785 83
= 7782 6
imp 7787 83
all 7788
imp 7789 83
imp 7307 7790
spec 118 17 180
spec 7791 1 7792
mp 105 7793 180
subst 7786 136 5 7768 7794
mp 7781 180 7795
intro 7796
mp 7775 7776 7797
mp 7772 7774 7798
subst 7767 136 5 7768 7799
mp 7762 180 7800
intro 7801
gen 7802
mp 139 7758 7803
intro 7804
dne 7805
mp 7739 180 7806
intro 7807
= 8 7411
imp 7809 83
all 7810
imp 7811 83
spec 86 6 180
subst 7812 0 1 7370 7813
mp 7739 180 7814
intro 7815
mp 135 7808 7816
intro 7817
dne 7818
intro 7819
gen 7820
intro 7821
gen 7822
mp 7743 7756 7823
mp 150 7734 7824
intro 7825
imp 7700 83
= 6 136
imp 7828 83
all 7829
imp 7830 83
imp 7827 7831
imp 141 7832
all 7833
imp 7705 83
= 0 136
imp 7836 83
all 7837
imp 7838 83
imp 7835 7839
ind 141
mp 7705 180 7709
intro 7842
dne 7843
intro 7844
mp 7840 7841 7845
= 136 136
spec 7829 1 180
refl 136
law 7849
mp 7847 7848 7850
intro 7851
intro 7852
intro 7853
gen 7854
mp 7834 7846 7855
mp 142 7826 7856
intro 7857
= 112 17
imp 7859 83
all 7860
imp 7861 83
spec 124 5 180
= 7777 5
imp 7864 83
all 7865
imp 7866 83
imp 92 7867
imp 7781 7868
= 7782 17
imp 7870 83
all 7871
imp 7872 83
imp 92 7786
imp 7873 7874
all 7875
spec 109 6 180
spec 7876 1 7877
spec 7869 5 7878
mp 129 7879 180
spec 94 1 180
spec 93 5 7881
subst 7277 5 1 180 7325
mp 7367 7882 7883
mp 147 7880 7884
mp 7862 7863 7885
intro 7886
intro 7887
gen 7888
gen 7889
mp 133 7858 7890
intro 7891
nz 1
law 7893
= 7698 7564
+ 1 6
= 7896 7407
= 6 0
imp 7897 7898
+ 1 111
= 7900 13
= 111 5
imp 7901 7902
all 7903
spec 46 136 180
spec 7904 0 7905
spec 7899 5 7906
= 7717 1
+ 111 5
= 7909 1
= 1 7566
refl 7564
law 7912
subst 7911 7564 5 7570 7913
subst 7910 5 7564 7914 180
+ 51 13
= 1 7909
+ 7455 5
= 7918 1
+ 51 18
= 7920 166
spec 7558 1 7559
refl 337
law 7923
subst 7921 8 13 7922 7924
+ 7455 1
+ 51 25
= 7926 7927
spec 339 5 340
spec 7928 1 7929
subst 7919 337 7916 7925 7930
= 7909 13
refl 7
law 7933
subst 7932 6 335 7580 7934
subst 7910 336 7916 7931 7935
subst 7917 7 7916 7936 7934
+ 5 166
+ 17 335
= 7939 1
+ 17 166
= 7941 7927
+ 5 97
= 2976 7943
all 7944
spec 34 5 180
spec 7945 51 7946
spec 7942 1 7947
subst 7940 337 7916 7925 7948
= 7717 25
= 6 1
+ 1 51
spec 15 1 180
spec 14 51 7953
= 1 7557
= 7557 1
s 7407
= 7565 136
add0 1
law 7959
refl 7957
law 7961
subst 7958 7407 1 7960 7962
addS 1 0
law 7964
subst 7956 7957 136 7963 7965
refl 7952
law 7967
subst 7955 7952 136 7966 7968
subst 7951 7952 166 7954 7969
subst 7950 136 166 7970 7722
subst 7908 7938 7916 7949 7971
subst 7908 7916 7 7937 7972
subst 7908 7 7564 7915 7973
mp 7895 7907 7974
mp 7700 7894 7975
mp 83 180 7976
intro 7977
gen 7978
mp 122 180 7979
intro 7980
dne 7981
intro 7982
gen 7983
mp 125 7892 7984
intro 7985
= 7777 111
imp 7987 83
all 7988
imp 7989 83
spec 7988 1 180
+ 7411 5
= 7992 136
= 1 2974
refl 25
law 7995
subst 7994 25 5 180 7996
subst 7277 5 25 7997 7325
= 7992 1
+ 51 42
s 25
s 2974
= 1 8002
= 8002 1
+ 42 51
+ 5 96
+ 8006 51
= 8007 1
+ 1 7455
= 7938 337
spec 34 1 180
spec 33 51 8011
spec 8010 17 8012
+ 1 7561
+ 96 51
+ 5 8015
= 8016 8
= 97 7453
spec 15 17 180
spec 8018 51 8019
refl 8014
law 8021
subst 8017 7561 7455 8020 8022
+ 8006 1
= 8024 7943
spec 22 17 7464
spec 8025 51 8026
subst 8008 8014 8009 8023 8027
subst 8008 8009 8000 8013 8028
s 42
= 1 8007
+ 42 0
s 8032
+ 8006 0
s 8034
= 8035 136
add0 42
law 8037
refl 8033
law 8039
subst 8036 8032 42 8038 8040
addS 42 0
law 8042
subst 8008 8033 8030 8041 8043
refl 8005
law 8045
subst 8031 8005 8030 8044 8046
= 8002 136
spec 8018 1 8019
refl 8001
law 8050
subst 8048 25 42 8049 8051
subst 8004 8030 8005 8047 8052
subst 8004 8005 8000 8029 8053
subst 8003 8001 8000 8054 8051
+ 51 96
+ 8056 5
= 8057 1
+ 51 2974
= 8059 166
refl 7927
law 8061
subst 8060 25 42 8049 8062
+ 8056 1
+ 51 97
= 8064 8065
spec 339 17 340
spec 8066 1 8067
subst 8058 7927 8000 8063 8068
= 7992 13
= 7411 1
= 1 8015
= 8015 1
s 7373
= 8074 136
add0 17
law 8076
refl 7567
law 8078
subst 8075 7566 17 8077 8079
addS 17 0
law 8081
subst 8073 7567 111 8080 8082
refl 7561
law 8084
subst 8072 7561 111 8083 8085
subst 8071 7561 7455 8020 8086
refl 112
law 8088
subst 8070 111 7455 8087 8089
subst 7999 7926 8000 8069 8090
subst 7999 8000 8001 8055 8091
subst 7993 25 5 7998 8092
mp 113 7991 8093
intro 8094
mp 7990 180 8095
intro 8096
gen 8097
mp 91 180 8098
intro 8099
dne 8100
intro 8101
gen 8102
gen 8103
mp 119 7986 8104
intro 8105
= 983 96
imp 8107 83
all 8108
imp 8109 83
= 672 17
spec 8108 8 180
+ 205 18
= 8113 1
= 1 96
= 1 1519
refl 97
law 8117
subst 8116 97 17 180 8118
refl 17
law 8120
subst 8115 17 97 8119 8121
= 8113 13
= 1 525
= 1 3534
refl 1519
law 8126
subst 8125 1519 96 180 8127
refl 96
law 8129
subst 8124 96 1519 8128 8130
+ 1 3471
+ 3534 5
= 1 8133
= 8133 1
+ 3471 1
+ 3476 5
= 8137 1
+ 5 7479
spec 7945 1 7946
spec 32 525 8140
+ 17 1474
= 8142 25
spec 2174 1 2175
refl 674
law 8145
subst 8143 673 7479 8144 8146
+ 3476 1
= 8148 1190
spec 2978 525 2979
spec 8149 1 8150
subst 8138 674 8139 8147 8151
subst 8138 8139 8132 8141 8152
= 8133 13
refl 1520
law 8155
subst 8154 1519 3471 3537 8156
subst 8135 8136 8132 8153 8157
subst 8134 1520 8132 8158 8156
+ 525 13
+ 5 17
+ 205 8161
= 8162 1
+ 1 1519
+ 5 3534
= 8165 8
refl 8164
law 8167
subst 8166 1519 3471 3537 8168
spec 1196 1 1197
spec 985 5 8170
subst 8163 8164 8132 8169 8171
= 8113 983
refl 672
law 8174
subst 8173 8 13 7922 8175
subst 8114 8160 8132 8172 8176
subst 8114 8132 1520 8159 8177
subst 8123 1519 96 8131 8178
subst 8114 97 17 8122 8179
mp 8111 8112 8180
intro 8181
mp 8110 180 8182
intro 8183
gen 8184
mp 100 180 8185
intro 8186
dne 8187
mp 7295 180 8188
intro 8189
gen 8190
mp 100 180 8191
intro 8192
dne 8193
intro 8194
intro 8195
gen 8196
gen 8197
gen 8198
mp 110 8106 8199
intro 8200
= 7564 1
spec 90 0 180
= 7566 1
subst 8204 5 1 180 7570
mp 8202 8203 8205
intro 8206
intro 8207
gen 8208
gen 8209
mp 95 8201 8210
intro 8211
spec 84 1 180
spec 3 1 180
mp 3 8213 8214
intro 8215
gen 8216
mp 87 8212 8217
intro 8218
+ 96 17
* 8220 5
= 8221 1
* 1 18
* 5 8220
= 8224 1
+ 513 64
+ 7448 7384
= 8227 1
+ 70 64
+ 294 7384
+ 294 1
= 8230 8231
spec 66 1 180
spec 65 5 8233
refl 8229
law 8235
subst 8232 64 59 8234 8236
= 8227 7528
spec 65 17 8233
refl 8226
law 8240
subst 8238 513 70 8239 8241
subst 8228 8229 77 8237 8242
* 5 97
+ 7448 59
= 8244 8245
spec 73 17 7537
spec 8246 5 8247
subst 8225 8226 77 8243 8248
* 8220 1
* 1 8220
= 8250 8251
spec 66 18 180
spec 8252 1 8253
subst 8222 8223 77 8249 8254
gen 8255
gen 8256
gen 8257
mp 81 8219 8258
intro 8259
* 17 7698
+ 69 155
= 8261 8262
imp 72 8263
all 8264
* 5 7407
* 5 0
+ 59 8267
= 8266 8268
ind 72
* 17 7564
= 8271 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 8275 8276
* 17 0
= 1 8278
mul0 5
law 8280
refl 8267
law 8282
subst 8279 8267 0 8281 8283
refl 8274
law 8285
subst 8277 0 8267 8284 8286
= 1 8275
add0 59
law 8289
subst 8288 8274 59 8290 8286
subst 8273 8274 8268 8287 8291
= 8271 70
refl 8266
law 8294
subst 8293 7407 1 7960 8295
subst 8272 59 8268 8292 8296
mp 8269 8270 8297
* 96 7717
= 8299 1
* 17 9
* 96 7715
= 8302 1
+ 68 17
* 96 18
+ 8305 96
= 8306 1
+ 71 17
* 96 17
+ 8309 294
+ 8310 96
= 8311 1
+ 70 17
+ 69 8313
+ 294 96
+ 8309 8315
+ 8309 1
= 8316 8317
mulS 17 1
law 8319
subst 7319 155 8313 8320 7321
refl 8314
law 8322
subst 8318 8313 155 8321 8323
+ 8310 1
+ 8309 8231
= 8325 8326
* 525 96
+ 8328 5
+ 8329 1
+ 8328 8
= 8330 8331
all 8332
spec 23 69 180
spec 8333 70 8334
spec 8327 17 8335
subst 8312 8314 8262 8324 8336
= 8306 7453
refl 8304
law 8339
subst 8338 68 71 180 8340
subst 8307 8308 8262 8337 8341
mulS 17 8
law 8343
subst 8303 8304 8262 8342 8344
= 8299 295
refl 8261
law 8347
subst 8346 7698 9 7720 8348
subst 8300 8301 8262 8345 8349
intro 8350
gen 8351
mp 8265 8298 8352
gen 8353
gen 8354
mp 75 8260 8355
intro 8356
* 136 5
= 156 8358
imp 65 8359
all 8360
* 1 0
= 8362 48
ind 65
= 8267 1
* 0 5
= 1 8366
spec 49 1 180
refl 48
law 8369
subst 8367 48 0 8368 8370
mul0 1
law 8372
subst 8365 0 48 8371 8373
mp 8363 8364 8374
= 7427 1
+ 59 5
+ 69 17
= 8378 1
+ 64 5
* 6 17
= 1 8381
spec 62 1 180
spec 61 5 8383
refl 8358
law 8385
subst 8382 8358 8380 8384 8386
= 8378 42
refl 8377
law 8389
subst 8388 59 64 180 8390
subst 8379 8380 8358 8387 8391
mulS 5 1
law 8393
subst 8376 8377 8358 8392 8394
intro 8395
gen 8396
mp 8361 8375 8397
gen 8398
mp 67 8357 8399
intro 8400
* 6 136
+ 156 136
= 8402 8403
imp 61 8404
all 8405
* 136 0
+ 8362 0
= 8407 8408
ind 61
* 6 0
= 8411 1
+ 8267 0
= 1 8413
add0 8362
law 8415
refl 8408
law 8417
subst 8414 8408 8362 8416 8418
= 1 8267
refl 8362
law 8421
subst 8420 8362 0 8373 8422
subst 191 8362 8408 8419 8423
mul0 136
law 8425
subst 8412 0 8408 8424 8426
mp 8409 8410 8427
* 111 6
= 8429 1
+ 58 6
* 111 5
+ 8432 111
= 8433 1
+ 60 6
+ 69 5
+ 8436 111
= 8437 1
+ 60 5
s 8439
+ 8436 17
s 8441
= 8442 1
+ 8377 1
s 8444
+ 8378 5
s 8446
= 8447 1
+ 8377 136
+ 8378 6
= 8450 7896
= 1 7427
refl 156
law 8453
subst 8452 156 8377 8394 8454
refl 8449
law 8456
subst 8451 8377 156 8455 8457
= 1 8450
addS 8377 1
law 8460
subst 8459 8449 8445 8461 8457
subst 8448 8449 8403 8458 8462
= 8442 136
+ 8436 1
+ 8276 5
= 8465 8466
+ 8309 5
+ 8468 1
+ 8317 5
= 8469 8470
all 8471
spec 29 59 180
spec 8472 1 8473
spec 8467 5 8474
refl 8440
law 8476
subst 8464 8439 8444 8475 8477
subst 8443 8445 8403 8463 8478
addS 60 5
law 8480
subst 8438 8440 8403 8479 8481
= 8433 7900
refl 8431
law 8484
subst 8483 58 60 180 8485
subst 8434 8435 8403 8482 8486
mulS 6 1
law 8488
subst 8430 8431 8403 8487 8489
intro 8490
gen 8491
mp 8406 8428 8492
gen 8493
mp 63 8401 8494
intro 8495
* 51 136
= 8497 136
imp 56 8498
all 8499
* 51 0
= 8501 0
ind 56
mul0 51
law 8504
mp 8502 8503 8505
* 51 6
= 8507 1
+ 55 51
+ 436 51
= 8510 1
+ 55 0
s 8512
+ 436 0
s 8514
= 8515 1
s 55
s 436
= 8518 136
refl 8517
law 8520
subst 8519 55 1 180 8521
= 8515 136
add0 55
law 8524
refl 8513
law 8526
subst 8523 8512 55 8525 8527
subst 8516 8517 136 8522 8528
addS 55 0
law 8530
subst 8511 8513 136 8529 8531
mulS 51 1
law 8533
subst 8508 8509 136 8532 8534
intro 8535
gen 8536
mp 8500 8506 8537
mp 57 8496 8538
intro 8539
= 254 1
+ 8362 1
+ 8267 5
= 8543 1
= 8543 13
refl 8542
law 8546
subst 8545 8362 0 8373 8547
subst 8544 2 1 8214 8548
mulS 1 0
law 8550
subst 8541 8542 1 8549 8551
gen 8552
mp 54 8540 8553
intro 8554
* 0 136
= 8556 0
imp 49 8557
all 8558
* 0 0
= 8560 0
ind 49
mul0 0
law 8563
mp 8561 8562 8564
* 0 6
= 8566 1
+ 48 0
+ 8366 0
= 8569 1
add0 48
law 8571
subst 8570 48 0 180 8572
mulS 0 1
law 8574
subst 8567 8568 0 8573 8575
intro 8576
gen 8577
mp 8559 8565 8578
mp 50 8555 8579
intro 8580
= 97 25
imp 8582 7334
= 673 8
imp 8584 7343
all 8585
spec 40 17 180
spec 8586 5 8587
spec 8583 1 8588
= 2974 1
= 8006 1
spec 14 5 7953
subst 8591 13 8 8592 180
subst 8590 42 8 8593 8049
mp 36 8589 8594
intro 8595
gen 8596
gen 8597
gen 8598
mp 47 8581 8599
intro 8600
+ 17 136
= 8602 7698
imp 8603 37
imp 38 8604
all 8605
= 7564 7407
imp 8607 88
ind 38
= 17 1
subst 8204 7407 1 7960 180
subst 8610 7564 1 8611 7914
intro 8612
mp 8608 8609 8613
= 8001 9
inj 25 8
law 8616
+ 96 6
= 8618 1
subst 8619 7698 9 7720 180
= 1 8618
addS 17 1
law 8622
refl 8602
law 8624
subst 8621 8602 8001 8623 8625
subst 8004 8602 9 8620 8626
mp 8615 8617 8627
mp 36 180 8628
intro 8629
intro 8630
gen 8631
mp 8606 8614 8632
gen 8633
gen 8634
mp 41 8601 8635
intro 8636
+ 96 18
= 8638 1
+ 8220 5
= 8640 1
+ 8161 1
+ 17 96
+ 8643 1
= 8644 670
spec 2978 17 2979
spec 8645 1 8646
= 8640 13
spec 8018 5 8019
refl 19
law 8650
subst 8648 18 8161 8649 8651
subst 8641 8642 31 8647 8652
= 1 8640
+ 8220 1
= 8655 669
spec 1522 5 1523
spec 8656 1 8657
subst 8654 19 20 8658 8651
subst 8639 19 31 8653 8659
gen 8660
gen 8661
gen 8662
mp 35 8637 8663
intro 8664
+ 17 13
+ 2974 17
= 1 8667
spec 1522 1 1523
spec 2977 5 8669
refl 26
law 8671
subst 8668 26 8666 8670 8672
= 8638 97
refl 20
law 8675
subst 8674 8 13 7922 8676
subst 8639 8666 26 8673 8677
subst 8641 20 26 8678 8658
gen 8679
gen 8680
gen 8681
mp 30 8665 8682
intro 8683
+ 18 136
+ 17 7698
= 8685 8686
imp 21 8687
all 8688
+ 8 0
+ 5 7407
= 8690 8691
ind 21
+ 18 0
= 8694 1
= 18 25
= 1 7564
refl 7407
law 8698
subst 8697 7407 1 7960 8699
refl 8
law 8701
subst 8696 1 7407 8700 8702
add0 8
law 8704
subst 8695 8 8691 8703 8705
mp 8692 8693 8706
+ 8220 6
= 8708 1
s 19
s 8640
= 8711 1
s 20
s 8638
= 8714 1
+ 17 9
+ 96 7715
= 8717 97
refl 8716
law 8719
subst 8718 9 7698 7723 8720
= 1 8717
addS 17 8
law 8723
subst 8722 8716 8713 8724 8720
subst 8715 8716 8686 8721 8725
= 8711 136
refl 8710
law 8728
subst 8727 19 20 180 8729
subst 8712 8713 8686 8726 8730
addS 18 1
law 8732
subst 8709 8710 8686 8731 8733
intro 8734
gen 8735
mp 8689 8707 8736
gen 8737
gen 8738
mp 24 8684 8739
intro 8740
+ 136 5
= 7698 8742
imp 14 8743
all 8744
= 7407 2
ind 14
+ 0 5
= 1 8748
refl 2
law 8750
subst 8749 2 1 8214 8751
subst 8202 1 2 8752 7960
mp 8746 8747 8753
s 13
+ 6 17
= 1 8756
spec 11 1 180
spec 10 5 8758
refl 8742
law 8760
subst 8757 8742 8755 8759 8761
= 7715 136
refl 9
law 8764
subst 8763 8 13 180 8765
subst 7716 8755 8742 8762 8766
subst 7908 9 8742 8767 7720
intro 8768
gen 8769
mp 8745 8754 8770
gen 8771
mp 16 8741 8772
intro 8773
+ 6 136
s 7698
= 8775 8776
imp 10 8777
all 8778
+ 136 0
= 8780 7957
ind 10
+ 6 0
= 8783 1
subst 7828 1 7407 8700 7850
add0 136
law 8786
subst 8784 136 7957 8785 8787
mp 8781 8782 8788
+ 111 6
= 8790 1
s 7
s 7909
= 8793 1
s 9
s 7715
= 8796 136
refl 8795
law 8798
subst 8797 9 7698 7723 8799
= 8793 136
refl 8792
law 8802
subst 8801 7 9 180 8803
subst 8794 8795 8776 8800 8804
addS 6 1
law 8806
subst 8791 8792 8776 8805 8807
intro 8808
gen 8809
mp 8779 8789 8810
gen 8811
mp 12 8774 8812
intro 8813
+ 0 136
= 8815 136
imp 3 8816
all 8817
+ 0 0
= 8819 0
ind 3
add0 0
law 8822
mp 8820 8821 8823
+ 0 6
= 8825 1
s 2
s 8748
= 8828 136
refl 8827
law 8830
subst 8829 2 1 180 8831
addS 0 1
law 8833
subst 8826 8827 136 8832 8834
intro 8835
gen 8836
mp 8818 8824 8837
mp 4 8814 8838"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((((0 + ((Nat.succ 0) * n1)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = (((((0 + ((Nat.succ 0) * n5)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n6)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n7)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n8)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) → ((n1 = (n5 + n0)) → ((((Nat.succ (Nat.succ 0)) * n2) = (((Nat.succ (Nat.succ 0)) * n6) + n0)) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n7) + n0)) → (n4 = n8)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((((0 + ((Nat.succ 0) * n1)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = (((((0 + ((Nat.succ 0) * n5)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n6)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n7)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n8)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0))) → ((n1 = (n5 + n0)) → ((((Nat.succ (Nat.succ 0)) * n2) = (((Nat.succ (Nat.succ 0)) * n6) + n0)) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n7) + n0)) → (n4 = n8)))))))))))))) :=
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
