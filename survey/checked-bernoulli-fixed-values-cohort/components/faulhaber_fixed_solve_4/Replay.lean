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
v n9
* 1 2
+ 0 3
s 1
s 5
s 6
s 7
v n8
* 8 9
+ 4 10
s 8
s 12
s 13
s 14
s 15
v n7
* 16 17
+ 11 18
v n6
* 16 20
+ 19 21
v n5
* 8 23
+ 22 24
v n4
* 1 26
+ 0 27
v n3
* 8 29
+ 28 30
v n2
* 16 32
+ 31 33
v n1
* 16 35
+ 34 36
v n0
* 8 38
+ 37 39
v n10
* 8 41
+ 40 42
= 25 43
+ 26 41
= 2 45
* 5 9
* 5 29
+ 48 41
= 47 49
* 12 17
* 12 32
+ 52 41
= 51 53
= 20 35
s 16
s 56
s 57
s 58
s 59
s 60
s 61
s 62
s 63
s 64
s 65
s 66
s 67
s 68
s 69
s 70
s 71
s 72
s 73
s 74
* 75 23
+ 76 41
* 75 38
= 77 78
imp 55 79
imp 54 80
imp 50 81
imp 46 82
imp 44 83
all 84
all 85
all 86
all 87
all 88
all 89
all 90
all 91
all 92
all 93
all 94"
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
v n9
* 51 85
+ 0 86
s 51
s 88
s 89
s 90
v n8
* 91 92
+ 87 93
s 91
s 95
s 96
s 97
s 98
v n7
* 99 100
+ 94 101
v n6
* 99 103
+ 102 104
v n5
* 91 106
+ 105 107
v n4
* 51 109
+ 0 110
v n3
* 91 112
+ 111 113
* 99 17
+ 114 115
* 99 5
+ 116 117
* 91 1
+ 118 119
v n10
* 91 121
+ 120 122
= 108 123
+ 109 121
= 85 125
= 103 5
* 88 100
+ 92 128
+ 129 106
* 91 130
* 88 17
+ 112 132
+ 133 1
* 91 134
* 90 121
+ 135 136
= 131 137
imp 127 138
imp 126 139
imp 124 140
all 141
all 142
all 143
all 144
all 145
all 146
all 147
all 148
all 149
all 150
all 151
+ 112 17
+ 153 8
+ 112 25
+ 155 5
= 154 156
all 157
all 158
all 159
all 160
* 88 92
* 88 112
+ 163 121
= 162 164
* 95 100
* 95 17
+ 167 121
= 166 168
s 99
s 170
s 171
s 172
s 173
s 174
s 175
s 176
s 177
s 178
s 179
s 180
s 181
s 182
s 183
s 184
s 185
s 186
s 187
s 188
* 189 106
+ 190 121
* 189 1
= 191 192
imp 169 193
imp 165 194
imp 138 195
all 196
all 197
all 198
all 199
all 200
all 201
all 202
all 203
all 204
all 205
all 206
+ 85 162
+ 208 103
* 91 209
+ 109 163
+ 211 1
* 91 212
v n11
* 90 214
+ 213 215
= 210 216
* 88 85
* 88 109
+ 219 214
= 218 220
* 95 92
* 95 112
+ 223 214
= 222 224
* 189 103
+ 226 214
= 227 192
imp 225 228
imp 221 229
imp 217 230
+ 121 218
+ 232 100
* 91 233
+ 106 219
+ 235 1
* 91 236
v n12
* 90 238
+ 237 239
= 234 240
* 88 121
* 88 106
+ 243 238
= 242 244
* 95 85
* 95 109
+ 247 238
= 246 248
* 189 100
+ 250 238
= 251 192
imp 249 252
imp 245 253
imp 241 254
all 255
+ 214 242
+ 257 92
* 91 258
+ 103 132
+ 260 1
* 91 261
v n13
* 90 263
+ 262 264
= 259 265
* 88 214
* 88 103
+ 268 263
= 267 269
* 95 121
+ 167 263
= 271 272
* 189 92
+ 274 263
= 275 192
imp 273 276
imp 270 277
imp 266 278
all 279
all 280
+ 238 267
+ 282 85
* 91 283
v n14
* 90 285
+ 135 286
= 284 287
* 88 238
+ 163 285
= 289 290
* 95 214
+ 167 285
= 292 293
* 189 85
+ 295 285
= 296 192
imp 294 297
imp 291 298
imp 288 299
all 300
all 301
all 302
+ 263 289
+ 304 121
* 91 305
v n15
* 90 307
+ 135 308
= 306 309
* 88 263
+ 163 307
= 311 312
* 95 238
+ 167 307
= 314 315
* 189 121
+ 317 307
= 318 192
imp 316 319
imp 313 320
imp 310 321
all 322
all 323
all 324
all 325
+ 285 311
+ 327 106
* 91 328
v n16
* 90 330
+ 135 331
= 329 332
* 88 285
+ 163 330
= 334 335
* 95 263
+ 167 330
= 337 338
+ 190 330
= 340 192
imp 339 341
imp 336 342
imp 333 343
all 344
all 345
all 346
all 347
all 348
+ 307 334
+ 350 106
* 91 351
v n17
* 90 353
+ 135 354
= 352 355
* 88 307
+ 163 353
= 357 358
* 95 285
+ 167 353
= 360 361
+ 190 353
= 363 192
imp 362 364
imp 359 365
imp 356 366
all 367
all 368
all 369
all 370
all 371
all 372
+ 330 128
+ 374 106
* 91 375
v n18
* 90 377
+ 135 378
= 376 379
* 88 330
+ 163 377
= 381 382
+ 167 377
= 166 384
+ 190 377
= 386 192
imp 385 387
imp 383 388
imp 380 389
all 390
all 391
all 392
all 393
all 394
all 395
all 396
v n19
* 90 398
+ 135 399
= 131 400
+ 163 398
= 162 402
+ 167 398
= 166 404
+ 190 398
= 406 192
imp 405 407
imp 403 408
imp 401 409
all 410
all 411
all 412
all 413
all 414
all 415
all 416
all 417
v n20
* 90 419
+ 135 420
= 131 421
+ 163 419
= 162 423
+ 167 419
= 166 425
+ 190 419
= 427 192
imp 426 428
imp 424 429
imp 422 430
all 431
all 432
all 433
all 434
all 435
all 436
all 437
all 438
all 439
hyp
spec 206 121 441
spec 440 85 442
spec 418 92 443
spec 397 100 444
spec 373 103 445
spec 349 106 446
spec 326 109 447
spec 303 112 448
spec 281 17 449
spec 256 5 450
spec 231 1 451
mp 138 452 441
mp 165 453 441
mp 169 454 441
intro 455
* 51 121
+ 0 457
* 91 85
+ 458 459
* 99 92
+ 460 461
+ 462 101
* 91 103
+ 463 464
* 51 106
+ 0 466
* 91 109
+ 467 468
* 99 112
+ 469 470
+ 471 115
+ 472 119
* 91 214
+ 473 474
= 465 475
+ 106 214
= 121 477
= 100 17
imp 479 217
imp 478 480
imp 476 481
* 51 214
+ 0 483
+ 484 122
* 99 85
+ 485 486
+ 487 461
* 91 100
+ 488 489
* 51 103
+ 0 491
+ 492 107
* 99 109
+ 493 494
+ 495 117
+ 496 119
* 91 238
+ 497 498
= 490 499
+ 103 238
= 214 501
= 92 5
imp 503 241
imp 502 504
imp 500 505
all 506
* 51 238
+ 0 508
+ 509 474
* 99 121
+ 510 511
+ 512 486
+ 513 93
* 51 100
+ 0 515
+ 516 464
+ 517 115
+ 518 117
+ 519 119
* 91 263
+ 520 521
= 514 522
+ 100 263
= 238 524
= 85 5
imp 526 266
imp 525 527
imp 523 528
all 529
all 530
* 51 263
+ 0 532
+ 533 498
* 99 214
+ 534 535
+ 536 511
+ 537 459
* 51 92
+ 0 539
+ 540 113
+ 541 115
+ 542 117
+ 543 119
* 91 285
+ 544 545
= 538 546
+ 92 285
= 263 548
= 121 5
imp 550 288
imp 549 551
imp 547 552
all 553
all 554
all 555
* 51 285
+ 0 557
+ 558 521
* 99 238
+ 559 560
+ 561 535
+ 562 122
* 91 307
+ 120 564
= 563 565
+ 109 307
= 285 567
= 214 5
imp 569 310
imp 568 570
imp 566 571
all 572
all 573
all 574
all 575
* 51 307
+ 0 577
+ 578 545
* 99 263
+ 579 580
+ 581 560
+ 582 107
* 91 330
+ 120 584
= 583 585
+ 109 330
= 307 587
= 238 5
imp 589 333
imp 588 590
imp 586 591
all 592
all 593
all 594
all 595
all 596
* 51 330
+ 0 598
+ 599 564
* 99 285
+ 600 601
+ 602 104
+ 603 107
* 91 353
+ 120 605
= 604 606
+ 109 353
= 330 608
imp 127 356
imp 609 610
imp 607 611
all 612
all 613
all 614
all 615
all 616
all 617
* 51 353
+ 0 619
+ 620 584
+ 621 101
+ 622 104
+ 623 107
* 91 377
+ 120 625
= 624 626
+ 109 377
= 353 628
imp 127 380
imp 629 630
imp 627 631
all 632
all 633
all 634
all 635
all 636
all 637
all 638
* 51 377
+ 0 640
+ 641 93
+ 642 101
+ 643 104
+ 644 107
* 91 398
+ 120 646
= 645 647
+ 109 398
= 377 649
imp 127 401
imp 650 651
imp 648 652
all 653
all 654
all 655
all 656
all 657
all 658
all 659
all 660
* 91 419
+ 120 662
= 108 663
+ 109 419
= 85 665
imp 127 422
imp 666 667
imp 664 668
all 669
all 670
all 671
all 672
all 673
all 674
all 675
all 676
all 677
spec 151 121 441
spec 678 85 679
spec 661 92 680
spec 639 100 681
spec 618 103 682
spec 597 106 683
spec 576 109 684
spec 556 112 685
spec 531 17 686
spec 507 5 687
spec 482 1 688
mp 124 689 441
mp 126 690 441
mp 127 691 441
mp 138 456 692
intro 693
intro 694
intro 695
intro 696
intro 697
gen 698
gen 699
gen 700
gen 701
gen 702
gen 703
gen 704
gen 705
gen 706
gen 707
gen 708
intro 709
* 89 121
+ 223 711
= 222 712
* 171 100
* 171 17
+ 715 242
= 714 716
* 95 130
+ 223 715
+ 719 122
* 95 106
+ 720 721
= 718 722
* 91 722
* 95 1
+ 719 725
* 91 726
* 183 121
+ 727 728
= 724 729
* 91 719
+ 731 728
+ 732 191
+ 732 192
= 733 734
+ 1 227
* 189 5
+ 1 737
= 736 738
= 227 737
imp 739 740
+ 1 251
= 742 13
= 251 5
imp 743 744
all 745
spec 46 191 441
spec 746 192 747
spec 741 732 748
* 171 112
+ 247 750
* 91 751
* 183 214
+ 752 753
+ 754 227
= 755 1
+ 728 121
+ 731 757
+ 758 190
+ 753 214
+ 752 760
+ 761 226
= 762 1
* 184 121
+ 731 764
+ 765 190
* 184 214
+ 752 767
+ 768 226
= 769 1
+ 751 474
* 95 103
+ 771 772
* 91 773
= 774 1
* 95 5
+ 751 776
* 91 777
+ 778 753
= 779 1
+ 731 192
+ 781 728
+ 754 737
= 1 783
+ 754 1
+ 752 1
+ 786 753
= 785 787
* 171 109
+ 721 789
* 91 790
+ 791 5
+ 792 1
+ 791 1
+ 794 5
= 793 795
all 796
spec 29 731 441
spec 797 728 798
spec 788 192 799
refl 734
law 801
subst 784 734 782 800 802
+ 1 753
+ 752 737
+ 805 753
= 804 806
= 1 778
= 778 1
* 91 725
+ 731 810
= 786 805
* 91 776
= 1 813
= 813 1
* 91 95
* 816 1
* 816 5
= 818 61
= 816 1
+ 51 51
+ 51 821
+ 51 822
+ 51 823
+ 51 824
+ 51 825
+ 51 826
+ 51 827
+ 51 828
+ 51 829
+ 51 830
+ 51 831
+ 51 832
+ 51 833
+ 51 834
+ 51 835
+ 51 836
+ 51 837
+ 51 838
+ 51 839
+ 51 840
+ 51 841
+ 51 842
+ 51 843
+ 51 844
+ 51 845
+ 51 846
+ 51 847
+ 51 848
= 1 189
= 189 1
+ 848 51
= 852 1
+ 847 51
+ 51 854
+ 51 1
= 855 856
= 854 1
+ 846 51
+ 51 859
= 860 856
= 859 1
+ 845 51
+ 51 863
= 864 856
= 863 1
+ 844 51
+ 51 867
= 868 856
= 867 1
+ 843 51
+ 51 871
= 872 856
= 871 1
+ 842 51
+ 51 875
= 876 856
= 875 1
+ 841 51
+ 51 879
= 880 856
= 879 1
+ 840 51
+ 51 883
= 884 856
= 883 1
+ 839 51
+ 51 887
= 888 856
= 887 1
+ 838 51
+ 51 891
= 892 856
= 891 1
+ 837 51
+ 51 895
= 896 856
= 895 1
+ 836 51
+ 51 899
= 900 856
= 899 1
+ 835 51
+ 51 903
= 904 856
= 903 1
+ 834 51
+ 51 907
= 908 856
= 907 1
+ 833 51
+ 51 911
= 912 856
= 911 1
+ 832 51
+ 51 915
= 916 856
= 915 1
+ 831 51
+ 51 919
= 920 856
= 919 1
+ 830 51
+ 51 923
= 924 856
= 923 1
+ 829 51
+ 51 927
= 928 856
= 927 1
+ 828 51
+ 51 931
= 932 856
= 931 1
+ 827 51
+ 51 935
= 936 856
= 935 1
+ 826 51
+ 51 939
= 940 856
= 939 1
+ 825 51
+ 51 943
= 944 856
= 943 1
+ 824 51
+ 51 947
= 948 856
= 947 1
+ 823 51
+ 51 951
= 952 856
= 951 1
+ 822 51
+ 51 955
= 956 856
= 955 1
+ 821 51
+ 51 959
= 960 856
+ 821 1
+ 51 856
= 962 963
+ 51 5
+ 965 1
+ 51 8
= 966 967
all 968
spec 23 51 441
spec 969 51 970
spec 964 51 971
refl 960
law 973
subst 961 959 822 972 974
+ 822 1
+ 51 962
= 976 977
spec 969 821 970
spec 978 51 979
subst 958 960 823 975 980
refl 956
law 982
subst 957 955 823 981 983
+ 823 1
+ 51 976
= 985 986
spec 969 822 970
spec 987 51 988
subst 954 956 824 984 989
refl 952
law 991
subst 953 951 824 990 992
+ 824 1
+ 51 985
= 994 995
spec 969 823 970
spec 996 51 997
subst 950 952 825 993 998
refl 948
law 1000
subst 949 947 825 999 1001
+ 825 1
+ 51 994
= 1003 1004
spec 969 824 970
spec 1005 51 1006
subst 946 948 826 1002 1007
refl 944
law 1009
subst 945 943 826 1008 1010
+ 826 1
+ 51 1003
= 1012 1013
spec 969 825 970
spec 1014 51 1015
subst 942 944 827 1011 1016
refl 940
law 1018
subst 941 939 827 1017 1019
+ 827 1
+ 51 1012
= 1021 1022
spec 969 826 970
spec 1023 51 1024
subst 938 940 828 1020 1025
refl 936
law 1027
subst 937 935 828 1026 1028
+ 828 1
+ 51 1021
= 1030 1031
spec 969 827 970
spec 1032 51 1033
subst 934 936 829 1029 1034
refl 932
law 1036
subst 933 931 829 1035 1037
+ 829 1
+ 51 1030
= 1039 1040
spec 969 828 970
spec 1041 51 1042
subst 930 932 830 1038 1043
refl 928
law 1045
subst 929 927 830 1044 1046
+ 830 1
+ 51 1039
= 1048 1049
spec 969 829 970
spec 1050 51 1051
subst 926 928 831 1047 1052
refl 924
law 1054
subst 925 923 831 1053 1055
+ 831 1
+ 51 1048
= 1057 1058
spec 969 830 970
spec 1059 51 1060
subst 922 924 832 1056 1061
refl 920
law 1063
subst 921 919 832 1062 1064
+ 832 1
+ 51 1057
= 1066 1067
spec 969 831 970
spec 1068 51 1069
subst 918 920 833 1065 1070
refl 916
law 1072
subst 917 915 833 1071 1073
+ 833 1
+ 51 1066
= 1075 1076
spec 969 832 970
spec 1077 51 1078
subst 914 916 834 1074 1079
refl 912
law 1081
subst 913 911 834 1080 1082
+ 834 1
+ 51 1075
= 1084 1085
spec 969 833 970
spec 1086 51 1087
subst 910 912 835 1083 1088
refl 908
law 1090
subst 909 907 835 1089 1091
+ 835 1
+ 51 1084
= 1093 1094
spec 969 834 970
spec 1095 51 1096
subst 906 908 836 1092 1097
refl 904
law 1099
subst 905 903 836 1098 1100
+ 836 1
+ 51 1093
= 1102 1103
spec 969 835 970
spec 1104 51 1105
subst 902 904 837 1101 1106
refl 900
law 1108
subst 901 899 837 1107 1109
+ 837 1
+ 51 1102
= 1111 1112
spec 969 836 970
spec 1113 51 1114
subst 898 900 838 1110 1115
refl 896
law 1117
subst 897 895 838 1116 1118
+ 838 1
+ 51 1111
= 1120 1121
spec 969 837 970
spec 1122 51 1123
subst 894 896 839 1119 1124
refl 892
law 1126
subst 893 891 839 1125 1127
+ 839 1
+ 51 1120
= 1129 1130
spec 969 838 970
spec 1131 51 1132
subst 890 892 840 1128 1133
refl 888
law 1135
subst 889 887 840 1134 1136
+ 840 1
+ 51 1129
= 1138 1139
spec 969 839 970
spec 1140 51 1141
subst 886 888 841 1137 1142
refl 884
law 1144
subst 885 883 841 1143 1145
+ 841 1
+ 51 1138
= 1147 1148
spec 969 840 970
spec 1149 51 1150
subst 882 884 842 1146 1151
refl 880
law 1153
subst 881 879 842 1152 1154
+ 842 1
+ 51 1147
= 1156 1157
spec 969 841 970
spec 1158 51 1159
subst 878 880 843 1155 1160
refl 876
law 1162
subst 877 875 843 1161 1163
+ 843 1
+ 51 1156
= 1165 1166
spec 969 842 970
spec 1167 51 1168
subst 874 876 844 1164 1169
refl 872
law 1171
subst 873 871 844 1170 1172
+ 844 1
+ 51 1165
= 1174 1175
spec 969 843 970
spec 1176 51 1177
subst 870 872 845 1173 1178
refl 868
law 1180
subst 869 867 845 1179 1181
+ 845 1
+ 51 1174
= 1183 1184
spec 969 844 970
spec 1185 51 1186
subst 866 868 846 1182 1187
refl 864
law 1189
subst 865 863 846 1188 1190
+ 846 1
+ 51 1183
= 1192 1193
spec 969 845 970
spec 1194 51 1195
subst 862 864 847 1191 1196
refl 860
law 1198
subst 861 859 847 1197 1199
+ 847 1
+ 51 1192
= 1201 1202
spec 969 846 970
spec 1203 51 1204
subst 858 860 848 1200 1205
refl 855
law 1207
subst 857 854 848 1206 1208
+ 848 1
+ 51 1201
= 1210 1211
spec 969 847 970
spec 1212 51 1213
subst 853 855 849 1209 1214
s 848
= 1 852
+ 848 0
s 1218
s 1
= 1219 1220
add0 848
law 1222
refl 1219
law 1224
subst 1221 1218 848 1223 1225
addS 848 0
law 1227
subst 853 1219 1216 1226 1228
refl 852
law 1230
subst 1217 852 1216 1229 1231
= 189 1220
= 188 1
s 847
= 1 854
+ 847 0
s 1237
= 1238 1220
add0 847
law 1240
refl 1238
law 1242
subst 1239 1237 847 1241 1243
addS 847 0
law 1245
subst 858 1238 1235 1244 1246
refl 854
law 1248
subst 1236 854 1235 1247 1249
= 188 1220
= 187 1
s 846
= 1 859
+ 846 0
s 1255
= 1256 1220
add0 846
law 1258
refl 1256
law 1260
subst 1257 1255 846 1259 1261
addS 846 0
law 1263
subst 862 1256 1253 1262 1264
refl 859
law 1266
subst 1254 859 1253 1265 1267
= 187 1220
= 186 1
s 845
= 1 863
+ 845 0
s 1273
= 1274 1220
add0 845
law 1276
refl 1274
law 1278
subst 1275 1273 845 1277 1279
addS 845 0
law 1281
subst 866 1274 1271 1280 1282
refl 863
law 1284
subst 1272 863 1271 1283 1285
= 186 1220
= 185 1
s 844
= 1 867
+ 844 0
s 1291
= 1292 1220
add0 844
law 1294
refl 1292
law 1296
subst 1293 1291 844 1295 1297
addS 844 0
law 1299
subst 870 1292 1289 1298 1300
refl 867
law 1302
subst 1290 867 1289 1301 1303
= 185 1220
= 184 1
s 843
= 1 871
+ 843 0
s 1309
= 1310 1220
add0 843
law 1312
refl 1310
law 1314
subst 1311 1309 843 1313 1315
addS 843 0
law 1317
subst 874 1310 1307 1316 1318
refl 871
law 1320
subst 1308 871 1307 1319 1321
= 184 1220
= 183 1
s 842
= 1 875
+ 842 0
s 1327
= 1328 1220
add0 842
law 1330
refl 1328
law 1332
subst 1329 1327 842 1331 1333
addS 842 0
law 1335
subst 878 1328 1325 1334 1336
refl 875
law 1338
subst 1326 875 1325 1337 1339
= 183 1220
= 182 1
s 841
= 1 879
+ 841 0
s 1345
= 1346 1220
add0 841
law 1348
refl 1346
law 1350
subst 1347 1345 841 1349 1351
addS 841 0
law 1353
subst 882 1346 1343 1352 1354
refl 879
law 1356
subst 1344 879 1343 1355 1357
= 182 1220
= 181 1
s 840
= 1 883
+ 840 0
s 1363
= 1364 1220
add0 840
law 1366
refl 1364
law 1368
subst 1365 1363 840 1367 1369
addS 840 0
law 1371
subst 886 1364 1361 1370 1372
refl 883
law 1374
subst 1362 883 1361 1373 1375
= 181 1220
= 180 1
s 839
= 1 887
+ 839 0
s 1381
= 1382 1220
add0 839
law 1384
refl 1382
law 1386
subst 1383 1381 839 1385 1387
addS 839 0
law 1389
subst 890 1382 1379 1388 1390
refl 887
law 1392
subst 1380 887 1379 1391 1393
= 180 1220
= 179 1
s 838
= 1 891
+ 838 0
s 1399
= 1400 1220
add0 838
law 1402
refl 1400
law 1404
subst 1401 1399 838 1403 1405
addS 838 0
law 1407
subst 894 1400 1397 1406 1408
refl 891
law 1410
subst 1398 891 1397 1409 1411
= 179 1220
= 178 1
s 837
= 1 895
+ 837 0
s 1417
= 1418 1220
add0 837
law 1420
refl 1418
law 1422
subst 1419 1417 837 1421 1423
addS 837 0
law 1425
subst 898 1418 1415 1424 1426
refl 895
law 1428
subst 1416 895 1415 1427 1429
= 178 1220
= 177 1
s 836
= 1 899
+ 836 0
s 1435
= 1436 1220
add0 836
law 1438
refl 1436
law 1440
subst 1437 1435 836 1439 1441
addS 836 0
law 1443
subst 902 1436 1433 1442 1444
refl 899
law 1446
subst 1434 899 1433 1445 1447
= 177 1220
= 176 1
s 835
= 1 903
+ 835 0
s 1453
= 1454 1220
add0 835
law 1456
refl 1454
law 1458
subst 1455 1453 835 1457 1459
addS 835 0
law 1461
subst 906 1454 1451 1460 1462
refl 903
law 1464
subst 1452 903 1451 1463 1465
= 176 1220
= 175 1
s 834
= 1 907
+ 834 0
s 1471
= 1472 1220
add0 834
law 1474
refl 1472
law 1476
subst 1473 1471 834 1475 1477
addS 834 0
law 1479
subst 910 1472 1469 1478 1480
refl 907
law 1482
subst 1470 907 1469 1481 1483
= 175 1220
= 174 1
s 833
= 1 911
+ 833 0
s 1489
= 1490 1220
add0 833
law 1492
refl 1490
law 1494
subst 1491 1489 833 1493 1495
addS 833 0
law 1497
subst 914 1490 1487 1496 1498
refl 911
law 1500
subst 1488 911 1487 1499 1501
= 174 1220
= 173 1
s 832
= 1 915
+ 832 0
s 1507
= 1508 1220
add0 832
law 1510
refl 1508
law 1512
subst 1509 1507 832 1511 1513
addS 832 0
law 1515
subst 918 1508 1505 1514 1516
refl 915
law 1518
subst 1506 915 1505 1517 1519
= 173 1220
= 172 1
s 831
= 1 919
+ 831 0
s 1525
= 1526 1220
add0 831
law 1528
refl 1526
law 1530
subst 1527 1525 831 1529 1531
addS 831 0
law 1533
subst 922 1526 1523 1532 1534
refl 919
law 1536
subst 1524 919 1523 1535 1537
= 172 1220
= 171 1
s 830
= 1 923
+ 830 0
s 1543
= 1544 1220
add0 830
law 1546
refl 1544
law 1548
subst 1545 1543 830 1547 1549
addS 830 0
law 1551
subst 926 1544 1541 1550 1552
refl 923
law 1554
subst 1542 923 1541 1553 1555
= 171 1220
= 170 1
s 829
= 1 927
+ 829 0
s 1561
= 1562 1220
add0 829
law 1564
refl 1562
law 1566
subst 1563 1561 829 1565 1567
addS 829 0
law 1569
subst 930 1562 1559 1568 1570
refl 927
law 1572
subst 1560 927 1559 1571 1573
= 170 1220
= 99 1
s 828
= 1 931
+ 828 0
s 1579
= 1580 1220
add0 828
law 1582
refl 1580
law 1584
subst 1581 1579 828 1583 1585
addS 828 0
law 1587
subst 934 1580 1577 1586 1588
refl 931
law 1590
subst 1578 931 1577 1589 1591
= 99 1220
= 98 1
s 827
= 1 935
+ 827 0
s 1597
= 1598 1220
add0 827
law 1600
refl 1598
law 1602
subst 1599 1597 827 1601 1603
addS 827 0
law 1605
subst 938 1598 1595 1604 1606
refl 935
law 1608
subst 1596 935 1595 1607 1609
= 98 1220
= 97 1
s 826
= 1 939
+ 826 0
s 1615
= 1616 1220
add0 826
law 1618
refl 1616
law 1620
subst 1617 1615 826 1619 1621
addS 826 0
law 1623
subst 942 1616 1613 1622 1624
refl 939
law 1626
subst 1614 939 1613 1625 1627
= 97 1220
= 96 1
s 825
= 1 943
+ 825 0
s 1633
= 1634 1220
add0 825
law 1636
refl 1634
law 1638
subst 1635 1633 825 1637 1639
addS 825 0
law 1641
subst 946 1634 1631 1640 1642
refl 943
law 1644
subst 1632 943 1631 1643 1645
= 96 1220
= 95 1
s 824
= 1 947
+ 824 0
s 1651
= 1652 1220
add0 824
law 1654
refl 1652
law 1656
subst 1653 1651 824 1655 1657
addS 824 0
law 1659
subst 950 1652 1649 1658 1660
refl 947
law 1662
subst 1650 947 1649 1661 1663
= 95 1220
= 91 1
s 823
= 1 951
+ 823 0
s 1669
= 1670 1220
add0 823
law 1672
refl 1670
law 1674
subst 1671 1669 823 1673 1675
addS 823 0
law 1677
subst 954 1670 1667 1676 1678
refl 951
law 1680
subst 1668 951 1667 1679 1681
= 91 1220
= 90 1
s 822
= 1 955
+ 822 0
s 1687
= 1688 1220
add0 822
law 1690
refl 1688
law 1692
subst 1689 1687 822 1691 1693
addS 822 0
law 1695
subst 958 1688 1685 1694 1696
refl 955
law 1698
subst 1686 955 1685 1697 1699
= 90 1220
= 89 1
s 821
= 1 959
= 959 1
+ 821 0
s 1706
= 1707 1220
add0 821
law 1709
refl 1707
law 1711
subst 1708 1706 821 1710 1712
addS 821 0
law 1714
subst 1705 1707 1703 1713 1715
refl 959
law 1717
subst 1704 959 1703 1716 1718
= 89 1220
= 1 821
= 821 1
+ 51 0
s 1723
= 1724 1220
add0 51
law 1726
refl 1724
law 1728
subst 1725 1723 51 1727 1729
addS 51 0
law 1731
subst 1722 1724 88 1730 1732
refl 821
law 1734
subst 1721 821 88 1733 1735
refl 89
law 1737
subst 1720 88 821 1736 1738
subst 1702 1703 959 1719 1739
subst 1702 959 822 972 1740
refl 90
law 1742
subst 1701 89 822 1741 1743
subst 1684 1685 955 1700 1744
subst 1684 955 823 981 1745
refl 91
law 1747
subst 1683 90 823 1746 1748
subst 1666 1667 951 1682 1749
subst 1666 951 824 990 1750
refl 95
law 1752
subst 1665 91 824 1751 1753
subst 1648 1649 947 1664 1754
subst 1648 947 825 999 1755
refl 96
law 1757
subst 1647 95 825 1756 1758
subst 1630 1631 943 1646 1759
subst 1630 943 826 1008 1760
refl 97
law 1762
subst 1629 96 826 1761 1763
subst 1612 1613 939 1628 1764
subst 1612 939 827 1017 1765
refl 98
law 1767
subst 1611 97 827 1766 1768
subst 1594 1595 935 1610 1769
subst 1594 935 828 1026 1770
refl 99
law 1772
subst 1593 98 828 1771 1773
subst 1576 1577 931 1592 1774
subst 1576 931 829 1035 1775
refl 170
law 1777
subst 1575 99 829 1776 1778
subst 1558 1559 927 1574 1779
subst 1558 927 830 1044 1780
refl 171
law 1782
subst 1557 170 830 1781 1783
subst 1540 1541 923 1556 1784
subst 1540 923 831 1053 1785
refl 172
law 1787
subst 1539 171 831 1786 1788
subst 1522 1523 919 1538 1789
subst 1522 919 832 1062 1790
refl 173
law 1792
subst 1521 172 832 1791 1793
subst 1504 1505 915 1520 1794
subst 1504 915 833 1071 1795
refl 174
law 1797
subst 1503 173 833 1796 1798
subst 1486 1487 911 1502 1799
subst 1486 911 834 1080 1800
refl 175
law 1802
subst 1485 174 834 1801 1803
subst 1468 1469 907 1484 1804
subst 1468 907 835 1089 1805
refl 176
law 1807
subst 1467 175 835 1806 1808
subst 1450 1451 903 1466 1809
subst 1450 903 836 1098 1810
refl 177
law 1812
subst 1449 176 836 1811 1813
subst 1432 1433 899 1448 1814
subst 1432 899 837 1107 1815
refl 178
law 1817
subst 1431 177 837 1816 1818
subst 1414 1415 895 1430 1819
subst 1414 895 838 1116 1820
refl 179
law 1822
subst 1413 178 838 1821 1823
subst 1396 1397 891 1412 1824
subst 1396 891 839 1125 1825
refl 180
law 1827
subst 1395 179 839 1826 1828
subst 1378 1379 887 1394 1829
subst 1378 887 840 1134 1830
refl 181
law 1832
subst 1377 180 840 1831 1833
subst 1360 1361 883 1376 1834
subst 1360 883 841 1143 1835
refl 182
law 1837
subst 1359 181 841 1836 1838
subst 1342 1343 879 1358 1839
subst 1342 879 842 1152 1840
refl 183
law 1842
subst 1341 182 842 1841 1843
subst 1324 1325 875 1340 1844
subst 1324 875 843 1161 1845
refl 184
law 1847
subst 1323 183 843 1846 1848
subst 1306 1307 871 1322 1849
subst 1306 871 844 1170 1850
refl 185
law 1852
subst 1305 184 844 1851 1853
subst 1288 1289 867 1304 1854
subst 1288 867 845 1179 1855
refl 186
law 1857
subst 1287 185 845 1856 1858
subst 1270 1271 863 1286 1859
subst 1270 863 846 1188 1860
refl 187
law 1862
subst 1269 186 846 1861 1863
subst 1252 1253 859 1268 1864
subst 1252 859 847 1197 1865
refl 188
law 1867
subst 1251 187 847 1866 1868
subst 1234 1235 854 1250 1869
subst 1234 854 848 1206 1870
refl 189
law 1872
subst 1233 188 848 1871 1873
subst 851 1216 852 1232 1874
subst 851 852 849 1215 1875
subst 850 189 849 1876 1873
* 824 825
= 1878 1
+ 825 843
= 1880 1
+ 824 843
+ 51 1882
= 1883 856
= 1882 1
+ 823 843
+ 51 1886
= 1887 856
= 1886 1
+ 822 843
+ 51 1890
= 1891 856
= 1890 1
+ 821 843
+ 51 1894
= 1895 856
spec 964 843 971
refl 1895
law 1898
subst 1896 1894 845 1897 1899
spec 978 843 979
subst 1893 1895 846 1900 1901
refl 1891
law 1903
subst 1892 1890 846 1902 1904
spec 987 843 988
subst 1889 1891 847 1905 1906
refl 1887
law 1908
subst 1888 1886 847 1907 1909
spec 996 843 997
subst 1885 1887 848 1910 1911
refl 1883
law 1913
subst 1884 1882 848 1912 1914
spec 1005 843 1006
subst 1881 1883 849 1915 1916
* 51 825
* 823 825
+ 1918 1919
= 1920 1
+ 825 1919
= 1922 1003
= 1919 1
+ 825 837
= 1925 1
+ 824 837
+ 51 1927
= 1928 856
= 1927 1
+ 823 837
+ 51 1931
= 1932 856
= 1931 1
+ 822 837
+ 51 1935
= 1936 856
= 1935 1
+ 821 837
+ 51 1939
= 1940 856
spec 964 837 971
refl 1940
law 1943
subst 1941 1939 839 1942 1944
spec 978 837 979
subst 1938 1940 840 1945 1946
refl 1936
law 1948
subst 1937 1935 840 1947 1949
spec 987 837 988
subst 1934 1936 841 1950 1951
refl 1932
law 1953
subst 1933 1931 841 1952 1954
spec 996 837 997
subst 1930 1932 842 1955 1956
refl 1928
law 1958
subst 1929 1927 842 1957 1959
spec 1005 837 1006
subst 1926 1928 843 1960 1961
* 822 825
+ 1918 1963
= 1964 1
+ 825 1963
= 1966 1003
= 1963 1
+ 825 831
= 1969 1
+ 824 831
+ 51 1971
= 1972 856
= 1971 1
+ 823 831
+ 51 1975
= 1976 856
= 1975 1
+ 822 831
+ 51 1979
= 1980 856
= 1979 1
+ 821 831
+ 51 1983
= 1984 856
spec 964 831 971
refl 1984
law 1987
subst 1985 1983 833 1986 1988
spec 978 831 979
subst 1982 1984 834 1989 1990
refl 1980
law 1992
subst 1981 1979 834 1991 1993
spec 987 831 988
subst 1978 1980 835 1994 1995
refl 1976
law 1997
subst 1977 1975 835 1996 1998
spec 996 831 997
subst 1974 1976 836 1999 2000
refl 1972
law 2002
subst 1973 1971 836 2001 2003
spec 1005 831 1006
subst 1970 1972 837 2004 2005
* 821 825
+ 1918 2007
= 2008 1
+ 825 2007
= 2010 1003
= 2007 1
+ 825 825
= 2013 1
+ 824 825
+ 51 2015
= 2016 856
= 2015 1
+ 823 825
+ 51 2019
= 2020 856
= 2019 1
+ 822 825
+ 51 2023
= 2024 856
= 2023 1
+ 821 825
+ 51 2027
= 2028 856
spec 964 825 971
refl 2028
law 2031
subst 2029 2027 827 2030 2032
spec 978 825 979
subst 2026 2028 828 2033 2034
refl 2024
law 2036
subst 2025 2023 828 2035 2037
spec 987 825 988
subst 2022 2024 829 2038 2039
refl 2020
law 2041
subst 2021 2019 829 2040 2042
spec 996 825 997
subst 2018 2020 830 2043 2044
refl 2016
law 2046
subst 2017 2015 830 2045 2047
spec 1005 825 1006
subst 2014 2016 831 2048 2049
+ 1918 1918
= 2051 1
+ 825 1918
= 2053 1003
= 1918 1
* 51 51
* 51 824
+ 2056 2057
= 2058 1
+ 51 2057
= 2060 856
= 2057 1
* 51 823
+ 2056 2063
= 2064 1
+ 51 2063
= 2066 856
= 2063 1
* 51 822
+ 2056 2069
= 2070 1
+ 51 2069
= 2072 856
= 2069 1
* 51 821
+ 2056 2075
= 2076 1
+ 51 2075
= 2078 856
= 2075 1
+ 2056 2056
= 2081 1
+ 51 2056
= 2083 856
spec 53 51 441
refl 2083
law 2086
subst 2084 2056 51 2085 2087
+ 1 2056
= 2081 2089
refl 2081
law 2091
subst 2090 2056 51 2085 2092
subst 2082 2083 821 2088 2093
* 51 856
+ 2056 52
= 2095 2096
* 51 8
* 51 5
+ 2099 52
= 2098 2100
all 2101
spec 71 51 441
spec 2102 51 2103
spec 2097 51 2104
subst 2080 2081 821 2094 2105
refl 2078
law 2107
subst 2079 2075 821 2106 2108
+ 1 2075
= 2076 2110
refl 2076
law 2112
subst 2111 2056 51 2085 2113
subst 2077 2078 822 2109 2114
spec 2097 821 2104
subst 2074 2076 822 2115 2116
refl 2072
law 2118
subst 2073 2069 822 2117 2119
+ 1 2069
= 2070 2121
refl 2070
law 2123
subst 2122 2056 51 2085 2124
subst 2071 2072 823 2120 2125
spec 2097 822 2104
subst 2068 2070 823 2126 2127
refl 2066
law 2129
subst 2067 2063 823 2128 2130
+ 1 2063
= 2064 2132
refl 2064
law 2134
subst 2133 2056 51 2085 2135
subst 2065 2066 824 2131 2136
spec 2097 823 2104
subst 2062 2064 824 2137 2138
refl 2060
law 2140
subst 2061 2057 824 2139 2141
+ 1 2057
= 2058 2143
refl 2058
law 2145
subst 2144 2056 51 2085 2146
subst 2059 2060 825 2142 2147
spec 2097 824 2104
subst 2055 2058 825 2148 2149
refl 2053
law 2151
subst 2054 1918 825 2150 2152
+ 1 1918
= 2051 2154
refl 2051
law 2156
subst 2155 1918 825 2150 2157
subst 2052 2053 2013 2153 2158
* 821 1
+ 52 52
= 2160 2161
* 965 1
+ 52 56
= 2163 2164
all 2165
spec 77 51 441
spec 2166 51 2167
spec 2162 825 2168
subst 2012 2051 2013 2159 2169
subst 2012 2013 831 2050 2170
refl 2010
law 2172
subst 2011 2007 831 2171 2173
+ 1 2007
= 2008 2175
refl 2008
law 2177
subst 2176 1918 825 2150 2178
subst 2009 2010 1969 2174 2179
* 822 1
+ 52 2160
= 2181 2182
spec 2166 821 2167
spec 2183 825 2184
subst 1968 2008 1969 2180 2185
subst 1968 1969 837 2006 2186
refl 1966
law 2188
subst 1967 1963 837 2187 2189
+ 1 1963
= 1964 2191
refl 1964
law 2193
subst 2192 1918 825 2150 2194
subst 1965 1966 1925 2190 2195
* 823 1
+ 52 2181
= 2197 2198
spec 2166 822 2167
spec 2199 825 2200
subst 1924 1964 1925 2196 2201
subst 1924 1925 843 1962 2202
refl 1922
law 2204
subst 1923 1919 843 2203 2205
+ 1 1919
= 1920 2207
refl 1920
law 2209
subst 2208 1918 825 2150 2210
subst 1921 1922 1880 2206 2211
* 824 1
+ 52 2197
= 2213 2214
spec 2166 823 2167
spec 2215 825 2216
subst 1879 1920 1880 2212 2217
subst 1879 1880 849 1917 2218
* 824 95
= 2220 2213
refl 2220
law 2222
subst 2221 95 825 1756 2223
* 1 95
= 816 2225
refl 816
law 2227
subst 2226 91 824 1751 2228
subst 820 2220 1878 2224 2229
subst 820 1878 849 2219 2230
subst 820 849 189 1877 2231
refl 817
law 2233
subst 819 816 189 2232 2234
= 1 818
= 817 810
* 91 5
* 2238 1
* 91 56
= 2239 2240
all 2241
spec 83 91 441
spec 2242 95 2243
spec 2237 1 2244
subst 2236 817 810 2245 2234
subst 815 817 192 2235 2246
refl 810
law 2248
subst 814 810 192 2247 2249
refl 781
law 2251
subst 812 192 810 2250 2252
+ 751 1
* 91 2254
+ 752 119
= 2255 2256
* 91 8
+ 2238 119
= 2258 2259
all 2260
spec 71 91 441
spec 2261 719 2262
spec 2257 725 2263
subst 809 811 781 2253 2264
refl 727
law 2266
subst 808 727 781 2265 2267
refl 782
law 2269
subst 807 781 727 2268 2270
subst 780 782 734 803 2271
subst 775 729 734 2272 441
= 1 774
* 91 720
* 91 721
+ 2275 2276
* 91 772
+ 1 2278
= 2279 769
* 91 122
+ 731 2281
* 91 771
= 1 2283
spec 2257 122 2263
refl 2275
law 2286
subst 2284 2275 2282 2285 2287
+ 786 2278
= 2289 769
* 91 474
= 1 2291
= 2291 1
* 91 91
* 2294 121
* 2294 214
* 1 214
= 2296 2297
= 2294 1
= 1 184
subst 2300 184 844 1851 1848
* 824 824
= 2302 1
+ 824 839
= 2304 1
+ 823 839
+ 51 2306
= 2307 856
= 2306 1
+ 822 839
+ 51 2310
= 2311 856
= 2310 1
+ 821 839
+ 51 2314
= 2315 856
spec 964 839 971
refl 2315
law 2318
subst 2316 2314 841 2317 2319
spec 978 839 979
subst 2313 2315 842 2320 2321
refl 2311
law 2323
subst 2312 2310 842 2322 2324
spec 987 839 988
subst 2309 2311 843 2325 2326
refl 2307
law 2328
subst 2308 2306 843 2327 2329
spec 996 839 997
subst 2305 2307 844 2330 2331
* 823 824
+ 2057 2333
= 2334 1
+ 824 2333
= 2336 994
= 2333 1
+ 824 834
= 2339 1
+ 823 834
+ 51 2341
= 2342 856
= 2341 1
+ 822 834
+ 51 2345
= 2346 856
= 2345 1
+ 821 834
+ 51 2349
= 2350 856
spec 964 834 971
refl 2350
law 2353
subst 2351 2349 836 2352 2354
spec 978 834 979
subst 2348 2350 837 2355 2356
refl 2346
law 2358
subst 2347 2345 837 2357 2359
spec 987 834 988
subst 2344 2346 838 2360 2361
refl 2342
law 2363
subst 2343 2341 838 2362 2364
spec 996 834 997
subst 2340 2342 839 2365 2366
* 822 824
+ 2057 2368
= 2369 1
+ 824 2368
= 2371 994
= 2368 1
+ 824 829
= 2374 1
+ 823 829
+ 51 2376
= 2377 856
= 2376 1
+ 822 829
+ 51 2380
= 2381 856
= 2380 1
+ 821 829
+ 51 2384
= 2385 856
spec 964 829 971
refl 2385
law 2388
subst 2386 2384 831 2387 2389
spec 978 829 979
subst 2383 2385 832 2390 2391
refl 2381
law 2393
subst 2382 2380 832 2392 2394
spec 987 829 988
subst 2379 2381 833 2395 2396
refl 2377
law 2398
subst 2378 2376 833 2397 2399
spec 996 829 997
subst 2375 2377 834 2400 2401
* 821 824
+ 2057 2403
= 2404 1
+ 824 2403
= 2406 994
= 2403 1
+ 824 824
= 2409 1
+ 823 824
+ 51 2411
= 2412 856
= 2411 1
+ 822 824
+ 51 2415
= 2416 856
= 2415 1
+ 821 824
+ 51 2419
= 2420 856
spec 964 824 971
refl 2420
law 2423
subst 2421 2419 826 2422 2424
spec 978 824 979
subst 2418 2420 827 2425 2426
refl 2416
law 2428
subst 2417 2415 827 2427 2429
spec 987 824 988
subst 2414 2416 828 2430 2431
refl 2412
law 2433
subst 2413 2411 828 2432 2434
spec 996 824 997
subst 2410 2412 829 2435 2436
+ 2057 2057
= 2438 1
+ 824 2057
= 2440 994
refl 2440
law 2442
subst 2441 2057 824 2139 2443
= 2438 2143
refl 2438
law 2446
subst 2445 2057 824 2139 2447
subst 2439 2440 2409 2444 2448
spec 2162 824 2168
subst 2408 2438 2409 2449 2450
subst 2408 2409 829 2437 2451
refl 2406
law 2453
subst 2407 2403 829 2452 2454
+ 1 2403
= 2404 2456
refl 2404
law 2458
subst 2457 2057 824 2139 2459
subst 2405 2406 2374 2455 2460
spec 2183 824 2184
subst 2373 2404 2374 2461 2462
subst 2373 2374 834 2402 2463
refl 2371
law 2465
subst 2372 2368 834 2464 2466
+ 1 2368
= 2369 2468
refl 2369
law 2470
subst 2469 2057 824 2139 2471
subst 2370 2371 2339 2467 2472
spec 2199 824 2200
subst 2338 2369 2339 2473 2474
subst 2338 2339 839 2367 2475
refl 2336
law 2477
subst 2337 2333 839 2476 2478
+ 1 2333
= 2334 2480
refl 2334
law 2482
subst 2481 2057 824 2139 2483
subst 2335 2336 2304 2479 2484
spec 2215 824 2216
subst 2303 2334 2304 2485 2486
subst 2303 2304 844 2332 2487
* 824 91
= 2489 2213
refl 2489
law 2491
subst 2490 91 824 1751 2492
* 1 91
= 2294 2494
refl 2294
law 2496
subst 2495 91 824 1751 2497
subst 2299 2489 2302 2493 2498
subst 2299 2302 844 2488 2499
subst 2299 844 184 2301 2500
refl 2295
law 2502
subst 2298 2294 184 2501 2503
= 1 2296
* 2294 1
* 91 119
= 2506 2507
spec 2242 91 2243
spec 2508 121 2509
subst 2505 2295 2281 2510 2503
subst 2293 2295 764 2504 2511
refl 2281
law 2513
subst 2292 2281 764 2512 2514
+ 768 1
= 2516 769
= 1 2278
= 2278 1
* 816 106
* 816 103
* 1 103
= 2521 2522
refl 2520
law 2524
subst 2523 816 189 2232 2525
= 1 2521
spec 2237 106 2244
subst 2527 2520 2276 2528 2525
subst 2519 2520 190 2526 2529
refl 2276
law 2531
subst 2518 2276 190 2530 2532
refl 766
law 2534
subst 2517 190 2276 2533 2535
subst 2290 764 2281 2515 2536
subst 2280 2282 2275 2288 2537
+ 771 1
* 91 2539
+ 2283 119
= 2540 2541
spec 2261 720 2262
spec 2542 721 2543
subst 775 2277 766 2538 2544
refl 724
law 2546
subst 2274 724 766 2545 2547
subst 770 724 734 2273 2548
+ 786 226
= 2550 769
= 1 760
= 1 767
= 767 1
+ 183 51
* 2555 121
* 2555 214
= 2557 1
+ 728 457
+ 753 1
= 2560 760
= 1 483
spec 53 121 441
refl 457
law 2564
subst 2562 457 121 2563 2565
refl 757
law 2567
subst 2561 121 457 2566 2568
* 2555 1
* 183 1
+ 2571 52
= 2570 2572
+ 183 5
* 2574 1
+ 2571 56
= 2575 2576
all 2577
spec 77 183 441
spec 2578 51 2579
spec 2573 121 2580
subst 2558 2559 757 2569 2581
= 767 2297
= 1 2555
= 2555 1
+ 1 51
= 2555 2586
refl 2555
law 2588
subst 2587 183 843 1846 2589
subst 2585 871 844 1170 2590
subst 2584 2555 844 2591 2589
subst 1306 844 2555 2592 1851
refl 764
law 2594
subst 2583 184 2555 2593 2595
subst 2554 2556 757 2582 2596
subst 2553 764 757 2597 2595
subst 2552 757 764 2598 2568
subst 2551 764 757 2599 2535
subst 763 766 734 2549 2600
+ 226 1
+ 754 2602
+ 752 2560
+ 2604 226
= 2603 2605
* 183 238
+ 791 2607
+ 2608 8
+ 2607 1
+ 791 2610
+ 2611 5
= 2609 2612
all 2613
* 171 106
+ 772 2615
* 91 2616
+ 2617 17
+ 2618 8
+ 2617 25
+ 2620 5
= 2619 2621
all 2622
all 2623
spec 160 731 441
spec 2624 728 2625
spec 2614 190 2626
spec 2606 121 2627
subst 756 759 734 2601 2628
mp 735 749 2629
intro 2630
* 91 718
* 95 209
* 91 2633
= 2634 1
* 95 131
* 95 210
= 2637 1
* 95 137
+ 211 5
* 91 2640
+ 2641 215
* 95 2642
= 2643 1
* 95 135
* 95 136
+ 2645 2646
* 95 215
+ 1 2648
= 2649 779
* 95 134
* 91 2651
* 95 2641
= 1 2653
= 2653 1
* 95 91
* 2656 134
* 2656 2640
= 2658 1
* 816 134
spec 2237 134 2244
* 1 2640
= 2658 2662
= 725 2225
spec 63 95 441
spec 2664 91 2665
refl 2657
law 2667
subst 2663 2656 816 2666 2668
subst 2659 2660 2652 2661 2669
= 1 2658
* 2656 1
* 95 119
= 2672 2673
* 776 1
* 95 56
= 2675 2676
all 2677
spec 83 95 441
spec 2678 91 2679
spec 2674 134 2680
subst 2671 2657 2645 2681 2668
subst 2655 2657 2652 2670 2682
refl 2645
law 2684
subst 2654 2645 2652 2683 2685
+ 119 2648
= 2687 779
* 95 2640
= 1 2689
= 2689 1
+ 112 112
+ 112 2692
+ 112 2693
+ 112 2694
+ 112 2695
+ 17 2696
+ 17 2697
+ 17 2698
+ 17 2699
+ 17 2700
+ 17 2701
+ 17 2702
+ 17 2703
+ 17 2704
+ 17 2705
+ 17 2706
+ 17 2707
+ 1 2708
+ 1 2709
+ 1 2710
+ 1 2711
+ 1 2712
+ 1 2713
= 1 777
= 777 1
+ 1 1
+ 1 2717
+ 1 2718
+ 1 2719
+ 1 2720
+ 2708 2721
+ 109 109
+ 109 2723
+ 109 2724
+ 109 2725
+ 109 2726
+ 112 2727
+ 112 2728
+ 112 2729
+ 112 2730
+ 112 2731
+ 112 2732
+ 112 2733
+ 112 2734
+ 112 2735
+ 112 2736
+ 112 2737
+ 112 2738
+ 5 5
+ 5 2740
+ 5 2741
+ 5 2742
+ 5 2743
+ 2739 2744
= 2745 1
+ 1 2707
+ 1 2747
+ 1 2748
+ 1 2749
+ 1 2750
+ 1 2751
+ 17 2752
+ 5 2738
+ 5 2754
+ 5 2755
+ 5 2756
+ 5 2757
+ 5 2758
+ 112 2759
= 2760 1
+ 17 2751
+ 1 2762
+ 112 2758
+ 5 2764
= 2765 8
= 2764 1
+ 17 2750
+ 1 2768
+ 112 2757
+ 5 2770
= 2771 8
= 2770 1
+ 17 2749
+ 1 2774
+ 112 2756
+ 5 2776
= 2777 8
= 2776 1
+ 17 2748
+ 1 2780
+ 112 2755
+ 5 2782
= 2783 8
= 2782 1
+ 17 2747
+ 1 2786
+ 112 2754
+ 5 2788
= 2789 8
+ 112 8
+ 112 1
+ 5 2792
= 2791 2793
+ 109 8
+ 109 1
+ 5 2796
= 2795 2797
all 2798
spec 34 17 441
spec 2799 1 2800
spec 2794 2707 2801
refl 2787
law 2803
subst 2790 2786 2709 2802 2804
spec 2794 2747 2801
subst 2785 2787 2710 2805 2806
refl 2781
law 2808
subst 2784 2780 2710 2807 2809
spec 2794 2748 2801
subst 2779 2781 2711 2810 2811
refl 2775
law 2813
subst 2778 2774 2711 2812 2814
spec 2794 2749 2801
subst 2773 2775 2712 2815 2816
refl 2769
law 2818
subst 2772 2768 2712 2817 2819
spec 2794 2750 2801
subst 2767 2769 2713 2820 2821
refl 2763
law 2823
subst 2766 2762 2713 2822 2824
spec 2794 2751 2801
subst 2761 2763 2714 2825 2826
+ 2707 2721
+ 17 2828
+ 2738 2744
+ 112 2830
= 2831 2792
= 2830 1
+ 1 2706
+ 1 2834
+ 1 2835
+ 1 2836
+ 1 2837
+ 1 2838
+ 17 2839
+ 5 2737
+ 5 2841
+ 5 2842
+ 5 2843
+ 5 2844
+ 5 2845
+ 112 2846
= 2847 1
+ 17 2838
+ 1 2849
+ 112 2845
+ 5 2851
= 2852 8
= 2851 1
+ 17 2837
+ 1 2855
+ 112 2844
+ 5 2857
= 2858 8
= 2857 1
+ 17 2836
+ 1 2861
+ 112 2843
+ 5 2863
= 2864 8
= 2863 1
+ 17 2835
+ 1 2867
+ 112 2842
+ 5 2869
= 2870 8
= 2869 1
+ 17 2834
+ 1 2873
+ 112 2841
+ 5 2875
= 2876 8
spec 2794 2706 2801
refl 2874
law 2879
subst 2877 2873 2747 2878 2880
spec 2794 2834 2801
subst 2872 2874 2748 2881 2882
refl 2868
law 2884
subst 2871 2867 2748 2883 2885
spec 2794 2835 2801
subst 2866 2868 2749 2886 2887
refl 2862
law 2889
subst 2865 2861 2749 2888 2890
spec 2794 2836 2801
subst 2860 2862 2750 2891 2892
refl 2856
law 2894
subst 2859 2855 2750 2893 2895
spec 2794 2837 2801
subst 2854 2856 2751 2896 2897
refl 2850
law 2899
subst 2853 2849 2751 2898 2900
spec 2794 2838 2801
subst 2848 2850 2752 2901 2902
+ 2706 2721
+ 17 2904
+ 2737 2744
+ 112 2906
= 2907 2792
= 2906 1
+ 1 2705
+ 1 2910
+ 1 2911
+ 1 2912
+ 1 2913
+ 1 2914
+ 17 2915
+ 5 2736
+ 5 2917
+ 5 2918
+ 5 2919
+ 5 2920
+ 5 2921
+ 112 2922
= 2923 1
+ 17 2914
+ 1 2925
+ 112 2921
+ 5 2927
= 2928 8
= 2927 1
+ 17 2913
+ 1 2931
+ 112 2920
+ 5 2933
= 2934 8
= 2933 1
+ 17 2912
+ 1 2937
+ 112 2919
+ 5 2939
= 2940 8
= 2939 1
+ 17 2911
+ 1 2943
+ 112 2918
+ 5 2945
= 2946 8
= 2945 1
+ 17 2910
+ 1 2949
+ 112 2917
+ 5 2951
= 2952 8
spec 2794 2705 2801
refl 2950
law 2955
subst 2953 2949 2834 2954 2956
spec 2794 2910 2801
subst 2948 2950 2835 2957 2958
refl 2944
law 2960
subst 2947 2943 2835 2959 2961
spec 2794 2911 2801
subst 2942 2944 2836 2962 2963
refl 2938
law 2965
subst 2941 2937 2836 2964 2966
spec 2794 2912 2801
subst 2936 2938 2837 2967 2968
refl 2932
law 2970
subst 2935 2931 2837 2969 2971
spec 2794 2913 2801
subst 2930 2932 2838 2972 2973
refl 2926
law 2975
subst 2929 2925 2838 2974 2976
spec 2794 2914 2801
subst 2924 2926 2839 2977 2978
+ 2705 2721
+ 17 2980
+ 2736 2744
+ 112 2982
= 2983 2792
= 2982 1
+ 1 2704
+ 1 2986
+ 1 2987
+ 1 2988
+ 1 2989
+ 1 2990
+ 17 2991
+ 5 2735
+ 5 2993
+ 5 2994
+ 5 2995
+ 5 2996
+ 5 2997
+ 112 2998
= 2999 1
+ 17 2990
+ 1 3001
+ 112 2997
+ 5 3003
= 3004 8
= 3003 1
+ 17 2989
+ 1 3007
+ 112 2996
+ 5 3009
= 3010 8
= 3009 1
+ 17 2988
+ 1 3013
+ 112 2995
+ 5 3015
= 3016 8
= 3015 1
+ 17 2987
+ 1 3019
+ 112 2994
+ 5 3021
= 3022 8
= 3021 1
+ 17 2986
+ 1 3025
+ 112 2993
+ 5 3027
= 3028 8
spec 2794 2704 2801
refl 3026
law 3031
subst 3029 3025 2910 3030 3032
spec 2794 2986 2801
subst 3024 3026 2911 3033 3034
refl 3020
law 3036
subst 3023 3019 2911 3035 3037
spec 2794 2987 2801
subst 3018 3020 2912 3038 3039
refl 3014
law 3041
subst 3017 3013 2912 3040 3042
spec 2794 2988 2801
subst 3012 3014 2913 3043 3044
refl 3008
law 3046
subst 3011 3007 2913 3045 3047
spec 2794 2989 2801
subst 3006 3008 2914 3048 3049
refl 3002
law 3051
subst 3005 3001 2914 3050 3052
spec 2794 2990 2801
subst 3000 3002 2915 3053 3054
+ 2704 2721
+ 17 3056
+ 2735 2744
+ 112 3058
= 3059 2792
= 3058 1
+ 1 2703
+ 1 3062
+ 1 3063
+ 1 3064
+ 1 3065
+ 1 3066
+ 17 3067
+ 5 2734
+ 5 3069
+ 5 3070
+ 5 3071
+ 5 3072
+ 5 3073
+ 112 3074
= 3075 1
+ 17 3066
+ 1 3077
+ 112 3073
+ 5 3079
= 3080 8
= 3079 1
+ 17 3065
+ 1 3083
+ 112 3072
+ 5 3085
= 3086 8
= 3085 1
+ 17 3064
+ 1 3089
+ 112 3071
+ 5 3091
= 3092 8
= 3091 1
+ 17 3063
+ 1 3095
+ 112 3070
+ 5 3097
= 3098 8
= 3097 1
+ 17 3062
+ 1 3101
+ 112 3069
+ 5 3103
= 3104 8
spec 2794 2703 2801
refl 3102
law 3107
subst 3105 3101 2986 3106 3108
spec 2794 3062 2801
subst 3100 3102 2987 3109 3110
refl 3096
law 3112
subst 3099 3095 2987 3111 3113
spec 2794 3063 2801
subst 3094 3096 2988 3114 3115
refl 3090
law 3117
subst 3093 3089 2988 3116 3118
spec 2794 3064 2801
subst 3088 3090 2989 3119 3120
refl 3084
law 3122
subst 3087 3083 2989 3121 3123
spec 2794 3065 2801
subst 3082 3084 2990 3124 3125
refl 3078
law 3127
subst 3081 3077 2990 3126 3128
spec 2794 3066 2801
subst 3076 3078 2991 3129 3130
+ 2703 2721
+ 17 3132
+ 2734 2744
+ 112 3134
= 3135 2792
= 3134 1
+ 1 2702
+ 1 3138
+ 1 3139
+ 1 3140
+ 1 3141
+ 1 3142
+ 17 3143
+ 5 2733
+ 5 3145
+ 5 3146
+ 5 3147
+ 5 3148
+ 5 3149
+ 112 3150
= 3151 1
+ 17 3142
+ 1 3153
+ 112 3149
+ 5 3155
= 3156 8
= 3155 1
+ 17 3141
+ 1 3159
+ 112 3148
+ 5 3161
= 3162 8
= 3161 1
+ 17 3140
+ 1 3165
+ 112 3147
+ 5 3167
= 3168 8
= 3167 1
+ 17 3139
+ 1 3171
+ 112 3146
+ 5 3173
= 3174 8
= 3173 1
+ 17 3138
+ 1 3177
+ 112 3145
+ 5 3179
= 3180 8
spec 2794 2702 2801
refl 3178
law 3183
subst 3181 3177 3062 3182 3184
spec 2794 3138 2801
subst 3176 3178 3063 3185 3186
refl 3172
law 3188
subst 3175 3171 3063 3187 3189
spec 2794 3139 2801
subst 3170 3172 3064 3190 3191
refl 3166
law 3193
subst 3169 3165 3064 3192 3194
spec 2794 3140 2801
subst 3164 3166 3065 3195 3196
refl 3160
law 3198
subst 3163 3159 3065 3197 3199
spec 2794 3141 2801
subst 3158 3160 3066 3200 3201
refl 3154
law 3203
subst 3157 3153 3066 3202 3204
spec 2794 3142 2801
subst 3152 3154 3067 3205 3206
+ 2702 2721
+ 17 3208
+ 2733 2744
+ 112 3210
= 3211 2792
= 3210 1
+ 1 2701
+ 1 3214
+ 1 3215
+ 1 3216
+ 1 3217
+ 1 3218
+ 17 3219
+ 5 2732
+ 5 3221
+ 5 3222
+ 5 3223
+ 5 3224
+ 5 3225
+ 112 3226
= 3227 1
+ 17 3218
+ 1 3229
+ 112 3225
+ 5 3231
= 3232 8
= 3231 1
+ 17 3217
+ 1 3235
+ 112 3224
+ 5 3237
= 3238 8
= 3237 1
+ 17 3216
+ 1 3241
+ 112 3223
+ 5 3243
= 3244 8
= 3243 1
+ 17 3215
+ 1 3247
+ 112 3222
+ 5 3249
= 3250 8
= 3249 1
+ 17 3214
+ 1 3253
+ 112 3221
+ 5 3255
= 3256 8
spec 2794 2701 2801
refl 3254
law 3259
subst 3257 3253 3138 3258 3260
spec 2794 3214 2801
subst 3252 3254 3139 3261 3262
refl 3248
law 3264
subst 3251 3247 3139 3263 3265
spec 2794 3215 2801
subst 3246 3248 3140 3266 3267
refl 3242
law 3269
subst 3245 3241 3140 3268 3270
spec 2794 3216 2801
subst 3240 3242 3141 3271 3272
refl 3236
law 3274
subst 3239 3235 3141 3273 3275
spec 2794 3217 2801
subst 3234 3236 3142 3276 3277
refl 3230
law 3279
subst 3233 3229 3142 3278 3280
spec 2794 3218 2801
subst 3228 3230 3143 3281 3282
+ 2701 2721
+ 17 3284
+ 2732 2744
+ 112 3286
= 3287 2792
= 3286 1
+ 1 2700
+ 1 3290
+ 1 3291
+ 1 3292
+ 1 3293
+ 1 3294
+ 17 3295
+ 5 2731
+ 5 3297
+ 5 3298
+ 5 3299
+ 5 3300
+ 5 3301
+ 112 3302
= 3303 1
+ 17 3294
+ 1 3305
+ 112 3301
+ 5 3307
= 3308 8
= 3307 1
+ 17 3293
+ 1 3311
+ 112 3300
+ 5 3313
= 3314 8
= 3313 1
+ 17 3292
+ 1 3317
+ 112 3299
+ 5 3319
= 3320 8
= 3319 1
+ 17 3291
+ 1 3323
+ 112 3298
+ 5 3325
= 3326 8
= 3325 1
+ 17 3290
+ 1 3329
+ 112 3297
+ 5 3331
= 3332 8
spec 2794 2700 2801
refl 3330
law 3335
subst 3333 3329 3214 3334 3336
spec 2794 3290 2801
subst 3328 3330 3215 3337 3338
refl 3324
law 3340
subst 3327 3323 3215 3339 3341
spec 2794 3291 2801
subst 3322 3324 3216 3342 3343
refl 3318
law 3345
subst 3321 3317 3216 3344 3346
spec 2794 3292 2801
subst 3316 3318 3217 3347 3348
refl 3312
law 3350
subst 3315 3311 3217 3349 3351
spec 2794 3293 2801
subst 3310 3312 3218 3352 3353
refl 3306
law 3355
subst 3309 3305 3218 3354 3356
spec 2794 3294 2801
subst 3304 3306 3219 3357 3358
+ 2700 2721
+ 17 3360
+ 2731 2744
+ 112 3362
= 3363 2792
= 3362 1
+ 1 2699
+ 1 3366
+ 1 3367
+ 1 3368
+ 1 3369
+ 1 3370
+ 17 3371
+ 5 2730
+ 5 3373
+ 5 3374
+ 5 3375
+ 5 3376
+ 5 3377
+ 112 3378
= 3379 1
+ 17 3370
+ 1 3381
+ 112 3377
+ 5 3383
= 3384 8
= 3383 1
+ 17 3369
+ 1 3387
+ 112 3376
+ 5 3389
= 3390 8
= 3389 1
+ 17 3368
+ 1 3393
+ 112 3375
+ 5 3395
= 3396 8
= 3395 1
+ 17 3367
+ 1 3399
+ 112 3374
+ 5 3401
= 3402 8
= 3401 1
+ 17 3366
+ 1 3405
+ 112 3373
+ 5 3407
= 3408 8
spec 2794 2699 2801
refl 3406
law 3411
subst 3409 3405 3290 3410 3412
spec 2794 3366 2801
subst 3404 3406 3291 3413 3414
refl 3400
law 3416
subst 3403 3399 3291 3415 3417
spec 2794 3367 2801
subst 3398 3400 3292 3418 3419
refl 3394
law 3421
subst 3397 3393 3292 3420 3422
spec 2794 3368 2801
subst 3392 3394 3293 3423 3424
refl 3388
law 3426
subst 3391 3387 3293 3425 3427
spec 2794 3369 2801
subst 3386 3388 3294 3428 3429
refl 3382
law 3431
subst 3385 3381 3294 3430 3432
spec 2794 3370 2801
subst 3380 3382 3295 3433 3434
+ 2699 2721
+ 17 3436
+ 2730 2744
+ 112 3438
= 3439 2792
= 3438 1
+ 1 2698
+ 1 3442
+ 1 3443
+ 1 3444
+ 1 3445
+ 1 3446
+ 17 3447
+ 5 2729
+ 5 3449
+ 5 3450
+ 5 3451
+ 5 3452
+ 5 3453
+ 112 3454
= 3455 1
+ 17 3446
+ 1 3457
+ 112 3453
+ 5 3459
= 3460 8
= 3459 1
+ 17 3445
+ 1 3463
+ 112 3452
+ 5 3465
= 3466 8
= 3465 1
+ 17 3444
+ 1 3469
+ 112 3451
+ 5 3471
= 3472 8
= 3471 1
+ 17 3443
+ 1 3475
+ 112 3450
+ 5 3477
= 3478 8
= 3477 1
+ 17 3442
+ 1 3481
+ 112 3449
+ 5 3483
= 3484 8
spec 2794 2698 2801
refl 3482
law 3487
subst 3485 3481 3366 3486 3488
spec 2794 3442 2801
subst 3480 3482 3367 3489 3490
refl 3476
law 3492
subst 3479 3475 3367 3491 3493
spec 2794 3443 2801
subst 3474 3476 3368 3494 3495
refl 3470
law 3497
subst 3473 3469 3368 3496 3498
spec 2794 3444 2801
subst 3468 3470 3369 3499 3500
refl 3464
law 3502
subst 3467 3463 3369 3501 3503
spec 2794 3445 2801
subst 3462 3464 3370 3504 3505
refl 3458
law 3507
subst 3461 3457 3370 3506 3508
spec 2794 3446 2801
subst 3456 3458 3371 3509 3510
+ 2698 2721
+ 17 3512
+ 2729 2744
+ 112 3514
= 3515 2792
= 3514 1
+ 1 2697
+ 1 3518
+ 1 3519
+ 1 3520
+ 1 3521
+ 1 3522
+ 17 3523
+ 5 2728
+ 5 3525
+ 5 3526
+ 5 3527
+ 5 3528
+ 5 3529
+ 112 3530
= 3531 1
+ 17 3522
+ 1 3533
+ 112 3529
+ 5 3535
= 3536 8
= 3535 1
+ 17 3521
+ 1 3539
+ 112 3528
+ 5 3541
= 3542 8
= 3541 1
+ 17 3520
+ 1 3545
+ 112 3527
+ 5 3547
= 3548 8
= 3547 1
+ 17 3519
+ 1 3551
+ 112 3526
+ 5 3553
= 3554 8
= 3553 1
+ 17 3518
+ 1 3557
+ 112 3525
+ 5 3559
= 3560 8
spec 2794 2697 2801
refl 3558
law 3563
subst 3561 3557 3442 3562 3564
spec 2794 3518 2801
subst 3556 3558 3443 3565 3566
refl 3552
law 3568
subst 3555 3551 3443 3567 3569
spec 2794 3519 2801
subst 3550 3552 3444 3570 3571
refl 3546
law 3573
subst 3549 3545 3444 3572 3574
spec 2794 3520 2801
subst 3544 3546 3445 3575 3576
refl 3540
law 3578
subst 3543 3539 3445 3577 3579
spec 2794 3521 2801
subst 3538 3540 3446 3580 3581
refl 3534
law 3583
subst 3537 3533 3446 3582 3584
spec 2794 3522 2801
subst 3532 3534 3447 3585 3586
+ 2697 2721
+ 17 3588
+ 2728 2744
+ 112 3590
= 3591 2792
= 3590 1
+ 1 2696
+ 1 3594
+ 1 3595
+ 1 3596
+ 1 3597
+ 1 3598
+ 17 3599
+ 5 2727
+ 5 3601
+ 5 3602
+ 5 3603
+ 5 3604
+ 5 3605
+ 112 3606
= 3607 1
+ 17 3598
+ 1 3609
+ 112 3605
+ 5 3611
= 3612 8
= 3611 1
+ 17 3597
+ 1 3615
+ 112 3604
+ 5 3617
= 3618 8
= 3617 1
+ 17 3596
+ 1 3621
+ 112 3603
+ 5 3623
= 3624 8
= 3623 1
+ 17 3595
+ 1 3627
+ 112 3602
+ 5 3629
= 3630 8
= 3629 1
+ 17 3594
+ 1 3633
+ 112 3601
+ 5 3635
= 3636 8
spec 2794 2696 2801
refl 3634
law 3639
subst 3637 3633 3518 3638 3640
spec 2794 3594 2801
subst 3632 3634 3519 3641 3642
refl 3628
law 3644
subst 3631 3627 3519 3643 3645
spec 2794 3595 2801
subst 3626 3628 3520 3646 3647
refl 3622
law 3649
subst 3625 3621 3520 3648 3650
spec 2794 3596 2801
subst 3620 3622 3521 3651 3652
refl 3616
law 3654
subst 3619 3615 3521 3653 3655
spec 2794 3597 2801
subst 3614 3616 3522 3656 3657
refl 3610
law 3659
subst 3613 3609 3522 3658 3660
spec 2794 3598 2801
subst 3608 3610 3523 3661 3662
+ 2696 2721
+ 17 3664
+ 2727 2744
+ 112 3666
= 3667 2792
= 3666 1
+ 1 2695
+ 1 3670
+ 1 3671
+ 1 3672
+ 1 3673
+ 1 3674
+ 112 3675
+ 5 2726
+ 5 3677
+ 5 3678
+ 5 3679
+ 5 3680
+ 5 3681
+ 109 3682
= 3683 1
+ 112 3674
+ 1 3685
+ 109 3681
+ 5 3687
= 3688 8
= 3687 1
+ 112 3673
+ 1 3691
+ 109 3680
+ 5 3693
= 3694 8
= 3693 1
+ 112 3672
+ 1 3697
+ 109 3679
+ 5 3699
= 3700 8
= 3699 1
+ 112 3671
+ 1 3703
+ 109 3678
+ 5 3705
= 3706 8
= 3705 1
+ 112 3670
+ 1 3709
+ 109 3677
+ 5 3711
= 3712 8
+ 106 8
+ 106 1
+ 5 3715
= 3714 3716
all 3717
spec 34 112 441
spec 3718 1 3719
spec 2798 2695 3720
refl 3710
law 3722
subst 3713 3709 3594 3721 3723
spec 2798 3670 3720
subst 3708 3710 3595 3724 3725
refl 3704
law 3727
subst 3707 3703 3595 3726 3728
spec 2798 3671 3720
subst 3702 3704 3596 3729 3730
refl 3698
law 3732
subst 3701 3697 3596 3731 3733
spec 2798 3672 3720
subst 3696 3698 3597 3734 3735
refl 3692
law 3737
subst 3695 3691 3597 3736 3738
spec 2798 3673 3720
subst 3690 3692 3598 3739 3740
refl 3686
law 3742
subst 3689 3685 3598 3741 3743
spec 2798 3674 3720
subst 3684 3686 3599 3744 3745
+ 2695 2721
+ 112 3747
+ 2726 2744
+ 109 3749
= 3750 2796
= 3749 1
+ 1 2694
+ 1 3753
+ 1 3754
+ 1 3755
+ 1 3756
+ 1 3757
+ 112 3758
+ 5 2725
+ 5 3760
+ 5 3761
+ 5 3762
+ 5 3763
+ 5 3764
+ 109 3765
= 3766 1
+ 112 3757
+ 1 3768
+ 109 3764
+ 5 3770
= 3771 8
= 3770 1
+ 112 3756
+ 1 3774
+ 109 3763
+ 5 3776
= 3777 8
= 3776 1
+ 112 3755
+ 1 3780
+ 109 3762
+ 5 3782
= 3783 8
= 3782 1
+ 112 3754
+ 1 3786
+ 109 3761
+ 5 3788
= 3789 8
= 3788 1
+ 112 3753
+ 1 3792
+ 109 3760
+ 5 3794
= 3795 8
spec 2798 2694 3720
refl 3793
law 3798
subst 3796 3792 3670 3797 3799
spec 2798 3753 3720
subst 3791 3793 3671 3800 3801
refl 3787
law 3803
subst 3790 3786 3671 3802 3804
spec 2798 3754 3720
subst 3785 3787 3672 3805 3806
refl 3781
law 3808
subst 3784 3780 3672 3807 3809
spec 2798 3755 3720
subst 3779 3781 3673 3810 3811
refl 3775
law 3813
subst 3778 3774 3673 3812 3814
spec 2798 3756 3720
subst 3773 3775 3674 3815 3816
refl 3769
law 3818
subst 3772 3768 3674 3817 3819
spec 2798 3757 3720
subst 3767 3769 3675 3820 3821
+ 2694 2721
+ 112 3823
+ 2725 2744
+ 109 3825
= 3826 2796
= 3825 1
+ 1 2693
+ 1 3829
+ 1 3830
+ 1 3831
+ 1 3832
+ 1 3833
+ 112 3834
+ 5 2724
+ 5 3836
+ 5 3837
+ 5 3838
+ 5 3839
+ 5 3840
+ 109 3841
= 3842 1
+ 112 3833
+ 1 3844
+ 109 3840
+ 5 3846
= 3847 8
= 3846 1
+ 112 3832
+ 1 3850
+ 109 3839
+ 5 3852
= 3853 8
= 3852 1
+ 112 3831
+ 1 3856
+ 109 3838
+ 5 3858
= 3859 8
= 3858 1
+ 112 3830
+ 1 3862
+ 109 3837
+ 5 3864
= 3865 8
= 3864 1
+ 112 3829
+ 1 3868
+ 109 3836
+ 5 3870
= 3871 8
spec 2798 2693 3720
refl 3869
law 3874
subst 3872 3868 3753 3873 3875
spec 2798 3829 3720
subst 3867 3869 3754 3876 3877
refl 3863
law 3879
subst 3866 3862 3754 3878 3880
spec 2798 3830 3720
subst 3861 3863 3755 3881 3882
refl 3857
law 3884
subst 3860 3856 3755 3883 3885
spec 2798 3831 3720
subst 3855 3857 3756 3886 3887
refl 3851
law 3889
subst 3854 3850 3756 3888 3890
spec 2798 3832 3720
subst 3849 3851 3757 3891 3892
refl 3845
law 3894
subst 3848 3844 3757 3893 3895
spec 2798 3833 3720
subst 3843 3845 3758 3896 3897
+ 2693 2721
+ 112 3899
+ 2724 2744
+ 109 3901
= 3902 2796
= 3901 1
+ 1 2692
+ 1 3905
+ 1 3906
+ 1 3907
+ 1 3908
+ 1 3909
+ 112 3910
+ 5 2723
+ 5 3912
+ 5 3913
+ 5 3914
+ 5 3915
+ 5 3916
+ 109 3917
= 3918 1
+ 112 3909
+ 1 3920
+ 109 3916
+ 5 3922
= 3923 8
= 3922 1
+ 112 3908
+ 1 3926
+ 109 3915
+ 5 3928
= 3929 8
= 3928 1
+ 112 3907
+ 1 3932
+ 109 3914
+ 5 3934
= 3935 8
= 3934 1
+ 112 3906
+ 1 3938
+ 109 3913
+ 5 3940
= 3941 8
= 3940 1
+ 112 3905
+ 1 3944
+ 109 3912
+ 5 3946
= 3947 8
spec 2798 2692 3720
refl 3945
law 3950
subst 3948 3944 3829 3949 3951
spec 2798 3905 3720
subst 3943 3945 3830 3952 3953
refl 3939
law 3955
subst 3942 3938 3830 3954 3956
spec 2798 3906 3720
subst 3937 3939 3831 3957 3958
refl 3933
law 3960
subst 3936 3932 3831 3959 3961
spec 2798 3907 3720
subst 3931 3933 3832 3962 3963
refl 3927
law 3965
subst 3930 3926 3832 3964 3966
spec 2798 3908 3720
subst 3925 3927 3833 3967 3968
refl 3921
law 3970
subst 3924 3920 3833 3969 3971
spec 2798 3909 3720
subst 3919 3921 3834 3972 3973
+ 2692 2721
+ 112 3975
+ 2723 2744
+ 109 3977
= 3978 2796
= 3977 1
+ 1 112
+ 1 3981
+ 1 3982
+ 1 3983
+ 1 3984
+ 1 3985
+ 112 3986
+ 5 109
+ 5 3988
+ 5 3989
+ 5 3990
+ 5 3991
+ 5 3992
+ 109 3993
= 3994 1
+ 112 3985
+ 1 3996
+ 109 3992
+ 5 3998
= 3999 8
= 3998 1
+ 112 3984
+ 1 4002
+ 109 3991
+ 5 4004
= 4005 8
= 4004 1
+ 112 3983
+ 1 4008
+ 109 3990
+ 5 4010
= 4011 8
= 4010 1
+ 112 3982
+ 1 4014
+ 109 3989
+ 5 4016
= 4017 8
= 4016 1
+ 112 3981
+ 1 4020
+ 109 3988
+ 5 4022
= 4023 8
spec 2798 112 3720
refl 4021
law 4026
subst 4024 4020 3905 4025 4027
spec 2798 3981 3720
subst 4019 4021 3906 4028 4029
refl 4015
law 4031
subst 4018 4014 3906 4030 4032
spec 2798 3982 3720
subst 4013 4015 3907 4033 4034
refl 4009
law 4036
subst 4012 4008 3907 4035 4037
spec 2798 3983 3720
subst 4007 4009 3908 4038 4039
refl 4003
law 4041
subst 4006 4002 3908 4040 4042
spec 2798 3984 3720
subst 4001 4003 3909 4043 4044
refl 3997
law 4046
subst 4000 3996 3909 4045 4047
spec 2798 3985 3720
subst 3995 3997 3910 4048 4049
+ 112 2721
+ 112 4051
+ 109 2744
+ 109 4053
= 4054 2796
= 4053 1
+ 112 2720
+ 1 4057
+ 109 2743
+ 5 4059
= 4060 8
= 4059 1
+ 112 2719
+ 1 4063
+ 109 2742
+ 5 4065
= 4066 8
= 4065 1
+ 112 2718
+ 1 4069
+ 109 2741
+ 5 4071
= 4072 8
= 4071 1
+ 112 2717
+ 1 4075
+ 109 2740
+ 5 4077
= 4078 8
= 4077 1
+ 1 2792
+ 109 5
+ 5 4082
= 4083 8
+ 1 109
= 2796 4085
spec 15 112 441
spec 4086 1 4087
refl 4081
law 4089
subst 4084 2792 3981 4088 4090
spec 2798 1 3720
subst 4080 4081 3982 4091 4092
refl 4076
law 4094
subst 4079 4075 3982 4093 4095
spec 2798 2717 3720
subst 4074 4076 3983 4096 4097
refl 4070
law 4099
subst 4073 4069 3983 4098 4100
spec 2798 2718 3720
subst 4068 4070 3984 4101 4102
refl 4064
law 4104
subst 4067 4063 3984 4103 4105
spec 2798 2719 3720
subst 4062 4064 3985 4106 4107
refl 4058
law 4109
subst 4061 4057 3985 4108 4110
spec 2798 2720 3720
subst 4056 4058 3986 4111 4112
refl 4052
law 4114
subst 4055 4051 3986 4113 4115
+ 2723 1
+ 109 2796
= 4117 4118
+ 106 5
+ 4120 1
= 4121 3714
all 4122
spec 23 112 441
spec 4123 112 4124
spec 4119 2721 4125
subst 3980 4052 3987 4116 4126
subst 3980 3987 3910 4050 4127
refl 3976
law 4129
subst 3979 3975 3910 4128 4130
+ 2724 1
+ 109 4117
= 4132 4133
spec 4123 2692 4124
spec 4134 2721 4135
subst 3904 3976 3911 4131 4136
subst 3904 3911 3834 3974 4137
refl 3900
law 4139
subst 3903 3899 3834 4138 4140
+ 2725 1
+ 109 4132
= 4142 4143
spec 4123 2693 4124
spec 4144 2721 4145
subst 3828 3900 3835 4141 4146
subst 3828 3835 3758 3898 4147
refl 3824
law 4149
subst 3827 3823 3758 4148 4150
+ 2726 1
+ 109 4142
= 4152 4153
spec 4123 2694 4124
spec 4154 2721 4155
subst 3752 3824 3759 4151 4156
subst 3752 3759 3675 3822 4157
refl 3748
law 4159
subst 3751 3747 3675 4158 4160
+ 2727 1
+ 109 4152
= 4162 4163
spec 4123 2695 4124
spec 4164 2721 4165
subst 3669 3748 3676 4161 4166
subst 3669 3676 3599 3746 4167
refl 3665
law 4169
subst 3668 3664 3599 4168 4170
+ 2728 1
+ 112 4162
= 4172 4173
+ 4082 1
= 4175 2795
all 4176
spec 23 17 441
spec 4177 2696 4178
spec 4174 2721 4179
subst 3593 3665 3600 4171 4180
subst 3593 3600 3523 3663 4181
refl 3589
law 4183
subst 3592 3588 3523 4182 4184
+ 2729 1
+ 112 4172
= 4186 4187
spec 4177 2697 4178
spec 4188 2721 4189
subst 3517 3589 3524 4185 4190
subst 3517 3524 3447 3587 4191
refl 3513
law 4193
subst 3516 3512 3447 4192 4194
+ 2730 1
+ 112 4186
= 4196 4197
spec 4177 2698 4178
spec 4198 2721 4199
subst 3441 3513 3448 4195 4200
subst 3441 3448 3371 3511 4201
refl 3437
law 4203
subst 3440 3436 3371 4202 4204
+ 2731 1
+ 112 4196
= 4206 4207
spec 4177 2699 4178
spec 4208 2721 4209
subst 3365 3437 3372 4205 4210
subst 3365 3372 3295 3435 4211
refl 3361
law 4213
subst 3364 3360 3295 4212 4214
+ 2732 1
+ 112 4206
= 4216 4217
spec 4177 2700 4178
spec 4218 2721 4219
subst 3289 3361 3296 4215 4220
subst 3289 3296 3219 3359 4221
refl 3285
law 4223
subst 3288 3284 3219 4222 4224
+ 2733 1
+ 112 4216
= 4226 4227
spec 4177 2701 4178
spec 4228 2721 4229
subst 3213 3285 3220 4225 4230
subst 3213 3220 3143 3283 4231
refl 3209
law 4233
subst 3212 3208 3143 4232 4234
+ 2734 1
+ 112 4226
= 4236 4237
spec 4177 2702 4178
spec 4238 2721 4239
subst 3137 3209 3144 4235 4240
subst 3137 3144 3067 3207 4241
refl 3133
law 4243
subst 3136 3132 3067 4242 4244
+ 2735 1
+ 112 4236
= 4246 4247
spec 4177 2703 4178
spec 4248 2721 4249
subst 3061 3133 3068 4245 4250
subst 3061 3068 2991 3131 4251
refl 3057
law 4253
subst 3060 3056 2991 4252 4254
+ 2736 1
+ 112 4246
= 4256 4257
spec 4177 2704 4178
spec 4258 2721 4259
subst 2985 3057 2992 4255 4260
subst 2985 2992 2915 3055 4261
refl 2981
law 4263
subst 2984 2980 2915 4262 4264
+ 2737 1
+ 112 4256
= 4266 4267
spec 4177 2705 4178
spec 4268 2721 4269
subst 2909 2981 2916 4265 4270
subst 2909 2916 2839 2979 4271
refl 2905
law 4273
subst 2908 2904 2839 4272 4274
+ 2738 1
+ 112 4266
= 4276 4277
spec 4177 2706 4178
spec 4278 2721 4279
subst 2833 2905 2840 4275 4280
subst 2833 2840 2752 2903 4281
refl 2829
law 4283
subst 2832 2828 2752 4282 4284
+ 2739 1
+ 112 4276
= 4286 4287
spec 4177 2707 4178
spec 4288 2721 4289
subst 2746 2829 2753 4285 4290
subst 2746 2753 2714 2827 4291
+ 2708 725
+ 2739 776
= 4294 4286
= 776 1
* 825 1
* 825 5
= 4298 1
+ 52 2213
* 824 5
+ 2099 4301
= 4302 1
+ 1 2213
+ 5 4301
= 4305 8
= 4301 1
* 823 5
+ 2099 4308
= 4309 1
+ 1 2197
+ 5 4308
= 4312 8
= 4308 1
* 822 5
+ 2099 4315
= 4316 1
+ 1 2181
+ 5 4315
= 4319 8
= 4315 1
* 821 5
+ 2099 4322
= 4323 1
+ 1 2160
+ 5 4322
= 4326 8
= 4322 1
+ 2099 2099
= 4329 1
+ 1 52
+ 5 2099
= 4332 8
spec 53 1 441
refl 4331
law 4335
subst 4333 52 1 4334 4336
+ 1 2099
= 4329 4338
refl 2161
law 4340
subst 4339 52 1 4334 4341
subst 4330 4331 2717 4337 4342
spec 2162 1 2168
subst 4328 2161 2717 4343 4344
refl 4325
law 4346
subst 4327 2160 2717 4345 4347
+ 1 4322
= 4323 4349
refl 2182
law 4351
subst 4350 52 1 4334 4352
subst 4324 4325 2718 4348 4353
spec 2183 1 2184
subst 4321 2182 2718 4354 4355
refl 4318
law 4357
subst 4320 2181 2718 4356 4358
+ 1 4315
= 4316 4360
refl 2198
law 4362
subst 4361 52 1 4334 4363
subst 4317 4318 2719 4359 4364
spec 2199 1 2200
subst 4314 2198 2719 4365 4366
refl 4311
law 4368
subst 4313 2197 2719 4367 4369
+ 1 4308
= 4309 4371
refl 2214
law 4373
subst 4372 52 1 4334 4374
subst 4310 4311 2720 4370 4375
spec 2215 1 2216
subst 4307 2214 2720 4376 4377
refl 4304
law 4379
subst 4306 2213 2720 4378 4380
+ 1 4301
= 4302 4382
refl 4300
law 4384
subst 4383 52 1 4334 4385
subst 4303 4304 2721 4381 4386
= 4297 4300
spec 2166 824 2167
spec 4388 1 4389
subst 4299 4300 2721 4387 4390
= 776 61
refl 725
law 4393
subst 4392 95 825 1756 4394
subst 4296 4297 2721 4391 4395
refl 4293
law 4397
subst 4295 725 2721 4396 4398
+ 1 776
= 777 4400
= 751 1
+ 17 17
+ 17 4403
+ 17 4404
+ 17 4405
+ 17 4406
+ 17 4407
+ 17 4408
+ 17 4409
+ 17 4410
+ 17 4411
+ 17 4412
+ 2696 4413
+ 112 2696
+ 112 4415
+ 112 4416
+ 112 4417
+ 112 4418
+ 112 4419
+ 2727 4420
= 4421 1
+ 17 2695
+ 17 4423
+ 17 4424
+ 17 4425
+ 17 4426
+ 17 4427
+ 17 4428
+ 17 4429
+ 17 4430
+ 17 4431
+ 17 4432
+ 17 4433
+ 112 4434
+ 112 2726
+ 112 4436
+ 112 4437
+ 112 4438
+ 112 4439
+ 112 4440
+ 112 4441
+ 112 4442
+ 112 4443
+ 112 4444
+ 112 4445
+ 112 4446
+ 109 4447
= 4448 1
+ 112 4433
+ 17 4450
+ 109 4446
+ 112 4452
= 4453 2792
= 4452 1
+ 112 4432
+ 17 4456
+ 109 4445
+ 112 4458
= 4459 2792
= 4458 1
+ 112 4431
+ 17 4462
+ 109 4444
+ 112 4464
= 4465 2792
= 4464 1
+ 112 4430
+ 17 4468
+ 109 4443
+ 112 4470
= 4471 2792
= 4470 1
+ 112 4429
+ 17 4474
+ 109 4442
+ 112 4476
= 4477 2792
= 4476 1
+ 112 4428
+ 17 4480
+ 109 4441
+ 112 4482
= 4483 2792
= 4482 1
+ 112 4427
+ 17 4486
+ 109 4440
+ 112 4488
= 4489 2792
= 4488 1
+ 112 4426
+ 17 4492
+ 109 4439
+ 112 4494
= 4495 2792
= 4494 1
+ 112 4425
+ 17 4498
+ 109 4438
+ 112 4500
= 4501 2792
= 4500 1
+ 112 4424
+ 17 4504
+ 109 4437
+ 112 4506
= 4507 2792
= 4506 1
+ 112 4423
+ 17 4510
+ 109 4436
+ 112 4512
= 4513 2792
+ 109 2792
+ 112 2796
= 4515 4516
spec 3718 17 3719
spec 4517 2695 4518
refl 4511
law 4520
subst 4514 4510 2697 4519 4521
spec 4517 4423 4518
subst 4509 4511 2698 4522 4523
refl 4505
law 4525
subst 4508 4504 2698 4524 4526
spec 4517 4424 4518
subst 4503 4505 2699 4527 4528
refl 4499
law 4530
subst 4502 4498 2699 4529 4531
spec 4517 4425 4518
subst 4497 4499 2700 4532 4533
refl 4493
law 4535
subst 4496 4492 2700 4534 4536
spec 4517 4426 4518
subst 4491 4493 2701 4537 4538
refl 4487
law 4540
subst 4490 4486 2701 4539 4541
spec 4517 4427 4518
subst 4485 4487 2702 4542 4543
refl 4481
law 4545
subst 4484 4480 2702 4544 4546
spec 4517 4428 4518
subst 4479 4481 2703 4547 4548
refl 4475
law 4550
subst 4478 4474 2703 4549 4551
spec 4517 4429 4518
subst 4473 4475 2704 4552 4553
refl 4469
law 4555
subst 4472 4468 2704 4554 4556
spec 4517 4430 4518
subst 4467 4469 2705 4557 4558
refl 4463
law 4560
subst 4466 4462 2705 4559 4561
spec 4517 4431 4518
subst 4461 4463 2706 4562 4563
refl 4457
law 4565
subst 4460 4456 2706 4564 4566
spec 4517 4432 4518
subst 4455 4457 2707 4567 4568
refl 4451
law 4570
subst 4454 4450 2707 4569 4571
spec 4517 4433 4518
subst 4449 4451 2708 4572 4573
+ 2695 4413
+ 112 4575
+ 2726 4420
+ 109 4577
= 4578 2796
= 4577 1
+ 17 2694
+ 17 4581
+ 17 4582
+ 17 4583
+ 17 4584
+ 17 4585
+ 17 4586
+ 17 4587
+ 17 4588
+ 17 4589
+ 17 4590
+ 17 4591
+ 112 4592
+ 112 2725
+ 112 4594
+ 112 4595
+ 112 4596
+ 112 4597
+ 112 4598
+ 112 4599
+ 112 4600
+ 112 4601
+ 112 4602
+ 112 4603
+ 112 4604
+ 109 4605
= 4606 1
+ 112 4591
+ 17 4608
+ 109 4604
+ 112 4610
= 4611 2792
= 4610 1
+ 112 4590
+ 17 4614
+ 109 4603
+ 112 4616
= 4617 2792
= 4616 1
+ 112 4589
+ 17 4620
+ 109 4602
+ 112 4622
= 4623 2792
= 4622 1
+ 112 4588
+ 17 4626
+ 109 4601
+ 112 4628
= 4629 2792
= 4628 1
+ 112 4587
+ 17 4632
+ 109 4600
+ 112 4634
= 4635 2792
= 4634 1
+ 112 4586
+ 17 4638
+ 109 4599
+ 112 4640
= 4641 2792
= 4640 1
+ 112 4585
+ 17 4644
+ 109 4598
+ 112 4646
= 4647 2792
= 4646 1
+ 112 4584
+ 17 4650
+ 109 4597
+ 112 4652
= 4653 2792
= 4652 1
+ 112 4583
+ 17 4656
+ 109 4596
+ 112 4658
= 4659 2792
= 4658 1
+ 112 4582
+ 17 4662
+ 109 4595
+ 112 4664
= 4665 2792
= 4664 1
+ 112 4581
+ 17 4668
+ 109 4594
+ 112 4670
= 4671 2792
spec 4517 2694 4518
refl 4669
law 4674
subst 4672 4668 4423 4673 4675
spec 4517 4581 4518
subst 4667 4669 4424 4676 4677
refl 4663
law 4679
subst 4666 4662 4424 4678 4680
spec 4517 4582 4518
subst 4661 4663 4425 4681 4682
refl 4657
law 4684
subst 4660 4656 4425 4683 4685
spec 4517 4583 4518
subst 4655 4657 4426 4686 4687
refl 4651
law 4689
subst 4654 4650 4426 4688 4690
spec 4517 4584 4518
subst 4649 4651 4427 4691 4692
refl 4645
law 4694
subst 4648 4644 4427 4693 4695
spec 4517 4585 4518
subst 4643 4645 4428 4696 4697
refl 4639
law 4699
subst 4642 4638 4428 4698 4700
spec 4517 4586 4518
subst 4637 4639 4429 4701 4702
refl 4633
law 4704
subst 4636 4632 4429 4703 4705
spec 4517 4587 4518
subst 4631 4633 4430 4706 4707
refl 4627
law 4709
subst 4630 4626 4430 4708 4710
spec 4517 4588 4518
subst 4625 4627 4431 4711 4712
refl 4621
law 4714
subst 4624 4620 4431 4713 4715
spec 4517 4589 4518
subst 4619 4621 4432 4716 4717
refl 4615
law 4719
subst 4618 4614 4432 4718 4720
spec 4517 4590 4518
subst 4613 4615 4433 4721 4722
refl 4609
law 4724
subst 4612 4608 4433 4723 4725
spec 4517 4591 4518
subst 4607 4609 4434 4726 4727
+ 2694 4413
+ 112 4729
+ 2725 4420
+ 109 4731
= 4732 2796
= 4731 1
+ 17 2693
+ 17 4735
+ 17 4736
+ 17 4737
+ 17 4738
+ 17 4739
+ 17 4740
+ 17 4741
+ 17 4742
+ 17 4743
+ 17 4744
+ 17 4745
+ 112 4746
+ 112 2724
+ 112 4748
+ 112 4749
+ 112 4750
+ 112 4751
+ 112 4752
+ 112 4753
+ 112 4754
+ 112 4755
+ 112 4756
+ 112 4757
+ 112 4758
+ 109 4759
= 4760 1
+ 112 4745
+ 17 4762
+ 109 4758
+ 112 4764
= 4765 2792
= 4764 1
+ 112 4744
+ 17 4768
+ 109 4757
+ 112 4770
= 4771 2792
= 4770 1
+ 112 4743
+ 17 4774
+ 109 4756
+ 112 4776
= 4777 2792
= 4776 1
+ 112 4742
+ 17 4780
+ 109 4755
+ 112 4782
= 4783 2792
= 4782 1
+ 112 4741
+ 17 4786
+ 109 4754
+ 112 4788
= 4789 2792
= 4788 1
+ 112 4740
+ 17 4792
+ 109 4753
+ 112 4794
= 4795 2792
= 4794 1
+ 112 4739
+ 17 4798
+ 109 4752
+ 112 4800
= 4801 2792
= 4800 1
+ 112 4738
+ 17 4804
+ 109 4751
+ 112 4806
= 4807 2792
= 4806 1
+ 112 4737
+ 17 4810
+ 109 4750
+ 112 4812
= 4813 2792
= 4812 1
+ 112 4736
+ 17 4816
+ 109 4749
+ 112 4818
= 4819 2792
= 4818 1
+ 112 4735
+ 17 4822
+ 109 4748
+ 112 4824
= 4825 2792
spec 4517 2693 4518
refl 4823
law 4828
subst 4826 4822 4581 4827 4829
spec 4517 4735 4518
subst 4821 4823 4582 4830 4831
refl 4817
law 4833
subst 4820 4816 4582 4832 4834
spec 4517 4736 4518
subst 4815 4817 4583 4835 4836
refl 4811
law 4838
subst 4814 4810 4583 4837 4839
spec 4517 4737 4518
subst 4809 4811 4584 4840 4841
refl 4805
law 4843
subst 4808 4804 4584 4842 4844
spec 4517 4738 4518
subst 4803 4805 4585 4845 4846
refl 4799
law 4848
subst 4802 4798 4585 4847 4849
spec 4517 4739 4518
subst 4797 4799 4586 4850 4851
refl 4793
law 4853
subst 4796 4792 4586 4852 4854
spec 4517 4740 4518
subst 4791 4793 4587 4855 4856
refl 4787
law 4858
subst 4790 4786 4587 4857 4859
spec 4517 4741 4518
subst 4785 4787 4588 4860 4861
refl 4781
law 4863
subst 4784 4780 4588 4862 4864
spec 4517 4742 4518
subst 4779 4781 4589 4865 4866
refl 4775
law 4868
subst 4778 4774 4589 4867 4869
spec 4517 4743 4518
subst 4773 4775 4590 4870 4871
refl 4769
law 4873
subst 4772 4768 4590 4872 4874
spec 4517 4744 4518
subst 4767 4769 4591 4875 4876
refl 4763
law 4878
subst 4766 4762 4591 4877 4879
spec 4517 4745 4518
subst 4761 4763 4592 4880 4881
+ 2693 4413
+ 112 4883
+ 2724 4420
+ 109 4885
= 4886 2796
= 4885 1
+ 17 2692
+ 17 4889
+ 17 4890
+ 17 4891
+ 17 4892
+ 17 4893
+ 17 4894
+ 17 4895
+ 17 4896
+ 17 4897
+ 17 4898
+ 17 4899
+ 112 4900
+ 112 2723
+ 112 4902
+ 112 4903
+ 112 4904
+ 112 4905
+ 112 4906
+ 112 4907
+ 112 4908
+ 112 4909
+ 112 4910
+ 112 4911
+ 112 4912
+ 109 4913
= 4914 1
+ 112 4899
+ 17 4916
+ 109 4912
+ 112 4918
= 4919 2792
= 4918 1
+ 112 4898
+ 17 4922
+ 109 4911
+ 112 4924
= 4925 2792
= 4924 1
+ 112 4897
+ 17 4928
+ 109 4910
+ 112 4930
= 4931 2792
= 4930 1
+ 112 4896
+ 17 4934
+ 109 4909
+ 112 4936
= 4937 2792
= 4936 1
+ 112 4895
+ 17 4940
+ 109 4908
+ 112 4942
= 4943 2792
= 4942 1
+ 112 4894
+ 17 4946
+ 109 4907
+ 112 4948
= 4949 2792
= 4948 1
+ 112 4893
+ 17 4952
+ 109 4906
+ 112 4954
= 4955 2792
= 4954 1
+ 112 4892
+ 17 4958
+ 109 4905
+ 112 4960
= 4961 2792
= 4960 1
+ 112 4891
+ 17 4964
+ 109 4904
+ 112 4966
= 4967 2792
= 4966 1
+ 112 4890
+ 17 4970
+ 109 4903
+ 112 4972
= 4973 2792
= 4972 1
+ 112 4889
+ 17 4976
+ 109 4902
+ 112 4978
= 4979 2792
spec 4517 2692 4518
refl 4977
law 4982
subst 4980 4976 4735 4981 4983
spec 4517 4889 4518
subst 4975 4977 4736 4984 4985
refl 4971
law 4987
subst 4974 4970 4736 4986 4988
spec 4517 4890 4518
subst 4969 4971 4737 4989 4990
refl 4965
law 4992
subst 4968 4964 4737 4991 4993
spec 4517 4891 4518
subst 4963 4965 4738 4994 4995
refl 4959
law 4997
subst 4962 4958 4738 4996 4998
spec 4517 4892 4518
subst 4957 4959 4739 4999 5000
refl 4953
law 5002
subst 4956 4952 4739 5001 5003
spec 4517 4893 4518
subst 4951 4953 4740 5004 5005
refl 4947
law 5007
subst 4950 4946 4740 5006 5008
spec 4517 4894 4518
subst 4945 4947 4741 5009 5010
refl 4941
law 5012
subst 4944 4940 4741 5011 5013
spec 4517 4895 4518
subst 4939 4941 4742 5014 5015
refl 4935
law 5017
subst 4938 4934 4742 5016 5018
spec 4517 4896 4518
subst 4933 4935 4743 5019 5020
refl 4929
law 5022
subst 4932 4928 4743 5021 5023
spec 4517 4897 4518
subst 4927 4929 4744 5024 5025
refl 4923
law 5027
subst 4926 4922 4744 5026 5028
spec 4517 4898 4518
subst 4921 4923 4745 5029 5030
refl 4917
law 5032
subst 4920 4916 4745 5031 5033
spec 4517 4899 4518
subst 4915 4917 4746 5034 5035
+ 2692 4413
+ 112 5037
+ 2723 4420
+ 109 5039
= 5040 2796
= 5039 1
+ 17 112
+ 17 5043
+ 17 5044
+ 17 5045
+ 17 5046
+ 17 5047
+ 17 5048
+ 17 5049
+ 17 5050
+ 17 5051
+ 17 5052
+ 17 5053
+ 112 5054
+ 112 109
+ 112 5056
+ 112 5057
+ 112 5058
+ 112 5059
+ 112 5060
+ 112 5061
+ 112 5062
+ 112 5063
+ 112 5064
+ 112 5065
+ 112 5066
+ 109 5067
= 5068 1
+ 112 5053
+ 17 5070
+ 109 5066
+ 112 5072
= 5073 2792
= 5072 1
+ 112 5052
+ 17 5076
+ 109 5065
+ 112 5078
= 5079 2792
= 5078 1
+ 112 5051
+ 17 5082
+ 109 5064
+ 112 5084
= 5085 2792
= 5084 1
+ 112 5050
+ 17 5088
+ 109 5063
+ 112 5090
= 5091 2792
= 5090 1
+ 112 5049
+ 17 5094
+ 109 5062
+ 112 5096
= 5097 2792
= 5096 1
+ 112 5048
+ 17 5100
+ 109 5061
+ 112 5102
= 5103 2792
= 5102 1
+ 112 5047
+ 17 5106
+ 109 5060
+ 112 5108
= 5109 2792
= 5108 1
+ 112 5046
+ 17 5112
+ 109 5059
+ 112 5114
= 5115 2792
= 5114 1
+ 112 5045
+ 17 5118
+ 109 5058
+ 112 5120
= 5121 2792
= 5120 1
+ 112 5044
+ 17 5124
+ 109 5057
+ 112 5126
= 5127 2792
= 5126 1
+ 112 5043
+ 17 5130
+ 109 5056
+ 112 5132
= 5133 2792
spec 4517 112 4518
refl 5131
law 5136
subst 5134 5130 4889 5135 5137
spec 4517 5043 4518
subst 5129 5131 4890 5138 5139
refl 5125
law 5141
subst 5128 5124 4890 5140 5142
spec 4517 5044 4518
subst 5123 5125 4891 5143 5144
refl 5119
law 5146
subst 5122 5118 4891 5145 5147
spec 4517 5045 4518
subst 5117 5119 4892 5148 5149
refl 5113
law 5151
subst 5116 5112 4892 5150 5152
spec 4517 5046 4518
subst 5111 5113 4893 5153 5154
refl 5107
law 5156
subst 5110 5106 4893 5155 5157
spec 4517 5047 4518
subst 5105 5107 4894 5158 5159
refl 5101
law 5161
subst 5104 5100 4894 5160 5162
spec 4517 5048 4518
subst 5099 5101 4895 5163 5164
refl 5095
law 5166
subst 5098 5094 4895 5165 5167
spec 4517 5049 4518
subst 5093 5095 4896 5168 5169
refl 5089
law 5171
subst 5092 5088 4896 5170 5172
spec 4517 5050 4518
subst 5087 5089 4897 5173 5174
refl 5083
law 5176
subst 5086 5082 4897 5175 5177
spec 4517 5051 4518
subst 5081 5083 4898 5178 5179
refl 5077
law 5181
subst 5080 5076 4898 5180 5182
spec 4517 5052 4518
subst 5075 5077 4899 5183 5184
refl 5071
law 5186
subst 5074 5070 4899 5185 5187
spec 4517 5053 4518
subst 5069 5071 4900 5188 5189
+ 112 4413
+ 112 5191
+ 109 4420
+ 109 5193
= 5194 2796
= 5193 1
+ 112 4412
+ 17 5197
+ 109 4419
+ 112 5199
= 5200 2792
= 5199 1
+ 112 4411
+ 17 5203
+ 109 4418
+ 112 5205
= 5206 2792
= 5205 1
+ 112 4410
+ 17 5209
+ 109 4417
+ 112 5211
= 5212 2792
= 5211 1
+ 112 4409
+ 17 5215
+ 109 4416
+ 112 5217
= 5218 2792
= 5217 1
+ 112 4408
+ 17 5221
+ 109 4415
+ 112 5223
= 5224 2792
= 5223 1
+ 112 4407
+ 17 5227
+ 109 2696
+ 112 5229
= 5230 2792
= 5229 1
+ 112 4406
+ 17 5233
+ 109 2695
+ 112 5235
= 5236 2792
= 5235 1
+ 112 4405
+ 17 5239
+ 109 2694
+ 112 5241
= 5242 2792
= 5241 1
+ 112 4404
+ 17 5245
+ 109 2693
+ 112 5247
= 5248 2792
= 5247 1
+ 112 4403
+ 17 5251
+ 109 2692
+ 112 5253
= 5254 2792
= 5253 1
+ 17 153
+ 109 112
+ 112 5258
= 5259 2792
spec 4086 17 4087
refl 5257
law 5262
subst 5260 153 5043 5261 5263
spec 4517 17 4518
subst 5256 5257 5044 5264 5265
refl 5252
law 5267
subst 5255 5251 5044 5266 5268
spec 4517 4403 4518
subst 5250 5252 5045 5269 5270
refl 5246
law 5272
subst 5249 5245 5045 5271 5273
spec 4517 4404 4518
subst 5244 5246 5046 5274 5275
refl 5240
law 5277
subst 5243 5239 5046 5276 5278
spec 4517 4405 4518
subst 5238 5240 5047 5279 5280
refl 5234
law 5282
subst 5237 5233 5047 5281 5283
spec 4517 4406 4518
subst 5232 5234 5048 5284 5285
refl 5228
law 5287
subst 5231 5227 5048 5286 5288
spec 4517 4407 4518
subst 5226 5228 5049 5289 5290
refl 5222
law 5292
subst 5225 5221 5049 5291 5293
spec 4517 4408 4518
subst 5220 5222 5050 5294 5295
refl 5216
law 5297
subst 5219 5215 5050 5296 5298
spec 4517 4409 4518
subst 5214 5216 5051 5299 5300
refl 5210
law 5302
subst 5213 5209 5051 5301 5303
spec 4517 4410 4518
subst 5208 5210 5052 5304 5305
refl 5204
law 5307
subst 5207 5203 5052 5306 5308
spec 4517 4411 4518
subst 5202 5204 5053 5309 5310
refl 5198
law 5312
subst 5201 5197 5053 5311 5313
spec 4517 4412 4518
subst 5196 5198 5054 5314 5315
refl 5192
law 5317
subst 5195 5191 5054 5316 5318
spec 4119 4413 4125
subst 5042 5192 5055 5319 5320
subst 5042 5055 4900 5190 5321
refl 5038
law 5323
subst 5041 5037 4900 5322 5324
spec 4134 4413 4135
subst 4888 5038 4901 5325 5326
subst 4888 4901 4746 5036 5327
refl 4884
law 5329
subst 4887 4883 4746 5328 5330
spec 4144 4413 4145
subst 4734 4884 4747 5331 5332
subst 4734 4747 4592 4882 5333
refl 4730
law 5335
subst 4733 4729 4592 5334 5336
spec 4154 4413 4155
subst 4580 4730 4593 5337 5338
subst 4580 4593 4434 4728 5339
refl 4576
law 5341
subst 4579 4575 4434 5340 5342
spec 4164 4413 4165
subst 4422 4576 4435 5343 5344
subst 4422 4435 2708 4574 5345
+ 2696 715
+ 2727 750
= 5348 4162
= 750 1
* 831 17
* 831 112
= 5352 1
* 51 17
* 830 17
+ 5354 5355
* 51 112
* 830 112
+ 5357 5358
= 5359 1
+ 17 5355
+ 112 5358
= 5362 2792
= 5358 1
* 829 17
+ 5354 5365
* 829 112
+ 5357 5367
= 5368 1
+ 17 5365
+ 112 5367
= 5371 2792
= 5367 1
* 828 17
+ 5354 5374
* 828 112
+ 5357 5376
= 5377 1
+ 17 5374
+ 112 5376
= 5380 2792
= 5376 1
* 827 17
+ 5354 5383
* 827 112
+ 5357 5385
= 5386 1
+ 17 5383
+ 112 5385
= 5389 2792
= 5385 1
* 826 17
+ 5354 5392
* 826 112
+ 5357 5394
= 5395 1
+ 17 5392
+ 112 5394
= 5398 2792
= 5394 1
* 825 17
+ 5354 5401
* 825 112
+ 5357 5403
= 5404 1
+ 17 5401
+ 112 5403
= 5407 2792
= 5403 1
* 824 17
+ 5354 5410
* 824 112
+ 5357 5412
= 5413 1
+ 17 5410
+ 112 5412
= 5416 2792
= 5412 1
* 823 17
+ 5354 5419
* 823 112
+ 5357 5421
= 5422 1
+ 17 5419
+ 112 5421
= 5425 2792
= 5421 1
* 822 17
+ 5354 5428
* 822 112
+ 5357 5430
= 5431 1
+ 17 5428
+ 112 5430
= 5434 2792
= 5430 1
* 821 17
+ 5354 5437
* 821 112
+ 5357 5439
= 5440 1
+ 17 5437
+ 112 5439
= 5443 2792
= 5439 1
+ 5354 5354
+ 5357 5357
= 5447 1
+ 17 5354
+ 112 5357
= 5450 2792
spec 53 17 441
refl 5449
law 5453
subst 5451 5354 17 5452 5454
+ 1 5357
= 5447 5456
refl 5446
law 5458
subst 5457 5354 17 5452 5459
subst 5448 5449 4403 5455 5460
spec 2162 17 2168
subst 5445 5446 4403 5461 5462
refl 5442
law 5464
subst 5444 5437 4403 5463 5465
+ 1 5439
= 5440 5467
refl 5438
law 5469
subst 5468 5354 17 5452 5470
subst 5441 5442 4404 5466 5471
spec 2183 17 2184
subst 5436 5438 4404 5472 5473
refl 5433
law 5475
subst 5435 5428 4404 5474 5476
+ 1 5430
= 5431 5478
refl 5429
law 5480
subst 5479 5354 17 5452 5481
subst 5432 5433 4405 5477 5482
spec 2199 17 2200
subst 5427 5429 4405 5483 5484
refl 5424
law 5486
subst 5426 5419 4405 5485 5487
+ 1 5421
= 5422 5489
refl 5420
law 5491
subst 5490 5354 17 5452 5492
subst 5423 5424 4406 5488 5493
spec 2215 17 2216
subst 5418 5420 4406 5494 5495
refl 5415
law 5497
subst 5417 5410 4406 5496 5498
+ 1 5412
= 5413 5500
refl 5411
law 5502
subst 5501 5354 17 5452 5503
subst 5414 5415 4407 5499 5504
spec 4388 17 4389
subst 5409 5411 4407 5505 5506
refl 5406
law 5508
subst 5408 5401 4407 5507 5509
+ 1 5403
= 5404 5511
refl 5402
law 5513
subst 5512 5354 17 5452 5514
subst 5405 5406 4408 5510 5515
* 826 1
+ 52 4297
= 5517 5518
spec 2166 825 2167
spec 5519 17 5520
subst 5400 5402 4408 5516 5521
refl 5397
law 5523
subst 5399 5392 4408 5522 5524
+ 1 5394
= 5395 5526
refl 5393
law 5528
subst 5527 5354 17 5452 5529
subst 5396 5397 4409 5525 5530
* 827 1
+ 52 5517
= 5532 5533
spec 2166 826 2167
spec 5534 17 5535
subst 5391 5393 4409 5531 5536
refl 5388
law 5538
subst 5390 5383 4409 5537 5539
+ 1 5385
= 5386 5541
refl 5384
law 5543
subst 5542 5354 17 5452 5544
subst 5387 5388 4410 5540 5545
* 828 1
+ 52 5532
= 5547 5548
spec 2166 827 2167
spec 5549 17 5550
subst 5382 5384 4410 5546 5551
refl 5379
law 5553
subst 5381 5374 4410 5552 5554
+ 1 5376
= 5377 5556
refl 5375
law 5558
subst 5557 5354 17 5452 5559
subst 5378 5379 4411 5555 5560
* 829 1
+ 52 5547
= 5562 5563
spec 2166 828 2167
spec 5564 17 5565
subst 5373 5375 4411 5561 5566
refl 5370
law 5568
subst 5372 5365 4411 5567 5569
+ 1 5367
= 5368 5571
refl 5366
law 5573
subst 5572 5354 17 5452 5574
subst 5369 5370 4412 5570 5575
* 830 1
+ 52 5562
= 5577 5578
spec 2166 829 2167
spec 5579 17 5580
subst 5364 5366 4412 5576 5581
refl 5361
law 5583
subst 5363 5355 4412 5582 5584
+ 1 5358
= 5359 5586
refl 5356
law 5588
subst 5587 5354 17 5452 5589
subst 5360 5361 4413 5585 5590
* 831 1
+ 52 5577
= 5592 5593
spec 2166 830 2167
spec 5594 17 5595
subst 5353 5356 4413 5591 5596
* 1 112
= 750 5598
refl 715
law 5600
subst 5599 171 831 1786 5601
subst 5350 5351 4413 5597 5602
refl 5347
law 5604
subst 5349 715 4413 5603 5605
+ 1 750
= 751 5607
= 247 1
* 825 109
= 5610 1
* 824 109
+ 110 5612
= 5613 1
+ 109 5612
= 5615 2796
= 5612 1
* 823 109
+ 110 5618
= 5619 1
+ 109 5618
= 5621 2796
= 5618 1
* 822 109
+ 110 5624
= 5625 1
+ 109 5624
= 5627 2796
= 5624 1
* 821 109
+ 110 5630
= 5631 1
+ 109 5630
= 5633 2796
= 5630 1
+ 110 110
= 5636 1
+ 109 110
= 5638 2796
spec 53 112 441
refl 5450
law 5641
subst 5639 5357 112 5640 5642
+ 1 110
= 5636 5644
refl 5447
law 5646
subst 5645 5357 112 5640 5647
subst 5637 5450 2692 5643 5648
spec 2162 112 2168
subst 5635 5447 2692 5649 5650
refl 5443
law 5652
subst 5634 5439 2692 5651 5653
+ 1 5630
= 5631 5655
refl 5440
law 5657
subst 5656 5357 112 5640 5658
subst 5632 5443 2693 5654 5659
spec 2183 112 2184
subst 5629 5440 2693 5660 5661
refl 5434
law 5663
subst 5628 5430 2693 5662 5664
+ 1 5624
= 5625 5666
refl 5431
law 5668
subst 5667 5357 112 5640 5669
subst 5626 5434 2694 5665 5670
spec 2199 112 2200
subst 5623 5431 2694 5671 5672
refl 5425
law 5674
subst 5622 5421 2694 5673 5675
+ 1 5618
= 5619 5677
refl 5422
law 5679
subst 5678 5357 112 5640 5680
subst 5620 5425 2695 5676 5681
spec 2215 112 2216
subst 5617 5422 2695 5682 5683
refl 5416
law 5685
subst 5616 5412 2695 5684 5686
+ 1 5612
= 5613 5688
refl 5413
law 5690
subst 5689 5357 112 5640 5691
subst 5614 5416 2696 5687 5692
spec 4388 112 4389
subst 5611 5413 2696 5693 5694
* 1 109
= 247 5696
refl 223
law 5698
subst 5697 95 825 1756 5699
subst 5609 5403 2696 5695 5700
refl 719
law 5702
subst 5608 223 2696 5701 5703
subst 4402 5347 4414 5606 5704
subst 4402 4414 2708 5346 5705
refl 726
law 5707
subst 4401 719 2708 5706 5708
subst 2716 4293 2722 4399 5709
subst 2716 2722 2714 4292 5710
subst 2715 726 2714 5711 5708
+ 1 5044
* 825 5713
+ 5 5057
* 825 5715
= 5716 1
+ 1 4432
+ 1 5718
+ 1 5719
+ 1 5720
+ 1 5721
+ 5713 5722
+ 5 4445
+ 5 5724
+ 5 5725
+ 5 5726
+ 5 5727
+ 5715 5728
= 5729 1
+ 5044 5722
+ 1 5731
+ 5057 5728
+ 5 5733
= 5734 8
= 5733 1
+ 5043 5722
+ 17 5737
+ 5056 5728
+ 112 5739
= 5740 2792
= 5739 1
+ 112 5722
+ 17 5743
+ 109 5728
+ 112 5745
= 5746 2792
= 5745 1
+ 112 5721
+ 1 5749
+ 109 5727
+ 5 5751
= 5752 8
= 5751 1
+ 112 5720
+ 1 5755
+ 109 5726
+ 5 5757
= 5758 8
= 5757 1
+ 112 5719
+ 1 5761
+ 109 5725
+ 5 5763
= 5764 8
= 5763 1
+ 112 5718
+ 1 5767
+ 109 5724
+ 5 5769
= 5770 8
= 5769 1
+ 1 4456
+ 5 4458
= 5774 8
refl 5773
law 5776
subst 5775 4456 2706 4564 5777
spec 2798 4432 3720
subst 5772 5773 2834 5778 5779
refl 5768
law 5781
subst 5771 5767 2834 5780 5782
spec 2798 5718 3720
subst 5766 5768 2835 5783 5784
refl 5762
law 5786
subst 5765 5761 2835 5785 5787
spec 2798 5719 3720
subst 5760 5762 2836 5788 5789
refl 5756
law 5791
subst 5759 5755 2836 5790 5792
spec 2798 5720 3720
subst 5754 5756 2837 5793 5794
refl 5750
law 5796
subst 5753 5749 2837 5795 5797
spec 2798 5721 3720
subst 5748 5750 2838 5798 5799
refl 5744
law 5801
subst 5747 5743 2838 5800 5802
+ 5056 1
= 5804 4516
spec 4177 112 4178
spec 5805 5722 5806
subst 5742 5744 2849 5803 5807
subst 5742 2849 2751 2898 5808
refl 5738
law 5810
subst 5741 5737 2751 5809 5811
+ 5057 1
+ 112 5804
= 5813 5814
spec 4177 5043 4178
spec 5815 5722 5816
subst 5736 5738 2762 5812 5817
subst 5736 2762 2713 2822 5818
refl 5732
law 5820
subst 5735 5731 2713 5819 5821
+ 5715 1
+ 5 5813
= 5823 5824
spec 23 1 441
spec 22 5044 5826
spec 5825 5722 5827
subst 5730 5732 2714 5822 5828
* 51 5713
* 824 5713
+ 5830 5831
* 51 5715
* 824 5715
+ 5833 5834
= 5835 1
+ 5713 5831
+ 5715 5834
= 5838 5823
= 5834 1
+ 1 4588
+ 1 5841
+ 1 5842
+ 1 5843
+ 5713 5844
+ 5 4601
+ 5 5846
+ 5 5847
+ 5 5848
+ 5715 5849
= 5850 1
+ 5044 5844
+ 1 5852
+ 5057 5849
+ 5 5854
= 5855 8
= 5854 1
+ 1 4431
+ 1 5858
+ 1 5859
+ 1 5860
+ 17 5861
+ 5 4444
+ 5 5863
+ 5 5864
+ 5 5865
+ 112 5866
= 5867 1
+ 17 5860
+ 1 5869
+ 112 5865
+ 5 5871
= 5872 8
= 5871 1
+ 17 5859
+ 1 5875
+ 112 5864
+ 5 5877
= 5878 8
= 5877 1
+ 17 5858
+ 1 5881
+ 112 5863
+ 5 5883
= 5884 8
spec 2794 4431 2801
refl 5882
law 5887
subst 5885 5881 5718 5886 5888
spec 2794 5858 2801
subst 5880 5882 5719 5889 5890
refl 5876
law 5892
subst 5879 5875 5719 5891 5893
spec 2794 5859 2801
subst 5874 5876 5720 5894 5895
refl 5870
law 5897
subst 5873 5869 5720 5896 5898
spec 2794 5860 2801
subst 5868 5870 5721 5899 5900
+ 5043 5844
+ 17 5902
+ 5056 5849
+ 112 5904
= 5905 2792
= 5904 1
+ 1 4430
+ 1 5908
+ 1 5909
+ 1 5910
+ 17 5911
+ 5 4443
+ 5 5913
+ 5 5914
+ 5 5915
+ 112 5916
= 5917 1
+ 17 5910
+ 1 5919
+ 112 5915
+ 5 5921
= 5922 8
= 5921 1
+ 17 5909
+ 1 5925
+ 112 5914
+ 5 5927
= 5928 8
= 5927 1
+ 17 5908
+ 1 5931
+ 112 5913
+ 5 5933
= 5934 8
spec 2794 4430 2801
refl 5932
law 5937
subst 5935 5931 5858 5936 5938
spec 2794 5908 2801
subst 5930 5932 5859 5939 5940
refl 5926
law 5942
subst 5929 5925 5859 5941 5943
spec 2794 5909 2801
subst 5924 5926 5860 5944 5945
refl 5920
law 5947
subst 5923 5919 5860 5946 5948
spec 2794 5910 2801
subst 5918 5920 5861 5949 5950
+ 112 5844
+ 17 5952
+ 109 5849
+ 112 5954
= 5955 2792
= 5954 1
+ 112 5843
+ 1 5958
+ 109 5848
+ 5 5960
= 5961 8
= 5960 1
+ 112 5842
+ 1 5964
+ 109 5847
+ 5 5966
= 5967 8
= 5966 1
+ 112 5841
+ 1 5970
+ 109 5846
+ 5 5972
= 5973 8
= 5972 1
+ 1 4626
+ 5 4628
= 5977 8
refl 5976
law 5979
subst 5978 4626 4430 4708 5980
spec 2798 4588 3720
subst 5975 5976 5908 5981 5982
refl 5971
law 5984
subst 5974 5970 5908 5983 5985
spec 2798 5841 3720
subst 5969 5971 5909 5986 5987
refl 5965
law 5989
subst 5968 5964 5909 5988 5990
spec 2798 5842 3720
subst 5963 5965 5910 5991 5992
refl 5959
law 5994
subst 5962 5958 5910 5993 5995
spec 2798 5843 3720
subst 5957 5959 5911 5996 5997
refl 5953
law 5999
subst 5956 5952 5911 5998 6000
spec 5805 5844 5806
subst 5907 5953 5912 6001 6002
subst 5907 5912 5861 5951 6003
refl 5903
law 6005
subst 5906 5902 5861 6004 6006
spec 5815 5844 5816
subst 5857 5903 5862 6007 6008
subst 5857 5862 5721 5901 6009
refl 5853
law 6011
subst 5856 5852 5721 6010 6012
spec 5825 5844 5827
subst 5851 5853 5722 6013 6014
* 823 5713
+ 5830 6016
* 823 5715
+ 5833 6018
= 6019 1
+ 5713 6016
+ 5715 6018
= 6022 5823
= 6018 1
+ 1 4740
+ 1 6025
+ 1 6026
+ 5713 6027
+ 5 4753
+ 5 6029
+ 5 6030
+ 5715 6031
= 6032 1
+ 5044 6027
+ 1 6034
+ 5057 6031
+ 5 6036
= 6037 8
= 6036 1
+ 1 4587
+ 1 6040
+ 1 6041
+ 17 6042
+ 5 4600
+ 5 6044
+ 5 6045
+ 112 6046
= 6047 1
+ 17 6041
+ 1 6049
+ 112 6045
+ 5 6051
= 6052 8
= 6051 1
+ 17 6040
+ 1 6055
+ 112 6044
+ 5 6057
= 6058 8
spec 2794 4587 2801
refl 6056
law 6061
subst 6059 6055 5841 6060 6062
spec 2794 6040 2801
subst 6054 6056 5842 6063 6064
refl 6050
law 6066
subst 6053 6049 5842 6065 6067
spec 2794 6041 2801
subst 6048 6050 5843 6068 6069
+ 5043 6027
+ 17 6071
+ 5056 6031
+ 112 6073
= 6074 2792
= 6073 1
+ 1 4586
+ 1 6077
+ 1 6078
+ 17 6079
+ 5 4599
+ 5 6081
+ 5 6082
+ 112 6083
= 6084 1
+ 17 6078
+ 1 6086
+ 112 6082
+ 5 6088
= 6089 8
= 6088 1
+ 17 6077
+ 1 6092
+ 112 6081
+ 5 6094
= 6095 8
spec 2794 4586 2801
refl 6093
law 6098
subst 6096 6092 6040 6097 6099
spec 2794 6077 2801
subst 6091 6093 6041 6100 6101
refl 6087
law 6103
subst 6090 6086 6041 6102 6104
spec 2794 6078 2801
subst 6085 6087 6042 6105 6106
+ 112 6027
+ 17 6108
+ 109 6031
+ 112 6110
= 6111 2792
= 6110 1
+ 112 6026
+ 1 6114
+ 109 6030
+ 5 6116
= 6117 8
= 6116 1
+ 112 6025
+ 1 6120
+ 109 6029
+ 5 6122
= 6123 8
= 6122 1
+ 1 4792
+ 5 4794
= 6127 8
refl 6126
law 6129
subst 6128 4792 4586 4852 6130
spec 2798 4740 3720
subst 6125 6126 6077 6131 6132
refl 6121
law 6134
subst 6124 6120 6077 6133 6135
spec 2798 6025 3720
subst 6119 6121 6078 6136 6137
refl 6115
law 6139
subst 6118 6114 6078 6138 6140
spec 2798 6026 3720
subst 6113 6115 6079 6141 6142
refl 6109
law 6144
subst 6112 6108 6079 6143 6145
spec 5805 6027 5806
subst 6076 6109 6080 6146 6147
subst 6076 6080 6042 6107 6148
refl 6072
law 6150
subst 6075 6071 6042 6149 6151
spec 5815 6027 5816
subst 6039 6072 6043 6152 6153
subst 6039 6043 5843 6070 6154
refl 6035
law 6156
subst 6038 6034 5843 6155 6157
spec 5825 6027 5827
subst 6033 6035 5844 6158 6159
* 822 5713
+ 5830 6161
* 822 5715
+ 5833 6163
= 6164 1
+ 5713 6161
+ 5715 6163
= 6167 5823
= 6163 1
+ 1 4892
+ 1 6170
+ 5713 6171
+ 5 4905
+ 5 6173
+ 5715 6174
= 6175 1
+ 5044 6171
+ 1 6177
+ 5057 6174
+ 5 6179
= 6180 8
= 6179 1
+ 1 4739
+ 1 6183
+ 17 6184
+ 5 4752
+ 5 6186
+ 112 6187
= 6188 1
+ 17 6183
+ 1 6190
+ 112 6186
+ 5 6192
= 6193 8
spec 2794 4739 2801
refl 6191
law 6196
subst 6194 6190 6025 6195 6197
spec 2794 6183 2801
subst 6189 6191 6026 6198 6199
+ 5043 6171
+ 17 6201
+ 5056 6174
+ 112 6203
= 6204 2792
= 6203 1
+ 1 4738
+ 1 6207
+ 17 6208
+ 5 4751
+ 5 6210
+ 112 6211
= 6212 1
+ 17 6207
+ 1 6214
+ 112 6210
+ 5 6216
= 6217 8
spec 2794 4738 2801
refl 6215
law 6220
subst 6218 6214 6183 6219 6221
spec 2794 6207 2801
subst 6213 6215 6184 6222 6223
+ 112 6171
+ 17 6225
+ 109 6174
+ 112 6227
= 6228 2792
= 6227 1
+ 112 6170
+ 1 6231
+ 109 6173
+ 5 6233
= 6234 8
= 6233 1
+ 1 4958
+ 5 4960
= 6238 8
refl 6237
law 6240
subst 6239 4958 4738 4996 6241
spec 2798 4892 3720
subst 6236 6237 6207 6242 6243
refl 6232
law 6245
subst 6235 6231 6207 6244 6246
spec 2798 6170 3720
subst 6230 6232 6208 6247 6248
refl 6226
law 6250
subst 6229 6225 6208 6249 6251
spec 5805 6171 5806
subst 6206 6226 6209 6252 6253
subst 6206 6209 6184 6224 6254
refl 6202
law 6256
subst 6205 6201 6184 6255 6257
spec 5815 6171 5816
subst 6182 6202 6185 6258 6259
subst 6182 6185 6026 6200 6260
refl 6178
law 6262
subst 6181 6177 6026 6261 6263
spec 5825 6171 5827
subst 6176 6178 6027 6264 6265
* 821 5713
+ 5830 6267
* 821 5715
+ 5833 6269
= 6270 1
+ 5713 6267
+ 5715 6269
= 6273 5823
= 6269 1
+ 5713 5713
+ 5715 5715
= 6277 1
+ 5044 5713
+ 1 6279
+ 5057 5715
+ 5 6281
= 6282 8
= 6281 1
+ 1 4891
+ 17 6285
spec 2794 4891 2801
+ 5043 5713
+ 17 6288
+ 5056 5715
+ 112 6290
= 6291 2792
= 6290 1
+ 1 4890
+ 17 6294
spec 2794 4890 2801
+ 112 5713
+ 17 6297
+ 109 5715
+ 112 6299
= 6300 2792
= 6299 1
+ 1 5124
+ 5 5126
= 6304 8
refl 6303
law 6306
subst 6305 5124 4890 5140 6307
spec 2798 5044 3720
subst 6302 6303 6294 6308 6309
refl 6298
law 6311
subst 6301 6297 6294 6310 6312
spec 5805 5713 5806
subst 6293 6298 6295 6313 6314
subst 6293 6295 6285 6296 6315
refl 6289
law 6317
subst 6292 6288 6285 6316 6318
spec 5815 5713 5816
subst 6284 6289 6286 6319 6320
subst 6284 6286 6170 6287 6321
refl 6280
law 6323
subst 6283 6279 6170 6322 6324
spec 5825 5713 5827
subst 6278 6280 6171 6325 6326
+ 5830 5830
+ 5833 5833
= 6329 1
+ 5713 5830
+ 5715 5833
= 6332 5823
= 5833 1
* 51 5044
+ 52 6335
* 51 5057
+ 2099 6337
= 6338 1
+ 1 6335
+ 5 6337
= 6341 8
= 6337 1
* 51 5043
+ 5354 6344
* 51 5056
+ 5357 6346
= 6347 1
+ 17 6344
+ 112 6346
= 6350 2792
= 6346 1
+ 5354 5357
+ 5357 110
= 6354 1
+ 17 5357
+ 112 110
= 6357 2792
refl 6356
law 6359
subst 6358 5357 112 5640 6360
= 6354 5644
refl 6353
law 6363
subst 6362 5354 17 5452 6364
subst 6355 6356 5043 6361 6365
* 51 2792
+ 5357 52
= 6367 6368
spec 2102 17 2103
spec 6369 112 6370
subst 6352 6353 5043 6366 6371
refl 6349
law 6373
subst 6351 6344 5043 6372 6374
+ 1 6346
= 6347 6376
refl 6345
law 6378
subst 6377 5354 17 5452 6379
subst 6348 6349 5044 6375 6380
spec 6369 5043 6370
subst 6343 6345 5044 6381 6382
refl 6340
law 6384
subst 6342 6335 5044 6383 6385
+ 1 6337
= 6338 6387
refl 6336
law 6389
subst 6388 52 1 4334 6390
subst 6339 6340 5713 6386 6391
spec 2102 1 2103
spec 2101 5044 6393
subst 6334 6336 5713 6392 6394
refl 6331
law 6396
subst 6333 5830 5713 6395 6397
+ 1 5833
= 6329 6399
refl 6328
law 6401
subst 6400 5830 5713 6395 6402
subst 6330 6331 6276 6398 6403
spec 2162 5713 2168
subst 6275 6328 6276 6404 6405
subst 6275 6276 6171 6327 6406
refl 6272
law 6408
subst 6274 6267 6171 6407 6409
+ 1 6269
= 6270 6411
refl 6268
law 6413
subst 6412 5830 5713 6395 6414
subst 6271 6272 6172 6410 6415
spec 2183 5713 2184
subst 6169 6268 6172 6416 6417
subst 6169 6172 6027 6266 6418
refl 6166
law 6420
subst 6168 6161 6027 6419 6421
+ 1 6163
= 6164 6423
refl 6162
law 6425
subst 6424 5830 5713 6395 6426
subst 6165 6166 6028 6422 6427
spec 2199 5713 2200
subst 6024 6162 6028 6428 6429
subst 6024 6028 5844 6160 6430
refl 6021
law 6432
subst 6023 6016 5844 6431 6433
+ 1 6018
= 6019 6435
refl 6017
law 6437
subst 6436 5830 5713 6395 6438
subst 6020 6021 5845 6434 6439
spec 2215 5713 2216
subst 5840 6017 5845 6440 6441
subst 5840 5845 5722 6015 6442
refl 5837
law 6444
subst 5839 5831 5722 6443 6445
+ 1 5834
= 5835 6447
refl 5832
law 6449
subst 6448 5830 5713 6395 6450
subst 5836 5837 5723 6446 6451
spec 4388 5713 4389
subst 5717 5832 5723 6452 6453
subst 5717 5723 2714 5829 6454
* 825 134
* 825 2640
= 6457 4297
= 2640 1
+ 5044 1
+ 5057 5
= 6461 1
+ 1 5043
+ 17 6463
spec 2794 5043 2801
+ 5043 1
+ 17 6466
+ 5056 5
+ 112 6468
= 6469 2792
= 6468 1
+ 17 3981
spec 2794 112 2801
+ 17 2792
+ 112 4082
= 6475 2792
refl 6474
law 6477
subst 6476 2792 3981 4088 6478
spec 5805 1 5806
subst 6471 6474 6472 6479 6480
subst 6471 6472 6463 6473 6481
refl 6467
law 6483
subst 6470 6466 6463 6482 6484
spec 5815 1 5816
subst 6462 6467 6464 6485 6486
subst 6462 6464 5713 6465 6487
= 2640 13
= 211 1
= 211 2796
= 163 1
= 163 5598
refl 132
law 6494
subst 6493 88 821 1736 6495
subst 6492 5437 4403 5463 6496
refl 133
law 6498
subst 6491 132 4403 6497 6499
subst 6490 5251 5044 5266 6500
refl 134
law 6502
subst 6489 133 5044 6501 6503
subst 6459 6460 5713 6488 6504
refl 6456
law 6506
subst 6458 134 5713 6505 6507
= 2689 2662
refl 2651
law 6510
subst 6509 95 825 1756 6511
subst 2691 6456 5714 6508 6512
subst 2691 5714 2714 6455 6513
subst 2691 2714 726 5712 6514
subst 2690 2651 726 6515 6511
+ 778 1
= 6517 779
= 1 2648
= 2648 1
* 95 90
* 6521 121
* 6521 214
= 6523 2297
= 6521 1
= 1 183
subst 6526 183 843 1846 1843
* 825 823
= 6528 1
* 824 823
+ 2063 6530
= 6531 1
+ 823 6530
= 6533 985
= 6530 1
+ 823 835
= 6536 1
+ 822 835
+ 51 6538
= 6539 856
= 6538 1
+ 821 835
+ 51 6542
= 6543 856
spec 964 835 971
refl 6543
law 6546
subst 6544 6542 837 6545 6547
spec 978 835 979
subst 6541 6543 838 6548 6549
refl 6539
law 6551
subst 6540 6538 838 6550 6552
spec 987 835 988
subst 6537 6539 839 6553 6554
* 823 823
+ 2063 6556
= 6557 1
+ 823 6556
= 6559 985
= 6556 1
* 822 823
+ 2063 6562
= 6563 1
+ 823 6562
= 6565 985
= 6562 1
+ 823 827
= 6568 1
+ 822 827
+ 51 6570
= 6571 856
= 6570 1
+ 821 827
+ 51 6574
= 6575 856
spec 964 827 971
refl 6575
law 6578
subst 6576 6574 829 6577 6579
spec 978 827 979
subst 6573 6575 830 6580 6581
refl 6571
law 6583
subst 6572 6570 830 6582 6584
spec 987 827 988
subst 6569 6571 831 6585 6586
* 821 823
+ 2063 6588
= 6589 1
+ 823 6588
= 6591 985
= 6588 1
+ 823 823
= 6594 1
+ 822 823
+ 51 6596
= 6597 856
= 6596 1
+ 821 823
+ 51 6600
= 6601 856
spec 964 823 971
refl 6601
law 6604
subst 6602 6600 825 6603 6605
spec 978 823 979
subst 6599 6601 826 6606 6607
refl 6597
law 6609
subst 6598 6596 826 6608 6610
spec 987 823 988
subst 6595 6597 827 6611 6612
+ 2063 2063
= 6614 1
+ 823 2063
= 6616 985
refl 6616
law 6618
subst 6617 2063 823 2128 6619
= 6614 2132
refl 6614
law 6622
subst 6621 2063 823 2128 6623
subst 6615 6616 6594 6620 6624
spec 2162 823 2168
subst 6593 6614 6594 6625 6626
subst 6593 6594 827 6613 6627
refl 6591
law 6629
subst 6592 6588 827 6628 6630
+ 1 6588
= 6589 6632
refl 6589
law 6634
subst 6633 2063 823 2128 6635
subst 6590 6591 6568 6631 6636
spec 2183 823 2184
subst 6567 6589 6568 6637 6638
subst 6567 6568 831 6587 6639
refl 6565
law 6641
subst 6566 6562 831 6640 6642
+ 1 6562
= 6563 6644
refl 6563
law 6646
subst 6645 2063 823 2128 6647
subst 6564 6565 1975 6643 6648
spec 2199 823 2200
subst 6561 6563 1975 6649 6650
subst 6561 1975 835 1996 6651
refl 6559
law 6653
subst 6560 6556 835 6652 6654
+ 1 6556
= 6557 6656
refl 6557
law 6658
subst 6657 2063 823 2128 6659
subst 6558 6559 6536 6655 6660
spec 2215 823 2216
subst 6535 6557 6536 6661 6662
subst 6535 6536 839 6555 6663
refl 6533
law 6665
subst 6534 6530 839 6664 6666
+ 1 6530
= 6531 6668
refl 6531
law 6670
subst 6669 2063 823 2128 6671
subst 6532 6533 2306 6667 6672
spec 4388 823 4389
subst 6529 6531 2306 6673 6674
subst 6529 2306 843 2327 6675
* 825 90
= 6677 4297
refl 6677
law 6679
subst 6678 90 823 1746 6680
* 1 90
= 6521 6682
refl 6521
law 6684
subst 6683 95 825 1756 6685
subst 6525 6677 6528 6681 6686
subst 6525 6528 843 6676 6687
subst 6525 843 183 6527 6688
refl 6522
law 6690
subst 6524 6521 183 6689 6691
= 1 6523
* 6521 1
* 90 1
* 95 6695
= 6694 6696
spec 2678 90 2679
spec 6697 121 6698
subst 6693 6522 2646 6699 6691
subst 6520 6522 728 6692 6700
refl 2646
law 6702
subst 6519 2646 728 6701 6703
refl 729
law 6705
subst 6518 728 2646 6704 6706
subst 2688 726 2651 6516 6707
subst 2650 2652 2645 2686 6708
+ 2641 1
* 95 6710
+ 2653 725
= 6711 6712
* 95 8
+ 776 725
= 6714 6715
all 6716
spec 71 95 441
spec 6717 135 6718
spec 6713 136 6719
subst 2644 2647 729 6709 6720
= 2637 725
refl 2636
law 6723
subst 6722 131 137 441 6724
subst 2638 2639 729 6721 6725
* 816 130
* 816 209
= 6728 1
* 2656 130
spec 2674 130 2680
* 1 209
= 6728 6732
= 119 2494
spec 63 91 441
spec 6734 95 6735
refl 6727
law 6737
subst 6733 816 2656 6736 6738
subst 6729 6730 2636 6731 6739
= 1 6728
spec 2237 130 2244
subst 6741 6727 2632 6742 6738
subst 2635 6727 2636 6740 6743
subst 2635 2636 729 6726 6744
= 774 119
= 1 2633
refl 718
law 6748
subst 6747 718 722 441 6749
subst 6746 722 718 6750 2547
subst 775 2632 729 6745 6751
mp 730 2631 6752
intro 6753
= 2633 1
+ 222 714
+ 6756 721
* 171 92
+ 1 6758
+ 6759 772
= 6760 773
= 1 246
refl 222
law 6763
subst 6762 222 712 441 6764
* 89 214
+ 247 6766
+ 6767 1
+ 6768 772
= 6769 773
= 1 6758
refl 714
law 6772
subst 6771 714 716 441 6773
+ 750 267
+ 6767 6775
+ 6776 772
= 6777 1
+ 121 121
+ 121 6779
+ 121 6780
+ 121 6781
+ 106 6782
+ 106 6783
+ 106 6784
+ 106 6785
+ 106 6786
+ 106 6787
+ 112 6788
+ 112 6789
+ 112 6790
+ 112 6791
+ 112 6792
+ 112 6793
+ 17 6794
+ 17 6795
+ 17 6796
+ 17 6797
+ 17 6798
+ 17 6799
+ 17 6800
+ 17 6801
+ 17 6802
+ 17 6803
+ 17 6804
+ 17 6805
= 1 773
= 773 1
+ 112 6782
+ 112 6809
+ 112 6810
+ 112 6811
+ 112 6812
+ 112 6813
+ 17 6814
+ 17 6815
+ 17 6816
+ 17 6817
+ 17 6818
+ 17 6819
+ 17 6820
+ 17 6821
+ 17 6822
+ 17 6823
+ 17 6824
+ 17 6825
+ 106 106
+ 106 6827
+ 106 6828
+ 106 6829
+ 106 6830
+ 6826 6831
+ 214 214
+ 214 6833
+ 214 6834
+ 214 6835
+ 109 6836
+ 109 6837
+ 109 6838
+ 109 6839
+ 109 6840
+ 109 6841
+ 112 6842
+ 112 6843
+ 112 6844
+ 112 6845
+ 112 6846
+ 112 6847
+ 112 6848
+ 112 6849
+ 112 6850
+ 112 6851
+ 112 6852
+ 112 6853
+ 103 103
+ 103 6855
+ 103 6856
+ 103 6857
+ 103 6858
+ 6854 6859
= 6860 1
+ 6825 6831
+ 17 6862
+ 6853 6859
+ 112 6864
= 6865 2792
= 6864 1
+ 6824 6831
+ 17 6868
+ 6852 6859
+ 112 6870
= 6871 2792
= 6870 1
+ 6823 6831
+ 17 6874
+ 6851 6859
+ 112 6876
= 6877 2792
= 6876 1
+ 6822 6831
+ 17 6880
+ 6850 6859
+ 112 6882
= 6883 2792
= 6882 1
+ 6821 6831
+ 17 6886
+ 6849 6859
+ 112 6888
= 6889 2792
= 6888 1
+ 6820 6831
+ 17 6892
+ 6848 6859
+ 112 6894
= 6895 2792
= 6894 1
+ 6819 6831
+ 17 6898
+ 6847 6859
+ 112 6900
= 6901 2792
= 6900 1
+ 6818 6831
+ 17 6904
+ 6846 6859
+ 112 6906
= 6907 2792
= 6906 1
+ 6817 6831
+ 17 6910
+ 6845 6859
+ 112 6912
= 6913 2792
= 6912 1
+ 6816 6831
+ 17 6916
+ 6844 6859
+ 112 6918
= 6919 2792
= 6918 1
+ 6815 6831
+ 17 6922
+ 6843 6859
+ 112 6924
= 6925 2792
= 6924 1
+ 6814 6831
+ 17 6928
+ 6842 6859
+ 112 6930
= 6931 2792
= 6930 1
+ 6813 6831
+ 112 6934
+ 6841 6859
+ 109 6936
= 6937 2796
= 6936 1
+ 6812 6831
+ 112 6940
+ 6840 6859
+ 109 6942
= 6943 2796
= 6942 1
+ 6811 6831
+ 112 6946
+ 6839 6859
+ 109 6948
= 6949 2796
= 6948 1
+ 6810 6831
+ 112 6952
+ 6838 6859
+ 109 6954
= 6955 2796
= 6954 1
+ 6809 6831
+ 112 6958
+ 6837 6859
+ 109 6960
= 6961 2796
= 6960 1
+ 6782 6831
+ 112 6964
+ 6836 6859
+ 109 6966
= 6967 2796
= 6966 1
+ 106 6781
+ 106 6970
+ 106 6971
+ 106 6972
+ 106 6973
+ 106 6974
+ 121 6975
+ 103 6835
+ 103 6977
+ 103 6978
+ 103 6979
+ 103 6980
+ 103 6981
+ 214 6982
= 6983 1
+ 121 6974
+ 106 6985
+ 214 6981
+ 103 6987
+ 103 1
= 6988 6989
= 6987 1
+ 121 6973
+ 106 6992
+ 214 6980
+ 103 6994
= 6995 6989
= 6994 1
+ 121 6972
+ 106 6998
+ 214 6979
+ 103 7000
= 7001 6989
= 7000 1
+ 121 6971
+ 106 7004
+ 214 6978
+ 103 7006
= 7007 6989
= 7006 1
+ 121 6970
+ 106 7010
+ 214 6977
+ 103 7012
= 7013 6989
+ 214 6989
+ 214 1
+ 103 7016
= 7015 7017
+ 238 8
+ 238 1
+ 5 7020
= 7019 7021
all 7022
spec 34 121 441
spec 7023 106 7024
spec 7018 6781 7025
refl 7011
law 7027
subst 7014 7010 6783 7026 7028
spec 7018 6970 7025
subst 7009 7011 6784 7029 7030
refl 7005
law 7032
subst 7008 7004 6784 7031 7033
spec 7018 6971 7025
subst 7003 7005 6785 7034 7035
refl 6999
law 7037
subst 7002 6998 6785 7036 7038
spec 7018 6972 7025
subst 6997 6999 6786 7039 7040
refl 6993
law 7042
subst 6996 6992 6786 7041 7043
spec 7018 6973 7025
subst 6991 6993 6787 7044 7045
refl 6986
law 7047
subst 6990 6985 6787 7046 7048
spec 7018 6974 7025
subst 6984 6986 6788 7049 7050
+ 6781 6831
+ 121 7052
+ 6835 6859
+ 214 7054
= 7055 7016
= 7054 1
+ 106 6780
+ 106 7058
+ 106 7059
+ 106 7060
+ 106 7061
+ 106 7062
+ 121 7063
+ 103 6834
+ 103 7065
+ 103 7066
+ 103 7067
+ 103 7068
+ 103 7069
+ 214 7070
= 7071 1
+ 121 7062
+ 106 7073
+ 214 7069
+ 103 7075
= 7076 6989
= 7075 1
+ 121 7061
+ 106 7079
+ 214 7068
+ 103 7081
= 7082 6989
= 7081 1
+ 121 7060
+ 106 7085
+ 214 7067
+ 103 7087
= 7088 6989
= 7087 1
+ 121 7059
+ 106 7091
+ 214 7066
+ 103 7093
= 7094 6989
= 7093 1
+ 121 7058
+ 106 7097
+ 214 7065
+ 103 7099
= 7100 6989
spec 7018 6780 7025
refl 7098
law 7103
subst 7101 7097 6970 7102 7104
spec 7018 7058 7025
subst 7096 7098 6971 7105 7106
refl 7092
law 7108
subst 7095 7091 6971 7107 7109
spec 7018 7059 7025
subst 7090 7092 6972 7110 7111
refl 7086
law 7113
subst 7089 7085 6972 7112 7114
spec 7018 7060 7025
subst 7084 7086 6973 7115 7116
refl 7080
law 7118
subst 7083 7079 6973 7117 7119
spec 7018 7061 7025
subst 7078 7080 6974 7120 7121
refl 7074
law 7123
subst 7077 7073 6974 7122 7124
spec 7018 7062 7025
subst 7072 7074 6975 7125 7126
+ 6780 6831
+ 121 7128
+ 6834 6859
+ 214 7130
= 7131 7016
= 7130 1
+ 106 6779
+ 106 7134
+ 106 7135
+ 106 7136
+ 106 7137
+ 106 7138
+ 121 7139
+ 103 6833
+ 103 7141
+ 103 7142
+ 103 7143
+ 103 7144
+ 103 7145
+ 214 7146
= 7147 1
+ 121 7138
+ 106 7149
+ 214 7145
+ 103 7151
= 7152 6989
= 7151 1
+ 121 7137
+ 106 7155
+ 214 7144
+ 103 7157
= 7158 6989
= 7157 1
+ 121 7136
+ 106 7161
+ 214 7143
+ 103 7163
= 7164 6989
= 7163 1
+ 121 7135
+ 106 7167
+ 214 7142
+ 103 7169
= 7170 6989
= 7169 1
+ 121 7134
+ 106 7173
+ 214 7141
+ 103 7175
= 7176 6989
spec 7018 6779 7025
refl 7174
law 7179
subst 7177 7173 7058 7178 7180
spec 7018 7134 7025
subst 7172 7174 7059 7181 7182
refl 7168
law 7184
subst 7171 7167 7059 7183 7185
spec 7018 7135 7025
subst 7166 7168 7060 7186 7187
refl 7162
law 7189
subst 7165 7161 7060 7188 7190
spec 7018 7136 7025
subst 7160 7162 7061 7191 7192
refl 7156
law 7194
subst 7159 7155 7061 7193 7195
spec 7018 7137 7025
subst 7154 7156 7062 7196 7197
refl 7150
law 7199
subst 7153 7149 7062 7198 7200
spec 7018 7138 7025
subst 7148 7150 7063 7201 7202
+ 6779 6831
+ 121 7204
+ 6833 6859
+ 214 7206
= 7207 7016
= 7206 1
+ 106 121
+ 106 7210
+ 106 7211
+ 106 7212
+ 106 7213
+ 106 7214
+ 121 7215
+ 103 214
+ 103 7217
+ 103 7218
+ 103 7219
+ 103 7220
+ 103 7221
+ 214 7222
= 7223 1
+ 121 7214
+ 106 7225
+ 214 7221
+ 103 7227
= 7228 6989
= 7227 1
+ 121 7213
+ 106 7231
+ 214 7220
+ 103 7233
= 7234 6989
= 7233 1
+ 121 7212
+ 106 7237
+ 214 7219
+ 103 7239
= 7240 6989
= 7239 1
+ 121 7211
+ 106 7243
+ 214 7218
+ 103 7245
= 7246 6989
= 7245 1
+ 121 7210
+ 106 7249
+ 214 7217
+ 103 7251
= 7252 6989
spec 7018 121 7025
refl 7250
law 7255
subst 7253 7249 7134 7254 7256
spec 7018 7210 7025
subst 7248 7250 7135 7257 7258
refl 7244
law 7260
subst 7247 7243 7135 7259 7261
spec 7018 7211 7025
subst 7242 7244 7136 7262 7263
refl 7238
law 7265
subst 7241 7237 7136 7264 7266
spec 7018 7212 7025
subst 7236 7238 7137 7267 7268
refl 7232
law 7270
subst 7235 7231 7137 7269 7271
spec 7018 7213 7025
subst 7230 7232 7138 7272 7273
refl 7226
law 7275
subst 7229 7225 7138 7274 7276
spec 7018 7214 7025
subst 7224 7226 7139 7277 7278
+ 121 6831
+ 121 7280
+ 214 6859
+ 214 7282
= 7283 7016
= 7282 1
+ 121 6830
+ 106 7286
+ 214 6858
+ 103 7288
= 7289 6989
= 7288 1
+ 121 6829
+ 106 7292
+ 214 6857
+ 103 7294
= 7295 6989
= 7294 1
+ 121 6828
+ 106 7298
+ 214 6856
+ 103 7300
= 7301 6989
= 7300 1
+ 121 6827
+ 106 7304
+ 214 6855
+ 103 7306
= 7307 6989
= 7306 1
+ 121 106
+ 106 7310
+ 214 103
+ 103 7312
= 7313 6989
+ 1 214
= 7016 7315
spec 15 121 441
spec 7316 106 7317
refl 7311
law 7319
subst 7314 7310 7210 7318 7320
spec 7018 106 7025
subst 7309 7311 7211 7321 7322
refl 7305
law 7324
subst 7308 7304 7211 7323 7325
spec 7018 6827 7025
subst 7303 7305 7212 7326 7327
refl 7299
law 7329
subst 7302 7298 7212 7328 7330
spec 7018 6828 7025
subst 7297 7299 7213 7331 7332
refl 7293
law 7334
subst 7296 7292 7213 7333 7335
spec 7018 6829 7025
subst 7291 7293 7214 7336 7337
refl 7287
law 7339
subst 7290 7286 7214 7338 7340
spec 7018 6830 7025
subst 7285 7287 7215 7341 7342
refl 7281
law 7344
subst 7284 7280 7215 7343 7345
+ 6833 1
+ 214 7016
= 7347 7348
+ 238 5
+ 7350 1
= 7351 7019
all 7352
spec 23 121 441
spec 7353 121 7354
spec 7349 6831 7355
subst 7209 7281 7216 7346 7356
subst 7209 7216 7139 7279 7357
refl 7205
law 7359
subst 7208 7204 7139 7358 7360
+ 6834 1
+ 214 7347
= 7362 7363
spec 7353 6779 7354
spec 7364 6831 7365
subst 7133 7205 7140 7361 7366
subst 7133 7140 7063 7203 7367
refl 7129
law 7369
subst 7132 7128 7063 7368 7370
+ 6835 1
+ 214 7362
= 7372 7373
spec 7353 6780 7354
spec 7374 6831 7375
subst 7057 7129 7064 7371 7376
subst 7057 7064 6975 7127 7377
refl 7053
law 7379
subst 7056 7052 6975 7378 7380
+ 6836 1
+ 214 7372
= 7382 7383
spec 7353 6781 7354
spec 7384 6831 7385
subst 6969 7053 6976 7381 7386
subst 6969 6976 6788 7051 7387
refl 6965
law 7389
subst 6968 6964 6788 7388 7390
+ 6837 1
+ 109 7382
= 7392 7393
spec 4123 6782 4124
spec 7394 6831 7395
subst 6963 6965 6789 7391 7396
refl 6959
law 7398
subst 6962 6958 6789 7397 7399
+ 6838 1
+ 109 7392
= 7401 7402
spec 4123 6809 4124
spec 7403 6831 7404
subst 6957 6959 6790 7400 7405
refl 6953
law 7407
subst 6956 6952 6790 7406 7408
+ 6839 1
+ 109 7401
= 7410 7411
spec 4123 6810 4124
spec 7412 6831 7413
subst 6951 6953 6791 7409 7414
refl 6947
law 7416
subst 6950 6946 6791 7415 7417
+ 6840 1
+ 109 7410
= 7419 7420
spec 4123 6811 4124
spec 7421 6831 7422
subst 6945 6947 6792 7418 7423
refl 6941
law 7425
subst 6944 6940 6792 7424 7426
+ 6841 1
+ 109 7419
= 7428 7429
spec 4123 6812 4124
spec 7430 6831 7431
subst 6939 6941 6793 7427 7432
refl 6935
law 7434
subst 6938 6934 6793 7433 7435
+ 6842 1
+ 109 7428
= 7437 7438
spec 4123 6813 4124
spec 7439 6831 7440
subst 6933 6935 6794 7436 7441
refl 6929
law 7443
subst 6932 6928 6794 7442 7444
+ 6843 1
+ 112 7437
= 7446 7447
spec 4177 6814 4178
spec 7448 6831 7449
subst 6927 6929 6795 7445 7450
refl 6923
law 7452
subst 6926 6922 6795 7451 7453
+ 6844 1
+ 112 7446
= 7455 7456
spec 4177 6815 4178
spec 7457 6831 7458
subst 6921 6923 6796 7454 7459
refl 6917
law 7461
subst 6920 6916 6796 7460 7462
+ 6845 1
+ 112 7455
= 7464 7465
spec 4177 6816 4178
spec 7466 6831 7467
subst 6915 6917 6797 7463 7468
refl 6911
law 7470
subst 6914 6910 6797 7469 7471
+ 6846 1
+ 112 7464
= 7473 7474
spec 4177 6817 4178
spec 7475 6831 7476
subst 6909 6911 6798 7472 7477
refl 6905
law 7479
subst 6908 6904 6798 7478 7480
+ 6847 1
+ 112 7473
= 7482 7483
spec 4177 6818 4178
spec 7484 6831 7485
subst 6903 6905 6799 7481 7486
refl 6899
law 7488
subst 6902 6898 6799 7487 7489
+ 6848 1
+ 112 7482
= 7491 7492
spec 4177 6819 4178
spec 7493 6831 7494
subst 6897 6899 6800 7490 7495
refl 6893
law 7497
subst 6896 6892 6800 7496 7498
+ 6849 1
+ 112 7491
= 7500 7501
spec 4177 6820 4178
spec 7502 6831 7503
subst 6891 6893 6801 7499 7504
refl 6887
law 7506
subst 6890 6886 6801 7505 7507
+ 6850 1
+ 112 7500
= 7509 7510
spec 4177 6821 4178
spec 7511 6831 7512
subst 6885 6887 6802 7508 7513
refl 6881
law 7515
subst 6884 6880 6802 7514 7516
+ 6851 1
+ 112 7509
= 7518 7519
spec 4177 6822 4178
spec 7520 6831 7521
subst 6879 6881 6803 7517 7522
refl 6875
law 7524
subst 6878 6874 6803 7523 7525
+ 6852 1
+ 112 7518
= 7527 7528
spec 4177 6823 4178
spec 7529 6831 7530
subst 6873 6875 6804 7526 7531
refl 6869
law 7533
subst 6872 6868 6804 7532 7534
+ 6853 1
+ 112 7527
= 7536 7537
spec 4177 6824 4178
spec 7538 6831 7539
subst 6867 6869 6805 7535 7540
refl 6863
law 7542
subst 6866 6862 6805 7541 7543
+ 6854 1
+ 112 7536
= 7545 7546
spec 4177 6825 4178
spec 7547 6831 7548
subst 6861 6863 6806 7544 7549
+ 6826 721
+ 6854 772
= 7552 7545
= 772 1
* 825 106
* 825 103
= 7556 1
* 824 106
+ 466 7558
* 824 103
+ 491 7560
= 7561 1
+ 106 7558
+ 103 7560
= 7564 6989
= 7560 1
* 823 106
+ 466 7567
* 823 103
+ 491 7569
= 7570 1
+ 106 7567
+ 103 7569
= 7573 6989
= 7569 1
* 822 106
+ 466 7576
* 822 103
+ 491 7578
= 7579 1
+ 106 7576
+ 103 7578
= 7582 6989
= 7578 1
* 821 106
+ 466 7585
* 821 103
+ 491 7587
= 7588 1
+ 106 7585
+ 103 7587
= 7591 6989
= 7587 1
+ 466 466
+ 491 491
= 7595 1
+ 106 466
+ 103 491
= 7598 6989
spec 53 106 441
refl 7597
law 7601
subst 7599 466 106 7600 7602
+ 1 491
= 7595 7604
refl 7594
law 7606
subst 7605 466 106 7600 7607
subst 7596 7597 6827 7603 7608
spec 2162 106 2168
subst 7593 7594 6827 7609 7610
refl 7590
law 7612
subst 7592 7585 6827 7611 7613
+ 1 7587
= 7588 7615
refl 7586
law 7617
subst 7616 466 106 7600 7618
subst 7589 7590 6828 7614 7619
spec 2183 106 2184
subst 7584 7586 6828 7620 7621
refl 7581
law 7623
subst 7583 7576 6828 7622 7624
+ 1 7578
= 7579 7626
refl 7577
law 7628
subst 7627 466 106 7600 7629
subst 7580 7581 6829 7625 7630
spec 2199 106 2200
subst 7575 7577 6829 7631 7632
refl 7572
law 7634
subst 7574 7567 6829 7633 7635
+ 1 7569
= 7570 7637
refl 7568
law 7639
subst 7638 466 106 7600 7640
subst 7571 7572 6830 7636 7641
spec 2215 106 2216
subst 7566 7568 6830 7642 7643
refl 7563
law 7645
subst 7565 7558 6830 7644 7646
+ 1 7560
= 7561 7648
refl 7559
law 7650
subst 7649 466 106 7600 7651
subst 7562 7563 6831 7647 7652
spec 4388 106 4389
subst 7557 7559 6831 7653 7654
= 772 2522
refl 721
law 7657
subst 7656 95 825 1756 7658
subst 7554 7555 6831 7655 7659
refl 7551
law 7661
subst 7553 721 6831 7660 7662
+ 1 772
= 773 7664
= 771 1
+ 2708 6782
+ 2739 6836
= 7668 1
+ 2707 6782
+ 17 7670
+ 2738 6836
+ 112 7672
= 7673 2792
= 7672 1
+ 2706 6782
+ 17 7676
+ 2737 6836
+ 112 7678
= 7679 2792
= 7678 1
+ 2705 6782
+ 17 7682
+ 2736 6836
+ 112 7684
= 7685 2792
= 7684 1
+ 2704 6782
+ 17 7688
+ 2735 6836
+ 112 7690
= 7691 2792
= 7690 1
+ 2703 6782
+ 17 7694
+ 2734 6836
+ 112 7696
= 7697 2792
= 7696 1
+ 2702 6782
+ 17 7700
+ 2733 6836
+ 112 7702
= 7703 2792
= 7702 1
+ 2701 6782
+ 17 7706
+ 2732 6836
+ 112 7708
= 7709 2792
= 7708 1
+ 2700 6782
+ 17 7712
+ 2731 6836
+ 112 7714
= 7715 2792
= 7714 1
+ 2699 6782
+ 17 7718
+ 2730 6836
+ 112 7720
= 7721 2792
= 7720 1
+ 2698 6782
+ 17 7724
+ 2729 6836
+ 112 7726
= 7727 2792
= 7726 1
+ 2697 6782
+ 17 7730
+ 2728 6836
+ 112 7732
= 7733 2792
= 7732 1
+ 2696 6782
+ 17 7736
+ 2727 6836
+ 112 7738
= 7739 2792
= 7738 1
+ 2695 6782
+ 112 7742
+ 2726 6836
+ 109 7744
= 7745 2796
= 7744 1
+ 2694 6782
+ 112 7748
+ 2725 6836
+ 109 7750
= 7751 2796
= 7750 1
+ 2693 6782
+ 112 7754
+ 2724 6836
+ 109 7756
= 7757 2796
= 7756 1
+ 2692 6782
+ 112 7760
+ 2723 6836
+ 109 7762
= 7763 2796
spec 4119 6782 4125
refl 7761
law 7766
subst 7764 7760 6810 7765 7767
spec 4134 6782 4135
subst 7759 7761 6811 7768 7769
refl 7755
law 7771
subst 7758 7754 6811 7770 7772
spec 4144 6782 4145
subst 7753 7755 6812 7773 7774
refl 7749
law 7776
subst 7752 7748 6812 7775 7777
spec 4154 6782 4155
subst 7747 7749 6813 7778 7779
refl 7743
law 7781
subst 7746 7742 6813 7780 7782
spec 4164 6782 4165
subst 7741 7743 6814 7783 7784
refl 7737
law 7786
subst 7740 7736 6814 7785 7787
spec 4174 6782 4179
subst 7735 7737 6815 7788 7789
refl 7731
law 7791
subst 7734 7730 6815 7790 7792
spec 4188 6782 4189
subst 7729 7731 6816 7793 7794
refl 7725
law 7796
subst 7728 7724 6816 7795 7797
spec 4198 6782 4199
subst 7723 7725 6817 7798 7799
refl 7719
law 7801
subst 7722 7718 6817 7800 7802
spec 4208 6782 4209
subst 7717 7719 6818 7803 7804
refl 7713
law 7806
subst 7716 7712 6818 7805 7807
spec 4218 6782 4219
subst 7711 7713 6819 7808 7809
refl 7707
law 7811
subst 7710 7706 6819 7810 7812
spec 4228 6782 4229
subst 7705 7707 6820 7813 7814
refl 7701
law 7816
subst 7704 7700 6820 7815 7817
spec 4238 6782 4239
subst 7699 7701 6821 7818 7819
refl 7695
law 7821
subst 7698 7694 6821 7820 7822
spec 4248 6782 4249
subst 7693 7695 6822 7823 7824
refl 7689
law 7826
subst 7692 7688 6822 7825 7827
spec 4258 6782 4259
subst 7687 7689 6823 7828 7829
refl 7683
law 7831
subst 7686 7682 6823 7830 7832
spec 4268 6782 4269
subst 7681 7683 6824 7833 7834
refl 7677
law 7836
subst 7680 7676 6824 7835 7837
spec 4278 6782 4279
subst 7675 7677 6825 7838 7839
refl 7671
law 7841
subst 7674 7670 6825 7840 7842
spec 4288 6782 4289
subst 7669 7671 6826 7843 7844
+ 2708 122
+ 2739 474
= 7847 4286
= 474 1
* 824 121
* 824 214
= 7851 1
* 823 121
+ 457 7853
* 823 214
+ 483 7855
= 7856 1
+ 121 7853
+ 214 7855
= 7859 7016
= 7855 1
* 822 121
+ 457 7862
* 822 214
+ 483 7864
= 7865 1
+ 121 7862
+ 214 7864
= 7868 7016
= 7864 1
* 821 121
+ 457 7871
* 821 214
+ 483 7873
= 7874 1
+ 121 7871
+ 214 7873
= 7877 7016
= 7873 1
+ 457 457
+ 483 483
= 7881 1
+ 121 457
+ 214 483
= 7884 7016
refl 7883
law 7886
subst 7885 457 121 2563 7887
+ 1 483
= 7881 7889
refl 7880
law 7891
subst 7890 457 121 2563 7892
subst 7882 7883 6779 7888 7893
spec 2162 121 2168
subst 7879 7880 6779 7894 7895
refl 7876
law 7897
subst 7878 7871 6779 7896 7898
+ 1 7873
= 7874 7900
refl 7872
law 7902
subst 7901 457 121 2563 7903
subst 7875 7876 6780 7899 7904
spec 2183 121 2184
subst 7870 7872 6780 7905 7906
refl 7867
law 7908
subst 7869 7862 6780 7907 7909
+ 1 7864
= 7865 7911
refl 7863
law 7913
subst 7912 457 121 2563 7914
subst 7866 7867 6781 7910 7915
spec 2199 121 2200
subst 7861 7863 6781 7916 7917
refl 7858
law 7919
subst 7860 7853 6781 7918 7920
+ 1 7855
= 7856 7922
refl 7854
law 7924
subst 7923 457 121 2563 7925
subst 7857 7858 6782 7921 7926
spec 2215 121 2216
subst 7852 7854 6782 7927 7928
= 474 2297
refl 122
law 7931
subst 7930 91 824 1751 7932
subst 7849 7850 6782 7929 7933
refl 7846
law 7935
subst 7848 122 6782 7934 7936
+ 1 474
= 771 7938
refl 720
law 7940
subst 7939 719 2708 5706 7941
subst 7666 7846 7667 7937 7942
subst 7666 7667 6826 7845 7943
refl 722
law 7945
subst 7665 720 6826 7944 7946
subst 6808 7551 6832 7663 7947
subst 6808 6832 6806 7550 7948
subst 6807 722 6806 7949 7946
= 6777 7664
+ 712 716
= 6776 1
+ 112 6780
+ 112 7954
+ 112 7955
+ 112 7956
+ 112 7957
+ 112 7958
+ 17 6779
+ 17 7960
+ 17 7961
+ 17 7962
+ 17 7963
+ 17 7964
+ 17 7965
+ 17 7966
+ 17 7967
+ 17 7968
+ 17 7969
+ 17 7970
+ 7959 7971
+ 109 6834
+ 109 7973
+ 109 7974
+ 109 7975
+ 109 7976
+ 109 7977
+ 112 6833
+ 112 7979
+ 112 7980
+ 112 7981
+ 112 7982
+ 112 7983
+ 112 7984
+ 112 7985
+ 112 7986
+ 112 7987
+ 112 7988
+ 112 7989
+ 7978 7990
= 7991 1
+ 17 6813
+ 17 7993
+ 17 7994
+ 17 7995
+ 17 7996
+ 17 7997
+ 17 7998
+ 17 7999
+ 17 8000
+ 17 8001
+ 17 8002
+ 17 8003
+ 112 8004
+ 112 6841
+ 112 8006
+ 112 8007
+ 112 8008
+ 112 8009
+ 112 8010
+ 112 8011
+ 112 8012
+ 112 8013
+ 112 8014
+ 112 8015
+ 112 8016
+ 109 8017
= 8018 1
+ 112 8003
+ 17 8020
+ 109 8016
+ 112 8022
= 8023 2792
= 8022 1
+ 112 8002
+ 17 8026
+ 109 8015
+ 112 8028
= 8029 2792
= 8028 1
+ 112 8001
+ 17 8032
+ 109 8014
+ 112 8034
= 8035 2792
= 8034 1
+ 112 8000
+ 17 8038
+ 109 8013
+ 112 8040
= 8041 2792
= 8040 1
+ 112 7999
+ 17 8044
+ 109 8012
+ 112 8046
= 8047 2792
= 8046 1
+ 112 7998
+ 17 8050
+ 109 8011
+ 112 8052
= 8053 2792
= 8052 1
+ 112 7997
+ 17 8056
+ 109 8010
+ 112 8058
= 8059 2792
= 8058 1
+ 112 7996
+ 17 8062
+ 109 8009
+ 112 8064
= 8065 2792
= 8064 1
+ 112 7995
+ 17 8068
+ 109 8008
+ 112 8070
= 8071 2792
= 8070 1
+ 112 7994
+ 17 8074
+ 109 8007
+ 112 8076
= 8077 2792
= 8076 1
+ 112 7993
+ 17 8080
+ 109 8006
+ 112 8082
= 8083 2792
spec 4517 6813 4518
refl 8081
law 8086
subst 8084 8080 6815 8085 8087
spec 4517 7993 4518
subst 8079 8081 6816 8088 8089
refl 8075
law 8091
subst 8078 8074 6816 8090 8092
spec 4517 7994 4518
subst 8073 8075 6817 8093 8094
refl 8069
law 8096
subst 8072 8068 6817 8095 8097
spec 4517 7995 4518
subst 8067 8069 6818 8098 8099
refl 8063
law 8101
subst 8066 8062 6818 8100 8102
spec 4517 7996 4518
subst 8061 8063 6819 8103 8104
refl 8057
law 8106
subst 8060 8056 6819 8105 8107
spec 4517 7997 4518
subst 8055 8057 6820 8108 8109
refl 8051
law 8111
subst 8054 8050 6820 8110 8112
spec 4517 7998 4518
subst 8049 8051 6821 8113 8114
refl 8045
law 8116
subst 8048 8044 6821 8115 8117
spec 4517 7999 4518
subst 8043 8045 6822 8118 8119
refl 8039
law 8121
subst 8042 8038 6822 8120 8122
spec 4517 8000 4518
subst 8037 8039 6823 8123 8124
refl 8033
law 8126
subst 8036 8032 6823 8125 8127
spec 4517 8001 4518
subst 8031 8033 6824 8128 8129
refl 8027
law 8131
subst 8030 8026 6824 8130 8132
spec 4517 8002 4518
subst 8025 8027 6825 8133 8134
refl 8021
law 8136
subst 8024 8020 6825 8135 8137
spec 4517 8003 4518
subst 8019 8021 6826 8138 8139
+ 7958 7971
+ 112 8141
+ 7977 7990
+ 109 8143
= 8144 2796
= 8143 1
+ 17 6812
+ 17 8147
+ 17 8148
+ 17 8149
+ 17 8150
+ 17 8151
+ 17 8152
+ 17 8153
+ 17 8154
+ 17 8155
+ 17 8156
+ 17 8157
+ 112 8158
+ 112 6840
+ 112 8160
+ 112 8161
+ 112 8162
+ 112 8163
+ 112 8164
+ 112 8165
+ 112 8166
+ 112 8167
+ 112 8168
+ 112 8169
+ 112 8170
+ 109 8171
= 8172 1
+ 112 8157
+ 17 8174
+ 109 8170
+ 112 8176
= 8177 2792
= 8176 1
+ 112 8156
+ 17 8180
+ 109 8169
+ 112 8182
= 8183 2792
= 8182 1
+ 112 8155
+ 17 8186
+ 109 8168
+ 112 8188
= 8189 2792
= 8188 1
+ 112 8154
+ 17 8192
+ 109 8167
+ 112 8194
= 8195 2792
= 8194 1
+ 112 8153
+ 17 8198
+ 109 8166
+ 112 8200
= 8201 2792
= 8200 1
+ 112 8152
+ 17 8204
+ 109 8165
+ 112 8206
= 8207 2792
= 8206 1
+ 112 8151
+ 17 8210
+ 109 8164
+ 112 8212
= 8213 2792
= 8212 1
+ 112 8150
+ 17 8216
+ 109 8163
+ 112 8218
= 8219 2792
= 8218 1
+ 112 8149
+ 17 8222
+ 109 8162
+ 112 8224
= 8225 2792
= 8224 1
+ 112 8148
+ 17 8228
+ 109 8161
+ 112 8230
= 8231 2792
= 8230 1
+ 112 8147
+ 17 8234
+ 109 8160
+ 112 8236
= 8237 2792
spec 4517 6812 4518
refl 8235
law 8240
subst 8238 8234 7993 8239 8241
spec 4517 8147 4518
subst 8233 8235 7994 8242 8243
refl 8229
law 8245
subst 8232 8228 7994 8244 8246
spec 4517 8148 4518
subst 8227 8229 7995 8247 8248
refl 8223
law 8250
subst 8226 8222 7995 8249 8251
spec 4517 8149 4518
subst 8221 8223 7996 8252 8253
refl 8217
law 8255
subst 8220 8216 7996 8254 8256
spec 4517 8150 4518
subst 8215 8217 7997 8257 8258
refl 8211
law 8260
subst 8214 8210 7997 8259 8261
spec 4517 8151 4518
subst 8209 8211 7998 8262 8263
refl 8205
law 8265
subst 8208 8204 7998 8264 8266
spec 4517 8152 4518
subst 8203 8205 7999 8267 8268
refl 8199
law 8270
subst 8202 8198 7999 8269 8271
spec 4517 8153 4518
subst 8197 8199 8000 8272 8273
refl 8193
law 8275
subst 8196 8192 8000 8274 8276
spec 4517 8154 4518
subst 8191 8193 8001 8277 8278
refl 8187
law 8280
subst 8190 8186 8001 8279 8281
spec 4517 8155 4518
subst 8185 8187 8002 8282 8283
refl 8181
law 8285
subst 8184 8180 8002 8284 8286
spec 4517 8156 4518
subst 8179 8181 8003 8287 8288
refl 8175
law 8290
subst 8178 8174 8003 8289 8291
spec 4517 8157 4518
subst 8173 8175 8004 8292 8293
+ 7957 7971
+ 112 8295
+ 7976 7990
+ 109 8297
= 8298 2796
= 8297 1
+ 17 6811
+ 17 8301
+ 17 8302
+ 17 8303
+ 17 8304
+ 17 8305
+ 17 8306
+ 17 8307
+ 17 8308
+ 17 8309
+ 17 8310
+ 17 8311
+ 112 8312
+ 112 6839
+ 112 8314
+ 112 8315
+ 112 8316
+ 112 8317
+ 112 8318
+ 112 8319
+ 112 8320
+ 112 8321
+ 112 8322
+ 112 8323
+ 112 8324
+ 109 8325
= 8326 1
+ 112 8311
+ 17 8328
+ 109 8324
+ 112 8330
= 8331 2792
= 8330 1
+ 112 8310
+ 17 8334
+ 109 8323
+ 112 8336
= 8337 2792
= 8336 1
+ 112 8309
+ 17 8340
+ 109 8322
+ 112 8342
= 8343 2792
= 8342 1
+ 112 8308
+ 17 8346
+ 109 8321
+ 112 8348
= 8349 2792
= 8348 1
+ 112 8307
+ 17 8352
+ 109 8320
+ 112 8354
= 8355 2792
= 8354 1
+ 112 8306
+ 17 8358
+ 109 8319
+ 112 8360
= 8361 2792
= 8360 1
+ 112 8305
+ 17 8364
+ 109 8318
+ 112 8366
= 8367 2792
= 8366 1
+ 112 8304
+ 17 8370
+ 109 8317
+ 112 8372
= 8373 2792
= 8372 1
+ 112 8303
+ 17 8376
+ 109 8316
+ 112 8378
= 8379 2792
= 8378 1
+ 112 8302
+ 17 8382
+ 109 8315
+ 112 8384
= 8385 2792
= 8384 1
+ 112 8301
+ 17 8388
+ 109 8314
+ 112 8390
= 8391 2792
spec 4517 6811 4518
refl 8389
law 8394
subst 8392 8388 8147 8393 8395
spec 4517 8301 4518
subst 8387 8389 8148 8396 8397
refl 8383
law 8399
subst 8386 8382 8148 8398 8400
spec 4517 8302 4518
subst 8381 8383 8149 8401 8402
refl 8377
law 8404
subst 8380 8376 8149 8403 8405
spec 4517 8303 4518
subst 8375 8377 8150 8406 8407
refl 8371
law 8409
subst 8374 8370 8150 8408 8410
spec 4517 8304 4518
subst 8369 8371 8151 8411 8412
refl 8365
law 8414
subst 8368 8364 8151 8413 8415
spec 4517 8305 4518
subst 8363 8365 8152 8416 8417
refl 8359
law 8419
subst 8362 8358 8152 8418 8420
spec 4517 8306 4518
subst 8357 8359 8153 8421 8422
refl 8353
law 8424
subst 8356 8352 8153 8423 8425
spec 4517 8307 4518
subst 8351 8353 8154 8426 8427
refl 8347
law 8429
subst 8350 8346 8154 8428 8430
spec 4517 8308 4518
subst 8345 8347 8155 8431 8432
refl 8341
law 8434
subst 8344 8340 8155 8433 8435
spec 4517 8309 4518
subst 8339 8341 8156 8436 8437
refl 8335
law 8439
subst 8338 8334 8156 8438 8440
spec 4517 8310 4518
subst 8333 8335 8157 8441 8442
refl 8329
law 8444
subst 8332 8328 8157 8443 8445
spec 4517 8311 4518
subst 8327 8329 8158 8446 8447
+ 7956 7971
+ 112 8449
+ 7975 7990
+ 109 8451
= 8452 2796
= 8451 1
+ 17 6810
+ 17 8455
+ 17 8456
+ 17 8457
+ 17 8458
+ 17 8459
+ 17 8460
+ 17 8461
+ 17 8462
+ 17 8463
+ 17 8464
+ 17 8465
+ 112 8466
+ 112 6838
+ 112 8468
+ 112 8469
+ 112 8470
+ 112 8471
+ 112 8472
+ 112 8473
+ 112 8474
+ 112 8475
+ 112 8476
+ 112 8477
+ 112 8478
+ 109 8479
= 8480 1
+ 112 8465
+ 17 8482
+ 109 8478
+ 112 8484
= 8485 2792
= 8484 1
+ 112 8464
+ 17 8488
+ 109 8477
+ 112 8490
= 8491 2792
= 8490 1
+ 112 8463
+ 17 8494
+ 109 8476
+ 112 8496
= 8497 2792
= 8496 1
+ 112 8462
+ 17 8500
+ 109 8475
+ 112 8502
= 8503 2792
= 8502 1
+ 112 8461
+ 17 8506
+ 109 8474
+ 112 8508
= 8509 2792
= 8508 1
+ 112 8460
+ 17 8512
+ 109 8473
+ 112 8514
= 8515 2792
= 8514 1
+ 112 8459
+ 17 8518
+ 109 8472
+ 112 8520
= 8521 2792
= 8520 1
+ 112 8458
+ 17 8524
+ 109 8471
+ 112 8526
= 8527 2792
= 8526 1
+ 112 8457
+ 17 8530
+ 109 8470
+ 112 8532
= 8533 2792
= 8532 1
+ 112 8456
+ 17 8536
+ 109 8469
+ 112 8538
= 8539 2792
= 8538 1
+ 112 8455
+ 17 8542
+ 109 8468
+ 112 8544
= 8545 2792
spec 4517 6810 4518
refl 8543
law 8548
subst 8546 8542 8301 8547 8549
spec 4517 8455 4518
subst 8541 8543 8302 8550 8551
refl 8537
law 8553
subst 8540 8536 8302 8552 8554
spec 4517 8456 4518
subst 8535 8537 8303 8555 8556
refl 8531
law 8558
subst 8534 8530 8303 8557 8559
spec 4517 8457 4518
subst 8529 8531 8304 8560 8561
refl 8525
law 8563
subst 8528 8524 8304 8562 8564
spec 4517 8458 4518
subst 8523 8525 8305 8565 8566
refl 8519
law 8568
subst 8522 8518 8305 8567 8569
spec 4517 8459 4518
subst 8517 8519 8306 8570 8571
refl 8513
law 8573
subst 8516 8512 8306 8572 8574
spec 4517 8460 4518
subst 8511 8513 8307 8575 8576
refl 8507
law 8578
subst 8510 8506 8307 8577 8579
spec 4517 8461 4518
subst 8505 8507 8308 8580 8581
refl 8501
law 8583
subst 8504 8500 8308 8582 8584
spec 4517 8462 4518
subst 8499 8501 8309 8585 8586
refl 8495
law 8588
subst 8498 8494 8309 8587 8589
spec 4517 8463 4518
subst 8493 8495 8310 8590 8591
refl 8489
law 8593
subst 8492 8488 8310 8592 8594
spec 4517 8464 4518
subst 8487 8489 8311 8595 8596
refl 8483
law 8598
subst 8486 8482 8311 8597 8599
spec 4517 8465 4518
subst 8481 8483 8312 8600 8601
+ 7955 7971
+ 112 8603
+ 7974 7990
+ 109 8605
= 8606 2796
= 8605 1
+ 17 6809
+ 17 8609
+ 17 8610
+ 17 8611
+ 17 8612
+ 17 8613
+ 17 8614
+ 17 8615
+ 17 8616
+ 17 8617
+ 17 8618
+ 17 8619
+ 112 8620
+ 112 6837
+ 112 8622
+ 112 8623
+ 112 8624
+ 112 8625
+ 112 8626
+ 112 8627
+ 112 8628
+ 112 8629
+ 112 8630
+ 112 8631
+ 112 8632
+ 109 8633
= 8634 1
+ 112 8619
+ 17 8636
+ 109 8632
+ 112 8638
= 8639 2792
= 8638 1
+ 112 8618
+ 17 8642
+ 109 8631
+ 112 8644
= 8645 2792
= 8644 1
+ 112 8617
+ 17 8648
+ 109 8630
+ 112 8650
= 8651 2792
= 8650 1
+ 112 8616
+ 17 8654
+ 109 8629
+ 112 8656
= 8657 2792
= 8656 1
+ 112 8615
+ 17 8660
+ 109 8628
+ 112 8662
= 8663 2792
= 8662 1
+ 112 8614
+ 17 8666
+ 109 8627
+ 112 8668
= 8669 2792
= 8668 1
+ 112 8613
+ 17 8672
+ 109 8626
+ 112 8674
= 8675 2792
= 8674 1
+ 112 8612
+ 17 8678
+ 109 8625
+ 112 8680
= 8681 2792
= 8680 1
+ 112 8611
+ 17 8684
+ 109 8624
+ 112 8686
= 8687 2792
= 8686 1
+ 112 8610
+ 17 8690
+ 109 8623
+ 112 8692
= 8693 2792
= 8692 1
+ 112 8609
+ 17 8696
+ 109 8622
+ 112 8698
= 8699 2792
spec 4517 6809 4518
refl 8697
law 8702
subst 8700 8696 8455 8701 8703
spec 4517 8609 4518
subst 8695 8697 8456 8704 8705
refl 8691
law 8707
subst 8694 8690 8456 8706 8708
spec 4517 8610 4518
subst 8689 8691 8457 8709 8710
refl 8685
law 8712
subst 8688 8684 8457 8711 8713
spec 4517 8611 4518
subst 8683 8685 8458 8714 8715
refl 8679
law 8717
subst 8682 8678 8458 8716 8718
spec 4517 8612 4518
subst 8677 8679 8459 8719 8720
refl 8673
law 8722
subst 8676 8672 8459 8721 8723
spec 4517 8613 4518
subst 8671 8673 8460 8724 8725
refl 8667
law 8727
subst 8670 8666 8460 8726 8728
spec 4517 8614 4518
subst 8665 8667 8461 8729 8730
refl 8661
law 8732
subst 8664 8660 8461 8731 8733
spec 4517 8615 4518
subst 8659 8661 8462 8734 8735
refl 8655
law 8737
subst 8658 8654 8462 8736 8738
spec 4517 8616 4518
subst 8653 8655 8463 8739 8740
refl 8649
law 8742
subst 8652 8648 8463 8741 8743
spec 4517 8617 4518
subst 8647 8649 8464 8744 8745
refl 8643
law 8747
subst 8646 8642 8464 8746 8748
spec 4517 8618 4518
subst 8641 8643 8465 8749 8750
refl 8637
law 8752
subst 8640 8636 8465 8751 8753
spec 4517 8619 4518
subst 8635 8637 8466 8754 8755
+ 7954 7971
+ 112 8757
+ 7973 7990
+ 109 8759
= 8760 2796
= 8759 1
+ 17 6782
+ 17 8763
+ 17 8764
+ 17 8765
+ 17 8766
+ 17 8767
+ 17 8768
+ 17 8769
+ 17 8770
+ 17 8771
+ 17 8772
+ 17 8773
+ 112 8774
+ 112 6836
+ 112 8776
+ 112 8777
+ 112 8778
+ 112 8779
+ 112 8780
+ 112 8781
+ 112 8782
+ 112 8783
+ 112 8784
+ 112 8785
+ 112 8786
+ 109 8787
= 8788 1
+ 112 8773
+ 17 8790
+ 109 8786
+ 112 8792
= 8793 2792
= 8792 1
+ 112 8772
+ 17 8796
+ 109 8785
+ 112 8798
= 8799 2792
= 8798 1
+ 112 8771
+ 17 8802
+ 109 8784
+ 112 8804
= 8805 2792
= 8804 1
+ 112 8770
+ 17 8808
+ 109 8783
+ 112 8810
= 8811 2792
= 8810 1
+ 112 8769
+ 17 8814
+ 109 8782
+ 112 8816
= 8817 2792
= 8816 1
+ 112 8768
+ 17 8820
+ 109 8781
+ 112 8822
= 8823 2792
= 8822 1
+ 112 8767
+ 17 8826
+ 109 8780
+ 112 8828
= 8829 2792
= 8828 1
+ 112 8766
+ 17 8832
+ 109 8779
+ 112 8834
= 8835 2792
= 8834 1
+ 112 8765
+ 17 8838
+ 109 8778
+ 112 8840
= 8841 2792
= 8840 1
+ 112 8764
+ 17 8844
+ 109 8777
+ 112 8846
= 8847 2792
= 8846 1
+ 112 8763
+ 17 8850
+ 109 8776
+ 112 8852
= 8853 2792
spec 4517 6782 4518
refl 8851
law 8856
subst 8854 8850 8609 8855 8857
spec 4517 8763 4518
subst 8849 8851 8610 8858 8859
refl 8845
law 8861
subst 8848 8844 8610 8860 8862
spec 4517 8764 4518
subst 8843 8845 8611 8863 8864
refl 8839
law 8866
subst 8842 8838 8611 8865 8867
spec 4517 8765 4518
subst 8837 8839 8612 8868 8869
refl 8833
law 8871
subst 8836 8832 8612 8870 8872
spec 4517 8766 4518
subst 8831 8833 8613 8873 8874
refl 8827
law 8876
subst 8830 8826 8613 8875 8877
spec 4517 8767 4518
subst 8825 8827 8614 8878 8879
refl 8821
law 8881
subst 8824 8820 8614 8880 8882
spec 4517 8768 4518
subst 8819 8821 8615 8883 8884
refl 8815
law 8886
subst 8818 8814 8615 8885 8887
spec 4517 8769 4518
subst 8813 8815 8616 8888 8889
refl 8809
law 8891
subst 8812 8808 8616 8890 8892
spec 4517 8770 4518
subst 8807 8809 8617 8893 8894
refl 8803
law 8896
subst 8806 8802 8617 8895 8897
spec 4517 8771 4518
subst 8801 8803 8618 8898 8899
refl 8797
law 8901
subst 8800 8796 8618 8900 8902
spec 4517 8772 4518
subst 8795 8797 8619 8903 8904
refl 8791
law 8906
subst 8794 8790 8619 8905 8907
spec 4517 8773 4518
subst 8789 8791 8620 8908 8909
+ 6780 7971
+ 112 8911
+ 6834 7990
+ 109 8913
= 8914 2796
= 8913 1
+ 17 6781
+ 17 8917
+ 17 8918
+ 17 8919
+ 17 8920
+ 17 8921
+ 17 8922
+ 17 8923
+ 17 8924
+ 17 8925
+ 17 8926
+ 17 8927
+ 121 8928
+ 112 6835
+ 112 8930
+ 112 8931
+ 112 8932
+ 112 8933
+ 112 8934
+ 112 8935
+ 112 8936
+ 112 8937
+ 112 8938
+ 112 8939
+ 112 8940
+ 214 8941
= 8942 1
+ 121 8927
+ 17 8944
+ 214 8940
+ 112 8946
= 8947 2792
= 8946 1
+ 121 8926
+ 17 8950
+ 214 8939
+ 112 8952
= 8953 2792
= 8952 1
+ 121 8925
+ 17 8956
+ 214 8938
+ 112 8958
= 8959 2792
= 8958 1
+ 121 8924
+ 17 8962
+ 214 8937
+ 112 8964
= 8965 2792
= 8964 1
+ 121 8923
+ 17 8968
+ 214 8936
+ 112 8970
= 8971 2792
= 8970 1
+ 121 8922
+ 17 8974
+ 214 8935
+ 112 8976
= 8977 2792
= 8976 1
+ 121 8921
+ 17 8980
+ 214 8934
+ 112 8982
= 8983 2792
= 8982 1
+ 121 8920
+ 17 8986
+ 214 8933
+ 112 8988
= 8989 2792
= 8988 1
+ 121 8919
+ 17 8992
+ 214 8932
+ 112 8994
= 8995 2792
= 8994 1
+ 121 8918
+ 17 8998
+ 214 8931
+ 112 9000
= 9001 2792
= 9000 1
+ 121 8917
+ 17 9004
+ 214 8930
+ 112 9006
= 9007 2792
+ 214 2792
+ 112 7016
= 9009 9010
spec 7023 17 7024
spec 9011 6781 9012
refl 9005
law 9014
subst 9008 9004 8763 9013 9015
spec 9011 8917 9012
subst 9003 9005 8764 9016 9017
refl 8999
law 9019
subst 9002 8998 8764 9018 9020
spec 9011 8918 9012
subst 8997 8999 8765 9021 9022
refl 8993
law 9024
subst 8996 8992 8765 9023 9025
spec 9011 8919 9012
subst 8991 8993 8766 9026 9027
refl 8987
law 9029
subst 8990 8986 8766 9028 9030
spec 9011 8920 9012
subst 8985 8987 8767 9031 9032
refl 8981
law 9034
subst 8984 8980 8767 9033 9035
spec 9011 8921 9012
subst 8979 8981 8768 9036 9037
refl 8975
law 9039
subst 8978 8974 8768 9038 9040
spec 9011 8922 9012
subst 8973 8975 8769 9041 9042
refl 8969
law 9044
subst 8972 8968 8769 9043 9045
spec 9011 8923 9012
subst 8967 8969 8770 9046 9047
refl 8963
law 9049
subst 8966 8962 8770 9048 9050
spec 9011 8924 9012
subst 8961 8963 8771 9051 9052
refl 8957
law 9054
subst 8960 8956 8771 9053 9055
spec 9011 8925 9012
subst 8955 8957 8772 9056 9057
refl 8951
law 9059
subst 8954 8950 8772 9058 9060
spec 9011 8926 9012
subst 8949 8951 8773 9061 9062
refl 8945
law 9064
subst 8948 8944 8773 9063 9065
spec 9011 8927 9012
subst 8943 8945 8774 9066 9067
+ 6779 7971
+ 121 9069
+ 6833 7990
+ 214 9071
= 9072 7016
= 9071 1
+ 17 6780
+ 17 9075
+ 17 9076
+ 17 9077
+ 17 9078
+ 17 9079
+ 17 9080
+ 17 9081
+ 17 9082
+ 17 9083
+ 17 9084
+ 17 9085
+ 121 9086
+ 112 6834
+ 112 9088
+ 112 9089
+ 112 9090
+ 112 9091
+ 112 9092
+ 112 9093
+ 112 9094
+ 112 9095
+ 112 9096
+ 112 9097
+ 112 9098
+ 214 9099
= 9100 1
+ 121 9085
+ 17 9102
+ 214 9098
+ 112 9104
= 9105 2792
= 9104 1
+ 121 9084
+ 17 9108
+ 214 9097
+ 112 9110
= 9111 2792
= 9110 1
+ 121 9083
+ 17 9114
+ 214 9096
+ 112 9116
= 9117 2792
= 9116 1
+ 121 9082
+ 17 9120
+ 214 9095
+ 112 9122
= 9123 2792
= 9122 1
+ 121 9081
+ 17 9126
+ 214 9094
+ 112 9128
= 9129 2792
= 9128 1
+ 121 9080
+ 17 9132
+ 214 9093
+ 112 9134
= 9135 2792
= 9134 1
+ 121 9079
+ 17 9138
+ 214 9092
+ 112 9140
= 9141 2792
= 9140 1
+ 121 9078
+ 17 9144
+ 214 9091
+ 112 9146
= 9147 2792
= 9146 1
+ 121 9077
+ 17 9150
+ 214 9090
+ 112 9152
= 9153 2792
= 9152 1
+ 121 9076
+ 17 9156
+ 214 9089
+ 112 9158
= 9159 2792
= 9158 1
+ 121 9075
+ 17 9162
+ 214 9088
+ 112 9164
= 9165 2792
spec 9011 6780 9012
refl 9163
law 9168
subst 9166 9162 8917 9167 9169
spec 9011 9075 9012
subst 9161 9163 8918 9170 9171
refl 9157
law 9173
subst 9160 9156 8918 9172 9174
spec 9011 9076 9012
subst 9155 9157 8919 9175 9176
refl 9151
law 9178
subst 9154 9150 8919 9177 9179
spec 9011 9077 9012
subst 9149 9151 8920 9180 9181
refl 9145
law 9183
subst 9148 9144 8920 9182 9184
spec 9011 9078 9012
subst 9143 9145 8921 9185 9186
refl 9139
law 9188
subst 9142 9138 8921 9187 9189
spec 9011 9079 9012
subst 9137 9139 8922 9190 9191
refl 9133
law 9193
subst 9136 9132 8922 9192 9194
spec 9011 9080 9012
subst 9131 9133 8923 9195 9196
refl 9127
law 9198
subst 9130 9126 8923 9197 9199
spec 9011 9081 9012
subst 9125 9127 8924 9200 9201
refl 9121
law 9203
subst 9124 9120 8924 9202 9204
spec 9011 9082 9012
subst 9119 9121 8925 9205 9206
refl 9115
law 9208
subst 9118 9114 8925 9207 9209
spec 9011 9083 9012
subst 9113 9115 8926 9210 9211
refl 9109
law 9213
subst 9112 9108 8926 9212 9214
spec 9011 9084 9012
subst 9107 9109 8927 9215 9216
refl 9103
law 9218
subst 9106 9102 8927 9217 9219
spec 9011 9085 9012
subst 9101 9103 8928 9220 9221
+ 121 7971
+ 121 9223
+ 214 7990
+ 214 9225
= 9226 7016
= 9225 1
+ 121 7970
+ 17 9229
+ 214 7989
+ 112 9231
= 9232 2792
= 9231 1
+ 121 7969
+ 17 9235
+ 214 7988
+ 112 9237
= 9238 2792
= 9237 1
+ 121 7968
+ 17 9241
+ 214 7987
+ 112 9243
= 9244 2792
= 9243 1
+ 121 7967
+ 17 9247
+ 214 7986
+ 112 9249
= 9250 2792
= 9249 1
+ 121 7966
+ 17 9253
+ 214 7985
+ 112 9255
= 9256 2792
= 9255 1
+ 121 7965
+ 17 9259
+ 214 7984
+ 112 9261
= 9262 2792
= 9261 1
+ 121 7964
+ 17 9265
+ 214 7983
+ 112 9267
= 9268 2792
= 9267 1
+ 121 7963
+ 17 9271
+ 214 7982
+ 112 9273
= 9274 2792
= 9273 1
+ 121 7962
+ 17 9277
+ 214 7981
+ 112 9279
= 9280 2792
= 9279 1
+ 121 7961
+ 17 9283
+ 214 7980
+ 112 9285
= 9286 2792
= 9285 1
+ 121 7960
+ 17 9289
+ 214 7979
+ 112 9291
= 9292 2792
spec 9011 6779 9012
refl 9290
law 9295
subst 9293 9289 9075 9294 9296
spec 9011 7960 9012
subst 9288 9290 9076 9297 9298
refl 9284
law 9300
subst 9287 9283 9076 9299 9301
spec 9011 7961 9012
subst 9282 9284 9077 9302 9303
refl 9278
law 9305
subst 9281 9277 9077 9304 9306
spec 9011 7962 9012
subst 9276 9278 9078 9307 9308
refl 9272
law 9310
subst 9275 9271 9078 9309 9311
spec 9011 7963 9012
subst 9270 9272 9079 9312 9313
refl 9266
law 9315
subst 9269 9265 9079 9314 9316
spec 9011 7964 9012
subst 9264 9266 9080 9317 9318
refl 9260
law 9320
subst 9263 9259 9080 9319 9321
spec 9011 7965 9012
subst 9258 9260 9081 9322 9323
refl 9254
law 9325
subst 9257 9253 9081 9324 9326
spec 9011 7966 9012
subst 9252 9254 9082 9327 9328
refl 9248
law 9330
subst 9251 9247 9082 9329 9331
spec 9011 7967 9012
subst 9246 9248 9083 9332 9333
refl 9242
law 9335
subst 9245 9241 9083 9334 9336
spec 9011 7968 9012
subst 9240 9242 9084 9337 9338
refl 9236
law 9340
subst 9239 9235 9084 9339 9341
spec 9011 7969 9012
subst 9234 9236 9085 9342 9343
refl 9230
law 9345
subst 9233 9229 9085 9344 9346
spec 9011 7970 9012
subst 9228 9230 9086 9347 9348
refl 9224
law 9350
subst 9227 9223 9086 9349 9351
spec 7349 7971 7355
subst 9074 9224 9087 9352 9353
subst 9074 9087 8928 9222 9354
refl 9070
law 9356
subst 9073 9069 8928 9355 9357
spec 7364 7971 7365
subst 8916 9070 8929 9358 9359
subst 8916 8929 8774 9068 9360
refl 8912
law 9362
subst 8915 8911 8774 9361 9363
+ 7973 1
+ 109 7362
= 9365 9366
spec 4123 6780 4124
spec 9367 7971 9368
subst 8762 8912 8775 9364 9369
subst 8762 8775 8620 8910 9370
refl 8758
law 9372
subst 8761 8757 8620 9371 9373
+ 7974 1
+ 109 9365
= 9375 9376
spec 4123 7954 4124
spec 9377 7971 9378
subst 8608 8758 8621 9374 9379
subst 8608 8621 8466 8756 9380
refl 8604
law 9382
subst 8607 8603 8466 9381 9383
+ 7975 1
+ 109 9375
= 9385 9386
spec 4123 7955 4124
spec 9387 7971 9388
subst 8454 8604 8467 9384 9389
subst 8454 8467 8312 8602 9390
refl 8450
law 9392
subst 8453 8449 8312 9391 9393
+ 7976 1
+ 109 9385
= 9395 9396
spec 4123 7956 4124
spec 9397 7971 9398
subst 8300 8450 8313 9394 9399
subst 8300 8313 8158 8448 9400
refl 8296
law 9402
subst 8299 8295 8158 9401 9403
+ 7977 1
+ 109 9395
= 9405 9406
spec 4123 7957 4124
spec 9407 7971 9408
subst 8146 8296 8159 9404 9409
subst 8146 8159 8004 8294 9410
refl 8142
law 9412
subst 8145 8141 8004 9411 9413
+ 7978 1
+ 109 9405
= 9415 9416
spec 4123 7958 4124
spec 9417 7971 9418
subst 7992 8142 8005 9414 9419
subst 7992 8005 6826 8140 9420
+ 7959 716
+ 7978 6775
= 9423 9415
= 6775 1
+ 4413 6779
+ 4420 6833
= 9427 1
+ 4412 6779
+ 17 9429
+ 4419 6833
+ 112 9431
= 9432 2792
= 9431 1
+ 4411 6779
+ 17 9435
+ 4418 6833
+ 112 9437
= 9438 2792
= 9437 1
+ 4410 6779
+ 17 9441
+ 4417 6833
+ 112 9443
= 9444 2792
= 9443 1
+ 4409 6779
+ 17 9447
+ 4416 6833
+ 112 9449
= 9450 2792
= 9449 1
+ 4408 6779
+ 17 9453
+ 4415 6833
+ 112 9455
= 9456 2792
= 9455 1
+ 4407 6779
+ 17 9459
+ 2696 6833
+ 112 9461
= 9462 2792
= 9461 1
+ 4406 6779
+ 17 9465
+ 2695 6833
+ 112 9467
= 9468 2792
= 9467 1
+ 4405 6779
+ 17 9471
+ 2694 6833
+ 112 9473
= 9474 2792
= 9473 1
+ 4404 6779
+ 17 9477
+ 2693 6833
+ 112 9479
= 9480 2792
= 9479 1
+ 4403 6779
+ 17 9483
+ 2692 6833
+ 112 9485
= 9486 2792
+ 2692 1
+ 112 2792
= 9488 9489
spec 4177 17 4178
spec 9490 6779 9491
refl 9484
law 9493
subst 9487 9483 7961 9492 9494
+ 2693 1
+ 112 9488
= 9496 9497
spec 4177 4403 4178
spec 9498 6779 9499
subst 9482 9484 7962 9495 9500
refl 9478
law 9502
subst 9481 9477 7962 9501 9503
+ 2694 1
+ 112 9496
= 9505 9506
spec 4177 4404 4178
spec 9507 6779 9508
subst 9476 9478 7963 9504 9509
refl 9472
law 9511
subst 9475 9471 7963 9510 9512
+ 2695 1
+ 112 9505
= 9514 9515
spec 4177 4405 4178
spec 9516 6779 9517
subst 9470 9472 7964 9513 9518
refl 9466
law 9520
subst 9469 9465 7964 9519 9521
+ 2696 1
+ 112 9514
= 9523 9524
spec 4177 4406 4178
spec 9525 6779 9526
subst 9464 9466 7965 9522 9527
refl 9460
law 9529
subst 9463 9459 7965 9528 9530
+ 4415 1
+ 112 9523
= 9532 9533
spec 4177 4407 4178
spec 9534 6779 9535
subst 9458 9460 7966 9531 9536
refl 9454
law 9538
subst 9457 9453 7966 9537 9539
+ 4416 1
+ 112 9532
= 9541 9542
spec 4177 4408 4178
spec 9543 6779 9544
subst 9452 9454 7967 9540 9545
refl 9448
law 9547
subst 9451 9447 7967 9546 9548
+ 4417 1
+ 112 9541
= 9550 9551
spec 4177 4409 4178
spec 9552 6779 9553
subst 9446 9448 7968 9549 9554
refl 9442
law 9556
subst 9445 9441 7968 9555 9557
+ 4418 1
+ 112 9550
= 9559 9560
spec 4177 4410 4178
spec 9561 6779 9562
subst 9440 9442 7969 9558 9563
refl 9436
law 9565
subst 9439 9435 7969 9564 9566
+ 4419 1
+ 112 9559
= 9568 9569
spec 4177 4411 4178
spec 9570 6779 9571
subst 9434 9436 7970 9567 9572
refl 9430
law 9574
subst 9433 9429 7970 9573 9575
+ 4420 1
+ 112 9568
= 9577 9578
spec 4177 4412 4178
spec 9579 6779 9580
subst 9428 9430 7971 9576 9581
+ 4413 242
+ 4420 267
= 9584 9577
= 267 1
= 267 2297
refl 242
law 9588
subst 9587 88 821 1736 9589
subst 9586 7871 6779 7896 9590
refl 9583
law 9592
subst 9585 242 6779 9591 9593
+ 1 267
= 6775 9595
refl 716
law 9597
subst 9596 715 4413 5603 9598
subst 9425 9583 9426 9594 9599
subst 9425 9426 7971 9582 9600
refl 9422
law 9602
subst 9424 716 7971 9601 9603
+ 1 6775
= 6776 9605
= 6767 1
+ 2696 6780
+ 2727 6834
= 9609 1
+ 2695 6780
+ 112 9611
+ 2726 6834
+ 109 9613
= 9614 2796
= 9613 1
+ 2694 6780
+ 112 9617
+ 2725 6834
+ 109 9619
= 9620 2796
= 9619 1
+ 2693 6780
+ 112 9623
+ 2724 6834
+ 109 9625
= 9626 2796
= 9625 1
+ 2692 6780
+ 112 9629
+ 2723 6834
+ 109 9631
= 9632 2796
spec 4119 6780 4125
refl 9630
law 9635
subst 9633 9629 7955 9634 9636
spec 4134 6780 4135
subst 9628 9630 7956 9637 9638
refl 9624
law 9640
subst 9627 9623 7956 9639 9641
spec 4144 6780 4145
subst 9622 9624 7957 9642 9643
refl 9618
law 9645
subst 9621 9617 7957 9644 9646
spec 4154 6780 4155
subst 9616 9618 7958 9647 9648
refl 9612
law 9650
subst 9615 9611 7958 9649 9651
spec 4164 6780 4165
subst 9610 9612 7959 9652 9653
+ 2696 711
+ 2727 6766
= 9656 4162
= 6766 1
= 6766 2297
refl 711
law 9660
subst 9659 89 822 1741 9661
subst 9658 7862 6780 7907 9662
refl 9655
law 9664
subst 9657 711 6780 9663 9665
+ 1 6766
= 6767 9667
refl 712
law 9669
subst 9668 223 2696 5701 9670
subst 9607 9655 9608 9666 9671
subst 9607 9608 7959 9654 9672
refl 7952
law 9674
subst 9606 712 7959 9673 9675
subst 7953 9422 7972 9604 9676
subst 7953 7972 6826 9421 9677
+ 7952 721
refl 9679
law 9680
subst 7951 7952 6826 9678 9681
subst 6778 7551 6832 7663 9682
subst 6778 6832 6806 7550 9683
subst 6778 6806 722 7950 9684
subst 6770 716 714 6774 9685
subst 6761 712 222 6765 9686
+ 92 92
+ 92 9688
+ 92 9689
+ 92 9690
+ 92 9691
+ 100 9692
+ 100 9693
+ 100 9694
+ 100 9695
+ 100 9696
+ 100 9697
+ 100 9698
+ 100 9699
+ 100 9700
+ 100 9701
+ 100 9702
+ 100 9703
+ 106 9704
+ 106 9705
+ 106 9706
+ 106 9707
+ 106 9708
+ 106 9709
+ 246 6758
+ 9711 772
= 1 9712
= 9712 1
+ 9704 6831
+ 85 85
+ 85 9716
+ 85 9717
+ 85 9718
+ 85 9719
+ 92 9720
+ 92 9721
+ 92 9722
+ 92 9723
+ 92 9724
+ 92 9725
+ 92 9726
+ 92 9727
+ 92 9728
+ 92 9729
+ 92 9730
+ 92 9731
+ 9732 6859
= 9733 1
+ 106 9703
+ 106 9735
+ 106 9736
+ 106 9737
+ 106 9738
+ 106 9739
+ 100 9740
+ 103 9731
+ 103 9742
+ 103 9743
+ 103 9744
+ 103 9745
+ 103 9746
+ 92 9747
= 9748 1
+ 100 9739
+ 106 9750
+ 92 9746
+ 103 9752
= 9753 6989
= 9752 1
+ 100 9738
+ 106 9756
+ 92 9745
+ 103 9758
= 9759 6989
= 9758 1
+ 100 9737
+ 106 9762
+ 92 9744
+ 103 9764
= 9765 6989
= 9764 1
+ 100 9736
+ 106 9768
+ 92 9743
+ 103 9770
= 9771 6989
= 9770 1
+ 100 9735
+ 106 9774
+ 92 9742
+ 103 9776
= 9777 6989
+ 92 6989
+ 92 1
+ 103 9780
= 9779 9781
+ 85 8
+ 85 1
+ 5 9784
= 9783 9785
all 9786
spec 34 100 441
spec 9787 106 9788
spec 9782 9703 9789
refl 9775
law 9791
subst 9778 9774 9705 9790 9792
spec 9782 9735 9789
subst 9773 9775 9706 9793 9794
refl 9769
law 9796
subst 9772 9768 9706 9795 9797
spec 9782 9736 9789
subst 9767 9769 9707 9798 9799
refl 9763
law 9801
subst 9766 9762 9707 9800 9802
spec 9782 9737 9789
subst 9761 9763 9708 9803 9804
refl 9757
law 9806
subst 9760 9756 9708 9805 9807
spec 9782 9738 9789
subst 9755 9757 9709 9808 9809
refl 9751
law 9811
subst 9754 9750 9709 9810 9812
spec 9782 9739 9789
subst 9749 9751 9710 9813 9814
+ 9703 6831
+ 100 9816
+ 9731 6859
+ 92 9818
= 9819 9780
= 9818 1
+ 106 9702
+ 106 9822
+ 106 9823
+ 106 9824
+ 106 9825
+ 106 9826
+ 100 9827
+ 103 9730
+ 103 9829
+ 103 9830
+ 103 9831
+ 103 9832
+ 103 9833
+ 92 9834
= 9835 1
+ 100 9826
+ 106 9837
+ 92 9833
+ 103 9839
= 9840 6989
= 9839 1
+ 100 9825
+ 106 9843
+ 92 9832
+ 103 9845
= 9846 6989
= 9845 1
+ 100 9824
+ 106 9849
+ 92 9831
+ 103 9851
= 9852 6989
= 9851 1
+ 100 9823
+ 106 9855
+ 92 9830
+ 103 9857
= 9858 6989
= 9857 1
+ 100 9822
+ 106 9861
+ 92 9829
+ 103 9863
= 9864 6989
spec 9782 9702 9789
refl 9862
law 9867
subst 9865 9861 9735 9866 9868
spec 9782 9822 9789
subst 9860 9862 9736 9869 9870
refl 9856
law 9872
subst 9859 9855 9736 9871 9873
spec 9782 9823 9789
subst 9854 9856 9737 9874 9875
refl 9850
law 9877
subst 9853 9849 9737 9876 9878
spec 9782 9824 9789
subst 9848 9850 9738 9879 9880
refl 9844
law 9882
subst 9847 9843 9738 9881 9883
spec 9782 9825 9789
subst 9842 9844 9739 9884 9885
refl 9838
law 9887
subst 9841 9837 9739 9886 9888
spec 9782 9826 9789
subst 9836 9838 9740 9889 9890
+ 9702 6831
+ 100 9892
+ 9730 6859
+ 92 9894
= 9895 9780
= 9894 1
+ 106 9701
+ 106 9898
+ 106 9899
+ 106 9900
+ 106 9901
+ 106 9902
+ 100 9903
+ 103 9729
+ 103 9905
+ 103 9906
+ 103 9907
+ 103 9908
+ 103 9909
+ 92 9910
= 9911 1
+ 100 9902
+ 106 9913
+ 92 9909
+ 103 9915
= 9916 6989
= 9915 1
+ 100 9901
+ 106 9919
+ 92 9908
+ 103 9921
= 9922 6989
= 9921 1
+ 100 9900
+ 106 9925
+ 92 9907
+ 103 9927
= 9928 6989
= 9927 1
+ 100 9899
+ 106 9931
+ 92 9906
+ 103 9933
= 9934 6989
= 9933 1
+ 100 9898
+ 106 9937
+ 92 9905
+ 103 9939
= 9940 6989
spec 9782 9701 9789
refl 9938
law 9943
subst 9941 9937 9822 9942 9944
spec 9782 9898 9789
subst 9936 9938 9823 9945 9946
refl 9932
law 9948
subst 9935 9931 9823 9947 9949
spec 9782 9899 9789
subst 9930 9932 9824 9950 9951
refl 9926
law 9953
subst 9929 9925 9824 9952 9954
spec 9782 9900 9789
subst 9924 9926 9825 9955 9956
refl 9920
law 9958
subst 9923 9919 9825 9957 9959
spec 9782 9901 9789
subst 9918 9920 9826 9960 9961
refl 9914
law 9963
subst 9917 9913 9826 9962 9964
spec 9782 9902 9789
subst 9912 9914 9827 9965 9966
+ 9701 6831
+ 100 9968
+ 9729 6859
+ 92 9970
= 9971 9780
= 9970 1
+ 106 9700
+ 106 9974
+ 106 9975
+ 106 9976
+ 106 9977
+ 106 9978
+ 100 9979
+ 103 9728
+ 103 9981
+ 103 9982
+ 103 9983
+ 103 9984
+ 103 9985
+ 92 9986
= 9987 1
+ 100 9978
+ 106 9989
+ 92 9985
+ 103 9991
= 9992 6989
= 9991 1
+ 100 9977
+ 106 9995
+ 92 9984
+ 103 9997
= 9998 6989
= 9997 1
+ 100 9976
+ 106 10001
+ 92 9983
+ 103 10003
= 10004 6989
= 10003 1
+ 100 9975
+ 106 10007
+ 92 9982
+ 103 10009
= 10010 6989
= 10009 1
+ 100 9974
+ 106 10013
+ 92 9981
+ 103 10015
= 10016 6989
spec 9782 9700 9789
refl 10014
law 10019
subst 10017 10013 9898 10018 10020
spec 9782 9974 9789
subst 10012 10014 9899 10021 10022
refl 10008
law 10024
subst 10011 10007 9899 10023 10025
spec 9782 9975 9789
subst 10006 10008 9900 10026 10027
refl 10002
law 10029
subst 10005 10001 9900 10028 10030
spec 9782 9976 9789
subst 10000 10002 9901 10031 10032
refl 9996
law 10034
subst 9999 9995 9901 10033 10035
spec 9782 9977 9789
subst 9994 9996 9902 10036 10037
refl 9990
law 10039
subst 9993 9989 9902 10038 10040
spec 9782 9978 9789
subst 9988 9990 9903 10041 10042
+ 9700 6831
+ 100 10044
+ 9728 6859
+ 92 10046
= 10047 9780
= 10046 1
+ 106 9699
+ 106 10050
+ 106 10051
+ 106 10052
+ 106 10053
+ 106 10054
+ 100 10055
+ 103 9727
+ 103 10057
+ 103 10058
+ 103 10059
+ 103 10060
+ 103 10061
+ 92 10062
= 10063 1
+ 100 10054
+ 106 10065
+ 92 10061
+ 103 10067
= 10068 6989
= 10067 1
+ 100 10053
+ 106 10071
+ 92 10060
+ 103 10073
= 10074 6989
= 10073 1
+ 100 10052
+ 106 10077
+ 92 10059
+ 103 10079
= 10080 6989
= 10079 1
+ 100 10051
+ 106 10083
+ 92 10058
+ 103 10085
= 10086 6989
= 10085 1
+ 100 10050
+ 106 10089
+ 92 10057
+ 103 10091
= 10092 6989
spec 9782 9699 9789
refl 10090
law 10095
subst 10093 10089 9974 10094 10096
spec 9782 10050 9789
subst 10088 10090 9975 10097 10098
refl 10084
law 10100
subst 10087 10083 9975 10099 10101
spec 9782 10051 9789
subst 10082 10084 9976 10102 10103
refl 10078
law 10105
subst 10081 10077 9976 10104 10106
spec 9782 10052 9789
subst 10076 10078 9977 10107 10108
refl 10072
law 10110
subst 10075 10071 9977 10109 10111
spec 9782 10053 9789
subst 10070 10072 9978 10112 10113
refl 10066
law 10115
subst 10069 10065 9978 10114 10116
spec 9782 10054 9789
subst 10064 10066 9979 10117 10118
+ 9699 6831
+ 100 10120
+ 9727 6859
+ 92 10122
= 10123 9780
= 10122 1
+ 106 9698
+ 106 10126
+ 106 10127
+ 106 10128
+ 106 10129
+ 106 10130
+ 100 10131
+ 103 9726
+ 103 10133
+ 103 10134
+ 103 10135
+ 103 10136
+ 103 10137
+ 92 10138
= 10139 1
+ 100 10130
+ 106 10141
+ 92 10137
+ 103 10143
= 10144 6989
= 10143 1
+ 100 10129
+ 106 10147
+ 92 10136
+ 103 10149
= 10150 6989
= 10149 1
+ 100 10128
+ 106 10153
+ 92 10135
+ 103 10155
= 10156 6989
= 10155 1
+ 100 10127
+ 106 10159
+ 92 10134
+ 103 10161
= 10162 6989
= 10161 1
+ 100 10126
+ 106 10165
+ 92 10133
+ 103 10167
= 10168 6989
spec 9782 9698 9789
refl 10166
law 10171
subst 10169 10165 10050 10170 10172
spec 9782 10126 9789
subst 10164 10166 10051 10173 10174
refl 10160
law 10176
subst 10163 10159 10051 10175 10177
spec 9782 10127 9789
subst 10158 10160 10052 10178 10179
refl 10154
law 10181
subst 10157 10153 10052 10180 10182
spec 9782 10128 9789
subst 10152 10154 10053 10183 10184
refl 10148
law 10186
subst 10151 10147 10053 10185 10187
spec 9782 10129 9789
subst 10146 10148 10054 10188 10189
refl 10142
law 10191
subst 10145 10141 10054 10190 10192
spec 9782 10130 9789
subst 10140 10142 10055 10193 10194
+ 9698 6831
+ 100 10196
+ 9726 6859
+ 92 10198
= 10199 9780
= 10198 1
+ 106 9697
+ 106 10202
+ 106 10203
+ 106 10204
+ 106 10205
+ 106 10206
+ 100 10207
+ 103 9725
+ 103 10209
+ 103 10210
+ 103 10211
+ 103 10212
+ 103 10213
+ 92 10214
= 10215 1
+ 100 10206
+ 106 10217
+ 92 10213
+ 103 10219
= 10220 6989
= 10219 1
+ 100 10205
+ 106 10223
+ 92 10212
+ 103 10225
= 10226 6989
= 10225 1
+ 100 10204
+ 106 10229
+ 92 10211
+ 103 10231
= 10232 6989
= 10231 1
+ 100 10203
+ 106 10235
+ 92 10210
+ 103 10237
= 10238 6989
= 10237 1
+ 100 10202
+ 106 10241
+ 92 10209
+ 103 10243
= 10244 6989
spec 9782 9697 9789
refl 10242
law 10247
subst 10245 10241 10126 10246 10248
spec 9782 10202 9789
subst 10240 10242 10127 10249 10250
refl 10236
law 10252
subst 10239 10235 10127 10251 10253
spec 9782 10203 9789
subst 10234 10236 10128 10254 10255
refl 10230
law 10257
subst 10233 10229 10128 10256 10258
spec 9782 10204 9789
subst 10228 10230 10129 10259 10260
refl 10224
law 10262
subst 10227 10223 10129 10261 10263
spec 9782 10205 9789
subst 10222 10224 10130 10264 10265
refl 10218
law 10267
subst 10221 10217 10130 10266 10268
spec 9782 10206 9789
subst 10216 10218 10131 10269 10270
+ 9697 6831
+ 100 10272
+ 9725 6859
+ 92 10274
= 10275 9780
= 10274 1
+ 106 9696
+ 106 10278
+ 106 10279
+ 106 10280
+ 106 10281
+ 106 10282
+ 100 10283
+ 103 9724
+ 103 10285
+ 103 10286
+ 103 10287
+ 103 10288
+ 103 10289
+ 92 10290
= 10291 1
+ 100 10282
+ 106 10293
+ 92 10289
+ 103 10295
= 10296 6989
= 10295 1
+ 100 10281
+ 106 10299
+ 92 10288
+ 103 10301
= 10302 6989
= 10301 1
+ 100 10280
+ 106 10305
+ 92 10287
+ 103 10307
= 10308 6989
= 10307 1
+ 100 10279
+ 106 10311
+ 92 10286
+ 103 10313
= 10314 6989
= 10313 1
+ 100 10278
+ 106 10317
+ 92 10285
+ 103 10319
= 10320 6989
spec 9782 9696 9789
refl 10318
law 10323
subst 10321 10317 10202 10322 10324
spec 9782 10278 9789
subst 10316 10318 10203 10325 10326
refl 10312
law 10328
subst 10315 10311 10203 10327 10329
spec 9782 10279 9789
subst 10310 10312 10204 10330 10331
refl 10306
law 10333
subst 10309 10305 10204 10332 10334
spec 9782 10280 9789
subst 10304 10306 10205 10335 10336
refl 10300
law 10338
subst 10303 10299 10205 10337 10339
spec 9782 10281 9789
subst 10298 10300 10206 10340 10341
refl 10294
law 10343
subst 10297 10293 10206 10342 10344
spec 9782 10282 9789
subst 10292 10294 10207 10345 10346
+ 9696 6831
+ 100 10348
+ 9724 6859
+ 92 10350
= 10351 9780
= 10350 1
+ 106 9695
+ 106 10354
+ 106 10355
+ 106 10356
+ 106 10357
+ 106 10358
+ 100 10359
+ 103 9723
+ 103 10361
+ 103 10362
+ 103 10363
+ 103 10364
+ 103 10365
+ 92 10366
= 10367 1
+ 100 10358
+ 106 10369
+ 92 10365
+ 103 10371
= 10372 6989
= 10371 1
+ 100 10357
+ 106 10375
+ 92 10364
+ 103 10377
= 10378 6989
= 10377 1
+ 100 10356
+ 106 10381
+ 92 10363
+ 103 10383
= 10384 6989
= 10383 1
+ 100 10355
+ 106 10387
+ 92 10362
+ 103 10389
= 10390 6989
= 10389 1
+ 100 10354
+ 106 10393
+ 92 10361
+ 103 10395
= 10396 6989
spec 9782 9695 9789
refl 10394
law 10399
subst 10397 10393 10278 10398 10400
spec 9782 10354 9789
subst 10392 10394 10279 10401 10402
refl 10388
law 10404
subst 10391 10387 10279 10403 10405
spec 9782 10355 9789
subst 10386 10388 10280 10406 10407
refl 10382
law 10409
subst 10385 10381 10280 10408 10410
spec 9782 10356 9789
subst 10380 10382 10281 10411 10412
refl 10376
law 10414
subst 10379 10375 10281 10413 10415
spec 9782 10357 9789
subst 10374 10376 10282 10416 10417
refl 10370
law 10419
subst 10373 10369 10282 10418 10420
spec 9782 10358 9789
subst 10368 10370 10283 10421 10422
+ 9695 6831
+ 100 10424
+ 9723 6859
+ 92 10426
= 10427 9780
= 10426 1
+ 106 9694
+ 106 10430
+ 106 10431
+ 106 10432
+ 106 10433
+ 106 10434
+ 100 10435
+ 103 9722
+ 103 10437
+ 103 10438
+ 103 10439
+ 103 10440
+ 103 10441
+ 92 10442
= 10443 1
+ 100 10434
+ 106 10445
+ 92 10441
+ 103 10447
= 10448 6989
= 10447 1
+ 100 10433
+ 106 10451
+ 92 10440
+ 103 10453
= 10454 6989
= 10453 1
+ 100 10432
+ 106 10457
+ 92 10439
+ 103 10459
= 10460 6989
= 10459 1
+ 100 10431
+ 106 10463
+ 92 10438
+ 103 10465
= 10466 6989
= 10465 1
+ 100 10430
+ 106 10469
+ 92 10437
+ 103 10471
= 10472 6989
spec 9782 9694 9789
refl 10470
law 10475
subst 10473 10469 10354 10474 10476
spec 9782 10430 9789
subst 10468 10470 10355 10477 10478
refl 10464
law 10480
subst 10467 10463 10355 10479 10481
spec 9782 10431 9789
subst 10462 10464 10356 10482 10483
refl 10458
law 10485
subst 10461 10457 10356 10484 10486
spec 9782 10432 9789
subst 10456 10458 10357 10487 10488
refl 10452
law 10490
subst 10455 10451 10357 10489 10491
spec 9782 10433 9789
subst 10450 10452 10358 10492 10493
refl 10446
law 10495
subst 10449 10445 10358 10494 10496
spec 9782 10434 9789
subst 10444 10446 10359 10497 10498
+ 9694 6831
+ 100 10500
+ 9722 6859
+ 92 10502
= 10503 9780
= 10502 1
+ 106 9693
+ 106 10506
+ 106 10507
+ 106 10508
+ 106 10509
+ 106 10510
+ 100 10511
+ 103 9721
+ 103 10513
+ 103 10514
+ 103 10515
+ 103 10516
+ 103 10517
+ 92 10518
= 10519 1
+ 100 10510
+ 106 10521
+ 92 10517
+ 103 10523
= 10524 6989
= 10523 1
+ 100 10509
+ 106 10527
+ 92 10516
+ 103 10529
= 10530 6989
= 10529 1
+ 100 10508
+ 106 10533
+ 92 10515
+ 103 10535
= 10536 6989
= 10535 1
+ 100 10507
+ 106 10539
+ 92 10514
+ 103 10541
= 10542 6989
= 10541 1
+ 100 10506
+ 106 10545
+ 92 10513
+ 103 10547
= 10548 6989
spec 9782 9693 9789
refl 10546
law 10551
subst 10549 10545 10430 10550 10552
spec 9782 10506 9789
subst 10544 10546 10431 10553 10554
refl 10540
law 10556
subst 10543 10539 10431 10555 10557
spec 9782 10507 9789
subst 10538 10540 10432 10558 10559
refl 10534
law 10561
subst 10537 10533 10432 10560 10562
spec 9782 10508 9789
subst 10532 10534 10433 10563 10564
refl 10528
law 10566
subst 10531 10527 10433 10565 10567
spec 9782 10509 9789
subst 10526 10528 10434 10568 10569
refl 10522
law 10571
subst 10525 10521 10434 10570 10572
spec 9782 10510 9789
subst 10520 10522 10435 10573 10574
+ 9693 6831
+ 100 10576
+ 9721 6859
+ 92 10578
= 10579 9780
= 10578 1
+ 106 9692
+ 106 10582
+ 106 10583
+ 106 10584
+ 106 10585
+ 106 10586
+ 100 10587
+ 103 9720
+ 103 10589
+ 103 10590
+ 103 10591
+ 103 10592
+ 103 10593
+ 92 10594
= 10595 1
+ 100 10586
+ 106 10597
+ 92 10593
+ 103 10599
= 10600 6989
= 10599 1
+ 100 10585
+ 106 10603
+ 92 10592
+ 103 10605
= 10606 6989
= 10605 1
+ 100 10584
+ 106 10609
+ 92 10591
+ 103 10611
= 10612 6989
= 10611 1
+ 100 10583
+ 106 10615
+ 92 10590
+ 103 10617
= 10618 6989
= 10617 1
+ 100 10582
+ 106 10621
+ 92 10589
+ 103 10623
= 10624 6989
spec 9782 9692 9789
refl 10622
law 10627
subst 10625 10621 10506 10626 10628
spec 9782 10582 9789
subst 10620 10622 10507 10629 10630
refl 10616
law 10632
subst 10619 10615 10507 10631 10633
spec 9782 10583 9789
subst 10614 10616 10508 10634 10635
refl 10610
law 10637
subst 10613 10609 10508 10636 10638
spec 9782 10584 9789
subst 10608 10610 10509 10639 10640
refl 10604
law 10642
subst 10607 10603 10509 10641 10643
spec 9782 10585 9789
subst 10602 10604 10510 10644 10645
refl 10598
law 10647
subst 10601 10597 10510 10646 10648
spec 9782 10586 9789
subst 10596 10598 10511 10649 10650
+ 9692 6831
+ 100 10652
+ 9720 6859
+ 92 10654
= 10655 9780
= 10654 1
+ 106 9691
+ 106 10658
+ 106 10659
+ 106 10660
+ 106 10661
+ 106 10662
+ 92 10663
+ 103 9719
+ 103 10665
+ 103 10666
+ 103 10667
+ 103 10668
+ 103 10669
+ 85 10670
= 10671 1
+ 92 10662
+ 106 10673
+ 85 10669
+ 103 10675
= 10676 6989
= 10675 1
+ 92 10661
+ 106 10679
+ 85 10668
+ 103 10681
= 10682 6989
= 10681 1
+ 92 10660
+ 106 10685
+ 85 10667
+ 103 10687
= 10688 6989
= 10687 1
+ 92 10659
+ 106 10691
+ 85 10666
+ 103 10693
= 10694 6989
= 10693 1
+ 92 10658
+ 106 10697
+ 85 10665
+ 103 10699
= 10700 6989
+ 85 6989
+ 103 9784
= 10702 10703
+ 121 8
+ 121 1
+ 5 10706
= 10705 10707
all 10708
spec 34 92 441
spec 10709 106 10710
spec 10704 9691 10711
refl 10698
law 10713
subst 10701 10697 10582 10712 10714
spec 10704 10658 10711
subst 10696 10698 10583 10715 10716
refl 10692
law 10718
subst 10695 10691 10583 10717 10719
spec 10704 10659 10711
subst 10690 10692 10584 10720 10721
refl 10686
law 10723
subst 10689 10685 10584 10722 10724
spec 10704 10660 10711
subst 10684 10686 10585 10725 10726
refl 10680
law 10728
subst 10683 10679 10585 10727 10729
spec 10704 10661 10711
subst 10678 10680 10586 10730 10731
refl 10674
law 10733
subst 10677 10673 10586 10732 10734
spec 10704 10662 10711
subst 10672 10674 10587 10735 10736
+ 9691 6831
+ 92 10738
+ 9719 6859
+ 85 10740
= 10741 9784
= 10740 1
+ 106 9690
+ 106 10744
+ 106 10745
+ 106 10746
+ 106 10747
+ 106 10748
+ 92 10749
+ 103 9718
+ 103 10751
+ 103 10752
+ 103 10753
+ 103 10754
+ 103 10755
+ 85 10756
= 10757 1
+ 92 10748
+ 106 10759
+ 85 10755
+ 103 10761
= 10762 6989
= 10761 1
+ 92 10747
+ 106 10765
+ 85 10754
+ 103 10767
= 10768 6989
= 10767 1
+ 92 10746
+ 106 10771
+ 85 10753
+ 103 10773
= 10774 6989
= 10773 1
+ 92 10745
+ 106 10777
+ 85 10752
+ 103 10779
= 10780 6989
= 10779 1
+ 92 10744
+ 106 10783
+ 85 10751
+ 103 10785
= 10786 6989
spec 10704 9690 10711
refl 10784
law 10789
subst 10787 10783 10658 10788 10790
spec 10704 10744 10711
subst 10782 10784 10659 10791 10792
refl 10778
law 10794
subst 10781 10777 10659 10793 10795
spec 10704 10745 10711
subst 10776 10778 10660 10796 10797
refl 10772
law 10799
subst 10775 10771 10660 10798 10800
spec 10704 10746 10711
subst 10770 10772 10661 10801 10802
refl 10766
law 10804
subst 10769 10765 10661 10803 10805
spec 10704 10747 10711
subst 10764 10766 10662 10806 10807
refl 10760
law 10809
subst 10763 10759 10662 10808 10810
spec 10704 10748 10711
subst 10758 10760 10663 10811 10812
+ 9690 6831
+ 92 10814
+ 9718 6859
+ 85 10816
= 10817 9784
= 10816 1
+ 106 9689
+ 106 10820
+ 106 10821
+ 106 10822
+ 106 10823
+ 106 10824
+ 92 10825
+ 103 9717
+ 103 10827
+ 103 10828
+ 103 10829
+ 103 10830
+ 103 10831
+ 85 10832
= 10833 1
+ 92 10824
+ 106 10835
+ 85 10831
+ 103 10837
= 10838 6989
= 10837 1
+ 92 10823
+ 106 10841
+ 85 10830
+ 103 10843
= 10844 6989
= 10843 1
+ 92 10822
+ 106 10847
+ 85 10829
+ 103 10849
= 10850 6989
= 10849 1
+ 92 10821
+ 106 10853
+ 85 10828
+ 103 10855
= 10856 6989
= 10855 1
+ 92 10820
+ 106 10859
+ 85 10827
+ 103 10861
= 10862 6989
spec 10704 9689 10711
refl 10860
law 10865
subst 10863 10859 10744 10864 10866
spec 10704 10820 10711
subst 10858 10860 10745 10867 10868
refl 10854
law 10870
subst 10857 10853 10745 10869 10871
spec 10704 10821 10711
subst 10852 10854 10746 10872 10873
refl 10848
law 10875
subst 10851 10847 10746 10874 10876
spec 10704 10822 10711
subst 10846 10848 10747 10877 10878
refl 10842
law 10880
subst 10845 10841 10747 10879 10881
spec 10704 10823 10711
subst 10840 10842 10748 10882 10883
refl 10836
law 10885
subst 10839 10835 10748 10884 10886
spec 10704 10824 10711
subst 10834 10836 10749 10887 10888
+ 9689 6831
+ 92 10890
+ 9717 6859
+ 85 10892
= 10893 9784
= 10892 1
+ 106 9688
+ 106 10896
+ 106 10897
+ 106 10898
+ 106 10899
+ 106 10900
+ 92 10901
+ 103 9716
+ 103 10903
+ 103 10904
+ 103 10905
+ 103 10906
+ 103 10907
+ 85 10908
= 10909 1
+ 92 10900
+ 106 10911
+ 85 10907
+ 103 10913
= 10914 6989
= 10913 1
+ 92 10899
+ 106 10917
+ 85 10906
+ 103 10919
= 10920 6989
= 10919 1
+ 92 10898
+ 106 10923
+ 85 10905
+ 103 10925
= 10926 6989
= 10925 1
+ 92 10897
+ 106 10929
+ 85 10904
+ 103 10931
= 10932 6989
= 10931 1
+ 92 10896
+ 106 10935
+ 85 10903
+ 103 10937
= 10938 6989
spec 10704 9688 10711
refl 10936
law 10941
subst 10939 10935 10820 10940 10942
spec 10704 10896 10711
subst 10934 10936 10821 10943 10944
refl 10930
law 10946
subst 10933 10929 10821 10945 10947
spec 10704 10897 10711
subst 10928 10930 10822 10948 10949
refl 10924
law 10951
subst 10927 10923 10822 10950 10952
spec 10704 10898 10711
subst 10922 10924 10823 10953 10954
refl 10918
law 10956
subst 10921 10917 10823 10955 10957
spec 10704 10899 10711
subst 10916 10918 10824 10958 10959
refl 10912
law 10961
subst 10915 10911 10824 10960 10962
spec 10704 10900 10711
subst 10910 10912 10825 10963 10964
+ 9688 6831
+ 92 10966
+ 9716 6859
+ 85 10968
= 10969 9784
= 10968 1
+ 106 92
+ 106 10972
+ 106 10973
+ 106 10974
+ 106 10975
+ 106 10976
+ 92 10977
+ 103 85
+ 103 10979
+ 103 10980
+ 103 10981
+ 103 10982
+ 103 10983
+ 85 10984
= 10985 1
+ 92 10976
+ 106 10987
+ 85 10983
+ 103 10989
= 10990 6989
= 10989 1
+ 92 10975
+ 106 10993
+ 85 10982
+ 103 10995
= 10996 6989
= 10995 1
+ 92 10974
+ 106 10999
+ 85 10981
+ 103 11001
= 11002 6989
= 11001 1
+ 92 10973
+ 106 11005
+ 85 10980
+ 103 11007
= 11008 6989
= 11007 1
+ 92 10972
+ 106 11011
+ 85 10979
+ 103 11013
= 11014 6989
spec 10704 92 10711
refl 11012
law 11017
subst 11015 11011 10896 11016 11018
spec 10704 10972 10711
subst 11010 11012 10897 11019 11020
refl 11006
law 11022
subst 11009 11005 10897 11021 11023
spec 10704 10973 10711
subst 11004 11006 10898 11024 11025
refl 11000
law 11027
subst 11003 10999 10898 11026 11028
spec 10704 10974 10711
subst 10998 11000 10899 11029 11030
refl 10994
law 11032
subst 10997 10993 10899 11031 11033
spec 10704 10975 10711
subst 10992 10994 10900 11034 11035
refl 10988
law 11037
subst 10991 10987 10900 11036 11038
spec 10704 10976 10711
subst 10986 10988 10901 11039 11040
+ 92 6831
+ 92 11042
+ 85 6859
+ 85 11044
= 11045 9784
= 11044 1
+ 92 6830
+ 106 11048
+ 85 6858
+ 103 11050
= 11051 6989
= 11050 1
+ 92 6829
+ 106 11054
+ 85 6857
+ 103 11056
= 11057 6989
= 11056 1
+ 92 6828
+ 106 11060
+ 85 6856
+ 103 11062
= 11063 6989
= 11062 1
+ 92 6827
+ 106 11066
+ 85 6855
+ 103 11068
= 11069 6989
= 11068 1
+ 92 106
+ 106 11072
+ 85 103
+ 103 11074
= 11075 6989
+ 1 85
= 9784 11077
spec 15 92 441
spec 11078 106 11079
refl 11073
law 11081
subst 11076 11072 10972 11080 11082
spec 10704 106 10711
subst 11071 11073 10973 11083 11084
refl 11067
law 11086
subst 11070 11066 10973 11085 11087
spec 10704 6827 10711
subst 11065 11067 10974 11088 11089
refl 11061
law 11091
subst 11064 11060 10974 11090 11092
spec 10704 6828 10711
subst 11059 11061 10975 11093 11094
refl 11055
law 11096
subst 11058 11054 10975 11095 11097
spec 10704 6829 10711
subst 11053 11055 10976 11098 11099
refl 11049
law 11101
subst 11052 11048 10976 11100 11102
spec 10704 6830 10711
subst 11047 11049 10977 11103 11104
refl 11043
law 11106
subst 11046 11042 10977 11105 11107
+ 9716 1
+ 85 9784
= 11109 11110
+ 121 5
+ 11112 1
= 11113 10705
all 11114
spec 23 92 441
spec 11115 92 11116
spec 11111 6831 11117
subst 10971 11043 10978 11108 11118
subst 10971 10978 10901 11041 11119
refl 10967
law 11121
subst 10970 10966 10901 11120 11122
+ 9717 1
+ 85 11109
= 11124 11125
spec 11115 9688 11116
spec 11126 6831 11127
subst 10895 10967 10902 11123 11128
subst 10895 10902 10825 10965 11129
refl 10891
law 11131
subst 10894 10890 10825 11130 11132
+ 9718 1
+ 85 11124
= 11134 11135
spec 11115 9689 11116
spec 11136 6831 11137
subst 10819 10891 10826 11133 11138
subst 10819 10826 10749 10889 11139
refl 10815
law 11141
subst 10818 10814 10749 11140 11142
+ 9719 1
+ 85 11134
= 11144 11145
spec 11115 9690 11116
spec 11146 6831 11147
subst 10743 10815 10750 11143 11148
subst 10743 10750 10663 10813 11149
refl 10739
law 11151
subst 10742 10738 10663 11150 11152
+ 9720 1
+ 85 11144
= 11154 11155
spec 11115 9691 11116
spec 11156 6831 11157
subst 10657 10739 10664 11153 11158
subst 10657 10664 10587 10737 11159
refl 10653
law 11161
subst 10656 10652 10587 11160 11162
+ 9721 1
+ 92 11154
= 11164 11165
+ 85 5
+ 11167 1
= 11168 9783
all 11169
spec 23 100 441
spec 11170 9692 11171
spec 11166 6831 11172
subst 10581 10653 10588 11163 11173
subst 10581 10588 10511 10651 11174
refl 10577
law 11176
subst 10580 10576 10511 11175 11177
+ 9722 1
+ 92 11164
= 11179 11180
spec 11170 9693 11171
spec 11181 6831 11182
subst 10505 10577 10512 11178 11183
subst 10505 10512 10435 10575 11184
refl 10501
law 11186
subst 10504 10500 10435 11185 11187
+ 9723 1
+ 92 11179
= 11189 11190
spec 11170 9694 11171
spec 11191 6831 11192
subst 10429 10501 10436 11188 11193
subst 10429 10436 10359 10499 11194
refl 10425
law 11196
subst 10428 10424 10359 11195 11197
+ 9724 1
+ 92 11189
= 11199 11200
spec 11170 9695 11171
spec 11201 6831 11202
subst 10353 10425 10360 11198 11203
subst 10353 10360 10283 10423 11204
refl 10349
law 11206
subst 10352 10348 10283 11205 11207
+ 9725 1
+ 92 11199
= 11209 11210
spec 11170 9696 11171
spec 11211 6831 11212
subst 10277 10349 10284 11208 11213
subst 10277 10284 10207 10347 11214
refl 10273
law 11216
subst 10276 10272 10207 11215 11217
+ 9726 1
+ 92 11209
= 11219 11220
spec 11170 9697 11171
spec 11221 6831 11222
subst 10201 10273 10208 11218 11223
subst 10201 10208 10131 10271 11224
refl 10197
law 11226
subst 10200 10196 10131 11225 11227
+ 9727 1
+ 92 11219
= 11229 11230
spec 11170 9698 11171
spec 11231 6831 11232
subst 10125 10197 10132 11228 11233
subst 10125 10132 10055 10195 11234
refl 10121
law 11236
subst 10124 10120 10055 11235 11237
+ 9728 1
+ 92 11229
= 11239 11240
spec 11170 9699 11171
spec 11241 6831 11242
subst 10049 10121 10056 11238 11243
subst 10049 10056 9979 10119 11244
refl 10045
law 11246
subst 10048 10044 9979 11245 11247
+ 9729 1
+ 92 11239
= 11249 11250
spec 11170 9700 11171
spec 11251 6831 11252
subst 9973 10045 9980 11248 11253
subst 9973 9980 9903 10043 11254
refl 9969
law 11256
subst 9972 9968 9903 11255 11257
+ 9730 1
+ 92 11249
= 11259 11260
spec 11170 9701 11171
spec 11261 6831 11262
subst 9897 9969 9904 11258 11263
subst 9897 9904 9827 9967 11264
refl 9893
law 11266
subst 9896 9892 9827 11265 11267
+ 9731 1
+ 92 11259
= 11269 11270
spec 11170 9702 11171
spec 11271 6831 11272
subst 9821 9893 9828 11268 11273
subst 9821 9828 9740 9891 11274
refl 9817
law 11276
subst 9820 9816 9740 11275 11277
+ 9732 1
+ 92 11269
= 11279 11280
spec 11170 9703 11171
spec 11281 6831 11282
subst 9734 9817 9741 11278 11283
subst 9734 9741 9710 9815 11284
+ 9704 721
+ 9732 772
= 11287 11279
refl 11286
law 11289
subst 11288 721 6831 7660 11290
= 9712 7664
= 9711 1
+ 100 100
+ 100 11294
+ 100 11295
+ 100 11296
+ 100 11297
+ 100 11298
+ 100 11299
+ 100 11300
+ 100 11301
+ 100 11302
+ 100 11303
+ 9692 11304
+ 92 9692
+ 92 11306
+ 92 11307
+ 92 11308
+ 92 11309
+ 92 11310
+ 9720 11311
= 11312 1
+ 100 9691
+ 100 11314
+ 100 11315
+ 100 11316
+ 100 11317
+ 100 11318
+ 100 11319
+ 100 11320
+ 100 11321
+ 100 11322
+ 100 11323
+ 100 11324
+ 92 11325
+ 92 9719
+ 92 11327
+ 92 11328
+ 92 11329
+ 92 11330
+ 92 11331
+ 92 11332
+ 92 11333
+ 92 11334
+ 92 11335
+ 92 11336
+ 92 11337
+ 85 11338
= 11339 1
+ 92 11324
+ 100 11341
+ 85 11337
+ 92 11343
= 11344 9780
= 11343 1
+ 92 11323
+ 100 11347
+ 85 11336
+ 92 11349
= 11350 9780
= 11349 1
+ 92 11322
+ 100 11353
+ 85 11335
+ 92 11355
= 11356 9780
= 11355 1
+ 92 11321
+ 100 11359
+ 85 11334
+ 92 11361
= 11362 9780
= 11361 1
+ 92 11320
+ 100 11365
+ 85 11333
+ 92 11367
= 11368 9780
= 11367 1
+ 92 11319
+ 100 11371
+ 85 11332
+ 92 11373
= 11374 9780
= 11373 1
+ 92 11318
+ 100 11377
+ 85 11331
+ 92 11379
= 11380 9780
= 11379 1
+ 92 11317
+ 100 11383
+ 85 11330
+ 92 11385
= 11386 9780
= 11385 1
+ 92 11316
+ 100 11389
+ 85 11329
+ 92 11391
= 11392 9780
= 11391 1
+ 92 11315
+ 100 11395
+ 85 11328
+ 92 11397
= 11398 9780
= 11397 1
+ 92 11314
+ 100 11401
+ 85 11327
+ 92 11403
= 11404 9780
+ 85 9780
+ 92 9784
= 11406 11407
spec 10709 100 10710
spec 11408 9691 11409
refl 11402
law 11411
subst 11405 11401 9693 11410 11412
spec 11408 11314 11409
subst 11400 11402 9694 11413 11414
refl 11396
law 11416
subst 11399 11395 9694 11415 11417
spec 11408 11315 11409
subst 11394 11396 9695 11418 11419
refl 11390
law 11421
subst 11393 11389 9695 11420 11422
spec 11408 11316 11409
subst 11388 11390 9696 11423 11424
refl 11384
law 11426
subst 11387 11383 9696 11425 11427
spec 11408 11317 11409
subst 11382 11384 9697 11428 11429
refl 11378
law 11431
subst 11381 11377 9697 11430 11432
spec 11408 11318 11409
subst 11376 11378 9698 11433 11434
refl 11372
law 11436
subst 11375 11371 9698 11435 11437
spec 11408 11319 11409
subst 11370 11372 9699 11438 11439
refl 11366
law 11441
subst 11369 11365 9699 11440 11442
spec 11408 11320 11409
subst 11364 11366 9700 11443 11444
refl 11360
law 11446
subst 11363 11359 9700 11445 11447
spec 11408 11321 11409
subst 11358 11360 9701 11448 11449
refl 11354
law 11451
subst 11357 11353 9701 11450 11452
spec 11408 11322 11409
subst 11352 11354 9702 11453 11454
refl 11348
law 11456
subst 11351 11347 9702 11455 11457
spec 11408 11323 11409
subst 11346 11348 9703 11458 11459
refl 11342
law 11461
subst 11345 11341 9703 11460 11462
spec 11408 11324 11409
subst 11340 11342 9704 11463 11464
+ 9691 11304
+ 92 11466
+ 9719 11311
+ 85 11468
= 11469 9784
= 11468 1
+ 100 9690
+ 100 11472
+ 100 11473
+ 100 11474
+ 100 11475
+ 100 11476
+ 100 11477
+ 100 11478
+ 100 11479
+ 100 11480
+ 100 11481
+ 100 11482
+ 92 11483
+ 92 9718
+ 92 11485
+ 92 11486
+ 92 11487
+ 92 11488
+ 92 11489
+ 92 11490
+ 92 11491
+ 92 11492
+ 92 11493
+ 92 11494
+ 92 11495
+ 85 11496
= 11497 1
+ 92 11482
+ 100 11499
+ 85 11495
+ 92 11501
= 11502 9780
= 11501 1
+ 92 11481
+ 100 11505
+ 85 11494
+ 92 11507
= 11508 9780
= 11507 1
+ 92 11480
+ 100 11511
+ 85 11493
+ 92 11513
= 11514 9780
= 11513 1
+ 92 11479
+ 100 11517
+ 85 11492
+ 92 11519
= 11520 9780
= 11519 1
+ 92 11478
+ 100 11523
+ 85 11491
+ 92 11525
= 11526 9780
= 11525 1
+ 92 11477
+ 100 11529
+ 85 11490
+ 92 11531
= 11532 9780
= 11531 1
+ 92 11476
+ 100 11535
+ 85 11489
+ 92 11537
= 11538 9780
= 11537 1
+ 92 11475
+ 100 11541
+ 85 11488
+ 92 11543
= 11544 9780
= 11543 1
+ 92 11474
+ 100 11547
+ 85 11487
+ 92 11549
= 11550 9780
= 11549 1
+ 92 11473
+ 100 11553
+ 85 11486
+ 92 11555
= 11556 9780
= 11555 1
+ 92 11472
+ 100 11559
+ 85 11485
+ 92 11561
= 11562 9780
spec 11408 9690 11409
refl 11560
law 11565
subst 11563 11559 11314 11564 11566
spec 11408 11472 11409
subst 11558 11560 11315 11567 11568
refl 11554
law 11570
subst 11557 11553 11315 11569 11571
spec 11408 11473 11409
subst 11552 11554 11316 11572 11573
refl 11548
law 11575
subst 11551 11547 11316 11574 11576
spec 11408 11474 11409
subst 11546 11548 11317 11577 11578
refl 11542
law 11580
subst 11545 11541 11317 11579 11581
spec 11408 11475 11409
subst 11540 11542 11318 11582 11583
refl 11536
law 11585
subst 11539 11535 11318 11584 11586
spec 11408 11476 11409
subst 11534 11536 11319 11587 11588
refl 11530
law 11590
subst 11533 11529 11319 11589 11591
spec 11408 11477 11409
subst 11528 11530 11320 11592 11593
refl 11524
law 11595
subst 11527 11523 11320 11594 11596
spec 11408 11478 11409
subst 11522 11524 11321 11597 11598
refl 11518
law 11600
subst 11521 11517 11321 11599 11601
spec 11408 11479 11409
subst 11516 11518 11322 11602 11603
refl 11512
law 11605
subst 11515 11511 11322 11604 11606
spec 11408 11480 11409
subst 11510 11512 11323 11607 11608
refl 11506
law 11610
subst 11509 11505 11323 11609 11611
spec 11408 11481 11409
subst 11504 11506 11324 11612 11613
refl 11500
law 11615
subst 11503 11499 11324 11614 11616
spec 11408 11482 11409
subst 11498 11500 11325 11617 11618
+ 9690 11304
+ 92 11620
+ 9718 11311
+ 85 11622
= 11623 9784
= 11622 1
+ 100 9689
+ 100 11626
+ 100 11627
+ 100 11628
+ 100 11629
+ 100 11630
+ 100 11631
+ 100 11632
+ 100 11633
+ 100 11634
+ 100 11635
+ 100 11636
+ 92 11637
+ 92 9717
+ 92 11639
+ 92 11640
+ 92 11641
+ 92 11642
+ 92 11643
+ 92 11644
+ 92 11645
+ 92 11646
+ 92 11647
+ 92 11648
+ 92 11649
+ 85 11650
= 11651 1
+ 92 11636
+ 100 11653
+ 85 11649
+ 92 11655
= 11656 9780
= 11655 1
+ 92 11635
+ 100 11659
+ 85 11648
+ 92 11661
= 11662 9780
= 11661 1
+ 92 11634
+ 100 11665
+ 85 11647
+ 92 11667
= 11668 9780
= 11667 1
+ 92 11633
+ 100 11671
+ 85 11646
+ 92 11673
= 11674 9780
= 11673 1
+ 92 11632
+ 100 11677
+ 85 11645
+ 92 11679
= 11680 9780
= 11679 1
+ 92 11631
+ 100 11683
+ 85 11644
+ 92 11685
= 11686 9780
= 11685 1
+ 92 11630
+ 100 11689
+ 85 11643
+ 92 11691
= 11692 9780
= 11691 1
+ 92 11629
+ 100 11695
+ 85 11642
+ 92 11697
= 11698 9780
= 11697 1
+ 92 11628
+ 100 11701
+ 85 11641
+ 92 11703
= 11704 9780
= 11703 1
+ 92 11627
+ 100 11707
+ 85 11640
+ 92 11709
= 11710 9780
= 11709 1
+ 92 11626
+ 100 11713
+ 85 11639
+ 92 11715
= 11716 9780
spec 11408 9689 11409
refl 11714
law 11719
subst 11717 11713 11472 11718 11720
spec 11408 11626 11409
subst 11712 11714 11473 11721 11722
refl 11708
law 11724
subst 11711 11707 11473 11723 11725
spec 11408 11627 11409
subst 11706 11708 11474 11726 11727
refl 11702
law 11729
subst 11705 11701 11474 11728 11730
spec 11408 11628 11409
subst 11700 11702 11475 11731 11732
refl 11696
law 11734
subst 11699 11695 11475 11733 11735
spec 11408 11629 11409
subst 11694 11696 11476 11736 11737
refl 11690
law 11739
subst 11693 11689 11476 11738 11740
spec 11408 11630 11409
subst 11688 11690 11477 11741 11742
refl 11684
law 11744
subst 11687 11683 11477 11743 11745
spec 11408 11631 11409
subst 11682 11684 11478 11746 11747
refl 11678
law 11749
subst 11681 11677 11478 11748 11750
spec 11408 11632 11409
subst 11676 11678 11479 11751 11752
refl 11672
law 11754
subst 11675 11671 11479 11753 11755
spec 11408 11633 11409
subst 11670 11672 11480 11756 11757
refl 11666
law 11759
subst 11669 11665 11480 11758 11760
spec 11408 11634 11409
subst 11664 11666 11481 11761 11762
refl 11660
law 11764
subst 11663 11659 11481 11763 11765
spec 11408 11635 11409
subst 11658 11660 11482 11766 11767
refl 11654
law 11769
subst 11657 11653 11482 11768 11770
spec 11408 11636 11409
subst 11652 11654 11483 11771 11772
+ 9689 11304
+ 92 11774
+ 9717 11311
+ 85 11776
= 11777 9784
= 11776 1
+ 100 9688
+ 100 11780
+ 100 11781
+ 100 11782
+ 100 11783
+ 100 11784
+ 100 11785
+ 100 11786
+ 100 11787
+ 100 11788
+ 100 11789
+ 100 11790
+ 92 11791
+ 92 9716
+ 92 11793
+ 92 11794
+ 92 11795
+ 92 11796
+ 92 11797
+ 92 11798
+ 92 11799
+ 92 11800
+ 92 11801
+ 92 11802
+ 92 11803
+ 85 11804
= 11805 1
+ 92 11790
+ 100 11807
+ 85 11803
+ 92 11809
= 11810 9780
= 11809 1
+ 92 11789
+ 100 11813
+ 85 11802
+ 92 11815
= 11816 9780
= 11815 1
+ 92 11788
+ 100 11819
+ 85 11801
+ 92 11821
= 11822 9780
= 11821 1
+ 92 11787
+ 100 11825
+ 85 11800
+ 92 11827
= 11828 9780
= 11827 1
+ 92 11786
+ 100 11831
+ 85 11799
+ 92 11833
= 11834 9780
= 11833 1
+ 92 11785
+ 100 11837
+ 85 11798
+ 92 11839
= 11840 9780
= 11839 1
+ 92 11784
+ 100 11843
+ 85 11797
+ 92 11845
= 11846 9780
= 11845 1
+ 92 11783
+ 100 11849
+ 85 11796
+ 92 11851
= 11852 9780
= 11851 1
+ 92 11782
+ 100 11855
+ 85 11795
+ 92 11857
= 11858 9780
= 11857 1
+ 92 11781
+ 100 11861
+ 85 11794
+ 92 11863
= 11864 9780
= 11863 1
+ 92 11780
+ 100 11867
+ 85 11793
+ 92 11869
= 11870 9780
spec 11408 9688 11409
refl 11868
law 11873
subst 11871 11867 11626 11872 11874
spec 11408 11780 11409
subst 11866 11868 11627 11875 11876
refl 11862
law 11878
subst 11865 11861 11627 11877 11879
spec 11408 11781 11409
subst 11860 11862 11628 11880 11881
refl 11856
law 11883
subst 11859 11855 11628 11882 11884
spec 11408 11782 11409
subst 11854 11856 11629 11885 11886
refl 11850
law 11888
subst 11853 11849 11629 11887 11889
spec 11408 11783 11409
subst 11848 11850 11630 11890 11891
refl 11844
law 11893
subst 11847 11843 11630 11892 11894
spec 11408 11784 11409
subst 11842 11844 11631 11895 11896
refl 11838
law 11898
subst 11841 11837 11631 11897 11899
spec 11408 11785 11409
subst 11836 11838 11632 11900 11901
refl 11832
law 11903
subst 11835 11831 11632 11902 11904
spec 11408 11786 11409
subst 11830 11832 11633 11905 11906
refl 11826
law 11908
subst 11829 11825 11633 11907 11909
spec 11408 11787 11409
subst 11824 11826 11634 11910 11911
refl 11820
law 11913
subst 11823 11819 11634 11912 11914
spec 11408 11788 11409
subst 11818 11820 11635 11915 11916
refl 11814
law 11918
subst 11817 11813 11635 11917 11919
spec 11408 11789 11409
subst 11812 11814 11636 11920 11921
refl 11808
law 11923
subst 11811 11807 11636 11922 11924
spec 11408 11790 11409
subst 11806 11808 11637 11925 11926
+ 9688 11304
+ 92 11928
+ 9716 11311
+ 85 11930
= 11931 9784
= 11930 1
+ 100 92
+ 100 11934
+ 100 11935
+ 100 11936
+ 100 11937
+ 100 11938
+ 100 11939
+ 100 11940
+ 100 11941
+ 100 11942
+ 100 11943
+ 100 11944
+ 92 11945
+ 92 85
+ 92 11947
+ 92 11948
+ 92 11949
+ 92 11950
+ 92 11951
+ 92 11952
+ 92 11953
+ 92 11954
+ 92 11955
+ 92 11956
+ 92 11957
+ 85 11958
= 11959 1
+ 92 11944
+ 100 11961
+ 85 11957
+ 92 11963
= 11964 9780
= 11963 1
+ 92 11943
+ 100 11967
+ 85 11956
+ 92 11969
= 11970 9780
= 11969 1
+ 92 11942
+ 100 11973
+ 85 11955
+ 92 11975
= 11976 9780
= 11975 1
+ 92 11941
+ 100 11979
+ 85 11954
+ 92 11981
= 11982 9780
= 11981 1
+ 92 11940
+ 100 11985
+ 85 11953
+ 92 11987
= 11988 9780
= 11987 1
+ 92 11939
+ 100 11991
+ 85 11952
+ 92 11993
= 11994 9780
= 11993 1
+ 92 11938
+ 100 11997
+ 85 11951
+ 92 11999
= 12000 9780
= 11999 1
+ 92 11937
+ 100 12003
+ 85 11950
+ 92 12005
= 12006 9780
= 12005 1
+ 92 11936
+ 100 12009
+ 85 11949
+ 92 12011
= 12012 9780
= 12011 1
+ 92 11935
+ 100 12015
+ 85 11948
+ 92 12017
= 12018 9780
= 12017 1
+ 92 11934
+ 100 12021
+ 85 11947
+ 92 12023
= 12024 9780
spec 11408 92 11409
refl 12022
law 12027
subst 12025 12021 11780 12026 12028
spec 11408 11934 11409
subst 12020 12022 11781 12029 12030
refl 12016
law 12032
subst 12019 12015 11781 12031 12033
spec 11408 11935 11409
subst 12014 12016 11782 12034 12035
refl 12010
law 12037
subst 12013 12009 11782 12036 12038
spec 11408 11936 11409
subst 12008 12010 11783 12039 12040
refl 12004
law 12042
subst 12007 12003 11783 12041 12043
spec 11408 11937 11409
subst 12002 12004 11784 12044 12045
refl 11998
law 12047
subst 12001 11997 11784 12046 12048
spec 11408 11938 11409
subst 11996 11998 11785 12049 12050
refl 11992
law 12052
subst 11995 11991 11785 12051 12053
spec 11408 11939 11409
subst 11990 11992 11786 12054 12055
refl 11986
law 12057
subst 11989 11985 11786 12056 12058
spec 11408 11940 11409
subst 11984 11986 11787 12059 12060
refl 11980
law 12062
subst 11983 11979 11787 12061 12063
spec 11408 11941 11409
subst 11978 11980 11788 12064 12065
refl 11974
law 12067
subst 11977 11973 11788 12066 12068
spec 11408 11942 11409
subst 11972 11974 11789 12069 12070
refl 11968
law 12072
subst 11971 11967 11789 12071 12073
spec 11408 11943 11409
subst 11966 11968 11790 12074 12075
refl 11962
law 12077
subst 11965 11961 11790 12076 12078
spec 11408 11944 11409
subst 11960 11962 11791 12079 12080
+ 92 11304
+ 92 12082
+ 85 11311
+ 85 12084
= 12085 9784
= 12084 1
+ 92 11303
+ 100 12088
+ 85 11310
+ 92 12090
= 12091 9780
= 12090 1
+ 92 11302
+ 100 12094
+ 85 11309
+ 92 12096
= 12097 9780
= 12096 1
+ 92 11301
+ 100 12100
+ 85 11308
+ 92 12102
= 12103 9780
= 12102 1
+ 92 11300
+ 100 12106
+ 85 11307
+ 92 12108
= 12109 9780
= 12108 1
+ 92 11299
+ 100 12112
+ 85 11306
+ 92 12114
= 12115 9780
= 12114 1
+ 92 11298
+ 100 12118
+ 85 9692
+ 92 12120
= 12121 9780
= 12120 1
+ 92 11297
+ 100 12124
+ 85 9691
+ 92 12126
= 12127 9780
= 12126 1
+ 92 11296
+ 100 12130
+ 85 9690
+ 92 12132
= 12133 9780
= 12132 1
+ 92 11295
+ 100 12136
+ 85 9689
+ 92 12138
= 12139 9780
= 12138 1
+ 92 11294
+ 100 12142
+ 85 9688
+ 92 12144
= 12145 9780
= 12144 1
+ 92 100
+ 100 12148
+ 85 92
+ 92 12150
= 12151 9780
spec 11078 100 11079
refl 12149
law 12154
subst 12152 12148 11934 12153 12155
spec 11408 100 11409
subst 12147 12149 11935 12156 12157
refl 12143
law 12159
subst 12146 12142 11935 12158 12160
spec 11408 11294 11409
subst 12141 12143 11936 12161 12162
refl 12137
law 12164
subst 12140 12136 11936 12163 12165
spec 11408 11295 11409
subst 12135 12137 11937 12166 12167
refl 12131
law 12169
subst 12134 12130 11937 12168 12170
spec 11408 11296 11409
subst 12129 12131 11938 12171 12172
refl 12125
law 12174
subst 12128 12124 11938 12173 12175
spec 11408 11297 11409
subst 12123 12125 11939 12176 12177
refl 12119
law 12179
subst 12122 12118 11939 12178 12180
spec 11408 11298 11409
subst 12117 12119 11940 12181 12182
refl 12113
law 12184
subst 12116 12112 11940 12183 12185
spec 11408 11299 11409
subst 12111 12113 11941 12186 12187
refl 12107
law 12189
subst 12110 12106 11941 12188 12190
spec 11408 11300 11409
subst 12105 12107 11942 12191 12192
refl 12101
law 12194
subst 12104 12100 11942 12193 12195
spec 11408 11301 11409
subst 12099 12101 11943 12196 12197
refl 12095
law 12199
subst 12098 12094 11943 12198 12200
spec 11408 11302 11409
subst 12093 12095 11944 12201 12202
refl 12089
law 12204
subst 12092 12088 11944 12203 12205
spec 11408 11303 11409
subst 12087 12089 11945 12206 12207
refl 12083
law 12209
subst 12086 12082 11945 12208 12210
spec 11111 11304 11117
subst 11933 12083 11946 12211 12212
subst 11933 11946 11791 12081 12213
refl 11929
law 12215
subst 11932 11928 11791 12214 12216
spec 11126 11304 11127
subst 11779 11929 11792 12217 12218
subst 11779 11792 11637 11927 12219
refl 11775
law 12221
subst 11778 11774 11637 12220 12222
spec 11136 11304 11137
subst 11625 11775 11638 12223 12224
subst 11625 11638 11483 11773 12225
refl 11621
law 12227
subst 11624 11620 11483 12226 12228
spec 11146 11304 11147
subst 11471 11621 11484 12229 12230
subst 11471 11484 11325 11619 12231
refl 11467
law 12233
subst 11470 11466 11325 12232 12234
spec 11156 11304 11157
subst 11313 11467 11326 12235 12236
subst 11313 11326 9704 11465 12237
+ 9692 714
+ 9720 6758
= 12240 11154
= 6758 1
* 831 100
* 831 92
= 12244 1
* 830 100
+ 515 12246
* 830 92
+ 539 12248
= 12249 1
+ 100 12246
+ 92 12248
= 12252 9780
= 12248 1
* 829 100
+ 515 12255
* 829 92
+ 539 12257
= 12258 1
+ 100 12255
+ 92 12257
= 12261 9780
= 12257 1
* 828 100
+ 515 12264
* 828 92
+ 539 12266
= 12267 1
+ 100 12264
+ 92 12266
= 12270 9780
= 12266 1
* 827 100
+ 515 12273
* 827 92
+ 539 12275
= 12276 1
+ 100 12273
+ 92 12275
= 12279 9780
= 12275 1
* 826 100
+ 515 12282
* 826 92
+ 539 12284
= 12285 1
+ 100 12282
+ 92 12284
= 12288 9780
= 12284 1
* 825 100
+ 515 12291
* 825 92
+ 539 12293
= 12294 1
+ 100 12291
+ 92 12293
= 12297 9780
= 12293 1
* 824 100
+ 515 12300
* 824 92
+ 539 12302
= 12303 1
+ 100 12300
+ 92 12302
= 12306 9780
= 12302 1
* 823 100
+ 515 12309
* 823 92
+ 539 12311
= 12312 1
+ 100 12309
+ 92 12311
= 12315 9780
= 12311 1
* 822 100
+ 515 12318
* 822 92
+ 539 12320
= 12321 1
+ 100 12318
+ 92 12320
= 12324 9780
= 12320 1
* 821 100
+ 515 12327
* 821 92
+ 539 12329
= 12330 1
+ 100 12327
+ 92 12329
= 12333 9780
= 12329 1
+ 515 515
+ 539 539
= 12337 1
+ 100 515
+ 92 539
= 12340 9780
spec 53 100 441
refl 12339
law 12343
subst 12341 515 100 12342 12344
+ 1 539
= 12337 12346
refl 12336
law 12348
subst 12347 515 100 12342 12349
subst 12338 12339 11294 12345 12350
spec 2162 100 2168
subst 12335 12336 11294 12351 12352
refl 12332
law 12354
subst 12334 12327 11294 12353 12355
+ 1 12329
= 12330 12357
refl 12328
law 12359
subst 12358 515 100 12342 12360
subst 12331 12332 11295 12356 12361
spec 2183 100 2184
subst 12326 12328 11295 12362 12363
refl 12323
law 12365
subst 12325 12318 11295 12364 12366
+ 1 12320
= 12321 12368
refl 12319
law 12370
subst 12369 515 100 12342 12371
subst 12322 12323 11296 12367 12372
spec 2199 100 2200
subst 12317 12319 11296 12373 12374
refl 12314
law 12376
subst 12316 12309 11296 12375 12377
+ 1 12311
= 12312 12379
refl 12310
law 12381
subst 12380 515 100 12342 12382
subst 12313 12314 11297 12378 12383
spec 2215 100 2216
subst 12308 12310 11297 12384 12385
refl 12305
law 12387
subst 12307 12300 11297 12386 12388
+ 1 12302
= 12303 12390
refl 12301
law 12392
subst 12391 515 100 12342 12393
subst 12304 12305 11298 12389 12394
spec 4388 100 4389
subst 12299 12301 11298 12395 12396
refl 12296
law 12398
subst 12298 12291 11298 12397 12399
+ 1 12293
= 12294 12401
refl 12292
law 12403
subst 12402 515 100 12342 12404
subst 12295 12296 11299 12400 12405
spec 5519 100 5520
subst 12290 12292 11299 12406 12407
refl 12287
law 12409
subst 12289 12282 11299 12408 12410
+ 1 12284
= 12285 12412
refl 12283
law 12414
subst 12413 515 100 12342 12415
subst 12286 12287 11300 12411 12416
spec 5534 100 5535
subst 12281 12283 11300 12417 12418
refl 12278
law 12420
subst 12280 12273 11300 12419 12421
+ 1 12275
= 12276 12423
refl 12274
law 12425
subst 12424 515 100 12342 12426
subst 12277 12278 11301 12422 12427
spec 5549 100 5550
subst 12272 12274 11301 12428 12429
refl 12269
law 12431
subst 12271 12264 11301 12430 12432
+ 1 12266
= 12267 12434
refl 12265
law 12436
subst 12435 515 100 12342 12437
subst 12268 12269 11302 12433 12438
spec 5564 100 5565
subst 12263 12265 11302 12439 12440
refl 12260
law 12442
subst 12262 12255 11302 12441 12443
+ 1 12257
= 12258 12445
refl 12256
law 12447
subst 12446 515 100 12342 12448
subst 12259 12260 11303 12444 12449
spec 5579 100 5580
subst 12254 12256 11303 12450 12451
refl 12251
law 12453
subst 12253 12246 11303 12452 12454
+ 1 12248
= 12249 12456
refl 12247
law 12458
subst 12457 515 100 12342 12459
subst 12250 12251 11304 12455 12460
spec 5594 100 5595
subst 12245 12247 11304 12461 12462
* 1 92
= 6758 12464
subst 12465 171 831 1786 6773
subst 12242 12243 11304 12463 12466
refl 12239
law 12468
subst 12241 714 11304 12467 12469
= 9711 6759
= 246 1
* 825 85
= 12473 1
* 824 85
+ 86 12475
= 12476 1
+ 85 12475
= 12478 9784
= 12475 1
* 823 85
+ 86 12481
= 12482 1
+ 85 12481
= 12484 9784
= 12481 1
* 822 85
+ 86 12487
= 12488 1
+ 85 12487
= 12490 9784
= 12487 1
* 821 85
+ 86 12493
= 12494 1
+ 85 12493
= 12496 9784
= 12493 1
+ 86 86
= 12499 1
+ 85 86
= 12501 9784
spec 53 92 441
refl 12340
law 12504
subst 12502 539 92 12503 12505
+ 1 86
= 12499 12507
refl 12337
law 12509
subst 12508 539 92 12503 12510
subst 12500 12340 9688 12506 12511
spec 2162 92 2168
subst 12498 12337 9688 12512 12513
refl 12333
law 12515
subst 12497 12329 9688 12514 12516
+ 1 12493
= 12494 12518
refl 12330
law 12520
subst 12519 539 92 12503 12521
subst 12495 12333 9689 12517 12522
spec 2183 92 2184
subst 12492 12330 9689 12523 12524
refl 12324
law 12526
subst 12491 12320 9689 12525 12527
+ 1 12487
= 12488 12529
refl 12321
law 12531
subst 12530 539 92 12503 12532
subst 12489 12324 9690 12528 12533
spec 2199 92 2200
subst 12486 12321 9690 12534 12535
refl 12315
law 12537
subst 12485 12311 9690 12536 12538
+ 1 12481
= 12482 12540
refl 12312
law 12542
subst 12541 539 92 12503 12543
subst 12483 12315 9691 12539 12544
spec 2215 92 2216
subst 12480 12312 9691 12545 12546
refl 12306
law 12548
subst 12479 12302 9691 12547 12549
+ 1 12475
= 12476 12551
refl 12303
law 12553
subst 12552 539 92 12503 12554
subst 12477 12306 9692 12550 12555
spec 4388 92 4389
subst 12474 12303 9692 12556 12557
* 1 85
= 246 12559
subst 12560 95 825 1756 6764
subst 12472 12293 9692 12558 12561
refl 6756
law 12563
subst 12471 222 9692 12562 12564
subst 11293 12239 11305 12470 12565
subst 11293 11305 9704 12238 12566
refl 6757
law 12568
subst 11292 6756 9704 12567 12569
subst 9714 11286 9715 11291 12570
subst 9714 9715 9710 11285 12571
subst 9713 6757 9710 12572 12569
+ 106 11935
* 825 12574
+ 103 11948
* 825 12576
= 12577 1
+ 106 11323
+ 106 12579
+ 106 12580
+ 106 12581
+ 106 12582
+ 12574 12583
+ 103 11336
+ 103 12585
+ 103 12586
+ 103 12587
+ 103 12588
+ 12576 12589
= 12590 1
+ 11935 12583
+ 106 12592
+ 11948 12589
+ 103 12594
= 12595 6989
= 12594 1
+ 11934 12583
+ 100 12598
+ 11947 12589
+ 92 12600
= 12601 9780
= 12600 1
+ 92 12583
+ 100 12604
+ 85 12589
+ 92 12606
= 12607 9780
= 12606 1
+ 92 12582
+ 106 12610
+ 85 12588
+ 103 12612
= 12613 6989
= 12612 1
+ 92 12581
+ 106 12616
+ 85 12587
+ 103 12618
= 12619 6989
= 12618 1
+ 92 12580
+ 106 12622
+ 85 12586
+ 103 12624
= 12625 6989
= 12624 1
+ 92 12579
+ 106 12628
+ 85 12585
+ 103 12630
= 12631 6989
= 12630 1
+ 106 11347
+ 103 11349
= 12635 6989
refl 12634
law 12637
subst 12636 11347 9702 11455 12638
spec 10704 11323 10711
subst 12633 12634 9822 12639 12640
refl 12629
law 12642
subst 12632 12628 9822 12641 12643
spec 10704 12579 10711
subst 12627 12629 9823 12644 12645
refl 12623
law 12647
subst 12626 12622 9823 12646 12648
spec 10704 12580 10711
subst 12621 12623 9824 12649 12650
refl 12617
law 12652
subst 12620 12616 9824 12651 12653
spec 10704 12581 10711
subst 12615 12617 9825 12654 12655
refl 12611
law 12657
subst 12614 12610 9825 12656 12658
spec 10704 12582 10711
subst 12609 12611 9826 12659 12660
refl 12605
law 12662
subst 12608 12604 9826 12661 12663
+ 11947 1
= 12665 11407
spec 11170 92 11171
spec 12666 12583 12667
subst 12603 12605 9837 12664 12668
subst 12603 9837 9739 9886 12669
refl 12599
law 12671
subst 12602 12598 9739 12670 12672
+ 11948 1
+ 92 12665
= 12674 12675
spec 11170 11934 11171
spec 12676 12583 12677
subst 12597 12599 9750 12673 12678
subst 12597 9750 9709 9810 12679
refl 12593
law 12681
subst 12596 12592 9709 12680 12682
+ 12576 1
+ 103 12674
= 12684 12685
+ 100 5
+ 12687 1
+ 100 8
= 12688 12689
all 12690
spec 23 106 441
spec 12691 11935 12692
spec 12686 12583 12693
subst 12591 12593 9710 12683 12694
* 51 12574
* 824 12574
+ 12696 12697
* 51 12576
* 824 12576
+ 12699 12700
= 12701 1
+ 12574 12697
+ 12576 12700
= 12704 12684
= 12700 1
+ 106 11479
+ 106 12707
+ 106 12708
+ 106 12709
+ 12574 12710
+ 103 11492
+ 103 12712
+ 103 12713
+ 103 12714
+ 12576 12715
= 12716 1
+ 11935 12710
+ 106 12718
+ 11948 12715
+ 103 12720
= 12721 6989
= 12720 1
+ 106 11322
+ 106 12724
+ 106 12725
+ 106 12726
+ 100 12727
+ 103 11335
+ 103 12729
+ 103 12730
+ 103 12731
+ 92 12732
= 12733 1
+ 100 12726
+ 106 12735
+ 92 12731
+ 103 12737
= 12738 6989
= 12737 1
+ 100 12725
+ 106 12741
+ 92 12730
+ 103 12743
= 12744 6989
= 12743 1
+ 100 12724
+ 106 12747
+ 92 12729
+ 103 12749
= 12750 6989
spec 9782 11322 9789
refl 12748
law 12753
subst 12751 12747 12579 12752 12754
spec 9782 12724 9789
subst 12746 12748 12580 12755 12756
refl 12742
law 12758
subst 12745 12741 12580 12757 12759
spec 9782 12725 9789
subst 12740 12742 12581 12760 12761
refl 12736
law 12763
subst 12739 12735 12581 12762 12764
spec 9782 12726 9789
subst 12734 12736 12582 12765 12766
+ 11934 12710
+ 100 12768
+ 11947 12715
+ 92 12770
= 12771 9780
= 12770 1
+ 106 11321
+ 106 12774
+ 106 12775
+ 106 12776
+ 100 12777
+ 103 11334
+ 103 12779
+ 103 12780
+ 103 12781
+ 92 12782
= 12783 1
+ 100 12776
+ 106 12785
+ 92 12781
+ 103 12787
= 12788 6989
= 12787 1
+ 100 12775
+ 106 12791
+ 92 12780
+ 103 12793
= 12794 6989
= 12793 1
+ 100 12774
+ 106 12797
+ 92 12779
+ 103 12799
= 12800 6989
spec 9782 11321 9789
refl 12798
law 12803
subst 12801 12797 12724 12802 12804
spec 9782 12774 9789
subst 12796 12798 12725 12805 12806
refl 12792
law 12808
subst 12795 12791 12725 12807 12809
spec 9782 12775 9789
subst 12790 12792 12726 12810 12811
refl 12786
law 12813
subst 12789 12785 12726 12812 12814
spec 9782 12776 9789
subst 12784 12786 12727 12815 12816
+ 92 12710
+ 100 12818
+ 85 12715
+ 92 12820
= 12821 9780
= 12820 1
+ 92 12709
+ 106 12824
+ 85 12714
+ 103 12826
= 12827 6989
= 12826 1
+ 92 12708
+ 106 12830
+ 85 12713
+ 103 12832
= 12833 6989
= 12832 1
+ 92 12707
+ 106 12836
+ 85 12712
+ 103 12838
= 12839 6989
= 12838 1
+ 106 11517
+ 103 11519
= 12843 6989
refl 12842
law 12845
subst 12844 11517 11321 11599 12846
spec 10704 11479 10711
subst 12841 12842 12774 12847 12848
refl 12837
law 12850
subst 12840 12836 12774 12849 12851
spec 10704 12707 10711
subst 12835 12837 12775 12852 12853
refl 12831
law 12855
subst 12834 12830 12775 12854 12856
spec 10704 12708 10711
subst 12829 12831 12776 12857 12858
refl 12825
law 12860
subst 12828 12824 12776 12859 12861
spec 10704 12709 10711
subst 12823 12825 12777 12862 12863
refl 12819
law 12865
subst 12822 12818 12777 12864 12866
spec 12666 12710 12667
subst 12773 12819 12778 12867 12868
subst 12773 12778 12727 12817 12869
refl 12769
law 12871
subst 12772 12768 12727 12870 12872
spec 12676 12710 12677
subst 12723 12769 12728 12873 12874
subst 12723 12728 12582 12767 12875
refl 12719
law 12877
subst 12722 12718 12582 12876 12878
spec 12686 12710 12693
subst 12717 12719 12583 12879 12880
* 823 12574
+ 12696 12882
* 823 12576
+ 12699 12884
= 12885 1
+ 12574 12882
+ 12576 12884
= 12888 12684
= 12884 1
+ 106 11631
+ 106 12891
+ 106 12892
+ 12574 12893
+ 103 11644
+ 103 12895
+ 103 12896
+ 12576 12897
= 12898 1
+ 11935 12893
+ 106 12900
+ 11948 12897
+ 103 12902
= 12903 6989
= 12902 1
+ 106 11478
+ 106 12906
+ 106 12907
+ 100 12908
+ 103 11491
+ 103 12910
+ 103 12911
+ 92 12912
= 12913 1
+ 100 12907
+ 106 12915
+ 92 12911
+ 103 12917
= 12918 6989
= 12917 1
+ 100 12906
+ 106 12921
+ 92 12910
+ 103 12923
= 12924 6989
spec 9782 11478 9789
refl 12922
law 12927
subst 12925 12921 12707 12926 12928
spec 9782 12906 9789
subst 12920 12922 12708 12929 12930
refl 12916
law 12932
subst 12919 12915 12708 12931 12933
spec 9782 12907 9789
subst 12914 12916 12709 12934 12935
+ 11934 12893
+ 100 12937
+ 11947 12897
+ 92 12939
= 12940 9780
= 12939 1
+ 106 11477
+ 106 12943
+ 106 12944
+ 100 12945
+ 103 11490
+ 103 12947
+ 103 12948
+ 92 12949
= 12950 1
+ 100 12944
+ 106 12952
+ 92 12948
+ 103 12954
= 12955 6989
= 12954 1
+ 100 12943
+ 106 12958
+ 92 12947
+ 103 12960
= 12961 6989
spec 9782 11477 9789
refl 12959
law 12964
subst 12962 12958 12906 12963 12965
spec 9782 12943 9789
subst 12957 12959 12907 12966 12967
refl 12953
law 12969
subst 12956 12952 12907 12968 12970
spec 9782 12944 9789
subst 12951 12953 12908 12971 12972
+ 92 12893
+ 100 12974
+ 85 12897
+ 92 12976
= 12977 9780
= 12976 1
+ 92 12892
+ 106 12980
+ 85 12896
+ 103 12982
= 12983 6989
= 12982 1
+ 92 12891
+ 106 12986
+ 85 12895
+ 103 12988
= 12989 6989
= 12988 1
+ 106 11683
+ 103 11685
= 12993 6989
refl 12992
law 12995
subst 12994 11683 11477 11743 12996
spec 10704 11631 10711
subst 12991 12992 12943 12997 12998
refl 12987
law 13000
subst 12990 12986 12943 12999 13001
spec 10704 12891 10711
subst 12985 12987 12944 13002 13003
refl 12981
law 13005
subst 12984 12980 12944 13004 13006
spec 10704 12892 10711
subst 12979 12981 12945 13007 13008
refl 12975
law 13010
subst 12978 12974 12945 13009 13011
spec 12666 12893 12667
subst 12942 12975 12946 13012 13013
subst 12942 12946 12908 12973 13014
refl 12938
law 13016
subst 12941 12937 12908 13015 13017
spec 12676 12893 12677
subst 12905 12938 12909 13018 13019
subst 12905 12909 12709 12936 13020
refl 12901
law 13022
subst 12904 12900 12709 13021 13023
spec 12686 12893 12693
subst 12899 12901 12710 13024 13025
* 822 12574
+ 12696 13027
* 822 12576
+ 12699 13029
= 13030 1
+ 12574 13027
+ 12576 13029
= 13033 12684
= 13029 1
+ 106 11783
+ 106 13036
+ 12574 13037
+ 103 11796
+ 103 13039
+ 12576 13040
= 13041 1
+ 11935 13037
+ 106 13043
+ 11948 13040
+ 103 13045
= 13046 6989
= 13045 1
+ 106 11630
+ 106 13049
+ 100 13050
+ 103 11643
+ 103 13052
+ 92 13053
= 13054 1
+ 100 13049
+ 106 13056
+ 92 13052
+ 103 13058
= 13059 6989
spec 9782 11630 9789
refl 13057
law 13062
subst 13060 13056 12891 13061 13063
spec 9782 13049 9789
subst 13055 13057 12892 13064 13065
+ 11934 13037
+ 100 13067
+ 11947 13040
+ 92 13069
= 13070 9780
= 13069 1
+ 106 11629
+ 106 13073
+ 100 13074
+ 103 11642
+ 103 13076
+ 92 13077
= 13078 1
+ 100 13073
+ 106 13080
+ 92 13076
+ 103 13082
= 13083 6989
spec 9782 11629 9789
refl 13081
law 13086
subst 13084 13080 13049 13085 13087
spec 9782 13073 9789
subst 13079 13081 13050 13088 13089
+ 92 13037
+ 100 13091
+ 85 13040
+ 92 13093
= 13094 9780
= 13093 1
+ 92 13036
+ 106 13097
+ 85 13039
+ 103 13099
= 13100 6989
= 13099 1
+ 106 11849
+ 103 11851
= 13104 6989
refl 13103
law 13106
subst 13105 11849 11629 11887 13107
spec 10704 11783 10711
subst 13102 13103 13073 13108 13109
refl 13098
law 13111
subst 13101 13097 13073 13110 13112
spec 10704 13036 10711
subst 13096 13098 13074 13113 13114
refl 13092
law 13116
subst 13095 13091 13074 13115 13117
spec 12666 13037 12667
subst 13072 13092 13075 13118 13119
subst 13072 13075 13050 13090 13120
refl 13068
law 13122
subst 13071 13067 13050 13121 13123
spec 12676 13037 12677
subst 13048 13068 13051 13124 13125
subst 13048 13051 12892 13066 13126
refl 13044
law 13128
subst 13047 13043 12892 13127 13129
spec 12686 13037 12693
subst 13042 13044 12893 13130 13131
* 821 12574
+ 12696 13133
* 821 12576
+ 12699 13135
= 13136 1
+ 12574 13133
+ 12576 13135
= 13139 12684
= 13135 1
+ 12574 12574
+ 12576 12576
= 13143 1
+ 11935 12574
+ 106 13145
+ 11948 12576
+ 103 13147
= 13148 6989
= 13147 1
+ 106 11782
+ 100 13151
spec 9782 11782 9789
+ 11934 12574
+ 100 13154
+ 11947 12576
+ 92 13156
= 13157 9780
= 13156 1
+ 106 11781
+ 100 13160
spec 9782 11781 9789
+ 92 12574
+ 100 13163
+ 85 12576
+ 92 13165
= 13166 9780
= 13165 1
+ 106 12015
+ 103 12017
= 13170 6989
refl 13169
law 13172
subst 13171 12015 11781 12031 13173
spec 10704 11935 10711
subst 13168 13169 13160 13174 13175
refl 13164
law 13177
subst 13167 13163 13160 13176 13178
spec 12666 12574 12667
subst 13159 13164 13161 13179 13180
subst 13159 13161 13151 13162 13181
refl 13155
law 13183
subst 13158 13154 13151 13182 13184
spec 12676 12574 12677
subst 13150 13155 13152 13185 13186
subst 13150 13152 13036 13153 13187
refl 13146
law 13189
subst 13149 13145 13036 13188 13190
spec 12686 12574 12693
subst 13144 13146 13037 13191 13192
+ 12696 12696
+ 12699 12699
= 13195 1
+ 12574 12696
+ 12576 12699
= 13198 12684
= 12699 1
* 51 11935
+ 466 13201
* 51 11948
+ 491 13203
= 13204 1
+ 106 13201
+ 103 13203
= 13207 6989
= 13203 1
* 51 11934
+ 515 13210
* 51 11947
+ 539 13212
= 13213 1
+ 100 13210
+ 92 13212
= 13216 9780
= 13212 1
+ 515 539
+ 539 86
= 13220 1
+ 100 539
+ 92 86
= 13223 9780
refl 13222
law 13225
subst 13224 539 92 12503 13226
= 13220 12507
refl 13219
law 13229
subst 13228 515 100 12342 13230
subst 13221 13222 11934 13227 13231
* 51 9780
+ 539 52
= 13233 13234
spec 2102 100 2103
spec 13235 92 13236
subst 13218 13219 11934 13232 13237
refl 13215
law 13239
subst 13217 13210 11934 13238 13240
+ 1 13212
= 13213 13242
refl 13211
law 13244
subst 13243 515 100 12342 13245
subst 13214 13215 11935 13241 13246
spec 13235 11934 13236
subst 13209 13211 11935 13247 13248
refl 13206
law 13250
subst 13208 13201 11935 13249 13251
+ 1 13203
= 13204 13253
refl 13202
law 13255
subst 13254 466 106 7600 13256
subst 13205 13206 12574 13252 13257
* 51 6989
+ 491 52
= 13259 13260
spec 2102 106 2103
spec 13261 11935 13262
subst 13200 13202 12574 13258 13263
refl 13197
law 13265
subst 13199 12696 12574 13264 13266
+ 1 12699
= 13195 13268
refl 13194
law 13270
subst 13269 12696 12574 13264 13271
subst 13196 13197 13142 13267 13272
spec 2162 12574 2168
subst 13141 13194 13142 13273 13274
subst 13141 13142 13037 13193 13275
refl 13138
law 13277
subst 13140 13133 13037 13276 13278
+ 1 13135
= 13136 13280
refl 13134
law 13282
subst 13281 12696 12574 13264 13283
subst 13137 13138 13038 13279 13284
spec 2183 12574 2184
subst 13035 13134 13038 13285 13286
subst 13035 13038 12893 13132 13287
refl 13032
law 13289
subst 13034 13027 12893 13288 13290
+ 1 13029
= 13030 13292
refl 13028
law 13294
subst 13293 12696 12574 13264 13295
subst 13031 13032 12894 13291 13296
spec 2199 12574 2200
subst 12890 13028 12894 13297 13298
subst 12890 12894 12710 13026 13299
refl 12887
law 13301
subst 12889 12882 12710 13300 13302
+ 1 12884
= 12885 13304
refl 12883
law 13306
subst 13305 12696 12574 13264 13307
subst 12886 12887 12711 13303 13308
spec 2215 12574 2216
subst 12706 12883 12711 13309 13310
subst 12706 12711 12583 12881 13311
refl 12703
law 13313
subst 12705 12697 12583 13312 13314
+ 1 12700
= 12701 13316
refl 12698
law 13318
subst 13317 12696 12574 13264 13319
subst 12702 12703 12584 13315 13320
spec 4388 12574 4389
subst 12578 12698 12584 13321 13322
subst 12578 12584 9710 12695 13323
* 825 130
* 825 209
= 13326 4297
= 209 1
+ 11935 106
+ 11948 103
= 13330 1
+ 106 11934
+ 100 13332
spec 9782 11934 9789
+ 11934 106
+ 100 13335
+ 11947 103
+ 92 13337
= 13338 9780
= 13337 1
+ 100 10972
spec 9782 92 9789
+ 100 11072
+ 92 11074
= 13344 9780
refl 13343
law 13346
subst 13345 11072 10972 11080 13347
spec 12666 106 12667
subst 13340 13343 13341 13348 13349
subst 13340 13341 13332 13342 13350
refl 13336
law 13352
subst 13339 13335 13332 13351 13353
spec 12676 106 12677
subst 13331 13336 13333 13354 13355
subst 13331 13333 12574 13334 13356
+ 1 103
= 209 13358
= 208 1
= 208 9784
= 162 1
= 162 12464
refl 128
law 13364
subst 13363 88 821 1736 13365
subst 13362 12327 11294 12353 13366
refl 129
law 13368
subst 13361 128 11294 13367 13369
subst 13360 12142 11935 12158 13370
refl 130
law 13372
subst 13359 129 11935 13371 13373
subst 13328 13329 12574 13357 13374
refl 13325
law 13376
subst 13327 130 12574 13375 13377
= 2633 6732
subst 13379 95 825 1756 6749
subst 6755 13325 12575 13378 13380
subst 6755 12575 9710 13324 13381
subst 6755 9710 6757 12573 13382
subst 6755 6757 722 9687 13383
mp 723 6754 13384
intro 13385
* 88 166
* 88 222
= 13388 1
* 88 168
* 88 224
= 13391 1
= 1 6775
subst 13393 716 7971 9601 9598
+ 17 121
+ 17 13395
+ 17 13396
+ 17 13397
+ 17 13398
+ 17 13399
* 821 13400
+ 112 214
+ 112 13402
+ 112 13403
+ 112 13404
+ 112 13405
+ 112 13406
* 821 13407
= 13408 1
+ 13400 13400
+ 13407 13407
= 13411 1
+ 13399 13400
+ 17 13413
+ 13406 13407
+ 112 13415
= 13416 2792
= 13415 1
+ 13398 13400
+ 17 13419
+ 13405 13407
+ 112 13421
= 13422 2792
= 13421 1
+ 13397 13400
+ 17 13425
+ 13404 13407
+ 112 13427
= 13428 2792
= 13427 1
+ 13396 13400
+ 17 13431
+ 13403 13407
+ 112 13433
= 13434 2792
= 13433 1
+ 13395 13400
+ 17 13437
+ 13402 13407
+ 112 13439
= 13440 2792
= 13439 1
+ 121 13400
+ 17 13443
+ 214 13407
+ 112 13445
= 13446 2792
= 13445 1
+ 121 13399
+ 17 13449
+ 214 13406
+ 112 13451
= 13452 2792
= 13451 1
+ 121 13398
+ 17 13455
+ 214 13405
+ 112 13457
= 13458 2792
= 13457 1
+ 121 13397
+ 17 13461
+ 214 13404
+ 112 13463
= 13464 2792
= 13463 1
+ 121 13396
+ 17 13467
+ 214 13403
+ 112 13469
= 13470 2792
= 13469 1
+ 121 13395
+ 17 13473
+ 214 13402
+ 112 13475
= 13476 2792
spec 9011 121 9012
refl 13474
law 13479
subst 13477 13473 7960 13478 13480
spec 9011 13395 9012
subst 13472 13474 7961 13481 13482
refl 13468
law 13484
subst 13471 13467 7961 13483 13485
spec 9011 13396 9012
subst 13466 13468 7962 13486 13487
refl 13462
law 13489
subst 13465 13461 7962 13488 13490
spec 9011 13397 9012
subst 13460 13462 7963 13491 13492
refl 13456
law 13494
subst 13459 13455 7963 13493 13495
spec 9011 13398 9012
subst 13454 13456 7964 13496 13497
refl 13450
law 13499
subst 13453 13449 7964 13498 13500
spec 9011 13399 9012
subst 13448 13450 7965 13501 13502
refl 13444
law 13504
subst 13447 13443 7965 13503 13505
+ 13402 1
= 13507 9010
spec 4177 121 4178
spec 13508 13400 13509
subst 13442 13444 7966 13506 13510
refl 13438
law 13512
subst 13441 13437 7966 13511 13513
+ 13403 1
+ 112 13507
= 13515 13516
spec 4177 13395 4178
spec 13517 13400 13518
subst 13436 13438 7967 13514 13519
refl 13432
law 13521
subst 13435 13431 7967 13520 13522
+ 13404 1
+ 112 13515
= 13524 13525
spec 4177 13396 4178
spec 13526 13400 13527
subst 13430 13432 7968 13523 13528
refl 13426
law 13530
subst 13429 13425 7968 13529 13531
+ 13405 1
+ 112 13524
= 13533 13534
spec 4177 13397 4178
spec 13535 13400 13536
subst 13424 13426 7969 13532 13537
refl 13420
law 13539
subst 13423 13419 7969 13538 13540
+ 13406 1
+ 112 13533
= 13542 13543
spec 4177 13398 4178
spec 13544 13400 13545
subst 13418 13420 7970 13541 13546
refl 13414
law 13548
subst 13417 13413 7970 13547 13549
+ 13407 1
+ 112 13542
= 13551 13552
spec 4177 13399 4178
spec 13553 13400 13554
subst 13412 13414 7971 13550 13555
* 51 13400
+ 13557 13557
* 51 13407
+ 13559 13559
= 13560 1
+ 13400 13557
+ 13407 13559
= 13563 13551
= 13559 1
* 51 13399
+ 5354 13566
* 51 13406
+ 5357 13568
= 13569 1
+ 17 13566
+ 112 13568
= 13572 2792
= 13568 1
* 51 13398
+ 5354 13575
* 51 13405
+ 5357 13577
= 13578 1
+ 17 13575
+ 112 13577
= 13581 2792
= 13577 1
* 51 13397
+ 5354 13584
* 51 13404
+ 5357 13586
= 13587 1
+ 17 13584
+ 112 13586
= 13590 2792
= 13586 1
* 51 13396
+ 5354 13593
* 51 13403
+ 5357 13595
= 13596 1
+ 17 13593
+ 112 13595
= 13599 2792
= 13595 1
* 51 13395
+ 5354 13602
* 51 13402
+ 5357 13604
= 13605 1
+ 17 13602
+ 112 13604
= 13608 2792
= 13604 1
+ 5354 457
+ 5357 483
= 13612 1
+ 17 457
+ 112 483
= 13615 2792
refl 13614
law 13617
subst 13616 457 121 2563 13618
= 13612 7889
refl 13611
law 13621
subst 13620 5354 17 5452 13622
subst 13613 13614 13395 13619 13623
spec 6369 121 6370
subst 13610 13611 13395 13624 13625
refl 13607
law 13627
subst 13609 13602 13395 13626 13628
+ 1 13604
= 13605 13630
refl 13603
law 13632
subst 13631 5354 17 5452 13633
subst 13606 13607 13396 13629 13634
spec 6369 13395 6370
subst 13601 13603 13396 13635 13636
refl 13598
law 13638
subst 13600 13593 13396 13637 13639
+ 1 13595
= 13596 13641
refl 13594
law 13643
subst 13642 5354 17 5452 13644
subst 13597 13598 13397 13640 13645
spec 6369 13396 6370
subst 13592 13594 13397 13646 13647
refl 13589
law 13649
subst 13591 13584 13397 13648 13650
+ 1 13586
= 13587 13652
refl 13585
law 13654
subst 13653 5354 17 5452 13655
subst 13588 13589 13398 13651 13656
spec 6369 13397 6370
subst 13583 13585 13398 13657 13658
refl 13580
law 13660
subst 13582 13575 13398 13659 13661
+ 1 13577
= 13578 13663
refl 13576
law 13665
subst 13664 5354 17 5452 13666
subst 13579 13580 13399 13662 13667
spec 6369 13398 6370
subst 13574 13576 13399 13668 13669
refl 13571
law 13671
subst 13573 13566 13399 13670 13672
+ 1 13568
= 13569 13674
refl 13567
law 13676
subst 13675 5354 17 5452 13677
subst 13570 13571 13400 13673 13678
spec 6369 13399 6370
subst 13565 13567 13400 13679 13680
refl 13562
law 13682
subst 13564 13557 13400 13681 13683
+ 1 13559
= 13560 13685
refl 13558
law 13687
subst 13686 13557 13400 13681 13688
subst 13561 13562 13410 13684 13689
spec 2162 13400 2168
subst 13409 13558 13410 13690 13691
subst 13409 13410 7971 13556 13692
* 821 168
* 821 224
= 13695 2160
= 224 1
+ 4407 121
+ 2696 214
= 13699 1
+ 4406 121
+ 17 13701
+ 2695 214
+ 112 13703
= 13704 2792
= 13703 1
+ 4405 121
+ 17 13707
+ 2694 214
+ 112 13709
= 13710 2792
= 13709 1
+ 4404 121
+ 17 13713
+ 2693 214
+ 112 13715
= 13716 2792
= 13715 1
+ 4403 121
+ 17 13719
+ 2692 214
+ 112 13721
= 13722 2792
spec 9490 121 9491
refl 13720
law 13725
subst 13723 13719 13396 13724 13726
spec 9498 121 9499
subst 13718 13720 13397 13727 13728
refl 13714
law 13730
subst 13717 13713 13397 13729 13731
spec 9507 121 9508
subst 13712 13714 13398 13732 13733
refl 13708
law 13735
subst 13711 13707 13398 13734 13736
spec 9516 121 9517
subst 13706 13708 13399 13737 13738
refl 13702
law 13740
subst 13705 13701 13399 13739 13741
spec 9525 121 9526
subst 13700 13702 13400 13742 13743
= 224 7315
= 223 1
= 223 5598
refl 167
law 13748
subst 13747 95 825 1756 13749
subst 13746 5401 4407 5507 13750
refl 168
law 13752
subst 13745 167 4407 13751 13753
subst 13697 13698 13400 13744 13754
refl 13694
law 13756
subst 13696 168 13400 13755 13757
* 1 224
= 13391 13759
refl 13390
law 13761
subst 13760 88 821 1736 13762
subst 13392 13694 13401 13758 13763
subst 13392 13401 7971 13693 13764
subst 13392 7971 716 13394 13765
* 88 1
= 13388 13767
refl 13387
law 13769
subst 13768 166 168 441 13770
subst 13389 13390 716 13766 13771
= 1 13388
* 821 11298
* 821 9692
= 13775 1
+ 11298 11298
+ 9692 9692
= 13778 1
+ 11297 11298
+ 100 13780
+ 9691 9692
+ 92 13782
= 13783 9780
= 13782 1
+ 11296 11298
+ 100 13786
+ 9690 9692
+ 92 13788
= 13789 9780
= 13788 1
+ 11295 11298
+ 100 13792
+ 9689 9692
+ 92 13794
= 13795 9780
= 13794 1
+ 11294 11298
+ 100 13798
+ 9688 9692
+ 92 13800
= 13801 9780
+ 9688 1
+ 92 9780
= 13803 13804
spec 11170 100 11171
spec 13805 11298 13806
refl 13799
law 13808
subst 13802 13798 11300 13807 13809
+ 9689 1
+ 92 13803
= 13811 13812
spec 11170 11294 11171
spec 13813 11298 13814
subst 13797 13799 11301 13810 13815
refl 13793
law 13817
subst 13796 13792 11301 13816 13818
+ 9690 1
+ 92 13811
= 13820 13821
spec 11170 11295 11171
spec 13822 11298 13823
subst 13791 13793 11302 13819 13824
refl 13787
law 13826
subst 13790 13786 11302 13825 13827
+ 9691 1
+ 92 13820
= 13829 13830
spec 11170 11296 11171
spec 13831 11298 13832
subst 13785 13787 11303 13828 13833
refl 13781
law 13835
subst 13784 13780 11303 13834 13836
+ 9692 1
+ 92 13829
= 13838 13839
spec 11170 11297 11171
spec 13840 11298 13841
subst 13779 13781 11304 13837 13842
* 51 11298
+ 13844 13844
* 51 9692
+ 13846 13846
= 13847 1
+ 11298 13844
+ 9692 13846
= 13850 13838
= 13846 1
* 51 11297
+ 515 13853
* 51 9691
+ 539 13855
= 13856 1
+ 100 13853
+ 92 13855
= 13859 9780
= 13855 1
* 51 11296
+ 515 13862
* 51 9690
+ 539 13864
= 13865 1
+ 100 13862
+ 92 13864
= 13868 9780
= 13864 1
* 51 11295
+ 515 13871
* 51 9689
+ 539 13873
= 13874 1
+ 100 13871
+ 92 13873
= 13877 9780
= 13873 1
* 51 11294
+ 515 13880
* 51 9688
+ 539 13882
= 13883 1
+ 100 13880
+ 92 13882
= 13886 9780
= 13882 1
spec 13235 100 13236
subst 13888 12336 11294 12351 13889
refl 13885
law 13891
subst 13887 13880 11294 13890 13892
+ 1 13882
= 13883 13894
refl 13881
law 13896
subst 13895 515 100 12342 13897
subst 13884 13885 11295 13893 13898
spec 13235 11294 13236
subst 13879 13881 11295 13899 13900
refl 13876
law 13902
subst 13878 13871 11295 13901 13903
+ 1 13873
= 13874 13905
refl 13872
law 13907
subst 13906 515 100 12342 13908
subst 13875 13876 11296 13904 13909
spec 13235 11295 13236
subst 13870 13872 11296 13910 13911
refl 13867
law 13913
subst 13869 13862 11296 13912 13914
+ 1 13864
= 13865 13916
refl 13863
law 13918
subst 13917 515 100 12342 13919
subst 13866 13867 11297 13915 13920
spec 13235 11296 13236
subst 13861 13863 11297 13921 13922
refl 13858
law 13924
subst 13860 13853 11297 13923 13925
+ 1 13855
= 13856 13927
refl 13854
law 13929
subst 13928 515 100 12342 13930
subst 13857 13858 11298 13926 13931
spec 13235 11297 13236
subst 13852 13854 11298 13932 13933
refl 13849
law 13935
subst 13851 13844 11298 13934 13936
+ 1 13846
= 13847 13938
refl 13845
law 13940
subst 13939 13844 11298 13934 13941
subst 13848 13849 13777 13937 13942
spec 2162 11298 2168
subst 13776 13845 13777 13943 13944
subst 13776 13777 11304 13843 13945
* 821 166
* 821 222
= 13948 2160
= 222 1
= 222 12464
refl 166
law 13952
subst 13951 95 825 1756 13953
subst 13950 12291 11298 12397 13954
refl 13947
law 13956
subst 13949 166 11298 13955 13957
* 1 222
= 13388 13959
subst 13960 88 821 1736 13770
subst 13389 13947 13774 13958 13961
subst 13389 13774 11304 13946 13962
subst 13773 13387 11304 13963 13770
subst 12242 11304 13387 13964 12467
subst 12242 13387 716 13772 13965
mp 717 13386 13966
intro 13967
* 89 162
* 89 218
= 13970 1
* 89 164
* 89 220
= 13973 1
= 1 6767
subst 13975 712 7959 9673 9670
+ 112 121
+ 112 13977
* 822 13978
+ 109 214
+ 109 13980
* 822 13981
= 13982 1
+ 112 6779
+ 112 13984
+ 112 13985
+ 112 13986
+ 13978 13987
+ 109 6833
+ 109 13989
+ 109 13990
+ 109 13991
+ 13981 13992
= 13993 1
+ 13977 13987
+ 112 13995
+ 13980 13992
+ 109 13997
= 13998 2796
= 13997 1
+ 121 13987
+ 112 14001
+ 214 13992
+ 109 14003
= 14004 2796
= 14003 1
+ 121 13986
+ 112 14007
+ 214 13991
+ 109 14009
= 14010 2796
= 14009 1
+ 121 13985
+ 112 14013
+ 214 13990
+ 109 14015
= 14016 2796
= 14015 1
+ 121 13984
+ 112 14019
+ 214 13989
+ 109 14021
= 14022 2796
+ 214 2796
+ 109 7016
= 14024 14025
spec 7023 112 7024
spec 14026 6779 14027
refl 14020
law 14029
subst 14023 14019 7954 14028 14030
spec 14026 13984 14027
subst 14018 14020 7955 14031 14032
refl 14014
law 14034
subst 14017 14013 7955 14033 14035
spec 14026 13985 14027
subst 14012 14014 7956 14036 14037
refl 14008
law 14039
subst 14011 14007 7956 14038 14040
spec 14026 13986 14027
subst 14006 14008 7957 14041 14042
refl 14002
law 14044
subst 14005 14001 7957 14043 14045
+ 13980 1
= 14047 14025
spec 4123 121 4124
spec 14048 13987 14049
subst 14000 14002 7958 14046 14050
refl 13996
law 14052
subst 13999 13995 7958 14051 14053
+ 13981 1
+ 109 14047
= 14055 14056
spec 4123 13977 4124
spec 14057 13987 14058
subst 13994 13996 7959 14054 14059
* 51 13978
* 821 13978
+ 14061 14062
* 51 13981
* 821 13981
+ 14064 14065
= 14066 1
+ 13978 14062
+ 13981 14065
= 14069 14055
= 14065 1
+ 13978 13978
+ 13981 13981
= 14073 1
+ 13977 13978
+ 112 14075
+ 13980 13981
+ 109 14077
= 14078 2796
= 14077 1
+ 121 13978
+ 112 14081
+ 214 13981
+ 109 14083
= 14084 2796
= 14083 1
+ 121 13977
+ 112 14087
+ 214 13980
+ 109 14089
= 14090 2796
spec 14026 121 14027
refl 14088
law 14093
subst 14091 14087 13984 14092 14094
spec 14026 13977 14027
subst 14086 14088 13985 14095 14096
refl 14082
law 14098
subst 14085 14081 13985 14097 14099
spec 14048 13978 14049
subst 14080 14082 13986 14100 14101
refl 14076
law 14103
subst 14079 14075 13986 14102 14104
spec 14057 13978 14058
subst 14074 14076 13987 14105 14106
+ 14061 14061
+ 14064 14064
= 14109 1
+ 13978 14061
+ 13981 14064
= 14112 14055
= 14064 1
* 51 13977
+ 5357 14115
* 51 13980
+ 110 14117
= 14118 1
+ 112 14115
+ 109 14117
= 14121 2796
= 14117 1
+ 5357 457
+ 110 483
= 14125 1
+ 112 457
+ 109 483
= 14128 2796
refl 14127
law 14130
subst 14129 457 121 2563 14131
= 14125 7889
refl 14124
law 14134
subst 14133 5357 112 5640 14135
subst 14126 14127 13977 14132 14136
* 51 2796
+ 110 52
= 14138 14139
spec 2102 112 2103
spec 14140 121 14141
subst 14123 14124 13977 14137 14142
refl 14120
law 14144
subst 14122 14115 13977 14143 14145
+ 1 14117
= 14118 14147
refl 14116
law 14149
subst 14148 5357 112 5640 14150
subst 14119 14120 13978 14146 14151
spec 14140 13977 14141
subst 14114 14116 13978 14152 14153
refl 14111
law 14155
subst 14113 14061 13978 14154 14156
+ 1 14064
= 14109 14158
refl 14108
law 14160
subst 14159 14061 13978 14154 14161
subst 14110 14111 14072 14157 14162
spec 2162 13978 2168
subst 14071 14108 14072 14163 14164
subst 14071 14072 13987 14107 14165
refl 14068
law 14167
subst 14070 14062 13987 14166 14168
+ 1 14065
= 14066 14170
refl 14063
law 14172
subst 14171 14061 13978 14154 14173
subst 14067 14068 13988 14169 14174
spec 2183 13978 2184
subst 13983 14063 13988 14175 14176
subst 13983 13988 7959 14060 14177
* 822 164
* 822 220
= 14180 2181
= 220 1
+ 2692 121
spec 4119 121 4125
= 220 7315
= 219 1
= 219 5696
refl 163
law 14188
subst 14187 88 821 1736 14189
subst 14186 5439 2692 5651 14190
refl 164
law 14192
subst 14185 163 2692 14191 14193
subst 14182 14183 13978 14184 14194
refl 14179
law 14196
subst 14181 164 13978 14195 14197
* 1 220
= 13973 14199
refl 13972
law 14201
subst 14200 89 822 1741 14202
subst 13974 14179 13979 14198 14203
subst 13974 13979 7959 14178 14204
subst 13974 7959 712 13976 14205
* 89 1
= 13970 14207
refl 13969
law 14209
subst 14208 162 164 441 14210
subst 13971 13972 712 14206 14211
= 1 13970
* 822 9688
* 822 9716
= 14215 1
+ 9688 9690
spec 11111 9690 11117
* 821 9688
+ 13882 14219
* 51 9716
* 821 9716
+ 14221 14222
= 14223 1
+ 9688 14219
+ 9716 14222
= 14226 11109
= 14222 1
+ 9688 9688
spec 11111 9688 11117
+ 13882 13882
+ 14221 14221
= 14232 1
+ 9688 13882
+ 9716 14221
= 14235 11109
= 14221 1
* 51 9784
+ 86 52
= 14238 14239
spec 2102 92 2103
spec 14240 92 14241
subst 14237 12337 9688 12512 14242
refl 14234
law 14244
subst 14236 13882 9688 14243 14245
+ 1 14221
= 14232 14247
refl 14231
law 14249
subst 14248 13882 9688 14243 14250
subst 14233 14234 14229 14246 14251
spec 2162 9688 2168
subst 14228 14231 14229 14252 14253
subst 14228 14229 9690 14230 14254
refl 14225
law 14256
subst 14227 14219 9690 14255 14257
+ 1 14222
= 14223 14259
refl 14220
law 14261
subst 14260 13882 9688 14243 14262
subst 14224 14225 14217 14258 14263
spec 2183 9688 2184
subst 14216 14220 14217 14264 14265
subst 14216 14217 9692 14218 14266
* 822 162
* 822 218
= 14269 2181
= 218 1
= 218 12559
refl 162
law 14273
subst 14272 88 821 1736 14274
subst 14271 12329 9688 12514 14275
refl 14268
law 14277
subst 14270 162 9688 14276 14278
* 1 218
= 13970 14280
subst 14281 89 822 1741 14210
subst 13971 14268 14214 14279 14282
subst 13971 14214 9692 14267 14283
subst 14213 13969 9692 14284 14210
subst 12472 9692 13969 14285 12562
subst 12472 13969 712 14212 14286
mp 713 13968 14287
intro 14288
intro 14289
intro 14290
gen 14291
gen 14292
gen 14293
gen 14294
gen 14295
gen 14296
gen 14297
gen 14298
gen 14299
gen 14300
gen 14301
mp 207 710 14302
intro 14303
+ 153 5
= 14305 1
+ 5 17
+ 1 14307
+ 112 5
+ 14309 17
= 1 14310
= 14310 1
+ 42 5
+ 5 112
+ 14314 17
= 14315 1
+ 1 18
+ 5 153
= 14318 8
= 2792 3981
spec 15 17 441
spec 14320 5 14321
refl 14317
law 14323
subst 14319 18 14307 14322 14324
+ 14314 1
= 14326 2793
spec 22 17 5826
spec 14327 5 14328
subst 14316 14317 14308 14325 14329
= 14310 42
spec 14320 1 14321
refl 26
law 14333
subst 14331 25 42 14332 14334
subst 14312 14313 14308 14330 14335
subst 14311 26 14308 14336 14334
+ 14307 1
+ 5043 5
= 14339 1
+ 5 42
all 2794
spec 34 5 441
spec 14342 1 14343
spec 32 17 14344
+ 17 14309
= 14346 25
refl 31
law 14348
subst 14347 25 42 14332 14349
= 6466 6474
+ 14309 1
= 14352 2791
all 14353
spec 23 5 441
spec 14354 17 14355
spec 14351 1 14356
subst 14340 31 14341 14350 14357
subst 14340 14341 14308 14345 14358
= 14305 13
refl 19
law 14361
subst 14360 18 14307 14322 14362
subst 14306 14338 14308 14359 14363
subst 14306 14308 26 14337 14364
gen 14365
gen 14366
gen 14367
mp 30 14304 14368
intro 14369
+ 5258 18
= 14371 1
+ 5 5043
+ 1 14373
+ 109 14309
+ 14375 17
= 1 14376
= 14376 1
+ 6463 5
+ 5 5056
+ 14380 17
= 14381 1
+ 1 14339
+ 5056 17
+ 5 14384
= 14385 8
= 14384 1
+ 17 14314
= 155 6474
spec 2799 5 2800
spec 14389 112 14390
+ 109 17
+ 112 14392
= 14393 2792
spec 4086 5 4087
refl 14346
law 14396
subst 14394 14309 14314 14395 14397
spec 5805 5 5806
subst 14387 14346 14388 14398 14399
subst 14387 14388 14373 14391 14400
refl 14383
law 14402
subst 14386 14339 14373 14401 14403
+ 14380 1
+ 5 5804
= 14405 14406
spec 22 5043 5826
spec 14407 5 14408
subst 14382 14383 14374 14404 14409
= 14376 42
= 14375 1
+ 112 42
+ 109 14314
= 14414 1
+ 1 153
+ 5 5258
= 14417 8
refl 14416
law 14419
subst 14418 153 5043 5261 14420
spec 2798 17 3720
subst 14415 14416 6463 14421 14422
= 14375 2796
refl 155
law 14425
subst 14424 25 42 14332 14426
subst 14412 14413 6463 14423 14427
refl 156
law 14429
subst 14411 155 6463 14428 14430
subst 14378 14379 14374 14410 14431
subst 14377 156 14374 14432 14430
+ 5043 13
+ 5056 14307
= 14435 1
+ 1 14314
+ 17 14437
+ 17 109
+ 5 14439
+ 112 14440
= 14441 1
+ 1 14388
+ 112 14439
+ 5 14444
= 14445 8
refl 14443
law 14447
subst 14446 14388 14373 14391 14448
spec 2794 14314 2801
subst 14442 14443 14374 14449 14450
+ 112 13
+ 17 14452
+ 109 14307
+ 112 14454
= 14455 2792
= 14454 1
+ 1 14309
+ 5 14392
= 14459 8
refl 14458
law 14461
subst 14460 14309 14314 14395 14462
spec 2798 5 3720
subst 14457 14458 14437 14463 14464
refl 14453
law 14466
subst 14456 14452 14437 14465 14467
spec 5805 13 5806
subst 14436 14453 14438 14468 14469
subst 14436 14438 14374 14451 14470
+ 5043 8
+ 5056 18
= 14473 5804
= 25 42
spec 15 5 441
spec 14475 1 14476
refl 14472
law 14478
subst 14474 8 13 14477 14479
= 14371 14317
refl 154
law 14482
subst 14481 153 5043 5261 14483
subst 14372 14472 14434 14480 14484
subst 14372 14434 14374 14471 14485
subst 14372 14374 156 14433 14486
gen 14487
gen 14488
gen 14489
gen 14490
mp 161 14370 14491
intro 14492
+ 109 117
+ 14494 121
+ 14495 131
+ 14495 137
= 14496 14497
+ 1 210
+ 1 2642
= 14499 14500
= 210 2642
imp 14501 14502
+ 1 234
= 14504 13
= 234 5
imp 14505 14506
all 14507
spec 46 131 441
spec 14508 137 14509
spec 14503 14495 14510
+ 106 115
+ 14512 214
+ 14513 210
= 14514 1
= 465 1
+ 472 2238
+ 14517 474
= 14518 1
+ 109 6782
+ 112 14520
+ 112 14521
+ 112 14522
+ 112 14523
+ 112 14524
+ 17 14525
+ 17 14526
+ 17 14527
+ 17 14528
+ 17 14529
+ 17 14530
+ 17 14531
+ 17 14532
+ 17 14533
+ 17 14534
+ 5 14535
+ 5 14536
+ 5 14537
+ 5 14538
+ 5 14539
+ 5 14540
+ 5 14541
+ 5 14542
+ 5 14543
+ 5 14544
+ 1 14545
+ 1 14546
+ 1 14547
+ 1 14548
+ 1 14549
+ 14513 2642
= 1 14551
= 14551 1
+ 5 125
+ 5 14554
+ 5 14555
+ 5 14556
+ 5 14557
+ 5 14558
+ 5 14559
+ 5 14560
+ 5 14561
+ 5 14562
+ 112 6781
+ 112 14564
+ 112 14565
+ 112 14566
+ 112 14567
+ 17 14568
+ 17 14569
+ 17 14570
+ 17 14571
+ 17 14572
+ 17 14573
+ 17 14574
+ 17 14575
+ 17 14576
+ 17 14577
+ 1 14578
+ 1 14579
+ 1 14580
+ 1 14581
+ 1 14582
+ 14563 14583
+ 17 477
+ 17 14585
+ 17 14586
+ 17 14587
+ 17 14588
+ 17 14589
+ 17 14590
+ 17 14591
+ 17 14592
+ 17 14593
+ 109 6835
+ 109 14595
+ 109 14596
+ 109 14597
+ 109 14598
+ 112 14599
+ 112 14600
+ 112 14601
+ 112 14602
+ 112 14603
+ 112 14604
+ 112 14605
+ 112 14606
+ 112 14607
+ 112 14608
+ 5 14609
+ 5 14610
+ 5 14611
+ 5 14612
+ 5 14613
+ 14594 14614
= 14615 1
+ 1 14544
+ 1 14617
+ 1 14618
+ 1 14619
+ 1 14620
+ 5 14621
+ 106 6836
+ 109 14623
+ 109 14624
+ 109 14625
+ 109 14626
+ 109 14627
+ 112 14628
+ 112 14629
+ 112 14630
+ 112 14631
+ 112 14632
+ 112 14633
+ 112 14634
+ 112 14635
+ 112 14636
+ 112 14637
+ 17 14638
+ 17 14639
+ 17 14640
+ 17 14641
+ 17 14642
+ 17 14643
+ 17 14644
+ 17 14645
+ 17 14646
+ 5 14647
+ 5 14648
+ 5 14649
+ 5 14650
+ 5 14651
+ 17 14652
= 14653 1
+ 5 14620
+ 1 14655
+ 17 14651
+ 5 14657
= 14658 8
= 14657 1
+ 5 14619
+ 1 14661
+ 17 14650
+ 5 14663
= 14664 8
= 14663 1
+ 5 14618
+ 1 14667
+ 17 14649
+ 5 14669
= 14670 8
= 14669 1
+ 5 14617
+ 1 14673
+ 17 14648
+ 5 14675
= 14676 8
spec 32 14544 14344
refl 14674
law 14679
subst 14677 14673 14546 14678 14680
spec 32 14617 14344
subst 14672 14674 14547 14681 14682
refl 14668
law 14684
subst 14671 14667 14547 14683 14685
spec 32 14618 14344
subst 14666 14668 14548 14686 14687
refl 14662
law 14689
subst 14665 14661 14548 14688 14690
spec 32 14619 14344
subst 14660 14662 14549 14691 14692
refl 14656
law 14694
subst 14659 14655 14549 14693 14695
spec 32 14620 14344
subst 14654 14656 14550 14696 14697
+ 14562 14583
+ 5 14699
+ 14593 14614
+ 17 14701
= 14702 25
= 14701 1
+ 1 14543
+ 1 14705
+ 1 14706
+ 1 14707
+ 1 14708
+ 5 14709
+ 5 14646
+ 5 14711
+ 5 14712
+ 5 14713
+ 5 14714
+ 17 14715
= 14716 1
+ 5 14708
+ 1 14718
+ 17 14714
+ 5 14720
= 14721 8
= 14720 1
+ 5 14707
+ 1 14724
+ 17 14713
+ 5 14726
= 14727 8
= 14726 1
+ 5 14706
+ 1 14730
+ 17 14712
+ 5 14732
= 14733 8
= 14732 1
+ 5 14705
+ 1 14736
+ 17 14711
+ 5 14738
= 14739 8
spec 32 14543 14344
refl 14737
law 14742
subst 14740 14736 14617 14741 14743
spec 32 14705 14344
subst 14735 14737 14618 14744 14745
refl 14731
law 14747
subst 14734 14730 14618 14746 14748
spec 32 14706 14344
subst 14729 14731 14619 14749 14750
refl 14725
law 14752
subst 14728 14724 14619 14751 14753
spec 32 14707 14344
subst 14723 14725 14620 14754 14755
refl 14719
law 14757
subst 14722 14718 14620 14756 14758
spec 32 14708 14344
subst 14717 14719 14621 14759 14760
+ 14561 14583
+ 5 14762
+ 14592 14614
+ 17 14764
= 14765 25
= 14764 1
+ 1 14542
+ 1 14768
+ 1 14769
+ 1 14770
+ 1 14771
+ 5 14772
+ 5 14645
+ 5 14774
+ 5 14775
+ 5 14776
+ 5 14777
+ 17 14778
= 14779 1
+ 5 14771
+ 1 14781
+ 17 14777
+ 5 14783
= 14784 8
= 14783 1
+ 5 14770
+ 1 14787
+ 17 14776
+ 5 14789
= 14790 8
= 14789 1
+ 5 14769
+ 1 14793
+ 17 14775
+ 5 14795
= 14796 8
= 14795 1
+ 5 14768
+ 1 14799
+ 17 14774
+ 5 14801
= 14802 8
spec 32 14542 14344
refl 14800
law 14805
subst 14803 14799 14705 14804 14806
spec 32 14768 14344
subst 14798 14800 14706 14807 14808
refl 14794
law 14810
subst 14797 14793 14706 14809 14811
spec 32 14769 14344
subst 14792 14794 14707 14812 14813
refl 14788
law 14815
subst 14791 14787 14707 14814 14816
spec 32 14770 14344
subst 14786 14788 14708 14817 14818
refl 14782
law 14820
subst 14785 14781 14708 14819 14821
spec 32 14771 14344
subst 14780 14782 14709 14822 14823
+ 14560 14583
+ 5 14825
+ 14591 14614
+ 17 14827
= 14828 25
= 14827 1
+ 1 14541
+ 1 14831
+ 1 14832
+ 1 14833
+ 1 14834
+ 5 14835
+ 5 14644
+ 5 14837
+ 5 14838
+ 5 14839
+ 5 14840
+ 17 14841
= 14842 1
+ 5 14834
+ 1 14844
+ 17 14840
+ 5 14846
= 14847 8
= 14846 1
+ 5 14833
+ 1 14850
+ 17 14839
+ 5 14852
= 14853 8
= 14852 1
+ 5 14832
+ 1 14856
+ 17 14838
+ 5 14858
= 14859 8
= 14858 1
+ 5 14831
+ 1 14862
+ 17 14837
+ 5 14864
= 14865 8
spec 32 14541 14344
refl 14863
law 14868
subst 14866 14862 14768 14867 14869
spec 32 14831 14344
subst 14861 14863 14769 14870 14871
refl 14857
law 14873
subst 14860 14856 14769 14872 14874
spec 32 14832 14344
subst 14855 14857 14770 14875 14876
refl 14851
law 14878
subst 14854 14850 14770 14877 14879
spec 32 14833 14344
subst 14849 14851 14771 14880 14881
refl 14845
law 14883
subst 14848 14844 14771 14882 14884
spec 32 14834 14344
subst 14843 14845 14772 14885 14886
+ 14559 14583
+ 5 14888
+ 14590 14614
+ 17 14890
= 14891 25
= 14890 1
+ 1 14540
+ 1 14894
+ 1 14895
+ 1 14896
+ 1 14897
+ 5 14898
+ 5 14643
+ 5 14900
+ 5 14901
+ 5 14902
+ 5 14903
+ 17 14904
= 14905 1
+ 5 14897
+ 1 14907
+ 17 14903
+ 5 14909
= 14910 8
= 14909 1
+ 5 14896
+ 1 14913
+ 17 14902
+ 5 14915
= 14916 8
= 14915 1
+ 5 14895
+ 1 14919
+ 17 14901
+ 5 14921
= 14922 8
= 14921 1
+ 5 14894
+ 1 14925
+ 17 14900
+ 5 14927
= 14928 8
spec 32 14540 14344
refl 14926
law 14931
subst 14929 14925 14831 14930 14932
spec 32 14894 14344
subst 14924 14926 14832 14933 14934
refl 14920
law 14936
subst 14923 14919 14832 14935 14937
spec 32 14895 14344
subst 14918 14920 14833 14938 14939
refl 14914
law 14941
subst 14917 14913 14833 14940 14942
spec 32 14896 14344
subst 14912 14914 14834 14943 14944
refl 14908
law 14946
subst 14911 14907 14834 14945 14947
spec 32 14897 14344
subst 14906 14908 14835 14948 14949
+ 14558 14583
+ 5 14951
+ 14589 14614
+ 17 14953
= 14954 25
= 14953 1
+ 1 14539
+ 1 14957
+ 1 14958
+ 1 14959
+ 1 14960
+ 5 14961
+ 5 14642
+ 5 14963
+ 5 14964
+ 5 14965
+ 5 14966
+ 17 14967
= 14968 1
+ 5 14960
+ 1 14970
+ 17 14966
+ 5 14972
= 14973 8
= 14972 1
+ 5 14959
+ 1 14976
+ 17 14965
+ 5 14978
= 14979 8
= 14978 1
+ 5 14958
+ 1 14982
+ 17 14964
+ 5 14984
= 14985 8
= 14984 1
+ 5 14957
+ 1 14988
+ 17 14963
+ 5 14990
= 14991 8
spec 32 14539 14344
refl 14989
law 14994
subst 14992 14988 14894 14993 14995
spec 32 14957 14344
subst 14987 14989 14895 14996 14997
refl 14983
law 14999
subst 14986 14982 14895 14998 15000
spec 32 14958 14344
subst 14981 14983 14896 15001 15002
refl 14977
law 15004
subst 14980 14976 14896 15003 15005
spec 32 14959 14344
subst 14975 14977 14897 15006 15007
refl 14971
law 15009
subst 14974 14970 14897 15008 15010
spec 32 14960 14344
subst 14969 14971 14898 15011 15012
+ 14557 14583
+ 5 15014
+ 14588 14614
+ 17 15016
= 15017 25
= 15016 1
+ 1 14538
+ 1 15020
+ 1 15021
+ 1 15022
+ 1 15023
+ 5 15024
+ 5 14641
+ 5 15026
+ 5 15027
+ 5 15028
+ 5 15029
+ 17 15030
= 15031 1
+ 5 15023
+ 1 15033
+ 17 15029
+ 5 15035
= 15036 8
= 15035 1
+ 5 15022
+ 1 15039
+ 17 15028
+ 5 15041
= 15042 8
= 15041 1
+ 5 15021
+ 1 15045
+ 17 15027
+ 5 15047
= 15048 8
= 15047 1
+ 5 15020
+ 1 15051
+ 17 15026
+ 5 15053
= 15054 8
spec 32 14538 14344
refl 15052
law 15057
subst 15055 15051 14957 15056 15058
spec 32 15020 14344
subst 15050 15052 14958 15059 15060
refl 15046
law 15062
subst 15049 15045 14958 15061 15063
spec 32 15021 14344
subst 15044 15046 14959 15064 15065
refl 15040
law 15067
subst 15043 15039 14959 15066 15068
spec 32 15022 14344
subst 15038 15040 14960 15069 15070
refl 15034
law 15072
subst 15037 15033 14960 15071 15073
spec 32 15023 14344
subst 15032 15034 14961 15074 15075
+ 14556 14583
+ 5 15077
+ 14587 14614
+ 17 15079
= 15080 25
= 15079 1
+ 1 14537
+ 1 15083
+ 1 15084
+ 1 15085
+ 1 15086
+ 5 15087
+ 5 14640
+ 5 15089
+ 5 15090
+ 5 15091
+ 5 15092
+ 17 15093
= 15094 1
+ 5 15086
+ 1 15096
+ 17 15092
+ 5 15098
= 15099 8
= 15098 1
+ 5 15085
+ 1 15102
+ 17 15091
+ 5 15104
= 15105 8
= 15104 1
+ 5 15084
+ 1 15108
+ 17 15090
+ 5 15110
= 15111 8
= 15110 1
+ 5 15083
+ 1 15114
+ 17 15089
+ 5 15116
= 15117 8
spec 32 14537 14344
refl 15115
law 15120
subst 15118 15114 15020 15119 15121
spec 32 15083 14344
subst 15113 15115 15021 15122 15123
refl 15109
law 15125
subst 15112 15108 15021 15124 15126
spec 32 15084 14344
subst 15107 15109 15022 15127 15128
refl 15103
law 15130
subst 15106 15102 15022 15129 15131
spec 32 15085 14344
subst 15101 15103 15023 15132 15133
refl 15097
law 15135
subst 15100 15096 15023 15134 15136
spec 32 15086 14344
subst 15095 15097 15024 15137 15138
+ 14555 14583
+ 5 15140
+ 14586 14614
+ 17 15142
= 15143 25
= 15142 1
+ 1 14536
+ 1 15146
+ 1 15147
+ 1 15148
+ 1 15149
+ 5 15150
+ 5 14639
+ 5 15152
+ 5 15153
+ 5 15154
+ 5 15155
+ 17 15156
= 15157 1
+ 5 15149
+ 1 15159
+ 17 15155
+ 5 15161
= 15162 8
= 15161 1
+ 5 15148
+ 1 15165
+ 17 15154
+ 5 15167
= 15168 8
= 15167 1
+ 5 15147
+ 1 15171
+ 17 15153
+ 5 15173
= 15174 8
= 15173 1
+ 5 15146
+ 1 15177
+ 17 15152
+ 5 15179
= 15180 8
spec 32 14536 14344
refl 15178
law 15183
subst 15181 15177 15083 15182 15184
spec 32 15146 14344
subst 15176 15178 15084 15185 15186
refl 15172
law 15188
subst 15175 15171 15084 15187 15189
spec 32 15147 14344
subst 15170 15172 15085 15190 15191
refl 15166
law 15193
subst 15169 15165 15085 15192 15194
spec 32 15148 14344
subst 15164 15166 15086 15195 15196
refl 15160
law 15198
subst 15163 15159 15086 15197 15199
spec 32 15149 14344
subst 15158 15160 15087 15200 15201
+ 14554 14583
+ 5 15203
+ 14585 14614
+ 17 15205
= 15206 25
= 15205 1
+ 1 14535
+ 1 15209
+ 1 15210
+ 1 15211
+ 1 15212
+ 5 15213
+ 5 14638
+ 5 15215
+ 5 15216
+ 5 15217
+ 5 15218
+ 17 15219
= 15220 1
+ 5 15212
+ 1 15222
+ 17 15218
+ 5 15224
= 15225 8
= 15224 1
+ 5 15211
+ 1 15228
+ 17 15217
+ 5 15230
= 15231 8
= 15230 1
+ 5 15210
+ 1 15234
+ 17 15216
+ 5 15236
= 15237 8
= 15236 1
+ 5 15209
+ 1 15240
+ 17 15215
+ 5 15242
= 15243 8
spec 32 14535 14344
refl 15241
law 15246
subst 15244 15240 15146 15245 15247
spec 32 15209 14344
subst 15239 15241 15147 15248 15249
refl 15235
law 15251
subst 15238 15234 15147 15250 15252
spec 32 15210 14344
subst 15233 15235 15148 15253 15254
refl 15229
law 15256
subst 15232 15228 15148 15255 15257
spec 32 15211 14344
subst 15227 15229 15149 15258 15259
refl 15223
law 15261
subst 15226 15222 15149 15260 15262
spec 32 15212 14344
subst 15221 15223 15150 15263 15264
+ 125 14583
+ 5 15266
+ 477 14614
+ 17 15268
= 15269 25
= 15268 1
+ 1 8002
+ 1 15272
+ 1 15273
+ 1 15274
+ 1 15275
+ 109 15276
+ 5 8015
+ 5 15278
+ 5 15279
+ 5 15280
+ 5 15281
+ 106 15282
= 15283 1
+ 109 15275
+ 1 15285
+ 106 15281
+ 5 15287
= 15288 8
= 15287 1
+ 109 15274
+ 1 15291
+ 106 15280
+ 5 15293
= 15294 8
= 15293 1
+ 109 15273
+ 1 15297
+ 106 15279
+ 5 15299
= 15300 8
= 15299 1
+ 109 15272
+ 1 15303
+ 106 15278
+ 5 15305
= 15306 8
= 15305 1
+ 109 8002
+ 1 15309
+ 106 8015
+ 5 15311
= 15312 8
= 15311 1
+ 109 8001
+ 17 15315
+ 106 8014
+ 112 15317
= 15318 2792
= 15317 1
+ 109 8000
+ 17 15321
+ 106 8013
+ 112 15323
= 15324 2792
= 15323 1
+ 109 7999
+ 17 15327
+ 106 8012
+ 112 15329
= 15330 2792
= 15329 1
+ 109 7998
+ 17 15333
+ 106 8011
+ 112 15335
= 15336 2792
= 15335 1
+ 109 7997
+ 17 15339
+ 106 8010
+ 112 15341
= 15342 2792
= 15341 1
+ 109 7996
+ 17 15345
+ 106 8009
+ 112 15347
= 15348 2792
= 15347 1
+ 109 7995
+ 17 15351
+ 106 8008
+ 112 15353
= 15354 2792
= 15353 1
+ 109 7994
+ 17 15357
+ 106 8007
+ 112 15359
= 15360 2792
= 15359 1
+ 109 7993
+ 17 15363
+ 106 8006
+ 112 15365
= 15366 2792
= 15365 1
+ 109 6813
+ 17 15369
+ 106 6841
+ 112 15371
= 15372 2792
= 15371 1
+ 109 6812
+ 112 15375
+ 106 6840
+ 109 15377
= 15378 2796
= 15377 1
+ 109 6811
+ 112 15381
+ 106 6839
+ 109 15383
= 15384 2796
= 15383 1
+ 109 6810
+ 112 15387
+ 106 6838
+ 109 15389
= 15390 2796
= 15389 1
+ 109 6809
+ 112 15393
+ 106 6837
+ 109 15395
= 15396 2796
+ 106 2796
+ 109 3715
= 15398 15399
+ 103 8
+ 5 6989
= 15401 15402
all 15403
spec 34 109 441
spec 15404 112 15405
spec 15400 6782 15406
refl 15394
law 15408
subst 15397 15393 14521 15407 15409
spec 15400 6809 15406
subst 15392 15394 14522 15410 15411
refl 15388
law 15413
subst 15391 15387 14522 15412 15414
spec 15400 6810 15406
subst 15386 15388 14523 15415 15416
refl 15382
law 15418
subst 15385 15381 14523 15417 15419
spec 15400 6811 15406
subst 15380 15382 14524 15420 15421
refl 15376
law 15423
subst 15379 15375 14524 15422 15424
spec 15400 6812 15406
subst 15374 15376 14525 15425 15426
refl 15370
law 15428
subst 15373 15369 14525 15427 15429
+ 106 2792
+ 112 3715
= 15431 15432
spec 15404 17 15405
spec 15433 6813 15434
subst 15368 15370 14526 15430 15435
refl 15364
law 15437
subst 15367 15363 14526 15436 15438
spec 15433 7993 15434
subst 15362 15364 14527 15439 15440
refl 15358
law 15442
subst 15361 15357 14527 15441 15443
spec 15433 7994 15434
subst 15356 15358 14528 15444 15445
refl 15352
law 15447
subst 15355 15351 14528 15446 15448
spec 15433 7995 15434
subst 15350 15352 14529 15449 15450
refl 15346
law 15452
subst 15349 15345 14529 15451 15453
spec 15433 7996 15434
subst 15344 15346 14530 15454 15455
refl 15340
law 15457
subst 15343 15339 14530 15456 15458
spec 15433 7997 15434
subst 15338 15340 14531 15459 15460
refl 15334
law 15462
subst 15337 15333 14531 15461 15463
spec 15433 7998 15434
subst 15332 15334 14532 15464 15465
refl 15328
law 15467
subst 15331 15327 14532 15466 15468
spec 15433 7999 15434
subst 15326 15328 14533 15469 15470
refl 15322
law 15472
subst 15325 15321 14533 15471 15473
spec 15433 8000 15434
subst 15320 15322 14534 15474 15475
refl 15316
law 15477
subst 15319 15315 14534 15476 15478
spec 15433 8001 15434
subst 15314 15316 14535 15479 15480
refl 15310
law 15482
subst 15313 15309 14535 15481 15483
spec 15404 1 15405
spec 3717 8002 15485
subst 15308 15310 15209 15484 15486
refl 15304
law 15488
subst 15307 15303 15209 15487 15489
spec 3717 15272 15485
subst 15302 15304 15210 15490 15491
refl 15298
law 15493
subst 15301 15297 15210 15492 15494
spec 3717 15273 15485
subst 15296 15298 15211 15495 15496
refl 15292
law 15498
subst 15295 15291 15211 15497 15499
spec 3717 15274 15485
subst 15290 15292 15212 15500 15501
refl 15286
law 15503
subst 15289 15285 15212 15502 15504
spec 3717 15275 15485
subst 15284 15286 15213 15505 15506
+ 121 14583
+ 109 15508
+ 214 14614
+ 106 15510
= 15511 3715
= 15510 1
+ 121 14582
+ 1 15514
+ 214 14613
+ 5 15516
= 15517 8
= 15516 1
+ 121 14581
+ 1 15520
+ 214 14612
+ 5 15522
= 15523 8
= 15522 1
+ 121 14580
+ 1 15526
+ 214 14611
+ 5 15528
= 15529 8
= 15528 1
+ 121 14579
+ 1 15532
+ 214 14610
+ 5 15534
= 15535 8
= 15534 1
+ 121 14578
+ 1 15538
+ 214 14609
+ 5 15540
= 15541 8
= 15540 1
+ 121 14577
+ 17 15544
+ 214 14608
+ 112 15546
= 15547 2792
= 15546 1
+ 121 14576
+ 17 15550
+ 214 14607
+ 112 15552
= 15553 2792
= 15552 1
+ 121 14575
+ 17 15556
+ 214 14606
+ 112 15558
= 15559 2792
= 15558 1
+ 121 14574
+ 17 15562
+ 214 14605
+ 112 15564
= 15565 2792
= 15564 1
+ 121 14573
+ 17 15568
+ 214 14604
+ 112 15570
= 15571 2792
= 15570 1
+ 121 14572
+ 17 15574
+ 214 14603
+ 112 15576
= 15577 2792
= 15576 1
+ 121 14571
+ 17 15580
+ 214 14602
+ 112 15582
= 15583 2792
= 15582 1
+ 121 14570
+ 17 15586
+ 214 14601
+ 112 15588
= 15589 2792
= 15588 1
+ 121 14569
+ 17 15592
+ 214 14600
+ 112 15594
= 15595 2792
= 15594 1
+ 121 14568
+ 17 15598
+ 214 14599
+ 112 15600
= 15601 2792
= 15600 1
+ 121 14567
+ 112 15604
+ 214 14598
+ 109 15606
= 15607 2796
= 15606 1
+ 121 14566
+ 112 15610
+ 214 14597
+ 109 15612
= 15613 2796
= 15612 1
+ 121 14565
+ 112 15616
+ 214 14596
+ 109 15618
= 15619 2796
= 15618 1
+ 121 14564
+ 112 15622
+ 214 14595
+ 109 15624
= 15625 2796
spec 14026 6781 14027
refl 15623
law 15628
subst 15626 15622 6809 15627 15629
spec 14026 14564 14027
subst 15621 15623 6810 15630 15631
refl 15617
law 15633
subst 15620 15616 6810 15632 15634
spec 14026 14565 14027
subst 15615 15617 6811 15635 15636
refl 15611
law 15638
subst 15614 15610 6811 15637 15639
spec 14026 14566 14027
subst 15609 15611 6812 15640 15641
refl 15605
law 15643
subst 15608 15604 6812 15642 15644
spec 14026 14567 14027
subst 15603 15605 6813 15645 15646
refl 15599
law 15648
subst 15602 15598 6813 15647 15649
spec 9011 14568 9012
subst 15597 15599 7993 15650 15651
refl 15593
law 15653
subst 15596 15592 7993 15652 15654
spec 9011 14569 9012
subst 15591 15593 7994 15655 15656
refl 15587
law 15658
subst 15590 15586 7994 15657 15659
spec 9011 14570 9012
subst 15585 15587 7995 15660 15661
refl 15581
law 15663
subst 15584 15580 7995 15662 15664
spec 9011 14571 9012
subst 15579 15581 7996 15665 15666
refl 15575
law 15668
subst 15578 15574 7996 15667 15669
spec 9011 14572 9012
subst 15573 15575 7997 15670 15671
refl 15569
law 15673
subst 15572 15568 7997 15672 15674
spec 9011 14573 9012
subst 15567 15569 7998 15675 15676
refl 15563
law 15678
subst 15566 15562 7998 15677 15679
spec 9011 14574 9012
subst 15561 15563 7999 15680 15681
refl 15557
law 15683
subst 15560 15556 7999 15682 15684
spec 9011 14575 9012
subst 15555 15557 8000 15685 15686
refl 15551
law 15688
subst 15554 15550 8000 15687 15689
spec 9011 14576 9012
subst 15549 15551 8001 15690 15691
refl 15545
law 15693
subst 15548 15544 8001 15692 15694
spec 9011 14577 9012
subst 15543 15545 8002 15695 15696
refl 15539
law 15698
subst 15542 15538 8002 15697 15699
+ 214 8
+ 5 7016
= 15701 15702
spec 7023 1 7024
spec 15703 14578 15704
subst 15537 15539 15272 15700 15705
refl 15533
law 15707
subst 15536 15532 15272 15706 15708
spec 15703 14579 15704
subst 15531 15533 15273 15709 15710
refl 15527
law 15712
subst 15530 15526 15273 15711 15713
spec 15703 14580 15704
subst 15525 15527 15274 15714 15715
refl 15521
law 15717
subst 15524 15520 15274 15716 15718
spec 15703 14581 15704
subst 15519 15521 15275 15719 15720
refl 15515
law 15722
subst 15518 15514 15275 15721 15723
spec 15703 14582 15704
subst 15513 15515 15276 15724 15725
refl 15509
law 15727
subst 15512 15508 15276 15726 15728
+ 477 1
+ 106 7016
= 15730 15731
+ 103 5
+ 15733 1
= 15734 15401
all 15735
spec 23 109 441
spec 15736 121 15737
spec 15732 14583 15738
subst 15271 15509 15277 15729 15739
subst 15271 15277 15213 15507 15740
refl 15267
law 15742
subst 15270 15266 15213 15741 15743
+ 14585 1
+ 17 15730
= 15745 15746
spec 14354 125 14355
spec 15747 14583 15748
subst 15208 15267 15214 15744 15749
subst 15208 15214 15150 15265 15750
refl 15204
law 15752
subst 15207 15203 15150 15751 15753
+ 14586 1
+ 17 15745
= 15755 15756
spec 14354 14554 14355
spec 15757 14583 15758
subst 15145 15204 15151 15754 15759
subst 15145 15151 15087 15202 15760
refl 15141
law 15762
subst 15144 15140 15087 15761 15763
+ 14587 1
+ 17 15755
= 15765 15766
spec 14354 14555 14355
spec 15767 14583 15768
subst 15082 15141 15088 15764 15769
subst 15082 15088 15024 15139 15770
refl 15078
law 15772
subst 15081 15077 15024 15771 15773
+ 14588 1
+ 17 15765
= 15775 15776
spec 14354 14556 14355
spec 15777 14583 15778
subst 15019 15078 15025 15774 15779
subst 15019 15025 14961 15076 15780
refl 15015
law 15782
subst 15018 15014 14961 15781 15783
+ 14589 1
+ 17 15775
= 15785 15786
spec 14354 14557 14355
spec 15787 14583 15788
subst 14956 15015 14962 15784 15789
subst 14956 14962 14898 15013 15790
refl 14952
law 15792
subst 14955 14951 14898 15791 15793
+ 14590 1
+ 17 15785
= 15795 15796
spec 14354 14558 14355
spec 15797 14583 15798
subst 14893 14952 14899 15794 15799
subst 14893 14899 14835 14950 15800
refl 14889
law 15802
subst 14892 14888 14835 15801 15803
+ 14591 1
+ 17 15795
= 15805 15806
spec 14354 14559 14355
spec 15807 14583 15808
subst 14830 14889 14836 15804 15809
subst 14830 14836 14772 14887 15810
refl 14826
law 15812
subst 14829 14825 14772 15811 15813
+ 14592 1
+ 17 15805
= 15815 15816
spec 14354 14560 14355
spec 15817 14583 15818
subst 14767 14826 14773 15814 15819
subst 14767 14773 14709 14824 15820
refl 14763
law 15822
subst 14766 14762 14709 15821 15823
+ 14593 1
+ 17 15815
= 15825 15826
spec 14354 14561 14355
spec 15827 14583 15828
subst 14704 14763 14710 15824 15829
subst 14704 14710 14621 14761 15830
refl 14700
law 15832
subst 14703 14699 14621 15831 15833
+ 14594 1
+ 17 15825
= 15835 15836
spec 14354 14562 14355
spec 15837 14583 15838
subst 14616 14700 14622 15834 15839
subst 14616 14622 14550 14698 15840
+ 14563 137
+ 14594 2642
= 15843 15835
= 2642 1
+ 5722 6781
+ 5728 6835
= 15847 1
+ 5721 6781
+ 1 15849
+ 5727 6835
+ 5 15851
= 15852 8
= 15851 1
+ 5720 6781
+ 1 15855
+ 5726 6835
+ 5 15857
= 15858 8
= 15857 1
+ 5719 6781
+ 1 15861
+ 5725 6835
+ 5 15863
= 15864 8
= 15863 1
+ 5718 6781
+ 1 15867
+ 5724 6835
+ 5 15869
= 15870 8
= 15869 1
+ 4432 6781
+ 1 15873
+ 4445 6835
+ 5 15875
= 15876 8
= 15875 1
+ 4431 6781
+ 17 15879
+ 4444 6835
+ 112 15881
= 15882 2792
= 15881 1
+ 4430 6781
+ 17 15885
+ 4443 6835
+ 112 15887
= 15888 2792
= 15887 1
+ 4429 6781
+ 17 15891
+ 4442 6835
+ 112 15893
= 15894 2792
= 15893 1
+ 4428 6781
+ 17 15897
+ 4441 6835
+ 112 15899
= 15900 2792
= 15899 1
+ 4427 6781
+ 17 15903
+ 4440 6835
+ 112 15905
= 15906 2792
= 15905 1
+ 4426 6781
+ 17 15909
+ 4439 6835
+ 112 15911
= 15912 2792
= 15911 1
+ 4425 6781
+ 17 15915
+ 4438 6835
+ 112 15917
= 15918 2792
= 15917 1
+ 4424 6781
+ 17 15921
+ 4437 6835
+ 112 15923
= 15924 2792
= 15923 1
+ 4423 6781
+ 17 15927
+ 4436 6835
+ 112 15929
= 15930 2792
= 15929 1
+ 2695 6781
+ 17 15933
+ 2726 6835
+ 112 15935
= 15936 2792
= 15935 1
+ 2694 6781
+ 112 15939
+ 2725 6835
+ 109 15941
= 15942 2796
= 15941 1
+ 2693 6781
+ 112 15945
+ 2724 6835
+ 109 15947
= 15948 2796
= 15947 1
+ 2692 6781
+ 112 15951
+ 2723 6835
+ 109 15953
= 15954 2796
spec 4119 6781 4125
refl 15952
law 15957
subst 15955 15951 14565 15956 15958
spec 4134 6781 4135
subst 15950 15952 14566 15959 15960
refl 15946
law 15962
subst 15949 15945 14566 15961 15963
spec 4144 6781 4145
subst 15944 15946 14567 15964 15965
refl 15940
law 15967
subst 15943 15939 14567 15966 15968
spec 4154 6781 4155
subst 15938 15940 14568 15969 15970
refl 15934
law 15972
subst 15937 15933 14568 15971 15973
+ 4436 1
+ 112 4152
= 15975 15976
spec 4177 2695 4178
spec 15977 6781 15978
subst 15932 15934 14569 15974 15979
refl 15928
law 15981
subst 15931 15927 14569 15980 15982
+ 4437 1
+ 112 15975
= 15984 15985
spec 4177 4423 4178
spec 15986 6781 15987
subst 15926 15928 14570 15983 15988
refl 15922
law 15990
subst 15925 15921 14570 15989 15991
+ 4438 1
+ 112 15984
= 15993 15994
spec 4177 4424 4178
spec 15995 6781 15996
subst 15920 15922 14571 15992 15997
refl 15916
law 15999
subst 15919 15915 14571 15998 16000
+ 4439 1
+ 112 15993
= 16002 16003
spec 4177 4425 4178
spec 16004 6781 16005
subst 15914 15916 14572 16001 16006
refl 15910
law 16008
subst 15913 15909 14572 16007 16009
+ 4440 1
+ 112 16002
= 16011 16012
spec 4177 4426 4178
spec 16013 6781 16014
subst 15908 15910 14573 16010 16015
refl 15904
law 16017
subst 15907 15903 14573 16016 16018
+ 4441 1
+ 112 16011
= 16020 16021
spec 4177 4427 4178
spec 16022 6781 16023
subst 15902 15904 14574 16019 16024
refl 15898
law 16026
subst 15901 15897 14574 16025 16027
+ 4442 1
+ 112 16020
= 16029 16030
spec 4177 4428 4178
spec 16031 6781 16032
subst 15896 15898 14575 16028 16033
refl 15892
law 16035
subst 15895 15891 14575 16034 16036
+ 4443 1
+ 112 16029
= 16038 16039
spec 4177 4429 4178
spec 16040 6781 16041
subst 15890 15892 14576 16037 16042
refl 15886
law 16044
subst 15889 15885 14576 16043 16045
+ 4444 1
+ 112 16038
= 16047 16048
spec 4177 4430 4178
spec 16049 6781 16050
subst 15884 15886 14577 16046 16051
refl 15880
law 16053
subst 15883 15879 14577 16052 16054
+ 4445 1
+ 112 16047
= 16056 16057
spec 4177 4431 4178
spec 16058 6781 16059
subst 15878 15880 14578 16055 16060
refl 15874
law 16062
subst 15877 15873 14578 16061 16063
+ 5724 1
+ 5 16056
= 16065 16066
spec 22 4432 5826
spec 16067 6781 16068
subst 15872 15874 14579 16064 16069
refl 15868
law 16071
subst 15871 15867 14579 16070 16072
+ 5725 1
+ 5 16065
= 16074 16075
spec 22 5718 5826
spec 16076 6781 16077
subst 15866 15868 14580 16073 16078
refl 15862
law 16080
subst 15865 15861 14580 16079 16081
+ 5726 1
+ 5 16074
= 16083 16084
spec 22 5719 5826
spec 16085 6781 16086
subst 15860 15862 14581 16082 16087
refl 15856
law 16089
subst 15859 15855 14581 16088 16090
+ 5727 1
+ 5 16083
= 16092 16093
spec 22 5720 5826
spec 16094 6781 16095
subst 15854 15856 14582 16091 16096
refl 15850
law 16098
subst 15853 15849 14582 16097 16099
+ 5728 1
+ 5 16092
= 16101 16102
spec 22 5721 5826
spec 16103 6781 16104
subst 15848 15850 14583 16100 16105
+ 5722 136
+ 5728 215
= 16108 16101
= 215 1
= 215 2297
refl 136
law 16112
subst 16111 90 823 1746 16113
subst 16110 7853 6781 7918 16114
refl 16107
law 16116
subst 16109 136 6781 16115 16117
+ 1 215
= 2642 16119
= 2641 1
* 824 134
* 824 2640
= 16123 2213
refl 16122
law 16125
subst 16124 134 5713 6505 16126
= 2641 2662
refl 135
law 16129
subst 16128 91 824 1751 16130
subst 16121 16122 5831 16127 16131
subst 16121 5831 5722 6443 16132
refl 137
law 16134
subst 16120 135 5722 16133 16135
subst 15845 16107 15846 16118 16136
subst 15845 15846 14583 16106 16137
refl 15842
law 16139
subst 15844 137 14583 16138 16140
= 14551 14500
= 14513 1
+ 5 3993
+ 5 16144
+ 5 16145
+ 5 16146
+ 16147 121
+ 17 106
+ 17 16149
+ 17 16150
+ 17 16151
+ 17 16152
+ 17 16153
+ 17 16154
+ 17 16155
+ 17 16156
+ 17 16157
+ 16158 214
= 16159 1
+ 16146 121
+ 5 16161
+ 16157 214
+ 17 16163
= 16164 25
= 16163 1
+ 16145 121
+ 5 16167
+ 16156 214
+ 17 16169
= 16170 25
= 16169 1
+ 16144 121
+ 5 16173
+ 16155 214
+ 17 16175
= 16176 25
= 16175 1
+ 3993 121
+ 5 16179
+ 16154 214
+ 17 16181
= 16182 25
= 16181 1
+ 3992 121
+ 5 16185
+ 16153 214
+ 17 16187
= 16188 25
= 16187 1
+ 3991 121
+ 5 16191
+ 16152 214
+ 17 16193
= 16194 25
= 16193 1
+ 3990 121
+ 5 16197
+ 16151 214
+ 17 16199
= 16200 25
= 16199 1
+ 3989 121
+ 5 16203
+ 16150 214
+ 17 16205
= 16206 25
= 16205 1
+ 3988 121
+ 5 16209
+ 16149 214
+ 17 16211
= 16212 25
+ 16149 1
+ 17 3715
= 16214 16215
spec 14354 109 14355
spec 16216 121 16217
refl 16210
law 16219
subst 16213 16209 14554 16218 16220
+ 16150 1
+ 17 16214
= 16222 16223
spec 14354 3988 14355
spec 16224 121 16225
subst 16208 16210 14555 16221 16226
refl 16204
law 16228
subst 16207 16203 14555 16227 16229
+ 16151 1
+ 17 16222
= 16231 16232
spec 14354 3989 14355
spec 16233 121 16234
subst 16202 16204 14556 16230 16235
refl 16198
law 16237
subst 16201 16197 14556 16236 16238
+ 16152 1
+ 17 16231
= 16240 16241
spec 14354 3990 14355
spec 16242 121 16243
subst 16196 16198 14557 16239 16244
refl 16192
law 16246
subst 16195 16191 14557 16245 16247
+ 16153 1
+ 17 16240
= 16249 16250
spec 14354 3991 14355
spec 16251 121 16252
subst 16190 16192 14558 16248 16253
refl 16186
law 16255
subst 16189 16185 14558 16254 16256
+ 16154 1
+ 17 16249
= 16258 16259
spec 14354 3992 14355
spec 16260 121 16261
subst 16184 16186 14559 16257 16262
refl 16180
law 16264
subst 16183 16179 14559 16263 16265
+ 16155 1
+ 17 16258
= 16267 16268
spec 14354 3993 14355
spec 16269 121 16270
subst 16178 16180 14560 16266 16271
refl 16174
law 16273
subst 16177 16173 14560 16272 16274
+ 16156 1
+ 17 16267
= 16276 16277
spec 14354 16144 14355
spec 16278 121 16279
subst 16172 16174 14561 16275 16280
refl 16168
law 16282
subst 16171 16167 14561 16281 16283
+ 16157 1
+ 17 16276
= 16285 16286
spec 14354 16145 14355
spec 16287 121 16288
subst 16166 16168 14562 16284 16289
refl 16162
law 16291
subst 16165 16161 14562 16290 16292
+ 16158 1
+ 17 16285
= 16294 16295
spec 14354 16146 14355
spec 16296 121 16297
subst 16160 16162 14563 16293 16298
= 14513 7315
= 14512 1
+ 5 2744
+ 5 16302
+ 5 16303
+ 5 16304
+ 109 16305
+ 106 4411
= 16307 1
+ 109 16304
+ 5 16309
+ 106 4410
+ 17 16311
= 16312 25
= 16311 1
+ 109 16303
+ 5 16315
+ 106 4409
+ 17 16317
= 16318 25
= 16317 1
+ 109 16302
+ 5 16321
+ 106 4408
+ 17 16323
= 16324 25
= 16323 1
+ 5 4053
+ 106 4407
+ 17 16328
= 16329 25
= 16328 1
+ 106 4406
+ 17 16332
= 16333 25
= 16332 1
+ 106 4405
+ 17 16336
= 16337 25
= 16336 1
+ 106 4404
+ 17 16340
= 16341 25
= 16340 1
+ 106 4403
+ 17 16344
= 16345 25
= 16344 1
+ 106 17
+ 17 16348
= 16349 25
+ 1 106
= 3715 16351
spec 15 109 441
spec 16352 5 16353
refl 4083
law 16355
subst 16350 4082 3988 16354 16356
+ 106 25
= 16358 16215
spec 15404 5 15405
spec 16359 5 16360
subst 16347 4083 3989 16357 16361
refl 4078
law 16363
subst 16346 4077 3989 16362 16364
spec 16359 2740 16360
subst 16343 4078 3990 16365 16366
refl 4072
law 16368
subst 16342 4071 3990 16367 16369
spec 16359 2741 16360
subst 16339 4072 3991 16370 16371
refl 4066
law 16373
subst 16338 4065 3991 16372 16374
spec 16359 2742 16360
subst 16335 4066 3992 16375 16376
refl 4060
law 16378
subst 16334 4059 3992 16377 16379
spec 16359 2743 16360
subst 16331 4060 3993 16380 16381
refl 16327
law 16383
subst 16330 4053 3993 16382 16384
spec 16359 2744 16360
subst 16326 16327 16144 16385 16386
refl 16322
law 16388
subst 16325 16321 16144 16387 16389
spec 16359 16302 16360
subst 16320 16322 16145 16390 16391
refl 16316
law 16393
subst 16319 16315 16145 16392 16394
spec 16359 16303 16360
subst 16314 16316 16146 16395 16396
refl 16310
law 16398
subst 16313 16309 16146 16397 16399
spec 16359 16304 16360
subst 16308 16310 16147 16400 16401
= 14512 3715
= 115 1
* 829 5
= 5365 1
* 828 5
+ 2099 16407
= 5375 1
+ 5 16407
= 5379 25
= 5374 1
* 827 5
+ 2099 16413
= 5384 1
+ 5 16413
= 5388 25
= 5383 1
* 826 5
+ 2099 16419
= 5393 1
+ 5 16419
= 5397 25
= 5392 1
+ 2099 4298
= 5402 1
+ 5 4298
= 5406 25
= 5401 1
= 5411 1
= 5415 25
= 5410 1
= 5420 1
= 5424 25
= 5419 1
= 5429 1
= 5433 25
= 5428 1
= 5438 1
= 5442 25
= 5437 1
= 5446 1
= 5449 25
spec 53 5 441
refl 4332
law 16445
subst 16443 2099 5 16444 16446
+ 1 5354
= 5446 16448
refl 4329
law 16450
subst 16449 2099 5 16444 16451
subst 16442 4332 2740 16447 16452
spec 2162 5 2168
subst 16441 4329 2740 16453 16454
refl 4326
law 16456
subst 16440 4322 2740 16455 16457
+ 1 5437
= 5438 16459
refl 4323
law 16461
subst 16460 2099 5 16444 16462
subst 16439 4326 2741 16458 16463
spec 2183 5 2184
subst 16438 4323 2741 16464 16465
refl 4319
law 16467
subst 16437 4315 2741 16466 16468
+ 1 5428
= 5429 16470
refl 4316
law 16472
subst 16471 2099 5 16444 16473
subst 16436 4319 2742 16469 16474
spec 2199 5 2200
subst 16435 4316 2742 16475 16476
refl 4312
law 16478
subst 16434 4308 2742 16477 16479
+ 1 5419
= 5420 16481
refl 4309
law 16483
subst 16482 2099 5 16444 16484
subst 16433 4312 2743 16480 16485
spec 2215 5 2216
subst 16432 4309 2743 16486 16487
refl 4305
law 16489
subst 16431 4301 2743 16488 16490
+ 1 5410
= 5411 16492
refl 4302
law 16494
subst 16493 2099 5 16444 16495
subst 16430 4305 2744 16491 16496
spec 4388 5 4389
subst 16429 4302 2744 16497 16498
refl 16427
law 16500
subst 16428 4298 2744 16499 16501
+ 1 5401
= 5402 16503
refl 16425
law 16505
subst 16504 2099 5 16444 16506
subst 16426 16427 16302 16502 16507
spec 5519 5 5520
subst 16424 16425 16302 16508 16509
refl 16422
law 16511
subst 16423 16419 16302 16510 16512
+ 1 5392
= 5393 16514
refl 16420
law 16516
subst 16515 2099 5 16444 16517
subst 16421 16422 16303 16513 16518
spec 5534 5 5535
subst 16418 16420 16303 16519 16520
refl 16416
law 16522
subst 16417 16413 16303 16521 16523
+ 1 5383
= 5384 16525
refl 16414
law 16527
subst 16526 2099 5 16444 16528
subst 16415 16416 16304 16524 16529
spec 5549 5 5550
subst 16412 16414 16304 16530 16531
refl 16410
law 16533
subst 16411 16407 16304 16532 16534
+ 1 5374
= 5375 16536
refl 16408
law 16538
subst 16537 2099 5 16444 16539
subst 16409 16410 16305 16535 16540
spec 5564 5 5565
subst 16406 16408 16305 16541 16542
* 1 17
= 115 16544
refl 117
law 16546
subst 16545 99 829 1776 16547
subst 16404 16405 16305 16543 16548
refl 14494
law 16550
subst 16403 117 16305 16549 16551
subst 16301 16306 16147 16402 16552
refl 14495
law 16554
subst 16300 14494 16147 16553 16555
subst 16143 16148 14563 16299 16556
refl 14497
law 16558
subst 16142 14495 14563 16557 16559
subst 14553 15842 14584 16141 16560
subst 14553 14584 14550 15841 16561
subst 14552 14497 14550 16562 16559
+ 17 5060
+ 17 16564
+ 17 16565
+ 17 16566
+ 17 16567
+ 17 16568
+ 17 16569
+ 17 16570
+ 17 16571
+ 17 16572
+ 5 16573
+ 5 16574
+ 5 16575
+ 5 16576
+ 5 16577
+ 5 16578
+ 5 16579
+ 5 16580
+ 5 16581
+ 5 16582
+ 1 16583
+ 1 16584
+ 1 16585
+ 1 16586
+ 1 16587
+ 16588 6782
+ 109 106
+ 109 16590
+ 109 16591
+ 109 16592
+ 109 16593
+ 112 16594
+ 112 16595
+ 112 16596
+ 112 16597
+ 112 16598
+ 112 16599
+ 112 16600
+ 112 16601
+ 112 16602
+ 112 16603
+ 17 16604
+ 17 16605
+ 17 16606
+ 17 16607
+ 17 16608
+ 17 16609
+ 17 16610
+ 17 16611
+ 17 16612
+ 17 16613
+ 5 16614
+ 5 16615
+ 5 16616
+ 5 16617
+ 5 16618
+ 16619 6836
= 16620 1
+ 16587 6782
+ 1 16622
+ 16618 6836
+ 5 16624
= 16625 8
= 16624 1
+ 16586 6782
+ 1 16628
+ 16617 6836
+ 5 16630
= 16631 8
= 16630 1
+ 16585 6782
+ 1 16634
+ 16616 6836
+ 5 16636
= 16637 8
= 16636 1
+ 16584 6782
+ 1 16640
+ 16615 6836
+ 5 16642
= 16643 8
= 16642 1
+ 16583 6782
+ 1 16646
+ 16614 6836
+ 5 16648
= 16649 8
= 16648 1
+ 16582 6782
+ 5 16652
+ 16613 6836
+ 17 16654
= 16655 25
= 16654 1
+ 16581 6782
+ 5 16658
+ 16612 6836
+ 17 16660
= 16661 25
= 16660 1
+ 16580 6782
+ 5 16664
+ 16611 6836
+ 17 16666
= 16667 25
= 16666 1
+ 16579 6782
+ 5 16670
+ 16610 6836
+ 17 16672
= 16673 25
= 16672 1
+ 16578 6782
+ 5 16676
+ 16609 6836
+ 17 16678
= 16679 25
= 16678 1
+ 16577 6782
+ 5 16682
+ 16608 6836
+ 17 16684
= 16685 25
= 16684 1
+ 16576 6782
+ 5 16688
+ 16607 6836
+ 17 16690
= 16691 25
= 16690 1
+ 16575 6782
+ 5 16694
+ 16606 6836
+ 17 16696
= 16697 25
= 16696 1
+ 16574 6782
+ 5 16700
+ 16605 6836
+ 17 16702
= 16703 25
= 16702 1
+ 16573 6782
+ 5 16706
+ 16604 6836
+ 17 16708
= 16709 25
= 16708 1
+ 16572 6782
+ 17 16712
+ 16603 6836
+ 112 16714
= 16715 2792
= 16714 1
+ 16571 6782
+ 17 16718
+ 16602 6836
+ 112 16720
= 16721 2792
= 16720 1
+ 16570 6782
+ 17 16724
+ 16601 6836
+ 112 16726
= 16727 2792
= 16726 1
+ 16569 6782
+ 17 16730
+ 16600 6836
+ 112 16732
= 16733 2792
= 16732 1
+ 16568 6782
+ 17 16736
+ 16599 6836
+ 112 16738
= 16739 2792
= 16738 1
+ 16567 6782
+ 17 16742
+ 16598 6836
+ 112 16744
= 16745 2792
= 16744 1
+ 16566 6782
+ 17 16748
+ 16597 6836
+ 112 16750
= 16751 2792
= 16750 1
+ 16565 6782
+ 17 16754
+ 16596 6836
+ 112 16756
= 16757 2792
= 16756 1
+ 16564 6782
+ 17 16760
+ 16595 6836
+ 112 16762
= 16763 2792
= 16762 1
+ 5060 6782
+ 17 16766
+ 16594 6836
+ 112 16768
= 16769 2792
= 16768 1
+ 5059 6782
+ 112 16772
+ 16593 6836
+ 109 16774
= 16775 2796
= 16774 1
+ 5058 6782
+ 112 16778
+ 16592 6836
+ 109 16780
= 16781 2796
= 16780 1
+ 5057 6782
+ 112 16784
+ 16591 6836
+ 109 16786
= 16787 2796
= 16786 1
+ 5056 6782
+ 112 16790
+ 16590 6836
+ 109 16792
= 16793 2796
+ 16590 1
= 16795 15399
spec 4123 109 4124
spec 16796 6782 16797
refl 16791
law 16799
subst 16794 16790 14521 16798 16800
+ 16591 1
+ 109 16795
= 16802 16803
spec 4123 5056 4124
spec 16804 6782 16805
subst 16789 16791 14522 16801 16806
refl 16785
law 16808
subst 16788 16784 14522 16807 16809
+ 16592 1
+ 109 16802
= 16811 16812
spec 4123 5057 4124
spec 16813 6782 16814
subst 16783 16785 14523 16810 16815
refl 16779
law 16817
subst 16782 16778 14523 16816 16818
+ 16593 1
+ 109 16811
= 16820 16821
spec 4123 5058 4124
spec 16822 6782 16823
subst 16777 16779 14524 16819 16824
refl 16773
law 16826
subst 16776 16772 14524 16825 16827
+ 16594 1
+ 109 16820
= 16829 16830
spec 4123 5059 4124
spec 16831 6782 16832
subst 16771 16773 14525 16828 16833
refl 16767
law 16835
subst 16770 16766 14525 16834 16836
+ 16595 1
+ 112 16829
= 16838 16839
spec 4177 5060 4178
spec 16840 6782 16841
subst 16765 16767 14526 16837 16842
refl 16761
law 16844
subst 16764 16760 14526 16843 16845
+ 16596 1
+ 112 16838
= 16847 16848
spec 4177 16564 4178
spec 16849 6782 16850
subst 16759 16761 14527 16846 16851
refl 16755
law 16853
subst 16758 16754 14527 16852 16854
+ 16597 1
+ 112 16847
= 16856 16857
spec 4177 16565 4178
spec 16858 6782 16859
subst 16753 16755 14528 16855 16860
refl 16749
law 16862
subst 16752 16748 14528 16861 16863
+ 16598 1
+ 112 16856
= 16865 16866
spec 4177 16566 4178
spec 16867 6782 16868
subst 16747 16749 14529 16864 16869
refl 16743
law 16871
subst 16746 16742 14529 16870 16872
+ 16599 1
+ 112 16865
= 16874 16875
spec 4177 16567 4178
spec 16876 6782 16877
subst 16741 16743 14530 16873 16878
refl 16737
law 16880
subst 16740 16736 14530 16879 16881
+ 16600 1
+ 112 16874
= 16883 16884
spec 4177 16568 4178
spec 16885 6782 16886
subst 16735 16737 14531 16882 16887
refl 16731
law 16889
subst 16734 16730 14531 16888 16890
+ 16601 1
+ 112 16883
= 16892 16893
spec 4177 16569 4178
spec 16894 6782 16895
subst 16729 16731 14532 16891 16896
refl 16725
law 16898
subst 16728 16724 14532 16897 16899
+ 16602 1
+ 112 16892
= 16901 16902
spec 4177 16570 4178
spec 16903 6782 16904
subst 16723 16725 14533 16900 16905
refl 16719
law 16907
subst 16722 16718 14533 16906 16908
+ 16603 1
+ 112 16901
= 16910 16911
spec 4177 16571 4178
spec 16912 6782 16913
subst 16717 16719 14534 16909 16914
refl 16713
law 16916
subst 16716 16712 14534 16915 16917
+ 16604 1
+ 112 16910
= 16919 16920
spec 4177 16572 4178
spec 16921 6782 16922
subst 16711 16713 14535 16918 16923
refl 16707
law 16925
subst 16710 16706 14535 16924 16926
+ 16605 1
+ 17 16919
= 16928 16929
spec 14354 16573 14355
spec 16930 6782 16931
subst 16705 16707 14536 16927 16932
refl 16701
law 16934
subst 16704 16700 14536 16933 16935
+ 16606 1
+ 17 16928
= 16937 16938
spec 14354 16574 14355
spec 16939 6782 16940
subst 16699 16701 14537 16936 16941
refl 16695
law 16943
subst 16698 16694 14537 16942 16944
+ 16607 1
+ 17 16937
= 16946 16947
spec 14354 16575 14355
spec 16948 6782 16949
subst 16693 16695 14538 16945 16950
refl 16689
law 16952
subst 16692 16688 14538 16951 16953
+ 16608 1
+ 17 16946
= 16955 16956
spec 14354 16576 14355
spec 16957 6782 16958
subst 16687 16689 14539 16954 16959
refl 16683
law 16961
subst 16686 16682 14539 16960 16962
+ 16609 1
+ 17 16955
= 16964 16965
spec 14354 16577 14355
spec 16966 6782 16967
subst 16681 16683 14540 16963 16968
refl 16677
law 16970
subst 16680 16676 14540 16969 16971
+ 16610 1
+ 17 16964
= 16973 16974
spec 14354 16578 14355
spec 16975 6782 16976
subst 16675 16677 14541 16972 16977
refl 16671
law 16979
subst 16674 16670 14541 16978 16980
+ 16611 1
+ 17 16973
= 16982 16983
spec 14354 16579 14355
spec 16984 6782 16985
subst 16669 16671 14542 16981 16986
refl 16665
law 16988
subst 16668 16664 14542 16987 16989
+ 16612 1
+ 17 16982
= 16991 16992
spec 14354 16580 14355
spec 16993 6782 16994
subst 16663 16665 14543 16990 16995
refl 16659
law 16997
subst 16662 16658 14543 16996 16998
+ 16613 1
+ 17 16991
= 17000 17001
spec 14354 16581 14355
spec 17002 6782 17003
subst 16657 16659 14544 16999 17004
refl 16653
law 17006
subst 16656 16652 14544 17005 17007
+ 16614 1
+ 17 17000
= 17009 17010
spec 14354 16582 14355
spec 17011 6782 17012
subst 16651 16653 14545 17008 17013
refl 16647
law 17015
subst 16650 16646 14545 17014 17016
+ 16615 1
+ 5 17009
= 17018 17019
spec 22 16583 5826
spec 17020 6782 17021
subst 16645 16647 14546 17017 17022
refl 16641
law 17024
subst 16644 16640 14546 17023 17025
+ 16616 1
+ 5 17018
= 17027 17028
spec 22 16584 5826
spec 17029 6782 17030
subst 16639 16641 14547 17026 17031
refl 16635
law 17033
subst 16638 16634 14547 17032 17034
+ 16617 1
+ 5 17027
= 17036 17037
spec 22 16585 5826
spec 17038 6782 17039
subst 16633 16635 14548 17035 17040
refl 16629
law 17042
subst 16632 16628 14548 17041 17043
+ 16618 1
+ 5 17036
= 17045 17046
spec 22 16586 5826
spec 17047 6782 17048
subst 16627 16629 14549 17044 17049
refl 16623
law 17051
subst 16626 16622 14549 17050 17052
+ 16619 1
+ 5 17045
= 17054 17055
spec 22 16587 5826
spec 17056 6782 17057
subst 16621 16623 14550 17053 17058
+ 16588 122
+ 16619 474
= 17061 17054
refl 17060
law 17063
subst 17062 122 6782 7934 17064
= 14518 7938
= 14517 1
+ 16583 2720
+ 16614 2743
= 17069 1
+ 1 16582
+ 1 17071
+ 1 17072
+ 1 17073
+ 1 17074
+ 5 17075
+ 5 16613
+ 5 17077
+ 5 17078
+ 5 17079
+ 5 17080
+ 17 17081
= 17082 1
+ 5 17074
+ 1 17084
+ 17 17080
+ 5 17086
= 17087 8
= 17086 1
+ 5 17073
+ 1 17090
+ 17 17079
+ 5 17092
= 17093 8
= 17092 1
+ 5 17072
+ 1 17096
+ 17 17078
+ 5 17098
= 17099 8
= 17098 1
+ 5 17071
+ 1 17102
+ 17 17077
+ 5 17104
= 17105 8
spec 32 16582 14344
refl 17103
law 17108
subst 17106 17102 16584 17107 17109
spec 32 17071 14344
subst 17101 17103 16585 17110 17111
refl 17097
law 17113
subst 17100 17096 16585 17112 17114
spec 32 17072 14344
subst 17095 17097 16586 17115 17116
refl 17091
law 17118
subst 17094 17090 16586 17117 17119
spec 32 17073 14344
subst 17089 17091 16587 17120 17121
refl 17085
law 17123
subst 17088 17084 16587 17122 17124
spec 32 17074 14344
subst 17083 17085 16588 17125 17126
+ 16582 2720
+ 5 17128
+ 16613 2743
+ 17 17130
= 17131 25
= 17130 1
+ 1 16581
+ 1 17134
+ 1 17135
+ 1 17136
+ 1 17137
+ 5 17138
+ 5 16612
+ 5 17140
+ 5 17141
+ 5 17142
+ 5 17143
+ 17 17144
= 17145 1
+ 5 17137
+ 1 17147
+ 17 17143
+ 5 17149
= 17150 8
= 17149 1
+ 5 17136
+ 1 17153
+ 17 17142
+ 5 17155
= 17156 8
= 17155 1
+ 5 17135
+ 1 17159
+ 17 17141
+ 5 17161
= 17162 8
= 17161 1
+ 5 17134
+ 1 17165
+ 17 17140
+ 5 17167
= 17168 8
spec 32 16581 14344
refl 17166
law 17171
subst 17169 17165 17071 17170 17172
spec 32 17134 14344
subst 17164 17166 17072 17173 17174
refl 17160
law 17176
subst 17163 17159 17072 17175 17177
spec 32 17135 14344
subst 17158 17160 17073 17178 17179
refl 17154
law 17181
subst 17157 17153 17073 17180 17182
spec 32 17136 14344
subst 17152 17154 17074 17183 17184
refl 17148
law 17186
subst 17151 17147 17074 17185 17187
spec 32 17137 14344
subst 17146 17148 17075 17188 17189
+ 16581 2720
+ 5 17191
+ 16612 2743
+ 17 17193
= 17194 25
= 17193 1
+ 1 16580
+ 1 17197
+ 1 17198
+ 1 17199
+ 1 17200
+ 5 17201
+ 5 16611
+ 5 17203
+ 5 17204
+ 5 17205
+ 5 17206
+ 17 17207
= 17208 1
+ 5 17200
+ 1 17210
+ 17 17206
+ 5 17212
= 17213 8
= 17212 1
+ 5 17199
+ 1 17216
+ 17 17205
+ 5 17218
= 17219 8
= 17218 1
+ 5 17198
+ 1 17222
+ 17 17204
+ 5 17224
= 17225 8
= 17224 1
+ 5 17197
+ 1 17228
+ 17 17203
+ 5 17230
= 17231 8
spec 32 16580 14344
refl 17229
law 17234
subst 17232 17228 17134 17233 17235
spec 32 17197 14344
subst 17227 17229 17135 17236 17237
refl 17223
law 17239
subst 17226 17222 17135 17238 17240
spec 32 17198 14344
subst 17221 17223 17136 17241 17242
refl 17217
law 17244
subst 17220 17216 17136 17243 17245
spec 32 17199 14344
subst 17215 17217 17137 17246 17247
refl 17211
law 17249
subst 17214 17210 17137 17248 17250
spec 32 17200 14344
subst 17209 17211 17138 17251 17252
+ 16580 2720
+ 5 17254
+ 16611 2743
+ 17 17256
= 17257 25
= 17256 1
+ 1 16579
+ 1 17260
+ 1 17261
+ 1 17262
+ 1 17263
+ 5 17264
+ 5 16610
+ 5 17266
+ 5 17267
+ 5 17268
+ 5 17269
+ 17 17270
= 17271 1
+ 5 17263
+ 1 17273
+ 17 17269
+ 5 17275
= 17276 8
= 17275 1
+ 5 17262
+ 1 17279
+ 17 17268
+ 5 17281
= 17282 8
= 17281 1
+ 5 17261
+ 1 17285
+ 17 17267
+ 5 17287
= 17288 8
= 17287 1
+ 5 17260
+ 1 17291
+ 17 17266
+ 5 17293
= 17294 8
spec 32 16579 14344
refl 17292
law 17297
subst 17295 17291 17197 17296 17298
spec 32 17260 14344
subst 17290 17292 17198 17299 17300
refl 17286
law 17302
subst 17289 17285 17198 17301 17303
spec 32 17261 14344
subst 17284 17286 17199 17304 17305
refl 17280
law 17307
subst 17283 17279 17199 17306 17308
spec 32 17262 14344
subst 17278 17280 17200 17309 17310
refl 17274
law 17312
subst 17277 17273 17200 17311 17313
spec 32 17263 14344
subst 17272 17274 17201 17314 17315
+ 16579 2720
+ 5 17317
+ 16610 2743
+ 17 17319
= 17320 25
= 17319 1
+ 1 16578
+ 1 17323
+ 1 17324
+ 1 17325
+ 1 17326
+ 5 17327
+ 5 16609
+ 5 17329
+ 5 17330
+ 5 17331
+ 5 17332
+ 17 17333
= 17334 1
+ 5 17326
+ 1 17336
+ 17 17332
+ 5 17338
= 17339 8
= 17338 1
+ 5 17325
+ 1 17342
+ 17 17331
+ 5 17344
= 17345 8
= 17344 1
+ 5 17324
+ 1 17348
+ 17 17330
+ 5 17350
= 17351 8
= 17350 1
+ 5 17323
+ 1 17354
+ 17 17329
+ 5 17356
= 17357 8
spec 32 16578 14344
refl 17355
law 17360
subst 17358 17354 17260 17359 17361
spec 32 17323 14344
subst 17353 17355 17261 17362 17363
refl 17349
law 17365
subst 17352 17348 17261 17364 17366
spec 32 17324 14344
subst 17347 17349 17262 17367 17368
refl 17343
law 17370
subst 17346 17342 17262 17369 17371
spec 32 17325 14344
subst 17341 17343 17263 17372 17373
refl 17337
law 17375
subst 17340 17336 17263 17374 17376
spec 32 17326 14344
subst 17335 17337 17264 17377 17378
+ 16578 2720
+ 5 17380
+ 16609 2743
+ 17 17382
= 17383 25
= 17382 1
+ 1 16577
+ 1 17386
+ 1 17387
+ 1 17388
+ 1 17389
+ 5 17390
+ 5 16608
+ 5 17392
+ 5 17393
+ 5 17394
+ 5 17395
+ 17 17396
= 17397 1
+ 5 17389
+ 1 17399
+ 17 17395
+ 5 17401
= 17402 8
= 17401 1
+ 5 17388
+ 1 17405
+ 17 17394
+ 5 17407
= 17408 8
= 17407 1
+ 5 17387
+ 1 17411
+ 17 17393
+ 5 17413
= 17414 8
= 17413 1
+ 5 17386
+ 1 17417
+ 17 17392
+ 5 17419
= 17420 8
spec 32 16577 14344
refl 17418
law 17423
subst 17421 17417 17323 17422 17424
spec 32 17386 14344
subst 17416 17418 17324 17425 17426
refl 17412
law 17428
subst 17415 17411 17324 17427 17429
spec 32 17387 14344
subst 17410 17412 17325 17430 17431
refl 17406
law 17433
subst 17409 17405 17325 17432 17434
spec 32 17388 14344
subst 17404 17406 17326 17435 17436
refl 17400
law 17438
subst 17403 17399 17326 17437 17439
spec 32 17389 14344
subst 17398 17400 17327 17440 17441
+ 16577 2720
+ 5 17443
+ 16608 2743
+ 17 17445
= 17446 25
= 17445 1
+ 1 16576
+ 1 17449
+ 1 17450
+ 1 17451
+ 1 17452
+ 5 17453
+ 5 16607
+ 5 17455
+ 5 17456
+ 5 17457
+ 5 17458
+ 17 17459
= 17460 1
+ 5 17452
+ 1 17462
+ 17 17458
+ 5 17464
= 17465 8
= 17464 1
+ 5 17451
+ 1 17468
+ 17 17457
+ 5 17470
= 17471 8
= 17470 1
+ 5 17450
+ 1 17474
+ 17 17456
+ 5 17476
= 17477 8
= 17476 1
+ 5 17449
+ 1 17480
+ 17 17455
+ 5 17482
= 17483 8
spec 32 16576 14344
refl 17481
law 17486
subst 17484 17480 17386 17485 17487
spec 32 17449 14344
subst 17479 17481 17387 17488 17489
refl 17475
law 17491
subst 17478 17474 17387 17490 17492
spec 32 17450 14344
subst 17473 17475 17388 17493 17494
refl 17469
law 17496
subst 17472 17468 17388 17495 17497
spec 32 17451 14344
subst 17467 17469 17389 17498 17499
refl 17463
law 17501
subst 17466 17462 17389 17500 17502
spec 32 17452 14344
subst 17461 17463 17390 17503 17504
+ 16576 2720
+ 5 17506
+ 16607 2743
+ 17 17508
= 17509 25
= 17508 1
+ 1 16575
+ 1 17512
+ 1 17513
+ 1 17514
+ 1 17515
+ 5 17516
+ 5 16606
+ 5 17518
+ 5 17519
+ 5 17520
+ 5 17521
+ 17 17522
= 17523 1
+ 5 17515
+ 1 17525
+ 17 17521
+ 5 17527
= 17528 8
= 17527 1
+ 5 17514
+ 1 17531
+ 17 17520
+ 5 17533
= 17534 8
= 17533 1
+ 5 17513
+ 1 17537
+ 17 17519
+ 5 17539
= 17540 8
= 17539 1
+ 5 17512
+ 1 17543
+ 17 17518
+ 5 17545
= 17546 8
spec 32 16575 14344
refl 17544
law 17549
subst 17547 17543 17449 17548 17550
spec 32 17512 14344
subst 17542 17544 17450 17551 17552
refl 17538
law 17554
subst 17541 17537 17450 17553 17555
spec 32 17513 14344
subst 17536 17538 17451 17556 17557
refl 17532
law 17559
subst 17535 17531 17451 17558 17560
spec 32 17514 14344
subst 17530 17532 17452 17561 17562
refl 17526
law 17564
subst 17529 17525 17452 17563 17565
spec 32 17515 14344
subst 17524 17526 17453 17566 17567
+ 16575 2720
+ 5 17569
+ 16606 2743
+ 17 17571
= 17572 25
= 17571 1
+ 1 16574
+ 1 17575
+ 1 17576
+ 1 17577
+ 1 17578
+ 5 17579
+ 5 16605
+ 5 17581
+ 5 17582
+ 5 17583
+ 5 17584
+ 17 17585
= 17586 1
+ 5 17578
+ 1 17588
+ 17 17584
+ 5 17590
= 17591 8
= 17590 1
+ 5 17577
+ 1 17594
+ 17 17583
+ 5 17596
= 17597 8
= 17596 1
+ 5 17576
+ 1 17600
+ 17 17582
+ 5 17602
= 17603 8
= 17602 1
+ 5 17575
+ 1 17606
+ 17 17581
+ 5 17608
= 17609 8
spec 32 16574 14344
refl 17607
law 17612
subst 17610 17606 17512 17611 17613
spec 32 17575 14344
subst 17605 17607 17513 17614 17615
refl 17601
law 17617
subst 17604 17600 17513 17616 17618
spec 32 17576 14344
subst 17599 17601 17514 17619 17620
refl 17595
law 17622
subst 17598 17594 17514 17621 17623
spec 32 17577 14344
subst 17593 17595 17515 17624 17625
refl 17589
law 17627
subst 17592 17588 17515 17626 17628
spec 32 17578 14344
subst 17587 17589 17516 17629 17630
+ 16574 2720
+ 5 17632
+ 16605 2743
+ 17 17634
= 17635 25
= 17634 1
+ 1 16573
+ 1 17638
+ 1 17639
+ 1 17640
+ 1 17641
+ 5 17642
+ 5 16604
+ 5 17644
+ 5 17645
+ 5 17646
+ 5 17647
+ 17 17648
= 17649 1
+ 5 17641
+ 1 17651
+ 17 17647
+ 5 17653
= 17654 8
= 17653 1
+ 5 17640
+ 1 17657
+ 17 17646
+ 5 17659
= 17660 8
= 17659 1
+ 5 17639
+ 1 17663
+ 17 17645
+ 5 17665
= 17666 8
= 17665 1
+ 5 17638
+ 1 17669
+ 17 17644
+ 5 17671
= 17672 8
spec 32 16573 14344
refl 17670
law 17675
subst 17673 17669 17575 17674 17676
spec 32 17638 14344
subst 17668 17670 17576 17677 17678
refl 17664
law 17680
subst 17667 17663 17576 17679 17681
spec 32 17639 14344
subst 17662 17664 17577 17682 17683
refl 17658
law 17685
subst 17661 17657 17577 17684 17686
spec 32 17640 14344
subst 17656 17658 17578 17687 17688
refl 17652
law 17690
subst 17655 17651 17578 17689 17691
spec 32 17641 14344
subst 17650 17652 17579 17692 17693
+ 16573 2720
+ 5 17695
+ 16604 2743
+ 17 17697
= 17698 25
= 17697 1
+ 1 16572
+ 1 17701
+ 1 17702
+ 1 17703
+ 1 17704
+ 17 17705
+ 5 16603
+ 5 17707
+ 5 17708
+ 5 17709
+ 5 17710
+ 112 17711
= 17712 1
+ 17 17704
+ 1 17714
+ 112 17710
+ 5 17716
= 17717 8
= 17716 1
+ 17 17703
+ 1 17720
+ 112 17709
+ 5 17722
= 17723 8
= 17722 1
+ 17 17702
+ 1 17726
+ 112 17708
+ 5 17728
= 17729 8
= 17728 1
+ 17 17701
+ 1 17732
+ 112 17707
+ 5 17734
= 17735 8
spec 2794 16572 2801
refl 17733
law 17738
subst 17736 17732 17638 17737 17739
spec 2794 17701 2801
subst 17731 17733 17639 17740 17741
refl 17727
law 17743
subst 17730 17726 17639 17742 17744
spec 2794 17702 2801
subst 17725 17727 17640 17745 17746
refl 17721
law 17748
subst 17724 17720 17640 17747 17749
spec 2794 17703 2801
subst 17719 17721 17641 17750 17751
refl 17715
law 17753
subst 17718 17714 17641 17752 17754
spec 2794 17704 2801
subst 17713 17715 17642 17755 17756
+ 16572 2720
+ 17 17758
+ 16603 2743
+ 112 17760
= 17761 2792
= 17760 1
+ 1 16571
+ 1 17764
+ 1 17765
+ 1 17766
+ 1 17767
+ 17 17768
+ 5 16602
+ 5 17770
+ 5 17771
+ 5 17772
+ 5 17773
+ 112 17774
= 17775 1
+ 17 17767
+ 1 17777
+ 112 17773
+ 5 17779
= 17780 8
= 17779 1
+ 17 17766
+ 1 17783
+ 112 17772
+ 5 17785
= 17786 8
= 17785 1
+ 17 17765
+ 1 17789
+ 112 17771
+ 5 17791
= 17792 8
= 17791 1
+ 17 17764
+ 1 17795
+ 112 17770
+ 5 17797
= 17798 8
spec 2794 16571 2801
refl 17796
law 17801
subst 17799 17795 17701 17800 17802
spec 2794 17764 2801
subst 17794 17796 17702 17803 17804
refl 17790
law 17806
subst 17793 17789 17702 17805 17807
spec 2794 17765 2801
subst 17788 17790 17703 17808 17809
refl 17784
law 17811
subst 17787 17783 17703 17810 17812
spec 2794 17766 2801
subst 17782 17784 17704 17813 17814
refl 17778
law 17816
subst 17781 17777 17704 17815 17817
spec 2794 17767 2801
subst 17776 17778 17705 17818 17819
+ 16571 2720
+ 17 17821
+ 16602 2743
+ 112 17823
= 17824 2792
= 17823 1
+ 1 16570
+ 1 17827
+ 1 17828
+ 1 17829
+ 1 17830
+ 17 17831
+ 5 16601
+ 5 17833
+ 5 17834
+ 5 17835
+ 5 17836
+ 112 17837
= 17838 1
+ 17 17830
+ 1 17840
+ 112 17836
+ 5 17842
= 17843 8
= 17842 1
+ 17 17829
+ 1 17846
+ 112 17835
+ 5 17848
= 17849 8
= 17848 1
+ 17 17828
+ 1 17852
+ 112 17834
+ 5 17854
= 17855 8
= 17854 1
+ 17 17827
+ 1 17858
+ 112 17833
+ 5 17860
= 17861 8
spec 2794 16570 2801
refl 17859
law 17864
subst 17862 17858 17764 17863 17865
spec 2794 17827 2801
subst 17857 17859 17765 17866 17867
refl 17853
law 17869
subst 17856 17852 17765 17868 17870
spec 2794 17828 2801
subst 17851 17853 17766 17871 17872
refl 17847
law 17874
subst 17850 17846 17766 17873 17875
spec 2794 17829 2801
subst 17845 17847 17767 17876 17877
refl 17841
law 17879
subst 17844 17840 17767 17878 17880
spec 2794 17830 2801
subst 17839 17841 17768 17881 17882
+ 16570 2720
+ 17 17884
+ 16601 2743
+ 112 17886
= 17887 2792
= 17886 1
+ 1 16569
+ 1 17890
+ 1 17891
+ 1 17892
+ 1 17893
+ 17 17894
+ 5 16600
+ 5 17896
+ 5 17897
+ 5 17898
+ 5 17899
+ 112 17900
= 17901 1
+ 17 17893
+ 1 17903
+ 112 17899
+ 5 17905
= 17906 8
= 17905 1
+ 17 17892
+ 1 17909
+ 112 17898
+ 5 17911
= 17912 8
= 17911 1
+ 17 17891
+ 1 17915
+ 112 17897
+ 5 17917
= 17918 8
= 17917 1
+ 17 17890
+ 1 17921
+ 112 17896
+ 5 17923
= 17924 8
spec 2794 16569 2801
refl 17922
law 17927
subst 17925 17921 17827 17926 17928
spec 2794 17890 2801
subst 17920 17922 17828 17929 17930
refl 17916
law 17932
subst 17919 17915 17828 17931 17933
spec 2794 17891 2801
subst 17914 17916 17829 17934 17935
refl 17910
law 17937
subst 17913 17909 17829 17936 17938
spec 2794 17892 2801
subst 17908 17910 17830 17939 17940
refl 17904
law 17942
subst 17907 17903 17830 17941 17943
spec 2794 17893 2801
subst 17902 17904 17831 17944 17945
+ 16569 2720
+ 17 17947
+ 16600 2743
+ 112 17949
= 17950 2792
= 17949 1
+ 1 16568
+ 1 17953
+ 1 17954
+ 1 17955
+ 1 17956
+ 17 17957
+ 5 16599
+ 5 17959
+ 5 17960
+ 5 17961
+ 5 17962
+ 112 17963
= 17964 1
+ 17 17956
+ 1 17966
+ 112 17962
+ 5 17968
= 17969 8
= 17968 1
+ 17 17955
+ 1 17972
+ 112 17961
+ 5 17974
= 17975 8
= 17974 1
+ 17 17954
+ 1 17978
+ 112 17960
+ 5 17980
= 17981 8
= 17980 1
+ 17 17953
+ 1 17984
+ 112 17959
+ 5 17986
= 17987 8
spec 2794 16568 2801
refl 17985
law 17990
subst 17988 17984 17890 17989 17991
spec 2794 17953 2801
subst 17983 17985 17891 17992 17993
refl 17979
law 17995
subst 17982 17978 17891 17994 17996
spec 2794 17954 2801
subst 17977 17979 17892 17997 17998
refl 17973
law 18000
subst 17976 17972 17892 17999 18001
spec 2794 17955 2801
subst 17971 17973 17893 18002 18003
refl 17967
law 18005
subst 17970 17966 17893 18004 18006
spec 2794 17956 2801
subst 17965 17967 17894 18007 18008
+ 16568 2720
+ 17 18010
+ 16599 2743
+ 112 18012
= 18013 2792
= 18012 1
+ 1 16567
+ 1 18016
+ 1 18017
+ 1 18018
+ 1 18019
+ 17 18020
+ 5 16598
+ 5 18022
+ 5 18023
+ 5 18024
+ 5 18025
+ 112 18026
= 18027 1
+ 17 18019
+ 1 18029
+ 112 18025
+ 5 18031
= 18032 8
= 18031 1
+ 17 18018
+ 1 18035
+ 112 18024
+ 5 18037
= 18038 8
= 18037 1
+ 17 18017
+ 1 18041
+ 112 18023
+ 5 18043
= 18044 8
= 18043 1
+ 17 18016
+ 1 18047
+ 112 18022
+ 5 18049
= 18050 8
spec 2794 16567 2801
refl 18048
law 18053
subst 18051 18047 17953 18052 18054
spec 2794 18016 2801
subst 18046 18048 17954 18055 18056
refl 18042
law 18058
subst 18045 18041 17954 18057 18059
spec 2794 18017 2801
subst 18040 18042 17955 18060 18061
refl 18036
law 18063
subst 18039 18035 17955 18062 18064
spec 2794 18018 2801
subst 18034 18036 17956 18065 18066
refl 18030
law 18068
subst 18033 18029 17956 18067 18069
spec 2794 18019 2801
subst 18028 18030 17957 18070 18071
+ 16567 2720
+ 17 18073
+ 16598 2743
+ 112 18075
= 18076 2792
= 18075 1
+ 1 16566
+ 1 18079
+ 1 18080
+ 1 18081
+ 1 18082
+ 17 18083
+ 5 16597
+ 5 18085
+ 5 18086
+ 5 18087
+ 5 18088
+ 112 18089
= 18090 1
+ 17 18082
+ 1 18092
+ 112 18088
+ 5 18094
= 18095 8
= 18094 1
+ 17 18081
+ 1 18098
+ 112 18087
+ 5 18100
= 18101 8
= 18100 1
+ 17 18080
+ 1 18104
+ 112 18086
+ 5 18106
= 18107 8
= 18106 1
+ 17 18079
+ 1 18110
+ 112 18085
+ 5 18112
= 18113 8
spec 2794 16566 2801
refl 18111
law 18116
subst 18114 18110 18016 18115 18117
spec 2794 18079 2801
subst 18109 18111 18017 18118 18119
refl 18105
law 18121
subst 18108 18104 18017 18120 18122
spec 2794 18080 2801
subst 18103 18105 18018 18123 18124
refl 18099
law 18126
subst 18102 18098 18018 18125 18127
spec 2794 18081 2801
subst 18097 18099 18019 18128 18129
refl 18093
law 18131
subst 18096 18092 18019 18130 18132
spec 2794 18082 2801
subst 18091 18093 18020 18133 18134
+ 16566 2720
+ 17 18136
+ 16597 2743
+ 112 18138
= 18139 2792
= 18138 1
+ 1 16565
+ 1 18142
+ 1 18143
+ 1 18144
+ 1 18145
+ 17 18146
+ 5 16596
+ 5 18148
+ 5 18149
+ 5 18150
+ 5 18151
+ 112 18152
= 18153 1
+ 17 18145
+ 1 18155
+ 112 18151
+ 5 18157
= 18158 8
= 18157 1
+ 17 18144
+ 1 18161
+ 112 18150
+ 5 18163
= 18164 8
= 18163 1
+ 17 18143
+ 1 18167
+ 112 18149
+ 5 18169
= 18170 8
= 18169 1
+ 17 18142
+ 1 18173
+ 112 18148
+ 5 18175
= 18176 8
spec 2794 16565 2801
refl 18174
law 18179
subst 18177 18173 18079 18178 18180
spec 2794 18142 2801
subst 18172 18174 18080 18181 18182
refl 18168
law 18184
subst 18171 18167 18080 18183 18185
spec 2794 18143 2801
subst 18166 18168 18081 18186 18187
refl 18162
law 18189
subst 18165 18161 18081 18188 18190
spec 2794 18144 2801
subst 18160 18162 18082 18191 18192
refl 18156
law 18194
subst 18159 18155 18082 18193 18195
spec 2794 18145 2801
subst 18154 18156 18083 18196 18197
+ 16565 2720
+ 17 18199
+ 16596 2743
+ 112 18201
= 18202 2792
= 18201 1
+ 1 16564
+ 1 18205
+ 1 18206
+ 1 18207
+ 1 18208
+ 17 18209
+ 5 16595
+ 5 18211
+ 5 18212
+ 5 18213
+ 5 18214
+ 112 18215
= 18216 1
+ 17 18208
+ 1 18218
+ 112 18214
+ 5 18220
= 18221 8
= 18220 1
+ 17 18207
+ 1 18224
+ 112 18213
+ 5 18226
= 18227 8
= 18226 1
+ 17 18206
+ 1 18230
+ 112 18212
+ 5 18232
= 18233 8
= 18232 1
+ 17 18205
+ 1 18236
+ 112 18211
+ 5 18238
= 18239 8
spec 2794 16564 2801
refl 18237
law 18242
subst 18240 18236 18142 18241 18243
spec 2794 18205 2801
subst 18235 18237 18143 18244 18245
refl 18231
law 18247
subst 18234 18230 18143 18246 18248
spec 2794 18206 2801
subst 18229 18231 18144 18249 18250
refl 18225
law 18252
subst 18228 18224 18144 18251 18253
spec 2794 18207 2801
subst 18223 18225 18145 18254 18255
refl 18219
law 18257
subst 18222 18218 18145 18256 18258
spec 2794 18208 2801
subst 18217 18219 18146 18259 18260
+ 16564 2720
+ 17 18262
+ 16595 2743
+ 112 18264
= 18265 2792
= 18264 1
+ 1 5060
+ 1 18268
+ 1 18269
+ 1 18270
+ 1 18271
+ 17 18272
+ 5 16594
+ 5 18274
+ 5 18275
+ 5 18276
+ 5 18277
+ 112 18278
= 18279 1
+ 17 18271
+ 1 18281
+ 112 18277
+ 5 18283
= 18284 8
= 18283 1
+ 17 18270
+ 1 18287
+ 112 18276
+ 5 18289
= 18290 8
= 18289 1
+ 17 18269
+ 1 18293
+ 112 18275
+ 5 18295
= 18296 8
= 18295 1
+ 17 18268
+ 1 18299
+ 112 18274
+ 5 18301
= 18302 8
spec 2794 5060 2801
refl 18300
law 18305
subst 18303 18299 18205 18304 18306
spec 2794 18268 2801
subst 18298 18300 18206 18307 18308
refl 18294
law 18310
subst 18297 18293 18206 18309 18311
spec 2794 18269 2801
subst 18292 18294 18207 18312 18313
refl 18288
law 18315
subst 18291 18287 18207 18314 18316
spec 2794 18270 2801
subst 18286 18288 18208 18317 18318
refl 18282
law 18320
subst 18285 18281 18208 18319 18321
spec 2794 18271 2801
subst 18280 18282 18209 18322 18323
+ 5060 2720
+ 17 18325
+ 16594 2743
+ 112 18327
= 18328 2792
= 18327 1
+ 1 5059
+ 1 18331
+ 1 18332
+ 1 18333
+ 1 18334
+ 112 18335
+ 5 16593
+ 5 18337
+ 5 18338
+ 5 18339
+ 5 18340
+ 109 18341
= 18342 1
+ 112 18334
+ 1 18344
+ 109 18340
+ 5 18346
= 18347 8
= 18346 1
+ 112 18333
+ 1 18350
+ 109 18339
+ 5 18352
= 18353 8
= 18352 1
+ 112 18332
+ 1 18356
+ 109 18338
+ 5 18358
= 18359 8
= 18358 1
+ 112 18331
+ 1 18362
+ 109 18337
+ 5 18364
= 18365 8
spec 2798 5059 3720
refl 18363
law 18368
subst 18366 18362 18268 18367 18369
spec 2798 18331 3720
subst 18361 18363 18269 18370 18371
refl 18357
law 18373
subst 18360 18356 18269 18372 18374
spec 2798 18332 3720
subst 18355 18357 18270 18375 18376
refl 18351
law 18378
subst 18354 18350 18270 18377 18379
spec 2798 18333 3720
subst 18349 18351 18271 18380 18381
refl 18345
law 18383
subst 18348 18344 18271 18382 18384
spec 2798 18334 3720
subst 18343 18345 18272 18385 18386
+ 5059 2720
+ 112 18388
+ 16593 2743
+ 109 18390
= 18391 2796
= 18390 1
+ 1 5058
+ 1 18394
+ 1 18395
+ 1 18396
+ 1 18397
+ 112 18398
+ 5 16592
+ 5 18400
+ 5 18401
+ 5 18402
+ 5 18403
+ 109 18404
= 18405 1
+ 112 18397
+ 1 18407
+ 109 18403
+ 5 18409
= 18410 8
= 18409 1
+ 112 18396
+ 1 18413
+ 109 18402
+ 5 18415
= 18416 8
= 18415 1
+ 112 18395
+ 1 18419
+ 109 18401
+ 5 18421
= 18422 8
= 18421 1
+ 112 18394
+ 1 18425
+ 109 18400
+ 5 18427
= 18428 8
spec 2798 5058 3720
refl 18426
law 18431
subst 18429 18425 18331 18430 18432
spec 2798 18394 3720
subst 18424 18426 18332 18433 18434
refl 18420
law 18436
subst 18423 18419 18332 18435 18437
spec 2798 18395 3720
subst 18418 18420 18333 18438 18439
refl 18414
law 18441
subst 18417 18413 18333 18440 18442
spec 2798 18396 3720
subst 18412 18414 18334 18443 18444
refl 18408
law 18446
subst 18411 18407 18334 18445 18447
spec 2798 18397 3720
subst 18406 18408 18335 18448 18449
+ 5058 2720
+ 112 18451
+ 16592 2743
+ 109 18453
= 18454 2796
= 18453 1
+ 1 5057
+ 1 18457
+ 1 18458
+ 1 18459
+ 1 18460
+ 112 18461
+ 5 16591
+ 5 18463
+ 5 18464
+ 5 18465
+ 5 18466
+ 109 18467
= 18468 1
+ 112 18460
+ 1 18470
+ 109 18466
+ 5 18472
= 18473 8
= 18472 1
+ 112 18459
+ 1 18476
+ 109 18465
+ 5 18478
= 18479 8
= 18478 1
+ 112 18458
+ 1 18482
+ 109 18464
+ 5 18484
= 18485 8
= 18484 1
+ 112 18457
+ 1 18488
+ 109 18463
+ 5 18490
= 18491 8
spec 2798 5057 3720
refl 18489
law 18494
subst 18492 18488 18394 18493 18495
spec 2798 18457 3720
subst 18487 18489 18395 18496 18497
refl 18483
law 18499
subst 18486 18482 18395 18498 18500
spec 2798 18458 3720
subst 18481 18483 18396 18501 18502
refl 18477
law 18504
subst 18480 18476 18396 18503 18505
spec 2798 18459 3720
subst 18475 18477 18397 18506 18507
refl 18471
law 18509
subst 18474 18470 18397 18508 18510
spec 2798 18460 3720
subst 18469 18471 18398 18511 18512
+ 5057 2720
+ 112 18514
+ 16591 2743
+ 109 18516
= 18517 2796
= 18516 1
+ 1 5056
+ 1 18520
+ 1 18521
+ 1 18522
+ 1 18523
+ 112 18524
+ 5 16590
+ 5 18526
+ 5 18527
+ 5 18528
+ 5 18529
+ 109 18530
= 18531 1
+ 112 18523
+ 1 18533
+ 109 18529
+ 5 18535
= 18536 8
= 18535 1
+ 112 18522
+ 1 18539
+ 109 18528
+ 5 18541
= 18542 8
= 18541 1
+ 112 18521
+ 1 18545
+ 109 18527
+ 5 18547
= 18548 8
= 18547 1
+ 112 18520
+ 1 18551
+ 109 18526
+ 5 18553
= 18554 8
spec 2798 5056 3720
refl 18552
law 18557
subst 18555 18551 18457 18556 18558
spec 2798 18520 3720
subst 18550 18552 18458 18559 18560
refl 18546
law 18562
subst 18549 18545 18458 18561 18563
spec 2798 18521 3720
subst 18544 18546 18459 18564 18565
refl 18540
law 18567
subst 18543 18539 18459 18566 18568
spec 2798 18522 3720
subst 18538 18540 18460 18569 18570
refl 18534
law 18572
subst 18537 18533 18460 18571 18573
spec 2798 18523 3720
subst 18532 18534 18461 18574 18575
+ 5056 2720
+ 112 18577
+ 16590 2743
+ 109 18579
= 18580 2796
= 18579 1
+ 1 4085
+ 1 18583
+ 1 18584
+ 1 18585
+ 112 18586
+ 5 106
+ 5 18588
+ 5 18589
+ 5 18590
+ 5 18591
+ 109 18592
= 18593 1
+ 112 18585
+ 1 18595
+ 109 18591
+ 5 18597
= 18598 8
= 18597 1
+ 112 18584
+ 1 18601
+ 109 18590
+ 5 18603
= 18604 8
= 18603 1
+ 112 18583
+ 1 18607
+ 109 18589
+ 5 18609
= 18610 8
= 18609 1
+ 112 4085
+ 1 18613
+ 109 18588
+ 5 18615
= 18616 8
spec 2798 109 3720
refl 18614
law 18619
subst 18617 18613 18520 18618 18620
spec 2798 4085 3720
subst 18612 18614 18521 18621 18622
refl 18608
law 18624
subst 18611 18607 18521 18623 18625
spec 2798 18583 3720
subst 18606 18608 18522 18626 18627
refl 18602
law 18629
subst 18605 18601 18522 18628 18630
spec 2798 18584 3720
subst 18600 18602 18523 18631 18632
refl 18596
law 18634
subst 18599 18595 18523 18633 18635
spec 2798 18585 3720
subst 18594 18596 18524 18636 18637
+ 109 2720
+ 112 18639
+ 106 2743
+ 109 18641
= 18642 2796
= 18641 1
+ 109 2719
+ 1 18645
+ 106 2742
+ 5 18647
= 18648 8
= 18647 1
+ 109 2718
+ 1 18651
+ 106 2741
+ 5 18653
= 18654 8
= 18653 1
+ 109 2717
+ 1 18657
+ 106 2740
+ 5 18659
= 18660 8
= 18659 1
+ 1 2796
+ 5 4120
= 18664 8
spec 16352 1 16353
refl 18663
law 18667
subst 18665 2796 4085 18666 18668
spec 3717 1 15485
subst 18662 18663 18583 18669 18670
refl 18658
law 18672
subst 18661 18657 18583 18671 18673
spec 3717 2717 15485
subst 18656 18658 18584 18674 18675
refl 18652
law 18677
subst 18655 18651 18584 18676 18678
spec 3717 2718 15485
subst 18650 18652 18585 18679 18680
refl 18646
law 18682
subst 18649 18645 18585 18681 18683
spec 3717 2719 15485
subst 18644 18646 18586 18684 18685
refl 18640
law 18687
subst 18643 18639 18586 18686 18688
spec 16796 2720 16797
subst 18582 18640 18587 18689 18690
subst 18582 18587 18524 18638 18691
refl 18578
law 18693
subst 18581 18577 18524 18692 18694
spec 16804 2720 16805
subst 18519 18578 18525 18695 18696
subst 18519 18525 18461 18576 18697
refl 18515
law 18699
subst 18518 18514 18461 18698 18700
spec 16813 2720 16814
subst 18456 18515 18462 18701 18702
subst 18456 18462 18398 18513 18703
refl 18452
law 18705
subst 18455 18451 18398 18704 18706
spec 16822 2720 16823
subst 18393 18452 18399 18707 18708
subst 18393 18399 18335 18450 18709
refl 18389
law 18711
subst 18392 18388 18335 18710 18712
spec 16831 2720 16832
subst 18330 18389 18336 18713 18714
subst 18330 18336 18272 18387 18715
refl 18326
law 18717
subst 18329 18325 18272 18716 18718
spec 16840 2720 16841
subst 18267 18326 18273 18719 18720
subst 18267 18273 18209 18324 18721
refl 18263
law 18723
subst 18266 18262 18209 18722 18724
spec 16849 2720 16850
subst 18204 18263 18210 18725 18726
subst 18204 18210 18146 18261 18727
refl 18200
law 18729
subst 18203 18199 18146 18728 18730
spec 16858 2720 16859
subst 18141 18200 18147 18731 18732
subst 18141 18147 18083 18198 18733
refl 18137
law 18735
subst 18140 18136 18083 18734 18736
spec 16867 2720 16868
subst 18078 18137 18084 18737 18738
subst 18078 18084 18020 18135 18739
refl 18074
law 18741
subst 18077 18073 18020 18740 18742
spec 16876 2720 16877
subst 18015 18074 18021 18743 18744
subst 18015 18021 17957 18072 18745
refl 18011
law 18747
subst 18014 18010 17957 18746 18748
spec 16885 2720 16886
subst 17952 18011 17958 18749 18750
subst 17952 17958 17894 18009 18751
refl 17948
law 18753
subst 17951 17947 17894 18752 18754
spec 16894 2720 16895
subst 17889 17948 17895 18755 18756
subst 17889 17895 17831 17946 18757
refl 17885
law 18759
subst 17888 17884 17831 18758 18760
spec 16903 2720 16904
subst 17826 17885 17832 18761 18762
subst 17826 17832 17768 17883 18763
refl 17822
law 18765
subst 17825 17821 17768 18764 18766
spec 16912 2720 16913
subst 17763 17822 17769 18767 18768
subst 17763 17769 17705 17820 18769
refl 17759
law 18771
subst 17762 17758 17705 18770 18772
spec 16921 2720 16922
subst 17700 17759 17706 18773 18774
subst 17700 17706 17642 17757 18775
refl 17696
law 18777
subst 17699 17695 17642 18776 18778
spec 16930 2720 16931
subst 17637 17696 17643 18779 18780
subst 17637 17643 17579 17694 18781
refl 17633
law 18783
subst 17636 17632 17579 18782 18784
spec 16939 2720 16940
subst 17574 17633 17580 18785 18786
subst 17574 17580 17516 17631 18787
refl 17570
law 18789
subst 17573 17569 17516 18788 18790
spec 16948 2720 16949
subst 17511 17570 17517 18791 18792
subst 17511 17517 17453 17568 18793
refl 17507
law 18795
subst 17510 17506 17453 18794 18796
spec 16957 2720 16958
subst 17448 17507 17454 18797 18798
subst 17448 17454 17390 17505 18799
refl 17444
law 18801
subst 17447 17443 17390 18800 18802
spec 16966 2720 16967
subst 17385 17444 17391 18803 18804
subst 17385 17391 17327 17442 18805
refl 17381
law 18807
subst 17384 17380 17327 18806 18808
spec 16975 2720 16976
subst 17322 17381 17328 18809 18810
subst 17322 17328 17264 17379 18811
refl 17318
law 18813
subst 17321 17317 17264 18812 18814
spec 16984 2720 16985
subst 17259 17318 17265 18815 18816
subst 17259 17265 17201 17316 18817
refl 17255
law 18819
subst 17258 17254 17201 18818 18820
spec 16993 2720 16994
subst 17196 17255 17202 18821 18822
subst 17196 17202 17138 17253 18823
refl 17192
law 18825
subst 17195 17191 17138 18824 18826
spec 17002 2720 17003
subst 17133 17192 17139 18827 18828
subst 17133 17139 17075 17190 18829
refl 17129
law 18831
subst 17132 17128 17075 18830 18832
spec 17011 2720 17012
subst 17070 17129 17076 18833 18834
subst 17070 17076 16588 17127 18835
+ 16583 119
+ 16614 2238
= 18838 17009
= 2238 1
= 2238 61
refl 119
law 18842
subst 18841 91 824 1751 18843
subst 18840 2213 2720 4378 18844
refl 18837
law 18846
subst 18839 119 2720 18845 18847
+ 1 2238
= 14517 18849
= 472 1
+ 16573 16305
+ 16604 4411
= 18853 1
+ 5 16572
+ 5 18855
+ 5 18856
+ 5 18857
+ 5 18858
+ 5 18859
+ 5 18860
+ 5 18861
+ 5 18862
+ 5 18863
+ 17 18864
+ 17 16603
+ 17 18866
+ 17 18867
+ 17 18868
+ 17 18869
+ 17 18870
+ 17 18871
+ 17 18872
+ 17 18873
+ 17 18874
+ 112 18875
= 18876 1
+ 17 18863
+ 5 18878
+ 112 18874
+ 17 18880
= 18881 25
= 18880 1
+ 17 18862
+ 5 18884
+ 112 18873
+ 17 18886
= 18887 25
= 18886 1
+ 17 18861
+ 5 18890
+ 112 18872
+ 17 18892
= 18893 25
= 18892 1
+ 17 18860
+ 5 18896
+ 112 18871
+ 17 18898
= 18899 25
= 18898 1
+ 17 18859
+ 5 18902
+ 112 18870
+ 17 18904
= 18905 25
= 18904 1
+ 17 18858
+ 5 18908
+ 112 18869
+ 17 18910
= 18911 25
= 18910 1
+ 17 18857
+ 5 18914
+ 112 18868
+ 17 18916
= 18917 25
= 18916 1
+ 17 18856
+ 5 18920
+ 112 18867
+ 17 18922
= 18923 25
= 18922 1
+ 17 18855
+ 5 18926
+ 112 18866
+ 17 18928
= 18929 25
spec 14389 16572 14390
refl 18927
law 18932
subst 18930 18926 16574 18931 18933
spec 14389 18855 14390
subst 18925 18927 16575 18934 18935
refl 18921
law 18937
subst 18924 18920 16575 18936 18938
spec 14389 18856 14390
subst 18919 18921 16576 18939 18940
refl 18915
law 18942
subst 18918 18914 16576 18941 18943
spec 14389 18857 14390
subst 18913 18915 16577 18944 18945
refl 18909
law 18947
subst 18912 18908 16577 18946 18948
spec 14389 18858 14390
subst 18907 18909 16578 18949 18950
refl 18903
law 18952
subst 18906 18902 16578 18951 18953
spec 14389 18859 14390
subst 18901 18903 16579 18954 18955
refl 18897
law 18957
subst 18900 18896 16579 18956 18958
spec 14389 18860 14390
subst 18895 18897 16580 18959 18960
refl 18891
law 18962
subst 18894 18890 16580 18961 18963
spec 14389 18861 14390
subst 18889 18891 16581 18964 18965
refl 18885
law 18967
subst 18888 18884 16581 18966 18968
spec 14389 18862 14390
subst 18883 18885 16582 18969 18970
refl 18879
law 18972
subst 18882 18878 16582 18971 18973
spec 14389 18863 14390
subst 18877 18879 16583 18974 18975
+ 16572 16305
+ 17 18977
+ 16603 4411
+ 112 18979
= 18980 2792
= 18979 1
+ 5 16571
+ 5 18983
+ 5 18984
+ 5 18985
+ 5 18986
+ 5 18987
+ 5 18988
+ 5 18989
+ 5 18990
+ 5 18991
+ 17 18992
+ 17 16602
+ 17 18994
+ 17 18995
+ 17 18996
+ 17 18997
+ 17 18998
+ 17 18999
+ 17 19000
+ 17 19001
+ 17 19002
+ 112 19003
= 19004 1
+ 17 18991
+ 5 19006
+ 112 19002
+ 17 19008
= 19009 25
= 19008 1
+ 17 18990
+ 5 19012
+ 112 19001
+ 17 19014
= 19015 25
= 19014 1
+ 17 18989
+ 5 19018
+ 112 19000
+ 17 19020
= 19021 25
= 19020 1
+ 17 18988
+ 5 19024
+ 112 18999
+ 17 19026
= 19027 25
= 19026 1
+ 17 18987
+ 5 19030
+ 112 18998
+ 17 19032
= 19033 25
= 19032 1
+ 17 18986
+ 5 19036
+ 112 18997
+ 17 19038
= 19039 25
= 19038 1
+ 17 18985
+ 5 19042
+ 112 18996
+ 17 19044
= 19045 25
= 19044 1
+ 17 18984
+ 5 19048
+ 112 18995
+ 17 19050
= 19051 25
= 19050 1
+ 17 18983
+ 5 19054
+ 112 18994
+ 17 19056
= 19057 25
spec 14389 16571 14390
refl 19055
law 19060
subst 19058 19054 18855 19059 19061
spec 14389 18983 14390
subst 19053 19055 18856 19062 19063
refl 19049
law 19065
subst 19052 19048 18856 19064 19066
spec 14389 18984 14390
subst 19047 19049 18857 19067 19068
refl 19043
law 19070
subst 19046 19042 18857 19069 19071
spec 14389 18985 14390
subst 19041 19043 18858 19072 19073
refl 19037
law 19075
subst 19040 19036 18858 19074 19076
spec 14389 18986 14390
subst 19035 19037 18859 19077 19078
refl 19031
law 19080
subst 19034 19030 18859 19079 19081
spec 14389 18987 14390
subst 19029 19031 18860 19082 19083
refl 19025
law 19085
subst 19028 19024 18860 19084 19086
spec 14389 18988 14390
subst 19023 19025 18861 19087 19088
refl 19019
law 19090
subst 19022 19018 18861 19089 19091
spec 14389 18989 14390
subst 19017 19019 18862 19092 19093
refl 19013
law 19095
subst 19016 19012 18862 19094 19096
spec 14389 18990 14390
subst 19011 19013 18863 19097 19098
refl 19007
law 19100
subst 19010 19006 18863 19099 19101
spec 14389 18991 14390
subst 19005 19007 18864 19102 19103
+ 16571 16305
+ 17 19105
+ 16602 4411
+ 112 19107
= 19108 2792
= 19107 1
+ 5 16570
+ 5 19111
+ 5 19112
+ 5 19113
+ 5 19114
+ 5 19115
+ 5 19116
+ 5 19117
+ 5 19118
+ 5 19119
+ 17 19120
+ 17 16601
+ 17 19122
+ 17 19123
+ 17 19124
+ 17 19125
+ 17 19126
+ 17 19127
+ 17 19128
+ 17 19129
+ 17 19130
+ 112 19131
= 19132 1
+ 17 19119
+ 5 19134
+ 112 19130
+ 17 19136
= 19137 25
= 19136 1
+ 17 19118
+ 5 19140
+ 112 19129
+ 17 19142
= 19143 25
= 19142 1
+ 17 19117
+ 5 19146
+ 112 19128
+ 17 19148
= 19149 25
= 19148 1
+ 17 19116
+ 5 19152
+ 112 19127
+ 17 19154
= 19155 25
= 19154 1
+ 17 19115
+ 5 19158
+ 112 19126
+ 17 19160
= 19161 25
= 19160 1
+ 17 19114
+ 5 19164
+ 112 19125
+ 17 19166
= 19167 25
= 19166 1
+ 17 19113
+ 5 19170
+ 112 19124
+ 17 19172
= 19173 25
= 19172 1
+ 17 19112
+ 5 19176
+ 112 19123
+ 17 19178
= 19179 25
= 19178 1
+ 17 19111
+ 5 19182
+ 112 19122
+ 17 19184
= 19185 25
spec 14389 16570 14390
refl 19183
law 19188
subst 19186 19182 18983 19187 19189
spec 14389 19111 14390
subst 19181 19183 18984 19190 19191
refl 19177
law 19193
subst 19180 19176 18984 19192 19194
spec 14389 19112 14390
subst 19175 19177 18985 19195 19196
refl 19171
law 19198
subst 19174 19170 18985 19197 19199
spec 14389 19113 14390
subst 19169 19171 18986 19200 19201
refl 19165
law 19203
subst 19168 19164 18986 19202 19204
spec 14389 19114 14390
subst 19163 19165 18987 19205 19206
refl 19159
law 19208
subst 19162 19158 18987 19207 19209
spec 14389 19115 14390
subst 19157 19159 18988 19210 19211
refl 19153
law 19213
subst 19156 19152 18988 19212 19214
spec 14389 19116 14390
subst 19151 19153 18989 19215 19216
refl 19147
law 19218
subst 19150 19146 18989 19217 19219
spec 14389 19117 14390
subst 19145 19147 18990 19220 19221
refl 19141
law 19223
subst 19144 19140 18990 19222 19224
spec 14389 19118 14390
subst 19139 19141 18991 19225 19226
refl 19135
law 19228
subst 19138 19134 18991 19227 19229
spec 14389 19119 14390
subst 19133 19135 18992 19230 19231
+ 16570 16305
+ 17 19233
+ 16601 4411
+ 112 19235
= 19236 2792
= 19235 1
+ 5 16569
+ 5 19239
+ 5 19240
+ 5 19241
+ 5 19242
+ 5 19243
+ 5 19244
+ 5 19245
+ 5 19246
+ 5 19247
+ 17 19248
+ 17 16600
+ 17 19250
+ 17 19251
+ 17 19252
+ 17 19253
+ 17 19254
+ 17 19255
+ 17 19256
+ 17 19257
+ 17 19258
+ 112 19259
= 19260 1
+ 17 19247
+ 5 19262
+ 112 19258
+ 17 19264
= 19265 25
= 19264 1
+ 17 19246
+ 5 19268
+ 112 19257
+ 17 19270
= 19271 25
= 19270 1
+ 17 19245
+ 5 19274
+ 112 19256
+ 17 19276
= 19277 25
= 19276 1
+ 17 19244
+ 5 19280
+ 112 19255
+ 17 19282
= 19283 25
= 19282 1
+ 17 19243
+ 5 19286
+ 112 19254
+ 17 19288
= 19289 25
= 19288 1
+ 17 19242
+ 5 19292
+ 112 19253
+ 17 19294
= 19295 25
= 19294 1
+ 17 19241
+ 5 19298
+ 112 19252
+ 17 19300
= 19301 25
= 19300 1
+ 17 19240
+ 5 19304
+ 112 19251
+ 17 19306
= 19307 25
= 19306 1
+ 17 19239
+ 5 19310
+ 112 19250
+ 17 19312
= 19313 25
spec 14389 16569 14390
refl 19311
law 19316
subst 19314 19310 19111 19315 19317
spec 14389 19239 14390
subst 19309 19311 19112 19318 19319
refl 19305
law 19321
subst 19308 19304 19112 19320 19322
spec 14389 19240 14390
subst 19303 19305 19113 19323 19324
refl 19299
law 19326
subst 19302 19298 19113 19325 19327
spec 14389 19241 14390
subst 19297 19299 19114 19328 19329
refl 19293
law 19331
subst 19296 19292 19114 19330 19332
spec 14389 19242 14390
subst 19291 19293 19115 19333 19334
refl 19287
law 19336
subst 19290 19286 19115 19335 19337
spec 14389 19243 14390
subst 19285 19287 19116 19338 19339
refl 19281
law 19341
subst 19284 19280 19116 19340 19342
spec 14389 19244 14390
subst 19279 19281 19117 19343 19344
refl 19275
law 19346
subst 19278 19274 19117 19345 19347
spec 14389 19245 14390
subst 19273 19275 19118 19348 19349
refl 19269
law 19351
subst 19272 19268 19118 19350 19352
spec 14389 19246 14390
subst 19267 19269 19119 19353 19354
refl 19263
law 19356
subst 19266 19262 19119 19355 19357
spec 14389 19247 14390
subst 19261 19263 19120 19358 19359
+ 16569 16305
+ 17 19361
+ 16600 4411
+ 112 19363
= 19364 2792
= 19363 1
+ 5 16568
+ 5 19367
+ 5 19368
+ 5 19369
+ 5 19370
+ 5 19371
+ 5 19372
+ 5 19373
+ 5 19374
+ 5 19375
+ 17 19376
+ 17 16599
+ 17 19378
+ 17 19379
+ 17 19380
+ 17 19381
+ 17 19382
+ 17 19383
+ 17 19384
+ 17 19385
+ 17 19386
+ 112 19387
= 19388 1
+ 17 19375
+ 5 19390
+ 112 19386
+ 17 19392
= 19393 25
= 19392 1
+ 17 19374
+ 5 19396
+ 112 19385
+ 17 19398
= 19399 25
= 19398 1
+ 17 19373
+ 5 19402
+ 112 19384
+ 17 19404
= 19405 25
= 19404 1
+ 17 19372
+ 5 19408
+ 112 19383
+ 17 19410
= 19411 25
= 19410 1
+ 17 19371
+ 5 19414
+ 112 19382
+ 17 19416
= 19417 25
= 19416 1
+ 17 19370
+ 5 19420
+ 112 19381
+ 17 19422
= 19423 25
= 19422 1
+ 17 19369
+ 5 19426
+ 112 19380
+ 17 19428
= 19429 25
= 19428 1
+ 17 19368
+ 5 19432
+ 112 19379
+ 17 19434
= 19435 25
= 19434 1
+ 17 19367
+ 5 19438
+ 112 19378
+ 17 19440
= 19441 25
spec 14389 16568 14390
refl 19439
law 19444
subst 19442 19438 19239 19443 19445
spec 14389 19367 14390
subst 19437 19439 19240 19446 19447
refl 19433
law 19449
subst 19436 19432 19240 19448 19450
spec 14389 19368 14390
subst 19431 19433 19241 19451 19452
refl 19427
law 19454
subst 19430 19426 19241 19453 19455
spec 14389 19369 14390
subst 19425 19427 19242 19456 19457
refl 19421
law 19459
subst 19424 19420 19242 19458 19460
spec 14389 19370 14390
subst 19419 19421 19243 19461 19462
refl 19415
law 19464
subst 19418 19414 19243 19463 19465
spec 14389 19371 14390
subst 19413 19415 19244 19466 19467
refl 19409
law 19469
subst 19412 19408 19244 19468 19470
spec 14389 19372 14390
subst 19407 19409 19245 19471 19472
refl 19403
law 19474
subst 19406 19402 19245 19473 19475
spec 14389 19373 14390
subst 19401 19403 19246 19476 19477
refl 19397
law 19479
subst 19400 19396 19246 19478 19480
spec 14389 19374 14390
subst 19395 19397 19247 19481 19482
refl 19391
law 19484
subst 19394 19390 19247 19483 19485
spec 14389 19375 14390
subst 19389 19391 19248 19486 19487
+ 16568 16305
+ 17 19489
+ 16599 4411
+ 112 19491
= 19492 2792
= 19491 1
+ 5 16567
+ 5 19495
+ 5 19496
+ 5 19497
+ 5 19498
+ 5 19499
+ 5 19500
+ 5 19501
+ 5 19502
+ 5 19503
+ 17 19504
+ 17 16598
+ 17 19506
+ 17 19507
+ 17 19508
+ 17 19509
+ 17 19510
+ 17 19511
+ 17 19512
+ 17 19513
+ 17 19514
+ 112 19515
= 19516 1
+ 17 19503
+ 5 19518
+ 112 19514
+ 17 19520
= 19521 25
= 19520 1
+ 17 19502
+ 5 19524
+ 112 19513
+ 17 19526
= 19527 25
= 19526 1
+ 17 19501
+ 5 19530
+ 112 19512
+ 17 19532
= 19533 25
= 19532 1
+ 17 19500
+ 5 19536
+ 112 19511
+ 17 19538
= 19539 25
= 19538 1
+ 17 19499
+ 5 19542
+ 112 19510
+ 17 19544
= 19545 25
= 19544 1
+ 17 19498
+ 5 19548
+ 112 19509
+ 17 19550
= 19551 25
= 19550 1
+ 17 19497
+ 5 19554
+ 112 19508
+ 17 19556
= 19557 25
= 19556 1
+ 17 19496
+ 5 19560
+ 112 19507
+ 17 19562
= 19563 25
= 19562 1
+ 17 19495
+ 5 19566
+ 112 19506
+ 17 19568
= 19569 25
spec 14389 16567 14390
refl 19567
law 19572
subst 19570 19566 19367 19571 19573
spec 14389 19495 14390
subst 19565 19567 19368 19574 19575
refl 19561
law 19577
subst 19564 19560 19368 19576 19578
spec 14389 19496 14390
subst 19559 19561 19369 19579 19580
refl 19555
law 19582
subst 19558 19554 19369 19581 19583
spec 14389 19497 14390
subst 19553 19555 19370 19584 19585
refl 19549
law 19587
subst 19552 19548 19370 19586 19588
spec 14389 19498 14390
subst 19547 19549 19371 19589 19590
refl 19543
law 19592
subst 19546 19542 19371 19591 19593
spec 14389 19499 14390
subst 19541 19543 19372 19594 19595
refl 19537
law 19597
subst 19540 19536 19372 19596 19598
spec 14389 19500 14390
subst 19535 19537 19373 19599 19600
refl 19531
law 19602
subst 19534 19530 19373 19601 19603
spec 14389 19501 14390
subst 19529 19531 19374 19604 19605
refl 19525
law 19607
subst 19528 19524 19374 19606 19608
spec 14389 19502 14390
subst 19523 19525 19375 19609 19610
refl 19519
law 19612
subst 19522 19518 19375 19611 19613
spec 14389 19503 14390
subst 19517 19519 19376 19614 19615
+ 16567 16305
+ 17 19617
+ 16598 4411
+ 112 19619
= 19620 2792
= 19619 1
+ 5 16566
+ 5 19623
+ 5 19624
+ 5 19625
+ 5 19626
+ 5 19627
+ 5 19628
+ 5 19629
+ 5 19630
+ 5 19631
+ 17 19632
+ 17 16597
+ 17 19634
+ 17 19635
+ 17 19636
+ 17 19637
+ 17 19638
+ 17 19639
+ 17 19640
+ 17 19641
+ 17 19642
+ 112 19643
= 19644 1
+ 17 19631
+ 5 19646
+ 112 19642
+ 17 19648
= 19649 25
= 19648 1
+ 17 19630
+ 5 19652
+ 112 19641
+ 17 19654
= 19655 25
= 19654 1
+ 17 19629
+ 5 19658
+ 112 19640
+ 17 19660
= 19661 25
= 19660 1
+ 17 19628
+ 5 19664
+ 112 19639
+ 17 19666
= 19667 25
= 19666 1
+ 17 19627
+ 5 19670
+ 112 19638
+ 17 19672
= 19673 25
= 19672 1
+ 17 19626
+ 5 19676
+ 112 19637
+ 17 19678
= 19679 25
= 19678 1
+ 17 19625
+ 5 19682
+ 112 19636
+ 17 19684
= 19685 25
= 19684 1
+ 17 19624
+ 5 19688
+ 112 19635
+ 17 19690
= 19691 25
= 19690 1
+ 17 19623
+ 5 19694
+ 112 19634
+ 17 19696
= 19697 25
spec 14389 16566 14390
refl 19695
law 19700
subst 19698 19694 19495 19699 19701
spec 14389 19623 14390
subst 19693 19695 19496 19702 19703
refl 19689
law 19705
subst 19692 19688 19496 19704 19706
spec 14389 19624 14390
subst 19687 19689 19497 19707 19708
refl 19683
law 19710
subst 19686 19682 19497 19709 19711
spec 14389 19625 14390
subst 19681 19683 19498 19712 19713
refl 19677
law 19715
subst 19680 19676 19498 19714 19716
spec 14389 19626 14390
subst 19675 19677 19499 19717 19718
refl 19671
law 19720
subst 19674 19670 19499 19719 19721
spec 14389 19627 14390
subst 19669 19671 19500 19722 19723
refl 19665
law 19725
subst 19668 19664 19500 19724 19726
spec 14389 19628 14390
subst 19663 19665 19501 19727 19728
refl 19659
law 19730
subst 19662 19658 19501 19729 19731
spec 14389 19629 14390
subst 19657 19659 19502 19732 19733
refl 19653
law 19735
subst 19656 19652 19502 19734 19736
spec 14389 19630 14390
subst 19651 19653 19503 19737 19738
refl 19647
law 19740
subst 19650 19646 19503 19739 19741
spec 14389 19631 14390
subst 19645 19647 19504 19742 19743
+ 16566 16305
+ 17 19745
+ 16597 4411
+ 112 19747
= 19748 2792
= 19747 1
+ 5 16565
+ 5 19751
+ 5 19752
+ 5 19753
+ 5 19754
+ 5 19755
+ 5 19756
+ 5 19757
+ 5 19758
+ 5 19759
+ 17 19760
+ 17 16596
+ 17 19762
+ 17 19763
+ 17 19764
+ 17 19765
+ 17 19766
+ 17 19767
+ 17 19768
+ 17 19769
+ 17 19770
+ 112 19771
= 19772 1
+ 17 19759
+ 5 19774
+ 112 19770
+ 17 19776
= 19777 25
= 19776 1
+ 17 19758
+ 5 19780
+ 112 19769
+ 17 19782
= 19783 25
= 19782 1
+ 17 19757
+ 5 19786
+ 112 19768
+ 17 19788
= 19789 25
= 19788 1
+ 17 19756
+ 5 19792
+ 112 19767
+ 17 19794
= 19795 25
= 19794 1
+ 17 19755
+ 5 19798
+ 112 19766
+ 17 19800
= 19801 25
= 19800 1
+ 17 19754
+ 5 19804
+ 112 19765
+ 17 19806
= 19807 25
= 19806 1
+ 17 19753
+ 5 19810
+ 112 19764
+ 17 19812
= 19813 25
= 19812 1
+ 17 19752
+ 5 19816
+ 112 19763
+ 17 19818
= 19819 25
= 19818 1
+ 17 19751
+ 5 19822
+ 112 19762
+ 17 19824
= 19825 25
spec 14389 16565 14390
refl 19823
law 19828
subst 19826 19822 19623 19827 19829
spec 14389 19751 14390
subst 19821 19823 19624 19830 19831
refl 19817
law 19833
subst 19820 19816 19624 19832 19834
spec 14389 19752 14390
subst 19815 19817 19625 19835 19836
refl 19811
law 19838
subst 19814 19810 19625 19837 19839
spec 14389 19753 14390
subst 19809 19811 19626 19840 19841
refl 19805
law 19843
subst 19808 19804 19626 19842 19844
spec 14389 19754 14390
subst 19803 19805 19627 19845 19846
refl 19799
law 19848
subst 19802 19798 19627 19847 19849
spec 14389 19755 14390
subst 19797 19799 19628 19850 19851
refl 19793
law 19853
subst 19796 19792 19628 19852 19854
spec 14389 19756 14390
subst 19791 19793 19629 19855 19856
refl 19787
law 19858
subst 19790 19786 19629 19857 19859
spec 14389 19757 14390
subst 19785 19787 19630 19860 19861
refl 19781
law 19863
subst 19784 19780 19630 19862 19864
spec 14389 19758 14390
subst 19779 19781 19631 19865 19866
refl 19775
law 19868
subst 19778 19774 19631 19867 19869
spec 14389 19759 14390
subst 19773 19775 19632 19870 19871
+ 16565 16305
+ 17 19873
+ 16596 4411
+ 112 19875
= 19876 2792
= 19875 1
+ 5 16564
+ 5 19879
+ 5 19880
+ 5 19881
+ 5 19882
+ 5 19883
+ 5 19884
+ 5 19885
+ 5 19886
+ 5 19887
+ 17 19888
+ 17 16595
+ 17 19890
+ 17 19891
+ 17 19892
+ 17 19893
+ 17 19894
+ 17 19895
+ 17 19896
+ 17 19897
+ 17 19898
+ 112 19899
= 19900 1
+ 17 19887
+ 5 19902
+ 112 19898
+ 17 19904
= 19905 25
= 19904 1
+ 17 19886
+ 5 19908
+ 112 19897
+ 17 19910
= 19911 25
= 19910 1
+ 17 19885
+ 5 19914
+ 112 19896
+ 17 19916
= 19917 25
= 19916 1
+ 17 19884
+ 5 19920
+ 112 19895
+ 17 19922
= 19923 25
= 19922 1
+ 17 19883
+ 5 19926
+ 112 19894
+ 17 19928
= 19929 25
= 19928 1
+ 17 19882
+ 5 19932
+ 112 19893
+ 17 19934
= 19935 25
= 19934 1
+ 17 19881
+ 5 19938
+ 112 19892
+ 17 19940
= 19941 25
= 19940 1
+ 17 19880
+ 5 19944
+ 112 19891
+ 17 19946
= 19947 25
= 19946 1
+ 17 19879
+ 5 19950
+ 112 19890
+ 17 19952
= 19953 25
spec 14389 16564 14390
refl 19951
law 19956
subst 19954 19950 19751 19955 19957
spec 14389 19879 14390
subst 19949 19951 19752 19958 19959
refl 19945
law 19961
subst 19948 19944 19752 19960 19962
spec 14389 19880 14390
subst 19943 19945 19753 19963 19964
refl 19939
law 19966
subst 19942 19938 19753 19965 19967
spec 14389 19881 14390
subst 19937 19939 19754 19968 19969
refl 19933
law 19971
subst 19936 19932 19754 19970 19972
spec 14389 19882 14390
subst 19931 19933 19755 19973 19974
refl 19927
law 19976
subst 19930 19926 19755 19975 19977
spec 14389 19883 14390
subst 19925 19927 19756 19978 19979
refl 19921
law 19981
subst 19924 19920 19756 19980 19982
spec 14389 19884 14390
subst 19919 19921 19757 19983 19984
refl 19915
law 19986
subst 19918 19914 19757 19985 19987
spec 14389 19885 14390
subst 19913 19915 19758 19988 19989
refl 19909
law 19991
subst 19912 19908 19758 19990 19992
spec 14389 19886 14390
subst 19907 19909 19759 19993 19994
refl 19903
law 19996
subst 19906 19902 19759 19995 19997
spec 14389 19887 14390
subst 19901 19903 19760 19998 19999
+ 16564 16305
+ 17 20001
+ 16595 4411
+ 112 20003
= 20004 2792
= 20003 1
+ 5 5060
+ 5 20007
+ 5 20008
+ 5 20009
+ 5 20010
+ 5 20011
+ 5 20012
+ 5 20013
+ 5 20014
+ 5 20015
+ 17 20016
+ 17 16594
+ 17 20018
+ 17 20019
+ 17 20020
+ 17 20021
+ 17 20022
+ 17 20023
+ 17 20024
+ 17 20025
+ 17 20026
+ 112 20027
= 20028 1
+ 17 20015
+ 5 20030
+ 112 20026
+ 17 20032
= 20033 25
= 20032 1
+ 17 20014
+ 5 20036
+ 112 20025
+ 17 20038
= 20039 25
= 20038 1
+ 17 20013
+ 5 20042
+ 112 20024
+ 17 20044
= 20045 25
= 20044 1
+ 17 20012
+ 5 20048
+ 112 20023
+ 17 20050
= 20051 25
= 20050 1
+ 17 20011
+ 5 20054
+ 112 20022
+ 17 20056
= 20057 25
= 20056 1
+ 17 20010
+ 5 20060
+ 112 20021
+ 17 20062
= 20063 25
= 20062 1
+ 17 20009
+ 5 20066
+ 112 20020
+ 17 20068
= 20069 25
= 20068 1
+ 17 20008
+ 5 20072
+ 112 20019
+ 17 20074
= 20075 25
= 20074 1
+ 17 20007
+ 5 20078
+ 112 20018
+ 17 20080
= 20081 25
spec 14389 5060 14390
refl 20079
law 20084
subst 20082 20078 19879 20083 20085
spec 14389 20007 14390
subst 20077 20079 19880 20086 20087
refl 20073
law 20089
subst 20076 20072 19880 20088 20090
spec 14389 20008 14390
subst 20071 20073 19881 20091 20092
refl 20067
law 20094
subst 20070 20066 19881 20093 20095
spec 14389 20009 14390
subst 20065 20067 19882 20096 20097
refl 20061
law 20099
subst 20064 20060 19882 20098 20100
spec 14389 20010 14390
subst 20059 20061 19883 20101 20102
refl 20055
law 20104
subst 20058 20054 19883 20103 20105
spec 14389 20011 14390
subst 20053 20055 19884 20106 20107
refl 20049
law 20109
subst 20052 20048 19884 20108 20110
spec 14389 20012 14390
subst 20047 20049 19885 20111 20112
refl 20043
law 20114
subst 20046 20042 19885 20113 20115
spec 14389 20013 14390
subst 20041 20043 19886 20116 20117
refl 20037
law 20119
subst 20040 20036 19886 20118 20120
spec 14389 20014 14390
subst 20035 20037 19887 20121 20122
refl 20031
law 20124
subst 20034 20030 19887 20123 20125
spec 14389 20015 14390
subst 20029 20031 19888 20126 20127
+ 5060 16305
+ 17 20129
+ 16594 4411
+ 112 20131
= 20132 2792
= 20131 1
+ 5 5059
+ 5 20135
+ 5 20136
+ 5 20137
+ 5 20138
+ 5 20139
+ 5 20140
+ 5 20141
+ 5 20142
+ 5 20143
+ 112 20144
+ 17 16593
+ 17 20146
+ 17 20147
+ 17 20148
+ 17 20149
+ 17 20150
+ 17 20151
+ 17 20152
+ 17 20153
+ 17 20154
+ 109 20155
= 20156 1
+ 112 20143
+ 5 20158
+ 109 20154
+ 17 20160
= 20161 25
= 20160 1
+ 112 20142
+ 5 20164
+ 109 20153
+ 17 20166
= 20167 25
= 20166 1
+ 112 20141
+ 5 20170
+ 109 20152
+ 17 20172
= 20173 25
= 20172 1
+ 112 20140
+ 5 20176
+ 109 20151
+ 17 20178
= 20179 25
= 20178 1
+ 112 20139
+ 5 20182
+ 109 20150
+ 17 20184
= 20185 25
= 20184 1
+ 112 20138
+ 5 20188
+ 109 20149
+ 17 20190
= 20191 25
= 20190 1
+ 112 20137
+ 5 20194
+ 109 20148
+ 17 20196
= 20197 25
= 20196 1
+ 112 20136
+ 5 20200
+ 109 20147
+ 17 20202
= 20203 25
= 20202 1
+ 112 20135
+ 5 20206
+ 109 20146
+ 17 20208
= 20209 25
+ 109 25
+ 17 2796
= 20211 20212
spec 3718 5 3719
spec 20213 5059 20214
refl 20207
law 20216
subst 20210 20206 20007 20215 20217
spec 20213 20135 20214
subst 20205 20207 20008 20218 20219
refl 20201
law 20221
subst 20204 20200 20008 20220 20222
spec 20213 20136 20214
subst 20199 20201 20009 20223 20224
refl 20195
law 20226
subst 20198 20194 20009 20225 20227
spec 20213 20137 20214
subst 20193 20195 20010 20228 20229
refl 20189
law 20231
subst 20192 20188 20010 20230 20232
spec 20213 20138 20214
subst 20187 20189 20011 20233 20234
refl 20183
law 20236
subst 20186 20182 20011 20235 20237
spec 20213 20139 20214
subst 20181 20183 20012 20238 20239
refl 20177
law 20241
subst 20180 20176 20012 20240 20242
spec 20213 20140 20214
subst 20175 20177 20013 20243 20244
refl 20171
law 20246
subst 20174 20170 20013 20245 20247
spec 20213 20141 20214
subst 20169 20171 20014 20248 20249
refl 20165
law 20251
subst 20168 20164 20014 20250 20252
spec 20213 20142 20214
subst 20163 20165 20015 20253 20254
refl 20159
law 20256
subst 20162 20158 20015 20255 20257
spec 20213 20143 20214
subst 20157 20159 20016 20258 20259
+ 5059 16305
+ 112 20261
+ 16593 4411
+ 109 20263
= 20264 2796
= 20263 1
+ 5 5058
+ 5 20267
+ 5 20268
+ 5 20269
+ 5 20270
+ 5 20271
+ 5 20272
+ 5 20273
+ 5 20274
+ 5 20275
+ 112 20276
+ 17 16592
+ 17 20278
+ 17 20279
+ 17 20280
+ 17 20281
+ 17 20282
+ 17 20283
+ 17 20284
+ 17 20285
+ 17 20286
+ 109 20287
= 20288 1
+ 112 20275
+ 5 20290
+ 109 20286
+ 17 20292
= 20293 25
= 20292 1
+ 112 20274
+ 5 20296
+ 109 20285
+ 17 20298
= 20299 25
= 20298 1
+ 112 20273
+ 5 20302
+ 109 20284
+ 17 20304
= 20305 25
= 20304 1
+ 112 20272
+ 5 20308
+ 109 20283
+ 17 20310
= 20311 25
= 20310 1
+ 112 20271
+ 5 20314
+ 109 20282
+ 17 20316
= 20317 25
= 20316 1
+ 112 20270
+ 5 20320
+ 109 20281
+ 17 20322
= 20323 25
= 20322 1
+ 112 20269
+ 5 20326
+ 109 20280
+ 17 20328
= 20329 25
= 20328 1
+ 112 20268
+ 5 20332
+ 109 20279
+ 17 20334
= 20335 25
= 20334 1
+ 112 20267
+ 5 20338
+ 109 20278
+ 17 20340
= 20341 25
spec 20213 5058 20214
refl 20339
law 20344
subst 20342 20338 20135 20343 20345
spec 20213 20267 20214
subst 20337 20339 20136 20346 20347
refl 20333
law 20349
subst 20336 20332 20136 20348 20350
spec 20213 20268 20214
subst 20331 20333 20137 20351 20352
refl 20327
law 20354
subst 20330 20326 20137 20353 20355
spec 20213 20269 20214
subst 20325 20327 20138 20356 20357
refl 20321
law 20359
subst 20324 20320 20138 20358 20360
spec 20213 20270 20214
subst 20319 20321 20139 20361 20362
refl 20315
law 20364
subst 20318 20314 20139 20363 20365
spec 20213 20271 20214
subst 20313 20315 20140 20366 20367
refl 20309
law 20369
subst 20312 20308 20140 20368 20370
spec 20213 20272 20214
subst 20307 20309 20141 20371 20372
refl 20303
law 20374
subst 20306 20302 20141 20373 20375
spec 20213 20273 20214
subst 20301 20303 20142 20376 20377
refl 20297
law 20379
subst 20300 20296 20142 20378 20380
spec 20213 20274 20214
subst 20295 20297 20143 20381 20382
refl 20291
law 20384
subst 20294 20290 20143 20383 20385
spec 20213 20275 20214
subst 20289 20291 20144 20386 20387
+ 5058 16305
+ 112 20389
+ 16592 4411
+ 109 20391
= 20392 2796
= 20391 1
+ 5 5715
+ 5 20395
+ 5 20396
+ 5 20397
+ 5 20398
+ 5 20399
+ 5 20400
+ 5 20401
+ 5 20402
+ 112 20403
+ 17 16591
+ 17 20405
+ 17 20406
+ 17 20407
+ 17 20408
+ 17 20409
+ 17 20410
+ 17 20411
+ 17 20412
+ 17 20413
+ 109 20414
= 20415 1
+ 112 20402
+ 5 20417
+ 109 20413
+ 17 20419
= 20420 25
= 20419 1
+ 112 20401
+ 5 20423
+ 109 20412
+ 17 20425
= 20426 25
= 20425 1
+ 112 20400
+ 5 20429
+ 109 20411
+ 17 20431
= 20432 25
= 20431 1
+ 112 20399
+ 5 20435
+ 109 20410
+ 17 20437
= 20438 25
= 20437 1
+ 112 20398
+ 5 20441
+ 109 20409
+ 17 20443
= 20444 25
= 20443 1
+ 112 20397
+ 5 20447
+ 109 20408
+ 17 20449
= 20450 25
= 20449 1
+ 112 20396
+ 5 20453
+ 109 20407
+ 17 20455
= 20456 25
= 20455 1
+ 112 20395
+ 5 20459
+ 109 20406
+ 17 20461
= 20462 25
= 20461 1
+ 112 5715
+ 5 20465
+ 109 20405
+ 17 20467
= 20468 25
spec 20213 5057 20214
refl 20466
law 20471
subst 20469 20465 20267 20470 20472
spec 20213 5715 20214
subst 20464 20466 20268 20473 20474
refl 20460
law 20476
subst 20463 20459 20268 20475 20477
spec 20213 20395 20214
subst 20458 20460 20269 20478 20479
refl 20454
law 20481
subst 20457 20453 20269 20480 20482
spec 20213 20396 20214
subst 20452 20454 20270 20483 20484
refl 20448
law 20486
subst 20451 20447 20270 20485 20487
spec 20213 20397 20214
subst 20446 20448 20271 20488 20489
refl 20442
law 20491
subst 20445 20441 20271 20490 20492
spec 20213 20398 20214
subst 20440 20442 20272 20493 20494
refl 20436
law 20496
subst 20439 20435 20272 20495 20497
spec 20213 20399 20214
subst 20434 20436 20273 20498 20499
refl 20430
law 20501
subst 20433 20429 20273 20500 20502
spec 20213 20400 20214
subst 20428 20430 20274 20503 20504
refl 20424
law 20506
subst 20427 20423 20274 20505 20507
spec 20213 20401 20214
subst 20422 20424 20275 20508 20509
refl 20418
law 20511
subst 20421 20417 20275 20510 20512
spec 20213 20402 20214
subst 20416 20418 20276 20513 20514
+ 5057 16305
+ 112 20516
+ 16591 4411
+ 109 20518
= 20519 2796
= 20518 1
+ 5 14380
+ 5 20522
+ 5 20523
+ 5 20524
+ 5 20525
+ 5 20526
+ 5 20527
+ 5 20528
+ 5 20529
+ 112 20530
+ 17 16590
+ 17 20532
+ 17 20533
+ 17 20534
+ 17 20535
+ 17 20536
+ 17 20537
+ 17 20538
+ 17 20539
+ 17 20540
+ 109 20541
= 20542 1
+ 112 20529
+ 5 20544
+ 109 20540
+ 17 20546
= 20547 25
= 20546 1
+ 112 20528
+ 5 20550
+ 109 20539
+ 17 20552
= 20553 25
= 20552 1
+ 112 20527
+ 5 20556
+ 109 20538
+ 17 20558
= 20559 25
= 20558 1
+ 112 20526
+ 5 20562
+ 109 20537
+ 17 20564
= 20565 25
= 20564 1
+ 112 20525
+ 5 20568
+ 109 20536
+ 17 20570
= 20571 25
= 20570 1
+ 112 20524
+ 5 20574
+ 109 20535
+ 17 20576
= 20577 25
= 20576 1
+ 112 20523
+ 5 20580
+ 109 20534
+ 17 20582
= 20583 25
= 20582 1
+ 112 20522
+ 5 20586
+ 109 20533
+ 17 20588
= 20589 25
= 20588 1
+ 112 14380
+ 5 20592
+ 109 20532
+ 17 20594
= 20595 25
spec 20213 5056 20214
refl 20593
law 20598
subst 20596 20592 5715 20597 20599
spec 20213 14380 20214
subst 20591 20593 20395 20600 20601
refl 20587
law 20603
subst 20590 20586 20395 20602 20604
spec 20213 20522 20214
subst 20585 20587 20396 20605 20606
refl 20581
law 20608
subst 20584 20580 20396 20607 20609
spec 20213 20523 20214
subst 20579 20581 20397 20610 20611
refl 20575
law 20613
subst 20578 20574 20397 20612 20614
spec 20213 20524 20214
subst 20573 20575 20398 20615 20616
refl 20569
law 20618
subst 20572 20568 20398 20617 20619
spec 20213 20525 20214
subst 20567 20569 20399 20620 20621
refl 20563
law 20623
subst 20566 20562 20399 20622 20624
spec 20213 20526 20214
subst 20561 20563 20400 20625 20626
refl 20557
law 20628
subst 20560 20556 20400 20627 20629
spec 20213 20527 20214
subst 20555 20557 20401 20630 20631
refl 20551
law 20633
subst 20554 20550 20401 20632 20634
spec 20213 20528 20214
subst 20549 20551 20402 20635 20636
refl 20545
law 20638
subst 20548 20544 20402 20637 20639
spec 20213 20529 20214
subst 20543 20545 20403 20640 20641
+ 5056 16305
+ 112 20643
+ 16590 4411
+ 109 20645
= 20646 2796
= 20645 1
+ 112 16147
+ 109 16158
= 20650 1
+ 112 16146
+ 5 20652
+ 109 16157
+ 17 20654
= 20655 25
= 20654 1
+ 112 16145
+ 5 20658
+ 109 16156
+ 17 20660
= 20661 25
= 20660 1
+ 112 16144
+ 5 20664
+ 109 16155
+ 17 20666
= 20667 25
= 20666 1
+ 112 3993
+ 5 20670
+ 109 16154
+ 17 20672
= 20673 25
= 20672 1
+ 112 3992
+ 5 20676
+ 109 16153
+ 17 20678
= 20679 25
= 20678 1
+ 112 3991
+ 5 20682
+ 109 16152
+ 17 20684
= 20685 25
= 20684 1
+ 112 3990
+ 5 20688
+ 109 16151
+ 17 20690
= 20691 25
= 20690 1
+ 112 3989
+ 5 20694
+ 109 16150
+ 17 20696
= 20697 25
= 20696 1
+ 112 3988
+ 5 20700
+ 109 16149
+ 17 20702
= 20703 25
spec 20213 109 20214
refl 20701
law 20706
subst 20704 20700 14380 20705 20707
spec 20213 3988 20214
subst 20699 20701 20522 20708 20709
refl 20695
law 20711
subst 20698 20694 20522 20710 20712
spec 20213 3989 20214
subst 20693 20695 20523 20713 20714
refl 20689
law 20716
subst 20692 20688 20523 20715 20717
spec 20213 3990 20214
subst 20687 20689 20524 20718 20719
refl 20683
law 20721
subst 20686 20682 20524 20720 20722
spec 20213 3991 20214
subst 20681 20683 20525 20723 20724
refl 20677
law 20726
subst 20680 20676 20525 20725 20727
spec 20213 3992 20214
subst 20675 20677 20526 20728 20729
refl 20671
law 20731
subst 20674 20670 20526 20730 20732
spec 20213 3993 20214
subst 20669 20671 20527 20733 20734
refl 20665
law 20736
subst 20668 20664 20527 20735 20737
spec 20213 16144 20214
subst 20663 20665 20528 20738 20739
refl 20659
law 20741
subst 20662 20658 20528 20740 20742
spec 20213 16145 20214
subst 20657 20659 20529 20743 20744
refl 20653
law 20746
subst 20656 20652 20529 20745 20747
spec 20213 16146 20214
subst 20651 20653 20530 20748 20749
+ 112 16306
+ 109 16307
= 20752 2796
refl 20751
law 20754
subst 20753 16306 16147 16402 20755
spec 16796 16305 16797
subst 20648 20751 20649 20756 20757
subst 20648 20649 20530 20750 20758
refl 20644
law 20760
subst 20647 20643 20530 20759 20761
spec 16804 16305 16805
subst 20521 20644 20531 20762 20763
subst 20521 20531 20403 20642 20764
refl 20517
law 20766
subst 20520 20516 20403 20765 20767
spec 16813 16305 16814
subst 20394 20517 20404 20768 20769
subst 20394 20404 20276 20515 20770
refl 20390
law 20772
subst 20393 20389 20276 20771 20773
spec 16822 16305 16823
subst 20266 20390 20277 20774 20775
subst 20266 20277 20144 20388 20776
refl 20262
law 20778
subst 20265 20261 20144 20777 20779
spec 16831 16305 16832
subst 20134 20262 20145 20780 20781
subst 20134 20145 20016 20260 20782
refl 20130
law 20784
subst 20133 20129 20016 20783 20785
spec 16840 16305 16841
subst 20006 20130 20017 20786 20787
subst 20006 20017 19888 20128 20788
refl 20002
law 20790
subst 20005 20001 19888 20789 20791
spec 16849 16305 16850
subst 19878 20002 19889 20792 20793
subst 19878 19889 19760 20000 20794
refl 19874
law 20796
subst 19877 19873 19760 20795 20797
spec 16858 16305 16859
subst 19750 19874 19761 20798 20799
subst 19750 19761 19632 19872 20800
refl 19746
law 20802
subst 19749 19745 19632 20801 20803
spec 16867 16305 16868
subst 19622 19746 19633 20804 20805
subst 19622 19633 19504 19744 20806
refl 19618
law 20808
subst 19621 19617 19504 20807 20809
spec 16876 16305 16877
subst 19494 19618 19505 20810 20811
subst 19494 19505 19376 19616 20812
refl 19490
law 20814
subst 19493 19489 19376 20813 20815
spec 16885 16305 16886
subst 19366 19490 19377 20816 20817
subst 19366 19377 19248 19488 20818
refl 19362
law 20820
subst 19365 19361 19248 20819 20821
spec 16894 16305 16895
subst 19238 19362 19249 20822 20823
subst 19238 19249 19120 19360 20824
refl 19234
law 20826
subst 19237 19233 19120 20825 20827
spec 16903 16305 16904
subst 19110 19234 19121 20828 20829
subst 19110 19121 18992 19232 20830
refl 19106
law 20832
subst 19109 19105 18992 20831 20833
spec 16912 16305 16913
subst 18982 19106 18993 20834 20835
subst 18982 18993 18864 19104 20836
refl 18978
law 20838
subst 18981 18977 18864 20837 20839
spec 16921 16305 16922
subst 18854 18978 18865 20840 20841
subst 18854 18865 16583 18976 20842
+ 16573 117
+ 16604 115
= 20845 16919
refl 20844
law 20847
subst 20846 117 16305 16549 20848
+ 1 115
= 472 20850
= 471 1
+ 5060 4411
+ 16594 4418
= 20854 1
+ 17 5059
+ 17 20856
+ 17 20857
+ 17 20858
+ 17 20859
+ 17 20860
+ 17 20861
+ 17 20862
+ 17 20863
+ 17 20864
+ 112 20865
+ 112 16593
+ 112 20867
+ 112 20868
+ 112 20869
+ 112 20870
+ 112 20871
+ 112 20872
+ 112 20873
+ 112 20874
+ 112 20875
+ 109 20876
= 20877 1
+ 112 20864
+ 17 20879
+ 109 20875
+ 112 20881
= 20882 2792
= 20881 1
+ 112 20863
+ 17 20885
+ 109 20874
+ 112 20887
= 20888 2792
= 20887 1
+ 112 20862
+ 17 20891
+ 109 20873
+ 112 20893
= 20894 2792
= 20893 1
+ 112 20861
+ 17 20897
+ 109 20872
+ 112 20899
= 20900 2792
= 20899 1
+ 112 20860
+ 17 20903
+ 109 20871
+ 112 20905
= 20906 2792
= 20905 1
+ 112 20859
+ 17 20909
+ 109 20870
+ 112 20911
= 20912 2792
= 20911 1
+ 112 20858
+ 17 20915
+ 109 20869
+ 112 20917
= 20918 2792
= 20917 1
+ 112 20857
+ 17 20921
+ 109 20868
+ 112 20923
= 20924 2792
= 20923 1
+ 112 20856
+ 17 20927
+ 109 20867
+ 112 20929
= 20930 2792
spec 4517 5059 4518
refl 20928
law 20933
subst 20931 20927 16564 20932 20934
spec 4517 20856 4518
subst 20926 20928 16565 20935 20936
refl 20922
law 20938
subst 20925 20921 16565 20937 20939
spec 4517 20857 4518
subst 20920 20922 16566 20940 20941
refl 20916
law 20943
subst 20919 20915 16566 20942 20944
spec 4517 20858 4518
subst 20914 20916 16567 20945 20946
refl 20910
law 20948
subst 20913 20909 16567 20947 20949
spec 4517 20859 4518
subst 20908 20910 16568 20950 20951
refl 20904
law 20953
subst 20907 20903 16568 20952 20954
spec 4517 20860 4518
subst 20902 20904 16569 20955 20956
refl 20898
law 20958
subst 20901 20897 16569 20957 20959
spec 4517 20861 4518
subst 20896 20898 16570 20960 20961
refl 20892
law 20963
subst 20895 20891 16570 20962 20964
spec 4517 20862 4518
subst 20890 20892 16571 20965 20966
refl 20886
law 20968
subst 20889 20885 16571 20967 20969
spec 4517 20863 4518
subst 20884 20886 16572 20970 20971
refl 20880
law 20973
subst 20883 20879 16572 20972 20974
spec 4517 20864 4518
subst 20878 20880 16573 20975 20976
+ 5059 4411
+ 112 20978
+ 16593 4418
+ 109 20980
= 20981 2796
= 20980 1
+ 17 5058
+ 17 20984
+ 17 20985
+ 17 20986
+ 17 20987
+ 17 20988
+ 17 20989
+ 17 20990
+ 17 20991
+ 17 20992
+ 112 20993
+ 112 16592
+ 112 20995
+ 112 20996
+ 112 20997
+ 112 20998
+ 112 20999
+ 112 21000
+ 112 21001
+ 112 21002
+ 112 21003
+ 109 21004
= 21005 1
+ 112 20992
+ 17 21007
+ 109 21003
+ 112 21009
= 21010 2792
= 21009 1
+ 112 20991
+ 17 21013
+ 109 21002
+ 112 21015
= 21016 2792
= 21015 1
+ 112 20990
+ 17 21019
+ 109 21001
+ 112 21021
= 21022 2792
= 21021 1
+ 112 20989
+ 17 21025
+ 109 21000
+ 112 21027
= 21028 2792
= 21027 1
+ 112 20988
+ 17 21031
+ 109 20999
+ 112 21033
= 21034 2792
= 21033 1
+ 112 20987
+ 17 21037
+ 109 20998
+ 112 21039
= 21040 2792
= 21039 1
+ 112 20986
+ 17 21043
+ 109 20997
+ 112 21045
= 21046 2792
= 21045 1
+ 112 20985
+ 17 21049
+ 109 20996
+ 112 21051
= 21052 2792
= 21051 1
+ 112 20984
+ 17 21055
+ 109 20995
+ 112 21057
= 21058 2792
spec 4517 5058 4518
refl 21056
law 21061
subst 21059 21055 20856 21060 21062
spec 4517 20984 4518
subst 21054 21056 20857 21063 21064
refl 21050
law 21066
subst 21053 21049 20857 21065 21067
spec 4517 20985 4518
subst 21048 21050 20858 21068 21069
refl 21044
law 21071
subst 21047 21043 20858 21070 21072
spec 4517 20986 4518
subst 21042 21044 20859 21073 21074
refl 21038
law 21076
subst 21041 21037 20859 21075 21077
spec 4517 20987 4518
subst 21036 21038 20860 21078 21079
refl 21032
law 21081
subst 21035 21031 20860 21080 21082
spec 4517 20988 4518
subst 21030 21032 20861 21083 21084
refl 21026
law 21086
subst 21029 21025 20861 21085 21087
spec 4517 20989 4518
subst 21024 21026 20862 21088 21089
refl 21020
law 21091
subst 21023 21019 20862 21090 21092
spec 4517 20990 4518
subst 21018 21020 20863 21093 21094
refl 21014
law 21096
subst 21017 21013 20863 21095 21097
spec 4517 20991 4518
subst 21012 21014 20864 21098 21099
refl 21008
law 21101
subst 21011 21007 20864 21100 21102
spec 4517 20992 4518
subst 21006 21008 20865 21103 21104
+ 5058 4411
+ 112 21106
+ 16592 4418
+ 109 21108
= 21109 2796
= 21108 1
+ 17 5057
+ 17 21112
+ 17 21113
+ 17 21114
+ 17 21115
+ 17 21116
+ 17 21117
+ 17 21118
+ 17 21119
+ 17 21120
+ 112 21121
+ 112 16591
+ 112 21123
+ 112 21124
+ 112 21125
+ 112 21126
+ 112 21127
+ 112 21128
+ 112 21129
+ 112 21130
+ 112 21131
+ 109 21132
= 21133 1
+ 112 21120
+ 17 21135
+ 109 21131
+ 112 21137
= 21138 2792
= 21137 1
+ 112 21119
+ 17 21141
+ 109 21130
+ 112 21143
= 21144 2792
= 21143 1
+ 112 21118
+ 17 21147
+ 109 21129
+ 112 21149
= 21150 2792
= 21149 1
+ 112 21117
+ 17 21153
+ 109 21128
+ 112 21155
= 21156 2792
= 21155 1
+ 112 21116
+ 17 21159
+ 109 21127
+ 112 21161
= 21162 2792
= 21161 1
+ 112 21115
+ 17 21165
+ 109 21126
+ 112 21167
= 21168 2792
= 21167 1
+ 112 21114
+ 17 21171
+ 109 21125
+ 112 21173
= 21174 2792
= 21173 1
+ 112 21113
+ 17 21177
+ 109 21124
+ 112 21179
= 21180 2792
= 21179 1
+ 112 21112
+ 17 21183
+ 109 21123
+ 112 21185
= 21186 2792
spec 4517 5057 4518
refl 21184
law 21189
subst 21187 21183 20984 21188 21190
spec 4517 21112 4518
subst 21182 21184 20985 21191 21192
refl 21178
law 21194
subst 21181 21177 20985 21193 21195
spec 4517 21113 4518
subst 21176 21178 20986 21196 21197
refl 21172
law 21199
subst 21175 21171 20986 21198 21200
spec 4517 21114 4518
subst 21170 21172 20987 21201 21202
refl 21166
law 21204
subst 21169 21165 20987 21203 21205
spec 4517 21115 4518
subst 21164 21166 20988 21206 21207
refl 21160
law 21209
subst 21163 21159 20988 21208 21210
spec 4517 21116 4518
subst 21158 21160 20989 21211 21212
refl 21154
law 21214
subst 21157 21153 20989 21213 21215
spec 4517 21117 4518
subst 21152 21154 20990 21216 21217
refl 21148
law 21219
subst 21151 21147 20990 21218 21220
spec 4517 21118 4518
subst 21146 21148 20991 21221 21222
refl 21142
law 21224
subst 21145 21141 20991 21223 21225
spec 4517 21119 4518
subst 21140 21142 20992 21226 21227
refl 21136
law 21229
subst 21139 21135 20992 21228 21230
spec 4517 21120 4518
subst 21134 21136 20993 21231 21232
+ 5057 4411
+ 112 21234
+ 16591 4418
+ 109 21236
= 21237 2796
= 21236 1
+ 17 5056
+ 17 21240
+ 17 21241
+ 17 21242
+ 17 21243
+ 17 21244
+ 17 21245
+ 17 21246
+ 17 21247
+ 17 21248
+ 112 21249
+ 112 16590
+ 112 21251
+ 112 21252
+ 112 21253
+ 112 21254
+ 112 21255
+ 112 21256
+ 112 21257
+ 112 21258
+ 112 21259
+ 109 21260
= 21261 1
+ 112 21248
+ 17 21263
+ 109 21259
+ 112 21265
= 21266 2792
= 21265 1
+ 112 21247
+ 17 21269
+ 109 21258
+ 112 21271
= 21272 2792
= 21271 1
+ 112 21246
+ 17 21275
+ 109 21257
+ 112 21277
= 21278 2792
= 21277 1
+ 112 21245
+ 17 21281
+ 109 21256
+ 112 21283
= 21284 2792
= 21283 1
+ 112 21244
+ 17 21287
+ 109 21255
+ 112 21289
= 21290 2792
= 21289 1
+ 112 21243
+ 17 21293
+ 109 21254
+ 112 21295
= 21296 2792
= 21295 1
+ 112 21242
+ 17 21299
+ 109 21253
+ 112 21301
= 21302 2792
= 21301 1
+ 112 21241
+ 17 21305
+ 109 21252
+ 112 21307
= 21308 2792
= 21307 1
+ 112 21240
+ 17 21311
+ 109 21251
+ 112 21313
= 21314 2792
spec 4517 5056 4518
refl 21312
law 21317
subst 21315 21311 21112 21316 21318
spec 4517 21240 4518
subst 21310 21312 21113 21319 21320
refl 21306
law 21322
subst 21309 21305 21113 21321 21323
spec 4517 21241 4518
subst 21304 21306 21114 21324 21325
refl 21300
law 21327
subst 21303 21299 21114 21326 21328
spec 4517 21242 4518
subst 21298 21300 21115 21329 21330
refl 21294
law 21332
subst 21297 21293 21115 21331 21333
spec 4517 21243 4518
subst 21292 21294 21116 21334 21335
refl 21288
law 21337
subst 21291 21287 21116 21336 21338
spec 4517 21244 4518
subst 21286 21288 21117 21339 21340
refl 21282
law 21342
subst 21285 21281 21117 21341 21343
spec 4517 21245 4518
subst 21280 21282 21118 21344 21345
refl 21276
law 21347
subst 21279 21275 21118 21346 21348
spec 4517 21246 4518
subst 21274 21276 21119 21349 21350
refl 21270
law 21352
subst 21273 21269 21119 21351 21353
spec 4517 21247 4518
subst 21268 21270 21120 21354 21355
refl 21264
law 21357
subst 21267 21263 21120 21356 21358
spec 4517 21248 4518
subst 21262 21264 21121 21359 21360
+ 5056 4411
+ 112 21362
+ 16590 4418
+ 109 21364
= 21365 2796
= 21364 1
+ 17 14439
+ 17 21368
+ 17 21369
+ 17 21370
+ 17 21371
+ 17 21372
+ 17 21373
+ 17 21374
+ 17 21375
+ 112 21376
+ 112 106
+ 112 21378
+ 112 21379
+ 112 21380
+ 112 21381
+ 112 21382
+ 112 21383
+ 112 21384
+ 112 21385
+ 112 21386
+ 109 21387
= 21388 1
+ 112 21375
+ 17 21390
+ 109 21386
+ 112 21392
= 21393 2792
= 21392 1
+ 112 21374
+ 17 21396
+ 109 21385
+ 112 21398
= 21399 2792
= 21398 1
+ 112 21373
+ 17 21402
+ 109 21384
+ 112 21404
= 21405 2792
= 21404 1
+ 112 21372
+ 17 21408
+ 109 21383
+ 112 21410
= 21411 2792
= 21410 1
+ 112 21371
+ 17 21414
+ 109 21382
+ 112 21416
= 21417 2792
= 21416 1
+ 112 21370
+ 17 21420
+ 109 21381
+ 112 21422
= 21423 2792
= 21422 1
+ 112 21369
+ 17 21426
+ 109 21380
+ 112 21428
= 21429 2792
= 21428 1
+ 112 21368
+ 17 21432
+ 109 21379
+ 112 21434
= 21435 2792
= 21434 1
+ 17 14444
+ 109 21378
+ 112 21439
= 21440 2792
spec 4517 109 4518
refl 21438
law 21443
subst 21441 14444 21240 21442 21444
spec 4517 14439 4518
subst 21437 21438 21241 21445 21446
refl 21433
law 21448
subst 21436 21432 21241 21447 21449
spec 4517 21368 4518
subst 21431 21433 21242 21450 21451
refl 21427
law 21453
subst 21430 21426 21242 21452 21454
spec 4517 21369 4518
subst 21425 21427 21243 21455 21456
refl 21421
law 21458
subst 21424 21420 21243 21457 21459
spec 4517 21370 4518
subst 21419 21421 21244 21460 21461
refl 21415
law 21463
subst 21418 21414 21244 21462 21464
spec 4517 21371 4518
subst 21413 21415 21245 21465 21466
refl 21409
law 21468
subst 21412 21408 21245 21467 21469
spec 4517 21372 4518
subst 21407 21409 21246 21470 21471
refl 21403
law 21473
subst 21406 21402 21246 21472 21474
spec 4517 21373 4518
subst 21401 21403 21247 21475 21476
refl 21397
law 21478
subst 21400 21396 21247 21477 21479
spec 4517 21374 4518
subst 21395 21397 21248 21480 21481
refl 21391
law 21483
subst 21394 21390 21248 21482 21484
spec 4517 21375 4518
subst 21389 21391 21249 21485 21486
+ 109 4411
+ 112 21488
+ 106 4418
+ 109 21490
= 21491 2796
= 21490 1
+ 109 4410
+ 17 21494
+ 106 4417
+ 112 21496
= 21497 2792
= 21496 1
+ 109 4409
+ 17 21500
+ 106 4416
+ 112 21502
= 21503 2792
= 21502 1
+ 109 4408
+ 17 21506
+ 106 4415
+ 112 21508
= 21509 2792
= 21508 1
+ 109 4407
+ 17 21512
+ 106 2696
+ 112 21514
= 21515 2792
= 21514 1
+ 109 4406
+ 17 21518
+ 106 2695
+ 112 21520
= 21521 2792
= 21520 1
+ 109 4405
+ 17 21524
+ 106 2694
+ 112 21526
= 21527 2792
= 21526 1
+ 109 4404
+ 17 21530
+ 106 2693
+ 112 21532
= 21533 2792
= 21532 1
+ 109 4403
+ 17 21536
+ 106 2692
+ 112 21538
= 21539 2792
= 21538 1
+ 17 14392
+ 106 112
+ 112 21543
= 21544 2792
spec 16352 17 16353
refl 21542
law 21547
subst 21545 14392 14439 21546 21548
spec 15433 17 15434
subst 21541 21542 21368 21549 21550
refl 21537
law 21552
subst 21540 21536 21368 21551 21553
spec 15433 4403 15434
subst 21535 21537 21369 21554 21555
refl 21531
law 21557
subst 21534 21530 21369 21556 21558
spec 15433 4404 15434
subst 21529 21531 21370 21559 21560
refl 21525
law 21562
subst 21528 21524 21370 21561 21563
spec 15433 4405 15434
subst 21523 21525 21371 21564 21565
refl 21519
law 21567
subst 21522 21518 21371 21566 21568
spec 15433 4406 15434
subst 21517 21519 21372 21569 21570
refl 21513
law 21572
subst 21516 21512 21372 21571 21573
spec 15433 4407 15434
subst 21511 21513 21373 21574 21575
refl 21507
law 21577
subst 21510 21506 21373 21576 21578
spec 15433 4408 15434
subst 21505 21507 21374 21579 21580
refl 21501
law 21582
subst 21504 21500 21374 21581 21583
spec 15433 4409 15434
subst 21499 21501 21375 21584 21585
refl 21495
law 21587
subst 21498 21494 21375 21586 21588
spec 15433 4410 15434
subst 21493 21495 21376 21589 21590
refl 21489
law 21592
subst 21492 21488 21376 21591 21593
spec 16796 4411 16797
subst 21367 21489 21377 21594 21595
subst 21367 21377 21249 21487 21596
refl 21363
law 21598
subst 21366 21362 21249 21597 21599
spec 16804 4411 16805
subst 21239 21363 21250 21600 21601
subst 21239 21250 21121 21361 21602
refl 21235
law 21604
subst 21238 21234 21121 21603 21605
spec 16813 4411 16814
subst 21111 21235 21122 21606 21607
subst 21111 21122 20993 21233 21608
refl 21107
law 21610
subst 21110 21106 20993 21609 21611
spec 16822 4411 16823
subst 20983 21107 20994 21612 21613
subst 20983 20994 20865 21105 21614
refl 20979
law 21616
subst 20982 20978 20865 21615 21617
spec 16831 4411 16832
subst 20855 20979 20866 21618 21619
subst 20855 20866 16573 20977 21620
+ 5060 115
+ 16594 470
= 21623 16829
= 470 1
= 470 5598
refl 115
law 21627
subst 21626 99 829 1776 21628
subst 21625 5365 4411 5567 21629
refl 21622
law 21631
subst 21624 115 4411 21630 21632
+ 1 470
= 471 21634
= 469 1
+ 106 2726
= 21637 1
+ 106 2725
+ 109 21639
= 21640 2796
= 21639 1
+ 106 2724
+ 109 21643
= 21644 2796
= 21643 1
+ 106 2723
+ 109 21647
= 21648 2796
= 21647 1
+ 106 109
+ 109 21651
= 21652 2796
spec 16352 112 16353
refl 5259
law 21655
subst 21653 5258 5056 21654 21656
spec 15400 112 15406
subst 21650 5259 5057 21657 21658
refl 5254
law 21660
subst 21649 5253 5057 21659 21661
spec 15400 2692 15406
subst 21646 5254 5058 21662 21663
refl 5248
law 21665
subst 21645 5247 5058 21664 21666
spec 15400 2693 15406
subst 21642 5248 5059 21667 21668
refl 5242
law 21670
subst 21641 5241 5059 21669 21671
spec 15400 2694 15406
subst 21638 5242 5060 21672 21673
+ 109 113
+ 106 468
= 21676 3715
= 468 1
= 468 5696
refl 113
law 21680
subst 21679 91 824 1751 21681
subst 21678 5412 2695 5684 21682
refl 21675
law 21684
subst 21677 113 2695 21683 21685
+ 1 468
= 469 21687
= 467 1
+ 0 109
spec 3 109 441
= 467 2
spec 53 109 441
refl 111
law 21694
subst 21692 110 109 21693 21695
subst 21689 21690 109 21691 21696
refl 114
law 21698
subst 21688 111 109 21697 21699
subst 21636 21675 5235 21686 21700
subst 21636 5235 5060 21674 21701
refl 116
law 21703
subst 21635 114 5060 21702 21704
subst 20852 21622 20853 21633 21705
subst 20852 20853 16573 21621 21706
refl 118
law 21708
subst 20851 116 16573 21707 21709
subst 18851 20844 18852 20849 21710
subst 18851 18852 16583 20843 21711
refl 120
law 21713
subst 18850 118 16583 21712 21714
subst 17067 18837 17068 18848 21715
subst 17067 17068 16588 18836 21716
refl 123
law 21718
subst 17066 120 16588 21717 21719
subst 14519 17060 16589 17065 21720
subst 14519 16589 14550 17059 21721
subst 14519 14550 14497 16563 21722
subst 14516 123 14497 21723 441
+ 0 52
+ 21725 459
+ 21726 461
+ 21727 101
+ 21728 464
= 14514 21729
= 1 121
refl 85
law 21732
subst 21731 85 125 441 21733
* 51 477
+ 0 21735
+ 21736 459
+ 21737 461
* 99 1
+ 21738 21739
+ 21740 464
= 14514 21741
= 1 100
refl 103
law 21744
subst 21743 103 5 441 21745
+ 92 121
+ 92 21747
+ 92 21748
+ 92 21749
+ 92 21750
+ 100 21751
+ 100 21752
+ 100 21753
+ 100 21754
+ 100 21755
+ 100 21756
+ 100 21757
+ 100 21758
+ 100 21759
+ 100 21760
+ 106 21761
+ 106 21762
+ 106 21763
+ 106 21764
+ 106 21765
+ 109 21766
+ 5 21767
+ 5 21768
+ 5 21769
+ 5 21770
+ 5 21771
+ 5 21772
+ 5 21773
+ 5 21774
+ 5 21775
+ 5 21776
* 51 125
+ 0 21778
+ 21779 93
+ 21780 101
+ 21781 117
+ 21782 107
+ 21738 115
+ 21784 464
= 1 21785
= 21785 1
+ 109 21761
+ 5 21788
+ 5 21789
+ 5 21790
+ 5 21791
+ 5 21792
+ 5 21793
+ 5 21794
+ 5 21795
+ 5 21796
+ 5 21797
+ 21798 6830
+ 85 214
+ 85 21800
+ 85 21801
+ 85 21802
+ 85 21803
+ 92 21804
+ 92 21805
+ 92 21806
+ 92 21807
+ 92 21808
+ 92 21809
+ 92 21810
+ 92 21811
+ 92 21812
+ 92 21813
+ 106 21814
+ 17 21815
+ 17 21816
+ 17 21817
+ 17 21818
+ 17 21819
+ 17 21820
+ 17 21821
+ 17 21822
+ 17 21823
+ 17 21824
+ 21825 6858
= 21826 1
+ 21797 6830
+ 5 21828
+ 21824 6858
+ 17 21830
= 21831 25
= 21830 1
+ 21796 6830
+ 5 21834
+ 21823 6858
+ 17 21836
= 21837 25
= 21836 1
+ 21795 6830
+ 5 21840
+ 21822 6858
+ 17 21842
= 21843 25
= 21842 1
+ 21794 6830
+ 5 21846
+ 21821 6858
+ 17 21848
= 21849 25
= 21848 1
+ 21793 6830
+ 5 21852
+ 21820 6858
+ 17 21854
= 21855 25
= 21854 1
+ 21792 6830
+ 5 21858
+ 21819 6858
+ 17 21860
= 21861 25
= 21860 1
+ 21791 6830
+ 5 21864
+ 21818 6858
+ 17 21866
= 21867 25
= 21866 1
+ 21790 6830
+ 5 21870
+ 21817 6858
+ 17 21872
= 21873 25
= 21872 1
+ 21789 6830
+ 5 21876
+ 21816 6858
+ 17 21878
= 21879 25
= 21878 1
+ 21788 6830
+ 5 21882
+ 21815 6858
+ 17 21884
= 21885 25
= 21884 1
+ 21761 6830
+ 109 21888
+ 21814 6858
+ 106 21890
= 21891 3715
= 21890 1
+ 106 21760
+ 106 21894
+ 106 21895
+ 106 21896
+ 106 21897
+ 100 21898
+ 103 21813
+ 103 21900
+ 103 21901
+ 103 21902
+ 103 21903
+ 92 21904
= 21905 1
+ 100 21897
+ 106 21907
+ 92 21903
+ 103 21909
= 21910 6989
= 21909 1
+ 100 21896
+ 106 21913
+ 92 21902
+ 103 21915
= 21916 6989
= 21915 1
+ 100 21895
+ 106 21919
+ 92 21901
+ 103 21921
= 21922 6989
= 21921 1
+ 100 21894
+ 106 21925
+ 92 21900
+ 103 21927
= 21928 6989
spec 9782 21760 9789
refl 21926
law 21931
subst 21929 21925 21762 21930 21932
spec 9782 21894 9789
subst 21924 21926 21763 21933 21934
refl 21920
law 21936
subst 21923 21919 21763 21935 21937
spec 9782 21895 9789
subst 21918 21920 21764 21938 21939
refl 21914
law 21941
subst 21917 21913 21764 21940 21942
spec 9782 21896 9789
subst 21912 21914 21765 21943 21944
refl 21908
law 21946
subst 21911 21907 21765 21945 21947
spec 9782 21897 9789
subst 21906 21908 21766 21948 21949
+ 21760 6830
+ 100 21951
+ 21813 6858
+ 92 21953
= 21954 9780
= 21953 1
+ 106 21759
+ 106 21957
+ 106 21958
+ 106 21959
+ 106 21960
+ 100 21961
+ 103 21812
+ 103 21963
+ 103 21964
+ 103 21965
+ 103 21966
+ 92 21967
= 21968 1
+ 100 21960
+ 106 21970
+ 92 21966
+ 103 21972
= 21973 6989
= 21972 1
+ 100 21959
+ 106 21976
+ 92 21965
+ 103 21978
= 21979 6989
= 21978 1
+ 100 21958
+ 106 21982
+ 92 21964
+ 103 21984
= 21985 6989
= 21984 1
+ 100 21957
+ 106 21988
+ 92 21963
+ 103 21990
= 21991 6989
spec 9782 21759 9789
refl 21989
law 21994
subst 21992 21988 21894 21993 21995
spec 9782 21957 9789
subst 21987 21989 21895 21996 21997
refl 21983
law 21999
subst 21986 21982 21895 21998 22000
spec 9782 21958 9789
subst 21981 21983 21896 22001 22002
refl 21977
law 22004
subst 21980 21976 21896 22003 22005
spec 9782 21959 9789
subst 21975 21977 21897 22006 22007
refl 21971
law 22009
subst 21974 21970 21897 22008 22010
spec 9782 21960 9789
subst 21969 21971 21898 22011 22012
+ 21759 6830
+ 100 22014
+ 21812 6858
+ 92 22016
= 22017 9780
= 22016 1
+ 106 21758
+ 106 22020
+ 106 22021
+ 106 22022
+ 106 22023
+ 100 22024
+ 103 21811
+ 103 22026
+ 103 22027
+ 103 22028
+ 103 22029
+ 92 22030
= 22031 1
+ 100 22023
+ 106 22033
+ 92 22029
+ 103 22035
= 22036 6989
= 22035 1
+ 100 22022
+ 106 22039
+ 92 22028
+ 103 22041
= 22042 6989
= 22041 1
+ 100 22021
+ 106 22045
+ 92 22027
+ 103 22047
= 22048 6989
= 22047 1
+ 100 22020
+ 106 22051
+ 92 22026
+ 103 22053
= 22054 6989
spec 9782 21758 9789
refl 22052
law 22057
subst 22055 22051 21957 22056 22058
spec 9782 22020 9789
subst 22050 22052 21958 22059 22060
refl 22046
law 22062
subst 22049 22045 21958 22061 22063
spec 9782 22021 9789
subst 22044 22046 21959 22064 22065
refl 22040
law 22067
subst 22043 22039 21959 22066 22068
spec 9782 22022 9789
subst 22038 22040 21960 22069 22070
refl 22034
law 22072
subst 22037 22033 21960 22071 22073
spec 9782 22023 9789
subst 22032 22034 21961 22074 22075
+ 21758 6830
+ 100 22077
+ 21811 6858
+ 92 22079
= 22080 9780
= 22079 1
+ 106 21757
+ 106 22083
+ 106 22084
+ 106 22085
+ 106 22086
+ 100 22087
+ 103 21810
+ 103 22089
+ 103 22090
+ 103 22091
+ 103 22092
+ 92 22093
= 22094 1
+ 100 22086
+ 106 22096
+ 92 22092
+ 103 22098
= 22099 6989
= 22098 1
+ 100 22085
+ 106 22102
+ 92 22091
+ 103 22104
= 22105 6989
= 22104 1
+ 100 22084
+ 106 22108
+ 92 22090
+ 103 22110
= 22111 6989
= 22110 1
+ 100 22083
+ 106 22114
+ 92 22089
+ 103 22116
= 22117 6989
spec 9782 21757 9789
refl 22115
law 22120
subst 22118 22114 22020 22119 22121
spec 9782 22083 9789
subst 22113 22115 22021 22122 22123
refl 22109
law 22125
subst 22112 22108 22021 22124 22126
spec 9782 22084 9789
subst 22107 22109 22022 22127 22128
refl 22103
law 22130
subst 22106 22102 22022 22129 22131
spec 9782 22085 9789
subst 22101 22103 22023 22132 22133
refl 22097
law 22135
subst 22100 22096 22023 22134 22136
spec 9782 22086 9789
subst 22095 22097 22024 22137 22138
+ 21757 6830
+ 100 22140
+ 21810 6858
+ 92 22142
= 22143 9780
= 22142 1
+ 106 21756
+ 106 22146
+ 106 22147
+ 106 22148
+ 106 22149
+ 100 22150
+ 103 21809
+ 103 22152
+ 103 22153
+ 103 22154
+ 103 22155
+ 92 22156
= 22157 1
+ 100 22149
+ 106 22159
+ 92 22155
+ 103 22161
= 22162 6989
= 22161 1
+ 100 22148
+ 106 22165
+ 92 22154
+ 103 22167
= 22168 6989
= 22167 1
+ 100 22147
+ 106 22171
+ 92 22153
+ 103 22173
= 22174 6989
= 22173 1
+ 100 22146
+ 106 22177
+ 92 22152
+ 103 22179
= 22180 6989
spec 9782 21756 9789
refl 22178
law 22183
subst 22181 22177 22083 22182 22184
spec 9782 22146 9789
subst 22176 22178 22084 22185 22186
refl 22172
law 22188
subst 22175 22171 22084 22187 22189
spec 9782 22147 9789
subst 22170 22172 22085 22190 22191
refl 22166
law 22193
subst 22169 22165 22085 22192 22194
spec 9782 22148 9789
subst 22164 22166 22086 22195 22196
refl 22160
law 22198
subst 22163 22159 22086 22197 22199
spec 9782 22149 9789
subst 22158 22160 22087 22200 22201
+ 21756 6830
+ 100 22203
+ 21809 6858
+ 92 22205
= 22206 9780
= 22205 1
+ 106 21755
+ 106 22209
+ 106 22210
+ 106 22211
+ 106 22212
+ 100 22213
+ 103 21808
+ 103 22215
+ 103 22216
+ 103 22217
+ 103 22218
+ 92 22219
= 22220 1
+ 100 22212
+ 106 22222
+ 92 22218
+ 103 22224
= 22225 6989
= 22224 1
+ 100 22211
+ 106 22228
+ 92 22217
+ 103 22230
= 22231 6989
= 22230 1
+ 100 22210
+ 106 22234
+ 92 22216
+ 103 22236
= 22237 6989
= 22236 1
+ 100 22209
+ 106 22240
+ 92 22215
+ 103 22242
= 22243 6989
spec 9782 21755 9789
refl 22241
law 22246
subst 22244 22240 22146 22245 22247
spec 9782 22209 9789
subst 22239 22241 22147 22248 22249
refl 22235
law 22251
subst 22238 22234 22147 22250 22252
spec 9782 22210 9789
subst 22233 22235 22148 22253 22254
refl 22229
law 22256
subst 22232 22228 22148 22255 22257
spec 9782 22211 9789
subst 22227 22229 22149 22258 22259
refl 22223
law 22261
subst 22226 22222 22149 22260 22262
spec 9782 22212 9789
subst 22221 22223 22150 22263 22264
+ 21755 6830
+ 100 22266
+ 21808 6858
+ 92 22268
= 22269 9780
= 22268 1
+ 106 21754
+ 106 22272
+ 106 22273
+ 106 22274
+ 106 22275
+ 100 22276
+ 103 21807
+ 103 22278
+ 103 22279
+ 103 22280
+ 103 22281
+ 92 22282
= 22283 1
+ 100 22275
+ 106 22285
+ 92 22281
+ 103 22287
= 22288 6989
= 22287 1
+ 100 22274
+ 106 22291
+ 92 22280
+ 103 22293
= 22294 6989
= 22293 1
+ 100 22273
+ 106 22297
+ 92 22279
+ 103 22299
= 22300 6989
= 22299 1
+ 100 22272
+ 106 22303
+ 92 22278
+ 103 22305
= 22306 6989
spec 9782 21754 9789
refl 22304
law 22309
subst 22307 22303 22209 22308 22310
spec 9782 22272 9789
subst 22302 22304 22210 22311 22312
refl 22298
law 22314
subst 22301 22297 22210 22313 22315
spec 9782 22273 9789
subst 22296 22298 22211 22316 22317
refl 22292
law 22319
subst 22295 22291 22211 22318 22320
spec 9782 22274 9789
subst 22290 22292 22212 22321 22322
refl 22286
law 22324
subst 22289 22285 22212 22323 22325
spec 9782 22275 9789
subst 22284 22286 22213 22326 22327
+ 21754 6830
+ 100 22329
+ 21807 6858
+ 92 22331
= 22332 9780
= 22331 1
+ 106 21753
+ 106 22335
+ 106 22336
+ 106 22337
+ 106 22338
+ 100 22339
+ 103 21806
+ 103 22341
+ 103 22342
+ 103 22343
+ 103 22344
+ 92 22345
= 22346 1
+ 100 22338
+ 106 22348
+ 92 22344
+ 103 22350
= 22351 6989
= 22350 1
+ 100 22337
+ 106 22354
+ 92 22343
+ 103 22356
= 22357 6989
= 22356 1
+ 100 22336
+ 106 22360
+ 92 22342
+ 103 22362
= 22363 6989
= 22362 1
+ 100 22335
+ 106 22366
+ 92 22341
+ 103 22368
= 22369 6989
spec 9782 21753 9789
refl 22367
law 22372
subst 22370 22366 22272 22371 22373
spec 9782 22335 9789
subst 22365 22367 22273 22374 22375
refl 22361
law 22377
subst 22364 22360 22273 22376 22378
spec 9782 22336 9789
subst 22359 22361 22274 22379 22380
refl 22355
law 22382
subst 22358 22354 22274 22381 22383
spec 9782 22337 9789
subst 22353 22355 22275 22384 22385
refl 22349
law 22387
subst 22352 22348 22275 22386 22388
spec 9782 22338 9789
subst 22347 22349 22276 22389 22390
+ 21753 6830
+ 100 22392
+ 21806 6858
+ 92 22394
= 22395 9780
= 22394 1
+ 106 21752
+ 106 22398
+ 106 22399
+ 106 22400
+ 106 22401
+ 100 22402
+ 103 21805
+ 103 22404
+ 103 22405
+ 103 22406
+ 103 22407
+ 92 22408
= 22409 1
+ 100 22401
+ 106 22411
+ 92 22407
+ 103 22413
= 22414 6989
= 22413 1
+ 100 22400
+ 106 22417
+ 92 22406
+ 103 22419
= 22420 6989
= 22419 1
+ 100 22399
+ 106 22423
+ 92 22405
+ 103 22425
= 22426 6989
= 22425 1
+ 100 22398
+ 106 22429
+ 92 22404
+ 103 22431
= 22432 6989
spec 9782 21752 9789
refl 22430
law 22435
subst 22433 22429 22335 22434 22436
spec 9782 22398 9789
subst 22428 22430 22336 22437 22438
refl 22424
law 22440
subst 22427 22423 22336 22439 22441
spec 9782 22399 9789
subst 22422 22424 22337 22442 22443
refl 22418
law 22445
subst 22421 22417 22337 22444 22446
spec 9782 22400 9789
subst 22416 22418 22338 22447 22448
refl 22412
law 22450
subst 22415 22411 22338 22449 22451
spec 9782 22401 9789
subst 22410 22412 22339 22452 22453
+ 21752 6830
+ 100 22455
+ 21805 6858
+ 92 22457
= 22458 9780
= 22457 1
+ 106 21751
+ 106 22461
+ 106 22462
+ 106 22463
+ 106 22464
+ 100 22465
+ 103 21804
+ 103 22467
+ 103 22468
+ 103 22469
+ 103 22470
+ 92 22471
= 22472 1
+ 100 22464
+ 106 22474
+ 92 22470
+ 103 22476
= 22477 6989
= 22476 1
+ 100 22463
+ 106 22480
+ 92 22469
+ 103 22482
= 22483 6989
= 22482 1
+ 100 22462
+ 106 22486
+ 92 22468
+ 103 22488
= 22489 6989
= 22488 1
+ 100 22461
+ 106 22492
+ 92 22467
+ 103 22494
= 22495 6989
spec 9782 21751 9789
refl 22493
law 22498
subst 22496 22492 22398 22497 22499
spec 9782 22461 9789
subst 22491 22493 22399 22500 22501
refl 22487
law 22503
subst 22490 22486 22399 22502 22504
spec 9782 22462 9789
subst 22485 22487 22400 22505 22506
refl 22481
law 22508
subst 22484 22480 22400 22507 22509
spec 9782 22463 9789
subst 22479 22481 22401 22510 22511
refl 22475
law 22513
subst 22478 22474 22401 22512 22514
spec 9782 22464 9789
subst 22473 22475 22402 22515 22516
+ 21751 6830
+ 100 22518
+ 21804 6858
+ 92 22520
= 22521 9780
= 22520 1
+ 106 21750
+ 106 22524
+ 106 22525
+ 106 22526
+ 106 22527
+ 92 22528
+ 103 21803
+ 103 22530
+ 103 22531
+ 103 22532
+ 103 22533
+ 85 22534
= 22535 1
+ 92 22527
+ 106 22537
+ 85 22533
+ 103 22539
= 22540 6989
= 22539 1
+ 92 22526
+ 106 22543
+ 85 22532
+ 103 22545
= 22546 6989
= 22545 1
+ 92 22525
+ 106 22549
+ 85 22531
+ 103 22551
= 22552 6989
= 22551 1
+ 92 22524
+ 106 22555
+ 85 22530
+ 103 22557
= 22558 6989
spec 10704 21750 10711
refl 22556
law 22561
subst 22559 22555 22461 22560 22562
spec 10704 22524 10711
subst 22554 22556 22462 22563 22564
refl 22550
law 22566
subst 22553 22549 22462 22565 22567
spec 10704 22525 10711
subst 22548 22550 22463 22568 22569
refl 22544
law 22571
subst 22547 22543 22463 22570 22572
spec 10704 22526 10711
subst 22542 22544 22464 22573 22574
refl 22538
law 22576
subst 22541 22537 22464 22575 22577
spec 10704 22527 10711
subst 22536 22538 22465 22578 22579
+ 21750 6830
+ 92 22581
+ 21803 6858
+ 85 22583
= 22584 9784
= 22583 1
+ 106 21749
+ 106 22587
+ 106 22588
+ 106 22589
+ 106 22590
+ 92 22591
+ 103 21802
+ 103 22593
+ 103 22594
+ 103 22595
+ 103 22596
+ 85 22597
= 22598 1
+ 92 22590
+ 106 22600
+ 85 22596
+ 103 22602
= 22603 6989
= 22602 1
+ 92 22589
+ 106 22606
+ 85 22595
+ 103 22608
= 22609 6989
= 22608 1
+ 92 22588
+ 106 22612
+ 85 22594
+ 103 22614
= 22615 6989
= 22614 1
+ 92 22587
+ 106 22618
+ 85 22593
+ 103 22620
= 22621 6989
spec 10704 21749 10711
refl 22619
law 22624
subst 22622 22618 22524 22623 22625
spec 10704 22587 10711
subst 22617 22619 22525 22626 22627
refl 22613
law 22629
subst 22616 22612 22525 22628 22630
spec 10704 22588 10711
subst 22611 22613 22526 22631 22632
refl 22607
law 22634
subst 22610 22606 22526 22633 22635
spec 10704 22589 10711
subst 22605 22607 22527 22636 22637
refl 22601
law 22639
subst 22604 22600 22527 22638 22640
spec 10704 22590 10711
subst 22599 22601 22528 22641 22642
+ 21749 6830
+ 92 22644
+ 21802 6858
+ 85 22646
= 22647 9784
= 22646 1
+ 106 21748
+ 106 22650
+ 106 22651
+ 106 22652
+ 106 22653
+ 92 22654
+ 103 21801
+ 103 22656
+ 103 22657
+ 103 22658
+ 103 22659
+ 85 22660
= 22661 1
+ 92 22653
+ 106 22663
+ 85 22659
+ 103 22665
= 22666 6989
= 22665 1
+ 92 22652
+ 106 22669
+ 85 22658
+ 103 22671
= 22672 6989
= 22671 1
+ 92 22651
+ 106 22675
+ 85 22657
+ 103 22677
= 22678 6989
= 22677 1
+ 92 22650
+ 106 22681
+ 85 22656
+ 103 22683
= 22684 6989
spec 10704 21748 10711
refl 22682
law 22687
subst 22685 22681 22587 22686 22688
spec 10704 22650 10711
subst 22680 22682 22588 22689 22690
refl 22676
law 22692
subst 22679 22675 22588 22691 22693
spec 10704 22651 10711
subst 22674 22676 22589 22694 22695
refl 22670
law 22697
subst 22673 22669 22589 22696 22698
spec 10704 22652 10711
subst 22668 22670 22590 22699 22700
refl 22664
law 22702
subst 22667 22663 22590 22701 22703
spec 10704 22653 10711
subst 22662 22664 22591 22704 22705
+ 21748 6830
+ 92 22707
+ 21801 6858
+ 85 22709
= 22710 9784
= 22709 1
+ 106 21747
+ 106 22713
+ 106 22714
+ 106 22715
+ 106 22716
+ 92 22717
+ 103 21800
+ 103 22719
+ 103 22720
+ 103 22721
+ 103 22722
+ 85 22723
= 22724 1
+ 92 22716
+ 106 22726
+ 85 22722
+ 103 22728
= 22729 6989
= 22728 1
+ 92 22715
+ 106 22732
+ 85 22721
+ 103 22734
= 22735 6989
= 22734 1
+ 92 22714
+ 106 22738
+ 85 22720
+ 103 22740
= 22741 6989
= 22740 1
+ 92 22713
+ 106 22744
+ 85 22719
+ 103 22746
= 22747 6989
spec 10704 21747 10711
refl 22745
law 22750
subst 22748 22744 22650 22749 22751
spec 10704 22713 10711
subst 22743 22745 22651 22752 22753
refl 22739
law 22755
subst 22742 22738 22651 22754 22756
spec 10704 22714 10711
subst 22737 22739 22652 22757 22758
refl 22733
law 22760
subst 22736 22732 22652 22759 22761
spec 10704 22715 10711
subst 22731 22733 22653 22762 22763
refl 22727
law 22765
subst 22730 22726 22653 22764 22766
spec 10704 22716 10711
subst 22725 22727 22654 22767 22768
+ 21747 6830
+ 92 22770
+ 21800 6858
+ 85 22772
= 22773 9784
= 22772 1
+ 92 7214
+ 85 7221
= 22777 1
+ 92 7213
+ 106 22779
+ 85 7220
+ 103 22781
= 22782 6989
= 22781 1
+ 92 7212
+ 106 22785
+ 85 7219
+ 103 22787
= 22788 6989
= 22787 1
+ 92 7211
+ 106 22791
+ 85 7218
+ 103 22793
= 22794 6989
= 22793 1
+ 92 7210
+ 106 22797
+ 85 7217
+ 103 22799
= 22800 6989
spec 10704 121 10711
refl 22798
law 22803
subst 22801 22797 22713 22802 22804
spec 10704 7210 10711
subst 22796 22798 22714 22805 22806
refl 22792
law 22808
subst 22795 22791 22714 22807 22809
spec 10704 7211 10711
subst 22790 22792 22715 22810 22811
refl 22786
law 22813
subst 22789 22785 22715 22812 22814
spec 10704 7212 10711
subst 22784 22786 22716 22815 22816
refl 22780
law 22818
subst 22783 22779 22716 22817 22819
spec 10704 7213 10711
subst 22778 22780 22717 22820 22821
+ 92 7286
+ 85 7288
= 22824 9784
refl 22823
law 22826
subst 22825 7286 7214 7338 22827
+ 21800 1
+ 85 7016
= 22829 22830
spec 11115 121 11116
spec 22831 6830 22832
subst 22775 22823 22776 22828 22833
subst 22775 22776 22717 22822 22834
refl 22771
law 22836
subst 22774 22770 22717 22835 22837
+ 21801 1
+ 85 22829
= 22839 22840
spec 11115 21747 11116
spec 22841 6830 22842
subst 22712 22771 22718 22838 22843
subst 22712 22718 22654 22769 22844
refl 22708
law 22846
subst 22711 22707 22654 22845 22847
+ 21802 1
+ 85 22839
= 22849 22850
spec 11115 21748 11116
spec 22851 6830 22852
subst 22649 22708 22655 22848 22853
subst 22649 22655 22591 22706 22854
refl 22645
law 22856
subst 22648 22644 22591 22855 22857
+ 21803 1
+ 85 22849
= 22859 22860
spec 11115 21749 11116
spec 22861 6830 22862
subst 22586 22645 22592 22858 22863
subst 22586 22592 22528 22643 22864
refl 22582
law 22866
subst 22585 22581 22528 22865 22867
+ 21804 1
+ 85 22859
= 22869 22870
spec 11115 21750 11116
spec 22871 6830 22872
subst 22523 22582 22529 22868 22873
subst 22523 22529 22465 22580 22874
refl 22519
law 22876
subst 22522 22518 22465 22875 22877
+ 21805 1
+ 92 22869
= 22879 22880
spec 11170 21751 11171
spec 22881 6830 22882
subst 22460 22519 22466 22878 22883
subst 22460 22466 22402 22517 22884
refl 22456
law 22886
subst 22459 22455 22402 22885 22887
+ 21806 1
+ 92 22879
= 22889 22890
spec 11170 21752 11171
spec 22891 6830 22892
subst 22397 22456 22403 22888 22893
subst 22397 22403 22339 22454 22894
refl 22393
law 22896
subst 22396 22392 22339 22895 22897
+ 21807 1
+ 92 22889
= 22899 22900
spec 11170 21753 11171
spec 22901 6830 22902
subst 22334 22393 22340 22898 22903
subst 22334 22340 22276 22391 22904
refl 22330
law 22906
subst 22333 22329 22276 22905 22907
+ 21808 1
+ 92 22899
= 22909 22910
spec 11170 21754 11171
spec 22911 6830 22912
subst 22271 22330 22277 22908 22913
subst 22271 22277 22213 22328 22914
refl 22267
law 22916
subst 22270 22266 22213 22915 22917
+ 21809 1
+ 92 22909
= 22919 22920
spec 11170 21755 11171
spec 22921 6830 22922
subst 22208 22267 22214 22918 22923
subst 22208 22214 22150 22265 22924
refl 22204
law 22926
subst 22207 22203 22150 22925 22927
+ 21810 1
+ 92 22919
= 22929 22930
spec 11170 21756 11171
spec 22931 6830 22932
subst 22145 22204 22151 22928 22933
subst 22145 22151 22087 22202 22934
refl 22141
law 22936
subst 22144 22140 22087 22935 22937
+ 21811 1
+ 92 22929
= 22939 22940
spec 11170 21757 11171
spec 22941 6830 22942
subst 22082 22141 22088 22938 22943
subst 22082 22088 22024 22139 22944
refl 22078
law 22946
subst 22081 22077 22024 22945 22947
+ 21812 1
+ 92 22939
= 22949 22950
spec 11170 21758 11171
spec 22951 6830 22952
subst 22019 22078 22025 22948 22953
subst 22019 22025 21961 22076 22954
refl 22015
law 22956
subst 22018 22014 21961 22955 22957
+ 21813 1
+ 92 22949
= 22959 22960
spec 11170 21759 11171
spec 22961 6830 22962
subst 21956 22015 21962 22958 22963
subst 21956 21962 21898 22013 22964
refl 21952
law 22966
subst 21955 21951 21898 22965 22967
+ 21814 1
+ 92 22959
= 22969 22970
spec 11170 21760 11171
spec 22971 6830 22972
subst 21893 21952 21899 22968 22973
subst 21893 21899 21766 21950 22974
refl 21889
law 22976
subst 21892 21888 21766 22975 22977
+ 21815 1
+ 106 22969
= 22979 22980
spec 15736 21761 15737
spec 22981 6830 22982
subst 21887 21889 21767 22978 22983
refl 21883
law 22985
subst 21886 21882 21767 22984 22986
+ 21816 1
+ 17 22979
= 22988 22989
spec 14354 21788 14355
spec 22990 6830 22991
subst 21881 21883 21768 22987 22992
refl 21877
law 22994
subst 21880 21876 21768 22993 22995
+ 21817 1
+ 17 22988
= 22997 22998
spec 14354 21789 14355
spec 22999 6830 23000
subst 21875 21877 21769 22996 23001
refl 21871
law 23003
subst 21874 21870 21769 23002 23004
+ 21818 1
+ 17 22997
= 23006 23007
spec 14354 21790 14355
spec 23008 6830 23009
subst 21869 21871 21770 23005 23010
refl 21865
law 23012
subst 21868 21864 21770 23011 23013
+ 21819 1
+ 17 23006
= 23015 23016
spec 14354 21791 14355
spec 23017 6830 23018
subst 21863 21865 21771 23014 23019
refl 21859
law 23021
subst 21862 21858 21771 23020 23022
+ 21820 1
+ 17 23015
= 23024 23025
spec 14354 21792 14355
spec 23026 6830 23027
subst 21857 21859 21772 23023 23028
refl 21853
law 23030
subst 21856 21852 21772 23029 23031
+ 21821 1
+ 17 23024
= 23033 23034
spec 14354 21793 14355
spec 23035 6830 23036
subst 21851 21853 21773 23032 23037
refl 21847
law 23039
subst 21850 21846 21773 23038 23040
+ 21822 1
+ 17 23033
= 23042 23043
spec 14354 21794 14355
spec 23044 6830 23045
subst 21845 21847 21774 23041 23046
refl 21841
law 23048
subst 21844 21840 21774 23047 23049
+ 21823 1
+ 17 23042
= 23051 23052
spec 14354 21795 14355
spec 23053 6830 23054
subst 21839 21841 21775 23050 23055
refl 21835
law 23057
subst 21838 21834 21775 23056 23058
+ 21824 1
+ 17 23051
= 23060 23061
spec 14354 21796 14355
spec 23062 6830 23063
subst 21833 21835 21776 23059 23064
refl 21829
law 23066
subst 21832 21828 21776 23065 23067
+ 21825 1
+ 17 23060
= 23069 23070
spec 14354 21797 14355
spec 23071 6830 23072
subst 21827 21829 21777 23068 23073
+ 21798 107
+ 21825 464
= 23076 23069
= 464 1
= 464 2522
refl 107
law 23080
subst 23079 91 824 1751 23081
subst 23078 7558 6830 7644 23082
refl 23075
law 23084
subst 23077 107 6830 23083 23085
+ 1 464
= 21785 23087
= 21784 1
+ 21788 16305
+ 21815 4411
= 23091 1
+ 5 21761
+ 5 23093
+ 5 23094
+ 5 23095
+ 5 23096
+ 5 23097
+ 5 23098
+ 5 23099
+ 5 23100
+ 5 23101
+ 109 23102
+ 17 21814
+ 17 23104
+ 17 23105
+ 17 23106
+ 17 23107
+ 17 23108
+ 17 23109
+ 17 23110
+ 17 23111
+ 17 23112
+ 106 23113
= 23114 1
+ 109 23101
+ 5 23116
+ 106 23112
+ 17 23118
= 23119 25
= 23118 1
+ 109 23100
+ 5 23122
+ 106 23111
+ 17 23124
= 23125 25
= 23124 1
+ 109 23099
+ 5 23128
+ 106 23110
+ 17 23130
= 23131 25
= 23130 1
+ 109 23098
+ 5 23134
+ 106 23109
+ 17 23136
= 23137 25
= 23136 1
+ 109 23097
+ 5 23140
+ 106 23108
+ 17 23142
= 23143 25
= 23142 1
+ 109 23096
+ 5 23146
+ 106 23107
+ 17 23148
= 23149 25
= 23148 1
+ 109 23095
+ 5 23152
+ 106 23106
+ 17 23154
= 23155 25
= 23154 1
+ 109 23094
+ 5 23158
+ 106 23105
+ 17 23160
= 23161 25
= 23160 1
+ 109 23093
+ 5 23164
+ 106 23104
+ 17 23166
= 23167 25
spec 16359 21761 16360
refl 23165
law 23170
subst 23168 23164 21789 23169 23171
spec 16359 23093 16360
subst 23163 23165 21790 23172 23173
refl 23159
law 23175
subst 23162 23158 21790 23174 23176
spec 16359 23094 16360
subst 23157 23159 21791 23177 23178
refl 23153
law 23180
subst 23156 23152 21791 23179 23181
spec 16359 23095 16360
subst 23151 23153 21792 23182 23183
refl 23147
law 23185
subst 23150 23146 21792 23184 23186
spec 16359 23096 16360
subst 23145 23147 21793 23187 23188
refl 23141
law 23190
subst 23144 23140 21793 23189 23191
spec 16359 23097 16360
subst 23139 23141 21794 23192 23193
refl 23135
law 23195
subst 23138 23134 21794 23194 23196
spec 16359 23098 16360
subst 23133 23135 21795 23197 23198
refl 23129
law 23200
subst 23132 23128 21795 23199 23201
spec 16359 23099 16360
subst 23127 23129 21796 23202 23203
refl 23123
law 23205
subst 23126 23122 21796 23204 23206
spec 16359 23100 16360
subst 23121 23123 21797 23207 23208
refl 23117
law 23210
subst 23120 23116 21797 23209 23211
spec 16359 23101 16360
subst 23115 23117 21798 23212 23213
+ 21761 16305
+ 109 23215
+ 21814 4411
+ 106 23217
= 23218 3715
= 23217 1
+ 5 21760
+ 5 23221
+ 5 23222
+ 5 23223
+ 5 23224
+ 5 23225
+ 5 23226
+ 5 23227
+ 5 23228
+ 5 23229
+ 100 23230
+ 17 21813
+ 17 23232
+ 17 23233
+ 17 23234
+ 17 23235
+ 17 23236
+ 17 23237
+ 17 23238
+ 17 23239
+ 17 23240
+ 92 23241
= 23242 1
+ 100 23229
+ 5 23244
+ 92 23240
+ 17 23246
= 23247 25
= 23246 1
+ 100 23228
+ 5 23250
+ 92 23239
+ 17 23252
= 23253 25
= 23252 1
+ 100 23227
+ 5 23256
+ 92 23238
+ 17 23258
= 23259 25
= 23258 1
+ 100 23226
+ 5 23262
+ 92 23237
+ 17 23264
= 23265 25
= 23264 1
+ 100 23225
+ 5 23268
+ 92 23236
+ 17 23270
= 23271 25
= 23270 1
+ 100 23224
+ 5 23274
+ 92 23235
+ 17 23276
= 23277 25
= 23276 1
+ 100 23223
+ 5 23280
+ 92 23234
+ 17 23282
= 23283 25
= 23282 1
+ 100 23222
+ 5 23286
+ 92 23233
+ 17 23288
= 23289 25
= 23288 1
+ 100 23221
+ 5 23292
+ 92 23232
+ 17 23294
= 23295 25
+ 92 25
+ 17 9780
= 23297 23298
spec 9787 5 9788
spec 23299 21760 23300
refl 23293
law 23302
subst 23296 23292 23093 23301 23303
spec 23299 23221 23300
subst 23291 23293 23094 23304 23305
refl 23287
law 23307
subst 23290 23286 23094 23306 23308
spec 23299 23222 23300
subst 23285 23287 23095 23309 23310
refl 23281
law 23312
subst 23284 23280 23095 23311 23313
spec 23299 23223 23300
subst 23279 23281 23096 23314 23315
refl 23275
law 23317
subst 23278 23274 23096 23316 23318
spec 23299 23224 23300
subst 23273 23275 23097 23319 23320
refl 23269
law 23322
subst 23272 23268 23097 23321 23323
spec 23299 23225 23300
subst 23267 23269 23098 23324 23325
refl 23263
law 23327
subst 23266 23262 23098 23326 23328
spec 23299 23226 23300
subst 23261 23263 23099 23329 23330
refl 23257
law 23332
subst 23260 23256 23099 23331 23333
spec 23299 23227 23300
subst 23255 23257 23100 23334 23335
refl 23251
law 23337
subst 23254 23250 23100 23336 23338
spec 23299 23228 23300
subst 23249 23251 23101 23339 23340
refl 23245
law 23342
subst 23248 23244 23101 23341 23343
spec 23299 23229 23300
subst 23243 23245 23102 23344 23345
+ 21760 16305
+ 100 23347
+ 21813 4411
+ 92 23349
= 23350 9780
= 23349 1
+ 5 21759
+ 5 23353
+ 5 23354
+ 5 23355
+ 5 23356
+ 5 23357
+ 5 23358
+ 5 23359
+ 5 23360
+ 5 23361
+ 100 23362
+ 17 21812
+ 17 23364
+ 17 23365
+ 17 23366
+ 17 23367
+ 17 23368
+ 17 23369
+ 17 23370
+ 17 23371
+ 17 23372
+ 92 23373
= 23374 1
+ 100 23361
+ 5 23376
+ 92 23372
+ 17 23378
= 23379 25
= 23378 1
+ 100 23360
+ 5 23382
+ 92 23371
+ 17 23384
= 23385 25
= 23384 1
+ 100 23359
+ 5 23388
+ 92 23370
+ 17 23390
= 23391 25
= 23390 1
+ 100 23358
+ 5 23394
+ 92 23369
+ 17 23396
= 23397 25
= 23396 1
+ 100 23357
+ 5 23400
+ 92 23368
+ 17 23402
= 23403 25
= 23402 1
+ 100 23356
+ 5 23406
+ 92 23367
+ 17 23408
= 23409 25
= 23408 1
+ 100 23355
+ 5 23412
+ 92 23366
+ 17 23414
= 23415 25
= 23414 1
+ 100 23354
+ 5 23418
+ 92 23365
+ 17 23420
= 23421 25
= 23420 1
+ 100 23353
+ 5 23424
+ 92 23364
+ 17 23426
= 23427 25
spec 23299 21759 23300
refl 23425
law 23430
subst 23428 23424 23221 23429 23431
spec 23299 23353 23300
subst 23423 23425 23222 23432 23433
refl 23419
law 23435
subst 23422 23418 23222 23434 23436
spec 23299 23354 23300
subst 23417 23419 23223 23437 23438
refl 23413
law 23440
subst 23416 23412 23223 23439 23441
spec 23299 23355 23300
subst 23411 23413 23224 23442 23443
refl 23407
law 23445
subst 23410 23406 23224 23444 23446
spec 23299 23356 23300
subst 23405 23407 23225 23447 23448
refl 23401
law 23450
subst 23404 23400 23225 23449 23451
spec 23299 23357 23300
subst 23399 23401 23226 23452 23453
refl 23395
law 23455
subst 23398 23394 23226 23454 23456
spec 23299 23358 23300
subst 23393 23395 23227 23457 23458
refl 23389
law 23460
subst 23392 23388 23227 23459 23461
spec 23299 23359 23300
subst 23387 23389 23228 23462 23463
refl 23383
law 23465
subst 23386 23382 23228 23464 23466
spec 23299 23360 23300
subst 23381 23383 23229 23467 23468
refl 23377
law 23470
subst 23380 23376 23229 23469 23471
spec 23299 23361 23300
subst 23375 23377 23230 23472 23473
+ 21759 16305
+ 100 23475
+ 21812 4411
+ 92 23477
= 23478 9780
= 23477 1
+ 5 21758
+ 5 23481
+ 5 23482
+ 5 23483
+ 5 23484
+ 5 23485
+ 5 23486
+ 5 23487
+ 5 23488
+ 5 23489
+ 100 23490
+ 17 21811
+ 17 23492
+ 17 23493
+ 17 23494
+ 17 23495
+ 17 23496
+ 17 23497
+ 17 23498
+ 17 23499
+ 17 23500
+ 92 23501
= 23502 1
+ 100 23489
+ 5 23504
+ 92 23500
+ 17 23506
= 23507 25
= 23506 1
+ 100 23488
+ 5 23510
+ 92 23499
+ 17 23512
= 23513 25
= 23512 1
+ 100 23487
+ 5 23516
+ 92 23498
+ 17 23518
= 23519 25
= 23518 1
+ 100 23486
+ 5 23522
+ 92 23497
+ 17 23524
= 23525 25
= 23524 1
+ 100 23485
+ 5 23528
+ 92 23496
+ 17 23530
= 23531 25
= 23530 1
+ 100 23484
+ 5 23534
+ 92 23495
+ 17 23536
= 23537 25
= 23536 1
+ 100 23483
+ 5 23540
+ 92 23494
+ 17 23542
= 23543 25
= 23542 1
+ 100 23482
+ 5 23546
+ 92 23493
+ 17 23548
= 23549 25
= 23548 1
+ 100 23481
+ 5 23552
+ 92 23492
+ 17 23554
= 23555 25
spec 23299 21758 23300
refl 23553
law 23558
subst 23556 23552 23353 23557 23559
spec 23299 23481 23300
subst 23551 23553 23354 23560 23561
refl 23547
law 23563
subst 23550 23546 23354 23562 23564
spec 23299 23482 23300
subst 23545 23547 23355 23565 23566
refl 23541
law 23568
subst 23544 23540 23355 23567 23569
spec 23299 23483 23300
subst 23539 23541 23356 23570 23571
refl 23535
law 23573
subst 23538 23534 23356 23572 23574
spec 23299 23484 23300
subst 23533 23535 23357 23575 23576
refl 23529
law 23578
subst 23532 23528 23357 23577 23579
spec 23299 23485 23300
subst 23527 23529 23358 23580 23581
refl 23523
law 23583
subst 23526 23522 23358 23582 23584
spec 23299 23486 23300
subst 23521 23523 23359 23585 23586
refl 23517
law 23588
subst 23520 23516 23359 23587 23589
spec 23299 23487 23300
subst 23515 23517 23360 23590 23591
refl 23511
law 23593
subst 23514 23510 23360 23592 23594
spec 23299 23488 23300
subst 23509 23511 23361 23595 23596
refl 23505
law 23598
subst 23508 23504 23361 23597 23599
spec 23299 23489 23300
subst 23503 23505 23362 23600 23601
+ 21758 16305
+ 100 23603
+ 21811 4411
+ 92 23605
= 23606 9780
= 23605 1
+ 5 21757
+ 5 23609
+ 5 23610
+ 5 23611
+ 5 23612
+ 5 23613
+ 5 23614
+ 5 23615
+ 5 23616
+ 5 23617
+ 100 23618
+ 17 21810
+ 17 23620
+ 17 23621
+ 17 23622
+ 17 23623
+ 17 23624
+ 17 23625
+ 17 23626
+ 17 23627
+ 17 23628
+ 92 23629
= 23630 1
+ 100 23617
+ 5 23632
+ 92 23628
+ 17 23634
= 23635 25
= 23634 1
+ 100 23616
+ 5 23638
+ 92 23627
+ 17 23640
= 23641 25
= 23640 1
+ 100 23615
+ 5 23644
+ 92 23626
+ 17 23646
= 23647 25
= 23646 1
+ 100 23614
+ 5 23650
+ 92 23625
+ 17 23652
= 23653 25
= 23652 1
+ 100 23613
+ 5 23656
+ 92 23624
+ 17 23658
= 23659 25
= 23658 1
+ 100 23612
+ 5 23662
+ 92 23623
+ 17 23664
= 23665 25
= 23664 1
+ 100 23611
+ 5 23668
+ 92 23622
+ 17 23670
= 23671 25
= 23670 1
+ 100 23610
+ 5 23674
+ 92 23621
+ 17 23676
= 23677 25
= 23676 1
+ 100 23609
+ 5 23680
+ 92 23620
+ 17 23682
= 23683 25
spec 23299 21757 23300
refl 23681
law 23686
subst 23684 23680 23481 23685 23687
spec 23299 23609 23300
subst 23679 23681 23482 23688 23689
refl 23675
law 23691
subst 23678 23674 23482 23690 23692
spec 23299 23610 23300
subst 23673 23675 23483 23693 23694
refl 23669
law 23696
subst 23672 23668 23483 23695 23697
spec 23299 23611 23300
subst 23667 23669 23484 23698 23699
refl 23663
law 23701
subst 23666 23662 23484 23700 23702
spec 23299 23612 23300
subst 23661 23663 23485 23703 23704
refl 23657
law 23706
subst 23660 23656 23485 23705 23707
spec 23299 23613 23300
subst 23655 23657 23486 23708 23709
refl 23651
law 23711
subst 23654 23650 23486 23710 23712
spec 23299 23614 23300
subst 23649 23651 23487 23713 23714
refl 23645
law 23716
subst 23648 23644 23487 23715 23717
spec 23299 23615 23300
subst 23643 23645 23488 23718 23719
refl 23639
law 23721
subst 23642 23638 23488 23720 23722
spec 23299 23616 23300
subst 23637 23639 23489 23723 23724
refl 23633
law 23726
subst 23636 23632 23489 23725 23727
spec 23299 23617 23300
subst 23631 23633 23490 23728 23729
+ 21757 16305
+ 100 23731
+ 21810 4411
+ 92 23733
= 23734 9780
= 23733 1
+ 5 21756
+ 5 23737
+ 5 23738
+ 5 23739
+ 5 23740
+ 5 23741
+ 5 23742
+ 5 23743
+ 5 23744
+ 5 23745
+ 100 23746
+ 17 21809
+ 17 23748
+ 17 23749
+ 17 23750
+ 17 23751
+ 17 23752
+ 17 23753
+ 17 23754
+ 17 23755
+ 17 23756
+ 92 23757
= 23758 1
+ 100 23745
+ 5 23760
+ 92 23756
+ 17 23762
= 23763 25
= 23762 1
+ 100 23744
+ 5 23766
+ 92 23755
+ 17 23768
= 23769 25
= 23768 1
+ 100 23743
+ 5 23772
+ 92 23754
+ 17 23774
= 23775 25
= 23774 1
+ 100 23742
+ 5 23778
+ 92 23753
+ 17 23780
= 23781 25
= 23780 1
+ 100 23741
+ 5 23784
+ 92 23752
+ 17 23786
= 23787 25
= 23786 1
+ 100 23740
+ 5 23790
+ 92 23751
+ 17 23792
= 23793 25
= 23792 1
+ 100 23739
+ 5 23796
+ 92 23750
+ 17 23798
= 23799 25
= 23798 1
+ 100 23738
+ 5 23802
+ 92 23749
+ 17 23804
= 23805 25
= 23804 1
+ 100 23737
+ 5 23808
+ 92 23748
+ 17 23810
= 23811 25
spec 23299 21756 23300
refl 23809
law 23814
subst 23812 23808 23609 23813 23815
spec 23299 23737 23300
subst 23807 23809 23610 23816 23817
refl 23803
law 23819
subst 23806 23802 23610 23818 23820
spec 23299 23738 23300
subst 23801 23803 23611 23821 23822
refl 23797
law 23824
subst 23800 23796 23611 23823 23825
spec 23299 23739 23300
subst 23795 23797 23612 23826 23827
refl 23791
law 23829
subst 23794 23790 23612 23828 23830
spec 23299 23740 23300
subst 23789 23791 23613 23831 23832
refl 23785
law 23834
subst 23788 23784 23613 23833 23835
spec 23299 23741 23300
subst 23783 23785 23614 23836 23837
refl 23779
law 23839
subst 23782 23778 23614 23838 23840
spec 23299 23742 23300
subst 23777 23779 23615 23841 23842
refl 23773
law 23844
subst 23776 23772 23615 23843 23845
spec 23299 23743 23300
subst 23771 23773 23616 23846 23847
refl 23767
law 23849
subst 23770 23766 23616 23848 23850
spec 23299 23744 23300
subst 23765 23767 23617 23851 23852
refl 23761
law 23854
subst 23764 23760 23617 23853 23855
spec 23299 23745 23300
subst 23759 23761 23618 23856 23857
+ 21756 16305
+ 100 23859
+ 21809 4411
+ 92 23861
= 23862 9780
= 23861 1
+ 5 21755
+ 5 23865
+ 5 23866
+ 5 23867
+ 5 23868
+ 5 23869
+ 5 23870
+ 5 23871
+ 5 23872
+ 5 23873
+ 100 23874
+ 17 21808
+ 17 23876
+ 17 23877
+ 17 23878
+ 17 23879
+ 17 23880
+ 17 23881
+ 17 23882
+ 17 23883
+ 17 23884
+ 92 23885
= 23886 1
+ 100 23873
+ 5 23888
+ 92 23884
+ 17 23890
= 23891 25
= 23890 1
+ 100 23872
+ 5 23894
+ 92 23883
+ 17 23896
= 23897 25
= 23896 1
+ 100 23871
+ 5 23900
+ 92 23882
+ 17 23902
= 23903 25
= 23902 1
+ 100 23870
+ 5 23906
+ 92 23881
+ 17 23908
= 23909 25
= 23908 1
+ 100 23869
+ 5 23912
+ 92 23880
+ 17 23914
= 23915 25
= 23914 1
+ 100 23868
+ 5 23918
+ 92 23879
+ 17 23920
= 23921 25
= 23920 1
+ 100 23867
+ 5 23924
+ 92 23878
+ 17 23926
= 23927 25
= 23926 1
+ 100 23866
+ 5 23930
+ 92 23877
+ 17 23932
= 23933 25
= 23932 1
+ 100 23865
+ 5 23936
+ 92 23876
+ 17 23938
= 23939 25
spec 23299 21755 23300
refl 23937
law 23942
subst 23940 23936 23737 23941 23943
spec 23299 23865 23300
subst 23935 23937 23738 23944 23945
refl 23931
law 23947
subst 23934 23930 23738 23946 23948
spec 23299 23866 23300
subst 23929 23931 23739 23949 23950
refl 23925
law 23952
subst 23928 23924 23739 23951 23953
spec 23299 23867 23300
subst 23923 23925 23740 23954 23955
refl 23919
law 23957
subst 23922 23918 23740 23956 23958
spec 23299 23868 23300
subst 23917 23919 23741 23959 23960
refl 23913
law 23962
subst 23916 23912 23741 23961 23963
spec 23299 23869 23300
subst 23911 23913 23742 23964 23965
refl 23907
law 23967
subst 23910 23906 23742 23966 23968
spec 23299 23870 23300
subst 23905 23907 23743 23969 23970
refl 23901
law 23972
subst 23904 23900 23743 23971 23973
spec 23299 23871 23300
subst 23899 23901 23744 23974 23975
refl 23895
law 23977
subst 23898 23894 23744 23976 23978
spec 23299 23872 23300
subst 23893 23895 23745 23979 23980
refl 23889
law 23982
subst 23892 23888 23745 23981 23983
spec 23299 23873 23300
subst 23887 23889 23746 23984 23985
+ 21755 16305
+ 100 23987
+ 21808 4411
+ 92 23989
= 23990 9780
= 23989 1
+ 5 21754
+ 5 23993
+ 5 23994
+ 5 23995
+ 5 23996
+ 5 23997
+ 5 23998
+ 5 23999
+ 5 24000
+ 5 24001
+ 100 24002
+ 17 21807
+ 17 24004
+ 17 24005
+ 17 24006
+ 17 24007
+ 17 24008
+ 17 24009
+ 17 24010
+ 17 24011
+ 17 24012
+ 92 24013
= 24014 1
+ 100 24001
+ 5 24016
+ 92 24012
+ 17 24018
= 24019 25
= 24018 1
+ 100 24000
+ 5 24022
+ 92 24011
+ 17 24024
= 24025 25
= 24024 1
+ 100 23999
+ 5 24028
+ 92 24010
+ 17 24030
= 24031 25
= 24030 1
+ 100 23998
+ 5 24034
+ 92 24009
+ 17 24036
= 24037 25
= 24036 1
+ 100 23997
+ 5 24040
+ 92 24008
+ 17 24042
= 24043 25
= 24042 1
+ 100 23996
+ 5 24046
+ 92 24007
+ 17 24048
= 24049 25
= 24048 1
+ 100 23995
+ 5 24052
+ 92 24006
+ 17 24054
= 24055 25
= 24054 1
+ 100 23994
+ 5 24058
+ 92 24005
+ 17 24060
= 24061 25
= 24060 1
+ 100 23993
+ 5 24064
+ 92 24004
+ 17 24066
= 24067 25
spec 23299 21754 23300
refl 24065
law 24070
subst 24068 24064 23865 24069 24071
spec 23299 23993 23300
subst 24063 24065 23866 24072 24073
refl 24059
law 24075
subst 24062 24058 23866 24074 24076
spec 23299 23994 23300
subst 24057 24059 23867 24077 24078
refl 24053
law 24080
subst 24056 24052 23867 24079 24081
spec 23299 23995 23300
subst 24051 24053 23868 24082 24083
refl 24047
law 24085
subst 24050 24046 23868 24084 24086
spec 23299 23996 23300
subst 24045 24047 23869 24087 24088
refl 24041
law 24090
subst 24044 24040 23869 24089 24091
spec 23299 23997 23300
subst 24039 24041 23870 24092 24093
refl 24035
law 24095
subst 24038 24034 23870 24094 24096
spec 23299 23998 23300
subst 24033 24035 23871 24097 24098
refl 24029
law 24100
subst 24032 24028 23871 24099 24101
spec 23299 23999 23300
subst 24027 24029 23872 24102 24103
refl 24023
law 24105
subst 24026 24022 23872 24104 24106
spec 23299 24000 23300
subst 24021 24023 23873 24107 24108
refl 24017
law 24110
subst 24020 24016 23873 24109 24111
spec 23299 24001 23300
subst 24015 24017 23874 24112 24113
+ 21754 16305
+ 100 24115
+ 21807 4411
+ 92 24117
= 24118 9780
= 24117 1
+ 5 21753
+ 5 24121
+ 5 24122
+ 5 24123
+ 5 24124
+ 5 24125
+ 5 24126
+ 5 24127
+ 5 24128
+ 5 24129
+ 100 24130
+ 17 21806
+ 17 24132
+ 17 24133
+ 17 24134
+ 17 24135
+ 17 24136
+ 17 24137
+ 17 24138
+ 17 24139
+ 17 24140
+ 92 24141
= 24142 1
+ 100 24129
+ 5 24144
+ 92 24140
+ 17 24146
= 24147 25
= 24146 1
+ 100 24128
+ 5 24150
+ 92 24139
+ 17 24152
= 24153 25
= 24152 1
+ 100 24127
+ 5 24156
+ 92 24138
+ 17 24158
= 24159 25
= 24158 1
+ 100 24126
+ 5 24162
+ 92 24137
+ 17 24164
= 24165 25
= 24164 1
+ 100 24125
+ 5 24168
+ 92 24136
+ 17 24170
= 24171 25
= 24170 1
+ 100 24124
+ 5 24174
+ 92 24135
+ 17 24176
= 24177 25
= 24176 1
+ 100 24123
+ 5 24180
+ 92 24134
+ 17 24182
= 24183 25
= 24182 1
+ 100 24122
+ 5 24186
+ 92 24133
+ 17 24188
= 24189 25
= 24188 1
+ 100 24121
+ 5 24192
+ 92 24132
+ 17 24194
= 24195 25
spec 23299 21753 23300
refl 24193
law 24198
subst 24196 24192 23993 24197 24199
spec 23299 24121 23300
subst 24191 24193 23994 24200 24201
refl 24187
law 24203
subst 24190 24186 23994 24202 24204
spec 23299 24122 23300
subst 24185 24187 23995 24205 24206
refl 24181
law 24208
subst 24184 24180 23995 24207 24209
spec 23299 24123 23300
subst 24179 24181 23996 24210 24211
refl 24175
law 24213
subst 24178 24174 23996 24212 24214
spec 23299 24124 23300
subst 24173 24175 23997 24215 24216
refl 24169
law 24218
subst 24172 24168 23997 24217 24219
spec 23299 24125 23300
subst 24167 24169 23998 24220 24221
refl 24163
law 24223
subst 24166 24162 23998 24222 24224
spec 23299 24126 23300
subst 24161 24163 23999 24225 24226
refl 24157
law 24228
subst 24160 24156 23999 24227 24229
spec 23299 24127 23300
subst 24155 24157 24000 24230 24231
refl 24151
law 24233
subst 24154 24150 24000 24232 24234
spec 23299 24128 23300
subst 24149 24151 24001 24235 24236
refl 24145
law 24238
subst 24148 24144 24001 24237 24239
spec 23299 24129 23300
subst 24143 24145 24002 24240 24241
+ 21753 16305
+ 100 24243
+ 21806 4411
+ 92 24245
= 24246 9780
= 24245 1
+ 5 21752
+ 5 24249
+ 5 24250
+ 5 24251
+ 5 24252
+ 5 24253
+ 5 24254
+ 5 24255
+ 5 24256
+ 5 24257
+ 100 24258
+ 17 21805
+ 17 24260
+ 17 24261
+ 17 24262
+ 17 24263
+ 17 24264
+ 17 24265
+ 17 24266
+ 17 24267
+ 17 24268
+ 92 24269
= 24270 1
+ 100 24257
+ 5 24272
+ 92 24268
+ 17 24274
= 24275 25
= 24274 1
+ 100 24256
+ 5 24278
+ 92 24267
+ 17 24280
= 24281 25
= 24280 1
+ 100 24255
+ 5 24284
+ 92 24266
+ 17 24286
= 24287 25
= 24286 1
+ 100 24254
+ 5 24290
+ 92 24265
+ 17 24292
= 24293 25
= 24292 1
+ 100 24253
+ 5 24296
+ 92 24264
+ 17 24298
= 24299 25
= 24298 1
+ 100 24252
+ 5 24302
+ 92 24263
+ 17 24304
= 24305 25
= 24304 1
+ 100 24251
+ 5 24308
+ 92 24262
+ 17 24310
= 24311 25
= 24310 1
+ 100 24250
+ 5 24314
+ 92 24261
+ 17 24316
= 24317 25
= 24316 1
+ 100 24249
+ 5 24320
+ 92 24260
+ 17 24322
= 24323 25
spec 23299 21752 23300
refl 24321
law 24326
subst 24324 24320 24121 24325 24327
spec 23299 24249 23300
subst 24319 24321 24122 24328 24329
refl 24315
law 24331
subst 24318 24314 24122 24330 24332
spec 23299 24250 23300
subst 24313 24315 24123 24333 24334
refl 24309
law 24336
subst 24312 24308 24123 24335 24337
spec 23299 24251 23300
subst 24307 24309 24124 24338 24339
refl 24303
law 24341
subst 24306 24302 24124 24340 24342
spec 23299 24252 23300
subst 24301 24303 24125 24343 24344
refl 24297
law 24346
subst 24300 24296 24125 24345 24347
spec 23299 24253 23300
subst 24295 24297 24126 24348 24349
refl 24291
law 24351
subst 24294 24290 24126 24350 24352
spec 23299 24254 23300
subst 24289 24291 24127 24353 24354
refl 24285
law 24356
subst 24288 24284 24127 24355 24357
spec 23299 24255 23300
subst 24283 24285 24128 24358 24359
refl 24279
law 24361
subst 24282 24278 24128 24360 24362
spec 23299 24256 23300
subst 24277 24279 24129 24363 24364
refl 24273
law 24366
subst 24276 24272 24129 24365 24367
spec 23299 24257 23300
subst 24271 24273 24130 24368 24369
+ 21752 16305
+ 100 24371
+ 21805 4411
+ 92 24373
= 24374 9780
= 24373 1
+ 5 21751
+ 5 24377
+ 5 24378
+ 5 24379
+ 5 24380
+ 5 24381
+ 5 24382
+ 5 24383
+ 5 24384
+ 5 24385
+ 100 24386
+ 17 21804
+ 17 24388
+ 17 24389
+ 17 24390
+ 17 24391
+ 17 24392
+ 17 24393
+ 17 24394
+ 17 24395
+ 17 24396
+ 92 24397
= 24398 1
+ 100 24385
+ 5 24400
+ 92 24396
+ 17 24402
= 24403 25
= 24402 1
+ 100 24384
+ 5 24406
+ 92 24395
+ 17 24408
= 24409 25
= 24408 1
+ 100 24383
+ 5 24412
+ 92 24394
+ 17 24414
= 24415 25
= 24414 1
+ 100 24382
+ 5 24418
+ 92 24393
+ 17 24420
= 24421 25
= 24420 1
+ 100 24381
+ 5 24424
+ 92 24392
+ 17 24426
= 24427 25
= 24426 1
+ 100 24380
+ 5 24430
+ 92 24391
+ 17 24432
= 24433 25
= 24432 1
+ 100 24379
+ 5 24436
+ 92 24390
+ 17 24438
= 24439 25
= 24438 1
+ 100 24378
+ 5 24442
+ 92 24389
+ 17 24444
= 24445 25
= 24444 1
+ 100 24377
+ 5 24448
+ 92 24388
+ 17 24450
= 24451 25
spec 23299 21751 23300
refl 24449
law 24454
subst 24452 24448 24249 24453 24455
spec 23299 24377 23300
subst 24447 24449 24250 24456 24457
refl 24443
law 24459
subst 24446 24442 24250 24458 24460
spec 23299 24378 23300
subst 24441 24443 24251 24461 24462
refl 24437
law 24464
subst 24440 24436 24251 24463 24465
spec 23299 24379 23300
subst 24435 24437 24252 24466 24467
refl 24431
law 24469
subst 24434 24430 24252 24468 24470
spec 23299 24380 23300
subst 24429 24431 24253 24471 24472
refl 24425
law 24474
subst 24428 24424 24253 24473 24475
spec 23299 24381 23300
subst 24423 24425 24254 24476 24477
refl 24419
law 24479
subst 24422 24418 24254 24478 24480
spec 23299 24382 23300
subst 24417 24419 24255 24481 24482
refl 24413
law 24484
subst 24416 24412 24255 24483 24485
spec 23299 24383 23300
subst 24411 24413 24256 24486 24487
refl 24407
law 24489
subst 24410 24406 24256 24488 24490
spec 23299 24384 23300
subst 24405 24407 24257 24491 24492
refl 24401
law 24494
subst 24404 24400 24257 24493 24495
spec 23299 24385 23300
subst 24399 24401 24258 24496 24497
+ 21751 16305
+ 100 24499
+ 21804 4411
+ 92 24501
= 24502 9780
= 24501 1
+ 5 21750
+ 5 24505
+ 5 24506
+ 5 24507
+ 5 24508
+ 5 24509
+ 5 24510
+ 5 24511
+ 5 24512
+ 5 24513
+ 92 24514
+ 17 21803
+ 17 24516
+ 17 24517
+ 17 24518
+ 17 24519
+ 17 24520
+ 17 24521
+ 17 24522
+ 17 24523
+ 17 24524
+ 85 24525
= 24526 1
+ 92 24513
+ 5 24528
+ 85 24524
+ 17 24530
= 24531 25
= 24530 1
+ 92 24512
+ 5 24534
+ 85 24523
+ 17 24536
= 24537 25
= 24536 1
+ 92 24511
+ 5 24540
+ 85 24522
+ 17 24542
= 24543 25
= 24542 1
+ 92 24510
+ 5 24546
+ 85 24521
+ 17 24548
= 24549 25
= 24548 1
+ 92 24509
+ 5 24552
+ 85 24520
+ 17 24554
= 24555 25
= 24554 1
+ 92 24508
+ 5 24558
+ 85 24519
+ 17 24560
= 24561 25
= 24560 1
+ 92 24507
+ 5 24564
+ 85 24518
+ 17 24566
= 24567 25
= 24566 1
+ 92 24506
+ 5 24570
+ 85 24517
+ 17 24572
= 24573 25
= 24572 1
+ 92 24505
+ 5 24576
+ 85 24516
+ 17 24578
= 24579 25
+ 85 25
+ 17 9784
= 24581 24582
spec 10709 5 10710
spec 24583 21750 24584
refl 24577
law 24586
subst 24580 24576 24377 24585 24587
spec 24583 24505 24584
subst 24575 24577 24378 24588 24589
refl 24571
law 24591
subst 24574 24570 24378 24590 24592
spec 24583 24506 24584
subst 24569 24571 24379 24593 24594
refl 24565
law 24596
subst 24568 24564 24379 24595 24597
spec 24583 24507 24584
subst 24563 24565 24380 24598 24599
refl 24559
law 24601
subst 24562 24558 24380 24600 24602
spec 24583 24508 24584
subst 24557 24559 24381 24603 24604
refl 24553
law 24606
subst 24556 24552 24381 24605 24607
spec 24583 24509 24584
subst 24551 24553 24382 24608 24609
refl 24547
law 24611
subst 24550 24546 24382 24610 24612
spec 24583 24510 24584
subst 24545 24547 24383 24613 24614
refl 24541
law 24616
subst 24544 24540 24383 24615 24617
spec 24583 24511 24584
subst 24539 24541 24384 24618 24619
refl 24535
law 24621
subst 24538 24534 24384 24620 24622
spec 24583 24512 24584
subst 24533 24535 24385 24623 24624
refl 24529
law 24626
subst 24532 24528 24385 24625 24627
spec 24583 24513 24584
subst 24527 24529 24386 24628 24629
+ 21750 16305
+ 92 24631
+ 21803 4411
+ 85 24633
= 24634 9784
= 24633 1
+ 5 21749
+ 5 24637
+ 5 24638
+ 5 24639
+ 5 24640
+ 5 24641
+ 5 24642
+ 5 24643
+ 5 24644
+ 5 24645
+ 92 24646
+ 17 21802
+ 17 24648
+ 17 24649
+ 17 24650
+ 17 24651
+ 17 24652
+ 17 24653
+ 17 24654
+ 17 24655
+ 17 24656
+ 85 24657
= 24658 1
+ 92 24645
+ 5 24660
+ 85 24656
+ 17 24662
= 24663 25
= 24662 1
+ 92 24644
+ 5 24666
+ 85 24655
+ 17 24668
= 24669 25
= 24668 1
+ 92 24643
+ 5 24672
+ 85 24654
+ 17 24674
= 24675 25
= 24674 1
+ 92 24642
+ 5 24678
+ 85 24653
+ 17 24680
= 24681 25
= 24680 1
+ 92 24641
+ 5 24684
+ 85 24652
+ 17 24686
= 24687 25
= 24686 1
+ 92 24640
+ 5 24690
+ 85 24651
+ 17 24692
= 24693 25
= 24692 1
+ 92 24639
+ 5 24696
+ 85 24650
+ 17 24698
= 24699 25
= 24698 1
+ 92 24638
+ 5 24702
+ 85 24649
+ 17 24704
= 24705 25
= 24704 1
+ 92 24637
+ 5 24708
+ 85 24648
+ 17 24710
= 24711 25
spec 24583 21749 24584
refl 24709
law 24714
subst 24712 24708 24505 24713 24715
spec 24583 24637 24584
subst 24707 24709 24506 24716 24717
refl 24703
law 24719
subst 24706 24702 24506 24718 24720
spec 24583 24638 24584
subst 24701 24703 24507 24721 24722
refl 24697
law 24724
subst 24700 24696 24507 24723 24725
spec 24583 24639 24584
subst 24695 24697 24508 24726 24727
refl 24691
law 24729
subst 24694 24690 24508 24728 24730
spec 24583 24640 24584
subst 24689 24691 24509 24731 24732
refl 24685
law 24734
subst 24688 24684 24509 24733 24735
spec 24583 24641 24584
subst 24683 24685 24510 24736 24737
refl 24679
law 24739
subst 24682 24678 24510 24738 24740
spec 24583 24642 24584
subst 24677 24679 24511 24741 24742
refl 24673
law 24744
subst 24676 24672 24511 24743 24745
spec 24583 24643 24584
subst 24671 24673 24512 24746 24747
refl 24667
law 24749
subst 24670 24666 24512 24748 24750
spec 24583 24644 24584
subst 24665 24667 24513 24751 24752
refl 24661
law 24754
subst 24664 24660 24513 24753 24755
spec 24583 24645 24584
subst 24659 24661 24514 24756 24757
+ 21749 16305
+ 92 24759
+ 21802 4411
+ 85 24761
= 24762 9784
= 24761 1
+ 5 21748
+ 5 24765
+ 5 24766
+ 5 24767
+ 5 24768
+ 5 24769
+ 5 24770
+ 5 24771
+ 5 24772
+ 5 24773
+ 92 24774
+ 17 21801
+ 17 24776
+ 17 24777
+ 17 24778
+ 17 24779
+ 17 24780
+ 17 24781
+ 17 24782
+ 17 24783
+ 17 24784
+ 85 24785
= 24786 1
+ 92 24773
+ 5 24788
+ 85 24784
+ 17 24790
= 24791 25
= 24790 1
+ 92 24772
+ 5 24794
+ 85 24783
+ 17 24796
= 24797 25
= 24796 1
+ 92 24771
+ 5 24800
+ 85 24782
+ 17 24802
= 24803 25
= 24802 1
+ 92 24770
+ 5 24806
+ 85 24781
+ 17 24808
= 24809 25
= 24808 1
+ 92 24769
+ 5 24812
+ 85 24780
+ 17 24814
= 24815 25
= 24814 1
+ 92 24768
+ 5 24818
+ 85 24779
+ 17 24820
= 24821 25
= 24820 1
+ 92 24767
+ 5 24824
+ 85 24778
+ 17 24826
= 24827 25
= 24826 1
+ 92 24766
+ 5 24830
+ 85 24777
+ 17 24832
= 24833 25
= 24832 1
+ 92 24765
+ 5 24836
+ 85 24776
+ 17 24838
= 24839 25
spec 24583 21748 24584
refl 24837
law 24842
subst 24840 24836 24637 24841 24843
spec 24583 24765 24584
subst 24835 24837 24638 24844 24845
refl 24831
law 24847
subst 24834 24830 24638 24846 24848
spec 24583 24766 24584
subst 24829 24831 24639 24849 24850
refl 24825
law 24852
subst 24828 24824 24639 24851 24853
spec 24583 24767 24584
subst 24823 24825 24640 24854 24855
refl 24819
law 24857
subst 24822 24818 24640 24856 24858
spec 24583 24768 24584
subst 24817 24819 24641 24859 24860
refl 24813
law 24862
subst 24816 24812 24641 24861 24863
spec 24583 24769 24584
subst 24811 24813 24642 24864 24865
refl 24807
law 24867
subst 24810 24806 24642 24866 24868
spec 24583 24770 24584
subst 24805 24807 24643 24869 24870
refl 24801
law 24872
subst 24804 24800 24643 24871 24873
spec 24583 24771 24584
subst 24799 24801 24644 24874 24875
refl 24795
law 24877
subst 24798 24794 24644 24876 24878
spec 24583 24772 24584
subst 24793 24795 24645 24879 24880
refl 24789
law 24882
subst 24792 24788 24645 24881 24883
spec 24583 24773 24584
subst 24787 24789 24646 24884 24885
+ 21748 16305
+ 92 24887
+ 21801 4411
+ 85 24889
= 24890 9784
= 24889 1
+ 5 21747
+ 5 24893
+ 5 24894
+ 5 24895
+ 5 24896
+ 5 24897
+ 5 24898
+ 5 24899
+ 5 24900
+ 5 24901
+ 92 24902
+ 17 21800
+ 17 24904
+ 17 24905
+ 17 24906
+ 17 24907
+ 17 24908
+ 17 24909
+ 17 24910
+ 17 24911
+ 17 24912
+ 85 24913
= 24914 1
+ 92 24901
+ 5 24916
+ 85 24912
+ 17 24918
= 24919 25
= 24918 1
+ 92 24900
+ 5 24922
+ 85 24911
+ 17 24924
= 24925 25
= 24924 1
+ 92 24899
+ 5 24928
+ 85 24910
+ 17 24930
= 24931 25
= 24930 1
+ 92 24898
+ 5 24934
+ 85 24909
+ 17 24936
= 24937 25
= 24936 1
+ 92 24897
+ 5 24940
+ 85 24908
+ 17 24942
= 24943 25
= 24942 1
+ 92 24896
+ 5 24946
+ 85 24907
+ 17 24948
= 24949 25
= 24948 1
+ 92 24895
+ 5 24952
+ 85 24906
+ 17 24954
= 24955 25
= 24954 1
+ 92 24894
+ 5 24958
+ 85 24905
+ 17 24960
= 24961 25
= 24960 1
+ 92 24893
+ 5 24964
+ 85 24904
+ 17 24966
= 24967 25
spec 24583 21747 24584
refl 24965
law 24970
subst 24968 24964 24765 24969 24971
spec 24583 24893 24584
subst 24963 24965 24766 24972 24973
refl 24959
law 24975
subst 24962 24958 24766 24974 24976
spec 24583 24894 24584
subst 24957 24959 24767 24977 24978
refl 24953
law 24980
subst 24956 24952 24767 24979 24981
spec 24583 24895 24584
subst 24951 24953 24768 24982 24983
refl 24947
law 24985
subst 24950 24946 24768 24984 24986
spec 24583 24896 24584
subst 24945 24947 24769 24987 24988
refl 24941
law 24990
subst 24944 24940 24769 24989 24991
spec 24583 24897 24584
subst 24939 24941 24770 24992 24993
refl 24935
law 24995
subst 24938 24934 24770 24994 24996
spec 24583 24898 24584
subst 24933 24935 24771 24997 24998
refl 24929
law 25000
subst 24932 24928 24771 24999 25001
spec 24583 24899 24584
subst 24927 24929 24772 25002 25003
refl 24923
law 25005
subst 24926 24922 24772 25004 25006
spec 24583 24900 24584
subst 24921 24923 24773 25007 25008
refl 24917
law 25010
subst 24920 24916 24773 25009 25011
spec 24583 24901 24584
subst 24915 24917 24774 25012 25013
+ 21747 16305
+ 92 25015
+ 21800 4411
+ 85 25017
= 25018 9784
= 25017 1
+ 5 121
+ 5 25021
+ 5 25022
+ 5 25023
+ 5 25024
+ 5 25025
+ 5 25026
+ 5 25027
+ 5 25028
+ 5 25029
+ 92 25030
+ 17 214
+ 17 25032
+ 17 25033
+ 17 25034
+ 17 25035
+ 17 25036
+ 17 25037
+ 17 25038
+ 17 25039
+ 17 25040
+ 85 25041
= 25042 1
+ 92 25029
+ 5 25044
+ 85 25040
+ 17 25046
= 25047 25
= 25046 1
+ 92 25028
+ 5 25050
+ 85 25039
+ 17 25052
= 25053 25
= 25052 1
+ 92 25027
+ 5 25056
+ 85 25038
+ 17 25058
= 25059 25
= 25058 1
+ 92 25026
+ 5 25062
+ 85 25037
+ 17 25064
= 25065 25
= 25064 1
+ 92 25025
+ 5 25068
+ 85 25036
+ 17 25070
= 25071 25
= 25070 1
+ 92 25024
+ 5 25074
+ 85 25035
+ 17 25076
= 25077 25
= 25076 1
+ 92 25023
+ 5 25080
+ 85 25034
+ 17 25082
= 25083 25
= 25082 1
+ 92 25022
+ 5 25086
+ 85 25033
+ 17 25088
= 25089 25
= 25088 1
+ 92 25021
+ 5 25092
+ 85 25032
+ 17 25094
= 25095 25
spec 24583 121 24584
refl 25093
law 25098
subst 25096 25092 24893 25097 25099
spec 24583 25021 24584
subst 25091 25093 24894 25100 25101
refl 25087
law 25103
subst 25090 25086 24894 25102 25104
spec 24583 25022 24584
subst 25085 25087 24895 25105 25106
refl 25081
law 25108
subst 25084 25080 24895 25107 25109
spec 24583 25023 24584
subst 25079 25081 24896 25110 25111
refl 25075
law 25113
subst 25078 25074 24896 25112 25114
spec 24583 25024 24584
subst 25073 25075 24897 25115 25116
refl 25069
law 25118
subst 25072 25068 24897 25117 25119
spec 24583 25025 24584
subst 25067 25069 24898 25120 25121
refl 25063
law 25123
subst 25066 25062 24898 25122 25124
spec 24583 25026 24584
subst 25061 25063 24899 25125 25126
refl 25057
law 25128
subst 25060 25056 24899 25127 25129
spec 24583 25027 24584
subst 25055 25057 24900 25130 25131
refl 25051
law 25133
subst 25054 25050 24900 25132 25134
spec 24583 25028 24584
subst 25049 25051 24901 25135 25136
refl 25045
law 25138
subst 25048 25044 24901 25137 25139
spec 24583 25029 24584
subst 25043 25045 24902 25140 25141
+ 121 16305
+ 92 25143
+ 214 4411
+ 85 25145
= 25146 9784
= 25145 1
+ 121 16304
+ 5 25149
+ 214 4410
+ 17 25151
= 25152 25
= 25151 1
+ 121 16303
+ 5 25155
+ 214 4409
+ 17 25157
= 25158 25
= 25157 1
+ 121 16302
+ 5 25161
+ 214 4408
+ 17 25163
= 25164 25
= 25163 1
+ 121 2744
+ 5 25167
+ 214 4407
+ 17 25169
= 25170 25
= 25169 1
+ 121 2743
+ 5 25173
+ 214 4406
+ 17 25175
= 25176 25
= 25175 1
+ 121 2742
+ 5 25179
+ 214 4405
+ 17 25181
= 25182 25
= 25181 1
+ 121 2741
+ 5 25185
+ 214 4404
+ 17 25187
= 25188 25
= 25187 1
+ 121 2740
+ 5 25191
+ 214 4403
+ 17 25193
= 25194 25
= 25193 1
+ 5 11112
+ 214 17
+ 17 25198
= 25199 25
spec 7316 5 7317
refl 25197
law 25202
subst 25200 11112 25021 25201 25203
+ 214 25
+ 17 7016
= 25205 25206
spec 7023 5 7024
spec 25207 5 25208
subst 25196 25197 25022 25204 25209
refl 25192
law 25211
subst 25195 25191 25022 25210 25212
spec 25207 2740 25208
subst 25190 25192 25023 25213 25214
refl 25186
law 25216
subst 25189 25185 25023 25215 25217
spec 25207 2741 25208
subst 25184 25186 25024 25218 25219
refl 25180
law 25221
subst 25183 25179 25024 25220 25222
spec 25207 2742 25208
subst 25178 25180 25025 25223 25224
refl 25174
law 25226
subst 25177 25173 25025 25225 25227
spec 25207 2743 25208
subst 25172 25174 25026 25228 25229
refl 25168
law 25231
subst 25171 25167 25026 25230 25232
spec 25207 2744 25208
subst 25166 25168 25027 25233 25234
refl 25162
law 25236
subst 25165 25161 25027 25235 25237
spec 25207 16302 25208
subst 25160 25162 25028 25238 25239
refl 25156
law 25241
subst 25159 25155 25028 25240 25242
spec 25207 16303 25208
subst 25154 25156 25029 25243 25244
refl 25150
law 25246
subst 25153 25149 25029 25245 25247
spec 25207 16304 25208
subst 25148 25150 25030 25248 25249
refl 25144
law 25251
subst 25147 25143 25030 25250 25252
spec 22831 16305 22832
subst 25020 25144 25031 25253 25254
subst 25020 25031 24902 25142 25255
refl 25016
law 25257
subst 25019 25015 24902 25256 25258
spec 22841 16305 22842
subst 24892 25016 24903 25259 25260
subst 24892 24903 24774 25014 25261
refl 24888
law 25263
subst 24891 24887 24774 25262 25264
spec 22851 16305 22852
subst 24764 24888 24775 25265 25266
subst 24764 24775 24646 24886 25267
refl 24760
law 25269
subst 24763 24759 24646 25268 25270
spec 22861 16305 22862
subst 24636 24760 24647 25271 25272
subst 24636 24647 24514 24758 25273
refl 24632
law 25275
subst 24635 24631 24514 25274 25276
spec 22871 16305 22872
subst 24504 24632 24515 25277 25278
subst 24504 24515 24386 24630 25279
refl 24500
law 25281
subst 24503 24499 24386 25280 25282
spec 22881 16305 22882
subst 24376 24500 24387 25283 25284
subst 24376 24387 24258 24498 25285
refl 24372
law 25287
subst 24375 24371 24258 25286 25288
spec 22891 16305 22892
subst 24248 24372 24259 25289 25290
subst 24248 24259 24130 24370 25291
refl 24244
law 25293
subst 24247 24243 24130 25292 25294
spec 22901 16305 22902
subst 24120 24244 24131 25295 25296
subst 24120 24131 24002 24242 25297
refl 24116
law 25299
subst 24119 24115 24002 25298 25300
spec 22911 16305 22912
subst 23992 24116 24003 25301 25302
subst 23992 24003 23874 24114 25303
refl 23988
law 25305
subst 23991 23987 23874 25304 25306
spec 22921 16305 22922
subst 23864 23988 23875 25307 25308
subst 23864 23875 23746 23986 25309
refl 23860
law 25311
subst 23863 23859 23746 25310 25312
spec 22931 16305 22932
subst 23736 23860 23747 25313 25314
subst 23736 23747 23618 23858 25315
refl 23732
law 25317
subst 23735 23731 23618 25316 25318
spec 22941 16305 22942
subst 23608 23732 23619 25319 25320
subst 23608 23619 23490 23730 25321
refl 23604
law 25323
subst 23607 23603 23490 25322 25324
spec 22951 16305 22952
subst 23480 23604 23491 25325 25326
subst 23480 23491 23362 23602 25327
refl 23476
law 25329
subst 23479 23475 23362 25328 25330
spec 22961 16305 22962
subst 23352 23476 23363 25331 25332
subst 23352 23363 23230 23474 25333
refl 23348
law 25335
subst 23351 23347 23230 25334 25336
spec 22971 16305 22972
subst 23220 23348 23231 25337 25338
subst 23220 23231 23102 23346 25339
refl 23216
law 25341
subst 23219 23215 23102 25340 25342
spec 22981 16305 22982
subst 23092 23216 23103 25343 25344
subst 23092 23103 21798 23214 25345
+ 21788 117
+ 21815 115
= 25348 22979
refl 25347
law 25350
subst 25349 117 16305 16549 25351
= 21784 20850
= 21738 1
+ 109 21751
+ 25355 11302
+ 106 21804
+ 25357 11309
= 25358 1
+ 21751 11302
+ 109 25360
+ 21804 11309
+ 106 25362
= 25363 3715
= 25362 1
+ 100 21750
+ 100 25366
+ 100 25367
+ 100 25368
+ 100 25369
+ 100 25370
+ 100 25371
+ 100 25372
+ 100 25373
+ 100 25374
+ 92 25375
+ 92 21803
+ 92 25377
+ 92 25378
+ 92 25379
+ 92 25380
+ 92 25381
+ 92 25382
+ 92 25383
+ 92 25384
+ 92 25385
+ 85 25386
= 25387 1
+ 92 25374
+ 100 25389
+ 85 25385
+ 92 25391
= 25392 9780
= 25391 1
+ 92 25373
+ 100 25395
+ 85 25384
+ 92 25397
= 25398 9780
= 25397 1
+ 92 25372
+ 100 25401
+ 85 25383
+ 92 25403
= 25404 9780
= 25403 1
+ 92 25371
+ 100 25407
+ 85 25382
+ 92 25409
= 25410 9780
= 25409 1
+ 92 25370
+ 100 25413
+ 85 25381
+ 92 25415
= 25416 9780
= 25415 1
+ 92 25369
+ 100 25419
+ 85 25380
+ 92 25421
= 25422 9780
= 25421 1
+ 92 25368
+ 100 25425
+ 85 25379
+ 92 25427
= 25428 9780
= 25427 1
+ 92 25367
+ 100 25431
+ 85 25378
+ 92 25433
= 25434 9780
= 25433 1
+ 92 25366
+ 100 25437
+ 85 25377
+ 92 25439
= 25440 9780
spec 11408 21750 11409
refl 25438
law 25443
subst 25441 25437 21752 25442 25444
spec 11408 25366 11409
subst 25436 25438 21753 25445 25446
refl 25432
law 25448
subst 25435 25431 21753 25447 25449
spec 11408 25367 11409
subst 25430 25432 21754 25450 25451
refl 25426
law 25453
subst 25429 25425 21754 25452 25454
spec 11408 25368 11409
subst 25424 25426 21755 25455 25456
refl 25420
law 25458
subst 25423 25419 21755 25457 25459
spec 11408 25369 11409
subst 25418 25420 21756 25460 25461
refl 25414
law 25463
subst 25417 25413 21756 25462 25464
spec 11408 25370 11409
subst 25412 25414 21757 25465 25466
refl 25408
law 25468
subst 25411 25407 21757 25467 25469
spec 11408 25371 11409
subst 25406 25408 21758 25470 25471
refl 25402
law 25473
subst 25405 25401 21758 25472 25474
spec 11408 25372 11409
subst 25400 25402 21759 25475 25476
refl 25396
law 25478
subst 25399 25395 21759 25477 25479
spec 11408 25373 11409
subst 25394 25396 21760 25480 25481
refl 25390
law 25483
subst 25393 25389 21760 25482 25484
spec 11408 25374 11409
subst 25388 25390 21761 25485 25486
+ 21750 11302
+ 92 25488
+ 21803 11309
+ 85 25490
= 25491 9784
= 25490 1
+ 100 21749
+ 100 25494
+ 100 25495
+ 100 25496
+ 100 25497
+ 100 25498
+ 100 25499
+ 100 25500
+ 100 25501
+ 100 25502
+ 92 25503
+ 92 21802
+ 92 25505
+ 92 25506
+ 92 25507
+ 92 25508
+ 92 25509
+ 92 25510
+ 92 25511
+ 92 25512
+ 92 25513
+ 85 25514
= 25515 1
+ 92 25502
+ 100 25517
+ 85 25513
+ 92 25519
= 25520 9780
= 25519 1
+ 92 25501
+ 100 25523
+ 85 25512
+ 92 25525
= 25526 9780
= 25525 1
+ 92 25500
+ 100 25529
+ 85 25511
+ 92 25531
= 25532 9780
= 25531 1
+ 92 25499
+ 100 25535
+ 85 25510
+ 92 25537
= 25538 9780
= 25537 1
+ 92 25498
+ 100 25541
+ 85 25509
+ 92 25543
= 25544 9780
= 25543 1
+ 92 25497
+ 100 25547
+ 85 25508
+ 92 25549
= 25550 9780
= 25549 1
+ 92 25496
+ 100 25553
+ 85 25507
+ 92 25555
= 25556 9780
= 25555 1
+ 92 25495
+ 100 25559
+ 85 25506
+ 92 25561
= 25562 9780
= 25561 1
+ 92 25494
+ 100 25565
+ 85 25505
+ 92 25567
= 25568 9780
spec 11408 21749 11409
refl 25566
law 25571
subst 25569 25565 25366 25570 25572
spec 11408 25494 11409
subst 25564 25566 25367 25573 25574
refl 25560
law 25576
subst 25563 25559 25367 25575 25577
spec 11408 25495 11409
subst 25558 25560 25368 25578 25579
refl 25554
law 25581
subst 25557 25553 25368 25580 25582
spec 11408 25496 11409
subst 25552 25554 25369 25583 25584
refl 25548
law 25586
subst 25551 25547 25369 25585 25587
spec 11408 25497 11409
subst 25546 25548 25370 25588 25589
refl 25542
law 25591
subst 25545 25541 25370 25590 25592
spec 11408 25498 11409
subst 25540 25542 25371 25593 25594
refl 25536
law 25596
subst 25539 25535 25371 25595 25597
spec 11408 25499 11409
subst 25534 25536 25372 25598 25599
refl 25530
law 25601
subst 25533 25529 25372 25600 25602
spec 11408 25500 11409
subst 25528 25530 25373 25603 25604
refl 25524
law 25606
subst 25527 25523 25373 25605 25607
spec 11408 25501 11409
subst 25522 25524 25374 25608 25609
refl 25518
law 25611
subst 25521 25517 25374 25610 25612
spec 11408 25502 11409
subst 25516 25518 25375 25613 25614
+ 21749 11302
+ 92 25616
+ 21802 11309
+ 85 25618
= 25619 9784
= 25618 1
+ 100 21748
+ 100 25622
+ 100 25623
+ 100 25624
+ 100 25625
+ 100 25626
+ 100 25627
+ 100 25628
+ 100 25629
+ 100 25630
+ 92 25631
+ 92 21801
+ 92 25633
+ 92 25634
+ 92 25635
+ 92 25636
+ 92 25637
+ 92 25638
+ 92 25639
+ 92 25640
+ 92 25641
+ 85 25642
= 25643 1
+ 92 25630
+ 100 25645
+ 85 25641
+ 92 25647
= 25648 9780
= 25647 1
+ 92 25629
+ 100 25651
+ 85 25640
+ 92 25653
= 25654 9780
= 25653 1
+ 92 25628
+ 100 25657
+ 85 25639
+ 92 25659
= 25660 9780
= 25659 1
+ 92 25627
+ 100 25663
+ 85 25638
+ 92 25665
= 25666 9780
= 25665 1
+ 92 25626
+ 100 25669
+ 85 25637
+ 92 25671
= 25672 9780
= 25671 1
+ 92 25625
+ 100 25675
+ 85 25636
+ 92 25677
= 25678 9780
= 25677 1
+ 92 25624
+ 100 25681
+ 85 25635
+ 92 25683
= 25684 9780
= 25683 1
+ 92 25623
+ 100 25687
+ 85 25634
+ 92 25689
= 25690 9780
= 25689 1
+ 92 25622
+ 100 25693
+ 85 25633
+ 92 25695
= 25696 9780
spec 11408 21748 11409
refl 25694
law 25699
subst 25697 25693 25494 25698 25700
spec 11408 25622 11409
subst 25692 25694 25495 25701 25702
refl 25688
law 25704
subst 25691 25687 25495 25703 25705
spec 11408 25623 11409
subst 25686 25688 25496 25706 25707
refl 25682
law 25709
subst 25685 25681 25496 25708 25710
spec 11408 25624 11409
subst 25680 25682 25497 25711 25712
refl 25676
law 25714
subst 25679 25675 25497 25713 25715
spec 11408 25625 11409
subst 25674 25676 25498 25716 25717
refl 25670
law 25719
subst 25673 25669 25498 25718 25720
spec 11408 25626 11409
subst 25668 25670 25499 25721 25722
refl 25664
law 25724
subst 25667 25663 25499 25723 25725
spec 11408 25627 11409
subst 25662 25664 25500 25726 25727
refl 25658
law 25729
subst 25661 25657 25500 25728 25730
spec 11408 25628 11409
subst 25656 25658 25501 25731 25732
refl 25652
law 25734
subst 25655 25651 25501 25733 25735
spec 11408 25629 11409
subst 25650 25652 25502 25736 25737
refl 25646
law 25739
subst 25649 25645 25502 25738 25740
spec 11408 25630 11409
subst 25644 25646 25503 25741 25742
+ 21748 11302
+ 92 25744
+ 21801 11309
+ 85 25746
= 25747 9784
= 25746 1
+ 100 21747
+ 100 25750
+ 100 25751
+ 100 25752
+ 100 25753
+ 100 25754
+ 100 25755
+ 100 25756
+ 100 25757
+ 100 25758
+ 92 25759
+ 92 21800
+ 92 25761
+ 92 25762
+ 92 25763
+ 92 25764
+ 92 25765
+ 92 25766
+ 92 25767
+ 92 25768
+ 92 25769
+ 85 25770
= 25771 1
+ 92 25758
+ 100 25773
+ 85 25769
+ 92 25775
= 25776 9780
= 25775 1
+ 92 25757
+ 100 25779
+ 85 25768
+ 92 25781
= 25782 9780
= 25781 1
+ 92 25756
+ 100 25785
+ 85 25767
+ 92 25787
= 25788 9780
= 25787 1
+ 92 25755
+ 100 25791
+ 85 25766
+ 92 25793
= 25794 9780
= 25793 1
+ 92 25754
+ 100 25797
+ 85 25765
+ 92 25799
= 25800 9780
= 25799 1
+ 92 25753
+ 100 25803
+ 85 25764
+ 92 25805
= 25806 9780
= 25805 1
+ 92 25752
+ 100 25809
+ 85 25763
+ 92 25811
= 25812 9780
= 25811 1
+ 92 25751
+ 100 25815
+ 85 25762
+ 92 25817
= 25818 9780
= 25817 1
+ 92 25750
+ 100 25821
+ 85 25761
+ 92 25823
= 25824 9780
spec 11408 21747 11409
refl 25822
law 25827
subst 25825 25821 25622 25826 25828
spec 11408 25750 11409
subst 25820 25822 25623 25829 25830
refl 25816
law 25832
subst 25819 25815 25623 25831 25833
spec 11408 25751 11409
subst 25814 25816 25624 25834 25835
refl 25810
law 25837
subst 25813 25809 25624 25836 25838
spec 11408 25752 11409
subst 25808 25810 25625 25839 25840
refl 25804
law 25842
subst 25807 25803 25625 25841 25843
spec 11408 25753 11409
subst 25802 25804 25626 25844 25845
refl 25798
law 25847
subst 25801 25797 25626 25846 25848
spec 11408 25754 11409
subst 25796 25798 25627 25849 25850
refl 25792
law 25852
subst 25795 25791 25627 25851 25853
spec 11408 25755 11409
subst 25790 25792 25628 25854 25855
refl 25786
law 25857
subst 25789 25785 25628 25856 25858
spec 11408 25756 11409
subst 25784 25786 25629 25859 25860
refl 25780
law 25862
subst 25783 25779 25629 25861 25863
spec 11408 25757 11409
subst 25778 25780 25630 25864 25865
refl 25774
law 25867
subst 25777 25773 25630 25866 25868
spec 11408 25758 11409
subst 25772 25774 25631 25869 25870
+ 21747 11302
+ 92 25872
+ 21800 11309
+ 85 25874
= 25875 9784
= 25874 1
+ 100 121
+ 100 25878
+ 100 25879
+ 100 25880
+ 100 25881
+ 100 25882
+ 100 25883
+ 100 25884
+ 100 25885
+ 100 25886
+ 92 25887
+ 92 214
+ 92 25889
+ 92 25890
+ 92 25891
+ 92 25892
+ 92 25893
+ 92 25894
+ 92 25895
+ 92 25896
+ 92 25897
+ 85 25898
= 25899 1
+ 92 25886
+ 100 25901
+ 85 25897
+ 92 25903
= 25904 9780
= 25903 1
+ 92 25885
+ 100 25907
+ 85 25896
+ 92 25909
= 25910 9780
= 25909 1
+ 92 25884
+ 100 25913
+ 85 25895
+ 92 25915
= 25916 9780
= 25915 1
+ 92 25883
+ 100 25919
+ 85 25894
+ 92 25921
= 25922 9780
= 25921 1
+ 92 25882
+ 100 25925
+ 85 25893
+ 92 25927
= 25928 9780
= 25927 1
+ 92 25881
+ 100 25931
+ 85 25892
+ 92 25933
= 25934 9780
= 25933 1
+ 92 25880
+ 100 25937
+ 85 25891
+ 92 25939
= 25940 9780
= 25939 1
+ 92 25879
+ 100 25943
+ 85 25890
+ 92 25945
= 25946 9780
= 25945 1
+ 92 25878
+ 100 25949
+ 85 25889
+ 92 25951
= 25952 9780
spec 11408 121 11409
refl 25950
law 25955
subst 25953 25949 25750 25954 25956
spec 11408 25878 11409
subst 25948 25950 25751 25957 25958
refl 25944
law 25960
subst 25947 25943 25751 25959 25961
spec 11408 25879 11409
subst 25942 25944 25752 25962 25963
refl 25938
law 25965
subst 25941 25937 25752 25964 25966
spec 11408 25880 11409
subst 25936 25938 25753 25967 25968
refl 25932
law 25970
subst 25935 25931 25753 25969 25971
spec 11408 25881 11409
subst 25930 25932 25754 25972 25973
refl 25926
law 25975
subst 25929 25925 25754 25974 25976
spec 11408 25882 11409
subst 25924 25926 25755 25977 25978
refl 25920
law 25980
subst 25923 25919 25755 25979 25981
spec 11408 25883 11409
subst 25918 25920 25756 25982 25983
refl 25914
law 25985
subst 25917 25913 25756 25984 25986
spec 11408 25884 11409
subst 25912 25914 25757 25987 25988
refl 25908
law 25990
subst 25911 25907 25757 25989 25991
spec 11408 25885 11409
subst 25906 25908 25758 25992 25993
refl 25902
law 25995
subst 25905 25901 25758 25994 25996
spec 11408 25886 11409
subst 25900 25902 25759 25997 25998
+ 121 11302
+ 92 26000
+ 214 11309
+ 85 26002
= 26003 9784
= 26002 1
+ 121 11301
+ 100 26006
+ 214 11308
+ 92 26008
= 26009 9780
= 26008 1
+ 121 11300
+ 100 26012
+ 214 11307
+ 92 26014
= 26015 9780
= 26014 1
+ 121 11299
+ 100 26018
+ 214 11306
+ 92 26020
= 26021 9780
= 26020 1
+ 121 11298
+ 100 26024
+ 214 9692
+ 92 26026
= 26027 9780
= 26026 1
+ 121 11297
+ 100 26030
+ 214 9691
+ 92 26032
= 26033 9780
= 26032 1
+ 121 11296
+ 100 26036
+ 214 9690
+ 92 26038
= 26039 9780
= 26038 1
+ 121 11295
+ 100 26042
+ 214 9689
+ 92 26044
= 26045 9780
= 26044 1
+ 121 11294
+ 100 26048
+ 214 9688
+ 92 26050
= 26051 9780
= 26050 1
+ 121 100
+ 100 26054
+ 214 92
+ 92 26056
= 26057 9780
spec 7316 100 7317
refl 26055
law 26060
subst 26058 26054 25878 26059 26061
+ 214 9780
+ 92 7016
= 26063 26064
spec 7023 100 7024
spec 26065 100 26066
subst 26053 26055 25879 26062 26067
refl 26049
law 26069
subst 26052 26048 25879 26068 26070
spec 26065 11294 26066
subst 26047 26049 25880 26071 26072
refl 26043
law 26074
subst 26046 26042 25880 26073 26075
spec 26065 11295 26066
subst 26041 26043 25881 26076 26077
refl 26037
law 26079
subst 26040 26036 25881 26078 26080
spec 26065 11296 26066
subst 26035 26037 25882 26081 26082
refl 26031
law 26084
subst 26034 26030 25882 26083 26085
spec 26065 11297 26066
subst 26029 26031 25883 26086 26087
refl 26025
law 26089
subst 26028 26024 25883 26088 26090
spec 26065 11298 26066
subst 26023 26025 25884 26091 26092
refl 26019
law 26094
subst 26022 26018 25884 26093 26095
spec 26065 11299 26066
subst 26017 26019 25885 26096 26097
refl 26013
law 26099
subst 26016 26012 25885 26098 26100
spec 26065 11300 26066
subst 26011 26013 25886 26101 26102
refl 26007
law 26104
subst 26010 26006 25886 26103 26105
spec 26065 11301 26066
subst 26005 26007 25887 26106 26107
refl 26001
law 26109
subst 26004 26000 25887 26108 26110
spec 22831 11302 22832
subst 25877 26001 25888 26111 26112
subst 25877 25888 25759 25999 26113
refl 25873
law 26115
subst 25876 25872 25759 26114 26116
spec 22841 11302 22842
subst 25749 25873 25760 26117 26118
subst 25749 25760 25631 25871 26119
refl 25745
law 26121
subst 25748 25744 25631 26120 26122
spec 22851 11302 22852
subst 25621 25745 25632 26123 26124
subst 25621 25632 25503 25743 26125
refl 25617
law 26127
subst 25620 25616 25503 26126 26128
spec 22861 11302 22862
subst 25493 25617 25504 26129 26130
subst 25493 25504 25375 25615 26131
refl 25489
law 26133
subst 25492 25488 25375 26132 26134
spec 22871 11302 22872
subst 25365 25489 25376 26135 26136
subst 25365 25376 21761 25487 26137
refl 25361
law 26139
subst 25364 25360 21761 26138 26140
+ 25357 1
+ 106 22869
= 26142 26143
spec 15736 21751 15737
spec 26144 11302 26145
subst 25359 25361 21788 26141 26146
+ 25355 101
+ 25357 461
= 26149 26142
= 461 1
= 461 12464
refl 101
law 26153
subst 26152 99 829 1776 26154
subst 26151 12255 11302 12441 26155
refl 26148
law 26157
subst 26150 101 11302 26156 26158
+ 1 461
= 21738 26160
= 21737 1
+ 125 9691
+ 477 9719
= 26164 1
+ 121 9691
+ 109 26166
+ 214 9719
+ 106 26168
= 26169 3715
= 26168 1
+ 121 9690
+ 92 26172
+ 214 9718
+ 85 26174
= 26175 9784
= 26174 1
+ 121 9689
+ 92 26178
+ 214 9717
+ 85 26180
= 26181 9784
= 26180 1
+ 121 9688
+ 92 26184
+ 214 9716
+ 85 26186
= 26187 9784
= 26186 1
+ 121 92
+ 92 26190
+ 214 85
+ 85 26192
= 26193 9784
spec 7316 92 7317
refl 26191
law 26196
subst 26194 26190 21747 26195 26197
+ 214 9784
= 26199 22830
spec 7023 92 7024
spec 26200 92 26201
subst 26189 26191 21748 26198 26202
refl 26185
law 26204
subst 26188 26184 21748 26203 26205
spec 26200 9688 26201
subst 26183 26185 21749 26206 26207
refl 26179
law 26209
subst 26182 26178 21749 26208 26210
spec 26200 9689 26201
subst 26177 26179 21750 26211 26212
refl 26173
law 26214
subst 26176 26172 21750 26213 26215
spec 26200 9690 26201
subst 26171 26173 21751 26216 26217
refl 26167
law 26219
subst 26170 26166 21751 26218 26220
spec 15732 9691 15738
subst 26165 26167 25355 26221 26222
+ 125 93
+ 477 459
= 26225 15730
= 459 1
= 459 12559
refl 93
law 26229
subst 26228 91 824 1751 26230
subst 26227 12302 9691 12547 26231
refl 26224
law 26233
subst 26226 93 9691 26232 26234
+ 1 459
= 21737 26236
= 21736 1
+ 0 125
spec 3 125 441
= 21736 2
= 21735 1
+ 110 457
+ 466 483
= 26244 1
+ 109 457
+ 106 483
= 26247 3715
refl 26246
law 26249
subst 26248 457 121 2563 26250
= 26244 7889
refl 26243
law 26253
subst 26252 110 109 21693 26254
subst 26245 26246 125 26251 26255
* 51 3715
+ 466 52
= 26257 26258
spec 2102 109 2103
spec 26259 121 26260
subst 26242 26243 125 26256 26261
refl 21779
law 26263
subst 26241 21778 125 26262 26264
subst 26238 26239 125 26240 26265
refl 21780
law 26267
subst 26237 21779 125 26266 26268
subst 26162 26224 26163 26235 26269
subst 26162 26163 25355 26223 26270
refl 21781
law 26272
subst 26161 21780 25355 26271 26273
subst 25354 26148 25356 26159 26274
subst 25354 25356 21788 26147 26275
refl 21782
law 26277
subst 25353 21781 21788 26276 26278
subst 23089 25347 23090 25352 26279
subst 23089 23090 21798 25346 26280
refl 21783
law 26282
subst 23088 21782 21798 26281 26283
subst 21787 23075 21799 23086 26284
subst 21787 21799 21777 23074 26285
subst 21786 21783 21777 26286 26283
+ 14563 12583
+ 14594 12589
= 26289 1
+ 14562 12583
+ 5 26291
+ 14593 12589
+ 17 26293
= 26294 25
= 26293 1
+ 14561 12583
+ 5 26297
+ 14592 12589
+ 17 26299
= 26300 25
= 26299 1
+ 14560 12583
+ 5 26303
+ 14591 12589
+ 17 26305
= 26306 25
= 26305 1
+ 14559 12583
+ 5 26309
+ 14590 12589
+ 17 26311
= 26312 25
= 26311 1
+ 14558 12583
+ 5 26315
+ 14589 12589
+ 17 26317
= 26318 25
= 26317 1
+ 14557 12583
+ 5 26321
+ 14588 12589
+ 17 26323
= 26324 25
= 26323 1
+ 14556 12583
+ 5 26327
+ 14587 12589
+ 17 26329
= 26330 25
= 26329 1
+ 14555 12583
+ 5 26333
+ 14586 12589
+ 17 26335
= 26336 25
= 26335 1
+ 14554 12583
+ 5 26339
+ 14585 12589
+ 17 26341
= 26342 25
= 26341 1
+ 125 12583
+ 5 26345
+ 477 12589
+ 17 26347
= 26348 25
= 26347 1
+ 121 12583
+ 109 26351
+ 214 12589
+ 106 26353
= 26354 3715
= 26353 1
+ 121 12582
+ 106 26357
+ 214 12588
+ 103 26359
= 26360 6989
= 26359 1
+ 121 12581
+ 106 26363
+ 214 12587
+ 103 26365
= 26366 6989
= 26365 1
+ 121 12580
+ 106 26369
+ 214 12586
+ 103 26371
= 26372 6989
= 26371 1
+ 121 12579
+ 106 26375
+ 214 12585
+ 103 26377
= 26378 6989
= 26377 1
+ 121 11323
+ 106 26381
+ 214 11336
+ 103 26383
= 26384 6989
= 26383 1
+ 121 11322
+ 100 26387
+ 214 11335
+ 92 26389
= 26390 9780
= 26389 1
+ 121 11321
+ 100 26393
+ 214 11334
+ 92 26395
= 26396 9780
= 26395 1
+ 121 11320
+ 100 26399
+ 214 11333
+ 92 26401
= 26402 9780
= 26401 1
+ 121 11319
+ 100 26405
+ 214 11332
+ 92 26407
= 26408 9780
= 26407 1
+ 121 11318
+ 100 26411
+ 214 11331
+ 92 26413
= 26414 9780
= 26413 1
+ 121 11317
+ 100 26417
+ 214 11330
+ 92 26419
= 26420 9780
= 26419 1
+ 121 11316
+ 100 26423
+ 214 11329
+ 92 26425
= 26426 9780
= 26425 1
+ 121 11315
+ 100 26429
+ 214 11328
+ 92 26431
= 26432 9780
= 26431 1
+ 121 11314
+ 100 26435
+ 214 11327
+ 92 26437
= 26438 9780
= 26437 1
+ 100 26166
+ 92 26168
= 26442 9780
refl 26441
law 26444
subst 26443 26166 21751 26218 26445
spec 26065 9691 26066
subst 26440 26441 21752 26446 26447
refl 26436
law 26449
subst 26439 26435 21752 26448 26450
spec 26065 11314 26066
subst 26434 26436 21753 26451 26452
refl 26430
law 26454
subst 26433 26429 21753 26453 26455
spec 26065 11315 26066
subst 26428 26430 21754 26456 26457
refl 26424
law 26459
subst 26427 26423 21754 26458 26460
spec 26065 11316 26066
subst 26422 26424 21755 26461 26462
refl 26418
law 26464
subst 26421 26417 21755 26463 26465
spec 26065 11317 26066
subst 26416 26418 21756 26466 26467
refl 26412
law 26469
subst 26415 26411 21756 26468 26470
spec 26065 11318 26066
subst 26410 26412 21757 26471 26472
refl 26406
law 26474
subst 26409 26405 21757 26473 26475
spec 26065 11319 26066
subst 26404 26406 21758 26476 26477
refl 26400
law 26479
subst 26403 26399 21758 26478 26480
spec 26065 11320 26066
subst 26398 26400 21759 26481 26482
refl 26394
law 26484
subst 26397 26393 21759 26483 26485
spec 26065 11321 26066
subst 26392 26394 21760 26486 26487
refl 26388
law 26489
subst 26391 26387 21760 26488 26490
spec 26065 11322 26066
subst 26386 26388 21761 26491 26492
refl 26382
law 26494
subst 26385 26381 21761 26493 26495
spec 7018 11323 7025
subst 26380 26382 21762 26496 26497
refl 26376
law 26499
subst 26379 26375 21762 26498 26500
spec 7018 12579 7025
subst 26374 26376 21763 26501 26502
refl 26370
law 26504
subst 26373 26369 21763 26503 26505
spec 7018 12580 7025
subst 26368 26370 21764 26506 26507
refl 26364
law 26509
subst 26367 26363 21764 26508 26510
spec 7018 12581 7025
subst 26362 26364 21765 26511 26512
refl 26358
law 26514
subst 26361 26357 21765 26513 26515
spec 7018 12582 7025
subst 26356 26358 21766 26516 26517
refl 26352
law 26519
subst 26355 26351 21766 26518 26520
spec 15732 12583 15738
subst 26350 26352 21767 26521 26522
refl 26346
law 26524
subst 26349 26345 21767 26523 26525
spec 15747 12583 15748
subst 26344 26346 21768 26526 26527
refl 26340
law 26529
subst 26343 26339 21768 26528 26530
spec 15757 12583 15758
subst 26338 26340 21769 26531 26532
refl 26334
law 26534
subst 26337 26333 21769 26533 26535
spec 15767 12583 15768
subst 26332 26334 21770 26536 26537
refl 26328
law 26539
subst 26331 26327 21770 26538 26540
spec 15777 12583 15778
subst 26326 26328 21771 26541 26542
refl 26322
law 26544
subst 26325 26321 21771 26543 26545
spec 15787 12583 15788
subst 26320 26322 21772 26546 26547
refl 26316
law 26549
subst 26319 26315 21772 26548 26550
spec 15797 12583 15798
subst 26314 26316 21773 26551 26552
refl 26310
law 26554
subst 26313 26309 21773 26553 26555
spec 15807 12583 15808
subst 26308 26310 21774 26556 26557
refl 26304
law 26559
subst 26307 26303 21774 26558 26560
spec 15817 12583 15818
subst 26302 26304 21775 26561 26562
refl 26298
law 26564
subst 26301 26297 21775 26563 26565
spec 15827 12583 15828
subst 26296 26298 21776 26566 26567
refl 26292
law 26569
subst 26295 26291 21776 26568 26570
spec 15837 12583 15838
subst 26290 26292 21777 26571 26572
+ 14563 131
+ 14594 210
= 26575 15835
= 210 1
* 824 130
* 824 209
= 26579 2213
refl 26578
law 26581
subst 26580 130 12574 13375 26582
= 210 6732
refl 131
law 26585
subst 26584 91 824 1751 26586
subst 26577 26578 12697 26583 26587
subst 26577 12697 12583 13312 26588
refl 26574
law 26590
subst 26576 131 12583 26589 26591
= 14514 14499
refl 14496
law 26594
subst 26593 14495 14563 16557 26595
subst 14515 26574 26288 26592 26596
subst 14515 26288 21777 26573 26597
subst 14515 21777 21783 26287 26598
subst 21742 5 103 21746 26599
subst 21730 125 85 21734 26600
subst 14515 108 14497 21724 26601
mp 14498 14511 26602
intro 26603
intro 26604
intro 26605
gen 26606
gen 26607
gen 26608
gen 26609
gen 26610
gen 26611
gen 26612
gen 26613
gen 26614
gen 26615
gen 26616
mp 152 14493 26617
intro 26618
* 66 1220
* 5 1220
* 17 26621
= 26620 26622
imp 81 26623
all 26624
* 56 0
* 1 0
* 5 26627
= 26626 26628
ind 81
* 66 0
= 26631 1
= 0 1
* 5 0
* 17 0
= 26635 67
= 1 26634
mul0 1
law 26638
refl 26627
law 26640
subst 26637 26627 0 26639 26641
refl 26634
law 26643
subst 26636 0 26627 26642 26644
= 1 26635
mul0 5
law 26647
subst 26646 26634 0 26648 26644
subst 26633 26634 26628 26645 26649
mul0 56
law 26651
subst 26632 0 26628 26650 26652
mp 26629 26630 26653
* 112 17
* 26655 6
= 26656 1
+ 79 66
* 26655 5
+ 26659 26655
= 26660 1
+ 80 66
* 112 66
+ 26663 26655
= 26664 1
+ 56 5
* 17 26666
+ 66 17
* 112 26668
* 112 1
= 26669 26670
* 17 6
= 1 26672
mulS 5 1
law 26674
refl 26621
law 26676
subst 26673 26621 26666 26675 26677
refl 26667
law 26679
subst 26671 26666 26621 26678 26680
= 1 26669
+ 66 1
* 112 26683
+ 26663 26670
= 26684 26685
* 109 8
* 109 5
* 109 1
+ 26688 26689
= 26687 26690
all 26691
spec 71 17 441
spec 26692 56 26693
spec 26686 5 26694
subst 26682 26667 26662 26695 26680
subst 26665 26667 26622 26681 26696
+ 1 26655
= 26660 26698
refl 26658
law 26700
subst 26699 79 80 441 26701
subst 26661 26662 26622 26697 26702
mulS 66 1
law 26704
subst 26657 26658 26622 26703 26705
intro 26706
gen 26707
mp 26625 26654 26708
gen 26709
gen 26710
mp 84 26619 26711
intro 26712
* 153 5
= 26714 1
* 1 18
* 5 153
= 26717 1
+ 16544 61
* 5 112
* 5 17
+ 26720 26721
= 26722 1
+ 67 61
* 112 5
+ 26725 26721
+ 26725 1
= 26726 26727
spec 63 1 441
spec 62 5 26729
refl 26724
law 26731
subst 26728 61 56 26730 26732
+ 1 26721
= 26722 26734
spec 62 17 26729
refl 26719
law 26737
subst 26735 16544 67 26736 26738
subst 26723 26724 74 26733 26739
* 5 2792
+ 26720 56
= 26741 26742
spec 71 1 441
spec 70 17 26744
spec 26743 5 26745
subst 26718 26719 74 26740 26746
* 153 1
* 1 153
= 26748 26749
spec 63 18 441
spec 26750 1 26751
subst 26715 26716 74 26747 26752
gen 26753
gen 26754
gen 26755
mp 78 26713 26756
intro 26757
+ 5 1220
* 17 26759
* 17 1220
+ 66 26761
= 26760 26762
imp 69 26763
all 26764
+ 1 0
* 5 26766
+ 56 26634
= 26767 26768
ind 69
+ 5 0
* 17 26771
= 26772 1
= 66 1
+ 56 0
+ 66 0
= 26776 26683
refl 26775
law 26778
subst 26777 0 26634 26649 26779
= 1 26776
add0 56
law 26782
subst 26781 26775 56 26783 26779
subst 26774 26775 26768 26780 26784
= 26772 67
add0 1
law 26787
refl 26767
law 26789
subst 26786 26766 1 26788 26790
subst 26773 56 26768 26785 26791
mp 26769 26770 26792
+ 17 6
* 112 26794
= 26795 1
* 17 9
s 18
* 112 26798
= 26799 1
+ 65 17
* 112 18
+ 26802 112
= 26803 1
+ 68 17
+ 26655 26725
+ 26806 112
= 26807 1
+ 67 17
+ 66 26809
+ 26725 112
+ 26655 26811
+ 26655 1
= 26812 26813
* 112 6
= 1 26815
mulS 17 1
law 26817
refl 26761
law 26819
subst 26816 26761 26809 26818 26820
refl 26810
law 26822
subst 26814 26809 26761 26821 26823
+ 26806 1
+ 26655 26727
= 26825 26826
* 109 112
+ 26828 5
+ 26829 1
+ 26828 8
= 26830 26831
all 26832
spec 23 66 441
spec 26833 67 26834
spec 26827 17 26835
subst 26808 26810 26762 26824 26836
= 26803 3981
refl 26801
law 26839
subst 26838 65 68 441 26840
subst 26804 26805 26762 26837 26841
mulS 17 8
law 26843
subst 26800 26801 26762 26842 26844
= 26795 26670
addS 5 1
law 26847
refl 26760
law 26849
subst 26846 26759 9 26848 26850
subst 26796 26797 26762 26845 26851
intro 26852
gen 26853
mp 26765 26793 26854
gen 26855
gen 26856
mp 72 26758 26857
intro 26858
* 1220 5
= 26621 26860
imp 62 26861
all 26862
= 26627 48
ind 62
= 26634 1
* 0 5
= 1 26867
spec 49 1 441
refl 48
law 26870
subst 26868 48 0 26869 26871
subst 26866 0 48 26872 26639
mp 26864 26865 26873
= 26672 1
= 26668 1
+ 61 5
* 6 17
= 1 26878
spec 59 1 441
spec 58 5 26880
refl 26860
law 26882
subst 26879 26860 26877 26881 26883
= 26668 42
refl 26666
law 26886
subst 26885 56 61 441 26887
subst 26876 26877 26860 26884 26888
subst 26875 26666 26860 26889 26675
intro 26890
gen 26891
mp 26863 26874 26892
gen 26893
mp 64 26859 26894
intro 26895
* 6 1220
+ 26621 1220
= 26897 26898
imp 58 26899
all 26900
* 1220 0
+ 26627 0
= 26902 26903
ind 58
* 6 0
= 26906 1
+ 26634 0
= 1 26908
add0 26627
law 26910
refl 26903
law 26912
subst 26909 26903 26627 26911 26913
subst 26633 26627 26903 26914 26642
mul0 1220
law 26916
subst 26907 0 26903 26915 26917
mp 26904 26905 26918
s 17
* 26920 6
= 26921 1
+ 55 6
* 26920 5
+ 26924 26920
= 26925 1
+ 57 6
+ 66 5
+ 26928 26920
= 26929 1
+ 57 5
s 26931
+ 26928 17
s 26933
= 26934 1
+ 26666 1
s 26936
+ 26668 5
s 26938
= 26939 1
+ 26666 1220
+ 26668 6
+ 1 6
= 26942 26943
refl 26941
law 26945
subst 26944 26666 26621 26678 26946
= 1 26942
addS 26666 1
law 26949
subst 26948 26941 26937 26950 26946
subst 26940 26941 26898 26947 26951
= 26934 1220
+ 26928 1
+ 26683 5
= 26954 26955
+ 26655 5
+ 26957 1
+ 26813 5
= 26958 26959
all 26960
spec 29 56 441
spec 26961 1 26962
spec 26956 5 26963
refl 26932
law 26965
subst 26953 26931 26936 26964 26966
subst 26935 26937 26898 26952 26967
addS 57 5
law 26969
subst 26930 26932 26898 26968 26970
+ 1 26920
= 26925 26972
refl 26923
law 26974
subst 26973 55 57 441 26975
subst 26926 26927 26898 26971 26976
mulS 6 1
law 26978
subst 26922 26923 26898 26977 26979
intro 26980
gen 26981
mp 26901 26919 26982
gen 26983
mp 60 26896 26984
intro 26985
* 51 1220
= 26987 1220
imp 53 26988
all 26989
* 51 0
= 26991 0
ind 53
mul0 51
law 26994
mp 26992 26993 26995
* 51 6
= 26997 1
+ 52 51
+ 2099 51
= 27000 1
+ 52 0
s 27002
+ 2099 0
s 27004
= 27005 1
s 52
s 2099
= 27008 1220
refl 27007
law 27010
subst 27009 52 1 441 27011
= 27005 1220
add0 52
law 27014
refl 27003
law 27016
subst 27013 27002 52 27015 27017
subst 27006 27007 1220 27012 27018
addS 52 0
law 27020
subst 27001 27003 1220 27019 27021
mulS 51 1
law 27023
subst 26998 26999 1220 27022 27024
intro 27025
gen 27026
mp 26990 26996 27027
mp 54 26986 27028
intro 27029
* 0 1220
= 27031 0
imp 49 27032
all 27033
* 0 0
= 27035 0
ind 49
mul0 0
law 27038
mp 27036 27037 27039
* 0 6
= 27041 1
+ 48 0
+ 26867 0
= 27044 1
add0 48
law 27046
subst 27045 48 0 441 27047
mulS 0 1
law 27049
subst 27042 27043 0 27048 27050
intro 27051
gen 27052
mp 27034 27040 27053
mp 50 27030 27054
intro 27055
= 2792 25
= 112 17
imp 27057 27058
= 2796 8
= 109 5
imp 27060 27061
all 27062
spec 40 17 441
spec 27063 5 27064
spec 27059 1 27065
= 14309 1
= 14314 1
spec 15 1 441
spec 14 5 27069
subst 27068 13 8 27070 441
subst 27067 42 8 27071 14332
mp 36 27066 27072
intro 27073
gen 27074
gen 27075
gen 27076
mp 47 27056 27077
intro 27078
+ 17 1220
= 27080 26759
imp 27081 37
imp 38 27082
all 27083
= 26771 26766
= 5 1
imp 27085 27086
ind 38
= 17 1
+ 17 0
= 27090 1
subst 27091 26766 1 26788 441
= 1 27090
add0 5
law 27094
refl 26771
law 27096
subst 27093 26771 5 27095 27097
subst 27089 26771 1 27092 27098
intro 27099
mp 27087 27088 27100
s 25
= 27102 9
inj 25 8
law 27104
s 14309
= 27106 1
+ 112 6
= 27108 1
subst 27109 26759 9 26848 441
= 1 27108
addS 17 1
law 27112
refl 27080
law 27114
subst 27111 27080 27102 27113 27115
subst 27107 27080 9 27110 27116
mp 27103 27105 27117
mp 36 441 27118
intro 27119
intro 27120
gen 27121
mp 27084 27101 27122
gen 27123
gen 27124
mp 41 27079 27125
intro 27126
+ 112 18
= 27128 1
subst 14306 14338 31 14357 14363
= 1 14305
+ 153 1
= 27132 155
spec 4177 5 4178
spec 27133 1 27134
subst 27131 19 20 27135 14362
subst 27129 19 31 27130 27136
gen 27137
gen 27138
gen 27139
mp 35 27127 27140
intro 27141
+ 17 13
spec 4177 1 4178
spec 14353 5 27144
subst 14311 26 27143 27145 14334
= 27128 2792
refl 20
law 27148
subst 27147 8 13 14477 27149
subst 27129 27143 26 27146 27150
subst 14306 20 26 27151 27135
gen 27152
gen 27153
gen 27154
mp 30 27142 27155
intro 27156
+ 18 1220
+ 17 26759
= 27158 27159
imp 21 27160
all 27161
+ 8 0
+ 5 26766
= 27163 27164
ind 21
+ 18 0
= 27167 1
= 18 25
= 1 26771
refl 26766
law 27171
subst 27170 26766 1 26788 27172
refl 8
law 27174
subst 27169 1 26766 27173 27175
add0 8
law 27177
subst 27168 8 27164 27176 27178
mp 27165 27166 27179
+ 153 6
= 27181 1
s 19
s 14305
= 27184 1
s 20
s 27128
= 27187 1
+ 17 9
+ 112 26798
= 27190 2792
= 1 26794
refl 26759
law 27193
subst 27192 26759 9 26848 27194
refl 27189
law 27196
subst 27191 9 26759 27195 27197
= 1 27190
addS 17 8
law 27200
subst 27199 27189 27186 27201 27197
subst 27188 27189 27159 27198 27202
= 27184 1220
refl 27183
law 27205
subst 27204 19 20 441 27206
subst 27185 27186 27159 27203 27207
addS 18 1
law 27209
subst 27182 27183 27159 27208 27210
intro 27211
gen 27212
mp 27162 27180 27213
gen 27214
gen 27215
mp 24 27157 27216
intro 27217
+ 1220 5
= 26759 27219
imp 14 27220
all 27221
= 26766 2
ind 14
= 26771 1
+ 0 5
= 1 27226
spec 3 1 441
refl 2
law 27229
subst 27227 2 1 27228 27230
subst 27225 1 2 27231 26788
mp 27223 27224 27232
= 26794 1
= 26798 1
s 13
+ 6 17
= 1 27237
spec 11 1 441
spec 10 5 27239
refl 27219
law 27241
subst 27238 27219 27236 27240 27242
= 26798 1220
refl 9
law 27245
subst 27244 8 13 441 27246
subst 27235 27236 27219 27243 27247
subst 27234 9 27219 27248 26848
intro 27249
gen 27250
mp 27222 27233 27251
gen 27252
mp 16 27218 27253
intro 27254
+ 6 1220
s 26759
= 27256 27257
imp 10 27258
all 27259
+ 1220 0
s 26766
= 27261 27262
ind 10
+ 6 0
= 27265 1
= 6 1220
refl 1220
law 27268
subst 27267 1 26766 27173 27269
add0 1220
law 27271
subst 27266 1220 27262 27270 27272
mp 27263 27264 27273
+ 26920 6
= 27275 1
s 7
+ 26920 5
s 27278
= 27279 1
s 9
s 26798
= 27282 1220
refl 27281
law 27284
subst 27283 9 26759 27195 27285
= 27279 1220
refl 27277
law 27288
subst 27287 7 9 441 27289
subst 27280 27281 27257 27286 27290
addS 6 1
law 27292
subst 27276 27277 27257 27291 27293
intro 27294
gen 27295
mp 27260 27274 27296
gen 27297
mp 12 27255 27298
intro 27299
+ 0 1220
= 27301 1220
imp 3 27302
all 27303
+ 0 0
= 27305 0
ind 3
add0 0
law 27308
mp 27306 27307 27309
+ 0 6
= 27311 1
s 2
s 27226
= 27314 1220
refl 27313
law 27316
subst 27315 2 1 441 27317
addS 0 1
law 27319
subst 27312 27313 1220 27318 27320
intro 27321
gen 27322
mp 27304 27310 27323
mp 4 27300 27324"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((((((0 + ((Nat.succ 0) * n1)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n4)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n5)) = ((((((0 + ((Nat.succ 0) * n6)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n7)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n8)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n9)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n10)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n0))) → ((n1 = (n6 + n0)) → ((((Nat.succ (Nat.succ 0)) * n2) = (((Nat.succ (Nat.succ 0)) * n7) + n0)) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n8) + n0)) → ((n4 = n9) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))) * n5) + n0) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))) * n10)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((((((0 + ((Nat.succ 0) * n1)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n4)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n5)) = ((((((0 + ((Nat.succ 0) * n6)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n7)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n8)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n9)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n10)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n0))) → ((n1 = (n6 + n0)) → ((((Nat.succ (Nat.succ 0)) * n2) = (((Nat.succ (Nat.succ 0)) * n7) + n0)) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n8) + n0)) → ((n4 = n9) → ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))) * n5) + n0) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))) * n10)))))))))))))))))) :=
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
