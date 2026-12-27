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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n6
+ 19 4
v n7
= 20 21
s 11
s 23
+ 24 2
* 23 10
s 26
= 25 27
imp 28 6
all 29
imp 30 6
v n2
* 2 27
+ 33 23
= 32 34
imp 35 6
all 36
imp 37 6
imp 38 6
imp 31 39
imp 40 6
s 32
+ 42 2
v n12
= 43 44
imp 45 6
all 46
imp 47 6
s 10
+ 49 2
* 42 4
s 51
= 50 52
imp 53 6
all 54
imp 55 6
* 2 52
+ 57 10
= 0 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 56 63
imp 64 6
* 42 10
s 66
+ 67 2
s 42
* 69 4
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 0 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 48 85
all 86
all 87
v n5
s 89
+ 90 2
v n10
s 92
* 93 10
s 94
= 91 95
imp 96 6
all 97
imp 98 6
* 2 95
+ 100 89
= 32 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 108 6
imp 88 109
imp 110 6
imp 111 6
imp 41 112
imp 113 6
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
v n11
= 43 121
imp 122 6
all 123
imp 124 6
imp 125 85
all 126
all 127
v n9
s 129
* 130 10
s 131
= 3 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 0
= 32 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 128 146
imp 147 6
imp 148 6
imp 41 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
v n8
= 43 158
imp 159 6
all 160
imp 161 6
imp 162 85
all 163
all 164
s 4
+ 166 2
s 19
* 168 10
s 169
= 167 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 4
= 32 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 183 6
imp 165 184
imp 185 6
imp 186 6
imp 41 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
* 10 2
* 196 89
= 197 32
imp 198 6
imp 195 199
imp 200 6
imp 201 6
imp 157 202
imp 203 6
imp 204 6
imp 120 205
imp 206 6
imp 207 6
imp 22 208
imp 209 6
imp 210 6
all 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
imp 219 6
all 220
imp 221 6
imp 18 222
imp 223 6
imp 13 224
imp 225 6
= 2 11
imp 9 227
* 196 0
= 229 32
imp 230 6
imp 195 231
imp 232 6
imp 233 6
imp 157 234
imp 235 6
imp 236 6
imp 120 237
imp 238 6
imp 239 6
imp 22 240
imp 241 6
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
imp 248 6
all 249
imp 250 6
imp 251 6
all 252
imp 253 6
imp 18 254
imp 255 6
imp 228 256
imp 257 6
= 10 2
imp 258 259
imp 226 260
all 261
all 262
all 263
all 264
* 168 158
s 266
= 43 267
imp 268 6
all 269
imp 270 6
* 2 267
+ 272 32
= 129 273
imp 274 6
all 275
imp 276 6
imp 277 6
imp 271 278
imp 279 6
s 21
+ 281 2
= 282 19
imp 283 6
all 284
imp 285 6
imp 286 227
+ 19 2
= 288 21
imp 289 6
all 290
imp 291 6
+ 129 4
= 293 92
v n15
= 43 295
imp 296 6
all 297
imp 298 6
imp 299 85
all 300
all 301
v n13
s 303
* 304 10
s 305
= 91 306
imp 307 6
all 308
imp 309 6
* 2 306
+ 311 89
= 32 312
imp 313 6
all 314
imp 315 6
imp 316 6
imp 310 317
imp 318 6
imp 319 6
imp 302 320
imp 321 6
imp 322 6
imp 41 323
imp 324 6
imp 325 6
all 326
imp 327 6
imp 328 6
all 329
imp 330 6
v n14
= 43 332
imp 333 6
all 334
imp 335 6
imp 336 85
all 337
all 338
s 44
* 340 10
s 341
= 3 342
imp 343 6
all 344
imp 345 6
* 2 342
+ 347 0
= 32 348
imp 349 6
all 350
imp 351 6
imp 352 6
imp 346 353
imp 354 6
imp 355 6
imp 339 356
imp 357 6
imp 358 6
imp 41 359
imp 360 6
imp 361 6
all 362
imp 363 6
imp 364 6
all 365
imp 366 6
imp 367 234
imp 368 6
imp 369 6
imp 331 370
imp 371 6
imp 372 6
imp 294 373
imp 374 6
imp 375 6
all 376
imp 377 6
imp 378 6
all 379
imp 380 6
imp 381 6
all 382
imp 383 6
imp 384 6
all 385
imp 386 6
imp 292 387
imp 388 6
imp 287 389
imp 390 6
= 0 196
imp 392 6
imp 391 393
imp 394 6
imp 395 6
imp 280 396
imp 397 6
imp 398 6
all 399
imp 400 6
imp 401 6
all 402
imp 403 6
* 1 19
s 405
= 43 406
imp 407 6
all 408
imp 409 6
* 2 406
+ 411 32
= 21 412
imp 413 6
all 414
imp 415 6
imp 416 6
imp 410 417
imp 418 6
= 91 0
imp 420 6
all 421
imp 422 6
imp 423 227
+ 0 2
= 425 89
imp 426 6
all 427
imp 428 6
+ 21 4
= 430 158
= 43 303
imp 432 6
all 433
imp 434 6
imp 435 85
all 436
all 437
s 121
* 439 10
s 440
= 91 441
imp 442 6
all 443
imp 444 6
* 2 441
+ 446 89
= 32 447
imp 448 6
all 449
imp 450 6
imp 451 6
imp 445 452
imp 453 6
imp 454 6
imp 438 455
imp 456 6
imp 457 6
imp 41 458
imp 459 6
imp 460 6
all 461
imp 462 6
imp 463 6
all 464
imp 465 6
= 3 95
imp 467 6
all 468
imp 469 6
+ 100 0
= 32 471
imp 472 6
all 473
imp 474 6
imp 475 6
imp 470 476
imp 477 6
imp 478 6
imp 88 479
imp 480 6
imp 481 6
imp 41 482
imp 483 6
imp 484 6
all 485
imp 486 6
imp 487 6
all 488
imp 489 6
imp 490 234
imp 491 6
imp 492 6
imp 466 493
imp 494 6
imp 495 6
imp 431 496
imp 497 6
imp 498 6
all 499
imp 500 6
imp 501 6
all 502
imp 503 6
imp 504 6
all 505
imp 506 6
imp 507 6
all 508
imp 509 6
imp 429 510
imp 511 6
imp 424 512
imp 513 6
* 2 10
= 32 515
imp 514 516
imp 419 517
imp 404 518
all 519
all 520
all 521
all 522
all 523
all 524
all 525
imp 265 526"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 1 0
imp 156 76
s 1
= 5 158
imp 159 76
all 160
imp 161 76
imp 157 162
all 163
imp 90 76
= 8 17
imp 166 76
all 167
imp 168 76
imp 165 169
all 170
all 171
imp 86 76
= 142 5
imp 174 76
all 175
imp 176 76
imp 173 177
imp 90 178
all 179
all 180
imp 169 86
imp 90 182
all 183
all 184
= 7 17
imp 186 76
all 187
imp 188 76
imp 165 189
all 190
all 191
s 109
+ 193 1
v n5
s 195
= 194 196
imp 197 76
all 198
imp 199 76
* 193 5
+ 201 94
= 202 195
* 193 1
+ 204 17
= 205 195
imp 206 169
imp 203 207
imp 200 208
all 209
all 210
all 211
all 212
all 213
all 214
s 94
= 142 216
imp 217 76
all 218
imp 219 76
* 216 1
+ 221 17
= 222 109
imp 223 76
all 224
imp 225 76
imp 226 76
imp 220 227
imp 228 76
= 7 216
imp 230 76
all 231
imp 232 76
+ 221 5
= 234 109
imp 235 76
all 236
imp 237 76
imp 238 76
imp 233 239
imp 240 76
imp 241 86
imp 229 242
all 243
all 244
all 245
all 246
* 141 94
s 248
= 7 249
imp 250 76
all 251
imp 252 76
* 1 249
+ 254 5
= 109 255
imp 256 76
all 257
imp 258 76
imp 259 76
imp 253 260
imp 261 76
* 249 1
+ 263 5
= 264 109
imp 265 76
all 266
imp 267 76
imp 268 76
imp 253 269
imp 270 76
imp 262 271
all 272
all 273
all 274
all 275
* 216 109
s 277
= 142 278
imp 279 76
all 280
imp 281 76
* 1 278
+ 283 17
= 195 284
imp 285 76
all 286
imp 287 76
imp 288 76
imp 282 289
imp 290 76
= 7 278
imp 292 76
all 293
imp 294 76
+ 283 5
= 195 296
imp 297 76
all 298
imp 299 76
imp 300 76
imp 295 301
imp 302 76
imp 303 86
imp 291 304
all 305
all 306
all 307
all 308
all 309
= 194 94
imp 311 76
all 312
imp 313 76
= 5 0
imp 314 315
= 95 109
imp 317 76
all 318
imp 319 76
v n6
+ 321 94
v n7
= 322 323
s 0
s 325
+ 326 1
* 325 5
s 328
= 327 329
imp 330 76
all 331
imp 332 76
* 1 329
+ 334 325
= 17 335
imp 336 76
all 337
imp 338 76
imp 339 76
imp 333 340
imp 341 76
v n12
= 142 343
imp 344 76
all 345
imp 346 76
* 141 5
s 348
+ 349 1
s 141
* 351 94
s 352
= 350 353
imp 354 76
all 355
imp 356 76
* 1 353
+ 358 348
= 109 359
imp 360 76
all 361
imp 362 76
imp 363 76
imp 357 364
imp 365 76
imp 262 366
imp 347 367
all 368
all 369
+ 196 1
v n10
s 372
* 373 5
s 374
= 371 375
imp 376 76
all 377
imp 378 76
* 1 375
+ 380 195
= 17 381
imp 382 76
all 383
imp 384 76
imp 385 76
imp 379 386
imp 387 76
imp 388 76
imp 370 389
imp 390 76
imp 391 76
imp 342 392
imp 393 76
imp 394 76
all 395
imp 396 76
imp 397 76
all 398
imp 399 76
v n11
= 142 401
imp 402 76
all 403
imp 404 76
imp 405 367
all 406
all 407
v n9
s 409
* 410 5
s 411
= 194 412
imp 413 76
all 414
imp 415 76
* 1 412
+ 417 109
= 17 418
imp 419 76
all 420
imp 421 76
imp 422 76
imp 416 423
imp 424 76
imp 425 76
imp 408 426
imp 427 76
imp 428 76
imp 342 429
imp 430 76
imp 431 76
all 432
imp 433 76
imp 434 76
all 435
imp 436 76
v n8
= 142 438
imp 439 76
all 440
imp 441 76
imp 442 367
all 443
all 444
+ 216 1
s 321
* 447 5
s 448
= 446 449
imp 450 76
all 451
imp 452 76
* 1 449
+ 454 94
= 17 455
imp 456 76
all 457
imp 458 76
imp 459 76
imp 453 460
imp 461 76
imp 462 76
imp 445 463
imp 464 76
imp 465 76
imp 342 466
imp 467 76
imp 468 76
all 469
imp 470 76
imp 471 76
all 472
imp 473 76
* 52 195
= 475 17
imp 476 76
imp 474 477
imp 478 76
imp 479 76
imp 437 480
imp 481 76
imp 482 76
imp 400 483
imp 484 76
imp 485 76
imp 324 486
imp 487 76
imp 488 76
all 489
imp 490 76
imp 491 76
all 492
imp 493 76
imp 494 76
all 495
imp 496 76
imp 497 76
all 498
imp 499 76
imp 320 500
imp 501 76
imp 316 502
imp 503 76
imp 314 156
* 52 109
= 506 17
imp 507 76
imp 474 508
imp 509 76
imp 510 76
imp 437 511
imp 512 76
imp 513 76
imp 400 514
imp 515 76
imp 516 76
imp 324 517
imp 518 76
imp 519 76
all 520
imp 521 76
imp 522 76
all 523
imp 524 76
imp 525 76
all 526
imp 527 76
imp 528 76
all 529
imp 530 76
imp 320 531
imp 532 76
imp 505 533
imp 534 76
imp 535 86
imp 504 536
all 537
all 538
all 539
all 540
imp 541 541
* 447 438
s 543
= 142 544
imp 545 76
all 546
imp 547 76
* 1 544
+ 549 17
= 409 550
imp 551 76
all 552
imp 553 76
imp 554 76
imp 548 555
imp 556 76
s 323
+ 558 1
= 559 321
imp 560 76
all 561
imp 562 76
imp 563 156
+ 321 1
= 565 323
imp 566 76
all 567
imp 568 76
+ 409 94
= 570 372
v n15
= 142 572
imp 573 76
all 574
imp 575 76
imp 576 367
all 577
all 578
v n13
s 580
* 581 5
s 582
= 371 583
imp 584 76
all 585
imp 586 76
* 1 583
+ 588 195
= 17 589
imp 590 76
all 591
imp 592 76
imp 593 76
imp 587 594
imp 595 76
imp 596 76
imp 579 597
imp 598 76
imp 599 76
imp 342 600
imp 601 76
imp 602 76
all 603
imp 604 76
imp 605 76
all 606
imp 607 76
v n14
= 142 609
imp 610 76
all 611
imp 612 76
imp 613 367
all 614
all 615
s 343
* 617 5
s 618
= 194 619
imp 620 76
all 621
imp 622 76
* 1 619
+ 624 109
= 17 625
imp 626 76
all 627
imp 628 76
imp 629 76
imp 623 630
imp 631 76
imp 632 76
imp 616 633
imp 634 76
imp 635 76
imp 342 636
imp 637 76
imp 638 76
all 639
imp 640 76
imp 641 76
all 642
imp 643 76
imp 644 511
imp 645 76
imp 646 76
imp 608 647
imp 648 76
imp 649 76
imp 571 650
imp 651 76
imp 652 76
all 653
imp 654 76
imp 655 76
all 656
imp 657 76
imp 658 76
all 659
imp 660 76
imp 661 76
all 662
imp 663 76
imp 569 664
imp 665 76
imp 564 666
imp 667 76
= 109 52
imp 669 76
imp 668 670
imp 671 76
imp 672 76
imp 557 673
imp 674 76
imp 675 76
all 676
imp 677 76
imp 678 76
all 679
hyp
* 5 17
= 94 682
* 17 94
= 109 684
= 195 1
* 94 109
= 57 687
= 1 17
= 194 544
imp 690 76
all 691
imp 692 76
+ 549 109
= 409 694
imp 695 76
all 696
imp 697 76
imp 698 76
imp 693 699
imp 700 76
* 558 409
s 702
= 446 703
imp 704 76
all 705
imp 706 76
* 1 703
+ 708 94
= 372 709
imp 710 76
all 711
imp 712 76
imp 713 76
imp 707 714
imp 715 76
= 7 703
imp 717 76
all 718
imp 719 76
+ 708 5
= 372 721
imp 722 76
all 723
imp 724 76
imp 725 76
imp 720 726
imp 727 76
= 17 1
imp 728 729
imp 716 730
s 438
* 732 372
s 733
= 142 734
imp 735 76
all 736
imp 737 76
* 1 734
+ 739 17
= 401 740
imp 741 76
all 742
imp 743 76
imp 744 76
imp 738 745
imp 746 76
= 7 734
imp 748 76
all 749
imp 750 76
+ 739 5
= 401 752
imp 753 76
all 754
imp 755 76
imp 756 76
imp 751 757
imp 758 76
imp 759 86
imp 747 760
all 761
* 216 401
s 763
= 142 764
imp 765 76
all 766
imp 767 76
* 1 764
+ 769 17
= 343 770
imp 771 76
all 772
imp 773 76
imp 774 76
imp 768 775
imp 776 76
= 7 764
imp 778 76
all 779
imp 780 76
+ 769 5
= 343 782
imp 783 76
all 784
imp 785 76
imp 786 76
imp 781 787
imp 788 76
imp 789 86
imp 777 790
all 791
all 792
= 580 284
imp 794 76
all 795
imp 796 76
imp 797 76
imp 282 798
imp 799 76
= 580 296
imp 801 76
all 802
imp 803 76
imp 804 76
imp 295 805
imp 806 76
imp 807 86
imp 800 808
all 809
all 810
all 811
spec 309 438 681
spec 812 323 813
spec 793 195 814
spec 762 5 815
spec 731 94 816
mp 557 817 681
mp 701 818 681
refl 5
law 820
subst 689 5 94 819 821
* 109 1
= 823 687
= 1 5
= 17 0
imp 563 826
* 52 321
= 828 17
imp 829 76
imp 474 830
imp 831 76
imp 832 76
imp 644 833
imp 834 76
imp 835 76
imp 608 836
imp 837 76
imp 838 76
imp 571 839
imp 840 76
imp 841 76
all 842
imp 843 76
imp 844 76
all 845
imp 846 76
imp 847 76
all 848
imp 849 76
imp 850 76
all 851
imp 852 76
imp 569 853
imp 854 76
imp 827 855
imp 856 76
+ 732 1
= 858 323
imp 859 76
all 860
imp 861 76
imp 862 315
+ 323 1
= 864 438
imp 865 76
all 866
imp 867 76
+ 372 94
= 869 401
v n16
= 142 871
imp 872 76
all 873
imp 874 76
imp 875 367
all 876
all 877
s 609
* 879 5
s 880
= 371 881
imp 882 76
all 883
imp 884 76
* 1 881
+ 886 195
= 17 887
imp 888 76
all 889
imp 890 76
imp 891 76
imp 885 892
imp 893 76
imp 894 76
imp 878 895
imp 896 76
imp 897 76
imp 342 898
imp 899 76
imp 900 76
all 901
imp 902 76
imp 903 76
all 904
imp 905 76
= 194 583
imp 907 76
all 908
imp 909 76
+ 588 109
= 17 911
imp 912 76
all 913
imp 914 76
imp 915 76
imp 910 916
imp 917 76
imp 918 76
imp 579 919
imp 920 76
imp 921 76
imp 342 922
imp 923 76
imp 924 76
all 925
imp 926 76
imp 927 76
all 928
imp 929 76
imp 930 480
imp 931 76
imp 932 76
imp 906 933
imp 934 76
imp 935 76
imp 870 936
imp 937 76
imp 938 76
all 939
imp 940 76
imp 941 76
all 942
imp 943 76
imp 944 76
all 945
imp 946 76
imp 947 76
all 948
imp 949 76
imp 868 950
imp 951 76
imp 863 952
imp 953 76
imp 862 156
imp 930 511
imp 956 76
imp 957 76
imp 906 958
imp 959 76
imp 960 76
imp 870 961
imp 962 76
imp 963 76
all 964
imp 965 76
imp 966 76
all 967
imp 968 76
imp 969 76
all 970
imp 971 76
imp 972 76
all 973
imp 974 76
imp 868 975
imp 976 76
imp 955 977
imp 978 76
imp 979 86
imp 954 980
+ 410 1
= 982 438
imp 983 76
all 984
imp 985 76
imp 986 315
+ 438 1
= 988 409
imp 989 76
all 990
imp 991 76
+ 401 94
= 993 343
v n17
= 142 995
imp 996 76
all 997
imp 998 76
imp 999 367
all 1000
all 1001
s 572
* 1003 5
s 1004
= 371 1005
imp 1006 76
all 1007
imp 1008 76
* 1 1005
+ 1010 195
= 17 1011
imp 1012 76
all 1013
imp 1014 76
imp 1015 76
imp 1009 1016
imp 1017 76
imp 1018 76
imp 1002 1019
imp 1020 76
imp 1021 76
imp 342 1022
imp 1023 76
imp 1024 76
all 1025
imp 1026 76
imp 1027 76
all 1028
imp 1029 76
= 194 881
imp 1031 76
all 1032
imp 1033 76
+ 886 109
= 17 1035
imp 1036 76
all 1037
imp 1038 76
imp 1039 76
imp 1034 1040
imp 1041 76
imp 1042 76
imp 878 1043
imp 1044 76
imp 1045 76
imp 342 1046
imp 1047 76
imp 1048 76
all 1049
imp 1050 76
imp 1051 76
all 1052
imp 1053 76
imp 1054 480
imp 1055 76
imp 1056 76
imp 1030 1057
imp 1058 76
imp 1059 76
imp 994 1060
imp 1061 76
imp 1062 76
all 1063
imp 1064 76
imp 1065 76
all 1066
imp 1067 76
imp 1068 76
all 1069
imp 1070 76
imp 1071 76
all 1072
imp 1073 76
imp 992 1074
imp 1075 76
imp 987 1076
imp 1077 76
imp 986 156
imp 1054 511
imp 1080 76
imp 1081 76
imp 1030 1082
imp 1083 76
imp 1084 76
imp 994 1085
imp 1086 76
imp 1087 76
all 1088
imp 1089 76
imp 1090 76
all 1091
imp 1092 76
imp 1093 76
all 1094
imp 1095 76
imp 1096 76
all 1097
imp 1098 76
imp 992 1099
imp 1100 76
imp 1079 1101
imp 1102 76
imp 1103 86
imp 1078 1104
all 1105
+ 373 1
= 1107 94
imp 1108 76
all 1109
imp 1110 76
imp 1111 315
= 95 372
imp 1113 76
all 1114
imp 1115 76
= 322 580
v n18
= 142 1118
imp 1119 76
all 1120
imp 1121 76
imp 1122 367
all 1123
all 1124
s 871
* 1126 5
s 1127
= 371 1128
imp 1129 76
all 1130
imp 1131 76
* 1 1128
+ 1133 195
= 17 1134
imp 1135 76
all 1136
imp 1137 76
imp 1138 76
imp 1132 1139
imp 1140 76
imp 1141 76
imp 1125 1142
imp 1143 76
imp 1144 76
imp 342 1145
imp 1146 76
imp 1147 76
all 1148
imp 1149 76
imp 1150 76
all 1151
imp 1152 76
imp 1153 483
imp 1154 76
imp 1155 76
imp 1117 1156
imp 1157 76
imp 1158 76
all 1159
imp 1160 76
imp 1161 76
all 1162
imp 1163 76
imp 1164 76
all 1165
imp 1166 76
imp 1167 76
all 1168
imp 1169 76
imp 1116 1170
imp 1171 76
imp 1112 1172
imp 1173 76
imp 1111 156
imp 1153 514
imp 1176 76
imp 1177 76
imp 1117 1178
imp 1179 76
imp 1180 76
all 1181
imp 1182 76
imp 1183 76
all 1184
imp 1185 76
imp 1186 76
all 1187
imp 1188 76
imp 1189 76
all 1190
imp 1191 76
imp 1116 1192
imp 1193 76
imp 1175 1194
imp 1195 76
imp 1196 86
imp 1174 1197
all 1198
all 1199
mp 541 681 681
spec 540 321 1201
spec 1200 195 1202
spec 1106 1 1203
spec 981 17 1204
mp 668 1205 681
mp 857 1206 681
refl 1
law 1208
subst 825 1 17 1207 1209
* 1 109
= 823 1211
spec 59 94 681
spec 1212 17 1213
subst 824 17 1 1210 1214
subst 688 94 5 822 1215
subst 686 52 684 1216 681
intro 1217
mp 669 681 681
intro 1219
intro 1220
mp 671 681 1221
intro 1222
dne 1223
mp 669 1218 1224
intro 1225
mp 668 681 681
intro 1227
intro 1228
mp 671 681 1229
intro 1230
dne 1231
mp 668 1226 1232
intro 1233
mp 672 681 681
intro 1235
intro 1236
mp 674 681 1237
intro 1238
dne 1239
mp 672 1234 1240
intro 1241
mp 557 681 681
intro 1243
intro 1244
mp 674 681 1245
intro 1246
dne 1247
mp 557 1242 1248
intro 1249
mp 675 1250 681
mp 685 681 1251
intro 1252
gen 1253
mp 677 681 1254
intro 1255
dne 1256
mp 683 681 1257
intro 1258
gen 1259
mp 680 681 1260
intro 1261
dne 1262
intro 1263
intro 1264
intro 1265
gen 1266
gen 1267
gen 1268
gen 1269
gen 1270
gen 1271
gen 1272
intro 1273
intro 1274
intro 681
mp 542 1275 1276
intro 1277
* 278 1
+ 1279 5
= 1280 195
imp 1281 76
all 1282
imp 1283 76
imp 1284 76
imp 295 1285
imp 1286 76
+ 1279 17
= 1288 195
imp 1289 76
all 1290
imp 1291 76
imp 1292 76
imp 282 1293
imp 1294 76
* 193 195
s 1296
= 446 1297
imp 1298 76
all 1299
imp 1300 76
* 1297 1
+ 1302 94
= 1303 321
imp 1304 76
all 1305
imp 1306 76
imp 1307 76
imp 1301 1308
imp 1309 76
= 7 1297
imp 1311 76
all 1312
imp 1313 76
+ 1302 5
= 1315 321
imp 1316 76
all 1317
imp 1318 76
imp 1319 76
imp 1314 1320
imp 1321 76
imp 1322 729
imp 1310 1323
* 196 321
s 1325
= 142 1326
imp 1327 76
all 1328
imp 1329 76
* 1326 1
+ 1331 17
= 1332 323
imp 1333 76
all 1334
imp 1335 76
imp 1336 76
imp 1330 1337
imp 1338 76
= 7 1326
imp 1340 76
all 1341
imp 1342 76
+ 1331 5
= 1344 323
imp 1345 76
all 1346
imp 1347 76
imp 1348 76
imp 1343 1349
imp 1350 76
imp 1351 86
imp 1339 1352
all 1353
= 222 438
imp 1355 76
all 1356
imp 1357 76
imp 1358 76
imp 220 1359
imp 1360 76
= 234 438
imp 1362 76
all 1363
imp 1364 76
imp 1365 76
imp 233 1366
imp 1367 76
imp 1368 86
imp 1361 1369
all 1370
all 1371
spec 246 109 681
spec 1372 248 1373
spec 1354 5 1374
spec 1324 1 1375
* 1 1297
+ 1377 5
= 321 1378
imp 1379 76
all 1380
imp 1381 76
imp 1382 76
imp 1314 1383
imp 1384 76
imp 1385 1322
* 141 321
s 1387
= 7 1388
imp 1389 76
all 1390
imp 1391 76
* 1 1388
+ 1393 5
= 323 1394
imp 1395 76
all 1396
imp 1397 76
imp 1398 76
imp 1392 1399
imp 1400 76
* 1388 1
+ 1402 5
= 1403 323
imp 1404 76
all 1405
imp 1406 76
imp 1407 76
imp 1392 1408
imp 1409 76
imp 1401 1410
all 1411
= 438 255
imp 1413 76
all 1414
imp 1415 76
imp 1416 76
imp 253 1417
imp 1418 76
= 264 438
imp 1420 76
all 1421
imp 1422 76
imp 1423 76
imp 253 1424
imp 1425 76
imp 1419 1426
all 1427
all 1428
spec 275 109 681
spec 1429 94 1430
spec 1412 17 1431
spec 1386 5 1432
mp 291 1433 681
mp 1295 1376 1434
spec 1386 1 1432
mp 303 1436 681
mp 1287 1435 1437
intro 1438
intro 1439
gen 1440
gen 1441
gen 1442
gen 1443
gen 1444
mp 310 1278 1445
intro 1446
mp 253 681 681
intro 1448
intro 1449
mp 261 681 1450
intro 1451
dne 1452
mp 253 681 1453
mp 259 681 681
intro 1455
intro 1456
mp 261 681 1457
intro 1458
dne 1459
spec 1290 1 681
* 278 5
+ 1462 17
= 1463 1
= 1 195
refl 109
law 1466
subst 1465 109 255 681 1467
= 1463 42
= 1279 283
spec 59 249 681
spec 1470 1 1471
refl 264
law 1473
subst 1469 263 254 1472 1474
subst 1464 255 109 1468 1475
mp 265 1461 1476
intro 1477
mp 1292 681 1478
intro 1479
gen 1480
mp 258 1460 1481
intro 1482
dne 1483
mp 268 1454 1484
intro 1485
intro 1486
gen 1487
gen 1488
gen 1489
gen 1490
mp 276 1447 1491
intro 1492
imp 206 76
all 1494
= 94 17
+ 201 17
= 202 1497
+ 1 109
+ 1 94
= 1499 1500
= 109 94
imp 1501 1502
+ 1 195
= 1504 13
= 195 5
imp 1505 1506
all 1507
spec 46 94 681
spec 1508 17 1509
spec 1503 201 1510
* 196 17
+ 1512 109
= 1513 1
= 321 1
* 196 1
+ 1516 94
+ 1512 94
= 1517 1518
= 8 94
imp 1520 76
all 1521
imp 1522 76
imp 1523 729
imp 103 1524
spec 184 5 681
spec 1525 1 1526
= 446 196
imp 1528 76
all 1529
imp 1530 76
= 194 447
imp 1532 76
all 1533
imp 1534 76
* 196 5
+ 1536 94
= 1537 321
+ 1516 109
= 1539 321
imp 1540 169
imp 1538 1541
imp 1535 1542
= 371 558
imp 1544 76
all 1545
imp 1546 76
+ 448 109
= 1548 323
* 447 1
+ 1550 195
= 1551 323
imp 1552 169
imp 1549 1553
imp 1547 1554
all 1555
+ 447 1
= 1557 732
imp 1558 76
all 1559
imp 1560 76
* 558 5
+ 1562 195
= 1563 438
* 558 1
+ 1565 17
= 1566 438
imp 1567 169
imp 1564 1568
imp 1561 1569
all 1570
all 1571
= 194 410
imp 1573 76
all 1574
imp 1575 76
* 732 5
+ 1577 94
= 1578 409
* 732 1
+ 1580 17
= 1581 409
imp 1582 169
imp 1579 1583
imp 1576 1584
all 1585
all 1586
all 1587
= 202 372
= 205 372
imp 1590 169
imp 1589 1591
imp 200 1592
all 1593
all 1594
all 1595
all 1596
spec 214 195 681
spec 1597 109 1598
spec 1588 17 1599
spec 1572 94 1600
spec 1556 1 1601
spec 1543 5 1602
mp 1531 1603 681
mp 206 1604 681
mp 203 1605 681
mp 90 1527 1606
= 371 447
imp 1608 76
all 1609
imp 1610 76
= 1513 321
= 1517 321
imp 1613 1523
imp 1612 1614
imp 1611 1615
= 1557 558
imp 1617 76
all 1618
imp 1619 76
+ 448 195
= 1621 323
+ 1550 109
= 1623 323
imp 1624 169
imp 1622 1625
imp 1620 1626
all 1627
= 559 732
imp 1629 76
all 1630
imp 1631 76
+ 1562 321
= 1633 438
imp 1634 1568
imp 1632 1635
all 1636
all 1637
spec 1588 94 1599
spec 1638 17 1639
spec 1628 5 1640
spec 1616 1 1641
mp 200 1642 681
mp 203 1643 681
mp 206 1644 681
mp 169 1607 1645
subst 689 5 1 1646 821
subst 825 1 5 1647 1209
refl 1497
law 1649
subst 1519 5 1 1648 1650
= 1 1537
refl 205
law 1653
subst 1652 205 195 681 1654
subst 1515 205 1497 1651 1655
subst 1514 195 1497 1656 681
mp 1498 1511 1657
mp 1496 681 1658
intro 1659
gen 1660
mp 1495 681 1661
intro 1662
dne 1663
mp 37 681 1664
intro 1665
gen 1666
mp 225 681 1667
intro 1668
dne 1669
intro 1670
mp 238 681 681
intro 1672
intro 1673
mp 240 681 1674
intro 1675
dne 1676
mp 238 1671 1677
intro 1678
mp 233 681 681
intro 1680
intro 1681
mp 240 681 1682
intro 1683
dne 1684
mp 233 1679 1685
intro 1686
mp 241 1687 681
intro 1688
mp 226 681 681
intro 1690
intro 1691
mp 228 681 1692
intro 1693
dne 1694
mp 226 1689 1695
intro 1696
mp 220 681 681
intro 1698
intro 1699
mp 228 681 1700
intro 1701
dne 1702
mp 220 1697 1703
intro 1704
mp 229 1705 681
intro 1706
intro 1707
gen 1708
gen 1709
gen 1710
gen 1711
mp 247 1493 1712
intro 1713
s 1513
+ 1715 1
= 1716 1513
imp 1717 76
all 1718
imp 1719 76
spec 154 202 681
+ 1537 1
= 1722 1513
imp 1723 76
all 1724
imp 1725 76
= 1716 1537
imp 1727 76
all 1728
imp 1729 76
* 447 94
+ 1731 195
s 1732
+ 1733 1
* 447 17
+ 1735 109
= 1734 1736
imp 1737 76
all 1738
imp 1739 76
+ 1736 1
= 1741 5
imp 1742 76
all 1743
imp 1744 76
= 1734 5
imp 1746 76
all 1747
imp 1748 76
imp 1745 1749
imp 1740 1750
* 558 109
+ 1752 321
s 1753
+ 1754 1
= 1755 17
imp 1756 76
all 1757
imp 1758 76
= 1755 5
imp 1760 76
all 1761
imp 1762 76
imp 90 1763
imp 1759 1764
all 1765
s 202
spec 107 1767 681
spec 1766 205 1768
spec 1751 202 1769
+ 1512 196
+ 1771 1
= 1772 1537
imp 1773 76
all 1774
imp 1775 76
= 1716 1771
imp 1777 76
all 1778
imp 1779 76
+ 1731 447
= 1734 1781
imp 1782 76
all 1783
imp 1784 76
+ 1781 1
= 1786 5
imp 1787 76
all 1788
imp 1789 76
imp 1790 1749
imp 1785 1791
+ 201 193
spec 1766 1793 1768
spec 1792 205 1794
+ 1512 193
+ 1796 1
= 1797 1771
imp 1798 76
all 1799
imp 1800 76
= 1716 1796
imp 1802 76
all 1803
imp 1804 76
+ 1731 196
= 1734 1806
imp 1807 76
all 1808
imp 1809 76
+ 1806 1
= 1811 5
imp 1812 76
all 1813
imp 1814 76
imp 1815 1749
imp 1810 1816
+ 201 216
spec 1766 1818 1768
spec 1817 1793 1819
= 1767 1818
= 1715 1
imp 1822 1749
spec 92 1767 681
spec 1823 1818 1824
= 1 1796
addS 201 94
law 1827
refl 1818
law 1829
subst 1826 1818 1767 1828 1830
mp 1821 1825 1831
mp 1805 1820 1832
+ 1512 1
= 1834 1512
imp 1835 76
all 1836
imp 1837 76
+ 1731 1
= 1839 1731
imp 1840 76
all 1841
imp 1842 76
= 371 5
imp 1844 76
all 1845
imp 1846 76
+ 1731 5
= 1811 1848
imp 1849 76
all 1850
imp 1851 76
imp 1847 1852
imp 1843 1853
+ 1752 1
= 1855 1752
imp 1856 76
all 1857
imp 1858 76
+ 1752 17
+ 1860 1
+ 1752 5
= 1861 1862
imp 1863 76
all 1864
imp 1865 76
imp 90 1866
imp 1859 1867
all 1868
* 732 195
+ 1870 1
= 1871 94
imp 1872 76
all 1873
imp 1874 76
+ 1870 17
+ 1876 1
= 1877 117
imp 1878 76
all 1879
imp 1880 76
imp 90 1881
imp 1875 1882
all 1883
all 1884
spec 126 201 681
spec 1885 201 1886
spec 1869 216 1887
spec 1854 193 1888
spec 79 201 681
mp 1838 1889 1890
mp 200 1891 681
mp 1801 1833 1892
mp 1780 1795 1893
+ 1536 1
= 1895 1537
imp 1896 76
all 1897
imp 1898 76
= 1772 1536
imp 1900 76
all 1901
imp 1902 76
= 1786 1735
imp 1904 76
all 1905
imp 1906 76
+ 1735 1
= 1908 5
imp 1909 76
all 1910
imp 1911 76
imp 1912 1790
imp 1907 1913
+ 1752 558
+ 1915 1
= 1916 17
imp 1917 76
all 1918
imp 1919 76
= 1916 5
imp 1921 76
all 1922
imp 1923 76
imp 90 1924
imp 1920 1925
all 1926
spec 107 1793 681
spec 1927 204 1928
spec 1914 205 1929
* 196 141
+ 1931 1
= 1932 1536
imp 1933 76
all 1934
imp 1935 76
= 1772 1931
imp 1937 76
all 1938
imp 1939 76
* 447 216
= 1786 1941
imp 1942 76
all 1943
imp 1944 76
+ 1941 1
= 1946 5
imp 1947 76
all 1948
imp 1949 76
imp 1950 1790
imp 1945 1951
* 193 6
spec 1927 1953 1928
spec 1952 204 1954
= 1793 1953
= 1771 1
imp 1957 1790
spec 92 1793 681
spec 1958 1953 1959
= 1 1931
mulS 193 5
law 1962
refl 1953
law 1964
subst 1961 1953 1793 1963 1965
mp 1956 1960 1966
mp 1940 1955 1967
= 371 196
imp 1969 76
all 1970
imp 1971 76
= 1557 447
imp 1973 76
all 1974
imp 1975 76
= 446 5
imp 1977 76
all 1978
imp 1979 76
= 1946 448
imp 1981 76
all 1982
imp 1983 76
imp 1980 1984
imp 1976 1985
= 559 558
imp 1987 76
all 1988
imp 1989 76
* 558 17
+ 1991 1
= 1992 1562
imp 1993 76
all 1994
imp 1995 76
imp 90 1996
imp 1990 1997
all 1998
= 858 94
imp 2000 76
all 2001
imp 2002 76
* 732 17
+ 2004 1
= 2005 130
imp 2006 76
all 2007
imp 2008 76
imp 90 2009
imp 2003 2010
all 2011
all 2012
spec 139 193 681
spec 2013 193 2014
spec 1999 6 2015
spec 1986 1 2016
spec 79 193 681
mp 1972 2017 2018
mp 177 2019 681
mp 1936 1968 2020
mp 1903 1930 2021
= 205 205
spec 1897 17 681
mp 2023 2024 1654
intro 2025
mp 1899 2022 2026
mp 1776 1894 2027
mp 1730 1770 2028
= 205 202
= 1537 1
imp 2031 1745
spec 92 205 681
spec 2032 202 2033
= 1 1513
refl 202
law 2036
subst 2035 202 195 681 2037
subst 2031 195 202 2038 681
mp 2030 2034 2039
mp 1726 2029 2040
mp 1720 1721 2041
intro 2042
imp 169 76
spec 191 1 681
spec 190 5 2045
mp 2044 2046 681
mp 177 2043 2047
intro 2048
dne 2049
intro 2050
intro 2051
intro 2052
gen 2053
gen 2054
gen 2055
gen 2056
gen 2057
gen 2058
mp 215 1714 2059
intro 2060
imp 825 76
spec 180 1 681
spec 179 5 2063
imp 103 76
imp 2065 1523
spec 171 5 681
spec 2066 1 2067
mp 165 2068 681
mp 169 2064 2069
imp 729 103
spec 92 5 681
spec 2071 1 2072
subst 825 1 5 681 1209
mp 86 2073 2074
mp 90 681 2075
intro 2076
mp 2062 2070 2077
intro 2078
gen 2079
gen 2080
mp 192 2061 2081
intro 2082
= 142 17
imp 2084 76
all 2085
imp 2086 76
spec 154 5 681
= 446 17
imp 2089 76
all 2090
imp 2091 76
imp 90 1980
imp 2092 2093
= 194 17
imp 2095 76
all 2096
imp 2097 76
= 194 5
imp 2099 76
all 2100
imp 2101 76
imp 90 2102
imp 2098 2103
all 2104
spec 107 6 681
spec 2105 1 2106
spec 2094 5 2107
imp 729 76
imp 2109 1980
imp 103 2110
spec 180 5 681
spec 2111 1 2112
mp 90 2113 681
mp 173 2114 681
mp 177 2108 2115
mp 169 2116 681
mp 2087 2088 2117
intro 2118
dne 2119
intro 2120
intro 2121
gen 2122
gen 2123
mp 185 2083 2124
intro 2125
spec 163 1 681
mp 157 2127 681
spec 312 1 681
+ 193 5
= 2130 1
= 1 94
= 1 115
refl 117
law 2134
subst 2133 117 17 681 2135
refl 17
law 2137
subst 2132 17 117 2136 2138
= 2130 110
subst 689 5 158 681 821
+ 325 1500
+ 94 158
+ 109 6
= 1 2144
= 2144 1
+ 325 1
+ 94 2147
+ 325 5
+ 109 2149
= 2150 1
+ 325 95
+ 109 5
+ 325 2153
= 2154 2147
= 110 1499
spec 15 94 681
spec 2156 1 2157
refl 2152
law 2159
subst 2155 95 1500 2158 2160
+ 109 2147
+ 325 110
= 2162 2163
+ 195 8
+ 195 1
+ 5 2166
= 2165 2167
all 2168
spec 34 94 681
spec 2169 325 2170
spec 2164 1 2171
subst 2151 2152 2142 2161 2172
= 2144 110
= 6 1
+ 1 325
spec 15 1 681
spec 14 325 2177
+ 5 325
= 1 2179
= 2179 1
+ 1 0
s 2182
+ 5 0
s 2184
= 2185 158
add0 1
law 2187
refl 2183
law 2189
subst 2186 2182 1 2188 2190
addS 1 0
law 2192
subst 2181 2183 158 2191 2193
refl 2176
law 2195
subst 2180 2176 158 2194 2196
subst 2175 2176 2147 2178 2197
refl 2143
law 2199
subst 2174 158 2147 2198 2200
subst 2146 2148 2142 2173 2201
subst 2145 2143 2142 2202 2200
+ 325 94
+ 2204 1
+ 325 109
+ 2206 5
= 2207 1
+ 2206 1
= 2209 2163
+ 2149 1
+ 325 8
= 2211 2212
all 2213
spec 23 325 681
spec 2214 94 2215
spec 2210 1 2216
subst 2208 2152 2142 2161 2217
= 2130 13
= 193 1
+ 94 325
spec 2156 325 2157
+ 109 325
= 1 2223
= 2223 1
+ 94 0
s 2226
+ 109 0
s 2228
= 2229 158
add0 94
law 2231
refl 2227
law 2233
subst 2230 2226 94 2232 2234
addS 94 0
law 2236
subst 2225 2227 216 2235 2237
refl 2221
law 2239
subst 2224 2221 216 2238 2240
subst 2220 2221 2204 2222 2241
refl 446
law 2243
subst 2219 216 2204 2242 2244
subst 2131 2205 2142 2218 2245
subst 2131 2142 2143 2203 2246
subst 2140 158 5 2141 2247
subst 2131 117 17 2139 2248
mp 2089 2129 2249
intro 2250
mp 314 681 2251
intro 2252
gen 2253
mp 161 2128 2254
intro 2255
dne 2256
mp 2092 681 2257
intro 2258
= 94 1
= 94 95
subst 825 1 0 681 1209
= 1 2226
+ 17 0
add0 17
law 2265
refl 2264
law 2267
subst 2263 2264 17 2266 2268
subst 2261 0 1 2262 2269
subst 2260 25 5 681 2270
mp 37 681 2271
intro 2272
dne 2273
mp 2092 681 2274
intro 2275
mp 157 2259 2276
intro 2277
dne 2278
mp 2092 681 2279
intro 2280
gen 2281
mp 89 681 2282
intro 2283
dne 2284
intro 2285
intro 2286
gen 2287
gen 2288
mp 181 2126 2289
intro 2290
imp 177 76
= 8 141
imp 2293 76
all 2294
imp 2295 76
imp 2292 2296
all 2297
imp 171 2298
all 2299
imp 84 76
= 8 0
imp 2302 76
all 2303
imp 2304 76
imp 2301 2305
all 2306
ind 171
spec 84 1 681
mp 84 681 2309
intro 2310
dne 2311
intro 2312
gen 2313
mp 2307 2308 2314
= 25 216
imp 2316 76
all 2317
imp 2318 76
= 8 193
imp 2320 76
all 2321
imp 2322 76
spec 148 1 681
spec 147 17 2324
= 110 5
imp 2326 76
all 2327
imp 2328 76
imp 2329 76
= 8 109
imp 2331 76
all 2332
imp 2333 76
imp 2330 2334
spec 2335 1 681
= 194 6
imp 2337 76
all 2338
imp 2339 76
imp 2329 2340
spec 148 17 681
spec 2341 1 2342
mp 103 2343 681
subst 2102 158 5 2141 2344
mp 2092 681 2345
intro 2346
mp 2065 2336 2347
mp 1523 2325 2348
subst 2323 158 5 2141 2349
mp 2319 681 2350
intro 2351
gen 2352
mp 161 2128 2353
intro 2354
dne 2355
mp 2296 681 2356
intro 2357
= 8 216
imp 2359 76
all 2360
imp 2361 76
spec 84 6 681
subst 2362 0 1 2262 2363
mp 2296 681 2364
intro 2365
mp 157 2358 2366
intro 2367
dne 2368
intro 2369
gen 2370
intro 2371
gen 2372
mp 2300 2315 2373
mp 172 2291 2374
intro 2375
= 158 0
imp 2377 76
= 6 158
imp 2379 76
all 2380
imp 2381 76
imp 2378 2382
imp 163 2383
all 2384
= 0 0
imp 2386 76
= 0 158
imp 2388 76
all 2389
imp 2390 76
imp 2387 2391
ind 163
refl 0
law 2394
mp 2386 681 2395
intro 2396
dne 2397
intro 2398
mp 2392 2393 2399
= 158 158
spec 2380 1 681
refl 158
law 2403
mp 2401 2402 2404
intro 2405
intro 2406
intro 2407
gen 2408
mp 2385 2400 2409
mp 164 2376 2410
intro 2411
nz 1
law 2413
+ 5 158
= 2415 2184
+ 1 6
= 2417 2182
= 6 0
imp 2418 2419
+ 1 141
= 2421 13
= 141 5
imp 2422 2423
all 2424
spec 46 158 681
spec 2425 0 2426
spec 2420 5 2427
+ 17 6
= 2429 1
+ 141 5
= 2431 1
= 1 2264
add0 5
law 2434
refl 2184
law 2436
subst 2433 2184 5 2435 2437
subst 2432 5 2184 2438 681
+ 325 13
= 1 2431
+ 325 17
+ 2442 5
= 2443 1
+ 325 18
= 2445 2147
= 25 42
spec 15 5 681
spec 2447 1 2448
refl 2212
law 2450
subst 2446 8 13 2449 2451
+ 2442 1
+ 325 25
= 2453 2454
spec 2214 5 2215
spec 2455 1 2456
subst 2444 2212 2440 2452 2457
= 2431 13
= 141 1
spec 2447 325 2448
+ 17 325
= 1 2462
= 2462 1
s 2264
= 2465 158
refl 2185
law 2467
subst 2466 2184 5 2435 2468
addS 5 0
law 2470
subst 2464 2185 6 2469 2471
refl 2179
law 2473
subst 2463 2179 6 2472 2474
subst 2460 2179 2149 2461 2475
refl 7
law 2477
subst 2459 6 2149 2476 2478
subst 2432 2211 2440 2458 2479
subst 2441 7 2440 2480 2478
+ 5 2147
+ 17 2149
= 2483 1
+ 17 2147
= 2485 2454
+ 94 8
+ 5 95
= 2487 2488
all 2489
spec 34 5 681
spec 2490 325 2491
spec 2486 1 2492
subst 2484 2212 2440 2452 2493
= 2429 25
refl 2415
law 2496
subst 2495 158 2147 2198 2497
subst 2430 2482 2440 2494 2498
subst 2430 2440 7 2481 2499
subst 2430 7 2184 2439 2500
mp 2416 2428 2501
mp 2377 2414 2502
mp 76 681 2503
intro 2504
gen 2505
mp 152 681 2506
intro 2507
dne 2508
intro 2509
gen 2510
mp 155 2412 2511
intro 2512
= 446 141
imp 2514 76
all 2515
imp 2516 76
spec 2515 1 681
+ 216 5
= 2519 158
= 1 117
refl 25
law 2522
subst 2521 25 5 681 2523
subst 689 5 25 2524 821
= 2519 1
+ 325 42
s 25
s 117
= 1 2529
= 2529 1
+ 42 325
+ 5 94
+ 2533 325
= 2534 1
+ 1 2442
= 2482 2212
spec 34 1 681
spec 33 325 2538
spec 2537 17 2539
+ 1 2462
+ 5 2221
= 2542 8
= 95 1500
spec 15 17 681
spec 2544 325 2545
refl 2541
law 2547
subst 2543 2462 2442 2546 2548
+ 2533 1
= 2550 2488
spec 23 1 681
spec 22 17 2552
spec 2551 325 2553
subst 2535 2541 2536 2549 2554
subst 2535 2536 2527 2540 2555
s 42
= 1 2534
+ 42 0
s 2559
+ 2533 0
s 2561
= 2562 158
add0 42
law 2564
refl 2560
law 2566
subst 2563 2559 42 2565 2567
addS 42 0
law 2569
subst 2535 2560 2557 2568 2570
refl 2532
law 2572
subst 2558 2532 2557 2571 2573
= 2529 158
spec 2544 1 2545
refl 2528
law 2577
subst 2575 25 42 2576 2578
subst 2531 2557 2532 2574 2579
subst 2531 2532 2527 2556 2580
subst 2530 2528 2527 2581 2578
+ 2204 5
= 2583 1
+ 325 117
= 2585 2147
refl 2454
law 2587
subst 2586 25 42 2576 2588
= 2205 2152
spec 2214 17 2215
spec 2590 1 2591
subst 2584 2454 2527 2589 2592
= 2519 13
= 216 1
= 1 2221
= 2221 1
= 2227 158
refl 2465
law 2599
subst 2598 2264 17 2266 2600
addS 17 0
law 2602
subst 2597 2465 141 2601 2603
refl 2462
law 2605
subst 2596 2462 141 2604 2606
subst 2595 2462 2442 2546 2607
refl 142
law 2609
subst 2594 141 2442 2608 2610
subst 2526 2453 2527 2593 2611
subst 2526 2527 2528 2582 2612
subst 2520 25 5 2525 2613
mp 143 2518 2614
intro 2615
mp 2517 681 2616
intro 2617
gen 2618
mp 89 681 2619
intro 2620
dne 2621
intro 2622
gen 2623
gen 2624
mp 149 2513 2625
intro 2626
* 195 94
+ 2628 1
= 2629 128
imp 2630 76
all 2631
imp 2632 76
* 321 109
+ 2634 1
= 2635 2628
imp 2636 76
all 2637
imp 2638 76
* 5 94
+ 2640 823
+ 2628 2641
= 2642 128
spec 2637 2641 681
* 17 109
+ 2645 57
+ 2634 2646
* 1 94
= 2647 2648
+ 195 5
+ 321 17
= 1 2651
refl 2650
law 2653
subst 2652 2650 109 681 2654
subst 1465 109 2650 2655 1467
* 2651 5
+ 2645 2657
+ 2634 2658
* 2651 1
= 2659 2660
= 1 2153
refl 95
law 2663
subst 2662 95 17 681 2664
subst 2132 17 95 2665 2138
= 2659 1
* 1 195
* 94 195
+ 2640 2669
+ 2668 2670
+ 57 2671
* 2650 95
* 2651 2153
= 1 2674
= 2674 1
+ 5 195
* 2677 1500
+ 17 321
+ 5 109
* 2679 2680
= 2681 1
+ 57 2640
+ 2668 2669
+ 2683 2684
+ 682 2645
* 5 321
* 109 321
+ 2687 2688
+ 2686 2689
= 2690 1
+ 2640 2684
+ 57 2692
+ 2645 2689
+ 682 2694
+ 682 1
= 2695 2696
+ 2687 1
+ 2645 2698
+ 2645 1
+ 2687 2700
= 2699 2701
+ 2669 8
+ 2669 1
+ 5 2704
= 2703 2705
all 2706
spec 34 2640 681
spec 2707 2668 2708
spec 2702 2669 2709
refl 2693
law 2711
subst 2697 2692 2671 2710 2712
+ 2686 1
+ 682 2700
= 2714 2715
+ 684 5
+ 2717 1
+ 684 8
= 2718 2719
all 2720
spec 23 57 681
spec 2721 2640 2722
spec 2716 2684 2723
subst 2691 2693 2672 2713 2724
* 5 1500
* 195 1500
+ 2726 2727
* 17 2680
* 321 2680
+ 2729 2730
= 2731 1
+ 2683 2727
+ 2686 2730
= 2734 2714
= 2730 1
* 195 1
+ 2737 2628
* 321 5
+ 2739 2634
= 2740 1
+ 2668 2628
+ 2687 2634
= 2743 2698
* 321 1
* 1 321
= 2745 2746
spec 59 195 681
spec 2747 94 2748
refl 2742
law 2750
subst 2744 2628 2669 2749 2751
+ 1 2634
= 2740 2753
spec 2747 1 2748
refl 2738
law 2756
subst 2754 2737 2668 2755 2757
subst 2741 2742 2684 2752 2758
* 321 8
+ 2739 2745
= 2760 2761
* 323 8
* 323 5
* 323 1
+ 2764 2765
= 2763 2766
all 2767
spec 67 195 681
spec 2768 1 2769
spec 2762 94 2770
subst 2736 2738 2684 2759 2771
refl 2733
law 2773
subst 2735 2727 2684 2772 2774
+ 1 2730
= 2731 2776
= 2729 1
+ 52 2640
+ 62 2645
+ 1 2645
= 2780 2781
* 1 17
= 63 2783
spec 59 5 681
spec 2784 1 2785
refl 2779
law 2787
subst 2782 52 57 2786 2788
* 94 8
* 94 1
+ 130 2791
= 2790 2792
all 2793
spec 67 5 681
spec 2794 1 2795
spec 65 94 2796
subst 2778 2779 2683 2789 2797
refl 2728
law 2799
subst 2777 2726 2683 2798 2800
subst 2732 2733 2685 2775 2801
* 2679 1
+ 63 2745
= 2803 2804
* 117 1
+ 2791 52
= 2806 2807
all 2808
spec 73 5 681
spec 2809 195 2810
spec 2805 1500 2811
subst 2682 2728 2685 2802 2812
subst 2682 2685 2672 2725 2813
* 2677 95
* 2679 2153
= 2816 2803
refl 2815
law 2818
subst 2817 95 1500 2158 2819
* 1 2153
= 2674 2821
+ 1 321
= 565 2823
spec 15 195 681
spec 2824 5 2825
refl 2673
law 2827
subst 2822 2650 2677 2826 2828
subst 2676 2815 2678 2820 2829
subst 2676 2678 2672 2814 2830
subst 2675 2673 2672 2831 2828
+ 2668 2640
+ 57 2833
+ 2669 2834
+ 2687 2645
+ 682 2836
+ 2688 2837
= 2838 1
+ 2669 2833
+ 57 2840
+ 2688 2836
+ 682 2842
= 2843 2696
= 2842 1
+ 2669 2640
+ 2668 2846
+ 2688 2645
+ 2687 2848
= 2849 2698
+ 2688 1
+ 1 2688
= 2851 2852
spec 15 2669 681
spec 2853 2640 2854
refl 2847
law 2856
subst 2850 2846 2670 2855 2857
+ 2688 2698
+ 2687 2851
= 2859 2860
* 195 323
+ 2862 8
+ 2862 1
+ 5 2864
= 2863 2865
all 2866
spec 34 2669 681
spec 2867 2668 2868
spec 2861 2640 2869
subst 2845 2847 2671 2858 2870
refl 2841
law 2872
subst 2844 2840 2671 2871 2873
+ 2688 2696
+ 682 2851
= 2875 2876
spec 2867 57 2868
spec 2877 2833 2878
subst 2839 2841 2672 2874 2879
* 2650 1
+ 2640 2881
+ 2669 2882
+ 2688 2658
= 2884 2851
= 2658 1
+ 57 2668
+ 2640 2887
+ 682 2687
+ 2645 2889
= 2890 1
+ 2640 2668
+ 57 2892
+ 2645 2687
+ 682 2894
= 2895 2696
= 2700 2781
spec 15 2640 681
spec 2897 2668 2898
refl 2893
law 2900
subst 2896 2892 2833 2899 2901
+ 2645 2696
= 2903 2715
spec 2707 57 2708
spec 2904 2668 2905
subst 2891 2893 2834 2902 2906
= 2658 2700
= 2657 1
* 2677 1
* 2679 5
= 2911 1
+ 52 2737
+ 62 2739
= 2914 1
+ 57 2737
+ 682 2739
= 2917 2696
refl 2916
law 2919
subst 2918 2737 2668 2755 2920
+ 1 2739
= 2914 2922
refl 2913
law 2924
subst 2923 52 57 2786 2925
subst 2915 2916 2887 2921 2926
spec 2805 1 2811
subst 2912 2913 2887 2927 2928
= 2657 57
refl 2881
law 2931
subst 2930 2650 2677 2826 2932
subst 2909 2910 2887 2929 2933
refl 2882
law 2935
subst 2908 2881 2887 2934 2936
subst 2886 2888 2834 2907 2937
refl 2883
law 2939
subst 2885 2882 2834 2938 2940
+ 1 2658
= 2659 2942
+ 2628 2882
refl 2944
law 2945
subst 2943 2628 2669 2749 2946
subst 2667 2883 2835 2941 2947
subst 2667 2835 2672 2880 2948
subst 2667 2672 2673 2832 2949
subst 2661 95 17 2666 2950
subst 2649 2650 109 2656 2951
mp 2643 2644 2952
intro 2953
mp 2639 681 2954
intro 2955
gen 2956
mp 98 681 2957
intro 2958
dne 2959
mp 2633 681 2960
intro 2961
gen 2962
mp 113 681 2963
intro 2964
dne 2965
intro 2966
intro 2967
gen 2968
gen 2969
gen 2970
gen 2971
mp 140 2627 2972
intro 2973
+ 195 94
+ 2975 1
= 2976 115
imp 2977 76
all 2978
imp 2979 76
+ 321 109
+ 2981 1
= 2982 2975
imp 2983 76
all 2984
imp 2985 76
+ 2975 8
= 2987 115
spec 2984 8 681
+ 2981 18
= 2990 1500
+ 2651 1
= 2990 2992
= 2990 1
+ 94 195
+ 5 2995
+ 1 2996
+ 2650 95
+ 2651 2153
= 1 2999
= 2999 1
+ 2677 1500
+ 2679 2680
= 3003 1
+ 1 2995
+ 5 3005
spec 2490 1 2491
spec 32 2995 3007
+ 195 1500
+ 5 3009
+ 321 2680
+ 17 3011
= 3012 25
= 3011 1
+ 1 2975
+ 5 2981
= 3016 8
spec 2824 94 2825
refl 3015
law 3019
subst 3017 2975 2995 3018 3020
+ 321 8
+ 5 565
= 3022 3023
+ 323 8
+ 5 864
= 3025 3026
all 3027
spec 34 195 681
spec 3028 1 3029
spec 3024 94 3030
subst 3014 3015 3005 3021 3031
refl 3010
law 3033
subst 3013 3009 3005 3032 3034
+ 2679 1
+ 17 565
= 3036 3037
+ 117 1
= 3039 2487
all 3040
spec 23 5 681
spec 3041 195 3042
spec 3038 1500 3043
subst 3004 3010 3006 3035 3044
subst 3004 3006 2997 3008 3045
+ 2677 95
+ 2679 2153
= 3048 3036
refl 3047
law 3050
subst 3049 95 1500 2158 3051
+ 1 2153
= 2999 3053
refl 2998
law 3055
subst 3054 2650 2677 2826 3056
subst 3001 3047 3002 3052 3057
subst 3001 3002 2997 3046 3058
subst 3000 2998 2997 3059 3056
+ 2995 13
+ 109 321
+ 5 17
+ 3062 3063
= 3064 1
+ 1 2677
+ 94 3066
+ 5 2679
+ 109 3068
= 3069 1
+ 94 2677
+ 1 3071
+ 109 2679
+ 5 3073
= 3074 8
+ 109 25
+ 17 110
= 3076 3077
spec 2169 5 2170
spec 3078 195 3079
refl 3072
law 3081
subst 3075 3071 2996 3080 3082
+ 109 8
+ 5 110
= 3084 3085
spec 2169 1 2170
spec 3086 2677 3087
subst 3070 3072 2997 3083 3088
+ 195 13
+ 94 3090
+ 321 3063
+ 109 3092
= 3093 110
= 3092 1
+ 1 2650
+ 5 2651
= 3097 8
refl 3096
law 3099
subst 3098 2650 2677 2826 3100
spec 3024 5 3030
subst 3095 3096 3066 3101 3102
refl 3091
law 3104
subst 3094 3090 3066 3103 3105
+ 3062 1
+ 109 565
= 3107 3108
+ 2650 1
= 3110 2165
all 3111
spec 23 94 681
spec 3112 195 3113
spec 3109 13 3114
subst 3065 3091 3067 3106 3115
subst 3065 3067 2997 3089 3116
+ 2995 8
+ 3062 18
= 3119 3107
refl 3118
law 3121
subst 3120 8 13 2449 3122
+ 1 18
= 2990 3124
refl 2987
law 3126
subst 3125 2975 2995 3018 3127
subst 2994 3118 3061 3123 3128
subst 2994 3061 2997 3117 3129
subst 2994 2997 2998 3060 3130
subst 2993 95 17 2666 3131
subst 2991 2650 109 2656 3132
mp 2988 2989 3133
intro 3134
mp 2986 681 3135
intro 3136
gen 3137
mp 98 681 3138
intro 3139
dne 3140
mp 2980 681 3141
intro 3142
gen 3143
mp 113 681 3144
intro 3145
dne 3146
intro 3147
intro 3148
gen 3149
gen 3150
gen 3151
gen 3152
mp 127 2974 3153
intro 3154
= 110 17
imp 3156 76
all 3157
imp 3158 76
= 2166 94
imp 3160 76
all 3161
imp 3162 76
= 3084 17
spec 3161 8 681
+ 195 18
= 3166 1
= 3166 13
= 1 109
+ 195 17
= 1 3170
refl 2153
law 3172
subst 3171 2153 94 681 3173
refl 94
law 3175
subst 3169 94 2153 3174 3176
+ 1 2680
+ 2153 1
+ 3170 5
= 1 3180
= 3180 1
+ 2680 1
+ 17 195
+ 3184 5
= 3185 1
+ 5 1499
spec 32 109 3007
+ 17 2650
= 3189 25
= 2166 1504
spec 15 109 681
spec 3191 1 3192
refl 3085
law 3194
subst 3190 110 1499 3193 3195
+ 3184 1
+ 17 2166
= 3197 3198
spec 3041 109 3042
spec 3199 1 3200
subst 3186 3085 3187 3196 3201
subst 3186 3187 3178 3188 3202
= 3180 13
spec 3191 5 3192
refl 3179
law 3206
subst 3204 2153 2680 3205 3207
subst 3182 3183 3178 3203 3208
subst 3181 3179 3178 3209 3207
+ 109 13
+ 195 3063
= 3212 1
+ 5 3170
= 3214 8
refl 3053
law 3216
subst 3215 2153 2680 3205 3217
all 3024
spec 34 109 681
spec 3219 1 3220
spec 2168 5 3221
subst 3213 3053 3178 3218 3222
= 3166 2166
refl 3084
law 3225
subst 3224 8 13 2449 3226
subst 3167 3211 3178 3223 3227
subst 3167 3178 3179 3210 3228
subst 3168 2153 94 3177 3229
subst 3167 95 17 2666 3230
mp 3164 3165 3231
intro 3232
mp 3163 681 3233
intro 3234
gen 3235
mp 98 681 3236
intro 3237
dne 3238
mp 3159 681 3239
intro 3240
gen 3241
mp 98 681 3242
intro 3243
dne 3244
intro 3245
intro 3246
gen 3247
gen 3248
gen 3249
mp 108 3155 3250
intro 3251
= 2184 1
spec 88 0 681
= 2264 1
subst 3255 5 1 681 2435
mp 3253 3254 3256
intro 3257
intro 3258
gen 3259
gen 3260
mp 93 3252 3261
intro 3262
spec 82 1 681
spec 3 1 681
mp 3 3264 3265
intro 3266
gen 3267
mp 85 3263 3268
intro 3269
= 2182 1
spec 77 0 681
mp 3271 3272 2188
intro 3273
gen 3274
mp 80 3270 3275
intro 3276
+ 94 17
* 3278 5
= 3279 1
* 1 18
* 5 3278
= 3282 1
+ 2783 57
+ 2640 682
= 3285 1
+ 63 57
+ 130 682
+ 130 1
= 3288 3289
spec 59 1 681
spec 58 5 3291
refl 3287
law 3293
subst 3290 57 52 3292 3294
+ 1 682
= 3285 3296
spec 58 17 3291
refl 3284
law 3299
subst 3297 2783 63 3298 3300
subst 3286 3287 70 3295 3301
* 5 95
+ 2640 52
= 3303 3304
spec 67 1 681
spec 66 17 3306
spec 3305 5 3307
subst 3283 3284 70 3302 3308
* 3278 1
* 1 3278
= 3310 3311
spec 59 18 681
spec 3312 1 3313
subst 3280 3281 70 3309 3314
gen 3315
gen 3316
gen 3317
mp 74 3277 3318
intro 3319
* 17 2415
* 17 158
+ 62 3322
= 3321 3323
imp 65 3324
all 3325
* 5 2182
* 5 0
+ 52 3328
= 3327 3329
ind 65
* 17 2184
= 3332 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 3336 3337
* 17 0
= 1 3339
mul0 5
law 3341
refl 3328
law 3343
subst 3340 3328 0 3342 3344
refl 3335
law 3346
subst 3338 0 3328 3345 3347
= 1 3336
add0 52
law 3350
subst 3349 3335 52 3351 3347
subst 3334 3335 3329 3348 3352
= 3332 63
refl 3327
law 3355
subst 3354 2182 1 2188 3356
subst 3333 52 3329 3353 3357
mp 3330 3331 3358
* 94 2429
= 3360 1
* 17 9
s 18
* 94 3363
= 3364 1
+ 61 17
* 94 18
+ 3367 94
= 3368 1
+ 64 17
* 94 17
+ 3371 130
+ 3372 94
= 3373 1
+ 63 17
+ 62 3375
+ 130 94
+ 3371 3377
+ 3371 1
= 3378 3379
* 94 6
= 1 3381
mulS 17 1
law 3383
refl 3322
law 3385
subst 3382 3322 3375 3384 3386
refl 3376
law 3388
subst 3380 3375 3322 3387 3389
+ 3372 1
+ 3371 3289
= 3391 3392
* 109 94
+ 3394 5
+ 3395 1
+ 3394 8
= 3396 3397
all 3398
spec 23 62 681
spec 3399 63 3400
spec 3393 17 3401
subst 3374 3376 3323 3390 3402
= 3368 1500
refl 3366
law 3405
subst 3404 61 64 681 3406
subst 3369 3370 3323 3403 3407
mulS 17 8
law 3409
subst 3365 3366 3323 3408 3410
= 3360 2791
addS 5 1
law 3413
refl 3321
law 3415
subst 3412 2415 9 3414 3416
subst 3361 3362 3323 3411 3417
intro 3418
gen 3419
mp 3326 3359 3420
gen 3421
gen 3422
mp 68 3320 3423
intro 3424
* 5 158
* 158 5
= 3426 3427
imp 58 3428
all 3429
* 1 0
= 3431 48
ind 58
= 3328 1
* 0 5
= 1 3435
spec 49 1 681
refl 48
law 3438
subst 3436 48 0 3437 3439
mul0 1
law 3441
subst 3434 0 48 3440 3442
mp 3432 3433 3443
* 17 6
= 3445 1
+ 52 5
+ 62 17
= 3448 1
+ 57 5
* 6 17
= 1 3451
spec 55 1 681
spec 54 5 3453
refl 3427
law 3455
subst 3452 3427 3450 3454 3456
= 3448 42
refl 3447
law 3459
subst 3458 52 57 681 3460
subst 3449 3450 3427 3457 3461
mulS 5 1
law 3463
subst 3446 3447 3427 3462 3464
intro 3465
gen 3466
mp 3430 3444 3467
gen 3468
mp 60 3425 3469
intro 3470
* 6 158
+ 3426 158
= 3472 3473
imp 54 3474
all 3475
* 158 0
+ 3431 0
= 3477 3478
ind 54
* 6 0
= 3481 1
= 0 1
+ 3328 0
= 1 3484
add0 3431
law 3486
refl 3478
law 3488
subst 3485 3478 3431 3487 3489
= 1 3328
refl 3431
law 3492
subst 3491 3431 0 3442 3493
subst 3483 3431 3478 3490 3494
mul0 158
law 3496
subst 3482 0 3478 3495 3497
mp 3479 3480 3498
* 141 6
= 3500 1
+ 51 6
+ 348 141
= 3503 1
+ 53 6
+ 62 5
+ 3506 141
= 3507 1
+ 53 5
s 3509
+ 3506 17
s 3511
= 3512 1
+ 3447 1
s 3514
+ 3448 5
s 3516
= 3517 1
+ 3447 158
+ 3448 6
= 3520 2417
= 1 3445
refl 3426
law 3523
subst 3522 3426 3447 3464 3524
refl 3519
law 3526
subst 3521 3447 3426 3525 3527
= 1 3520
addS 3447 1
law 3530
subst 3529 3519 3515 3531 3527
subst 3518 3519 3473 3528 3532
= 3512 158
+ 3506 1
+ 3337 5
= 3535 3536
+ 3371 5
+ 3538 1
+ 3379 5
= 3539 3540
all 3541
spec 29 52 681
spec 3542 1 3543
spec 3537 5 3544
refl 3510
law 3546
subst 3534 3509 3514 3545 3547
subst 3513 3515 3473 3533 3548
addS 53 5
law 3550
subst 3508 3510 3473 3549 3551
= 3503 2421
refl 3502
law 3554
subst 3553 51 53 681 3555
subst 3504 3505 3473 3552 3556
mulS 6 1
law 3558
subst 3501 3502 3473 3557 3559
intro 3560
gen 3561
mp 3476 3499 3562
gen 3563
mp 56 3471 3564
intro 3565
* 0 158
= 3567 0
imp 49 3568
all 3569
* 0 0
= 3571 0
ind 49
mul0 0
law 3574
mp 3572 3573 3575
* 0 6
= 3577 1
+ 48 0
+ 3435 0
= 3580 1
add0 48
law 3582
subst 3581 48 0 681 3583
mulS 0 1
law 3585
subst 3578 3579 0 3584 3586
intro 3587
gen 3588
mp 3570 3576 3589
mp 50 3566 3590
intro 3591
= 95 25
imp 3593 1496
= 110 8
= 109 5
imp 3595 3596
all 3597
spec 40 17 681
spec 3598 5 3599
spec 3594 1 3600
= 117 1
= 2533 1
spec 14 5 2177
subst 3603 13 8 3604 681
subst 3602 42 8 3605 2576
mp 36 3601 3606
intro 3607
gen 3608
gen 3609
gen 3610
mp 47 3592 3611
intro 3612
+ 17 158
= 3614 2415
imp 3615 37
imp 38 3616
all 3617
= 2184 2182
imp 3619 86
ind 38
subst 3255 2182 1 2188 681
subst 729 2184 1 3622 2438
intro 3623
mp 3620 3621 3624
= 2528 9
inj 25 8
law 3627
+ 94 6
= 3629 1
subst 3630 2415 9 3414 681
= 1 3629
addS 17 1
law 3633
refl 3614
law 3635
subst 3632 3614 2528 3634 3636
subst 2531 3614 9 3631 3637
mp 3626 3628 3638
mp 36 681 3639
intro 3640
intro 3641
gen 3642
mp 3618 3625 3643
gen 3644
gen 3645
mp 41 3613 3646
intro 3647
+ 94 18
= 3649 1
+ 3278 5
= 3651 1
+ 3063 1
+ 17 94
+ 3654 1
+ 17 95
= 3655 3656
spec 3041 17 3042
spec 3657 1 3658
= 3651 13
spec 2544 5 2545
refl 19
law 3662
subst 3660 18 3063 3661 3663
subst 3652 3653 31 3659 3664
= 1 3651
+ 3278 1
+ 94 25
= 3667 3668
= 3179 3084
all 3670
spec 23 17 681
spec 3671 5 3672
spec 3669 1 3673
subst 3666 19 20 3674 3663
subst 3650 19 31 3665 3675
gen 3676
gen 3677
gen 3678
mp 35 3648 3679
intro 3680
+ 17 13
+ 117 17
= 1 3683
spec 3671 1 3672
spec 3040 5 3685
refl 26
law 3687
subst 3684 26 3682 3686 3688
= 3649 95
refl 20
law 3691
subst 3690 8 13 2449 3692
subst 3650 3682 26 3689 3693
subst 3652 20 26 3694 3674
gen 3695
gen 3696
gen 3697
mp 30 3681 3698
intro 3699
+ 18 158
+ 17 2415
= 3701 3702
imp 21 3703
all 3704
+ 8 0
+ 5 2182
= 3706 3707
ind 21
+ 18 0
= 3710 1
= 18 25
= 1 2184
refl 2182
law 3714
subst 3713 2182 1 2188 3715
refl 8
law 3717
subst 3712 1 2182 3716 3718
add0 8
law 3720
subst 3711 8 3707 3719 3721
mp 3708 3709 3722
+ 3278 6
= 3724 1
s 19
s 3651
= 3727 1
s 20
s 3649
= 3730 1
+ 17 9
+ 94 3363
= 3733 95
= 1 2429
subst 3735 2415 9 3414 2497
refl 3732
law 3737
subst 3734 9 2415 3736 3738
= 1 3733
addS 17 8
law 3741
subst 3740 3732 3729 3742 3738
subst 3731 3732 3702 3739 3743
= 3727 158
refl 3726
law 3746
subst 3745 19 20 681 3747
subst 3728 3729 3702 3744 3748
addS 18 1
law 3750
subst 3725 3726 3702 3749 3751
intro 3752
gen 3753
mp 3705 3723 3754
gen 3755
gen 3756
mp 24 3700 3757
intro 3758
+ 158 5
= 2415 3760
imp 14 3761
all 3762
= 2182 2
ind 14
+ 0 5
= 1 3766
refl 2
law 3768
subst 3767 2 1 3265 3769
subst 3253 1 2 3770 2188
mp 3764 3765 3771
= 3363 1
s 13
+ 6 17
= 1 3775
spec 11 1 681
spec 10 5 3777
refl 3760
law 3779
subst 3776 3760 3774 3778 3780
= 3363 158
refl 9
law 3783
subst 3782 8 13 681 3784
subst 3773 3774 3760 3781 3785
subst 2430 9 3760 3786 3414
intro 3787
gen 3788
mp 3763 3772 3789
gen 3790
mp 16 3759 3791
intro 3792
+ 6 158
s 2415
= 3794 3795
imp 10 3796
all 3797
+ 158 0
= 3799 2183
ind 10
+ 6 0
= 3802 1
subst 2379 1 2182 3716 2404
add0 158
law 3805
subst 3803 158 2183 3804 3806
mp 3800 3801 3807
+ 141 6
= 3809 1
s 7
s 2431
= 3812 1
s 9
s 3363
= 3815 158
refl 3814
law 3817
subst 3816 9 2415 3736 3818
= 3812 158
refl 3811
law 3821
subst 3820 7 9 681 3822
subst 3813 3814 3795 3819 3823
addS 6 1
law 3825
subst 3810 3811 3795 3824 3826
intro 3827
gen 3828
mp 3798 3808 3829
gen 3830
mp 12 3793 3831
intro 3832
+ 0 158
= 3834 158
imp 3 3835
all 3836
+ 0 0
= 3838 0
ind 3
add0 0
law 3841
mp 3839 3840 3842
+ 0 6
= 3844 1
s 2
s 3766
= 3847 158
refl 3846
law 3849
subst 3848 2 1 681 3850
addS 0 1
law 3852
subst 3845 3846 158 3851 3853
intro 3854
gen 3855
mp 3837 3843 3856
mp 4 3833 3857"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n3) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n3 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n3 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (n6 * n5))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (n2 = n3))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n4 = (n7 * n8)))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = n3)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n3 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n3 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) → (n4 = (n6 * n5))))))))))))) :=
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
