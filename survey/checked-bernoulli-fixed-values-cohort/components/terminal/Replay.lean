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
v n10
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n2
s 11
+ 12 2
v n6
* 1 14
s 15
= 13 16
imp 17 7
all 18
imp 19 7
v n7
* 2 16
+ 22 11
= 21 23
imp 24 7
all 25
imp 26 7
imp 27 7
imp 20 28
imp 29 7
v n1
s 31
+ 32 2
v n4
* 1 34
s 35
= 33 36
imp 37 7
all 38
imp 39 7
v n5
* 2 36
+ 42 31
= 41 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 40 48
imp 49 7
* 31 2
z
= 51 52
s 52
s 54
+ 55 2
* 54 31
s 57
= 56 58
imp 59 7
all 60
imp 61 7
* 2 58
+ 63 54
= 11 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
= 13 5
imp 72 7
all 73
imp 74 7
* 12 0
s 76
= 33 77
imp 78 7
all 79
imp 80 7
* 2 77
+ 82 31
= 34 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 81 88
imp 89 7
* 12 31
s 91
+ 92 2
s 12
* 94 0
s 95
= 93 96
imp 97 7
all 98
imp 99 7
* 2 96
+ 101 91
= 34 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 100 107
imp 108 7
imp 90 109
imp 75 110
all 111
all 112
s 41
+ 114 2
v n8
s 116
s 117
* 118 31
s 119
= 115 120
imp 121 7
all 122
imp 123 7
* 2 120
+ 125 41
= 11 126
imp 127 7
all 128
imp 129 7
imp 130 7
imp 124 131
imp 132 7
imp 133 7
imp 113 134
imp 135 7
imp 136 7
imp 71 137
imp 138 7
imp 139 7
all 140
imp 141 7
imp 142 7
all 143
imp 144 7
+ 54 2
= 146 58
imp 147 7
all 148
imp 149 7
+ 63 52
= 11 151
imp 152 7
all 153
imp 154 7
imp 155 7
imp 150 156
imp 157 7
s 34
+ 159 2
* 117 31
s 161
= 160 162
imp 163 7
all 164
imp 165 7
* 2 162
+ 167 34
= 11 168
imp 169 7
all 170
imp 171 7
imp 172 7
imp 166 173
imp 174 7
v n9
= 33 176
imp 177 7
all 178
imp 179 7
= 13 36
imp 181 7
all 182
imp 183 7
+ 42 11
= 41 185
imp 186 7
all 187
imp 188 7
imp 189 7
imp 184 190
imp 191 7
v n16
* 114 193
s 194
= 13 195
imp 196 7
all 197
imp 198 7
v n17
* 2 195
+ 201 11
= 200 202
imp 203 7
all 204
imp 205 7
imp 206 7
imp 199 207
imp 208 7
v n21
= 13 210
imp 211 7
all 212
imp 213 7
imp 214 110
all 215
all 216
s 14
+ 218 2
v n19
s 220
* 221 31
s 222
= 219 223
imp 224 7
all 225
imp 226 7
* 2 223
+ 228 14
= 11 229
imp 230 7
all 231
imp 232 7
imp 233 7
imp 227 234
imp 235 7
imp 236 7
imp 217 237
imp 238 7
imp 239 7
imp 71 240
imp 241 7
imp 242 7
all 243
imp 244 7
imp 245 7
all 246
imp 247 7
v n13
s 249
= 13 250
imp 251 7
all 252
imp 253 7
imp 254 110
all 255
all 256
v n11
s 258
s 259
* 260 31
s 261
= 115 262
imp 263 7
all 264
imp 265 7
* 2 262
+ 267 41
= 11 268
imp 269 7
all 270
imp 271 7
imp 272 7
imp 266 273
imp 274 7
imp 275 7
imp 257 276
imp 277 7
imp 278 7
imp 71 279
imp 280 7
imp 281 7
all 282
imp 283 7
imp 284 7
all 285
imp 286 7
= 11 52
= 31 52
imp 288 289
= 146 0
imp 291 7
all 292
imp 293 7
= 33 34
imp 295 7
all 296
imp 297 7
* 0 11
+ 299 2
= 300 34
imp 301 7
imp 298 302
imp 303 7
imp 304 7
all 305
imp 306 7
imp 294 307
imp 308 7
imp 290 309
imp 310 7
s 200
s 312
+ 313 2
= 314 176
imp 315 7
all 316
imp 317 7
= 2 52
imp 318 319
+ 176 2
= 321 312
imp 322 7
all 323
imp 324 7
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 13 332
imp 333 7
all 334
imp 335 7
imp 336 110
all 337
all 338
v n23
s 340
s 341
* 342 31
s 343
= 115 344
imp 345 7
all 346
imp 347 7
* 2 344
+ 349 41
= 11 350
imp 351 7
all 352
imp 353 7
imp 354 7
imp 348 355
imp 356 7
imp 357 7
imp 339 358
imp 359 7
imp 360 7
imp 71 361
imp 362 7
imp 363 7
all 364
imp 365 7
imp 366 7
all 367
imp 368 7
= 13 200
imp 370 7
all 371
imp 372 7
imp 373 110
all 374
all 375
v n15
s 377
* 378 31
s 379
= 160 380
imp 381 7
all 382
imp 383 7
* 2 380
+ 385 34
= 11 386
imp 387 7
all 388
imp 389 7
imp 390 7
imp 384 391
imp 392 7
imp 393 7
imp 376 394
imp 395 7
imp 396 7
imp 71 397
imp 398 7
imp 399 7
all 400
imp 401 7
imp 402 7
all 403
imp 404 7
= 13 116
imp 406 7
all 407
imp 408 7
imp 409 110
all 410
all 411
* 218 31
s 413
= 3 414
imp 415 7
all 416
imp 417 7
* 2 414
+ 419 0
= 11 420
imp 421 7
all 422
imp 423 7
imp 424 7
imp 418 425
imp 426 7
imp 427 7
imp 412 428
imp 429 7
imp 430 7
imp 71 431
imp 432 7
imp 433 7
all 434
imp 435 7
imp 436 7
all 437
imp 438 7
* 51 34
= 440 11
imp 441 7
imp 439 442
imp 443 7
imp 444 7
imp 405 445
imp 446 7
imp 447 7
imp 369 448
imp 449 7
imp 450 7
imp 330 451
imp 452 7
imp 453 7
all 454
imp 455 7
imp 456 7
all 457
imp 458 7
imp 459 7
all 460
imp 461 7
imp 462 7
all 463
imp 464 7
imp 325 465
imp 466 7
imp 320 467
imp 468 7
= 34 51
imp 470 7
imp 469 471
imp 472 7
imp 473 7
imp 311 474
imp 475 7
imp 476 7
imp 287 477
imp 478 7
imp 479 7
imp 248 480
imp 481 7
imp 482 7
all 483
imp 484 7
imp 485 7
all 486
imp 487 7
imp 488 7
all 489
imp 490 7
imp 491 7
all 492
imp 493 7
* 2 31
= 11 495
imp 496 7
imp 494 497
imp 498 7
imp 499 7
imp 209 500
imp 501 7
imp 502 7
all 503
imp 504 7
imp 505 7
all 506
imp 507 7
+ 11 31
s 509
+ 510 2
s 1
* 512 34
s 513
= 511 514
imp 515 7
all 516
imp 517 7
* 2 514
+ 519 509
= 41 520
imp 521 7
all 522
imp 523 7
imp 524 7
imp 518 525
imp 526 7
imp 527 7
imp 508 528
imp 529 7
imp 530 7
imp 192 531
imp 532 7
imp 533 7
all 534
imp 535 7
imp 536 7
all 537
imp 538 7
imp 180 539
all 540
imp 541 7
imp 175 542
imp 543 7
imp 544 7
imp 158 545
imp 546 7
imp 547 7
all 548
imp 549 7
imp 550 7
all 551
imp 552 7
= 3 162
imp 554 7
all 555
imp 556 7
+ 167 0
= 11 558
imp 559 7
all 560
imp 561 7
imp 562 7
imp 557 563
imp 564 7
v n14
* 114 566
s 567
= 13 568
imp 569 7
all 570
imp 571 7
* 2 568
+ 573 11
= 377 574
imp 575 7
all 576
imp 577 7
imp 578 7
imp 572 579
imp 580 7
imp 581 500
imp 582 7
imp 583 7
all 584
imp 585 7
imp 586 7
all 587
imp 588 7
imp 589 528
imp 590 7
imp 591 7
imp 192 592
imp 593 7
imp 594 7
all 595
imp 596 7
imp 597 7
all 598
imp 599 7
imp 180 600
all 601
imp 602 7
imp 565 603
imp 604 7
imp 605 7
imp 158 606
imp 607 7
imp 608 7
all 609
imp 610 7
imp 611 7
all 612
imp 613 7
+ 34 31
+ 11 2
+ 0 616
= 615 617
imp 618 7
imp 614 619
imp 620 7
imp 621 7
imp 553 622
imp 623 7
imp 624 7
imp 145 625
imp 626 7
imp 627 7
all 628
imp 629 7
imp 630 7
all 631
imp 632 7
imp 633 7
all 634
imp 635 7
imp 636 7
imp 53 637
imp 638 7
imp 50 639
imp 30 640
imp 10 641
all 642
all 643
all 644
s 21
* 646 0
s 647
= 219 648
imp 649 7
all 650
imp 651 7
* 2 648
+ 653 14
= 34 654
imp 655 7
all 656
imp 657 7
imp 658 7
imp 652 659
imp 660 7
* 646 31
s 662
= 115 663
imp 664 7
all 665
imp 666 7
* 2 663
+ 668 41
= 11 669
imp 670 7
all 671
imp 672 7
imp 673 7
imp 667 674
imp 675 7
imp 676 7
imp 661 677
imp 678 7
imp 679 7
imp 645 680
imp 681 7
imp 682 7
all 683
imp 684 7
imp 685 7
all 686
imp 687 7
imp 688 7
all 689
imp 690 7
imp 691 7
all 692
imp 693 7
imp 694 7
all 695
imp 696 7
imp 697 7
all 698
imp 699 7
all 700
s 326
= 3 702
imp 703 7
all 704
imp 705 7
imp 706 641
all 707
all 708
all 709
+ 117 2
s 176
* 712 0
s 713
= 711 714
imp 715 7
all 716
imp 717 7
* 2 714
+ 719 116
= 34 720
imp 721 7
all 722
imp 723 7
imp 724 7
imp 718 725
imp 726 7
+ 646 2
* 712 31
s 729
= 728 730
imp 731 7
all 732
imp 733 7
* 2 730
+ 735 21
= 11 736
imp 737 7
all 738
imp 739 7
imp 740 7
imp 734 741
imp 742 7
imp 743 7
imp 727 744
imp 745 7
imp 746 7
imp 710 747
imp 748 7
imp 749 7
all 750
imp 751 7
imp 752 7
all 753
imp 754 7
imp 755 7
all 756
imp 757 7
imp 758 7
all 759
imp 760 7
= 219 714
imp 762 7
all 763
imp 764 7
+ 719 14
= 34 766
imp 767 7
all 768
imp 769 7
imp 770 7
imp 765 771
imp 772 7
= 115 730
imp 774 7
all 775
imp 776 7
+ 735 41
= 11 778
imp 779 7
all 780
imp 781 7
imp 782 7
imp 777 783
imp 784 7
imp 785 7
imp 773 786
imp 787 7
imp 788 7
imp 710 789
imp 790 7
imp 791 7
all 792
imp 793 7
imp 794 7
all 795
imp 796 7
imp 797 7
all 798
imp 799 7
imp 800 7
all 801
imp 802 7
= 0 31
= 11 2
imp 805 7
imp 804 806
imp 807 7
imp 803 808
imp 761 809
all 810
all 811
all 812
all 813
all 814
= 3 646
imp 816 7
all 817
imp 818 7
* 1 4
s 820
= 13 821
imp 822 7
all 823
imp 824 7
* 2 821
+ 826 11
= 258 827
imp 828 7
all 829
imp 830 7
imp 831 7
imp 825 832
imp 833 7
* 1 116
s 835
= 33 836
imp 837 7
all 838
imp 839 7
* 2 836
+ 841 31
= 176 842
imp 843 7
all 844
imp 845 7
imp 846 7
imp 840 847
imp 848 7
* 114 328
s 850
= 13 851
imp 852 7
all 853
imp 854 7
* 2 851
+ 856 11
= 210 857
imp 858 7
all 859
imp 860 7
imp 861 7
imp 855 862
imp 863 7
imp 864 500
imp 865 7
imp 866 7
all 867
imp 868 7
imp 869 7
all 870
imp 871 7
imp 872 528
imp 873 7
imp 874 7
imp 192 875
imp 876 7
imp 877 7
all 878
imp 879 7
imp 880 7
all 881
imp 882 7
imp 180 883
all 884
imp 885 7
imp 175 886
imp 887 7
imp 888 7
imp 158 889
imp 890 7
imp 891 7
all 892
imp 893 7
imp 894 7
all 895
imp 896 7
v n18
* 114 898
s 899
= 13 900
imp 901 7
all 902
imp 903 7
* 2 900
+ 905 11
= 220 906
imp 907 7
all 908
imp 909 7
imp 910 7
imp 904 911
imp 912 7
imp 913 500
imp 914 7
imp 915 7
all 916
imp 917 7
imp 918 7
all 919
imp 920 7
imp 921 528
imp 922 7
imp 923 7
imp 192 924
imp 925 7
imp 926 7
all 927
imp 928 7
imp 929 7
all 930
imp 931 7
imp 180 932
all 933
imp 934 7
imp 565 935
imp 936 7
imp 937 7
imp 158 938
imp 939 7
imp 940 7
all 941
imp 942 7
imp 943 7
all 944
imp 945 7
imp 946 619
imp 947 7
imp 948 7
imp 897 949
imp 950 7
imp 951 7
imp 145 952
imp 953 7
imp 954 7
all 955
imp 956 7
imp 957 7
all 958
imp 959 7
imp 960 7
all 961
imp 962 7
imp 963 7
imp 53 964
imp 965 7
imp 849 966
imp 834 967
imp 819 968
all 969
all 970
all 971
+ 0 2
= 973 34
imp 974 7
all 975
imp 976 7
* 1 21
s 978
= 13 979
imp 980 7
all 981
imp 982 7
* 2 979
+ 984 11
= 116 985
imp 986 7
all 987
imp 988 7
imp 989 7
imp 983 990
imp 991 7
* 1 41
s 993
= 33 994
imp 995 7
all 996
imp 997 7
* 2 994
+ 999 31
= 14 1000
imp 1001 7
all 1002
imp 1003 7
imp 1004 7
imp 998 1005
imp 1006 7
imp 1007 694
imp 992 1008
imp 977 1009
imp 972 1010
all 1011
all 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
= 33 11
imp 1020 7
all 1021
imp 1022 7
+ 14 41
= 1024 21
= 13 326
imp 1026 7
all 1027
imp 1028 7
imp 1029 110
all 1030
all 1031
* 5 31
s 1033
= 728 1034
imp 1035 7
all 1036
imp 1037 7
* 2 1034
+ 1039 21
= 11 1040
imp 1041 7
all 1042
imp 1043 7
imp 1044 7
imp 1038 1045
imp 1046 7
imp 1047 7
imp 1032 1048
imp 1049 7
imp 1050 7
imp 71 1051
imp 1052 7
imp 1053 7
all 1054
imp 1055 7
imp 1056 7
all 1057
imp 1058 7
= 13 259
imp 1060 7
all 1061
imp 1062 7
imp 1063 110
all 1064
all 1065
s 712
* 1067 31
s 1068
= 219 1069
imp 1070 7
all 1071
imp 1072 7
* 2 1069
+ 1074 14
= 11 1075
imp 1076 7
all 1077
imp 1078 7
imp 1079 7
imp 1073 1080
imp 1081 7
imp 1082 7
imp 1066 1083
imp 1084 7
imp 1085 7
imp 71 1086
imp 1087 7
imp 1088 7
all 1089
imp 1090 7
imp 1091 7
all 1092
imp 1093 7
= 711 21
imp 1095 7
all 1096
imp 1097 7
imp 1098 288
+ 21 2
= 1100 116
imp 1101 7
all 1102
imp 1103 7
+ 4 0
= 1105 258
= 13 193
imp 1107 7
all 1108
imp 1109 7
imp 1110 110
all 1111
all 1112
s 566
* 1114 31
s 1115
= 115 1116
imp 1117 7
all 1118
imp 1119 7
* 2 1116
+ 1121 41
= 11 1122
imp 1123 7
all 1124
imp 1125 7
imp 1126 7
imp 1120 1127
imp 1128 7
imp 1129 7
imp 1113 1130
imp 1131 7
imp 1132 7
imp 71 1133
imp 1134 7
imp 1135 7
all 1136
imp 1137 7
imp 1138 7
all 1139
imp 1140 7
= 13 377
imp 1142 7
all 1143
imp 1144 7
imp 1145 110
all 1146
all 1147
* 250 31
s 1149
= 160 1150
imp 1151 7
all 1152
imp 1153 7
* 2 1150
+ 1155 34
= 11 1156
imp 1157 7
all 1158
imp 1159 7
imp 1160 7
imp 1154 1161
imp 1162 7
imp 1163 7
imp 1148 1164
imp 1165 7
imp 1166 7
imp 71 1167
imp 1168 7
imp 1169 7
all 1170
imp 1171 7
imp 1172 7
all 1173
imp 1174 7
* 51 14
= 1176 11
imp 1177 7
imp 439 1178
imp 1179 7
imp 1180 7
imp 1175 1181
imp 1182 7
imp 1183 7
imp 1141 1184
imp 1185 7
imp 1186 7
imp 1106 1187
imp 1188 7
imp 1189 7
all 1190
imp 1191 7
imp 1192 7
all 1193
imp 1194 7
imp 1195 7
all 1196
imp 1197 7
imp 1198 7
all 1199
imp 1200 7
imp 1104 1201
imp 1202 7
imp 1099 1203
imp 1204 7
+ 118 2
= 1206 21
imp 1207 7
all 1208
imp 1209 7
imp 1210 289
= 1100 117
imp 1212 7
all 1213
imp 1214 7
= 1105 259
s 193
= 13 1217
imp 1218 7
all 1219
imp 1220 7
imp 1221 110
all 1222
all 1223
s 1114
* 1225 31
s 1226
= 115 1227
imp 1228 7
all 1229
imp 1230 7
* 2 1227
+ 1232 41
= 11 1233
imp 1234 7
all 1235
imp 1236 7
imp 1237 7
imp 1231 1238
imp 1239 7
imp 1240 7
imp 1224 1241
imp 1242 7
imp 1243 7
imp 71 1244
imp 1245 7
imp 1246 7
all 1247
imp 1248 7
imp 1249 7
all 1250
imp 1251 7
* 51 41
= 1253 11
imp 1254 7
imp 439 1255
imp 1256 7
imp 1257 7
imp 1175 1258
imp 1259 7
imp 1260 7
imp 1252 1261
imp 1262 7
imp 1263 7
imp 1216 1264
imp 1265 7
imp 1266 7
all 1267
imp 1268 7
imp 1269 7
all 1270
imp 1271 7
imp 1272 7
all 1273
imp 1274 7
imp 1275 7
all 1276
imp 1277 7
imp 1215 1278
imp 1279 7
imp 1211 1280
imp 1281 7
= 219 1116
imp 1283 7
all 1284
imp 1285 7
+ 1121 14
= 11 1287
imp 1288 7
all 1289
imp 1290 7
imp 1291 7
imp 1286 1292
imp 1293 7
imp 1294 7
imp 1113 1295
imp 1296 7
imp 1297 7
imp 71 1298
imp 1299 7
imp 1300 7
all 1301
imp 1302 7
imp 1303 7
all 1304
imp 1305 7
= 13 378
imp 1307 7
all 1308
imp 1309 7
imp 1310 110
all 1311
all 1312
s 250
* 1314 31
s 1315
= 115 1316
imp 1317 7
all 1318
imp 1319 7
* 2 1316
+ 1321 41
= 11 1322
imp 1323 7
all 1324
imp 1325 7
imp 1326 7
imp 1320 1327
imp 1328 7
imp 1329 7
imp 1313 1330
imp 1331 7
imp 1332 7
imp 71 1333
imp 1334 7
imp 1335 7
all 1336
imp 1337 7
imp 1338 7
all 1339
imp 1340 7
s 702
+ 1342 2
= 1343 258
imp 1344 7
all 1345
imp 1346 7
imp 1347 319
+ 258 2
= 1349 702
imp 1350 7
all 1351
imp 1352 7
+ 566 0
= 1354 378
= 13 329
imp 1356 7
all 1357
imp 1358 7
imp 1359 110
all 1360
all 1361
s 898
s 1363
* 1364 31
s 1365
= 115 1366
imp 1367 7
all 1368
imp 1369 7
* 2 1366
+ 1371 41
= 11 1372
imp 1373 7
all 1374
imp 1375 7
imp 1376 7
imp 1370 1377
imp 1378 7
imp 1379 7
imp 1362 1380
imp 1381 7
imp 1382 7
imp 71 1383
imp 1384 7
imp 1385 7
all 1386
imp 1387 7
imp 1388 7
all 1389
imp 1390 7
= 13 220
imp 1392 7
all 1393
imp 1394 7
imp 1395 110
all 1396
all 1397
* 312 31
s 1399
= 160 1400
imp 1401 7
all 1402
imp 1403 7
* 2 1400
+ 1405 34
= 11 1406
imp 1407 7
all 1408
imp 1409 7
imp 1410 7
imp 1404 1411
imp 1412 7
imp 1413 7
imp 1398 1414
imp 1415 7
imp 1416 7
imp 71 1417
imp 1418 7
imp 1419 7
all 1420
imp 1421 7
imp 1422 7
all 1423
imp 1424 7
imp 1425 445
imp 1426 7
imp 1427 7
imp 1391 1428
imp 1429 7
imp 1430 7
imp 1355 1431
imp 1432 7
imp 1433 7
all 1434
imp 1435 7
imp 1436 7
all 1437
imp 1438 7
imp 1439 7
all 1440
imp 1441 7
imp 1442 7
all 1443
imp 1444 7
imp 1353 1445
imp 1446 7
imp 1348 1447
imp 1448 7
imp 1449 471
imp 1450 7
imp 1451 7
imp 311 1452
imp 1453 7
imp 1454 7
imp 1341 1455
imp 1456 7
imp 1457 7
imp 1306 1458
imp 1459 7
imp 1460 7
all 1461
imp 1462 7
imp 1463 7
all 1464
imp 1465 7
imp 1466 7
all 1467
imp 1468 7
imp 1469 7
all 1470
imp 1471 7
* 2 0
* 34 31
= 1473 1474
* 114 31
* 646 11
= 1476 1477
imp 1478 7
imp 1475 1479
imp 1480 7
imp 1481 7
imp 1472 1482
imp 1483 7
imp 1484 7
imp 1282 1485
imp 1486 7
imp 1487 7
imp 1205 1488
imp 1489 7
imp 1490 7
imp 1094 1491
imp 1492 7
imp 1493 7
imp 1059 1494
imp 1495 7
imp 1496 7
imp 1025 1497
imp 1498 7
imp 1499 7
all 1500
imp 1501 7
imp 1502 7
all 1503
imp 1504 7
imp 1505 7
all 1506
imp 1507 7
imp 1508 7
all 1509
imp 1510 7
imp 1511 7
all 1512
imp 1513 7
imp 1514 7
all 1515
imp 1516 7
imp 1023 1517
all 1518
all 1519
imp 1520 7
imp 1019 1521
imp 1522 7
imp 1523 7
imp 815 1524
imp 1525 7
imp 1526 7
imp 701 1527
imp 1528 7
s 55
s 1530
s 1531
= 3 1532
imp 1533 7
all 1534
imp 1535 7
imp 1536 641
all 1537
all 1538
all 1539
= 13 1532
imp 1541 7
all 1542
imp 1543 7
* 12 220
s 1545
= 33 1546
imp 1547 7
all 1548
imp 1549 7
* 2 1546
+ 1551 31
= 328 1552
imp 1553 7
all 1554
imp 1555 7
imp 1556 7
imp 1550 1557
imp 1558 7
imp 1544 110
all 1560
all 1561
s 1532
* 1563 31
s 1564
= 728 1565
imp 1566 7
all 1567
imp 1568 7
* 2 1565
+ 1570 21
= 11 1571
imp 1572 7
all 1573
imp 1574 7
imp 1575 7
imp 1569 1576
imp 1577 7
imp 1578 7
imp 1562 1579
imp 1580 7
imp 1581 7
imp 71 1582
imp 1583 7
imp 1584 7
all 1585
imp 1586 7
imp 1587 7
all 1588
imp 1589 7
= 0 52
imp 1591 288
= 146 34
imp 1593 7
all 1594
imp 1595 7
= 33 41
imp 1597 7
all 1598
imp 1599 7
* 34 0
+ 1601 2
= 1602 41
imp 1603 7
imp 1600 1604
imp 1605 7
imp 1606 7
all 1607
imp 1608 7
imp 1596 1609
imp 1610 7
imp 1592 1611
imp 1612 7
= 728 21
imp 1614 7
all 1615
imp 1616 7
imp 1617 289
= 1100 21
imp 1619 7
all 1620
imp 1621 7
= 1105 4
= 115 1150
imp 1624 7
all 1625
imp 1626 7
+ 1155 41
= 11 1628
imp 1629 7
all 1630
imp 1631 7
imp 1632 7
imp 1627 1633
imp 1634 7
imp 1635 7
imp 1148 1636
imp 1637 7
imp 1638 7
imp 71 1639
imp 1640 7
imp 1641 7
all 1642
imp 1643 7
imp 1644 7
all 1645
imp 1646 7
imp 1647 1261
imp 1648 7
imp 1649 7
imp 1623 1650
imp 1651 7
imp 1652 7
all 1653
imp 1654 7
imp 1655 7
all 1656
imp 1657 7
imp 1658 7
all 1659
imp 1660 7
imp 1661 7
all 1662
imp 1663 7
imp 1622 1664
imp 1665 7
imp 1618 1666
imp 1667 7
* 646 4
s 1669
= 33 1670
imp 1671 7
all 1672
imp 1673 7
* 2 1670
+ 1675 31
= 258 1676
imp 1677 7
all 1678
imp 1679 7
imp 1680 7
imp 1674 1681
imp 1682 7
* 11 31
* 1684 2
= 41 1685
imp 1686 7
imp 1683 1687
imp 1688 7
imp 1689 7
imp 1668 1690
imp 1691 7
imp 1692 7
imp 1613 1693
imp 1694 7
imp 1695 7
imp 1094 1696
imp 1697 7
imp 1698 7
imp 1590 1699
imp 1700 7
imp 1701 7
all 1702
imp 1703 7
imp 1704 7
all 1705
imp 1706 7
imp 1707 7
all 1708
imp 1709 7
imp 1710 7
all 1711
imp 1712 7
imp 1713 7
all 1714
imp 1715 7
imp 1559 1716
imp 1544 1717
all 1718
all 1719
* 12 200
s 1721
= 33 1722
imp 1723 7
all 1724
imp 1725 7
* 2 1722
+ 1727 31
= 898 1728
imp 1729 7
all 1730
imp 1731 7
imp 1732 7
imp 1726 1733
imp 1734 7
* 646 116
s 1736
= 33 1737
imp 1738 7
all 1739
imp 1740 7
* 2 1737
+ 1742 31
= 176 1743
imp 1744 7
all 1745
imp 1746 7
imp 1747 7
imp 1741 1748
imp 1749 7
imp 1750 1687
imp 1751 7
imp 1752 7
imp 1668 1753
imp 1754 7
imp 1755 7
imp 1613 1756
imp 1757 7
imp 1758 7
imp 1094 1759
imp 1760 7
imp 1761 7
imp 1590 1762
imp 1763 7
imp 1764 7
all 1765
imp 1766 7
imp 1767 7
all 1768
imp 1769 7
imp 1770 7
all 1771
imp 1772 7
imp 1773 7
all 1774
imp 1775 7
imp 1776 7
all 1777
imp 1778 7
imp 1735 1779
imp 1544 1780
all 1781
all 1782
s 210
+ 1784 2
= 1785 1565
imp 1786 7
all 1787
imp 1788 7
+ 1570 210
= 11 1790
imp 1791 7
all 1792
imp 1793 7
imp 1794 7
imp 1789 1795
imp 1796 7
imp 1797 7
imp 1562 1798
imp 1799 7
imp 1800 7
imp 71 1801
imp 1802 7
imp 1803 7
all 1804
imp 1805 7
imp 1806 7
all 1807
imp 1808 7
= 973 1532
imp 1810 7
all 1811
imp 1812 7
s 1476
= 160 1814
imp 1815 7
all 1816
imp 1817 7
* 2 1814
+ 1819 34
= 11 1820
imp 1821 7
all 1822
imp 1823 7
imp 1824 7
imp 1818 1825
imp 1826 7
= 33 14
imp 1828 7
all 1829
imp 1830 7
v n27
* 114 1832
s 1833
= 13 1834
imp 1835 7
all 1836
imp 1837 7
v n28
* 2 1834
+ 1840 11
= 1839 1841
imp 1842 7
all 1843
imp 1844 7
imp 1845 7
imp 1838 1846
imp 1847 7
+ 5 2
= 1849 41
imp 1850 7
all 1851
imp 1852 7
imp 1853 319
+ 41 2
= 1855 4
imp 1856 7
all 1857
imp 1858 7
+ 116 0
= 1860 249
= 13 898
imp 1862 7
all 1863
imp 1864 7
imp 1865 110
all 1866
all 1867
* 1217 31
s 1869
= 115 1870
imp 1871 7
all 1872
imp 1873 7
* 2 1870
+ 1875 41
= 11 1876
imp 1877 7
all 1878
imp 1879 7
imp 1880 7
imp 1874 1881
imp 1882 7
imp 1883 7
imp 1868 1884
imp 1885 7
imp 1886 7
imp 71 1887
imp 1888 7
imp 1889 7
all 1890
imp 1891 7
imp 1892 7
all 1893
imp 1894 7
= 13 249
imp 1896 7
all 1897
imp 1898 7
imp 1899 110
all 1900
all 1901
* 259 31
s 1903
= 160 1904
imp 1905 7
all 1906
imp 1907 7
* 2 1904
+ 1909 34
= 11 1910
imp 1911 7
all 1912
imp 1913 7
imp 1914 7
imp 1908 1915
imp 1916 7
imp 1917 7
imp 1902 1918
imp 1919 7
imp 1920 7
imp 71 1921
imp 1922 7
imp 1923 7
all 1924
imp 1925 7
imp 1926 7
all 1927
imp 1928 7
imp 1929 445
imp 1930 7
imp 1931 7
imp 1895 1932
imp 1933 7
imp 1934 7
imp 1861 1935
imp 1936 7
imp 1937 7
all 1938
imp 1939 7
imp 1940 7
all 1941
imp 1942 7
imp 1943 7
all 1944
imp 1945 7
imp 1946 7
all 1947
imp 1948 7
imp 1859 1949
imp 1950 7
imp 1854 1951
imp 1952 7
= 11 51
imp 1954 7
imp 1953 1955
imp 1956 7
imp 1957 7
imp 1848 1958
imp 1959 7
imp 1960 7
all 1961
imp 1962 7
imp 1963 7
all 1964
imp 1965 7
imp 1966 528
imp 1967 7
imp 1968 7
imp 192 1969
imp 1970 7
imp 1971 7
all 1972
imp 1973 7
imp 1974 7
all 1975
imp 1976 7
imp 1831 1977
all 1978
imp 1979 7
imp 1827 1980
imp 1981 7
imp 1982 7
imp 158 1983
imp 1984 7
imp 1985 7
all 1986
imp 1987 7
imp 1988 7
all 1989
imp 1990 7
= 3 1814
imp 1992 7
all 1993
imp 1994 7
+ 1819 0
= 11 1996
imp 1997 7
all 1998
imp 1999 7
imp 2000 7
imp 1995 2001
imp 2002 7
* 114 331
s 2004
= 13 2005
imp 2006 7
all 2007
imp 2008 7
v n26
* 2 2005
+ 2011 11
= 2010 2012
imp 2013 7
all 2014
imp 2015 7
imp 2016 7
imp 2009 2017
imp 2018 7
imp 2019 1958
imp 2020 7
imp 2021 7
all 2022
imp 2023 7
imp 2024 7
all 2025
imp 2026 7
imp 2027 528
imp 2028 7
imp 2029 7
imp 192 2030
imp 2031 7
imp 2032 7
all 2033
imp 2034 7
imp 2035 7
all 2036
imp 2037 7
imp 1831 2038
all 2039
imp 2040 7
imp 2003 2041
imp 2042 7
imp 2043 7
imp 158 2044
imp 2045 7
imp 2046 7
all 2047
imp 2048 7
imp 2049 7
all 2050
imp 2051 7
* 11 210
+ 2 2053
= 31 2054
imp 2052 2055
imp 1991 2056
imp 1813 2057
all 2058
all 2059
all 2060
imp 2061 7
imp 1809 2062
imp 2063 7
imp 2064 7
imp 1783 2065
imp 2066 7
imp 2067 7
imp 1720 2068
imp 2069 7
imp 2070 7
imp 1540 2071
imp 2072 7
imp 2073 7
all 2074
imp 2075 7
imp 2076 7
all 2077
imp 2078 7
imp 2079 7
all 2080
imp 2081 7
imp 2082 7
all 2083
imp 2084 7
* 54 249
s 2086
= 1849 2087
imp 2088 7
all 2089
imp 2090 7
* 2 2087
+ 2092 4
= 566 2093
imp 2094 7
all 2095
imp 2096 7
imp 2097 7
imp 2091 2098
imp 2099 7
+ 712 2
* 55 249
s 2102
= 2101 2103
imp 2104 7
all 2105
imp 2106 7
* 2 2103
+ 2108 176
= 566 2109
imp 2110 7
all 2111
imp 2112 7
imp 2113 7
imp 2107 2114
imp 2115 7
* 1530 249
s 2117
= 711 2118
imp 2119 7
all 2120
imp 2121 7
* 2 2118
+ 2123 116
= 566 2124
imp 2125 7
all 2126
imp 2127 7
imp 2128 7
imp 2122 2129
imp 2130 7
* 1531 249
s 2132
= 728 2133
imp 2134 7
all 2135
imp 2136 7
* 2 2133
+ 2138 21
= 566 2139
imp 2140 7
all 2141
imp 2142 7
imp 2143 7
imp 2137 2144
imp 2145 7
* 1532 249
s 2147
= 219 2148
imp 2149 7
all 2150
imp 2151 7
* 2 2148
+ 2153 14
= 566 2154
imp 2155 7
all 2156
imp 2157 7
imp 2158 7
imp 2152 2159
imp 2160 7
* 54 258
s 2162
= 115 2163
imp 2164 7
all 2165
imp 2166 7
* 2 2163
+ 2168 41
= 326 2169
imp 2170 7
all 2171
imp 2172 7
imp 2173 7
imp 2167 2174
imp 2175 7
* 55 258
s 2177
= 160 2178
imp 2179 7
all 2180
imp 2181 7
* 2 2178
+ 2183 34
= 326 2184
imp 2185 7
all 2186
imp 2187 7
imp 2188 7
imp 2182 2189
imp 2190 7
* 1530 258
s 2192
= 3 2193
imp 2194 7
all 2195
imp 2196 7
* 2 2193
+ 2198 0
= 326 2199
imp 2200 7
all 2201
imp 2202 7
imp 2203 7
imp 2197 2204
imp 2205 7
* 1531 258
s 2207
= 13 2208
imp 2209 7
all 2210
imp 2211 7
* 2 2208
+ 2213 11
= 326 2214
imp 2215 7
all 2216
imp 2217 7
imp 2218 7
imp 2212 2219
imp 2220 7
* 1532 258
s 2222
= 33 2223
imp 2224 7
all 2225
imp 2226 7
* 2 2223
+ 2228 31
= 326 2229
imp 2230 7
all 2231
imp 2232 7
imp 2233 7
imp 2227 2234
imp 2235 7
+ 34 566
= 176 2237
* 55 116
* 55 0
+ 2240 566
= 2239 2241
* 1563 21
* 1563 11
+ 2244 566
= 2243 2245
= 14 31
s 1563
s 2248
s 2249
s 2250
s 2251
s 2252
s 2253
s 2254
s 2255
s 2256
s 2257
s 2258
s 2259
s 2260
s 2261
s 2262
s 2263
s 2264
s 2265
s 2266
s 2267
s 2268
s 2269
s 2270
* 2271 41
+ 2272 566
* 2271 2
= 2273 2274
imp 2275 7
imp 2247 2276
imp 2277 7
imp 2278 7
imp 2246 2279
imp 2280 7
imp 2281 7
imp 2242 2282
imp 2283 7
imp 2284 7
imp 2238 2285
imp 2286 7
imp 2287 7
imp 2236 2288
imp 2289 7
imp 2290 7
imp 2221 2291
imp 2292 7
imp 2293 7
imp 2206 2294
imp 2295 7
imp 2296 7
imp 2191 2297
imp 2298 7
imp 2299 7
imp 2176 2300
imp 2301 7
imp 2302 7
imp 2161 2303
imp 2304 7
imp 2305 7
imp 2146 2306
imp 2307 7
imp 2308 7
imp 2131 2309
imp 2310 7
imp 2311 7
imp 2116 2312
imp 2313 7
imp 2314 7
imp 2100 2315
imp 2316 7
imp 2317 7
imp 2085 2318
imp 2319 7
imp 2320 7
all 2321
imp 2322 7
imp 2323 7
all 2324
imp 2325 7
imp 2326 7
all 2327
imp 2328 7
imp 2329 7
all 2330
imp 2331 7
imp 2332 7
all 2333
imp 2334 7
imp 2335 7
all 2336
imp 2337 7
imp 2338 7
all 2339
imp 2340 7
imp 2341 7
all 2342
imp 2343 7
imp 2344 7
all 2345
imp 2346 7
imp 2347 7
all 2348
imp 2349 7
imp 2350 7
all 2351
imp 2352 7
imp 2353 7
all 2354
imp 2355 7
imp 2356 7
all 2357
imp 2358 7
imp 2359 7
all 2360
imp 2361 7
imp 2362 7
all 2363
imp 2364 7
* 12 258
s 2366
= 33 2367
imp 2368 7
all 2369
imp 2370 7
* 2 2367
+ 2372 31
= 326 2373
imp 2374 7
all 2375
imp 2376 7
imp 2377 7
imp 2371 2378
imp 2379 7
* 159 200
s 2381
= 13 2382
imp 2383 7
all 2384
imp 2385 7
* 2 2382
+ 2387 11
= 898 2388
imp 2389 7
all 2390
imp 2391 7
imp 2392 7
imp 2386 2393
imp 2394 7
* 159 377
s 2396
= 33 2397
imp 2398 7
all 2399
imp 2400 7
* 2 2397
+ 2402 31
= 193 2403
imp 2404 7
all 2405
imp 2406 7
imp 2407 7
imp 2401 2408
imp 2409 7
+ 2 2
= 34 2411
imp 2412 7
all 2413
imp 2414 7
= 11 31
imp 2415 2416
imp 2415 7
imp 2418 805
imp 2419 7
imp 2417 2420
imp 2421 7
imp 2422 7
imp 2410 2423
imp 2424 7
imp 2425 7
imp 2395 2426
imp 2427 7
imp 2428 7
all 2429
imp 2430 7
imp 2431 7
all 2432
imp 2433 7
imp 2380 2434
imp 1544 2435
all 2436
all 2437
* 12 176
s 2439
= 33 2440
imp 2441 7
all 2442
imp 2443 7
* 2 2440
+ 2445 31
= 4 2446
imp 2447 7
all 2448
imp 2449 7
imp 2450 7
imp 2444 2451
imp 2452 7
= 13 2397
imp 2454 7
all 2455
imp 2456 7
+ 2402 11
= 193 2458
imp 2459 7
all 2460
imp 2461 7
imp 2462 7
imp 2457 2463
imp 2464 7
= 33 2382
imp 2466 7
all 2467
imp 2468 7
+ 2387 31
= 898 2470
imp 2471 7
all 2472
imp 2473 7
imp 2474 7
imp 2469 2475
imp 2476 7
imp 2477 2423
imp 2478 7
imp 2479 7
imp 2465 2480
imp 2481 7
imp 2482 7
all 2483
imp 2484 7
imp 2485 7
all 2486
imp 2487 7
imp 2453 2488
imp 1544 2489
all 2490
all 2491
* 54 176
s 2493
= 219 2494
imp 2495 7
all 2496
imp 2497 7
* 2 2494
+ 2499 14
= 4 2500
imp 2501 7
all 2502
imp 2503 7
imp 2504 7
imp 2498 2505
imp 2506 7
* 55 176
s 2508
= 115 2509
imp 2510 7
all 2511
imp 2512 7
* 2 2509
+ 2514 41
= 4 2515
imp 2516 7
all 2517
imp 2518 7
imp 2519 7
imp 2513 2520
imp 2521 7
* 1530 176
s 2523
= 160 2524
imp 2525 7
all 2526
imp 2527 7
* 2 2524
+ 2529 34
= 4 2530
imp 2531 7
all 2532
imp 2533 7
imp 2534 7
imp 2528 2535
imp 2536 7
* 54 21
s 2538
= 3 2539
imp 2540 7
all 2541
imp 2542 7
* 2 2539
+ 2544 0
= 116 2545
imp 2546 7
all 2547
imp 2548 7
imp 2549 7
imp 2543 2550
imp 2551 7
* 55 21
s 2553
= 13 2554
imp 2555 7
all 2556
imp 2557 7
* 2 2554
+ 2559 11
= 116 2560
imp 2561 7
all 2562
imp 2563 7
imp 2564 7
imp 2558 2565
imp 2566 7
* 1530 21
s 2568
= 33 2569
imp 2570 7
all 2571
imp 2572 7
* 2 2569
+ 2574 31
= 116 2575
imp 2576 7
all 2577
imp 2578 7
imp 2579 7
imp 2573 2580
imp 2581 7
+ 11 566
= 41 2583
* 55 34
+ 2585 566
* 55 31
= 2586 2587
* 1563 0
* 1563 2
+ 2590 566
= 2589 2591
imp 2592 7
imp 2588 2593
imp 2594 7
imp 2595 7
imp 2584 2596
imp 2597 7
imp 2598 7
imp 2582 2599
imp 2600 7
imp 2601 7
imp 2567 2602
imp 2603 7
imp 2604 7
imp 2552 2605
imp 2606 7
imp 2607 7
imp 2537 2608
imp 2609 7
imp 2610 7
imp 2522 2611
imp 2612 7
imp 2613 7
imp 2507 2614
imp 2615 7
imp 2616 7
imp 2492 2617
imp 2618 7
imp 2619 7
imp 2438 2620
imp 2621 7
imp 2622 7
imp 2085 2623
imp 2624 7
imp 2625 7
all 2626
imp 2627 7
imp 2628 7
all 2629
imp 2630 7
imp 2631 7
all 2632
imp 2633 7
imp 2634 7
all 2635
imp 2636 7
imp 2637 7
all 2638
imp 2639 7
imp 2640 7
all 2641
imp 2642 7
imp 2643 7
all 2644
imp 2645 7
imp 2646 7
all 2647
imp 2648 7
imp 2649 7
all 2650
imp 2651 7
imp 2652 7
all 2653
imp 2654 7
imp 2655 7
all 2656
imp 2657 7
imp 2658 7
all 2659
imp 2660 7
imp 2661 7
all 2662
imp 2663 7
imp 2664 7
all 2665
imp 2666 7
imp 2667 7
all 2668
imp 2669 7
imp 2670 7
imp 2365 2671
imp 2672 7
imp 2673 7
imp 1529 2674
imp 2675 7
imp 2670 2676
imp 2365 2677
imp 1529 2678"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n10
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n2
s 11
+ 12 2
v n6
* 1 14
s 15
= 13 16
imp 17 7
all 18
imp 19 7
v n7
* 2 16
+ 22 11
= 21 23
imp 24 7
all 25
imp 26 7
imp 27 7
imp 20 28
imp 29 7
v n1
s 31
+ 32 2
v n4
* 1 34
s 35
= 33 36
imp 37 7
all 38
imp 39 7
v n5
* 2 36
+ 42 31
= 41 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 40 48
imp 49 7
* 31 2
z
= 51 52
s 52
s 54
+ 55 2
* 54 31
s 57
= 56 58
imp 59 7
all 60
imp 61 7
* 2 58
+ 63 54
= 11 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
= 13 5
imp 72 7
all 73
imp 74 7
* 12 0
s 76
= 33 77
imp 78 7
all 79
imp 80 7
* 2 77
+ 82 31
= 34 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 81 88
imp 89 7
* 12 31
s 91
+ 92 2
s 12
* 94 0
s 95
= 93 96
imp 97 7
all 98
imp 99 7
* 2 96
+ 101 91
= 34 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 100 107
imp 108 7
imp 90 109
imp 75 110
all 111
all 112
s 41
+ 114 2
v n8
s 116
s 117
* 118 31
s 119
= 115 120
imp 121 7
all 122
imp 123 7
* 2 120
+ 125 41
= 11 126
imp 127 7
all 128
imp 129 7
imp 130 7
imp 124 131
imp 132 7
imp 133 7
imp 113 134
imp 135 7
imp 136 7
imp 71 137
imp 138 7
imp 139 7
all 140
imp 141 7
imp 142 7
all 143
imp 144 7
+ 54 2
= 146 58
imp 147 7
all 148
imp 149 7
+ 63 52
= 11 151
imp 152 7
all 153
imp 154 7
imp 155 7
imp 150 156
imp 157 7
s 34
+ 159 2
* 117 31
s 161
= 160 162
imp 163 7
all 164
imp 165 7
* 2 162
+ 167 34
= 11 168
imp 169 7
all 170
imp 171 7
imp 172 7
imp 166 173
imp 174 7
v n9
= 33 176
imp 177 7
all 178
imp 179 7
= 13 36
imp 181 7
all 182
imp 183 7
+ 42 11
= 41 185
imp 186 7
all 187
imp 188 7
imp 189 7
imp 184 190
imp 191 7
v n16
* 114 193
s 194
= 13 195
imp 196 7
all 197
imp 198 7
v n17
* 2 195
+ 201 11
= 200 202
imp 203 7
all 204
imp 205 7
imp 206 7
imp 199 207
imp 208 7
v n21
= 13 210
imp 211 7
all 212
imp 213 7
imp 214 110
all 215
all 216
s 14
+ 218 2
v n19
s 220
* 221 31
s 222
= 219 223
imp 224 7
all 225
imp 226 7
* 2 223
+ 228 14
= 11 229
imp 230 7
all 231
imp 232 7
imp 233 7
imp 227 234
imp 235 7
imp 236 7
imp 217 237
imp 238 7
imp 239 7
imp 71 240
imp 241 7
imp 242 7
all 243
imp 244 7
imp 245 7
all 246
imp 247 7
v n13
s 249
= 13 250
imp 251 7
all 252
imp 253 7
imp 254 110
all 255
all 256
v n11
s 258
s 259
* 260 31
s 261
= 115 262
imp 263 7
all 264
imp 265 7
* 2 262
+ 267 41
= 11 268
imp 269 7
all 270
imp 271 7
imp 272 7
imp 266 273
imp 274 7
imp 275 7
imp 257 276
imp 277 7
imp 278 7
imp 71 279
imp 280 7
imp 281 7
all 282
imp 283 7
imp 284 7
all 285
imp 286 7
= 11 52
= 31 52
imp 288 289
= 146 0
imp 291 7
all 292
imp 293 7
= 33 34
imp 295 7
all 296
imp 297 7
* 0 11
+ 299 2
= 300 34
imp 301 7
imp 298 302
imp 303 7
imp 304 7
all 305
imp 306 7
imp 294 307
imp 308 7
imp 290 309
imp 310 7
s 200
s 312
+ 313 2
= 314 176
imp 315 7
all 316
imp 317 7
= 2 52
imp 318 319
+ 176 2
= 321 312
imp 322 7
all 323
imp 324 7
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 13 332
imp 333 7
all 334
imp 335 7
imp 336 110
all 337
all 338
v n23
s 340
s 341
* 342 31
s 343
= 115 344
imp 345 7
all 346
imp 347 7
* 2 344
+ 349 41
= 11 350
imp 351 7
all 352
imp 353 7
imp 354 7
imp 348 355
imp 356 7
imp 357 7
imp 339 358
imp 359 7
imp 360 7
imp 71 361
imp 362 7
imp 363 7
all 364
imp 365 7
imp 366 7
all 367
imp 368 7
= 13 200
imp 370 7
all 371
imp 372 7
imp 373 110
all 374
all 375
v n15
s 377
* 378 31
s 379
= 160 380
imp 381 7
all 382
imp 383 7
* 2 380
+ 385 34
= 11 386
imp 387 7
all 388
imp 389 7
imp 390 7
imp 384 391
imp 392 7
imp 393 7
imp 376 394
imp 395 7
imp 396 7
imp 71 397
imp 398 7
imp 399 7
all 400
imp 401 7
imp 402 7
all 403
imp 404 7
= 13 116
imp 406 7
all 407
imp 408 7
imp 409 110
all 410
all 411
* 218 31
s 413
= 3 414
imp 415 7
all 416
imp 417 7
* 2 414
+ 419 0
= 11 420
imp 421 7
all 422
imp 423 7
imp 424 7
imp 418 425
imp 426 7
imp 427 7
imp 412 428
imp 429 7
imp 430 7
imp 71 431
imp 432 7
imp 433 7
all 434
imp 435 7
imp 436 7
all 437
imp 438 7
* 51 34
= 440 11
imp 441 7
imp 439 442
imp 443 7
imp 444 7
imp 405 445
imp 446 7
imp 447 7
imp 369 448
imp 449 7
imp 450 7
imp 330 451
imp 452 7
imp 453 7
all 454
imp 455 7
imp 456 7
all 457
imp 458 7
imp 459 7
all 460
imp 461 7
imp 462 7
all 463
imp 464 7
imp 325 465
imp 466 7
imp 320 467
imp 468 7
= 34 51
imp 470 7
imp 469 471
imp 472 7
imp 473 7
imp 311 474
imp 475 7
imp 476 7
imp 287 477
imp 478 7
imp 479 7
imp 248 480
imp 481 7
imp 482 7
all 483
imp 484 7
imp 485 7
all 486
imp 487 7
imp 488 7
all 489
imp 490 7
imp 491 7
all 492
imp 493 7
* 2 31
= 11 495
imp 496 7
imp 494 497
imp 498 7
imp 499 7
imp 209 500
imp 501 7
imp 502 7
all 503
imp 504 7
imp 505 7
all 506
imp 507 7
+ 11 31
s 509
+ 510 2
s 1
* 512 34
s 513
= 511 514
imp 515 7
all 516
imp 517 7
* 2 514
+ 519 509
= 41 520
imp 521 7
all 522
imp 523 7
imp 524 7
imp 518 525
imp 526 7
imp 527 7
imp 508 528
imp 529 7
imp 530 7
imp 192 531
imp 532 7
imp 533 7
all 534
imp 535 7
imp 536 7
all 537
imp 538 7
imp 180 539
all 540
imp 541 7
imp 175 542
imp 543 7
imp 544 7
imp 158 545
imp 546 7
imp 547 7
all 548
imp 549 7
imp 550 7
all 551
imp 552 7
= 3 162
imp 554 7
all 555
imp 556 7
+ 167 0
= 11 558
imp 559 7
all 560
imp 561 7
imp 562 7
imp 557 563
imp 564 7
v n14
* 114 566
s 567
= 13 568
imp 569 7
all 570
imp 571 7
* 2 568
+ 573 11
= 377 574
imp 575 7
all 576
imp 577 7
imp 578 7
imp 572 579
imp 580 7
imp 581 500
imp 582 7
imp 583 7
all 584
imp 585 7
imp 586 7
all 587
imp 588 7
imp 589 528
imp 590 7
imp 591 7
imp 192 592
imp 593 7
imp 594 7
all 595
imp 596 7
imp 597 7
all 598
imp 599 7
imp 180 600
all 601
imp 602 7
imp 565 603
imp 604 7
imp 605 7
imp 158 606
imp 607 7
imp 608 7
all 609
imp 610 7
imp 611 7
all 612
imp 613 7
+ 34 31
+ 11 2
+ 0 616
= 615 617
imp 618 7
imp 614 619
imp 620 7
imp 621 7
imp 553 622
imp 623 7
imp 624 7
imp 145 625
imp 626 7
imp 627 7
all 628
imp 629 7
imp 630 7
all 631
imp 632 7
imp 633 7
all 634
imp 635 7
imp 636 7
imp 53 637
imp 638 7
imp 50 639
imp 30 640
imp 10 641
all 642
all 643
all 644
s 21
* 646 0
s 647
= 219 648
imp 649 7
all 650
imp 651 7
* 2 648
+ 653 14
= 34 654
imp 655 7
all 656
imp 657 7
imp 658 7
imp 652 659
imp 660 7
* 646 31
s 662
= 115 663
imp 664 7
all 665
imp 666 7
* 2 663
+ 668 41
= 11 669
imp 670 7
all 671
imp 672 7
imp 673 7
imp 667 674
imp 675 7
imp 676 7
imp 661 677
imp 678 7
imp 679 7
imp 645 680
imp 681 7
imp 682 7
all 683
imp 684 7
imp 685 7
all 686
imp 687 7
imp 688 7
all 689
imp 690 7
imp 691 7
all 692
imp 693 7
imp 694 7
all 695
imp 696 7
imp 697 7
all 698
imp 699 7
all 700
s 326
= 3 702
imp 703 7
all 704
imp 705 7
imp 706 641
all 707
all 708
all 709
+ 117 2
s 176
* 712 0
s 713
= 711 714
imp 715 7
all 716
imp 717 7
* 2 714
+ 719 116
= 34 720
imp 721 7
all 722
imp 723 7
imp 724 7
imp 718 725
imp 726 7
+ 646 2
* 712 31
s 729
= 728 730
imp 731 7
all 732
imp 733 7
* 2 730
+ 735 21
= 11 736
imp 737 7
all 738
imp 739 7
imp 740 7
imp 734 741
imp 742 7
imp 743 7
imp 727 744
imp 745 7
imp 746 7
imp 710 747
imp 748 7
imp 749 7
all 750
imp 751 7
imp 752 7
all 753
imp 754 7
imp 755 7
all 756
imp 757 7
imp 758 7
all 759
imp 760 7
= 219 714
imp 762 7
all 763
imp 764 7
+ 719 14
= 34 766
imp 767 7
all 768
imp 769 7
imp 770 7
imp 765 771
imp 772 7
= 115 730
imp 774 7
all 775
imp 776 7
+ 735 41
= 11 778
imp 779 7
all 780
imp 781 7
imp 782 7
imp 777 783
imp 784 7
imp 785 7
imp 773 786
imp 787 7
imp 788 7
imp 710 789
imp 790 7
imp 791 7
all 792
imp 793 7
imp 794 7
all 795
imp 796 7
imp 797 7
all 798
imp 799 7
imp 800 7
all 801
imp 802 7
= 0 31
= 11 2
imp 805 7
imp 804 806
imp 807 7
imp 803 808
imp 761 809
all 810
all 811
all 812
all 813
all 814
= 3 646
imp 816 7
all 817
imp 818 7
* 1 4
s 820
= 13 821
imp 822 7
all 823
imp 824 7
* 2 821
+ 826 11
= 258 827
imp 828 7
all 829
imp 830 7
imp 831 7
imp 825 832
imp 833 7
* 1 116
s 835
= 33 836
imp 837 7
all 838
imp 839 7
* 2 836
+ 841 31
= 176 842
imp 843 7
all 844
imp 845 7
imp 846 7
imp 840 847
imp 848 7
* 114 328
s 850
= 13 851
imp 852 7
all 853
imp 854 7
* 2 851
+ 856 11
= 210 857
imp 858 7
all 859
imp 860 7
imp 861 7
imp 855 862
imp 863 7
imp 864 500
imp 865 7
imp 866 7
all 867
imp 868 7
imp 869 7
all 870
imp 871 7
imp 872 528
imp 873 7
imp 874 7
imp 192 875
imp 876 7
imp 877 7
all 878
imp 879 7
imp 880 7
all 881
imp 882 7
imp 180 883
all 884
imp 885 7
imp 175 886
imp 887 7
imp 888 7
imp 158 889
imp 890 7
imp 891 7
all 892
imp 893 7
imp 894 7
all 895
imp 896 7
v n18
* 114 898
s 899
= 13 900
imp 901 7
all 902
imp 903 7
* 2 900
+ 905 11
= 220 906
imp 907 7
all 908
imp 909 7
imp 910 7
imp 904 911
imp 912 7
imp 913 500
imp 914 7
imp 915 7
all 916
imp 917 7
imp 918 7
all 919
imp 920 7
imp 921 528
imp 922 7
imp 923 7
imp 192 924
imp 925 7
imp 926 7
all 927
imp 928 7
imp 929 7
all 930
imp 931 7
imp 180 932
all 933
imp 934 7
imp 565 935
imp 936 7
imp 937 7
imp 158 938
imp 939 7
imp 940 7
all 941
imp 942 7
imp 943 7
all 944
imp 945 7
imp 946 619
imp 947 7
imp 948 7
imp 897 949
imp 950 7
imp 951 7
imp 145 952
imp 953 7
imp 954 7
all 955
imp 956 7
imp 957 7
all 958
imp 959 7
imp 960 7
all 961
imp 962 7
imp 963 7
imp 53 964
imp 965 7
imp 849 966
imp 834 967
imp 819 968
all 969
all 970
all 971
+ 0 2
= 973 34
imp 974 7
all 975
imp 976 7
* 1 21
s 978
= 13 979
imp 980 7
all 981
imp 982 7
* 2 979
+ 984 11
= 116 985
imp 986 7
all 987
imp 988 7
imp 989 7
imp 983 990
imp 991 7
* 1 41
s 993
= 33 994
imp 995 7
all 996
imp 997 7
* 2 994
+ 999 31
= 14 1000
imp 1001 7
all 1002
imp 1003 7
imp 1004 7
imp 998 1005
imp 1006 7
imp 1007 694
imp 992 1008
imp 977 1009
imp 972 1010
all 1011
all 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
= 33 11
imp 1020 7
all 1021
imp 1022 7
+ 14 41
= 1024 21
= 13 326
imp 1026 7
all 1027
imp 1028 7
imp 1029 110
all 1030
all 1031
* 5 31
s 1033
= 728 1034
imp 1035 7
all 1036
imp 1037 7
* 2 1034
+ 1039 21
= 11 1040
imp 1041 7
all 1042
imp 1043 7
imp 1044 7
imp 1038 1045
imp 1046 7
imp 1047 7
imp 1032 1048
imp 1049 7
imp 1050 7
imp 71 1051
imp 1052 7
imp 1053 7
all 1054
imp 1055 7
imp 1056 7
all 1057
imp 1058 7
= 13 259
imp 1060 7
all 1061
imp 1062 7
imp 1063 110
all 1064
all 1065
s 712
* 1067 31
s 1068
= 219 1069
imp 1070 7
all 1071
imp 1072 7
* 2 1069
+ 1074 14
= 11 1075
imp 1076 7
all 1077
imp 1078 7
imp 1079 7
imp 1073 1080
imp 1081 7
imp 1082 7
imp 1066 1083
imp 1084 7
imp 1085 7
imp 71 1086
imp 1087 7
imp 1088 7
all 1089
imp 1090 7
imp 1091 7
all 1092
imp 1093 7
= 711 21
imp 1095 7
all 1096
imp 1097 7
imp 1098 288
+ 21 2
= 1100 116
imp 1101 7
all 1102
imp 1103 7
+ 4 0
= 1105 258
= 13 193
imp 1107 7
all 1108
imp 1109 7
imp 1110 110
all 1111
all 1112
s 566
* 1114 31
s 1115
= 115 1116
imp 1117 7
all 1118
imp 1119 7
* 2 1116
+ 1121 41
= 11 1122
imp 1123 7
all 1124
imp 1125 7
imp 1126 7
imp 1120 1127
imp 1128 7
imp 1129 7
imp 1113 1130
imp 1131 7
imp 1132 7
imp 71 1133
imp 1134 7
imp 1135 7
all 1136
imp 1137 7
imp 1138 7
all 1139
imp 1140 7
= 13 377
imp 1142 7
all 1143
imp 1144 7
imp 1145 110
all 1146
all 1147
* 250 31
s 1149
= 160 1150
imp 1151 7
all 1152
imp 1153 7
* 2 1150
+ 1155 34
= 11 1156
imp 1157 7
all 1158
imp 1159 7
imp 1160 7
imp 1154 1161
imp 1162 7
imp 1163 7
imp 1148 1164
imp 1165 7
imp 1166 7
imp 71 1167
imp 1168 7
imp 1169 7
all 1170
imp 1171 7
imp 1172 7
all 1173
imp 1174 7
* 51 14
= 1176 11
imp 1177 7
imp 439 1178
imp 1179 7
imp 1180 7
imp 1175 1181
imp 1182 7
imp 1183 7
imp 1141 1184
imp 1185 7
imp 1186 7
imp 1106 1187
imp 1188 7
imp 1189 7
all 1190
imp 1191 7
imp 1192 7
all 1193
imp 1194 7
imp 1195 7
all 1196
imp 1197 7
imp 1198 7
all 1199
imp 1200 7
imp 1104 1201
imp 1202 7
imp 1099 1203
imp 1204 7
+ 118 2
= 1206 21
imp 1207 7
all 1208
imp 1209 7
imp 1210 289
= 1100 117
imp 1212 7
all 1213
imp 1214 7
= 1105 259
s 193
= 13 1217
imp 1218 7
all 1219
imp 1220 7
imp 1221 110
all 1222
all 1223
s 1114
* 1225 31
s 1226
= 115 1227
imp 1228 7
all 1229
imp 1230 7
* 2 1227
+ 1232 41
= 11 1233
imp 1234 7
all 1235
imp 1236 7
imp 1237 7
imp 1231 1238
imp 1239 7
imp 1240 7
imp 1224 1241
imp 1242 7
imp 1243 7
imp 71 1244
imp 1245 7
imp 1246 7
all 1247
imp 1248 7
imp 1249 7
all 1250
imp 1251 7
* 51 41
= 1253 11
imp 1254 7
imp 439 1255
imp 1256 7
imp 1257 7
imp 1175 1258
imp 1259 7
imp 1260 7
imp 1252 1261
imp 1262 7
imp 1263 7
imp 1216 1264
imp 1265 7
imp 1266 7
all 1267
imp 1268 7
imp 1269 7
all 1270
imp 1271 7
imp 1272 7
all 1273
imp 1274 7
imp 1275 7
all 1276
imp 1277 7
imp 1215 1278
imp 1279 7
imp 1211 1280
imp 1281 7
= 219 1116
imp 1283 7
all 1284
imp 1285 7
+ 1121 14
= 11 1287
imp 1288 7
all 1289
imp 1290 7
imp 1291 7
imp 1286 1292
imp 1293 7
imp 1294 7
imp 1113 1295
imp 1296 7
imp 1297 7
imp 71 1298
imp 1299 7
imp 1300 7
all 1301
imp 1302 7
imp 1303 7
all 1304
imp 1305 7
= 13 378
imp 1307 7
all 1308
imp 1309 7
imp 1310 110
all 1311
all 1312
s 250
* 1314 31
s 1315
= 115 1316
imp 1317 7
all 1318
imp 1319 7
* 2 1316
+ 1321 41
= 11 1322
imp 1323 7
all 1324
imp 1325 7
imp 1326 7
imp 1320 1327
imp 1328 7
imp 1329 7
imp 1313 1330
imp 1331 7
imp 1332 7
imp 71 1333
imp 1334 7
imp 1335 7
all 1336
imp 1337 7
imp 1338 7
all 1339
imp 1340 7
s 702
+ 1342 2
= 1343 258
imp 1344 7
all 1345
imp 1346 7
imp 1347 319
+ 258 2
= 1349 702
imp 1350 7
all 1351
imp 1352 7
+ 566 0
= 1354 378
= 13 329
imp 1356 7
all 1357
imp 1358 7
imp 1359 110
all 1360
all 1361
s 898
s 1363
* 1364 31
s 1365
= 115 1366
imp 1367 7
all 1368
imp 1369 7
* 2 1366
+ 1371 41
= 11 1372
imp 1373 7
all 1374
imp 1375 7
imp 1376 7
imp 1370 1377
imp 1378 7
imp 1379 7
imp 1362 1380
imp 1381 7
imp 1382 7
imp 71 1383
imp 1384 7
imp 1385 7
all 1386
imp 1387 7
imp 1388 7
all 1389
imp 1390 7
= 13 220
imp 1392 7
all 1393
imp 1394 7
imp 1395 110
all 1396
all 1397
* 312 31
s 1399
= 160 1400
imp 1401 7
all 1402
imp 1403 7
* 2 1400
+ 1405 34
= 11 1406
imp 1407 7
all 1408
imp 1409 7
imp 1410 7
imp 1404 1411
imp 1412 7
imp 1413 7
imp 1398 1414
imp 1415 7
imp 1416 7
imp 71 1417
imp 1418 7
imp 1419 7
all 1420
imp 1421 7
imp 1422 7
all 1423
imp 1424 7
imp 1425 445
imp 1426 7
imp 1427 7
imp 1391 1428
imp 1429 7
imp 1430 7
imp 1355 1431
imp 1432 7
imp 1433 7
all 1434
imp 1435 7
imp 1436 7
all 1437
imp 1438 7
imp 1439 7
all 1440
imp 1441 7
imp 1442 7
all 1443
imp 1444 7
imp 1353 1445
imp 1446 7
imp 1348 1447
imp 1448 7
imp 1449 471
imp 1450 7
imp 1451 7
imp 311 1452
imp 1453 7
imp 1454 7
imp 1341 1455
imp 1456 7
imp 1457 7
imp 1306 1458
imp 1459 7
imp 1460 7
all 1461
imp 1462 7
imp 1463 7
all 1464
imp 1465 7
imp 1466 7
all 1467
imp 1468 7
imp 1469 7
all 1470
imp 1471 7
* 2 0
* 34 31
= 1473 1474
* 114 31
* 646 11
= 1476 1477
imp 1478 7
imp 1475 1479
imp 1480 7
imp 1481 7
imp 1472 1482
imp 1483 7
imp 1484 7
imp 1282 1485
imp 1486 7
imp 1487 7
imp 1205 1488
imp 1489 7
imp 1490 7
imp 1094 1491
imp 1492 7
imp 1493 7
imp 1059 1494
imp 1495 7
imp 1496 7
imp 1025 1497
imp 1498 7
imp 1499 7
all 1500
imp 1501 7
imp 1502 7
all 1503
imp 1504 7
imp 1505 7
all 1506
imp 1507 7
imp 1508 7
all 1509
imp 1510 7
imp 1511 7
all 1512
imp 1513 7
imp 1514 7
all 1515
imp 1516 7
imp 1023 1517
all 1518
all 1519
imp 1520 7
imp 1019 1521
imp 1522 7
imp 1523 7
imp 815 1524
imp 1525 7
imp 1526 7
imp 701 1527
imp 1528 7
imp 1529 1529
s 55
s 1531
s 1532
= 3 1533
imp 1534 7
all 1535
imp 1536 7
imp 1537 641
all 1538
all 1539
all 1540
= 13 1533
imp 1542 7
all 1543
imp 1544 7
* 12 220
s 1546
= 33 1547
imp 1548 7
all 1549
imp 1550 7
* 2 1547
+ 1552 31
= 328 1553
imp 1554 7
all 1555
imp 1556 7
imp 1557 7
imp 1551 1558
imp 1559 7
imp 1545 110
all 1561
all 1562
s 1533
* 1564 31
s 1565
= 728 1566
imp 1567 7
all 1568
imp 1569 7
* 2 1566
+ 1571 21
= 11 1572
imp 1573 7
all 1574
imp 1575 7
imp 1576 7
imp 1570 1577
imp 1578 7
imp 1579 7
imp 1563 1580
imp 1581 7
imp 1582 7
imp 71 1583
imp 1584 7
imp 1585 7
all 1586
imp 1587 7
imp 1588 7
all 1589
imp 1590 7
= 0 52
imp 1592 288
= 146 34
imp 1594 7
all 1595
imp 1596 7
= 33 41
imp 1598 7
all 1599
imp 1600 7
* 34 0
+ 1602 2
= 1603 41
imp 1604 7
imp 1601 1605
imp 1606 7
imp 1607 7
all 1608
imp 1609 7
imp 1597 1610
imp 1611 7
imp 1593 1612
imp 1613 7
= 728 21
imp 1615 7
all 1616
imp 1617 7
imp 1618 289
= 1100 21
imp 1620 7
all 1621
imp 1622 7
= 1105 4
= 115 1150
imp 1625 7
all 1626
imp 1627 7
+ 1155 41
= 11 1629
imp 1630 7
all 1631
imp 1632 7
imp 1633 7
imp 1628 1634
imp 1635 7
imp 1636 7
imp 1148 1637
imp 1638 7
imp 1639 7
imp 71 1640
imp 1641 7
imp 1642 7
all 1643
imp 1644 7
imp 1645 7
all 1646
imp 1647 7
imp 1648 1261
imp 1649 7
imp 1650 7
imp 1624 1651
imp 1652 7
imp 1653 7
all 1654
imp 1655 7
imp 1656 7
all 1657
imp 1658 7
imp 1659 7
all 1660
imp 1661 7
imp 1662 7
all 1663
imp 1664 7
imp 1623 1665
imp 1666 7
imp 1619 1667
imp 1668 7
* 646 4
s 1670
= 33 1671
imp 1672 7
all 1673
imp 1674 7
* 2 1671
+ 1676 31
= 258 1677
imp 1678 7
all 1679
imp 1680 7
imp 1681 7
imp 1675 1682
imp 1683 7
* 11 31
* 1685 2
= 41 1686
imp 1687 7
imp 1684 1688
imp 1689 7
imp 1690 7
imp 1669 1691
imp 1692 7
imp 1693 7
imp 1614 1694
imp 1695 7
imp 1696 7
imp 1094 1697
imp 1698 7
imp 1699 7
imp 1591 1700
imp 1701 7
imp 1702 7
all 1703
imp 1704 7
imp 1705 7
all 1706
imp 1707 7
imp 1708 7
all 1709
imp 1710 7
imp 1711 7
all 1712
imp 1713 7
imp 1714 7
all 1715
imp 1716 7
imp 1560 1717
imp 1545 1718
all 1719
all 1720
* 12 200
s 1722
= 33 1723
imp 1724 7
all 1725
imp 1726 7
* 2 1723
+ 1728 31
= 898 1729
imp 1730 7
all 1731
imp 1732 7
imp 1733 7
imp 1727 1734
imp 1735 7
* 646 116
s 1737
= 33 1738
imp 1739 7
all 1740
imp 1741 7
* 2 1738
+ 1743 31
= 176 1744
imp 1745 7
all 1746
imp 1747 7
imp 1748 7
imp 1742 1749
imp 1750 7
imp 1751 1688
imp 1752 7
imp 1753 7
imp 1669 1754
imp 1755 7
imp 1756 7
imp 1614 1757
imp 1758 7
imp 1759 7
imp 1094 1760
imp 1761 7
imp 1762 7
imp 1591 1763
imp 1764 7
imp 1765 7
all 1766
imp 1767 7
imp 1768 7
all 1769
imp 1770 7
imp 1771 7
all 1772
imp 1773 7
imp 1774 7
all 1775
imp 1776 7
imp 1777 7
all 1778
imp 1779 7
imp 1736 1780
imp 1545 1781
all 1782
all 1783
s 210
+ 1785 2
= 1786 1566
imp 1787 7
all 1788
imp 1789 7
+ 1571 210
= 11 1791
imp 1792 7
all 1793
imp 1794 7
imp 1795 7
imp 1790 1796
imp 1797 7
imp 1798 7
imp 1563 1799
imp 1800 7
imp 1801 7
imp 71 1802
imp 1803 7
imp 1804 7
all 1805
imp 1806 7
imp 1807 7
all 1808
imp 1809 7
= 973 1533
imp 1811 7
all 1812
imp 1813 7
s 1476
= 160 1815
imp 1816 7
all 1817
imp 1818 7
* 2 1815
+ 1820 34
= 11 1821
imp 1822 7
all 1823
imp 1824 7
imp 1825 7
imp 1819 1826
imp 1827 7
= 33 14
imp 1829 7
all 1830
imp 1831 7
v n27
* 114 1833
s 1834
= 13 1835
imp 1836 7
all 1837
imp 1838 7
v n28
* 2 1835
+ 1841 11
= 1840 1842
imp 1843 7
all 1844
imp 1845 7
imp 1846 7
imp 1839 1847
imp 1848 7
+ 5 2
= 1850 41
imp 1851 7
all 1852
imp 1853 7
imp 1854 319
+ 41 2
= 1856 4
imp 1857 7
all 1858
imp 1859 7
+ 116 0
= 1861 249
= 13 898
imp 1863 7
all 1864
imp 1865 7
imp 1866 110
all 1867
all 1868
* 1217 31
s 1870
= 115 1871
imp 1872 7
all 1873
imp 1874 7
* 2 1871
+ 1876 41
= 11 1877
imp 1878 7
all 1879
imp 1880 7
imp 1881 7
imp 1875 1882
imp 1883 7
imp 1884 7
imp 1869 1885
imp 1886 7
imp 1887 7
imp 71 1888
imp 1889 7
imp 1890 7
all 1891
imp 1892 7
imp 1893 7
all 1894
imp 1895 7
= 13 249
imp 1897 7
all 1898
imp 1899 7
imp 1900 110
all 1901
all 1902
* 259 31
s 1904
= 160 1905
imp 1906 7
all 1907
imp 1908 7
* 2 1905
+ 1910 34
= 11 1911
imp 1912 7
all 1913
imp 1914 7
imp 1915 7
imp 1909 1916
imp 1917 7
imp 1918 7
imp 1903 1919
imp 1920 7
imp 1921 7
imp 71 1922
imp 1923 7
imp 1924 7
all 1925
imp 1926 7
imp 1927 7
all 1928
imp 1929 7
imp 1930 445
imp 1931 7
imp 1932 7
imp 1896 1933
imp 1934 7
imp 1935 7
imp 1862 1936
imp 1937 7
imp 1938 7
all 1939
imp 1940 7
imp 1941 7
all 1942
imp 1943 7
imp 1944 7
all 1945
imp 1946 7
imp 1947 7
all 1948
imp 1949 7
imp 1860 1950
imp 1951 7
imp 1855 1952
imp 1953 7
= 11 51
imp 1955 7
imp 1954 1956
imp 1957 7
imp 1958 7
imp 1849 1959
imp 1960 7
imp 1961 7
all 1962
imp 1963 7
imp 1964 7
all 1965
imp 1966 7
imp 1967 528
imp 1968 7
imp 1969 7
imp 192 1970
imp 1971 7
imp 1972 7
all 1973
imp 1974 7
imp 1975 7
all 1976
imp 1977 7
imp 1832 1978
all 1979
imp 1980 7
imp 1828 1981
imp 1982 7
imp 1983 7
imp 158 1984
imp 1985 7
imp 1986 7
all 1987
imp 1988 7
imp 1989 7
all 1990
imp 1991 7
= 3 1815
imp 1993 7
all 1994
imp 1995 7
+ 1820 0
= 11 1997
imp 1998 7
all 1999
imp 2000 7
imp 2001 7
imp 1996 2002
imp 2003 7
* 114 331
s 2005
= 13 2006
imp 2007 7
all 2008
imp 2009 7
v n26
* 2 2006
+ 2012 11
= 2011 2013
imp 2014 7
all 2015
imp 2016 7
imp 2017 7
imp 2010 2018
imp 2019 7
imp 2020 1959
imp 2021 7
imp 2022 7
all 2023
imp 2024 7
imp 2025 7
all 2026
imp 2027 7
imp 2028 528
imp 2029 7
imp 2030 7
imp 192 2031
imp 2032 7
imp 2033 7
all 2034
imp 2035 7
imp 2036 7
all 2037
imp 2038 7
imp 1832 2039
all 2040
imp 2041 7
imp 2004 2042
imp 2043 7
imp 2044 7
imp 158 2045
imp 2046 7
imp 2047 7
all 2048
imp 2049 7
imp 2050 7
all 2051
imp 2052 7
* 11 210
+ 2 2054
= 31 2055
imp 2053 2056
imp 1992 2057
imp 1814 2058
all 2059
all 2060
all 2061
imp 2062 7
imp 1810 2063
imp 2064 7
imp 2065 7
imp 1784 2066
imp 2067 7
imp 2068 7
imp 1721 2069
imp 2070 7
imp 2071 7
imp 1541 2072
imp 2073 7
imp 2074 7
all 2075
imp 2076 7
imp 2077 7
all 2078
imp 2079 7
imp 2080 7
all 2081
imp 2082 7
imp 2083 7
all 2084
imp 2085 7
* 54 249
s 2087
= 1850 2088
imp 2089 7
all 2090
imp 2091 7
* 2 2088
+ 2093 4
= 566 2094
imp 2095 7
all 2096
imp 2097 7
imp 2098 7
imp 2092 2099
imp 2100 7
+ 712 2
* 55 249
s 2103
= 2102 2104
imp 2105 7
all 2106
imp 2107 7
* 2 2104
+ 2109 176
= 566 2110
imp 2111 7
all 2112
imp 2113 7
imp 2114 7
imp 2108 2115
imp 2116 7
* 1531 249
s 2118
= 711 2119
imp 2120 7
all 2121
imp 2122 7
* 2 2119
+ 2124 116
= 566 2125
imp 2126 7
all 2127
imp 2128 7
imp 2129 7
imp 2123 2130
imp 2131 7
* 1532 249
s 2133
= 728 2134
imp 2135 7
all 2136
imp 2137 7
* 2 2134
+ 2139 21
= 566 2140
imp 2141 7
all 2142
imp 2143 7
imp 2144 7
imp 2138 2145
imp 2146 7
* 1533 249
s 2148
= 219 2149
imp 2150 7
all 2151
imp 2152 7
* 2 2149
+ 2154 14
= 566 2155
imp 2156 7
all 2157
imp 2158 7
imp 2159 7
imp 2153 2160
imp 2161 7
* 54 258
s 2163
= 115 2164
imp 2165 7
all 2166
imp 2167 7
* 2 2164
+ 2169 41
= 326 2170
imp 2171 7
all 2172
imp 2173 7
imp 2174 7
imp 2168 2175
imp 2176 7
* 55 258
s 2178
= 160 2179
imp 2180 7
all 2181
imp 2182 7
* 2 2179
+ 2184 34
= 326 2185
imp 2186 7
all 2187
imp 2188 7
imp 2189 7
imp 2183 2190
imp 2191 7
* 1531 258
s 2193
= 3 2194
imp 2195 7
all 2196
imp 2197 7
* 2 2194
+ 2199 0
= 326 2200
imp 2201 7
all 2202
imp 2203 7
imp 2204 7
imp 2198 2205
imp 2206 7
* 1532 258
s 2208
= 13 2209
imp 2210 7
all 2211
imp 2212 7
* 2 2209
+ 2214 11
= 326 2215
imp 2216 7
all 2217
imp 2218 7
imp 2219 7
imp 2213 2220
imp 2221 7
* 1533 258
s 2223
= 33 2224
imp 2225 7
all 2226
imp 2227 7
* 2 2224
+ 2229 31
= 326 2230
imp 2231 7
all 2232
imp 2233 7
imp 2234 7
imp 2228 2235
imp 2236 7
+ 34 566
= 176 2238
* 55 116
* 55 0
+ 2241 566
= 2240 2242
* 1564 21
* 1564 11
+ 2245 566
= 2244 2246
= 14 31
s 1564
s 2249
s 2250
s 2251
s 2252
s 2253
s 2254
s 2255
s 2256
s 2257
s 2258
s 2259
s 2260
s 2261
s 2262
s 2263
s 2264
s 2265
s 2266
s 2267
s 2268
s 2269
s 2270
s 2271
* 2272 41
+ 2273 566
* 2272 2
= 2274 2275
imp 2276 7
imp 2248 2277
imp 2278 7
imp 2279 7
imp 2247 2280
imp 2281 7
imp 2282 7
imp 2243 2283
imp 2284 7
imp 2285 7
imp 2239 2286
imp 2287 7
imp 2288 7
imp 2237 2289
imp 2290 7
imp 2291 7
imp 2222 2292
imp 2293 7
imp 2294 7
imp 2207 2295
imp 2296 7
imp 2297 7
imp 2192 2298
imp 2299 7
imp 2300 7
imp 2177 2301
imp 2302 7
imp 2303 7
imp 2162 2304
imp 2305 7
imp 2306 7
imp 2147 2307
imp 2308 7
imp 2309 7
imp 2132 2310
imp 2311 7
imp 2312 7
imp 2117 2313
imp 2314 7
imp 2315 7
imp 2101 2316
imp 2317 7
imp 2318 7
imp 2086 2319
imp 2320 7
imp 2321 7
all 2322
imp 2323 7
imp 2324 7
all 2325
imp 2326 7
imp 2327 7
all 2328
imp 2329 7
imp 2330 7
all 2331
imp 2332 7
imp 2333 7
all 2334
imp 2335 7
imp 2336 7
all 2337
imp 2338 7
imp 2339 7
all 2340
imp 2341 7
imp 2342 7
all 2343
imp 2344 7
imp 2345 7
all 2346
imp 2347 7
imp 2348 7
all 2349
imp 2350 7
imp 2351 7
all 2352
imp 2353 7
imp 2354 7
all 2355
imp 2356 7
imp 2357 7
all 2358
imp 2359 7
imp 2360 7
all 2361
imp 2362 7
imp 2363 7
all 2364
imp 2365 7
imp 2366 2366
* 12 258
s 2368
= 33 2369
imp 2370 7
all 2371
imp 2372 7
* 2 2369
+ 2374 31
= 326 2375
imp 2376 7
all 2377
imp 2378 7
imp 2379 7
imp 2373 2380
imp 2381 7
* 159 200
s 2383
= 13 2384
imp 2385 7
all 2386
imp 2387 7
* 2 2384
+ 2389 11
= 898 2390
imp 2391 7
all 2392
imp 2393 7
imp 2394 7
imp 2388 2395
imp 2396 7
* 159 377
s 2398
= 33 2399
imp 2400 7
all 2401
imp 2402 7
* 2 2399
+ 2404 31
= 193 2405
imp 2406 7
all 2407
imp 2408 7
imp 2409 7
imp 2403 2410
imp 2411 7
+ 2 2
= 34 2413
imp 2414 7
all 2415
imp 2416 7
= 11 31
imp 2417 2418
imp 2417 7
imp 2420 805
imp 2421 7
imp 2419 2422
imp 2423 7
imp 2424 7
imp 2412 2425
imp 2426 7
imp 2427 7
imp 2397 2428
imp 2429 7
imp 2430 7
all 2431
imp 2432 7
imp 2433 7
all 2434
imp 2435 7
imp 2382 2436
imp 1545 2437
all 2438
all 2439
* 12 176
s 2441
= 33 2442
imp 2443 7
all 2444
imp 2445 7
* 2 2442
+ 2447 31
= 4 2448
imp 2449 7
all 2450
imp 2451 7
imp 2452 7
imp 2446 2453
imp 2454 7
= 13 2399
imp 2456 7
all 2457
imp 2458 7
+ 2404 11
= 193 2460
imp 2461 7
all 2462
imp 2463 7
imp 2464 7
imp 2459 2465
imp 2466 7
= 33 2384
imp 2468 7
all 2469
imp 2470 7
+ 2389 31
= 898 2472
imp 2473 7
all 2474
imp 2475 7
imp 2476 7
imp 2471 2477
imp 2478 7
imp 2479 2425
imp 2480 7
imp 2481 7
imp 2467 2482
imp 2483 7
imp 2484 7
all 2485
imp 2486 7
imp 2487 7
all 2488
imp 2489 7
imp 2455 2490
imp 1545 2491
all 2492
all 2493
* 54 176
s 2495
= 219 2496
imp 2497 7
all 2498
imp 2499 7
* 2 2496
+ 2501 14
= 4 2502
imp 2503 7
all 2504
imp 2505 7
imp 2506 7
imp 2500 2507
imp 2508 7
* 55 176
s 2510
= 115 2511
imp 2512 7
all 2513
imp 2514 7
* 2 2511
+ 2516 41
= 4 2517
imp 2518 7
all 2519
imp 2520 7
imp 2521 7
imp 2515 2522
imp 2523 7
* 1531 176
s 2525
= 160 2526
imp 2527 7
all 2528
imp 2529 7
* 2 2526
+ 2531 34
= 4 2532
imp 2533 7
all 2534
imp 2535 7
imp 2536 7
imp 2530 2537
imp 2538 7
* 54 21
s 2540
= 3 2541
imp 2542 7
all 2543
imp 2544 7
* 2 2541
+ 2546 0
= 116 2547
imp 2548 7
all 2549
imp 2550 7
imp 2551 7
imp 2545 2552
imp 2553 7
* 55 21
s 2555
= 13 2556
imp 2557 7
all 2558
imp 2559 7
* 2 2556
+ 2561 11
= 116 2562
imp 2563 7
all 2564
imp 2565 7
imp 2566 7
imp 2560 2567
imp 2568 7
* 1531 21
s 2570
= 33 2571
imp 2572 7
all 2573
imp 2574 7
* 2 2571
+ 2576 31
= 116 2577
imp 2578 7
all 2579
imp 2580 7
imp 2581 7
imp 2575 2582
imp 2583 7
+ 11 566
= 41 2585
* 55 34
+ 2587 566
* 55 31
= 2588 2589
* 1564 0
* 1564 2
+ 2592 566
= 2591 2593
imp 2594 7
imp 2590 2595
imp 2596 7
imp 2597 7
imp 2586 2598
imp 2599 7
imp 2600 7
imp 2584 2601
imp 2602 7
imp 2603 7
imp 2569 2604
imp 2605 7
imp 2606 7
imp 2554 2607
imp 2608 7
imp 2609 7
imp 2539 2610
imp 2611 7
imp 2612 7
imp 2524 2613
imp 2614 7
imp 2615 7
imp 2509 2616
imp 2617 7
imp 2618 7
imp 2494 2619
imp 2620 7
imp 2621 7
imp 2440 2622
imp 2623 7
imp 2624 7
imp 2086 2625
imp 2626 7
imp 2627 7
all 2628
imp 2629 7
imp 2630 7
all 2631
imp 2632 7
imp 2633 7
all 2634
imp 2635 7
imp 2636 7
all 2637
imp 2638 7
imp 2639 7
all 2640
imp 2641 7
imp 2642 7
all 2643
imp 2644 7
imp 2645 7
all 2646
imp 2647 7
imp 2648 7
all 2649
imp 2650 7
imp 2651 7
all 2652
imp 2653 7
imp 2654 7
all 2655
imp 2656 7
imp 2657 7
all 2658
imp 2659 7
imp 2660 7
all 2661
imp 2662 7
imp 2663 7
all 2664
imp 2665 7
imp 2666 7
all 2667
imp 2668 7
imp 2669 7
all 2670
imp 2671 7
imp 2672 2672
imp 2672 7
imp 2366 2674
imp 2675 7
hyp
mp 1529 2677 2677
mp 1529 2677 2678
mp 2366 2677 2677
mp 2366 2677 2680
mp 2672 2677 2677
mp 2672 2681 2682
intro 2683
mp 2676 2679 2684
intro 2685
intro 2686
intro 2687
intro 2688
intro 2689
intro 2677
mp 2673 2690 2691
intro 2692
mp 2367 2693 2691
intro 2694
mp 1530 2695 2691"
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
