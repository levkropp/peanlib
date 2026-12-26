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
v n2
+ 0 1
v n4
= 2 3
v n5
s 5
v n0
+ 6 7
= 8 3
bot
imp 9 10
all 11
imp 12 10
v n1
z
= 14 15
imp 13 16
+ 3 7
= 18 5
imp 19 10
all 20
imp 21 10
v n7
+ 23 0
v n8
= 24 25
s 15
s 27
+ 28 7
* 27 14
s 30
= 29 31
imp 32 10
all 33
imp 34 10
* 7 31
+ 36 27
= 1 37
imp 38 10
all 39
imp 40 10
imp 41 10
imp 35 42
imp 43 10
s 1
+ 45 7
v n13
= 46 47
imp 48 10
all 49
imp 50 10
s 14
+ 52 7
* 45 0
s 54
= 53 55
imp 56 10
all 57
imp 58 10
* 7 55
+ 60 14
= 3 61
imp 62 10
all 63
imp 64 10
imp 65 10
imp 59 66
imp 67 10
* 45 14
s 69
+ 70 7
s 45
* 72 0
s 73
= 71 74
imp 75 10
all 76
imp 77 10
* 7 74
+ 79 69
= 3 80
imp 81 10
all 82
imp 83 10
imp 84 10
imp 78 85
imp 86 10
imp 68 87
imp 51 88
all 89
all 90
v n11
s 92
* 93 14
s 94
= 8 95
imp 96 10
all 97
imp 98 10
* 7 95
+ 100 5
= 1 101
imp 102 10
all 103
imp 104 10
imp 105 10
imp 99 106
imp 107 10
imp 108 10
imp 91 109
imp 110 10
imp 111 10
imp 44 112
imp 113 10
imp 114 10
all 115
imp 116 10
imp 117 10
all 118
imp 119 10
v n12
= 46 121
imp 122 10
all 123
imp 124 10
imp 125 88
all 126
all 127
s 3
+ 129 7
v n10
s 131
* 132 14
s 133
= 130 134
imp 135 10
all 136
imp 137 10
* 7 134
+ 139 3
= 1 140
imp 141 10
all 142
imp 143 10
imp 144 10
imp 138 145
imp 146 10
imp 147 10
imp 128 148
imp 149 10
imp 150 10
imp 44 151
imp 152 10
imp 153 10
all 154
imp 155 10
imp 156 10
all 157
imp 158 10
= 46 25
imp 160 10
all 161
imp 162 10
imp 163 88
all 164
all 165
s 0
+ 167 7
v n6
s 169
* 170 14
s 171
= 168 172
imp 173 10
all 174
imp 175 10
* 7 172
+ 177 0
= 1 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 176 183
imp 184 10
imp 185 10
imp 166 186
imp 187 10
imp 188 10
imp 44 189
imp 190 10
imp 191 10
all 192
imp 193 10
imp 194 10
all 195
imp 196 10
* 14 7
* 198 5
= 199 1
imp 200 10
imp 197 201
imp 202 10
imp 203 10
imp 159 204
imp 205 10
imp 206 10
imp 120 207
imp 208 10
imp 209 10
imp 26 210
imp 211 10
imp 212 10
all 213
imp 214 10
imp 215 10
all 216
imp 217 10
imp 218 10
all 219
imp 220 10
imp 221 10
all 222
imp 223 10
imp 22 224
imp 225 10
imp 17 226
imp 227 10
s 6
+ 229 7
= 230 3
imp 231 10
all 232
imp 233 10
= 7 15
imp 234 235
= 18 6
imp 237 10
all 238
imp 239 10
s 25
= 24 241
s 47
= 46 243
imp 244 10
all 245
imp 246 10
imp 247 88
all 248
all 249
s 93
* 251 14
s 252
= 8 253
imp 254 10
all 255
imp 256 10
* 7 253
+ 258 5
= 1 259
imp 260 10
all 261
imp 262 10
imp 263 10
imp 257 264
imp 265 10
imp 266 10
imp 250 267
imp 268 10
imp 269 10
imp 44 270
imp 271 10
imp 272 10
all 273
imp 274 10
imp 275 10
all 276
imp 277 10
* 198 3
= 279 1
imp 280 10
imp 197 281
imp 282 10
imp 283 10
imp 159 284
imp 285 10
imp 286 10
imp 278 287
imp 288 10
imp 289 10
imp 242 290
imp 291 10
imp 292 10
all 293
imp 294 10
imp 295 10
all 296
imp 297 10
imp 298 10
all 299
imp 300 10
imp 301 10
all 302
imp 303 10
imp 240 304
imp 305 10
imp 236 306
imp 307 10
* 45 7
* 129 14
= 309 310
imp 308 311
imp 228 312
imp 4 313
all 314
all 315
all 316
all 317
all 318"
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
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 736 234
imp 890 89
all 891
imp 892 89
+ 239 112
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 893 899
imp 900 89
imp 901 89
imp 289 902
imp 903 89
imp 904 89
imp 247 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
= 1 51
imp 913 914
all 915
= 736 857
imp 917 89
all 918
imp 919 89
+ 862 112
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 928 89
imp 851 929
imp 930 89
imp 931 89
imp 247 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
= 169 590
imp 941 89
all 942
imp 943 89
imp 944 286
all 945
all 946
* 634 5
s 948
= 736 949
imp 950 89
all 951
imp 952 89
* 1 949
+ 954 112
= 17 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 953 960
imp 961 89
imp 962 89
imp 947 963
imp 964 89
imp 965 89
imp 247 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
imp 973 89
* 168 1
= 5 975
imp 976 89
imp 974 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 940 982
all 983
all 984
imp 843 315
all 986
all 987
= 633 949
imp 989 89
all 990
imp 991 89
+ 954 127
= 17 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 992 998
imp 999 89
imp 1000 89
imp 947 1001
imp 1002 89
imp 1003 89
imp 247 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 974 104
imp 1012 1013
all 1014
all 1015
all 1016
s 590
+ 1018 1
= 1019 583
imp 1020 89
all 1021
imp 1022 89
= 127 0
imp 1023 1024
+ 583 1
= 1026 590
imp 1027 89
all 1028
imp 1029 89
+ 794 112
v n10
= 1031 1032
v n15
= 169 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 286
all 1039
all 1040
+ 634 1
v n13
s 1043
* 1044 5
s 1045
= 1042 1046
imp 1047 89
all 1048
imp 1049 89
* 1 1046
+ 1051 435
= 17 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1050 1057
imp 1058 89
imp 1059 89
imp 1041 1060
imp 1061 89
imp 1062 89
imp 247 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
v n14
= 169 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 286
all 1077
all 1078
v n12
s 1080
* 1081 5
s 1082
= 633 1083
imp 1084 89
all 1085
imp 1086 89
* 1 1083
+ 1088 127
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1087 1094
imp 1095 89
imp 1096 89
imp 1079 1097
imp 1098 89
imp 1099 89
imp 247 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
= 169 761
imp 1109 89
all 1110
imp 1111 89
imp 1112 286
all 1113
all 1114
* 844 5
s 1116
= 736 1117
imp 1118 89
all 1119
imp 1120 89
* 1 1117
+ 1122 112
= 17 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1121 1128
imp 1129 89
imp 1130 89
imp 1115 1131
imp 1132 89
imp 1133 89
imp 247 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
* 59 761
= 1143 17
imp 1144 89
imp 1142 1145
imp 1146 89
imp 1147 89
imp 1108 1148
imp 1149 89
imp 1150 89
imp 1071 1151
imp 1152 89
imp 1153 89
imp 1033 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1030 1168
imp 1169 89
imp 1025 1170
imp 1171 89
+ 435 112
= 1173 583
v n11
= 169 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 286
all 1180
all 1181
s 794
* 1183 5
s 1184
= 1042 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 435
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1182 1199
imp 1200 89
imp 1201 89
imp 247 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
= 169 1032
imp 1211 89
all 1212
imp 1213 89
imp 1214 286
all 1215
all 1216
s 761
* 1218 5
s 1219
= 633 1220
imp 1221 89
all 1222
imp 1223 89
* 1 1220
+ 1225 127
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1224 1231
imp 1232 89
imp 1233 89
imp 1217 1234
imp 1235 89
imp 1236 89
imp 247 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
* 59 127
= 1246 17
imp 1142 1247
imp 1245 1248
imp 1210 1249
imp 1174 1250
imp 1172 1251
all 1252
all 1253
all 1254
all 1255
all 1256
all 1257
all 1258
= 736 1220
imp 1260 89
all 1261
imp 1262 89
+ 1225 112
= 17 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 1263 1269
imp 1270 89
imp 1271 89
imp 1217 1272
imp 1273 89
imp 1274 89
imp 247 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
hyp
spec 888 127 1286
* 369 5
* 634 17
= 1288 1289
* 632 17
* 844 112
= 1291 1292
* 634 112
* 1018 127
= 1294 1295
= 69 193
imp 1297 89
all 1298
= 59 0
imp 1300 89
spec 198 59 1286
= 0 59
= 0 1
imp 1304 89
imp 315 1305
spec 189 0 1286
spec 1306 59 1307
= 302 148
imp 1309 89
all 1310
imp 1311 89
imp 315 1312
imp 564 1313
spec 322 5 1286
spec 1314 1 1315
= 633 1185
imp 1317 89
all 1318
imp 1319 89
+ 1190 127
= 17 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1320 1326
imp 1327 89
imp 1328 89
imp 1182 1329
imp 1330 89
imp 1331 89
imp 247 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
= 169 1080
imp 1341 89
all 1342
imp 1343 89
imp 1344 286
all 1345
all 1346
s 1032
* 1348 5
s 1349
= 736 1350
imp 1351 89
all 1352
imp 1353 89
* 1 1350
+ 1355 112
= 17 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1354 1361
imp 1362 89
imp 1363 89
imp 1347 1364
imp 1365 89
imp 1366 89
imp 247 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 315
spec 987 583 1286
spec 1376 5 1377
mp 1340 1378 1286
mp 311 1316 1379
= 736 1185
imp 1381 89
all 1382
imp 1383 89
+ 1190 112
= 17 1385
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
imp 1384 1390
imp 1391 89
imp 1392 89
imp 1182 1393
imp 1394 89
imp 1395 89
imp 247 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 315
spec 987 435 1286
spec 1405 1 1406
mp 1283 1407 1286
mp 315 1380 1408
mp 319 1308 1409
= 1 69
refl 59
law 1412
subst 1411 59 0 1286 1413
mp 1303 1410 1414
intro 1415
mp 1301 1302 1416
* 844 127
* 1218 435
= 1418 1419
* 1418 193
* 1419 193
= 1421 1422
* 1018 435
* 1424 193
* 1183 583
* 1426 193
= 1425 1427
= 1424 1426
imp 1428 1429
* 1218 583
* 1431 193
= 1432 221
= 1431 5
imp 1433 1434
all 1435
spec 229 1418 1286
spec 1436 1419 1437
spec 1430 1 1438
* 1424 1
* 1426 1
= 1440 1441
* 1424 419
= 1443 1
* 17 1116
* 1445 127
* 1419 69
* 1018 17
* 112 1448
* 1449 435
= 1450 1
* 1218 112
* 1183 127
= 1453 1
* 69 435
* 1218 1455
* 419 583
* 1183 1457
= 1458 1
* 17 435
* 5 1460
* 435 761
* 17 1462
* 5 1463
+ 1461 1464
* 1426 419
= 1 1466
= 1466 1
+ 435 1462
* 5 17
* 1469 1470
* 583 794
+ 583 1472
* 17 112
* 1473 1474
= 1475 1
* 435 1470
* 1462 1470
+ 1477 1478
* 583 1474
* 1472 1474
+ 1480 1481
= 1482 1
+ 1461 1478
* 112 583
* 17 1485
+ 1486 1481
+ 1486 1
= 1487 1488
= 1481 1
* 17 761
* 5 1491
* 435 1492
* 112 794
* 17 1494
* 583 1495
= 1496 1
* 435 1491
* 5 1498
* 583 1494
* 17 1500
= 1501 70
= 1500 1
* 1460 761
* 1485 1
* 583 1
* 112 1506
= 1505 1507
* 127 5
* 1509 1
* 127 59
= 1510 1511
all 1512
spec 86 17 1286
spec 1513 435 1514
spec 1508 761 1515
* 435 17
* 1517 761
* 583 112
* 1519 794
* 1 794
= 1520 1521
* 1 583
= 1506 1523
spec 66 435 1286
spec 1524 17 1525
refl 1518
law 1527
subst 1522 1517 1460 1526 1528
= 1 1520
* 1519 1
* 583 324
= 1531 1532
* 590 5
* 1534 1
* 590 59
= 1535 1536
all 1537
spec 86 435 1286
spec 1538 17 1539
spec 1533 761 1540
subst 1530 1518 1498 1541 1528
subst 1503 1518 1504 1529 1542
subst 1503 1504 1463 1516 1543
refl 1499
law 1545
subst 1502 1498 1463 1544 1546
* 5 435
* 1548 1491
* 17 583
* 1550 1
* 17 1506
= 1551 1552
* 148 1
* 112 59
= 1554 1555
all 1556
spec 86 5 1286
spec 1557 435 1558
spec 1553 1491 1559
* 435 5
* 1561 1491
* 583 17
* 1563 1494
* 1 1494
= 1564 1565
spec 1524 5 1525
refl 1562
law 1568
subst 1566 1561 1548 1567 1569
= 1 1564
* 1563 1
* 583 70
= 1572 1573
spec 1538 5 1539
spec 1574 1491 1575
subst 1571 1562 1493 1576 1569
subst 1497 1562 1549 1570 1577
subst 1497 1549 1499 1560 1578
subst 1497 1499 1464 1547 1579
* 761 1470
* 435 1581
* 794 1474
* 583 1583
= 1584 1506
= 1583 1
* 761 17
* 5 1587
* 794 112
* 17 1589
= 1590 70
* 794 1
= 1592 1521
spec 66 761 1286
spec 1593 17 1594
refl 1588
law 1596
subst 1591 1587 1491 1595 1597
* 5 761
* 1599 17
* 17 794
* 1601 1
* 17 1592
= 1602 1603
spec 1557 761 1558
spec 1604 17 1605
* 761 5
* 1607 17
* 794 17
* 1609 112
* 1 112
= 1610 1611
spec 1593 5 1594
refl 1608
law 1614
subst 1612 1607 1599 1613 1615
= 1 1610
* 1609 1
* 794 70
= 1618 1619
* 1032 5
* 1621 1
* 1032 59
= 1622 1623
all 1624
spec 86 761 1286
spec 1625 5 1626
spec 1620 17 1627
subst 1617 1608 1581 1628 1615
subst 1586 1608 1600 1616 1629
subst 1586 1600 1588 1606 1630
subst 1586 1588 1492 1598 1631
refl 1582
law 1633
subst 1585 1581 1492 1632 1634
* 1472 1
* 583 1592
= 1636 1637
spec 1538 761 1539
spec 1638 1470 1639
subst 1490 1582 1493 1635 1640
subst 1490 1493 1464 1580 1641
refl 1484
law 1643
subst 1489 1478 1464 1642 1644
+ 1 1481
= 1482 1646
= 1480 1
* 5 1517
* 17 1519
= 1650 70
refl 1649
law 1652
subst 1651 1517 1460 1526 1653
* 1548 17
spec 1553 17 1559
* 1561 17
* 1563 112
= 1658 1611
refl 1657
law 1660
subst 1659 1561 1548 1567 1661
= 1 1658
spec 1574 17 1575
subst 1663 1657 1477 1664 1661
subst 1648 1657 1655 1662 1665
subst 1648 1655 1649 1656 1666
subst 1648 1649 1461 1654 1667
refl 1479
law 1669
subst 1647 1477 1461 1668 1670
subst 1483 1484 1465 1645 1671
* 1473 1
+ 1506 1636
= 1673 1674
+ 590 5
* 1676 1
* 590 1
+ 1678 59
= 1677 1679
all 1680
spec 80 435 1286
spec 1681 1462 1682
spec 1675 1470 1683
subst 1476 1479 1465 1672 1684
* 1469 69
* 1473 419
= 1687 1673
= 324 1611
spec 66 17 1286
spec 1689 5 1690
refl 1686
law 1692
subst 1688 69 1470 1691 1693
* 1 419
= 1466 1695
= 1426 1
+ 51 761
* 1698 435
+ 51 794
* 1700 583
= 1701 1
* 51 435
* 761 435
+ 1703 1704
* 51 583
* 794 583
+ 1706 1707
= 1708 1
+ 435 1704
+ 583 1707
= 1711 1026
spec 1593 435 1594
refl 1710
law 1714
subst 1712 1704 1462 1713 1715
+ 1 1707
= 1708 1717
spec 56 435 1286
refl 1705
law 1720
subst 1718 1703 435 1719 1721
subst 1709 1710 1469 1716 1722
* 1700 1
+ 55 1592
= 1724 1725
+ 51 5
* 1727 1
+ 55 59
= 1728 1729
all 1730
spec 80 51 1286
spec 1731 761 1732
spec 1726 435 1733
subst 1702 1705 1469 1723 1734
= 1426 1523
= 1183 1
+ 761 51
+ 794 1
+ 1 794
= 1739 1740
spec 15 761 1286
spec 1741 51 1742
+ 794 51
= 1 1744
= 1744 1
+ 761 0
s 1747
+ 794 0
s 1749
= 1750 193
add0 761
law 1752
refl 1748
law 1754
subst 1751 1747 761 1753 1755
addS 761 0
law 1757
subst 1746 1748 1218 1756 1758
refl 1738
law 1760
subst 1745 1738 1218 1759 1761
subst 1737 1738 1698 1743 1762
refl 1419
law 1764
subst 1736 1218 1698 1763 1765
subst 1697 1699 1469 1735 1766
refl 1447
law 1768
subst 1696 1419 1469 1767 1769
subst 1468 1686 1471 1694 1770
subst 1468 1471 1465 1685 1771
subst 1467 1447 1465 1772 1769
* 1698 1461
* 1700 1486
= 1775 1
* 51 1461
* 761 1461
+ 1777 1778
* 51 1486
* 794 1486
+ 1780 1781
= 1782 1
+ 1461 1778
+ 1486 1781
= 1785 1488
= 1781 1
* 761 1460
* 5 1788
* 794 1485
* 17 1790
= 1791 70
= 1790 1
* 17 1704
* 112 1707
= 1795 324
refl 1794
law 1797
subst 1796 1704 1462 1713 1798
* 1491 435
* 1494 1
* 112 1592
= 1801 1802
spec 1513 761 1514
spec 1803 435 1804
* 1587 435
* 1589 583
= 1807 1523
refl 1806
law 1809
subst 1808 1587 1491 1595 1810
= 1 1807
* 1589 1
* 794 324
= 1813 1814
spec 1625 17 1626
spec 1815 435 1816
subst 1812 1806 1788 1817 1810
subst 1793 1806 1800 1811 1818
subst 1793 1800 1794 1805 1819
subst 1793 1794 1463 1799 1820
refl 1789
law 1822
subst 1792 1788 1463 1821 1823
* 1599 1460
spec 1604 1460 1605
* 1607 1460
* 1609 1485
* 1 1485
= 1828 1829
refl 1827
law 1831
subst 1830 1607 1599 1613 1832
= 1 1828
spec 1620 1460 1627
subst 1834 1827 1778 1835 1832
subst 1787 1827 1825 1833 1836
subst 1787 1825 1789 1826 1837
subst 1787 1789 1464 1824 1838
refl 1784
law 1840
subst 1786 1778 1464 1839 1841
+ 1 1781
= 1782 1843
spec 56 1461 1286
refl 1779
law 1846
subst 1844 1777 1461 1845 1847
subst 1783 1784 1465 1842 1848
spec 1726 1461 1733
subst 1776 1779 1465 1849 1850
* 1698 1455
* 1700 1457
= 1853 1724
= 1457 1
* 1470 435
* 1474 1
* 17 324
= 1857 1858
spec 1557 17 1558
spec 1859 435 1860
= 1457 1523
refl 1455
law 1863
subst 1862 69 1470 1691 1864
subst 1855 1856 1461 1861 1865
refl 1852
law 1867
subst 1854 1455 1461 1866 1868
* 1 1457
= 1458 1870
refl 1456
law 1872
subst 1871 1218 1698 1763 1873
subst 1459 1852 1774 1869 1874
subst 1459 1774 1465 1851 1875
subst 1459 1465 1447 1773 1876
* 1183 1
= 1878 1458
= 1 127
= 1 1457
= 1042 1350
imp 1882 89
all 1883
imp 1884 89
+ 1355 435
= 17 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1885 1891
imp 1892 89
imp 1893 89
imp 1347 1894
imp 1895 89
imp 1896 89
imp 247 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
= 169 1043
imp 1906 89
all 1907
imp 1908 89
imp 1909 286
all 1910
all 1911
+ 844 1
s 1175
* 1914 5
s 1915
= 1913 1916
imp 1917 89
all 1918
imp 1919 89
* 1 1916
+ 1921 583
= 17 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1920 1927
imp 1928 89
imp 1929 89
imp 1912 1930
imp 1931 89
imp 1932 89
imp 247 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
+ 590 583
= 1942 761
+ 1183 1
= 1944 761
imp 1945 89
all 1946
imp 1947 89
= 435 0
imp 1948 1949
+ 761 1
= 1951 794
imp 1952 89
all 1953
imp 1954 89
+ 1175 112
= 1956 1080
v n17
= 169 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 286
all 1963
all 1964
s 1034
* 1966 5
s 1967
= 1042 1968
imp 1969 89
all 1970
imp 1971 89
* 1 1968
+ 1973 435
= 17 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1972 1979
imp 1980 89
imp 1981 89
imp 1965 1982
imp 1983 89
imp 1984 89
imp 247 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
v n16
= 169 1994
imp 1995 89
all 1996
imp 1997 89
imp 1998 286
all 1999
all 2000
s 1072
* 2002 5
s 2003
= 633 2004
imp 2005 89
all 2006
imp 2007 89
* 1 2004
+ 2009 127
= 17 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2008 2015
imp 2016 89
imp 2017 89
imp 2001 2018
imp 2019 89
imp 2020 89
imp 247 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
* 59 794
= 2030 17
imp 2031 89
imp 1142 2032
imp 2033 89
imp 2034 89
imp 2029 2035
imp 2036 89
imp 2037 89
imp 1993 2038
imp 2039 89
imp 2040 89
imp 1957 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 1955 2055
imp 2056 89
imp 1950 2057
imp 2058 89
+ 1348 1
= 2060 794
imp 2061 89
all 2062
imp 2063 89
= 583 0
imp 2064 2065
= 1739 1032
imp 2067 89
all 2068
imp 2069 89
+ 1080 112
= 2071 1043
v n18
= 169 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 286
all 2078
all 2079
s 1994
* 2081 5
s 2082
= 1042 2083
imp 2084 89
all 2085
imp 2086 89
* 1 2083
+ 2088 435
= 17 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2087 2094
imp 2095 89
imp 2096 89
imp 2080 2097
imp 2098 89
imp 2099 89
imp 247 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
= 633 1968
imp 2109 89
all 2110
imp 2111 89
+ 1973 127
= 17 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 2112 2118
imp 2119 89
imp 2120 89
imp 1965 2121
imp 2122 89
imp 2123 89
imp 247 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
* 59 1032
= 2133 17
imp 2134 89
imp 1142 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 2140 89
imp 2108 2141
imp 2142 89
imp 2143 89
imp 2072 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2070 2158
imp 2159 89
imp 2066 2160
imp 2161 89
+ 761 590
= 2163 794
= 1019 1083
imp 2165 89
all 2166
imp 2167 89
+ 1088 590
= 17 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2168 2174
imp 2175 89
imp 2176 89
imp 1079 2177
imp 2178 89
imp 2179 89
imp 247 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
* 324 583
= 2189 127
imp 1375 2190
imp 1941 2191
imp 2188 2192
imp 2164 2193
imp 2162 2194
+ 1914 1
= 2196 1032
imp 2197 89
all 2198
imp 2199 89
= 590 0
imp 2200 2201
+ 1032 1
= 2203 1175
imp 2204 89
all 2205
imp 2206 89
+ 1043 112
= 2208 1072
v n19
= 169 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 286
all 2215
all 2216
s 1958
* 2218 5
s 2219
= 1042 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 435
= 17 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
imp 2233 89
imp 2217 2234
imp 2235 89
imp 2236 89
imp 247 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
= 633 2083
imp 2246 89
all 2247
imp 2248 89
+ 2088 127
= 17 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2249 2255
imp 2256 89
imp 2257 89
imp 2080 2258
imp 2259 89
imp 2260 89
imp 247 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
* 59 1175
= 2270 17
imp 2271 89
imp 1142 2272
imp 2273 89
imp 2274 89
imp 2269 2275
imp 2276 89
imp 2277 89
imp 2245 2278
imp 2279 89
imp 2280 89
imp 2209 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2207 2295
imp 2296 89
imp 2202 2297
imp 2298 89
+ 794 761
= 2300 1032
+ 1218 1
= 2302 1046
imp 2303 89
all 2304
imp 2305 89
+ 1051 761
= 17 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
imp 2314 89
imp 1041 2315
imp 2316 89
imp 2317 89
imp 247 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
= 736 1916
imp 2327 89
all 2328
imp 2329 89
+ 1921 112
= 17 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2330 2336
imp 2337 89
imp 2338 89
imp 1912 2339
imp 2340 89
imp 2341 89
imp 247 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
* 59 590
= 2351 435
imp 2350 2352
imp 1108 2353
imp 2326 2354
imp 2301 2355
imp 2299 2356
all 2357
+ 1081 1
= 2359 1175
imp 2360 89
all 2361
imp 2362 89
= 761 0
imp 2363 2364
+ 1175 1
= 2366 1080
imp 2367 89
all 2368
imp 2369 89
+ 1072 112
= 2371 1034
v n20
= 169 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 286
all 2378
all 2379
s 2073
* 2381 5
s 2382
= 1042 2383
imp 2384 89
all 2385
imp 2386 89
* 1 2383
+ 2388 435
= 17 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2387 2394
imp 2395 89
imp 2396 89
imp 2380 2397
imp 2398 89
imp 2399 89
imp 247 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
= 633 2220
imp 2409 89
all 2410
imp 2411 89
+ 2225 127
= 17 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2412 2418
imp 2419 89
imp 2420 89
imp 2217 2421
imp 2422 89
imp 2423 89
imp 247 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
* 59 1080
= 2433 17
imp 2434 89
imp 1142 2435
imp 2436 89
imp 2437 89
imp 2432 2438
imp 2439 89
imp 2440 89
imp 2408 2441
imp 2442 89
imp 2443 89
imp 2372 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2370 2458
imp 2459 89
imp 2365 2460
imp 2461 89
+ 1032 794
= 2463 1175
= 1042 2004
imp 2465 89
all 2466
imp 2467 89
+ 2009 435
= 17 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2468 2474
imp 2475 89
imp 2476 89
imp 2001 2477
imp 2478 89
imp 2479 89
imp 247 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
= 633 1046
imp 2489 89
all 2490
imp 2491 89
+ 1051 127
= 17 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
imp 2500 89
imp 1041 2501
imp 2502 89
imp 2503 89
imp 247 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
= 736 1083
imp 2513 89
all 2514
imp 2515 89
+ 1088 112
= 17 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2516 2522
imp 2523 89
imp 2524 89
imp 1079 2525
imp 2526 89
imp 2527 89
imp 247 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 1144
imp 2512 2537
imp 2488 2538
imp 2464 2539
imp 2462 2540
all 2541
all 2542
+ 1044 1
= 2544 1080
imp 2545 89
all 2546
imp 2547 89
= 794 0
imp 2548 2549
+ 1080 1
= 2551 1043
imp 2552 89
all 2553
imp 2554 89
+ 1034 112
= 2556 1994
v n21
= 169 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 286
all 2563
all 2564
s 2210
* 2566 5
s 2567
= 1042 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 435
= 17 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
imp 2581 89
imp 2565 2582
imp 2583 89
imp 2584 89
imp 247 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
= 633 2383
imp 2594 89
all 2595
imp 2596 89
+ 2388 127
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2597 2603
imp 2604 89
imp 2605 89
imp 2380 2606
imp 2607 89
imp 2608 89
imp 247 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
* 59 1043
= 2618 17
imp 2619 89
imp 1142 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
imp 2625 89
imp 2593 2626
imp 2627 89
imp 2628 89
imp 2557 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2555 2643
imp 2644 89
imp 2550 2645
imp 2646 89
imp 1142 2031
imp 2029 2648
imp 1993 2649
imp 1957 2650
imp 2647 2651
all 2652
all 2653
all 2654
+ 2002 1
= 2656 1043
imp 2657 89
all 2658
imp 2659 89
imp 2660 1024
+ 1043 1
= 2662 1072
imp 2663 89
all 2664
imp 2665 89
+ 1994 112
= 2667 1958
v n22
= 169 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 286
all 2674
all 2675
s 2373
* 2677 5
s 2678
= 1042 2679
imp 2680 89
all 2681
imp 2682 89
* 1 2679
+ 2684 435
= 17 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2683 2690
imp 2691 89
imp 2692 89
imp 2676 2693
imp 2694 89
imp 2695 89
imp 247 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
= 633 2568
imp 2705 89
all 2706
imp 2707 89
+ 2573 127
= 17 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2708 2714
imp 2715 89
imp 2716 89
imp 2565 2717
imp 2718 89
imp 2719 89
imp 247 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 1148
imp 2729 89
imp 2730 89
imp 2704 2731
imp 2732 89
imp 2733 89
imp 2668 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2666 2748
imp 2749 89
imp 2661 2750
imp 2751 89
imp 2132 1248
imp 2108 2753
imp 2072 2754
imp 2752 2755
all 2756
all 2757
all 2758
all 2759
+ 1966 1
= 2761 583
imp 2762 89
all 2763
imp 2764 89
imp 2765 1024
= 1026 1034
imp 2767 89
all 2768
imp 2769 89
= 1031 2073
v n23
= 169 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 286
all 2777
all 2778
s 2558
* 2780 5
s 2781
= 1042 2782
imp 2783 89
all 2784
imp 2785 89
* 1 2782
+ 2787 435
= 17 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2786 2793
imp 2794 89
imp 2795 89
imp 2779 2796
imp 2797 89
imp 2798 89
imp 247 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 1151
imp 2808 89
imp 2809 89
imp 2771 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2770 2824
imp 2825 89
imp 2766 2826
imp 2827 89
= 1173 1072
imp 2245 1249
imp 2829 2830
imp 2828 2831
all 2832
all 2833
all 2834
all 2835
all 2836
spec 1258 761 1286
spec 2837 590 2838
spec 2760 435 2839
spec 2655 583 2840
spec 2543 112 2841
spec 2358 17 2842
spec 2195 5 2843
mp 2059 2844 1286
mp 1943 2845 1286
mp 1941 2846 1286
mp 1905 2847 1286
mp 1340 2848 1286
subst 1881 1455 112 2849 1864
refl 112
law 2851
subst 1880 112 1455 2850 2852
subst 1879 1455 112 2853 1873
subst 1454 1456 1447 1877 2854
= 169 1914
imp 2856 89
all 2857
imp 2858 89
imp 2859 286
all 2860
all 2861
s 1453
+ 2863 1
s 1183
* 2865 5
s 2866
= 2864 2867
imp 2868 89
all 2869
imp 2870 89
* 1 2867
+ 2872 1453
= 17 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 2871 2878
imp 2879 89
imp 2880 89
imp 2862 2881
imp 2882 89
imp 2883 89
imp 247 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
= 169 1044
imp 2893 89
all 2894
imp 2895 89
imp 2896 286
all 2897
all 2898
* 1914 583
s 2900
+ 2901 1
s 1914
* 2903 5
s 2904
= 2902 2905
imp 2906 89
all 2907
imp 2908 89
* 1 2905
+ 2910 2900
= 17 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2909 2916
imp 2917 89
imp 2918 89
imp 2899 2919
imp 2920 89
imp 2921 89
imp 247 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
+ 590 844
= 2931 1218
+ 2865 1
= 2933 761
imp 2934 89
all 2935
imp 2936 89
imp 2937 1024
= 1951 1183
imp 2939 89
all 2940
imp 2941 89
= 1956 1081
= 169 2218
imp 2944 89
all 2945
imp 2946 89
imp 2947 286
all 2948
all 2949
s 1966
* 2951 5
s 2952
= 1042 2953
imp 2954 89
all 2955
imp 2956 89
* 1 2953
+ 2958 435
= 17 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2957 2964
imp 2965 89
imp 2966 89
imp 2950 2967
imp 2968 89
imp 2969 89
imp 247 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2029 1148
imp 2979 89
imp 2980 89
imp 2978 2981
imp 2982 89
imp 2983 89
imp 2943 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2942 2998
imp 2999 89
imp 2938 3000
imp 3001 89
s 1348
+ 3003 1
= 3004 794
imp 3005 89
all 3006
imp 3007 89
imp 3008 1949
= 1739 1348
imp 3010 89
all 3011
imp 3012 89
= 2071 1044
= 169 2381
imp 3015 89
all 3016
imp 3017 89
imp 3018 286
all 3019
all 3020
s 2081
* 3022 5
s 3023
= 1042 3024
imp 3025 89
all 3026
imp 3027 89
* 1 3024
+ 3029 435
= 17 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3028 3035
imp 3036 89
imp 3037 89
imp 3021 3038
imp 3039 89
imp 3040 89
imp 247 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 2132 2035
imp 3050 89
imp 3051 89
imp 3049 3052
imp 3053 89
imp 3054 89
imp 3014 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3013 3069
imp 3070 89
imp 3009 3071
imp 3072 89
+ 761 1018
= 3074 1183
= 169 2002
imp 3076 89
all 3077
imp 3078 89
imp 3079 286
all 3080
all 3081
* 1081 590
s 3083
+ 3084 1
s 1081
* 3086 5
s 3087
= 3085 3088
imp 3089 89
all 3090
imp 3091 89
* 1 3088
+ 3093 3083
= 17 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3092 3099
imp 3100 89
imp 3101 89
imp 3082 3102
imp 3103 89
imp 3104 89
imp 247 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
= 169 1081
imp 3114 89
all 3115
imp 3116 89
imp 3117 286
all 3118
all 3119
* 3003 5
s 3121
= 736 3122
imp 3123 89
all 3124
imp 3125 89
* 1 3122
+ 3127 112
= 17 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3126 3133
imp 3134 89
imp 3135 89
imp 3120 3136
imp 3137 89
imp 3138 89
imp 247 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
* 324 435
= 3148 1453
imp 3147 3149
imp 1941 3150
imp 3113 3151
imp 3075 3152
imp 3073 3153
+ 2903 1
= 3155 1032
imp 3156 89
all 3157
imp 3158 89
imp 3159 2065
= 2203 1914
imp 3161 89
all 3162
imp 3163 89
= 2208 2002
= 169 2566
imp 3166 89
all 3167
imp 3168 89
imp 3169 286
all 3170
all 3171
s 2218
* 3173 5
s 3174
= 1042 3175
imp 3176 89
all 3177
imp 3178 89
* 1 3175
+ 3180 435
= 17 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3179 3186
imp 3187 89
imp 3188 89
imp 3172 3189
imp 3190 89
imp 3191 89
imp 247 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 2269 2138
imp 3201 89
imp 3202 89
imp 3200 3203
imp 3204 89
imp 3205 89
imp 3165 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3164 3220
imp 3221 89
imp 3160 3222
imp 3223 89
+ 794 1218
= 3225 1348
= 169 1966
imp 3227 89
all 3228
imp 3229 89
imp 3230 286
all 3231
all 3232
* 1044 761
s 3234
+ 3235 1
s 1044
* 3237 5
s 3238
= 3236 3239
imp 3240 89
all 3241
imp 3242 89
* 1 3239
+ 3244 3234
= 17 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3243 3250
imp 3251 89
imp 3252 89
imp 3233 3253
imp 3254 89
imp 3255 89
imp 247 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
= 736 2905
imp 3265 89
all 3266
imp 3267 89
+ 2910 112
= 17 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3268 3274
imp 3275 89
imp 3276 89
imp 2899 3277
imp 3278 89
imp 3279 89
imp 247 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
* 59 583
* 1348 435
= 3289 3290
imp 3288 3291
imp 1108 3292
imp 3264 3293
imp 3226 3294
imp 3224 3295
all 3296
+ 3086 1
= 3298 1175
imp 3299 89
all 3300
imp 3301 89
imp 3302 2201
= 2366 1081
imp 3304 89
all 3305
imp 3306 89
= 2371 1966
= 169 2677
imp 3309 89
all 3310
imp 3311 89
imp 3312 286
all 3313
all 3314
s 2381
* 3316 5
s 3317
= 1042 3318
imp 3319 89
all 3320
imp 3321 89
* 1 3318
+ 3323 435
= 17 3324
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
imp 3322 3329
imp 3330 89
imp 3331 89
imp 3315 3332
imp 3333 89
imp 3334 89
imp 247 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 2432 2275
imp 3344 89
imp 3345 89
imp 3343 3346
imp 3347 89
imp 3348 89
imp 3308 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3307 3363
imp 3364 89
imp 3303 3365
imp 3366 89
+ 1032 1183
= 3368 1914
= 169 2081
imp 3370 89
all 3371
imp 3372 89
imp 3373 286
all 3374
all 3375
s 2002
* 3377 5
s 3378
= 1042 3379
imp 3380 89
all 3381
imp 3382 89
* 1 3379
+ 3384 435
= 17 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3383 3390
imp 3391 89
imp 3392 89
imp 3376 3393
imp 3394 89
imp 3395 89
imp 247 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
= 736 3088
imp 3405 89
all 3406
imp 3407 89
+ 3093 112
= 17 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3408 3414
imp 3415 89
imp 3416 89
imp 3082 3417
imp 3418 89
imp 3419 89
imp 247 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
= 2351 17
imp 3428 3429
imp 2512 3430
imp 3404 3431
imp 3369 3432
imp 3367 3433
all 3434
all 3435
+ 3237 1
= 3437 1080
imp 3438 89
all 3439
imp 3440 89
imp 3441 2364
= 2551 1044
imp 3443 89
all 3444
imp 3445 89
= 2556 2081
= 169 2780
imp 3448 89
all 3449
imp 3450 89
imp 3451 286
all 3452
all 3453
s 2566
* 3455 5
s 3456
= 1042 3457
imp 3458 89
all 3459
imp 3460 89
* 1 3457
+ 3462 435
= 17 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3461 3468
imp 3469 89
imp 3470 89
imp 3454 3471
imp 3472 89
imp 3473 89
imp 247 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 2617 2438
imp 3483 89
imp 3484 89
imp 3482 3485
imp 3486 89
imp 3487 89
imp 3447 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3446 3502
imp 3503 89
imp 3442 3504
imp 3505 89
imp 1142 1144
imp 2029 3507
imp 2978 3508
imp 2943 3509
imp 3506 3510
all 3511
all 3512
all 3513
+ 3377 1
= 3515 1043
imp 3516 89
all 3517
imp 3518 89
imp 3519 1024
= 2662 2002
imp 3521 89
all 3522
imp 3523 89
= 2667 2218
s 2669
= 169 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 286
all 3531
all 3532
s 2677
* 3534 5
s 3535
= 1042 3536
imp 3537 89
all 3538
imp 3539 89
* 1 3536
+ 3541 435
= 17 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3540 3547
imp 3548 89
imp 3549 89
imp 3533 3550
imp 3551 89
imp 3552 89
imp 247 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 2731
imp 3562 89
imp 3563 89
imp 3525 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3524 3578
imp 3579 89
imp 3520 3580
imp 3581 89
imp 3049 2753
imp 3014 3583
imp 3582 3584
all 3585
all 3586
all 3587
all 3588
+ 2951 1
= 3590 583
imp 3591 89
all 3592
imp 3593 89
imp 3594 1024
= 1026 1966
imp 3596 89
all 3597
imp 3598 89
= 1031 2381
s 2772
= 169 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 286
all 3606
all 3607
s 2780
* 3609 5
s 3610
= 1042 3611
imp 3612 89
all 3613
imp 3614 89
* 1 3611
+ 3616 435
= 17 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3615 3622
imp 3623 89
imp 3624 89
imp 3608 3625
imp 3626 89
imp 3627 89
imp 247 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 1151
imp 3637 89
imp 3638 89
imp 3600 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3599 3653
imp 3654 89
imp 3595 3655
imp 3656 89
= 1173 2002
imp 3200 1249
imp 3658 3659
imp 3657 3660
all 3661
all 3662
all 3663
all 3664
all 3665
spec 1258 1218 1286
spec 3666 590 3667
spec 3589 127 3668
spec 3514 844 3669
spec 3436 1452 3670
spec 3297 17 3671
spec 3154 1116 3672
mp 3002 3673 1286
= 3074 1
s 1942
s 2163
= 3677 1
refl 1218
law 3679
= 3677 193
refl 3676
law 3682
subst 3681 1942 761 1286 3683
subst 3678 1218 1218 3680 3684
+ 583 590
+ 51 3686
= 1 3677
+ 3686 51
+ 590 761
+ 3690 51
= 3691 1
+ 51 590
+ 583 3693
+ 590 302
+ 590 1
+ 51 3696
= 3695 3697
+ 761 8
+ 5 1951
= 3699 3700
all 3701
spec 34 583 1286
spec 3702 51 3703
spec 3698 590 3704
+ 590 51
+ 583 3706
+ 590 1738
= 3708 3696
+ 1 761
= 1951 3710
spec 15 590 1286
spec 3711 51 3712
refl 3707
law 3714
subst 3709 3706 3693 3713 3715
+ 3690 1
+ 590 1951
= 3717 3718
+ 761 5
+ 3720 1
= 3721 3699
all 3722
spec 23 583 1286
spec 3723 590 3724
spec 3719 51 3725
subst 3692 3707 3694 3716 3726
subst 3692 3694 3687 3705 3727
s 3686
= 1 3691
+ 3686 0
s 3731
+ 3690 0
s 3733
= 3734 193
add0 3686
law 3736
refl 3732
law 3738
subst 3735 3731 3686 3737 3739
addS 3686 0
law 3741
subst 3692 3732 3729 3740 3742
refl 3689
law 3744
subst 3730 3689 3729 3743 3745
spec 3711 583 3712
subst 3681 1942 3686 3747 3683
subst 3678 3729 3689 3746 3748
subst 3678 3689 3687 3728 3749
subst 3688 3676 3687 3750 3683
+ 51 583
+ 590 3752
+ 761 3693
= 3754 1
+ 51 1942
+ 51 2163
= 3757 302
refl 3756
law 3759
subst 3758 1942 3686 3747 3760
+ 761 302
+ 51 1951
= 3762 3763
+ 794 8
+ 5 1739
= 3765 3766
all 3767
spec 34 590 1286
spec 3768 51 3769
spec 3764 583 3770
subst 3755 3756 3687 3761 3771
= 3074 1951
= 1018 1
+ 583 51
+ 1 590
= 3696 3776
spec 15 583 1286
spec 3777 51 3778
= 1 3706
= 3706 1
+ 583 0
s 3782
+ 590 0
s 3784
= 3785 193
add0 583
law 3787
refl 3783
law 3789
subst 3786 3782 583 3788 3790
addS 583 0
law 3792
subst 3781 3783 844 3791 3793
refl 3775
law 3795
subst 3780 3775 844 3794 3796
subst 3774 3775 3752 3779 3797
refl 2931
law 3799
subst 3773 844 3752 3798 3800
subst 3675 3753 3687 3772 3801
subst 3675 3687 3676 3751 3802
subst 3675 3676 1218 3685 3803
mp 2932 3674 3804
* 1081 112
s 3806
+ 3807 1
= 3808 3088
imp 3809 89
all 3810
imp 3811 89
+ 3093 3806
= 17 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3812 3818
imp 3819 89
imp 3820 89
imp 3082 3821
imp 3822 89
imp 3823 89
imp 247 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 2536 3832
spec 884 761 1286
spec 3833 112 3834
mp 1941 3835 1286
mp 2930 3805 3836
mp 1905 3837 1286
* 1348 112
s 3839
+ 3840 1
= 3841 3122
imp 3842 89
all 3843
imp 3844 89
+ 3127 3839
= 17 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3845 3851
imp 3852 89
imp 3853 89
imp 3120 3854
imp 3855 89
imp 3856 89
imp 247 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 1375 3865
spec 884 583 1286
spec 3866 5 3867
mp 1340 3868 1286
mp 2892 3838 3869
subst 1451 1452 1447 2855 3870
* 17 127
* 5 3872
* 127 583
* 17 3874
* 5 3875
+ 3873 3876
= 1 1450
* 5 1550
+ 1470 3879
* 3880 127
* 112 590
* 17 3882
+ 1474 3883
* 3884 435
= 3885 1
* 1470 127
* 3879 127
+ 3887 3888
* 1474 435
* 3883 435
+ 3890 3891
= 3892 1
+ 3873 3888
* 112 435
* 17 3895
+ 3896 3891
+ 3896 1
= 3897 3898
= 3891 1
* 1550 127
* 5 3901
* 3882 435
* 17 3903
= 3904 70
= 3903 1
* 583 127
* 17 3907
* 590 435
* 112 3909
= 3910 324
* 1 590
= 1678 3912
spec 66 583 1286
spec 3913 127 3914
refl 3908
law 3916
subst 3911 3907 3874 3915 3917
* 3882 1
* 112 1678
= 3919 3920
spec 1513 583 1514
spec 3921 127 3922
subst 3906 3908 3875 3918 3923
refl 3902
law 3925
subst 3905 3901 3875 3924 3926
* 3883 1
* 17 3919
= 3928 3929
spec 1557 1550 1558
spec 3930 127 3931
subst 3900 3902 3876 3927 3932
refl 3894
law 3934
subst 3899 3888 3876 3933 3935
+ 1 3891
= 3892 3937
spec 1859 127 1860
refl 3889
law 3940
subst 3938 3887 3873 3939 3941
subst 3893 3894 3877 3936 3942
* 3884 1
+ 1857 3928
= 3944 3945
* 112 127
+ 3947 5
* 3948 1
* 3947 1
+ 3950 59
= 3949 3951
all 3952
spec 80 1470 1286
spec 3953 3879 3954
spec 3946 127 3955
subst 3886 3889 3877 3943 3956
* 1 435
= 1450 3958
= 1449 1
* 5 583
+ 5 3961
* 17 3962
* 17 590
+ 17 3964
* 112 3965
= 3966 1
* 17 3961
+ 69 3968
* 112 3964
+ 419 3970
= 3971 1
+ 1470 3968
+ 1474 3970
+ 1474 1
= 3974 3975
= 3970 1
* 1470 583
spec 1859 583 1860
* 69 583
* 419 590
= 3981 3912
refl 3980
law 3983
subst 3982 69 1470 1691 3984
= 1 3981
* 419 1
* 112 70
= 3987 3988
spec 1513 5 1514
spec 3989 583 3990
subst 3986 3980 3968 3991 3984
subst 3977 3980 3978 3985 3992
subst 3977 3978 3879 3979 3993
refl 3973
law 3995
subst 3976 3968 3879 3994 3996
+ 1 3970
= 3971 3998
refl 3969
law 4000
subst 3999 69 1470 1691 4001
subst 3972 3973 3880 3997 4002
* 112 25
+ 419 324
= 4004 4005
* 127 8
* 127 1
+ 1509 4008
= 4007 4009
all 4010
spec 74 17 1286
spec 4011 5 4012
spec 4006 3961 4013
subst 3967 3969 3880 4003 4014
= 1449 324
= 1448 1
* 3752 5
* 3693 17
= 4019 1
* 583 5
+ 233 4021
* 51 17
* 590 17
+ 4023 4024
= 4025 1
+ 5 4021
+ 17 4024
= 4028 25
spec 3913 5 3914
refl 4027
law 4031
subst 4029 4021 3961 4030 4032
+ 1 4024
= 4025 4034
spec 56 5 1286
refl 4022
law 4037
subst 4035 233 5 4036 4038
subst 4026 4027 3962 4033 4039
* 3693 1
+ 55 1678
= 4041 4042
spec 1731 583 1732
spec 4043 5 4044
subst 4020 4022 3962 4040 4045
* 1 17
= 1448 4047
refl 1116
law 4049
subst 4048 844 3752 3798 4050
subst 4017 4018 3962 4046 4051
refl 1445
law 4053
subst 4016 1116 3962 4052 4054
subst 3960 3963 3880 4015 4055
refl 1446
law 4057
subst 3959 1445 3880 4056 4058
subst 1451 3881 3877 3957 4059
subst 3878 1446 3877 4060 4058
+ 127 3874
* 4062 1470
* 435 590
+ 435 4064
* 4065 1474
= 4066 1
* 127 1470
* 3874 1470
+ 4068 4069
* 435 1474
* 4064 1474
+ 4071 4072
= 4073 1
+ 3873 4069
+ 3896 4072
= 4076 3898
= 4072 1
* 127 3879
* 435 3883
= 4080 1
* 127 1550
* 5 4082
* 435 3882
* 17 4084
= 4085 70
= 4084 1
* 3872 583
* 3895 1
* 435 1
* 112 4090
= 4089 4091
spec 1513 127 1514
spec 4092 583 4093
* 146 583
* 435 112
* 4096 590
= 4097 3912
= 4090 3958
spec 66 127 1286
spec 4099 17 4100
refl 4095
law 4102
subst 4098 146 3872 4101 4103
= 1 4097
* 4096 1
* 435 324
= 4106 4107
* 4021 1
* 583 59
= 4109 4110
all 4111
spec 86 127 1286
spec 4112 17 4113
spec 4108 583 4114
subst 4105 4095 4082 4115 4103
subst 4087 4095 4088 4104 4116
subst 4087 4088 3875 4094 4117
refl 4083
law 4119
subst 4086 4082 3875 4118 4120
* 5 127
* 4122 1550
* 1460 1
* 17 4090
= 4124 4125
spec 1557 127 1558
spec 4126 1550 4127
* 1509 1550
* 1517 3882
* 1 3882
= 4130 4131
spec 4099 5 4100
refl 4129
law 4134
subst 4132 1509 4122 4133 4135
= 1 4130
* 1517 1
* 435 70
= 4138 4139
spec 4112 5 4113
spec 4140 1550 4141
subst 4137 4129 4079 4142 4135
subst 4081 4129 4123 4136 4143
subst 4081 4123 4083 4128 4144
subst 4081 4083 3876 4121 4145
* 583 1470
* 127 4147
* 590 1474
* 435 4149
= 4150 4090
= 4149 1
* 5 1563
* 590 112
* 17 4154
= 4155 70
spec 3913 17 3914
refl 4153
law 4158
subst 4156 1563 1550 4157 4159
* 3961 17
* 3964 1
* 17 1678
= 4162 4163
spec 1557 583 1558
spec 4164 17 4165
* 4021 17
* 4024 112
= 4168 1611
refl 4167
law 4170
subst 4169 4021 3961 4030 4171
= 1 4168
* 4024 1
* 590 70
= 4174 4175
* 1607 1
* 761 59
= 4177 4178
all 4179
spec 86 583 1286
spec 4180 5 4181
spec 4176 17 4182
subst 4173 4167 4147 4183 4171
subst 4152 4167 4161 4172 4184
subst 4152 4161 4153 4166 4185
subst 4152 4153 3879 4160 4186
refl 4148
law 4188
subst 4151 4147 3879 4187 4189
* 4064 1
* 435 1678
= 4191 4192
spec 4112 583 4113
spec 4193 1470 4194
subst 4078 4148 4079 4190 4195
subst 4078 4079 3876 4146 4196
refl 4075
law 4198
subst 4077 4069 3876 4197 4199
+ 1 4072
= 4073 4201
= 4071 1
* 5 146
* 17 4096
= 4205 70
refl 4204
law 4207
subst 4206 146 3872 4101 4208
* 4122 17
spec 4126 17 4127
* 1509 17
* 1517 112
= 4213 1611
refl 4212
law 4215
subst 4214 1509 4122 4133 4216
= 1 4213
spec 4140 17 4141
subst 4218 4212 4068 4219 4216
subst 4203 4212 4210 4217 4220
subst 4203 4210 4204 4211 4221
subst 4203 4204 3873 4209 4222
refl 4070
law 4224
subst 4202 4068 3873 4223 4225
subst 4074 4075 3877 4200 4226
* 4065 1
+ 4090 4191
= 4228 4229
+ 583 5
* 4231 1
+ 1506 59
= 4232 4233
all 4234
spec 80 127 1286
spec 4235 3874 4236
spec 4230 1470 4237
subst 4067 4070 3877 4227 4238
* 4062 69
* 4065 419
= 4241 4228
refl 4240
law 4243
subst 4242 69 1470 1691 4244
= 1443 1695
= 1424 1
* 3752 127
* 3693 435
= 4249 1
* 51 127
+ 4251 3907
+ 1703 3909
= 4253 1
+ 127 3907
+ 435 3909
+ 435 1
= 4256 4257
refl 4255
law 4259
subst 4258 3907 3874 3915 4260
+ 1 3909
= 4253 4262
spec 56 127 1286
refl 4252
law 4265
subst 4263 4251 127 4264 4266
subst 4254 4255 4062 4261 4267
spec 4043 127 4044
subst 4250 4252 4062 4268 4269
= 1424 3958
refl 1418
law 4272
subst 4271 844 3752 3798 4273
subst 4247 4248 4062 4270 4274
* 1418 69
refl 4276
law 4277
subst 4246 1418 4062 4275 4278
subst 1444 4240 4063 4245 4279
subst 1444 4063 3877 4239 4280
subst 1444 3877 1446 4061 4281
subst 1444 1446 1447 3871 4282
subst 1442 69 193 1286 4283
mp 1423 1439 4284
mp 1420 1286 4285
intro 4286
gen 4287
mp 1299 1417 4288
intro 4289
dne 4290
mp 1296 1286 4291
intro 4292
gen 4293
mp 1285 1287 4294
intro 4295
dne 4296
mp 1293 1286 4297
intro 4298
gen 4299
mp 1285 1287 4300
intro 4301
dne 4302
mp 1290 1286 4303
intro 4304
gen 4305
mp 1285 1287 4306
intro 4307
dne 4308
intro 4309
intro 4310
intro 4311
gen 4312
gen 4313
gen 4314
gen 4315
gen 4316
intro 4317
mp 1169 1286 1286
intro 4319
intro 4320
mp 1171 1286 4321
intro 4322
dne 4323
spec 1028 112 1286
mp 1174 4325 1286
intro 4326
mp 1030 4324 4327
= 1455 112
= 1457 127
* 127 112
* 4331 590
= 4332 435
* 435 127
* 4334 761
= 4335 583
* 583 435
* 4337 794
= 4338 1
= 1 590
= 1944 1046
imp 4341 89
all 4342
imp 4343 89
+ 1051 794
= 17 4345
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4344 4350
imp 4351 89
imp 4352 89
imp 1041 4353
imp 4354 89
imp 4355 89
imp 247 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
= 2060 2004
imp 4365 89
all 4366
imp 4367 89
+ 2009 1032
= 17 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4368 4374
imp 4375 89
imp 4376 89
imp 2001 4377
imp 4378 89
imp 4379 89
imp 247 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
= 736 2004
imp 4389 89
all 4390
imp 4391 89
+ 2009 112
= 17 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4392 4398
imp 4399 89
imp 4400 89
imp 2001 4401
imp 4402 89
imp 4403 89
imp 247 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
= 590 1
imp 4412 4413
imp 4388 4414
= 736 1968
imp 4416 89
all 4417
imp 4418 89
+ 1973 112
= 17 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4419 4425
imp 4426 89
imp 4427 89
imp 1965 4428
imp 4429 89
imp 4430 89
imp 247 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 104
imp 2132 4440
all 4441
spec 1016 1032 1286
spec 4442 583 4443
spec 4415 17 4444
mp 4364 4445 1286
mp 1071 4446 1286
refl 583
law 4448
subst 4340 583 17 4447 4449
* 3958 794
= 4451 112
= 1 583
= 2302 1083
imp 4454 89
all 4455
imp 4456 89
+ 1088 761
= 17 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4457 4463
imp 4464 89
imp 4465 89
imp 1079 4466
imp 4467 89
imp 4468 89
imp 247 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
= 736 1046
imp 4478 89
all 4479
imp 4480 89
+ 1051 112
= 17 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 4481 4487
imp 4488 89
imp 4489 89
imp 1041 4490
imp 4491 89
imp 4492 89
imp 247 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
= 583 1
imp 4501 4502
imp 4364 4503
imp 4412 104
imp 2029 4505
all 4506
spec 1016 794 1286
spec 4507 435 4508
spec 4504 5 4509
mp 4477 4510 1286
mp 1108 4511 1286
refl 435
law 4513
subst 4453 435 5 4512 4514
* 70 794
= 4516 112
= 1 435
= 1019 1350
imp 4519 89
all 4520
imp 4521 89
+ 1355 590
= 17 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4522 4528
imp 4529 89
imp 4530 89
imp 1347 4531
imp 4532 89
imp 4533 89
imp 247 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
= 2302 1916
imp 4543 89
all 4544
imp 4545 89
+ 1921 761
= 17 4547
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
imp 4546 4552
imp 4553 89
imp 4554 89
imp 1912 4555
imp 4556 89
imp 4557 89
imp 247 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
= 435 1
imp 2350 4567
imp 4566 4568
imp 2536 104
imp 1108 4570
all 4571
spec 1016 590 1286
spec 4572 127 4573
spec 4569 1 4574
mp 4542 4575 1286
imp 582 286
all 4577
all 4578
s 1288
= 633 4580
imp 4581 89
all 4582
imp 4583 89
* 1 4580
+ 4585 127
= 17 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4584 4591
imp 4592 89
imp 4593 89
imp 4579 4594
imp 4595 89
imp 4596 89
imp 247 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
+ 794 590
= 1031 4606
+ 1 127
= 4608 3710
= 127 761
imp 4609 4610
+ 1 435
= 4612 13
= 435 5
imp 4613 4614
all 4615
spec 46 112 1286
spec 4616 590 4617
spec 4611 794 4618
+ 1032 127
= 4620 1
+ 1032 761
= 1 4622
refl 4606
law 4624
subst 4623 4606 1032 1286 4625
subst 4621 1032 4606 4626 1286
mp 4607 4619 4627
subst 4605 112 590 4628 1286
mp 1375 4576 4629
refl 127
law 4631
subst 4518 127 1 4630 4632
subst 4517 1 127 4633 1286
subst 4452 5 435 4515 4634
subst 4339 17 583 4450 4635
intro 4636
mp 1144 1286 1286
intro 4638
intro 4639
mp 1146 1286 4640
intro 4641
dne 4642
mp 1144 4637 4643
intro 4644
mp 1142 1286 1286
intro 4646
intro 4647
mp 1146 1286 4648
intro 4649
dne 4650
mp 1142 4645 4651
intro 4652
mp 1147 1286 1286
intro 4654
intro 4655
mp 1149 1286 4656
intro 4657
dne 4658
mp 1147 4653 4659
intro 4660
mp 1108 1286 1286
intro 4662
intro 4663
mp 1149 1286 4664
intro 4665
dne 4666
mp 1108 4661 4667
intro 4668
mp 1150 1286 1286
intro 4670
intro 4671
mp 1152 1286 4672
intro 4673
dne 4674
mp 1150 4669 4675
intro 4676
mp 1071 1286 1286
intro 4678
intro 4679
mp 1152 1286 4680
intro 4681
dne 4682
mp 1071 4677 4683
intro 4684
mp 1153 1286 1286
intro 4686
intro 4687
mp 1155 1286 4688
intro 4689
dne 4690
mp 1153 4685 4691
intro 4692
mp 1033 1286 1286
intro 4694
intro 4695
mp 1155 1286 4696
intro 4697
dne 4698
mp 1033 4693 4699
intro 4700
mp 1156 4701 1286
mp 4336 1286 4702
intro 4703
gen 4704
mp 1158 1286 4705
intro 4706
dne 4707
mp 4333 1286 4708
intro 4709
gen 4710
mp 1161 1286 4711
intro 4712
dne 4713
mp 4330 1286 4714
intro 4715
gen 4716
mp 1164 1286 4717
intro 4718
dne 4719
mp 4329 1286 4720
intro 4721
gen 4722
mp 1167 4328 4723
intro 4724
dne 4725
intro 4726
intro 4727
intro 4728
intro 4729
intro 4730
gen 4731
gen 4732
gen 4733
gen 4734
gen 4735
gen 4736
gen 4737
mp 1259 4318 4738
intro 4739
= 169 1018
imp 4741 89
all 4742
imp 4743 89
imp 4744 286
all 4745
all 4746
s 634
* 4748 5
s 4749
= 633 4750
imp 4751 89
all 4752
imp 4753 89
* 1 4750
+ 4755 127
= 17 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4754 4761
imp 4762 89
imp 4763 89
imp 4747 4764
imp 4765 89
imp 4766 89
imp 247 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
= 736 4750
imp 4776 89
all 4777
imp 4778 89
+ 4755 112
= 17 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4779 4785
imp 4786 89
imp 4787 89
imp 4747 4788
imp 4789 89
imp 4790 89
imp 247 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 104
imp 4775 4800
all 4801
all 4802
imp 1016 4803
all 4804
= 633 234
imp 4806 89
all 4807
imp 4808 89
+ 239 127
= 17 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4809 4815
imp 4816 89
imp 4817 89
imp 289 4818
imp 4819 89
imp 4820 89
imp 247 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 913 104
imp 4829 4830
all 4831
all 4832
ind 1016
= 17 1
= 1 5
spec 915 1 1286
mp 913 4837 1286
refl 1
law 4839
subst 4836 1 51 4838 4840
spec 915 5 1286
mp 4829 4842 1286
subst 4835 51 1 4841 4843
intro 4844
intro 4845
gen 4846
gen 4847
mp 4833 4834 4848
= 17 374
imp 4850 89
imp 1142 4851
imp 4852 89
imp 4853 89
all 4854
= 169 1218
imp 4856 89
all 4857
imp 4858 89
imp 4859 286
all 4860
all 4861
s 844
* 4863 5
s 4864
= 736 4865
imp 4866 89
all 4867
imp 4868 89
* 1 4865
+ 4870 112
= 17 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4869 4876
imp 4877 89
imp 4878 89
imp 4862 4879
imp 4880 89
imp 4881 89
imp 247 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
= 169 794
imp 4891 89
all 4892
imp 4893 89
imp 4894 286
all 4895
all 4896
* 1018 5
s 4898
= 736 4899
imp 4900 89
all 4901
imp 4902 89
* 1 4899
+ 4904 112
= 17 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 4903 4910
imp 4911 89
imp 4912 89
imp 4897 4913
imp 4914 89
imp 4915 89
imp 247 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
= 5 642
imp 4925 89
imp 4924 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4890 4931
spec 984 17 1286
spec 4932 5 4933
mp 4775 4934 1286
= 17 642
imp 4936 89
imp 4924 4937
imp 4938 89
imp 4939 89
all 4940
= 633 4865
imp 4942 89
all 4943
imp 4944 89
+ 4870 127
= 17 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 4945 4951
imp 4952 89
imp 4953 89
imp 4862 4954
imp 4955 89
imp 4956 89
imp 247 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
= 169 1183
imp 4966 89
all 4967
imp 4968 89
imp 4969 286
all 4970
all 4971
s 1018
* 4973 5
s 4974
= 736 4975
imp 4976 89
all 4977
imp 4978 89
* 1 4975
+ 4980 112
= 17 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4979 4986
imp 4987 89
imp 4988 89
imp 4972 4989
imp 4990 89
imp 4991 89
imp 247 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
* 634 1
= 5 5001
imp 5002 89
imp 1283 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5000 5008
spec 984 112 1286
spec 5009 5 5010
mp 4965 5011 1286
= 112 17
= 127 1
= 1289 1
= 1 112
mp 4936 1286 1286
intro 5017
intro 5018
mp 4938 1286 5019
intro 5020
dne 5021
refl 17
law 5023
subst 5016 17 642 5022 5024
= 1289 5001
= 633 4899
imp 5027 89
all 5028
imp 5029 89
+ 4904 127
= 17 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5030 5036
imp 5037 89
imp 5038 89
imp 4897 5039
imp 5040 89
imp 5041 89
imp 247 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
= 1042 1220
imp 5051 89
all 5052
imp 5053 89
+ 1225 435
= 17 5055
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 5054 5060
imp 5061 89
imp 5062 89
imp 1217 5063
imp 5064 89
imp 5065 89
imp 247 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 1283 4835
imp 5074 5075
imp 1404 104
imp 1340 5077
all 5078
spec 5079 5 1286
spec 5076 1 5080
= 112 639
imp 5082 89
imp 5050 5083
mp 5050 1286 1286
intro 5085
intro 5086
mp 5084 1286 5087
intro 5088
dne 5089
mp 5050 5081 5090
mp 4924 1286 1286
intro 5092
intro 5093
mp 4938 1286 5094
intro 5095
dne 5096
mp 4924 5091 5097
refl 639
law 5099
subst 5026 5 1 5098 5100
subst 5015 642 17 5025 5101
mp 5082 1286 1286
intro 5103
intro 5104
mp 5084 1286 5105
intro 5106
dne 5107
subst 5014 639 17 5102 5108
mp 5013 1286 5109
intro 5110
gen 5111
mp 4941 5012 5112
intro 5113
dne 5114
mp 37 1286 5115
intro 5116
gen 5117
mp 4855 4935 5118
intro 5119
dne 5120
intro 5121
intro 5122
gen 5123
gen 5124
intro 5125
gen 5126
mp 4805 4849 5127
mp 1017 4740 5128
intro 5129
imp 940 315
all 5131
imp 987 5132
all 5133
imp 913 315
all 5135
ind 987
spec 306 0 1286
subst 315 51 1 4841 5138
intro 5139
gen 5140
mp 5136 5137 5141
= 5 374
imp 5143 89
imp 1142 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 4799 5149
spec 984 5 1286
spec 5150 1 5151
mp 940 5152 1286
= 1 17
refl 5
law 5155
subst 5154 5 975 1286 5156
= 302 369
imp 5158 89
all 5159
imp 5160 89
= 302 632
imp 5162 89
all 5163
imp 5164 89
= 302 639
imp 5166 89
all 5167
imp 5168 89
imp 315 5169
imp 5165 5170
spec 322 168 1286
spec 5171 1 5172
spec 306 17 1286
mp 5161 5173 5174
imp 1142 315
spec 5176 1 1286
mp 974 5177 1286
mp 315 5175 5178
subst 315 975 5 5157 5179
intro 5180
mp 976 1286 1286
intro 5182
intro 5183
mp 978 1286 5184
intro 5185
dne 5186
mp 976 5181 5187
intro 5188
mp 974 1286 1286
intro 5190
intro 5191
mp 978 1286 5192
intro 5193
dne 5194
mp 974 5189 5195
intro 5196
mp 979 5197 1286
mp 311 1286 5198
intro 5199
gen 5200
mp 981 5153 5201
intro 5202
dne 5203
intro 5204
gen 5205
intro 5206
gen 5207
mp 5134 5142 5208
mp 988 5130 5209
intro 5210
imp 4855 89
= 112 642
imp 5213 89
imp 4924 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
s 1289
= 7 5220
imp 5221 89
all 5222
imp 5223 89
* 1 5220
+ 5225 5
= 112 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5224 5231
imp 5232 89
imp 5233 89
all 5234
= 435 259
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
imp 257 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
all 5245
spec 406 5 1286
spec 5246 1 5247
spec 404 112 5248
= 127 5001
imp 5250 89
imp 1283 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
spec 5254 1 1286
= 127 240
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
imp 238 5262
imp 5263 89
= 583 259
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 257 5269
imp 5270 89
= 583 278
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 276 5276
imp 5277 89
imp 5271 5278
imp 1112 5279
all 5280
all 5281
= 169 1117
imp 5283 89
all 5284
imp 5285 89
+ 1122 17
= 127 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5286 5292
imp 5293 89
imp 5294 89
imp 5282 5295
imp 5296 89
imp 5297 89
imp 5264 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
spec 4922 17 1286
s 4023
= 232 5305
imp 5306 89
all 5307
imp 5308 89
* 1 5305
+ 5310 51
= 112 5311
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 5309 5316
imp 5317 89
* 270 127
s 5319
= 269 5320
imp 5321 89
all 5322
imp 5323 89
* 1 5320
+ 5325 267
= 435 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5324 5331
imp 5332 89
imp 818 5333
imp 944 5334
all 5335
all 5336
imp 5337 5234
imp 5338 89
imp 5339 89
imp 5318 5340
imp 5341 89
spec 5301 5 1286
mp 5318 1286 1286
= 736 1218
imp 5345 89
all 5346
imp 5347 89
= 7 455
imp 5349 89
all 5350
imp 5351 89
* 1 455
+ 5353 5
= 583 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5352 5359
imp 5360 89
+ 4580 1
s 369
* 5363 435
s 5364
= 5362 5365
imp 5366 89
all 5367
imp 5368 89
* 1 5365
+ 5370 1288
= 583 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5369 5376
imp 5377 89
imp 5361 5378
imp 5348 5379
* 270 583
s 5381
= 269 5382
imp 5383 89
all 5384
imp 5385 89
* 1 5382
+ 5387 267
= 590 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
imp 5386 5393
imp 5394 89
imp 599 5395
imp 4969 5396
all 5397
spec 5398 5 1286
spec 5380 1 5399
= 3696 1018
imp 5401 89
all 5402
imp 5403 89
= 736 761
imp 5405 89
all 5406
imp 5407 89
= 1951 5
imp 5409 89
all 5410
imp 5411 89
= 736 5
imp 5413 89
all 5414
imp 5415 89
imp 5412 5416
imp 5408 5417
= 633 17
imp 5419 89
all 5420
imp 5421 89
= 633 5
imp 5423 89
all 5424
imp 5425 89
imp 108 5426
imp 5422 5427
all 5428
spec 125 6 1286
spec 5429 583 5430
spec 5418 844 5431
mp 944 5432 1286
spec 102 583 1286
mp 5404 5433 5434
mp 4744 5400 5435
mp 818 5436 1286
intro 5437
intro 5438
gen 5439
gen 5440
mp 5337 1286 5441
mp 5233 5442 1286
intro 5443
mp 5339 5344 5444
intro 5445
mp 5342 5343 5446
intro 5447
mp 5303 5304 5448
intro 5449
mp 4924 1286 5450
+ 949 1
* 4748 17
s 5453
= 5452 5454
imp 5455 89
all 5456
imp 5457 89
* 1 5454
+ 5459 948
= 112 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5458 5465
imp 5466 89
= 633 5454
imp 5468 89
all 5469
imp 5470 89
+ 5459 127
= 112 5472
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 5471 5477
imp 5478 89
* 4863 112
s 5480
= 1042 5481
imp 5482 89
all 5483
imp 5484 89
* 1 5481
+ 5486 435
= 127 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5485 5492
imp 5493 89
= 7 5481
imp 5495 89
all 5496
imp 5497 89
+ 5486 5
= 127 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5498 5504
imp 5505 89
imp 5506 5014
imp 5494 5507
* 4973 127
s 5509
= 169 5510
imp 5511 89
all 5512
imp 5513 89
* 1 5510
+ 5515 17
= 435 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5514 5521
imp 5522 89
= 7 5510
imp 5524 89
all 5525
imp 5526 89
+ 5515 5
= 435 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5527 5533
imp 5534 89
imp 5535 104
imp 5523 5536
all 5537
= 169 455
imp 5539 89
all 5540
imp 5541 89
+ 5353 17
= 583 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5542 5548
imp 5549 89
imp 5361 104
imp 5550 5551
all 5552
all 5553
= 590 533
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 531 5559
imp 5560 89
= 590 688
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 687 5566
imp 5567 89
imp 5568 104
imp 5561 5569
all 5570
all 5571
all 5572
spec 701 17 1286
spec 5573 5 5574
spec 5554 632 5575
spec 5538 112 5576
spec 5508 642 5577
mp 5479 5578 1286
= 1042 634
imp 5580 89
all 5581
imp 5582 89
= 1913 844
imp 5584 89
all 5585
imp 5586 89
s 1292
= 7 5588
imp 5589 89
all 5590
imp 5591 89
* 1 5588
+ 5593 5
= 127 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 5592 5599
imp 5600 89
+ 1117 1
= 5602 5481
imp 5603 89
all 5604
imp 5605 89
+ 5486 1116
= 127 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5606 5612
imp 5613 89
imp 5601 5614
imp 5587 5615
imp 4744 5334
all 5617
spec 5618 127 1286
spec 5616 1 5619
spec 92 632 1286
mp 5583 5620 5621
mp 5233 5622 1286
mp 5467 5579 5623
mp 5213 5451 5624
intro 5625
mp 5216 5257 5626
intro 5627
mp 5256 1286 5628
intro 5629
gen 5630
mp 5235 5249 5631
intro 5632
dne 5633
intro 5634
mp 928 1286 1286
intro 5636
intro 5637
mp 930 1286 5638
intro 5639
dne 5640
mp 928 5635 5641
intro 5642
mp 851 1286 1286
intro 5644
intro 5645
mp 930 1286 5646
intro 5647
dne 5648
mp 851 5643 5649
intro 5650
mp 931 1286 1286
intro 5652
intro 5653
mp 933 1286 5654
intro 5655
dne 5656
mp 931 5651 5657
intro 5658
mp 247 1286 1286
intro 5660
intro 5661
mp 933 1286 5662
intro 5663
dne 5664
mp 247 5659 5665
intro 5666
mp 934 5667 1286
mp 5219 1286 5668
intro 5669
gen 5670
mp 936 1286 5671
intro 5672
dne 5673
mp 5212 1286 5674
intro 5675
gen 5676
mp 939 1286 5677
intro 5678
dne 5679
intro 5680
gen 5681
gen 5682
mp 985 5211 5683
intro 5684
= 5 51
= 17 51
= 633 5305
imp 5688 89
all 5689
imp 5690 89
+ 5310 127
= 112 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5691 5697
imp 5698 89
= 7 5305
imp 5700 89
all 5701
imp 5702 89
+ 5310 5
= 112 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5703 5709
imp 5710 89
= 112 1
imp 5711 5712
imp 5699 5713
* 51 112
s 5715
= 169 5716
imp 5717 89
all 5718
imp 5719 89
* 1 5716
+ 5721 17
= 127 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5720 5727
imp 5728 89
= 7 5716
imp 5730 89
all 5731
imp 5732 89
+ 5721 5
= 127 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5733 5739
imp 5740 89
imp 5741 104
imp 5729 5742
all 5743
= 583 533
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 531 5749
imp 5750 89
= 583 688
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 687 5756
imp 5757 89
imp 5758 104
imp 5751 5759
all 5760
all 5761
all 5762
spec 701 5 1286
spec 5763 1 5764
spec 699 0 5765
spec 5744 17 5766
spec 5714 51 5767
mp 901 5768 1286
mp 247 5769 1286
intro 5770
mp 901 1286 1286
intro 5772
intro 5773
mp 903 1286 5774
intro 5775
dne 5776
mp 901 5771 5777
intro 5778
mp 289 1286 1286
intro 5780
intro 5781
mp 903 1286 5782
intro 5783
dne 5784
mp 289 5779 5785
intro 5786
mp 904 1286 1286
intro 5788
intro 5789
mp 906 1286 5790
intro 5791
dne 5792
mp 904 5787 5793
intro 5794
mp 906 1286 5662
intro 5796
dne 5797
mp 247 5795 5798
intro 5799
mp 907 5800 1286
mp 5687 1286 5801
intro 5802
gen 5803
mp 909 1286 5804
intro 5805
dne 5806
mp 5686 1286 5807
intro 5808
gen 5809
mp 912 1286 5810
intro 5811
dne 5812
intro 5813
gen 5814
mp 916 5685 5815
intro 5816
imp 940 89
all 5818
imp 5819 89
imp 888 5820
all 5821
imp 913 89
all 5823
imp 5824 89
ind 888
spec 5823 51 1286
mp 301 5827 1286
intro 5828
mp 5825 5826 5829
imp 4799 89
all 5831
imp 5832 89
spec 5831 58 1286
s 1294
+ 5835 1
= 5836 4750
imp 5837 89
all 5838
imp 5839 89
+ 4755 1294
= 17 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
imp 5840 5846
imp 5847 89
imp 5848 89
imp 4747 5849
imp 5850 89
imp 5851 89
imp 247 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 974 5860
spec 884 5 1286
spec 5861 1 5862
mp 843 5863 1286
mp 882 5834 5864
intro 5865
mp 5833 1286 5866
intro 5867
gen 5868
mp 887 1286 5869
intro 5870
dne 5871
intro 5872
gen 5873
mp 5822 5830 5874
mp 889 5817 5875
intro 5876
* 634 127
s 5878
+ 5879 1
= 5880 4750
imp 5881 89
all 5882
imp 5883 89
+ 4755 5878
= 17 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 5884 5890
imp 5891 89
imp 5892 89
imp 4747 5893
imp 5894 89
imp 5895 89
imp 247 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
* 844 435
s 5905
+ 5906 1
= 5907 4865
imp 5908 89
all 5909
imp 5910 89
+ 4870 5905
= 17 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 5911 5917
imp 5918 89
imp 5919 89
imp 4862 5920
imp 5921 89
imp 5922 89
imp 247 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
= 7 452
imp 5932 89
all 5933
imp 5934 89
* 1 452
+ 5936 5
= 583 5937
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 5935 5942
imp 5943 89
imp 5944 266
imp 4859 5945
all 5946
all 5947
imp 5948 89
imp 5919 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 599 266
imp 4969 5957
all 5958
all 5959
imp 5960 89
imp 4988 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
* 369 17
= 794 763
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 760 5975
imp 5976 89
imp 5977 266
imp 754 5978
all 5979
all 5980
imp 5981 89
imp 750 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
all 5990
all 5991
spec 786 5 1286
spec 5992 1 5993
spec 784 369 5994
spec 5969 5970 5995
* 1018 583
s 5997
+ 5998 1
= 5999 4975
imp 6000 89
all 6001
imp 6002 89
+ 4980 5997
= 17 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6003 6009
imp 6010 89
imp 6011 89
imp 4972 6012
imp 6013 89
imp 6014 89
imp 247 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
= 169 1348
imp 6024 89
all 6025
imp 6026 89
imp 6027 286
all 6028
all 6029
* 1218 590
s 6031
+ 6032 1
s 1218
* 6034 5
s 6035
= 6033 6036
imp 6037 89
all 6038
imp 6039 89
* 1 6036
+ 6041 6031
= 17 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 6040 6047
imp 6048 89
imp 6049 89
imp 6030 6050
imp 6051 89
imp 6052 89
imp 247 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
= 112 240
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 238 6066
imp 6067 89
= 435 278
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 276 6073
imp 6074 89
imp 5242 6075
imp 4969 6076
all 6077
all 6078
= 112 6004
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
imp 6003 6084
imp 6085 89
imp 6086 89
imp 6079 6087
imp 6088 89
imp 6089 89
imp 6068 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
spec 6059 5 1286
spec 6093 1 1286
= 232 5716
imp 6098 89
all 6099
imp 6100 89
+ 5721 51
= 127 6102
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
imp 6101 6107
imp 6108 89
= 302 844
imp 6110 89
all 6111
imp 6112 89
= 302 1018
imp 6114 89
all 6115
imp 6116 89
s 4251
= 7 6118
imp 6119 89
all 6120
imp 6121 89
* 1 6118
+ 6123 5
= 435 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6122 6129
imp 6130 89
imp 6131 5711
imp 6117 6132
spec 5947 0 1286
spec 6133 51 6134
spec 306 435 1286
mp 6113 6135 6136
mp 6109 6137 1286
mp 247 1286 6138
= 5 590
imp 6140 89
* 270 435
s 6142
= 269 6143
imp 6144 89
all 6145
imp 6146 89
* 1 6143
+ 6148 267
= 583 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6147 6154
imp 6155 89
+ 270 1
= 6157 1218
imp 6158 89
all 6159
imp 6160 89
+ 5363 1
= 6162 1183
imp 6163 89
all 6164
imp 6165 89
* 5363 583
s 6167
= 7 6168
imp 6169 89
all 6170
imp 6171 89
* 1 6168
+ 6173 5
= 590 6174
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
imp 6172 6179
imp 6180 89
* 5363 127
s 6182
= 7 6183
imp 6184 89
all 6185
imp 6186 89
* 1 6183
+ 6188 5
= 435 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6187 6194
imp 6195 89
imp 6181 6196
imp 6166 6197
imp 770 5944
imp 6027 6199
all 6200
spec 6201 6 1286
spec 6198 58 6202
= 6162 6
imp 6204 89
all 6205
imp 6206 89
imp 5416 6207
spec 175 6 1286
spec 6208 590 6209
mp 1112 6210 1286
mp 6161 6203 6211
= 736 794
imp 6213 89
all 6214
imp 6215 89
* 369 583
s 6217
= 7 6218
imp 6219 89
all 6220
imp 6221 89
* 1 6218
+ 6223 5
= 590 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6222 6229
imp 6230 89
= 5362 6168
imp 6232 89
all 6233
imp 6234 89
+ 6173 1288
= 590 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 6235 6241
imp 6242 89
imp 6231 6243
imp 6216 6244
* 270 590
s 6246
= 269 6247
imp 6248 89
all 6249
imp 6250 89
* 1 6247
+ 6252 267
= 761 6253
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 6251 6258
imp 6259 89
imp 770 6260
imp 1214 6261
all 6262
spec 6263 5 1286
spec 6245 1 6264
mp 1112 6265 1286
all 6201
imp 2859 804
all 6268
all 6269
= 736 1183
imp 6271 89
all 6272
imp 6273 89
imp 695 6231
imp 6274 6275
imp 6270 6276
* 168 794
s 6278
= 7 6279
imp 6280 89
all 6281
imp 6282 89
* 1 6279
+ 6284 5
= 1032 6285
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 6283 6290
imp 6291 89
imp 6292 770
imp 3117 6293
all 6294
all 6295
imp 5944 770
imp 6027 6297
imp 6296 6298
all 6299
* 168 1032
s 6301
= 7 6302
imp 6303 89
all 6304
imp 6305 89
* 1 6302
+ 6307 5
= 1175 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 6306 6313
imp 6314 89
imp 6315 803
imp 582 6316
all 6317
all 6318
imp 599 803
imp 811 6320
imp 6319 6321
all 6322
all 6323
* 168 1175
s 6325
= 7 6326
imp 6327 89
all 6328
imp 6329 89
* 1 6326
+ 6331 5
= 1080 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 6330 6337
imp 6338 89
= 1032 592
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 589 6344
imp 6345 89
imp 6339 6346
imp 582 6347
all 6348
all 6349
= 761 714
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 712 6355
imp 6356 89
imp 6357 6292
imp 811 6358
imp 6350 6359
all 6360
all 6361
all 6362
* 168 1080
s 6364
= 7 6365
imp 6366 89
all 6367
imp 6368 89
* 1 6365
+ 6370 5
= 1043 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6369 6376
imp 6377 89
imp 6378 599
imp 582 6379
all 6380
all 6381
imp 818 6315
imp 811 6383
imp 6382 6384
all 6385
all 6386
all 6387
all 6388
= 1072 796
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 793 6394
imp 6395 89
imp 6396 599
imp 582 6397
all 6398
all 6399
= 1080 592
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 589 6405
imp 6406 89
imp 818 6407
imp 811 6408
imp 6400 6409
all 6410
all 6411
all 6412
all 6413
all 6414
spec 827 435 1286
spec 6415 127 6416
spec 6389 112 6417
spec 6363 17 6418
spec 6324 1018 6419
spec 6300 5 6420
spec 6277 1 6421
mp 6267 6422 1286
mp 4859 6423 1286
mp 266 6424 1286
mp 5944 6266 6425
mp 6156 6212 6426
intro 6427
= 25 761
imp 6429 89
all 6430
imp 6431 89
imp 4835 89
imp 6433 5416
imp 121 6434
spec 210 5 1286
spec 6435 590 6436
= 736 6
imp 6438 89
all 6439
imp 6440 89
imp 6441 121
spec 338 5 1286
spec 6442 590 6443
mp 4859 6444 1286
mp 6432 6437 6445
mp 6141 6446 1286
mp 1112 6428 6447
mp 285 1286 6448
intro 6449
* 6 17
s 6451
+ 6452 1
s 6
* 6454 127
s 6455
= 6453 6456
imp 6457 89
all 6458
imp 6459 89
* 1 6456
+ 6461 6451
= 435 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 6460 6467
imp 6468 89
subst 5154 5 590 1286 5156
+ 1185 1
* 2865 127
s 6472
= 6471 6473
imp 6474 89
all 6475
imp 6476 89
* 1 6473
+ 6478 1184
= 435 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6477 6484
imp 6485 89
s 1452
= 7 6487
imp 6488 89
all 6489
imp 6490 89
* 1 6487
+ 6492 5
= 127 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6491 6498
imp 6499 89
= 1019 6487
imp 6501 89
all 6502
imp 6503 89
+ 6492 590
= 127 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 6504 6510
imp 6511 89
= 2302 2863
imp 6513 89
all 6514
imp 6515 89
* 1 2863
+ 6517 761
= 435 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 6516 6523
imp 6524 89
= 7 2863
imp 6526 89
all 6527
imp 6528 89
+ 6517 5
= 435 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6529 6535
imp 6536 89
imp 6537 4413
imp 6525 6538
s 3290
= 169 6540
imp 6541 89
all 6542
imp 6543 89
* 1 6540
+ 6545 17
= 583 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 6544 6551
imp 6552 89
= 7 6540
imp 6554 89
all 6555
imp 6556 89
+ 6545 5
= 583 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6557 6563
imp 6564 89
imp 6565 104
imp 6553 6566
all 6567
= 169 6218
imp 6569 89
all 6570
imp 6571 89
+ 6223 17
= 590 6573
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
imp 6572 6578
imp 6579 89
imp 6231 104
imp 6580 6581
all 6582
all 6583
= 761 533
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 531 6589
imp 6590 89
= 761 688
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 687 6596
imp 6597 89
imp 6598 104
imp 6591 6599
all 6600
all 6601
all 6602
spec 701 112 1286
spec 6603 17 6604
spec 6584 590 6605
spec 6568 583 6606
spec 6539 1 6607
s 1419
= 1019 6609
imp 6610 89
all 6611
imp 6612 89
* 1 6609
+ 6614 590
= 583 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6613 6620
imp 6621 89
= 2302 1218
imp 6623 89
all 6624
imp 6625 89
= 1944 1183
imp 6627 89
all 6628
imp 6629 89
s 1426
= 7 6631
imp 6632 89
all 6633
imp 6634 89
* 1 6631
+ 6636 5
= 590 6637
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 6635 6642
imp 6643 89
imp 6644 6537
imp 6630 6645
spec 6201 590 1286
spec 6646 583 6647
spec 92 1018 1286
mp 6626 6648 6649
mp 6622 6650 1286
mp 6512 6608 6651
= 169 496
imp 6653 89
all 6654
imp 6655 89
* 1 496
+ 6657 17
= 435 6658
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
imp 6656 6663
imp 6664 89
subst 6665 5 590 1286 1286
mp 6500 6652 6666
subst 6486 583 1 6667 1286
subst 6469 590 5 6470 6668
mp 285 1286 6669
intro 6670
mp 6141 6450 6671
intro 6672
dne 6673
intro 6674
intro 6675
gen 6676
gen 6677
mp 4862 1286 6678
mp 5919 6679 1286
intro 6680
mp 5922 6139 6681
intro 6682
mp 5925 6097 6683
intro 6684
mp 6095 6096 6685
intro 6686
intro 6687
mp 5948 1286 1286
intro 6689
intro 6690
mp 5950 1286 6691
intro 6692
dne 6693
mp 5948 6688 6694
intro 6695
mp 5919 1286 1286
intro 6697
intro 6698
mp 5950 1286 6699
intro 6700
dne 6701
mp 5919 6696 6702
intro 6703
mp 5951 6704 1286
mp 6061 1286 6705
intro 6706
gen 6707
mp 5953 1286 6708
intro 6709
dne 6710
mp 6023 1286 6711
intro 6712
gen 6713
mp 5956 5996 6714
intro 6715
dne 6716
intro 6717
mp 750 1286 1286
intro 6719
intro 6720
mp 833 1286 6721
intro 6722
dne 6723
mp 750 6718 6724
intro 6725
mp 831 1286 1286
intro 6727
intro 6728
mp 833 1286 6729
intro 6730
dne 6731
mp 831 6726 6732
intro 6733
mp 834 1286 1286
intro 6735
intro 6736
mp 836 1286 6737
intro 6738
dne 6739
mp 834 6734 6740
intro 6741
mp 836 1286 5662
intro 6743
dne 6744
mp 247 6742 6745
intro 6746
mp 837 6747 1286
mp 5931 1286 6748
intro 6749
gen 6750
mp 839 1286 6751
intro 6752
dne 6753
mp 5904 1286 6754
intro 6755
gen 6756
mp 842 1286 6757
intro 6758
dne 6759
intro 6760
gen 6761
gen 6762
mp 885 5877 6763
intro 6764
* 369 590
s 6766
= 7 6767
imp 6768 89
all 6769
imp 6770 89
* 1 6767
+ 6772 5
= 761 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6771 6778
imp 6779 89
imp 6780 89
all 6781
imp 803 89
all 6783
imp 6784 89
= 1032 259
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 257 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
all 6795
spec 406 583 1286
spec 6796 435 6797
spec 6785 5 6798
= 169 6767
imp 6800 89
all 6801
imp 6802 89
+ 6772 17
= 761 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 6803 6809
imp 6810 89
* 632 761
s 6812
= 7 6813
imp 6814 89
all 6815
imp 6816 89
* 1 6813
+ 6818 5
= 794 6819
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 6817 6824
imp 6825 89
* 632 583
s 6827
= 169 6828
imp 6829 89
all 6830
imp 6831 89
* 1 6828
+ 6833 17
= 590 6834
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 6832 6839
imp 6840 89
= 7 6828
imp 6842 89
all 6843
imp 6844 89
+ 6833 5
= 590 6846
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 6845 6851
imp 6852 89
imp 6853 104
imp 6841 6854
* 634 590
s 6856
= 169 6857
imp 6858 89
all 6859
imp 6860 89
* 1 6857
+ 6862 17
= 761 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6861 6868
imp 6869 89
= 7 6857
imp 6871 89
all 6872
imp 6873 89
+ 6862 5
= 761 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6874 6880
imp 6881 89
imp 6882 104
imp 6870 6883
all 6884
* 369 761
s 6886
= 169 6887
imp 6888 89
all 6889
imp 6890 89
* 1 6887
+ 6892 17
= 794 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6891 6898
imp 6899 89
= 7 6887
imp 6901 89
all 6902
imp 6903 89
+ 6892 5
= 794 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6904 6910
imp 6911 89
imp 6912 104
imp 6900 6913
all 6914
all 6915
= 1032 533
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 531 6921
imp 6922 89
= 1032 688
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 687 6928
imp 6929 89
imp 6930 104
imp 6923 6931
all 6932
all 6933
all 6934
spec 701 435 1286
spec 6935 127 6936
spec 6916 17 6937
spec 6885 1 6938
spec 6855 5 6939
= 736 127
imp 6941 89
all 6942
imp 6943 89
= 633 435
imp 6945 89
all 6946
imp 6947 89
imp 6826 6853
imp 6948 6949
imp 754 6293
all 6951
spec 6952 17 1286
spec 6950 1 6953
mp 6944 6954 1286
mp 6780 6955 1286
mp 5361 6940 6956
mp 5550 6957 1286
subst 6826 1 5 6958 1286
mp 6811 1286 6959
intro 6960
gen 6961
mp 6782 6799 6962
intro 6963
dne 6964
intro 6965
intro 6966
intro 6967
gen 6968
gen 6969
gen 6970
gen 6971
gen 6972
gen 6973
gen 6974
mp 828 6765 6975
intro 6976
imp 434 354
imp 315 6978
all 6979
+ 435 17
+ 6981 1
= 6982 5
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 6980 6987
imp 6988 89
imp 6989 89
imp 315 6990
imp 6991 89
imp 6992 89
all 6993
+ 583 112
+ 6995 1
= 6996 5
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 357 7001
imp 7002 89
imp 7003 89
imp 315 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
spec 367 113 1286
spec 7009 5 7010
imp 803 266
imp 944 7012
all 7013
all 7014
imp 7015 89
imp 1000 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 770 721
imp 754 7025
all 7026
all 7027
imp 7028 89
all 7029
= 4257 5
imp 7031 89
all 7032
imp 7033 89
= 8 435
imp 7035 89
all 7036
imp 7037 89
imp 7038 354
imp 315 7039
all 7040
= 1026 5
imp 7042 89
all 7043
imp 7044 89
imp 803 721
imp 944 7046
all 7047
all 7048
imp 7049 89
all 7050
imp 7051 89
imp 7045 7052
imp 7041 7053
imp 315 7054
= 3696 5
imp 7056 89
all 7057
imp 7058 89
imp 6292 721
imp 582 7060
all 7061
all 7062
imp 7063 89
all 7064
imp 7065 89
imp 7059 7066
imp 357 7067
imp 315 7068
all 7069
= 1175 592
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 589 7075
imp 7076 89
imp 7077 721
imp 582 7078
all 7079
all 7080
imp 7081 89
all 7082
imp 7083 89
imp 5412 7084
imp 357 7085
imp 315 7086
all 7087
all 7088
spec 734 127 1286
spec 7089 112 7090
spec 7070 17 7091
spec 7055 1 7092
mp 315 7093 1286
mp 6980 7094 1286
= 4257 6981
imp 7096 89
all 7097
imp 7098 89
= 1026 6995
imp 7100 89
all 7101
imp 7102 89
imp 7000 7045
imp 7103 7104
= 3696 17
imp 7106 89
all 7107
imp 7108 89
imp 108 7059
imp 7109 7110
all 7111
+ 127 5
spec 125 127 1286
spec 7112 7113 7114
spec 7105 1 7115
= 7113 7113
spec 7097 5 1286
refl 7113
law 7119
mp 7117 7118 7120
intro 7121
mp 7099 7116 7122
mp 6986 7123 1286
mp 7034 7095 7124
= 1042 1117
imp 7126 89
all 7127
imp 7128 89
+ 1122 435
= 17 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 7129 7135
imp 7136 89
imp 6292 266
imp 1112 7138
all 7139
all 7140
imp 7141 89
imp 7137 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
= 633 5835
imp 7151 89
all 7152
imp 7153 89
* 1 5835
+ 7155 127
= 5 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7154 7161
imp 7162 89
= 127 5937
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 5935 7168
imp 7169 89
= 112 5937
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 5935 7175
imp 7176 89
imp 7170 7177
imp 944 7178
all 7179
all 7180
imp 7181 89
imp 7163 7182
imp 7183 89
imp 7184 89
all 7185
imp 7038 487
imp 315 7187
all 7188
= 8 583
imp 7190 89
all 7191
imp 7192 89
imp 7193 568
imp 315 7194
all 7195
s 1418
= 169 7197
imp 7198 89
all 7199
imp 7200 89
* 1 7197
+ 7202 17
= 5 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7201 7208
imp 7209 89
= 435 592
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 589 7215
imp 7216 89
imp 7217 606
imp 1112 7218
all 7219
all 7220
imp 7221 89
imp 7210 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 350 7227
imp 7196 7228
imp 564 7229
imp 350 439
imp 315 7231
all 7232
= 5 5543
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 5542 7238
imp 7239 89
= 583 763
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 760 7245
imp 7246 89
= 112 763
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 760 7252
imp 7253 89
imp 7247 7254
imp 582 7255
all 7256
all 7257
imp 7258 89
imp 7240 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 434 7264
imp 7233 7265
imp 430 7266
all 7267
spec 622 1 1286
spec 621 5 7269
spec 7268 112 7270
spec 7230 17 7271
mp 311 7272 1286
mp 7189 7273 1286
= 6996 17
imp 7275 89
all 7276
imp 7277 89
= 113 6995
imp 7279 89
all 7280
imp 7281 89
+ 590 127
= 128 7283
imp 7284 89
all 7285
imp 7286 89
+ 7283 1
= 7288 5
imp 7289 89
all 7290
imp 7291 89
imp 7292 706
imp 7287 7293
= 4257 17
imp 7295 89
all 7296
imp 7297 89
imp 108 7034
imp 7298 7299
all 7300
spec 125 17 1286
spec 7301 6981 7302
spec 7294 5 7303
+ 17 435
= 7305 6981
spec 7280 435 1286
+ 1 112
= 113 7308
spec 15 17 1286
spec 7309 435 7310
mp 7306 7307 7311
intro 7312
mp 7282 7304 7313
mp 7278 7314 1286
mp 117 7274 7315
= 1913 4899
imp 7317 89
all 7318
imp 7319 89
+ 4904 583
= 17 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7320 7326
imp 7327 89
imp 6315 266
imp 4894 7329
all 7330
all 7331
imp 7332 89
imp 7328 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
spec 7339 1 1286
imp 803 7177
imp 944 7343
all 7344
all 7345
imp 7346 89
imp 7163 7347
imp 7348 89
spec 7145 17 1286
mp 7163 1286 1286
= 435 6224
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 6222 7356
imp 7357 89
= 127 6224
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
imp 6222 7363
imp 7364 89
imp 7358 7365
imp 5408 7366
= 435 763
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 760 7372
imp 7373 89
imp 7247 7374
imp 4894 7375
all 7376
spec 7377 5 1286
spec 7367 1 7378
mp 944 7379 1286
* 369 794
s 7381
= 7 7382
imp 7383 89
all 7384
imp 7385 89
* 1 7382
+ 7387 5
= 1032 7388
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 7386 7393
imp 7394 89
imp 7395 7358
imp 5408 7396
imp 6315 7247
imp 4894 7398
all 7399
spec 7400 5 1286
spec 7397 1 7401
mp 944 7402 1286
mp 803 7403 1286
mp 7170 7380 7404
intro 7405
intro 7406
gen 7407
gen 7408
mp 7346 7351 7409
intro 7410
mp 7349 7350 7411
intro 7412
mp 7147 7342 7413
intro 7414
intro 7415
mp 7181 1286 1286
intro 7417
intro 7418
mp 7183 1286 7419
intro 7420
dne 7421
mp 7181 7416 7422
intro 7423
intro 7351
intro 7425
mp 7183 1286 7426
intro 7427
dne 7428
mp 7163 7424 7429
intro 7430
mp 7184 7431 1286
mp 7341 1286 7432
intro 7433
gen 7434
mp 7186 7316 7435
intro 7436
dne 7437
mp 7150 1286 7438
intro 7439
gen 7440
mp 7030 7125 7441
intro 7442
dne 7443
intro 7444
mp 6986 1286 1286
intro 7446
intro 7447
mp 6988 1286 7448
intro 7449
dne 7450
mp 6986 7445 7451
intro 7452
mp 6980 1286 1286
intro 7454
intro 7455
mp 6988 1286 7456
intro 7457
dne 7458
mp 6980 7453 7459
intro 7460
mp 6989 1286 1286
intro 7462
intro 7463
mp 6991 1286 7464
intro 7465
dne 7466
mp 6989 7461 7467
intro 7468
mp 315 1286 1286
intro 7470
intro 7471
mp 6991 1286 7472
intro 7473
dne 7474
mp 315 7469 7475
intro 7476
mp 6992 7477 1286
mp 7024 1286 7478
intro 7479
gen 7480
mp 6994 7011 7481
intro 7482
dne 7483
gen 7484
gen 7485
gen 7486
gen 7487
mp 787 6977 7488
intro 7489
= 169 127
imp 7491 89
all 7492
imp 7493 89
imp 770 7177
imp 7494 7495
all 7496
all 7497
imp 7498 89
all 7499
imp 7500 89
imp 350 7501
all 7502
= 25 17
imp 7504 89
all 7505
imp 7506 89
spec 7502 5 1286
spec 92 5 1286
mp 7507 7508 7509
intro 7510
= 169 632
imp 7512 89
all 7513
imp 7514 89
imp 7515 7495
all 7516
all 7517
imp 7518 89
all 7519
imp 7520 89
imp 494 7521
imp 7502 7522
all 7523
= 2 17
imp 7525 89
all 7526
imp 7527 89
imp 251 722
all 7529
all 7530
imp 7531 89
all 7532
imp 7533 89
imp 7528 7534
ind 7502
= 0 259
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 257 7541
imp 7542 89
imp 5944 7543
imp 251 7544
all 7545
all 7546
spec 7532 0 1286
= 169 17
imp 7549 89
all 7550
imp 7551 89
spec 181 5 1286
= 736 0
imp 7554 89
all 7555
imp 7556 89
imp 97 5416
imp 7557 7558
spec 5429 0 5430
spec 7559 5 7560
mp 251 7561 1286
spec 97 5 1286
mp 7528 7562 7563
mp 7552 7553 7564
intro 7565
dne 7566
intro 7567
intro 7568
gen 7569
gen 7570
mp 7547 7548 7571
intro 7572
intro 7573
mp 7535 7536 7574
mp 350 1286 1286
= 169 634
imp 7577 89
all 7578
imp 7579 89
imp 803 606
imp 7580 7581
all 7582
all 7583
imp 7584 89
all 7585
imp 7586 89
imp 6231 89
all 7588
imp 770 89
all 7590
imp 7591 89
= 794 259
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 257 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
all 7602
spec 406 435 1286
spec 7603 127 7604
spec 7592 5 7605
imp 6292 7254
imp 848 7607
all 7608
all 7609
imp 7610 89
all 7611
imp 7612 89
* 632 435
s 7614
= 169 7615
imp 7616 89
all 7617
imp 7618 89
* 1 7615
+ 7620 17
= 5 7621
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 7619 7626
imp 7627 89
imp 7374 7254
imp 754 7629
all 7630
all 7631
imp 7632 89
imp 7628 7633
imp 7634 89
imp 7635 89
all 7636
= 302 435
imp 7638 89
all 7639
imp 7640 89
= 59 583
imp 7642 89
all 7643
imp 7644 89
imp 7038 7645
imp 315 7646
all 7647
* 634 583
s 7649
= 169 7650
imp 7651 89
all 7652
imp 7653 89
* 1 7650
+ 7655 17
= 5 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 7654 7661
imp 7662 89
= 583 796
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 793 7668
imp 7669 89
= 112 796
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 793 7675
imp 7676 89
imp 7670 7677
imp 944 7678
all 7679
all 7680
imp 7681 89
imp 7663 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7038 7687
imp 7648 7688
imp 7641 7689
= 302 583
imp 7691 89
all 7692
imp 7693 89
= 59 590
imp 7695 89
all 7696
imp 7697 89
imp 350 7698
imp 315 7699
all 7700
= 5 6804
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 6803 7706
imp 7707 89
= 590 6285
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 6283 7713
imp 7714 89
= 112 6285
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 6283 7720
imp 7721 89
imp 7715 7722
imp 582 7723
all 7724
all 7725
imp 7726 89
imp 7708 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7193 7732
imp 7701 7733
imp 7694 7734
all 7735
= 761 592
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 589 7741
imp 7742 89
imp 7743 606
imp 582 7744
all 7745
all 7746
imp 7747 89
imp 578 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 350 7753
imp 571 7754
imp 564 7755
all 7756
all 7757
spec 622 5 1286
spec 7758 112 7759
spec 7736 17 7760
spec 7690 1 7761
mp 430 7762 1286
= 8 590
imp 7764 89
all 7765
imp 7766 89
imp 7767 7645
imp 315 7768
spec 7769 1 1286
mp 315 7770 1286
= 128 583
imp 7772 89
all 7773
imp 7774 89
= 25 435
imp 7776 89
all 7777
imp 7778 89
imp 7034 108
imp 7779 7780
spec 125 1 1286
spec 124 112 7782
spec 7781 435 7783
mp 434 7784 1286
mp 7775 7785 1286
mp 7193 7771 7786
intro 7787
intro 7788
gen 7789
mp 442 7763 7790
= 3696 127
imp 7792 89
all 7793
imp 7794 89
imp 5412 108
imp 6432 7796
spec 124 583 7782
spec 7797 112 7798
* 632 590
s 7800
= 7 7801
imp 7802 89
all 7803
imp 7804 89
* 1 7801
+ 7806 5
= 761 7807
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 7805 7812
imp 7813 89
= 8 761
imp 7815 89
all 7816
imp 7817 89
imp 7814 7818
= 8 794
imp 7820 89
all 7821
imp 7822 89
imp 803 7823
all 7824
= 8 1032
imp 7826 89
all 7827
imp 7828 89
imp 6792 7829
all 7830
all 7831
spec 627 583 1286
spec 7832 435 7833
spec 7825 17 7834
spec 7819 1 7835
mp 6231 7836 1286
mp 7767 7799 7837
mp 7795 7838 1286
mp 434 7791 7839
imp 6315 7677
imp 4744 7841
all 7842
all 7843
imp 7844 89
all 7845
imp 7846 89
spec 7845 1 1286
= 5 435
imp 7849 89
= 736 590
imp 7851 89
all 7852
imp 7853 89
= 583 6905
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 6904 7859
imp 7860 89
= 127 6905
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 6904 7866
imp 7867 89
imp 7861 7868
imp 7854 7869
= 435 6285
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 6283 7875
imp 7876 89
imp 7715 7877
imp 1112 7878
all 7879
spec 7880 5 1286
spec 7870 1 7881
mp 754 7882 1286
* 369 1032
s 7884
= 7 7885
imp 7886 89
all 7887
imp 7888 89
* 1 7885
+ 7890 5
= 1175 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7889 7896
imp 7897 89
imp 7898 7861
imp 7854 7899
imp 6339 7715
imp 1112 7901
all 7902
spec 7903 5 1286
spec 7900 1 7904
mp 754 7905 1286
mp 6292 7906 1286
mp 7374 7883 7907
intro 7908
= 25 583
imp 7910 89
all 7911
imp 7912 89
spec 6435 435 6436
spec 6442 435 6443
mp 848 7915 1286
mp 7913 7914 7916
mp 7850 7917 1286
mp 754 7909 7918
mp 7254 1286 7919
intro 7920
* 6 761
s 7922
= 169 7923
imp 7924 89
all 7925
imp 7926 89
* 1 7923
+ 7928 17
= 127 7929
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 7927 7934
imp 7935 89
subst 5154 5 435 1286 5156
* 844 794
s 7938
= 7 7939
imp 7940 89
all 7941
imp 7942 89
* 1 7939
+ 7944 5
= 1032 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 7943 7950
imp 7951 89
* 1018 761
s 7953
= 7 7954
imp 7955 89
all 7956
imp 7957 89
* 1 7954
+ 7959 5
= 127 7960
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 7958 7965
imp 7966 89
= 633 7939
imp 7968 89
all 7969
imp 7970 89
+ 7944 127
= 1032 7972
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 7971 7977
imp 7978 89
* 1018 1032
s 7980
= 1042 7981
imp 7982 89
all 7983
imp 7984 89
* 1 7981
+ 7986 435
= 1175 7987
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 7985 7992
imp 7993 89
= 7 7981
imp 7995 89
all 7996
imp 7997 89
+ 7986 5
= 1175 7999
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 7998 8004
imp 8005 89
imp 8006 5014
imp 7994 8007
* 1218 1175
s 8009
= 169 8010
imp 8011 89
all 8012
imp 8013 89
* 1 8010
+ 8015 17
= 1080 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8014 8021
imp 8022 89
= 7 8010
imp 8024 89
all 8025
imp 8026 89
+ 8015 5
= 1080 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8027 8033
imp 8034 89
imp 8035 104
imp 8023 8036
all 8037
* 369 1080
s 8039
= 169 8040
imp 8041 89
all 8042
imp 8043 89
* 1 8040
+ 8045 17
= 1043 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 8044 8051
imp 8052 89
= 7 8040
imp 8054 89
all 8055
imp 8056 89
+ 8045 5
= 1043 8058
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 8057 8063
imp 8064 89
imp 8065 104
imp 8053 8066
all 8067
all 8068
= 1072 533
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
imp 531 8074
imp 8075 89
= 1072 688
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
imp 687 8081
imp 8082 89
imp 8083 104
imp 8076 8084
all 8085
all 8086
all 8087
spec 701 794 1286
spec 8088 761 8089
spec 8069 435 8090
spec 8038 112 8091
spec 8008 1 8092
mp 7979 8093 1286
mp 7952 8094 1286
subst 7967 112 1 8095 1286
intro 8096
* 6 1032
s 8098
= 169 8099
imp 8100 89
all 8101
imp 8102 89
* 1 8099
+ 8104 17
= 1175 8105
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 8103 8110
imp 8111 89
subst 4453 435 5 7937 4514
subst 8112 5 435 8113 1286
mp 7952 8097 8114
subst 7936 435 5 7937 8115
mp 7254 1286 8116
intro 8117
mp 7850 7921 8118
intro 8119
dne 8120
intro 8121
intro 8122
gen 8123
gen 8124
mp 7610 7848 8125
intro 8126
intro 8127
mp 7632 1286 1286
intro 8129
intro 8130
mp 7634 1286 8131
intro 8132
dne 8133
mp 7632 8128 8134
intro 8135
mp 7628 1286 1286
intro 8137
intro 8138
mp 7634 1286 8139
intro 8140
dne 8141
mp 7628 8136 8142
intro 8143
mp 7635 8144 1286
mp 7847 1286 8145
intro 8146
gen 8147
mp 7637 7840 8148
intro 8149
dne 8150
mp 7613 1286 8151
intro 8152
gen 8153
mp 7589 7606 8154
intro 8155
dne 8156
mp 7587 1286 8157
intro 8158
gen 8159
mp 7500 7576 8160
intro 8161
dne 8162
intro 8163
= 25 168
imp 8165 89
all 8166
imp 8167 89
imp 186 108
imp 8168 8169
spec 124 193 7782
spec 8170 17 8171
spec 102 1 1286
mp 102 8172 8173
mp 494 8174 1286
mp 350 8164 8175
intro 8176
intro 8177
gen 8178
mp 7524 7575 8179
mp 7503 7511 8180
intro 8181
intro 8182
intro 8183
gen 8184
gen 8185
gen 8186
gen 8187
mp 735 7490 8188
intro 8189
+ 541 5
= 8191 435
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 687 8196
imp 8197 89
+ 541 17
= 8199 435
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 531 8204
imp 8205 89
= 736 7615
imp 8207 89
all 8208
imp 8209 89
* 7615 1
+ 8211 112
= 8212 583
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
imp 8210 8217
imp 8218 89
= 7 7615
imp 8220 89
all 8221
imp 8222 89
+ 8211 5
= 8224 583
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 8223 8229
imp 8230 89
imp 8231 4835
imp 8219 8232
* 7650 1
+ 8234 17
= 8235 590
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 7654 8240
imp 8241 89
= 7 7650
imp 8243 89
all 8244
imp 8245 89
+ 8234 5
= 8247 590
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8246 8252
imp 8253 89
imp 8254 104
imp 8242 8255
all 8256
= 658 761
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 657 8262
imp 8263 89
= 375 761
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 373 8269
imp 8270 89
imp 8271 104
imp 8264 8272
all 8273
all 8274
spec 677 127 1286
spec 8275 252 8276
spec 8257 5 8277
spec 8233 1 8278
+ 7620 5
= 583 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 8223 8285
imp 8286 89
imp 8287 8231
* 585 1
+ 8289 5
= 8290 590
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 589 8295
imp 8296 89
imp 599 8297
all 8298
= 761 259
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 257 8304
imp 8305 89
= 389 761
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 257 8311
imp 8312 89
imp 8306 8313
all 8314
all 8315
spec 682 127 1286
spec 8316 112 8317
spec 8299 17 8318
spec 8288 5 8319
mp 540 8320 1286
mp 8206 8279 8321
spec 8288 1 8319
mp 695 8323 1286
mp 8198 8322 8324
intro 8325
intro 8326
gen 8327
gen 8328
gen 8329
gen 8330
gen 8331
mp 702 8190 8332
intro 8333
mp 257 1286 1286
intro 8335
intro 8336
mp 265 1286 8337
intro 8338
dne 8339
mp 257 1286 8340
mp 263 1286 1286
intro 8342
intro 8343
mp 265 1286 8344
intro 8345
dne 8346
spec 8201 1 1286
* 499 5
+ 8349 17
= 8350 1
subst 4518 127 259 1286 4632
= 8350 42
= 541 532
spec 66 253 1286
spec 8354 1 8355
refl 389
law 8357
subst 8353 388 258 8356 8358
subst 8351 259 127 8352 8359
mp 390 8348 8360
intro 8361
mp 8203 1286 8362
intro 8363
gen 8364
mp 262 8347 8365
intro 8366
dne 8367
mp 393 8341 8368
intro 8369
intro 8370
gen 8371
gen 8372
gen 8373
gen 8374
mp 683 8334 8375
intro 8376
imp 644 89
all 8378
+ 639 17
= 640 8380
= 4608 7308
= 127 112
imp 8382 8383
spec 4616 17 4617
spec 8384 639 8385
+ 1289 127
= 8387 1
+ 5001 112
+ 1289 112
= 8389 8390
imp 350 4835
imp 121 8392
spec 214 5 1286
spec 8393 1 8394
= 736 634
imp 8396 89
all 8397
imp 8398 89
= 633 844
imp 8400 89
all 8401
imp 8402 89
+ 948 112
= 8404 583
+ 5001 127
= 8406 583
imp 8407 204
imp 8405 8408
imp 8403 8409
= 1042 1018
imp 8411 89
all 8412
imp 8413 89
+ 1116 127
= 8415 590
* 844 1
+ 8417 435
= 8418 590
imp 8419 204
imp 8416 8420
imp 8414 8421
all 8422
= 1913 1218
imp 8424 89
all 8425
imp 8426 89
+ 4898 435
= 8428 761
* 1018 1
+ 8430 17
= 8431 761
imp 8432 204
imp 8429 8433
imp 8427 8434
all 8435
all 8436
= 633 1183
imp 8438 89
all 8439
imp 8440 89
+ 1219 112
= 8442 794
* 1218 1
+ 8444 17
= 8445 794
imp 8446 204
imp 8443 8447
imp 8441 8448
all 8449
all 8450
all 8451
= 640 1032
= 643 1032
imp 8454 204
imp 8453 8455
imp 638 8456
all 8457
all 8458
all 8459
all 8460
spec 652 435 1286
spec 8461 127 8462
spec 8452 17 8463
spec 8437 112 8464
spec 8423 1 8465
spec 8410 5 8466
mp 8399 8467 1286
mp 644 8468 1286
mp 641 8469 1286
mp 108 8395 8470
= 1042 844
imp 8472 89
all 8473
imp 8474 89
= 8387 583
= 8389 583
imp 8477 350
imp 8476 8478
imp 8475 8479
= 1913 1018
imp 8481 89
all 8482
imp 8483 89
+ 1116 435
= 8485 590
+ 8417 127
= 8487 590
imp 8488 204
imp 8486 8489
imp 8484 8490
all 8491
= 1019 1218
imp 8493 89
all 8494
imp 8495 89
+ 4898 583
= 8497 761
imp 8498 8433
imp 8496 8499
all 8500
all 8501
spec 8452 112 8463
spec 8502 17 8503
spec 8492 5 8504
spec 8480 1 8505
mp 638 8506 1286
mp 641 8507 1286
mp 644 8508 1286
mp 204 8471 8509
subst 5154 5 1 8510 5156
subst 4836 1 5 8511 4840
refl 8380
law 8513
subst 8391 5 1 8512 8514
= 1 8404
refl 643
law 8517
subst 8516 643 435 1286 8518
subst 4502 643 8380 8515 8519
subst 8388 435 8380 8520 1286
mp 8381 8386 8521
mp 5013 1286 8522
intro 8523
gen 8524
mp 8379 1286 8525
intro 8526
dne 8527
mp 37 1286 8528
intro 8529
gen 8530
mp 661 1286 8531
intro 8532
dne 8533
intro 8534
mp 669 1286 1286
intro 8536
intro 8537
mp 671 1286 8538
intro 8539
dne 8540
mp 669 8535 8541
intro 8542
mp 373 1286 1286
intro 8544
intro 8545
mp 671 1286 8546
intro 8547
dne 8548
mp 373 8543 8549
intro 8550
mp 672 8551 1286
intro 8552
mp 662 1286 1286
intro 8554
intro 8555
mp 664 1286 8556
intro 8557
dne 8558
mp 662 8553 8559
intro 8560
mp 657 1286 1286
intro 8562
intro 8563
mp 664 1286 8564
intro 8565
dne 8566
mp 657 8561 8567
intro 8568
mp 665 8569 1286
intro 8570
intro 8571
gen 8572
gen 8573
gen 8574
gen 8575
mp 678 8377 8576
intro 8577
s 8387
+ 8579 1
= 8580 8387
imp 8581 89
all 8582
imp 8583 89
spec 181 640 1286
+ 8404 1
= 8586 8387
imp 8587 89
all 8588
imp 8589 89
= 8580 8404
imp 8591 89
all 8592
imp 8593 89
+ 1292 435
s 8595
+ 8596 1
* 844 17
+ 8598 127
= 8597 8599
imp 8600 89
all 8601
imp 8602 89
+ 8599 1
= 8604 5
imp 8605 89
all 8606
imp 8607 89
= 8597 5
imp 8609 89
all 8610
imp 8611 89
imp 8608 8612
imp 8603 8613
+ 1295 583
s 8615
+ 8616 1
= 8617 17
imp 8618 89
all 8619
imp 8620 89
= 8617 5
imp 8622 89
all 8623
imp 8624 89
imp 108 8625
imp 8621 8626
all 8627
s 640
spec 125 8629 1286
spec 8628 643 8630
spec 8614 640 8631
+ 1289 634
+ 8633 1
= 8634 8404
imp 8635 89
all 8636
imp 8637 89
= 8580 8633
imp 8639 89
all 8640
imp 8641 89
+ 1292 844
= 8597 8643
imp 8644 89
all 8645
imp 8646 89
+ 8643 1
= 8648 5
imp 8649 89
all 8650
imp 8651 89
imp 8652 8612
imp 8647 8653
+ 639 632
spec 8628 8655 8630
spec 8654 643 8656
+ 1289 632
+ 8658 1
= 8659 8633
imp 8660 89
all 8661
imp 8662 89
= 8580 8658
imp 8664 89
all 8665
imp 8666 89
+ 1292 634
= 8597 8668
imp 8669 89
all 8670
imp 8671 89
+ 8668 1
= 8673 5
imp 8674 89
all 8675
imp 8676 89
imp 8677 8612
imp 8672 8678
+ 639 369
spec 8628 8680 8630
spec 8679 8655 8681
= 8629 8680
= 8579 1
imp 8684 8612
spec 110 8629 1286
spec 8685 8680 8686
= 1 8658
addS 639 112
law 8689
refl 8680
law 8691
subst 8688 8680 8629 8690 8692
mp 8683 8687 8693
mp 8667 8682 8694
+ 1289 1
= 8696 1289
imp 8697 89
all 8698
imp 8699 89
+ 1292 1
= 8701 1292
imp 8702 89
all 8703
imp 8704 89
= 1042 5
imp 8706 89
all 8707
imp 8708 89
+ 1292 5
= 8673 8710
imp 8711 89
all 8712
imp 8713 89
imp 8709 8714
imp 8705 8715
+ 1295 1
= 8717 1295
imp 8718 89
all 8719
imp 8720 89
+ 1295 17
+ 8722 1
+ 1295 5
= 8723 8724
imp 8725 89
all 8726
imp 8727 89
imp 108 8728
imp 8721 8729
all 8730
+ 1419 1
= 8732 112
imp 8733 89
all 8734
imp 8735 89
+ 1419 17
+ 8737 1
= 8738 135
imp 8739 89
all 8740
imp 8741 89
imp 108 8742
imp 8736 8743
all 8744
all 8745
spec 144 639 1286
spec 8746 639 8747
spec 8731 369 8748
spec 8716 632 8749
spec 92 639 1286
mp 8700 8750 8751
mp 638 8752 1286
mp 8663 8695 8753
mp 8642 8657 8754
+ 948 1
= 8756 8404
imp 8757 89
all 8758
imp 8759 89
= 8634 948
imp 8761 89
all 8762
imp 8763 89
= 8648 8598
imp 8765 89
all 8766
imp 8767 89
+ 8598 1
= 8769 5
imp 8770 89
all 8771
imp 8772 89
imp 8773 8652
imp 8768 8774
+ 1295 1018
+ 8776 1
= 8777 17
imp 8778 89
all 8779
imp 8780 89
= 8777 5
imp 8782 89
all 8783
imp 8784 89
imp 108 8785
imp 8781 8786
all 8787
spec 125 8655 1286
spec 8788 642 8789
spec 8775 643 8790
* 634 168
+ 8792 1
= 8793 948
imp 8794 89
all 8795
imp 8796 89
= 8634 8792
imp 8798 89
all 8799
imp 8800 89
* 844 369
= 8648 8802
imp 8803 89
all 8804
imp 8805 89
+ 8802 1
= 8807 5
imp 8808 89
all 8809
imp 8810 89
imp 8811 8652
imp 8806 8812
* 632 6
spec 8788 8814 8789
spec 8813 642 8815
= 8655 8814
= 8633 1
imp 8818 8652
spec 110 8655 1286
spec 8819 8814 8820
= 1 8792
mulS 632 5
law 8823
refl 8814
law 8825
subst 8822 8814 8655 8824 8826
mp 8817 8821 8827
mp 8801 8816 8828
= 8807 1116
imp 8830 89
all 8831
imp 8832 89
imp 5416 8833
imp 5587 8834
= 1019 1018
imp 8836 89
all 8837
imp 8838 89
+ 1448 1
= 8840 4898
imp 8841 89
all 8842
imp 8843 89
imp 108 8844
imp 8839 8845
all 8846
= 2302 112
imp 8848 89
all 8849
imp 8850 89
* 1218 17
+ 8852 1
= 8853 148
imp 8854 89
all 8855
imp 8856 89
imp 108 8857
imp 8851 8858
all 8859
all 8860
spec 157 632 1286
spec 8861 632 8862
spec 8847 6 8863
spec 8835 1 8864
mp 5583 8865 5621
mp 186 8866 1286
mp 8797 8829 8867
mp 8764 8791 8868
= 643 643
spec 8758 17 1286
mp 8870 8871 8518
intro 8872
mp 8760 8869 8873
mp 8638 8755 8874
mp 8594 8632 8875
= 643 640
= 8404 1
imp 8878 8608
spec 110 643 1286
spec 8879 640 8880
= 1 8387
refl 640
law 8883
subst 8882 640 435 1286 8884
subst 8878 435 640 8885 1286
mp 8877 8881 8886
mp 8590 8876 8887
mp 8584 8585 8888
intro 8889
imp 204 89
spec 630 1 1286
spec 629 5 8892
mp 8891 8893 1286
mp 186 8890 8894
intro 8895
dne 8896
intro 8897
intro 8898
intro 8899
gen 8900
gen 8901
gen 8902
gen 8903
gen 8904
gen 8905
mp 653 8578 8906
intro 8907
imp 4836 89
spec 210 1 1286
spec 209 5 8910
imp 358 350
spec 206 5 1286
spec 8912 1 8913
mp 200 8914 1286
mp 204 8911 8915
imp 4835 121
spec 110 5 1286
spec 8917 1 8918
subst 4836 1 5 1286 4840
mp 104 8919 8920
mp 108 1286 8921
intro 8922
mp 8909 8916 8923
intro 8924
gen 8925
gen 8926
mp 631 8908 8927
intro 8928
+ 5 258
= 8930 127
spec 7777 258 1286
* 5 499
+ 17 8933
= 8934 1
= 25 42
spec 15 5 1286
spec 8936 258 8937
subst 8935 259 127 8352 8938
mp 8931 8932 8939
intro 8940
mp 7779 1286 8941
intro 8942
gen 8943
mp 262 8347 8944
intro 8945
dne 8946
intro 8947
gen 8948
gen 8949
gen 8950
gen 8951
mp 628 8929 8952
intro 8953
= 7 127
imp 8955 89
all 8956
imp 8957 89
* 6 435
s 8959
* 8960 1
* 7615 17
s 8962
= 8961 8963
imp 8964 89
all 8965
imp 8966 89
imp 8958 8967
all 8968
imp 8969 89
all 8970
imp 204 439
imp 315 8972
all 8973
* 6 583
s 8975
* 8976 1
* 6218 17
s 8978
= 8977 8979
imp 8980 89
all 8981
imp 8982 89
imp 494 8983
all 8984
imp 8985 89
all 8986
imp 8987 89
imp 8974 8988
imp 430 8989
spec 513 17 1286
spec 8990 5 8991
mp 564 8992 1286
mp 571 8993 1286
+ 7620 112
= 5 8995
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 8210 9000
imp 9001 89
imp 770 7254
imp 754 9003
all 9004
all 9005
imp 9006 89
imp 9002 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
s 8349
* 498 435
+ 9014 17
* 9013 9015
+ 435 9016
= 9017 533
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 531 9022
imp 9023 89
* 7650 112
s 9025
* 7649 590
+ 9027 127
* 9026 9028
+ 590 9029
= 9030 592
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 589 9035
imp 9036 89
imp 599 9037
imp 582 9038
all 9039
all 9040
imp 9041 89
imp 9024 9042
imp 9043 89
s 388
* 252 127
+ 9046 5
* 9045 9047
+ 127 9048
spec 9010 9049 1286
= 25 498
imp 9051 89
all 9052
imp 9053 89
imp 121 6441
spec 175 5 1286
spec 9055 252 9056
= 128 498
imp 9058 89
all 9059
imp 9060 89
= 25 127
imp 9062 89
all 9063
imp 9064 89
= 113 435
imp 9066 89
all 9067
imp 9068 89
imp 7034 121
imp 9069 9070
= 128 17
imp 9072 89
all 9073
imp 9074 89
imp 108 706
imp 9075 9076
all 9077
spec 125 5 1286
spec 9078 112 9079
spec 9071 252 9080
mp 9065 9081 1286
+ 4251 1
= 9083 498
imp 9084 89
all 9085
imp 9086 89
= 128 4251
imp 9088 89
all 9089
imp 9090 89
= 4257 1703
imp 9092 89
all 9093
imp 9094 89
+ 1703 1
= 9096 5
imp 9097 89
all 9098
imp 9099 89
imp 9100 7034
imp 9095 9101
= 1026 17
imp 9103 89
all 9104
imp 9105 89
imp 108 7045
imp 9106 9107
all 9108
spec 125 112 1286
spec 9109 5715 9110
spec 9102 252 9111
= 112 5715
imp 5014 7034
spec 110 112 1286
spec 9114 5715 9115
= 1 4251
spec 56 112 1286
refl 5715
law 9119
subst 9117 5715 112 9118 9120
mp 9113 9116 9121
mp 9091 9112 9122
= 128 127
imp 9124 89
all 9125
imp 9126 89
= 9096 639
imp 9128 89
all 9129
imp 9130 89
imp 7034 9131
imp 5165 9132
= 302 634
imp 9134 89
all 9135
imp 9136 89
+ 4023 1
= 9138 948
imp 9139 89
all 9140
imp 9141 89
imp 108 9142
imp 9137 9143
all 9144
= 9138 148
imp 9146 89
all 9147
imp 9148 89
imp 108 9149
imp 564 9150
all 9151
all 9152
spec 157 51 1286
spec 9153 168 9154
spec 9145 112 9155
spec 9133 112 9156
mp 5161 9157 5174
spec 92 112 1286
mp 9127 9158 9159
mp 9087 9123 9160
mp 9061 9082 9161
mp 9054 9057 9162
mp 531 1286 9163
* 1 9047
+ 9165 127
* 9166 253
+ 9167 5
= 9049 9168
spec 9019 9166 1286
s 541
* 9171 9015
+ 435 9172
* 1 9015
+ 9174 435
* 9175 499
+ 9176 17
= 9173 9177
s 8211
* 7614 583
+ 9180 5
* 9179 9181
+ 583 9182
* 1 9181
+ 9184 583
* 9185 7615
+ 9186 5
= 9183 9187
all 9188
s 8234
* 7649 17
+ 9191 5
* 9190 9192
+ 17 9193
* 1 9192
+ 9195 17
* 9196 7650
+ 9197 5
= 9194 9198
all 9199
all 9200
spec 526 252 1286
spec 9201 127 9202
spec 9189 5 9203
spec 9178 1 9204
mp 9169 9170 9205
intro 9206
mp 9021 9164 9207
intro 9208
mp 9024 1286 9209
= 8289 9029
imp 9211 89
all 9212
imp 9213 89
* 6767 1
= 9215 5
imp 9216 89
all 9217
imp 9218 89
= 3720 6804
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
imp 6803 9224
imp 9225 89
imp 9219 9226
imp 6811 9227
+ 9180 112
* 8963 9229
= 169 6813
imp 9231 89
all 9232
imp 9233 89
+ 6818 17
= 794 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 9234 9240
imp 9241 89
* 6813 1
= 9243 5
imp 9244 89
all 9245
imp 9246 89
+ 794 5
= 9248 9235
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 9234 9253
imp 9254 89
imp 9247 9255
imp 9242 9256
all 9257
= 169 7382
imp 9259 89
all 9260
imp 9261 89
+ 7387 17
= 1032 9263
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 9262 9268
imp 9269 89
* 7382 1
= 9271 5
imp 9272 89
all 9273
imp 9274 89
+ 1032 5
= 9276 9263
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
imp 9262 9281
imp 9282 89
imp 9275 9283
imp 9270 9284
all 9285
all 9286
= 1175 533
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
imp 531 9292
imp 9293 89
+ 1175 5
= 9295 533
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 531 9300
imp 9301 89
imp 545 9302
imp 9294 9303
all 9304
all 9305
all 9306
spec 559 583 1286
spec 9307 435 9308
spec 9287 5 9309
spec 9258 1 9310
spec 9228 9230 9311
mp 599 9312 1286
= 8289 9026
imp 9314 89
all 9315
imp 9316 89
* 844 590
s 9318
* 9319 127
s 9320
= 9215 9321
imp 9322 89
all 9323
imp 9324 89
* 9321 5
= 9215 9326
imp 9327 89
all 9328
imp 9329 89
imp 9325 9330
= 9243 17
imp 9332 89
all 9333
imp 9334 89
= 9243 69
imp 9336 89
all 9337
imp 9338 89
imp 9335 9339
all 9340
spec 335 8960 1286
spec 9341 8963 9342
spec 9331 9229 9343
= 7 583
imp 9345 89
all 9346
imp 9347 89
* 6 590
s 9349
* 9350 1
= 9351 9321
imp 9352 89
all 9353
imp 9354 89
imp 9348 9355
spec 9356 5 1286
mp 582 9357 1286
mp 9317 9344 9358
mp 9214 9313 9359
intro 9360
intro 9361
gen 9362
gen 9363
mp 9041 9210 9364
intro 9365
mp 9044 9050 9366
intro 9367
mp 9012 1286 9368
intro 9369
gen 9370
mp 8971 8994 9371
intro 9372
dne 9373
intro 9374
intro 9375
intro 9376
gen 9377
gen 9378
gen 9379
gen 9380
mp 623 8954 9381
intro 9382
mp 531 1286 1286
intro 9384
intro 9385
mp 539 1286 9386
intro 9387
dne 9388
mp 531 1286 9389
mp 537 1286 1286
intro 9391
intro 9392
mp 539 1286 9393
intro 9394
dne 9395
+ 583 17
= 9397 8995
imp 9398 89
all 9399
imp 9400 89
= 8211 17
imp 9402 89
all 9403
+ 590 112
+ 7655 127
= 9405 9406
imp 9407 89
all 9408
imp 9409 89
* 8 7615
+ 9411 112
= 9397 9412
spec 9408 8 1286
* 18 7650
+ 9415 127
= 7308 9416
* 5 7615
+ 9418 112
subst 4340 583 9419 1286 4449
* 17 7650
+ 9421 127
+ 9422 1
= 9423 9416
* 7650 5
= 1 9425
refl 8211
law 9427
subst 9426 8211 17 1286 9428
subst 5016 17 8211 9429 5024
+ 9422 9425
= 9431 1
* 127 435
* 1 9433
* 5 9433
+ 1548 112
+ 9435 9436
+ 5 9437
+ 3958 9438
+ 9434 9439
+ 1 9440
= 1 9416
= 9416 1
+ 9435 1548
+ 5 9444
+ 3958 9445
+ 9434 9446
+ 1 9447
+ 9448 112
* 435 583
* 5 9450
* 17 9450
+ 9452 1550
+ 17 9453
+ 3961 9454
+ 9451 9455
+ 5 9456
+ 9457 127
= 9458 1
+ 9447 112
+ 1 9460
+ 9456 127
+ 5 9462
= 9463 8
= 9462 1
+ 9446 112
+ 9434 9466
+ 9455 127
+ 9451 9468
+ 9451 1
= 9469 9470
= 9468 1
+ 9445 112
+ 3958 9473
+ 9454 127
+ 3961 9475
+ 3961 1
= 9476 9477
= 9475 1
+ 9444 112
+ 5 9480
+ 9453 127
+ 17 9482
= 9483 25
+ 9453 1
+ 1550 1
+ 9452 9486
= 9485 9487
* 583 590
* 112 9489
+ 9490 5
+ 9491 1
+ 9490 8
= 9492 9493
all 9494
spec 23 9435 1286
spec 9495 1548 9496
spec 9488 112 9497
refl 9481
law 9499
subst 9484 9480 9437 9498 9500
+ 9454 1
+ 17 9485
= 9502 9503
+ 112 8
= 159 9505
all 9506
spec 23 5 1286
spec 9507 9444 9508
spec 9504 112 9509
subst 9479 9481 9438 9501 9510
refl 9474
law 9512
subst 9478 9473 9438 9511 9513
+ 9455 1
+ 3961 9502
= 9515 9516
+ 3964 5
+ 9518 1
+ 3964 8
= 9519 9520
all 9521
spec 23 3958 1286
spec 9522 9445 9523
spec 9517 112 9524
subst 9472 9474 9439 9514 9525
refl 9467
law 9527
subst 9471 9466 9439 9526 9528
+ 9456 1
+ 9451 9515
= 9530 9531
* 17 9489
+ 9533 5
+ 9534 1
+ 9533 8
= 9535 9536
all 9537
spec 23 9434 1286
spec 9538 9446 9539
spec 9532 112 9540
subst 9465 9467 9440 9529 9541
refl 9461
law 9543
subst 9464 9460 9440 9542 9544
+ 9457 1
+ 5 9530
= 9546 9547
spec 23 1 1286
spec 22 9447 9549
spec 9548 112 9550
subst 9459 9461 9441 9545 9551
= 9416 4608
= 9415 1
+ 9433 435
+ 51 9555
* 13 9556
+ 5 17
+ 9450 583
+ 51 9559
* 9558 9560
= 9561 1
+ 9434 3958
+ 1 9563
+ 9564 9445
+ 9451 3961
+ 5 9566
+ 9567 9454
= 9568 1
+ 9563 9445
+ 1 9570
+ 9566 9454
+ 5 9572
= 9573 8
+ 9566 1
+ 9451 9477
= 9575 9576
spec 9538 3958 9539
spec 9577 9445 9578
refl 9571
law 9580
subst 9574 9570 9447 9579 9581
+ 9567 1
+ 5 9575
= 9583 9584
spec 22 9563 9549
spec 9585 9445 9586
subst 9569 9571 9448 9582 9587
* 1 9556
* 5 9556
+ 9589 9590
* 5 9560
* 17 9560
+ 9592 9593
= 9594 1
+ 9564 9590
+ 9567 9593
= 9597 9583
= 9593 1
* 5 51
* 5 9555
+ 9600 9601
* 17 51
* 17 9559
+ 9603 9604
= 9605 1
+ 5 9601
+ 17 9604
= 9608 25
+ 9450 1
* 17 9610
+ 9452 70
= 9611 9612
* 112 8
+ 148 324
= 9614 9615
all 9616
spec 74 5 1286
spec 9617 9433 9618
spec 9613 435 9619
refl 9607
law 9621
subst 9609 9601 9444 9620 9622
+ 1 9604
= 9605 9624
spec 53 5 1286
refl 9602
law 9627
subst 9625 9600 5 9626 9628
subst 9606 9607 9445 9623 9629
* 17 302
+ 9603 70
= 9631 9632
spec 9617 51 9618
spec 9633 9555 9634
subst 9599 9602 9445 9630 9635
refl 9596
law 9637
subst 9598 9590 9445 9636 9638
+ 1 9593
= 9594 9640
= 9592 1
* 1 9555
+ 52 9643
* 5 9559
+ 9600 9645
= 9646 1
+ 1 9643
+ 5 9645
= 9649 8
* 5 9610
+ 9451 59
= 9651 9652
spec 74 1 1286
spec 73 9433 9654
spec 9653 435 9655
refl 9648
law 9657
subst 9650 9643 9563 9656 9658
+ 1 9645
= 9646 9660
spec 53 1 1286
refl 9644
law 9663
subst 9661 52 1 9662 9664
subst 9647 9648 9564 9659 9665
* 5 302
+ 9600 59
= 9667 9668
spec 73 51 9654
spec 9669 9555 9670
subst 9642 9644 9564 9666 9671
refl 9591
law 9673
subst 9641 9589 9564 9672 9674
subst 9595 9596 9565 9639 9675
* 9558 1
+ 59 70
= 9677 9678
spec 80 1 1286
spec 79 5 9680
spec 9679 9556 9681
subst 9562 9591 9565 9676 9682
subst 9562 9565 9448 9588 9683
* 13 7615
* 9558 7650
= 9686 9677
= 7650 1
+ 9555 51
+ 9559 51
= 9690 1
+ 51 435
+ 9433 9692
+ 9450 302
+ 51 9610
= 9694 9695
+ 9489 8
+ 9489 1
+ 5 9698
= 9697 9699
all 9700
spec 34 9433 1286
spec 9701 51 9702
spec 9696 435 9703
+ 435 51
+ 9433 9705
+ 9450 3775
= 9707 9610
+ 1 583
= 1026 9709
spec 15 435 1286
spec 9710 51 9711
refl 9706
law 9713
subst 9708 9705 9692 9712 9714
+ 9559 1
+ 9450 1026
= 9716 9717
+ 9489 5
+ 9719 1
= 9720 9697
all 9721
spec 23 9433 1286
spec 9722 435 9723
spec 9718 51 9724
subst 9691 9706 9693 9715 9725
subst 9691 9693 9556 9704 9726
s 9555
= 1 9690
+ 9555 0
s 9730
+ 9559 0
s 9732
= 9733 193
add0 9555
law 9735
refl 9731
law 9737
subst 9734 9730 9555 9736 9738
addS 9555 0
law 9740
subst 9691 9731 9728 9739 9741
refl 9689
law 9743
subst 9729 9689 9728 9742 9744
= 7650 193
= 7649 1
+ 51 127
* 9748 435
* 9692 583
= 9750 1
+ 435 9433
spec 9710 9433 9711
+ 1703 9433
+ 1706 9450
+ 1 9450
= 9755 9756
refl 9754
law 9758
subst 9757 1703 435 1719 9759
* 9692 1
+ 55 4090
= 9761 9762
spec 1731 127 1732
spec 9763 435 9764
subst 9751 9754 9752 9760 9765
subst 9751 9752 9555 9753 9766
= 7649 1523
= 634 1
+ 127 51
= 4257 4612
spec 15 127 1286
spec 9771 51 9772
= 1 9705
= 9705 1
+ 127 0
s 9776
+ 435 0
s 9778
= 9779 193
add0 127
law 9781
refl 9777
law 9783
subst 9780 9776 127 9782 9784
addS 127 0
law 9786
subst 9775 9777 632 9785 9787
refl 9770
law 9789
subst 9774 9770 632 9788 9790
subst 9769 9770 9748 9773 9791
refl 7614
law 9793
subst 9768 632 9748 9792 9794
subst 9747 9749 9555 9767 9795
refl 7615
law 9797
subst 9746 7614 9555 9796 9798
subst 9688 9728 9689 9745 9799
subst 9688 9689 9556 9727 9800
refl 9685
law 9802
subst 9687 7615 9556 9801 9803
= 9415 7655
spec 8936 1 8937
refl 9411
law 9807
subst 9805 8 13 9806 9808
subst 9554 9685 9557 9804 9809
subst 9554 9557 9448 9684 9810
refl 9412
law 9812
subst 9553 9411 9448 9811 9813
subst 9443 9449 9441 9552 9814
subst 9442 9412 9441 9815 9813
+ 9438 9564
+ 1550 127
+ 9452 9818
+ 17 9819
+ 9820 9567
= 9821 1
+ 3958 9437
+ 9434 9823
+ 1 9824
+ 5 9825
+ 3961 9819
+ 9451 9827
+ 5 9828
+ 17 9829
= 9830 1
+ 5 9824
+ 1 9832
+ 17 9828
+ 5 9834
= 9835 8
= 9834 1
+ 5 9823
+ 9434 9838
+ 17 9827
+ 9451 9840
= 9841 9470
+ 17 9477
+ 3961 25
= 9843 9844
+ 5 113
= 9505 9846
all 9847
spec 34 5 1286
spec 9848 3958 9849
spec 9845 9437 9850
refl 9839
law 9852
subst 9842 9838 9439 9851 9853
+ 17 9470
+ 9451 25
= 9855 9856
spec 9848 9434 9849
spec 9857 9823 9858
subst 9837 9839 9440 9854 9859
refl 9833
law 9861
subst 9836 9832 9440 9860 9862
spec 9848 1 9849
spec 32 9824 9864
subst 9831 9833 9441 9863 9865
+ 9437 9564
+ 5 9867
+ 9819 9567
+ 17 9869
= 9870 25
= 9869 1
+ 3958 9436
+ 9434 9873
+ 1 9874
+ 9435 9875
+ 3961 9818
+ 9451 9877
+ 5 9878
+ 9452 9879
= 9880 1
+ 9435 9874
+ 1 9882
+ 9452 9878
+ 5 9884
= 9885 8
= 9884 1
+ 9435 9873
+ 9434 9888
+ 9452 9877
+ 9451 9890
= 9891 9470
+ 9452 9477
+ 9452 1
+ 3961 9894
= 9893 9895
+ 9490 1
+ 5 9897
= 9493 9898
all 9899
spec 34 9435 1286
spec 9900 3958 9901
spec 9896 9436 9902
refl 9889
law 9904
subst 9892 9888 9823 9903 9905
+ 9452 9470
+ 9451 9894
= 9907 9908
spec 9900 9434 9901
spec 9909 9873 9910
subst 9887 9889 9824 9906 9911
refl 9883
law 9913
subst 9886 9882 9824 9912 9914
+ 9452 8
+ 5 9894
= 9916 9917
spec 9900 1 9901
spec 9918 9874 9919
subst 9881 9883 9825 9915 9920
+ 9436 9564
+ 9435 9922
+ 9818 9567
+ 9452 9924
= 9925 9894
= 9924 1
+ 3958 112
+ 9434 9928
+ 1 9929
+ 1548 9930
+ 3961 127
+ 9451 9932
+ 5 9933
+ 1550 9934
= 9935 1
+ 1548 9929
+ 1 9937
+ 1550 9933
+ 5 9939
= 9940 8
= 9939 1
+ 1548 9928
+ 9434 9943
+ 1550 9932
+ 9451 9945
= 9946 9470
+ 1550 9477
+ 3961 9486
= 9948 9949
+ 3882 8
+ 3882 1
+ 5 9952
= 9951 9953
all 9954
spec 34 1548 1286
spec 9955 3958 9956
spec 9950 112 9957
refl 9944
law 9959
subst 9947 9943 9873 9958 9960
+ 1550 9470
+ 9451 9486
= 9962 9963
spec 9955 9434 9956
spec 9964 9928 9965
subst 9942 9944 9874 9961 9966
refl 9938
law 9968
subst 9941 9937 9874 9967 9969
+ 1550 8
+ 5 9486
= 9971 9972
spec 9955 1 9956
spec 9973 9929 9974
subst 9936 9938 9875 9970 9975
+ 112 9564
+ 1548 9977
+ 127 9567
+ 1550 9979
= 9980 9486
= 9979 1
+ 112 9563
+ 1 9983
+ 127 9566
+ 5 9985
= 9986 8
= 9985 1
+ 112 3958
+ 9434 9989
+ 127 3961
+ 9451 9991
= 9992 9470
= 128 4608
spec 15 112 1286
spec 9994 3958 9995
refl 9990
law 9997
subst 9993 9989 9928 9996 9998
+ 127 9470
+ 9451 128
= 10000 10001
+ 435 8
+ 5 4257
= 10003 10004
all 10005
spec 34 112 1286
spec 10006 9434 10007
spec 10002 3958 10008
subst 9988 9990 9929 9999 10009
refl 9984
law 10011
subst 9987 9983 9929 10010 10012
+ 127 8
+ 5 128
= 10014 10015
spec 10006 1 10007
spec 10016 9563 10017
subst 9982 9984 9930 10013 10018
refl 9978
law 10020
subst 9981 9977 9930 10019 10021
+ 9818 1
+ 1550 128
= 10023 10024
+ 3882 5
+ 10026 1
= 10027 9951
all 10028
spec 23 1548 1286
spec 10029 112 10030
spec 10025 9564 10031
subst 9927 9978 9931 10022 10032
subst 9927 9931 9875 9976 10033
refl 9923
law 10035
subst 9926 9922 9875 10034 10036
+ 9819 1
+ 9452 10023
= 10038 10039
spec 9495 9436 9496
spec 10040 9564 10041
subst 9872 9923 9876 10037 10042
subst 9872 9876 9825 9921 10043
refl 9868
law 10045
subst 9871 9867 9825 10044 10046
+ 9820 1
+ 17 10038
= 10048 10049
spec 9507 9437 9508
spec 10050 9564 10051
subst 9822 9868 9826 10047 10052
subst 9822 9826 9441 9866 10053
+ 9438 8211
+ 9820 9425
= 10056 10048
= 9425 1
* 9556 1
* 9560 5
= 10060 1
* 9555 1
+ 55 10062
* 9559 5
+ 233 10064
= 10065 1
+ 1 10062
+ 5 10064
= 10068 8
= 10064 1
* 9433 1
+ 10071 4090
* 9450 5
+ 10073 4021
= 10074 1
+ 9434 4090
+ 9451 4021
= 10077 9470
spec 1524 1 1525
refl 10076
law 10080
subst 10078 4090 3958 10079 10081
+ 1 4021
= 10074 10083
= 10073 1
* 127 3958
* 435 3961
= 10087 1
* 1 127
* 10089 435
* 1548 1
* 5 4090
= 10091 10092
spec 86 1 1286
spec 85 127 10094
spec 10093 435 10095
* 4008 435
* 1561 583
= 10098 1523
spec 4099 1 4100
refl 10097
law 10101
subst 10099 4008 10089 10100 10102
= 1 10098
* 1561 1
* 435 59
= 10105 10106
spec 4112 1 4113
spec 10107 435 10108
subst 10104 10097 10086 10109 10102
subst 10088 10097 10090 10103 10110
subst 10088 10090 9434 10096 10111
* 127 4090
* 435 4021
= 10114 4090
refl 10113
law 10116
subst 10115 4090 3958 10079 10117
* 9450 1
* 435 1506
= 10119 10120
spec 4112 435 4113
spec 10121 1 10122
subst 10085 10113 10086 10118 10123
subst 10085 10086 9434 10112 10124
refl 10072
law 10126
subst 10084 10071 9434 10125 10127
subst 10075 10076 9563 10082 10128
* 9559 1
+ 10119 1506
= 10130 10131
* 9719 1
* 9489 1
+ 10134 59
= 10133 10135
all 10136
spec 80 9433 1286
spec 10137 435 10138
spec 10132 1 10139
subst 10070 10072 9563 10129 10140
refl 10067
law 10142
subst 10069 10062 9563 10141 10143
+ 1 10064
= 10065 10145
spec 56 1 1286
refl 10063
law 10148
subst 10146 55 1 10147 10149
subst 10066 10067 9564 10144 10150
* 9560 1
+ 55 10130
= 10152 10153
spec 1731 9555 1732
spec 10154 1 10155
subst 10061 10063 9564 10151 10156
= 9425 64
subst 10158 7615 9556 9801 9428
subst 10058 10059 9564 10157 10159
refl 10055
law 10161
subst 10057 8211 9564 10160 10162
+ 1 9425
= 9431 10164
= 9422 1
= 9422 4608
= 9421 1
= 9421 70
refl 9418
law 10170
subst 10169 7615 9556 9801 10171
subst 10168 9590 9445 9636 10172
refl 9419
law 10174
subst 10167 9418 9445 10173 10175
subst 10166 9473 9438 9511 10176
+ 9419 8211
refl 10178
law 10179
subst 10165 9419 9438 10177 10180
subst 9432 10055 9817 10163 10181
subst 9432 9817 9441 10054 10182
subst 9432 9441 9412 9816 10183
subst 9424 8211 17 9430 10184
subst 9417 9419 583 9420 10185
mp 9413 9414 10186
intro 10187
mp 9410 1286 10188
intro 10189
gen 10190
mp 9404 1286 10191
intro 10192
dne 10193
mp 9401 1286 10194
intro 10195
gen 10196
mp 536 9396 10197
intro 10198
dne 10199
mp 550 9390 10200
intro 10201
intro 10202
intro 10203
gen 10204
gen 10205
gen 10206
gen 10207
gen 10208
mp 560 9383 10209
intro 10210
+ 4331 17
* 737 10212
+ 112 10213
= 10214 1
* 5 112
* 1 10216
* 1 1474
* 112 112
* 17 10219
* 1 10220
+ 17 1474
+ 5 10222
+ 10221 10223
+ 10218 10224
+ 10217 10225
+ 64 10226
* 5 10212
+ 10228 112
* 10229 632
+ 10230 17
= 1 10231
= 10231 1
+ 10221 10222
+ 10218 10234
+ 10217 10235
+ 64 10236
+ 10237 5
* 5 3947
* 127 127
* 112 10240
* 5 10241
+ 112 3947
+ 10242 10243
+ 10239 10244
+ 3873 10245
+ 1470 10246
+ 10247 17
= 10248 1
+ 10236 5
+ 64 10250
+ 10246 17
+ 1470 10252
+ 1470 1
= 10253 10254
= 10252 1
+ 10235 5
+ 10217 10257
+ 10245 17
+ 3873 10259
+ 3873 1
= 10260 10261
= 10259 1
+ 10234 5
+ 10218 10264
+ 10244 17
+ 10239 10266
+ 10239 1
= 10267 10268
= 10266 1
+ 10222 5
+ 10221 10271
+ 10243 17
+ 10242 10273
+ 10242 1
= 10274 10275
= 10273 1
+ 5 1474
+ 17 10278
+ 112 25
+ 17 113
= 10280 10281
all 10016
spec 34 17 1286
spec 10283 5 10284
spec 10282 1474 10285
+ 1474 5
+ 17 10287
+ 3947 17
+ 112 10289
= 10290 113
+ 3947 1
+ 1 3947
= 10292 10293
spec 15 1474 1286
spec 10294 5 10295
refl 10288
law 10297
subst 10291 10287 10278 10296 10298
+ 10243 1
+ 112 10292
= 10300 10301
+ 7113 1
= 10303 10014
all 10304
spec 23 17 1286
spec 10305 1474 10306
spec 10302 5 10307
subst 10277 10288 10279 10299 10308
subst 10277 10279 10223 10286 10309
refl 10272
law 10311
subst 10276 10271 10223 10310 10312
+ 10244 1
+ 10242 10300
= 10314 10315
* 435 435
* 127 10317
* 17 10318
+ 10319 5
+ 10320 1
+ 10319 8
= 10321 10322
all 10323
spec 23 10221 1286
spec 10324 10222 10325
spec 10316 5 10326
subst 10270 10272 10224 10313 10327
refl 10265
law 10329
subst 10269 10264 10224 10328 10330
+ 10245 1
+ 10239 10314
= 10332 10333
* 17 9433
+ 10335 5
+ 10336 1
+ 10335 8
= 10337 10338
all 10339
spec 23 10218 1286
spec 10340 10234 10341
spec 10334 5 10342
subst 10263 10265 10225 10331 10343
refl 10258
law 10345
subst 10262 10257 10225 10344 10346
+ 10246 1
+ 3873 10332
= 10348 10349
+ 3896 5
+ 10351 1
+ 3896 8
= 10352 10353
all 10354
spec 23 10217 1286
spec 10355 10235 10356
spec 10350 5 10357
subst 10256 10258 10226 10347 10358
refl 10251
law 10360
subst 10255 10250 10226 10359 10361
+ 10247 1
+ 1470 10348
= 10363 10364
+ 10287 1
+ 1474 8
= 10366 10367
all 10368
spec 23 64 1286
spec 10369 10236 10370
spec 10365 5 10371
subst 10249 10251 10227 10362 10372
= 10231 42
= 10230 1
+ 10218 17
+ 64 10376
+ 51 112
* 10377 10378
+ 10239 112
+ 1470 10380
* 10381 9748
= 10382 1
+ 64 10217
+ 10384 10235
+ 1470 3873
+ 10386 1
+ 1470 10261
= 10387 10388
spec 10369 10217 10370
spec 10389 10235 10390
* 64 10378
* 10376 10378
+ 10392 10393
* 1470 9748
* 10380 9748
+ 10395 10396
= 10397 1
+ 10384 10393
+ 10386 10396
= 10400 10387
= 10396 1
+ 10218 10221
+ 10403 10222
+ 10239 10242
+ 10405 1
+ 10239 10275
= 10406 10407
spec 10340 10221 10341
spec 10408 10222 10409
* 10218 10378
* 17 10378
+ 10411 10412
* 10239 9748
* 112 9748
+ 10414 10415
= 10416 1
+ 10403 10412
+ 10405 10415
= 10419 10406
= 10415 1
+ 9603 1474
* 112 51
+ 10423 3947
= 10424 10293
spec 53 17 1286
refl 10422
law 10427
subst 10425 9603 17 10426 10428
* 112 302
+ 10423 324
= 10430 10431
spec 4011 51 4012
spec 10432 112 10433
subst 10421 10422 10222 10429 10434
refl 10418
law 10436
subst 10420 10412 10222 10435 10437
+ 1 10415
= 10416 10439
= 10414 1
* 10218 51
* 10218 112
+ 10442 10443
* 10239 51
* 10239 127
+ 10445 10446
= 10447 1
+ 10218 10443
+ 10239 10446
= 10450 10268
= 10446 1
* 1474 112
* 1 10453
* 3947 127
* 5 10455
= 10456 59
* 112 4008
= 3950 10458
spec 1513 112 1514
spec 10459 112 10460
refl 10454
law 10462
subst 10457 10453 10220 10461 10463
* 10239 1
* 5 3950
= 10465 10466
spec 85 1474 10094
spec 10467 112 10468
subst 10452 10454 10221 10464 10469
refl 10449
law 10471
subst 10451 10443 10221 10470 10472
+ 1 10446
= 10447 10474
spec 53 10218 1286
refl 10444
law 10477
subst 10475 10442 10218 10476 10478
subst 10448 10449 10403 10473 10479
* 10239 302
+ 10445 10465
= 10481 10482
* 10335 8
* 10335 5
* 10335 1
+ 10485 10486
= 10484 10487
all 10488
spec 74 10218 1286
spec 10489 51 10490
spec 10483 112 10491
subst 10441 10444 10403 10480 10492
refl 10413
law 10494
subst 10440 10411 10403 10493 10495
subst 10417 10418 10404 10438 10496
* 10380 1
+ 10465 324
= 10498 10499
* 10336 1
+ 10486 59
= 10501 10502
all 10503
spec 80 10218 1286
spec 10504 17 10505
spec 10500 10378 10506
subst 10402 10413 10404 10497 10507
subst 10402 10404 10235 10410 10508
refl 10399
law 10510
subst 10401 10393 10235 10509 10511
+ 1 10396
= 10397 10513
= 10395 1
* 64 51
* 64 112
+ 10516 10517
* 1470 51
+ 10519 3887
= 10520 1
+ 64 10517
+ 1470 3887
= 10523 10254
* 1470 1
* 5 70
= 10525 10526
spec 85 5 10094
spec 10527 112 10528
refl 10522
law 10530
subst 10524 10517 10217 10529 10531
+ 1 3887
= 10520 10533
spec 53 64 1286
refl 10518
law 10536
subst 10534 10516 64 10535 10537
subst 10521 10522 10384 10532 10538
* 1470 302
+ 10519 10525
= 10540 10541
* 1474 8
* 1474 5
+ 10544 1857
= 10543 10545
all 10546
spec 74 64 1286
spec 10547 51 10548
spec 10542 112 10549
subst 10515 10518 10384 10539 10550
refl 10394
law 10552
subst 10514 10392 10384 10551 10553
subst 10398 10399 10385 10512 10554
* 10381 1
+ 10525 10498
= 10556 10557
* 10287 1
+ 1857 59
= 10559 10560
all 10561
spec 80 64 1286
spec 10562 10376 10563
spec 10558 10378 10564
subst 10383 10394 10385 10555 10565
subst 10383 10385 10237 10391 10566
* 10377 369
* 10381 632
= 10569 10556
= 632 1
+ 112 51
spec 9994 51 9995
= 1 9770
= 9770 1
+ 112 0
s 10576
= 9777 193
add0 112
law 10579
refl 10577
law 10581
subst 10578 10576 112 10580 10582
addS 112 0
law 10584
subst 10575 10577 369 10583 10585
refl 10572
law 10587
subst 10574 10572 369 10586 10588
subst 10571 10572 10378 10573 10589
refl 10568
law 10591
subst 10570 369 10378 10590 10592
* 1 632
= 10230 10594
= 10229 1
+ 64 10218
+ 10597 17
+ 1470 10239
+ 10599 1
+ 1470 10268
= 10600 10601
spec 10369 10218 10370
spec 10602 17 10603
= 10229 7308
= 10228 1
* 1 10278
* 5 25
+ 1470 59
= 10608 10609
spec 73 5 9654
spec 10610 1474 10611
= 10228 59
= 10212 1
= 10212 42
= 4008 10089
spec 66 112 1286
spec 10616 17 10617
refl 516
law 10619
subst 10615 419 1474 10618 10620
subst 10614 10287 10278 10296 10621
refl 519
law 10623
subst 10613 516 10278 10622 10624
subst 10606 10607 10597 10612 10625
refl 520
law 10627
subst 10605 519 10597 10626 10628
subst 10596 10598 10377 10604 10629
refl 521
law 10631
subst 10595 520 10377 10630 10632
subst 10375 10568 10379 10593 10633
subst 10375 10379 10237 10567 10634
refl 522
law 10636
subst 10374 521 10237 10635 10637
subst 10233 10238 10227 10373 10638
subst 10232 522 10227 10639 10637
+ 10221 10278
+ 10218 10641
+ 10217 10642
+ 64 10643
+ 17 10644
+ 17 3947
+ 10242 10646
+ 10239 10647
+ 3873 10648
+ 1470 10649
+ 112 10650
= 10651 1
+ 17 10643
+ 64 10653
+ 112 10649
+ 1470 10655
= 10656 10254
= 10655 1
+ 17 10642
+ 10217 10659
+ 112 10648
+ 3873 10661
= 10662 10261
= 10661 1
+ 17 10641
+ 10218 10665
+ 112 10647
+ 10239 10667
= 10668 10268
= 10667 1
+ 10221 10279
+ 112 10646
+ 10242 10672
= 10673 10275
refl 10671
law 10675
subst 10674 10279 10223 10286 10676
+ 112 10275
+ 10242 113
= 10678 10679
spec 10283 10221 10284
spec 10680 10278 10681
subst 10670 10671 10224 10677 10682
refl 10666
law 10684
subst 10669 10665 10224 10683 10685
+ 112 10268
+ 10239 113
= 10687 10688
spec 10283 10218 10284
spec 10689 10641 10690
subst 10664 10666 10225 10686 10691
refl 10660
law 10693
subst 10663 10659 10225 10692 10694
+ 112 10261
+ 3873 113
= 10696 10697
spec 10283 10217 10284
spec 10698 10642 10699
subst 10658 10660 10226 10695 10700
refl 10654
law 10702
subst 10657 10653 10226 10701 10703
+ 112 10254
+ 1470 113
= 10705 10706
spec 10283 64 10284
spec 10707 10643 10708
subst 10652 10654 10227 10704 10709
= 10214 113
= 10213 1
+ 1 1611
+ 51 10713
* 10714 10278
+ 5 4122
+ 51 10716
* 10717 10646
= 10718 1
+ 10217 10403
+ 64 10720
+ 10278 10721
+ 3873 10405
+ 1470 10723
+ 10646 10724
= 10725 1
+ 10221 1474
+ 10218 10727
+ 10217 10728
+ 64 10729
+ 5 10730
+ 10242 3947
+ 10239 10732
+ 3873 10733
+ 1470 10734
+ 17 10735
= 10736 1
+ 5 10729
+ 64 10738
+ 17 10734
+ 1470 10740
= 10741 10254
= 10740 1
+ 5 10728
+ 10217 10744
+ 17 10733
+ 3873 10746
= 10747 10261
= 10746 1
+ 5 10727
+ 10218 10750
+ 17 10732
+ 10239 10752
= 10753 10268
+ 17 10275
+ 10242 25
= 10755 10756
spec 9848 10221 9849
spec 10757 1474 10758
refl 10751
law 10760
subst 10754 10750 10641 10759 10761
+ 17 10268
+ 10239 25
= 10763 10764
spec 9848 10218 9849
spec 10765 10727 10766
subst 10749 10751 10642 10762 10767
refl 10745
law 10769
subst 10748 10744 10642 10768 10770
+ 17 10261
+ 3873 25
= 10772 10773
spec 9848 10217 9849
spec 10774 10728 10775
subst 10743 10745 10643 10771 10776
refl 10739
law 10778
subst 10742 10738 10643 10777 10779
+ 17 10254
+ 1470 25
= 10781 10782
spec 9848 64 9849
spec 10783 10729 10784
subst 10737 10739 10644 10780 10785
+ 1474 10721
+ 5 10787
+ 3947 10724
+ 17 10789
= 10790 25
= 10789 1
+ 1474 10720
+ 64 10793
+ 3947 10723
+ 1470 10795
= 10796 10254
= 10795 1
+ 1474 10403
+ 10217 10799
+ 3947 10405
+ 3873 10801
= 10802 10261
= 10801 1
+ 1474 10221
+ 10218 10805
+ 3947 10242
+ 10239 10807
= 10808 10268
spec 10294 10221 10295
refl 10806
law 10811
subst 10809 10805 10727 10810 10812
+ 3947 10268
+ 10239 10292
= 10814 10815
+ 9433 8
+ 9433 1
+ 5 10818
= 10817 10819
all 10820
spec 34 1474 1286
spec 10821 10218 10822
spec 10816 10221 10823
subst 10804 10806 10728 10813 10824
refl 10800
law 10826
subst 10803 10799 10728 10825 10827
+ 3947 10261
+ 3873 10292
= 10829 10830
spec 10821 10217 10822
spec 10831 10403 10832
subst 10798 10800 10729 10828 10833
refl 10794
law 10835
subst 10797 10793 10729 10834 10836
+ 3947 10254
+ 1470 10292
= 10838 10839
spec 10821 64 10822
spec 10840 10720 10841
subst 10792 10794 10730 10837 10842
refl 10788
law 10844
subst 10791 10787 10730 10843 10845
+ 10646 1
+ 17 10292
= 10847 10848
spec 9507 1474 9508
spec 10849 10721 10850
subst 10726 10788 10731 10846 10851
subst 10726 10731 10644 10786 10852
* 51 10278
* 10713 10278
+ 10854 10855
* 51 10646
* 10716 10646
+ 10857 10858
= 10859 1
+ 10278 10855
+ 10646 10858
= 10862 10847
= 10858 1
+ 10217 10221
+ 10597 10865
+ 3873 10242
+ 10599 10867
= 10868 1
+ 10218 10865
+ 64 10870
+ 10239 10867
+ 1470 10872
= 10873 10254
+ 10239 10261
+ 3873 10268
= 10875 10876
+ 10335 1
+ 5 10878
= 10338 10879
all 10880
spec 34 10218 1286
spec 10881 10217 10882
spec 10877 10221 10883
refl 10871
law 10885
subst 10874 10870 10720 10884 10886
spec 10602 10865 10603
subst 10869 10871 10721 10887 10888
* 1611 10278
+ 10607 10890
* 5 10646
* 4122 10646
+ 10892 10893
= 10894 1
+ 10597 10890
+ 10599 10893
= 10897 10600
= 10893 1
* 1611 5
* 1611 1474
+ 10900 10901
* 4122 3947
+ 4210 10903
= 10904 1
+ 10217 10901
+ 3873 10903
= 10907 10261
= 10903 1
* 112 1474
* 1 10910
* 127 3947
* 5 10912
= 10913 59
= 10912 1
* 419 112
* 4331 127
= 10917 10089
refl 10916
law 10919
subst 10918 419 1474 10618 10920
= 1 10917
* 4331 1
* 127 324
= 10923 10924
all 10107
spec 86 112 1286
spec 10926 17 10927
spec 10925 112 10928
subst 10922 10916 10910 10929 10920
subst 10915 10916 10453 10921 10930
subst 10915 10453 10220 10461 10931
refl 10911
law 10933
subst 10914 10910 10220 10932 10934
* 4122 1
* 5 4008
= 10936 10937
spec 85 112 10094
spec 10938 1474 10939
subst 10909 10911 10221 10935 10940
refl 10906
law 10942
subst 10908 10901 10221 10941 10943
+ 1 10903
= 10904 10945
= 4210 1
* 1 148
= 4204 59
spec 10616 5 10617
refl 10948
law 10951
subst 10949 148 10216 10950 10952
spec 10938 5 10939
subst 10947 10948 10217 10953 10954
refl 10902
law 10956
subst 10946 10900 10217 10955 10957
subst 10905 10906 10865 10944 10958
* 4122 25
+ 4210 10936
= 10960 10961
* 1460 8
* 1460 5
+ 10964 4124
= 10963 10965
all 10966
spec 74 1611 1286
spec 10967 5 10968
spec 10962 1474 10969
subst 10899 10902 10865 10959 10970
refl 10896
law 10972
subst 10898 10890 10865 10971 10973
+ 1 10893
= 10894 10975
refl 10891
law 10977
subst 10976 10607 10597 10612 10978
subst 10895 10896 10866 10974 10979
* 10716 1
+ 59 10936
= 10981 10982
spec 79 1611 9680
spec 10983 10278 10984
subst 10864 10891 10866 10980 10985
subst 10864 10866 10721 10889 10986
refl 10861
law 10988
subst 10863 10855 10721 10987 10989
+ 1 10858
= 10859 10991
= 10857 1
* 51 1474
+ 233 10994
* 51 3947
+ 4023 10996
= 10997 1
+ 5 10994
+ 17 10996
= 11000 25
spec 56 1474 1286
refl 10999
law 11003
subst 11001 10994 1474 11002 11004
+ 1 10996
= 10997 11006
refl 10995
law 11008
subst 11007 233 5 4036 11009
subst 10998 10999 10278 11005 11010
* 51 25
+ 4023 55
= 11012 11013
* 51 8
+ 233 55
= 11015 11016
all 11017
spec 74 51 1286
spec 11018 5 11019
spec 11014 1474 11020
subst 10993 10995 10278 11011 11021
refl 10856
law 11023
subst 10992 10854 10278 11022 11024
subst 10860 10861 10722 10990 11025
* 10717 1
+ 55 10981
= 11027 11028
spec 1731 10713 1732
spec 11029 10278 11030
subst 10719 10856 10722 11026 11031
subst 10719 10722 10644 10853 11032
* 10714 516
* 10717 10212
= 11035 11027
refl 11034
law 11037
subst 11036 516 10278 10622 11038
* 1 10212
= 10213 11040
= 737 1
+ 10713 51
+ 10716 51
= 11044 1
+ 51 1611
+ 1 11046
+ 5 302
+ 51 8
= 11048 11049
spec 34 1 1286
spec 33 51 11051
spec 11050 1611 11052
+ 1611 51
+ 1 11054
+ 4122 51
+ 5 11056
= 11057 8
+ 4122 1
+ 1 4122
= 11059 11060
spec 15 1611 1286
spec 11061 51 11062
refl 11055
law 11064
subst 11058 11054 11046 11063 11065
+ 10716 1
+ 5 11059
= 11067 11068
spec 22 1611 9549
spec 11069 51 11070
subst 11045 11055 11047 11066 11071
subst 11045 11047 10714 11053 11072
s 10713
= 1 11044
+ 10713 0
s 11076
+ 10716 0
s 11078
= 11079 193
add0 10713
law 11081
refl 11077
law 11083
subst 11080 11076 10713 11082 11084
addS 10713 0
law 11086
subst 11045 11077 11074 11085 11087
refl 11043
law 11089
subst 11075 11043 11074 11088 11090
= 737 193
= 639 1
* 10378 1
* 9748 5
= 11095 1
+ 55 324
+ 233 1509
= 11098 1
+ 1 324
+ 5 1509
= 11101 8
spec 10616 1 10617
refl 11100
law 11104
subst 11102 324 1611 11103 11105
+ 1 1509
= 11098 11107
refl 11097
law 11109
subst 11108 55 1 10147 11110
subst 11099 11100 10713 11106 11111
* 9748 1
+ 55 4008
= 11113 11114
spec 1731 112 1732
spec 11115 1 11116
subst 11096 11097 10713 11112 11117
= 639 64
refl 374
law 11120
subst 11119 369 10378 10590 11121
subst 11093 11094 10713 11118 11122
refl 515
law 11124
subst 11092 374 10713 11123 11125
subst 11042 11074 11043 11091 11126
subst 11042 11043 10714 11073 11127
refl 517
law 11129
subst 11041 515 10714 11128 11130
subst 10712 11034 10715 11039 11131
subst 10712 10715 10644 11033 11132
refl 518
law 11134
subst 10711 517 10644 11133 11135
subst 10215 10645 10227 10710 11136
subst 10215 10227 522 10640 11137
gen 11138
gen 11139
gen 11140
gen 11141
mp 527 10211 11142
intro 11143
imp 494 8967
all 11145
imp 11146 89
all 11147
imp 11148 89
imp 204 11149
all 11150
spec 11150 1 1286
spec 92 1 1286
mp 92 11152 11153
intro 11154
imp 373 8967
all 11156
imp 11157 89
all 11158
imp 11159 89
imp 450 11160
imp 11150 11161
all 11162
= 7 0
imp 11164 89
all 11165
imp 11166 89
imp 11167 505
all 11168
imp 11169 89
all 11170
imp 11171 89
imp 97 11172
ind 11150
* 6 112
s 11175
* 11176 1
* 253 0
s 11178
= 11177 11179
imp 11180 89
all 11181
imp 11182 89
imp 11167 11183
all 11184
spec 11170 0 1286
spec 181 1 1286
imp 97 186
imp 251 11188
= 736 17
imp 11190 89
all 11191
imp 11192 89
imp 108 5416
imp 11193 11194
all 11195
spec 125 193 1286
spec 11196 0 11197
spec 11189 1 11198
mp 11167 11199 1286
spec 97 1 1286
mp 97 11200 11201
mp 180 11187 11202
intro 11203
dne 11204
intro 11205
gen 11206
mp 11185 11186 11207
intro 11208
intro 11209
mp 11173 11174 11210
spec 8170 5 8171
mp 102 11212 8173
mp 450 11213 1286
mp 204 1286 11214
= 7 632
imp 11216 89
all 11217
imp 11218 89
* 7650 17
s 11220
= 8977 11221
imp 11222 89
all 11223
imp 11224 89
imp 11219 11225
all 11226
imp 11227 89
all 11228
imp 11229 89
* 455 5
= 11231 9179
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
all 11236
= 113 112
imp 11238 89
all 11239
imp 11240 89
* 585 5
= 11242 9190
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 8958 11249
imp 9127 11250
imp 7648 11251
imp 7641 11252
imp 7193 7698
imp 315 11254
all 11255
* 756 5
s 9215
= 11257 11258
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 450 11265
imp 7779 11266
imp 11256 11267
imp 7694 11268
all 11269
= 302 590
imp 11271 89
all 11272
imp 11273 89
= 59 761
imp 11275 89
all 11276
imp 11277 89
imp 434 11278
imp 315 11279
all 11280
* 789 5
* 6887 1
s 11283
= 11282 11284
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
imp 450 11291
imp 446 11292
imp 11281 11293
imp 11274 11294
all 11295
all 11296
spec 471 112 1286
spec 11297 17 11298
spec 11270 17 11299
spec 11253 5 11300
mp 430 11301 1286
mp 442 11302 1286
spec 92 17 1286
mp 11241 11303 11304
mp 811 11305 1286
= 7 634
imp 11307 89
all 11308
imp 11309 89
* 9319 17
s 11311
= 9351 11312
imp 11313 89
all 11314
imp 11315 89
imp 11310 11316
all 11317
imp 11318 89
all 11319
imp 11320 89
= 7 844
imp 11322 89
all 11323
imp 11324 89
* 7923 1
* 7954 17
s 11327
= 11326 11328
imp 11329 89
all 11330
imp 11331 89
imp 11325 11332
all 11333
imp 11334 89
all 11335
imp 11336 89
* 127 11312
+ 11338 17
* 9319 11339
s 11340
= 9351 11341
imp 11342 89
all 11343
imp 11344 89
imp 11310 11345
all 11346
* 17 9179
+ 11348 1
spec 11335 11349 1286
* 789 1
= 11351 5
imp 11352 89
all 11353
imp 11354 89
s 9425
* 9026 11356
* 112 11356
+ 11358 5
* 7650 11359
s 11360
= 1 11341
* 9319 1
s 11363
* 127 11364
+ 11365 1
* 9319 11366
s 11367
* 9321 11364
= 11368 11369
* 7954 1
s 11371
* 5 11372
+ 11373 1
* 7954 11374
s 11375
* 7954 5
s 11377
* 11378 11372
= 11376 11379
all 11380
spec 482 7650 1286
spec 11381 112 11382
spec 11370 5 11383
refl 11361
law 11385
subst 11362 11361 11357 11384 11386
imp 1880 89
* 9321 11312
= 9351 11389
imp 11390 89
all 11391
imp 11392 89
* 7954 435
s 11394
= 11351 11395
imp 11396 89
all 11397
imp 11398 89
* 11395 5
= 11351 11400
imp 11401 89
all 11402
imp 11403 89
imp 11399 11404
= 9271 17
imp 11406 89
all 11407
imp 11408 89
= 9271 69
imp 11410 89
all 11411
imp 11412 89
imp 11409 11413
all 11414
* 193 583
s 11416
spec 335 11417 1286
spec 11415 9026 11418
spec 11405 11356 11419
= 7 435
imp 11421 89
all 11422
imp 11423 89
= 11326 11395
imp 11425 89
all 11426
imp 11427 89
imp 9348 11428
spec 11429 1 1286
spec 209 127 8910
spec 338 1 1286
spec 337 127 11432
mp 11310 11433 1286
mp 7038 11431 11434
mp 11388 11435 1286
mp 11424 11430 11436
mp 9355 11420 11437
mp 11393 1286 11438
intro 11439
* 7954 112
s 11441
* 11395 11442
= 11326 11443
imp 11444 89
all 11445
imp 11446 89
subst 4836 1 127 1286 4840
* 844 761
s 11449
* 11450 1
= 11451 5
imp 11452 89
all 11453
imp 11454 89
* 11356 9026
= 1 11389
* 9321 1
* 1 9321
= 11458 11459
spec 66 9026 1286
spec 11460 11356 11461
refl 11357
law 11463
subst 11457 11357 11456 11462 11464
* 6857 1
= 11466 11312
imp 11467 89
all 11468
imp 11469 89
= 11451 11442
imp 11471 89
all 11472
imp 11473 89
* 11442 5
= 11451 11475
imp 11476 89
all 11477
imp 11478 89
imp 11474 11479
* 1018 794
s 11481
* 11482 1
= 11483 17
imp 11484 89
all 11485
imp 11486 89
= 11483 69
imp 11488 89
all 11489
imp 11490 89
imp 11487 11491
all 11492
spec 335 6828 1286
spec 11493 11356 11494
spec 11480 9026 11495
* 6828 17
= 11497 11356
spec 11468 17 1286
mp 11498 11499 1286
intro 11500
mp 11470 11496 11501
subst 11455 11456 11357 11465 11502
subst 11447 127 1 11448 11503
mp 11393 1286 11504
intro 11505
mp 11388 11440 11506
intro 11507
dne 11508
subst 11355 11357 11361 11387 11509
intro 11510
gen 11511
mp 11347 11350 11512
intro 11513
mp 11337 1286 11514
intro 11515
gen 11516
mp 11234 1286 11517
intro 11518
dne 11519
mp 11321 1286 11520
intro 11521
gen 11522
mp 11237 11306 11523
intro 11524
dne 11525
mp 11230 1286 11526
intro 11527
gen 11528
mp 11148 11215 11529
intro 11530
dne 11531
intro 11532
intro 11533
gen 11534
mp 11163 11211 11535
mp 11151 11155 11536
intro 11537
intro 11538
gen 11539
gen 11540
mp 514 11144 11541
intro 11542
s 148
* 17 11544
+ 11545 5
* 112 11546
s 11547
= 11548 1
* 17 17
* 5 11550
* 1 11551
+ 4047 1470
+ 11552 11553
+ 51 11554
s 419
* 11556 11544
= 1 11557
= 11557 1
+ 51 1470
+ 51 4047
* 11560 11561
+ 51 1474
+ 51 10216
* 11563 11564
= 11565 1
+ 11552 1470
+ 11561 11567
* 5 10220
+ 11569 1474
+ 11564 11570
= 11571 1
+ 4047 11567
+ 51 11573
+ 10216 11570
+ 51 11575
= 11576 302
+ 11569 1
+ 10216 11578
+ 10216 1
+ 11569 11580
= 11579 11581
+ 3872 8
+ 3872 1
+ 5 11584
= 11583 11585
all 11586
spec 34 4047 1286
spec 11587 11552 11588
spec 11582 1470 11589
refl 11574
law 11591
subst 11577 11573 11554 11590 11592
+ 11564 1
+ 51 11580
= 11594 11595
+ 1727 1
= 11597 11049
all 11598
spec 23 51 1286
spec 11599 4047 11600
spec 11596 11567 11601
subst 11572 11574 11555 11593 11602
* 51 11561
* 1470 11561
+ 11604 11605
* 51 11564
* 1474 11564
+ 11607 11608
= 11609 1
+ 11561 11605
+ 11564 11608
= 11612 11594
= 11608 1
+ 1470 11552
+ 1 1474
= 3975 11616
spec 15 1470 1286
spec 11617 11552 11618
* 1470 4047
+ 10519 11620
* 1474 51
* 1474 10216
+ 11622 11623
= 11624 1
+ 1470 11620
+ 1474 11623
= 11627 3975
= 11623 1
* 1 11550
* 5 11630
* 5 10219
* 17 11632
= 11633 1
* 64 11550
spec 10527 11550 10528
* 59 11550
* 69 10219
* 1 10219
= 11638 11639
= 70 4047
spec 66 5 1286
spec 11641 1 11642
refl 11637
law 11644
subst 11640 59 64 11643 11645
= 1 11638
spec 1557 1 1558
spec 84 11550 11648
subst 11647 11637 11631 11649 11645
subst 11634 11637 11635 11646 11650
subst 11634 11635 11552 11636 11651
* 17 4047
* 5 11653
* 112 10216
* 17 11655
= 11656 70
= 11655 1
* 4047 17
* 10216 1
* 5 324
= 11660 11661
spec 85 17 10094
spec 11662 17 11663
* 70 17
* 148 112
= 11666 1611
spec 1689 1 1690
refl 11665
law 11669
subst 11667 70 4047 11668 11670
= 1 11666
spec 1513 1 1514
spec 1556 17 11673
subst 11672 11665 11653 11674 11670
subst 11658 11665 11659 11671 11675
subst 11658 11659 11630 11664 11676
refl 11654
law 11678
subst 11657 11653 11630 11677 11679
spec 1859 4047 1860
subst 11629 11654 11631 11680 11681
subst 11629 11631 11552 11652 11682
refl 11626
law 11684
subst 11628 11620 11552 11683 11685
+ 1 11623
= 11624 11687
spec 53 1470 1286
refl 11621
law 11690
subst 11688 10519 1470 11689 11691
subst 11625 11626 11615 11686 11692
* 1474 302
+ 11622 1857
= 11694 11695
* 3947 8
* 3947 5
+ 11698 3950
= 11697 11699
all 11700
spec 74 1470 1286
spec 11701 51 11702
spec 11696 4047 11703
subst 11614 11621 11615 11693 11704
subst 11614 11615 11567 11619 11705
refl 11611
law 11707
subst 11613 11605 11567 11706 11708
+ 1 11608
= 11609 11710
= 11607 1
* 51 51
* 51 4047
+ 11713 11714
* 51 10216
+ 11713 11716
= 11717 1
+ 51 11714
+ 51 11716
= 11720 302
spec 56 4047 1286
refl 11719
law 11723
subst 11721 11714 4047 11722 11724
+ 1 11716
= 11717 11726
spec 56 51 1286
refl 11715
law 11729
subst 11727 11713 51 11728 11730
subst 11718 11719 11561 11725 11731
* 51 302
+ 11713 55
= 11733 11734
spec 11018 51 11019
spec 11735 4047 11736
subst 11712 11715 11561 11732 11737
refl 11606
law 11739
subst 11711 11604 11561 11738 11740
subst 11610 11611 11568 11709 11741
* 11563 1
+ 55 1857
= 11743 11744
spec 1731 1470 1732
spec 11745 11561 11746
subst 11566 11606 11568 11742 11747
subst 11566 11568 11555 11603 11748
* 11560 473
* 11563 11544
= 11751 11743
= 11544 1
+ 4047 51
+ 1 10216
= 11580 11755
spec 15 4047 1286
spec 11756 51 11757
s 4047
+ 10216 51
= 1 11760
= 11760 1
+ 4047 0
s 11763
+ 10216 0
s 11765
= 11766 193
add0 4047
law 11768
refl 11764
law 11770
subst 11767 11763 4047 11769 11771
addS 4047 0
law 11773
subst 11762 11764 11759 11772 11774
refl 11754
law 11776
subst 11761 11754 11759 11775 11777
= 11544 193
refl 473
law 11780
subst 11779 70 4047 11668 11781
subst 11753 11759 11754 11778 11782
subst 11753 11754 11561 11758 11783
refl 11750
law 11785
subst 11752 473 11561 11784 11786
* 1 11544
= 11557 11788
= 11556 1
+ 1470 51
spec 11617 51 11618
s 1470
+ 1474 51
= 1 11794
= 11794 1
+ 1470 0
s 11797
+ 1474 0
s 11799
= 11800 193
add0 1470
law 11802
refl 11798
law 11804
subst 11801 11797 1470 11803 11805
addS 1470 0
law 11807
subst 11796 11798 11793 11806 11808
refl 11791
law 11810
subst 11795 11791 11793 11809 11811
= 11556 193
refl 478
law 11814
subst 11813 69 1470 1691 11815
subst 11790 11793 11791 11812 11816
subst 11790 11791 11560 11792 11817
refl 479
law 11819
subst 11789 478 11560 11818 11820
subst 11559 11750 11562 11787 11821
subst 11559 11562 11555 11749 11822
subst 11558 479 11555 11823 11820
+ 11554 51
+ 10216 1474
+ 11569 11826
+ 11827 51
= 11828 1
+ 51 11553
+ 11552 11830
+ 11569 302
+ 51 11578
= 11832 11833
* 17 10241
+ 11835 8
+ 11835 1
+ 5 11837
= 11836 11838
all 11839
spec 34 11552 1286
spec 11840 51 11841
spec 11834 11553 11842
+ 11553 51
+ 11552 11844
+ 11826 51
+ 11569 11846
= 11847 11578
= 11846 1
+ 4047 11560
+ 10216 302
= 11851 11595
spec 11587 51 11588
spec 11852 1470 11853
+ 4047 11791
+ 10216 11794
= 11856 11580
refl 11855
law 11858
subst 11857 11791 11560 11792 11859
+ 11826 1
+ 10216 3975
= 11861 11862
+ 3872 5
+ 11864 1
= 11865 11583
all 11866
spec 23 4047 1286
spec 11867 1470 11868
spec 11863 51 11869
subst 11849 11855 11850 11860 11870
subst 11849 11850 11830 11854 11871
refl 11845
law 11873
subst 11848 11844 11830 11872 11874
+ 11827 1
+ 11569 11861
= 11876 11877
+ 11835 5
+ 11879 1
= 11880 11836
all 11881
spec 23 11552 1286
spec 11882 11553 11883
spec 11878 51 11884
subst 11829 11845 11831 11875 11885
subst 11829 11831 11555 11843 11886
s 11554
= 1 11828
+ 11554 0
s 11890
+ 11827 0
s 11892
= 11893 193
add0 11554
law 11895
refl 11891
law 11897
subst 11894 11890 11554 11896 11898
addS 11554 0
law 11900
subst 11829 11891 11888 11899 11901
refl 11825
law 11903
subst 11889 11825 11888 11902 11904
= 11548 193
= 11547 1
* 1 1470
+ 11908 5
+ 1 11909
* 17 11910
* 5 1474
+ 11912 17
+ 5 11913
* 112 11914
= 11915 1
* 17 11909
+ 70 11917
* 112 11913
+ 148 11919
= 11920 1
+ 4047 11917
+ 10216 11919
= 11923 11580
= 11919 1
* 17 11908
+ 11926 69
* 112 11912
+ 11928 419
= 11929 1
+ 11552 69
+ 11569 419
= 11932 11578
refl 11931
law 11934
subst 11933 69 1470 1691 11935
+ 1 419
= 11929 11937
= 11928 1
* 17 1470
* 1 11940
* 5 10910
= 11942 59
= 10910 1
* 1470 17
spec 1859 17 1860
* 69 17
= 10916 1611
refl 11947
law 11949
subst 11948 69 1470 1691 11950
= 1 10916
spec 3989 17 3990
subst 11952 11947 11940 11953 11950
subst 11944 11947 11945 11951 11954
subst 11944 11945 11551 11946 11955
refl 11941
law 11957
subst 11943 11940 11551 11956 11958
* 4047 1470
spec 11662 1470 11663
* 70 1470
* 148 1474
= 11963 10218
refl 11962
law 11965
subst 11964 70 4047 11668 11966
= 1 11963
spec 1556 1470 11673
subst 11968 11962 11926 11969 11966
subst 11939 11962 11960 11967 11970
subst 11939 11960 11941 11961 11971
subst 11939 11941 11552 11959 11972
refl 11927
law 11974
subst 11938 11926 11552 11973 11975
subst 11930 11931 11567 11936 11976
+ 11912 1
* 112 11978
+ 11928 324
= 11979 11980
spec 4011 11908 4012
spec 11981 5 11982
subst 11925 11927 11567 11977 11983
refl 11922
law 11985
subst 11924 11917 11567 11984 11986
+ 1 11919
= 11920 11988
refl 11918
law 11990
subst 11989 70 4047 11668 11991
subst 11921 11922 11573 11987 11992
spec 4011 1 4012
spec 9616 11909 11994
subst 11916 11918 11573 11993 11995
subst 11916 11573 11554 11590 11996
= 11547 324
= 11546 1
+ 11909 1
+ 11913 5
= 12001 1
+ 11908 13
+ 11912 8
+ 5 11978
= 12004 12005
* 17 3947
+ 12007 8
+ 12007 1
+ 5 12009
= 12008 12010
all 12011
spec 34 11908 1286
spec 12012 1 12013
spec 12006 5 12014
+ 11908 8
+ 11912 18
= 12017 11978
refl 12016
law 12019
subst 12018 8 13 9806 12020
+ 11913 1
+ 11912 25
= 12022 12023
+ 12007 5
+ 12025 1
= 12026 12008
all 12027
spec 23 11908 1286
spec 12028 5 12029
spec 12024 1 12030
subst 12002 12016 12003 12021 12031
subst 12002 12003 11910 12015 12032
= 11546 13
= 11545 1
* 5 11561
* 17 11564
= 12037 1
+ 5 11908
spec 8936 11908 8937
* 5 4047
+ 9600 12041
* 17 10216
+ 9603 12043
= 12044 1
+ 5 12041
+ 17 12043
= 12047 25
= 12043 1
* 64 17
spec 10527 17 10528
* 59 17
* 69 112
= 12053 1611
refl 12052
law 12055
subst 12054 59 64 11643 12056
= 1 12053
spec 84 17 11648
subst 12058 12052 12041 12059 12056
subst 12049 12052 12050 12057 12060
subst 12049 12050 11908 12051 12061
refl 12046
law 12063
subst 12048 12041 11908 12062 12064
+ 1 12043
= 12044 12066
refl 12042
law 12068
subst 12067 9600 5 9626 12069
subst 12045 12046 12039 12065 12070
spec 9633 4047 9634
subst 12038 12042 12039 12071 12072
subst 12038 12039 11909 12040 12073
= 11545 70
refl 474
law 12076
subst 12075 473 11561 11784 12077
subst 12035 12036 11909 12074 12078
refl 475
law 12080
subst 12034 474 11909 12079 12081
subst 11999 12000 11910 12033 12082
refl 476
law 12084
subst 11998 475 11910 12083 12085
subst 11907 11911 11554 11997 12086
refl 477
law 12088
subst 11906 476 11554 12087 12089
subst 11549 11888 11825 11905 12090
subst 11549 11825 11555 11887 12091
subst 11549 11555 479 11824 12092
gen 12093
gen 12094
gen 12095
mp 483 11543 12096
intro 12097
* 6218 5
* 6828 1
s 12100
= 12099 12101
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
= 58 435
imp 12109 89
all 12110
spec 7647 193 1286
spec 306 1 1286
mp 306 12112 12113
= 113 127
imp 12115 89
all 12116
imp 12117 89
imp 706 186
imp 7494 12119
spec 11196 17 11197
spec 12120 112 12121
+ 193 5
= 12123 17
spec 492 5 1286
+ 6 17
= 12126 1
+ 51 13
+ 168 5
= 1 12129
= 12129 1
+ 51 17
+ 12132 5
= 12133 1
+ 51 18
= 12135 302
refl 11049
law 12137
subst 12136 8 13 9806 12138
+ 12132 1
+ 51 25
= 12140 12141
spec 11599 5 11600
spec 12142 1 12143
subst 12134 11049 12128 12139 12144
= 12129 13
= 168 1
+ 5 51
spec 8936 51 8937
+ 17 51
= 1 12150
= 12150 1
+ 5 0
s 12153
+ 17 0
s 12155
= 12156 193
add0 5
law 12158
refl 12154
law 12160
subst 12157 12153 5 12159 12161
addS 5 0
law 12163
subst 12152 12154 6 12162 12164
refl 12148
law 12166
subst 12151 12148 6 12165 12167
subst 12147 12148 1727 12149 12168
refl 7
law 12170
subst 12146 6 1727 12169 12171
subst 12131 11597 12128 12145 12172
subst 12130 7 12128 12173 12171
+ 302 5
spec 11599 1 11600
spec 11598 5 12176
= 12126 42
= 6 1
+ 1 51
spec 15 1 1286
spec 14 51 12181
= 1 12148
= 12148 1
+ 1 0
s 12185
= 12154 193
add0 1
law 12188
refl 12186
law 12190
subst 12187 12185 1 12189 12191
addS 1 0
law 12193
subst 12184 12186 193 12192 12194
refl 12180
law 12196
subst 12183 12180 193 12195 12197
subst 12179 12180 302 12182 12198
refl 12123
law 12200
subst 12178 193 302 12199 12201
subst 12127 12175 12128 12177 12202
subst 12127 12128 7 12174 12203
subst 12127 7 17 1286 12204
mp 12124 12125 12205
intro 12206
mp 494 12122 12207
mp 12118 12208 1286
mp 8958 12114 12209
* 7801 5
s 11466
= 12211 12212
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
* 6218 1
* 6217 6217
* 6217 12221
s 12222
= 12220 12223
imp 12224 89
all 12225
= 302 6217
imp 12227 89
all 12228
imp 12229 89
spec 417 451 1286
spec 5171 435 5172
mp 5161 12232 5174
mp 7694 12233 1286
mp 12230 12231 12234
* 634 761
s 12236
* 12237 5
s 11451
= 12238 12239
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
* 632 7800
* 1291 12247
+ 12248 5
* 7801 12249
= 12250 12212
imp 12251 89
all 12252
imp 12253 89
* 369 6217
* 1288 12255
+ 12256 1
spec 12244 12257 1286
* 6218 12257
* 6828 12256
s 12260
= 12259 12261
spec 12252 12256 1286
= 12250 1
* 6218 12256
+ 12265 12220
* 7801 12248
+ 12267 12211
= 12268 1
+ 12265 12223
* 7800 7800
* 7800 12271
s 12272
+ 12267 12273
= 12274 1
* 584 12256
s 12276
+ 12265 12277
* 6766 12248
s 12279
+ 12267 12280
= 12281 1
+ 6218 584
* 12283 12256
s 12284
+ 7801 6766
* 12286 12248
s 12287
* 1 12248
s 12289
= 12288 12290
= 1 6857
= 6857 1
+ 369 168
* 12294 583
s 12295
+ 632 369
* 12297 590
s 12298
= 12299 1
+ 6217 584
s 12301
= 1 12286
+ 7801 1
+ 7800 1
s 12305
= 12304 12306
spec 11 6217 1286
spec 12307 584 12308
refl 12283
law 12310
subst 12303 12283 12302 12309 12311
= 12299 193
* 12297 1
+ 642 374
= 12314 12315
+ 634 5
* 12317 1
+ 5001 59
= 12318 12319
all 12320
spec 80 369 1286
spec 12321 168 12322
spec 12316 583 12323
refl 12296
law 12325
subst 12313 12295 12301 12324 12326
subst 12300 12302 12283 12312 12327
s 3912
= 6857 12329
+ 369 17
s 12331
= 1 12297
addS 369 17
law 12334
refl 12294
law 12336
subst 12333 12294 12332 12335 12337
= 634 193
+ 632 112
= 1 12340
refl 12331
law 12342
subst 12341 12331 127 1286 12343
refl 632
law 12345
subst 12339 127 12331 12344 12346
subst 9769 12332 12294 12338 12347
refl 6828
law 12349
subst 12330 632 12294 12348 12350
subst 12293 12296 12283 12328 12351
subst 12292 6828 12283 12352 12350
refl 12285
law 12354
subst 12291 12283 6828 12353 12355
+ 12265 12276
s 12357
+ 12267 12279
s 12359
= 12360 193
= 1 12287
* 12286 1
* 7801 1
* 6766 1
+ 12364 12365
= 12363 12366
+ 12237 5
* 12368 1
* 12237 1
+ 12370 59
= 12369 12371
all 12372
spec 80 6218 1286
spec 12373 584 12374
spec 12367 12256 12375
refl 12284
law 12377
subst 12362 12284 12357 12376 12378
refl 12358
law 12380
subst 12361 12357 12284 12379 12381
addS 12265 12276
law 12383
subst 12282 12358 12285 12382 12384
subst 12282 12285 12261 12356 12385
+ 12267 193
= 12274 12387
= 1 12279
= 12279 1
* 168 1288
* 583 12255
* 12391 12392
* 590 12247
* 1 12394
= 12395 12272
* 369 1291
= 1 12397
= 12397 1
* 369 267
* 632 5970
= 12401 642
refl 12400
law 12403
subst 12402 267 583 1286 12404
+ 11912 10216
+ 1470 12406
+ 5 12407
= 1 12401
= 12401 1
+ 5 1470
* 10378 12411
* 9748 10222
= 12413 1
+ 12411 12406
+ 10222 1
+ 17 3975
= 12416 12417
spec 9507 1470 9508
spec 12418 12406 12419
* 51 12411
* 112 12411
+ 12421 12422
* 51 10222
* 127 10222
+ 12424 12425
= 12426 1
+ 12411 12422
+ 10222 12425
= 12429 12416
= 12425 1
+ 10216 11912
+ 1 3872
= 11584 12433
spec 15 10216 1286
spec 12434 11912 12435
* 112 1470
+ 148 12437
* 127 1474
+ 146 12439
= 12440 1
+ 10216 12437
+ 3872 12439
= 12443 11584
= 12439 1
* 5 419
* 17 4331
= 12447 70
refl 12446
law 12449
subst 12448 419 1474 10618 12450
* 10216 17
* 3872 1
* 17 4008
= 12453 12454
spec 1557 112 1558
spec 12455 17 12456
* 148 17
* 146 112
= 12459 1611
refl 12458
law 12461
subst 12460 148 10216 10950 12462
= 1 12459
* 146 1
* 127 70
= 12465 12466
spec 10926 5 10927
spec 12467 17 12468
subst 12464 12458 12437 12469 12462
subst 12445 12458 12452 12463 12470
subst 12445 12452 12446 12457 12471
subst 12445 12446 11912 12451 12472
refl 12442
law 12474
subst 12444 12437 11912 12473 12475
+ 1 12439
= 12440 12477
refl 12438
law 12479
subst 12478 148 10216 10950 12480
subst 12441 12442 12432 12476 12481
* 127 25
+ 146 4008
= 12483 12484
* 435 8
+ 1561 4090
= 12486 12487
all 12488
spec 74 112 1286
spec 12489 5 12490
spec 12485 1470 12491
subst 12431 12438 12432 12482 12492
subst 12431 12432 12406 12436 12493
refl 12428
law 12495
subst 12430 12422 12406 12494 12496
+ 1 12425
= 12426 12498
= 12424 1
* 51 1470
+ 233 12501
+ 4023 10994
= 12503 1
+ 5 12501
+ 17 10994
= 12506 25
spec 56 1470 1286
refl 12505
law 12509
subst 12507 12501 1470 12508 12510
+ 1 10994
= 12503 12512
refl 12502
law 12514
subst 12513 233 5 4036 12515
subst 12504 12505 12411 12511 12516
spec 11014 1470 11020
subst 12500 12502 12411 12517 12518
refl 12423
law 12520
subst 12499 12421 12411 12519 12521
subst 12427 12428 12415 12497 12522
spec 11115 12411 11116
subst 12414 12423 12415 12523 12524
subst 12414 12415 12408 12420 12525
* 10378 267
* 9748 5970
= 12528 11113
= 5970 1
* 12132 5
* 10378 17
= 12532 1
+ 233 69
+ 4023 419
= 12535 1
+ 5 69
+ 17 419
= 12538 25
refl 12537
law 12540
subst 12539 69 1470 1691 12541
= 12535 11937
refl 12534
law 12544
subst 12543 233 5 4036 12545
subst 12536 12537 12411 12542 12546
= 11094 11097
spec 1731 17 1732
spec 12548 5 12549
subst 12533 12534 12411 12547 12550
= 5970 4047
= 369 1
spec 7309 51 7310
= 1 10572
= 10572 1
= 10577 193
add0 17
law 12558
refl 12156
law 12560
subst 12557 12155 17 12559 12561
addS 17 0
law 12563
subst 12556 12156 168 12562 12564
refl 12150
law 12566
subst 12555 12150 168 12565 12567
subst 12553 12150 12132 12554 12568
refl 267
law 12570
subst 12552 168 12132 12569 12571
subst 12530 12531 12411 12551 12572
refl 12527
law 12574
subst 12529 267 12411 12573 12575
* 1 5970
= 12401 12577
subst 12578 369 10378 10590 12404
subst 12410 12527 12412 12576 12579
subst 12410 12412 12408 12526 12580
subst 12409 12400 12408 12581 12404
+ 5 10216
* 12132 12583
+ 17 3872
* 10378 12585
= 12586 1
+ 1470 11912
+ 12583 12588
+ 1474 12007
+ 12585 12590
= 12591 1
+ 10216 12588
+ 5 12593
+ 3872 12590
+ 17 12595
= 12596 25
= 12595 1
+ 1470 12432
+ 3872 12007
+ 1474 12600
= 12601 3975
refl 12599
law 12603
subst 12602 12432 12406 12436 12604
+ 3872 3975
+ 1474 11584
= 12606 12607
+ 3895 8
+ 3895 1
+ 5 12610
= 12609 12611
all 12612
spec 34 10216 1286
spec 12613 1470 12614
spec 12608 11912 12615
subst 12598 12599 12407 12605 12616
refl 12594
law 12618
subst 12597 12593 12407 12617 12619
+ 12585 1
+ 17 11584
= 12621 12622
spec 9507 10216 9508
spec 12623 12588 12624
subst 12592 12594 12408 12620 12625
* 51 12583
* 17 12583
+ 12627 12628
* 51 12585
* 112 12585
+ 12630 12631
= 12632 1
+ 12583 12628
+ 12585 12631
= 12635 12621
= 12631 1
+ 69 12043
* 112 3872
+ 419 12639
= 12640 1
+ 1470 12043
+ 1474 12639
= 12643 3975
= 12639 1
* 1470 112
spec 1859 112 1860
* 419 127
= 12648 10089
refl 12053
law 12650
subst 12649 69 1470 1691 12651
= 1 12648
spec 3989 112 3990
subst 12653 12053 12043 12654 12651
subst 12645 12053 12646 12652 12655
subst 12645 12646 11912 12647 12656
refl 12642
law 12658
subst 12644 12043 11912 12657 12659
+ 1 12639
= 12640 12661
refl 12638
law 12663
subst 12662 69 1470 1691 12664
subst 12641 12642 12588 12660 12665
spec 4006 10216 4013
subst 12637 12638 12588 12666 12667
refl 12634
law 12669
subst 12636 12628 12588 12668 12670
+ 1 12631
= 12632 12672
= 12630 1
+ 233 11716
* 51 3872
+ 4023 12676
= 12677 1
+ 5 11716
+ 17 12676
= 12680 25
spec 56 10216 1286
refl 12679
law 12683
subst 12681 11716 10216 12682 12684
+ 1 12676
= 12677 12686
refl 12675
law 12688
subst 12687 233 5 4036 12689
subst 12678 12679 12583 12685 12690
spec 11014 10216 11020
subst 12674 12675 12583 12691 12692
refl 12629
law 12694
subst 12673 12627 12583 12693 12695
subst 12633 12634 12589 12671 12696
spec 12548 12583 12549
subst 12587 12629 12589 12697 12698
subst 12587 12589 12408 12626 12699
* 12132 1288
* 10378 1291
= 12702 11094
= 1291 1
* 10378 5
* 9748 17
= 12706 1
+ 233 148
+ 4023 146
= 12709 1
+ 5 148
+ 17 146
= 12712 25
refl 12711
law 12714
subst 12713 148 10216 10950 12715
+ 1 146
= 12709 12717
refl 12708
law 12719
subst 12718 233 5 4036 12720
subst 12710 12711 12583 12716 12721
spec 11115 5 11116
subst 12707 12708 12583 12722 12723
= 1291 4047
refl 1288
law 12726
subst 12725 369 10378 10590 12727
subst 12704 12705 12583 12724 12728
refl 12701
law 12730
subst 12703 1288 12583 12729 12731
* 1 1291
= 12397 12733
refl 12391
law 12735
subst 12734 168 12132 12569 12736
subst 12399 12701 12584 12732 12737
subst 12399 12584 12408 12700 12738
subst 12399 12408 12400 12582 12739
subst 12399 12400 6217 12405 12740
subst 12398 12391 6217 12741 12736
* 7800 1
= 12743 12272
= 1 12394
= 12394 1
* 583 369
* 12747 6217
* 590 632
* 12749 7800
* 1 7800
= 12750 12751
spec 3913 369 3914
refl 12748
law 12754
subst 12752 12747 6217 12753 12755
= 1 12750
* 12749 1
* 590 642
= 12758 12759
spec 4180 369 4181
spec 12760 6217 12761
subst 12757 12748 12392 12762 12755
subst 12746 12748 12221 12756 12763
refl 12392
law 12765
subst 12745 12392 12221 12764 12766
refl 12222
law 12768
subst 12744 12221 12392 12767 12769
subst 12396 6217 12391 12742 12770
* 1291 1
* 6766 12772
* 12397 1678
= 12773 12774
* 6812 59
* 761 1
* 639 12777
= 12776 12778
all 12779
* 1289 59
* 948 70
= 12781 12782
all 12783
all 12784
spec 425 168 1286
spec 12785 583 12786
spec 12780 1288 12787
spec 12775 12255 12788
subst 12390 12393 12222 12771 12789
refl 12276
law 12791
subst 12389 12276 12222 12790 12792
refl 12270
law 12794
subst 12388 12222 12276 12793 12795
subst 12275 12278 12261 12386 12796
+ 12267 1
= 12268 12798
refl 12266
law 12800
subst 12799 12220 12223 1286 12801
subst 12269 12270 12261 12797 12802
+ 12248 1
* 7801 12804
+ 12267 12364
= 12805 12806
* 12237 8
+ 12238 12370
= 12808 12809
all 12810
spec 74 6218 1286
spec 12811 12256 12812
spec 12807 1 12813
subst 12264 12266 12261 12803 12814
mp 12262 12263 12815
intro 12816
mp 12254 12258 12817
intro 12818
mp 12246 1286 12819
intro 12820
gen 12821
mp 12226 12235 12822
intro 12823
dne 12824
mp 12219 1286 12825
intro 12826
gen 12827
mp 12111 12210 12828
intro 12829
dne 12830
mp 12108 1286 12831
intro 12832
gen 12833
mp 449 1286 12834
intro 12835
dne 12836
intro 12837
intro 12838
intro 12839
intro 12840
gen 12841
gen 12842
gen 12843
gen 12844
mp 472 12098 12845
intro 12846
* 4331 69
= 12848 1
* 112 83
* 112 69
* 127 12851
= 12852 1
* 112 10526
* 146 148
= 1 12855
spec 12467 70 12468
refl 421
law 12858
subst 12856 421 12854 12857 12859
= 12852 4008
= 12851 1
* 17 148
= 1 12863
= 12863 1
= 12863 70
refl 10526
law 12867
subst 12866 70 4047 11668 12868
subst 12865 12041 11908 12062 12869
subst 12864 10526 11908 12870 12868
* 17 64
= 12437 1
* 1 69
= 12446 59
refl 12874
law 12876
subst 12875 69 1470 1691 12877
* 4047 5
spec 11662 5 11663
* 70 5
= 12458 4047
refl 12881
law 12883
subst 12882 70 4047 11668 12884
= 1 12458
spec 1556 5 11673
subst 12886 12881 12872 12887 12884
subst 12873 12881 12879 12885 12888
subst 12873 12879 12874 12880 12889
subst 12873 12874 11908 12878 12890
= 12851 324
refl 83
law 12893
subst 12892 59 64 11643 12894
subst 12862 12872 11908 12891 12895
subst 12862 11908 10526 12871 12896
refl 12850
law 12898
subst 12861 83 10526 12897 12899
subst 12853 12854 421 12860 12900
spec 10925 59 10928
subst 12849 12850 421 12901 12902
gen 12903
gen 12904
gen 12905
gen 12906
mp 426 12847 12907
intro 12908
spec 408 1 1286
mp 315 12910 1286
* 17 11550
s 12912
= 975 12913
imp 12914 89
all 12915
imp 12916 89
s 59
* 6 12918
= 12919 412
spec 12915 12918 1286
s 64
* 193 12922
* 1 1
* 1 12924
s 12925
= 12923 12926
subst 5154 5 193 1286 5156
* 6 5
s 12929
* 6454 12930
= 12931 1
+ 12924 12925
+ 12924 12933
+ 12924 12934
+ 1 12935
+ 1 12936
+ 1 12937
+ 51 12938
+ 51 12939
* 193 193
* 193 12941
s 12942
* 6 6
* 6 12944
s 12945
= 1 12946
= 12946 1
+ 12939 51
+ 410 411
+ 410 12950
+ 410 12951
+ 5 12952
+ 5 12953
+ 5 12954
+ 51 12955
+ 12956 51
= 12957 1
+ 12938 51
+ 51 12959
+ 12955 51
+ 51 12961
= 12962 302
= 12961 1
+ 51 12937
+ 1 12965
spec 11050 12937 11052
+ 12937 51
+ 1 12968
+ 12954 51
+ 5 12970
= 12971 8
= 12970 1
+ 51 12936
+ 1 12974
spec 11050 12936 11052
+ 12936 51
+ 1 12977
+ 12953 51
+ 5 12979
= 12980 8
= 12979 1
+ 51 12935
+ 1 12983
spec 11050 12935 11052
+ 12935 51
+ 1 12986
+ 12952 51
+ 5 12988
= 12989 8
= 12988 1
+ 51 12934
+ 12924 12992
+ 410 302
+ 410 1
+ 51 12995
= 12994 12996
+ 11550 8
+ 11550 1
+ 5 12999
= 12998 13000
all 13001
spec 34 12924 1286
spec 13002 51 13003
spec 12997 12934 13004
+ 12934 51
+ 12924 13006
+ 12951 51
+ 410 13008
= 13009 12995
= 13008 1
+ 51 12933
+ 12924 13012
spec 12997 12933 13004
+ 12933 51
+ 12924 13015
+ 12950 51
+ 410 13017
= 13018 12995
= 13017 1
+ 51 12925
+ 12924 13021
spec 12997 12925 13004
+ 12925 51
+ 12924 13024
+ 411 51
+ 410 13026
= 13027 12995
+ 411 1
+ 1 411
= 13029 13030
spec 15 12925 1286
spec 13031 51 13032
refl 13025
law 13034
subst 13028 13024 13021 13033 13035
+ 12950 1
+ 410 13029
= 13037 13038
+ 11550 5
+ 13040 1
= 13041 12998
all 13042
spec 23 12924 1286
spec 13043 12925 13044
spec 13039 51 13045
subst 13020 13025 13022 13036 13046
subst 13020 13022 13012 13023 13047
refl 13016
law 13049
subst 13019 13015 13012 13048 13050
+ 12951 1
+ 410 13037
= 13052 13053
spec 13043 12933 13044
spec 13054 51 13055
subst 13011 13016 13013 13051 13056
subst 13011 13013 12992 13014 13057
refl 13007
law 13059
subst 13010 13006 12992 13058 13060
+ 12952 1
+ 410 13052
= 13062 13063
spec 13043 12934 13044
spec 13064 51 13065
subst 12991 13007 12993 13061 13066
subst 12991 12993 12983 13005 13067
refl 12987
law 13069
subst 12990 12986 12983 13068 13070
+ 12953 1
+ 5 13062
= 13072 13073
spec 22 12935 9549
spec 13074 51 13075
subst 12982 12987 12984 13071 13076
subst 12982 12984 12974 12985 13077
refl 12978
law 13079
subst 12981 12977 12974 13078 13080
+ 12954 1
+ 5 13072
= 13082 13083
spec 22 12936 9549
spec 13084 51 13085
subst 12973 12978 12975 13081 13086
subst 12973 12975 12965 12976 13087
refl 12969
law 13089
subst 12972 12968 12965 13088 13090
+ 12955 1
+ 5 13082
= 13092 13093
spec 22 12937 9549
spec 13094 51 13095
subst 12964 12969 12966 13091 13096
subst 12964 12966 12939 12967 13097
refl 12960
law 13099
subst 12963 12959 12939 13098 13100
+ 12956 1
+ 51 13092
= 13102 13103
spec 11599 12938 11600
spec 13104 51 13105
subst 12958 12960 12940 13101 13106
s 12939
= 1 12957
+ 12939 0
s 13110
+ 12956 0
s 13112
= 13113 193
add0 12939
law 13115
refl 13111
law 13117
subst 13114 13110 12939 13116 13118
addS 12939 0
law 13120
subst 12958 13111 13108 13119 13121
refl 12949
law 13123
subst 13109 12949 13108 13122 13124
= 12946 193
= 12945 1
+ 1 12924
+ 1 13128
+ 51 13129
* 302 13130
+ 5 410
+ 5 13132
+ 51 13133
* 1727 13134
= 13135 1
+ 1 12934
+ 13130 13137
+ 5 12951
+ 13134 13139
= 13140 1
+ 13129 13137
+ 51 13142
+ 13133 13139
+ 51 13144
= 13145 302
= 13144 1
+ 13128 13137
+ 1 13148
+ 13132 13139
+ 5 13150
= 13151 8
= 13150 1
+ 12924 13137
+ 1 13154
+ 410 13139
+ 5 13156
= 13157 8
+ 410 8
+ 5 12995
= 13159 13160
spec 13002 1 13003
spec 13161 12934 13162
refl 13155
law 13164
subst 13158 13154 12936 13163 13165
+ 13132 1
= 13167 13160
spec 22 12924 9549
spec 13168 13137 13169
subst 13153 13155 12937 13166 13170
refl 13149
law 13172
subst 13152 13148 12937 13171 13173
+ 13133 1
+ 5 13167
= 13175 13176
spec 22 13128 9549
spec 13177 13137 13178
subst 13147 13149 12938 13174 13179
refl 13143
law 13181
subst 13146 13142 12938 13180 13182
+ 13134 1
+ 51 13175
= 13184 13185
spec 11599 13129 11600
spec 13186 13137 13187
subst 13141 13143 12939 13183 13188
* 51 13130
* 1 13130
+ 13190 13191
* 51 13134
* 5 13134
+ 13193 13194
= 13195 1
+ 13130 13191
+ 13134 13194
= 13198 13184
= 13194 1
* 1 13129
+ 52 13201
* 5 13133
+ 9600 13203
= 13204 1
+ 1 13201
+ 5 13203
= 13207 8
= 13203 1
* 1 13128
+ 12924 13210
* 5 13132
+ 410 13212
= 13213 12995
* 5 8
+ 410 59
= 13215 13216
spec 73 1 9654
spec 13217 12924 13218
refl 13211
law 13220
subst 13214 13210 12933 13219 13221
spec 13217 13128 13218
subst 13209 13211 12934 13222 13223
refl 13206
law 13225
subst 13208 13201 12934 13224 13226
+ 1 13203
= 13204 13228
refl 13202
law 13230
subst 13229 52 1 9662 13231
subst 13205 13206 13137 13227 13232
spec 9669 13129 9670
subst 13200 13202 13137 13233 13234
refl 13197
law 13236
subst 13199 13191 13137 13235 13237
+ 1 13194
= 13195 13239
= 13193 1
* 51 13129
+ 11713 13242
* 51 13133
+ 11713 13244
= 13245 1
+ 51 13242
+ 51 13244
= 13248 302
= 13244 1
* 51 13128
+ 55 13251
* 51 13132
+ 233 13253
= 13254 1
+ 1 13251
+ 5 13253
= 13257 8
= 13253 1
* 51 12924
+ 55 13260
* 51 410
+ 233 13262
= 13263 1
+ 1 13260
+ 5 13262
= 13266 8
spec 56 12924 1286
refl 13265
law 13269
subst 13267 13260 12924 13268 13270
+ 1 13262
= 13263 13272
refl 13261
law 13274
subst 13273 55 1 10147 13275
subst 13264 13265 13128 13271 13276
spec 11018 1 11019
spec 11017 12924 13278
subst 13259 13261 13128 13277 13279
refl 13256
law 13281
subst 13258 13251 13128 13280 13282
+ 1 13253
= 13254 13284
refl 13252
law 13286
subst 13285 55 1 10147 13287
subst 13255 13256 13129 13283 13288
spec 11017 13128 13278
subst 13250 13252 13129 13289 13290
refl 13247
law 13292
subst 13249 13242 13129 13291 13293
+ 1 13244
= 13245 13295
refl 13243
law 13297
subst 13296 11713 51 11728 13298
subst 13246 13247 13130 13294 13299
spec 11735 13129 11736
subst 13241 13243 13130 13300 13301
refl 13192
law 13303
subst 13240 13190 13130 13302 13304
subst 13196 13197 13138 13238 13305
spec 1731 1 1732
spec 1730 13130 13307
subst 13136 13192 13138 13306 13308
subst 13136 13138 12939 13189 13309
* 302 12941
* 1727 12944
= 13312 1728
= 12944 1
* 302 302
* 1727 1727
= 13316 1
+ 302 13128
spec 11598 13128 12176
* 1 302
+ 11733 13320
* 51 1727
* 5 1727
+ 13322 13323
= 13324 1
+ 302 13320
+ 1727 13323
= 13327 11597
= 13323 1
+ 52 12924
+ 9600 410
+ 1 410
= 13331 13332
refl 13330
law 13334
subst 13333 52 1 9662 13335
spec 9669 1 9670
subst 13329 13330 13128 13336 13337
refl 13326
law 13339
subst 13328 13320 13128 13338 13340
+ 1 13323
= 13324 13342
= 13322 1
+ 11713 233
= 13345 1
+ 51 55
+ 51 233
= 13348 302
refl 13347
law 13350
subst 13349 55 1 10147 13351
+ 1 233
= 13345 13353
refl 11734
law 13355
subst 13354 11713 51 11728 13356
subst 13346 13347 302 13352 13357
spec 11735 1 11736
subst 13344 11734 302 13358 13359
refl 13321
law 13361
subst 13343 11733 302 13360 13362
subst 13325 13326 13318 13341 13363
spec 1730 302 13307
subst 13317 13321 13318 13364 13365
subst 13317 13318 13130 13319 13366
* 302 193
* 1727 6
= 13369 1728
refl 13368
law 13371
subst 13370 193 302 12199 13372
* 1 6
= 12944 13374
refl 12941
law 13376
subst 13375 193 302 12199 13377
subst 13314 13368 13315 13373 13378
subst 13314 13315 13130 13367 13379
refl 13311
law 13381
subst 13313 12941 13130 13380 13382
* 1 12944
= 12945 13384
refl 12942
law 13386
subst 13385 193 302 12199 13387
subst 13127 13311 13131 13383 13388
subst 13127 13131 12939 13310 13389
refl 12943
law 13391
subst 13126 12942 12939 13390 13392
subst 12948 13108 12949 13125 13393
subst 12948 12949 12940 13107 13394
subst 12947 12943 12940 13395 13392
+ 51 302
+ 51 13128
* 13397 13398
+ 51 1727
+ 51 13132
* 13400 13401
= 13402 1
+ 1 13137
+ 51 13404
+ 13398 13405
+ 5 13139
+ 51 13407
+ 13401 13408
= 13409 1
+ 13128 13405
+ 51 13411
+ 13132 13408
+ 51 13413
= 13414 302
= 13413 1
+ 12924 13405
+ 1 13417
+ 410 13408
+ 5 13419
= 13420 8
= 13419 1
+ 12924 13404
+ 51 13423
+ 410 13407
+ 51 13425
= 13426 302
= 13425 1
spec 13161 13137 13162
subst 13428 13155 12937 13166 13429
refl 13424
law 13431
subst 13427 13423 12937 13430 13432
spec 12997 13404 13004
subst 13422 13424 12965 13433 13434
refl 13418
law 13436
subst 13421 13417 12965 13435 13437
spec 13168 13405 13169
subst 13416 13418 12966 13438 13439
subst 13416 12966 12939 12967 13440
refl 13412
law 13442
subst 13415 13411 12939 13441 13443
+ 13401 1
+ 51 13167
= 13445 13446
spec 11599 13128 11600
spec 13447 13405 13448
subst 13410 13412 12940 13444 13449
* 51 13398
* 302 13398
+ 13451 13452
* 51 13401
* 1727 13401
+ 13454 13455
= 13456 1
+ 13398 13452
+ 13401 13455
= 13459 13445
= 13455 1
+ 1 12933
+ 13398 13462
+ 5 12950
+ 13401 13464
= 13465 1
+ 13128 13462
+ 51 13467
+ 13132 13464
+ 51 13469
= 13470 302
= 13469 1
+ 12924 13462
+ 1 13473
+ 410 13464
+ 5 13475
= 13476 8
spec 13161 12933 13162
refl 13474
law 13479
subst 13477 13473 13137 13478 13480
spec 13168 13462 13169
subst 13472 13474 13404 13481 13482
refl 13468
law 13484
subst 13471 13467 13404 13483 13485
spec 13447 13462 13448
subst 13466 13468 13405 13486 13487
* 1 13398
+ 13451 13489
* 5 13401
+ 13454 13491
= 13492 1
+ 13398 13489
+ 13401 13491
= 13495 13445
= 13491 1
+ 52 13210
+ 9600 13212
= 13499 1
+ 1 13210
+ 5 13212
= 13502 8
refl 13501
law 13504
subst 13503 13210 12933 13219 13505
+ 1 13212
= 13499 13507
refl 13498
law 13509
subst 13508 52 1 9662 13510
subst 13500 13501 13462 13506 13511
spec 9669 13128 9670
subst 13497 13498 13462 13512 13513
refl 13494
law 13515
subst 13496 13489 13462 13514 13516
+ 1 13491
= 13492 13518
= 13454 1
+ 11713 13251
+ 11713 13253
= 13522 1
+ 51 13251
+ 51 13253
= 13525 302
refl 13524
law 13527
subst 13526 13251 13128 13280 13528
= 13522 13284
refl 13521
law 13531
subst 13530 11713 51 11728 13532
subst 13523 13524 13398 13529 13533
spec 11735 13128 11736
subst 13520 13521 13398 13534 13535
refl 13490
law 13537
subst 13519 13451 13398 13536 13538
subst 13493 13494 13463 13517 13539
spec 1730 13398 13307
subst 13461 13490 13463 13540 13541
subst 13461 13463 13405 13488 13542
refl 13458
law 13544
subst 13460 13452 13405 13543 13545
+ 1 13455
= 13456 13547
refl 13453
law 13549
subst 13548 13451 13398 13536 13550
subst 13457 13458 13406 13546 13551
* 13400 1
+ 55 1728
= 13553 13554
spec 1731 302 1732
spec 13555 13398 13556
subst 13403 13453 13406 13552 13557
subst 13403 13406 12940 13450 13558
* 193 1
s 13560
* 13397 13561
* 13400 12930
= 13563 13553
= 12930 1
+ 13128 51
+ 13132 51
= 13567 1
+ 51 12924
+ 1 13569
spec 11050 12924 11052
+ 12924 51
+ 1 13572
+ 410 51
+ 5 13574
= 13575 8
= 12995 13332
spec 15 12924 1286
spec 13577 51 13578
refl 13573
law 13580
subst 13576 13572 13569 13579 13581
spec 13168 51 13169
subst 13568 13573 13570 13582 13583
subst 13568 13570 13398 13571 13584
s 13128
= 1 13567
+ 13128 0
s 13588
+ 13132 0
s 13590
= 13591 193
add0 13128
law 13593
refl 13589
law 13595
subst 13592 13588 13128 13594 13596
addS 13128 0
law 13598
subst 13568 13589 13586 13597 13599
refl 13566
law 13601
subst 13587 13566 13586 13600 13602
= 12930 193
= 12929 1
* 302 1
* 1727 5
= 13607 1
+ 55 12924
+ 233 410
= 13610 13332
refl 13609
law 13612
subst 13611 55 1 10147 13613
spec 1730 1 13307
subst 13608 13609 13128 13614 13615
= 12929 64
refl 13560
law 13618
subst 13617 193 302 12199 13619
subst 13605 13606 13128 13616 13620
refl 13561
law 13622
subst 13604 13560 13128 13621 13623
subst 13565 13586 13566 13603 13624
subst 13565 13566 13398 13585 13625
refl 13562
law 13627
subst 13564 13561 13398 13626 13628
* 1 12930
= 12931 13630
s 193
= 6454 1
+ 302 51
+ 1727 51
= 13635 1
+ 51 12180
+ 51 12148
= 13638 302
refl 13637
law 13640
subst 13639 12180 302 12182 13641
spec 11598 51 12176
subst 13636 13637 13397 13642 13643
s 302
= 1 13635
+ 302 0
s 13647
+ 1727 0
s 13649
= 13650 193
add0 302
law 13652
refl 13648
law 13654
subst 13651 13647 302 13653 13655
addS 302 0
law 13657
subst 13636 13648 13645 13656 13658
refl 13634
law 13660
subst 13646 13634 13645 13659 13661
= 6454 193
refl 13632
law 13664
subst 13663 193 302 12199 13665
subst 13633 13645 13634 13662 13666
subst 13633 13634 13397 13644 13667
* 13632 13561
refl 13669
law 13670
subst 13631 13632 13397 13668 13671
subst 12932 13562 13399 13629 13672
subst 12932 13399 12940 13559 13673
subst 12932 12940 12943 13396 13674
subst 12927 193 5 12928 13675
mp 12920 12921 13676
intro 13677
mp 12917 1286 13678
intro 13679
gen 13680
mp 196 12911 13681
intro 13682
dne 13683
intro 13684
gen 13685
mp 418 12909 13686
intro 13687
spec 198 1 1286
spec 1306 1 1307
mp 315 13690 1286
subst 4836 1 0 1286 4840
mp 1304 13691 13692
intro 13693
mp 192 13689 13694
intro 13695
gen 13696
mp 409 13688 13697
intro 13698
imp 396 89
all 13700
= 8191 17
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
imp 687 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
* 193 5
spec 386 13712 1286
spec 13711 17 13713
imp 695 89
all 13715
imp 13716 89
spec 13715 1 1286
imp 8198 695
* 452 1
+ 13720 5
= 13721 583
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 5935 13726
imp 13727 89
imp 13728 5944
all 13729
= 389 590
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
imp 257 13735
imp 13736 89
= 590 259
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
imp 257 13742
imp 13743 89
imp 13737 13744
all 13745
all 13746
spec 400 112 1286
spec 13747 17 13748
spec 13730 5 13749
spec 13719 1 13750
mp 396 13751 1286
mp 266 13718 13752
intro 13753
mp 13717 1286 13754
intro 13755
gen 13756
mp 13701 13714 13757
intro 13758
dne 13759
gen 13760
gen 13761
gen 13762
mp 407 13699 13763
intro 13764
mp 395 1286 8337
intro 13766
dne 13767
mp 257 1286 13768
mp 393 1286 1286
intro 13770
intro 13771
mp 395 1286 13772
intro 13773
dne 13774
spec 535 1 1286
= 1 8350
subst 13777 389 127 1286 8358
subst 4567 389 259 8359 13778
mp 260 13776 13779
intro 13780
mp 537 1286 13781
intro 13782
gen 13783
mp 392 13775 13784
intro 13785
dne 13786
mp 263 13769 13787
intro 13788
intro 13789
gen 13790
gen 13791
gen 13792
gen 13793
mp 401 13765 13794
intro 13795
= 375 168
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 373 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 385 13806
all 13807
= 7 168
imp 13809 89
all 13810
imp 13811 89
+ 975 5
= 13813 0
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
imp 13812 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
ind 385
+ 58 0
= 13825 0
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 306 13830
imp 13831 89
spec 13821 0 1286
mp 306 1286 12113
* 193 0
+ 13835 0
= 13836 0
spec 13827 0 1286
* 6 0
+ 13839 0
= 13840 1
mul0 193
law 13842
add0 13835
law 13844
subst 13841 13835 0 13843 13845
mp 13837 13838 13846
intro 13847
mp 13829 13834 13848
intro 13849
mp 13832 13833 13850
intro 13851
mp 13823 13824 13852
+ 642 5
= 13854 369
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
imp 11219 13859
imp 13860 89
imp 13861 89
all 13862
imp 13863 89
mp 379 1286 1286
intro 13865
intro 13866
mp 381 1286 13867
intro 13868
dne 13869
+ 5001 5
= 13871 632
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
imp 11310 13876
imp 13877 89
imp 13878 89
all 13879
imp 13880 89
= 6 369
imp 13882 89
= 6157 632
imp 13884 89
all 13885
imp 13886 89
+ 642 168
= 13888 369
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
imp 13887 13893
imp 13894 89
spec 13879 6 1286
imp 12147 89
= 6162 5
imp 13898 89
all 13899
imp 13900 89
imp 13897 13901
imp 5416 13902
spec 210 6 1286
spec 13903 369 13904
mp 7515 13905 1286
mp 13883 13906 1286
mp 13887 1286 13907
+ 374 6
= 13909 168
spec 13890 1 1286
+ 639 168
= 13912 1
s 375
s 8380
= 13915 193
refl 13914
law 13917
subst 13916 375 17 1286 13918
addS 374 5
law 13920
subst 13913 13914 168 13919 13921
mp 13910 13911 13922
intro 13923
mp 13892 13908 13924
intro 13925
mp 13895 13896 13926
intro 13927
mp 13881 1286 13928
intro 13929
+ 642 0
= 13931 369
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
imp 5165 13936
imp 13937 89
spec 13879 0 1286
spec 306 112 1286
mp 5165 1286 13940
* 369 193
+ 13942 0
= 13943 168
spec 13933 193 1286
+ 8814 0
= 13946 1
+ 374 369
= 8655 1
+ 64 1
+ 64 168
= 13950 13951
= 1 632
= 1 168
refl 6
law 13955
subst 13954 6 369 1286 13956
refl 369
law 13958
subst 13953 369 6 13957 13959
+ 58 6
refl 13961
law 13962
subst 13952 6 369 13960 13963
subst 13949 13909 168 13922 13964
mulS 369 1
law 13966
add0 13942
law 13968
subst 13947 13942 13948 13967 13969
subst 13947 13948 168 13965 13970
mp 13944 13945 13971
intro 13972
mp 13935 13941 13973
intro 13974
mp 13938 13939 13975
intro 13976
mp 13881 1286 13977
intro 13978
mp 13883 13930 13979
intro 13980
dne 13981
mp 13881 1286 13982
intro 13983
gen 13984
mp 378 13870 13985
intro 13986
dne 13987
intro 13988
mp 381 1286 8546
intro 13990
dne 13991
mp 373 13989 13992
mp 13864 1286 13993
intro 13994
gen 13995
mp 384 1286 13996
intro 13997
dne 13998
intro 13999
gen 14000
mp 13808 13853 14001
gen 14002
mp 387 13796 14003
intro 14004
= 8 369
imp 14006 89
all 14007
imp 14008 89
imp 14009 354
imp 315 14010
all 14011
imp 14012 358
imp 14013 89
imp 14014 89
imp 315 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 366 14020
all 14021
imp 216 89
all 14023
imp 14024 89
imp 14025 354
imp 315 14026
all 14027
imp 14028 200
imp 14029 89
imp 14030 89
imp 315 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
ind 366
= 59 168
imp 14038 89
all 14039
imp 14040 89
imp 14025 14041
imp 315 14042
all 14043
imp 102 89
imp 14044 14045
imp 14046 89
imp 14047 89
imp 306 14048
imp 14049 89
spec 14034 193 1286
= 302 0
imp 14052 89
all 14053
imp 14054 89
spec 181 0 1286
imp 108 315
imp 311 14057
all 14058
spec 125 51 1286
spec 14059 1 14060
spec 14058 0 14061
mp 315 14062 1286
mp 14025 14063 1286
mp 14055 14056 14064
intro 14065
dne 14066
intro 14067
intro 14068
gen 14069
mp 14044 1286 14070
mp 102 14071 8173
intro 14072
mp 14047 13834 14073
intro 14074
mp 14050 14051 14075
intro 14076
mp 14036 14037 14077
= 8 632
imp 14079 89
all 14080
imp 14081 89
imp 14082 354
imp 315 14083
all 14084
imp 706 89
imp 14085 14086
imp 14087 89
imp 14088 89
imp 315 14089
imp 14090 89
imp 14091 89
all 14092
imp 14093 89
* 5 168
= 302 14095
imp 14096 89
all 14097
imp 14098 89
* 17 369
= 59 14100
imp 14101 89
all 14102
imp 14103 89
imp 14009 14104
imp 315 14105
all 14106
= 113 14095
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
imp 14107 14112
imp 14113 89
imp 14114 89
imp 14099 14115
imp 14116 89
spec 14092 13374 1286
= 302 168
imp 14119 89
all 14120
imp 14121 89
spec 322 1 1286
spec 321 6 14123
mp 315 14124 1286
spec 306 5 1286
mp 14122 14125 14126
mp 14099 1286 14127
imp 13954 89
= 70 112
imp 14130 89
all 14131
imp 14132 89
= 70 148
imp 14134 89
all 14135
imp 14136 89
imp 14133 14137
spec 335 1 1286
spec 334 5 14139
spec 14138 168 14140
imp 434 487
imp 315 14142
spec 14143 1 1286
mp 315 14144 1286
spec 337 17 11432
spec 209 168 8910
mp 14009 14147 1286
mp 14129 14148 1286
mp 373 14146 14149
mp 350 14145 14150
mp 354 14141 14151
mp 14104 1286 14152
intro 14153
= 64 14095
spec 14102 5 1286
= 4047 14100
subst 4836 1 168 1286 4840
* 1 369
= 374 14159
spec 66 168 1286
spec 14160 5 14161
subst 14157 168 1 14158 14162
mp 14155 14156 14163
intro 14164
mp 14104 1286 14165
intro 14166
mp 14129 14154 14167
intro 14168
dne 14169
intro 14170
intro 14171
gen 14172
mp 14107 1286 14173
= 8 14095
imp 14175 89
all 14176
imp 14177 89
spec 7301 1 7302
spec 9077 13374 14179
mp 121 14180 1286
spec 345 1 1286
spec 344 6 14182
mp 14122 14183 14126
mp 14178 14181 14184
mp 14111 14174 14185
intro 14186
mp 14114 14128 14187
intro 14188
mp 14117 14118 14189
intro 14190
intro 14191
mp 121 1286 1286
intro 14193
intro 14194
mp 359 1286 14195
intro 14196
dne 14197
mp 121 14192 14198
intro 14199
mp 357 1286 1286
intro 14201
intro 14202
mp 359 1286 14203
intro 14204
dne 14205
mp 357 14200 14206
intro 14207
mp 360 1286 1286
intro 14209
intro 14210
mp 362 1286 14211
intro 14212
dne 14213
mp 360 14208 14214
intro 14215
mp 362 1286 7472
intro 14217
dne 14218
mp 315 14216 14219
intro 14220
mp 363 14221 1286
mp 14094 1286 14222
intro 14223
gen 14224
mp 365 1286 14225
intro 14226
dne 14227
intro 14228
gen 14229
mp 14022 14078 14230
gen 14231
mp 368 14005 14232
intro 14233
+ 9603 1
= 14235 69
imp 14236 89
all 14237
imp 14238 89
= 25 9603
imp 14240 89
all 14241
imp 14242 89
= 113 10423
imp 14244 89
all 14245
imp 14246 89
+ 10423 1
= 14248 5
imp 14249 89
all 14250
imp 14251 89
imp 14252 121
imp 14247 14253
spec 9078 9600 9079
spec 14254 59 14255
= 5 9600
spec 8917 9600 8918
= 1 9603
refl 9600
law 14260
subst 14259 9600 5 9626 14261
mp 14257 14258 14262
mp 14243 14256 14263
= 14248 148
imp 14265 89
all 14266
imp 14267 89
imp 315 14268
imp 11241 14269
= 147 1509
imp 14271 89
all 14272
imp 14273 89
imp 108 14274
imp 9127 14275
all 14276
= 4257 112
imp 14278 89
all 14279
imp 14280 89
+ 1517 1
= 14282 148
imp 14283 89
all 14284
imp 14285 89
imp 108 14286
imp 14281 14287
all 14288
all 14289
spec 157 5 1286
spec 14290 5 14291
spec 14277 51 14292
spec 14270 1 14293
mp 7507 14294 7509
mp 315 14295 1286
mp 14239 14264 14296
intro 14297
gen 14298
gen 14299
mp 346 14234 14300
intro 14301
+ 12150 1
= 14303 12148
imp 14304 89
all 14305
imp 14306 89
= 10303 18
imp 14308 89
all 14309
imp 14310 89
imp 14311 9075
all 14312
spec 166 5 1286
spec 14313 1 14314
spec 164 51 14315
= 169 12148
imp 14317 89
all 14318
imp 14319 89
= 14303 168
imp 14321 89
all 14322
imp 14323 89
+ 10572 1
= 14325 369
imp 14326 89
all 14327
imp 14328 89
= 14325 5
imp 14330 89
all 14331
imp 14332 89
imp 5416 14333
imp 14329 14334
+ 9770 1
= 14336 17
imp 14337 89
all 14338
imp 14339 89
= 14336 5
imp 14341 89
all 14342
imp 14343 89
imp 108 14344
imp 14340 14345
all 14346
spec 125 12148 1286
spec 14347 6 14348
spec 14335 12180 14349
= 12148 6
imp 12152 14333
spec 110 12148 1286
spec 14352 6 14353
subst 13954 6 1727 12169 13956
subst 12152 1727 6 14355 12149
mp 14351 14354 14356
mp 14324 14350 14357
= 7 12148
imp 14359 89
all 14360
imp 14361 89
= 736 168
imp 14363 89
all 14364
imp 14365 89
imp 186 5416
imp 14366 14367
spec 5429 193 5430
spec 14368 12180 14369
mp 173 14370 1286
= 193 12180
imp 12179 186
spec 110 193 1286
spec 14373 12180 14374
subst 12183 12180 302 12182 12197
subst 12179 302 12180 14376 12199
mp 14372 14375 14377
mp 14362 14371 14378
mp 14320 14358 14379
mp 14307 14316 14380
intro 14381
gen 14382
gen 14383
mp 339 14302 14384
intro 14385
= 4008 419
imp 14387 89
all 14388
imp 14389 89
* 112 64
= 14391 69
spec 14388 64 1286
= 4068 1
* 324 5
= 4212 4047
refl 14395
law 14397
subst 14396 324 17 1286 14398
= 1 4212
spec 10926 1 10927
spec 1512 5 14401
subst 14400 14395 14391 14402 14398
subst 14394 14395 69 14399 14403
mp 14392 14393 14404
intro 14405
mp 14390 1286 14406
intro 14407
gen 14408
mp 327 1286 14409
intro 14410
dne 14411
intro 14412
gen 14413
gen 14414
gen 14415
mp 336 14386 14416
intro 14417
+ 11713 1
= 14419 69
imp 14420 89
all 14421
imp 14422 89
= 302 11713
imp 14424 89
all 14425
imp 14426 89
= 14419 5
imp 14428 89
all 14429
imp 14430 89
imp 14431 315
imp 14427 14432
spec 14059 11713 14060
spec 14433 59 14434
= 51 11713
= 51 1
imp 14437 315
spec 110 51 1286
spec 14438 11713 14439
= 1 11713
refl 11713
law 14442
subst 14441 11713 51 11728 14443
mp 14436 14440 14444
mp 14427 14435 14445
= 14419 148
imp 14447 89
all 14448
imp 14449 89
imp 315 14450
imp 564 14451
= 9138 1509
imp 14453 89
all 14454
imp 14455 89
imp 108 14456
imp 430 14457
all 14458
spec 9153 5 9154
spec 14459 51 14460
spec 14452 1 14461
mp 311 14462 1286
mp 315 14463 1286
mp 14423 14446 14464
intro 14465
intro 14466
gen 14467
gen 14468
mp 323 14418 14469
intro 14470
imp 97 306
spec 175 0 1286
spec 14472 1 14473
mp 97 14474 11201
gen 14475
mp 307 14471 14476
intro 14477
= 51 240
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
imp 238 14483
imp 14484 89
= 51 259
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
imp 257 14490
imp 14491 89
= 51 278
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
imp 276 14497
imp 14498 89
imp 14492 14499
imp 251 14500
all 14501
all 14502
imp 14485 89
imp 14503 14504
imp 14505 89
imp 14506 89
imp 14485 14507
imp 14508 89
imp 14509 89
all 14510
imp 14511 89
spec 299 51 1286
s 11713
= 232 14514
imp 14515 89
all 14516
imp 14517 89
* 1 14514
+ 14519 51
= 51 14520
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
imp 14518 14525
imp 14526 89
* 168 51
s 14528
= 7 14529
imp 14530 89
all 14531
imp 14532 89
* 1 14529
+ 14534 5
= 51 14535
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 14533 14540
imp 14541 89
* 270 51
s 14543
= 269 14544
imp 14545 89
all 14546
imp 14547 89
* 1 14544
+ 14549 267
= 51 14550
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
imp 14548 14555
imp 14556 89
imp 14542 14557
imp 251 14558
all 14559
all 14560
imp 14527 89
imp 14561 14562
imp 14563 89
imp 14564 89
imp 14527 14565
imp 14566 89
spec 14510 51 1286
+ 231 0
= 14569 14514
spec 14516 0 1286
= 14569 1
+ 51 51
= 1 14514
= 14514 1
= 1 14573
= 14573 1
+ 51 0
s 14578
= 14579 193
add0 51
law 14581
refl 14579
law 14583
subst 14580 14578 51 14582 14584
addS 51 0
law 14586
subst 14577 14579 231 14585 14587
refl 14573
law 14589
subst 14576 14573 231 14588 14590
= 14514 193
refl 14514
law 14593
subst 14592 11713 51 11728 14594
subst 14575 231 14573 14591 14595
subst 14574 14514 14573 14596 14594
+ 14573 0
add0 14573
law 14599
= 14569 12185
refl 14569
law 14602
subst 14601 231 14573 14591 14603
subst 14572 14598 14573 14600 14604
subst 14572 14573 14514 14597 14605
mp 14570 14571 14606
intro 14607
mp 14518 1286 14608
* 0 14514
+ 14610 51
= 51 14611
spec 14522 0 1286
= 1 14611
= 14611 1
+ 0 51
spec 3 51 1286
= 14611 12180
= 14610 1
* 0 14573
spec 49 14573 1286
= 14610 48
refl 14610
law 14623
subst 14622 14514 14573 14596 14624
subst 14619 14620 0 14621 14625
refl 14611
law 14627
subst 14618 14610 0 14626 14628
subst 14615 14616 51 14617 14629
subst 14614 14611 51 14630 14628
mp 14612 14613 14631
intro 14632
mp 14524 14609 14633
intro 14634
mp 14527 1286 14635
mp 14561 1286 7571
mp 14527 14637 14635
intro 14638
mp 14564 14636 14639
intro 14640
mp 14567 14568 14641
intro 14642
mp 14512 14513 14643
intro 14644
mp 301 14478 14645
intro 14646
imp 117 89
= 221 220
* 112 193
= 220 14650
= 17 112
imp 14651 14652
imp 12118 14653
= 14650 221
= 112 5
imp 14655 14656
imp 9075 14657
all 14658
spec 226 5 1286
spec 14659 17 14660
spec 14654 1 14661
imp 14086 434
spec 206 17 1286
spec 14663 5 14664
mp 14648 14665 1286
mp 446 14662 14666
* 112 6
= 1 14668
refl 220
law 14670
subst 14669 220 221 1286 14671
mp 14649 14667 14672
subst 5154 5 17 14673 5156
mp 37 1286 14674
intro 14675
= 14650 220
imp 14677 5013
imp 132 14678
* 127 193
= 14680 221
= 127 5
imp 14681 14682
imp 7298 14683
all 14684
spec 226 17 1286
spec 14685 5 14686
spec 14679 1 14687
mp 117 14688 1286
mp 222 14689 1286
mp 37 1286 14690
intro 14691
mp 14648 14676 14692
intro 14693
dne 14694
intro 14695
gen 14696
gen 14697
gen 14698
mp 230 14647 14699
intro 14700
= 13374 0
= 127 128
= 1 9776
refl 10576
law 14705
subst 14704 10576 112 10580 14706
subst 14703 0 1 13692 14707
subst 5014 113 17 1286 14708
intro 14709
= 13950 0
= 10254 0
imp 14712 191
spec 218 64 1286
spec 14713 1 14714
+ 1470 5
= 14716 1
= 1 14095
mulS 1 5
law 14719
refl 13374
law 14721
subst 14718 13374 13950 14720 14722
subst 14717 13374 0 1286 14723
mp 14711 14715 14724
mp 191 14710 14725
intro 14726
+ 14668 13374
+ 14668 0
= 14728 14729
+ 1 14095
= 14731 12185
= 14095 0
imp 14732 14733
+ 1 14100
= 14735 13
= 14100 5
imp 14736 14737
all 14738
spec 46 13374 1286
spec 14739 0 14740
spec 14734 14668 14741
* 127 168
+ 14743 14095
= 14744 1
* 113 6
* 7113 168
= 14747 1
* 17 6
* 112 168
= 14750 1
+ 14743 0
= 1 14752
add0 14668
law 14754
refl 14729
law 14756
subst 14753 14729 14668 14755 14757
= 1 14743
refl 14668
law 14760
subst 14759 14668 14749 1286 14761
subst 14751 14668 14729 14758 14762
* 1 168
= 14747 14764
refl 14746
law 14766
subst 14765 113 17 1286 14767
subst 14748 14749 14729 14763 14768
+ 10216 112
+ 64 14770
+ 1 14771
= 1 14747
* 7308 1727
+ 5 127
* 14775 12132
= 14776 1
+ 1 64
+ 14778 14770
+ 12411 1
+ 5 10254
= 14780 14781
spec 22 64 9549
spec 14782 14770 14783
* 1 1727
* 112 1727
+ 14785 14786
* 5 12132
* 127 12132
+ 14788 14789
= 14790 1
+ 14778 14786
+ 12411 14789
= 14793 14780
= 14789 1
+ 112 10216
spec 9994 10216 9995
+ 10423 148
* 127 51
+ 14799 146
= 14800 1
+ 112 148
+ 127 146
= 14803 128
refl 14802
law 14805
subst 14804 148 10216 10950 14806
= 14800 12717
spec 53 112 1286
refl 14798
law 14810
subst 14808 10423 112 14809 14811
subst 14801 14802 14796 14807 14812
* 127 302
+ 14799 4008
= 14814 14815
spec 12489 51 12490
spec 14816 5 14817
subst 14795 14798 14796 14813 14818
subst 14795 14796 14770 14797 14819
refl 14792
law 14821
subst 14794 14786 14770 14820 14822
+ 1 14789
= 14790 14824
= 14788 1
+ 52 64
+ 9600 1470
+ 1 1470
= 14828 14829
refl 14827
law 14831
subst 14830 52 1 9662 14832
spec 9669 5 9670
subst 14826 14827 14778 14833 14834
refl 14787
law 14836
subst 14825 14785 14778 14835 14837
subst 14791 14792 14779 14823 14838
* 14775 1
+ 59 4008
= 14840 14841
spec 79 112 9680
spec 14842 1727 14843
subst 14777 14787 14779 14839 14844
subst 14777 14779 14772 14784 14845
* 7308 6
* 14775 168
= 14848 14840
refl 14847
law 14850
subst 14849 6 1727 12169 14851
spec 9994 1 9995
subst 14765 113 7308 14853 14767
subst 14748 14847 14774 14852 14854
subst 14748 14774 14772 14846 14855
subst 14773 14746 14772 14856 14767
+ 14770 14778
+ 3872 127
+ 14859 12411
= 14860 1
+ 64 112
+ 1 14862
+ 10216 14863
+ 1470 127
+ 5 14865
+ 3872 14866
= 14867 1
+ 10216 14862
+ 1 14869
+ 3872 14865
+ 5 14871
= 14872 8
+ 3872 10254
+ 1470 11584
= 14874 14875
spec 12613 64 12614
spec 14876 112 14877
refl 14870
law 14879
subst 14873 14869 14771 14878 14880
spec 12613 1 12614
spec 11586 14862 14882
subst 14868 14870 14772 14881 14883
+ 112 14778
+ 10216 14885
+ 127 12411
+ 3872 14887
= 14888 11584
= 14887 1
+ 112 64
+ 1 14891
+ 127 1470
+ 5 14893
= 14894 8
spec 9994 64 9995
refl 14892
law 14897
subst 14895 14891 14862 14896 14898
spec 10016 64 10017
subst 14890 14892 14863 14899 14900
refl 14886
law 14902
subst 14889 14885 14863 14901 14903
+ 14859 1
+ 3872 128
= 14905 14906
+ 3895 5
+ 14908 1
= 14909 12609
all 14910
spec 23 10216 1286
spec 14911 112 14912
spec 14907 14778 14913
subst 14861 14886 14864 14904 14914
subst 14861 14864 14772 14884 14915
+ 14770 13374
+ 14859 14095
= 14918 14905
= 14095 1
= 14095 59
subst 14921 6 1727 12169 14722
subst 14920 14785 14778 14835 14922
refl 14917
law 14924
subst 14919 13374 14778 14923 14925
= 14744 14731
= 14743 1
= 14743 4008
subst 14929 6 1727 12169 14761
subst 14928 14786 14770 14820 14930
refl 14728
law 14932
subst 14927 14668 14770 14931 14933
subst 14745 14917 14858 14926 14934
subst 14745 14858 14772 14916 14935
subst 14745 14772 14746 14857 14936
subst 14745 14746 14729 14769 14937
mp 14730 14742 14938
mp 14702 14727 14939
mp 5013 1286 14940
intro 14941
gen 14942
mp 116 1286 14943
intro 14944
dne 14945
intro 14946
intro 14947
gen 14948
gen 14949
gen 14950
mp 227 14701 14951
intro 14952
+ 5 193
= 14954 0
= 193 0
imp 14955 14956
imp 217 14957
all 14958
= 12185 0
= 0 0
imp 14960 14961
ind 217
refl 0
law 14964
intro 14965
mp 14962 14963 14966
= 9 0
nz 8
law 14969
s 18
= 14971 1
+ 17 6
= 1 14973
addS 5 1
law 14975
refl 14954
law 14977
subst 14974 14954 9 14976 14978
subst 14972 14954 0 1286 14979
mp 14968 14970 14980
intro 14981
dne 14982
intro 14983
intro 14984
gen 14985
mp 14959 14967 14986
gen 14987
mp 219 14953 14988
intro 14989
spec 5429 1 5430
spec 11195 5 14991
spec 6435 1 6436
mp 108 14993 1286
mp 187 14994 1286
mp 186 14992 14995
mp 204 14996 1286
mp 7552 7553 14997
intro 14998
dne 14999
intro 15000
intro 15001
gen 15002
gen 15003
mp 215 14990 15004
intro 15005
mp 192 13689 1286
= 633 112
imp 15008 89
all 15009
imp 15010 89
spec 15009 1 1286
+ 632 5
= 15013 1
= 1 133
refl 135
law 15016
subst 15015 135 17 1286 15017
subst 5016 17 135 15018 5024
= 15013 128
+ 51 7308
+ 112 193
+ 127 6
= 1 15023
= 15023 1
+ 112 302
+ 127 1727
= 15027 1
+ 51 113
+ 51 7113
= 15030 302
refl 15029
law 15032
subst 15031 113 7308 14853 15033
+ 127 302
+ 51 128
= 15035 15036
spec 10006 51 10007
spec 15037 1 15038
subst 15028 15029 15021 15034 15039
= 15023 128
refl 15022
law 15042
subst 15041 193 302 12199 15043
subst 15025 15026 15021 15040 15044
subst 15024 15022 15021 15045 15043
+ 10378 1
+ 9748 5
= 15048 1
+ 9748 1
= 15050 15036
spec 11599 112 11600
spec 15051 1 15052
subst 15049 15029 15021 15034 15053
= 15013 13
refl 736
law 15056
subst 15055 369 10378 10590 15057
subst 15014 15047 15021 15054 15058
subst 15014 15021 15022 15046 15059
subst 15020 193 5 12928 15060
subst 15014 135 17 15019 15061
mp 11190 15012 15062
intro 15063
mp 15011 1286 15064
intro 15065
gen 15066
mp 196 15007 15067
intro 15068
dne 15069
mp 11193 1286 15070
intro 15071
= 112 113
= 1 10576
refl 12155
law 15075
subst 15074 12155 17 12559 15076
subst 15073 0 1 13692 15077
subst 5712 25 5 1286 15078
mp 37 1286 15079
intro 15080
dne 15081
mp 11193 1286 15082
intro 15083
mp 192 15072 15084
intro 15085
dne 15086
mp 11193 1286 15087
intro 15088
gen 15089
mp 107 1286 15090
intro 15091
dne 15092
intro 15093
intro 15094
gen 15095
gen 15096
mp 211 15006 15097
intro 15098
imp 186 89
= 8 168
imp 15101 89
all 15102
imp 15103 89
imp 15100 15104
all 15105
imp 206 15106
all 15107
imp 97 89
imp 15109 14025
all 15110
ind 206
mp 97 1286 11201
intro 15113
dne 15114
intro 15115
gen 15116
mp 15111 15112 15117
= 25 369
imp 15119 89
all 15120
imp 15121 89
spec 175 1 1286
spec 174 17 15123
spec 14663 1 1286
= 633 6
imp 15126 89
all 15127
imp 15128 89
imp 706 15129
spec 175 17 1286
spec 15130 1 15131
mp 121 15132 1286
subst 5426 193 5 12928 15133
mp 11193 1286 15134
intro 15135
mp 358 15125 15136
mp 350 15124 15137
subst 14082 193 5 12928 15138
mp 15122 1286 15139
intro 15140
gen 15141
mp 196 15007 15142
intro 15143
dne 15144
mp 15104 1286 15145
intro 15146
spec 97 6 1286
subst 14009 0 1 13692 15148
mp 15104 1286 15149
intro 15150
mp 192 15147 15151
intro 15152
dne 15153
intro 15154
gen 15155
intro 15156
gen 15157
mp 15108 15118 15158
mp 207 15099 15159
intro 15160
imp 14956 89
= 6 193
imp 15163 89
all 15164
imp 15165 89
imp 15162 15166
imp 198 15167
all 15168
imp 14961 89
= 0 193
imp 15171 89
all 15172
imp 15173 89
imp 15170 15174
ind 198
mp 14961 1286 14965
intro 15177
dne 15178
intro 15179
mp 15175 15176 15180
= 193 193
spec 15164 1 1286
refl 193
law 15184
mp 15182 15183 15185
intro 15186
intro 15187
intro 15188
gen 15189
mp 15169 15181 15190
mp 199 15161 15191
intro 15192
mp 186 14992 1286
spec 110 1 1286
spec 109 5 15195
subst 5154 5 1 1286 5156
mp 4836 15196 15197
mp 204 15194 15198
mp 7552 7553 15199
intro 15200
intro 15201
gen 15202
gen 15203
mp 190 15193 15204
intro 15205
nz 1
law 15207
= 14954 12153
+ 1 6
= 15210 12185
= 6 0
imp 15211 15212
+ 1 168
= 15214 13
= 168 5
imp 15215 15216
all 15217
spec 46 193 1286
spec 15218 0 15219
spec 15213 5 15220
= 14973 1
= 1 12155
refl 12153
law 15224
subst 15223 12153 5 12159 15225
subst 12131 5 12153 15226 1286
+ 17 1727
= 15228 1
+ 17 302
= 15230 12141
spec 9848 51 9849
spec 15231 1 15232
subst 15229 11049 12128 12139 15233
= 14973 25
subst 15235 193 302 12199 14978
subst 15222 11048 12128 15234 15236
subst 15222 12128 7 12174 15237
subst 15222 7 12153 15227 15238
mp 15209 15221 15239
mp 14956 15208 15240
mp 89 1286 15241
intro 15242
gen 15243
mp 179 1286 15244
intro 15245
dne 15246
intro 15247
gen 15248
mp 182 15206 15249
intro 15250
spec 14364 1 1286
+ 369 5
= 15253 193
= 1 135
refl 25
law 15256
subst 15255 25 5 1286 15257
subst 5154 5 25 15258 5156
= 15253 1
+ 51 42
s 25
s 135
= 1 15263
= 15263 1
+ 42 51
+ 5 112
+ 15267 51
= 15268 1
+ 1 12132
spec 11050 17 11052
+ 1 12150
+ 5 10572
= 15273 8
refl 15272
law 15275
subst 15274 12150 12132 12554 15276
+ 15267 1
= 15278 9846
spec 22 17 9549
spec 15279 51 15280
subst 15269 15272 15270 15277 15281
subst 15269 15270 15261 15271 15282
s 42
= 1 15268
+ 42 0
s 15286
+ 15267 0
s 15288
= 15289 193
add0 42
law 15291
refl 15287
law 15293
subst 15290 15286 42 15292 15294
addS 42 0
law 15296
subst 15269 15287 15284 15295 15297
refl 15266
law 15299
subst 15285 15266 15284 15298 15300
= 15263 193
spec 7309 1 7310
refl 15262
law 15304
subst 15302 25 42 15303 15305
subst 15265 15284 15266 15301 15306
subst 15265 15266 15261 15283 15307
subst 15264 15262 15261 15308 15305
+ 10378 5
= 15310 1
+ 51 135
= 15312 302
refl 12141
law 15314
subst 15313 25 42 15303 15315
= 15047 15029
spec 11599 17 11600
spec 15317 1 15318
subst 15311 12141 15261 15316 15319
= 15253 13
refl 169
law 15322
subst 15321 168 12132 12569 15323
subst 15260 12140 15261 15320 15324
subst 15260 15261 15262 15309 15325
subst 15254 25 5 15259 15326
mp 170 15252 15327
intro 15328
mp 14366 1286 15329
intro 15330
gen 15331
mp 107 1286 15332
intro 15333
dne 15334
intro 15335
gen 15336
gen 15337
mp 176 15251 15338
intro 15339
spec 130 1 1286
+ 113 5
= 15342 18
= 10303 113
= 7113 112
imp 15344 15345
= 6982 8
= 6981 5
imp 15347 15348
all 15349
spec 40 113 1286
spec 15350 17 15351
spec 15346 5 15352
+ 7113 17
= 15354 1
+ 1 15267
+ 133 5
= 1 15357
= 15357 1
+ 17 127
+ 15360 5
= 15361 1
+ 5 7308
spec 32 112 9864
+ 17 7113
= 15365 25
refl 9846
law 15367
subst 15366 113 7308 14853 15368
+ 15360 1
+ 17 128
= 15370 15371
spec 9507 112 9508
spec 15372 1 15373
subst 15362 9846 15363 15369 15374
subst 15362 15363 15356 15364 15375
= 15357 13
spec 9994 5 9995
refl 159
law 15379
subst 15377 135 15267 15378 15380
subst 15359 15278 15356 15376 15381
subst 15358 159 15356 15382 15380
+ 7308 5
+ 14775 17
= 15385 1
+ 1 135
+ 5 133
= 15388 8
refl 15387
law 15390
subst 15389 135 15267 15378 15391
+ 14775 1
= 15393 10015
spec 22 112 9549
spec 15394 5 15395
subst 15386 15387 15356 15392 15396
= 15354 42
refl 15342
law 15399
subst 15398 113 7308 14853 15400
subst 15355 15384 15356 15397 15401
subst 15355 15356 159 15383 15402
subst 15355 159 18 1286 15403
mp 15343 15353 15404
mp 114 15341 15405
intro 15406
mp 132 1286 15407
intro 15408
gen 15409
mp 162 1286 15410
intro 15411
dne 15412
intro 15413
gen 15414
gen 15415
gen 15416
mp 167 15340 15417
intro 15418
+ 4096 1
= 15420 146
imp 15421 89
all 15422
imp 15423 89
+ 3907 1
= 15425 4096
imp 15426 89
all 15427
imp 15428 89
+ 10216 4008
+ 4096 15430
= 15431 146
spec 15427 15430 1286
+ 3872 64
+ 3907 15434
= 15435 1611
= 1 9397
refl 546
law 15438
subst 15437 546 127 1286 15439
subst 4518 127 546 15440 4632
* 9397 5
+ 3872 15442
+ 3907 15443
* 9397 1
= 15444 15445
= 1 7113
refl 113
law 15448
subst 15447 113 17 1286 15449
subst 5016 17 113 15450 5024
= 15444 1
+ 10216 3895
+ 3958 15453
+ 64 15454
* 546 113
* 9397 7113
= 1 15457
= 15457 1
+ 5 435
* 15460 7308
+ 17 583
* 15462 14775
= 15463 1
+ 64 10216
+ 3958 3895
+ 15465 15466
+ 1470 3872
+ 3961 3874
+ 15468 15469
= 15470 1
+ 10216 15466
+ 64 15472
+ 3872 15469
+ 1470 15474
= 15475 10254
+ 3872 9477
+ 3961 11584
= 15477 15478
spec 12613 3958 12614
spec 15479 3895 15480
refl 15473
law 15482
subst 15476 15472 15454 15481 15483
+ 15468 1
= 15485 14875
spec 10369 10216 10370
spec 15486 15466 15487
subst 15471 15473 15455 15484 15488
* 5 7308
* 435 7308
+ 15490 15491
* 17 14775
* 583 14775
+ 15493 15494
= 15495 1
+ 15465 15491
+ 15468 15494
= 15498 15485
= 15494 1
+ 4090 4096
+ 4021 3907
= 15502 1
+ 3958 4096
+ 3961 3907
= 15505 9477
spec 1524 112 1525
refl 15504
law 15508
subst 15506 4096 3895 15507 15509
+ 1 3907
= 15502 15511
refl 15501
law 15513
subst 15512 4090 3958 10079 15514
subst 15503 15504 15466 15510 15515
* 583 8
+ 4021 1506
= 15517 15518
* 590 8
+ 1534 1678
= 15520 15521
all 15522
spec 74 435 1286
spec 15523 1 15524
spec 15519 112 15525
subst 15500 15501 15466 15516 15526
refl 15497
law 15528
subst 15499 15491 15466 15527 15529
+ 1 15494
= 15495 15531
= 15493 1
+ 59 10216
+ 69 3872
= 15535 12433
refl 15534
law 15537
subst 15536 59 64 11643 15538
spec 9617 1 9618
spec 72 112 15540
subst 15533 15534 15465 15539 15541
refl 15492
law 15543
subst 15532 15490 15465 15542 15544
subst 15496 15497 15467 15530 15545
* 15462 1
+ 70 1506
= 15547 15548
* 135 1
+ 324 59
= 15550 15551
all 15552
spec 80 5 1286
spec 15553 435 15554
spec 15549 7308 15555
subst 15464 15492 15467 15546 15556
subst 15464 15467 15455 15489 15557
* 15460 113
* 15462 7113
= 15560 15547
refl 15559
law 15562
subst 15561 113 7308 14853 15563
* 1 7113
= 15457 15565
spec 9710 5 9711
refl 15456
law 15568
subst 15566 546 15460 15567 15569
subst 15459 15559 15461 15564 15570
subst 15459 15461 15455 15558 15571
subst 15458 15456 15455 15572 15569
+ 3958 10216
+ 64 15574
+ 3895 15575
+ 3961 3872
+ 1470 15577
+ 3874 15578
= 15579 1
+ 3895 15574
+ 64 15581
+ 3874 15577
+ 1470 15583
= 15584 10254
= 15583 1
+ 3895 10216
+ 3958 15587
+ 3874 3872
+ 3961 15589
= 15590 9477
+ 3874 1
+ 1 3874
= 15592 15593
spec 15 3895 1286
spec 15594 10216 15595
refl 15588
law 15597
subst 15591 15587 15453 15596 15598
+ 3874 9477
+ 3961 15592
= 15600 15601
+ 4064 8
+ 4064 1
+ 5 15604
= 15603 15605
all 15606
spec 34 3895 1286
spec 15607 3958 15608
spec 15602 10216 15609
subst 15586 15588 15454 15599 15610
refl 15582
law 15612
subst 15585 15581 15454 15611 15613
+ 3874 10254
+ 1470 15592
= 15615 15616
spec 15607 64 15608
spec 15617 15574 15618
subst 15580 15582 15455 15614 15619
* 546 1
+ 10216 15621
+ 3895 15622
+ 3874 15443
= 15624 15592
= 15443 1
+ 64 3958
+ 10216 15627
+ 1470 3961
+ 3872 15629
= 15630 1
+ 10216 3958
+ 64 15632
+ 3872 3961
+ 1470 15634
= 15635 10254
spec 12434 3958 12435
refl 15633
law 15638
subst 15636 15632 15574 15637 15639
spec 14876 3958 14877
subst 15631 15633 15575 15640 15641
= 15443 11584
= 15442 1
* 15460 1
* 15462 5
= 15646 1
+ 59 4090
+ 69 4021
= 15649 1
+ 64 4090
+ 1470 4021
= 15652 10254
refl 15651
law 15654
subst 15653 4090 3958 10079 15655
= 15649 10083
refl 15648
law 15658
subst 15657 59 64 11643 15659
subst 15650 15651 15627 15656 15660
spec 15549 1 15555
subst 15647 15648 15627 15661 15662
= 15442 64
refl 15621
law 15665
subst 15664 546 15460 15567 15666
subst 15644 15645 15627 15663 15667
refl 15622
law 15669
subst 15643 15621 15627 15668 15670
subst 15626 15628 15575 15642 15671
refl 15623
law 15673
subst 15625 15622 15575 15672 15674
+ 1 15443
= 15444 15676
+ 4096 15622
refl 15678
law 15679
subst 15677 4096 3895 15507 15680
subst 15452 15623 15576 15675 15681
subst 15452 15576 15455 15620 15682
subst 15452 15455 15456 15573 15683
subst 15446 113 17 15451 15684
subst 15436 546 127 15441 15685
mp 15432 15433 15686
intro 15687
mp 15429 1286 15688
intro 15689
gen 15690
mp 116 1286 15691
intro 15692
dne 15693
mp 15424 1286 15694
intro 15695
gen 15696
mp 131 1286 15697
intro 15698
dne 15699
intro 15700
intro 15701
gen 15702
gen 15703
gen 15704
gen 15705
mp 158 15419 15706
intro 15707
+ 1173 1
= 15709 133
imp 15710 89
all 15711
imp 15712 89
+ 583 127
+ 15714 1
= 15715 1173
imp 15716 89
all 15717
imp 15718 89
+ 1173 8
= 15720 133
spec 15717 8 1286
+ 15714 18
= 15723 7308
+ 9397 1
= 15723 15725
= 15723 1
+ 112 435
+ 5 15728
+ 1 15729
+ 546 113
+ 9397 7113
= 1 15732
= 15732 1
+ 15460 7308
+ 15462 14775
= 15736 1
+ 1 15728
+ 5 15738
spec 32 15728 9864
+ 435 7308
+ 5 15741
+ 583 14775
+ 17 15743
= 15744 25
= 15743 1
+ 1 1173
+ 5 15714
= 15748 8
spec 9710 112 9711
refl 15747
law 15751
subst 15749 1173 15728 15750 15752
+ 583 8
+ 5 1026
= 15754 15755
+ 590 8
+ 5 3696
= 15757 15758
all 15759
spec 34 435 1286
spec 15760 1 15761
spec 15756 112 15762
subst 15746 15747 15738 15753 15763
refl 15742
law 15765
subst 15745 15741 15738 15764 15766
+ 15462 1
+ 17 1026
= 15768 15769
spec 9507 435 9508
spec 15770 7308 15771
subst 15737 15742 15739 15767 15772
subst 15737 15739 15730 15740 15773
+ 15460 113
+ 15462 7113
= 15776 15768
refl 15775
law 15778
subst 15777 113 7308 14853 15779
+ 1 7113
= 15732 15781
refl 15731
law 15783
subst 15782 546 15460 15567 15784
subst 15734 15775 15735 15780 15785
subst 15734 15735 15730 15774 15786
subst 15733 15731 15730 15787 15784
+ 15728 13
+ 127 583
+ 15790 9558
= 15791 1
+ 1 15460
+ 112 15793
+ 5 15462
+ 127 15795
= 15796 1
+ 112 15460
+ 1 15798
+ 127 15462
+ 5 15800
= 15801 8
+ 127 25
= 15803 15371
spec 10006 5 10007
spec 15804 435 15805
refl 15799
law 15807
subst 15802 15798 15729 15806 15808
spec 10016 15460 10017
subst 15797 15799 15730 15809 15810
+ 435 13
+ 112 15812
+ 583 9558
+ 127 15814
= 15815 128
= 15814 1
+ 1 546
+ 5 9397
= 15819 8
refl 15818
law 15821
subst 15820 546 15460 15567 15822
spec 15756 5 15762
subst 15817 15818 15793 15823 15824
refl 15813
law 15826
subst 15816 15812 15793 15825 15827
+ 15790 1
+ 127 1026
= 15829 15830
+ 546 1
= 15832 10003
all 15833
spec 23 112 1286
spec 15834 435 15835
spec 15831 13 15836
subst 15792 15813 15794 15828 15837
subst 15792 15794 15730 15811 15838
+ 15728 8
+ 15790 18
= 15841 15829
refl 15840
law 15843
subst 15842 8 13 9806 15844
+ 1 18
= 15723 15846
refl 15720
law 15848
subst 15847 1173 15728 15750 15849
subst 15727 15840 15789 15845 15850
subst 15727 15789 15730 15839 15851
subst 15727 15730 15731 15788 15852
subst 15726 113 17 15451 15853
subst 15724 546 127 15441 15854
mp 15721 15722 15855
intro 15856
mp 15719 1286 15857
intro 15858
gen 15859
mp 116 1286 15860
intro 15861
dne 15862
mp 15713 1286 15863
intro 15864
gen 15865
mp 131 1286 15866
intro 15867
dne 15868
intro 15869
intro 15870
gen 15871
gen 15872
gen 15873
gen 15874
mp 145 15708 15875
intro 15876
= 10014 17
spec 14279 8 1286
+ 435 18
= 15880 1
= 15880 13
= 1 6981
subst 15883 7113 112 1286 7120
subst 1880 112 7113 15884 2852
+ 1 14775
+ 6981 5
= 1 15887
= 15887 1
+ 7305 5
= 15890 1
+ 5 4608
spec 32 127 9864
+ 17 546
= 15894 25
spec 9771 1 9772
refl 10015
law 15897
subst 15895 128 4608 15896 15898
+ 7305 1
+ 17 4257
= 15900 15901
spec 9507 127 9508
spec 15902 1 15903
subst 15891 10015 15892 15899 15904
subst 15891 15892 15886 15893 15905
= 15887 13
spec 9771 5 9772
refl 10303
law 15909
subst 15907 7113 14775 15908 15910
subst 15889 15393 15886 15906 15911
subst 15888 10303 15886 15912 15910
+ 127 13
+ 435 9558
= 15915 1
+ 5 6981
= 15917 8
refl 15781
law 15919
subst 15918 7113 14775 15908 15920
all 15756
spec 34 127 1286
spec 15922 1 15923
spec 10005 5 15924
subst 15916 15781 15886 15921 15925
= 15880 4257
refl 10014
law 15928
subst 15927 8 13 9806 15929
subst 15881 15914 15886 15926 15930
subst 15881 15886 10303 15913 15931
subst 15882 7113 112 15885 15932
subst 15881 113 17 15451 15933
mp 15878 15879 15934
intro 15935
mp 14281 1286 15936
intro 15937
gen 15938
mp 116 1286 15939
intro 15940
dne 15941
mp 9075 1286 15942
intro 15943
gen 15944
mp 116 1286 15945
intro 15946
dne 15947
intro 15948
intro 15949
gen 15950
gen 15951
gen 15952
mp 126 15877 15953
intro 15954
= 12153 1
spec 106 0 1286
= 12155 1
subst 15958 5 1 1286 12159
mp 15956 15957 15959
intro 15960
intro 15961
gen 15962
gen 15963
mp 111 15955 15964
intro 15965
= 12180 193
spec 100 51 1286
= 1 6
subst 15969 193 302 12199 15185
subst 12184 302 193 15970 12182
mp 15967 15968 15971
intro 15972
gen 15973
mp 103 15966 15974
intro 15975
spec 95 1 1286
spec 3 1 1286
mp 3 15977 15978
intro 15979
gen 15980
mp 98 15976 15981
intro 15982
= 12185 1
spec 90 0 1286
mp 15984 15985 12189
intro 15986
gen 15987
mp 93 15983 15988
intro 15989
* 69 193
* 17 221
= 15991 15992
imp 84 15993
all 15994
* 59 0
* 1 0
* 5 15997
= 15996 15998
ind 84
* 69 0
= 16001 1
* 5 0
* 17 0
= 16004 70
= 1 16003
mul0 1
law 16007
refl 15997
law 16009
subst 16006 15997 0 16008 16010
refl 16003
law 16012
subst 16005 0 15997 16011 16013
= 1 16004
mul0 5
law 16016
subst 16015 16003 0 16017 16013
subst 1304 16003 15998 16014 16018
mul0 59
law 16020
subst 16002 0 15998 16019 16021
mp 15999 16000 16022
* 419 6
= 16024 1
+ 82 69
* 419 5
+ 16027 419
= 16028 1
+ 83 69
+ 12851 419
= 16031 1
+ 59 5
* 17 16033
+ 69 17
* 112 16035
= 16036 324
= 1 14749
mulS 5 1
law 16039
refl 221
law 16041
subst 16038 221 16033 16040 16042
refl 16034
law 16044
subst 16037 16033 221 16043 16045
= 1 16036
+ 69 1
* 112 16048
+ 12851 324
= 16049 16050
spec 4011 59 4012
spec 16051 5 16052
subst 16047 16034 16030 16053 16045
subst 16032 16034 15992 16046 16054
= 16028 11937
refl 16026
law 16057
subst 16056 82 83 1286 16058
subst 16029 16030 15992 16055 16059
mulS 69 1
law 16061
subst 16025 16026 15992 16060 16062
intro 16063
gen 16064
mp 15995 16023 16065
gen 16066
gen 16067
mp 87 15990 16068
intro 16069
+ 112 17
* 16071 5
= 16072 1
* 1 18
* 5 16071
= 16075 1
+ 4047 64
+ 10216 1470
= 16078 1
+ 70 64
+ 148 1470
+ 148 1
= 16081 16082
spec 66 1 1286
spec 65 5 16084
refl 16080
law 16086
subst 16083 64 59 16085 16087
= 16078 14829
spec 65 17 16084
refl 16077
law 16091
subst 16089 4047 70 16090 16092
subst 16079 16080 77 16088 16093
* 5 113
+ 10216 59
= 16095 16096
spec 73 17 9654
spec 16097 5 16098
subst 16076 16077 77 16094 16099
* 16071 1
* 1 16071
= 16101 16102
spec 66 18 1286
spec 16103 1 16104
subst 16073 16074 77 16100 16105
gen 16106
gen 16107
gen 16108
mp 81 16070 16109
intro 16110
* 17 14954
+ 69 220
= 16112 16113
imp 72 16114
all 16115
* 5 12185
+ 59 16003
= 16117 16118
ind 72
* 17 12153
= 16121 1
= 69 1
+ 59 0
+ 69 0
= 16125 16048
refl 16124
law 16127
subst 16126 0 16003 16018 16128
= 1 16125
add0 59
law 16131
subst 16130 16124 59 16132 16128
subst 16123 16124 16118 16129 16133
= 16121 70
refl 16117
law 16136
subst 16135 12185 1 12189 16137
subst 16122 59 16118 16134 16138
mp 16119 16120 16139
* 112 14973
= 16141 1
* 17 9
* 112 14971
= 16144 1
+ 68 17
* 112 18
+ 16147 112
= 16148 1
+ 71 17
+ 419 148
+ 16151 112
= 16152 1
+ 70 17
+ 69 16154
+ 148 112
+ 419 16156
+ 419 1
= 16157 16158
mulS 17 1
law 16160
subst 14669 220 16154 16161 14671
refl 16155
law 16163
subst 16159 16154 220 16162 16164
+ 16151 1
+ 419 16082
= 16166 16167
+ 4331 5
+ 16169 1
+ 4331 8
= 16170 16171
all 16172
spec 23 69 1286
spec 16173 70 16174
spec 16168 17 16175
subst 16153 16155 16113 16165 16176
= 16148 7308
refl 16146
law 16179
subst 16178 68 71 1286 16180
subst 16149 16150 16113 16177 16181
mulS 17 8
law 16183
subst 16145 16146 16113 16182 16184
= 16141 324
refl 16112
law 16187
subst 16186 14954 9 14976 16188
subst 16142 16143 16113 16185 16189
intro 16190
gen 16191
mp 16116 16140 16192
gen 16193
gen 16194
mp 75 16111 16195
intro 16196
= 221 13712
imp 65 16198
all 16199
= 15997 48
ind 65
= 16003 1
* 0 5
= 1 16204
spec 49 1 1286
refl 48
law 16207
subst 16205 48 0 16206 16208
subst 16203 0 48 16209 16008
mp 16201 16202 16210
= 14749 1
= 16035 1
+ 64 5
= 1 6451
spec 62 1 1286
spec 61 5 16216
refl 13712
law 16218
subst 16215 13712 16214 16217 16219
= 16035 42
refl 16033
law 16222
subst 16221 59 64 1286 16223
subst 16213 16214 13712 16220 16224
subst 16212 16033 13712 16225 16040
intro 16226
gen 16227
mp 16200 16211 16228
gen 16229
mp 67 16197 16230
intro 16231
* 6 193
+ 221 193
= 16233 16234
imp 61 16235
all 16236
+ 15997 0
= 13835 16238
ind 61
= 13839 1
+ 16003 0
= 1 16242
add0 15997
law 16244
refl 16238
law 16246
subst 16243 16238 15997 16245 16247
subst 1304 15997 16238 16248 16011
subst 16241 0 16238 16249 13843
mp 16239 16240 16250
* 168 6
= 16252 1
+ 267 168
= 16254 1
+ 60 6
+ 69 5
+ 16257 168
= 16258 1
+ 60 5
s 16260
+ 16257 17
s 16262
= 16263 1
+ 16033 1
s 16265
+ 16035 5
s 16267
= 16268 1
+ 16033 193
+ 16035 6
= 16271 15210
refl 16270
law 16273
subst 16272 16033 221 16043 16274
= 1 16271
addS 16033 1
law 16277
subst 16276 16270 16266 16278 16274
subst 16269 16270 16234 16275 16279
= 16263 193
+ 16257 1
+ 16048 5
= 16282 16283
+ 516 1
+ 16158 5
= 16285 16286
all 16287
spec 29 59 1286
spec 16288 1 16289
spec 16284 5 16290
refl 16261
law 16292
subst 16281 16260 16265 16291 16293
subst 16264 16266 16234 16280 16294
addS 60 5
law 16296
subst 16259 16261 16234 16295 16297
= 16254 15214
subst 16299 58 60 1286 13963
subst 16255 16256 16234 16298 16300
mulS 6 1
law 16302
subst 16253 13961 16234 16301 16303
intro 16304
gen 16305
mp 16237 16251 16306
gen 16307
mp 63 16232 16308
intro 16309
* 51 193
= 16311 193
imp 56 16312
all 16313
* 51 0
= 16315 0
ind 56
mul0 51
law 16318
mp 16316 16317 16319
* 51 6
= 16321 1
+ 55 51
+ 233 51
= 16324 1
+ 55 0
s 16326
+ 233 0
s 16328
= 16329 1
s 55
= 234 193
refl 16331
law 16333
subst 16332 55 1 1286 16334
= 16329 193
add0 55
law 16337
refl 16327
law 16339
subst 16336 16326 55 16338 16340
subst 16330 16331 193 16335 16341
addS 55 0
law 16343
subst 16325 16327 193 16342 16344
mulS 51 1
law 16346
subst 16322 16323 193 16345 16347
intro 16348
gen 16349
mp 16314 16320 16350
mp 57 16310 16351
intro 16352
= 9600 1
+ 15997 1
+ 16003 5
= 16356 1
= 16356 13
refl 16355
law 16359
subst 16358 15997 0 16008 16360
subst 16357 2 1 15978 16361
mulS 1 0
law 16363
subst 16354 16355 1 16362 16364
gen 16365
mp 54 16353 16366
intro 16367
* 0 193
= 16369 0
imp 49 16370
all 16371
* 0 0
= 16373 0
ind 49
mul0 0
law 16376
mp 16374 16375 16377
* 0 6
= 16379 1
+ 48 0
+ 16204 0
= 16382 1
add0 48
law 16384
subst 16383 48 0 1286 16385
mulS 0 1
law 16387
subst 16380 16381 0 16386 16388
intro 16389
gen 16390
mp 16372 16378 16391
mp 50 16368 16392
intro 16393
= 113 25
imp 16395 5013
= 128 8
imp 16397 14682
all 16398
spec 40 17 1286
spec 16399 5 16400
spec 16396 1 16401
= 135 1
= 15267 1
spec 14 5 12181
subst 16404 13 8 16405 1286
subst 16403 42 8 16406 15303
mp 36 16402 16407
intro 16408
gen 16409
gen 16410
gen 16411
mp 47 16394 16412
intro 16413
+ 17 193
= 16415 14954
imp 16416 37
imp 38 16417
all 16418
= 12153 12185
imp 16420 104
ind 38
subst 15958 12185 1 12189 1286
subst 4835 12153 1 16423 15226
intro 16424
mp 16421 16422 16425
= 15262 9
inj 25 8
law 16428
+ 112 6
= 16430 1
subst 16431 14954 9 14976 1286
= 1 16430
addS 17 1
law 16434
refl 16415
law 16436
subst 16433 16415 15262 16435 16437
subst 15265 16415 9 16432 16438
mp 16427 16429 16439
mp 36 1286 16440
intro 16441
intro 16442
gen 16443
mp 16419 16426 16444
gen 16445
gen 16446
mp 41 16414 16447
intro 16448
+ 112 18
= 16450 1
+ 16071 5
= 16452 1
+ 9558 1
+ 17 112
+ 16455 1
= 16456 10281
spec 9507 17 9508
spec 16457 1 16458
= 16452 13
spec 7309 5 7310
refl 19
law 16462
subst 16460 18 9558 16461 16463
subst 16453 16454 31 16459 16464
= 1 16452
+ 16071 1
= 16467 10280
spec 10305 5 10306
spec 16468 1 16469
subst 16466 19 20 16470 16463
subst 16451 19 31 16465 16471
gen 16472
gen 16473
gen 16474
mp 35 16449 16475
intro 16476
+ 17 13
+ 135 17
= 1 16479
spec 10305 1 10306
spec 9506 5 16481
refl 26
law 16483
subst 16480 26 16478 16482 16484
= 16450 113
refl 20
law 16487
subst 16486 8 13 9806 16488
subst 16451 16478 26 16485 16489
subst 16453 20 26 16490 16470
gen 16491
gen 16492
gen 16493
mp 30 16477 16494
intro 16495
+ 18 193
+ 17 14954
= 16497 16498
imp 21 16499
all 16500
+ 8 0
+ 5 12185
= 16502 16503
ind 21
+ 18 0
= 16506 1
= 18 25
= 1 12153
refl 12185
law 16510
subst 16509 12185 1 12189 16511
refl 8
law 16513
subst 16508 1 12185 16512 16514
add0 8
law 16516
subst 16507 8 16503 16515 16517
mp 16504 16505 16518
+ 16071 6
= 16520 1
s 19
s 16452
= 16523 1
s 20
s 16450
= 16526 1
+ 17 9
+ 112 14971
= 16529 113
refl 16528
law 16531
subst 16530 9 14954 14979 16532
= 1 16529
addS 17 8
law 16535
subst 16534 16528 16525 16536 16532
subst 16527 16528 16498 16533 16537
= 16523 193
refl 16522
law 16540
subst 16539 19 20 1286 16541
subst 16524 16525 16498 16538 16542
addS 18 1
law 16544
subst 16521 16522 16498 16543 16545
intro 16546
gen 16547
mp 16501 16519 16548
gen 16549
gen 16550
mp 24 16496 16551
intro 16552
= 14954 12123
imp 14 16554
all 16555
= 12185 2
ind 14
+ 0 5
= 1 16559
refl 2
law 16561
subst 16560 2 1 15978 16562
subst 15956 1 2 16563 12189
mp 16557 16558 16564
s 13
= 1 12126
spec 11 1 1286
spec 10 5 16568
subst 16567 12123 16566 16569 12201
= 14971 193
refl 9
law 16572
subst 16571 8 13 1286 16573
subst 14972 16566 12123 16570 16574
subst 15222 9 12123 16575 14976
intro 16576
gen 16577
mp 16556 16565 16578
gen 16579
mp 16 16553 16580
intro 16581
+ 6 193
s 14954
= 16583 16584
imp 10 16585
all 16586
+ 193 0
= 16588 12186
ind 10
+ 6 0
= 16591 1
subst 15163 1 12185 16512 15185
add0 193
law 16594
subst 16592 193 12186 16593 16595
mp 16589 16590 16596
+ 168 6
= 16598 1
s 7
s 12129
= 16601 1
s 9
s 14971
= 16604 193
refl 16603
law 16606
subst 16605 9 14954 14979 16607
= 16601 193
refl 16600
law 16610
subst 16609 7 9 1286 16611
subst 16602 16603 16584 16608 16612
addS 6 1
law 16614
subst 16599 16600 16584 16613 16615
intro 16616
gen 16617
mp 16587 16597 16618
gen 16619
mp 12 16582 16620
intro 16621
+ 0 193
= 16623 193
imp 3 16624
all 16625
+ 0 0
= 16627 0
ind 3
add0 0
law 16630
mp 16628 16629 16631
+ 0 6
= 16633 1
s 2
s 16559
= 16636 193
refl 16635
law 16638
subst 16637 2 1 1286 16639
addS 0 1
law 16641
subst 16634 16635 193 16640 16642
intro 16643
gen 16644
mp 16626 16632 16645
mp 4 16622 16646"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 + n2) = n0) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n0)) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ n0)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = (Nat.succ n0)) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((Nat.succ n2) * n4) = ((Nat.succ n0) * n3)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 + n2) = n0) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ (Nat.succ n0)) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ n0))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = (Nat.succ n0)) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n0))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (((Nat.succ n2) * n4) = ((Nat.succ n0) * n3)))))))))) :=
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
