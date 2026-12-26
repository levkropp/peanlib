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
* 0 1
z
= 2 3
s 3
s 5
v n0
+ 6 7
v n1
* 5 9
s 10
= 8 11
bot
imp 12 13
all 14
imp 15 13
* 7 11
+ 17 5
= 1 18
imp 19 13
all 20
imp 21 13
imp 22 13
imp 16 23
imp 24 13
s 1
+ 26 7
v n12
s 28
= 27 29
imp 30 13
all 31
imp 32 13
s 9
+ 34 7
* 26 0
s 36
= 35 37
imp 38 13
all 39
imp 40 13
v n4
* 7 37
+ 43 9
= 42 44
imp 45 13
all 46
imp 47 13
imp 48 13
imp 41 49
imp 50 13
* 26 9
s 52
+ 53 7
s 26
* 55 0
s 56
= 54 57
imp 58 13
all 59
imp 60 13
* 7 57
+ 62 52
= 42 63
imp 64 13
all 65
imp 66 13
imp 67 13
imp 61 68
imp 69 13
imp 51 70
imp 33 71
all 72
all 73
v n5
s 75
+ 76 7
v n10
s 78
s 79
* 80 9
s 81
= 77 82
imp 83 13
all 84
imp 85 13
* 7 82
+ 87 75
= 1 88
imp 89 13
all 90
imp 91 13
imp 92 13
imp 86 93
imp 94 13
imp 95 13
imp 74 96
imp 97 13
imp 98 13
imp 25 99
imp 100 13
imp 101 13
all 102
imp 103 13
imp 104 13
all 105
imp 106 13
+ 5 7
= 108 11
imp 109 13
all 110
imp 111 13
+ 17 3
= 1 113
imp 114 13
all 115
imp 116 13
imp 117 13
imp 112 118
imp 119 13
s 42
+ 121 7
* 79 9
s 123
= 122 124
imp 125 13
all 126
imp 127 13
* 7 124
+ 129 42
= 1 130
imp 131 13
all 132
imp 133 13
imp 134 13
imp 128 135
imp 136 13
v n11
= 35 138
imp 139 13
all 140
imp 141 13
s 0
* 143 42
s 144
= 27 145
imp 146 13
all 147
imp 148 13
* 7 145
+ 150 1
= 75 151
imp 152 13
all 153
imp 154 13
imp 155 13
imp 149 156
imp 157 13
v n18
* 76 159
s 160
= 27 161
imp 162 13
all 163
imp 164 13
v n19
* 7 161
+ 167 1
= 166 168
imp 169 13
all 170
imp 171 13
imp 172 13
imp 165 173
imp 174 13
v n23
= 27 176
imp 177 13
all 178
imp 179 13
imp 180 71
all 181
all 182
v n6
s 184
+ 185 7
v n21
s 187
* 188 9
s 189
= 186 190
imp 191 13
all 192
imp 193 13
* 7 190
+ 195 184
= 1 196
imp 197 13
all 198
imp 199 13
imp 200 13
imp 194 201
imp 202 13
imp 203 13
imp 183 204
imp 205 13
imp 206 13
imp 25 207
imp 208 13
imp 209 13
all 210
imp 211 13
imp 212 13
all 213
imp 214 13
v n13
s 216
= 27 217
imp 218 13
all 219
imp 220 13
imp 221 71
all 222
all 223
s 138
s 225
* 226 9
s 227
= 77 228
imp 229 13
all 230
imp 231 13
* 7 228
+ 233 75
= 1 234
imp 235 13
all 236
imp 237 13
imp 238 13
imp 232 239
imp 240 13
imp 241 13
imp 224 242
imp 243 13
imp 244 13
imp 25 245
imp 246 13
imp 247 13
all 248
imp 249 13
imp 250 13
all 251
imp 252 13
= 1 3
= 9 3
imp 254 255
= 108 0
imp 257 13
all 258
imp 259 13
= 35 42
imp 261 13
all 262
imp 263 13
+ 2 7
= 265 42
imp 266 13
imp 264 267
imp 268 13
imp 269 13
all 270
imp 271 13
imp 260 272
imp 273 13
imp 256 274
imp 275 13
s 166
s 277
+ 278 7
v n9
= 279 280
imp 281 13
all 282
imp 283 13
= 7 3
imp 284 285
+ 280 7
= 287 277
imp 288 13
all 289
imp 290 13
+ 28 0
v n22
s 293
= 292 294
v n27
s 296
= 27 297
imp 298 13
all 299
imp 300 13
imp 301 71
all 302
all 303
v n25
s 305
s 306
* 307 9
s 308
= 77 309
imp 310 13
all 311
imp 312 13
* 7 309
+ 314 75
= 1 315
imp 316 13
all 317
imp 318 13
imp 319 13
imp 313 320
imp 321 13
imp 322 13
imp 304 323
imp 324 13
imp 325 13
imp 25 326
imp 327 13
imp 328 13
all 329
imp 330 13
imp 331 13
all 332
imp 333 13
v n17
= 27 335
imp 336 13
all 337
imp 338 13
imp 339 71
all 340
all 341
v n15
s 343
* 344 9
s 345
= 122 346
imp 347 13
all 348
imp 349 13
* 7 346
+ 351 42
= 1 352
imp 353 13
all 354
imp 355 13
imp 356 13
imp 350 357
imp 358 13
imp 359 13
imp 342 360
imp 361 13
imp 362 13
imp 25 363
imp 364 13
imp 365 13
all 366
imp 367 13
imp 368 13
all 369
imp 370 13
v n8
= 27 372
imp 373 13
all 374
imp 375 13
imp 376 71
all 377
all 378
+ 143 7
* 185 9
s 381
= 380 382
imp 383 13
all 384
imp 385 13
* 7 382
+ 387 0
= 1 388
imp 389 13
all 390
imp 391 13
imp 392 13
imp 386 393
imp 394 13
imp 395 13
imp 379 396
imp 397 13
imp 398 13
imp 25 399
imp 400 13
imp 401 13
all 402
imp 403 13
imp 404 13
all 405
imp 406 13
* 9 7
* 408 42
= 409 1
imp 410 13
imp 407 411
imp 412 13
imp 413 13
imp 371 414
imp 415 13
imp 416 13
imp 334 417
imp 418 13
imp 419 13
imp 295 420
imp 421 13
imp 422 13
all 423
imp 424 13
imp 425 13
all 426
imp 427 13
imp 428 13
all 429
imp 430 13
imp 431 13
all 432
imp 433 13
imp 291 434
imp 435 13
imp 286 436
imp 437 13
= 42 408
imp 439 13
imp 438 440
imp 441 13
imp 442 13
imp 276 443
imp 444 13
imp 445 13
imp 253 446
imp 447 13
imp 448 13
imp 215 449
imp 450 13
imp 451 13
all 452
imp 453 13
imp 454 13
all 455
imp 456 13
imp 457 13
all 458
imp 459 13
imp 460 13
all 461
imp 462 13
* 7 9
= 1 464
imp 465 13
imp 463 466
imp 467 13
imp 468 13
imp 175 469
imp 470 13
imp 471 13
all 472
imp 473 13
imp 474 13
all 475
imp 476 13
+ 1 9
s 478
+ 479 7
s 143
* 481 42
s 482
= 480 483
imp 484 13
all 485
imp 486 13
* 7 483
+ 488 478
= 75 489
imp 490 13
all 491
imp 492 13
imp 493 13
imp 487 494
imp 495 13
imp 496 13
imp 477 497
imp 498 13
imp 499 13
imp 158 500
imp 501 13
imp 502 13
all 503
imp 504 13
imp 505 13
all 506
imp 507 13
imp 142 508
all 509
imp 510 13
imp 137 511
imp 512 13
imp 513 13
imp 120 514
imp 515 13
imp 516 13
all 517
imp 518 13
imp 519 13
all 520
imp 521 13
= 380 124
imp 523 13
all 524
imp 525 13
+ 129 0
= 1 527
imp 528 13
all 529
imp 530 13
imp 531 13
imp 526 532
imp 533 13
v n16
* 76 535
s 536
= 27 537
imp 538 13
all 539
imp 540 13
* 7 537
+ 542 1
= 335 543
imp 544 13
all 545
imp 546 13
imp 547 13
imp 541 548
imp 549 13
imp 550 469
imp 551 13
imp 552 13
all 553
imp 554 13
imp 555 13
all 556
imp 557 13
imp 558 497
imp 559 13
imp 560 13
imp 158 561
imp 562 13
imp 563 13
all 564
imp 565 13
imp 566 13
all 567
imp 568 13
imp 142 569
all 570
imp 571 13
imp 534 572
imp 573 13
imp 574 13
imp 120 575
imp 576 13
imp 577 13
all 578
imp 579 13
imp 580 13
all 581
imp 582 13
+ 184 9
+ 1 7
+ 75 585
= 584 586
imp 587 13
imp 583 588
imp 589 13
imp 590 13
imp 522 591
imp 592 13
imp 593 13
imp 107 594
imp 595 13
imp 596 13
all 597
imp 598 13
imp 599 13
all 600
imp 601 13
imp 602 13
all 603
imp 604 13
imp 605 13
imp 4 606
imp 607 13
= 408 3
+ 42 9
+ 0 585
= 610 611
imp 612 13
imp 583 613
imp 614 13
imp 615 13
imp 522 616
imp 617 13
imp 618 13
imp 107 619
imp 620 13
imp 621 13
all 622
imp 623 13
imp 624 13
all 625
imp 626 13
imp 627 13
all 628
imp 629 13
imp 630 13
imp 609 631
imp 632 13
= 0 9
= 1 7
imp 635 13
imp 634 636
imp 637 13
imp 633 638
imp 608 639
all 640
all 641
all 642
all 643
all 644
all 645
all 646
all 647
all 648
= 27 184
imp 650 13
all 651
imp 652 13
* 26 216
s 654
= 35 655
imp 656 13
all 657
imp 658 13
v n14
* 7 655
+ 661 9
= 660 662
imp 663 13
all 664
imp 665 13
imp 666 13
imp 659 667
imp 668 13
* 26 280
s 670
= 35 671
imp 672 13
all 673
imp 674 13
* 7 671
+ 676 9
= 78 677
imp 678 13
all 679
imp 680 13
imp 681 13
imp 675 682
imp 683 13
imp 669 684
imp 653 685
all 686
all 687
* 26 138
s 689
= 35 690
imp 691 13
all 692
imp 693 13
* 7 690
+ 695 9
= 28 696
imp 697 13
all 698
imp 699 13
imp 700 13
imp 694 701
imp 702 13
v n7
* 26 704
s 705
= 35 706
imp 707 13
all 708
imp 709 13
* 7 706
+ 711 9
= 372 712
imp 713 13
all 714
imp 715 13
imp 716 13
imp 710 717
imp 718 13
imp 703 719
imp 653 720
all 721
all 722
+ 0 7
= 724 42
imp 725 13
all 726
imp 727 13
= 27 79
imp 729 13
all 730
imp 731 13
imp 732 71
all 733
all 734
s 372
s 736
* 737 9
s 738
= 77 739
imp 740 13
all 741
imp 742 13
* 7 739
+ 744 75
= 1 745
imp 746 13
all 747
imp 748 13
imp 749 13
imp 743 750
imp 751 13
imp 752 13
imp 735 753
imp 754 13
imp 755 13
imp 25 756
imp 757 13
imp 758 13
all 759
imp 760 13
imp 761 13
all 762
imp 763 13
* 736 9
s 765
= 122 766
imp 767 13
all 768
imp 769 13
* 7 766
+ 771 42
= 1 772
imp 773 13
all 774
imp 775 13
imp 776 13
imp 770 777
imp 778 13
= 35 280
imp 780 13
all 781
imp 782 13
* 76 187
s 784
= 27 785
imp 786 13
all 787
imp 788 13
* 7 785
+ 790 1
= 293 791
imp 792 13
all 793
imp 794 13
imp 795 13
imp 789 796
imp 797 13
= 27 187
imp 799 13
all 800
imp 801 13
imp 802 71
all 803
all 804
* 277 9
s 806
= 186 807
imp 808 13
all 809
imp 810 13
* 7 807
+ 812 184
= 1 813
imp 814 13
all 815
imp 816 13
imp 817 13
imp 811 818
imp 819 13
imp 820 13
imp 805 821
imp 822 13
imp 823 13
imp 25 824
imp 825 13
imp 826 13
all 827
imp 828 13
imp 829 13
all 830
imp 831 13
s 335
s 833
+ 834 7
= 835 280
imp 836 13
all 837
imp 838 13
imp 839 285
= 287 833
imp 841 13
all 842
imp 843 13
v n20
s 845
= 292 846
= 27 306
imp 848 13
all 849
imp 850 13
imp 851 71
all 852
all 853
s 176
s 855
* 856 9
s 857
= 77 858
imp 859 13
all 860
imp 861 13
* 7 858
+ 863 75
= 1 864
imp 865 13
all 866
imp 867 13
imp 868 13
imp 862 869
imp 870 13
imp 871 13
imp 854 872
imp 873 13
imp 874 13
imp 25 875
imp 876 13
imp 877 13
all 878
imp 879 13
imp 880 13
all 881
imp 882 13
imp 883 417
imp 884 13
imp 885 13
imp 847 886
imp 887 13
imp 888 13
all 889
imp 890 13
imp 891 13
all 892
imp 893 13
imp 894 13
all 895
imp 896 13
imp 897 13
all 898
imp 899 13
imp 844 900
imp 901 13
imp 840 902
imp 903 13
imp 904 440
imp 905 13
imp 906 13
imp 276 907
imp 908 13
imp 909 13
imp 253 910
imp 911 13
imp 912 13
imp 832 913
imp 914 13
imp 915 13
all 916
imp 917 13
imp 918 13
all 919
imp 920 13
imp 921 13
all 922
imp 923 13
imp 924 13
all 925
imp 926 13
imp 927 466
imp 928 13
imp 929 13
imp 798 930
imp 931 13
imp 932 13
all 933
imp 934 13
imp 935 13
all 936
imp 937 13
imp 938 497
imp 939 13
imp 940 13
imp 158 941
imp 942 13
imp 943 13
all 944
imp 945 13
imp 946 13
all 947
imp 948 13
imp 783 949
all 950
imp 951 13
imp 779 952
imp 953 13
imp 954 13
imp 120 955
imp 956 13
imp 957 13
all 958
imp 959 13
imp 960 13
all 961
imp 962 13
= 380 766
imp 964 13
all 965
imp 966 13
+ 771 0
= 1 968
imp 969 13
all 970
imp 971 13
imp 972 13
imp 967 973
imp 974 13
* 76 166
s 976
= 27 977
imp 978 13
all 979
imp 980 13
* 7 977
+ 982 1
= 845 983
imp 984 13
all 985
imp 986 13
imp 987 13
imp 981 988
imp 989 13
imp 990 930
imp 991 13
imp 992 13
all 993
imp 994 13
imp 995 13
all 996
imp 997 13
imp 998 497
imp 999 13
imp 1000 13
imp 158 1001
imp 1002 13
imp 1003 13
all 1004
imp 1005 13
imp 1006 13
all 1007
imp 1008 13
imp 783 1009
all 1010
imp 1011 13
imp 975 1012
imp 1013 13
imp 1014 13
imp 120 1015
imp 1016 13
imp 1017 13
all 1018
imp 1019 13
imp 1020 13
all 1021
imp 1022 13
imp 1023 613
imp 1024 13
imp 1025 13
imp 963 1026
imp 1027 13
imp 1028 13
imp 764 1029
imp 1030 13
imp 1031 13
all 1032
imp 1033 13
imp 1034 13
all 1035
imp 1036 13
imp 1037 13
all 1038
imp 1039 13
imp 1040 13
imp 609 1041
imp 1042 13
* 76 335
s 1044
= 27 1045
imp 1046 13
all 1047
imp 1048 13
* 7 1045
+ 1050 1
= 159 1051
imp 1052 13
all 1053
imp 1054 13
imp 1055 13
imp 1049 1056
imp 1057 13
imp 1058 930
imp 1059 13
imp 1060 13
all 1061
imp 1062 13
imp 1063 13
all 1064
imp 1065 13
imp 1066 497
imp 1067 13
imp 1068 13
imp 158 1069
imp 1070 13
imp 1071 13
all 1072
imp 1073 13
imp 1074 13
all 1075
imp 1076 13
imp 783 1077
all 1078
imp 1079 13
imp 779 1080
imp 1081 13
imp 1082 13
imp 120 1083
imp 1084 13
imp 1085 13
all 1086
imp 1087 13
imp 1088 13
all 1089
imp 1090 13
* 76 343
s 1092
= 27 1093
imp 1094 13
all 1095
imp 1096 13
* 7 1093
+ 1098 1
= 535 1099
imp 1100 13
all 1101
imp 1102 13
imp 1103 13
imp 1097 1104
imp 1105 13
imp 1106 930
imp 1107 13
imp 1108 13
all 1109
imp 1110 13
imp 1111 13
all 1112
imp 1113 13
imp 1114 497
imp 1115 13
imp 1116 13
imp 158 1117
imp 1118 13
imp 1119 13
all 1120
imp 1121 13
imp 1122 13
all 1123
imp 1124 13
imp 783 1125
all 1126
imp 1127 13
imp 975 1128
imp 1129 13
imp 1130 13
imp 120 1131
imp 1132 13
imp 1133 13
all 1134
imp 1135 13
imp 1136 13
all 1137
imp 1138 13
imp 1139 613
imp 1140 13
imp 1141 13
imp 1091 1142
imp 1143 13
imp 1144 13
imp 764 1145
imp 1146 13
imp 1147 13
all 1148
imp 1149 13
imp 1150 13
all 1151
imp 1152 13
imp 1153 13
all 1154
imp 1155 13
imp 1156 13
imp 609 1157
imp 1158 13
imp 1043 1159
imp 728 1160
imp 723 1161
imp 688 1162
all 1163
all 1164
all 1165
all 1166
all 1167
all 1168
all 1169
all 1170
all 1171
all 1172
all 1173
all 1174
= 380 75
imp 1176 13
all 1177
imp 1178 13
* 143 28
s 1180
= 27 1181
imp 1182 13
all 1183
imp 1184 13
* 7 1181
+ 1186 1
= 216 1187
imp 1188 13
all 1189
imp 1190 13
imp 1191 13
imp 1185 1192
imp 1193 13
* 143 78
s 1195
= 35 1196
imp 1197 13
all 1198
imp 1199 13
* 7 1196
+ 1201 9
= 138 1202
imp 1203 13
all 1204
imp 1205 13
imp 1206 13
imp 1200 1207
imp 1208 13
* 76 293
s 1210
= 27 1211
imp 1212 13
all 1213
imp 1214 13
* 7 1211
+ 1216 1
= 176 1217
imp 1218 13
all 1219
imp 1220 13
imp 1221 13
imp 1215 1222
imp 1223 13
imp 1224 930
imp 1225 13
imp 1226 13
all 1227
imp 1228 13
imp 1229 13
all 1230
imp 1231 13
imp 1232 497
imp 1233 13
imp 1234 13
imp 158 1235
imp 1236 13
imp 1237 13
all 1238
imp 1239 13
imp 1240 13
all 1241
imp 1242 13
imp 783 1243
all 1244
imp 1245 13
imp 779 1246
imp 1247 13
imp 1248 13
imp 120 1249
imp 1250 13
imp 1251 13
all 1252
imp 1253 13
imp 1254 13
all 1255
imp 1256 13
* 76 845
s 1258
= 27 1259
imp 1260 13
all 1261
imp 1262 13
* 7 1259
+ 1264 1
= 187 1265
imp 1266 13
all 1267
imp 1268 13
imp 1269 13
imp 1263 1270
imp 1271 13
imp 1272 930
imp 1273 13
imp 1274 13
all 1275
imp 1276 13
imp 1277 13
all 1278
imp 1279 13
imp 1280 497
imp 1281 13
imp 1282 13
imp 158 1283
imp 1284 13
imp 1285 13
all 1286
imp 1287 13
imp 1288 13
all 1289
imp 1290 13
imp 783 1291
all 1292
imp 1293 13
imp 975 1294
imp 1295 13
imp 1296 13
imp 120 1297
imp 1298 13
imp 1299 13
all 1300
imp 1301 13
imp 1302 13
all 1303
imp 1304 13
imp 1305 613
imp 1306 13
imp 1307 13
imp 1257 1308
imp 1309 13
imp 1310 13
imp 764 1311
imp 1312 13
imp 1313 13
all 1314
imp 1315 13
imp 1316 13
all 1317
imp 1318 13
imp 1319 13
all 1320
imp 1321 13
imp 1322 13
imp 609 1323
imp 1324 13
imp 1209 1325
imp 1194 1326
imp 1179 1327
all 1328
all 1329
all 1330
= 380 42
imp 1332 13
all 1333
imp 1334 13
* 143 372
s 1336
= 27 1337
imp 1338 13
all 1339
imp 1340 13
* 7 1337
+ 1342 1
= 280 1343
imp 1344 13
all 1345
imp 1346 13
imp 1347 13
imp 1341 1348
imp 1349 13
* 143 184
s 1351
= 35 1352
imp 1353 13
all 1354
imp 1355 13
* 7 1352
+ 1357 9
= 704 1358
imp 1359 13
all 1360
imp 1361 13
imp 1362 13
imp 1356 1363
imp 1364 13
imp 175 930
imp 1366 13
imp 1367 13
all 1368
imp 1369 13
imp 1370 13
all 1371
imp 1372 13
imp 1373 497
imp 1374 13
imp 1375 13
imp 158 1376
imp 1377 13
imp 1378 13
all 1379
imp 1380 13
imp 1381 13
all 1382
imp 1383 13
imp 783 1384
all 1385
imp 1386 13
imp 779 1387
imp 1388 13
imp 1389 13
imp 120 1390
imp 1391 13
imp 1392 13
all 1393
imp 1394 13
imp 1395 13
all 1396
imp 1397 13
imp 550 930
imp 1399 13
imp 1400 13
all 1401
imp 1402 13
imp 1403 13
all 1404
imp 1405 13
imp 1406 497
imp 1407 13
imp 1408 13
imp 158 1409
imp 1410 13
imp 1411 13
all 1412
imp 1413 13
imp 1414 13
all 1415
imp 1416 13
imp 783 1417
all 1418
imp 1419 13
imp 975 1420
imp 1421 13
imp 1422 13
imp 120 1423
imp 1424 13
imp 1425 13
all 1426
imp 1427 13
imp 1428 13
all 1429
imp 1430 13
imp 1431 613
imp 1432 13
imp 1433 13
imp 1398 1434
imp 1435 13
imp 1436 13
imp 764 1437
imp 1438 13
imp 1439 13
all 1440
imp 1441 13
imp 1442 13
all 1443
imp 1444 13
imp 1445 13
all 1446
imp 1447 13
imp 1448 13
imp 609 1449
imp 1450 13
imp 1365 1451
imp 1350 1452
imp 1335 1453
all 1454
all 1455
all 1456
= 77 704
imp 1458 13
all 1459
imp 1460 13
= 77 184
imp 1462 13
all 1463
imp 1464 13
* 76 660
s 1466
= 122 1467
imp 1468 13
all 1469
imp 1470 13
* 7 1467
+ 1472 42
= 343 1473
imp 1474 13
all 1475
imp 1476 13
imp 1477 13
imp 1471 1478
imp 1479 13
* 76 28
s 1481
= 380 1482
imp 1483 13
all 1484
imp 1485 13
* 7 1482
+ 1487 0
= 216 1488
imp 1489 13
all 1490
imp 1491 13
imp 1492 13
imp 1486 1493
imp 1494 13
* 76 78
s 1496
= 27 1497
imp 1498 13
all 1499
imp 1500 13
* 7 1497
+ 1502 1
= 138 1503
imp 1504 13
all 1505
imp 1506 13
imp 1507 13
imp 1501 1508
imp 1509 13
* 76 372
s 1511
= 35 1512
imp 1513 13
all 1514
imp 1515 13
* 7 1512
+ 1517 9
= 280 1518
imp 1519 13
all 1520
imp 1521 13
imp 1522 13
imp 1516 1523
imp 1524 13
imp 1525 638
imp 1510 1526
imp 1495 1527
imp 1480 1528
imp 1465 1529
imp 1461 1530
all 1531
all 1532
all 1533
all 1534
all 1535
imp 1457 1536
imp 1331 1537
all 1538
all 1539
all 1540
all 1541
all 1542
all 1543
all 1544
all 1545
all 1546
all 1547
imp 1175 1548
imp 649 1549"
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
= 8 5
bot
imp 61 62
all 63
imp 64 62
all 65
= 2 5
imp 67 62
all 68
imp 69 62
all 70
= 8 6
imp 72 62
all 73
imp 74 62
all 75
= 5 1
= 25 5
imp 78 62
all 79
imp 80 62
imp 77 81
all 82
all 83
v n3
+ 85 1
= 86 17
imp 87 62
all 88
imp 89 62
= 86 5
imp 91 62
all 92
imp 93 62
imp 81 94
imp 90 95
all 96
all 97
all 98
+ 85 5
+ 100 1
= 101 18
imp 102 62
all 103
imp 104 62
imp 105 90
all 106
all 107
all 108
s 17
+ 110 1
= 111 6
imp 112 62
all 113
imp 114 62
imp 81 115
all 116
all 117
= 7 5
imp 119 62
all 120
imp 121 62
imp 122 62
all 123
= 1 0
imp 125 62
s 1
= 5 127
imp 128 62
all 129
imp 130 62
imp 126 131
all 132
imp 77 62
= 111 5
imp 135 62
all 136
imp 137 62
imp 134 138
imp 81 139
all 140
all 141
imp 115 81
all 143
all 144
s 0
+ 146 1
= 147 6
imp 148 62
all 149
imp 150 62
all 151
s 85
= 7 153
imp 154 62
all 155
imp 156 62
* 153 1
+ 158 5
= 159 17
imp 160 62
all 161
imp 162 62
imp 163 62
imp 157 164
imp 165 62
imp 166 62
all 167
imp 168 62
all 169
all 170
* 110 85
s 172
= 7 173
imp 174 62
all 175
imp 176 62
* 173 1
+ 178 5
v n4
= 179 180
imp 181 62
all 182
imp 183 62
imp 184 62
imp 177 185
imp 186 62
* 1 173
+ 188 5
= 180 189
imp 190 62
all 191
imp 192 62
imp 193 62
imp 177 194
imp 195 62
imp 187 196
all 197
all 198
all 199
all 200
imp 196 62
all 202
imp 203 62
all 204
all 205
all 206
v n6
= 111 208
imp 209 62
all 210
imp 211 62
v n13
* 110 213
s 214
= 7 215
imp 216 62
all 217
imp 218 62
v n14
* 1 215
+ 221 5
= 220 222
imp 223 62
all 224
imp 225 62
imp 226 62
imp 219 227
imp 228 62
v n9
* 110 230
s 231
= 7 232
imp 233 62
all 234
imp 235 62
v n10
* 1 232
+ 238 5
= 237 239
imp 240 62
all 241
imp 242 62
imp 243 62
imp 236 244
imp 245 62
imp 229 246
imp 212 247
all 248
all 249
v n11
* 110 251
s 252
= 7 253
imp 254 62
all 255
imp 256 62
v n12
* 1 253
+ 259 5
= 258 260
imp 261 62
all 262
imp 263 62
imp 264 62
imp 257 265
imp 266 62
v n7
* 110 268
s 269
= 7 270
imp 271 62
all 272
imp 273 62
v n8
* 1 270
+ 276 5
= 275 277
imp 278 62
all 279
imp 280 62
imp 281 62
imp 274 282
imp 283 62
imp 267 284
imp 212 285
all 286
all 287
= 86 180
imp 289 62
all 290
imp 291 62
= 52 0
s 146
+ 294 1
* 146 5
s 296
= 295 297
imp 298 62
all 299
imp 300 62
* 1 297
+ 302 146
= 17 303
imp 304 62
all 305
imp 306 62
imp 307 62
imp 301 308
imp 309 62
s 237
= 111 311
imp 312 62
all 313
imp 314 62
* 110 5
s 316
+ 317 1
s 110
* 319 85
s 320
= 318 321
imp 322 62
all 323
imp 324 62
* 1 321
+ 326 316
= 180 327
imp 328 62
all 329
imp 330 62
imp 331 62
imp 325 332
imp 333 62
imp 196 334
imp 315 335
all 336
all 337
v n5
s 339
+ 340 1
s 275
s 342
* 343 5
s 344
= 341 345
imp 346 62
all 347
imp 348 62
* 1 345
+ 350 339
= 17 351
imp 352 62
all 353
imp 354 62
imp 355 62
imp 349 356
imp 357 62
imp 358 62
imp 338 359
imp 360 62
imp 361 62
imp 310 362
imp 363 62
imp 364 62
all 365
imp 366 62
imp 367 62
all 368
imp 369 62
= 147 297
imp 371 62
all 372
imp 373 62
+ 302 0
= 17 375
imp 376 62
all 377
imp 378 62
imp 379 62
imp 374 380
imp 381 62
s 180
+ 383 1
* 342 5
s 385
= 384 386
imp 387 62
all 388
imp 389 62
* 1 386
+ 391 180
= 17 392
imp 393 62
all 394
imp 395 62
imp 396 62
imp 390 397
imp 398 62
= 7 230
imp 400 62
all 401
imp 402 62
* 153 180
s 404
= 111 405
imp 406 62
all 407
imp 408 62
* 1 405
+ 410 17
= 339 411
imp 412 62
all 413
imp 414 62
imp 415 62
imp 409 416
imp 417 62
v n21
* 340 419
s 420
= 111 421
imp 422 62
all 423
imp 424 62
v n22
* 1 421
+ 427 17
= 426 428
imp 429 62
all 430
imp 431 62
imp 432 62
imp 425 433
imp 434 62
= 111 419
imp 436 62
all 437
imp 438 62
imp 439 335
all 440
all 441
s 208
+ 443 1
v n19
s 445
* 446 5
s 447
= 444 448
imp 449 62
all 450
imp 451 62
* 1 448
+ 453 208
= 17 454
imp 455 62
all 456
imp 457 62
imp 458 62
imp 452 459
imp 460 62
imp 461 62
imp 442 462
imp 463 62
imp 464 62
imp 310 465
imp 466 62
imp 467 62
all 468
imp 469 62
imp 470 62
all 471
imp 472 62
s 213
= 111 474
imp 475 62
all 476
imp 477 62
imp 478 335
all 479
all 480
s 251
s 482
* 483 5
s 484
= 341 485
imp 486 62
all 487
imp 488 62
* 1 485
+ 490 339
= 17 491
imp 492 62
all 493
imp 494 62
imp 495 62
imp 489 496
imp 497 62
imp 498 62
imp 481 499
imp 500 62
imp 501 62
imp 310 502
imp 503 62
imp 504 62
all 505
imp 506 62
imp 507 62
all 508
imp 509 62
= 17 0
= 5 0
imp 511 512
= 147 85
imp 514 62
all 515
imp 516 62
= 7 180
imp 518 62
all 519
imp 520 62
* 85 17
+ 522 1
= 523 180
imp 524 62
imp 521 525
imp 526 62
imp 527 62
all 528
imp 529 62
imp 517 530
imp 531 62
imp 513 532
imp 533 62
v n17
s 535
s 536
+ 537 1
= 538 230
imp 539 62
all 540
imp 541 62
imp 542 125
+ 230 1
= 544 536
imp 545 62
all 546
imp 547 62
+ 258 85
v n20
s 550
= 549 551
v n25
s 553
= 111 554
imp 555 62
all 556
imp 557 62
imp 558 335
all 559
all 560
v n23
s 562
s 563
* 564 5
s 565
= 341 566
imp 567 62
all 568
imp 569 62
* 1 566
+ 571 339
= 17 572
imp 573 62
all 574
imp 575 62
imp 576 62
imp 570 577
imp 578 62
imp 579 62
imp 561 580
imp 581 62
imp 582 62
imp 310 583
imp 584 62
imp 585 62
all 586
imp 587 62
imp 588 62
all 589
imp 590 62
= 111 535
imp 592 62
all 593
imp 594 62
imp 595 335
all 596
all 597
v n15
s 599
* 600 5
s 601
= 384 602
imp 603 62
all 604
imp 605 62
* 1 602
+ 607 180
= 17 608
imp 609 62
all 610
imp 611 62
imp 612 62
imp 606 613
imp 614 62
imp 615 62
imp 598 616
imp 617 62
imp 618 62
imp 310 619
imp 620 62
imp 621 62
all 622
imp 623 62
imp 624 62
all 625
imp 626 62
= 111 275
imp 628 62
all 629
imp 630 62
imp 631 335
all 632
all 633
+ 153 1
* 443 5
s 636
= 635 637
imp 638 62
all 639
imp 640 62
* 1 637
+ 642 85
= 17 643
imp 644 62
all 645
imp 646 62
imp 647 62
imp 641 648
imp 649 62
imp 650 62
imp 634 651
imp 652 62
imp 653 62
imp 310 654
imp 655 62
imp 656 62
all 657
imp 658 62
imp 659 62
all 660
imp 661 62
* 52 180
= 663 17
imp 664 62
imp 662 665
imp 666 62
imp 667 62
imp 627 668
imp 669 62
imp 670 62
imp 591 671
imp 672 62
imp 673 62
imp 552 674
imp 675 62
imp 676 62
all 677
imp 678 62
imp 679 62
all 680
imp 681 62
imp 682 62
all 683
imp 684 62
imp 685 62
all 686
imp 687 62
imp 548 688
imp 689 62
imp 543 690
imp 691 62
= 180 52
imp 693 62
imp 692 694
imp 695 62
imp 696 62
imp 534 697
imp 698 62
imp 699 62
imp 510 700
imp 701 62
imp 702 62
imp 473 703
imp 704 62
imp 705 62
all 706
imp 707 62
imp 708 62
all 709
imp 710 62
imp 711 62
all 712
imp 713 62
imp 714 62
all 715
imp 716 62
= 17 57
imp 718 62
imp 717 719
imp 720 62
imp 721 62
imp 435 722
imp 723 62
imp 724 62
all 725
imp 726 62
imp 727 62
all 728
imp 729 62
s 18
+ 731 1
s 153
* 733 180
s 734
= 732 735
imp 736 62
all 737
imp 738 62
* 1 735
+ 740 18
= 339 741
imp 742 62
all 743
imp 744 62
imp 745 62
imp 739 746
imp 747 62
imp 748 62
imp 730 749
imp 750 62
imp 751 62
imp 418 752
imp 753 62
imp 754 62
all 755
imp 756 62
imp 757 62
all 758
imp 759 62
imp 403 760
all 761
imp 762 62
imp 399 763
imp 764 62
imp 765 62
imp 382 766
imp 767 62
imp 768 62
all 769
imp 770 62
imp 771 62
all 772
imp 773 62
= 635 386
imp 775 62
all 776
imp 777 62
+ 391 85
= 17 779
imp 780 62
all 781
imp 782 62
imp 783 62
imp 778 784
imp 785 62
* 340 445
s 787
= 111 788
imp 789 62
all 790
imp 791 62
* 1 788
+ 793 17
= 550 794
imp 795 62
all 796
imp 797 62
imp 798 62
imp 792 799
imp 800 62
imp 801 722
imp 802 62
imp 803 62
all 804
imp 805 62
imp 806 62
all 807
imp 808 62
imp 809 749
imp 810 62
imp 811 62
imp 418 812
imp 813 62
imp 814 62
all 815
imp 816 62
imp 817 62
all 818
imp 819 62
imp 403 820
all 821
imp 822 62
imp 786 823
imp 824 62
imp 825 62
imp 382 826
imp 827 62
imp 828 62
all 829
imp 830 62
imp 831 62
all 832
imp 833 62
+ 180 5
+ 85 25
= 835 836
imp 837 62
imp 834 838
imp 839 62
imp 840 62
imp 774 841
imp 842 62
imp 843 62
imp 370 844
imp 845 62
imp 846 62
all 847
imp 848 62
imp 849 62
all 850
imp 851 62
imp 852 62
all 853
imp 854 62
imp 855 62
imp 293 856
imp 857 62
* 340 535
s 859
= 111 860
imp 861 62
all 862
imp 863 62
v n18
* 1 860
+ 866 17
= 865 867
imp 868 62
all 869
imp 870 62
imp 871 62
imp 864 872
imp 873 62
imp 874 722
imp 875 62
imp 876 62
all 877
imp 878 62
imp 879 62
all 880
imp 881 62
imp 882 749
imp 883 62
imp 884 62
imp 418 885
imp 886 62
imp 887 62
all 888
imp 889 62
imp 890 62
all 891
imp 892 62
imp 403 893
all 894
imp 895 62
imp 399 896
imp 897 62
imp 898 62
imp 382 899
imp 900 62
imp 901 62
all 902
imp 903 62
imp 904 62
all 905
imp 906 62
* 340 599
s 908
= 111 909
imp 910 62
all 911
imp 912 62
v n16
* 1 909
+ 915 17
= 914 916
imp 917 62
all 918
imp 919 62
imp 920 62
imp 913 921
imp 922 62
imp 923 722
imp 924 62
imp 925 62
all 926
imp 927 62
imp 928 62
all 929
imp 930 62
imp 931 749
imp 932 62
imp 933 62
imp 418 934
imp 935 62
imp 936 62
all 937
imp 938 62
imp 939 62
all 940
imp 941 62
imp 403 942
all 943
imp 944 62
imp 786 945
imp 946 62
imp 947 62
imp 382 948
imp 949 62
imp 950 62
all 951
imp 952 62
imp 953 62
all 954
imp 955 62
imp 956 838
imp 957 62
imp 958 62
imp 907 959
imp 960 62
imp 961 62
imp 370 962
imp 963 62
imp 964 62
all 965
imp 966 62
imp 967 62
all 968
imp 969 62
imp 970 62
all 971
imp 972 62
imp 973 62
imp 293 974
imp 975 62
imp 858 976
imp 292 977
imp 288 978
imp 250 979
all 980
all 981
all 982
all 983
all 984
all 985
all 986
all 987
all 988
all 989
all 990
all 991
imp 992 992
= 522 0
s 258
= 111 995
imp 996 62
all 997
imp 998 62
imp 999 335
all 1000
all 1001
s 311
* 1003 5
s 1004
= 341 1005
imp 1006 62
all 1007
imp 1008 62
* 1 1005
+ 1010 339
= 17 1011
imp 1012 62
all 1013
imp 1014 62
imp 1015 62
imp 1009 1016
imp 1017 62
imp 1018 62
imp 1002 1019
imp 1020 62
imp 1021 62
imp 310 1022
imp 1023 62
imp 1024 62
all 1025
imp 1026 62
imp 1027 62
all 1028
imp 1029 62
* 311 5
s 1031
= 384 1032
imp 1033 62
all 1034
imp 1035 62
* 1 1032
+ 1037 180
= 17 1038
imp 1039 62
all 1040
imp 1041 62
imp 1042 62
imp 1036 1043
imp 1044 62
= 7 251
imp 1046 62
all 1047
imp 1048 62
* 340 865
s 1050
= 111 1051
imp 1052 62
all 1053
imp 1054 62
* 1 1051
+ 1056 17
= 445 1057
imp 1058 62
all 1059
imp 1060 62
imp 1061 62
imp 1055 1062
imp 1063 62
= 111 562
imp 1065 62
all 1066
imp 1067 62
imp 1068 335
all 1069
all 1070
s 419
* 1072 5
s 1073
= 444 1074
imp 1075 62
all 1076
imp 1077 62
* 1 1074
+ 1079 208
= 17 1080
imp 1081 62
all 1082
imp 1083 62
imp 1084 62
imp 1078 1085
imp 1086 62
imp 1087 62
imp 1071 1088
imp 1089 62
imp 1090 62
imp 310 1091
imp 1092 62
imp 1093 62
all 1094
imp 1095 62
imp 1096 62
all 1097
imp 1098 62
s 446
+ 1100 1
= 1101 230
imp 1102 62
all 1103
imp 1104 62
imp 1105 125
= 544 446
imp 1107 62
all 1108
imp 1109 62
s 426
= 549 1111
v n27
s 1113
= 111 1114
imp 1115 62
all 1116
imp 1117 62
imp 1118 335
all 1119
all 1120
s 554
* 1122 5
s 1123
= 341 1124
imp 1125 62
all 1126
imp 1127 62
* 1 1124
+ 1129 339
= 17 1130
imp 1131 62
all 1132
imp 1133 62
imp 1134 62
imp 1128 1135
imp 1136 62
imp 1137 62
imp 1121 1138
imp 1139 62
imp 1140 62
imp 310 1141
imp 1142 62
imp 1143 62
all 1144
imp 1145 62
imp 1146 62
all 1147
imp 1148 62
imp 1149 671
imp 1150 62
imp 1151 62
imp 1112 1152
imp 1153 62
imp 1154 62
all 1155
imp 1156 62
imp 1157 62
all 1158
imp 1159 62
imp 1160 62
all 1161
imp 1162 62
imp 1163 62
all 1164
imp 1165 62
imp 1110 1166
imp 1167 62
imp 1106 1168
imp 1169 62
imp 1170 694
imp 1171 62
imp 1172 62
imp 534 1173
imp 1174 62
imp 1175 62
imp 510 1176
imp 1177 62
imp 1178 62
imp 1099 1179
imp 1180 62
imp 1181 62
all 1182
imp 1183 62
imp 1184 62
all 1185
imp 1186 62
imp 1187 62
all 1188
imp 1189 62
imp 1190 62
all 1191
imp 1192 62
imp 1193 719
imp 1194 62
imp 1195 62
imp 1064 1196
imp 1197 62
imp 1198 62
all 1199
imp 1200 62
imp 1201 62
all 1202
imp 1203 62
imp 1204 749
imp 1205 62
imp 1206 62
imp 418 1207
imp 1208 62
imp 1209 62
all 1210
imp 1211 62
imp 1212 62
all 1213
imp 1214 62
imp 1049 1215
all 1216
imp 1217 62
imp 1045 1218
imp 1219 62
imp 1220 62
imp 382 1221
imp 1222 62
imp 1223 62
all 1224
imp 1225 62
imp 1226 62
all 1227
imp 1228 62
= 635 1032
imp 1230 62
all 1231
imp 1232 62
+ 1037 85
= 17 1234
imp 1235 62
all 1236
imp 1237 62
imp 1238 62
imp 1233 1239
imp 1240 62
* 340 914
s 1242
= 111 1243
imp 1244 62
all 1245
imp 1246 62
* 1 1243
+ 1248 17
= 535 1249
imp 1250 62
all 1251
imp 1252 62
imp 1253 62
imp 1247 1254
imp 1255 62
imp 1256 1196
imp 1257 62
imp 1258 62
all 1259
imp 1260 62
imp 1261 62
all 1262
imp 1263 62
imp 1264 749
imp 1265 62
imp 1266 62
imp 418 1267
imp 1268 62
imp 1269 62
all 1270
imp 1271 62
imp 1272 62
all 1273
imp 1274 62
imp 1049 1275
all 1276
imp 1277 62
imp 1241 1278
imp 1279 62
imp 1280 62
imp 382 1281
imp 1282 62
imp 1283 62
all 1284
imp 1285 62
imp 1286 62
all 1287
imp 1288 62
+ 208 5
+ 339 25
= 1290 1291
imp 1292 62
imp 1289 1293
imp 1294 62
imp 1295 62
imp 1229 1296
imp 1297 62
imp 1298 62
imp 1030 1299
imp 1300 62
imp 1301 62
all 1302
imp 1303 62
imp 1304 62
all 1305
imp 1306 62
imp 1307 62
all 1308
imp 1309 62
imp 1310 62
imp 994 1311
imp 1312 62
imp 1289 838
imp 1314 62
imp 1315 62
imp 1229 1316
imp 1317 62
imp 1318 62
imp 1030 1319
imp 1320 62
imp 1321 62
all 1322
imp 1323 62
imp 1324 62
all 1325
imp 1326 62
imp 1327 62
all 1328
imp 1329 62
imp 1330 62
imp 293 1331
imp 1332 62
= 85 5
= 17 1
imp 1335 62
imp 1334 1336
imp 1337 62
imp 1333 1338
imp 1313 1339
all 1340
all 1341
all 1342
all 1343
all 1344
all 1345
all 1346
all 1347
all 1348
imp 1349 1349
= 7 17
imp 1351 62
all 1352
imp 1353 62
= 341 275
imp 1355 62
all 1356
imp 1357 62
= 341 268
imp 1359 62
all 1360
imp 1361 62
= 384 909
imp 1363 62
all 1364
imp 1365 62
+ 915 180
= 914 1367
imp 1368 62
all 1369
imp 1370 62
imp 1371 62
imp 1366 1372
imp 1373 62
* 340 213
s 1375
= 635 1376
imp 1377 62
all 1378
imp 1379 62
* 1 1376
+ 1381 85
= 220 1382
imp 1383 62
all 1384
imp 1385 62
imp 1386 62
imp 1380 1387
imp 1388 62
* 340 251
s 1390
= 111 1391
imp 1392 62
all 1393
imp 1394 62
* 1 1391
+ 1396 17
= 258 1397
imp 1398 62
all 1399
imp 1400 62
imp 1401 62
imp 1395 1402
imp 1403 62
* 340 230
s 1405
= 7 1406
imp 1407 62
all 1408
imp 1409 62
* 1 1406
+ 1411 5
= 237 1412
imp 1413 62
all 1414
imp 1415 62
imp 1416 62
imp 1410 1417
imp 1418 62
imp 1419 1338
imp 1404 1420
imp 1389 1421
imp 1374 1422
imp 1362 1423
imp 1358 1424
all 1425
all 1426
all 1427
all 1428
imp 1354 1429
all 1430
all 1431
= 7 6
imp 1433 62
all 1434
imp 1435 62
= 7 110
imp 1437 62
all 1438
imp 1439 62
imp 1440 1429
= 341 230
imp 1442 62
all 1443
imp 1444 62
= 384 1243
imp 1446 62
all 1447
imp 1448 62
+ 1248 180
= 535 1450
imp 1451 62
all 1452
imp 1453 62
imp 1454 62
imp 1449 1455
imp 1456 62
* 340 220
s 1458
= 635 1459
imp 1460 62
all 1461
imp 1462 62
* 1 1459
+ 1464 85
= 599 1465
imp 1466 62
all 1467
imp 1468 62
imp 1469 62
imp 1463 1470
imp 1471 62
* 340 258
s 1473
= 111 1474
imp 1475 62
all 1476
imp 1477 62
* 1 1474
+ 1479 17
= 213 1480
imp 1481 62
all 1482
imp 1483 62
imp 1484 62
imp 1478 1485
imp 1486 62
* 340 237
s 1488
= 7 1489
imp 1490 62
all 1491
imp 1492 62
* 1 1489
+ 1494 5
= 251 1495
imp 1496 62
all 1497
imp 1498 62
imp 1499 62
imp 1493 1500
imp 1501 62
imp 1502 1338
imp 1487 1503
imp 1472 1504
imp 1457 1505
imp 1358 1506
imp 1445 1507
all 1508
all 1509
all 1510
all 1511
imp 1354 1512
all 1513
hyp
spec 1514 127 1515
spec 1441 1 1516
spec 65 127 1515
mp 1436 1517 1518
gen 1519
intro 1520
all 1441
imp 1431 1522
all 1523
= 7 0
imp 1525 62
all 1526
imp 1527 62
= 341 208
imp 1529 62
all 1530
imp 1531 62
= 384 1459
imp 1533 62
all 1534
imp 1535 62
+ 1464 180
= 599 1537
imp 1538 62
all 1539
imp 1540 62
imp 1541 62
imp 1536 1542
imp 1543 62
= 635 1474
imp 1545 62
all 1546
imp 1547 62
+ 1479 85
= 213 1549
imp 1550 62
all 1551
imp 1552 62
imp 1553 62
imp 1548 1554
imp 1555 62
= 111 1489
imp 1557 62
all 1558
imp 1559 62
+ 1494 17
= 251 1561
imp 1562 62
all 1563
imp 1564 62
imp 1565 62
imp 1560 1566
imp 1567 62
* 340 275
s 1569
= 7 1570
imp 1571 62
all 1572
imp 1573 62
* 1 1570
+ 1575 5
= 230 1576
imp 1577 62
all 1578
imp 1579 62
imp 1580 62
imp 1574 1581
imp 1582 62
imp 1583 1338
imp 1568 1584
imp 1556 1585
imp 1544 1586
imp 1532 1587
imp 1362 1588
all 1589
all 1590
all 1591
all 1592
imp 1528 1593
all 1594
ind 1431
spec 123 1 1515
= 111 0
imp 1598 62
all 1599
imp 1600 62
imp 70 138
imp 1601 1602
= 635 17
imp 1604 62
all 1605
imp 1606 62
= 635 5
imp 1608 62
all 1609
imp 1610 62
imp 81 1611
imp 1607 1612
all 1613
spec 98 127 1515
spec 1614 0 1615
spec 1603 1 1616
mp 1528 1617 1515
spec 70 1 1515
mp 70 1618 1619
mp 122 1597 1620
intro 1621
dne 1622
intro 1623
gen 1624
mp 1595 1596 1625
= 111 268
imp 1627 62
all 1628
imp 1629 62
* 110 535
s 1631
= 7 1632
imp 1633 62
all 1634
imp 1635 62
* 1 1632
+ 1637 5
= 865 1638
imp 1639 62
all 1640
imp 1641 62
imp 1642 62
imp 1636 1643
imp 1644 62
imp 1645 229
imp 1630 1646
all 1647
all 1648
* 110 599
s 1650
= 7 1651
imp 1652 62
all 1653
imp 1654 62
* 1 1651
+ 1656 5
= 914 1657
imp 1658 62
all 1659
imp 1660 62
imp 1661 62
imp 1655 1662
imp 1663 62
imp 1664 267
imp 1630 1665
all 1666
all 1667
* 340 553
s 1669
= 111 1670
imp 1671 62
all 1672
imp 1673 62
v n26
* 1 1670
+ 1676 17
= 1675 1677
imp 1678 62
all 1679
imp 1680 62
imp 1681 62
imp 1674 1682
imp 1683 62
imp 1684 1196
imp 1685 62
imp 1686 62
all 1687
imp 1688 62
imp 1689 62
all 1690
imp 1691 62
imp 1692 749
imp 1693 62
imp 1694 62
imp 418 1695
imp 1696 62
imp 1697 62
all 1698
imp 1699 62
imp 1700 62
all 1701
imp 1702 62
imp 1049 1703
all 1704
imp 1705 62
imp 1045 1706
imp 1707 62
imp 1708 62
imp 382 1709
imp 1710 62
imp 1711 62
all 1712
imp 1713 62
imp 1714 62
all 1715
imp 1716 62
* 340 562
s 1718
= 111 1719
imp 1720 62
all 1721
imp 1722 62
v n24
* 1 1719
+ 1725 17
= 1724 1726
imp 1727 62
all 1728
imp 1729 62
imp 1730 62
imp 1723 1731
imp 1732 62
imp 1733 1196
imp 1734 62
imp 1735 62
all 1736
imp 1737 62
imp 1738 62
all 1739
imp 1740 62
imp 1741 749
imp 1742 62
imp 1743 62
imp 418 1744
imp 1745 62
imp 1746 62
all 1747
imp 1748 62
imp 1749 62
all 1750
imp 1751 62
imp 1049 1752
all 1753
imp 1754 62
imp 1241 1755
imp 1756 62
imp 1757 62
imp 382 1758
imp 1759 62
imp 1760 62
all 1761
imp 1762 62
imp 1763 62
all 1764
imp 1765 62
imp 1766 1293
imp 1767 62
imp 1768 62
imp 1717 1769
imp 1770 62
imp 1771 62
imp 1030 1772
imp 1773 62
imp 1774 62
all 1775
imp 1776 62
imp 1777 62
all 1778
imp 1779 62
imp 1780 62
all 1781
imp 1782 62
imp 1783 62
imp 994 1784
imp 1785 62
imp 435 1196
imp 1787 62
imp 1788 62
all 1789
imp 1790 62
imp 1791 62
all 1792
imp 1793 62
imp 1794 749
imp 1795 62
imp 1796 62
imp 418 1797
imp 1798 62
imp 1799 62
all 1800
imp 1801 62
imp 1802 62
all 1803
imp 1804 62
imp 1049 1805
all 1806
imp 1807 62
imp 1045 1808
imp 1809 62
imp 1810 62
imp 382 1811
imp 1812 62
imp 1813 62
all 1814
imp 1815 62
imp 1816 62
all 1817
imp 1818 62
imp 801 1196
imp 1820 62
imp 1821 62
all 1822
imp 1823 62
imp 1824 62
all 1825
imp 1826 62
imp 1827 749
imp 1828 62
imp 1829 62
imp 418 1830
imp 1831 62
imp 1832 62
all 1833
imp 1834 62
imp 1835 62
all 1836
imp 1837 62
imp 1049 1838
all 1839
imp 1840 62
imp 1241 1841
imp 1842 62
imp 1843 62
imp 382 1844
imp 1845 62
imp 1846 62
all 1847
imp 1848 62
imp 1849 62
all 1850
imp 1851 62
imp 1852 838
imp 1853 62
imp 1854 62
imp 1819 1855
imp 1856 62
imp 1857 62
imp 1030 1858
imp 1859 62
imp 1860 62
all 1861
imp 1862 62
imp 1863 62
all 1864
imp 1865 62
imp 1866 62
all 1867
imp 1868 62
imp 1869 62
imp 293 1870
imp 1871 62
imp 1852 1293
imp 1873 62
imp 1874 62
imp 1819 1875
imp 1876 62
imp 1877 62
imp 1030 1878
imp 1879 62
imp 1880 62
all 1881
imp 1882 62
imp 1883 62
all 1884
imp 1885 62
imp 1886 62
all 1887
imp 1888 62
imp 1889 62
imp 994 1890
imp 1891 62
* 180 85
= 1893 0
* 482 5
s 1895
= 384 1896
imp 1897 62
all 1898
imp 1899 62
* 1 1896
+ 1901 180
= 17 1902
imp 1903 62
all 1904
imp 1905 62
imp 1906 62
imp 1900 1907
imp 1908 62
= 7 258
imp 1910 62
all 1911
imp 1912 62
* 340 426
s 1914
= 111 1915
imp 1916 62
all 1917
imp 1918 62
* 1 1915
+ 1920 17
= 562 1921
imp 1922 62
all 1923
imp 1924 62
imp 1925 62
imp 1919 1926
imp 1927 62
= 111 1724
imp 1929 62
all 1930
imp 1931 62
imp 1932 335
all 1933
all 1934
* 1111 5
s 1936
= 444 1937
imp 1938 62
all 1939
imp 1940 62
* 1 1937
+ 1942 208
= 17 1943
imp 1944 62
all 1945
imp 1946 62
imp 1947 62
imp 1941 1948
imp 1949 62
imp 1950 62
imp 1935 1951
imp 1952 62
imp 1953 62
imp 310 1954
imp 1955 62
imp 1956 62
all 1957
imp 1958 62
imp 1959 62
all 1960
imp 1961 62
s 551
+ 1963 1
= 1964 230
imp 1965 62
all 1966
imp 1967 62
imp 1968 125
= 544 551
imp 1970 62
all 1971
imp 1972 62
= 549 563
v n28
s 1975
= 111 1976
imp 1977 62
all 1978
imp 1979 62
imp 1980 335
all 1981
all 1982
s 1675
s 1984
* 1985 5
s 1986
= 341 1987
imp 1988 62
all 1989
imp 1990 62
* 1 1987
+ 1992 339
= 17 1993
imp 1994 62
all 1995
imp 1996 62
imp 1997 62
imp 1991 1998
imp 1999 62
imp 2000 62
imp 1983 2001
imp 2002 62
imp 2003 62
imp 310 2004
imp 2005 62
imp 2006 62
all 2007
imp 2008 62
imp 2009 62
all 2010
imp 2011 62
imp 2012 671
imp 2013 62
imp 2014 62
imp 1974 2015
imp 2016 62
imp 2017 62
all 2018
imp 2019 62
imp 2020 62
all 2021
imp 2022 62
imp 2023 62
all 2024
imp 2025 62
imp 2026 62
all 2027
imp 2028 62
imp 1973 2029
imp 2030 62
imp 1969 2031
imp 2032 62
imp 2033 694
imp 2034 62
imp 2035 62
imp 534 2036
imp 2037 62
imp 2038 62
imp 510 2039
imp 2040 62
imp 2041 62
imp 1962 2042
imp 2043 62
imp 2044 62
all 2045
imp 2046 62
imp 2047 62
all 2048
imp 2049 62
imp 2050 62
all 2051
imp 2052 62
imp 2053 62
all 2054
imp 2055 62
imp 2056 719
imp 2057 62
imp 2058 62
imp 1928 2059
imp 2060 62
imp 2061 62
all 2062
imp 2063 62
imp 2064 62
all 2065
imp 2066 62
imp 2067 749
imp 2068 62
imp 2069 62
imp 418 2070
imp 2071 62
imp 2072 62
all 2073
imp 2074 62
imp 2075 62
all 2076
imp 2077 62
imp 1913 2078
all 2079
imp 2080 62
imp 1909 2081
imp 2082 62
imp 2083 62
imp 382 2084
imp 2085 62
imp 2086 62
all 2087
imp 2088 62
imp 2089 62
all 2090
imp 2091 62
= 635 1896
imp 2093 62
all 2094
imp 2095 62
+ 1901 85
= 17 2097
imp 2098 62
all 2099
imp 2100 62
imp 2101 62
imp 2096 2102
imp 2103 62
* 340 550
s 2105
= 111 2106
imp 2107 62
all 2108
imp 2109 62
* 1 2106
+ 2111 17
= 419 2112
imp 2113 62
all 2114
imp 2115 62
imp 2116 62
imp 2110 2117
imp 2118 62
imp 2119 2059
imp 2120 62
imp 2121 62
all 2122
imp 2123 62
imp 2124 62
all 2125
imp 2126 62
imp 2127 749
imp 2128 62
imp 2129 62
imp 418 2130
imp 2131 62
imp 2132 62
all 2133
imp 2134 62
imp 2135 62
all 2136
imp 2137 62
imp 1913 2138
all 2139
imp 2140 62
imp 2104 2141
imp 2142 62
imp 2143 62
imp 382 2144
imp 2145 62
imp 2146 62
all 2147
imp 2148 62
imp 2149 62
all 2150
imp 2151 62
+ 268 5
+ 208 25
= 2153 2154
imp 2155 62
imp 2152 2156
imp 2157 62
imp 2158 62
imp 2092 2159
imp 2160 62
imp 2161 62
imp 510 2162
imp 2163 62
imp 2164 62
all 2165
imp 2166 62
imp 2167 62
all 2168
imp 2169 62
imp 2170 62
all 2171
imp 2172 62
imp 2173 62
imp 1894 2174
imp 2175 62
* 17 1
= 2177 0
+ 339 5
= 2179 836
imp 2180 62
imp 2152 2181
imp 2182 62
imp 2183 62
imp 2092 2184
imp 2185 62
imp 2186 62
imp 510 2187
imp 2188 62
imp 2189 62
all 2190
imp 2191 62
imp 2192 62
all 2193
imp 2194 62
imp 2195 62
all 2196
imp 2197 62
imp 2198 62
imp 2178 2199
imp 2200 62
= 180 17
= 85 1
imp 2203 62
imp 2202 2204
imp 2205 62
imp 2201 2206
imp 2176 2207
* 339 180
= 2209 0
s 220
= 111 2211
imp 2212 62
all 2213
imp 2214 62
imp 2215 335
all 2216
all 2217
s 995
* 2219 5
s 2220
= 341 2221
imp 2222 62
all 2223
imp 2224 62
* 1 2221
+ 2226 339
= 17 2227
imp 2228 62
all 2229
imp 2230 62
imp 2231 62
imp 2225 2232
imp 2233 62
imp 2234 62
imp 2218 2235
imp 2236 62
imp 2237 62
imp 310 2238
imp 2239 62
imp 2240 62
all 2241
imp 2242 62
imp 2243 62
all 2244
imp 2245 62
* 995 5
s 2247
= 384 2248
imp 2249 62
all 2250
imp 2251 62
* 1 2248
+ 2253 180
= 17 2254
imp 2255 62
all 2256
imp 2257 62
imp 2258 62
imp 2252 2259
imp 2260 62
= 7 213
imp 2262 62
all 2263
imp 2264 62
= 111 553
imp 2266 62
all 2267
imp 2268 62
imp 2269 335
all 2270
all 2271
* 563 5
s 2273
= 444 2274
imp 2275 62
all 2276
imp 2277 62
* 1 2274
+ 2279 208
= 17 2280
imp 2281 62
all 2282
imp 2283 62
imp 2284 62
imp 2278 2285
imp 2286 62
imp 2287 62
imp 2272 2288
imp 2289 62
imp 2290 62
imp 310 2291
imp 2292 62
imp 2293 62
all 2294
imp 2295 62
imp 2296 62
all 2297
imp 2298 62
s 1072
+ 2300 1
= 2301 230
imp 2302 62
all 2303
imp 2304 62
imp 2305 125
= 544 1072
imp 2307 62
all 2308
imp 2309 62
s 1724
= 549 2311
v n29
s 2313
= 111 2314
imp 2315 62
all 2316
imp 2317 62
imp 2318 335
all 2319
all 2320
s 1114
* 2322 5
s 2323
= 341 2324
imp 2325 62
all 2326
imp 2327 62
* 1 2324
+ 2329 339
= 17 2330
imp 2331 62
all 2332
imp 2333 62
imp 2334 62
imp 2328 2335
imp 2336 62
imp 2337 62
imp 2321 2338
imp 2339 62
imp 2340 62
imp 310 2341
imp 2342 62
imp 2343 62
all 2344
imp 2345 62
imp 2346 62
all 2347
imp 2348 62
imp 2349 671
imp 2350 62
imp 2351 62
imp 2312 2352
imp 2353 62
imp 2354 62
all 2355
imp 2356 62
imp 2357 62
all 2358
imp 2359 62
imp 2360 62
all 2361
imp 2362 62
imp 2363 62
all 2364
imp 2365 62
imp 2310 2366
imp 2367 62
imp 2306 2368
imp 2369 62
imp 2370 694
imp 2371 62
imp 2372 62
imp 534 2373
imp 2374 62
imp 2375 62
imp 510 2376
imp 2377 62
imp 2378 62
imp 2299 2379
imp 2380 62
imp 2381 62
all 2382
imp 2383 62
imp 2384 62
all 2385
imp 2386 62
imp 2387 62
all 2388
imp 2389 62
imp 2390 62
all 2391
imp 2392 62
imp 2393 719
imp 2394 62
imp 2395 62
imp 1733 2396
imp 2397 62
imp 2398 62
all 2399
imp 2400 62
imp 2401 62
all 2402
imp 2403 62
imp 2404 749
imp 2405 62
imp 2406 62
imp 418 2407
imp 2408 62
imp 2409 62
all 2410
imp 2411 62
imp 2412 62
all 2413
imp 2414 62
imp 2265 2415
all 2416
imp 2417 62
imp 2261 2418
imp 2419 62
imp 2420 62
imp 382 2421
imp 2422 62
imp 2423 62
all 2424
imp 2425 62
imp 2426 62
all 2427
imp 2428 62
= 635 2248
imp 2430 62
all 2431
imp 2432 62
+ 2253 85
= 17 2434
imp 2435 62
all 2436
imp 2437 62
imp 2438 62
imp 2433 2439
imp 2440 62
imp 435 2396
imp 2442 62
imp 2443 62
all 2444
imp 2445 62
imp 2446 62
all 2447
imp 2448 62
imp 2449 749
imp 2450 62
imp 2451 62
imp 418 2452
imp 2453 62
imp 2454 62
all 2455
imp 2456 62
imp 2457 62
all 2458
imp 2459 62
imp 2265 2460
all 2461
imp 2462 62
imp 2441 2463
imp 2464 62
imp 2465 62
imp 382 2466
imp 2467 62
imp 2468 62
all 2469
imp 2470 62
imp 2471 62
all 2472
imp 2473 62
+ 275 5
+ 268 25
= 2475 2476
imp 2477 62
imp 2474 2478
imp 2479 62
imp 2480 62
imp 2429 2481
imp 2482 62
imp 2483 62
imp 2246 2484
imp 2485 62
imp 2486 62
all 2487
imp 2488 62
imp 2489 62
all 2490
imp 2491 62
imp 2492 62
all 2493
imp 2494 62
imp 2495 62
imp 2210 2496
imp 2497 62
imp 2474 838
imp 2499 62
imp 2500 62
imp 2429 2501
imp 2502 62
imp 2503 62
imp 2246 2504
imp 2505 62
imp 2506 62
all 2507
imp 2508 62
imp 2509 62
all 2510
imp 2511 62
imp 2512 62
all 2513
imp 2514 62
imp 2515 62
imp 293 2516
imp 2517 62
= 339 5
= 180 1
imp 2520 62
imp 2519 2521
imp 2522 62
imp 2518 2523
imp 2498 2524
all 2525
* 208 17
= 2527 0
= 111 600
imp 2529 62
all 2530
imp 2531 62
imp 2532 335
all 2533
all 2534
s 474
* 2536 5
s 2537
= 341 2538
imp 2539 62
all 2540
imp 2541 62
* 1 2538
+ 2543 339
= 17 2544
imp 2545 62
all 2546
imp 2547 62
imp 2548 62
imp 2542 2549
imp 2550 62
imp 2551 62
imp 2535 2552
imp 2553 62
imp 2554 62
imp 310 2555
imp 2556 62
imp 2557 62
all 2558
imp 2559 62
imp 2560 62
all 2561
imp 2562 62
* 474 5
s 2564
= 384 2565
imp 2566 62
all 2567
imp 2568 62
* 1 2565
+ 2570 180
= 17 2571
imp 2572 62
all 2573
imp 2574 62
imp 2575 62
imp 2569 2576
imp 2577 62
= 7 220
imp 2579 62
all 2580
imp 2581 62
* 340 1724
s 2583
= 111 2584
imp 2585 62
all 2586
imp 2587 62
* 1 2584
+ 2589 17
= 553 2590
imp 2591 62
all 2592
imp 2593 62
imp 2594 62
imp 2588 2595
imp 2596 62
= 111 1675
imp 2598 62
all 2599
imp 2600 62
imp 2601 335
all 2602
all 2603
* 2311 5
s 2605
= 444 2606
imp 2607 62
all 2608
imp 2609 62
* 1 2606
+ 2611 208
= 17 2612
imp 2613 62
all 2614
imp 2615 62
imp 2616 62
imp 2610 2617
imp 2618 62
imp 2619 62
imp 2604 2620
imp 2621 62
imp 2622 62
imp 310 2623
imp 2624 62
imp 2625 62
all 2626
imp 2627 62
imp 2628 62
all 2629
imp 2630 62
s 1111
+ 2632 1
= 2633 230
imp 2634 62
all 2635
imp 2636 62
imp 2637 125
= 544 1111
imp 2639 62
all 2640
imp 2641 62
= 549 554
v n30
s 2644
= 111 2645
imp 2646 62
all 2647
imp 2648 62
imp 2649 335
all 2650
all 2651
s 1976
* 2653 5
s 2654
= 341 2655
imp 2656 62
all 2657
imp 2658 62
* 1 2655
+ 2660 339
= 17 2661
imp 2662 62
all 2663
imp 2664 62
imp 2665 62
imp 2659 2666
imp 2667 62
imp 2668 62
imp 2652 2669
imp 2670 62
imp 2671 62
imp 310 2672
imp 2673 62
imp 2674 62
all 2675
imp 2676 62
imp 2677 62
all 2678
imp 2679 62
imp 2680 671
imp 2681 62
imp 2682 62
imp 2643 2683
imp 2684 62
imp 2685 62
all 2686
imp 2687 62
imp 2688 62
all 2689
imp 2690 62
imp 2691 62
all 2692
imp 2693 62
imp 2694 62
all 2695
imp 2696 62
imp 2642 2697
imp 2698 62
imp 2638 2699
imp 2700 62
imp 2701 694
imp 2702 62
imp 2703 62
imp 534 2704
imp 2705 62
imp 2706 62
imp 510 2707
imp 2708 62
imp 2709 62
imp 2631 2710
imp 2711 62
imp 2712 62
all 2713
imp 2714 62
imp 2715 62
all 2716
imp 2717 62
imp 2718 62
all 2719
imp 2720 62
imp 2721 62
all 2722
imp 2723 62
imp 2724 719
imp 2725 62
imp 2726 62
imp 2597 2727
imp 2728 62
imp 2729 62
all 2730
imp 2731 62
imp 2732 62
all 2733
imp 2734 62
imp 2735 749
imp 2736 62
imp 2737 62
imp 418 2738
imp 2739 62
imp 2740 62
all 2741
imp 2742 62
imp 2743 62
all 2744
imp 2745 62
imp 2582 2746
all 2747
imp 2748 62
imp 2578 2749
imp 2750 62
imp 2751 62
imp 382 2752
imp 2753 62
imp 2754 62
all 2755
imp 2756 62
imp 2757 62
all 2758
imp 2759 62
= 635 2565
imp 2761 62
all 2762
imp 2763 62
+ 2570 85
= 17 2765
imp 2766 62
all 2767
imp 2768 62
imp 2769 62
imp 2764 2770
imp 2771 62
imp 1928 2727
imp 2773 62
imp 2774 62
all 2775
imp 2776 62
imp 2777 62
all 2778
imp 2779 62
imp 2780 749
imp 2781 62
imp 2782 62
imp 418 2783
imp 2784 62
imp 2785 62
all 2786
imp 2787 62
imp 2788 62
all 2789
imp 2790 62
imp 2582 2791
all 2792
imp 2793 62
imp 2772 2794
imp 2795 62
imp 2796 62
imp 382 2797
imp 2798 62
imp 2799 62
all 2800
imp 2801 62
imp 2802 62
all 2803
imp 2804 62
+ 230 5
= 2806 1291
imp 2807 62
imp 2805 2808
imp 2809 62
imp 2810 62
imp 2760 2811
imp 2812 62
imp 2813 62
imp 2563 2814
imp 2815 62
imp 2816 62
all 2817
imp 2818 62
imp 2819 62
all 2820
imp 2821 62
imp 2822 62
all 2823
imp 2824 62
imp 2825 62
imp 2528 2826
imp 2827 62
imp 2805 838
imp 2829 62
imp 2830 62
imp 2760 2831
imp 2832 62
imp 2833 62
imp 2563 2834
imp 2835 62
imp 2836 62
all 2837
imp 2838 62
imp 2839 62
all 2840
imp 2841 62
imp 2842 62
all 2843
imp 2844 62
imp 2845 62
imp 293 2846
imp 2847 62
= 208 5
imp 2849 1336
imp 2850 62
imp 2848 2851
imp 2828 2852
all 2853
all 2854
s 914
= 111 2856
imp 2857 62
all 2858
imp 2859 62
imp 2860 335
all 2861
all 2862
s 2211
* 2864 5
s 2865
= 341 2866
imp 2867 62
all 2868
imp 2869 62
* 1 2866
+ 2871 339
= 17 2872
imp 2873 62
all 2874
imp 2875 62
imp 2876 62
imp 2870 2877
imp 2878 62
imp 2879 62
imp 2863 2880
imp 2881 62
imp 2882 62
imp 310 2883
imp 2884 62
imp 2885 62
all 2886
imp 2887 62
imp 2888 62
all 2889
imp 2890 62
* 2211 5
s 2892
= 384 2893
imp 2894 62
all 2895
imp 2896 62
* 1 2893
+ 2898 180
= 17 2899
imp 2900 62
all 2901
imp 2902 62
imp 2903 62
imp 2897 2904
imp 2905 62
= 7 599
imp 2907 62
all 2908
imp 2909 62
= 111 1113
imp 2911 62
all 2912
imp 2913 62
imp 2914 335
all 2915
all 2916
* 554 5
s 2918
= 444 2919
imp 2920 62
all 2921
imp 2922 62
* 1 2919
+ 2924 208
= 17 2925
imp 2926 62
all 2927
imp 2928 62
imp 2929 62
imp 2923 2930
imp 2931 62
imp 2932 62
imp 2917 2933
imp 2934 62
imp 2935 62
imp 310 2936
imp 2937 62
imp 2938 62
all 2939
imp 2940 62
imp 2941 62
all 2942
imp 2943 62
+ 564 1
= 2945 230
imp 2946 62
all 2947
imp 2948 62
imp 2949 125
= 544 563
imp 2951 62
all 2952
imp 2953 62
= 549 1984
v n31
s 2956
= 111 2957
imp 2958 62
all 2959
imp 2960 62
imp 2961 335
all 2962
all 2963
s 2314
* 2965 5
s 2966
= 341 2967
imp 2968 62
all 2969
imp 2970 62
* 1 2967
+ 2972 339
= 17 2973
imp 2974 62
all 2975
imp 2976 62
imp 2977 62
imp 2971 2978
imp 2979 62
imp 2980 62
imp 2964 2981
imp 2982 62
imp 2983 62
imp 310 2984
imp 2985 62
imp 2986 62
all 2987
imp 2988 62
imp 2989 62
all 2990
imp 2991 62
imp 2992 671
imp 2993 62
imp 2994 62
imp 2955 2995
imp 2996 62
imp 2997 62
all 2998
imp 2999 62
imp 3000 62
all 3001
imp 3002 62
imp 3003 62
all 3004
imp 3005 62
imp 3006 62
all 3007
imp 3008 62
imp 2954 3009
imp 3010 62
imp 2950 3011
imp 3012 62
imp 3013 694
imp 3014 62
imp 3015 62
imp 534 3016
imp 3017 62
imp 3018 62
imp 510 3019
imp 3020 62
imp 3021 62
imp 2944 3022
imp 3023 62
imp 3024 62
all 3025
imp 3026 62
imp 3027 62
all 3028
imp 3029 62
imp 3030 62
all 3031
imp 3032 62
imp 3033 62
all 3034
imp 3035 62
imp 3036 719
imp 3037 62
imp 3038 62
imp 1684 3039
imp 3040 62
imp 3041 62
all 3042
imp 3043 62
imp 3044 62
all 3045
imp 3046 62
imp 3047 749
imp 3048 62
imp 3049 62
imp 418 3050
imp 3051 62
imp 3052 62
all 3053
imp 3054 62
imp 3055 62
all 3056
imp 3057 62
imp 2910 3058
all 3059
imp 3060 62
imp 2906 3061
imp 3062 62
imp 3063 62
imp 382 3064
imp 3065 62
imp 3066 62
all 3067
imp 3068 62
imp 3069 62
all 3070
imp 3071 62
= 635 2893
imp 3073 62
all 3074
imp 3075 62
+ 2898 85
= 17 3077
imp 3078 62
all 3079
imp 3080 62
imp 3081 62
imp 3076 3082
imp 3083 62
imp 1733 3039
imp 3085 62
imp 3086 62
all 3087
imp 3088 62
imp 3089 62
all 3090
imp 3091 62
imp 3092 749
imp 3093 62
imp 3094 62
imp 418 3095
imp 3096 62
imp 3097 62
all 3098
imp 3099 62
imp 3100 62
all 3101
imp 3102 62
imp 2910 3103
all 3104
imp 3105 62
imp 3084 3106
imp 3107 62
imp 3108 62
imp 382 3109
imp 3110 62
imp 3111 62
all 3112
imp 3113 62
imp 3114 62
all 3115
imp 3116 62
imp 3117 1293
imp 3118 62
imp 3119 62
imp 3072 3120
imp 3121 62
imp 3122 62
imp 2891 3123
imp 3124 62
imp 3125 62
all 3126
imp 3127 62
imp 3128 62
all 3129
imp 3130 62
imp 3131 62
all 3132
imp 3133 62
imp 3134 62
imp 994 3135
imp 3136 62
imp 3117 838
imp 3138 62
imp 3139 62
imp 3072 3140
imp 3141 62
imp 3142 62
imp 2891 3143
imp 3144 62
imp 3145 62
all 3146
imp 3147 62
imp 3148 62
all 3149
imp 3150 62
imp 3151 62
all 3152
imp 3153 62
imp 3154 62
imp 293 3155
imp 3156 62
imp 3157 1338
imp 3137 3158
all 3159
all 3160
all 3161
* 340 1675
s 3163
= 111 3164
imp 3165 62
all 3166
imp 3167 62
* 1 3164
+ 3169 17
= 1113 3170
imp 3171 62
all 3172
imp 3173 62
imp 3174 62
imp 3168 3175
imp 3176 62
imp 3177 1196
imp 3178 62
imp 3179 62
all 3180
imp 3181 62
imp 3182 62
all 3183
imp 3184 62
imp 3185 749
imp 3186 62
imp 3187 62
imp 418 3188
imp 3189 62
imp 3190 62
all 3191
imp 3192 62
imp 3193 62
all 3194
imp 3195 62
imp 1049 3196
all 3197
imp 3198 62
imp 1045 3199
imp 3200 62
imp 3201 62
imp 382 3202
imp 3203 62
imp 3204 62
all 3205
imp 3206 62
imp 3207 62
all 3208
imp 3209 62
imp 2597 1196
imp 3211 62
imp 3212 62
all 3213
imp 3214 62
imp 3215 62
all 3216
imp 3217 62
imp 3218 749
imp 3219 62
imp 3220 62
imp 418 3221
imp 3222 62
imp 3223 62
all 3224
imp 3225 62
imp 3226 62
all 3227
imp 3228 62
imp 1049 3229
all 3230
imp 3231 62
imp 1241 3232
imp 3233 62
imp 3234 62
imp 382 3235
imp 3236 62
imp 3237 62
all 3238
imp 3239 62
imp 3240 62
all 3241
imp 3242 62
imp 3243 1293
imp 3244 62
imp 3245 62
imp 3210 3246
imp 3247 62
imp 3248 62
imp 1030 3249
imp 3250 62
imp 3251 62
all 3252
imp 3253 62
imp 3254 62
all 3255
imp 3256 62
imp 3257 62
all 3258
imp 3259 62
imp 3260 62
imp 994 3261
imp 3262 62
imp 3243 838
imp 3264 62
imp 3265 62
imp 3210 3266
imp 3267 62
imp 3268 62
imp 1030 3269
imp 3270 62
imp 3271 62
all 3272
imp 3273 62
imp 3274 62
all 3275
imp 3276 62
imp 3277 62
all 3278
imp 3279 62
imp 3280 62
imp 293 3281
imp 3282 62
imp 3283 1338
imp 3263 3284
all 3285
all 3286
all 3287
all 3288
* 340 1113
s 3290
= 111 3291
imp 3292 62
all 3293
imp 3294 62
* 1 3291
+ 3296 17
= 1975 3297
imp 3298 62
all 3299
imp 3300 62
imp 3301 62
imp 3295 3302
imp 3303 62
imp 3304 1196
imp 3305 62
imp 3306 62
all 3307
imp 3308 62
imp 3309 62
all 3310
imp 3311 62
imp 3312 749
imp 3313 62
imp 3314 62
imp 418 3315
imp 3316 62
imp 3317 62
all 3318
imp 3319 62
imp 3320 62
all 3321
imp 3322 62
imp 1049 3323
all 3324
imp 3325 62
imp 1045 3326
imp 3327 62
imp 3328 62
imp 382 3329
imp 3330 62
imp 3331 62
all 3332
imp 3333 62
imp 3334 62
all 3335
imp 3336 62
= 1675 1249
imp 3338 62
all 3339
imp 3340 62
imp 3341 62
imp 1247 3342
imp 3343 62
imp 3344 1196
imp 3345 62
imp 3346 62
all 3347
imp 3348 62
imp 3349 62
all 3350
imp 3351 62
imp 3352 749
imp 3353 62
imp 3354 62
imp 418 3355
imp 3356 62
imp 3357 62
all 3358
imp 3359 62
imp 3360 62
all 3361
imp 3362 62
imp 1049 3363
all 3364
imp 3365 62
imp 1241 3366
imp 3367 62
imp 3368 62
imp 382 3369
imp 3370 62
imp 3371 62
all 3372
imp 3373 62
imp 3374 62
all 3375
imp 3376 62
imp 3377 1293
imp 3378 62
imp 3379 62
imp 3337 3380
imp 3381 62
imp 3382 62
imp 1030 3383
imp 3384 62
imp 3385 62
all 3386
imp 3387 62
imp 3388 62
all 3389
imp 3390 62
imp 3391 62
all 3392
imp 3393 62
imp 3394 62
imp 994 3395
imp 3396 62
imp 3377 838
imp 3398 62
imp 3399 62
imp 3337 3400
imp 3401 62
imp 3402 62
imp 1030 3403
imp 3404 62
imp 3405 62
all 3406
imp 3407 62
imp 3408 62
all 3409
imp 3410 62
imp 3411 62
all 3412
imp 3413 62
imp 3414 62
imp 293 3415
imp 3416 62
imp 3417 1338
imp 3397 3418
all 3419
all 3420
all 3421
all 3422
all 3423
* 340 1975
s 3425
= 111 3426
imp 3427 62
all 3428
imp 3429 62
* 1 3426
+ 3431 17
= 2313 3432
imp 3433 62
all 3434
imp 3435 62
imp 3436 62
imp 3430 3437
imp 3438 62
imp 3439 1196
imp 3440 62
imp 3441 62
all 3442
imp 3443 62
imp 3444 62
all 3445
imp 3446 62
imp 3447 749
imp 3448 62
imp 3449 62
imp 418 3450
imp 3451 62
imp 3452 62
all 3453
imp 3454 62
imp 3455 62
all 3456
imp 3457 62
imp 1049 3458
all 3459
imp 3460 62
imp 1045 3461
imp 3462 62
imp 3463 62
imp 382 3464
imp 3465 62
imp 3466 62
all 3467
imp 3468 62
imp 3469 62
all 3470
imp 3471 62
imp 3472 1296
imp 3473 62
imp 3474 62
imp 1030 3475
imp 3476 62
imp 3477 62
all 3478
imp 3479 62
imp 3480 62
all 3481
imp 3482 62
imp 3483 62
all 3484
imp 3485 62
imp 3486 62
imp 994 3487
imp 3488 62
imp 3472 1316
imp 3490 62
imp 3491 62
imp 1030 3492
imp 3493 62
imp 3494 62
all 3495
imp 3496 62
imp 3497 62
all 3498
imp 3499 62
imp 3500 62
all 3501
imp 3502 62
imp 3503 62
imp 293 3504
imp 3505 62
imp 3506 1338
imp 3489 3507
all 3508
all 3509
all 3510
all 3511
all 3512
all 3513
= 2644 1057
imp 3515 62
all 3516
imp 3517 62
imp 3518 62
imp 1055 3519
imp 3520 62
imp 3521 1196
imp 3522 62
imp 3523 62
all 3524
imp 3525 62
imp 3526 62
all 3527
imp 3528 62
imp 3529 749
imp 3530 62
imp 3531 62
imp 418 3532
imp 3533 62
imp 3534 62
all 3535
imp 3536 62
imp 3537 62
all 3538
imp 3539 62
imp 1049 3540
all 3541
imp 3542 62
imp 1045 3543
imp 3544 62
imp 3545 62
imp 382 3546
imp 3547 62
imp 3548 62
all 3549
imp 3550 62
imp 3551 62
all 3552
imp 3553 62
imp 3554 1296
imp 3555 62
imp 3556 62
imp 1030 3557
imp 3558 62
imp 3559 62
all 3560
imp 3561 62
imp 3562 62
all 3563
imp 3564 62
imp 3565 62
all 3566
imp 3567 62
imp 3568 62
imp 994 3569
imp 3570 62
imp 3554 1316
imp 3572 62
imp 3573 62
imp 1030 3574
imp 3575 62
imp 3576 62
all 3577
imp 3578 62
imp 3579 62
all 3580
imp 3581 62
imp 3582 62
all 3583
imp 3584 62
imp 3585 62
imp 293 3586
imp 3587 62
imp 3588 1338
imp 3571 3589
all 3590
all 3591
all 3592
all 3593
all 3594
all 3595
all 3596
mp 1349 1515 1515
spec 1348 251 3598
spec 3597 237 3599
spec 3514 230 3600
spec 3424 275 3601
spec 3289 180 3602
spec 3162 85 3603
spec 2855 17 3604
spec 2526 5 3605
spec 2208 1 3606
mp 1892 3607 1515
mp 1872 3608 1515
intro 3609
+ 339 1
= 3611 339
imp 3612 62
all 3613
imp 3614 62
* 110 865
s 3616
= 7 3617
imp 3618 62
all 3619
imp 3620 62
* 1 3617
+ 3622 5
= 445 3623
imp 3624 62
all 3625
imp 3626 62
imp 3627 62
imp 3621 3628
imp 3629 62
* 110 220
s 3631
= 7 3632
imp 3633 62
all 3634
imp 3635 62
* 1 3632
+ 3637 5
= 599 3638
imp 3639 62
all 3640
imp 3641 62
imp 3642 62
imp 3636 3643
imp 3644 62
imp 3630 3645
imp 631 3646
all 3647
all 3648
* 110 914
s 3650
= 7 3651
imp 3652 62
all 3653
imp 3654 62
* 1 3651
+ 3656 5
= 535 3657
imp 3658 62
all 3659
imp 3660 62
imp 3661 62
imp 3655 3662
imp 3663 62
* 110 258
s 3665
= 7 3666
imp 3667 62
all 3668
imp 3669 62
* 1 3666
+ 3671 5
= 213 3672
imp 3673 62
all 3674
imp 3675 62
imp 3676 62
imp 3670 3677
imp 3678 62
imp 3664 3679
imp 631 3680
all 3681
all 3682
+ 208 1
= 3684 208
imp 3685 62
all 3686
imp 3687 62
* 180 1
= 3689 0
imp 3177 2059
imp 3691 62
imp 3692 62
all 3693
imp 3694 62
imp 3695 62
all 3696
imp 3697 62
imp 3698 749
imp 3699 62
imp 3700 62
imp 418 3701
imp 3702 62
imp 3703 62
all 3704
imp 3705 62
imp 3706 62
all 3707
imp 3708 62
imp 1913 3709
all 3710
imp 3711 62
imp 1909 3712
imp 3713 62
imp 3714 62
imp 382 3715
imp 3716 62
imp 3717 62
all 3718
imp 3719 62
imp 3720 62
all 3721
imp 3722 62
imp 2597 2059
imp 3724 62
imp 3725 62
all 3726
imp 3727 62
imp 3728 62
all 3729
imp 3730 62
imp 3731 749
imp 3732 62
imp 3733 62
imp 418 3734
imp 3735 62
imp 3736 62
all 3737
imp 3738 62
imp 3739 62
all 3740
imp 3741 62
imp 1913 3742
all 3743
imp 3744 62
imp 2104 3745
imp 3746 62
imp 3747 62
imp 382 3748
imp 3749 62
imp 3750 62
all 3751
imp 3752 62
imp 3753 62
all 3754
imp 3755 62
= 2153 836
imp 3757 62
imp 3756 3758
imp 3759 62
imp 3760 62
imp 3723 3761
imp 3762 62
imp 3763 62
imp 510 3764
imp 3765 62
imp 3766 62
all 3767
imp 3768 62
imp 3769 62
all 3770
imp 3771 62
imp 3772 62
all 3773
imp 3774 62
imp 3775 62
imp 3690 3776
imp 3777 62
imp 2152 3758
imp 3779 62
imp 3780 62
imp 2092 3781
imp 3782 62
imp 3783 62
imp 510 3784
imp 3785 62
imp 3786 62
all 3787
imp 3788 62
imp 3789 62
all 3790
imp 3791 62
imp 3792 62
all 3793
imp 3794 62
imp 3795 62
imp 3690 3796
imp 3797 62
imp 3778 3798
imp 3688 3799
imp 3683 3800
imp 3649 3801
= 111 230
imp 3803 62
all 3804
imp 3805 62
* 110 445
s 3807
= 7 3808
imp 3809 62
all 3810
imp 3811 62
* 1 3808
+ 3813 5
= 550 3814
imp 3815 62
all 3816
imp 3817 62
imp 3818 62
imp 3812 3819
imp 3820 62
imp 3821 1664
imp 3806 3822
all 3823
all 3824
imp 3806 1646
all 3826
all 3827
+ 268 1
= 3829 268
imp 3830 62
all 3831
imp 3832 62
imp 3304 2396
imp 3834 62
imp 3835 62
all 3836
imp 3837 62
imp 3838 62
all 3839
imp 3840 62
imp 3841 749
imp 3842 62
imp 3843 62
imp 418 3844
imp 3845 62
imp 3846 62
all 3847
imp 3848 62
imp 3849 62
all 3850
imp 3851 62
imp 2265 3852
all 3853
imp 3854 62
imp 2261 3855
imp 3856 62
imp 3857 62
imp 382 3858
imp 3859 62
imp 3860 62
all 3861
imp 3862 62
imp 3863 62
all 3864
imp 3865 62
imp 1684 2396
imp 3867 62
imp 3868 62
all 3869
imp 3870 62
imp 3871 62
all 3872
imp 3873 62
imp 3874 749
imp 3875 62
imp 3876 62
imp 418 3877
imp 3878 62
imp 3879 62
all 3880
imp 3881 62
imp 3882 62
all 3883
imp 3884 62
imp 2265 3885
all 3886
imp 3887 62
imp 2441 3888
imp 3889 62
imp 3890 62
imp 382 3891
imp 3892 62
imp 3893 62
all 3894
imp 3895 62
imp 3896 62
all 3897
imp 3898 62
imp 3899 838
imp 3900 62
imp 3901 62
imp 3866 3902
imp 3903 62
imp 3904 62
imp 2246 3905
imp 3906 62
imp 3907 62
all 3908
imp 3909 62
imp 3910 62
all 3911
imp 3912 62
imp 3913 62
all 3914
imp 3915 62
imp 3916 62
imp 293 3917
imp 3918 62
imp 3919 2518
imp 3833 3920
imp 3828 3921
imp 3825 3922
all 3923
= 111 237
imp 3925 62
all 3926
imp 3927 62
* 110 550
s 3929
= 7 3930
imp 3931 62
all 3932
imp 3933 62
* 1 3930
+ 3935 5
= 419 3936
imp 3937 62
all 3938
imp 3939 62
imp 3940 62
imp 3934 3941
imp 3942 62
imp 3943 3664
imp 3928 3944
all 3945
all 3946
imp 3928 3646
all 3948
all 3949
= 86 275
imp 3951 62
all 3952
imp 3953 62
imp 3439 722
imp 3955 62
imp 3956 62
all 3957
imp 3958 62
imp 3959 62
all 3960
imp 3961 62
imp 3962 749
imp 3963 62
imp 3964 62
imp 418 3965
imp 3966 62
imp 3967 62
all 3968
imp 3969 62
imp 3970 62
all 3971
imp 3972 62
imp 403 3973
all 3974
imp 3975 62
imp 399 3976
imp 3977 62
imp 3978 62
imp 382 3979
imp 3980 62
imp 3981 62
all 3982
imp 3983 62
imp 3984 62
all 3985
imp 3986 62
imp 3177 722
imp 3988 62
imp 3989 62
all 3990
imp 3991 62
imp 3992 62
all 3993
imp 3994 62
imp 3995 749
imp 3996 62
imp 3997 62
imp 418 3998
imp 3999 62
imp 4000 62
all 4001
imp 4002 62
imp 4003 62
all 4004
imp 4005 62
imp 403 4006
all 4007
imp 4008 62
imp 786 4009
imp 4010 62
imp 4011 62
imp 382 4012
imp 4013 62
imp 4014 62
all 4015
imp 4016 62
imp 4017 62
all 4018
imp 4019 62
imp 4020 838
imp 4021 62
imp 4022 62
imp 3987 4023
imp 4024 62
imp 4025 62
imp 370 4026
imp 4027 62
imp 4028 62
all 4029
imp 4030 62
imp 4031 62
all 4032
imp 4033 62
imp 4034 62
all 4035
imp 4036 62
imp 4037 62
imp 293 4038
imp 4039 62
imp 2597 722
imp 4041 62
imp 4042 62
all 4043
imp 4044 62
imp 4045 62
all 4046
imp 4047 62
imp 4048 749
imp 4049 62
imp 4050 62
imp 418 4051
imp 4052 62
imp 4053 62
all 4054
imp 4055 62
imp 4056 62
all 4057
imp 4058 62
imp 403 4059
all 4060
imp 4061 62
imp 399 4062
imp 4063 62
imp 4064 62
imp 382 4065
imp 4066 62
imp 4067 62
all 4068
imp 4069 62
imp 4070 62
all 4071
imp 4072 62
imp 1928 722
imp 4074 62
imp 4075 62
all 4076
imp 4077 62
imp 4078 62
all 4079
imp 4080 62
imp 4081 749
imp 4082 62
imp 4083 62
imp 418 4084
imp 4085 62
imp 4086 62
all 4087
imp 4088 62
imp 4089 62
all 4090
imp 4091 62
imp 403 4092
all 4093
imp 4094 62
imp 786 4095
imp 4096 62
imp 4097 62
imp 382 4098
imp 4099 62
imp 4100 62
all 4101
imp 4102 62
imp 4103 62
all 4104
imp 4105 62
imp 4106 838
imp 4107 62
imp 4108 62
imp 4073 4109
imp 4110 62
imp 4111 62
imp 370 4112
imp 4113 62
imp 4114 62
all 4115
imp 4116 62
imp 4117 62
all 4118
imp 4119 62
imp 4120 62
all 4121
imp 4122 62
imp 4123 62
imp 293 4124
imp 4125 62
imp 4040 4126
imp 3954 4127
imp 3950 4128
imp 3947 4129
all 4130
all 4131
* 110 419
s 4133
= 7 4134
imp 4135 62
all 4136
imp 4137 62
* 1 4134
+ 4139 5
= 426 4140
imp 4141 62
all 4142
imp 4143 62
imp 4144 62
imp 4138 4145
imp 4146 62
imp 4147 1645
imp 212 4148
all 4149
all 4150
imp 212 3822
all 4152
all 4153
* 340 2313
s 4155
= 111 4156
imp 4157 62
all 4158
imp 4159 62
* 1 4156
+ 4161 17
= 2644 4162
imp 4163 62
all 4164
imp 4165 62
imp 4166 62
imp 4160 4167
imp 4168 62
imp 4169 722
imp 4170 62
imp 4171 62
all 4172
imp 4173 62
imp 4174 62
all 4175
imp 4176 62
imp 4177 749
imp 4178 62
imp 4179 62
imp 418 4180
imp 4181 62
imp 4182 62
all 4183
imp 4184 62
imp 4185 62
all 4186
imp 4187 62
imp 403 4188
all 4189
imp 4190 62
imp 399 4191
imp 4192 62
imp 4193 62
imp 382 4194
imp 4195 62
imp 4196 62
all 4197
imp 4198 62
imp 4199 62
all 4200
imp 4201 62
imp 3304 722
imp 4203 62
imp 4204 62
all 4205
imp 4206 62
imp 4207 62
all 4208
imp 4209 62
imp 4210 749
imp 4211 62
imp 4212 62
imp 418 4213
imp 4214 62
imp 4215 62
all 4216
imp 4217 62
imp 4218 62
all 4219
imp 4220 62
imp 403 4221
all 4222
imp 4223 62
imp 786 4224
imp 4225 62
imp 4226 62
imp 382 4227
imp 4228 62
imp 4229 62
all 4230
imp 4231 62
imp 4232 62
all 4233
imp 4234 62
imp 4235 838
imp 4236 62
imp 4237 62
imp 4202 4238
imp 4239 62
imp 4240 62
imp 370 4241
imp 4242 62
imp 4243 62
all 4244
imp 4245 62
imp 4246 62
all 4247
imp 4248 62
imp 4249 62
all 4250
imp 4251 62
imp 4252 62
imp 293 4253
imp 4254 62
imp 1684 722
imp 4256 62
imp 4257 62
all 4258
imp 4259 62
imp 4260 62
all 4261
imp 4262 62
imp 4263 749
imp 4264 62
imp 4265 62
imp 418 4266
imp 4267 62
imp 4268 62
all 4269
imp 4270 62
imp 4271 62
all 4272
imp 4273 62
imp 403 4274
all 4275
imp 4276 62
imp 399 4277
imp 4278 62
imp 4279 62
imp 382 4280
imp 4281 62
imp 4282 62
all 4283
imp 4284 62
imp 4285 62
all 4286
imp 4287 62
imp 1733 722
imp 4289 62
imp 4290 62
all 4291
imp 4292 62
imp 4293 62
all 4294
imp 4295 62
imp 4296 749
imp 4297 62
imp 4298 62
imp 418 4299
imp 4300 62
imp 4301 62
all 4302
imp 4303 62
imp 4304 62
all 4305
imp 4306 62
imp 403 4307
all 4308
imp 4309 62
imp 786 4310
imp 4311 62
imp 4312 62
imp 382 4313
imp 4314 62
imp 4315 62
all 4316
imp 4317 62
imp 4318 62
all 4319
imp 4320 62
imp 4321 838
imp 4322 62
imp 4323 62
imp 4288 4324
imp 4325 62
imp 4326 62
imp 370 4327
imp 4328 62
imp 4329 62
all 4330
imp 4331 62
imp 4332 62
all 4333
imp 4334 62
imp 4335 62
all 4336
imp 4337 62
imp 4338 62
imp 293 4339
imp 4340 62
imp 4255 4341
imp 292 4342
imp 4154 4343
imp 4151 4344
all 4345
all 4346
all 4347
* 110 426
s 4349
= 7 4350
imp 4351 62
all 4352
imp 4353 62
* 1 4350
+ 4355 5
= 562 4356
imp 4357 62
all 4358
imp 4359 62
imp 4360 62
imp 4354 4361
imp 4362 62
imp 4363 3630
imp 212 4364
all 4365
all 4366
= 535 277
imp 4368 62
all 4369
imp 4370 62
imp 4371 62
imp 274 4372
imp 4373 62
imp 3943 4374
imp 212 4375
all 4376
all 4377
* 340 2644
s 4379
= 111 4380
imp 4381 62
all 4382
imp 4383 62
* 1 4380
+ 4385 17
= 2956 4386
imp 4387 62
all 4388
imp 4389 62
imp 4390 62
imp 4384 4391
imp 4392 62
imp 4393 722
imp 4394 62
imp 4395 62
all 4396
imp 4397 62
imp 4398 62
all 4399
imp 4400 62
imp 4401 749
imp 4402 62
imp 4403 62
imp 418 4404
imp 4405 62
imp 4406 62
all 4407
imp 4408 62
imp 4409 62
all 4410
imp 4411 62
imp 403 4412
all 4413
imp 4414 62
imp 399 4415
imp 4416 62
imp 4417 62
imp 382 4418
imp 4419 62
imp 4420 62
all 4421
imp 4422 62
imp 4423 62
all 4424
imp 4425 62
imp 786 3976
imp 4427 62
imp 4428 62
imp 382 4429
imp 4430 62
imp 4431 62
all 4432
imp 4433 62
imp 4434 62
all 4435
imp 4436 62
imp 4437 838
imp 4438 62
imp 4439 62
imp 4426 4440
imp 4441 62
imp 4442 62
imp 370 4443
imp 4444 62
imp 4445 62
all 4446
imp 4447 62
imp 4448 62
all 4449
imp 4450 62
imp 4451 62
all 4452
imp 4453 62
imp 4454 62
imp 293 4455
imp 4456 62
imp 399 4009
imp 4458 62
imp 4459 62
imp 382 4460
imp 4461 62
imp 4462 62
all 4463
imp 4464 62
imp 4465 62
all 4466
imp 4467 62
= 553 916
imp 4469 62
all 4470
imp 4471 62
imp 4472 62
imp 913 4473
imp 4474 62
imp 4475 722
imp 4476 62
imp 4477 62
all 4478
imp 4479 62
imp 4480 62
all 4481
imp 4482 62
imp 4483 749
imp 4484 62
imp 4485 62
imp 418 4486
imp 4487 62
imp 4488 62
all 4489
imp 4490 62
imp 4491 62
all 4492
imp 4493 62
imp 403 4494
all 4495
imp 4496 62
imp 786 4497
imp 4498 62
imp 4499 62
imp 382 4500
imp 4501 62
imp 4502 62
all 4503
imp 4504 62
imp 4505 62
all 4506
imp 4507 62
imp 4508 838
imp 4509 62
imp 4510 62
imp 4468 4511
imp 4512 62
imp 4513 62
imp 370 4514
imp 4515 62
imp 4516 62
all 4517
imp 4518 62
imp 4519 62
all 4520
imp 4521 62
imp 4522 62
all 4523
imp 4524 62
imp 4525 62
imp 293 4526
imp 4527 62
imp 4457 4528
imp 292 4529
imp 4378 4530
imp 4367 4531
all 4532
all 4533
all 4534
all 4535
* 110 562
s 4537
= 7 4538
imp 4539 62
all 4540
imp 4541 62
* 1 4538
+ 4543 5
= 1724 4544
imp 4545 62
all 4546
imp 4547 62
imp 4548 62
imp 4542 4549
imp 4550 62
imp 4551 3821
imp 212 4552
all 4553
all 4554
imp 4147 284
imp 212 4556
all 4557
all 4558
* 340 2956
s 4560
= 111 4561
imp 4562 62
all 4563
imp 4564 62
v n32
* 1 4561
+ 4567 17
= 4566 4568
imp 4569 62
all 4570
imp 4571 62
imp 4572 62
imp 4565 4573
imp 4574 62
imp 4575 722
imp 4576 62
imp 4577 62
all 4578
imp 4579 62
imp 4580 62
all 4581
imp 4582 62
imp 4583 749
imp 4584 62
imp 4585 62
imp 418 4586
imp 4587 62
imp 4588 62
all 4589
imp 4590 62
imp 4591 62
all 4592
imp 4593 62
imp 403 4594
all 4595
imp 4596 62
imp 399 4597
imp 4598 62
imp 4599 62
imp 382 4600
imp 4601 62
imp 4602 62
all 4603
imp 4604 62
imp 4605 62
all 4606
imp 4607 62
imp 786 4191
imp 4609 62
imp 4610 62
imp 382 4611
imp 4612 62
imp 4613 62
all 4614
imp 4615 62
imp 4616 62
all 4617
imp 4618 62
imp 4619 838
imp 4620 62
imp 4621 62
imp 4608 4622
imp 4623 62
imp 4624 62
imp 370 4625
imp 4626 62
imp 4627 62
all 4628
imp 4629 62
imp 4630 62
all 4631
imp 4632 62
imp 4633 62
all 4634
imp 4635 62
imp 4636 62
imp 293 4637
imp 4638 62
imp 399 4224
imp 4640 62
imp 4641 62
imp 382 4642
imp 4643 62
imp 4644 62
all 4645
imp 4646 62
imp 4647 62
all 4648
imp 4649 62
imp 4650 959
imp 4651 62
imp 4652 62
imp 370 4653
imp 4654 62
imp 4655 62
all 4656
imp 4657 62
imp 4658 62
all 4659
imp 4660 62
imp 4661 62
all 4662
imp 4663 62
imp 4664 62
imp 293 4665
imp 4666 62
imp 4639 4667
imp 292 4668
imp 4559 4669
imp 4555 4670
all 4671
all 4672
all 4673
all 4674
all 4675
* 110 1724
s 4677
= 7 4678
imp 4679 62
all 4680
imp 4681 62
* 1 4678
+ 4683 5
= 553 4684
imp 4685 62
all 4686
imp 4687 62
imp 4688 62
imp 4682 4689
imp 4690 62
= 419 239
imp 4692 62
all 4693
imp 4694 62
imp 4695 62
imp 236 4696
imp 4697 62
imp 4691 4698
imp 212 4699
all 4700
all 4701
imp 4363 284
imp 212 4703
all 4704
all 4705
* 340 4566
s 4707
= 111 4708
imp 4709 62
all 4710
imp 4711 62
v n33
* 1 4708
+ 4714 17
= 4713 4715
imp 4716 62
all 4717
imp 4718 62
imp 4719 62
imp 4712 4720
imp 4721 62
imp 4722 722
imp 4723 62
imp 4724 62
all 4725
imp 4726 62
imp 4727 62
all 4728
imp 4729 62
imp 4730 749
imp 4731 62
imp 4732 62
imp 418 4733
imp 4734 62
imp 4735 62
all 4736
imp 4737 62
imp 4738 62
all 4739
imp 4740 62
imp 403 4741
all 4742
imp 4743 62
imp 399 4744
imp 4745 62
imp 4746 62
imp 382 4747
imp 4748 62
imp 4749 62
all 4750
imp 4751 62
imp 4752 62
all 4753
imp 4754 62
imp 786 4415
imp 4756 62
imp 4757 62
imp 382 4758
imp 4759 62
imp 4760 62
all 4761
imp 4762 62
imp 4763 62
all 4764
imp 4765 62
imp 4766 838
imp 4767 62
imp 4768 62
imp 4755 4769
imp 4770 62
imp 4771 62
imp 370 4772
imp 4773 62
imp 4774 62
all 4775
imp 4776 62
imp 4777 62
all 4778
imp 4779 62
imp 4780 62
all 4781
imp 4782 62
imp 4783 62
imp 293 4784
imp 4785 62
= 2313 867
imp 4787 62
all 4788
imp 4789 62
imp 4790 62
imp 864 4791
imp 4792 62
imp 4793 722
imp 4794 62
imp 4795 62
all 4796
imp 4797 62
imp 4798 62
all 4799
imp 4800 62
imp 4801 749
imp 4802 62
imp 4803 62
imp 418 4804
imp 4805 62
imp 4806 62
all 4807
imp 4808 62
imp 4809 62
all 4810
imp 4811 62
imp 403 4812
all 4813
imp 4814 62
imp 399 4815
imp 4816 62
imp 4817 62
imp 382 4818
imp 4819 62
imp 4820 62
all 4821
imp 4822 62
imp 4823 62
all 4824
imp 4825 62
imp 4826 959
imp 4827 62
imp 4828 62
imp 370 4829
imp 4830 62
imp 4831 62
all 4832
imp 4833 62
imp 4834 62
all 4835
imp 4836 62
imp 4837 62
all 4838
imp 4839 62
imp 4840 62
imp 293 4841
imp 4842 62
imp 4786 4843
imp 292 4844
imp 4706 4845
imp 4702 4846
all 4847
all 4848
all 4849
all 4850
all 4851
all 4852
* 110 553
s 4854
= 7 4855
imp 4856 62
all 4857
imp 4858 62
* 1 4855
+ 4860 5
= 1675 4861
imp 4862 62
all 4863
imp 4864 62
imp 4865 62
imp 4859 4866
imp 4867 62
imp 4868 246
imp 212 4869
all 4870
all 4871
imp 4551 284
imp 212 4873
all 4874
all 4875
* 340 4713
s 4877
= 111 4878
imp 4879 62
all 4880
imp 4881 62
v n34
* 1 4878
+ 4884 17
= 4883 4885
imp 4886 62
all 4887
imp 4888 62
imp 4889 62
imp 4882 4890
imp 4891 62
imp 4892 722
imp 4893 62
imp 4894 62
all 4895
imp 4896 62
imp 4897 62
all 4898
imp 4899 62
imp 4900 749
imp 4901 62
imp 4902 62
imp 418 4903
imp 4904 62
imp 4905 62
all 4906
imp 4907 62
imp 4908 62
all 4909
imp 4910 62
imp 403 4911
all 4912
imp 4913 62
imp 399 4914
imp 4915 62
imp 4916 62
imp 382 4917
imp 4918 62
imp 4919 62
all 4920
imp 4921 62
imp 4922 62
all 4923
imp 4924 62
imp 786 4597
imp 4926 62
imp 4927 62
imp 382 4928
imp 4929 62
imp 4930 62
all 4931
imp 4932 62
imp 4933 62
all 4934
imp 4935 62
imp 4936 838
imp 4937 62
imp 4938 62
imp 4925 4939
imp 4940 62
imp 4941 62
imp 370 4942
imp 4943 62
imp 4944 62
all 4945
imp 4946 62
imp 4947 62
all 4948
imp 4949 62
imp 4950 62
all 4951
imp 4952 62
imp 4953 62
imp 293 4954
imp 4955 62
imp 4956 976
imp 292 4957
imp 4876 4958
imp 4872 4959
all 4960
all 4961
all 4962
all 4963
all 4964
all 4965
all 4966
* 110 1675
s 4968
= 7 4969
imp 4970 62
all 4971
imp 4972 62
* 1 4969
+ 4974 5
= 1113 4975
imp 4976 62
all 4977
imp 4978 62
imp 4979 62
imp 4973 4980
imp 4981 62
imp 4982 246
imp 212 4983
all 4984
all 4985
= 553 260
imp 4987 62
all 4988
imp 4989 62
imp 4990 62
imp 257 4991
imp 4992 62
imp 4993 284
imp 212 4994
all 4995
all 4996
* 340 4883
s 4998
= 111 4999
imp 5000 62
all 5001
imp 5002 62
v n35
* 1 4999
+ 5005 17
= 5004 5006
imp 5007 62
all 5008
imp 5009 62
imp 5010 62
imp 5003 5011
imp 5012 62
imp 5013 722
imp 5014 62
imp 5015 62
all 5016
imp 5017 62
imp 5018 62
all 5019
imp 5020 62
imp 5021 749
imp 5022 62
imp 5023 62
imp 418 5024
imp 5025 62
imp 5026 62
all 5027
imp 5028 62
imp 5029 62
all 5030
imp 5031 62
imp 403 5032
all 5033
imp 5034 62
imp 399 5035
imp 5036 62
imp 5037 62
imp 382 5038
imp 5039 62
imp 5040 62
all 5041
imp 5042 62
imp 5043 62
all 5044
imp 5045 62
= 4713 794
imp 5047 62
all 5048
imp 5049 62
imp 5050 62
imp 792 5051
imp 5052 62
imp 5053 722
imp 5054 62
imp 5055 62
all 5056
imp 5057 62
imp 5058 62
all 5059
imp 5060 62
imp 5061 749
imp 5062 62
imp 5063 62
imp 418 5064
imp 5065 62
imp 5066 62
all 5067
imp 5068 62
imp 5069 62
all 5070
imp 5071 62
imp 403 5072
all 5073
imp 5074 62
imp 786 5075
imp 5076 62
imp 5077 62
imp 382 5078
imp 5079 62
imp 5080 62
all 5081
imp 5082 62
imp 5083 62
all 5084
imp 5085 62
imp 5086 838
imp 5087 62
imp 5088 62
imp 5046 5089
imp 5090 62
imp 5091 62
imp 370 5092
imp 5093 62
imp 5094 62
all 5095
imp 5096 62
imp 5097 62
all 5098
imp 5099 62
imp 5100 62
all 5101
imp 5102 62
imp 5103 62
imp 293 5104
imp 5105 62
imp 5106 976
imp 292 5107
imp 4997 5108
imp 4986 5109
all 5110
all 5111
all 5112
all 5113
all 5114
all 5115
all 5116
all 5117
* 110 1113
s 5119
= 7 5120
imp 5121 62
all 5122
imp 5123 62
* 1 5120
+ 5125 5
= 1975 5126
imp 5127 62
all 5128
imp 5129 62
imp 5130 62
imp 5124 5131
imp 5132 62
imp 5133 246
imp 212 5134
all 5135
all 5136
* 340 5004
s 5138
= 111 5139
imp 5140 62
all 5141
imp 5142 62
v n36
* 1 5139
+ 5145 17
= 5144 5146
imp 5147 62
all 5148
imp 5149 62
imp 5150 62
imp 5143 5151
imp 5152 62
imp 5153 722
imp 5154 62
imp 5155 62
all 5156
imp 5157 62
imp 5158 62
all 5159
imp 5160 62
imp 5161 749
imp 5162 62
imp 5163 62
imp 418 5164
imp 5165 62
imp 5166 62
all 5167
imp 5168 62
imp 5169 62
all 5170
imp 5171 62
imp 403 5172
all 5173
imp 5174 62
imp 399 5175
imp 5176 62
imp 5177 62
imp 382 5178
imp 5179 62
imp 5180 62
all 5181
imp 5182 62
imp 5183 62
all 5184
imp 5185 62
imp 5186 841
imp 5187 62
imp 5188 62
imp 370 5189
imp 5190 62
imp 5191 62
all 5192
imp 5193 62
imp 5194 62
all 5195
imp 5196 62
imp 5197 62
all 5198
imp 5199 62
imp 5200 62
imp 293 5201
imp 5202 62
imp 5203 976
imp 292 5204
imp 288 5205
imp 5137 5206
all 5207
all 5208
all 5209
all 5210
all 5211
all 5212
all 5213
all 5214
all 5215
= 2313 222
imp 5217 62
all 5218
imp 5219 62
imp 5220 62
imp 219 5221
imp 5222 62
imp 5223 246
imp 212 5224
all 5225
all 5226
v n37
= 5228 428
imp 5229 62
all 5230
imp 5231 62
imp 5232 62
imp 425 5233
imp 5234 62
imp 5235 722
imp 5236 62
imp 5237 62
all 5238
imp 5239 62
imp 5240 62
all 5241
imp 5242 62
imp 5243 749
imp 5244 62
imp 5245 62
imp 418 5246
imp 5247 62
imp 5248 62
all 5249
imp 5250 62
imp 5251 62
all 5252
imp 5253 62
imp 403 5254
all 5255
imp 5256 62
imp 399 5257
imp 5258 62
imp 5259 62
imp 382 5260
imp 5261 62
imp 5262 62
all 5263
imp 5264 62
imp 5265 62
all 5266
imp 5267 62
imp 5268 841
imp 5269 62
imp 5270 62
imp 370 5271
imp 5272 62
imp 5273 62
all 5274
imp 5275 62
imp 5276 62
all 5277
imp 5278 62
imp 5279 62
all 5280
imp 5281 62
imp 5282 62
imp 293 5283
imp 5284 62
imp 5285 976
imp 292 5286
imp 288 5287
imp 5227 5288
all 5289
all 5290
all 5291
all 5292
all 5293
all 5294
all 5295
all 5296
all 5297
all 5298
mp 992 1515 1515
spec 991 599 5300
spec 5299 220 5301
spec 5216 213 5302
spec 5118 258 5303
spec 4967 251 5304
spec 4853 237 5305
spec 4676 230 5306
spec 4536 275 5307
spec 4348 180 5308
spec 4132 180 5309
spec 3924 85 5310
spec 3802 17 5311
mp 1649 5312 1515
mp 1668 5313 1515
spec 65 180 1515
mp 3615 5314 5315
mp 1786 5316 1515
mp 1892 3610 5317
intro 5318
= 444 275
imp 5320 62
all 5321
imp 5322 62
* 443 258
s 5324
= 635 5325
imp 5326 62
all 5327
imp 5328 62
* 1 5325
+ 5330 85
= 213 5331
imp 5332 62
all 5333
imp 5334 62
imp 5335 62
imp 5329 5336
imp 5337 62
* 443 237
s 5339
= 7 5340
imp 5341 62
all 5342
imp 5343 62
* 1 5340
+ 5345 5
= 251 5346
imp 5347 62
all 5348
imp 5349 62
imp 5350 62
imp 5344 5351
imp 5352 62
imp 5353 2201
imp 5338 5354
imp 5323 5355
s 268
+ 5357 1
= 5358 230
imp 5359 62
all 5360
imp 5361 62
* 5357 213
s 5363
= 111 5364
imp 5365 62
all 5366
imp 5367 62
* 1 5364
+ 5369 17
= 220 5370
imp 5371 62
all 5372
imp 5373 62
imp 5374 62
imp 5368 5375
imp 5376 62
* 5357 251
s 5378
= 7 5379
imp 5380 62
all 5381
imp 5382 62
* 1 5379
+ 5384 5
= 258 5385
imp 5386 62
all 5387
imp 5388 62
imp 5389 62
imp 5383 5390
imp 5391 62
imp 5392 2518
imp 5377 5393
imp 5362 5394
all 5395
= 635 237
imp 5397 62
all 5398
imp 5399 62
* 153 220
s 5401
= 111 5402
imp 5403 62
all 5404
imp 5405 62
* 1 5402
+ 5407 17
= 599 5408
imp 5409 62
all 5410
imp 5411 62
imp 5412 62
imp 5406 5413
imp 5414 62
* 153 258
s 5416
= 7 5417
imp 5418 62
all 5419
imp 5420 62
* 1 5417
+ 5422 5
= 213 5423
imp 5424 62
all 5425
imp 5426 62
imp 5427 62
imp 5421 5428
imp 5429 62
imp 5430 4126
imp 5415 5431
imp 5400 5432
all 5433
all 5434
spec 5435 180 1515
spec 5396 5 5436
spec 5356 1 5437
mp 1362 5438 1515
mp 1404 5439 1515
mp 1419 5440 1515
mp 1872 5319 5441
intro 5442
= 444 230
imp 5444 62
all 5445
imp 5446 62
* 443 914
s 5448
= 341 5449
imp 5450 62
all 5451
imp 5452 62
* 1 5449
+ 5454 339
= 535 5455
imp 5456 62
all 5457
imp 5458 62
imp 5459 62
imp 5453 5460
imp 5461 62
* 443 220
s 5463
= 7 5464
imp 5465 62
all 5466
imp 5467 62
* 1 5464
+ 5469 5
= 599 5470
imp 5471 62
all 5472
imp 5473 62
imp 5474 62
imp 5468 5475
imp 5476 62
imp 5477 3778
imp 5462 5478
imp 5447 5479
= 5358 237
imp 5481 62
all 5482
imp 5483 62
* 5357 535
s 5485
= 111 5486
imp 5487 62
all 5488
imp 5489 62
* 1 5486
+ 5491 17
= 865 5492
imp 5493 62
all 5494
imp 5495 62
imp 5496 62
imp 5490 5497
imp 5498 62
* 5357 599
s 5500
= 7 5501
imp 5502 62
all 5503
imp 5504 62
* 1 5501
+ 5506 5
= 914 5507
imp 5508 62
all 5509
imp 5510 62
imp 5511 62
imp 5505 5512
imp 5513 62
imp 5514 3919
imp 5499 5515
imp 5484 5516
all 5517
= 635 251
imp 5519 62
all 5520
imp 5521 62
* 153 865
s 5523
= 111 5524
imp 5525 62
all 5526
imp 5527 62
* 1 5524
+ 5529 17
= 445 5530
imp 5531 62
all 5532
imp 5533 62
imp 5534 62
imp 5528 5535
imp 5536 62
* 153 914
s 5538
= 7 5539
imp 5540 62
all 5541
imp 5542 62
* 1 5539
+ 5544 5
= 535 5545
imp 5546 62
all 5547
imp 5548 62
imp 5549 62
imp 5543 5550
imp 5551 62
imp 5552 4040
imp 5537 5553
imp 5522 5554
all 5555
all 5556
spec 5557 180 1515
spec 5518 85 5558
spec 5480 17 5559
mp 1358 5560 1515
mp 1374 5561 1515
mp 1389 5562 1515
mp 1786 5443 5563
intro 5564
= 7 5524
imp 5566 62
all 5567
imp 5568 62
+ 5529 5
= 445 5570
imp 5571 62
all 5572
imp 5573 62
imp 5574 62
imp 5569 5575
imp 5576 62
imp 5577 62
all 5578
imp 3821 62
all 5580
imp 5581 62
= 419 189
imp 5583 62
all 5584
imp 5585 62
imp 5586 62
imp 177 5587
imp 5588 62
imp 5589 62
all 5590
imp 5591 62
all 5592
spec 206 535 1515
spec 5593 914 5594
spec 5582 5 5595
= 111 5417
imp 5597 62
all 5598
imp 5599 62
+ 5422 17
= 213 5601
imp 5602 62
all 5603
imp 5604 62
imp 5605 62
imp 5600 5606
imp 5607 62
* 383 599
s 5609
= 7 5610
imp 5611 62
all 5612
imp 5613 62
* 1 5610
+ 5615 5
= 914 5616
imp 5617 62
all 5618
imp 5619 62
imp 5620 62
imp 5614 5621
imp 5622 62
imp 5623 62
all 5624
imp 3664 62
all 5626
imp 5627 62
= 865 189
imp 5629 62
all 5630
imp 5631 62
imp 5632 62
imp 177 5633
imp 5634 62
imp 5635 62
all 5636
imp 5637 62
all 5638
spec 206 220 1515
spec 5639 213 5640
spec 5628 17 5641
* 383 213
s 5643
= 635 5644
imp 5645 62
all 5646
imp 5647 62
* 1 5644
+ 5649 85
= 220 5650
imp 5651 62
all 5652
imp 5653 62
imp 5654 62
imp 5648 5655
imp 5656 62
= 7 1459
imp 5658 62
all 5659
imp 5660 62
+ 1464 5
= 599 5662
imp 5663 62
all 5664
imp 5665 62
imp 5666 62
imp 5661 5667
imp 5668 62
imp 5669 62
all 5670
imp 1664 62
all 5672
imp 5673 62
= 535 189
imp 5675 62
all 5676
imp 5677 62
imp 5678 62
imp 177 5679
imp 5680 62
imp 5681 62
all 5682
imp 5683 62
all 5684
spec 206 213 1515
spec 5685 258 5686
spec 5674 85 5687
* 443 599
s 5689
= 7 5690
imp 5691 62
all 5692
imp 5693 62
* 1 5690
+ 5695 5
= 914 5696
imp 5697 62
all 5698
imp 5699 62
imp 5700 62
imp 5694 5701
imp 5702 62
= 1 180
imp 37 2204
= 384 1051
imp 5706 62
all 5707
imp 5708 62
+ 1056 180
= 445 5710
imp 5711 62
all 5712
imp 5713 62
imp 5714 62
imp 5709 5715
imp 5716 62
= 635 2106
imp 5718 62
all 5719
imp 5720 62
+ 2111 85
= 419 5722
imp 5723 62
all 5724
imp 5725 62
imp 5726 62
imp 5721 5727
imp 5728 62
= 341 258
imp 5730 62
all 5731
imp 5732 62
= 341 213
imp 5734 62
all 5735
imp 5736 62
= 444 220
imp 5738 62
all 5739
imp 5740 62
= 444 213
imp 5742 62
all 5743
imp 5744 62
* 443 419
s 5746
= 384 5747
imp 5748 62
all 5749
imp 5750 62
* 1 5747
+ 5752 180
= 426 5753
imp 5754 62
all 5755
imp 5756 62
imp 5757 62
imp 5751 5758
imp 5759 62
* 443 445
s 5761
= 341 5762
imp 5763 62
all 5764
imp 5765 62
* 1 5762
+ 5767 339
= 550 5768
imp 5769 62
all 5770
imp 5771 62
imp 5772 62
imp 5766 5773
imp 5774 62
* 443 535
s 5776
= 635 5777
imp 5778 62
all 5779
imp 5780 62
* 1 5777
+ 5782 85
= 865 5783
imp 5784 62
all 5785
imp 5786 62
imp 5787 62
imp 5781 5788
imp 5789 62
= 85 17
imp 5791 2521
imp 5792 62
imp 5703 5793
imp 5790 5794
imp 5775 5795
imp 5760 5796
imp 5745 5797
imp 5741 5798
= 5358 599
imp 5800 62
all 5801
imp 5802 62
= 5358 220
imp 5804 62
all 5805
imp 5806 62
* 5357 426
s 5808
= 341 5809
imp 5810 62
all 5811
imp 5812 62
* 1 5809
+ 5814 339
= 562 5815
imp 5816 62
all 5817
imp 5818 62
imp 5819 62
imp 5813 5820
imp 5821 62
* 5357 550
s 5823
= 444 5824
imp 5825 62
all 5826
imp 5827 62
* 1 5824
+ 5829 208
= 419 5830
imp 5831 62
all 5832
imp 5833 62
imp 5834 62
imp 5828 5835
imp 5836 62
* 5357 865
s 5838
= 111 5839
imp 5840 62
all 5841
imp 5842 62
* 1 5839
+ 5844 17
= 445 5845
imp 5846 62
all 5847
imp 5848 62
imp 5849 62
imp 5843 5850
imp 5851 62
* 5357 914
s 5853
= 7 5854
imp 5855 62
all 5856
imp 5857 62
* 1 5854
+ 5859 5
= 535 5860
imp 5861 62
all 5862
imp 5863 62
imp 5864 62
imp 5858 5865
imp 5866 62
= 180 5
= 339 1
imp 5869 62
imp 5868 5870
imp 5871 62
imp 5867 5872
imp 5852 5873
imp 5837 5874
imp 5822 5875
imp 5807 5876
imp 5803 5877
all 5878
+ 342 1
= 5880 914
imp 5881 62
all 5882
imp 5883 62
= 5880 599
imp 5885 62
all 5886
imp 5887 62
* 342 562
s 5889
= 444 5890
imp 5891 62
all 5892
imp 5893 62
* 1 5890
+ 5895 208
= 1724 5896
imp 5897 62
all 5898
imp 5899 62
imp 5900 62
imp 5894 5901
imp 5902 62
* 342 419
s 5904
= 635 5905
imp 5906 62
all 5907
imp 5908 62
* 1 5905
+ 5910 85
= 426 5911
imp 5912 62
all 5913
imp 5914 62
imp 5915 62
imp 5909 5916
imp 5917 62
* 342 445
s 5919
= 111 5920
imp 5921 62
all 5922
imp 5923 62
* 1 5920
+ 5925 17
= 550 5926
imp 5927 62
all 5928
imp 5929 62
imp 5930 62
imp 5924 5931
imp 5932 62
* 342 535
s 5934
= 7 5935
imp 5936 62
all 5937
imp 5938 62
* 1 5935
+ 5940 5
= 865 5941
imp 5942 62
all 5943
imp 5944 62
imp 5945 62
imp 5939 5946
imp 5947 62
imp 2519 1336
imp 5949 62
imp 5948 5950
imp 5933 5951
imp 5918 5952
imp 5903 5953
imp 5888 5954
imp 5884 5955
all 5956
all 5957
s 230
+ 5959 1
= 5960 535
imp 5961 62
all 5962
imp 5963 62
= 5960 914
imp 5965 62
all 5966
imp 5967 62
* 5959 1724
s 5969
= 384 5970
imp 5971 62
all 5972
imp 5973 62
* 1 5970
+ 5975 180
= 553 5976
imp 5977 62
all 5978
imp 5979 62
imp 5980 62
imp 5974 5981
imp 5982 62
* 5959 426
s 5984
= 635 5985
imp 5986 62
all 5987
imp 5988 62
* 1 5985
+ 5990 85
= 562 5991
imp 5992 62
all 5993
imp 5994 62
imp 5995 62
imp 5989 5996
imp 5997 62
* 5959 550
s 5999
= 111 6000
imp 6001 62
all 6002
imp 6003 62
* 1 6000
+ 6005 17
= 419 6006
imp 6007 62
all 6008
imp 6009 62
imp 6010 62
imp 6004 6011
imp 6012 62
* 5959 865
s 6014
= 7 6015
imp 6016 62
all 6017
imp 6018 62
* 1 6015
+ 6020 5
= 445 6021
imp 6022 62
all 6023
imp 6024 62
imp 6025 62
imp 6019 6026
imp 6027 62
imp 6028 1338
imp 6013 6029
imp 5998 6030
imp 5983 6031
imp 5968 6032
imp 5964 6033
all 6034
all 6035
all 6036
= 341 237
imp 6038 62
all 6039
imp 6040 62
= 341 865
imp 6042 62
all 6043
imp 6044 62
= 341 535
imp 6046 62
all 6047
imp 6048 62
= 384 1670
imp 6050 62
all 6051
imp 6052 62
+ 1676 180
= 1675 6054
imp 6055 62
all 6056
imp 6057 62
imp 6058 62
imp 6053 6059
imp 6060 62
= 635 1719
imp 6062 62
all 6063
imp 6064 62
+ 1725 85
= 1724 6066
imp 6067 62
all 6068
imp 6069 62
imp 6070 62
imp 6065 6071
imp 6072 62
= 7 788
imp 6074 62
all 6075
imp 6076 62
+ 793 5
= 550 6078
imp 6079 62
all 6080
imp 6081 62
imp 6082 62
imp 6077 6083
imp 6084 62
imp 6085 1338
imp 435 6086
imp 6073 6087
imp 6061 6088
imp 6049 6089
imp 6045 6090
all 6091
all 6092
all 6093
all 6094
imp 1049 6095
spec 6096 180 1515
mp 6041 6097 1515
spec 6037 17 6098
spec 5958 85 6099
spec 5879 5 6100
spec 5799 1 6101
+ 237 1
= 6103 213
imp 6104 62
all 6105
imp 6106 62
= 444 251
imp 6108 62
all 6109
imp 6110 62
+ 251 1
= 6112 5
imp 6113 62
all 6114
imp 6115 62
= 444 5
imp 6117 62
all 6118
imp 6119 62
imp 6116 6120
imp 6111 6121
= 5358 17
imp 6123 62
all 6124
imp 6125 62
= 5358 5
imp 6127 62
all 6128
imp 6129 62
imp 81 6130
imp 6126 6131
all 6132
spec 98 383 1515
spec 6133 230 6134
spec 6122 258 6135
mp 6041 6136 1515
+ 311 1
= 6138 213
imp 6139 62
all 6140
imp 6141 62
= 6103 311
imp 6143 62
all 6144
imp 6145 62
= 6112 482
imp 6147 62
all 6148
imp 6149 62
+ 482 1
= 6151 5
imp 6152 62
all 6153
imp 6154 62
imp 6155 6116
imp 6150 6156
+ 258 1
= 6158 17
imp 6159 62
all 6160
imp 6161 62
= 6158 5
imp 6163 62
all 6164
imp 6165 62
imp 81 6166
imp 6162 6167
all 6168
spec 98 230 1515
spec 6169 5959 6170
spec 6157 258 6171
spec 75 230 1515
mp 6146 6172 6173
mp 6142 6174 1515
mp 6107 6137 6175
mp 5737 6102 6176
= 6103 258
imp 6178 62
all 6179
imp 6180 62
spec 6122 251 6135
mp 6041 6182 1515
= 6138 258
imp 6184 62
all 6185
imp 6186 62
spec 6157 251 6171
mp 6146 6188 6173
mp 6187 6189 1515
mp 6181 6183 6190
mp 5733 6177 6191
mp 5729 6192 1515
mp 5717 6193 1515
mp 1256 6194 1515
mp 5669 6195 1515
mp 2203 1515 1515
intro 6197
intro 6198
mp 5705 6196 6199
intro 6200
dne 6201
refl 85
law 6203
subst 5704 85 1 6202 6204
subst 5703 1 85 6205 1515
mp 1544 1515 6206
intro 6207
gen 6208
mp 5671 5688 6209
intro 6210
dne 6211
mp 5657 1515 6212
intro 6213
gen 6214
mp 5625 5642 6215
intro 6216
dne 6217
mp 5608 1515 6218
intro 6219
gen 6220
mp 5579 5596 6221
intro 6222
dne 6223
intro 6224
intro 6225
gen 6226
gen 6227
mp 1668 5565 6228
intro 6229
imp 5552 62
all 6231
imp 1645 62
all 6233
imp 6234 62
= 445 189
imp 6236 62
all 6237
imp 6238 62
imp 6239 62
imp 177 6240
imp 6241 62
imp 6242 62
all 6243
imp 6244 62
all 6245
spec 206 599 1515
spec 6246 220 6247
spec 6235 5 6248
= 635 5610
imp 6250 62
all 6251
imp 6252 62
+ 5615 85
= 914 6254
imp 6255 62
all 6256
imp 6257 62
imp 6258 62
imp 6253 6259
imp 6260 62
= 7 5777
imp 6262 62
all 6263
imp 6264 62
+ 5782 5
= 865 6266
imp 6267 62
all 6268
imp 6269 62
imp 6270 62
imp 6265 6271
imp 6272 62
= 635 1051
imp 6274 62
all 6275
imp 6276 62
+ 1056 85
= 445 6278
imp 6279 62
all 6280
imp 6281 62
imp 6282 62
imp 6277 6283
imp 6284 62
= 384 2106
imp 6286 62
all 6287
imp 6288 62
+ 2111 180
= 419 6290
imp 6291 62
all 6292
imp 6293 62
imp 6294 62
imp 6289 6295
imp 6296 62
= 341 5747
imp 6298 62
all 6299
imp 6300 62
+ 5752 339
= 426 6302
imp 6303 62
all 6304
imp 6305 62
imp 6306 62
imp 6301 6307
imp 6308 62
= 384 5762
imp 6310 62
all 6311
imp 6312 62
+ 5767 180
= 550 6314
imp 6315 62
all 6316
imp 6317 62
imp 6318 62
imp 6313 6319
imp 6320 62
imp 5703 2206
imp 5790 6322
imp 6321 6323
imp 6309 6324
imp 5745 6325
imp 5741 6326
= 444 5809
imp 6328 62
all 6329
imp 6330 62
+ 5814 208
= 562 6332
imp 6333 62
all 6334
imp 6335 62
imp 6336 62
imp 6331 6337
imp 6338 62
= 341 5824
imp 6340 62
all 6341
imp 6342 62
+ 5829 339
= 419 6344
imp 6345 62
all 6346
imp 6347 62
imp 6348 62
imp 6343 6349
imp 6350 62
imp 5867 2523
imp 5852 6352
imp 6351 6353
imp 6339 6354
imp 5807 6355
imp 5803 6356
all 6357
= 5358 5890
imp 6359 62
all 6360
imp 6361 62
+ 5895 268
= 1724 6363
imp 6364 62
all 6365
imp 6366 62
imp 6367 62
imp 6362 6368
imp 6369 62
imp 5948 2851
imp 5933 6371
imp 5918 6372
imp 6370 6373
imp 5888 6374
imp 5884 6375
all 6376
all 6377
spec 6037 85 6098
spec 6378 17 6379
spec 6358 5 6380
spec 6327 1 6381
mp 5737 6382 6176
mp 5733 6383 6191
mp 6297 6384 1515
mp 6285 6385 1515
mp 1256 6386 1515
mp 5669 6387 1515
mp 1334 1515 1515
intro 6389
intro 6390
mp 1337 6388 6391
intro 6392
dne 6393
subst 5704 85 5 6394 6204
subst 6273 5 85 6395 1515
mp 1457 1515 6396
intro 6397
gen 6398
mp 5671 5688 6399
intro 6400
dne 6401
mp 6261 1515 6402
intro 6403
gen 6404
mp 5625 5642 6405
intro 6406
dne 6407
mp 5415 1515 6408
intro 6409
gen 6410
mp 6232 6249 6411
intro 6412
dne 6413
intro 6414
intro 6415
gen 6416
gen 6417
mp 1649 6230 6418
intro 6419
intro 6420
intro 6421
intro 6422
intro 6423
intro 6424
gen 6425
gen 6426
gen 6427
gen 6428
intro 6429
= 7 85
imp 6431 62
all 6432
imp 6433 62
= 384 860
imp 6435 62
all 6436
imp 6437 62
+ 866 180
= 865 6439
imp 6440 62
all 6441
imp 6442 62
imp 6443 62
imp 6438 6444
imp 6445 62
= 635 909
imp 6447 62
all 6448
imp 6449 62
+ 915 85
= 914 6451
imp 6452 62
all 6453
imp 6454 62
imp 6455 62
imp 6450 6456
imp 6457 62
= 111 1376
imp 6459 62
all 6460
imp 6461 62
+ 1381 17
= 220 6463
imp 6464 62
all 6465
imp 6466 62
imp 6467 62
imp 6462 6468
imp 6469 62
= 7 1391
imp 6471 62
all 6472
imp 6473 62
+ 1396 5
= 258 6475
imp 6476 62
all 6477
imp 6478 62
imp 6479 62
imp 6474 6480
imp 6481 62
imp 6482 1338
imp 6470 6483
imp 6458 6484
imp 6446 6485
imp 1445 6486
imp 6041 6487
all 6488
all 6489
all 6490
all 6491
imp 521 6492
spec 6493 1 1515
= 25 85
imp 6495 62
all 6496
imp 6497 62
= 111 85
imp 6499 62
all 6500
imp 6501 62
imp 94 138
imp 6502 6503
spec 1614 5 1615
spec 6504 17 6505
mp 1354 6506 1515
= 111 153
imp 6508 62
all 6509
imp 6510 62
= 635 6
imp 6512 62
all 6513
imp 6514 62
imp 6515 94
spec 144 5 1515
spec 6516 17 6517
mp 6511 6518 1515
mp 6498 6507 6519
mp 6434 6494 6520
intro 6521
gen 6522
mp 1514 6430 6523
intro 6524
gen 6525
intro 6526
gen 6527
mp 1524 1626 6528
mp 1432 1521 6529
intro 6530
intro 6531
gen 6532
gen 6533
gen 6534
gen 6535
gen 6536
gen 6537
gen 6538
gen 6539
gen 6540
gen 6541
intro 6542
intro 6543
intro 6544
intro 1515
mp 1350 6545 6546
intro 6547
mp 993 6548 6546
intro 6549
imp 187 62
all 6551
= 7 405
imp 6553 62
all 6554
imp 6555 62
* 405 1
+ 6557 5
= 6558 17
imp 6559 62
all 6560
imp 6561 62
imp 6562 62
imp 6556 6563
imp 6564 62
imp 6565 62
all 6566
imp 6567 62
* 127 5
spec 170 6569 1515
spec 6568 17 6570
+ 410 5
= 339 6572
imp 6573 62
all 6574
imp 6575 62
imp 6576 62
imp 6556 6577
imp 6578 62
imp 6579 62
all 6580
imp 6581 62
spec 6580 1 1515
= 6558 339
imp 6584 62
all 6585
imp 6586 62
imp 6587 62
imp 6556 6588
imp 6589 62
imp 6590 6579
* 110 339
s 6592
= 7 6593
imp 6594 62
all 6595
imp 6596 62
* 6593 1
+ 6598 5
= 6599 208
imp 6600 62
all 6601
imp 6602 62
imp 6603 62
imp 6597 6604
imp 6605 62
* 1 6593
+ 6607 5
= 208 6608
imp 6609 62
all 6610
imp 6611 62
imp 6612 62
imp 6597 6613
imp 6614 62
imp 6606 6615
all 6616
= 179 268
imp 6618 62
all 6619
imp 6620 62
imp 6621 62
imp 177 6622
imp 6623 62
= 268 189
imp 6625 62
all 6626
imp 6627 62
imp 6628 62
imp 177 6629
imp 6630 62
imp 6624 6631
all 6632
all 6633
spec 200 85 1515
spec 6634 17 6635
spec 6617 5 6636
spec 6591 1 6637
mp 187 6638 1515
mp 196 6583 6639
intro 6640
mp 6582 1515 6641
intro 6642
gen 6643
mp 6552 6571 6644
intro 6645
dne 6646
gen 6647
gen 6648
gen 6649
mp 207 6550 6650
intro 6651
mp 177 1515 1515
intro 6653
intro 6654
mp 186 1515 6655
intro 6656
dne 6657
mp 177 1515 6658
mp 184 1515 1515
intro 6660
intro 6661
mp 186 1515 6662
intro 6663
dne 6664
spec 413 1 1515
* 405 5
+ 6667 17
= 6668 42
= 6557 410
spec 59 173 1515
spec 6670 1 6671
refl 179
law 6673
subst 6669 178 188 6672 6674
= 1 6668
subst 6676 179 180 1515 6674
subst 5869 179 189 6675 6677
mp 190 6666 6678
intro 6679
mp 415 1515 6680
intro 6681
gen 6682
mp 183 6665 6683
intro 6684
dne 6685
mp 193 6659 6686
intro 6687
intro 6688
gen 6689
gen 6690
gen 6691
gen 6692
mp 201 6652 6693
intro 6694
= 159 110
imp 6696 62
all 6697
imp 6698 62
imp 6699 62
imp 157 6700
imp 6701 62
imp 6702 62
all 6703
imp 6704 62
imp 169 6705
all 6706
* 110 1
+ 6708 5
= 6709 0
imp 6710 62
all 6711
imp 6712 62
imp 6713 62
imp 1440 6714
imp 6715 62
imp 6716 62
all 6717
imp 6718 62
ind 169
+ 51 0
= 6721 0
imp 6722 62
all 6723
imp 6724 62
imp 6725 62
imp 151 6726
imp 6727 62
spec 6717 0 1515
spec 151 1 1515
mp 151 1515 6730
* 127 0
+ 6732 0
= 6733 0
spec 6723 0 1515
* 6 0
+ 6736 0
= 6737 1
mul0 127
law 6739
add0 6732
law 6741
subst 6738 6732 0 6740 6742
mp 6734 6735 6743
intro 6744
mp 6725 6731 6745
intro 6746
mp 6728 6729 6747
intro 6748
mp 6719 6720 6749
= 7 383
imp 6751 62
all 6752
imp 6753 62
* 383 1
+ 6755 5
= 6756 153
imp 6757 62
all 6758
imp 6759 62
imp 6760 62
imp 6754 6761
imp 6762 62
imp 6763 62
all 6764
imp 6765 62
mp 163 1515 1515
intro 6767
intro 6768
mp 165 1515 6769
intro 6770
dne 6771
= 7 340
imp 6773 62
all 6774
imp 6775 62
* 340 1
+ 6777 5
= 6778 383
imp 6779 62
all 6780
imp 6781 62
imp 6782 62
imp 6776 6783
imp 6784 62
imp 6785 62
all 6786
imp 6787 62
= 6 153
imp 6789 62
+ 319 1
= 6791 383
imp 6792 62
all 6793
imp 6794 62
+ 6755 110
= 6796 153
imp 6797 62
all 6798
imp 6799 62
imp 6800 62
imp 6795 6801
imp 6802 62
spec 6786 6 1515
= 111 383
imp 6805 62
all 6806
imp 6807 62
= 110 1
imp 6809 62
+ 733 1
= 6811 5
imp 6812 62
all 6813
imp 6814 62
imp 6810 6815
imp 1611 6816
spec 141 6 1515
spec 6817 153 6818
mp 6808 6819 1515
mp 6790 6820 1515
mp 6795 1515 6821
+ 158 6
= 6823 110
spec 6798 1 1515
* 383 5
+ 6826 110
= 6827 1
s 159
+ 6826 17
s 6830
= 6831 127
refl 6829
law 6833
subst 6832 159 17 1515 6834
addS 158 5
law 6836
subst 6828 6829 110 6835 6837
mp 6824 6825 6838
intro 6839
mp 6800 6822 6840
intro 6841
mp 6803 6804 6842
intro 6843
mp 6788 1515 6844
intro 6845
= 147 383
imp 6847 62
all 6848
imp 6849 62
+ 6755 0
= 6851 153
imp 6852 62
all 6853
imp 6854 62
imp 6855 62
imp 6850 6856
imp 6857 62
spec 6786 0 1515
spec 151 85 1515
mp 6850 1515 6860
* 153 127
+ 6862 0
= 6863 110
spec 6853 127 1515
* 383 6
+ 6866 0
= 6867 1
+ 158 153
+ 6826 383
= 6870 1
+ 57 1
+ 57 110
= 6872 6873
= 1 383
= 1 110
refl 6
law 6877
subst 6876 6 153 1515 6878
refl 153
law 6880
subst 6875 153 6 6879 6881
+ 51 6
refl 6883
law 6884
subst 6874 6 153 6882 6885
subst 6871 6823 110 6838 6886
mulS 153 1
law 6888
add0 6862
law 6890
subst 6868 6862 6869 6889 6891
subst 6868 6869 110 6887 6892
mp 6864 6865 6893
intro 6894
mp 6855 6861 6895
intro 6896
mp 6858 6859 6897
intro 6898
mp 6788 1515 6899
intro 6900
mp 6790 6846 6901
intro 6902
dne 6903
mp 6788 1515 6904
intro 6905
gen 6906
mp 162 6772 6907
intro 6908
dne 6909
intro 6910
mp 157 1515 1515
intro 6912
intro 6913
mp 165 1515 6914
intro 6915
dne 6916
mp 157 6911 6917
mp 6766 1515 6918
intro 6919
gen 6920
mp 168 1515 6921
intro 6922
dne 6923
intro 6924
gen 6925
mp 6707 6750 6926
gen 6927
mp 171 6695 6928
intro 6929
imp 70 151
spec 117 0 1515
spec 6931 1 6932
mp 70 6933 1619
gen 6934
mp 152 6930 6935
intro 6936
+ 17 146
+ 6938 1
+ 5 146
= 6939 6940
imp 6941 62
all 6942
imp 6943 62
+ 835 1
= 6945 18
imp 6946 62
all 6947
imp 6948 62
+ 180 1
= 6950 17
imp 6951 62
all 6952
imp 6953 62
imp 6949 6954
all 6955
spec 108 5 1515
spec 6956 1 6957
spec 106 146 6958
= 111 6940
imp 6960 62
all 6961
imp 6962 62
= 6939 110
imp 6964 62
all 6965
imp 6966 62
+ 85 146
+ 6968 1
= 6969 153
imp 6970 62
all 6971
imp 6972 62
= 6969 5
imp 6974 62
all 6975
imp 6976 62
imp 1611 6977
imp 6973 6978
+ 1 146
+ 180 146
+ 6981 1
= 6982 17
imp 6983 62
all 6984
imp 6985 62
= 6982 5
imp 6987 62
all 6988
imp 6989 62
imp 81 6990
imp 6986 6991
all 6992
spec 98 6940 1515
spec 6993 6 6994
spec 6979 6980 6995
= 6940 6
= 6938 1
imp 6998 6977
spec 83 6940 1515
spec 6999 6 7000
+ 146 5
= 25 42
spec 15 5 1515
spec 7003 146 7004
= 1 6938
+ 5 0
s 7007
+ 17 0
s 7009
= 7010 127
add0 5
law 7012
refl 7008
law 7014
subst 7011 7007 5 7013 7015
addS 5 0
law 7017
subst 6998 7008 6 7016 7018
refl 6940
law 7020
subst 7006 6940 6 7019 7021
subst 6809 6940 7002 7005 7022
subst 6876 6 7002 7023 6878
subst 6998 7002 6 7024 7005
mp 6997 7001 7025
mp 6967 6996 7026
= 7 6940
imp 7028 62
all 7029
imp 7030 62
= 635 110
imp 7032 62
all 7033
imp 7034 62
imp 138 1611
imp 7035 7036
= 384 17
imp 7038 62
all 7039
imp 7040 62
= 384 5
imp 7042 62
all 7043
imp 7044 62
imp 81 7045
imp 7041 7046
all 7047
spec 98 6 1515
spec 7048 127 7049
spec 7037 6980 7050
mp 115 7051 1515
= 127 6980
= 6 1
imp 7054 138
spec 83 127 1515
spec 7055 6980 7056
= 1 6940
spec 15 1 1515
spec 14 146 7059
refl 6980
law 7061
subst 7058 6980 147 7060 7062
= 6940 1
+ 1 0
s 7065
= 7008 127
add0 1
law 7068
refl 7066
law 7070
subst 7067 7065 1 7069 7071
addS 1 0
law 7073
subst 7064 7066 127 7072 7074
subst 7058 6980 127 7075 7062
subst 7054 6980 147 7060 7076
subst 7054 147 6980 7063 7077
mp 7053 7057 7078
mp 7031 7052 7079
mp 6963 7027 7080
mp 6944 6959 7081
intro 7082
gen 7083
gen 7084
mp 145 6937 7085
intro 7086
spec 132 1 1515
mp 126 7088 1515
= 384 85
imp 7090 62
all 7091
imp 7092 62
spec 7091 1 1515
+ 383 5
= 7095 1
= 1 85
+ 180 17
= 1 7098
refl 100
law 7100
subst 7099 100 17 1515 7101
refl 17
law 7103
subst 7097 17 100 7102 7104
= 7095 6950
= 1 17
refl 5
law 7108
subst 7107 5 127 1515 7109
+ 1 85
+ 146 7111
+ 85 127
+ 180 6
= 1 7114
= 7114 1
+ 85 147
+ 180 7002
= 7118 1
+ 146 86
+ 146 835
= 7121 147
+ 1 180
= 6950 7123
spec 15 85 1515
spec 7124 1 7125
refl 7120
law 7127
subst 7122 86 7111 7126 7128
+ 180 147
+ 146 6950
= 7130 7131
+ 339 8
+ 5 3611
= 7133 7134
all 7135
spec 34 85 1515
spec 7136 146 7137
spec 7132 1 7138
subst 7119 7120 7112 7129 7139
= 7114 6950
refl 7113
law 7142
subst 7141 127 147 7077 7143
subst 7116 7117 7112 7140 7144
subst 7115 7113 7112 7145 7143
+ 146 85
+ 7147 1
+ 146 180
+ 7149 5
= 7150 1
+ 7149 1
= 7152 7131
+ 7002 1
+ 146 8
= 7154 7155
all 7156
spec 23 146 1515
spec 7157 85 7158
spec 7153 1 7159
subst 7151 7120 7112 7129 7160
= 7095 13
= 383 1
spec 7124 146 7125
= 1 6981
= 6981 1
+ 85 0
s 7167
+ 180 0
s 7169
= 7170 127
add0 85
law 7172
refl 7168
law 7174
subst 7171 7167 85 7173 7175
addS 85 0
law 7177
subst 7166 7168 153 7176 7178
refl 6968
law 7180
subst 7165 6968 153 7179 7181
subst 7163 6968 7147 7164 7182
refl 635
law 7184
subst 7162 153 7147 7183 7185
subst 7096 7148 7112 7161 7186
subst 7096 7112 7113 7146 7187
subst 7106 127 5 7110 7188
subst 7096 100 17 7105 7189
mp 1604 7094 7190
intro 7191
mp 7093 1515 7192
intro 7193
gen 7194
mp 130 7089 7195
intro 7196
dne 7197
mp 1607 1515 7198
intro 7199
= 85 86
= 1 5
refl 1
law 7203
subst 7202 1 0 1515 7204
= 1 7167
add0 17
law 7207
refl 7009
law 7209
subst 7206 7009 17 7208 7210
subst 7201 0 1 7205 7211
subst 2203 25 5 1515 7212
mp 37 1515 7213
intro 7214
dne 7215
mp 1607 1515 7216
intro 7217
mp 126 7200 7218
intro 7219
dne 7220
mp 1607 1515 7221
intro 7222
gen 7223
mp 80 1515 7224
intro 7225
dne 7226
intro 7227
intro 7228
gen 7229
gen 7230
mp 142 7087 7231
intro 7232
= 127 0
imp 7234 62
= 6 127
imp 7236 62
all 7237
imp 7238 62
imp 7235 7239
imp 132 7240
all 7241
= 0 0
imp 7243 62
= 0 127
imp 7245 62
all 7246
imp 7247 62
imp 7244 7248
ind 132
refl 0
law 7251
mp 7243 1515 7252
intro 7253
dne 7254
intro 7255
mp 7249 7250 7256
= 127 127
spec 7237 1 1515
refl 127
law 7260
mp 7258 7259 7261
intro 7262
intro 7263
intro 7264
gen 7265
mp 7242 7257 7266
mp 133 7233 7267
intro 7268
nz 1
law 7270
+ 5 127
= 7272 7007
+ 1 6
= 7274 7065
= 6 0
imp 7275 7276
+ 1 110
= 7278 13
= 110 5
imp 7279 7280
all 7281
spec 46 127 1515
spec 7282 0 7283
spec 7277 5 7284
+ 17 6
= 7286 1
+ 110 5
= 7288 1
= 1 7009
refl 7007
law 7291
subst 7290 7007 5 7013 7292
subst 7289 5 7007 7293 1515
+ 146 13
= 1 7288
+ 146 17
+ 7297 5
= 7298 1
+ 146 18
= 7300 147
spec 7003 1 7004
refl 7155
law 7303
subst 7301 8 13 7302 7304
+ 7297 1
+ 146 25
= 7306 7307
spec 7157 5 7158
spec 7308 1 7309
subst 7299 7155 7295 7305 7310
= 7288 13
refl 7
law 7313
subst 7312 6 7002 7023 7314
subst 7289 7154 7295 7311 7315
subst 7296 7 7295 7316 7314
+ 5 147
+ 17 7002
= 7319 1
+ 17 147
= 7321 7307
+ 85 8
+ 5 86
= 7323 7324
all 7325
spec 34 5 1515
spec 7326 146 7327
spec 7322 1 7328
subst 7320 7155 7295 7305 7329
= 7286 25
refl 7272
law 7332
subst 7331 127 147 7077 7333
subst 7287 7318 7295 7330 7334
subst 7287 7295 7 7317 7335
subst 7287 7 7007 7294 7336
mp 7273 7285 7337
mp 7234 7271 7338
mp 62 1515 7339
intro 7340
gen 7341
mp 121 1515 7342
intro 7343
dne 7344
intro 7345
gen 7346
mp 124 7269 7347
intro 7348
spec 7033 1 1515
+ 153 5
= 7351 127
= 1 100
refl 25
law 7354
subst 7353 25 5 1515 7355
subst 7107 5 25 7356 7109
= 7351 1
+ 146 42
s 25
s 100
= 1 7361
= 7361 1
+ 42 146
+ 5 85
+ 7365 146
= 7366 1
+ 1 7297
= 7318 7155
spec 34 1 1515
spec 33 146 7370
spec 7369 17 7371
+ 1 6938
+ 5 6968
= 7374 8
= 86 7111
spec 15 17 1515
spec 7376 146 7377
refl 7373
law 7379
subst 7375 6938 7297 7378 7380
+ 7365 1
= 7382 7324
spec 23 1 1515
spec 22 17 7384
spec 7383 146 7385
subst 7367 7373 7368 7381 7386
subst 7367 7368 7359 7372 7387
s 42
= 1 7366
+ 42 0
s 7391
+ 7365 0
s 7393
= 7394 127
add0 42
law 7396
refl 7392
law 7398
subst 7395 7391 42 7397 7399
addS 42 0
law 7401
subst 7367 7392 7389 7400 7402
refl 7364
law 7404
subst 7390 7364 7389 7403 7405
= 7361 127
spec 7376 1 7377
refl 7360
law 7409
subst 7407 25 42 7408 7410
subst 7363 7389 7364 7406 7411
subst 7363 7364 7359 7388 7412
subst 7362 7360 7359 7413 7410
+ 7147 5
= 7415 1
+ 146 100
= 7417 147
refl 7307
law 7419
subst 7418 25 42 7408 7420
= 7148 7120
spec 7157 17 7158
spec 7422 1 7423
subst 7416 7307 7359 7421 7424
= 7351 13
= 153 1
= 1 6968
= 6968 1
= 7168 127
refl 7010
law 7431
subst 7430 7009 17 7208 7432
addS 17 0
law 7434
subst 7429 7010 110 7433 7435
refl 6938
law 7437
subst 7428 6938 110 7436 7438
subst 7427 6938 7297 7378 7439
refl 111
law 7441
subst 7426 110 7297 7440 7442
subst 7358 7306 7359 7425 7443
subst 7358 7359 7360 7414 7444
subst 7352 25 5 7357 7445
mp 112 7350 7446
intro 7447
mp 7035 1515 7448
intro 7449
gen 7450
mp 80 1515 7451
intro 7452
dne 7453
intro 7454
gen 7455
gen 7456
mp 118 7349 7457
intro 7458
= 6950 85
imp 7460 62
all 7461
imp 7462 62
spec 7461 1 1515
+ 86 5
= 7465 18
= 6945 86
= 835 85
imp 7467 7468
+ 339 17
+ 7470 1
= 7471 8
= 7470 5
imp 7472 7473
all 7474
spec 40 86 1515
spec 7475 17 7476
spec 7469 5 7477
+ 835 17
= 7479 1
+ 1 7365
+ 7098 5
= 1 7482
= 7482 1
+ 17 180
+ 7485 5
= 7486 1
+ 5 7111
spec 7326 1 7327
spec 32 85 7489
+ 17 835
= 7491 25
refl 7324
law 7493
subst 7492 86 7111 7126 7494
+ 7485 1
+ 17 6950
= 7496 7497
= 101 7323
all 7499
spec 23 5 1515
spec 7500 85 7501
spec 7498 1 7502
subst 7487 7324 7488 7495 7503
subst 7487 7488 7481 7490 7504
= 7482 13
spec 7124 5 7125
refl 101
law 7508
subst 7506 100 7365 7507 7509
subst 7484 7382 7481 7505 7510
subst 7483 101 7481 7511 7509
+ 7111 5
+ 5 180
+ 7514 17
= 7515 1
+ 1 100
+ 5 7098
= 7518 8
refl 7517
law 7520
subst 7519 100 7365 7507 7521
+ 7514 1
+ 5 6950
= 7523 7524
spec 22 85 7384
spec 7525 5 7526
subst 7516 7517 7481 7522 7527
= 7479 42
refl 7465
law 7530
subst 7529 86 7111 7126 7531
subst 7480 7513 7481 7528 7532
subst 7480 7481 101 7512 7533
subst 7480 101 18 1515 7534
mp 7466 7478 7535
mp 87 7464 7536
intro 7537
mp 7463 1515 7538
intro 7539
gen 7540
mp 104 1515 7541
intro 7542
dne 7543
intro 7544
gen 7545
gen 7546
gen 7547
mp 109 7459 7548
intro 7549
= 3611 85
imp 7551 62
all 7552
imp 7553 62
+ 180 8
= 7555 17
spec 7552 8 1515
+ 339 18
= 7558 1
= 1 835
refl 86
law 7561
subst 7560 86 17 1515 7562
subst 7097 17 86 7563 7104
= 7558 13
= 1 7470
refl 835
law 7567
subst 7566 835 85 1515 7568
subst 5704 85 835 7569 6204
+ 1 7514
+ 7470 5
= 1 7572
= 7572 1
+ 17 339
+ 7575 5
= 7576 1
+ 5 7123
spec 32 180 7489
+ 17 2179
= 7580 25
+ 1 339
= 3611 7582
spec 15 180 1515
spec 7583 1 7584
refl 7524
law 7586
subst 7581 6950 7123 7585 7587
+ 7575 1
+ 17 3611
= 7589 7590
spec 7500 180 7501
spec 7591 1 7592
subst 7577 7524 7578 7588 7593
subst 7577 7578 7571 7579 7594
= 7572 13
spec 7583 5 7584
refl 6945
law 7598
subst 7596 835 7514 7597 7599
subst 7574 7523 7571 7595 7600
subst 7573 6945 7571 7601 7599
+ 180 13
+ 5 17
+ 339 7604
= 7605 1
+ 1 835
+ 5 7470
= 7608 8
refl 7607
law 7610
subst 7609 835 7514 7597 7611
+ 208 8
+ 5 3684
= 7613 7614
all 7615
spec 34 180 1515
spec 7616 1 7617
spec 7135 5 7618
subst 7606 7607 7571 7612 7619
= 7558 3611
refl 7555
law 7622
subst 7621 8 13 7302 7623
subst 7559 7603 7571 7620 7624
subst 7559 7571 6945 7602 7625
subst 7565 835 85 7570 7626
subst 7559 86 17 7564 7627
mp 7556 7557 7628
intro 7629
mp 7554 1515 7630
intro 7631
gen 7632
mp 89 1515 7633
intro 7634
dne 7635
mp 6954 1515 7636
intro 7637
gen 7638
mp 89 1515 7639
intro 7640
dne 7641
intro 7642
intro 7643
gen 7644
gen 7645
gen 7646
mp 99 7550 7647
intro 7648
= 7007 1
spec 79 0 1515
= 7009 1
subst 7652 5 1 1515 7013
mp 7650 7651 7653
intro 7654
intro 7655
gen 7656
gen 7657
mp 84 7649 7658
intro 7659
= 6980 127
spec 73 146 1515
= 1 6
subst 7663 127 147 7077 7261
subst 7064 147 127 7664 7060
mp 7661 7662 7665
intro 7666
gen 7667
mp 76 7660 7668
intro 7669
spec 68 1 1515
spec 3 1 1515
mp 3 7671 7672
intro 7673
gen 7674
mp 71 7670 7675
intro 7676
= 7065 1
spec 63 0 1515
mp 7678 7679 7069
intro 7680
gen 7681
mp 66 7677 7682
intro 7683
* 5 127
= 7685 6569
imp 58 7686
all 7687
* 1 0
= 7689 48
ind 58
* 5 0
= 7692 1
* 0 5
= 1 7694
spec 49 1 1515
refl 48
law 7697
subst 7695 48 0 7696 7698
mul0 1
law 7700
subst 7693 0 48 7699 7701
mp 7690 7691 7702
* 17 6
= 7704 1
+ 52 5
* 17 5
+ 7707 17
= 7708 1
+ 57 5
* 6 17
= 1 7711
spec 55 1 1515
spec 54 5 7713
refl 6569
law 7715
subst 7712 6569 7710 7714 7716
= 7708 42
refl 7706
law 7719
subst 7718 52 57 1515 7720
subst 7709 7710 6569 7717 7721
mulS 5 1
law 7723
subst 7705 7706 6569 7722 7724
intro 7725
gen 7726
mp 7688 7703 7727
gen 7728
mp 60 7684 7729
intro 7730
* 6 127
+ 7685 127
= 7732 7733
imp 54 7734
all 7735
+ 7689 0
= 6732 7737
ind 54
= 6736 1
= 0 1
+ 7692 0
= 1 7742
add0 7689
law 7744
refl 7737
law 7746
subst 7743 7737 7689 7745 7747
= 1 7692
refl 7689
law 7750
subst 7749 7689 0 7701 7751
subst 7741 7689 7737 7748 7752
subst 7740 0 7737 7753 6740
mp 7738 7739 7754
* 110 6
= 7756 1
+ 316 110
= 7758 1
+ 53 6
+ 7707 5
+ 7761 110
= 7762 1
+ 53 5
s 7764
+ 7761 17
s 7766
= 7767 1
+ 7706 1
s 7769
+ 7708 5
s 7771
= 7772 1
+ 7706 127
+ 7708 6
= 7775 7274
= 1 7704
refl 7685
law 7778
subst 7777 7685 7706 7724 7779
refl 7774
law 7781
subst 7776 7706 7685 7780 7782
= 1 7775
addS 7706 1
law 7785
subst 7784 7774 7770 7786 7782
subst 7773 7774 7733 7783 7787
= 7767 127
+ 7761 1
+ 7707 1
+ 7791 5
= 7790 7792
+ 522 5
+ 7794 1
+ 523 5
= 7795 7796
all 7797
spec 29 52 1515
spec 7798 1 7799
spec 7793 5 7800
refl 7765
law 7802
subst 7789 7764 7769 7801 7803
subst 7768 7770 7733 7788 7804
addS 53 5
law 7806
subst 7763 7765 7733 7805 7807
= 7758 7278
subst 7809 51 53 1515 6885
subst 7759 7760 7733 7808 7810
mulS 6 1
law 7812
subst 7757 6883 7733 7811 7813
intro 7814
gen 7815
mp 7736 7755 7816
gen 7817
mp 56 7731 7818
intro 7819
* 0 127
= 7821 0
imp 49 7822
all 7823
* 0 0
= 7825 0
ind 49
mul0 0
law 7828
mp 7826 7827 7829
* 0 6
= 7831 1
+ 48 0
+ 7694 0
= 7834 1
add0 48
law 7836
subst 7835 48 0 1515 7837
mulS 0 1
law 7839
subst 7832 7833 0 7838 7840
intro 7841
gen 7842
mp 7824 7830 7843
mp 50 7820 7844
intro 7845
= 86 25
imp 7847 5791
= 6950 8
imp 7849 5868
all 7850
spec 40 17 1515
spec 7851 5 7852
spec 7848 1 7853
= 100 1
= 7365 1
spec 14 5 7059
subst 7856 13 8 7857 1515
subst 7855 42 8 7858 7408
mp 36 7854 7859
intro 7860
gen 7861
gen 7862
gen 7863
mp 47 7846 7864
intro 7865
+ 17 127
= 7867 7272
imp 7868 37
imp 38 7869
all 7870
= 7007 7065
imp 7872 77
ind 38
subst 7652 7065 1 7069 1515
subst 1335 7007 1 7875 7293
intro 7876
mp 7873 7874 7877
= 7360 9
inj 25 8
law 7880
+ 85 6
= 7882 1
addS 5 1
law 7884
subst 7883 7272 9 7885 1515
= 1 7882
addS 17 1
law 7888
refl 7867
law 7890
subst 7887 7867 7360 7889 7891
subst 7363 7867 9 7886 7892
mp 7879 7881 7893
mp 36 1515 7894
intro 7895
intro 7896
gen 7897
mp 7871 7878 7898
gen 7899
gen 7900
mp 41 7866 7901
intro 7902
+ 85 18
= 7904 1
+ 85 17
+ 7906 5
= 7907 1
+ 7604 1
+ 17 85
+ 7910 1
+ 17 86
= 7911 7912
spec 7500 17 7501
spec 7913 1 7914
= 7907 13
spec 7376 5 7377
refl 19
law 7918
subst 7916 18 7604 7917 7919
subst 7908 7909 31 7915 7920
= 1 7907
+ 7906 1
= 7923 836
= 6945 7555
all 7925
spec 23 17 1515
spec 7926 5 7927
spec 7924 1 7928
subst 7922 19 20 7929 7919
subst 7905 19 31 7921 7930
gen 7931
gen 7932
gen 7933
mp 35 7903 7934
intro 7935
+ 17 13
+ 100 17
= 1 7938
spec 7926 1 7927
spec 7499 5 7940
refl 26
law 7942
subst 7939 26 7937 7941 7943
= 7904 86
refl 20
law 7946
subst 7945 8 13 7302 7947
subst 7905 7937 26 7944 7948
subst 7908 20 26 7949 7929
gen 7950
gen 7951
gen 7952
mp 30 7936 7953
intro 7954
+ 18 127
+ 17 7272
= 7956 7957
imp 21 7958
all 7959
+ 8 0
+ 5 7065
= 7961 7962
ind 21
+ 18 0
= 7965 1
= 18 25
= 1 7007
refl 7065
law 7969
subst 7968 7065 1 7069 7970
refl 8
law 7972
subst 7967 1 7065 7971 7973
add0 8
law 7975
subst 7966 8 7962 7974 7976
mp 7963 7964 7977
+ 7906 6
= 7979 1
s 19
s 7907
= 7982 1
s 20
s 7904
= 7985 1
+ 17 9
+ 85 731
= 7988 86
= 1 7286
subst 7990 7272 9 7885 7333
refl 7987
law 7992
subst 7989 9 7272 7991 7993
= 1 7988
addS 17 8
law 7996
subst 7995 7987 7984 7997 7993
subst 7986 7987 7957 7994 7998
= 7982 127
refl 7981
law 8001
subst 8000 19 20 1515 8002
subst 7983 7984 7957 7999 8003
addS 18 1
law 8005
subst 7980 7981 7957 8004 8006
intro 8007
gen 8008
mp 7960 7978 8009
gen 8010
gen 8011
mp 24 7955 8012
intro 8013
+ 127 5
= 7272 8015
imp 14 8016
all 8017
= 7065 2
ind 14
+ 0 5
= 1 8021
refl 2
law 8023
subst 8022 2 1 7672 8024
subst 7650 1 2 8025 7069
mp 8019 8020 8026
= 731 1
s 13
+ 6 17
= 1 8030
spec 11 1 1515
spec 10 5 8032
refl 8015
law 8034
subst 8031 8015 8029 8033 8035
= 731 127
refl 9
law 8038
subst 8037 8 13 1515 8039
subst 8028 8029 8015 8036 8040
subst 7287 9 8015 8041 7885
intro 8042
gen 8043
mp 8018 8027 8044
gen 8045
mp 16 8014 8046
intro 8047
+ 6 127
s 7272
= 8049 8050
imp 10 8051
all 8052
+ 127 0
= 8054 7066
ind 10
+ 6 0
= 8057 1
subst 7236 1 7065 7971 7261
add0 127
law 8060
subst 8058 127 7066 8059 8061
mp 8055 8056 8062
+ 110 6
= 8064 1
s 7
s 7288
= 8067 1
s 9
s 731
= 8070 127
refl 8069
law 8072
subst 8071 9 7272 7991 8073
= 8067 127
refl 8066
law 8076
subst 8075 7 9 1515 8077
subst 8068 8069 8050 8074 8078
addS 6 1
law 8080
subst 8065 8066 8050 8079 8081
intro 8082
gen 8083
mp 8053 8063 8084
gen 8085
mp 12 8048 8086
intro 8087
+ 0 127
= 8089 127
imp 3 8090
all 8091
+ 0 0
= 8093 0
ind 3
add0 0
law 8096
mp 8094 8095 8097
+ 0 6
= 8099 1
s 2
s 8021
= 8102 127
refl 8101
law 8104
subst 8103 2 1 1515 8105
addS 0 1
law 8107
subst 8100 8101 127 8106 8108
intro 8109
gen 8110
mp 8092 8098 8111
mp 4 8088 8112"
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
