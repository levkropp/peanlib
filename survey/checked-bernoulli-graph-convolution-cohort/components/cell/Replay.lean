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
v n5
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n2
s 11
+ 12 2
v n8
* 1 14
s 15
= 13 16
imp 17 7
all 18
imp 19 7
v n9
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
v n6
* 1 34
s 35
= 33 36
imp 37 7
all 38
imp 39 7
v n7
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
v n10
s 72
= 13 73
imp 74 7
all 75
imp 76 7
* 12 0
s 78
= 33 79
imp 80 7
all 81
imp 82 7
v n4
* 2 79
+ 85 31
= 84 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 83 91
imp 92 7
* 12 31
s 94
+ 95 2
s 12
* 97 0
s 98
= 96 99
imp 100 7
all 101
imp 102 7
* 2 99
+ 104 94
= 84 105
imp 106 7
all 107
imp 108 7
imp 109 7
imp 103 110
imp 111 7
imp 93 112
imp 77 113
all 114
all 115
+ 5 2
s 14
s 118
* 119 31
s 120
= 117 121
imp 122 7
all 123
imp 124 7
* 2 121
+ 126 4
= 11 127
imp 128 7
all 129
imp 130 7
imp 131 7
imp 125 132
imp 133 7
imp 134 7
imp 116 135
imp 136 7
imp 137 7
imp 71 138
imp 139 7
imp 140 7
all 141
imp 142 7
imp 143 7
all 144
imp 145 7
+ 54 2
= 147 58
imp 148 7
all 149
imp 150 7
+ 63 52
= 11 152
imp 153 7
all 154
imp 155 7
imp 156 7
imp 151 157
imp 158 7
s 84
+ 160 2
* 118 31
s 162
= 161 163
imp 164 7
all 165
imp 166 7
* 2 163
+ 168 84
= 11 169
imp 170 7
all 171
imp 172 7
imp 173 7
imp 167 174
imp 175 7
= 33 21
imp 177 7
all 178
imp 179 7
* 1 84
s 181
= 13 182
imp 183 7
all 184
imp 185 7
* 2 182
+ 187 11
= 4 188
imp 189 7
all 190
imp 191 7
imp 192 7
imp 186 193
imp 194 7
v n18
* 5 196
s 197
= 13 198
imp 199 7
all 200
imp 201 7
v n19
* 2 198
+ 204 11
= 203 205
imp 206 7
all 207
imp 208 7
imp 209 7
imp 202 210
imp 211 7
v n21
= 13 213
imp 214 7
all 215
imp 216 7
imp 217 113
all 218
all 219
s 34
+ 221 2
s 203
* 223 31
s 224
= 222 225
imp 226 7
all 227
imp 228 7
* 2 225
+ 230 34
= 11 231
imp 232 7
all 233
imp 234 7
imp 235 7
imp 229 236
imp 237 7
imp 238 7
imp 220 239
imp 240 7
imp 241 7
imp 71 242
imp 243 7
imp 244 7
all 245
imp 246 7
imp 247 7
all 248
imp 249 7
v n13
s 251
= 13 252
imp 253 7
all 254
imp 255 7
imp 256 113
all 257
all 258
v n11
s 260
s 261
* 262 31
s 263
= 117 264
imp 265 7
all 266
imp 267 7
* 2 264
+ 269 4
= 11 270
imp 271 7
all 272
imp 273 7
imp 274 7
imp 268 275
imp 276 7
imp 277 7
imp 259 278
imp 279 7
imp 280 7
imp 71 281
imp 282 7
imp 283 7
all 284
imp 285 7
imp 286 7
all 287
imp 288 7
= 11 52
= 31 52
imp 290 291
= 147 0
imp 293 7
all 294
imp 295 7
= 33 84
imp 297 7
all 298
imp 299 7
* 0 11
+ 301 2
= 302 84
imp 303 7
imp 300 304
imp 305 7
imp 306 7
all 307
imp 308 7
imp 296 309
imp 310 7
imp 292 311
imp 312 7
v n17
s 314
s 315
+ 316 2
= 317 21
imp 318 7
all 319
imp 320 7
= 2 52
imp 321 322
+ 21 2
= 324 315
imp 325 7
all 326
imp 327 7
v n12
+ 329 0
v n20
s 331
= 330 332
v n25
s 334
= 13 335
imp 336 7
all 337
imp 338 7
imp 339 113
all 340
all 341
v n23
s 343
s 344
* 345 31
s 346
= 117 347
imp 348 7
all 349
imp 350 7
* 2 347
+ 352 4
= 11 353
imp 354 7
all 355
imp 356 7
imp 357 7
imp 351 358
imp 359 7
imp 360 7
imp 342 361
imp 362 7
imp 363 7
imp 71 364
imp 365 7
imp 366 7
all 367
imp 368 7
imp 369 7
all 370
imp 371 7
= 13 314
imp 373 7
all 374
imp 375 7
imp 376 113
all 377
all 378
v n15
s 380
* 381 31
s 382
= 161 383
imp 384 7
all 385
imp 386 7
* 2 383
+ 388 84
= 11 389
imp 390 7
all 391
imp 392 7
imp 393 7
imp 387 394
imp 395 7
imp 396 7
imp 379 397
imp 398 7
imp 399 7
imp 71 400
imp 401 7
imp 402 7
all 403
imp 404 7
imp 405 7
all 406
imp 407 7
= 13 14
imp 409 7
all 410
imp 411 7
imp 412 113
all 413
all 414
* 221 31
s 416
= 3 417
imp 418 7
all 419
imp 420 7
* 2 417
+ 422 0
= 11 423
imp 424 7
all 425
imp 426 7
imp 427 7
imp 421 428
imp 429 7
imp 430 7
imp 415 431
imp 432 7
imp 433 7
imp 71 434
imp 435 7
imp 436 7
all 437
imp 438 7
imp 439 7
all 440
imp 441 7
* 51 84
= 443 11
imp 444 7
imp 442 445
imp 446 7
imp 447 7
imp 408 448
imp 449 7
imp 450 7
imp 372 451
imp 452 7
imp 453 7
imp 333 454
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
imp 465 7
all 466
imp 467 7
imp 328 468
imp 469 7
imp 323 470
imp 471 7
= 84 51
imp 473 7
imp 472 474
imp 475 7
imp 476 7
imp 313 477
imp 478 7
imp 479 7
imp 289 480
imp 481 7
imp 482 7
imp 250 483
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
imp 494 7
all 495
imp 496 7
* 2 31
= 11 498
imp 499 7
imp 497 500
imp 501 7
imp 502 7
imp 212 503
imp 504 7
imp 505 7
all 506
imp 507 7
imp 508 7
all 509
imp 510 7
+ 11 31
s 512
+ 513 2
s 1
* 515 84
s 516
= 514 517
imp 518 7
all 519
imp 520 7
* 2 517
+ 522 512
= 4 523
imp 524 7
all 525
imp 526 7
imp 527 7
imp 521 528
imp 529 7
imp 530 7
imp 511 531
imp 532 7
imp 533 7
imp 195 534
imp 535 7
imp 536 7
all 537
imp 538 7
imp 539 7
all 540
imp 541 7
imp 180 542
all 543
imp 544 7
imp 176 545
imp 546 7
imp 547 7
imp 159 548
imp 549 7
imp 550 7
all 551
imp 552 7
imp 553 7
all 554
imp 555 7
= 3 163
imp 557 7
all 558
imp 559 7
+ 168 0
= 11 561
imp 562 7
all 563
imp 564 7
imp 565 7
imp 560 566
imp 567 7
v n16
* 5 569
s 570
= 13 571
imp 572 7
all 573
imp 574 7
* 2 571
+ 576 11
= 314 577
imp 578 7
all 579
imp 580 7
imp 581 7
imp 575 582
imp 583 7
imp 584 503
imp 585 7
imp 586 7
all 587
imp 588 7
imp 589 7
all 590
imp 591 7
imp 592 531
imp 593 7
imp 594 7
imp 195 595
imp 596 7
imp 597 7
all 598
imp 599 7
imp 600 7
all 601
imp 602 7
imp 180 603
all 604
imp 605 7
imp 568 606
imp 607 7
imp 608 7
imp 159 609
imp 610 7
imp 611 7
all 612
imp 613 7
imp 614 7
all 615
imp 616 7
+ 84 31
+ 11 2
+ 0 619
= 618 620
imp 621 7
imp 617 622
imp 623 7
imp 624 7
imp 556 625
imp 626 7
imp 627 7
imp 146 628
imp 629 7
imp 630 7
all 631
imp 632 7
imp 633 7
all 634
imp 635 7
imp 636 7
all 637
imp 638 7
imp 639 7
imp 53 640
imp 641 7
imp 50 642
imp 30 643
imp 10 644
all 645
all 646
all 647
+ 31 2
= 649 11
imp 650 7
all 651
imp 652 7
= 3 160
imp 654 7
all 655
imp 656 7
imp 657 644
all 658
all 659
all 660
imp 653 661
imp 648 662
all 663
all 664
all 665
all 666
all 667
all 668
s 41
= 3 670
imp 671 7
all 672
imp 673 7
* 1 72
s 675
= 13 676
imp 677 7
all 678
imp 679 7
* 2 676
+ 681 11
= 260 682
imp 683 7
all 684
imp 685 7
imp 686 7
imp 680 687
imp 688 7
= 33 16
imp 690 7
all 691
imp 692 7
+ 22 31
= 21 694
imp 695 7
all 696
imp 697 7
imp 698 7
imp 693 699
imp 700 7
* 5 331
s 702
= 13 703
imp 704 7
all 705
imp 706 7
* 2 703
+ 708 11
= 213 709
imp 710 7
all 711
imp 712 7
imp 713 7
imp 707 714
imp 715 7
imp 716 503
imp 717 7
imp 718 7
all 719
imp 720 7
imp 721 7
all 722
imp 723 7
imp 724 531
imp 725 7
imp 726 7
imp 195 727
imp 728 7
imp 729 7
all 730
imp 731 7
imp 732 7
all 733
imp 734 7
imp 180 735
all 736
imp 737 7
imp 176 738
imp 739 7
imp 740 7
imp 159 741
imp 742 7
imp 743 7
all 744
imp 745 7
imp 746 7
all 747
imp 748 7
imp 568 545
imp 750 7
imp 751 7
imp 159 752
imp 753 7
imp 754 7
all 755
imp 756 7
imp 757 7
all 758
imp 759 7
imp 760 622
imp 761 7
imp 762 7
imp 749 763
imp 764 7
imp 765 7
imp 146 766
imp 767 7
imp 768 7
all 769
imp 770 7
imp 771 7
all 772
imp 773 7
imp 774 7
all 775
imp 776 7
imp 777 7
imp 53 778
imp 779 7
imp 701 780
imp 689 781
imp 674 782
all 783
all 784
all 785
+ 0 2
= 787 84
imp 788 7
all 789
imp 790 7
* 1 41
s 792
= 13 793
imp 794 7
all 795
imp 796 7
* 2 793
+ 798 11
= 14 799
imp 800 7
all 801
imp 802 7
imp 803 7
imp 797 804
imp 805 7
* 1 4
s 807
= 33 808
imp 809 7
all 810
imp 811 7
* 2 808
+ 813 31
= 34 814
imp 815 7
all 816
imp 817 7
imp 818 7
imp 812 819
imp 820 7
= 3 73
imp 822 7
all 823
imp 824 7
= 13 36
imp 826 7
all 827
imp 828 7
+ 42 11
= 41 830
imp 831 7
all 832
imp 833 7
imp 834 7
imp 829 835
imp 836 7
= 33 182
imp 838 7
all 839
imp 840 7
+ 187 31
= 4 842
imp 843 7
all 844
imp 845 7
imp 846 7
imp 841 847
imp 848 7
imp 176 606
imp 850 7
imp 851 7
imp 159 852
imp 853 7
imp 854 7
all 855
imp 856 7
imp 857 7
all 858
imp 859 7
v n14
* 5 861
s 862
= 13 863
imp 864 7
all 865
imp 866 7
* 2 863
+ 868 11
= 380 869
imp 870 7
all 871
imp 872 7
imp 873 7
imp 867 874
imp 875 7
imp 876 503
imp 877 7
imp 878 7
all 879
imp 880 7
imp 881 7
all 882
imp 883 7
imp 884 531
imp 885 7
imp 886 7
imp 195 887
imp 888 7
imp 889 7
all 890
imp 891 7
imp 892 7
all 893
imp 894 7
imp 180 895
all 896
imp 897 7
imp 568 898
imp 899 7
imp 900 7
imp 159 901
imp 902 7
imp 903 7
all 904
imp 905 7
imp 906 7
all 907
imp 908 7
imp 909 622
imp 910 7
imp 911 7
imp 860 912
imp 913 7
imp 914 7
imp 146 915
imp 916 7
imp 917 7
all 918
imp 919 7
imp 920 7
all 921
imp 922 7
imp 923 7
all 924
imp 925 7
imp 926 7
imp 53 927
imp 928 7
imp 849 929
imp 837 930
imp 825 931
all 932
all 933
all 934
* 670 0
s 936
= 222 937
imp 938 7
all 939
imp 940 7
* 2 937
+ 942 34
= 84 943
imp 944 7
all 945
imp 946 7
imp 947 7
imp 941 948
imp 949 7
* 670 31
s 951
= 117 952
imp 953 7
all 954
imp 955 7
* 2 952
+ 957 4
= 11 958
imp 959 7
all 960
imp 961 7
imp 962 7
imp 956 963
imp 964 7
imp 965 7
imp 950 966
imp 967 7
imp 968 7
imp 935 969
imp 970 7
imp 971 7
all 972
imp 973 7
imp 974 7
all 975
imp 976 7
imp 977 7
all 978
imp 979 7
imp 980 7
all 981
imp 982 7
imp 821 983
imp 806 984
imp 791 985
imp 786 986
all 987
all 988
all 989
all 990
all 991
all 992
all 993
all 994
imp 669 995"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n5
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n2
s 11
+ 12 2
v n8
* 1 14
s 15
= 13 16
imp 17 7
all 18
imp 19 7
v n9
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
v n6
* 1 34
s 35
= 33 36
imp 37 7
all 38
imp 39 7
v n7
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
v n10
s 72
= 13 73
imp 74 7
all 75
imp 76 7
* 12 0
s 78
= 33 79
imp 80 7
all 81
imp 82 7
v n4
* 2 79
+ 85 31
= 84 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 83 91
imp 92 7
* 12 31
s 94
+ 95 2
s 12
* 97 0
s 98
= 96 99
imp 100 7
all 101
imp 102 7
* 2 99
+ 104 94
= 84 105
imp 106 7
all 107
imp 108 7
imp 109 7
imp 103 110
imp 111 7
imp 93 112
imp 77 113
all 114
all 115
+ 5 2
s 14
s 118
* 119 31
s 120
= 117 121
imp 122 7
all 123
imp 124 7
* 2 121
+ 126 4
= 11 127
imp 128 7
all 129
imp 130 7
imp 131 7
imp 125 132
imp 133 7
imp 134 7
imp 116 135
imp 136 7
imp 137 7
imp 71 138
imp 139 7
imp 140 7
all 141
imp 142 7
imp 143 7
all 144
imp 145 7
+ 54 2
= 147 58
imp 148 7
all 149
imp 150 7
+ 63 52
= 11 152
imp 153 7
all 154
imp 155 7
imp 156 7
imp 151 157
imp 158 7
s 84
+ 160 2
* 118 31
s 162
= 161 163
imp 164 7
all 165
imp 166 7
* 2 163
+ 168 84
= 11 169
imp 170 7
all 171
imp 172 7
imp 173 7
imp 167 174
imp 175 7
= 33 21
imp 177 7
all 178
imp 179 7
* 1 84
s 181
= 13 182
imp 183 7
all 184
imp 185 7
* 2 182
+ 187 11
= 4 188
imp 189 7
all 190
imp 191 7
imp 192 7
imp 186 193
imp 194 7
v n18
* 5 196
s 197
= 13 198
imp 199 7
all 200
imp 201 7
v n19
* 2 198
+ 204 11
= 203 205
imp 206 7
all 207
imp 208 7
imp 209 7
imp 202 210
imp 211 7
v n21
= 13 213
imp 214 7
all 215
imp 216 7
imp 217 113
all 218
all 219
s 34
+ 221 2
s 203
* 223 31
s 224
= 222 225
imp 226 7
all 227
imp 228 7
* 2 225
+ 230 34
= 11 231
imp 232 7
all 233
imp 234 7
imp 235 7
imp 229 236
imp 237 7
imp 238 7
imp 220 239
imp 240 7
imp 241 7
imp 71 242
imp 243 7
imp 244 7
all 245
imp 246 7
imp 247 7
all 248
imp 249 7
v n13
s 251
= 13 252
imp 253 7
all 254
imp 255 7
imp 256 113
all 257
all 258
v n11
s 260
s 261
* 262 31
s 263
= 117 264
imp 265 7
all 266
imp 267 7
* 2 264
+ 269 4
= 11 270
imp 271 7
all 272
imp 273 7
imp 274 7
imp 268 275
imp 276 7
imp 277 7
imp 259 278
imp 279 7
imp 280 7
imp 71 281
imp 282 7
imp 283 7
all 284
imp 285 7
imp 286 7
all 287
imp 288 7
= 11 52
= 31 52
imp 290 291
= 147 0
imp 293 7
all 294
imp 295 7
= 33 84
imp 297 7
all 298
imp 299 7
* 0 11
+ 301 2
= 302 84
imp 303 7
imp 300 304
imp 305 7
imp 306 7
all 307
imp 308 7
imp 296 309
imp 310 7
imp 292 311
imp 312 7
v n17
s 314
s 315
+ 316 2
= 317 21
imp 318 7
all 319
imp 320 7
= 2 52
imp 321 322
+ 21 2
= 324 315
imp 325 7
all 326
imp 327 7
v n12
+ 329 0
v n20
s 331
= 330 332
v n25
s 334
= 13 335
imp 336 7
all 337
imp 338 7
imp 339 113
all 340
all 341
v n23
s 343
s 344
* 345 31
s 346
= 117 347
imp 348 7
all 349
imp 350 7
* 2 347
+ 352 4
= 11 353
imp 354 7
all 355
imp 356 7
imp 357 7
imp 351 358
imp 359 7
imp 360 7
imp 342 361
imp 362 7
imp 363 7
imp 71 364
imp 365 7
imp 366 7
all 367
imp 368 7
imp 369 7
all 370
imp 371 7
= 13 314
imp 373 7
all 374
imp 375 7
imp 376 113
all 377
all 378
v n15
s 380
* 381 31
s 382
= 161 383
imp 384 7
all 385
imp 386 7
* 2 383
+ 388 84
= 11 389
imp 390 7
all 391
imp 392 7
imp 393 7
imp 387 394
imp 395 7
imp 396 7
imp 379 397
imp 398 7
imp 399 7
imp 71 400
imp 401 7
imp 402 7
all 403
imp 404 7
imp 405 7
all 406
imp 407 7
= 13 14
imp 409 7
all 410
imp 411 7
imp 412 113
all 413
all 414
* 221 31
s 416
= 3 417
imp 418 7
all 419
imp 420 7
* 2 417
+ 422 0
= 11 423
imp 424 7
all 425
imp 426 7
imp 427 7
imp 421 428
imp 429 7
imp 430 7
imp 415 431
imp 432 7
imp 433 7
imp 71 434
imp 435 7
imp 436 7
all 437
imp 438 7
imp 439 7
all 440
imp 441 7
* 51 84
= 443 11
imp 444 7
imp 442 445
imp 446 7
imp 447 7
imp 408 448
imp 449 7
imp 450 7
imp 372 451
imp 452 7
imp 453 7
imp 333 454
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
imp 465 7
all 466
imp 467 7
imp 328 468
imp 469 7
imp 323 470
imp 471 7
= 84 51
imp 473 7
imp 472 474
imp 475 7
imp 476 7
imp 313 477
imp 478 7
imp 479 7
imp 289 480
imp 481 7
imp 482 7
imp 250 483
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
imp 494 7
all 495
imp 496 7
* 2 31
= 11 498
imp 499 7
imp 497 500
imp 501 7
imp 502 7
imp 212 503
imp 504 7
imp 505 7
all 506
imp 507 7
imp 508 7
all 509
imp 510 7
+ 11 31
s 512
+ 513 2
s 1
* 515 84
s 516
= 514 517
imp 518 7
all 519
imp 520 7
* 2 517
+ 522 512
= 4 523
imp 524 7
all 525
imp 526 7
imp 527 7
imp 521 528
imp 529 7
imp 530 7
imp 511 531
imp 532 7
imp 533 7
imp 195 534
imp 535 7
imp 536 7
all 537
imp 538 7
imp 539 7
all 540
imp 541 7
imp 180 542
all 543
imp 544 7
imp 176 545
imp 546 7
imp 547 7
imp 159 548
imp 549 7
imp 550 7
all 551
imp 552 7
imp 553 7
all 554
imp 555 7
= 3 163
imp 557 7
all 558
imp 559 7
+ 168 0
= 11 561
imp 562 7
all 563
imp 564 7
imp 565 7
imp 560 566
imp 567 7
v n16
* 5 569
s 570
= 13 571
imp 572 7
all 573
imp 574 7
* 2 571
+ 576 11
= 314 577
imp 578 7
all 579
imp 580 7
imp 581 7
imp 575 582
imp 583 7
imp 584 503
imp 585 7
imp 586 7
all 587
imp 588 7
imp 589 7
all 590
imp 591 7
imp 592 531
imp 593 7
imp 594 7
imp 195 595
imp 596 7
imp 597 7
all 598
imp 599 7
imp 600 7
all 601
imp 602 7
imp 180 603
all 604
imp 605 7
imp 568 606
imp 607 7
imp 608 7
imp 159 609
imp 610 7
imp 611 7
all 612
imp 613 7
imp 614 7
all 615
imp 616 7
+ 84 31
+ 11 2
+ 0 619
= 618 620
imp 621 7
imp 617 622
imp 623 7
imp 624 7
imp 556 625
imp 626 7
imp 627 7
imp 146 628
imp 629 7
imp 630 7
all 631
imp 632 7
imp 633 7
all 634
imp 635 7
imp 636 7
all 637
imp 638 7
imp 639 7
imp 53 640
imp 641 7
imp 50 642
imp 30 643
imp 10 644
all 645
all 646
all 647
+ 31 2
= 649 11
imp 650 7
all 651
imp 652 7
= 3 160
imp 654 7
all 655
imp 656 7
imp 657 644
all 658
all 659
all 660
imp 653 661
imp 648 662
all 663
all 664
all 665
all 666
all 667
all 668
imp 669 669
s 21
= 3 671
imp 672 7
all 673
imp 674 7
= 13 36
imp 676 7
all 677
imp 678 7
v n14
+ 42 11
= 680 681
imp 682 7
all 683
imp 684 7
imp 685 7
imp 679 686
imp 687 7
= 33 182
imp 689 7
all 690
imp 691 7
+ 187 31
= 4 693
imp 694 7
all 695
imp 696 7
imp 697 7
imp 692 698
imp 699 7
v n24
= 701 577
imp 702 7
all 703
imp 704 7
imp 705 7
imp 575 706
imp 707 7
imp 708 503
imp 709 7
imp 710 7
all 711
imp 712 7
imp 713 7
all 714
imp 715 7
imp 716 531
imp 717 7
imp 718 7
imp 195 719
imp 720 7
imp 721 7
all 722
imp 723 7
imp 724 7
all 725
imp 726 7
imp 180 727
all 728
imp 729 7
imp 176 730
imp 731 7
imp 732 7
imp 159 733
imp 734 7
imp 735 7
all 736
imp 737 7
imp 738 7
all 739
imp 740 7
* 5 680
s 742
= 13 743
imp 744 7
all 745
imp 746 7
* 2 743
+ 748 11
= 380 749
imp 750 7
all 751
imp 752 7
imp 753 7
imp 747 754
imp 755 7
imp 756 503
imp 757 7
imp 758 7
all 759
imp 760 7
imp 761 7
all 762
imp 763 7
imp 764 531
imp 765 7
imp 766 7
imp 195 767
imp 768 7
imp 769 7
all 770
imp 771 7
imp 772 7
all 773
imp 774 7
imp 180 775
all 776
imp 777 7
imp 568 778
imp 779 7
imp 780 7
imp 159 781
imp 782 7
imp 783 7
all 784
imp 785 7
imp 786 7
all 787
imp 788 7
imp 789 622
imp 790 7
imp 791 7
imp 741 792
imp 793 7
imp 794 7
imp 146 795
imp 796 7
imp 797 7
all 798
imp 799 7
imp 800 7
all 801
imp 802 7
imp 803 7
all 804
imp 805 7
imp 806 7
imp 53 807
imp 808 7
imp 700 809
imp 688 810
imp 675 811
all 812
all 813
all 814
* 221 0
s 816
= 117 817
imp 818 7
all 819
imp 820 7
* 2 817
+ 822 4
= 260 823
imp 824 7
all 825
imp 826 7
imp 827 7
imp 821 828
imp 829 7
= 161 417
imp 831 7
all 832
imp 833 7
+ 422 84
= 11 835
imp 836 7
all 837
imp 838 7
imp 839 7
imp 834 840
imp 841 7
imp 842 7
imp 830 843
imp 844 7
imp 845 7
imp 815 846
imp 847 7
imp 848 7
all 849
imp 850 7
imp 851 7
all 852
imp 853 7
imp 854 7
all 855
imp 856 7
= 3 73
imp 858 7
all 859
imp 860 7
= 41 681
imp 862 7
all 863
imp 864 7
imp 865 7
imp 679 866
imp 867 7
imp 176 606
imp 869 7
imp 870 7
imp 159 871
imp 872 7
imp 873 7
all 874
imp 875 7
imp 876 7
all 877
imp 878 7
imp 879 792
imp 880 7
imp 881 7
imp 146 882
imp 883 7
imp 884 7
all 885
imp 886 7
imp 887 7
all 888
imp 889 7
imp 890 7
all 891
imp 892 7
imp 893 7
imp 53 894
imp 895 7
imp 700 896
imp 868 897
imp 861 898
all 899
all 900
all 901
s 41
* 903 0
s 904
= 222 905
imp 906 7
all 907
imp 908 7
* 2 905
+ 910 34
= 84 911
imp 912 7
all 913
imp 914 7
imp 915 7
imp 909 916
imp 917 7
* 903 31
s 919
= 117 920
imp 921 7
all 922
imp 923 7
* 2 920
+ 925 4
= 11 926
imp 927 7
all 928
imp 929 7
imp 930 7
imp 924 931
imp 932 7
imp 933 7
imp 918 934
imp 935 7
imp 936 7
imp 902 937
imp 938 7
imp 939 7
all 940
imp 941 7
imp 942 7
all 943
imp 944 7
imp 945 7
all 946
imp 947 7
imp 948 7
hyp
spec 949 41 950
= 3 118
imp 952 7
all 953
imp 954 7
* 1 329
s 956
= 13 957
imp 958 7
all 959
imp 960 7
* 2 957
+ 962 11
= 251 963
imp 964 7
all 965
imp 966 7
imp 967 7
imp 961 968
imp 969 7
v n22
* 5 971
s 972
= 13 973
imp 974 7
all 975
imp 976 7
* 2 973
+ 978 11
= 343 979
imp 980 7
all 981
imp 982 7
imp 983 7
imp 977 984
imp 985 7
imp 986 503
imp 987 7
imp 988 7
all 989
imp 990 7
imp 991 7
all 992
imp 993 7
imp 994 531
imp 995 7
imp 996 7
imp 195 997
imp 998 7
imp 999 7
all 1000
imp 1001 7
imp 1002 7
all 1003
imp 1004 7
imp 180 1005
all 1006
imp 1007 7
imp 176 1008
imp 1009 7
imp 1010 7
imp 159 1011
imp 1012 7
imp 1013 7
all 1014
imp 1015 7
imp 1016 7
all 1017
imp 1018 7
imp 1019 792
imp 1020 7
imp 1021 7
imp 146 1022
imp 1023 7
imp 1024 7
all 1025
imp 1026 7
imp 1027 7
all 1028
imp 1029 7
imp 1030 7
all 1031
imp 1032 7
imp 1033 7
imp 53 1034
imp 1035 7
imp 700 1036
imp 970 1037
imp 955 1038
all 1039
all 1040
all 1041
* 5 21
s 1043
= 161 1044
imp 1045 7
all 1046
imp 1047 7
* 2 1044
+ 1049 84
= 72 1050
imp 1051 7
all 1052
imp 1053 7
imp 1054 7
imp 1048 1055
imp 1056 7
* 5 31
s 1058
= 3 1059
imp 1060 7
all 1061
imp 1062 7
* 2 1059
+ 1064 0
= 11 1065
imp 1066 7
all 1067
imp 1068 7
imp 1069 7
imp 1063 1070
imp 1071 7
imp 1072 7
imp 1057 1073
imp 1074 7
imp 1075 7
imp 1042 1076
imp 1077 7
imp 1078 7
all 1079
imp 1080 7
imp 1081 7
all 1082
imp 1083 7
spec 855 34 950
= 3 903
imp 1086 7
all 1087
imp 1088 7
* 1 260
s 1090
= 13 1091
imp 1092 7
all 1093
imp 1094 7
* 2 1091
+ 1096 11
= 329 1097
imp 1098 7
all 1099
imp 1100 7
imp 1101 7
imp 1095 1102
imp 1103 7
= 72 693
imp 1105 7
all 1106
imp 1107 7
imp 1108 7
imp 692 1109
imp 1110 7
* 5 213
s 1112
= 13 1113
imp 1114 7
all 1115
imp 1116 7
* 2 1113
+ 1118 11
= 971 1119
imp 1120 7
all 1121
imp 1122 7
imp 1123 7
imp 1117 1124
imp 1125 7
imp 1126 503
imp 1127 7
imp 1128 7
all 1129
imp 1130 7
imp 1131 7
all 1132
imp 1133 7
imp 1134 531
imp 1135 7
imp 1136 7
imp 195 1137
imp 1138 7
imp 1139 7
all 1140
imp 1141 7
imp 1142 7
all 1143
imp 1144 7
imp 180 1145
all 1146
imp 1147 7
imp 176 1148
imp 1149 7
imp 1150 7
imp 159 1151
imp 1152 7
imp 1153 7
all 1154
imp 1155 7
imp 1156 7
all 1157
imp 1158 7
= 331 749
imp 1160 7
all 1161
imp 1162 7
imp 1163 7
imp 747 1164
imp 1165 7
imp 1166 503
imp 1167 7
imp 1168 7
all 1169
imp 1170 7
imp 1171 7
all 1172
imp 1173 7
imp 1174 531
imp 1175 7
imp 1176 7
imp 195 1177
imp 1178 7
imp 1179 7
all 1180
imp 1181 7
imp 1182 7
all 1183
imp 1184 7
imp 180 1185
all 1186
imp 1187 7
imp 568 1188
imp 1189 7
imp 1190 7
imp 159 1191
imp 1192 7
imp 1193 7
all 1194
imp 1195 7
imp 1196 7
all 1197
imp 1198 7
imp 1199 622
imp 1200 7
imp 1201 7
imp 1159 1202
imp 1203 7
imp 1204 7
imp 146 1205
imp 1206 7
imp 1207 7
all 1208
imp 1209 7
imp 1210 7
all 1211
imp 1212 7
imp 1213 7
all 1214
imp 1215 7
imp 1216 7
imp 53 1217
imp 1218 7
imp 1111 1219
imp 1104 1220
imp 1089 1221
all 1222
all 1223
all 1224
* 160 14
s 1226
= 3 1227
imp 1228 7
all 1229
imp 1230 7
* 2 1227
+ 1232 0
= 21 1233
imp 1234 7
all 1235
imp 1236 7
imp 1237 7
imp 1231 1238
imp 1239 7
* 160 31
s 1241
= 13 1242
imp 1243 7
all 1244
imp 1245 7
* 2 1242
+ 1247 11
= 41 1248
imp 1249 7
all 1250
imp 1251 7
imp 1252 7
imp 1246 1253
imp 1254 7
imp 1255 7
imp 1240 1256
imp 1257 7
imp 1258 7
imp 1225 1259
imp 1260 7
imp 1261 7
all 1262
imp 1263 7
spec 1082 4 950
= 3 221
imp 1266 7
all 1267
imp 1268 7
* 1 72
s 1270
= 13 1271
imp 1272 7
all 1273
imp 1274 7
* 2 1271
+ 1276 11
= 260 1277
imp 1278 7
all 1279
imp 1280 7
imp 1281 7
imp 1275 1282
imp 1283 7
= 33 16
imp 1285 7
all 1286
imp 1287 7
+ 22 31
= 21 1289
imp 1290 7
all 1291
imp 1292 7
imp 1293 7
imp 1288 1294
imp 1295 7
* 5 331
s 1297
= 13 1298
imp 1299 7
all 1300
imp 1301 7
* 2 1298
+ 1303 11
= 213 1304
imp 1305 7
all 1306
imp 1307 7
imp 1308 7
imp 1302 1309
imp 1310 7
imp 1311 503
imp 1312 7
imp 1313 7
all 1314
imp 1315 7
imp 1316 7
all 1317
imp 1318 7
imp 1319 531
imp 1320 7
imp 1321 7
imp 195 1322
imp 1323 7
imp 1324 7
all 1325
imp 1326 7
imp 1327 7
all 1328
imp 1329 7
imp 180 1330
all 1331
imp 1332 7
imp 176 1333
imp 1334 7
imp 1335 7
imp 159 1336
imp 1337 7
imp 1338 7
all 1339
imp 1340 7
imp 1341 7
all 1342
imp 1343 7
imp 568 545
imp 1345 7
imp 1346 7
imp 159 1347
imp 1348 7
imp 1349 7
all 1350
imp 1351 7
imp 1352 7
all 1353
imp 1354 7
imp 1355 622
imp 1356 7
imp 1357 7
imp 1344 1358
imp 1359 7
imp 1360 7
imp 146 1361
imp 1362 7
imp 1363 7
all 1364
imp 1365 7
imp 1366 7
all 1367
imp 1368 7
imp 1369 7
all 1370
imp 1371 7
imp 1372 7
imp 53 1373
imp 1374 7
imp 1296 1375
imp 1284 1376
imp 1269 1377
all 1378
all 1379
all 1380
* 1 41
s 1382
= 13 1383
imp 1384 7
all 1385
imp 1386 7
* 2 1383
+ 1388 11
= 14 1389
imp 1390 7
all 1391
imp 1392 7
imp 1393 7
imp 1387 1394
imp 1395 7
* 1 4
s 1397
= 33 1398
imp 1399 7
all 1400
imp 1401 7
* 2 1398
+ 1403 31
= 34 1404
imp 1405 7
all 1406
imp 1407 7
imp 1408 7
imp 1402 1409
imp 1410 7
imp 1411 7
imp 1396 1412
imp 1413 7
imp 1414 7
imp 1381 1415
imp 1416 7
spec 1262 84 950
+ 0 2
= 1419 84
imp 1420 7
all 1421
imp 1422 7
imp 1089 1377
all 1424
all 1425
all 1426
* 1 21
s 1428
= 33 1429
imp 1430 7
all 1431
imp 1432 7
* 2 1429
+ 1434 31
= 72 1435
imp 1436 7
all 1437
imp 1438 7
imp 1439 7
imp 1433 1440
imp 1441 7
* 5 203
s 1443
= 13 1444
imp 1445 7
all 1446
imp 1447 7
* 2 1444
+ 1449 11
= 331 1450
imp 1451 7
all 1452
imp 1453 7
imp 1454 7
imp 1448 1455
imp 1456 7
imp 1457 503
imp 1458 7
imp 1459 7
all 1460
imp 1461 7
imp 1462 7
all 1463
imp 1464 7
imp 1465 531
imp 1466 7
imp 1467 7
imp 195 1468
imp 1469 7
imp 1470 7
all 1471
imp 1472 7
imp 1473 7
all 1474
imp 1475 7
imp 180 1476
all 1477
imp 1478 7
imp 568 1479
imp 1480 7
imp 1481 7
imp 159 1482
imp 1483 7
imp 1484 7
all 1485
imp 1486 7
imp 1487 7
all 1488
imp 1489 7
imp 1490 622
imp 1491 7
imp 1492 7
imp 1159 1493
imp 1494 7
imp 1495 7
imp 146 1496
imp 1497 7
imp 1498 7
all 1499
imp 1500 7
imp 1501 7
all 1502
imp 1503 7
imp 1504 7
all 1505
imp 1506 7
imp 1507 7
imp 53 1508
imp 1509 7
imp 1442 1510
imp 1104 1511
imp 955 1512
all 1513
all 1514
all 1515
= 649 4
imp 1517 7
all 1518
imp 1519 7
imp 657 1512
all 1521
all 1522
all 1523
imp 1520 1524
imp 1516 1525
= 33 1271
imp 1527 7
all 1528
imp 1529 7
+ 1276 31
= 260 1531
imp 1532 7
all 1533
imp 1534 7
imp 1535 7
imp 1530 1536
imp 1537 7
imp 568 1333
imp 1539 7
imp 1540 7
imp 159 1541
imp 1542 7
imp 1543 7
all 1544
imp 1545 7
imp 1546 7
all 1547
imp 1548 7
imp 1549 622
imp 1550 7
imp 1551 7
imp 1019 1552
imp 1553 7
imp 1554 7
imp 146 1555
imp 1556 7
imp 1557 7
all 1558
imp 1559 7
imp 1560 7
all 1561
imp 1562 7
imp 1563 7
all 1564
imp 1565 7
imp 1566 7
imp 53 1567
imp 1568 7
imp 1538 1569
imp 970 1570
imp 10 1571
all 1572
all 1573
all 1574
imp 657 1571
all 1576
all 1577
all 1578
imp 653 1579
imp 1575 1580
all 1581
* 1 251
s 1583
= 13 1584
imp 1585 7
all 1586
imp 1587 7
* 2 1584
+ 1589 11
= 680 1590
imp 1591 7
all 1592
imp 1593 7
imp 1594 7
imp 1588 1595
imp 1596 7
= 329 43
imp 1598 7
all 1599
imp 1600 7
imp 1601 7
imp 40 1602
imp 1603 7
* 5 343
s 1605
= 13 1606
imp 1607 7
all 1608
imp 1609 7
* 2 1606
+ 1611 11
= 701 1612
imp 1613 7
all 1614
imp 1615 7
imp 1616 7
imp 1610 1617
imp 1618 7
imp 1619 503
imp 1620 7
imp 1621 7
all 1622
imp 1623 7
imp 1624 7
all 1625
imp 1626 7
imp 1627 531
imp 1628 7
imp 1629 7
imp 195 1630
imp 1631 7
imp 1632 7
all 1633
imp 1634 7
imp 1635 7
all 1636
imp 1637 7
imp 180 1638
all 1639
imp 1640 7
imp 176 1641
imp 1642 7
imp 1643 7
imp 159 1644
imp 1645 7
imp 1646 7
all 1647
imp 1648 7
imp 1649 7
all 1650
imp 1651 7
= 971 577
imp 1653 7
all 1654
imp 1655 7
imp 1656 7
imp 575 1657
imp 1658 7
imp 1659 503
imp 1660 7
imp 1661 7
all 1662
imp 1663 7
imp 1664 7
all 1665
imp 1666 7
imp 1667 531
imp 1668 7
imp 1669 7
imp 195 1670
imp 1671 7
imp 1672 7
all 1673
imp 1674 7
imp 1675 7
all 1676
imp 1677 7
imp 180 1678
all 1679
imp 1680 7
imp 568 1681
imp 1682 7
imp 1683 7
imp 159 1684
imp 1685 7
imp 1686 7
all 1687
imp 1688 7
imp 1689 7
all 1690
imp 1691 7
imp 1692 622
imp 1693 7
imp 1694 7
imp 1652 1695
imp 1696 7
imp 1697 7
imp 146 1698
imp 1699 7
imp 1700 7
all 1701
imp 1702 7
imp 1703 7
all 1704
imp 1705 7
imp 1706 7
all 1707
imp 1708 7
imp 1709 7
imp 53 1710
imp 1711 7
imp 1604 1712
imp 1597 1713
imp 10 1714
all 1715
all 1716
all 1717
imp 657 1714
all 1719
all 1720
all 1721
imp 653 1722
imp 1718 1723
all 1724
all 1725
* 1 680
s 1727
= 13 1728
imp 1729 7
all 1730
imp 1731 7
* 2 1728
+ 1733 11
= 380 1734
imp 1735 7
all 1736
imp 1737 7
imp 1738 7
imp 1732 1739
imp 1740 7
* 5 701
s 1742
= 13 1743
imp 1744 7
all 1745
imp 1746 7
* 2 1743
+ 1748 11
= 334 1749
imp 1750 7
all 1751
imp 1752 7
imp 1753 7
imp 1747 1754
imp 1755 7
imp 1756 503
imp 1757 7
imp 1758 7
all 1759
imp 1760 7
imp 1761 7
all 1762
imp 1763 7
imp 1764 531
imp 1765 7
imp 1766 7
imp 195 1767
imp 1768 7
imp 1769 7
all 1770
imp 1771 7
imp 1772 7
all 1773
imp 1774 7
imp 180 1775
all 1776
imp 1777 7
imp 176 1778
imp 1779 7
imp 1780 7
imp 159 1781
imp 1782 7
imp 1783 7
all 1784
imp 1785 7
imp 1786 7
all 1787
imp 1788 7
imp 1789 625
imp 1790 7
imp 1791 7
imp 146 1792
imp 1793 7
imp 1794 7
all 1795
imp 1796 7
imp 1797 7
all 1798
imp 1799 7
imp 1800 7
all 1801
imp 1802 7
imp 1803 7
imp 53 1804
imp 1805 7
imp 50 1806
imp 1741 1807
imp 10 1808
all 1809
all 1810
all 1811
imp 657 1808
all 1813
all 1814
all 1815
imp 653 1816
imp 1812 1817
all 1818
all 1819
all 1820
= 569 23
imp 1822 7
all 1823
imp 1824 7
imp 1825 7
imp 20 1826
imp 1827 7
v n26
= 1829 205
imp 1830 7
all 1831
imp 1832 7
imp 1833 7
imp 202 1834
imp 1835 7
imp 1836 503
imp 1837 7
imp 1838 7
all 1839
imp 1840 7
imp 1841 7
all 1842
imp 1843 7
imp 1844 531
imp 1845 7
imp 1846 7
imp 195 1847
imp 1848 7
imp 1849 7
all 1850
imp 1851 7
imp 1852 7
all 1853
imp 1854 7
imp 180 1855
all 1856
imp 1857 7
imp 176 1858
imp 1859 7
imp 1860 7
imp 159 1861
imp 1862 7
imp 1863 7
all 1864
imp 1865 7
imp 1866 7
all 1867
imp 1868 7
imp 1869 625
imp 1870 7
imp 1871 7
imp 146 1872
imp 1873 7
imp 1874 7
all 1875
imp 1876 7
imp 1877 7
all 1878
imp 1879 7
imp 1880 7
all 1881
imp 1882 7
imp 1883 7
imp 53 1884
imp 1885 7
imp 50 1886
imp 1828 1887
imp 10 1888
all 1889
all 1890
all 1891
imp 657 1888
all 1893
all 1894
all 1895
imp 653 1896
imp 1892 1897
all 1898
all 1899
all 1900
all 1901
mp 669 950 950
spec 668 41 1903
spec 1902 34 1904
spec 1821 4 1905
spec 1726 84 1906
spec 1582 0 1907
spec 1526 11 1908
mp 1427 1909 950
mp 1423 1910 950
mp 1381 950 1911
mp 1396 950 950
mp 1411 1913 950
intro 1914
mp 1414 1912 1915
intro 1916
mp 1417 1418 1917
intro 1918
mp 1264 1265 1919
intro 1920
mp 1084 1085 1921
intro 1922
mp 857 951 1923
intro 1924
intro 1925
intro 1926
intro 1927
intro 1928
gen 1929
gen 1930
gen 1931
gen 1932
gen 1933
gen 1934
gen 1935
gen 1936
intro 1937
intro 1938
intro 950
mp 670 1939 1940"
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
