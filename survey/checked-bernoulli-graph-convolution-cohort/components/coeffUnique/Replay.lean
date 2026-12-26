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
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n12
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
v n6
s 72
+ 73 3
v n10
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
v n11
s 104
= 24 105
imp 106 9
all 107
imp 108 9
imp 109 68
all 110
all 111
v n5
s 113
+ 114 3
v n9
s 116
s 117
* 118 5
s 119
= 115 120
imp 121 9
all 122
imp 123 9
* 3 120
+ 125 113
= 13 126
imp 127 9
all 128
imp 129 9
imp 130 9
imp 124 131
imp 132 9
imp 133 9
imp 112 134
imp 135 9
imp 136 9
imp 22 137
imp 138 9
imp 139 9
all 140
imp 141 9
imp 142 9
all 143
imp 144 9
= 13 0
= 5 0
imp 146 147
+ 1 3
= 149 32
imp 150 9
all 151
imp 152 9
= 31 39
imp 154 9
all 155
imp 156 9
* 32 13
+ 158 3
= 159 39
imp 160 9
imp 157 161
imp 162 9
imp 163 9
all 164
imp 165 9
imp 153 166
imp 167 9
imp 148 168
imp 169 9
v n8
s 171
s 172
+ 173 3
v n7
= 174 175
imp 176 9
all 177
imp 178 9
= 3 0
imp 179 180
+ 175 3
= 182 172
imp 183 9
all 184
imp 185 9
+ 75 32
= 187 105
v n16
s 189
= 24 190
imp 191 9
all 192
imp 193 9
imp 194 68
all 195
all 196
v n14
s 198
s 199
* 200 5
s 201
= 115 202
imp 203 9
all 204
imp 205 9
* 3 202
+ 207 113
= 13 208
imp 209 9
all 210
imp 211 9
imp 212 9
imp 206 213
imp 214 9
imp 215 9
imp 197 216
imp 217 9
imp 218 9
imp 22 219
imp 220 9
imp 221 9
all 222
imp 223 9
imp 224 9
all 225
imp 226 9
v n15
= 24 228
imp 229 9
all 230
imp 231 9
imp 232 68
all 233
all 234
s 39
+ 236 3
v n13
s 238
* 239 5
s 240
= 237 241
imp 242 9
all 243
imp 244 9
* 3 241
+ 246 39
= 13 247
imp 248 9
all 249
imp 250 9
imp 251 9
imp 245 252
imp 253 9
imp 254 9
imp 235 255
imp 256 9
imp 257 9
imp 22 258
imp 259 9
imp 260 9
all 261
imp 262 9
imp 263 9
all 264
imp 265 9
= 24 171
imp 267 9
all 268
imp 269 9
imp 270 68
all 271
all 272
s 32
+ 274 3
* 73 5
s 276
= 275 277
imp 278 9
all 279
imp 280 9
* 3 277
+ 282 32
= 13 283
imp 284 9
all 285
imp 286 9
imp 287 9
imp 281 288
imp 289 9
imp 290 9
imp 273 291
imp 292 9
imp 293 9
imp 22 294
imp 295 9
imp 296 9
all 297
imp 298 9
imp 299 9
all 300
imp 301 9
* 5 3
* 303 39
= 304 13
imp 305 9
imp 302 306
imp 307 9
imp 308 9
imp 266 309
imp 310 9
imp 311 9
imp 227 312
imp 313 9
imp 314 9
imp 188 315
imp 316 9
imp 317 9
all 318
imp 319 9
imp 320 9
all 321
imp 322 9
imp 323 9
all 324
imp 325 9
imp 326 9
all 327
imp 328 9
imp 186 329
imp 330 9
imp 181 331
imp 332 9
= 113 303
imp 334 9
imp 333 335
imp 336 9
imp 337 9
imp 170 338
imp 339 9
imp 340 9
imp 145 341
imp 342 9
imp 343 9
imp 103 344
imp 345 9
imp 346 9
all 347
imp 348 9
imp 349 9
all 350
imp 351 9
imp 352 9
all 353
imp 354 9
imp 355 9
all 356
imp 357 9
= 39 303
imp 359 9
imp 333 360
imp 361 9
imp 362 9
imp 170 363
imp 364 9
imp 365 9
imp 145 366
imp 367 9
imp 368 9
imp 103 369
imp 370 9
imp 371 9
all 372
imp 373 9
imp 374 9
all 375
imp 376 9
imp 377 9
all 378
imp 379 9
imp 380 9
all 381
imp 382 9
= 5 3
imp 383 384
imp 358 385
all 386
all 387
all 388
all 389"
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
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
= 7 17
imp 238 89
all 239
imp 240 89
imp 200 241
all 242
all 243
s 127
+ 245 1
v n5
s 247
= 246 248
imp 249 89
all 250
imp 251 89
* 245 5
+ 253 112
= 254 247
* 245 1
+ 256 17
= 257 247
imp 258 204
imp 255 259
imp 252 260
all 261
all 262
all 263
all 264
all 265
all 266
s 112
+ 268 1
= 269 247
imp 270 89
all 271
imp 272 89
* 127 112
+ 274 17
= 275 247
imp 276 89
imp 273 277
imp 278 89
= 7 247
imp 280 89
all 281
imp 282 89
* 127 5
+ 284 1
= 285 247
imp 286 89
imp 283 287
imp 288 89
= 112 5
= 17 1
imp 291 89
imp 290 292
imp 293 89
imp 289 294
imp 279 295
all 296
all 297
all 298
all 299
all 300
all 301
= 17 0
= 5 0
imp 303 304
= 231 112
imp 306 89
all 307
imp 308 89
= 7 127
imp 310 89
all 311
imp 312 89
* 112 17
+ 314 1
= 315 127
imp 316 89
imp 313 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 309 322
imp 323 89
imp 305 324
imp 325 89
imp 303 191
+ 148 1
= 328 127
imp 329 89
imp 313 330
imp 331 89
imp 332 89
all 333
imp 334 89
imp 309 335
imp 336 89
imp 327 337
imp 338 89
imp 339 104
imp 326 340
all 341
all 342
all 343
all 344
= 169 268
imp 346 89
all 347
imp 348 89
* 268 1
+ 350 17
= 351 127
imp 352 89
all 353
imp 354 89
imp 355 89
imp 349 356
imp 357 89
= 7 268
imp 359 89
all 360
imp 361 89
+ 350 5
= 363 127
imp 364 89
all 365
imp 366 89
imp 367 89
imp 362 368
imp 369 89
imp 370 104
imp 358 371
all 372
all 373
all 374
all 375
* 168 112
s 377
= 7 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 5
= 127 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
* 378 1
+ 392 5
= 393 127
imp 394 89
all 395
imp 396 89
imp 397 89
imp 382 398
imp 399 89
imp 391 400
all 401
all 402
all 403
all 404
* 268 127
s 406
= 169 407
imp 408 89
all 409
imp 410 89
* 1 407
+ 412 17
= 247 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 411 418
imp 419 89
= 7 407
imp 421 89
all 422
imp 423 89
+ 412 5
= 247 425
imp 426 89
all 427
imp 428 89
imp 429 89
imp 424 430
imp 431 89
imp 432 104
imp 420 433
all 434
all 435
all 436
all 437
all 438
s 51
+ 440 1
* 51 5
s 442
= 441 443
imp 444 89
all 445
imp 446 89
* 1 443
+ 448 51
= 17 449
imp 450 89
all 451
imp 452 89
imp 453 89
imp 447 454
imp 455 89
= 169 0
imp 457 89
all 458
imp 459 89
* 168 5
s 461
+ 462 1
s 168
* 464 112
s 465
= 463 466
imp 467 89
all 468
imp 469 89
* 1 466
+ 471 461
= 127 472
imp 473 89
all 474
imp 475 89
imp 476 89
imp 470 477
imp 478 89
imp 391 479
imp 460 480
all 481
all 482
= 269 443
imp 484 89
all 485
imp 486 89
+ 448 112
= 17 488
imp 489 89
all 490
imp 491 89
imp 492 89
imp 487 493
imp 494 89
imp 495 89
imp 483 496
imp 497 89
imp 498 89
imp 456 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
= 1 51
imp 507 508
all 509
= 231 6
imp 511 89
all 512
imp 513 89
all 514
= 363 17
imp 516 89
all 517
imp 518 89
imp 519 89
imp 362 520
imp 521 89
imp 522 89
all 523
imp 524 89
all 525
all 526
imp 400 391
all 528
all 529
all 530
all 531
imp 391 89
all 533
imp 534 89
all 535
all 536
all 537
v n6
s 539
= 169 540
imp 541 89
all 542
imp 543 89
imp 544 480
all 545
all 546
s 245
* 548 5
s 549
= 269 550
imp 551 89
all 552
imp 553 89
* 1 550
+ 555 112
= 17 556
imp 557 89
all 558
imp 559 89
imp 560 89
imp 554 561
imp 562 89
imp 563 89
imp 547 564
imp 565 89
imp 566 89
imp 456 567
imp 568 89
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
v n7
= 169 576
imp 577 89
all 578
imp 579 89
imp 580 480
all 581
all 582
* 248 5
s 584
= 269 585
imp 586 89
all 587
imp 588 89
* 1 585
+ 590 112
= 17 591
imp 592 89
all 593
imp 594 89
imp 595 89
imp 589 596
imp 597 89
imp 598 89
imp 583 599
imp 600 89
imp 601 89
imp 456 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
* 168 1
= 5 611
imp 612 89
imp 610 613
imp 614 89
imp 615 89
all 616
imp 617 89
imp 575 618
all 619
all 620
= 246 585
imp 622 89
all 623
imp 624 89
+ 590 127
= 17 626
imp 627 89
all 628
imp 629 89
imp 630 89
imp 625 631
imp 632 89
imp 633 89
imp 583 634
imp 635 89
imp 636 89
imp 456 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 642 89
all 643
imp 644 89
imp 610 104
imp 645 646
all 647
all 648
all 649
imp 186 89
imp 651 204
all 652
all 653
imp 456 89
imp 483 655
imp 656 89
imp 657 89
imp 456 658
imp 659 89
imp 660 89
all 661
imp 662 89
imp 663 89
all 664
imp 665 89
= 231 17
imp 667 89
all 668
imp 669 89
= 231 69
imp 671 89
all 672
imp 673 89
imp 235 674
imp 670 675
all 676
all 677
* 112 1
= 679 17
imp 680 89
all 681
imp 682 89
= 679 69
imp 684 89
all 685
imp 686 89
imp 683 687
all 688
all 689
all 690
imp 173 108
all 692
all 693
= 25 69
imp 695 89
all 696
imp 697 89
imp 235 698
all 699
all 700
= 8 112
imp 702 89
all 703
imp 704 89
= 59 17
imp 706 89
all 707
imp 708 89
imp 705 709
imp 235 710
all 711
imp 121 89
imp 712 713
imp 714 89
imp 715 89
imp 235 716
imp 717 89
imp 718 89
all 719
imp 720 89
all 721
all 722
* 5 5
* 5 724
s 725
= 58 726
imp 727 89
all 728
imp 729 89
imp 235 730
all 731
* 314 59
* 148 70
= 733 734
all 735
all 736
all 737
all 738
= 231 127
imp 740 89
all 741
imp 742 89
= 8 127
imp 744 89
all 745
imp 746 89
= 59 247
imp 748 89
all 749
imp 750 89
imp 747 751
imp 235 752
all 753
= 25 112
imp 755 89
all 756
imp 757 89
* 168 247
s 759
* 760 5
* 268 247
s 762
* 763 1
s 764
= 761 765
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
imp 241 772
imp 758 773
imp 754 774
imp 743 775
all 776
all 777
all 778
all 779
s 70
* 5 781
+ 782 1
* 17 783
s 784
s 69
* 786 781
= 785 787
all 788
all 789
all 790
= 59 112
imp 792 89
all 793
imp 794 89
imp 204 795
imp 235 796
all 797
= 7 112
imp 799 89
all 800
imp 801 89
* 6 127
s 803
* 804 1
* 407 17
s 806
= 805 807
imp 808 89
all 809
imp 810 89
imp 802 811
all 812
imp 813 89
all 814
imp 815 89
imp 798 816
imp 670 817
all 818
all 819
s 350
+ 314 5
* 821 822
+ 17 823
* 1 822
+ 825 17
* 826 268
+ 827 5
= 824 828
all 829
all 830
all 831
all 832
* 407 1
= 834 5
imp 835 89
all 836
imp 837 89
+ 247 5
= 839 413
imp 840 89
all 841
imp 842 89
imp 843 89
imp 411 844
imp 845 89
imp 838 846
imp 420 847
all 848
all 849
all 850
all 851
all 852
= 59 127
imp 854 89
all 855
imp 856 89
imp 705 857
imp 235 858
all 859
= 5 413
imp 861 89
all 862
imp 863 89
imp 864 89
imp 411 865
imp 866 89
= 169 247
imp 868 89
all 869
imp 870 89
* 168 539
s 872
= 7 873
imp 874 89
all 875
imp 876 89
* 1 873
+ 878 5
= 576 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 877 884
imp 885 89
= 112 879
imp 887 89
all 888
imp 889 89
imp 890 89
imp 877 891
imp 892 89
imp 886 893
imp 871 894
all 895
all 896
imp 897 89
imp 867 898
imp 899 89
imp 900 89
all 901
imp 902 89
imp 705 903
imp 860 904
imp 309 905
all 906
all 907
all 908
all 909
imp 391 747
all 911
all 912
all 913
all 914
= 128 5
imp 916 89
all 917
imp 918 89
* 168 127
s 920
= 7 921
imp 922 89
all 923
imp 924 89
* 1 921
+ 926 5
= 112 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
imp 886 934
imp 871 935
all 936
all 937
imp 938 89
all 939
imp 940 89
imp 919 941
imp 712 942
imp 235 943
all 944
all 945
all 946
all 947
s 253
= 269 949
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
= 169 539
imp 963 89
all 964
imp 965 89
* 168 576
s 967
= 7 968
imp 969 89
all 970
imp 971 89
v n8
* 1 968
+ 974 5
= 973 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 972 980
imp 981 89
imp 982 391
imp 966 983
all 984
all 985
imp 986 89
imp 962 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
all 995
all 996
all 997
all 998
* 168 973
s 1000
= 7 1001
imp 1002 89
all 1003
imp 1004 89
v n9
* 1 1001
+ 1007 5
= 1006 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1005 1013
imp 1014 89
imp 1015 886
imp 871 1016
all 1017
all 1018
= 169 112
imp 1020 89
all 1021
imp 1022 89
= 247 927
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 925 1028
imp 1029 89
imp 1030 886
imp 1023 1031
imp 1019 1032
all 1033
all 1034
all 1035
all 1036
all 1037
all 1038
all 1039
imp 966 480
all 1041
all 1042
imp 962 89
imp 1043 1044
imp 1045 89
imp 1046 89
imp 456 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
* 245 112
s 1056
+ 1057 1
= 1058 550
imp 1059 89
all 1060
imp 1061 89
+ 555 1056
= 17 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1062 1068
imp 1069 89
imp 1070 89
imp 547 1071
imp 1072 89
imp 1073 89
imp 456 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1055 1082
all 1083
all 1084
imp 1055 89
all 1086
imp 1087 89
all 1088
imp 1055 235
all 1090
all 1091
s 576
+ 1093 1
= 1094 539
imp 1095 89
all 1096
imp 1097 89
= 127 0
imp 1098 1099
+ 539 1
= 1101 576
imp 1102 89
all 1103
imp 1104 89
+ 1006 112
v n10
= 1106 1107
v n15
= 169 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 480
all 1114
all 1115
+ 248 1
v n13
s 1118
* 1119 5
s 1120
= 1117 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 247
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1116 1135
imp 1136 89
imp 1137 89
imp 456 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
v n14
= 169 1147
imp 1148 89
all 1149
imp 1150 89
imp 1151 480
all 1152
all 1153
v n12
s 1155
* 1156 5
s 1157
= 246 1158
imp 1159 89
all 1160
imp 1161 89
* 1 1158
+ 1163 127
= 17 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1162 1169
imp 1170 89
imp 1171 89
imp 1154 1172
imp 1173 89
imp 1174 89
imp 456 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
= 169 973
imp 1184 89
all 1185
imp 1186 89
imp 1187 480
all 1188
all 1189
* 540 5
s 1191
= 269 1192
imp 1193 89
all 1194
imp 1195 89
* 1 1192
+ 1197 112
= 17 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
imp 1196 1203
imp 1204 89
imp 1205 89
imp 1190 1206
imp 1207 89
imp 1208 89
imp 456 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
* 59 973
= 1218 17
imp 1219 89
imp 1217 1220
imp 1221 89
imp 1222 89
imp 1183 1223
imp 1224 89
imp 1225 89
imp 1146 1226
imp 1227 89
imp 1228 89
imp 1108 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1105 1243
imp 1244 89
imp 1100 1245
imp 1246 89
+ 247 112
= 1248 539
v n11
= 169 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 480
all 1255
all 1256
s 1006
* 1258 5
s 1259
= 1117 1260
imp 1261 89
all 1262
imp 1263 89
* 1 1260
+ 1265 247
= 17 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
imp 1264 1271
imp 1272 89
imp 1273 89
imp 1257 1274
imp 1275 89
imp 1276 89
imp 456 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
= 169 1107
imp 1286 89
all 1287
imp 1288 89
imp 1289 480
all 1290
all 1291
s 973
* 1293 5
s 1294
= 246 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 127
= 17 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
imp 1308 89
imp 1292 1309
imp 1310 89
imp 1311 89
imp 456 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
* 59 127
= 1321 17
imp 1217 1322
imp 1320 1323
imp 1285 1324
imp 1249 1325
imp 1247 1326
all 1327
all 1328
all 1329
all 1330
all 1331
all 1332
all 1333
= 269 17
imp 1335 89
all 1336
imp 1337 89
imp 1338 191
imp 1322 89
imp 1217 1340
imp 1341 89
imp 1342 89
imp 1320 1343
imp 1344 89
imp 1345 89
imp 1285 1346
imp 1347 89
imp 1348 89
imp 1249 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 758 1363
imp 1364 89
imp 1339 1365
imp 1366 89
imp 1367 191
imp 1338 1368
all 1369
all 1370
all 1371
= 246 112
imp 1373 89
all 1374
imp 1375 89
imp 1376 304
= 113 127
imp 1378 89
all 1379
imp 1380 89
+ 539 112
= 1382 576
= 169 1155
imp 1384 89
all 1385
imp 1386 89
imp 1387 480
all 1388
all 1389
s 1107
* 1391 5
s 1392
= 1117 1393
imp 1394 89
all 1395
imp 1396 89
* 1 1393
+ 1398 247
= 17 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
imp 1406 89
imp 1390 1407
imp 1408 89
imp 1409 89
imp 456 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
= 246 1260
imp 1419 89
all 1420
imp 1421 89
+ 1265 127
= 17 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1422 1428
imp 1429 89
imp 1430 89
imp 1257 1431
imp 1432 89
imp 1433 89
imp 456 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
* 59 247
= 1443 17
imp 1444 89
imp 1217 1445
imp 1446 89
imp 1447 89
imp 1442 1448
imp 1449 89
imp 1450 89
imp 1418 1451
imp 1452 89
imp 1453 89
imp 1383 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1381 1468
imp 1469 89
imp 1377 1470
imp 1471 89
imp 1376 191
imp 1442 1343
imp 1474 89
imp 1475 89
imp 1418 1476
imp 1477 89
imp 1478 89
imp 1383 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1381 1493
imp 1494 89
imp 1473 1495
imp 1496 89
imp 1497 104
imp 1472 1498
all 1499
all 1500
all 1501
all 1502
+ 540 1
= 1504 1393
imp 1505 89
all 1506
imp 1507 89
+ 1398 539
= 17 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 1516 89
imp 1390 1517
imp 1518 89
imp 1519 89
imp 456 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
s 1250
= 169 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 480
all 1534
all 1535
s 1258
* 1537 5
s 1538
= 1117 1539
imp 1540 89
all 1541
imp 1542 89
* 1 1539
+ 1544 247
= 17 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1543 1550
imp 1551 89
imp 1552 89
imp 1536 1553
imp 1554 89
imp 1555 89
imp 456 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
s 1293
+ 1565 1
= 1566 576
imp 1567 89
all 1568
imp 1569 89
imp 1570 191
+ 576 1
= 1572 1293
imp 1573 89
all 1574
imp 1575 89
+ 1107 112
= 1577 1529
v n16
s 1579
= 169 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 480
all 1585
all 1586
s 1147
s 1588
* 1589 5
s 1590
= 1117 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 247
= 17 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
imp 1604 89
imp 1587 1605
imp 1606 89
imp 1607 89
imp 456 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
= 246 1121
imp 1617 89
all 1618
imp 1619 89
+ 1126 127
= 17 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1620 1626
imp 1627 89
imp 1628 89
imp 1116 1629
imp 1630 89
imp 1631 89
imp 456 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 1343
imp 1641 89
imp 1642 89
imp 1616 1643
imp 1644 89
imp 1645 89
imp 1578 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1576 1660
imp 1661 89
imp 1571 1662
imp 1663 89
= 247 59
imp 1665 89
imp 1664 1666
imp 1667 89
imp 1668 89
imp 326 1669
imp 1670 89
imp 1671 89
imp 1564 1672
imp 1673 89
imp 1674 89
imp 1528 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
hyp
= 112 17
= 127 112
= 247 127
= 169 1579
imp 1693 89
all 1694
imp 1695 89
imp 1696 480
all 1697
all 1698
* 1588 5
s 1700
= 1504 1701
imp 1702 89
all 1703
imp 1704 89
* 1 1701
+ 1706 539
= 17 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1705 1712
imp 1713 89
imp 1714 89
imp 1699 1715
imp 1716 89
imp 1717 89
imp 456 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
s 1109
= 169 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 480
all 1732
all 1733
s 1119
* 1735 5
s 1736
= 1117 1737
imp 1738 89
all 1739
imp 1740 89
* 1 1737
+ 1742 247
= 17 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1741 1748
imp 1749 89
imp 1750 89
imp 1734 1751
imp 1752 89
imp 1753 89
imp 456 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
s 1156
+ 1763 1
= 1764 1250
imp 1765 89
all 1766
imp 1767 89
imp 1768 191
+ 1250 1
= 1770 1156
imp 1771 89
all 1772
imp 1773 89
+ 1147 112
= 1775 1727
v n20
s 1777
= 169 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 480
all 1783
all 1784
v n18
s 1786
s 1787
* 1788 5
s 1789
= 1117 1790
imp 1791 89
all 1792
imp 1793 89
* 1 1790
+ 1795 247
= 17 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1794 1801
imp 1802 89
imp 1803 89
imp 1785 1804
imp 1805 89
imp 1806 89
imp 456 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
v n19
= 169 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 480
all 1821
all 1822
v n17
s 1824
* 1825 5
s 1826
= 246 1827
imp 1828 89
all 1829
imp 1830 89
* 1 1827
+ 1832 127
= 17 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1831 1838
imp 1839 89
imp 1840 89
imp 1823 1841
imp 1842 89
imp 1843 89
imp 456 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 1343
imp 1853 89
imp 1854 89
imp 1815 1855
imp 1856 89
imp 1857 89
imp 1776 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1774 1872
imp 1873 89
imp 1769 1874
imp 1875 89
= 973 59
imp 1877 89
imp 1876 1878
imp 1879 89
imp 1880 89
imp 326 1881
imp 1882 89
imp 1883 89
imp 1762 1884
imp 1885 89
imp 1886 89
imp 1726 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
= 539 247
= 576 539
= 973 576
= 1006 973
= 1107 1
* 247 127
* 539 247
= 1907 1
= 1 1006
refl 973
law 1910
subst 1909 973 59 1689 1911
* 1 247
= 1913 69
= 1 539
= 539 0
imp 1916 304
= 231 576
imp 1918 89
all 1919
imp 1920 89
= 7 973
imp 1922 89
all 1923
imp 1924 89
* 576 17
+ 1926 1
= 1927 973
imp 1928 89
imp 1925 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1921 1934
imp 1935 89
imp 1917 1936
imp 1937 89
= 247 0
imp 1916 1939
* 576 539
+ 1941 1
= 1942 973
imp 1943 89
imp 1925 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1921 1949
imp 1950 89
imp 1940 1951
imp 1952 89
= 576 0
imp 1954 1916
= 231 973
imp 1956 89
all 1957
imp 1958 89
= 7 1006
imp 1960 89
all 1961
imp 1962 89
* 973 576
+ 1964 1
= 1965 1006
imp 1966 89
imp 1963 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1959 1972
imp 1973 89
imp 1955 1974
imp 1975 89
imp 1954 191
* 973 5
+ 1978 1
= 1979 1006
imp 1980 89
imp 1963 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1959 1986
imp 1987 89
imp 1977 1988
imp 1989 89
= 539 1
imp 1990 1991
imp 1976 1992
= 973 0
imp 1994 304
= 231 1006
imp 1996 89
all 1997
imp 1998 89
= 7 1107
imp 2000 89
all 2001
imp 2002 89
* 1006 17
+ 2004 1
= 2005 1107
imp 2006 89
imp 2003 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 1999 2012
imp 2013 89
imp 1995 2014
imp 2015 89
imp 1994 191
* 1006 5
+ 2018 1
= 2019 1107
imp 2020 89
imp 2003 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 1999 2026
imp 2027 89
imp 2017 2028
imp 2029 89
imp 2030 104
imp 2016 2031
all 2032
= 315 1250
imp 2034 89
imp 313 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 309 2040
imp 2041 89
imp 305 2042
imp 2043 89
= 328 1250
imp 2045 89
imp 313 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 309 2051
imp 2052 89
imp 327 2053
imp 2054 89
imp 2055 104
imp 2044 2056
all 2057
all 2058
spec 344 576 1689
spec 2059 539 2060
spec 2033 247 2061
spec 1993 5 2062
mp 1953 2063 1689
imp 191 303
* 5 112
+ 2066 1
= 2067 1006
imp 2068 89
imp 241 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 235 2074
imp 2075 89
imp 2065 2076
imp 2077 89
= 1 576
+ 1258 1
= 2080 1737
imp 2081 89
all 2082
imp 2083 89
+ 1742 1006
= 17 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 2092 89
imp 1734 2093
imp 2094 89
imp 2095 89
imp 456 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
+ 1391 1
= 2105 1591
imp 2106 89
all 2107
imp 2108 89
+ 1596 1107
= 17 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2109 2115
imp 2116 89
imp 2117 89
imp 1587 2118
imp 2119 89
imp 2120 89
imp 456 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
= 269 1591
imp 2130 89
all 2131
imp 2132 89
+ 1596 112
= 17 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2133 2139
imp 2140 89
imp 2141 89
imp 1587 2142
imp 2143 89
imp 2144 89
imp 456 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
= 576 1
imp 2153 2154
imp 2129 2155
= 169 1825
imp 2157 89
all 2158
imp 2159 89
imp 2160 480
all 2161
all 2162
s 1727
* 2164 5
s 2165
= 246 2166
imp 2167 89
all 2168
imp 2169 89
* 1 2166
+ 2171 127
= 17 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2170 2177
imp 2178 89
imp 2179 89
imp 2163 2180
imp 2181 89
imp 2182 89
imp 456 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
= 269 2166
imp 2192 89
all 2193
imp 2194 89
+ 2171 112
= 17 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2195 2201
imp 2202 89
imp 2203 89
imp 2163 2204
imp 2205 89
imp 2206 89
imp 456 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 104
imp 2191 2216
all 2217
spec 649 1391 1689
spec 2218 539 2219
spec 2156 17 2220
mp 2104 2221 1689
mp 1762 2222 1689
refl 539
law 2224
subst 2079 539 17 2223 2225
= 112 0
imp 2227 303
+ 274 1
= 2229 5
imp 2230 89
imp 283 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 743 2236
imp 2237 89
imp 2228 2238
imp 2239 89
= 1 973
= 2105 1701
imp 2242 89
all 2243
imp 2244 89
+ 1706 1107
= 17 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2245 2251
imp 2252 89
imp 2253 89
imp 1699 2254
imp 2255 89
imp 2256 89
imp 456 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
= 169 1824
imp 2266 89
all 2267
imp 2268 89
imp 2269 480
all 2270
all 2271
+ 1529 1
* 1727 5
s 2274
= 2273 2275
imp 2276 89
all 2277
imp 2278 89
* 1 2275
+ 2280 1250
= 17 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2279 2286
imp 2287 89
imp 2288 89
imp 2272 2289
imp 2290 89
imp 2291 89
imp 456 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
= 269 2275
imp 2301 89
all 2302
imp 2303 89
+ 2280 112
= 17 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2304 2310
imp 2311 89
imp 2312 89
imp 2272 2313
imp 2314 89
imp 2315 89
imp 456 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
= 973 1
imp 2324 2325
imp 2300 2326
= 169 1786
imp 2328 89
all 2329
imp 2330 89
imp 2331 480
all 2332
all 2333
* 1580 5
s 2335
= 246 2336
imp 2337 89
all 2338
imp 2339 89
* 1 2336
+ 2341 127
= 17 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2340 2347
imp 2348 89
imp 2349 89
imp 2334 2350
imp 2351 89
imp 2352 89
imp 456 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
= 269 2336
imp 2362 89
all 2363
imp 2364 89
+ 2341 112
= 17 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2365 2371
imp 2372 89
imp 2373 89
imp 2334 2374
imp 2375 89
imp 2376 89
imp 456 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 104
imp 2361 2386
all 2387
spec 649 1250 1689
spec 2388 576 2389
spec 2327 112 2390
mp 2265 2391 1689
mp 1726 2392 1689
refl 576
law 2394
subst 2241 576 112 2393 2395
subst 2240 112 576 2396 1689
subst 2078 17 539 2226 2397
mp 1938 2064 2398
refl 247
law 2400
subst 1915 247 5 2399 2401
= 70 69
= 1 247
imp 1768 1099
imp 1852 1223
imp 2406 89
imp 2407 89
imp 1815 2408
imp 2409 89
imp 2410 89
imp 1776 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 1774 2425
imp 2426 89
imp 2405 2427
imp 2428 89
+ 1735 1
= 2430 1155
imp 2431 89
all 2432
imp 2433 89
imp 2434 1939
+ 1155 1
= 2436 1119
imp 2437 89
all 2438
imp 2439 89
+ 1109 112
= 2441 1580
v n21
s 2443
= 169 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 480
all 2449
all 2450
s 1816
s 2452
* 2453 5
s 2454
= 1117 2455
imp 2456 89
all 2457
imp 2458 89
* 1 2455
+ 2460 247
= 17 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2459 2466
imp 2467 89
imp 2468 89
imp 2451 2469
imp 2470 89
imp 2471 89
imp 456 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
= 169 1777
imp 2481 89
all 2482
imp 2483 89
imp 2484 480
all 2485
all 2486
* 1787 5
s 2488
= 246 2489
imp 2490 89
all 2491
imp 2492 89
* 1 2489
+ 2494 127
= 17 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2493 2500
imp 2501 89
imp 2502 89
imp 2487 2503
imp 2504 89
imp 2505 89
imp 456 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
* 59 1006
= 2515 17
imp 2516 89
imp 1217 2517
imp 2518 89
imp 2519 89
imp 2514 2520
imp 2521 89
imp 2522 89
imp 2480 2523
imp 2524 89
imp 2525 89
imp 2442 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2440 2540
imp 2541 89
imp 2435 2542
imp 2543 89
imp 2434 191
imp 2514 1343
imp 2546 89
imp 2547 89
imp 2480 2548
imp 2549 89
imp 2550 89
imp 2442 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2440 2565
imp 2566 89
imp 2545 2567
imp 2568 89
= 247 1
imp 2569 2570
imp 2544 2571
+ 1589 1
= 2573 1118
imp 2574 89
all 2575
imp 2576 89
imp 2577 304
+ 1118 1
= 2579 1588
imp 2580 89
all 2581
imp 2582 89
+ 1579 112
= 2584 1825
v n22
s 2586
= 169 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 480
all 2592
all 2593
s 1778
* 2595 5
s 2596
= 1117 2597
imp 2598 89
all 2599
imp 2600 89
* 1 2597
+ 2602 247
= 17 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2601 2608
imp 2609 89
imp 2610 89
imp 2594 2611
imp 2612 89
imp 2613 89
imp 456 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
= 169 2443
imp 2623 89
all 2624
imp 2625 89
imp 2626 480
all 2627
all 2628
* 2452 5
s 2630
= 246 2631
imp 2632 89
all 2633
imp 2634 89
* 1 2631
+ 2636 127
= 17 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2635 2642
imp 2643 89
imp 2644 89
imp 2629 2645
imp 2646 89
imp 2647 89
imp 456 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 1448
imp 2657 89
imp 2658 89
imp 2622 2659
imp 2660 89
imp 2661 89
imp 2585 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2583 2676
imp 2677 89
imp 2578 2678
imp 2679 89
imp 2577 191
imp 2656 1343
imp 2682 89
imp 2683 89
imp 2622 2684
imp 2685 89
imp 2686 89
imp 2585 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2583 2701
imp 2702 89
imp 2681 2703
imp 2704 89
imp 2705 104
imp 2680 2706
all 2707
+ 2164 1
= 2709 112
imp 2710 89
all 2711
imp 2712 89
imp 2713 304
= 113 1727
imp 2715 89
all 2716
imp 2717 89
= 1382 1787
v n23
s 2720
= 169 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 480
all 2726
all 2727
s 2444
* 2729 5
s 2730
= 1117 2731
imp 2732 89
all 2733
imp 2734 89
* 1 2731
+ 2736 247
= 17 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2735 2742
imp 2743 89
imp 2744 89
imp 2728 2745
imp 2746 89
imp 2747 89
imp 456 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 1451
imp 2757 89
imp 2758 89
imp 2719 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2718 2773
imp 2774 89
imp 2714 2775
imp 2776 89
imp 2713 191
imp 2756 1476
imp 2779 89
imp 2780 89
imp 2719 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2718 2795
imp 2796 89
imp 2778 2797
imp 2798 89
imp 2799 104
imp 2777 2800
all 2801
all 2802
spec 1502 1529 1689
spec 2803 1107 2804
spec 2708 127 2805
spec 2572 1 2806
mp 2429 2807 1689
mp 1876 2808 1689
refl 127
law 2810
subst 2404 127 1 2809 2811
refl 59
law 2813
subst 2403 1 127 2812 2814
subst 1914 5 247 2402 2815
subst 1908 59 973 1912 2816
subst 1905 1906 973 2817 1689
intro 2818
mp 1877 1689 1689
intro 2820
intro 2821
mp 1879 1689 2822
intro 2823
dne 2824
mp 1877 2819 2825
intro 2826
mp 1876 1689 1689
intro 2828
intro 2829
mp 1879 1689 2830
intro 2831
dne 2832
mp 1876 2827 2833
intro 2834
mp 1880 1689 1689
intro 2836
intro 2837
mp 1882 1689 2838
intro 2839
dne 2840
mp 1880 2835 2841
intro 2842
mp 326 1689 1689
intro 2844
intro 2845
mp 1882 1689 2846
intro 2847
dne 2848
mp 326 2843 2849
intro 2850
mp 1883 1689 1689
intro 2852
intro 2853
mp 1885 1689 2854
intro 2855
dne 2856
mp 1883 2851 2857
intro 2858
mp 1762 1689 1689
intro 2860
intro 2861
mp 1885 1689 2862
intro 2863
dne 2864
mp 1762 2859 2865
intro 2866
mp 1886 1689 1689
intro 2868
intro 2869
mp 1888 1689 2870
intro 2871
dne 2872
mp 1886 2867 2873
intro 2874
mp 1726 1689 1689
intro 2876
intro 2877
mp 1888 1689 2878
intro 2879
dne 2880
mp 1726 2875 2881
intro 2882
mp 1889 2883 1689
mp 1904 1689 2884
intro 2885
gen 2886
mp 1891 1689 2887
intro 2888
dne 2889
mp 1903 1689 2890
intro 2891
gen 2892
mp 1894 1689 2893
intro 2894
dne 2895
mp 1902 1689 2896
intro 2897
gen 2898
mp 1897 1689 2899
intro 2900
dne 2901
mp 1901 1689 2902
intro 2903
gen 2904
mp 1900 1689 2905
intro 2906
dne 2907
intro 2908
mp 1665 1689 1689
intro 2910
intro 2911
mp 1667 1689 2912
intro 2913
dne 2914
mp 1665 2909 2915
intro 2916
mp 1664 1689 1689
intro 2918
intro 2919
mp 1667 1689 2920
intro 2921
dne 2922
mp 1664 2917 2923
intro 2924
mp 1668 1689 1689
intro 2926
intro 2927
mp 1670 1689 2928
intro 2929
dne 2930
mp 1668 2925 2931
intro 2932
mp 1670 1689 2846
intro 2934
dne 2935
mp 326 2933 2936
intro 2937
mp 1671 1689 1689
intro 2939
intro 2940
mp 1673 1689 2941
intro 2942
dne 2943
mp 1671 2938 2944
intro 2945
mp 1564 1689 1689
intro 2947
intro 2948
mp 1673 1689 2949
intro 2950
dne 2951
mp 1564 2946 2952
intro 2953
mp 1674 1689 1689
intro 2955
intro 2956
mp 1676 1689 2957
intro 2958
dne 2959
mp 1674 2954 2960
intro 2961
mp 1528 1689 1689
intro 2963
intro 2964
mp 1676 1689 2965
intro 2966
dne 2967
mp 1528 2962 2968
intro 2969
mp 1677 2970 1689
mp 1692 1689 2971
intro 2972
gen 2973
mp 1679 1689 2974
intro 2975
dne 2976
mp 1691 1689 2977
intro 2978
gen 2979
mp 1682 1689 2980
intro 2981
dne 2982
mp 1690 1689 2983
intro 2984
gen 2985
mp 1685 1689 2986
intro 2987
dne 2988
mp 37 1689 2989
intro 2990
gen 2991
mp 1688 1689 2992
intro 2993
dne 2994
intro 2995
intro 2996
gen 2997
gen 2998
gen 2999
gen 3000
intro 3001
imp 1376 89
= 1117 5
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
= 8 247
imp 3009 89
all 3010
imp 3011 89
imp 3008 3012
spec 653 112 1689
spec 3013 17 3014
mp 3003 3015 1689
= 269 1295
imp 3017 89
all 3018
imp 3019 89
+ 1300 112
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3020 3026
imp 3027 89
imp 3028 89
imp 1292 3029
imp 3030 89
imp 3031 89
imp 456 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
spec 1088 127 1689
imp 1217 89
all 3044
spec 1088 17 1689
= 69 193
imp 3047 89
all 3048
= 59 0
imp 3050 89
spec 198 59 1689
= 0 59
= 0 1
imp 3054 89
imp 235 3055
spec 189 0 1689
spec 3056 59 3057
= 231 148
imp 3059 89
all 3060
imp 3061 89
imp 235 3062
imp 309 3063
spec 677 5 1689
spec 3064 1 3065
= 269 1393
imp 3067 89
all 3068
imp 3069 89
+ 1398 112
= 17 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3070 3076
imp 3077 89
imp 3078 89
imp 1390 3079
imp 3080 89
imp 3081 89
imp 456 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 235
spec 1091 539 1689
spec 3091 5 3092
mp 1442 3093 1689
mp 670 3066 3094
= 169 1006
imp 3096 89
all 3097
imp 3098 89
imp 3099 480
all 3100
all 3101
* 1093 5
s 3103
= 269 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 112
= 17 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
imp 3117 89
imp 3102 3118
imp 3119 89
imp 3120 89
imp 456 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 235
spec 1091 112 1689
spec 3130 1 3131
mp 1217 3132 1689
mp 235 3095 3133
mp 674 3058 3134
= 1 69
subst 3136 59 0 1689 2814
mp 3053 3135 3137
intro 3138
mp 3051 3052 3139
* 539 193
* 247 193
= 3141 3142
* 576 193
= 3144 3141
imp 3145 1902
* 973 193
= 3147 221
= 973 5
imp 3148 3149
all 3150
spec 229 539 1689
spec 3151 247 3152
spec 3146 1 3153
* 576 1
* 539 1
= 3155 3156
* 576 314
= 3158 1
* 69 539
* 247 69
* 314 576
= 3162 1
= 127 1
* 69 247
* 314 539
= 3166 1
* 17 247
* 5 3168
* 539 314
= 1 3170
= 3170 1
* 5 17
* 247 3173
* 17 112
* 539 3175
= 3176 1
* 247 17
* 5 3178
* 539 112
* 17 3180
= 3181 70
* 1 539
= 3156 3183
spec 66 247 1689
spec 3184 17 3185
refl 3179
law 3187
subst 3182 3178 3168 3186 3188
* 5 247
* 3190 17
* 17 539
* 3192 1
* 17 3156
= 3193 3194
* 148 1
* 112 59
= 3196 3197
all 3198
spec 86 5 1689
spec 3199 247 3200
spec 3195 17 3201
* 247 5
* 3203 17
* 539 17
* 3205 112
* 1 112
= 3206 3207
spec 3184 5 3185
refl 3204
law 3210
subst 3208 3203 3190 3209 3211
= 1 3206
* 3205 1
* 539 70
= 3214 3215
* 576 5
* 3217 1
* 576 59
= 3218 3219
all 3220
spec 86 247 1689
spec 3221 5 3222
spec 3216 17 3223
subst 3213 3204 3174 3224 3211
subst 3177 3204 3191 3212 3225
subst 3177 3191 3179 3202 3226
subst 3177 3179 3169 3189 3227
= 3170 3156
= 679 3207
spec 66 17 1689
spec 3230 5 3231
refl 3161
law 3233
subst 3229 69 3173 3232 3234
subst 3172 3174 3169 3228 3235
subst 3171 3161 3169 3236 3234
* 3173 247
* 3175 1
* 17 679
= 3239 3240
spec 3199 17 3200
spec 3241 247 3242
= 3166 3183
refl 3165
law 3245
subst 3244 69 3173 3232 3246
subst 3167 3238 3169 3243 3247
subst 3167 3169 3161 3237 3248
= 1 3166
= 246 3104
imp 3251 89
all 3252
imp 3253 89
+ 3109 127
= 17 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3254 3260
imp 3261 89
imp 3262 89
imp 3102 3263
imp 3264 89
imp 3265 89
imp 456 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
= 169 1118
imp 3275 89
all 3276
imp 3277 89
imp 3278 480
all 3279
all 3280
* 1529 5
s 3282
= 1504 3283
imp 3284 89
all 3285
imp 3286 89
* 1 3283
+ 3288 539
= 17 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 3287 3294
imp 3295 89
imp 3296 89
imp 3281 3297
imp 3298 89
imp 3299 89
imp 456 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
+ 576 127
= 3309 973
= 2080 973
imp 3311 89
all 3312
imp 3313 89
imp 3314 1939
+ 973 1
= 3316 1006
imp 3317 89
all 3318
imp 3319 89
+ 1250 112
= 3321 1155
= 1117 2275
imp 3323 89
all 3324
imp 3325 89
+ 2280 247
= 17 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3326 3332
imp 3333 89
imp 3334 89
imp 2272 3335
imp 3336 89
imp 3337 89
imp 456 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
= 246 1701
imp 3347 89
all 3348
imp 3349 89
+ 1706 127
= 17 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3350 3356
imp 3357 89
imp 3358 89
imp 1699 3359
imp 3360 89
imp 3361 89
imp 456 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 2520
imp 3371 89
imp 3372 89
imp 3346 3373
imp 3374 89
imp 3375 89
imp 3322 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3320 3390
imp 3391 89
imp 3315 3392
imp 3393 89
= 2105 1006
imp 3395 89
all 3396
imp 3397 89
imp 3398 1916
+ 1006 1
= 3400 1107
imp 3401 89
all 3402
imp 3403 89
+ 1155 112
= 3405 1118
= 1117 2336
imp 3407 89
all 3408
imp 3409 89
+ 2341 247
= 17 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3410 3416
imp 3417 89
imp 3418 89
imp 2334 3419
imp 3420 89
imp 3421 89
imp 456 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
= 246 2275
imp 3431 89
all 3432
imp 3433 89
+ 2280 127
= 17 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3434 3440
imp 3441 89
imp 3442 89
imp 2272 3443
imp 3444 89
imp 3445 89
imp 456 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
* 59 1107
= 3455 17
imp 3456 89
imp 1217 3457
imp 3458 89
imp 3459 89
imp 3454 3460
imp 3461 89
imp 3462 89
imp 3430 3463
imp 3464 89
imp 3465 89
imp 3406 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3404 3480
imp 3481 89
imp 3399 3482
imp 3483 89
+ 973 247
= 3485 1006
= 1094 1158
imp 3487 89
all 3488
imp 3489 89
+ 1163 576
= 17 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 3490 3496
imp 3497 89
imp 3498 89
imp 1154 3499
imp 3500 89
imp 3501 89
imp 456 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
* 679 539
= 3511 127
imp 3040 3512
imp 3308 3513
imp 3510 3514
imp 3486 3515
imp 3484 3516
= 2273 1107
imp 3518 89
all 3519
imp 3520 89
imp 3521 1954
+ 1107 1
= 3523 1250
imp 3524 89
all 3525
imp 3526 89
+ 1118 112
= 3528 1147
= 1117 1827
imp 3530 89
all 3531
imp 3532 89
+ 1832 247
= 17 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3533 3539
imp 3540 89
imp 3541 89
imp 1823 3542
imp 3543 89
imp 3544 89
imp 456 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
* 59 1250
= 3554 17
imp 3555 89
imp 1217 3556
imp 3557 89
imp 3558 89
imp 2361 3559
imp 3560 89
imp 3561 89
imp 3553 3562
imp 3563 89
imp 3564 89
imp 3529 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3527 3579
imp 3580 89
imp 3522 3581
imp 3582 89
+ 1006 539
= 3584 1107
+ 1293 1
= 3586 1121
imp 3587 89
all 3588
imp 3589 89
+ 1126 973
= 17 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3590 3596
imp 3597 89
imp 3598 89
imp 1116 3599
imp 3600 89
imp 3601 89
imp 456 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
= 269 1260
imp 3611 89
all 3612
imp 3613 89
+ 1265 112
= 17 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 3614 3620
imp 3621 89
imp 3622 89
imp 1257 3623
imp 3624 89
imp 3625 89
imp 456 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
* 59 576
= 3635 247
imp 3634 3636
imp 1183 3637
imp 3610 3638
imp 3585 3639
imp 3583 3640
all 3641
+ 1156 1
= 3643 1250
imp 3644 89
all 3645
imp 3646 89
imp 3647 1994
= 1770 1155
imp 3649 89
all 3650
imp 3651 89
= 1775 1109
= 1117 2489
imp 3654 89
all 3655
imp 3656 89
+ 2494 247
= 17 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3657 3663
imp 3664 89
imp 3665 89
imp 2487 3666
imp 3667 89
imp 3668 89
imp 456 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
* 59 1155
= 3678 17
imp 3679 89
imp 1217 3680
imp 3681 89
imp 3682 89
imp 1852 3683
imp 3684 89
imp 3685 89
imp 3677 3686
imp 3687 89
imp 3688 89
imp 3653 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3652 3703
imp 3704 89
imp 3648 3705
imp 3706 89
+ 1107 576
= 3708 1250
= 1117 1701
imp 3710 89
all 3711
imp 3712 89
+ 1706 247
= 17 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3713 3719
imp 3720 89
imp 3721 89
imp 1699 3722
imp 3723 89
imp 3724 89
imp 456 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3090 1219
imp 1640 3734
imp 3733 3735
imp 3709 3736
imp 3707 3737
all 3738
all 3739
+ 1119 1
= 3741 1155
imp 3742 89
all 3743
imp 3744 89
= 1006 0
imp 3745 3746
= 2436 1118
imp 3748 89
all 3749
imp 3750 89
= 2441 1579
= 1117 2631
imp 3753 89
all 3754
imp 3755 89
+ 2636 247
= 17 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3756 3762
imp 3763 89
imp 3764 89
imp 2629 3765
imp 3766 89
imp 3767 89
imp 456 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
* 59 1118
= 3777 17
imp 3778 89
imp 1217 3779
imp 3780 89
imp 3781 89
imp 2514 3782
imp 3783 89
imp 3784 89
imp 3776 3785
imp 3786 89
imp 3787 89
imp 3752 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3751 3802
imp 3803 89
imp 3747 3804
imp 3805 89
imp 1217 2516
imp 3370 3807
imp 3346 3808
imp 3322 3809
imp 3806 3810
all 3811
all 3812
all 3813
+ 1588 1
= 3815 1118
imp 3816 89
all 3817
imp 3818 89
imp 3819 1099
= 2579 1147
imp 3821 89
all 3822
imp 3823 89
= 2584 1824
= 169 2586
imp 3826 89
all 3827
imp 3828 89
imp 3829 480
all 3830
all 3831
* 1778 5
s 3833
= 1117 3834
imp 3835 89
all 3836
imp 3837 89
* 1 3834
+ 3839 247
= 17 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3838 3845
imp 3846 89
imp 3847 89
imp 3832 3848
imp 3849 89
imp 3850 89
imp 456 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 2656 1223
imp 3860 89
imp 3861 89
imp 3859 3862
imp 3863 89
imp 3864 89
imp 3825 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3824 3879
imp 3880 89
imp 3820 3881
imp 3882 89
imp 3454 1323
imp 3430 3884
imp 3406 3885
imp 3883 3886
all 3887
all 3888
all 3889
all 3890
+ 1727 1
= 3892 539
imp 3893 89
all 3894
imp 3895 89
imp 3896 1099
= 1101 1109
imp 3898 89
all 3899
imp 3900 89
= 1106 1786
= 169 2720
imp 3903 89
all 3904
imp 3905 89
imp 3906 480
all 3907
all 3908
* 2444 5
s 3910
= 1117 3911
imp 3912 89
all 3913
imp 3914 89
* 1 3911
+ 3916 247
= 17 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 3915 3922
imp 3923 89
imp 3924 89
imp 3909 3925
imp 3926 89
imp 3927 89
imp 456 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 1226
imp 3937 89
imp 3938 89
imp 3902 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3901 3953
imp 3954 89
imp 3897 3955
imp 3956 89
= 1248 1147
imp 3553 1324
imp 3958 3959
imp 3957 3960
all 3961
all 3962
all 3963
all 3964
all 3965
spec 1333 973 1689
spec 3966 576 3967
spec 3891 247 3968
spec 3814 127 3969
spec 3740 112 3970
spec 3642 17 3971
spec 3517 5 3972
mp 3394 3973 1689
mp 3310 3974 1689
mp 3308 3975 1689
mp 1418 3976 1689
mp 3274 3977 1689
subst 3250 3165 112 3978 3246
subst 3164 3165 3161 3249 3979
imp 3314 1916
imp 3370 3460
imp 3982 89
imp 3983 89
imp 3346 3984
imp 3985 89
imp 3986 89
imp 3322 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 3320 4001
imp 4002 89
imp 3981 4003
imp 4004 89
imp 3398 1954
imp 3454 3559
imp 4007 89
imp 4008 89
imp 3430 4009
imp 4010 89
imp 4011 89
imp 3406 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 3404 4026
imp 4027 89
imp 4006 4028
imp 4029 89
* 679 576
= 4031 127
imp 3040 4032
imp 3308 4033
imp 3510 4034
imp 3486 4035
imp 4030 4036
imp 3521 1994
imp 2361 3683
imp 4039 89
imp 4040 89
imp 3553 4041
imp 4042 89
imp 4043 89
imp 3529 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 3527 4058
imp 4059 89
imp 4038 4060
imp 4061 89
= 1218 247
imp 3634 4063
imp 1183 4064
imp 3610 4065
imp 3585 4066
imp 4062 4067
all 4068
imp 3647 3746
imp 1852 3782
imp 4071 89
imp 4072 89
imp 3677 4073
imp 4074 89
imp 4075 89
imp 3653 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 3652 4090
imp 4091 89
imp 4070 4092
imp 4093 89
imp 3090 2516
imp 1640 4095
imp 3733 4096
imp 3709 4097
imp 4094 4098
all 4099
all 4100
= 1107 0
imp 3745 4102
* 59 1147
= 4104 17
imp 4105 89
imp 1217 4106
imp 4107 89
imp 4108 89
imp 2514 4109
imp 4110 89
imp 4111 89
imp 3776 4112
imp 4113 89
imp 4114 89
imp 3752 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 3751 4129
imp 4130 89
imp 4103 4131
imp 4132 89
imp 1217 3456
imp 3370 4134
imp 3346 4135
imp 3322 4136
imp 4133 4137
all 4138
all 4139
all 4140
spec 3891 539 3968
spec 4141 127 4142
spec 4101 112 4143
spec 4069 17 4144
spec 4037 5 4145
mp 4005 4146 1689
mp 3310 4147 1689
mp 3308 4148 1689
mp 1418 4149 1689
mp 3274 4150 1689
subst 3163 112 3161 3980 4151
* 5 3192
= 1 3162
* 3173 539
spec 3241 539 3242
* 1 576
= 3162 4157
refl 3160
law 4159
subst 4158 69 3173 3232 4160
subst 3163 4155 4153 4156 4161
subst 4154 3160 4153 4162 4160
* 539 3173
* 576 3175
= 4165 1
* 5 3205
* 576 112
* 17 4168
= 4169 70
= 3155 4157
spec 66 539 1689
spec 4171 17 4172
refl 4167
law 4174
subst 4170 3205 3192 4173 4175
* 5 539
* 4177 17
* 17 576
* 4179 1
* 17 3155
= 4180 4181
spec 3199 539 3200
spec 4182 17 4183
* 539 5
* 4185 17
* 1926 112
= 4187 3207
spec 4171 5 4172
refl 4186
law 4190
subst 4188 4185 4177 4189 4191
= 1 4187
* 1926 1
* 576 70
= 4194 4195
* 1978 1
* 973 59
= 4197 4198
all 4199
spec 86 539 1689
spec 4200 5 4201
spec 4196 17 4202
subst 4193 4186 4164 4203 4191
subst 4166 4186 4178 4192 4204
subst 4166 4178 4167 4184 4205
subst 4166 4167 4153 4176 4206
= 3158 3155
* 539 69
refl 4209
law 4210
subst 4208 69 3173 3232 4211
subst 3159 4164 4153 4207 4212
subst 3159 4153 3160 4163 4213
subst 3159 3160 3161 4152 4214
subst 3157 69 193 1689 4215
mp 3143 3154 4216
mp 1901 1689 4217
intro 4218
gen 4219
mp 3049 3140 4220
intro 4221
dne 4222
mp 1692 1689 4223
intro 4224
gen 4225
mp 3045 3046 4226
intro 4227
dne 4228
mp 1691 1689 4229
intro 4230
gen 4231
mp 3042 3043 4232
intro 4233
dne 4234
mp 1690 1689 4235
intro 4236
gen 4237
mp 3042 3043 4238
intro 4239
dne 4240
mp 37 1689 4241
intro 4242
gen 4243
mp 1380 3016 4244
intro 4245
dne 4246
mp 104 1689 4247
intro 4248
= 1 5
= 1117 127
imp 4251 89
all 4252
imp 4253 89
imp 4254 191
= 128 247
imp 4256 89
all 4257
imp 4258 89
+ 576 112
= 4260 973
= 1117 3283
imp 4262 89
all 4263
imp 4264 89
+ 3288 247
= 17 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4265 4271
imp 4272 89
imp 4273 89
imp 3281 4274
imp 4275 89
imp 4276 89
imp 456 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
= 246 1393
imp 4286 89
all 4287
imp 4288 89
+ 1398 127
= 17 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 4289 4295
imp 4296 89
imp 4297 89
imp 1390 4298
imp 4299 89
imp 4300 89
imp 456 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 1343
imp 4310 89
imp 4311 89
imp 4285 4312
imp 4313 89
imp 4314 89
imp 4261 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4259 4329
imp 4330 89
imp 4255 4331
imp 4332 89
imp 4333 191
imp 4254 4334
= 1504 17
imp 4336 89
all 4337
imp 4338 89
imp 4339 191
= 25 539
imp 4341 89
all 4342
imp 4343 89
= 1248 1006
= 1117 1158
imp 4346 89
all 4347
imp 4348 89
+ 1163 247
= 17 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4349 4355
imp 4356 89
imp 4357 89
imp 1154 4358
imp 4359 89
imp 4360 89
imp 456 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 1346
imp 4370 89
imp 4371 89
imp 4345 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4344 4386
imp 4387 89
imp 4340 4388
imp 4389 89
imp 4390 191
imp 4339 4391
all 4392
spec 1371 112 1689
spec 4393 17 4394
spec 4335 1 4395
mp 1376 4396 1689
mp 1497 4397 1689
refl 1
law 4399
subst 4250 1 0 4398 4400
spec 4335 5 4395
mp 1376 4402 1689
mp 1472 4403 1689
subst 291 0 1 4401 4404
mp 104 1689 4405
intro 4406
mp 3003 4249 4407
intro 4408
dne 4409
intro 4410
intro 4411
gen 4412
gen 4413
gen 4414
gen 4415
mp 1503 3002 4416
intro 4417
mp 1339 1689 1689
intro 4419
intro 4420
mp 1366 1689 4421
intro 4422
dne 4423
mp 1338 4424 1689
intro 4425
intro 4426
gen 4427
gen 4428
gen 4429
mp 1372 4418 4430
intro 4431
mp 1244 1689 1689
intro 4433
intro 4434
mp 1246 1689 4435
intro 4436
dne 4437
spec 1103 112 1689
mp 1249 4439 1689
intro 4440
mp 1105 4438 4441
= 3165 112
= 3166 127
* 274 576
= 4445 247
* 1906 973
= 4447 539
* 1907 1006
= 4449 1
= 2080 1121
imp 4451 89
all 4452
imp 4453 89
+ 1126 1006
= 17 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4454 4460
imp 4461 89
imp 4462 89
imp 1116 4463
imp 4464 89
imp 4465 89
imp 456 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
= 269 1701
imp 4475 89
all 4476
imp 4477 89
+ 1706 112
= 17 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4478 4484
imp 4485 89
imp 4486 89
imp 1699 4487
imp 4488 89
imp 4489 89
imp 456 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 2154
imp 2265 4499
imp 2324 104
imp 3454 4501
all 4502
spec 649 1107 1689
spec 4503 539 4504
spec 4500 17 4505
mp 4474 4506 1689
mp 1146 4507 1689
subst 2079 539 17 4508 2225
* 1913 1006
= 4510 112
= 3586 1158
imp 4512 89
all 4513
imp 4514 89
+ 1163 973
= 17 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4515 4521
imp 4522 89
imp 4523 89
imp 1154 4524
imp 4525 89
imp 4526 89
imp 456 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
= 269 1121
imp 4536 89
all 4537
imp 4538 89
+ 1126 112
= 17 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 4539 4545
imp 4546 89
imp 4547 89
imp 1116 4548
imp 4549 89
imp 4550 89
imp 456 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 1991
imp 4474 4560
imp 4498 104
imp 3370 4562
all 4563
spec 649 1006 1689
spec 4564 247 4565
spec 4561 5 4566
mp 4535 4567 1689
mp 1183 4568 1689
subst 1915 247 5 4569 2401
* 70 1006
= 4571 112
= 1094 1393
imp 4573 89
all 4574
imp 4575 89
+ 1398 576
= 17 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4576 4582
imp 4583 89
imp 4584 89
imp 1390 4585
imp 4586 89
imp 4587 89
imp 456 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
= 3586 3283
imp 4597 89
all 4598
imp 4599 89
+ 3288 973
= 17 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4600 4606
imp 4607 89
imp 4608 89
imp 3281 4609
imp 4610 89
imp 4611 89
imp 456 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
= 269 3283
imp 4621 89
all 4622
imp 4623 89
+ 3288 112
= 17 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4624 4630
imp 4631 89
imp 4632 89
imp 3281 4633
imp 4634 89
imp 4635 89
imp 456 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 2570
imp 4620 4645
= 269 1158
imp 4647 89
all 4648
imp 4649 89
+ 1163 112
= 17 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 4650 4656
imp 4657 89
imp 4658 89
imp 1154 4659
imp 4660 89
imp 4661 89
imp 456 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 104
imp 1183 4671
all 4672
spec 649 576 1689
spec 4673 127 4674
spec 4646 1 4675
mp 4596 4676 1689
imp 871 480
all 4678
all 4679
* 268 5
s 4681
= 246 4682
imp 4683 89
all 4684
imp 4685 89
* 1 4682
+ 4687 127
= 17 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4686 4693
imp 4694 89
imp 4695 89
imp 4680 4696
imp 4697 89
imp 4698 89
imp 456 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
+ 1006 576
= 1106 4708
+ 1 127
+ 1 973
= 4710 4711
= 127 973
imp 4712 4713
+ 1 247
= 4715 13
= 247 5
imp 4716 4717
all 4718
spec 46 112 1689
spec 4719 576 4720
spec 4714 1006 4721
+ 1107 127
= 4723 1
+ 1107 973
= 1 4725
refl 4708
law 4727
subst 4726 4708 1107 1689 4728
subst 4724 1107 4708 4729 1689
mp 4709 4722 4730
subst 4707 112 576 4731 1689
mp 3090 4677 4732
subst 2404 127 1 4733 2811
subst 4572 1 127 4734 1689
subst 4511 5 247 4570 4735
subst 4450 17 539 4509 4736
intro 4737
mp 1219 1689 1689
intro 4739
intro 4740
mp 1221 1689 4741
intro 4742
dne 4743
mp 1219 4738 4744
intro 4745
mp 1217 1689 1689
intro 4747
intro 4748
mp 1221 1689 4749
intro 4750
dne 4751
mp 1217 4746 4752
intro 4753
mp 1222 1689 1689
intro 4755
intro 4756
mp 1224 1689 4757
intro 4758
dne 4759
mp 1222 4754 4760
intro 4761
mp 1183 1689 1689
intro 4763
intro 4764
mp 1224 1689 4765
intro 4766
dne 4767
mp 1183 4762 4768
intro 4769
mp 1225 1689 1689
intro 4771
intro 4772
mp 1227 1689 4773
intro 4774
dne 4775
mp 1225 4770 4776
intro 4777
mp 1146 1689 1689
intro 4779
intro 4780
mp 1227 1689 4781
intro 4782
dne 4783
mp 1146 4778 4784
intro 4785
mp 1228 1689 1689
intro 4787
intro 4788
mp 1230 1689 4789
intro 4790
dne 4791
mp 1228 4786 4792
intro 4793
mp 1108 1689 1689
intro 4795
intro 4796
mp 1230 1689 4797
intro 4798
dne 4799
mp 1108 4794 4800
intro 4801
mp 1231 4802 1689
mp 4448 1689 4803
intro 4804
gen 4805
mp 1233 1689 4806
intro 4807
dne 4808
mp 4446 1689 4809
intro 4810
gen 4811
mp 1236 1689 4812
intro 4813
dne 4814
mp 4444 1689 4815
intro 4816
gen 4817
mp 1239 1689 4818
intro 4819
dne 4820
mp 4443 1689 4821
intro 4822
gen 4823
mp 1242 4442 4824
intro 4825
dne 4826
intro 4827
intro 4828
intro 4829
intro 4830
intro 4831
gen 4832
gen 4833
gen 4834
gen 4835
gen 4836
gen 4837
gen 4838
mp 1334 4432 4839
intro 4840
imp 575 235
all 4842
imp 1091 4843
all 4844
imp 507 235
all 4846
ind 1091
spec 509 1 1689
mp 507 4849 1689
subst 4250 1 51 4850 4400
spec 514 0 1689
subst 235 51 1 4851 4852
intro 4853
gen 4854
mp 4847 4848 4855
= 169 1093
imp 4857 89
all 4858
imp 4859 89
imp 4860 480
all 4861
all 4862
s 248
* 4864 5
s 4865
= 269 4866
imp 4867 89
all 4868
imp 4869 89
* 1 4866
+ 4871 112
= 17 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4870 4877
imp 4878 89
imp 4879 89
imp 4863 4880
imp 4881 89
imp 4882 89
imp 456 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
= 5 350
imp 4892 89
imp 1217 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4891 4898
spec 620 5 1689
spec 4899 1 4900
mp 575 4901 1689
= 1 17
refl 5
law 4904
subst 4903 5 611 1689 4905
= 231 268
imp 4907 89
all 4908
imp 4909 89
= 231 245
imp 4911 89
all 4912
imp 4913 89
= 231 253
imp 4915 89
all 4916
imp 4917 89
imp 235 4918
imp 4914 4919
spec 677 168 1689
spec 4920 1 4921
spec 514 17 1689
mp 4910 4922 4923
imp 1217 235
spec 4925 1 1689
mp 610 4926 1689
mp 235 4924 4927
subst 235 611 5 4906 4928
intro 4929
mp 612 1689 1689
intro 4931
intro 4932
mp 614 1689 4933
intro 4934
dne 4935
mp 612 4930 4936
intro 4937
mp 610 1689 1689
intro 4939
intro 4940
mp 614 1689 4941
intro 4942
dne 4943
mp 610 4938 4944
intro 4945
mp 615 4946 1689
mp 670 1689 4947
intro 4948
gen 4949
mp 617 4902 4950
intro 4951
dne 4952
intro 4953
gen 4954
intro 4955
gen 4956
mp 4845 4856 4957
mp 1092 4841 4958
intro 4959
imp 575 89
all 4961
imp 4962 89
imp 1088 4963
all 4964
imp 507 89
all 4966
imp 4967 89
ind 1088
spec 4966 51 1689
mp 666 4970 1689
intro 4971
mp 4968 4969 4972
imp 4891 89
all 4974
imp 4975 89
spec 4974 58 1689
* 248 112
s 4978
+ 4979 1
= 4980 4866
imp 4981 89
all 4982
imp 4983 89
+ 4871 4978
= 17 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4984 4990
imp 4991 89
imp 4992 89
imp 4863 4993
imp 4994 89
imp 4995 89
imp 456 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 610 5004
spec 1084 5 1689
spec 5005 1 5006
mp 1055 5007 1689
mp 1082 4977 5008
intro 5009
mp 4976 1689 5010
intro 5011
gen 5012
mp 1087 1689 5013
intro 5014
dne 5015
intro 5016
gen 5017
mp 4965 4973 5018
mp 1089 4960 5019
intro 5020
* 248 127
s 5022
+ 5023 1
= 5024 4866
imp 5025 89
all 5026
imp 5027 89
+ 4871 5022
= 17 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5028 5034
imp 5035 89
imp 5036 89
imp 4863 5037
imp 5038 89
imp 5039 89
imp 456 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
= 169 1293
imp 5049 89
all 5050
imp 5051 89
imp 5052 480
all 5053
all 5054
* 540 247
s 5056
+ 5057 1
s 540
* 5059 5
s 5060
= 5058 5061
imp 5062 89
all 5063
imp 5064 89
* 1 5061
+ 5066 5056
= 17 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 5065 5072
imp 5073 89
imp 5074 89
imp 5055 5075
imp 5076 89
imp 5077 89
imp 456 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
= 7 760
imp 5087 89
all 5088
imp 5089 89
* 1 760
+ 5091 5
= 539 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5090 5097
imp 5098 89
imp 5099 391
imp 5052 5100
all 5101
all 5102
imp 5103 89
imp 5074 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
s 1093
* 5112 5
s 5113
= 269 5114
imp 5115 89
all 5116
imp 5117 89
* 1 5114
+ 5119 112
= 17 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5118 5125
imp 5126 89
= 169 1258
imp 5128 89
all 5129
imp 5130 89
imp 886 391
imp 5131 5132
all 5133
all 5134
imp 5135 89
imp 5127 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
* 268 17
= 1006 975
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 972 5150
imp 5151 89
imp 5152 391
imp 966 5153
all 5154
all 5155
imp 5156 89
imp 962 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
all 5165
all 5166
spec 998 5 1689
spec 5167 1 5168
spec 996 268 5169
spec 5144 5145 5170
imp 5131 480
all 5172
all 5173
* 1093 539
s 5175
+ 5176 1
= 5177 5114
imp 5178 89
all 5179
imp 5180 89
+ 5119 5175
= 17 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5181 5187
imp 5188 89
imp 5189 89
imp 5174 5190
imp 5191 89
imp 5192 89
imp 456 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
= 169 1391
imp 5202 89
all 5203
imp 5204 89
imp 5205 480
all 5206
all 5207
* 1293 576
s 5209
+ 5210 1
* 1565 5
s 5212
= 5211 5213
imp 5214 89
all 5215
imp 5216 89
* 1 5213
+ 5218 5209
= 17 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5217 5224
imp 5225 89
imp 5226 89
imp 5208 5227
imp 5228 89
imp 5229 89
imp 456 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
= 112 449
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 447 5243
imp 5244 89
= 247 384
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 382 5250
imp 5251 89
= 247 472
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 470 5257
imp 5258 89
imp 5252 5259
imp 5131 5260
all 5261
all 5262
= 112 5182
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5181 5268
imp 5269 89
imp 5270 89
imp 5263 5271
imp 5272 89
imp 5273 89
imp 5245 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
spec 5236 5 1689
spec 5277 1 1689
* 51 112
s 5282
= 441 5283
imp 5284 89
all 5285
imp 5286 89
* 1 5283
+ 5288 51
= 127 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 5287 5294
imp 5295 89
= 231 540
imp 5297 89
all 5298
imp 5299 89
= 231 1093
imp 5301 89
all 5302
imp 5303 89
* 51 127
s 5305
= 7 5306
imp 5307 89
all 5308
imp 5309 89
* 1 5306
+ 5311 5
= 247 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5310 5317
imp 5318 89
* 51 17
s 5320
= 7 5321
imp 5322 89
all 5323
imp 5324 89
* 1 5321
+ 5326 5
= 112 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5325 5332
imp 5333 89
imp 5319 5334
imp 5304 5335
spec 5102 0 1689
spec 5336 51 5337
spec 514 247 1689
mp 5300 5338 5339
mp 5296 5340 1689
mp 456 1689 5341
= 5 576
imp 5343 89
* 464 247
s 5345
= 463 5346
imp 5347 89
all 5348
imp 5349 89
* 1 5346
+ 5351 461
= 539 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5350 5357
imp 5358 89
+ 464 1
= 5360 1293
imp 5361 89
all 5362
imp 5363 89
s 268
+ 5365 1
= 5366 1258
imp 5367 89
all 5368
imp 5369 89
* 5365 539
s 5371
= 7 5372
imp 5373 89
all 5374
imp 5375 89
* 1 5372
+ 5377 5
= 576 5378
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 5376 5383
imp 5384 89
* 5365 127
s 5386
= 7 5387
imp 5388 89
all 5389
imp 5390 89
* 1 5387
+ 5392 5
= 247 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5391 5398
imp 5399 89
imp 5385 5400
imp 5370 5401
imp 982 5099
imp 5205 5403
all 5404
spec 5405 6 1689
spec 5402 58 5406
= 269 5
imp 5408 89
all 5409
imp 5410 89
= 5366 6
imp 5412 89
all 5413
imp 5414 89
imp 5411 5415
spec 175 6 1689
spec 5416 576 5417
mp 1187 5418 1689
mp 5364 5407 5419
= 269 1006
imp 5421 89
all 5422
imp 5423 89
* 268 539
s 5425
= 7 5426
imp 5427 89
all 5428
imp 5429 89
* 1 5426
+ 5431 5
= 576 5432
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
imp 5430 5437
imp 5438 89
+ 4682 1
= 5440 5372
imp 5441 89
all 5442
imp 5443 89
+ 5377 4681
= 576 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5444 5450
imp 5451 89
imp 5439 5452
imp 5424 5453
* 464 576
s 5455
= 463 5456
imp 5457 89
all 5458
imp 5459 89
* 1 5456
+ 5461 461
= 973 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5460 5467
imp 5468 89
imp 982 5469
imp 1289 5470
all 5471
spec 5472 5 1689
spec 5454 1 5473
mp 1187 5474 1689
all 5405
imp 1533 1016
all 5477
all 5478
= 269 1258
imp 5480 89
all 5481
imp 5482 89
imp 432 5439
imp 5483 5484
imp 5479 5485
= 169 1156
imp 5487 89
all 5488
imp 5489 89
* 168 1006
s 5491
= 7 5492
imp 5493 89
all 5494
imp 5495 89
* 1 5492
+ 5497 5
= 1107 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5496 5503
imp 5504 89
imp 5505 982
imp 5490 5506
all 5507
all 5508
imp 5099 982
imp 5205 5510
imp 5509 5511
all 5512
* 168 1107
s 5514
= 7 5515
imp 5516 89
all 5517
imp 5518 89
* 1 5515
+ 5520 5
= 1250 5521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 5519 5526
imp 5527 89
imp 5528 1015
imp 871 5529
all 5530
all 5531
imp 886 1015
imp 1023 5533
imp 5532 5534
all 5535
all 5536
* 168 1250
s 5538
= 7 5539
imp 5540 89
all 5541
imp 5542 89
* 1 5539
+ 5544 5
= 1155 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
imp 5543 5550
imp 5551 89
= 1107 879
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 877 5557
imp 5558 89
imp 5552 5559
imp 871 5560
all 5561
all 5562
= 973 927
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 925 5568
imp 5569 89
imp 5570 5505
imp 1023 5571
imp 5563 5572
all 5573
all 5574
all 5575
* 168 1155
s 5577
= 7 5578
imp 5579 89
all 5580
imp 5581 89
* 1 5578
+ 5583 5
= 1118 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5582 5589
imp 5590 89
imp 5591 886
imp 871 5592
all 5593
all 5594
imp 1030 5528
imp 1023 5596
imp 5595 5597
all 5598
all 5599
all 5600
all 5601
= 1147 1008
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 1005 5607
imp 5608 89
imp 5609 886
imp 871 5610
all 5611
all 5612
= 1155 879
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 877 5618
imp 5619 89
imp 1030 5620
imp 1023 5621
imp 5613 5622
all 5623
all 5624
all 5625
all 5626
all 5627
spec 1039 247 1689
spec 5628 127 5629
spec 5602 112 5630
spec 5576 17 5631
spec 5537 1093 5632
spec 5513 5 5633
spec 5486 1 5634
mp 5476 5635 1689
mp 5052 5636 1689
mp 391 5637 1689
mp 5099 5475 5638
mp 5359 5420 5639
intro 5640
= 25 973
imp 5642 89
all 5643
imp 5644 89
imp 292 5411
imp 121 5646
spec 210 5 1689
spec 5647 576 5648
= 269 6
imp 5650 89
all 5651
imp 5652 89
imp 5653 121
spec 693 5 1689
spec 5654 576 5655
mp 5052 5656 1689
mp 5645 5649 5657
mp 5344 5658 1689
mp 1187 5641 5659
mp 479 1689 5660
intro 5661
* 6 17
s 5663
+ 5664 1
s 6
* 5666 127
s 5667
= 5665 5668
imp 5669 89
all 5670
imp 5671 89
* 1 5668
+ 5673 5663
= 247 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5672 5679
imp 5680 89
subst 4903 5 576 1689 4905
+ 1260 1
* 1537 127
s 5684
= 5683 5685
imp 5686 89
all 5687
imp 5688 89
* 1 5685
+ 5690 1259
= 247 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5689 5696
imp 5697 89
* 1293 112
s 5699
= 7 5700
imp 5701 89
all 5702
imp 5703 89
* 1 5700
+ 5705 5
= 127 5706
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
imp 5704 5711
imp 5712 89
= 1094 5700
imp 5714 89
all 5715
imp 5716 89
+ 5705 576
= 127 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5717 5723
imp 5724 89
* 1258 127
s 5726
= 3586 5727
imp 5728 89
all 5729
imp 5730 89
* 1 5727
+ 5732 973
= 247 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5731 5738
imp 5739 89
= 7 5727
imp 5741 89
all 5742
imp 5743 89
+ 5732 5
= 247 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5744 5750
imp 5751 89
imp 5752 2154
imp 5740 5753
* 1391 247
s 5755
= 169 5756
imp 5757 89
all 5758
imp 5759 89
* 1 5756
+ 5761 17
= 539 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 5760 5767
imp 5768 89
= 7 5756
imp 5770 89
all 5771
imp 5772 89
+ 5761 5
= 539 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 5773 5779
imp 5780 89
imp 5781 104
imp 5769 5782
all 5783
= 169 5426
imp 5785 89
all 5786
imp 5787 89
+ 5431 17
= 576 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5788 5794
imp 5795 89
imp 5439 104
imp 5796 5797
all 5798
all 5799
= 973 413
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 411 5805
imp 5806 89
= 973 425
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 424 5812
imp 5813 89
imp 5814 104
imp 5807 5815
all 5816
all 5817
all 5818
spec 438 112 1689
spec 5819 17 5820
spec 5800 576 5821
spec 5784 539 5822
spec 5754 1 5823
* 1293 247
s 5825
= 1094 5826
imp 5827 89
all 5828
imp 5829 89
* 1 5826
+ 5831 576
= 539 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5830 5837
imp 5838 89
= 3586 1293
imp 5840 89
all 5841
imp 5842 89
= 2080 1258
imp 5844 89
all 5845
imp 5846 89
* 1258 539
s 5848
= 7 5849
imp 5850 89
all 5851
imp 5852 89
* 1 5849
+ 5854 5
= 576 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 5853 5860
imp 5861 89
imp 5862 5752
imp 5847 5863
spec 5405 576 1689
spec 5864 539 5865
spec 92 1093 1689
mp 5843 5866 5867
mp 5839 5868 1689
mp 5725 5824 5869
= 169 804
imp 5871 89
all 5872
imp 5873 89
* 1 804
+ 5875 17
= 247 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5874 5881
imp 5882 89
subst 5883 5 576 1689 1689
mp 5713 5870 5884
subst 5698 539 1 5885 1689
subst 5681 576 5 5682 5886
mp 479 1689 5887
intro 5888
mp 5344 5662 5889
intro 5890
dne 5891
intro 5892
intro 5893
gen 5894
gen 5895
mp 5055 1689 5896
mp 5074 5897 1689
intro 5898
mp 5077 5342 5899
intro 5900
mp 5080 5281 5901
intro 5902
mp 5279 5280 5903
intro 5904
intro 5905
mp 5103 1689 1689
intro 5907
intro 5908
mp 5105 1689 5909
intro 5910
dne 5911
mp 5103 5906 5912
intro 5913
mp 5074 1689 1689
intro 5915
intro 5916
mp 5105 1689 5917
intro 5918
dne 5919
mp 5074 5914 5920
intro 5921
mp 5106 5922 1689
mp 5238 1689 5923
intro 5924
gen 5925
mp 5108 1689 5926
intro 5927
dne 5928
mp 5201 1689 5929
intro 5930
gen 5931
mp 5111 5171 5932
intro 5933
dne 5934
intro 5935
mp 962 1689 1689
intro 5937
intro 5938
mp 1045 1689 5939
intro 5940
dne 5941
mp 962 5936 5942
intro 5943
mp 1043 1689 1689
intro 5945
intro 5946
mp 1045 1689 5947
intro 5948
dne 5949
mp 1043 5944 5950
intro 5951
mp 1046 1689 1689
intro 5953
intro 5954
mp 1048 1689 5955
intro 5956
dne 5957
mp 1046 5952 5958
intro 5959
mp 456 1689 1689
intro 5961
intro 5962
mp 1048 1689 5963
intro 5964
dne 5965
mp 456 5960 5966
intro 5967
mp 1049 5968 1689
mp 5086 1689 5969
intro 5970
gen 5971
mp 1051 1689 5972
intro 5973
dne 5974
mp 5048 1689 5975
intro 5976
gen 5977
mp 1054 1689 5978
intro 5979
dne 5980
intro 5981
gen 5982
gen 5983
mp 1085 5021 5984
intro 5985
* 268 576
s 5987
= 7 5988
imp 5989 89
all 5990
imp 5991 89
* 1 5988
+ 5993 5
= 973 5994
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 5992 5999
imp 6000 89
imp 6001 89
all 6002
imp 1015 89
all 6004
imp 6005 89
= 1107 384
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 382 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
all 6016
spec 537 539 1689
spec 6017 247 6018
spec 6006 5 6019
= 169 5988
imp 6021 89
all 6022
imp 6023 89
+ 5993 17
= 973 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6024 6030
imp 6031 89
* 245 973
s 6033
= 7 6034
imp 6035 89
all 6036
imp 6037 89
* 1 6034
+ 6039 5
= 1006 6040
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 6038 6045
imp 6046 89
= 169 763
imp 6048 89
all 6049
imp 6050 89
* 1 763
+ 6052 17
= 539 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6051 6058
imp 6059 89
= 7 763
imp 6061 89
all 6062
imp 6063 89
+ 6052 5
= 539 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 6064 6070
imp 6071 89
* 245 539
s 6073
= 169 6074
imp 6075 89
all 6076
imp 6077 89
* 1 6074
+ 6079 17
= 576 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6078 6085
imp 6086 89
= 7 6074
imp 6088 89
all 6089
imp 6090 89
+ 6079 5
= 576 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 6091 6097
imp 6098 89
imp 6099 104
imp 6087 6100
* 248 576
s 6102
= 169 6103
imp 6104 89
all 6105
imp 6106 89
* 1 6103
+ 6108 17
= 973 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6107 6114
imp 6115 89
= 7 6103
imp 6117 89
all 6118
imp 6119 89
+ 6108 5
= 973 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6120 6126
imp 6127 89
imp 6128 104
imp 6116 6129
all 6130
* 268 973
s 6132
= 169 6133
imp 6134 89
all 6135
imp 6136 89
* 1 6133
+ 6138 17
= 1006 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6137 6144
imp 6145 89
= 7 6133
imp 6147 89
all 6148
imp 6149 89
+ 6138 5
= 1006 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 6150 6156
imp 6157 89
imp 6158 104
imp 6146 6159
all 6160
all 6161
= 1107 413
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 411 6167
imp 6168 89
= 1107 425
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 424 6174
imp 6175 89
imp 6176 104
imp 6169 6177
all 6178
all 6179
all 6180
spec 438 247 1689
spec 6181 127 6182
spec 6162 17 6183
spec 6131 1 6184
spec 6101 5 6185
= 269 127
imp 6187 89
all 6188
imp 6189 89
= 246 247
imp 6191 89
all 6192
imp 6193 89
imp 6047 6099
imp 6194 6195
imp 966 5506
all 6197
spec 6198 17 1689
spec 6196 1 6199
mp 6190 6200 1689
mp 6001 6201 1689
mp 6072 6186 6202
mp 6060 6203 1689
subst 6047 1 5 6204 1689
mp 6032 1689 6205
intro 6206
gen 6207
mp 6003 6020 6208
intro 6209
dne 6210
intro 6211
intro 6212
intro 6213
gen 6214
gen 6215
gen 6216
gen 6217
gen 6218
gen 6219
gen 6220
mp 1040 5986 6221
intro 6222
imp 747 709
imp 235 6224
all 6225
+ 247 17
+ 6227 1
= 6228 5
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6226 6233
imp 6234 89
imp 6235 89
imp 235 6236
imp 6237 89
imp 6238 89
all 6239
+ 1382 1
= 6241 5
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
imp 712 6246
imp 6247 89
imp 6248 89
imp 235 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
spec 722 113 1689
spec 6254 5 6255
imp 1015 391
imp 580 6257
all 6258
all 6259
imp 6260 89
imp 633 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 982 934
imp 966 6270
all 6271
all 6272
imp 6273 89
all 6274
+ 247 1
= 6276 5
imp 6277 89
all 6278
imp 6279 89
imp 3012 709
imp 235 6281
all 6282
= 1101 5
imp 6284 89
all 6285
imp 6286 89
imp 1015 934
imp 580 6288
all 6289
all 6290
imp 6291 89
all 6292
imp 6293 89
imp 6287 6294
imp 6283 6295
imp 235 6296
= 1572 5
imp 6298 89
all 6299
imp 6300 89
imp 5505 934
imp 871 6302
all 6303
all 6304
imp 6305 89
all 6306
imp 6307 89
imp 6301 6308
imp 712 6309
imp 235 6310
all 6311
= 3316 5
imp 6313 89
all 6314
imp 6315 89
= 1250 879
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 877 6321
imp 6322 89
imp 6323 934
imp 871 6324
all 6325
all 6326
imp 6327 89
all 6328
imp 6329 89
imp 6316 6330
imp 712 6331
imp 235 6332
all 6333
all 6334
spec 947 127 1689
spec 6335 112 6336
spec 6312 17 6337
spec 6297 1 6338
mp 235 6339 1689
mp 6226 6340 1689
= 6276 6227
imp 6342 89
all 6343
imp 6344 89
= 1101 1382
imp 6346 89
all 6347
imp 6348 89
imp 6245 6287
imp 6349 6350
= 1572 17
imp 6352 89
all 6353
imp 6354 89
imp 108 6301
imp 6355 6356
all 6357
+ 127 5
spec 125 127 1689
spec 6358 6359 6360
spec 6351 1 6361
= 6359 6359
spec 6343 5 1689
refl 6359
law 6365
mp 6363 6364 6366
intro 6367
mp 6345 6362 6368
mp 6232 6369 1689
mp 6280 6341 6370
= 1117 1192
imp 6372 89
all 6373
imp 6374 89
+ 1197 247
= 17 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6375 6381
imp 6382 89
imp 5505 391
imp 1187 6384
all 6385
all 6386
imp 6387 89
imp 6383 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
= 246 4979
imp 6397 89
all 6398
imp 6399 89
* 1 4979
+ 6401 127
= 5 6402
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
imp 6400 6407
imp 6408 89
= 127 5092
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 5090 6414
imp 6415 89
= 112 5092
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
imp 5090 6421
imp 6422 89
imp 6416 6423
imp 580 6424
all 6425
all 6426
imp 6427 89
imp 6409 6428
imp 6429 89
imp 6430 89
all 6431
imp 3012 795
imp 235 6433
all 6434
= 8 539
imp 6436 89
all 6437
imp 6438 89
imp 6439 857
imp 235 6440
all 6441
* 540 127
s 6443
= 169 6444
imp 6445 89
all 6446
imp 6447 89
* 1 6444
+ 6449 17
= 5 6450
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 6448 6455
imp 6456 89
= 247 879
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 877 6462
imp 6463 89
imp 6464 893
imp 1187 6465
all 6466
all 6467
imp 6468 89
imp 6457 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 705 6474
imp 6442 6475
imp 309 6476
imp 705 751
imp 235 6478
all 6479
= 5 6053
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
imp 6051 6485
imp 6486 89
= 539 975
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 972 6492
imp 6493 89
= 112 975
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 972 6499
imp 6500 89
imp 6494 6501
imp 871 6502
all 6503
all 6504
imp 6505 89
imp 6487 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 747 6511
imp 6480 6512
imp 743 6513
all 6514
spec 909 1 1689
spec 908 5 6516
spec 6515 112 6517
spec 6477 17 6518
mp 670 6519 1689
mp 6435 6520 1689
= 6241 17
imp 6522 89
all 6523
imp 6524 89
= 113 1382
imp 6526 89
all 6527
imp 6528 89
= 128 3309
imp 6530 89
all 6531
imp 6532 89
+ 3309 1
= 6534 5
imp 6535 89
all 6536
imp 6537 89
imp 6538 919
imp 6533 6539
= 6276 17
imp 6541 89
all 6542
imp 6543 89
imp 108 6280
imp 6544 6545
all 6546
spec 125 17 1689
spec 6547 6227 6548
spec 6540 5 6549
+ 17 247
= 6551 6227
spec 6527 247 1689
+ 1 112
= 113 6554
spec 15 17 1689
spec 6555 247 6556
mp 6552 6553 6557
intro 6558
mp 6529 6550 6559
mp 6525 6560 1689
mp 117 6521 6561
= 1504 3104
imp 6563 89
all 6564
imp 6565 89
+ 3109 539
= 17 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6566 6572
imp 6573 89
imp 5528 391
imp 3099 6575
all 6576
all 6577
imp 6578 89
imp 6574 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
spec 6585 1 1689
imp 1015 6423
imp 580 6589
all 6590
all 6591
imp 6592 89
imp 6409 6593
imp 6594 89
spec 6391 17 1689
mp 6409 1689 1689
= 269 973
imp 6598 89
all 6599
imp 6600 89
= 247 5432
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 5430 6606
imp 6607 89
= 127 5432
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 5430 6613
imp 6614 89
imp 6608 6615
imp 6601 6616
= 247 975
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 972 6622
imp 6623 89
imp 6494 6624
imp 3099 6625
all 6626
spec 6627 5 1689
spec 6617 1 6628
mp 580 6629 1689
* 268 1006
s 6631
= 7 6632
imp 6633 89
all 6634
imp 6635 89
* 1 6632
+ 6637 5
= 1107 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6636 6643
imp 6644 89
imp 6645 6608
imp 6601 6646
imp 5528 6494
imp 3099 6648
all 6649
spec 6650 5 1689
spec 6647 1 6651
mp 580 6652 1689
mp 1015 6653 1689
mp 6416 6630 6654
intro 6655
intro 6656
gen 6657
gen 6658
mp 6592 6597 6659
intro 6660
mp 6595 6596 6661
intro 6662
mp 6393 6588 6663
intro 6664
intro 6665
mp 6427 1689 1689
intro 6667
intro 6668
mp 6429 1689 6669
intro 6670
dne 6671
mp 6427 6666 6672
intro 6673
intro 6597
intro 6675
mp 6429 1689 6676
intro 6677
dne 6678
mp 6409 6674 6679
intro 6680
mp 6430 6681 1689
mp 6587 1689 6682
intro 6683
gen 6684
mp 6432 6562 6685
intro 6686
dne 6687
mp 6396 1689 6688
intro 6689
gen 6690
mp 6275 6371 6691
intro 6692
dne 6693
intro 6694
mp 6232 1689 1689
intro 6696
intro 6697
mp 6234 1689 6698
intro 6699
dne 6700
mp 6232 6695 6701
intro 6702
mp 6226 1689 1689
intro 6704
intro 6705
mp 6234 1689 6706
intro 6707
dne 6708
mp 6226 6703 6709
intro 6710
mp 6235 1689 1689
intro 6712
intro 6713
mp 6237 1689 6714
intro 6715
dne 6716
mp 6235 6711 6717
intro 6718
mp 235 1689 1689
intro 6720
intro 6721
mp 6237 1689 6722
intro 6723
dne 6724
mp 235 6719 6725
intro 6726
mp 6238 6727 1689
mp 6269 1689 6728
intro 6729
gen 6730
mp 6240 6256 6731
intro 6732
dne 6733
gen 6734
gen 6735
gen 6736
gen 6737
mp 999 6223 6738
intro 6739
= 169 127
imp 6741 89
all 6742
imp 6743 89
imp 982 6423
imp 6744 6745
all 6746
all 6747
imp 6748 89
all 6749
imp 6750 89
imp 705 6751
all 6752
= 25 17
imp 6754 89
all 6755
imp 6756 89
spec 6752 5 1689
spec 92 5 1689
mp 6757 6758 6759
intro 6760
= 169 245
imp 6762 89
all 6763
imp 6764 89
imp 6765 6745
all 6766
all 6767
imp 6768 89
all 6769
imp 6770 89
imp 802 6771
imp 6752 6772
all 6773
= 2 17
imp 6775 89
all 6776
imp 6777 89
imp 460 935
all 6779
all 6780
imp 6781 89
all 6782
imp 6783 89
imp 6778 6784
ind 6752
= 0 384
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 382 6791
imp 6792 89
imp 5099 6793
imp 460 6794
all 6795
all 6796
spec 6782 0 1689
= 169 17
imp 6799 89
all 6800
imp 6801 89
spec 181 5 1689
= 269 0
imp 6804 89
all 6805
imp 6806 89
imp 97 5411
imp 6807 6808
= 246 17
imp 6810 89
all 6811
imp 6812 89
= 246 5
imp 6814 89
all 6815
imp 6816 89
imp 108 6817
imp 6813 6818
all 6819
spec 125 6 1689
spec 6820 0 6821
spec 6809 5 6822
mp 460 6823 1689
spec 97 5 1689
mp 6778 6824 6825
mp 6802 6803 6826
intro 6827
dne 6828
intro 6829
intro 6830
gen 6831
gen 6832
mp 6797 6798 6833
intro 6834
intro 6835
mp 6785 6786 6836
mp 705 1689 1689
= 169 248
imp 6839 89
all 6840
imp 6841 89
imp 1015 893
imp 6842 6843
all 6844
all 6845
imp 6846 89
all 6847
imp 6848 89
imp 5439 89
all 6850
imp 982 89
all 6852
imp 6853 89
= 1006 384
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 382 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
all 6864
spec 537 247 1689
spec 6865 127 6866
spec 6854 5 6867
imp 5505 6501
imp 544 6869
all 6870
all 6871
imp 6872 89
all 6873
imp 6874 89
* 245 247
s 6876
= 169 6877
imp 6878 89
all 6879
imp 6880 89
* 1 6877
+ 6882 17
= 5 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6881 6888
imp 6889 89
imp 6624 6501
imp 966 6891
all 6892
all 6893
imp 6894 89
imp 6890 6895
imp 6896 89
imp 6897 89
all 6898
= 231 247
imp 6900 89
all 6901
imp 6902 89
= 59 539
imp 6904 89
all 6905
imp 6906 89
imp 3012 6907
imp 235 6908
all 6909
* 248 539
s 6911
= 169 6912
imp 6913 89
all 6914
imp 6915 89
* 1 6912
+ 6917 17
= 5 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6916 6923
imp 6924 89
= 539 1008
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 1005 6930
imp 6931 89
= 112 1008
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 1005 6937
imp 6938 89
imp 6932 6939
imp 580 6940
all 6941
all 6942
imp 6943 89
imp 6925 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 3012 6949
imp 6910 6950
imp 6903 6951
= 231 539
imp 6953 89
all 6954
imp 6955 89
= 59 576
imp 6957 89
all 6958
imp 6959 89
imp 705 6960
imp 235 6961
all 6962
= 5 6025
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 6024 6968
imp 6969 89
= 576 5498
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 5496 6975
imp 6976 89
= 112 5498
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 5496 6982
imp 6983 89
imp 6977 6984
imp 871 6985
all 6986
all 6987
imp 6988 89
imp 6970 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6439 6994
imp 6963 6995
imp 6956 6996
all 6997
= 973 879
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 877 7003
imp 7004 89
imp 7005 893
imp 871 7006
all 7007
all 7008
imp 7009 89
imp 867 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 705 7015
imp 860 7016
imp 309 7017
all 7018
all 7019
spec 909 5 1689
spec 7020 112 7021
spec 6998 17 7022
spec 6952 1 7023
mp 743 7024 1689
= 8 576
imp 7026 89
all 7027
imp 7028 89
imp 7029 6907
imp 235 7030
spec 7031 1 1689
mp 235 7032 1689
= 128 539
imp 7034 89
all 7035
imp 7036 89
= 25 247
imp 7038 89
all 7039
imp 7040 89
imp 6280 108
imp 7041 7042
spec 125 1 1689
spec 124 112 7044
spec 7043 247 7045
mp 747 7046 1689
mp 7037 7047 1689
mp 6439 7033 7048
intro 7049
intro 7050
gen 7051
mp 754 7025 7052
= 1572 127
imp 7054 89
all 7055
imp 7056 89
imp 6316 108
imp 5645 7058
spec 124 539 7044
spec 7059 112 7060
* 245 576
s 7062
= 7 7063
imp 7064 89
all 7065
imp 7066 89
* 1 7063
+ 7068 5
= 973 7069
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
imp 7067 7074
imp 7075 89
= 8 973
imp 7077 89
all 7078
imp 7079 89
imp 7076 7080
= 8 1006
imp 7082 89
all 7083
imp 7084 89
imp 1015 7085
all 7086
= 8 1107
imp 7088 89
all 7089
imp 7090 89
imp 6013 7091
all 7092
all 7093
spec 914 539 1689
spec 7094 247 7095
spec 7087 17 7096
spec 7081 1 7097
mp 5439 7098 1689
mp 7029 7061 7099
mp 7057 7100 1689
mp 747 7053 7101
imp 5528 6939
imp 4860 7103
all 7104
all 7105
imp 7106 89
all 7107
imp 7108 89
spec 7107 1 1689
= 5 247
imp 7111 89
= 269 576
imp 7113 89
all 7114
imp 7115 89
= 539 6151
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 6150 7121
imp 7122 89
= 127 6151
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 6150 7128
imp 7129 89
imp 7123 7130
imp 7116 7131
= 247 5498
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 5496 7137
imp 7138 89
imp 6977 7139
imp 1187 7140
all 7141
spec 7142 5 1689
spec 7132 1 7143
mp 966 7144 1689
* 268 1107
s 7146
= 7 7147
imp 7148 89
all 7149
imp 7150 89
* 1 7147
+ 7152 5
= 1250 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 7151 7158
imp 7159 89
imp 7160 7123
imp 7116 7161
imp 5552 6977
imp 1187 7163
all 7164
spec 7165 5 1689
spec 7162 1 7166
mp 966 7167 1689
mp 5505 7168 1689
mp 6624 7145 7169
intro 7170
spec 5647 247 5648
spec 5654 247 5655
mp 544 7173 1689
mp 4344 7172 7174
mp 7112 7175 1689
mp 966 7171 7176
mp 6501 1689 7177
intro 7178
* 6 973
s 7180
= 169 7181
imp 7182 89
all 7183
imp 7184 89
* 1 7181
+ 7186 17
= 127 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7185 7192
imp 7193 89
subst 4903 5 247 1689 4905
* 540 1006
s 7196
= 7 7197
imp 7198 89
all 7199
imp 7200 89
* 1 7197
+ 7202 5
= 1107 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7201 7208
imp 7209 89
* 1093 973
s 7211
= 7 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 5
= 127 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
= 246 7197
imp 7226 89
all 7227
imp 7228 89
+ 7202 127
= 1107 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 7229 7235
imp 7236 89
* 1093 1107
s 7238
= 1117 7239
imp 7240 89
all 7241
imp 7242 89
* 1 7239
+ 7244 247
= 1250 7245
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 7243 7250
imp 7251 89
= 7 7239
imp 7253 89
all 7254
imp 7255 89
+ 7244 5
= 1250 7257
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 7256 7262
imp 7263 89
imp 7264 3164
imp 7252 7265
* 1293 1250
s 7267
= 169 7268
imp 7269 89
all 7270
imp 7271 89
* 1 7268
+ 7273 17
= 1155 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7272 7279
imp 7280 89
= 7 7268
imp 7282 89
all 7283
imp 7284 89
+ 7273 5
= 1155 7286
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 7285 7291
imp 7292 89
imp 7293 104
imp 7281 7294
all 7295
* 268 1155
s 7297
= 169 7298
imp 7299 89
all 7300
imp 7301 89
* 1 7298
+ 7303 17
= 1118 7304
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 7302 7309
imp 7310 89
= 7 7298
imp 7312 89
all 7313
imp 7314 89
+ 7303 5
= 1118 7316
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 7315 7321
imp 7322 89
imp 7323 104
imp 7311 7324
all 7325
all 7326
= 1147 413
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 411 7332
imp 7333 89
= 1147 425
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 424 7339
imp 7340 89
imp 7341 104
imp 7334 7342
all 7343
all 7344
all 7345
spec 438 1006 1689
spec 7346 973 7347
spec 7327 247 7348
spec 7296 112 7349
spec 7266 1 7350
mp 7237 7351 1689
mp 7210 7352 1689
subst 7225 112 1 7353 1689
intro 7354
* 6 1107
s 7356
= 169 7357
imp 7358 89
all 7359
imp 7360 89
* 1 7357
+ 7362 17
= 1250 7363
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7361 7368
imp 7369 89
subst 1915 247 5 7195 2401
subst 7370 5 247 7371 1689
mp 7210 7355 7372
subst 7194 247 5 7195 7373
mp 6501 1689 7374
intro 7375
mp 7112 7179 7376
intro 7377
dne 7378
intro 7379
intro 7380
gen 7381
gen 7382
mp 6872 7110 7383
intro 7384
intro 7385
mp 6894 1689 1689
intro 7387
intro 7388
mp 6896 1689 7389
intro 7390
dne 7391
mp 6894 7386 7392
intro 7393
mp 6890 1689 1689
intro 7395
intro 7396
mp 6896 1689 7397
intro 7398
dne 7399
mp 6890 7394 7400
intro 7401
mp 6897 7402 1689
mp 7109 1689 7403
intro 7404
gen 7405
mp 6899 7102 7406
intro 7407
dne 7408
mp 6875 1689 7409
intro 7410
gen 7411
mp 6851 6868 7412
intro 7413
dne 7414
mp 6849 1689 7415
intro 7416
gen 7417
mp 6750 6838 7418
intro 7419
dne 7420
intro 7421
= 25 168
imp 7423 89
all 7424
imp 7425 89
imp 186 108
imp 7426 7427
spec 124 193 7044
spec 7428 17 7429
spec 102 1 1689
mp 102 7430 7431
mp 802 7432 1689
mp 705 7422 7433
intro 7434
intro 7435
gen 7436
mp 6774 6837 7437
mp 6753 6761 7438
intro 7439
intro 7440
intro 7441
gen 7442
gen 7443
gen 7444
gen 7445
mp 948 6740 7446
intro 7447
mp 388 1689 1689
intro 7449
intro 7450
mp 390 1689 7451
intro 7452
dne 7453
+ 5 383
= 7455 127
spec 7039 383 1689
* 5 407
+ 17 7458
= 7459 1
subst 2404 127 384 1689 2811
= 25 42
spec 15 5 1689
spec 7462 383 7463
subst 7460 384 127 7461 7464
mp 7456 7457 7465
intro 7466
mp 7041 1689 7467
intro 7468
gen 7469
mp 387 7454 7470
intro 7471
dne 7472
intro 7473
gen 7474
gen 7475
gen 7476
gen 7477
mp 915 7448 7478
intro 7479
* 6 247
s 7481
* 7482 1
* 6877 17
s 7484
= 7483 7485
imp 7486 89
all 7487
imp 7488 89
imp 313 7489
all 7490
imp 7491 89
all 7492
imp 204 751
imp 235 7494
all 7495
* 6 539
s 7497
* 7498 1
* 5426 17
s 7500
= 7499 7501
imp 7502 89
all 7503
imp 7504 89
imp 802 7505
all 7506
imp 7507 89
all 7508
imp 7509 89
imp 7496 7510
imp 743 7511
spec 819 17 1689
spec 7512 5 7513
mp 309 7514 1689
mp 860 7515 1689
= 269 6877
imp 7517 89
all 7518
imp 7519 89
+ 6882 112
= 5 7521
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 7520 7526
imp 7527 89
imp 982 6501
imp 966 7529
all 7530
all 7531
imp 7532 89
imp 7528 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
* 407 5
s 7539
* 406 247
+ 7541 17
* 7540 7542
+ 247 7543
= 7544 413
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 411 7549
imp 7550 89
* 6912 112
s 7552
* 6911 576
+ 7554 127
* 7553 7555
+ 576 7556
= 7557 879
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 877 7562
imp 7563 89
imp 886 7564
imp 871 7565
all 7566
all 7567
imp 7568 89
imp 7551 7569
imp 7570 89
s 392
* 377 127
+ 7573 5
* 7572 7574
+ 127 7575
spec 7536 7576 1689
= 25 406
imp 7578 89
all 7579
imp 7580 89
imp 121 5653
spec 175 5 1689
spec 7582 377 7583
= 128 406
imp 7585 89
all 7586
imp 7587 89
= 25 127
imp 7589 89
all 7590
imp 7591 89
= 113 247
imp 7593 89
all 7594
imp 7595 89
imp 6280 121
imp 7596 7597
= 128 17
imp 7599 89
all 7600
imp 7601 89
imp 108 919
imp 7602 7603
all 7604
spec 125 5 1689
spec 7605 112 7606
spec 7598 377 7607
mp 7592 7608 1689
+ 5305 1
= 7610 406
imp 7611 89
all 7612
imp 7613 89
= 128 5305
imp 7615 89
all 7616
imp 7617 89
* 51 247
= 6276 7619
imp 7620 89
all 7621
imp 7622 89
+ 7619 1
= 7624 5
imp 7625 89
all 7626
imp 7627 89
imp 7628 6280
imp 7623 7629
= 1101 17
imp 7631 89
all 7632
imp 7633 89
imp 108 6287
imp 7634 7635
all 7636
spec 125 112 1689
spec 7637 5282 7638
spec 7630 377 7639
= 112 5282
imp 3164 6280
spec 110 112 1689
spec 7642 5282 7643
= 1 5305
spec 56 112 1689
refl 5282
law 7647
subst 7645 5282 112 7646 7648
mp 7641 7644 7649
mp 7618 7640 7650
= 128 127
imp 7652 89
all 7653
imp 7654 89
= 7624 253
imp 7656 89
all 7657
imp 7658 89
imp 6280 7659
imp 4914 7660
= 231 248
imp 7662 89
all 7663
imp 7664 89
+ 5320 1
= 7666 584
imp 7667 89
all 7668
imp 7669 89
imp 108 7670
imp 7665 7671
all 7672
= 7666 148
imp 7674 89
all 7675
imp 7676 89
imp 108 7677
imp 309 7678
all 7679
all 7680
spec 157 51 1689
spec 7681 168 7682
spec 7673 112 7683
spec 7661 112 7684
mp 4910 7685 4923
spec 92 112 1689
mp 7655 7686 7687
mp 7614 7651 7688
mp 7588 7609 7689
mp 7581 7584 7690
mp 411 1689 7691
* 1 7574
+ 7693 127
* 7694 378
+ 7695 5
= 7576 7696
spec 7546 7694 1689
s 834
* 7699 7542
+ 247 7700
* 1 7542
+ 7702 247
* 7703 407
+ 7704 17
= 7701 7705
* 6877 1
s 7707
* 6876 539
+ 7709 5
* 7708 7710
+ 539 7711
* 1 7710
+ 7713 539
* 7714 6877
+ 7715 5
= 7712 7716
all 7717
* 6912 1
s 7719
* 6911 17
+ 7721 5
* 7720 7722
+ 17 7723
* 1 7722
+ 7725 17
* 7726 6912
+ 7727 5
= 7724 7728
all 7729
all 7730
spec 832 377 1689
spec 7731 127 7732
spec 7718 5 7733
spec 7706 1 7734
mp 7697 7698 7735
intro 7736
mp 7548 7692 7737
intro 7738
mp 7551 1689 7739
* 873 1
= 7741 7556
imp 7742 89
all 7743
imp 7744 89
* 5988 1
= 7746 5
imp 7747 89
all 7748
imp 7749 89
+ 973 5
= 7751 6025
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 6024 7756
imp 7757 89
imp 7750 7758
imp 6032 7759
+ 7709 112
* 7485 7761
= 169 6034
imp 7763 89
all 7764
imp 7765 89
+ 6039 17
= 1006 7767
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 7766 7772
imp 7773 89
* 6034 1
= 7775 5
imp 7776 89
all 7777
imp 7778 89
+ 1006 5
= 7780 7767
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
imp 7766 7785
imp 7786 89
imp 7779 7787
imp 7774 7788
all 7789
= 169 6632
imp 7791 89
all 7792
imp 7793 89
+ 6637 17
= 1107 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
imp 7794 7800
imp 7801 89
* 6632 1
= 7803 5
imp 7804 89
all 7805
imp 7806 89
+ 1107 5
= 7808 7795
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 7794 7813
imp 7814 89
imp 7807 7815
imp 7802 7816
all 7817
all 7818
= 1250 413
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 411 7824
imp 7825 89
+ 1250 5
= 7827 413
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 411 7832
imp 7833 89
imp 838 7834
imp 7826 7835
all 7836
all 7837
all 7838
spec 852 539 1689
spec 7839 247 7840
spec 7819 5 7841
spec 7790 1 7842
spec 7760 7762 7843
mp 886 7844 1689
= 7741 7553
imp 7846 89
all 7847
imp 7848 89
* 540 576
s 7850
* 7851 127
s 7852
= 7746 7853
imp 7854 89
all 7855
imp 7856 89
* 7853 5
= 7746 7858
imp 7859 89
all 7860
imp 7861 89
imp 7857 7862
= 7775 17
imp 7864 89
all 7865
imp 7866 89
= 7775 69
imp 7868 89
all 7869
imp 7870 89
imp 7867 7871
all 7872
spec 690 7482 1689
spec 7873 7485 7874
spec 7863 7761 7875
= 7 539
imp 7877 89
all 7878
imp 7879 89
* 6 576
s 7881
* 7882 1
= 7883 7853
imp 7884 89
all 7885
imp 7886 89
imp 7880 7887
spec 7888 5 1689
mp 871 7889 1689
mp 7849 7876 7890
mp 7745 7845 7891
intro 7892
intro 7893
gen 7894
gen 7895
mp 7568 7740 7896
intro 7897
mp 7571 7577 7898
intro 7899
mp 7538 1689 7900
intro 7901
gen 7902
mp 7493 7516 7903
intro 7904
dne 7905
intro 7906
intro 7907
intro 7908
gen 7909
gen 7910
gen 7911
gen 7912
mp 910 7480 7913
intro 7914
mp 411 1689 1689
intro 7916
intro 7917
mp 419 1689 7918
intro 7919
dne 7920
mp 411 1689 7921
mp 417 1689 1689
intro 7923
intro 7924
mp 419 1689 7925
intro 7926
dne 7927
+ 539 17
= 7929 7521
imp 7930 89
all 7931
imp 7932 89
= 7707 17
imp 7934 89
all 7935
+ 6917 127
= 4260 7937
imp 7938 89
all 7939
imp 7940 89
* 8 6877
+ 7942 112
= 7929 7943
spec 7939 8 1689
* 18 6912
+ 7946 127
= 6554 7947
* 5 6877
+ 7949 112
subst 2079 539 7950 1689 2225
* 17 6912
+ 7952 127
+ 7953 1
= 7954 7947
= 1 112
* 6912 5
= 1 7957
refl 7707
law 7959
subst 7958 7707 17 1689 7960
refl 17
law 7962
subst 7956 17 7707 7961 7963
+ 7953 7957
= 7965 1
* 127 247
* 1 7967
* 5 7967
+ 3190 112
+ 7969 7970
+ 5 7971
+ 1913 7972
+ 7968 7973
+ 1 7974
= 1 7947
= 7947 1
+ 7969 3190
+ 5 7978
+ 1913 7979
+ 7968 7980
+ 1 7981
+ 7982 112
* 247 539
* 5 7984
* 17 7984
+ 7986 3192
+ 17 7987
+ 4177 7988
+ 7985 7989
+ 5 7990
+ 7991 127
= 7992 1
+ 7981 112
+ 1 7994
+ 7990 127
+ 5 7996
= 7997 8
= 7996 1
+ 7980 112
+ 7968 8000
+ 7989 127
+ 7985 8002
+ 7985 1
= 8003 8004
= 8002 1
+ 7979 112
+ 1913 8007
+ 7988 127
+ 4177 8009
+ 4177 1
= 8010 8011
= 8009 1
+ 7978 112
+ 5 8014
+ 7987 127
+ 17 8016
= 8017 25
+ 7987 1
+ 3192 1
+ 7986 8020
= 8019 8021
* 539 576
* 112 8023
+ 8024 5
+ 8025 1
+ 8024 8
= 8026 8027
all 8028
spec 23 7969 1689
spec 8029 3190 8030
spec 8022 112 8031
refl 8015
law 8033
subst 8018 8014 7971 8032 8034
+ 7988 1
+ 17 8019
= 8036 8037
+ 112 8
= 159 8039
all 8040
spec 23 5 1689
spec 8041 7978 8042
spec 8038 112 8043
subst 8013 8015 7972 8035 8044
refl 8008
law 8046
subst 8012 8007 7972 8045 8047
+ 7989 1
+ 4177 8036
= 8049 8050
+ 4179 5
+ 8052 1
+ 4179 8
= 8053 8054
all 8055
spec 23 1913 1689
spec 8056 7979 8057
spec 8051 112 8058
subst 8006 8008 7973 8048 8059
refl 8001
law 8061
subst 8005 8000 7973 8060 8062
+ 7990 1
+ 7985 8049
= 8064 8065
* 17 8023
+ 8067 5
+ 8068 1
+ 8067 8
= 8069 8070
all 8071
spec 23 7968 1689
spec 8072 7980 8073
spec 8066 112 8074
subst 7999 8001 7974 8063 8075
refl 7995
law 8077
subst 7998 7994 7974 8076 8078
+ 7991 1
+ 5 8064
= 8080 8081
spec 23 1 1689
spec 22 7981 8083
spec 8082 112 8084
subst 7993 7995 7975 8079 8085
= 7947 4710
= 7946 1
+ 7967 247
+ 51 8089
* 13 8090
+ 5 17
+ 7984 539
+ 51 8093
* 8092 8094
= 8095 1
+ 7968 1913
+ 1 8097
+ 8098 7979
+ 7985 4177
+ 5 8100
+ 8101 7988
= 8102 1
+ 8097 7979
+ 1 8104
+ 8100 7988
+ 5 8106
= 8107 8
+ 8100 1
+ 7985 8011
= 8109 8110
spec 8072 1913 8073
spec 8111 7979 8112
refl 8105
law 8114
subst 8108 8104 7981 8113 8115
+ 8101 1
+ 5 8109
= 8117 8118
spec 22 8097 8083
spec 8119 7979 8120
subst 8103 8105 7982 8116 8121
* 1 8090
* 5 8090
+ 8123 8124
* 5 8094
* 17 8094
+ 8126 8127
= 8128 1
+ 8098 8124
+ 8101 8127
= 8131 8117
= 8127 1
* 5 51
* 5 8089
+ 8134 8135
* 17 51
* 17 8093
+ 8137 8138
= 8139 1
+ 5 8135
+ 17 8138
= 8142 25
+ 7984 1
* 17 8144
+ 7986 70
= 8145 8146
* 112 8
+ 148 679
= 8148 8149
all 8150
spec 74 5 1689
spec 8151 7967 8152
spec 8147 247 8153
refl 8141
law 8155
subst 8143 8135 7978 8154 8156
+ 1 8138
= 8139 8158
spec 53 5 1689
refl 8136
law 8161
subst 8159 8134 5 8160 8162
subst 8140 8141 7979 8157 8163
* 17 231
+ 8137 70
= 8165 8166
spec 8151 51 8152
spec 8167 8089 8168
subst 8133 8136 7979 8164 8169
refl 8130
law 8171
subst 8132 8124 7979 8170 8172
+ 1 8127
= 8128 8174
= 8126 1
* 1 8089
+ 52 8177
* 5 8093
+ 8134 8179
= 8180 1
+ 1 8177
+ 5 8179
= 8183 8
* 5 8144
+ 7985 59
= 8185 8186
spec 74 1 1689
spec 73 7967 8188
spec 8187 247 8189
refl 8182
law 8191
subst 8184 8177 8097 8190 8192
+ 1 8179
= 8180 8194
spec 53 1 1689
refl 8178
law 8197
subst 8195 52 1 8196 8198
subst 8181 8182 8098 8193 8199
* 5 231
+ 8134 59
= 8201 8202
spec 73 51 8188
spec 8203 8089 8204
subst 8176 8178 8098 8200 8205
refl 8125
law 8207
subst 8175 8123 8098 8206 8208
subst 8129 8130 8099 8173 8209
* 8092 1
+ 59 70
= 8211 8212
spec 80 1 1689
spec 79 5 8214
spec 8213 8090 8215
subst 8096 8125 8099 8210 8216
subst 8096 8099 7982 8122 8217
* 13 6877
* 8092 6912
= 8220 8211
= 6912 1
+ 8089 51
+ 8093 51
= 8224 1
+ 51 247
+ 7967 8226
+ 7984 231
+ 51 8144
= 8228 8229
+ 8023 8
+ 8023 1
+ 5 8232
= 8231 8233
all 8234
spec 34 7967 1689
spec 8235 51 8236
spec 8230 247 8237
+ 247 51
+ 7967 8239
+ 539 51
+ 7984 8241
= 8242 8144
+ 1 539
= 1101 8244
spec 15 247 1689
spec 8245 51 8246
refl 8240
law 8248
subst 8243 8239 8226 8247 8249
+ 8093 1
+ 7984 1101
= 8251 8252
+ 8023 5
+ 8254 1
= 8255 8231
all 8256
spec 23 7967 1689
spec 8257 247 8258
spec 8253 51 8259
subst 8225 8240 8227 8250 8260
subst 8225 8227 8090 8238 8261
s 8089
= 1 8224
+ 8089 0
s 8265
+ 8093 0
s 8267
= 8268 193
add0 8089
law 8270
refl 8266
law 8272
subst 8269 8265 8089 8271 8273
addS 8089 0
law 8275
subst 8225 8266 8263 8274 8276
refl 8223
law 8278
subst 8264 8223 8263 8277 8279
= 6912 193
= 6911 1
+ 51 127
* 8283 247
* 8226 539
= 8285 1
+ 247 7967
spec 8245 7967 8246
+ 7619 7967
* 51 539
+ 8290 7984
+ 1 7984
= 8291 8292
spec 56 247 1689
refl 8289
law 8295
subst 8293 7619 247 8294 8296
* 8226 1
* 247 1
+ 55 8299
= 8298 8300
+ 51 5
* 8302 1
+ 55 59
= 8303 8304
all 8305
spec 80 51 1689
spec 8306 127 8307
spec 8301 247 8308
subst 8286 8289 8287 8297 8309
subst 8286 8287 8089 8288 8310
= 6911 3183
= 248 1
+ 127 51
= 6276 4715
spec 15 127 1689
spec 8315 51 8316
= 1 8239
= 8239 1
+ 127 0
s 8320
+ 247 0
s 8322
= 8323 193
add0 127
law 8325
refl 8321
law 8327
subst 8324 8320 127 8326 8328
addS 127 0
law 8330
subst 8319 8321 245 8329 8331
refl 8314
law 8333
subst 8318 8314 245 8332 8334
subst 8313 8314 8283 8317 8335
refl 6876
law 8337
subst 8312 245 8283 8336 8338
subst 8282 8284 8089 8311 8339
refl 6877
law 8341
subst 8281 6876 8089 8340 8342
subst 8222 8263 8223 8280 8343
subst 8222 8223 8090 8262 8344
refl 8219
law 8346
subst 8221 6877 8090 8345 8347
= 7946 6917
spec 7462 1 7463
refl 7942
law 8351
subst 8349 8 13 8350 8352
subst 8088 8219 8091 8348 8353
subst 8088 8091 7982 8218 8354
refl 7943
law 8356
subst 8087 7942 7982 8355 8357
subst 7977 7983 7975 8086 8358
subst 7976 7943 7975 8359 8357
+ 7972 8098
+ 3192 127
+ 7986 8362
+ 17 8363
+ 8364 8101
= 8365 1
+ 1913 7971
+ 7968 8367
+ 1 8368
+ 5 8369
+ 4177 8363
+ 7985 8371
+ 5 8372
+ 17 8373
= 8374 1
+ 5 8368
+ 1 8376
+ 17 8372
+ 5 8378
= 8379 8
= 8378 1
+ 5 8367
+ 7968 8382
+ 17 8371
+ 7985 8384
= 8385 8004
+ 17 8011
+ 4177 25
= 8387 8388
+ 5 113
= 8039 8390
all 8391
spec 34 5 1689
spec 8392 1913 8393
spec 8389 7971 8394
refl 8383
law 8396
subst 8386 8382 7973 8395 8397
+ 17 8004
+ 7985 25
= 8399 8400
spec 8392 7968 8393
spec 8401 8367 8402
subst 8381 8383 7974 8398 8403
refl 8377
law 8405
subst 8380 8376 7974 8404 8406
spec 8392 1 8393
spec 32 8368 8408
subst 8375 8377 7975 8407 8409
+ 7971 8098
+ 5 8411
+ 8363 8101
+ 17 8413
= 8414 25
= 8413 1
+ 1913 7970
+ 7968 8417
+ 1 8418
+ 7969 8419
+ 4177 8362
+ 7985 8421
+ 5 8422
+ 7986 8423
= 8424 1
+ 7969 8418
+ 1 8426
+ 7986 8422
+ 5 8428
= 8429 8
= 8428 1
+ 7969 8417
+ 7968 8432
+ 7986 8421
+ 7985 8434
= 8435 8004
+ 7986 8011
+ 7986 1
+ 4177 8438
= 8437 8439
+ 8024 1
+ 5 8441
= 8027 8442
all 8443
spec 34 7969 1689
spec 8444 1913 8445
spec 8440 7970 8446
refl 8433
law 8448
subst 8436 8432 8367 8447 8449
+ 7986 8004
+ 7985 8438
= 8451 8452
spec 8444 7968 8445
spec 8453 8417 8454
subst 8431 8433 8368 8450 8455
refl 8427
law 8457
subst 8430 8426 8368 8456 8458
+ 7986 8
+ 5 8438
= 8460 8461
spec 8444 1 8445
spec 8462 8418 8463
subst 8425 8427 8369 8459 8464
+ 7970 8098
+ 7969 8466
+ 8362 8101
+ 7986 8468
= 8469 8438
= 8468 1
+ 1913 112
+ 7968 8472
+ 1 8473
+ 3190 8474
+ 4177 127
+ 7985 8476
+ 5 8477
+ 3192 8478
= 8479 1
+ 3190 8473
+ 1 8481
+ 3192 8477
+ 5 8483
= 8484 8
= 8483 1
+ 3190 8472
+ 7968 8487
+ 3192 8476
+ 7985 8489
= 8490 8004
+ 3192 8011
+ 4177 8020
= 8492 8493
* 112 576
+ 8495 8
+ 8495 1
+ 5 8497
= 8496 8498
all 8499
spec 34 3190 1689
spec 8500 1913 8501
spec 8494 112 8502
refl 8488
law 8504
subst 8491 8487 8417 8503 8505
+ 3192 8004
+ 7985 8020
= 8507 8508
spec 8500 7968 8501
spec 8509 8472 8510
subst 8486 8488 8418 8506 8511
refl 8482
law 8513
subst 8485 8481 8418 8512 8514
+ 3192 8
+ 5 8020
= 8516 8517
spec 8500 1 8501
spec 8518 8473 8519
subst 8480 8482 8419 8515 8520
+ 112 8098
+ 3190 8522
+ 127 8101
+ 3192 8524
= 8525 8020
= 8524 1
+ 112 8097
+ 1 8528
+ 127 8100
+ 5 8530
= 8531 8
= 8530 1
+ 112 1913
+ 7968 8534
+ 127 4177
+ 7985 8536
= 8537 8004
= 128 4710
spec 15 112 1689
spec 8539 1913 8540
refl 8535
law 8542
subst 8538 8534 8472 8541 8543
+ 127 8004
+ 7985 128
= 8545 8546
+ 247 8
+ 5 6276
= 8548 8549
all 8550
spec 34 112 1689
spec 8551 7968 8552
spec 8547 1913 8553
subst 8533 8535 8473 8544 8554
refl 8529
law 8556
subst 8532 8528 8473 8555 8557
+ 127 8
+ 5 128
= 8559 8560
spec 8551 1 8552
spec 8561 8097 8562
subst 8527 8529 8474 8558 8563
refl 8523
law 8565
subst 8526 8522 8474 8564 8566
+ 8362 1
+ 3192 128
= 8568 8569
+ 8495 5
+ 8571 1
= 8572 8496
all 8573
spec 23 3190 1689
spec 8574 112 8575
spec 8570 8098 8576
subst 8471 8523 8475 8567 8577
subst 8471 8475 8419 8521 8578
refl 8467
law 8580
subst 8470 8466 8419 8579 8581
+ 8363 1
+ 7986 8568
= 8583 8584
spec 8029 7970 8030
spec 8585 8098 8586
subst 8416 8467 8420 8582 8587
subst 8416 8420 8369 8465 8588
refl 8412
law 8590
subst 8415 8411 8369 8589 8591
+ 8364 1
+ 17 8583
= 8593 8594
spec 8041 7971 8042
spec 8595 8098 8596
subst 8366 8412 8370 8592 8597
subst 8366 8370 7975 8410 8598
+ 7972 7707
+ 8364 7957
= 8601 8593
= 7957 1
* 8090 1
* 8094 5
= 8605 1
* 8089 1
+ 55 8607
* 8093 5
+ 442 8609
= 8610 1
+ 1 8607
+ 5 8609
= 8613 8
= 8609 1
* 7967 1
+ 8616 8299
* 7984 5
+ 8618 4185
= 8619 1
+ 7968 8299
+ 7985 4185
= 8622 8004
spec 3184 1 3185
refl 8621
law 8625
subst 8623 8299 1913 8624 8626
+ 1 4185
= 8619 8628
= 8618 1
* 127 1913
* 247 4177
= 8632 1
* 1 127
* 8634 247
* 3190 1
* 5 8299
= 8636 8637
spec 86 1 1689
spec 85 127 8639
spec 8638 247 8640
* 127 1
* 8642 247
* 3203 539
= 8644 3183
= 8299 1913
spec 66 127 1689
spec 8646 1 8647
refl 8643
law 8649
subst 8645 8642 8634 8648 8650
= 1 8644
* 3203 1
* 247 59
= 8653 8654
* 4185 1
* 539 59
= 8656 8657
all 8658
spec 86 127 1689
spec 8659 1 8660
spec 8655 247 8661
subst 8652 8643 8631 8662 8650
subst 8633 8643 8635 8651 8663
subst 8633 8635 7968 8641 8664
* 127 8299
* 247 4185
= 8667 8299
refl 8666
law 8669
subst 8668 8299 1913 8624 8670
* 7984 1
* 247 3156
= 8672 8673
spec 8659 247 8660
spec 8674 1 8675
subst 8630 8666 8631 8671 8676
subst 8630 8631 7968 8665 8677
refl 8617
law 8679
subst 8629 8616 7968 8678 8680
subst 8620 8621 8097 8627 8681
* 8093 1
+ 8672 3156
= 8683 8684
* 8254 1
* 8023 1
+ 8687 59
= 8686 8688
all 8689
spec 80 7967 1689
spec 8690 247 8691
spec 8685 1 8692
subst 8615 8617 8097 8682 8693
refl 8612
law 8695
subst 8614 8607 8097 8694 8696
+ 1 8609
= 8610 8698
spec 56 1 1689
refl 8608
law 8701
subst 8699 55 1 8700 8702
subst 8611 8612 8098 8697 8703
* 8094 1
+ 55 8683
= 8705 8706
spec 8306 8089 8307
spec 8707 1 8708
subst 8606 8608 8098 8704 8709
= 7957 64
subst 8711 6877 8090 8345 7960
subst 8603 8604 8098 8710 8712
refl 8600
law 8714
subst 8602 7707 8098 8713 8715
+ 1 7957
= 7965 8717
= 7953 1
= 7953 4710
= 7952 1
= 7952 70
refl 7949
law 8723
subst 8722 6877 8090 8345 8724
subst 8721 8124 7979 8170 8725
refl 7950
law 8727
subst 8720 7949 7979 8726 8728
subst 8719 8007 7972 8045 8729
+ 7950 7707
refl 8731
law 8732
subst 8718 7950 7972 8730 8733
subst 7966 8600 8361 8716 8734
subst 7966 8361 7975 8599 8735
subst 7966 7975 7943 8360 8736
subst 7955 7707 17 7964 8737
subst 7948 7950 539 7951 8738
mp 7944 7945 8739
intro 8740
mp 7941 1689 8741
intro 8742
gen 8743
mp 7936 1689 8744
intro 8745
dne 8746
mp 7933 1689 8747
intro 8748
gen 8749
mp 416 7928 8750
intro 8751
dne 8752
mp 843 7922 8753
intro 8754
intro 8755
intro 8756
gen 8757
gen 8758
gen 8759
gen 8760
gen 8761
mp 853 7915 8762
intro 8763
* 949 275
+ 112 8765
= 8766 1
* 1 2066
* 1 3175
* 112 112
* 17 8770
* 1 8771
+ 17 3175
+ 5 8773
+ 8772 8774
+ 8769 8775
+ 8768 8776
+ 64 8777
* 5 275
+ 8779 112
* 8780 245
+ 8781 17
= 1 8782
= 8782 1
+ 8772 8773
+ 8769 8785
+ 8768 8786
+ 64 8787
+ 8788 5
* 17 127
* 5 8790
* 112 127
* 5 8792
* 127 127
* 112 8794
* 5 8795
+ 112 8792
+ 8796 8797
+ 8793 8798
+ 8791 8799
+ 3173 8800
+ 8801 17
= 8802 1
+ 8787 5
+ 64 8804
+ 8800 17
+ 3173 8806
+ 3173 1
= 8807 8808
= 8806 1
+ 8786 5
+ 8768 8811
+ 8799 17
+ 8791 8813
+ 8791 1
= 8814 8815
= 8813 1
+ 8785 5
+ 8769 8818
+ 8798 17
+ 8793 8820
+ 8793 1
= 8821 8822
= 8820 1
+ 8773 5
+ 8772 8825
+ 8797 17
+ 8796 8827
+ 8796 1
= 8828 8829
= 8827 1
+ 5 3175
+ 17 8832
+ 112 25
+ 17 113
= 8834 8835
all 8561
spec 34 17 1689
spec 8837 5 8838
spec 8836 3175 8839
+ 3175 5
+ 17 8841
+ 8792 17
+ 112 8843
= 8844 113
+ 8792 1
+ 1 8792
= 8846 8847
spec 15 3175 1689
spec 8848 5 8849
refl 8842
law 8851
subst 8845 8841 8832 8850 8852
+ 8797 1
+ 112 8846
= 8854 8855
+ 6359 1
= 8857 8559
all 8858
spec 23 17 1689
spec 8859 3175 8860
spec 8856 5 8861
subst 8831 8842 8833 8853 8862
subst 8831 8833 8774 8840 8863
refl 8826
law 8865
subst 8830 8825 8774 8864 8866
+ 8798 1
+ 8796 8854
= 8868 8869
* 247 247
* 127 8871
* 17 8872
+ 8873 5
+ 8874 1
+ 8873 8
= 8875 8876
all 8877
spec 23 8772 1689
spec 8878 8773 8879
spec 8870 5 8880
subst 8824 8826 8775 8867 8881
refl 8819
law 8883
subst 8823 8818 8775 8882 8884
+ 8799 1
+ 8793 8868
= 8886 8887
* 17 7967
+ 8889 5
+ 8890 1
+ 8889 8
= 8891 8892
all 8893
spec 23 8769 1689
spec 8894 8785 8895
spec 8888 5 8896
subst 8817 8819 8776 8885 8897
refl 8812
law 8899
subst 8816 8811 8776 8898 8900
+ 8800 1
+ 8791 8886
= 8902 8903
* 112 247
* 17 8905
+ 8906 5
+ 8907 1
+ 8906 8
= 8908 8909
all 8910
spec 23 8768 1689
spec 8911 8786 8912
spec 8904 5 8913
subst 8810 8812 8777 8901 8914
refl 8805
law 8916
subst 8809 8804 8777 8915 8917
+ 8801 1
+ 3173 8902
= 8919 8920
+ 8841 1
+ 3175 8
= 8922 8923
all 8924
spec 23 64 1689
spec 8925 8787 8926
spec 8921 5 8927
subst 8803 8805 8778 8918 8928
= 8782 42
= 8781 1
+ 8769 17
+ 64 8932
+ 51 112
* 8933 8934
+ 8793 112
+ 3173 8936
* 8937 8283
= 8938 1
+ 64 8768
+ 8940 8786
+ 3173 8791
+ 8942 1
+ 3173 8815
= 8943 8944
spec 8925 8768 8926
spec 8945 8786 8946
* 64 8934
* 8932 8934
+ 8948 8949
* 3173 8283
* 8936 8283
+ 8951 8952
= 8953 1
+ 8940 8949
+ 8942 8952
= 8956 8943
= 8952 1
+ 8769 8772
+ 8959 8773
+ 8793 8796
+ 8961 1
+ 8793 8829
= 8962 8963
spec 8894 8772 8895
spec 8964 8773 8965
* 8769 8934
* 17 8934
+ 8967 8968
* 8793 8283
* 112 8283
+ 8970 8971
= 8972 1
+ 8959 8968
+ 8961 8971
= 8975 8962
= 8971 1
+ 8137 3175
* 112 51
+ 8979 8792
= 8980 8847
spec 53 17 1689
refl 8978
law 8983
subst 8981 8137 17 8982 8984
* 112 231
+ 8979 679
= 8986 8987
* 127 8
+ 284 8642
= 8989 8990
all 8991
spec 74 17 1689
spec 8992 51 8993
spec 8988 112 8994
subst 8977 8978 8773 8985 8995
refl 8974
law 8997
subst 8976 8968 8773 8996 8998
+ 1 8971
= 8972 9000
= 8970 1
* 8769 51
* 8769 112
+ 9003 9004
* 8793 51
* 8793 127
+ 9006 9007
= 9008 1
+ 8769 9004
+ 8793 9007
= 9011 8822
= 9007 1
* 3175 112
* 1 9014
* 8792 127
* 5 9016
= 9017 59
* 8792 1
* 112 8642
= 9019 9020
* 284 1
* 127 59
= 9022 9023
all 9024
spec 86 17 1689
spec 9025 112 9026
spec 9021 112 9027
refl 9015
law 9029
subst 9018 9014 8771 9028 9030
* 8793 1
* 5 9019
= 9032 9033
spec 85 3175 8639
spec 9034 112 9035
subst 9013 9015 8772 9031 9036
refl 9010
law 9038
subst 9012 9004 8772 9037 9039
+ 1 9007
= 9008 9041
spec 53 8769 1689
refl 9005
law 9044
subst 9042 9003 8769 9043 9045
subst 9009 9010 8959 9040 9046
* 8793 231
+ 9006 9032
= 9048 9049
* 8889 8
* 8889 5
* 8889 1
+ 9052 9053
= 9051 9054
all 9055
spec 74 8769 1689
spec 9056 51 9057
spec 9050 112 9058
subst 9002 9005 8959 9047 9059
refl 8969
law 9061
subst 9001 8967 8959 9060 9062
subst 8973 8974 8960 8999 9063
* 8936 1
+ 9032 679
= 9065 9066
* 8890 1
+ 9053 59
= 9068 9069
all 9070
spec 80 8769 1689
spec 9071 17 9072
spec 9067 8934 9073
subst 8958 8969 8960 9064 9074
subst 8958 8960 8786 8966 9075
refl 8955
law 9077
subst 8957 8949 8786 9076 9078
+ 1 8952
= 8953 9080
= 8951 1
* 64 51
* 64 112
+ 9083 9084
* 3173 51
* 3173 127
+ 9086 9087
= 9088 1
+ 64 9084
+ 3173 9087
= 9091 8808
* 3173 1
* 5 70
= 9093 9094
spec 85 5 8639
spec 9095 112 9096
refl 9090
law 9098
subst 9092 9084 8768 9097 9099
+ 1 9087
= 9088 9101
spec 53 64 1689
refl 9085
law 9104
subst 9102 9083 64 9103 9105
subst 9089 9090 8940 9100 9106
* 3173 231
+ 9086 9093
= 9108 9109
* 3175 8
* 3175 5
+ 9112 3239
= 9111 9113
all 9114
spec 74 64 1689
spec 9115 51 9116
spec 9110 112 9117
subst 9082 9085 8940 9107 9118
refl 8950
law 9120
subst 9081 8948 8940 9119 9121
subst 8954 8955 8941 9079 9122
* 8937 1
+ 9093 9065
= 9124 9125
* 8841 1
+ 3239 59
= 9127 9128
all 9129
spec 80 64 1689
spec 9130 8932 9131
spec 9126 8934 9132
subst 8939 8950 8941 9123 9133
subst 8939 8941 8788 8947 9134
* 8933 268
* 8937 245
= 9137 9124
= 245 1
+ 112 51
spec 8539 51 8540
= 1 8314
= 8314 1
+ 112 0
s 9144
= 8321 193
add0 112
law 9147
refl 9145
law 9149
subst 9146 9144 112 9148 9150
addS 112 0
law 9152
subst 9143 9145 268 9151 9153
refl 9140
law 9155
subst 9142 9140 268 9154 9156
subst 9139 9140 8934 9141 9157
refl 9136
law 9159
subst 9138 268 8934 9158 9160
* 1 245
= 8781 9162
= 8780 1
+ 64 8769
+ 9165 17
+ 3173 8793
+ 9167 1
+ 3173 8822
= 9168 9169
spec 8925 8769 8926
spec 9170 17 9171
= 8780 6554
= 8779 1
* 1 8832
* 5 25
+ 3173 59
= 9176 9177
spec 73 5 8188
spec 9178 3175 9179
= 8779 59
= 275 1
= 275 42
= 8642 8634
spec 66 112 1689
spec 9184 17 9185
refl 822
law 9187
subst 9183 314 3175 9186 9188
subst 9182 8841 8832 8850 9189
refl 825
law 9191
subst 9181 822 8832 9190 9192
subst 9174 9175 9165 9180 9193
refl 826
law 9195
subst 9173 825 9165 9194 9196
subst 9164 9166 8933 9172 9197
refl 827
law 9199
subst 9163 826 8933 9198 9200
subst 8931 9136 8935 9161 9201
subst 8931 8935 8788 9135 9202
refl 828
law 9204
subst 8930 827 8788 9203 9205
subst 8784 8789 8778 8929 9206
subst 8783 828 8778 9207 9205
+ 8772 8832
+ 8769 9209
+ 8768 9210
+ 64 9211
+ 17 9212
+ 17 8792
+ 8796 9214
+ 8793 9215
+ 8791 9216
+ 3173 9217
+ 112 9218
= 9219 1
+ 17 9211
+ 64 9221
+ 112 9217
+ 3173 9223
= 9224 8808
= 9223 1
+ 17 9210
+ 8768 9227
+ 112 9216
+ 8791 9229
= 9230 8815
= 9229 1
+ 17 9209
+ 8769 9233
+ 112 9215
+ 8793 9235
= 9236 8822
= 9235 1
+ 8772 8833
+ 112 9214
+ 8796 9240
= 9241 8829
refl 9239
law 9243
subst 9242 8833 8774 8840 9244
+ 112 8829
+ 8796 113
= 9246 9247
spec 8837 8772 8838
spec 9248 8832 9249
subst 9238 9239 8775 9245 9250
refl 9234
law 9252
subst 9237 9233 8775 9251 9253
+ 112 8822
+ 8793 113
= 9255 9256
spec 8837 8769 8838
spec 9257 9209 9258
subst 9232 9234 8776 9254 9259
refl 9228
law 9261
subst 9231 9227 8776 9260 9262
+ 112 8815
+ 8791 113
= 9264 9265
spec 8837 8768 8838
spec 9266 9210 9267
subst 9226 9228 8777 9263 9268
refl 9222
law 9270
subst 9225 9221 8777 9269 9271
+ 112 8808
+ 3173 113
= 9273 9274
spec 8837 64 8838
spec 9275 9211 9276
subst 9220 9222 8778 9272 9277
= 8766 113
= 8765 1
+ 1 3207
+ 51 9281
* 9282 8832
* 5 127
+ 5 9284
+ 51 9285
* 9286 9214
= 9287 1
+ 8768 8959
+ 64 9289
+ 8832 9290
+ 8791 8961
+ 3173 9292
+ 9214 9293
= 9294 1
+ 8772 3175
+ 8769 9296
+ 8768 9297
+ 64 9298
+ 5 9299
+ 8796 8792
+ 8793 9301
+ 8791 9302
+ 3173 9303
+ 17 9304
= 9305 1
+ 5 9298
+ 64 9307
+ 17 9303
+ 3173 9309
= 9310 8808
= 9309 1
+ 5 9297
+ 8768 9313
+ 17 9302
+ 8791 9315
= 9316 8815
= 9315 1
+ 5 9296
+ 8769 9319
+ 17 9301
+ 8793 9321
= 9322 8822
+ 17 8829
+ 8796 25
= 9324 9325
spec 8392 8772 8393
spec 9326 3175 9327
refl 9320
law 9329
subst 9323 9319 9209 9328 9330
+ 17 8822
+ 8793 25
= 9332 9333
spec 8392 8769 8393
spec 9334 9296 9335
subst 9318 9320 9210 9331 9336
refl 9314
law 9338
subst 9317 9313 9210 9337 9339
+ 17 8815
+ 8791 25
= 9341 9342
spec 8392 8768 8393
spec 9343 9297 9344
subst 9312 9314 9211 9340 9345
refl 9308
law 9347
subst 9311 9307 9211 9346 9348
+ 17 8808
+ 3173 25
= 9350 9351
spec 8392 64 8393
spec 9352 9298 9353
subst 9306 9308 9212 9349 9354
+ 3175 9290
+ 5 9356
+ 8792 9293
+ 17 9358
= 9359 25
= 9358 1
+ 3175 9289
+ 64 9362
+ 8792 9292
+ 3173 9364
= 9365 8808
= 9364 1
+ 3175 8959
+ 8768 9368
+ 8792 8961
+ 8791 9370
= 9371 8815
= 9370 1
+ 3175 8772
+ 8769 9374
+ 8792 8796
+ 8793 9376
= 9377 8822
spec 8848 8772 8849
refl 9375
law 9380
subst 9378 9374 9296 9379 9381
+ 8792 8822
+ 8793 8846
= 9383 9384
+ 7967 8
+ 7967 1
+ 5 9387
= 9386 9388
all 9389
spec 34 3175 1689
spec 9390 8769 9391
spec 9385 8772 9392
subst 9373 9375 9297 9382 9393
refl 9369
law 9395
subst 9372 9368 9297 9394 9396
+ 8792 8815
+ 8791 8846
= 9398 9399
spec 9390 8768 9391
spec 9400 8959 9401
subst 9367 9369 9298 9397 9402
refl 9363
law 9404
subst 9366 9362 9298 9403 9405
+ 8792 8808
+ 3173 8846
= 9407 9408
spec 9390 64 9391
spec 9409 9289 9410
subst 9361 9363 9299 9406 9411
refl 9357
law 9413
subst 9360 9356 9299 9412 9414
+ 9214 1
+ 17 8846
= 9416 9417
spec 8041 3175 8042
spec 9418 9290 9419
subst 9295 9357 9300 9415 9420
subst 9295 9300 9212 9355 9421
* 51 8832
* 9281 8832
+ 9423 9424
* 51 9214
* 9285 9214
+ 9426 9427
= 9428 1
+ 8832 9424
+ 9214 9427
= 9431 9416
= 9427 1
+ 8768 8772
+ 9165 9434
+ 8791 8796
+ 9167 9436
= 9437 1
+ 8769 9434
+ 64 9439
+ 8793 9436
+ 3173 9441
= 9442 8808
+ 8793 8815
+ 8791 8822
= 9444 9445
+ 8889 1
+ 5 9447
= 8892 9448
all 9449
spec 34 8769 1689
spec 9450 8768 9451
spec 9446 8772 9452
refl 9440
law 9454
subst 9443 9439 9289 9453 9455
spec 9170 9434 9171
subst 9438 9440 9290 9456 9457
* 3207 8832
+ 9175 9459
* 5 9214
* 9284 9214
+ 9461 9462
= 9463 1
+ 9165 9459
+ 9167 9462
= 9466 9168
= 9462 1
* 3207 5
* 3207 3175
+ 9469 9470
* 9284 17
* 9284 8792
+ 9472 9473
= 9474 1
+ 8768 9470
+ 8791 9473
= 9477 8815
= 9473 1
* 112 3175
* 1 9480
* 127 8792
* 5 9482
= 9483 59
= 9482 1
* 314 112
* 274 127
= 9487 8634
refl 9486
law 9489
subst 9488 314 3175 9186 9490
= 1 9487
* 274 1
* 127 679
= 9493 9494
all 8655
spec 86 112 1689
spec 9496 17 9497
spec 9495 112 9498
subst 9492 9486 9480 9499 9490
subst 9485 9486 9014 9491 9500
subst 9485 9014 8771 9028 9501
refl 9481
law 9503
subst 9484 9480 8771 9502 9504
* 9284 1
* 5 8642
= 9506 9507
spec 85 112 8639
spec 9508 3175 9509
subst 9479 9481 8772 9505 9510
refl 9476
law 9512
subst 9478 9470 8772 9511 9513
+ 1 9473
= 9474 9515
= 9472 1
* 1 148
* 5 146
= 9519 59
spec 9184 5 9185
refl 9518
law 9522
subst 9520 148 2066 9521 9523
spec 9508 5 9509
subst 9517 9518 8768 9524 9525
refl 9471
law 9527
subst 9516 9469 8768 9526 9528
subst 9475 9476 9434 9514 9529
* 9284 25
+ 9472 9506
= 9531 9532
* 3168 8
* 3168 5
* 3168 1
+ 9535 9536
= 9534 9537
all 9538
spec 74 3207 1689
spec 9539 5 9540
spec 9533 3175 9541
subst 9468 9471 9434 9530 9542
refl 9465
law 9544
subst 9467 9459 9434 9543 9545
+ 1 9462
= 9463 9547
refl 9460
law 9549
subst 9548 9175 9165 9180 9550
subst 9464 9465 9435 9546 9551
* 9285 1
+ 59 9506
= 9553 9554
spec 79 3207 8214
spec 9555 8832 9556
subst 9433 9460 9435 9552 9557
subst 9433 9435 9290 9458 9558
refl 9430
law 9560
subst 9432 9424 9290 9559 9561
+ 1 9427
= 9428 9563
= 9426 1
* 51 3175
+ 442 9566
* 51 8792
+ 5320 9568
= 9569 1
+ 5 9566
+ 17 9568
= 9572 25
spec 56 3175 1689
refl 9571
law 9575
subst 9573 9566 3175 9574 9576
+ 1 9568
= 9569 9578
spec 56 5 1689
refl 9567
law 9581
subst 9579 442 5 9580 9582
subst 9570 9571 8832 9577 9583
* 51 25
+ 5320 55
= 9585 9586
* 51 8
+ 442 55
= 9588 9589
all 9590
spec 74 51 1689
spec 9591 5 9592
spec 9587 3175 9593
subst 9565 9567 8832 9584 9594
refl 9425
law 9596
subst 9564 9423 8832 9595 9597
subst 9429 9430 9291 9562 9598
* 9286 1
+ 55 9553
= 9600 9601
spec 8306 9281 8307
spec 9602 8832 9603
subst 9288 9425 9291 9599 9604
subst 9288 9291 9212 9422 9605
* 9282 822
* 9286 275
= 9608 9600
refl 9607
law 9610
subst 9609 822 8832 9190 9611
* 1 275
= 8765 9613
= 949 1
+ 9281 51
+ 9285 51
= 9617 1
+ 51 3207
+ 1 9619
+ 5 231
+ 51 8
= 9621 9622
spec 34 1 1689
spec 33 51 9624
spec 9623 3207 9625
+ 3207 51
+ 1 9627
+ 9284 51
+ 5 9629
= 9630 8
+ 9284 1
+ 1 9284
= 9632 9633
spec 15 3207 1689
spec 9634 51 9635
refl 9628
law 9637
subst 9631 9627 9619 9636 9638
+ 9285 1
+ 5 9632
= 9640 9641
spec 22 3207 8083
spec 9642 51 9643
subst 9618 9628 9620 9639 9644
subst 9618 9620 9282 9626 9645
s 9281
= 1 9617
+ 9281 0
s 9649
+ 9285 0
s 9651
= 9652 193
add0 9281
law 9654
refl 9650
law 9656
subst 9653 9649 9281 9655 9657
addS 9281 0
law 9659
subst 9618 9650 9647 9658 9660
refl 9616
law 9662
subst 9648 9616 9647 9661 9663
= 949 193
= 253 1
* 8934 1
* 8283 5
= 9668 1
+ 55 679
+ 442 284
= 9671 1
+ 1 679
+ 5 284
= 9674 8
spec 9184 1 9185
refl 9673
law 9677
subst 9675 679 3207 9676 9678
+ 1 284
= 9671 9680
refl 9670
law 9682
subst 9681 55 1 8700 9683
subst 9672 9673 9281 9679 9684
* 8283 1
+ 55 8642
= 9686 9687
spec 8306 112 8307
spec 9688 1 9689
subst 9669 9670 9281 9685 9690
= 253 64
refl 350
law 9693
subst 9692 268 8934 9158 9694
subst 9666 9667 9281 9691 9695
refl 821
law 9697
subst 9665 350 9281 9696 9698
subst 9615 9647 9616 9664 9699
subst 9615 9616 9282 9646 9700
refl 823
law 9702
subst 9614 821 9282 9701 9703
subst 9280 9607 9283 9612 9704
subst 9280 9283 9212 9606 9705
refl 824
law 9707
subst 9279 823 9212 9706 9708
subst 8767 9213 8778 9278 9709
subst 8767 8778 828 9208 9710
gen 9711
gen 9712
gen 9713
gen 9714
mp 833 8764 9715
intro 9716
imp 802 7489
all 9718
imp 9719 89
all 9720
imp 9721 89
imp 204 9722
all 9723
spec 9723 1 1689
spec 92 1 1689
mp 92 9725 9726
intro 9727
imp 362 7489
all 9729
imp 9730 89
all 9731
imp 9732 89
imp 241 9733
imp 9723 9734
all 9735
= 7 0
imp 9737 89
all 9738
imp 9739 89
imp 9740 811
all 9741
imp 9742 89
all 9743
imp 9744 89
imp 97 9745
ind 9723
* 6 112
s 9748
* 9749 1
* 378 0
s 9751
= 9750 9752
imp 9753 89
all 9754
imp 9755 89
imp 9740 9756
all 9757
spec 9743 0 1689
spec 181 1 1689
imp 97 186
imp 460 9761
imp 108 5411
imp 1338 9763
all 9764
spec 125 193 1689
spec 9765 0 9766
spec 9762 1 9767
mp 9740 9768 1689
spec 97 1 1689
mp 97 9769 9770
mp 180 9760 9771
intro 9772
dne 9773
intro 9774
gen 9775
mp 9758 9759 9776
intro 9777
intro 9778
mp 9746 9747 9779
spec 7428 5 7429
mp 102 9781 7431
mp 241 9782 1689
mp 204 1689 9783
= 7 245
imp 9785 89
all 9786
imp 9787 89
* 6912 17
s 9789
= 7499 9790
imp 9791 89
all 9792
imp 9793 89
imp 9788 9794
all 9795
imp 9796 89
all 9797
imp 9798 89
* 763 5
= 9800 7708
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
all 9805
= 113 112
imp 9807 89
all 9808
imp 9809 89
* 873 5
= 9811 7720
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 313 9818
imp 7655 9819
imp 6910 9820
imp 6903 9821
imp 6439 6960
imp 235 9823
all 9824
* 968 5
s 7746
= 9826 9827
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 241 9834
imp 7041 9835
imp 9825 9836
imp 6956 9837
all 9838
= 59 973
imp 9840 89
all 9841
imp 9842 89
imp 747 9843
imp 235 9844
all 9845
* 1001 5
* 6133 1
s 9848
= 9847 9849
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 241 9856
imp 758 9857
imp 9846 9858
imp 1921 9859
all 9860
all 9861
spec 779 112 1689
spec 9862 17 9863
spec 9839 17 9864
spec 9822 5 9865
mp 743 9866 1689
mp 754 9867 1689
spec 92 17 1689
mp 9810 9868 9869
mp 1023 9870 1689
= 7 248
imp 9872 89
all 9873
imp 9874 89
* 7851 17
s 9876
= 7883 9877
imp 9878 89
all 9879
imp 9880 89
imp 9875 9881
all 9882
imp 9883 89
all 9884
imp 9885 89
= 7 540
imp 9887 89
all 9888
imp 9889 89
* 7181 1
* 7212 17
s 9892
= 9891 9893
imp 9894 89
all 9895
imp 9896 89
imp 9890 9897
all 9898
imp 9899 89
all 9900
imp 9901 89
* 127 9877
+ 9903 17
* 7851 9904
s 9905
= 7883 9906
imp 9907 89
all 9908
imp 9909 89
imp 9875 9910
all 9911
* 17 7708
+ 9913 1
spec 9900 9914 1689
* 1001 1
= 9916 5
imp 9917 89
all 9918
imp 9919 89
s 7957
* 7553 9921
* 112 9921
+ 9923 5
* 6912 9924
s 9925
= 1 9906
* 7851 1
s 9928
* 127 9929
+ 9930 1
* 7851 9931
s 9932
* 7853 9929
= 9933 9934
* 7212 1
s 9936
* 5 9937
+ 9938 1
* 7212 9939
s 9940
* 7212 5
s 9942
* 9943 9937
= 9941 9944
all 9945
spec 790 6912 1689
spec 9946 112 9947
spec 9935 5 9948
refl 9926
law 9950
subst 9927 9926 9922 9949 9951
= 1 127
imp 9953 89
* 7853 9877
= 7883 9955
imp 9956 89
all 9957
imp 9958 89
* 7212 247
s 9960
= 9916 9961
imp 9962 89
all 9963
imp 9964 89
* 9961 5
= 9916 9966
imp 9967 89
all 9968
imp 9969 89
imp 9965 9970
= 7803 17
imp 9972 89
all 9973
imp 9974 89
= 7803 69
imp 9976 89
all 9977
imp 9978 89
imp 9975 9979
all 9980
* 193 539
s 9982
spec 690 9983 1689
spec 9981 7553 9984
spec 9971 9921 9985
= 9891 9961
imp 9987 89
all 9988
imp 9989 89
imp 7880 9990
spec 9991 1 1689
spec 210 1 1689
spec 209 127 9993
spec 693 1 1689
spec 692 127 9995
mp 9875 9996 1689
mp 3012 9994 9997
mp 9954 9998 1689
mp 283 9992 9999
mp 7887 9986 10000
mp 9959 1689 10001
intro 10002
* 7212 112
s 10004
* 9961 10005
= 9891 10006
imp 10007 89
all 10008
imp 10009 89
subst 4250 1 127 1689 4400
* 540 973
s 10012
* 10013 1
= 10014 5
imp 10015 89
all 10016
imp 10017 89
* 9921 7553
= 1 9955
* 7853 1
* 1 7853
= 10021 10022
spec 66 7553 1689
spec 10023 9921 10024
refl 9922
law 10026
subst 10020 9922 10019 10025 10027
* 6103 1
= 10029 9877
imp 10030 89
all 10031
imp 10032 89
= 10014 10005
imp 10034 89
all 10035
imp 10036 89
* 10005 5
= 10014 10038
imp 10039 89
all 10040
imp 10041 89
imp 10037 10042
* 1093 1006
s 10044
* 10045 1
= 10046 17
imp 10047 89
all 10048
imp 10049 89
= 10046 69
imp 10051 89
all 10052
imp 10053 89
imp 10050 10054
all 10055
spec 690 6074 1689
spec 10056 9921 10057
spec 10043 7553 10058
* 6074 17
= 10060 9921
spec 10031 17 1689
mp 10061 10062 1689
intro 10063
mp 10033 10059 10064
subst 10018 10019 9922 10028 10065
subst 10010 127 1 10011 10066
mp 9959 1689 10067
intro 10068
mp 9954 10003 10069
intro 10070
dne 10071
subst 9920 9922 9926 9952 10072
intro 10073
gen 10074
mp 9912 9915 10075
intro 10076
mp 9902 1689 10077
intro 10078
gen 10079
mp 9803 1689 10080
intro 10081
dne 10082
mp 9886 1689 10083
intro 10084
gen 10085
mp 9806 9871 10086
intro 10087
dne 10088
mp 9799 1689 10089
intro 10090
gen 10091
mp 9721 9784 10092
intro 10093
dne 10094
intro 10095
intro 10096
gen 10097
mp 9736 9780 10098
mp 9724 9728 10099
intro 10100
intro 10101
gen 10102
gen 10103
mp 820 9717 10104
intro 10105
s 148
* 17 10107
+ 10108 5
* 112 10109
s 10110
= 10111 1
* 17 17
* 5 10113
* 1 10114
* 1 17
+ 10116 3173
+ 10115 10117
+ 51 10118
s 314
* 10120 10107
= 1 10121
= 10121 1
+ 51 3173
+ 51 10116
* 10124 10125
+ 51 3175
+ 51 2066
* 10127 10128
= 10129 1
+ 10115 3173
+ 10125 10131
* 5 8771
+ 10133 3175
+ 10128 10134
= 10135 1
+ 10116 10131
+ 51 10137
+ 2066 10134
+ 51 10139
= 10140 231
+ 10133 1
+ 2066 10142
+ 10133 2067
= 10143 10144
+ 8790 8
+ 8790 1
+ 5 10147
= 10146 10148
all 10149
spec 34 10116 1689
spec 10150 10115 10151
spec 10145 3173 10152
refl 10138
law 10154
subst 10141 10137 10118 10153 10155
+ 10128 1
+ 51 2067
= 10157 10158
+ 8302 1
= 10160 9622
all 10161
spec 23 51 1689
spec 10162 10116 10163
spec 10159 10131 10164
subst 10136 10138 10119 10156 10165
* 51 10125
* 3173 10125
+ 10167 10168
* 51 10128
* 3175 10128
+ 10170 10171
= 10172 1
+ 10125 10168
+ 10128 10171
= 10175 10157
= 10171 1
+ 3173 10115
+ 3175 1
+ 1 3175
= 10179 10180
spec 15 3173 1689
spec 10181 10115 10182
* 3173 10116
+ 9086 10184
* 3175 51
* 3175 2066
+ 10186 10187
= 10188 1
+ 3173 10184
+ 3175 10187
= 10191 10179
= 10187 1
* 1 10113
* 5 10194
* 5 8770
* 17 10196
= 10197 1
* 64 10113
spec 9095 10113 9096
* 59 10113
* 69 8770
* 1 8770
= 10202 10203
= 70 10116
spec 66 5 1689
spec 10205 1 10206
refl 10201
law 10208
subst 10204 59 64 10207 10209
= 1 10202
spec 3199 1 3200
spec 84 10113 10212
subst 10211 10201 10195 10213 10209
subst 10198 10201 10199 10210 10214
subst 10198 10199 10115 10200 10215
* 17 10116
* 5 10217
* 112 2066
* 17 10219
= 10220 70
= 10219 1
* 10116 17
* 2066 1
* 5 679
= 10224 10225
spec 85 17 8639
spec 10226 17 10227
* 70 17
* 148 112
= 10230 3207
spec 3230 1 3231
refl 10229
law 10233
subst 10231 70 10116 10232 10234
= 1 10230
spec 9025 1 9026
spec 3198 17 10237
subst 10236 10229 10217 10238 10234
subst 10222 10229 10223 10235 10239
subst 10222 10223 10194 10228 10240
refl 10218
law 10242
subst 10221 10217 10194 10241 10243
spec 3241 10116 3242
subst 10193 10218 10195 10244 10245
subst 10193 10195 10115 10216 10246
refl 10190
law 10248
subst 10192 10184 10115 10247 10249
+ 1 10187
= 10188 10251
spec 53 3173 1689
refl 10185
law 10254
subst 10252 9086 3173 10253 10255
subst 10189 10190 10178 10250 10256
* 3175 231
+ 10186 3239
= 10258 10259
* 8792 8
* 8792 5
+ 10262 9019
= 10261 10263
all 10264
spec 74 3173 1689
spec 10265 51 10266
spec 10260 10116 10267
subst 10177 10185 10178 10257 10268
subst 10177 10178 10131 10183 10269
refl 10174
law 10271
subst 10176 10168 10131 10270 10272
+ 1 10171
= 10172 10274
= 10170 1
* 51 51
* 51 10116
+ 10277 10278
* 51 2066
+ 10277 10280
= 10281 1
+ 51 10278
+ 51 10280
= 10284 231
spec 56 10116 1689
refl 10283
law 10287
subst 10285 10278 10116 10286 10288
+ 1 10280
= 10281 10290
spec 56 51 1689
refl 10279
law 10293
subst 10291 10277 51 10292 10294
subst 10282 10283 10125 10289 10295
* 51 231
+ 10277 55
= 10297 10298
spec 9591 51 9592
spec 10299 10116 10300
subst 10276 10279 10125 10296 10301
refl 10169
law 10303
subst 10275 10167 10125 10302 10304
subst 10173 10174 10132 10273 10305
* 10127 1
+ 55 3239
= 10307 10308
spec 8306 3173 8307
spec 10309 10125 10310
subst 10130 10169 10132 10306 10311
subst 10130 10132 10119 10166 10312
* 10124 781
* 10127 10107
= 10315 10307
= 10107 1
+ 10116 51
+ 1 2066
= 2067 10319
spec 15 10116 1689
spec 10320 51 10321
s 10116
+ 2066 51
= 1 10324
= 10324 1
+ 10116 0
s 10327
+ 2066 0
s 10329
= 10330 193
add0 10116
law 10332
refl 10328
law 10334
subst 10331 10327 10116 10333 10335
addS 10116 0
law 10337
subst 10326 10328 10323 10336 10338
refl 10318
law 10340
subst 10325 10318 10323 10339 10341
= 10107 193
refl 781
law 10344
subst 10343 70 10116 10232 10345
subst 10317 10323 10318 10342 10346
subst 10317 10318 10125 10322 10347
refl 10314
law 10349
subst 10316 781 10125 10348 10350
* 1 10107
= 10121 10352
= 10120 1
+ 3173 51
spec 10181 51 10182
s 3173
+ 3175 51
= 1 10358
= 10358 1
+ 3173 0
s 10361
+ 3175 0
s 10363
= 10364 193
add0 3173
law 10366
refl 10362
law 10368
subst 10365 10361 3173 10367 10369
addS 3173 0
law 10371
subst 10360 10362 10357 10370 10372
refl 10355
law 10374
subst 10359 10355 10357 10373 10375
= 10120 193
refl 786
law 10378
subst 10377 69 3173 3232 10379
subst 10354 10357 10355 10376 10380
subst 10354 10355 10124 10356 10381
refl 787
law 10383
subst 10353 786 10124 10382 10384
subst 10123 10314 10126 10351 10385
subst 10123 10126 10119 10313 10386
subst 10122 787 10119 10387 10384
+ 10118 51
+ 2066 3175
+ 10133 10390
+ 10391 51
= 10392 1
+ 51 10117
+ 10115 10394
+ 10133 231
+ 51 10142
= 10396 10397
* 17 8795
+ 10399 8
+ 10399 1
+ 5 10401
= 10400 10402
all 10403
spec 34 10115 1689
spec 10404 51 10405
spec 10398 10117 10406
+ 10117 51
+ 10115 10408
+ 10390 51
+ 10133 10410
= 10411 10142
= 10410 1
+ 10116 10124
+ 2066 231
= 10415 10158
spec 10150 51 10151
spec 10416 3173 10417
+ 10116 10355
+ 2066 10358
= 10420 2067
refl 10419
law 10422
subst 10421 10355 10124 10356 10423
+ 10390 1
+ 2066 10179
= 10425 10426
+ 8790 5
+ 10428 1
= 10429 10146
all 10430
spec 23 10116 1689
spec 10431 3173 10432
spec 10427 51 10433
subst 10413 10419 10414 10424 10434
subst 10413 10414 10394 10418 10435
refl 10409
law 10437
subst 10412 10408 10394 10436 10438
+ 10391 1
+ 10133 10425
= 10440 10441
+ 10399 5
+ 10443 1
= 10444 10400
all 10445
spec 23 10115 1689
spec 10446 10117 10447
spec 10442 51 10448
subst 10393 10409 10395 10439 10449
subst 10393 10395 10119 10407 10450
s 10118
= 1 10392
+ 10118 0
s 10454
+ 10391 0
s 10456
= 10457 193
add0 10118
law 10459
refl 10455
law 10461
subst 10458 10454 10118 10460 10462
addS 10118 0
law 10464
subst 10393 10455 10452 10463 10465
refl 10389
law 10467
subst 10453 10389 10452 10466 10468
= 10111 193
= 10110 1
* 1 3173
+ 10472 5
+ 1 10473
* 17 10474
* 5 3175
+ 10476 17
+ 5 10477
* 112 10478
= 10479 1
* 17 10473
+ 70 10481
* 112 10477
+ 148 10483
= 10484 1
+ 10116 10481
+ 2066 10483
= 10487 2067
= 10483 1
* 17 10472
+ 10490 69
* 112 10476
+ 10492 314
= 10493 1
+ 10115 69
+ 10133 314
= 10496 10142
refl 10495
law 10498
subst 10497 69 3173 3232 10499
+ 1 314
= 10493 10501
= 10492 1
* 17 3173
* 1 10504
* 5 9480
= 10506 59
= 9480 1
* 3173 17
spec 3241 17 3242
* 69 17
= 9486 3207
refl 10511
law 10513
subst 10512 69 3173 3232 10514
= 1 9486
* 314 1
* 112 70
= 10517 10518
spec 9025 5 9026
spec 10519 17 10520
subst 10516 10511 10504 10521 10514
subst 10508 10511 10509 10515 10522
subst 10508 10509 10114 10510 10523
refl 10505
law 10525
subst 10507 10504 10114 10524 10526
* 10116 3173
spec 10226 3173 10227
* 70 3173
* 148 3175
= 10531 8769
refl 10530
law 10533
subst 10532 70 10116 10232 10534
= 1 10531
spec 3198 3173 10237
subst 10536 10530 10490 10537 10534
subst 10503 10530 10528 10535 10538
subst 10503 10528 10505 10529 10539
subst 10503 10505 10115 10527 10540
refl 10491
law 10542
subst 10502 10490 10115 10541 10543
subst 10494 10495 10131 10500 10544
+ 10476 1
* 112 10546
+ 10492 679
= 10547 10548
spec 8992 10472 8993
spec 10549 5 10550
subst 10489 10491 10131 10545 10551
refl 10486
law 10553
subst 10488 10481 10131 10552 10554
+ 1 10483
= 10484 10556
refl 10482
law 10558
subst 10557 70 10116 10232 10559
subst 10485 10486 10137 10555 10560
spec 8992 1 8993
spec 8150 10473 10562
subst 10480 10482 10137 10561 10563
subst 10480 10137 10118 10153 10564
= 10110 679
= 10109 1
+ 10473 1
+ 10477 5
= 10569 1
+ 10472 13
+ 10476 8
+ 5 10546
= 10572 10573
* 17 8792
+ 10575 8
+ 10575 1
+ 5 10577
= 10576 10578
all 10579
spec 34 10472 1689
spec 10580 1 10581
spec 10574 5 10582
+ 10472 8
+ 10476 18
= 10585 10546
refl 10584
law 10587
subst 10586 8 13 8350 10588
+ 10477 1
+ 10476 25
= 10590 10591
+ 10575 5
+ 10593 1
= 10594 10576
all 10595
spec 23 10472 1689
spec 10596 5 10597
spec 10592 1 10598
subst 10570 10584 10571 10589 10599
subst 10570 10571 10474 10583 10600
= 10109 13
= 10108 1
* 5 10125
* 17 10128
= 10605 1
+ 5 10472
spec 7462 10472 7463
* 5 10116
+ 8134 10609
* 17 2066
+ 8137 10611
= 10612 1
+ 5 10609
+ 17 10611
= 10615 25
= 10611 1
* 64 17
spec 9095 17 9096
* 59 17
* 69 112
= 10621 3207
refl 10620
law 10623
subst 10622 59 64 10207 10624
= 1 10621
spec 84 17 10212
subst 10626 10620 10609 10627 10624
subst 10617 10620 10618 10625 10628
subst 10617 10618 10472 10619 10629
refl 10614
law 10631
subst 10616 10609 10472 10630 10632
+ 1 10611
= 10612 10634
refl 10610
law 10636
subst 10635 8134 5 8160 10637
subst 10613 10614 10607 10633 10638
spec 8167 10116 8168
subst 10606 10610 10607 10639 10640
subst 10606 10607 10473 10608 10641
= 10108 70
refl 782
law 10644
subst 10643 781 10125 10348 10645
subst 10603 10604 10473 10642 10646
refl 783
law 10648
subst 10602 782 10473 10647 10649
subst 10567 10568 10474 10601 10650
refl 784
law 10652
subst 10566 783 10474 10651 10653
subst 10471 10475 10118 10565 10654
refl 785
law 10656
subst 10470 784 10118 10655 10657
subst 10112 10452 10389 10469 10658
subst 10112 10389 10119 10451 10659
subst 10112 10119 787 10388 10660
gen 10661
gen 10662
gen 10663
mp 791 10106 10664
intro 10665
* 5426 5
* 6074 1
s 10668
= 10667 10669
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
= 58 247
imp 10677 89
all 10678
spec 6909 193 1689
spec 514 1 1689
mp 514 10680 10681
imp 919 186
imp 6744 10683
spec 9765 17 9766
spec 10684 112 10685
+ 193 5
= 10687 17
spec 800 5 1689
+ 6 17
= 10690 1
+ 51 13
+ 168 5
= 1 10693
= 10693 1
+ 51 17
+ 10696 5
= 10697 1
+ 51 18
= 10699 231
refl 9622
law 10701
subst 10700 8 13 8350 10702
+ 10696 1
+ 51 25
= 10704 10705
spec 10162 5 10163
spec 10706 1 10707
subst 10698 9622 10692 10703 10708
= 10693 13
= 168 1
+ 5 51
spec 7462 51 7463
+ 17 51
= 1 10714
= 10714 1
+ 5 0
s 10717
+ 17 0
s 10719
= 10720 193
add0 5
law 10722
refl 10718
law 10724
subst 10721 10717 5 10723 10725
addS 5 0
law 10727
subst 10716 10718 6 10726 10728
refl 10712
law 10730
subst 10715 10712 6 10729 10731
subst 10711 10712 8302 10713 10732
refl 7
law 10734
subst 10710 6 8302 10733 10735
subst 10695 10160 10692 10709 10736
subst 10694 7 10692 10737 10735
+ 231 5
spec 10162 1 10163
spec 10161 5 10740
= 10690 42
= 6 1
+ 1 51
spec 15 1 1689
spec 14 51 10745
= 1 10712
= 10712 1
+ 1 0
s 10749
= 10718 193
add0 1
law 10752
refl 10750
law 10754
subst 10751 10749 1 10753 10755
addS 1 0
law 10757
subst 10748 10750 193 10756 10758
refl 10744
law 10760
subst 10747 10744 193 10759 10761
subst 10743 10744 231 10746 10762
refl 10687
law 10764
subst 10742 193 231 10763 10765
subst 10691 10739 10692 10741 10766
subst 10691 10692 7 10738 10767
subst 10691 7 17 1689 10768
mp 10688 10689 10769
intro 10770
mp 802 10686 10771
mp 1381 10772 1689
mp 313 10682 10773
* 7063 5
s 10029
= 10775 10776
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
* 5426 1
* 5425 5425
* 5425 10785
s 10786
= 10784 10787
imp 10788 89
all 10789
= 231 5425
imp 10791 89
all 10792
imp 10793 89
spec 731 759 1689
spec 4920 247 4921
mp 4910 10796 4923
mp 6956 10797 1689
mp 10794 10795 10798
* 248 973
s 10800
* 10801 5
s 10014
= 10802 10803
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
* 245 17
* 245 7062
* 10811 10812
+ 10813 5
* 7063 10814
= 10815 10776
imp 10816 89
all 10817
imp 10818 89
* 268 5425
* 4681 10820
+ 10821 1
spec 10808 10822 1689
* 5426 10822
* 6074 10821
s 10825
= 10824 10826
spec 10817 10821 1689
= 10815 1
* 5426 10821
+ 10830 10784
* 7063 10813
+ 10832 10775
= 10833 1
+ 10830 10787
* 7062 7062
* 7062 10836
s 10837
+ 10832 10838
= 10839 1
* 872 10821
s 10841
+ 10830 10842
* 5987 10813
s 10844
+ 10832 10845
= 10846 1
+ 5426 872
* 10848 10821
s 10849
+ 7063 5987
* 10851 10813
s 10852
* 1 10813
s 10854
= 10853 10855
= 1 6103
= 6103 1
+ 268 168
* 10859 539
s 10860
+ 245 268
* 10862 576
s 10863
= 10864 1
+ 5425 872
s 10866
= 1 10851
+ 7063 1
+ 7062 1
s 10870
= 10869 10871
spec 11 5425 1689
spec 10872 872 10873
refl 10848
law 10875
subst 10868 10848 10867 10874 10876
= 10864 193
* 10862 1
+ 256 350
= 10879 10880
+ 248 5
* 10882 1
* 248 1
+ 10884 59
= 10883 10885
all 10886
spec 80 268 1689
spec 10887 168 10888
spec 10881 539 10889
refl 10861
law 10891
subst 10878 10860 10866 10890 10892
subst 10865 10867 10848 10877 10893
s 4157
= 6103 10895
+ 268 17
s 10897
= 1 10862
addS 268 17
law 10900
refl 10859
law 10902
subst 10899 10859 10898 10901 10903
= 248 193
+ 245 112
= 1 10906
refl 10897
law 10908
subst 10907 10897 127 1689 10909
refl 245
law 10911
subst 10905 127 10897 10910 10912
subst 8313 10898 10859 10904 10913
refl 6074
law 10915
subst 10896 245 10859 10914 10916
subst 10858 10861 10848 10894 10917
subst 10857 6074 10848 10918 10916
refl 10850
law 10920
subst 10856 10848 6074 10919 10921
+ 10830 10841
s 10923
+ 10832 10844
s 10925
= 10926 193
= 1 10852
* 10851 1
* 7063 1
* 5987 1
+ 10930 10931
= 10929 10932
+ 10801 5
* 10934 1
* 10801 1
+ 10936 59
= 10935 10937
all 10938
spec 80 5426 1689
spec 10939 872 10940
spec 10933 10821 10941
refl 10849
law 10943
subst 10928 10849 10923 10942 10944
refl 10924
law 10946
subst 10927 10923 10849 10945 10947
addS 10830 10841
law 10949
subst 10847 10924 10850 10948 10950
subst 10847 10850 10826 10922 10951
+ 10832 193
= 10839 10953
= 1 10844
= 10844 1
* 168 4681
* 539 10820
* 10957 10958
* 576 10812
* 1 10960
= 10961 10837
* 268 10811
= 1 10963
= 10963 1
* 268 461
* 245 5145
= 10967 256
refl 10966
law 10969
subst 10968 461 539 1689 10970
+ 10476 2066
+ 3173 10972
+ 5 10973
= 1 10967
= 10967 1
+ 5 3173
* 8934 10977
* 8283 8773
= 10979 1
+ 10977 10972
+ 8773 1
+ 17 10179
= 10982 10983
spec 8041 3173 8042
spec 10984 10972 10985
* 51 10977
* 112 10977
+ 10987 10988
* 51 8773
* 127 8773
+ 10990 10991
= 10992 1
+ 10977 10988
+ 8773 10991
= 10995 10982
= 10991 1
+ 2066 10476
+ 1 8790
= 10147 10999
spec 15 2066 1689
spec 11000 10476 11001
* 112 3173
+ 148 11003
* 127 3175
+ 146 11005
= 11006 1
+ 2066 11003
+ 8790 11005
= 11009 10147
= 11005 1
* 5 314
* 17 274
= 11013 70
refl 11012
law 11015
subst 11014 314 3175 9186 11016
* 2066 17
* 8790 1
* 17 8642
= 11019 11020
spec 3199 112 3200
spec 11021 17 11022
* 148 17
* 146 112
= 11025 3207
refl 11024
law 11027
subst 11026 148 2066 9521 11028
= 1 11025
* 146 1
* 127 70
= 11031 11032
spec 9496 5 9497
spec 11033 17 11034
subst 11030 11024 11003 11035 11028
subst 11011 11024 11018 11029 11036
subst 11011 11018 11012 11023 11037
subst 11011 11012 10476 11017 11038
refl 11008
law 11040
subst 11010 11003 10476 11039 11041
+ 1 11005
= 11006 11043
refl 11004
law 11045
subst 11044 148 2066 9521 11046
subst 11007 11008 10998 11042 11047
* 127 25
+ 146 8642
= 11049 11050
* 247 8
+ 3203 8299
= 11052 11053
all 11054
spec 74 112 1689
spec 11055 5 11056
spec 11051 3173 11057
subst 10997 11004 10998 11048 11058
subst 10997 10998 10972 11002 11059
refl 10994
law 11061
subst 10996 10988 10972 11060 11062
+ 1 10991
= 10992 11064
= 10990 1
* 51 3173
+ 442 11067
+ 5320 9566
= 11069 1
+ 5 11067
+ 17 9566
= 11072 25
spec 56 3173 1689
refl 11071
law 11075
subst 11073 11067 3173 11074 11076
+ 1 9566
= 11069 11078
refl 11068
law 11080
subst 11079 442 5 9580 11081
subst 11070 11071 10977 11077 11082
spec 9587 3173 9593
subst 11066 11068 10977 11083 11084
refl 10989
law 11086
subst 11065 10987 10977 11085 11087
subst 10993 10994 10981 11063 11088
spec 9688 10977 9689
subst 10980 10989 10981 11089 11090
subst 10980 10981 10974 10986 11091
* 8934 461
* 8283 5145
= 11094 9686
= 5145 1
* 10696 5
* 8934 17
= 11098 1
+ 442 69
+ 5320 314
= 11101 1
+ 5 69
+ 17 314
= 11104 25
refl 11103
law 11106
subst 11105 69 3173 3232 11107
= 11101 10501
refl 11100
law 11110
subst 11109 442 5 9580 11111
subst 11102 11103 10977 11108 11112
= 9667 9670
spec 8306 17 8307
spec 11114 5 11115
subst 11099 11100 10977 11113 11116
= 5145 10116
= 268 1
spec 6555 51 6556
= 1 9140
= 9140 1
= 9145 193
add0 17
law 11124
refl 10720
law 11126
subst 11123 10719 17 11125 11127
addS 17 0
law 11129
subst 11122 10720 168 11128 11130
refl 10714
law 11132
subst 11121 10714 168 11131 11133
subst 11119 10714 10696 11120 11134
refl 461
law 11136
subst 11118 168 10696 11135 11137
subst 11096 11097 10977 11117 11138
refl 11093
law 11140
subst 11095 461 10977 11139 11141
* 1 5145
= 10967 11143
subst 11144 268 8934 9158 10970
subst 10976 11093 10978 11142 11145
subst 10976 10978 10974 11092 11146
subst 10975 10966 10974 11147 10970
+ 5 2066
* 10696 11149
+ 17 8790
* 8934 11151
= 11152 1
+ 3173 10476
+ 11149 11154
+ 3175 10575
+ 11151 11156
= 11157 1
+ 2066 11154
+ 5 11159
+ 8790 11156
+ 17 11161
= 11162 25
= 11161 1
+ 3173 10998
+ 8790 10575
+ 3175 11166
= 11167 10179
refl 11165
law 11169
subst 11168 10998 10972 11002 11170
+ 8790 10179
+ 3175 10147
= 11172 11173
+ 8905 8
+ 8905 1
+ 5 11176
= 11175 11177
all 11178
spec 34 2066 1689
spec 11179 3173 11180
spec 11174 10476 11181
subst 11164 11165 10973 11171 11182
refl 11160
law 11184
subst 11163 11159 10973 11183 11185
+ 11151 1
+ 17 10147
= 11187 11188
spec 8041 2066 8042
spec 11189 11154 11190
subst 11158 11160 10974 11186 11191
* 51 11149
* 17 11149
+ 11193 11194
* 51 11151
* 112 11151
+ 11196 11197
= 11198 1
+ 11149 11194
+ 11151 11197
= 11201 11187
= 11197 1
+ 69 10611
* 112 8790
+ 314 11205
= 11206 1
+ 3173 10611
+ 3175 11205
= 11209 10179
= 11205 1
* 3173 112
spec 3241 112 3242
* 314 127
= 11214 8634
refl 10621
law 11216
subst 11215 69 3173 3232 11217
= 1 11214
spec 10519 112 10520
subst 11219 10621 10611 11220 11217
subst 11211 10621 11212 11218 11221
subst 11211 11212 10476 11213 11222
refl 11208
law 11224
subst 11210 10611 10476 11223 11225
+ 1 11205
= 11206 11227
refl 11204
law 11229
subst 11228 69 3173 3232 11230
subst 11207 11208 11154 11226 11231
* 112 25
+ 314 679
= 11233 11234
spec 8992 5 8993
spec 11235 2066 11236
subst 11203 11204 11154 11232 11237
refl 11200
law 11239
subst 11202 11194 11154 11238 11240
+ 1 11197
= 11198 11242
= 11196 1
+ 442 10280
* 51 8790
+ 5320 11246
= 11247 1
+ 5 10280
+ 17 11246
= 11250 25
spec 56 2066 1689
refl 11249
law 11253
subst 11251 10280 2066 11252 11254
+ 1 11246
= 11247 11256
refl 11245
law 11258
subst 11257 442 5 9580 11259
subst 11248 11249 11149 11255 11260
spec 9587 2066 9593
subst 11244 11245 11149 11261 11262
refl 11195
law 11264
subst 11243 11193 11149 11263 11265
subst 11199 11200 11155 11241 11266
spec 11114 11149 11115
subst 11153 11195 11155 11267 11268
subst 11153 11155 10974 11192 11269
* 10696 4681
* 8934 10811
= 11272 9667
= 10811 1
* 8934 5
* 8283 17
= 11276 1
+ 442 148
+ 5320 146
= 11279 1
+ 5 148
+ 17 146
= 11282 25
refl 11281
law 11284
subst 11283 148 2066 9521 11285
+ 1 146
= 11279 11287
refl 11278
law 11289
subst 11288 442 5 9580 11290
subst 11280 11281 11149 11286 11291
spec 9688 5 9689
subst 11277 11278 11149 11292 11293
= 10811 10116
refl 4681
law 11296
subst 11295 268 8934 9158 11297
subst 11274 11275 11149 11294 11298
refl 11271
law 11300
subst 11273 4681 11149 11299 11301
* 1 10811
= 10963 11303
refl 10957
law 11305
subst 11304 168 10696 11135 11306
subst 10965 11271 11150 11302 11307
subst 10965 11150 10974 11270 11308
subst 10965 10974 10966 11148 11309
subst 10965 10966 5425 10971 11310
subst 10964 10957 5425 11311 11306
* 7062 1
= 11313 10837
= 1 10960
= 10960 1
* 539 268
* 11317 5425
* 576 245
* 11319 7062
* 1 7062
= 11320 11321
spec 4171 268 4172
refl 11318
law 11324
subst 11322 11317 5425 11323 11325
= 1 11320
* 11319 1
* 576 256
= 11328 11329
spec 4200 268 4201
spec 11330 5425 11331
subst 11327 11318 10958 11332 11325
subst 11316 11318 10785 11326 11333
refl 10958
law 11335
subst 11315 10958 10785 11334 11336
refl 10786
law 11338
subst 11314 10785 10958 11337 11339
subst 10962 5425 10957 11312 11340
* 10811 1
* 5987 11342
* 10963 3155
= 11343 11344
* 6033 59
* 973 1
* 253 11347
= 11346 11348
all 11349
* 248 17
* 11351 59
* 584 70
= 11352 11353
all 11354
all 11355
spec 738 168 1689
spec 11356 539 11357
spec 11350 4681 11358
spec 11345 10820 11359
subst 10956 10959 10786 11341 11360
refl 10841
law 11362
subst 10955 10841 10786 11361 11363
refl 10835
law 11365
subst 10954 10786 10841 11364 11366
subst 10840 10843 10826 10952 11367
+ 10832 1
= 10833 11369
refl 10831
law 11371
subst 11370 10784 10787 1689 11372
subst 10834 10835 10826 11368 11373
+ 10813 1
* 7063 11375
+ 10832 10930
= 11376 11377
* 10801 8
+ 10802 10936
= 11379 11380
all 11381
spec 74 5426 1689
spec 11382 10821 11383
spec 11378 1 11384
subst 10829 10831 10826 11374 11385
mp 10827 10828 11386
intro 11387
mp 10819 10823 11388
intro 11389
mp 10810 1689 11390
intro 11391
gen 11392
mp 10790 10799 11393
intro 11394
dne 11395
mp 10783 1689 11396
intro 11397
gen 11398
mp 10679 10774 11399
intro 11400
dne 11401
mp 10676 1689 11402
intro 11403
gen 11404
mp 240 1689 11405
intro 11406
dne 11407
intro 11408
intro 11409
intro 11410
intro 11411
gen 11412
gen 11413
gen 11414
gen 11415
mp 780 10666 11416
intro 11417
* 274 69
= 11419 1
* 112 83
* 112 69
* 127 11422
= 11423 1
* 112 9094
* 146 148
= 1 11426
spec 11033 70 11034
refl 734
law 11429
subst 11427 734 11425 11428 11430
= 11423 8642
= 11422 1
* 17 148
= 1 11434
= 11434 1
= 11434 70
refl 9094
law 11438
subst 11437 70 10116 10232 11439
subst 11436 10609 10472 10630 11440
subst 11435 9094 10472 11441 11439
* 17 64
= 11003 1
* 1 69
= 11012 59
refl 11445
law 11447
subst 11446 69 3173 3232 11448
* 10116 5
spec 10226 5 10227
* 70 5
= 11024 10116
refl 11452
law 11454
subst 11453 70 10116 10232 11455
= 1 11024
spec 3198 5 10237
subst 11457 11452 11443 11458 11455
subst 11444 11452 11450 11456 11459
subst 11444 11450 11445 11451 11460
subst 11444 11445 10472 11449 11461
= 11422 679
refl 83
law 11464
subst 11463 59 64 10207 11465
subst 11433 11443 10472 11462 11466
subst 11433 10472 9094 11442 11467
refl 11421
law 11469
subst 11432 83 9094 11468 11470
subst 11424 11425 734 11431 11471
spec 9495 59 9498
subst 11420 11421 734 11472 11473
gen 11474
gen 11475
gen 11476
gen 11477
mp 739 11418 11478
intro 11479
spec 236 1 1689
mp 235 11481 1689
* 17 10113
s 11483
= 611 11484
imp 11485 89
all 11486
imp 11487 89
s 59
* 6 11489
= 11490 726
spec 11486 11489 1689
s 64
* 193 11493
* 1 1
* 1 11495
s 11496
= 11494 11497
subst 4903 5 193 1689 4905
* 6 5
s 11500
* 5666 11501
= 11502 1
+ 11495 11496
+ 11495 11504
+ 11495 11505
+ 1 11506
+ 1 11507
+ 1 11508
+ 51 11509
+ 51 11510
* 193 193
* 193 11512
s 11513
* 6 6
* 6 11515
s 11516
= 1 11517
= 11517 1
+ 11510 51
+ 724 725
+ 724 11521
+ 724 11522
+ 5 11523
+ 5 11524
+ 5 11525
+ 51 11526
+ 11527 51
= 11528 1
+ 11509 51
+ 51 11530
+ 11526 51
+ 51 11532
= 11533 231
= 11532 1
+ 51 11508
+ 1 11536
spec 9623 11508 9625
+ 11508 51
+ 1 11539
+ 11525 51
+ 5 11541
= 11542 8
= 11541 1
+ 51 11507
+ 1 11545
spec 9623 11507 9625
+ 11507 51
+ 1 11548
+ 11524 51
+ 5 11550
= 11551 8
= 11550 1
+ 51 11506
+ 1 11554
spec 9623 11506 9625
+ 11506 51
+ 1 11557
+ 11523 51
+ 5 11559
= 11560 8
= 11559 1
+ 51 11505
+ 11495 11563
+ 724 231
+ 724 1
+ 51 11566
= 11565 11567
+ 10113 8
+ 10113 1
+ 5 11570
= 11569 11571
all 11572
spec 34 11495 1689
spec 11573 51 11574
spec 11568 11505 11575
+ 11505 51
+ 11495 11577
+ 11522 51
+ 724 11579
= 11580 11566
= 11579 1
+ 51 11504
+ 11495 11583
spec 11568 11504 11575
+ 11504 51
+ 11495 11586
+ 11521 51
+ 724 11588
= 11589 11566
= 11588 1
+ 51 11496
+ 11495 11592
spec 11568 11496 11575
+ 11496 51
+ 11495 11595
+ 725 51
+ 724 11597
= 11598 11566
+ 725 1
+ 1 725
= 11600 11601
spec 15 11496 1689
spec 11602 51 11603
refl 11596
law 11605
subst 11599 11595 11592 11604 11606
+ 11521 1
+ 724 11600
= 11608 11609
+ 10113 5
+ 11611 1
= 11612 11569
all 11613
spec 23 11495 1689
spec 11614 11496 11615
spec 11610 51 11616
subst 11591 11596 11593 11607 11617
subst 11591 11593 11583 11594 11618
refl 11587
law 11620
subst 11590 11586 11583 11619 11621
+ 11522 1
+ 724 11608
= 11623 11624
spec 11614 11504 11615
spec 11625 51 11626
subst 11582 11587 11584 11622 11627
subst 11582 11584 11563 11585 11628
refl 11578
law 11630
subst 11581 11577 11563 11629 11631
+ 11523 1
+ 724 11623
= 11633 11634
spec 11614 11505 11615
spec 11635 51 11636
subst 11562 11578 11564 11632 11637
subst 11562 11564 11554 11576 11638
refl 11558
law 11640
subst 11561 11557 11554 11639 11641
+ 11524 1
+ 5 11633
= 11643 11644
spec 22 11506 8083
spec 11645 51 11646
subst 11553 11558 11555 11642 11647
subst 11553 11555 11545 11556 11648
refl 11549
law 11650
subst 11552 11548 11545 11649 11651
+ 11525 1
+ 5 11643
= 11653 11654
spec 22 11507 8083
spec 11655 51 11656
subst 11544 11549 11546 11652 11657
subst 11544 11546 11536 11547 11658
refl 11540
law 11660
subst 11543 11539 11536 11659 11661
+ 11526 1
+ 5 11653
= 11663 11664
spec 22 11508 8083
spec 11665 51 11666
subst 11535 11540 11537 11662 11667
subst 11535 11537 11510 11538 11668
refl 11531
law 11670
subst 11534 11530 11510 11669 11671
+ 11527 1
+ 51 11663
= 11673 11674
spec 10162 11509 10163
spec 11675 51 11676
subst 11529 11531 11511 11672 11677
s 11510
= 1 11528
+ 11510 0
s 11681
+ 11527 0
s 11683
= 11684 193
add0 11510
law 11686
refl 11682
law 11688
subst 11685 11681 11510 11687 11689
addS 11510 0
law 11691
subst 11529 11682 11679 11690 11692
refl 11520
law 11694
subst 11680 11520 11679 11693 11695
= 11517 193
= 11516 1
+ 1 11495
+ 1 11699
+ 51 11700
* 231 11701
+ 5 724
+ 5 11703
+ 51 11704
* 8302 11705
= 11706 1
+ 1 11505
+ 11701 11708
+ 5 11522
+ 11705 11710
= 11711 1
+ 11700 11708
+ 51 11713
+ 11704 11710
+ 51 11715
= 11716 231
= 11715 1
+ 11699 11708
+ 1 11719
+ 11703 11710
+ 5 11721
= 11722 8
= 11721 1
+ 11495 11708
+ 1 11725
+ 724 11710
+ 5 11727
= 11728 8
+ 724 8
+ 5 11566
= 11730 11731
spec 11573 1 11574
spec 11732 11505 11733
refl 11726
law 11735
subst 11729 11725 11507 11734 11736
+ 11703 1
= 11738 11731
spec 22 11495 8083
spec 11739 11708 11740
subst 11724 11726 11508 11737 11741
refl 11720
law 11743
subst 11723 11719 11508 11742 11744
+ 11704 1
+ 5 11738
= 11746 11747
spec 22 11699 8083
spec 11748 11708 11749
subst 11718 11720 11509 11745 11750
refl 11714
law 11752
subst 11717 11713 11509 11751 11753
+ 11705 1
+ 51 11746
= 11755 11756
spec 10162 11700 10163
spec 11757 11708 11758
subst 11712 11714 11510 11754 11759
* 51 11701
* 1 11701
+ 11761 11762
* 51 11705
* 5 11705
+ 11764 11765
= 11766 1
+ 11701 11762
+ 11705 11765
= 11769 11755
= 11765 1
* 1 11700
+ 52 11772
* 5 11704
+ 8134 11774
= 11775 1
+ 1 11772
+ 5 11774
= 11778 8
= 11774 1
* 1 11699
+ 11495 11781
* 5 11703
+ 724 11783
= 11784 11566
* 5 8
+ 724 59
= 11786 11787
spec 73 1 8188
spec 11788 11495 11789
refl 11782
law 11791
subst 11785 11781 11504 11790 11792
spec 11788 11699 11789
subst 11780 11782 11505 11793 11794
refl 11777
law 11796
subst 11779 11772 11505 11795 11797
+ 1 11774
= 11775 11799
refl 11773
law 11801
subst 11800 52 1 8196 11802
subst 11776 11777 11708 11798 11803
spec 8203 11700 8204
subst 11771 11773 11708 11804 11805
refl 11768
law 11807
subst 11770 11762 11708 11806 11808
+ 1 11765
= 11766 11810
= 11764 1
* 51 11700
+ 10277 11813
* 51 11704
+ 10277 11815
= 11816 1
+ 51 11813
+ 51 11815
= 11819 231
= 11815 1
* 51 11699
+ 55 11822
* 51 11703
+ 442 11824
= 11825 1
+ 1 11822
+ 5 11824
= 11828 8
= 11824 1
* 51 11495
+ 55 11831
* 51 724
+ 442 11833
= 11834 1
+ 1 11831
+ 5 11833
= 11837 8
spec 56 11495 1689
refl 11836
law 11840
subst 11838 11831 11495 11839 11841
+ 1 11833
= 11834 11843
refl 11832
law 11845
subst 11844 55 1 8700 11846
subst 11835 11836 11699 11842 11847
spec 9591 1 9592
spec 9590 11495 11849
subst 11830 11832 11699 11848 11850
refl 11827
law 11852
subst 11829 11822 11699 11851 11853
+ 1 11824
= 11825 11855
refl 11823
law 11857
subst 11856 55 1 8700 11858
subst 11826 11827 11700 11854 11859
spec 9590 11699 11849
subst 11821 11823 11700 11860 11861
refl 11818
law 11863
subst 11820 11813 11700 11862 11864
+ 1 11815
= 11816 11866
refl 11814
law 11868
subst 11867 10277 51 10292 11869
subst 11817 11818 11701 11865 11870
spec 10299 11700 10300
subst 11812 11814 11701 11871 11872
refl 11763
law 11874
subst 11811 11761 11701 11873 11875
subst 11767 11768 11709 11809 11876
spec 8306 1 8307
spec 8305 11701 11878
subst 11707 11763 11709 11877 11879
subst 11707 11709 11510 11760 11880
* 231 11512
* 8302 11515
= 11883 8303
= 11515 1
* 231 231
* 8302 8302
= 11887 1
+ 231 11699
spec 10161 11699 10740
* 1 231
+ 10297 11891
* 51 8302
* 5 8302
+ 11893 11894
= 11895 1
+ 231 11891
+ 8302 11894
= 11898 10160
= 11894 1
+ 52 11495
+ 8134 724
+ 1 724
= 11902 11903
refl 11901
law 11905
subst 11904 52 1 8196 11906
spec 8203 1 8204
subst 11900 11901 11699 11907 11908
refl 11897
law 11910
subst 11899 11891 11699 11909 11911
+ 1 11894
= 11895 11913
= 11893 1
+ 10277 442
= 11916 1
+ 51 55
+ 51 442
= 11919 231
refl 11918
law 11921
subst 11920 55 1 8700 11922
+ 1 442
= 11916 11924
refl 10298
law 11926
subst 11925 10277 51 10292 11927
subst 11917 11918 231 11923 11928
spec 10299 1 10300
subst 11915 10298 231 11929 11930
refl 11892
law 11932
subst 11914 10297 231 11931 11933
subst 11896 11897 11889 11912 11934
spec 8305 231 11878
subst 11888 11892 11889 11935 11936
subst 11888 11889 11701 11890 11937
* 231 193
* 8302 6
= 11940 8303
refl 11939
law 11942
subst 11941 193 231 10763 11943
* 1 6
= 11515 11945
refl 11512
law 11947
subst 11946 193 231 10763 11948
subst 11885 11939 11886 11944 11949
subst 11885 11886 11701 11938 11950
refl 11882
law 11952
subst 11884 11512 11701 11951 11953
* 1 11515
= 11516 11955
refl 11513
law 11957
subst 11956 193 231 10763 11958
subst 11698 11882 11702 11954 11959
subst 11698 11702 11510 11881 11960
refl 11514
law 11962
subst 11697 11513 11510 11961 11963
subst 11519 11679 11520 11696 11964
subst 11519 11520 11511 11678 11965
subst 11518 11514 11511 11966 11963
+ 51 231
+ 51 11699
* 11968 11969
+ 51 8302
+ 51 11703
* 11971 11972
= 11973 1
+ 1 11708
+ 51 11975
+ 11969 11976
+ 5 11710
+ 51 11978
+ 11972 11979
= 11980 1
+ 11699 11976
+ 51 11982
+ 11703 11979
+ 51 11984
= 11985 231
= 11984 1
+ 11495 11976
+ 1 11988
+ 724 11979
+ 5 11990
= 11991 8
= 11990 1
+ 11495 11975
+ 51 11994
+ 724 11978
+ 51 11996
= 11997 231
= 11996 1
spec 11732 11708 11733
subst 11999 11726 11508 11737 12000
refl 11995
law 12002
subst 11998 11994 11508 12001 12003
spec 11568 11975 11575
subst 11993 11995 11536 12004 12005
refl 11989
law 12007
subst 11992 11988 11536 12006 12008
spec 11739 11976 11740
subst 11987 11989 11537 12009 12010
subst 11987 11537 11510 11538 12011
refl 11983
law 12013
subst 11986 11982 11510 12012 12014
+ 11972 1
+ 51 11738
= 12016 12017
spec 10162 11699 10163
spec 12018 11976 12019
subst 11981 11983 11511 12015 12020
* 51 11969
* 231 11969
+ 12022 12023
* 51 11972
* 8302 11972
+ 12025 12026
= 12027 1
+ 11969 12023
+ 11972 12026
= 12030 12016
= 12026 1
+ 1 11504
+ 11969 12033
+ 5 11521
+ 11972 12035
= 12036 1
+ 11699 12033
+ 51 12038
+ 11703 12035
+ 51 12040
= 12041 231
= 12040 1
+ 11495 12033
+ 1 12044
+ 724 12035
+ 5 12046
= 12047 8
spec 11732 11504 11733
refl 12045
law 12050
subst 12048 12044 11708 12049 12051
spec 11739 12033 11740
subst 12043 12045 11975 12052 12053
refl 12039
law 12055
subst 12042 12038 11975 12054 12056
spec 12018 12033 12019
subst 12037 12039 11976 12057 12058
* 1 11969
+ 12022 12060
* 5 11972
+ 12025 12062
= 12063 1
+ 11969 12060
+ 11972 12062
= 12066 12016
= 12062 1
+ 52 11781
+ 8134 11783
= 12070 1
+ 1 11781
+ 5 11783
= 12073 8
refl 12072
law 12075
subst 12074 11781 11504 11790 12076
+ 1 11783
= 12070 12078
refl 12069
law 12080
subst 12079 52 1 8196 12081
subst 12071 12072 12033 12077 12082
spec 8203 11699 8204
subst 12068 12069 12033 12083 12084
refl 12065
law 12086
subst 12067 12060 12033 12085 12087
+ 1 12062
= 12063 12089
= 12025 1
+ 10277 11822
+ 10277 11824
= 12093 1
+ 51 11822
+ 51 11824
= 12096 231
refl 12095
law 12098
subst 12097 11822 11699 11851 12099
= 12093 11855
refl 12092
law 12102
subst 12101 10277 51 10292 12103
subst 12094 12095 11969 12100 12104
spec 10299 11699 10300
subst 12091 12092 11969 12105 12106
refl 12061
law 12108
subst 12090 12022 11969 12107 12109
subst 12064 12065 12034 12088 12110
spec 8305 11969 11878
subst 12032 12061 12034 12111 12112
subst 12032 12034 11976 12059 12113
refl 12029
law 12115
subst 12031 12023 11976 12114 12116
+ 1 12026
= 12027 12118
refl 12024
law 12120
subst 12119 12022 11969 12107 12121
subst 12028 12029 11977 12117 12122
* 11971 1
+ 55 8303
= 12124 12125
spec 8306 231 8307
spec 12126 11969 12127
subst 11974 12024 11977 12123 12128
subst 11974 11977 11511 12021 12129
* 193 1
s 12131
* 11968 12132
* 11971 11501
= 12134 12124
= 11501 1
+ 11699 51
+ 11703 51
= 12138 1
+ 51 11495
+ 1 12140
spec 9623 11495 9625
+ 11495 51
+ 1 12143
+ 724 51
+ 5 12145
= 12146 8
= 11566 11903
spec 15 11495 1689
spec 12148 51 12149
refl 12144
law 12151
subst 12147 12143 12140 12150 12152
spec 11739 51 11740
subst 12139 12144 12141 12153 12154
subst 12139 12141 11969 12142 12155
s 11699
= 1 12138
+ 11699 0
s 12159
+ 11703 0
s 12161
= 12162 193
add0 11699
law 12164
refl 12160
law 12166
subst 12163 12159 11699 12165 12167
addS 11699 0
law 12169
subst 12139 12160 12157 12168 12170
refl 12137
law 12172
subst 12158 12137 12157 12171 12173
= 11501 193
= 11500 1
* 231 1
* 8302 5
= 12178 1
+ 55 11495
+ 442 724
= 12181 11903
refl 12180
law 12183
subst 12182 55 1 8700 12184
spec 8305 1 11878
subst 12179 12180 11699 12185 12186
= 11500 64
refl 12131
law 12189
subst 12188 193 231 10763 12190
subst 12176 12177 11699 12187 12191
refl 12132
law 12193
subst 12175 12131 11699 12192 12194
subst 12136 12157 12137 12174 12195
subst 12136 12137 11969 12156 12196
refl 12133
law 12198
subst 12135 12132 11969 12197 12199
* 1 11501
= 11502 12201
s 193
= 5666 1
+ 231 51
+ 8302 51
= 12206 1
+ 51 10744
+ 51 10712
= 12209 231
refl 12208
law 12211
subst 12210 10744 231 10746 12212
spec 10161 51 10740
subst 12207 12208 11968 12213 12214
s 231
= 1 12206
+ 231 0
s 12218
+ 8302 0
s 12220
= 12221 193
add0 231
law 12223
refl 12219
law 12225
subst 12222 12218 231 12224 12226
addS 231 0
law 12228
subst 12207 12219 12216 12227 12229
refl 12205
law 12231
subst 12217 12205 12216 12230 12232
= 5666 193
refl 12203
law 12235
subst 12234 193 231 10763 12236
subst 12204 12216 12205 12233 12237
subst 12204 12205 11968 12215 12238
* 12203 12132
refl 12240
law 12241
subst 12202 12203 11968 12239 12242
subst 11503 12133 11970 12200 12243
subst 11503 11970 11511 12130 12244
subst 11503 11511 11514 11967 12245
subst 11498 193 5 11499 12246
mp 11491 11492 12247
intro 12248
mp 11488 1689 12249
intro 12250
gen 12251
mp 196 11482 12252
intro 12253
dne 12254
intro 12255
gen 12256
mp 732 11480 12257
intro 12258
= 8 268
imp 12260 89
all 12261
imp 12262 89
imp 12263 709
imp 235 12264
all 12265
imp 12266 713
imp 12267 89
imp 12268 89
imp 235 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 721 12274
all 12275
imp 216 89
all 12277
imp 12278 89
imp 12279 709
imp 235 12280
all 12281
imp 12282 200
imp 12283 89
imp 12284 89
imp 235 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
ind 721
= 59 168
imp 12292 89
all 12293
imp 12294 89
imp 12279 12295
imp 235 12296
all 12297
imp 102 89
imp 12298 12299
imp 12300 89
imp 12301 89
imp 514 12302
imp 12303 89
spec 12288 193 1689
mp 514 1689 10681
= 231 0
imp 12307 89
all 12308
imp 12309 89
spec 181 0 1689
imp 108 235
imp 670 12312
all 12313
spec 125 51 1689
spec 12314 1 12315
spec 12313 0 12316
mp 235 12317 1689
mp 12279 12318 1689
mp 12310 12311 12319
intro 12320
dne 12321
intro 12322
intro 12323
gen 12324
mp 12298 1689 12325
mp 102 12326 7431
intro 12327
mp 12301 12306 12328
intro 12329
mp 12304 12305 12330
intro 12331
mp 12290 12291 12332
= 8 245
imp 12334 89
all 12335
imp 12336 89
imp 12337 709
imp 235 12338
all 12339
imp 919 89
imp 12340 12341
imp 12342 89
imp 12343 89
imp 235 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
* 5 168
= 231 12350
imp 12351 89
all 12352
imp 12353 89
* 17 268
= 59 12355
imp 12356 89
all 12357
imp 12358 89
imp 12263 12359
imp 235 12360
all 12361
= 113 12350
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12362 12367
imp 12368 89
imp 12369 89
imp 12354 12370
imp 12371 89
spec 12347 11945 1689
= 231 168
imp 12374 89
all 12375
imp 12376 89
spec 677 1 1689
spec 676 6 12378
mp 235 12379 1689
spec 514 5 1689
mp 12377 12380 12381
mp 12354 1689 12382
= 1 168
imp 12384 89
= 70 112
imp 12386 89
all 12387
imp 12388 89
= 70 148
imp 12390 89
all 12391
imp 12392 89
imp 12389 12393
spec 690 1 1689
spec 689 5 12395
spec 12394 168 12396
imp 747 795
imp 235 12398
spec 12399 1 1689
mp 235 12400 1689
spec 692 17 9995
spec 209 168 9993
mp 12263 12403 1689
mp 12385 12404 1689
mp 362 12402 12405
mp 705 12401 12406
mp 709 12397 12407
mp 12359 1689 12408
intro 12409
= 64 12350
spec 12357 5 1689
= 10116 12355
subst 4250 1 168 1689 4400
* 1 268
= 350 12415
spec 66 168 1689
spec 12416 5 12417
subst 12413 168 1 12414 12418
mp 12411 12412 12419
intro 12420
mp 12359 1689 12421
intro 12422
mp 12385 12410 12423
intro 12424
dne 12425
intro 12426
intro 12427
gen 12428
mp 12362 1689 12429
= 8 12350
imp 12431 89
all 12432
imp 12433 89
spec 6547 1 6548
spec 7604 11945 12435
mp 121 12436 1689
spec 700 1 1689
spec 699 6 12438
mp 12377 12439 12381
mp 12434 12437 12440
mp 12366 12430 12441
intro 12442
mp 12369 12383 12443
intro 12444
mp 12372 12373 12445
intro 12446
intro 12447
mp 121 1689 1689
intro 12449
intro 12450
mp 714 1689 12451
intro 12452
dne 12453
mp 121 12448 12454
intro 12455
mp 712 1689 1689
intro 12457
intro 12458
mp 714 1689 12459
intro 12460
dne 12461
mp 712 12456 12462
intro 12463
mp 715 1689 1689
intro 12465
intro 12466
mp 717 1689 12467
intro 12468
dne 12469
mp 715 12464 12470
intro 12471
mp 717 1689 6722
intro 12473
dne 12474
mp 235 12472 12475
intro 12476
mp 718 12477 1689
mp 12349 1689 12478
intro 12479
gen 12480
mp 720 1689 12481
intro 12482
dne 12483
intro 12484
gen 12485
mp 12276 12333 12486
gen 12487
mp 723 12259 12488
intro 12489
+ 8137 1
= 12491 69
imp 12492 89
all 12493
imp 12494 89
= 25 8137
imp 12496 89
all 12497
imp 12498 89
= 113 8979
imp 12500 89
all 12501
imp 12502 89
+ 8979 1
= 12504 5
imp 12505 89
all 12506
imp 12507 89
imp 12508 121
imp 12503 12509
spec 7605 8134 7606
spec 12510 59 12511
= 5 8134
imp 291 121
spec 110 5 1689
spec 12514 8134 12515
= 1 8137
refl 8134
law 12518
subst 12517 8134 5 8160 12519
mp 12513 12516 12520
mp 12499 12512 12521
= 12504 148
imp 12523 89
all 12524
imp 12525 89
imp 235 12526
imp 9810 12527
= 147 284
imp 12529 89
all 12530
imp 12531 89
imp 108 12532
imp 7655 12533
all 12534
= 6276 112
imp 12536 89
all 12537
imp 12538 89
+ 3178 1
= 12540 148
imp 12541 89
all 12542
imp 12543 89
imp 108 12544
imp 12539 12545
all 12546
all 12547
spec 157 5 1689
spec 12548 5 12549
spec 12535 51 12550
spec 12528 1 12551
mp 6757 12552 6759
mp 235 12553 1689
mp 12495 12522 12554
intro 12555
gen 12556
gen 12557
mp 701 12490 12558
intro 12559
+ 10714 1
= 12561 10712
imp 12562 89
all 12563
imp 12564 89
= 8857 18
imp 12566 89
all 12567
imp 12568 89
imp 12569 7602
all 12570
spec 166 5 1689
spec 12571 1 12572
spec 164 51 12573
= 169 10712
imp 12575 89
all 12576
imp 12577 89
= 12561 168
imp 12579 89
all 12580
imp 12581 89
+ 9140 1
= 12583 268
imp 12584 89
all 12585
imp 12586 89
= 12583 5
imp 12588 89
all 12589
imp 12590 89
imp 5411 12591
imp 12587 12592
+ 8314 1
= 12594 17
imp 12595 89
all 12596
imp 12597 89
= 12594 5
imp 12599 89
all 12600
imp 12601 89
imp 108 12602
imp 12598 12603
all 12604
spec 125 10712 1689
spec 12605 6 12606
spec 12593 10744 12607
= 10712 6
imp 10716 12591
spec 110 10712 1689
spec 12610 6 12611
refl 6
law 12613
subst 12384 6 8302 10733 12614
subst 10716 8302 6 12615 10713
mp 12609 12612 12616
mp 12582 12608 12617
= 7 10712
imp 12619 89
all 12620
imp 12621 89
= 269 168
imp 12623 89
all 12624
imp 12625 89
imp 186 5411
imp 12626 12627
spec 6820 193 6821
spec 12628 10744 12629
mp 173 12630 1689
= 193 10744
imp 10743 186
spec 110 193 1689
spec 12633 10744 12634
subst 10747 10744 231 10746 10761
subst 10743 231 10744 12636 10763
mp 12632 12635 12637
mp 12622 12631 12638
mp 12578 12618 12639
mp 12565 12574 12640
intro 12641
gen 12642
gen 12643
mp 694 12560 12644
intro 12645
= 8642 314
imp 12647 89
all 12648
imp 12649 89
* 112 64
= 12651 69
spec 12648 64 1689
* 127 3173
= 12654 1
* 679 5
* 284 17
= 12657 10116
refl 12656
law 12659
subst 12658 679 17 1689 12660
= 1 12657
spec 9496 1 9497
spec 9024 5 12663
subst 12662 12656 12651 12664 12660
subst 12655 12656 69 12661 12665
mp 12652 12653 12666
intro 12667
mp 12650 1689 12668
intro 12669
gen 12670
mp 682 1689 12671
intro 12672
dne 12673
intro 12674
gen 12675
gen 12676
gen 12677
mp 691 12646 12678
intro 12679
+ 10277 1
= 12681 69
imp 12682 89
all 12683
imp 12684 89
= 231 10277
imp 12686 89
all 12687
imp 12688 89
= 12681 5
imp 12690 89
all 12691
imp 12692 89
imp 12693 235
imp 12689 12694
spec 12314 10277 12315
spec 12695 59 12696
= 51 10277
= 51 1
imp 12699 235
spec 110 51 1689
spec 12700 10277 12701
= 1 10277
refl 10277
law 12704
subst 12703 10277 51 10292 12705
mp 12698 12702 12706
mp 12689 12697 12707
= 12681 148
imp 12709 89
all 12710
imp 12711 89
imp 235 12712
imp 309 12713
= 7666 284
imp 12715 89
all 12716
imp 12717 89
imp 108 12718
imp 743 12719
all 12720
spec 7681 5 7682
spec 12721 51 12722
spec 12714 1 12723
mp 670 12724 1689
mp 235 12725 1689
mp 12685 12708 12726
intro 12727
intro 12728
gen 12729
gen 12730
mp 678 12680 12731
intro 12732
= 51 449
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
imp 447 12738
imp 12739 89
= 51 384
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
imp 382 12745
imp 12746 89
= 51 472
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 470 12752
imp 12753 89
imp 12747 12754
imp 460 12755
all 12756
all 12757
imp 12740 89
imp 12758 12759
imp 12760 89
imp 12761 89
imp 12740 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
spec 664 51 1689
s 10277
= 441 12769
imp 12770 89
all 12771
imp 12772 89
* 1 12769
+ 12774 51
= 51 12775
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
imp 12773 12780
imp 12781 89
* 168 51
s 12783
= 7 12784
imp 12785 89
all 12786
imp 12787 89
* 1 12784
+ 12789 5
= 51 12790
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
imp 12788 12795
imp 12796 89
* 464 51
s 12798
= 463 12799
imp 12800 89
all 12801
imp 12802 89
* 1 12799
+ 12804 461
= 51 12805
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
imp 12803 12810
imp 12811 89
imp 12797 12812
imp 460 12813
all 12814
all 12815
imp 12782 89
imp 12816 12817
imp 12818 89
imp 12819 89
imp 12782 12820
imp 12821 89
spec 12765 51 1689
+ 440 0
= 12824 12769
spec 12771 0 1689
= 12824 1
+ 51 51
= 1 12769
= 12769 1
= 1 12828
= 12828 1
+ 51 0
s 12833
= 12834 193
add0 51
law 12836
refl 12834
law 12838
subst 12835 12833 51 12837 12839
addS 51 0
law 12841
subst 12832 12834 440 12840 12842
refl 12828
law 12844
subst 12831 12828 440 12843 12845
= 12769 193
refl 12769
law 12848
subst 12847 10277 51 10292 12849
subst 12830 440 12828 12846 12850
subst 12829 12769 12828 12851 12849
+ 12828 0
add0 12828
law 12854
= 12824 10749
refl 12824
law 12857
subst 12856 440 12828 12846 12858
subst 12827 12853 12828 12855 12859
subst 12827 12828 12769 12852 12860
mp 12825 12826 12861
intro 12862
mp 12773 1689 12863
* 0 12769
+ 12865 51
= 51 12866
spec 12777 0 1689
= 1 12866
= 12866 1
+ 0 51
spec 3 51 1689
= 12866 10744
= 12865 1
* 0 12828
spec 49 12828 1689
= 12865 48
refl 12865
law 12878
subst 12877 12769 12828 12851 12879
subst 12874 12875 0 12876 12880
refl 12866
law 12882
subst 12873 12865 0 12881 12883
subst 12870 12871 51 12872 12884
subst 12869 12866 51 12885 12883
mp 12867 12868 12886
intro 12887
mp 12779 12864 12888
intro 12889
mp 12782 1689 12890
mp 12816 1689 6833
mp 12782 12892 12890
intro 12893
mp 12819 12891 12894
intro 12895
mp 12822 12823 12896
intro 12897
mp 12767 12768 12898
intro 12899
mp 666 12733 12900
intro 12901
imp 204 89
spec 243 1 1689
spec 242 5 12904
mp 12903 12905 1689
mp 186 1689 12906
intro 12907
dne 12908
intro 12909
gen 12910
gen 12911
mp 654 12902 12912
intro 12913
= 246 4866
imp 12915 89
all 12916
imp 12917 89
+ 4871 127
= 17 12919
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
imp 12918 12924
imp 12925 89
imp 12926 89
imp 4863 12927
imp 12928 89
imp 12929 89
imp 456 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 4891 104
imp 12938 12939
all 12940
all 12941
imp 649 12942
all 12943
= 246 443
imp 12945 89
all 12946
imp 12947 89
+ 448 127
= 17 12949
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
imp 12948 12954
imp 12955 89
imp 12956 89
imp 483 12957
imp 12958 89
imp 12959 89
imp 456 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 507 104
imp 12968 12969
all 12970
all 12971
ind 649
spec 509 5 1689
mp 12968 12974 1689
subst 291 51 1 4851 12975
intro 12976
intro 12977
gen 12978
gen 12979
mp 12972 12973 12980
= 17 350
imp 12982 89
imp 1217 12983
imp 12984 89
imp 12985 89
all 12986
= 269 5061
imp 12988 89
all 12989
imp 12990 89
+ 5066 112
= 17 12992
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
imp 12991 12997
imp 12998 89
imp 12999 89
imp 5055 13000
imp 13001 89
imp 13002 89
imp 456 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
= 5 256
imp 13012 89
imp 3129 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
imp 13011 13018
spec 620 17 1689
spec 13019 5 13020
mp 12938 13021 1689
= 17 256
imp 13023 89
imp 3129 13024
imp 13025 89
imp 13026 89
all 13027
= 246 5061
imp 13029 89
all 13030
imp 13031 89
+ 5066 127
= 17 13033
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
imp 13032 13038
imp 13039 89
imp 13040 89
imp 5055 13041
imp 13042 89
imp 13043 89
imp 456 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 5127 89
imp 5174 13053
imp 13054 89
imp 13055 89
imp 456 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
= 5 10884
imp 13065 89
imp 3040 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
imp 13064 13071
spec 620 112 1689
spec 13072 5 13073
mp 13052 13074 1689
= 11351 1
mp 13023 1689 1689
intro 13077
intro 13078
mp 13025 1689 13079
intro 13080
dne 13081
subst 7956 17 256 13082 7963
= 11351 10884
= 1117 1295
imp 13085 89
all 13086
imp 13087 89
+ 1300 247
= 17 13089
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
imp 13088 13094
imp 13095 89
imp 13096 89
imp 1292 13097
imp 13098 89
imp 13099 89
imp 456 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 3040 291
imp 13108 13109
imp 3634 104
imp 1442 13111
all 13112
spec 13113 5 1689
spec 13110 1 13114
= 112 253
imp 13116 89
imp 3274 13117
mp 3274 1689 1689
intro 13119
intro 13120
mp 13118 1689 13121
intro 13122
dne 13123
mp 3274 13115 13124
mp 3129 1689 1689
intro 13126
intro 13127
mp 13025 1689 13128
intro 13129
dne 13130
mp 3129 13125 13131
refl 253
law 13133
subst 13084 5 1 13132 13134
subst 13076 256 17 13083 13135
mp 13116 1689 1689
intro 13137
intro 13138
mp 13118 1689 13139
intro 13140
dne 13141
subst 3164 253 17 13136 13142
mp 1690 1689 13143
intro 13144
gen 13145
mp 13028 13075 13146
intro 13147
dne 13148
mp 37 1689 13149
intro 13150
gen 13151
mp 12987 13022 13152
intro 13153
dne 13154
intro 13155
intro 13156
gen 13157
gen 13158
intro 13159
gen 13160
mp 12944 12981 13161
mp 650 12914 13162
intro 13163
imp 12987 89
= 112 256
imp 13166 89
imp 3129 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
s 11351
= 7 13173
imp 13174 89
all 13175
imp 13176 89
* 1 13173
+ 13178 5
= 112 13179
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
imp 13177 13184
imp 13185 89
imp 13186 89
all 13187
imp 5252 89
all 13189
imp 13190 89
all 13191
spec 537 5 1689
spec 13192 1 13193
spec 535 112 13194
= 127 10884
imp 13196 89
imp 3040 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
spec 13200 1 1689
= 127 449
imp 13204 89
all 13205
imp 13206 89
imp 13207 89
imp 447 13208
imp 13209 89
= 539 384
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
imp 382 13215
imp 13216 89
= 539 472
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
imp 470 13222
imp 13223 89
imp 13217 13224
imp 1187 13225
all 13226
all 13227
= 169 1192
imp 13229 89
all 13230
imp 13231 89
+ 1197 17
= 127 13233
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 13232 13238
imp 13239 89
imp 13240 89
imp 13228 13241
imp 13242 89
imp 13243 89
imp 13210 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
spec 3127 17 1689
= 441 5321
imp 13251 89
all 13252
imp 13253 89
+ 5326 51
= 112 13255
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
imp 13254 13260
imp 13261 89
* 464 127
s 13263
= 463 13264
imp 13265 89
all 13266
imp 13267 89
* 1 13264
+ 13269 461
= 247 13270
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
imp 13268 13275
imp 13276 89
imp 1030 13277
imp 580 13278
all 13279
all 13280
imp 13281 13187
imp 13282 89
imp 13283 89
imp 13262 13284
imp 13285 89
spec 13247 5 1689
mp 13262 1689 1689
= 269 1293
imp 13289 89
all 13290
imp 13291 89
* 5365 247
s 13293
= 5440 13294
imp 13295 89
all 13296
imp 13297 89
* 1 13294
+ 13299 4681
= 539 13300
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 13298 13305
imp 13306 89
imp 6072 13307
imp 13292 13308
* 464 539
s 13310
= 463 13311
imp 13312 89
all 13313
imp 13314 89
* 1 13311
+ 13316 461
= 576 13317
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
imp 13315 13322
imp 13323 89
imp 886 13324
imp 5131 13325
all 13326
spec 13327 5 1689
spec 13309 1 13328
= 1572 1093
imp 13330 89
all 13331
imp 13332 89
imp 6316 5411
imp 6601 13334
spec 6820 539 6821
spec 13335 540 13336
mp 580 13337 1689
spec 102 539 1689
mp 13333 13338 13339
mp 4860 13329 13340
mp 1030 13341 1689
intro 13342
intro 13343
gen 13344
gen 13345
mp 13281 1689 13346
mp 13186 13347 1689
intro 13348
mp 13283 13288 13349
intro 13350
mp 13286 13287 13351
intro 13352
mp 13249 13250 13353
intro 13354
mp 3129 1689 13355
+ 585 1
* 4864 17
s 13358
= 13357 13359
imp 13360 89
all 13361
imp 13362 89
* 1 13359
+ 13364 584
= 112 13365
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
imp 13363 13370
imp 13371 89
= 246 13359
imp 13373 89
all 13374
imp 13375 89
+ 13364 127
= 112 13377
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
imp 13376 13382
imp 13383 89
* 5059 112
s 13385
= 1117 13386
imp 13387 89
all 13388
imp 13389 89
* 1 13386
+ 13391 247
= 127 13392
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
imp 13390 13397
imp 13398 89
= 7 13386
imp 13400 89
all 13401
imp 13402 89
+ 13391 5
= 127 13404
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 13403 13409
imp 13410 89
imp 13411 3164
imp 13399 13412
* 5112 127
s 13414
= 169 13415
imp 13416 89
all 13417
imp 13418 89
* 1 13415
+ 13420 17
= 247 13421
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
imp 13419 13426
imp 13427 89
= 7 13415
imp 13429 89
all 13430
imp 13431 89
+ 13420 5
= 247 13433
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
imp 13432 13438
imp 13439 89
imp 13440 104
imp 13428 13441
all 13442
imp 6072 104
imp 6060 13444
all 13445
all 13446
= 576 413
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
imp 411 13452
imp 13453 89
= 576 425
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
imp 424 13459
imp 13460 89
imp 13461 104
imp 13454 13462
all 13463
all 13464
all 13465
spec 438 17 1689
spec 13466 5 13467
spec 13447 245 13468
spec 13443 112 13469
spec 13413 256 13470
mp 13384 13471 1689
= 1117 248
imp 13473 89
all 13474
imp 13475 89
= 1504 540
imp 13477 89
all 13478
imp 13479 89
* 540 112
s 13481
= 7 13482
imp 13483 89
all 13484
imp 13485 89
* 1 13482
+ 13487 5
= 127 13488
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
imp 13486 13493
imp 13494 89
+ 1192 1
= 13496 13386
imp 13497 89
all 13498
imp 13499 89
+ 13391 1191
= 127 13501
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
imp 13500 13506
imp 13507 89
imp 13495 13508
imp 13480 13509
imp 4860 13278
all 13511
spec 13512 127 1689
spec 13510 1 13513
spec 92 245 1689
mp 13476 13514 13515
mp 13186 13516 1689
mp 13372 13472 13517
mp 13166 13356 13518
intro 13519
mp 13169 13203 13520
intro 13521
mp 13202 1689 13522
intro 13523
gen 13524
mp 13188 13195 13525
intro 13526
dne 13527
intro 13528
mp 563 1689 1689
intro 13530
intro 13531
mp 565 1689 13532
intro 13533
dne 13534
mp 563 13529 13535
intro 13536
mp 547 1689 1689
intro 13538
intro 13539
mp 565 1689 13540
intro 13541
dne 13542
mp 547 13537 13543
intro 13544
mp 566 1689 1689
intro 13546
intro 13547
mp 568 1689 13548
intro 13549
dne 13550
mp 566 13545 13551
intro 13552
mp 568 1689 5963
intro 13554
dne 13555
mp 456 13553 13556
intro 13557
mp 569 13558 1689
mp 13172 1689 13559
intro 13560
gen 13561
mp 571 1689 13562
intro 13563
dne 13564
mp 13165 1689 13565
intro 13566
gen 13567
mp 574 1689 13568
intro 13569
dne 13570
intro 13571
gen 13572
gen 13573
mp 621 13164 13574
intro 13575
imp 400 89
all 13577
+ 834 5
= 13579 17
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
imp 424 13584
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
* 193 5
spec 526 13590 1689
spec 13589 17 13591
imp 432 89
all 13593
imp 13594 89
spec 13593 1 1689
= 13579 247
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
imp 424 13601
imp 13602 89
imp 13603 432
* 760 1
+ 13605 5
= 13606 539
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
imp 5090 13611
imp 13612 89
imp 13613 5099
all 13614
= 393 576
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
imp 382 13620
imp 13621 89
= 576 384
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
imp 382 13627
imp 13628 89
imp 13622 13629
all 13630
all 13631
spec 531 112 1689
spec 13632 17 13633
spec 13615 5 13634
spec 13604 1 13635
mp 400 13636 1689
mp 391 13596 13637
intro 13638
mp 13595 1689 13639
intro 13640
gen 13641
mp 13578 13592 13642
intro 13643
dne 13644
gen 13645
gen 13646
gen 13647
mp 538 13576 13648
intro 13649
mp 382 1689 1689
intro 13651
intro 13652
mp 399 1689 13653
intro 13654
dne 13655
mp 382 1689 13656
mp 397 1689 1689
intro 13658
intro 13659
mp 399 1689 13660
intro 13661
dne 13662
spec 415 1 1689
+ 7539 17
= 13665 42
= 834 412
spec 66 378 1689
spec 13667 1 13668
refl 393
law 13670
subst 13666 392 383 13669 13671
= 1 13665
subst 13673 393 127 1689 13671
subst 2570 393 384 13672 13674
mp 385 13664 13675
intro 13676
mp 417 1689 13677
intro 13678
gen 13679
mp 396 13663 13680
intro 13681
dne 13682
mp 388 13657 13683
intro 13684
intro 13685
gen 13686
gen 13687
gen 13688
gen 13689
mp 532 13650 13690
intro 13691
= 363 168
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
imp 362 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
imp 525 13702
all 13703
= 7 168
imp 13705 89
all 13706
imp 13707 89
+ 611 5
= 13709 0
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 13708 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
ind 525
+ 58 0
= 13721 0
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 514 13726
imp 13727 89
spec 13717 0 1689
* 193 0
+ 13730 0
= 13731 0
spec 13723 0 1689
* 6 0
+ 13734 0
= 13735 1
mul0 193
law 13737
add0 13730
law 13739
subst 13736 13730 0 13738 13740
mp 13732 13733 13741
intro 13742
mp 13725 12306 13743
intro 13744
mp 13728 13729 13745
intro 13746
mp 13719 13720 13747
+ 256 5
= 13749 268
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 9788 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
mp 519 1689 1689
intro 13760
intro 13761
mp 521 1689 13762
intro 13763
dne 13764
+ 10884 5
= 13766 245
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
imp 9875 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
= 6 268
imp 13777 89
= 5360 245
imp 13779 89
all 13780
imp 13781 89
+ 256 168
= 13783 268
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 13782 13788
imp 13789 89
spec 13774 6 1689
imp 10711 89
= 5366 5
imp 13793 89
all 13794
imp 13795 89
imp 13792 13796
imp 5411 13797
spec 210 6 1689
spec 13798 268 13799
mp 6765 13800 1689
mp 13778 13801 1689
mp 13782 1689 13802
+ 350 6
= 13804 168
spec 13785 1 1689
+ 253 168
= 13807 1
s 363
+ 253 17
s 13810
= 13811 193
refl 13809
law 13813
subst 13812 363 17 1689 13814
addS 350 5
law 13816
subst 13808 13809 168 13815 13817
mp 13805 13806 13818
intro 13819
mp 13787 13803 13820
intro 13821
mp 13790 13791 13822
intro 13823
mp 13776 1689 13824
intro 13825
+ 256 0
= 13827 268
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
imp 4914 13832
imp 13833 89
spec 13774 0 1689
spec 514 112 1689
mp 4914 1689 13836
* 268 193
+ 13838 0
= 13839 168
spec 13829 193 1689
* 245 6
+ 13842 0
= 13843 1
+ 350 268
+ 253 245
= 13846 1
+ 64 1
+ 64 168
= 13848 13849
= 1 245
subst 12384 6 268 1689 12614
refl 268
law 13853
subst 13851 268 6 13852 13854
+ 58 6
refl 13856
law 13857
subst 13850 6 268 13855 13858
subst 13847 13804 168 13818 13859
mulS 268 1
law 13861
add0 13838
law 13863
subst 13844 13838 13845 13862 13864
subst 13844 13845 168 13860 13865
mp 13840 13841 13866
intro 13867
mp 13831 13837 13868
intro 13869
mp 13834 13835 13870
intro 13871
mp 13776 1689 13872
intro 13873
mp 13778 13826 13874
intro 13875
dne 13876
mp 13776 1689 13877
intro 13878
gen 13879
mp 518 13765 13880
intro 13881
dne 13882
intro 13883
mp 362 1689 1689
intro 13885
intro 13886
mp 521 1689 13887
intro 13888
dne 13889
mp 362 13884 13890
mp 13759 1689 13891
intro 13892
gen 13893
mp 524 1689 13894
intro 13895
dne 13896
intro 13897
gen 13898
mp 13704 13748 13899
gen 13900
mp 527 13692 13901
intro 13902
imp 97 514
spec 175 0 1689
spec 13904 1 13905
mp 97 13906 9770
gen 13907
mp 515 13903 13908
intro 13909
= 5 51
= 17 51
= 246 5321
imp 13913 89
all 13914
imp 13915 89
+ 5326 127
= 112 13917
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
imp 13916 13922
imp 13923 89
= 112 1
imp 5334 13925
imp 13924 13926
= 169 5283
imp 13928 89
all 13929
imp 13930 89
+ 5288 17
= 127 13932
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
imp 13931 13937
imp 13938 89
= 7 5283
imp 13940 89
all 13941
imp 13942 89
+ 5288 5
= 127 13944
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
imp 13943 13949
imp 13950 89
imp 13951 104
imp 13939 13952
all 13953
= 539 413
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
imp 411 13959
imp 13960 89
= 539 425
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
imp 424 13966
imp 13967 89
imp 13968 104
imp 13961 13969
all 13970
all 13971
all 13972
spec 438 5 1689
spec 13973 1 13974
spec 436 0 13975
spec 13954 17 13976
spec 13927 51 13977
mp 495 13978 1689
mp 456 13979 1689
intro 13980
mp 495 1689 1689
intro 13982
intro 13983
mp 497 1689 13984
intro 13985
dne 13986
mp 495 13981 13987
intro 13988
mp 483 1689 1689
intro 13990
intro 13991
mp 497 1689 13992
intro 13993
dne 13994
mp 483 13989 13995
intro 13996
mp 498 1689 1689
intro 13998
intro 13999
mp 500 1689 14000
intro 14001
dne 14002
mp 498 13997 14003
intro 14004
mp 500 1689 5963
intro 14006
dne 14007
mp 456 14005 14008
intro 14009
mp 501 14010 1689
mp 13912 1689 14011
intro 14012
gen 14013
mp 503 1689 14014
intro 14015
dne 14016
mp 13911 1689 14017
intro 14018
gen 14019
mp 506 1689 14020
intro 14021
dne 14022
intro 14023
gen 14024
mp 510 13910 14025
intro 14026
+ 834 17
= 14028 247
imp 14029 89
all 14030
imp 14031 89
imp 14032 89
imp 411 14033
imp 14034 89
+ 7707 112
= 14036 539
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
imp 7520 14041
imp 14042 89
= 7 6877
imp 14044 89
all 14045
imp 14046 89
+ 7707 5
= 14048 539
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
imp 14047 14053
imp 14054 89
imp 14055 291
imp 14043 14056
+ 7719 17
= 14058 576
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
imp 6916 14063
imp 14064 89
= 7 6912
imp 14066 89
all 14067
imp 14068 89
+ 7719 5
= 14070 576
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
imp 14069 14075
imp 14076 89
imp 14077 104
imp 14065 14078
all 14079
= 351 973
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 349 14085
imp 14086 89
= 363 973
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
imp 362 14092
imp 14093 89
imp 14094 104
imp 14087 14095
all 14096
all 14097
spec 375 127 1689
spec 14098 377 14099
spec 14080 5 14100
spec 14057 1 14101
+ 6882 5
= 539 14103
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
imp 14047 14108
imp 14109 89
imp 14110 14055
+ 7741 5
= 14112 576
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
imp 877 14117
imp 14118 89
imp 886 14119
all 14120
= 973 384
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 382 14126
imp 14127 89
= 393 973
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
imp 382 14133
imp 14134 89
imp 14128 14135
all 14136
all 14137
spec 404 127 1689
spec 14138 112 14139
spec 14121 17 14140
spec 14111 5 14141
mp 420 14142 1689
mp 14035 14102 14143
spec 14111 1 14141
mp 432 14145 1689
mp 13603 14144 14146
intro 14147
intro 14148
gen 14149
gen 14150
gen 14151
gen 14152
gen 14153
mp 439 14027 14154
intro 14155
mp 390 1689 13653
intro 14157
dne 14158
mp 382 1689 14159
spec 14030 1 1689
= 13665 1
subst 14162 384 127 7461 13672
mp 394 14161 14163
intro 14164
mp 14032 1689 14165
intro 14166
gen 14167
mp 387 7454 14168
intro 14169
dne 14170
mp 397 14160 14171
intro 14172
intro 14173
gen 14174
gen 14175
gen 14176
gen 14177
mp 405 14156 14178
intro 14179
imp 258 89
all 14181
= 254 13810
= 4710 6554
imp 14184 1691
spec 4719 17 4720
spec 14185 253 14186
+ 11351 127
= 14188 1
+ 10884 112
+ 11351 112
= 14190 14191
imp 705 291
imp 121 14193
spec 214 5 1689
spec 14194 1 14195
= 269 248
imp 14197 89
all 14198
imp 14199 89
= 246 540
imp 14201 89
all 14202
imp 14203 89
+ 584 112
= 14205 539
+ 10884 127
= 14207 539
imp 14208 204
imp 14206 14209
imp 14204 14210
= 1117 1093
imp 14212 89
all 14213
imp 14214 89
+ 1191 127
= 14216 576
* 540 1
+ 14218 247
= 14219 576
imp 14220 204
imp 14217 14221
imp 14215 14222
all 14223
= 1504 1293
imp 14225 89
all 14226
imp 14227 89
+ 3103 247
= 14229 973
* 1093 1
+ 14231 17
= 14232 973
imp 14233 204
imp 14230 14234
imp 14228 14235
all 14236
all 14237
= 246 1258
imp 14239 89
all 14240
imp 14241 89
+ 1294 112
= 14243 1006
* 1293 1
+ 14245 17
= 14246 1006
imp 14247 204
imp 14244 14248
imp 14242 14249
all 14250
all 14251
all 14252
= 254 1107
= 257 1107
imp 14255 204
imp 14254 14256
imp 252 14257
all 14258
all 14259
all 14260
all 14261
spec 266 247 1689
spec 14262 127 14263
spec 14253 17 14264
spec 14238 112 14265
spec 14224 1 14266
spec 14211 5 14267
mp 14200 14268 1689
mp 258 14269 1689
mp 255 14270 1689
mp 108 14196 14271
= 1117 540
imp 14273 89
all 14274
imp 14275 89
= 14188 539
= 14190 539
imp 14278 705
imp 14277 14279
imp 14276 14280
= 1504 1093
imp 14282 89
all 14283
imp 14284 89
+ 1191 247
= 14286 576
+ 14218 127
= 14288 576
imp 14289 204
imp 14287 14290
imp 14285 14291
all 14292
= 1094 1293
imp 14294 89
all 14295
imp 14296 89
+ 3103 539
= 14298 973
imp 14299 14234
imp 14297 14300
all 14301
all 14302
spec 14253 112 14264
spec 14303 17 14304
spec 14293 5 14305
spec 14281 1 14306
mp 252 14307 1689
mp 255 14308 1689
mp 258 14309 1689
mp 204 14272 14310
subst 4903 5 1 14311 4905
subst 4250 1 5 14312 4400
refl 13810
law 14314
subst 14192 5 1 14313 14315
= 1 14205
refl 257
law 14318
subst 14317 257 247 1689 14319
subst 1991 257 13810 14316 14320
subst 14189 247 13810 14321 1689
mp 14183 14187 14322
mp 1690 1689 14323
intro 14324
gen 14325
mp 14182 1689 14326
intro 14327
dne 14328
mp 37 1689 14329
intro 14330
gen 14331
mp 354 1689 14332
intro 14333
dne 14334
intro 14335
mp 367 1689 1689
intro 14337
intro 14338
mp 369 1689 14339
intro 14340
dne 14341
mp 367 14336 14342
intro 14343
mp 369 1689 13887
intro 14345
dne 14346
mp 362 14344 14347
intro 14348
mp 370 14349 1689
intro 14350
mp 355 1689 1689
intro 14352
intro 14353
mp 357 1689 14354
intro 14355
dne 14356
mp 355 14351 14357
intro 14358
mp 349 1689 1689
intro 14360
intro 14361
mp 357 1689 14362
intro 14363
dne 14364
mp 349 14359 14365
intro 14366
mp 358 14367 1689
intro 14368
intro 14369
gen 14370
gen 14371
gen 14372
gen 14373
mp 376 14180 14374
intro 14375
imp 303 89
mp 323 1689 1689
intro 14378
intro 14379
mp 325 1689 14380
intro 14381
dne 14382
= 0 17
imp 14384 89
= 2 112
imp 14386 89
all 14387
imp 14388 89
imp 3055 235
imp 97 14390
spec 210 0 1689
spec 14391 17 14392
spec 97 17 1689
mp 14389 14393 14394
refl 0
law 14396
subst 191 0 17 1689 14397
mp 303 1689 14398
intro 14399
mp 14385 14395 14400
mp 309 14383 14401
= 147 247
imp 14403 89
imp 283 14404
imp 14405 89
imp 14406 89
all 14407
imp 2227 304
imp 14408 89
imp 743 14410
imp 14411 89
imp 14409 14412
mp 14411 1689 1689
intro 14414
intro 14415
mp 14413 1689 14416
intro 14417
dne 14418
= 0 112
imp 14420 89
= 2 127
imp 14422 89
all 14423
imp 14424 89
spec 14391 112 14392
spec 97 112 1689
mp 14425 14426 14427
subst 191 0 112 1689 14397
mp 2227 1689 14429
intro 14430
mp 14421 14428 14431
mp 743 14419 14432
imp 1690 187
+ 274 5
= 14435 247
imp 14436 89
imp 871 14437
imp 14438 89
= 269 539
imp 14440 89
all 14441
imp 14442 89
+ 1906 17
= 14444 539
imp 14445 89
imp 14443 14446
imp 14447 89
* 247 112
+ 14449 1
= 14450 539
imp 14451 89
imp 7880 14452
imp 14453 89
imp 1691 292
imp 14455 89
imp 14454 14456
imp 14448 14457
= 246 576
imp 14459 89
all 14460
imp 14461 89
+ 1907 112
= 14463 576
imp 14464 89
imp 14462 14465
imp 14466 89
= 7 576
imp 14468 89
all 14469
imp 14470 89
+ 4185 1
= 14472 576
imp 14473 89
imp 14471 14474
imp 14475 89
imp 13925 89
imp 4717 14477
imp 14478 89
imp 14476 14479
imp 14467 14480
all 14481
+ 1941 17
= 14483 973
imp 14484 89
imp 6601 14485
imp 14486 89
+ 3217 1
= 14488 973
imp 14489 89
imp 1925 14490
imp 14491 89
= 539 5
imp 14493 292
imp 14494 89
imp 14492 14495
imp 14487 14496
all 14497
all 14498
* 973 112
+ 14500 17
= 14501 1006
imp 14502 89
imp 5424 14503
imp 14504 89
imp 1983 294
imp 14505 14506
all 14507
all 14508
all 14509
= 275 1107
imp 14511 89
imp 273 14512
imp 14513 89
= 285 1107
imp 14515 89
imp 283 14516
imp 14517 89
imp 14518 294
imp 14514 14519
all 14520
all 14521
all 14522
all 14523
spec 301 247 1689
spec 14524 127 14525
spec 14510 112 14526
spec 14499 5 14527
spec 14482 17 14528
spec 14458 1 14529
mp 14439 14530 1689
mp 14406 14531 1689
mp 1690 1689 1689
intro 14533
intro 14534
mp 14434 14532 14535
intro 14536
dne 14537
intro 14538
mp 14403 1689 1689
intro 14540
intro 14541
mp 14405 1689 14542
intro 14543
dne 14544
mp 14403 14539 14545
intro 14546
mp 283 1689 1689
intro 14548
intro 14549
mp 14405 1689 14550
intro 14551
dne 14552
mp 283 14547 14553
intro 14554
mp 14406 14555 1689
mp 1690 1689 14556
intro 14557
gen 14558
mp 14408 14433 14559
intro 14560
dne 14561
intro 14562
mp 316 1689 1689
intro 14564
intro 14565
mp 318 1689 14566
intro 14567
dne 14568
mp 316 14563 14569
intro 14570
mp 313 1689 1689
intro 14572
intro 14573
mp 318 1689 14574
intro 14575
dne 14576
mp 313 14571 14577
intro 14578
mp 319 14579 1689
mp 37 1689 14580
intro 14581
gen 14582
mp 321 14402 14583
intro 14584
dne 14585
mp 104 1689 14586
intro 14587
mp 327 1689 1689
intro 14589
intro 14590
mp 338 1689 14591
intro 14592
dne 14593
mp 303 14594 1689
subst 4250 1 0 14595 4400
mp 305 1689 1689
intro 14597
intro 14598
mp 325 1689 14599
intro 14600
dne 14601
mp 303 14602 1689
subst 291 0 1 14596 14603
mp 104 1689 14604
intro 14605
mp 14377 14588 14606
intro 14607
dne 14608
intro 14609
intro 14610
gen 14611
gen 14612
gen 14613
gen 14614
mp 345 14376 14615
intro 14616
= 247 193
imp 14618 89
all 14619
spec 236 127 1689
imp 6817 235
imp 4914 14622
spec 12314 168 12315
spec 14623 127 14624
spec 13904 17 13905
mp 14389 14626 14394
mp 4910 14625 14627
mp 273 1689 1689
intro 14629
intro 14630
mp 278 1689 14631
intro 14632
dne 14633
mp 273 14628 14634
mp 6903 14621 14635
= 127 17
imp 290 89
imp 14637 14638
imp 14639 89
= 246 6
imp 14641 89
all 14642
imp 14643 89
* 193 127
+ 14645 112
= 14646 539
imp 14647 89
imp 14644 14648
imp 14649 89
* 193 17
+ 14651 5
= 14652 539
imp 14653 89
imp 173 14654
imp 14655 89
imp 6439 2570
imp 6287 14657
spec 214 127 1689
spec 14658 17 14659
+ 9748 17
= 14661 576
+ 58 127
= 14663 576
imp 14664 747
imp 14662 14665
imp 12626 14666
= 246 268
imp 14668 89
all 14669
imp 14670 89
+ 461 112
= 14672 973
+ 611 247
= 14674 973
imp 14675 204
imp 14673 14676
imp 14671 14677
all 14678
= 1117 245
imp 14680 89
all 14681
imp 14682 89
+ 4681 127
= 14684 1006
= 351 1006
imp 14686 204
imp 14685 14687
imp 14683 14688
all 14689
all 14690
= 254 1250
= 257 1250
imp 14693 204
imp 14692 14694
imp 252 14695
all 14696
all 14697
all 14698
all 14699
spec 266 539 1689
spec 14700 1 14701
spec 14261 5 14702
spec 14691 112 14703
spec 14679 17 14704
spec 14667 127 14705
mp 173 14706 1689
mp 14653 14707 1689
mp 14647 14708 1689
mp 12539 14660 14709
= 1117 168
imp 14711 89
all 14712
imp 14713 89
+ 7481 127
= 14715 576
+ 58 17
= 14717 576
imp 14718 6439
imp 14716 14719
imp 14714 14720
= 1504 268
imp 14722 89
all 14723
imp 14724 89
+ 461 247
= 14726 973
+ 611 112
= 14728 973
imp 14729 204
imp 14727 14730
imp 14725 14731
all 14732
= 1094 245
imp 14734 89
all 14735
imp 14736 89
+ 4681 539
= 14738 1006
imp 14739 14687
imp 14737 14740
all 14741
all 14742
spec 14261 112 14702
spec 14743 5 14744
spec 14733 127 14745
spec 14721 17 14746
mp 14644 14747 1689
mp 14647 14748 1689
mp 14653 14749 1689
mp 7596 14710 14750
mp 14637 1689 14751
+ 14645 5
= 14646 14753
= 4710 42
imp 14755 14637
spec 4719 5 4720
spec 14756 14645 14757
= 14715 1
= 14661 14717
subst 2404 127 17 14751 2811
refl 14652
law 14762
subst 14760 17 127 14761 14763
= 1 14661
subst 14765 14652 539 1689 14763
subst 2154 14652 14753 14764 14766
subst 14759 539 14753 14767 1689
mp 14754 14758 14768
mp 290 14752 14769
intro 14770
intro 14771
mp 14653 1689 1689
intro 14773
intro 14774
mp 14655 1689 14775
intro 14776
dne 14777
mp 14653 14772 14778
intro 14779
mp 173 1689 1689
intro 14781
intro 14782
mp 14655 1689 14783
intro 14784
dne 14785
mp 173 14780 14786
intro 14787
+ 3207 17
= 14789 576
imp 14790 89
imp 5411 14791
imp 14792 89
subst 14793 247 193 1689 1689
mp 14656 14788 14794
intro 14795
mp 14647 1689 1689
intro 14797
intro 14798
mp 14649 1689 14799
intro 14800
dne 14801
mp 14647 14796 14802
intro 14803
mp 14644 1689 1689
intro 14805
intro 14806
mp 14649 1689 14807
intro 14808
dne 14809
mp 14644 14804 14810
intro 14811
+ 1913 127
= 14813 576
imp 14814 89
imp 3007 14815
imp 14816 89
subst 14817 247 193 1689 1689
mp 14650 14812 14818
mp 14640 1689 14819
intro 14820
gen 14821
mp 14620 14636 14822
intro 14823
dne 14824
intro 14825
intro 14826
gen 14827
gen 14828
gen 14829
gen 14830
gen 14831
gen 14832
mp 302 14617 14833
intro 14834
s 14188
+ 14836 1
= 14837 14188
imp 14838 89
all 14839
imp 14840 89
spec 181 254 1689
+ 14205 1
= 14843 14188
imp 14844 89
all 14845
imp 14846 89
= 14837 14205
imp 14848 89
all 14849
imp 14850 89
+ 13481 247
s 14852
+ 14853 1
* 540 17
+ 14855 127
= 14854 14856
imp 14857 89
all 14858
imp 14859 89
+ 14856 1
= 14861 5
imp 14862 89
all 14863
imp 14864 89
= 14854 5
imp 14866 89
all 14867
imp 14868 89
imp 14865 14869
imp 14860 14870
* 1093 127
+ 14872 539
s 14873
+ 14874 1
= 14875 17
imp 14876 89
all 14877
imp 14878 89
= 14875 5
imp 14880 89
all 14881
imp 14882 89
imp 108 14883
imp 14879 14884
all 14885
s 254
spec 125 14887 1689
spec 14886 257 14888
spec 14871 254 14889
+ 11351 248
+ 14891 1
= 14892 14205
imp 14893 89
all 14894
imp 14895 89
= 14837 14891
imp 14897 89
all 14898
imp 14899 89
+ 13481 540
= 14854 14901
imp 14902 89
all 14903
imp 14904 89
+ 14901 1
= 14906 5
imp 14907 89
all 14908
imp 14909 89
imp 14910 14869
imp 14905 14911
spec 14886 13846 14888
spec 14912 257 14913
+ 11351 245
+ 14915 1
= 14916 14891
imp 14917 89
all 14918
imp 14919 89
= 14837 14915
imp 14921 89
all 14922
imp 14923 89
+ 13481 248
= 14854 14925
imp 14926 89
all 14927
imp 14928 89
+ 14925 1
= 14930 5
imp 14931 89
all 14932
imp 14933 89
imp 14934 14869
imp 14929 14935
+ 253 268
spec 14886 14937 14888
spec 14936 13846 14938
= 14887 14937
= 14836 1
imp 14941 14869
spec 110 14887 1689
spec 14942 14937 14943
= 1 14915
addS 253 112
law 14946
refl 14937
law 14948
subst 14945 14937 14887 14947 14949
mp 14940 14944 14950
mp 14924 14939 14951
+ 11351 1
= 14953 11351
imp 14954 89
all 14955
imp 14956 89
+ 13481 1
= 14958 13481
imp 14959 89
all 14960
imp 14961 89
+ 13481 5
= 14930 14963
imp 14964 89
all 14965
imp 14966 89
imp 3007 14967
imp 14962 14968
+ 14872 1
= 14970 14872
imp 14971 89
all 14972
imp 14973 89
+ 14872 17
+ 14975 1
+ 14872 5
= 14976 14977
imp 14978 89
all 14979
imp 14980 89
imp 108 14981
imp 14974 14982
all 14983
+ 5825 1
= 14985 112
imp 14986 89
all 14987
imp 14988 89
+ 5825 17
+ 14990 1
= 14991 135
imp 14992 89
all 14993
imp 14994 89
imp 108 14995
imp 14989 14996
all 14997
all 14998
spec 144 253 1689
spec 14999 253 15000
spec 14984 268 15001
spec 14969 245 15002
spec 92 253 1689
mp 14957 15003 15004
mp 252 15005 1689
mp 14920 14952 15006
mp 14900 14914 15007
+ 584 1
= 15009 14205
imp 15010 89
all 15011
imp 15012 89
= 14892 584
imp 15014 89
all 15015
imp 15016 89
= 14906 14855
imp 15018 89
all 15019
imp 15020 89
+ 14855 1
= 15022 5
imp 15023 89
all 15024
imp 15025 89
imp 15026 14910
imp 15021 15027
+ 14872 1093
+ 15029 1
= 15030 17
imp 15031 89
all 15032
imp 15033 89
= 15030 5
imp 15035 89
all 15036
imp 15037 89
imp 108 15038
imp 15034 15039
all 15040
spec 125 13846 1689
spec 15041 256 15042
spec 15028 257 15043
* 248 168
+ 15045 1
= 15046 584
imp 15047 89
all 15048
imp 15049 89
= 14892 15045
imp 15051 89
all 15052
imp 15053 89
* 540 268
= 14906 15055
imp 15056 89
all 15057
imp 15058 89
+ 15055 1
= 15060 5
imp 15061 89
all 15062
imp 15063 89
imp 15064 14910
imp 15059 15065
spec 15041 13842 15042
spec 15066 256 15067
= 13846 13842
= 14891 1
imp 15070 14910
spec 110 13846 1689
spec 15071 13842 15072
= 1 15045
mulS 245 5
law 15075
refl 13842
law 15077
subst 15074 13842 13846 15076 15078
mp 15069 15073 15079
mp 15054 15068 15080
= 15060 1191
imp 15082 89
all 15083
imp 15084 89
imp 5411 15085
imp 13480 15086
= 1094 1093
imp 15088 89
all 15089
imp 15090 89
* 1093 17
+ 15092 1
= 15093 3103
imp 15094 89
all 15095
imp 15096 89
imp 108 15097
imp 15091 15098
all 15099
= 3586 112
imp 15101 89
all 15102
imp 15103 89
* 1293 17
+ 15105 1
= 15106 148
imp 15107 89
all 15108
imp 15109 89
imp 108 15110
imp 15104 15111
all 15112
all 15113
spec 157 245 1689
spec 15114 245 15115
spec 15100 6 15116
spec 15087 1 15117
mp 13476 15118 13515
mp 186 15119 1689
mp 15050 15081 15120
mp 15017 15044 15121
= 257 257
spec 15011 17 1689
mp 15123 15124 14319
intro 15125
mp 15013 15122 15126
mp 14896 15008 15127
mp 14851 14890 15128
= 257 254
= 14205 1
imp 15131 14865
spec 110 257 1689
spec 15132 254 15133
= 1 14188
refl 254
law 15136
subst 15135 254 247 1689 15137
subst 15131 247 254 15138 1689
mp 15130 15134 15139
mp 14847 15129 15140
mp 14841 14842 15141
intro 15142
mp 186 15143 12906
intro 15144
dne 15145
intro 15146
intro 15147
intro 15148
gen 15149
gen 15150
gen 15151
gen 15152
gen 15153
gen 15154
mp 267 14835 15155
intro 15156
imp 4250 89
spec 209 5 9993
imp 713 705
spec 206 5 1689
spec 15160 1 15161
mp 200 15162 1689
mp 204 15159 15163
spec 12514 1 12515
subst 4250 1 5 1689 4400
mp 104 15165 15166
mp 108 1689 15167
intro 15168
mp 15158 15164 15169
intro 15170
gen 15171
gen 15172
mp 244 15157 15173
intro 15174
spec 198 1 1689
spec 3056 1 3057
mp 235 15177 1689
subst 4250 1 0 1689 4400
mp 3054 15178 15179
intro 15180
mp 192 15176 15181
intro 15182
gen 15183
mp 237 15175 15184
intro 15185
imp 117 89
= 221 220
* 112 193
= 220 15189
= 17 112
imp 15190 15191
imp 1381 15192
= 15189 221
imp 15194 290
imp 7602 15195
all 15196
spec 226 5 1689
spec 15197 17 15198
spec 15193 1 15199
imp 12341 747
spec 206 17 1689
spec 15201 5 15202
mp 15187 15203 1689
mp 758 15200 15204
* 112 6
= 1 15206
refl 220
law 15208
subst 15207 220 221 1689 15209
mp 15188 15205 15210
subst 4903 5 17 15211 4905
mp 37 1689 15212
intro 15213
= 15189 220
imp 15215 1690
imp 132 15216
* 127 193
= 15218 221
= 127 5
imp 15219 15220
imp 6544 15221
all 15222
spec 226 17 1689
spec 15223 5 15224
spec 15217 1 15225
mp 117 15226 1689
mp 222 15227 1689
mp 37 1689 15228
intro 15229
mp 15187 15214 15230
intro 15231
dne 15232
intro 15233
gen 15234
gen 15235
gen 15236
mp 230 15186 15237
intro 15238
= 11945 0
= 127 128
= 1 8320
refl 9144
law 15243
subst 15242 9144 112 9148 15244
subst 15241 0 1 15179 15245
subst 3164 113 17 1689 15246
intro 15247
= 13848 0
= 8808 0
imp 15250 191
spec 218 64 1689
spec 15251 1 15252
+ 3173 5
= 15254 1
= 1 12350
mulS 1 5
law 15257
refl 11945
law 15259
subst 15256 11945 13848 15258 15260
subst 15255 11945 0 1689 15261
mp 15249 15253 15262
mp 191 15248 15263
intro 15264
+ 15206 11945
+ 15206 0
= 15266 15267
+ 1 12350
= 15269 10749
= 12350 0
imp 15270 15271
+ 1 12355
= 15273 13
= 12355 5
imp 15274 15275
all 15276
spec 46 11945 1689
spec 15277 0 15278
spec 15272 15206 15279
* 127 168
+ 15281 12350
= 15282 1
* 113 6
* 6359 168
= 15285 1
* 17 6
* 112 168
= 15288 1
+ 15281 0
= 1 15290
add0 15206
law 15292
refl 15267
law 15294
subst 15291 15267 15206 15293 15295
= 1 15281
refl 15206
law 15298
subst 15297 15206 15287 1689 15299
subst 15289 15206 15267 15296 15300
* 1 168
= 15285 15302
refl 15284
law 15304
subst 15303 113 17 1689 15305
subst 15286 15287 15267 15301 15306
+ 2066 112
+ 64 15308
+ 1 15309
= 1 15285
* 6554 8302
+ 5 127
* 15313 10696
= 15314 1
+ 1 64
+ 15316 15308
+ 10977 1
+ 5 8808
= 15318 15319
spec 22 64 8083
spec 15320 15308 15321
* 1 8302
* 112 8302
+ 15323 15324
* 5 10696
* 127 10696
+ 15326 15327
= 15328 1
+ 15316 15324
+ 10977 15327
= 15331 15318
= 15327 1
+ 112 2066
spec 8539 2066 8540
+ 8979 148
* 127 51
+ 15337 146
= 15338 1
+ 112 148
+ 127 146
= 15341 128
refl 15340
law 15343
subst 15342 148 2066 9521 15344
= 15338 11287
spec 53 112 1689
refl 15336
law 15348
subst 15346 8979 112 15347 15349
subst 15339 15340 15334 15345 15350
* 127 231
+ 15337 8642
= 15352 15353
spec 11055 51 11056
spec 15354 5 15355
subst 15333 15336 15334 15351 15356
subst 15333 15334 15308 15335 15357
refl 15330
law 15359
subst 15332 15324 15308 15358 15360
+ 1 15327
= 15328 15362
= 15326 1
+ 52 64
+ 8134 3173
+ 1 3173
= 15366 15367
refl 15365
law 15369
subst 15368 52 1 8196 15370
spec 8203 5 8204
subst 15364 15365 15316 15371 15372
refl 15325
law 15374
subst 15363 15323 15316 15373 15375
subst 15329 15330 15317 15361 15376
* 15313 1
+ 59 8642
= 15378 15379
spec 79 112 8214
spec 15380 8302 15381
subst 15315 15325 15317 15377 15382
subst 15315 15317 15310 15322 15383
* 6554 6
* 15313 168
= 15386 15378
refl 15385
law 15388
subst 15387 6 8302 10733 15389
spec 8539 1 8540
subst 15303 113 6554 15391 15305
subst 15286 15385 15312 15390 15392
subst 15286 15312 15310 15384 15393
subst 15311 15284 15310 15394 15305
+ 15308 15316
+ 8790 127
+ 15397 10977
= 15398 1
+ 64 112
+ 1 15400
+ 2066 15401
+ 3173 127
+ 5 15403
+ 8790 15404
= 15405 1
+ 2066 15400
+ 1 15407
+ 8790 15403
+ 5 15409
= 15410 8
+ 8790 8808
+ 3173 10147
= 15412 15413
spec 11179 64 11180
spec 15414 112 15415
refl 15408
law 15417
subst 15411 15407 15309 15416 15418
spec 11179 1 11180
spec 10149 15400 15420
subst 15406 15408 15310 15419 15421
+ 112 15316
+ 2066 15423
+ 127 10977
+ 8790 15425
= 15426 10147
= 15425 1
+ 112 64
+ 1 15429
+ 127 3173
+ 5 15431
= 15432 8
spec 8539 64 8540
refl 15430
law 15435
subst 15433 15429 15400 15434 15436
spec 8561 64 8562
subst 15428 15430 15401 15437 15438
refl 15424
law 15440
subst 15427 15423 15401 15439 15441
+ 15397 1
+ 8790 128
= 15443 15444
+ 8905 5
+ 15446 1
= 15447 11175
all 15448
spec 23 2066 1689
spec 15449 112 15450
spec 15445 15316 15451
subst 15399 15424 15402 15442 15452
subst 15399 15402 15310 15422 15453
+ 15308 11945
+ 15397 12350
= 15456 15443
= 12350 1
= 12350 59
subst 15459 6 8302 10733 15260
subst 15458 15323 15316 15373 15460
refl 15455
law 15462
subst 15457 11945 15316 15461 15463
= 15282 15269
= 15281 1
= 15281 8642
subst 15467 6 8302 10733 15299
subst 15466 15324 15308 15358 15468
refl 15266
law 15470
subst 15465 15206 15308 15469 15471
subst 15283 15455 15396 15464 15472
subst 15283 15396 15310 15454 15473
subst 15283 15310 15284 15395 15474
subst 15283 15284 15267 15307 15475
mp 15268 15280 15476
mp 15240 15265 15477
mp 1690 1689 15478
intro 15479
gen 15480
mp 116 1689 15481
intro 15482
dne 15483
intro 15484
intro 15485
gen 15486
gen 15487
gen 15488
mp 227 15239 15489
intro 15490
+ 5 193
= 15492 0
= 193 0
imp 15493 15494
imp 217 15495
all 15496
= 10749 0
= 0 0
imp 15498 15499
ind 217
intro 14397
mp 15500 15501 15502
= 9 0
nz 8
law 15505
s 18
= 15507 1
+ 17 6
= 1 15509
addS 5 1
law 15511
refl 15492
law 15513
subst 15510 15492 9 15512 15514
subst 15508 15492 0 1689 15515
mp 15504 15506 15516
intro 15517
dne 15518
intro 15519
intro 15520
gen 15521
mp 15497 15503 15522
gen 15523
mp 219 15491 15524
intro 15525
spec 6820 1 6821
spec 9764 5 15527
spec 5647 1 5648
mp 108 15529 1689
mp 187 15530 1689
mp 186 15528 15531
mp 204 15532 1689
mp 6802 6803 15533
intro 15534
dne 15535
intro 15536
intro 15537
gen 15538
gen 15539
mp 215 15526 15540
intro 15541
mp 192 15176 1689
spec 1374 1 1689
+ 245 5
= 15545 1
= 1 133
refl 135
law 15548
subst 15547 135 17 1689 15549
subst 7956 17 135 15550 7963
= 15545 128
+ 51 6554
+ 112 193
+ 127 6
= 1 15555
= 15555 1
+ 112 231
+ 127 8302
= 15559 1
+ 51 113
+ 51 6359
= 15562 231
refl 15561
law 15564
subst 15563 113 6554 15391 15565
+ 127 231
+ 51 128
= 15567 15568
spec 8551 51 8552
spec 15569 1 15570
subst 15560 15561 15553 15566 15571
= 15555 128
refl 15554
law 15574
subst 15573 193 231 10763 15575
subst 15557 15558 15553 15572 15576
subst 15556 15554 15553 15577 15575
+ 8934 1
+ 8283 5
= 15580 1
+ 8283 1
= 15582 15568
spec 10162 112 10163
spec 15583 1 15584
subst 15581 15561 15553 15566 15585
= 15545 13
refl 269
law 15588
subst 15587 268 8934 9158 15589
subst 15546 15579 15553 15586 15590
subst 15546 15553 15554 15578 15591
subst 15552 193 5 11499 15592
subst 15546 135 17 15551 15593
mp 1335 15544 15594
intro 15595
mp 1376 1689 15596
intro 15597
gen 15598
mp 196 15543 15599
intro 15600
dne 15601
mp 1338 1689 15602
intro 15603
= 112 113
= 1 9144
refl 10719
law 15607
subst 15606 10719 17 11125 15608
subst 15605 0 1 15179 15609
subst 13925 25 5 1689 15610
mp 37 1689 15611
intro 15612
dne 15613
mp 1338 1689 15614
intro 15615
mp 192 15604 15616
intro 15617
dne 15618
mp 1338 1689 15619
intro 15620
gen 15621
mp 107 1689 15622
intro 15623
dne 15624
intro 15625
intro 15626
gen 15627
gen 15628
mp 211 15542 15629
intro 15630
= 8 168
imp 15632 89
all 15633
imp 15634 89
imp 651 15635
all 15636
imp 206 15637
all 15638
imp 97 89
imp 15640 12279
all 15641
ind 206
mp 97 1689 9770
intro 15644
dne 15645
intro 15646
gen 15647
mp 15642 15643 15648
= 25 268
imp 15650 89
all 15651
imp 15652 89
spec 175 1 1689
spec 174 17 15654
spec 15201 1 1689
imp 919 14644
spec 175 17 1689
spec 15657 1 15658
mp 121 15659 1689
subst 6817 193 5 11499 15660
mp 1338 1689 15661
intro 15662
mp 713 15656 15663
mp 705 15655 15664
subst 12337 193 5 11499 15665
mp 15653 1689 15666
intro 15667
gen 15668
mp 196 15543 15669
intro 15670
dne 15671
mp 15635 1689 15672
intro 15673
spec 97 6 1689
subst 12263 0 1 15179 15675
mp 15635 1689 15676
intro 15677
mp 192 15674 15678
intro 15679
dne 15680
intro 15681
gen 15682
intro 15683
gen 15684
mp 15639 15649 15685
mp 207 15631 15686
intro 15687
imp 15494 89
= 6 193
imp 15690 89
all 15691
imp 15692 89
imp 15689 15693
imp 198 15694
all 15695
imp 15499 89
= 0 193
imp 15698 89
all 15699
imp 15700 89
imp 15697 15701
ind 198
mp 15499 1689 14397
intro 15704
dne 15705
intro 15706
mp 15702 15703 15707
= 193 193
spec 15691 1 1689
refl 193
law 15711
mp 15709 15710 15712
intro 15713
intro 15714
intro 15715
gen 15716
mp 15696 15708 15717
mp 199 15688 15718
intro 15719
mp 186 15528 1689
spec 110 1 1689
spec 109 5 15722
subst 4903 5 1 1689 4905
mp 4250 15723 15724
mp 204 15721 15725
mp 6802 6803 15726
intro 15727
intro 15728
gen 15729
gen 15730
mp 190 15720 15731
intro 15732
nz 1
law 15734
= 15492 10717
+ 1 6
= 15737 10749
= 6 0
imp 15738 15739
+ 1 168
= 15741 13
= 168 5
imp 15742 15743
all 15744
spec 46 193 1689
spec 15745 0 15746
spec 15740 5 15747
= 15509 1
= 1 10719
refl 10717
law 15751
subst 15750 10717 5 10723 15752
subst 10695 5 10717 15753 1689
+ 17 8302
= 15755 1
+ 17 231
= 15757 10705
spec 8392 51 8393
spec 15758 1 15759
subst 15756 9622 10692 10703 15760
= 15509 25
subst 15762 193 231 10763 15514
subst 15749 9621 10692 15761 15763
subst 15749 10692 7 10738 15764
subst 15749 7 10717 15754 15765
mp 15736 15748 15766
mp 15494 15735 15767
mp 89 1689 15768
intro 15769
gen 15770
mp 179 1689 15771
intro 15772
dne 15773
intro 15774
gen 15775
mp 182 15733 15776
intro 15777
spec 12624 1 1689
+ 268 5
= 15780 193
= 1 135
refl 25
law 15783
subst 15782 25 5 1689 15784
subst 4903 5 25 15785 4905
= 15780 1
+ 51 42
s 25
s 135
= 1 15790
= 15790 1
+ 42 51
+ 5 112
+ 15794 51
= 15795 1
+ 1 10696
spec 9623 17 9625
+ 1 10714
+ 5 9140
= 15800 8
refl 15799
law 15802
subst 15801 10714 10696 11120 15803
+ 15794 1
= 15805 8390
spec 22 17 8083
spec 15806 51 15807
subst 15796 15799 15797 15804 15808
subst 15796 15797 15788 15798 15809
s 42
= 1 15795
+ 42 0
s 15813
+ 15794 0
s 15815
= 15816 193
add0 42
law 15818
refl 15814
law 15820
subst 15817 15813 42 15819 15821
addS 42 0
law 15823
subst 15796 15814 15811 15822 15824
refl 15793
law 15826
subst 15812 15793 15811 15825 15827
= 15790 193
spec 6555 1 6556
refl 15789
law 15831
subst 15829 25 42 15830 15832
subst 15792 15811 15793 15828 15833
subst 15792 15793 15788 15810 15834
subst 15791 15789 15788 15835 15832
+ 8934 5
= 15837 1
+ 51 135
= 15839 231
refl 10705
law 15841
subst 15840 25 42 15830 15842
= 15579 15561
spec 10162 17 10163
spec 15844 1 15845
subst 15838 10705 15788 15843 15846
= 15780 13
refl 169
law 15849
subst 15848 168 10696 11135 15850
subst 15787 10704 15788 15847 15851
subst 15787 15788 15789 15836 15852
subst 15781 25 5 15786 15853
mp 170 15779 15854
intro 15855
mp 12626 1689 15856
intro 15857
gen 15858
mp 107 1689 15859
intro 15860
dne 15861
intro 15862
gen 15863
gen 15864
mp 176 15778 15865
intro 15866
spec 130 1 1689
+ 113 5
= 15869 18
= 8857 113
= 6359 112
imp 15871 15872
= 6228 8
= 6227 5
imp 15874 15875
all 15876
spec 40 113 1689
spec 15877 17 15878
spec 15873 5 15879
+ 6359 17
= 15881 1
+ 1 15794
+ 133 5
= 1 15884
= 15884 1
+ 17 127
+ 15887 5
= 15888 1
+ 5 6554
spec 32 112 8408
+ 17 6359
= 15892 25
refl 8390
law 15894
subst 15893 113 6554 15391 15895
+ 15887 1
+ 17 128
= 15897 15898
spec 8041 112 8042
spec 15899 1 15900
subst 15889 8390 15890 15896 15901
subst 15889 15890 15883 15891 15902
= 15884 13
spec 8539 5 8540
refl 159
law 15906
subst 15904 135 15794 15905 15907
subst 15886 15805 15883 15903 15908
subst 15885 159 15883 15909 15907
+ 6554 5
+ 15313 17
= 15912 1
+ 1 135
+ 5 133
= 15915 8
refl 15914
law 15917
subst 15916 135 15794 15905 15918
+ 15313 1
= 15920 8560
spec 22 112 8083
spec 15921 5 15922
subst 15913 15914 15883 15919 15923
= 15881 42
refl 15869
law 15926
subst 15925 113 6554 15391 15927
subst 15882 15911 15883 15924 15928
subst 15882 15883 159 15910 15929
subst 15882 159 18 1689 15930
mp 15870 15880 15931
mp 114 15868 15932
intro 15933
mp 132 1689 15934
intro 15935
gen 15936
mp 162 1689 15937
intro 15938
dne 15939
intro 15940
gen 15941
gen 15942
gen 15943
mp 167 15867 15944
intro 15945
= 14450 146
imp 15947 89
all 15948
imp 15949 89
* 539 127
+ 15951 1
= 15952 14449
imp 15953 89
all 15954
imp 15955 89
+ 2066 8642
+ 14449 15957
= 15958 146
spec 15954 15957 1689
+ 8790 64
+ 15951 15961
= 15962 3207
= 1 7929
refl 839
law 15965
subst 15964 839 127 1689 15966
subst 2404 127 839 15967 2811
* 7929 5
+ 8790 15969
+ 15951 15970
* 7929 1
= 15971 15972
= 1 6359
refl 113
law 15975
subst 15974 113 17 1689 15976
subst 7956 17 113 15977 7963
= 15971 1
+ 2066 8905
+ 1913 15980
+ 64 15981
* 839 113
* 7929 6359
= 1 15984
= 15984 1
+ 5 247
* 15987 6554
+ 17 539
* 15989 15313
= 15990 1
+ 64 2066
+ 1913 8905
+ 15992 15993
+ 3173 8790
* 127 539
+ 4177 15996
+ 15995 15997
= 15998 1
+ 2066 15993
+ 64 16000
+ 8790 15997
+ 3173 16002
= 16003 8808
+ 8790 8011
+ 4177 10147
= 16005 16006
spec 11179 1913 11180
spec 16007 8905 16008
refl 16001
law 16010
subst 16004 16000 15981 16009 16011
+ 15995 1
= 16013 15413
spec 8925 2066 8926
spec 16014 15993 16015
subst 15999 16001 15982 16012 16016
* 5 6554
* 247 6554
+ 16018 16019
* 17 15313
* 539 15313
+ 16021 16022
= 16023 1
+ 15992 16019
+ 15995 16022
= 16026 16013
= 16022 1
+ 8299 14449
+ 4185 15951
= 16030 1
+ 1913 14449
+ 4177 15951
= 16033 8011
spec 3184 112 3185
refl 16032
law 16036
subst 16034 14449 8905 16035 16037
+ 1 15951
= 16030 16039
refl 16029
law 16041
subst 16040 8299 1913 8624 16042
subst 16031 16032 15993 16038 16043
* 539 8
+ 4185 3156
= 16045 16046
* 576 8
+ 3217 3155
= 16048 16049
all 16050
spec 74 247 1689
spec 16051 1 16052
spec 16047 112 16053
subst 16028 16029 15993 16044 16054
refl 16025
law 16056
subst 16027 16019 15993 16055 16057
+ 1 16022
= 16023 16059
= 16021 1
+ 59 2066
+ 69 8790
= 16063 10999
refl 16062
law 16065
subst 16064 59 64 10207 16066
spec 8151 1 8152
spec 72 112 16068
subst 16061 16062 15992 16067 16069
refl 16020
law 16071
subst 16060 16018 15992 16070 16072
subst 16024 16025 15994 16058 16073
* 15989 1
+ 70 3156
= 16075 16076
* 135 1
+ 679 59
= 16078 16079
all 16080
spec 80 5 1689
spec 16081 247 16082
spec 16077 6554 16083
subst 15991 16020 15994 16074 16084
subst 15991 15994 15982 16017 16085
* 15987 113
* 15989 6359
= 16088 16075
refl 16087
law 16090
subst 16089 113 6554 15391 16091
* 1 6359
= 15984 16093
spec 8245 5 8246
refl 15983
law 16096
subst 16094 839 15987 16095 16097
subst 15986 16087 15988 16092 16098
subst 15986 15988 15982 16086 16099
subst 15985 15983 15982 16100 16097
+ 1913 2066
+ 64 16102
+ 8905 16103
+ 4177 8790
+ 3173 16105
+ 15996 16106
= 16107 1
+ 8905 16102
+ 64 16109
+ 15996 16105
+ 3173 16111
= 16112 8808
= 16111 1
+ 8905 2066
+ 1913 16115
+ 15996 8790
+ 4177 16117
= 16118 8011
+ 15996 1
+ 1 15996
= 16120 16121
spec 15 8905 1689
spec 16122 2066 16123
refl 16116
law 16125
subst 16119 16115 15980 16124 16126
+ 15996 8011
+ 4177 16120
= 16128 16129
* 247 576
+ 16131 8
+ 16131 1
+ 5 16133
= 16132 16134
all 16135
spec 34 8905 1689
spec 16136 1913 16137
spec 16130 2066 16138
subst 16114 16116 15981 16127 16139
refl 16110
law 16141
subst 16113 16109 15981 16140 16142
+ 15996 8808
+ 3173 16120
= 16144 16145
spec 16136 64 16137
spec 16146 16102 16147
subst 16108 16110 15982 16143 16148
* 839 1
+ 2066 16150
+ 8905 16151
+ 15996 15970
= 16153 16120
= 15970 1
+ 64 1913
+ 2066 16156
+ 3173 4177
+ 8790 16158
= 16159 1
+ 2066 1913
+ 64 16161
+ 8790 4177
+ 3173 16163
= 16164 8808
spec 11000 1913 11001
refl 16162
law 16167
subst 16165 16161 16102 16166 16168
spec 15414 1913 15415
subst 16160 16162 16103 16169 16170
= 15970 10147
= 15969 1
* 15987 1
* 15989 5
= 16175 1
+ 59 8299
+ 69 4185
= 16178 1
+ 64 8299
+ 3173 4185
= 16181 8808
refl 16180
law 16183
subst 16182 8299 1913 8624 16184
= 16178 8628
refl 16177
law 16187
subst 16186 59 64 10207 16188
subst 16179 16180 16156 16185 16189
spec 16077 1 16083
subst 16176 16177 16156 16190 16191
= 15969 64
refl 16150
law 16194
subst 16193 839 15987 16095 16195
subst 16173 16174 16156 16192 16196
refl 16151
law 16198
subst 16172 16150 16156 16197 16199
subst 16155 16157 16103 16171 16200
refl 16152
law 16202
subst 16154 16151 16103 16201 16203
+ 1 15970
= 15971 16205
+ 14449 16151
refl 16207
law 16208
subst 16206 14449 8905 16035 16209
subst 15979 16152 16104 16204 16210
subst 15979 16104 15982 16149 16211
subst 15979 15982 15983 16101 16212
subst 15973 113 17 15978 16213
subst 15963 839 127 15968 16214
mp 15959 15960 16215
intro 16216
mp 15956 1689 16217
intro 16218
gen 16219
mp 116 1689 16220
intro 16221
dne 16222
mp 15950 1689 16223
intro 16224
gen 16225
mp 131 1689 16226
intro 16227
dne 16228
intro 16229
intro 16230
gen 16231
gen 16232
gen 16233
gen 16234
mp 158 15946 16235
intro 16236
+ 1248 1
= 16238 133
imp 16239 89
all 16240
imp 16241 89
+ 539 127
+ 16243 1
= 16244 1248
imp 16245 89
all 16246
imp 16247 89
+ 1248 8
= 16249 133
spec 16246 8 1689
+ 16243 18
= 16252 6554
+ 7929 1
= 16252 16254
= 16252 1
+ 112 247
+ 5 16257
+ 1 16258
+ 839 113
+ 7929 6359
= 1 16261
= 16261 1
+ 15987 6554
+ 15989 15313
= 16265 1
+ 1 16257
+ 5 16267
spec 32 16257 8408
+ 247 6554
+ 5 16270
+ 539 15313
+ 17 16272
= 16273 25
= 16272 1
+ 1 1248
+ 5 16243
= 16277 8
spec 8245 112 8246
refl 16276
law 16280
subst 16278 1248 16257 16279 16281
+ 539 8
+ 5 1101
= 16283 16284
+ 576 8
+ 5 1572
= 16286 16287
all 16288
spec 34 247 1689
spec 16289 1 16290
spec 16285 112 16291
subst 16275 16276 16267 16282 16292
refl 16271
law 16294
subst 16274 16270 16267 16293 16295
+ 15989 1
+ 17 1101
= 16297 16298
spec 8041 247 8042
spec 16299 6554 16300
subst 16266 16271 16268 16296 16301
subst 16266 16268 16259 16269 16302
+ 15987 113
+ 15989 6359
= 16305 16297
refl 16304
law 16307
subst 16306 113 6554 15391 16308
+ 1 6359
= 16261 16310
refl 16260
law 16312
subst 16311 839 15987 16095 16313
subst 16263 16304 16264 16309 16314
subst 16263 16264 16259 16303 16315
subst 16262 16260 16259 16316 16313
+ 16257 13
+ 127 539
+ 16319 8092
= 16320 1
+ 1 15987
+ 112 16322
+ 5 15989
+ 127 16324
= 16325 1
+ 112 15987
+ 1 16327
+ 127 15989
+ 5 16329
= 16330 8
+ 127 25
= 16332 15898
spec 8551 5 8552
spec 16333 247 16334
refl 16328
law 16336
subst 16331 16327 16258 16335 16337
spec 8561 15987 8562
subst 16326 16328 16259 16338 16339
+ 247 13
+ 112 16341
+ 539 8092
+ 127 16343
= 16344 128
= 16343 1
+ 1 839
+ 5 7929
= 16348 8
refl 16347
law 16350
subst 16349 839 15987 16095 16351
spec 16285 5 16291
subst 16346 16347 16322 16352 16353
refl 16342
law 16355
subst 16345 16341 16322 16354 16356
+ 16319 1
+ 127 1101
= 16358 16359
+ 839 1
= 16361 8548
all 16362
spec 23 112 1689
spec 16363 247 16364
spec 16360 13 16365
subst 16321 16342 16323 16357 16366
subst 16321 16323 16259 16340 16367
+ 16257 8
+ 16319 18
= 16370 16358
refl 16369
law 16372
subst 16371 8 13 8350 16373
+ 1 18
= 16252 16375
refl 16249
law 16377
subst 16376 1248 16257 16279 16378
subst 16256 16369 16318 16374 16379
subst 16256 16318 16259 16368 16380
subst 16256 16259 16260 16317 16381
subst 16255 113 17 15978 16382
subst 16253 839 127 15968 16383
mp 16250 16251 16384
intro 16385
mp 16248 1689 16386
intro 16387
gen 16388
mp 116 1689 16389
intro 16390
dne 16391
mp 16242 1689 16392
intro 16393
gen 16394
mp 131 1689 16395
intro 16396
dne 16397
intro 16398
intro 16399
gen 16400
gen 16401
gen 16402
gen 16403
mp 145 16237 16404
intro 16405
= 8559 17
spec 12537 8 1689
+ 247 18
= 16409 1
= 16409 13
= 1 6227
subst 16412 6359 112 1689 6366
refl 112
law 16414
subst 9953 112 6359 16413 16415
+ 1 15313
+ 6227 5
= 1 16418
= 16418 1
+ 6551 5
= 16421 1
+ 5 4710
spec 32 127 8408
+ 17 839
= 16425 25
spec 8315 1 8316
refl 8560
law 16428
subst 16426 128 4710 16427 16429
+ 6551 1
+ 17 6276
= 16431 16432
spec 8041 127 8042
spec 16433 1 16434
subst 16422 8560 16423 16430 16435
subst 16422 16423 16417 16424 16436
= 16418 13
spec 8315 5 8316
refl 8857
law 16440
subst 16438 6359 15313 16439 16441
subst 16420 15920 16417 16437 16442
subst 16419 8857 16417 16443 16441
+ 127 13
+ 247 8092
= 16446 1
+ 5 6227
= 16448 8
refl 16310
law 16450
subst 16449 6359 15313 16439 16451
all 16285
spec 34 127 1689
spec 16453 1 16454
spec 8550 5 16455
subst 16447 16310 16417 16452 16456
= 16409 6276
refl 8559
law 16459
subst 16458 8 13 8350 16460
subst 16410 16445 16417 16457 16461
subst 16410 16417 8857 16444 16462
subst 16411 6359 112 16416 16463
subst 16410 113 17 15978 16464
mp 16407 16408 16465
intro 16466
mp 12539 1689 16467
intro 16468
gen 16469
mp 116 1689 16470
intro 16471
dne 16472
mp 7602 1689 16473
intro 16474
gen 16475
mp 116 1689 16476
intro 16477
dne 16478
intro 16479
intro 16480
gen 16481
gen 16482
gen 16483
mp 126 16406 16484
intro 16485
= 10717 1
spec 106 0 1689
= 10719 1
subst 16489 5 1 1689 10723
mp 16487 16488 16490
intro 16491
intro 16492
gen 16493
gen 16494
mp 111 16486 16495
intro 16496
= 10744 193
spec 100 51 1689
= 1 6
subst 16500 193 231 10763 15712
subst 10748 231 193 16501 10746
mp 16498 16499 16502
intro 16503
gen 16504
mp 103 16497 16505
intro 16506
spec 95 1 1689
spec 3 1 1689
mp 3 16508 16509
intro 16510
gen 16511
mp 98 16507 16512
intro 16513
= 10749 1
spec 90 0 1689
mp 16515 16516 10753
intro 16517
gen 16518
mp 93 16514 16519
intro 16520
* 69 193
* 17 221
= 16522 16523
imp 84 16524
all 16525
* 59 0
* 1 0
* 5 16528
= 16527 16529
ind 84
* 69 0
= 16532 1
* 5 0
* 17 0
= 16535 70
= 1 16534
mul0 1
law 16538
refl 16528
law 16540
subst 16537 16528 0 16539 16541
refl 16534
law 16543
subst 16536 0 16528 16542 16544
= 1 16535
mul0 5
law 16547
subst 16546 16534 0 16548 16544
subst 3054 16534 16529 16545 16549
mul0 59
law 16551
subst 16533 0 16529 16550 16552
mp 16530 16531 16553
* 314 6
= 16555 1
+ 82 69
* 314 5
+ 16558 314
= 16559 1
+ 83 69
+ 11422 314
= 16562 1
+ 59 5
* 17 16564
+ 69 17
* 112 16566
= 16567 679
= 1 15287
mulS 5 1
law 16570
refl 221
law 16572
subst 16569 221 16564 16571 16573
refl 16565
law 16575
subst 16568 16564 221 16574 16576
= 1 16567
+ 69 1
* 112 16579
+ 11422 679
= 16580 16581
spec 8992 59 8993
spec 16582 5 16583
subst 16578 16565 16561 16584 16576
subst 16563 16565 16523 16577 16585
= 16559 10501
refl 16557
law 16588
subst 16587 82 83 1689 16589
subst 16560 16561 16523 16586 16590
mulS 69 1
law 16592
subst 16556 16557 16523 16591 16593
intro 16594
gen 16595
mp 16526 16554 16596
gen 16597
gen 16598
mp 87 16521 16599
intro 16600
+ 112 17
* 16602 5
= 16603 1
* 1 18
* 5 16602
= 16606 1
+ 10116 64
+ 2066 3173
= 16609 1
+ 70 64
+ 148 3173
= 16612 328
spec 66 1 1689
spec 65 5 16614
refl 16611
law 16616
subst 16613 64 59 16615 16617
= 16609 15367
spec 65 17 16614
refl 16608
law 16621
subst 16619 10116 70 16620 16622
subst 16610 16611 77 16618 16623
* 5 113
+ 2066 59
= 16625 16626
spec 73 17 8188
spec 16627 5 16628
subst 16607 16608 77 16624 16629
* 16602 1
* 1 16602
= 16631 16632
spec 66 18 1689
spec 16633 1 16634
subst 16604 16605 77 16630 16635
gen 16636
gen 16637
gen 16638
mp 81 16601 16639
intro 16640
* 17 15492
+ 69 220
= 16642 16643
imp 72 16644
all 16645
* 5 10749
+ 59 16534
= 16647 16648
ind 72
* 17 10717
= 16651 1
= 69 1
+ 59 0
+ 69 0
= 16655 16579
refl 16654
law 16657
subst 16656 0 16534 16549 16658
= 1 16655
add0 59
law 16661
subst 16660 16654 59 16662 16658
subst 16653 16654 16648 16659 16663
= 16651 70
refl 16647
law 16666
subst 16665 10749 1 10753 16667
subst 16652 59 16648 16664 16668
mp 16649 16650 16669
* 112 15509
= 16671 1
* 17 9
* 112 15507
= 16674 1
+ 68 17
* 112 18
+ 16677 112
= 16678 1
+ 71 17
+ 314 148
+ 16681 112
= 16682 1
+ 70 17
+ 69 16684
+ 148 112
+ 314 16686
= 16687 315
mulS 17 1
law 16689
subst 15207 220 16684 16690 15209
refl 16685
law 16692
subst 16688 16684 220 16691 16693
+ 16681 1
+ 314 328
= 16695 16696
+ 14435 1
+ 274 8
= 16698 16699
all 16700
spec 23 69 1689
spec 16701 70 16702
spec 16697 17 16703
subst 16683 16685 16643 16694 16704
= 16678 6554
refl 16676
law 16707
subst 16706 68 71 1689 16708
subst 16679 16680 16643 16705 16709
mulS 17 8
law 16711
subst 16675 16676 16643 16710 16712
= 16671 679
refl 16642
law 16715
subst 16714 15492 9 15512 16716
subst 16672 16673 16643 16713 16717
intro 16718
gen 16719
mp 16646 16670 16720
gen 16721
gen 16722
mp 75 16641 16723
intro 16724
= 221 13590
imp 65 16726
all 16727
= 16528 48
ind 65
= 16534 1
* 0 5
= 1 16732
spec 49 1 1689
refl 48
law 16735
subst 16733 48 0 16734 16736
subst 16731 0 48 16737 16539
mp 16729 16730 16738
= 15287 1
= 16566 1
+ 64 5
= 1 5663
spec 62 1 1689
spec 61 5 16744
refl 13590
law 16746
subst 16743 13590 16742 16745 16747
= 16566 42
refl 16564
law 16750
subst 16749 59 64 1689 16751
subst 16741 16742 13590 16748 16752
subst 16740 16564 13590 16753 16571
intro 16754
gen 16755
mp 16728 16739 16756
gen 16757
mp 67 16725 16758
intro 16759
* 6 193
+ 221 193
= 16761 16762
imp 61 16763
all 16764
+ 16528 0
= 13730 16766
ind 61
= 13734 1
+ 16534 0
= 1 16770
add0 16528
law 16772
refl 16766
law 16774
subst 16771 16766 16528 16773 16775
subst 3054 16528 16766 16776 16542
subst 16769 0 16766 16777 13738
mp 16767 16768 16778
* 168 6
= 16780 1
+ 461 168
= 16782 1
+ 60 6
+ 69 5
+ 16785 168
= 16786 1
+ 60 5
s 16788
+ 16785 17
s 16790
= 16791 1
+ 16564 1
s 16793
+ 16566 5
s 16795
= 16796 1
+ 16564 193
+ 16566 6
= 16799 15737
refl 16798
law 16801
subst 16800 16564 221 16574 16802
= 1 16799
addS 16564 1
law 16805
subst 16804 16798 16794 16806 16802
subst 16797 16798 16762 16803 16807
= 16791 193
+ 16785 1
+ 16579 5
= 16810 16811
+ 822 1
+ 315 5
= 16813 16814
all 16815
spec 29 59 1689
spec 16816 1 16817
spec 16812 5 16818
refl 16789
law 16820
subst 16809 16788 16793 16819 16821
subst 16792 16794 16762 16808 16822
addS 60 5
law 16824
subst 16787 16789 16762 16823 16825
= 16782 15741
subst 16827 58 60 1689 13858
subst 16783 16784 16762 16826 16828
mulS 6 1
law 16830
subst 16781 13856 16762 16829 16831
intro 16832
gen 16833
mp 16765 16779 16834
gen 16835
mp 63 16760 16836
intro 16837
* 51 193
= 16839 193
imp 56 16840
all 16841
* 51 0
= 16843 0
ind 56
mul0 51
law 16846
mp 16844 16845 16847
* 51 6
= 16849 1
+ 55 51
+ 442 51
= 16852 1
+ 55 0
s 16854
+ 442 0
s 16856
= 16857 1
s 55
= 443 193
refl 16859
law 16861
subst 16860 55 1 1689 16862
= 16857 193
add0 55
law 16865
refl 16855
law 16867
subst 16864 16854 55 16866 16868
subst 16858 16859 193 16863 16869
addS 55 0
law 16871
subst 16853 16855 193 16870 16872
mulS 51 1
law 16874
subst 16850 16851 193 16873 16875
intro 16876
gen 16877
mp 16842 16848 16878
mp 57 16838 16879
intro 16880
= 8134 1
+ 16528 1
+ 16534 5
= 16884 1
= 16884 13
refl 16883
law 16887
subst 16886 16528 0 16539 16888
subst 16885 2 1 16509 16889
mulS 1 0
law 16891
subst 16882 16883 1 16890 16892
gen 16893
mp 54 16881 16894
intro 16895
* 0 193
= 16897 0
imp 49 16898
all 16899
* 0 0
= 16901 0
ind 49
mul0 0
law 16904
mp 16902 16903 16905
* 0 6
= 16907 1
+ 48 0
+ 16732 0
= 16910 1
add0 48
law 16912
subst 16911 48 0 1689 16913
mulS 0 1
law 16915
subst 16908 16909 0 16914 16916
intro 16917
gen 16918
mp 16900 16906 16919
mp 50 16896 16920
intro 16921
= 113 25
imp 16923 1690
= 128 8
imp 16925 15220
all 16926
spec 40 17 1689
spec 16927 5 16928
spec 16924 1 16929
= 135 1
= 15794 1
spec 14 5 10745
subst 16932 13 8 16933 1689
subst 16931 42 8 16934 15830
mp 36 16930 16935
intro 16936
gen 16937
gen 16938
gen 16939
mp 47 16922 16940
intro 16941
+ 17 193
= 16943 15492
imp 16944 37
imp 38 16945
all 16946
= 10717 10749
imp 16948 104
ind 38
subst 16489 10749 1 10753 1689
subst 291 10717 1 16951 15753
intro 16952
mp 16949 16950 16953
= 15789 9
inj 25 8
law 16956
+ 112 6
= 16958 1
subst 16959 15492 9 15512 1689
= 1 16958
addS 17 1
law 16962
refl 16943
law 16964
subst 16961 16943 15789 16963 16965
subst 15792 16943 9 16960 16966
mp 16955 16957 16967
mp 36 1689 16968
intro 16969
intro 16970
gen 16971
mp 16947 16954 16972
gen 16973
gen 16974
mp 41 16942 16975
intro 16976
+ 112 18
= 16978 1
+ 16602 5
= 16980 1
+ 8092 1
+ 17 112
+ 16983 1
= 16984 8835
spec 8041 17 8042
spec 16985 1 16986
= 16980 13
spec 6555 5 6556
refl 19
law 16990
subst 16988 18 8092 16989 16991
subst 16981 16982 31 16987 16992
= 1 16980
+ 16602 1
= 16995 8834
spec 8859 5 8860
spec 16996 1 16997
subst 16994 19 20 16998 16991
subst 16979 19 31 16993 16999
gen 17000
gen 17001
gen 17002
mp 35 16977 17003
intro 17004
+ 17 13
+ 135 17
= 1 17007
spec 8859 1 8860
spec 8040 5 17009
refl 26
law 17011
subst 17008 26 17006 17010 17012
= 16978 113
refl 20
law 17015
subst 17014 8 13 8350 17016
subst 16979 17006 26 17013 17017
subst 16981 20 26 17018 16998
gen 17019
gen 17020
gen 17021
mp 30 17005 17022
intro 17023
+ 18 193
+ 17 15492
= 17025 17026
imp 21 17027
all 17028
+ 8 0
+ 5 10749
= 17030 17031
ind 21
+ 18 0
= 17034 1
= 18 25
= 1 10717
refl 10749
law 17038
subst 17037 10749 1 10753 17039
refl 8
law 17041
subst 17036 1 10749 17040 17042
add0 8
law 17044
subst 17035 8 17031 17043 17045
mp 17032 17033 17046
+ 16602 6
= 17048 1
s 19
s 16980
= 17051 1
s 20
s 16978
= 17054 1
+ 17 9
+ 112 15507
= 17057 113
refl 17056
law 17059
subst 17058 9 15492 15515 17060
= 1 17057
addS 17 8
law 17063
subst 17062 17056 17053 17064 17060
subst 17055 17056 17026 17061 17065
= 17051 193
refl 17050
law 17068
subst 17067 19 20 1689 17069
subst 17052 17053 17026 17066 17070
addS 18 1
law 17072
subst 17049 17050 17026 17071 17073
intro 17074
gen 17075
mp 17029 17047 17076
gen 17077
gen 17078
mp 24 17024 17079
intro 17080
= 15492 10687
imp 14 17082
all 17083
= 10749 2
ind 14
+ 0 5
= 1 17087
refl 2
law 17089
subst 17088 2 1 16509 17090
subst 16487 1 2 17091 10753
mp 17085 17086 17092
s 13
= 1 10690
spec 11 1 1689
spec 10 5 17096
subst 17095 10687 17094 17097 10765
= 15507 193
refl 9
law 17100
subst 17099 8 13 1689 17101
subst 15508 17094 10687 17098 17102
subst 15749 9 10687 17103 15512
intro 17104
gen 17105
mp 17084 17093 17106
gen 17107
mp 16 17081 17108
intro 17109
+ 6 193
s 15492
= 17111 17112
imp 10 17113
all 17114
+ 193 0
= 17116 10750
ind 10
+ 6 0
= 17119 1
subst 15690 1 10749 17040 15712
add0 193
law 17122
subst 17120 193 10750 17121 17123
mp 17117 17118 17124
+ 168 6
= 17126 1
s 7
s 10693
= 17129 1
s 9
s 15507
= 17132 193
refl 17131
law 17134
subst 17133 9 15492 15515 17135
= 17129 193
refl 17128
law 17138
subst 17137 7 9 1689 17139
subst 17130 17131 17112 17136 17140
addS 6 1
law 17142
subst 17127 17128 17112 17141 17143
intro 17144
gen 17145
mp 17115 17125 17146
gen 17147
mp 12 17110 17148
intro 17149
+ 0 193
= 17151 193
imp 3 17152
all 17153
+ 0 0
= 17155 0
ind 3
add0 0
law 17158
mp 17156 17157 17159
+ 0 6
= 17161 1
s 2
s 17087
= 17164 193
refl 17163
law 17166
subst 17165 2 1 1689 17167
addS 0 1
law 17169
subst 17162 17163 193 17168 17170
intro 17171
gen 17172
mp 17154 17160 17173
mp 4 17150 17174"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n5 = 0) → (n6 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n5) → False)) → False) → ((((n5 * n6) + n8) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n0)) + n8) = n1) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = (Nat.succ n0)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = (Nat.succ n0)) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n0)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n5 = 0) → (n6 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n5) → False)) → False) → ((((n5 * n6) + n8) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n0)) + n8) = n1) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = (Nat.succ n0)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = (Nat.succ n0)) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n0)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n4)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n5)))))))) ∧ ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n5)) ∧ (((n5 * n6) + n8) = n4))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ n0)) + n8) = n1)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = (Nat.succ n0))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = (Nat.succ n0)) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n0))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) ∧ (n2 = (n6 * n7)))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n4)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n5)))))))) ∧ ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n5)) ∧ (((n5 * n6) + n8) = n4))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ n0)) + n8) = n1)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = (Nat.succ n0))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = (Nat.succ n0)) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n0))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) ∧ (n3 = (n6 * n7)))))))))) → (n2 = n3))))))) :=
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
