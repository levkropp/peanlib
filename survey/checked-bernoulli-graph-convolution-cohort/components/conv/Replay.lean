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
v n8
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n4
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n5
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
s 71
= 12 72
imp 73 6
all 74
imp 75 6
* 11 0
s 77
= 32 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 30
= 33 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 33 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 76 111
all 112
all 113
s 40
+ 115 2
s 4
s 117
* 118 30
s 119
= 116 120
imp 121 6
all 122
imp 123 6
* 2 120
+ 125 40
= 10 126
imp 127 6
all 128
imp 129 6
imp 130 6
imp 124 131
imp 132 6
imp 133 6
imp 114 134
imp 135 6
imp 136 6
imp 70 137
imp 138 6
imp 139 6
all 140
imp 141 6
imp 142 6
all 143
imp 144 6
+ 53 2
= 146 57
imp 147 6
all 148
imp 149 6
+ 62 51
= 10 151
imp 152 6
all 153
imp 154 6
imp 155 6
imp 150 156
imp 157 6
s 33
+ 159 2
* 117 30
s 161
= 160 162
imp 163 6
all 164
imp 165 6
* 2 162
+ 167 33
= 10 168
imp 169 6
all 170
imp 171 6
imp 172 6
imp 166 173
imp 174 6
v n9
= 32 176
imp 177 6
all 178
imp 179 6
= 12 35
imp 181 6
all 182
imp 183 6
+ 41 10
= 40 185
imp 186 6
all 187
imp 188 6
imp 189 6
imp 184 190
imp 191 6
v n16
* 115 193
s 194
= 12 195
imp 196 6
all 197
imp 198 6
v n17
* 2 195
+ 201 10
= 200 202
imp 203 6
all 204
imp 205 6
imp 206 6
imp 199 207
imp 208 6
v n21
= 12 210
imp 211 6
all 212
imp 213 6
imp 214 111
all 215
all 216
s 13
+ 218 2
v n19
s 220
* 221 30
s 222
= 219 223
imp 224 6
all 225
imp 226 6
* 2 223
+ 228 13
= 10 229
imp 230 6
all 231
imp 232 6
imp 233 6
imp 227 234
imp 235 6
imp 236 6
imp 217 237
imp 238 6
imp 239 6
imp 70 240
imp 241 6
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
v n13
s 249
= 12 250
imp 251 6
all 252
imp 253 6
imp 254 111
all 255
all 256
v n11
s 258
s 259
* 260 30
s 261
= 116 262
imp 263 6
all 264
imp 265 6
* 2 262
+ 267 40
= 10 268
imp 269 6
all 270
imp 271 6
imp 272 6
imp 266 273
imp 274 6
imp 275 6
imp 257 276
imp 277 6
imp 278 6
imp 70 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
= 10 51
= 30 51
imp 288 289
= 146 0
imp 291 6
all 292
imp 293 6
= 32 33
imp 295 6
all 296
imp 297 6
* 0 10
+ 299 2
= 300 33
imp 301 6
imp 298 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 294 307
imp 308 6
imp 290 309
imp 310 6
s 200
s 312
+ 313 2
= 314 176
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 176 2
= 321 312
imp 322 6
all 323
imp 324 6
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 12 332
imp 333 6
all 334
imp 335 6
imp 336 111
all 337
all 338
v n23
s 340
s 341
* 342 30
s 343
= 116 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 40
= 10 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
imp 357 6
imp 339 358
imp 359 6
imp 360 6
imp 70 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 12 200
imp 370 6
all 371
imp 372 6
imp 373 111
all 374
all 375
v n15
s 377
* 378 30
s 379
= 160 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 33
= 10 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 70 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
= 12 4
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 218 30
s 413
= 3 414
imp 415 6
all 416
imp 417 6
* 2 414
+ 419 0
= 10 420
imp 421 6
all 422
imp 423 6
imp 424 6
imp 418 425
imp 426 6
imp 427 6
imp 412 428
imp 429 6
imp 430 6
imp 70 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
* 50 33
= 440 10
imp 441 6
imp 439 442
imp 443 6
imp 444 6
imp 405 445
imp 446 6
imp 447 6
imp 369 448
imp 449 6
imp 450 6
imp 330 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 325 465
imp 466 6
imp 320 467
imp 468 6
= 33 50
imp 470 6
imp 469 471
imp 472 6
imp 473 6
imp 311 474
imp 475 6
imp 476 6
imp 287 477
imp 478 6
imp 479 6
imp 248 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 2 30
= 10 495
imp 496 6
imp 494 497
imp 498 6
imp 499 6
imp 209 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
+ 10 30
s 509
+ 510 2
s 1
* 512 33
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 40 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 192 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 180 539
all 540
imp 541 6
imp 175 542
imp 543 6
imp 544 6
imp 158 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 162
imp 554 6
all 555
imp 556 6
+ 167 0
= 10 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 557 563
imp 564 6
v n14
* 115 566
s 567
= 12 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 10
= 377 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
imp 581 500
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 528
imp 590 6
imp 591 6
imp 192 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 180 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 158 606
imp 607 6
imp 608 6
all 609
imp 610 6
imp 611 6
all 612
imp 613 6
+ 33 30
+ 10 2
+ 0 616
= 615 617
imp 618 6
imp 614 619
imp 620 6
imp 621 6
imp 553 622
imp 623 6
imp 624 6
imp 145 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
imp 633 6
all 634
imp 635 6
imp 636 6
imp 52 637
imp 638 6
imp 49 639
imp 29 640
imp 9 641
all 642
all 643
all 644
imp 645 6
all 646
imp 647 6
imp 648 6
all 649
imp 650 6
imp 651 6
all 652
imp 653 6
imp 654 6
all 655
imp 656 6
all 657
= 3 250
imp 659 6
all 660
imp 661 6
* 1 258
s 663
= 12 664
imp 665 6
all 666
imp 667 6
* 2 664
+ 669 10
= 326 670
imp 671 6
all 672
imp 673 6
imp 674 6
imp 668 675
imp 676 6
* 1 176
s 678
= 32 679
imp 680 6
all 681
imp 682 6
* 2 679
+ 684 30
= 71 685
imp 686 6
all 687
imp 688 6
imp 689 6
imp 683 690
imp 691 6
* 115 210
s 693
= 12 694
imp 695 6
all 696
imp 697 6
v n22
* 2 694
+ 700 10
= 699 701
imp 702 6
all 703
imp 704 6
imp 705 6
imp 698 706
imp 707 6
imp 708 500
imp 709 6
imp 710 6
all 711
imp 712 6
imp 713 6
all 714
imp 715 6
imp 716 528
imp 717 6
imp 718 6
imp 192 719
imp 720 6
imp 721 6
all 722
imp 723 6
imp 724 6
all 725
imp 726 6
imp 180 727
all 728
imp 729 6
imp 175 730
imp 731 6
imp 732 6
imp 158 733
imp 734 6
imp 735 6
all 736
imp 737 6
imp 738 6
all 739
imp 740 6
* 115 220
s 742
= 12 743
imp 744 6
all 745
imp 746 6
* 2 743
+ 748 10
= 328 749
imp 750 6
all 751
imp 752 6
imp 753 6
imp 747 754
imp 755 6
imp 756 500
imp 757 6
imp 758 6
all 759
imp 760 6
imp 761 6
all 762
imp 763 6
imp 764 528
imp 765 6
imp 766 6
imp 192 767
imp 768 6
imp 769 6
all 770
imp 771 6
imp 772 6
all 773
imp 774 6
imp 180 775
all 776
imp 777 6
imp 565 778
imp 779 6
imp 780 6
imp 158 781
imp 782 6
imp 783 6
all 784
imp 785 6
imp 786 6
all 787
imp 788 6
imp 789 619
imp 790 6
imp 791 6
imp 741 792
imp 793 6
imp 794 6
imp 145 795
imp 796 6
imp 797 6
all 798
imp 799 6
imp 800 6
all 801
imp 802 6
imp 803 6
all 804
imp 805 6
imp 806 6
imp 52 807
imp 808 6
imp 692 809
imp 677 810
imp 662 811
all 812
all 813
all 814
* 72 4
s 816
= 116 817
imp 818 6
all 819
imp 820 6
* 2 817
+ 822 40
= 176 823
imp 824 6
all 825
imp 826 6
imp 827 6
imp 821 828
imp 829 6
* 72 13
s 831
= 160 832
imp 833 6
all 834
imp 835 6
* 2 832
+ 837 33
= 20 838
imp 839 6
all 840
imp 841 6
imp 842 6
imp 836 843
imp 844 6
s 566
= 12 846
imp 847 6
all 848
imp 849 6
imp 850 111
all 851
all 852
s 326
s 854
* 855 30
s 856
= 116 857
imp 858 6
all 859
imp 860 6
* 2 857
+ 862 40
= 10 863
imp 864 6
all 865
imp 866 6
imp 867 6
imp 861 868
imp 869 6
imp 870 6
imp 853 871
imp 872 6
imp 873 6
imp 70 874
imp 875 6
imp 876 6
all 877
imp 878 6
imp 879 6
all 880
imp 881 6
* 854 30
s 883
= 160 884
imp 885 6
all 886
imp 887 6
* 2 884
+ 889 33
= 10 890
imp 891 6
all 892
imp 893 6
imp 894 6
imp 888 895
imp 896 6
= 32 249
imp 898 6
all 899
imp 900 6
* 115 377
s 902
= 12 903
imp 904 6
all 905
imp 906 6
* 2 903
+ 908 10
= 193 909
imp 910 6
all 911
imp 912 6
imp 913 6
imp 907 914
imp 915 6
= 12 331
imp 917 6
all 918
imp 919 6
imp 920 111
all 921
all 922
* 341 30
s 924
= 219 925
imp 926 6
all 927
imp 928 6
* 2 925
+ 930 13
= 10 931
imp 932 6
all 933
imp 934 6
imp 935 6
imp 929 936
imp 937 6
imp 938 6
imp 923 939
imp 940 6
imp 941 6
imp 70 942
imp 943 6
imp 944 6
all 945
imp 946 6
imp 947 6
all 948
imp 949 6
s 210
s 951
+ 952 2
= 953 176
imp 954 6
all 955
imp 956 6
imp 957 319
= 321 951
imp 959 6
all 960
imp 961 6
v n24
s 963
= 327 964
v n29
s 966
= 12 967
imp 968 6
all 969
imp 970 6
imp 971 111
all 972
all 973
v n27
s 975
s 976
* 977 30
s 978
= 116 979
imp 980 6
all 981
imp 982 6
* 2 979
+ 984 40
= 10 985
imp 986 6
all 987
imp 988 6
imp 989 6
imp 983 990
imp 991 6
imp 992 6
imp 974 993
imp 994 6
imp 995 6
imp 70 996
imp 997 6
imp 998 6
all 999
imp 1000 6
imp 1001 6
all 1002
imp 1003 6
imp 1004 448
imp 1005 6
imp 1006 6
imp 965 1007
imp 1008 6
imp 1009 6
all 1010
imp 1011 6
imp 1012 6
all 1013
imp 1014 6
imp 1015 6
all 1016
imp 1017 6
imp 1018 6
all 1019
imp 1020 6
imp 962 1021
imp 1022 6
imp 958 1023
imp 1024 6
imp 1025 471
imp 1026 6
imp 1027 6
imp 311 1028
imp 1029 6
imp 1030 6
imp 287 1031
imp 1032 6
imp 1033 6
imp 950 1034
imp 1035 6
imp 1036 6
all 1037
imp 1038 6
imp 1039 6
all 1040
imp 1041 6
imp 1042 6
all 1043
imp 1044 6
imp 1045 6
all 1046
imp 1047 6
imp 1048 497
imp 1049 6
imp 1050 6
imp 916 1051
imp 1052 6
imp 1053 6
all 1054
imp 1055 6
imp 1056 6
all 1057
imp 1058 6
imp 1059 528
imp 1060 6
imp 1061 6
imp 192 1062
imp 1063 6
imp 1064 6
all 1065
imp 1066 6
imp 1067 6
all 1068
imp 1069 6
imp 901 1070
all 1071
imp 1072 6
imp 897 1073
imp 1074 6
imp 1075 6
imp 158 1076
imp 1077 6
imp 1078 6
all 1079
imp 1080 6
imp 1081 6
all 1082
imp 1083 6
= 3 884
imp 1085 6
all 1086
imp 1087 6
+ 889 0
= 10 1089
imp 1090 6
all 1091
imp 1092 6
imp 1093 6
imp 1088 1094
imp 1095 6
* 115 249
s 1097
= 12 1098
imp 1099 6
all 1100
imp 1101 6
* 2 1098
+ 1103 10
= 566 1104
imp 1105 6
all 1106
imp 1107 6
imp 1108 6
imp 1102 1109
imp 1110 6
imp 1111 1051
imp 1112 6
imp 1113 6
all 1114
imp 1115 6
imp 1116 6
all 1117
imp 1118 6
imp 1119 528
imp 1120 6
imp 1121 6
imp 192 1122
imp 1123 6
imp 1124 6
all 1125
imp 1126 6
imp 1127 6
all 1128
imp 1129 6
imp 901 1130
all 1131
imp 1132 6
imp 1096 1133
imp 1134 6
imp 1135 6
imp 158 1136
imp 1137 6
imp 1138 6
all 1139
imp 1140 6
imp 1141 6
all 1142
imp 1143 6
s 176
* 1145 30
* 1145 33
+ 1146 1147
* 1145 2
* 1145 0
+ 1149 1150
* 1145 10
+ 1151 1152
= 1148 1153
imp 1154 6
imp 1144 1155
imp 1156 6
imp 1157 6
imp 1084 1158
imp 1159 6
imp 1160 6
imp 882 1161
imp 1162 6
imp 1163 6
imp 845 1164
imp 1165 6
imp 1166 6
imp 830 1167
imp 1168 6
imp 1169 6
imp 815 1170
imp 1171 6
imp 1172 6
all 1173
imp 1174 6
imp 1175 6
all 1176
imp 1177 6
imp 1178 6
all 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
imp 1184 6
all 1185
imp 1186 6
imp 1187 6
all 1188
imp 1189 6
imp 1190 6
all 1191
imp 1192 6
imp 1193 6
all 1194
imp 1195 6
imp 1196 6
all 1197
imp 1198 6
all 1199
imp 658 1200"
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
* 0 1
= 36 0
all 37
s 0
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
= 8 5
bot
imp 67 68
all 69
imp 70 68
all 71
= 2 5
imp 73 68
all 74
imp 75 68
all 76
= 25 5
imp 78 68
all 79
imp 80 68
s 17
+ 82 1
= 83 6
imp 84 68
all 85
imp 86 68
imp 81 87
all 88
all 89
= 1 0
imp 91 68
s 1
= 5 93
imp 94 68
all 95
imp 96 68
imp 92 97
all 98
= 5 1
imp 100 68
= 83 5
imp 102 68
all 103
imp 104 68
imp 101 105
imp 81 106
all 107
all 108
v n3
s 110
+ 111 1
v n8
= 112 113
imp 114 68
all 115
imp 116 68
v n6
* 111 118
s 119
= 83 120
imp 121 68
all 122
imp 123 68
v n7
* 1 120
+ 126 17
= 125 127
imp 128 68
all 129
imp 130 68
imp 131 68
imp 124 132
imp 133 68
v n4
* 111 135
s 136
= 7 137
imp 138 68
all 139
imp 140 68
v n5
* 1 137
+ 143 5
= 142 144
imp 145 68
all 146
imp 147 68
imp 148 68
imp 141 149
imp 150 68
= 44 0
s 39
+ 153 1
* 39 5
s 155
= 154 156
imp 157 68
all 158
imp 159 68
* 1 156
+ 161 39
= 17 162
imp 163 68
all 164
imp 165 68
imp 166 68
imp 160 167
imp 168 68
v n10
s 170
= 83 171
imp 172 68
all 173
imp 174 68
* 82 110
s 176
= 7 177
imp 178 68
all 179
imp 180 68
* 1 177
+ 182 5
= 135 183
imp 184 68
all 185
imp 186 68
imp 187 68
imp 181 188
imp 189 68
* 82 5
s 191
+ 192 1
s 82
* 194 110
s 195
= 193 196
imp 197 68
all 198
imp 199 68
* 1 196
+ 201 191
= 135 202
imp 203 68
all 204
imp 205 68
imp 206 68
imp 200 207
imp 208 68
imp 190 209
imp 175 210
all 211
all 212
s 142
+ 214 1
s 113
s 216
* 217 5
s 218
= 215 219
imp 220 68
all 221
imp 222 68
* 1 219
+ 224 142
= 17 225
imp 226 68
all 227
imp 228 68
imp 229 68
imp 223 230
imp 231 68
imp 232 68
imp 213 233
imp 234 68
imp 235 68
imp 169 236
imp 237 68
imp 238 68
all 239
imp 240 68
imp 241 68
all 242
imp 243 68
+ 39 1
= 245 156
imp 246 68
all 247
imp 248 68
+ 161 0
= 17 250
imp 251 68
all 252
imp 253 68
imp 254 68
imp 249 255
imp 256 68
s 135
+ 258 1
* 216 5
s 260
= 259 261
imp 262 68
all 263
imp 264 68
* 1 261
+ 266 135
= 17 267
imp 268 68
all 269
imp 270 68
imp 271 68
imp 265 272
imp 273 68
v n9
= 7 275
imp 276 68
all 277
imp 278 68
= 83 137
imp 280 68
all 281
imp 282 68
+ 143 17
= 142 284
imp 285 68
all 286
imp 287 68
imp 288 68
imp 283 289
imp 290 68
v n16
* 214 292
s 293
= 83 294
imp 295 68
all 296
imp 297 68
v n17
* 1 294
+ 300 17
= 299 301
imp 302 68
all 303
imp 304 68
imp 305 68
imp 298 306
imp 307 68
v n21
= 83 309
imp 310 68
all 311
imp 312 68
imp 313 210
all 314
all 315
s 118
+ 317 1
v n19
s 319
* 320 5
s 321
= 318 322
imp 323 68
all 324
imp 325 68
* 1 322
+ 327 118
= 17 328
imp 329 68
all 330
imp 331 68
imp 332 68
imp 326 333
imp 334 68
imp 335 68
imp 316 336
imp 337 68
imp 338 68
imp 169 339
imp 340 68
imp 341 68
all 342
imp 343 68
imp 344 68
all 345
imp 346 68
v n13
s 348
= 83 349
imp 350 68
all 351
imp 352 68
imp 353 210
all 354
all 355
v n11
s 357
s 358
* 359 5
s 360
= 215 361
imp 362 68
all 363
imp 364 68
* 1 361
+ 366 142
= 17 367
imp 368 68
all 369
imp 370 68
imp 371 68
imp 365 372
imp 373 68
imp 374 68
imp 356 375
imp 376 68
imp 377 68
imp 169 378
imp 379 68
imp 380 68
all 381
imp 382 68
imp 383 68
all 384
imp 385 68
= 17 0
= 5 0
imp 387 388
= 245 110
imp 390 68
all 391
imp 392 68
= 7 135
imp 394 68
all 395
imp 396 68
* 110 17
+ 398 1
= 399 135
imp 400 68
imp 397 401
imp 402 68
imp 403 68
all 404
imp 405 68
imp 393 406
imp 407 68
imp 389 408
imp 409 68
s 299
s 411
+ 412 1
= 413 275
imp 414 68
all 415
imp 416 68
imp 417 91
+ 275 1
= 419 411
imp 420 68
all 421
imp 422 68
v n12
+ 424 110
v n20
s 426
= 425 427
v n25
s 429
= 83 430
imp 431 68
all 432
imp 433 68
imp 434 210
all 435
all 436
v n23
s 438
s 439
* 440 5
s 441
= 215 442
imp 443 68
all 444
imp 445 68
* 1 442
+ 447 142
= 17 448
imp 449 68
all 450
imp 451 68
imp 452 68
imp 446 453
imp 454 68
imp 455 68
imp 437 456
imp 457 68
imp 458 68
imp 169 459
imp 460 68
imp 461 68
all 462
imp 463 68
imp 464 68
all 465
imp 466 68
= 83 299
imp 468 68
all 469
imp 470 68
imp 471 210
all 472
all 473
v n15
s 475
* 476 5
s 477
= 259 478
imp 479 68
all 480
imp 481 68
* 1 478
+ 483 135
= 17 484
imp 485 68
all 486
imp 487 68
imp 488 68
imp 482 489
imp 490 68
imp 491 68
imp 474 492
imp 493 68
imp 494 68
imp 169 495
imp 496 68
imp 497 68
all 498
imp 499 68
imp 500 68
all 501
imp 502 68
= 83 113
imp 504 68
all 505
imp 506 68
imp 507 210
all 508
all 509
* 317 5
s 511
= 112 512
imp 513 68
all 514
imp 515 68
* 1 512
+ 517 110
= 17 518
imp 519 68
all 520
imp 521 68
imp 522 68
imp 516 523
imp 524 68
imp 525 68
imp 510 526
imp 527 68
imp 528 68
imp 169 529
imp 530 68
imp 531 68
all 532
imp 533 68
imp 534 68
all 535
imp 536 68
* 44 135
= 538 17
imp 539 68
imp 537 540
imp 541 68
imp 542 68
imp 503 543
imp 544 68
imp 545 68
imp 467 546
imp 547 68
imp 548 68
imp 428 549
imp 550 68
imp 551 68
all 552
imp 553 68
imp 554 68
all 555
imp 556 68
imp 557 68
all 558
imp 559 68
imp 560 68
all 561
imp 562 68
imp 423 563
imp 564 68
imp 418 565
imp 566 68
= 135 44
imp 568 68
imp 567 569
imp 570 68
imp 571 68
imp 410 572
imp 573 68
imp 574 68
imp 386 575
imp 576 68
imp 577 68
imp 347 578
imp 579 68
imp 580 68
all 581
imp 582 68
imp 583 68
all 584
imp 585 68
imp 586 68
all 587
imp 588 68
imp 589 68
all 590
imp 591 68
= 17 49
imp 593 68
imp 592 594
imp 595 68
imp 596 68
imp 308 597
imp 598 68
imp 599 68
all 600
imp 601 68
imp 602 68
all 603
imp 604 68
s 18
+ 606 1
s 111
* 608 135
s 609
= 607 610
imp 611 68
all 612
imp 613 68
* 1 610
+ 615 18
= 142 616
imp 617 68
all 618
imp 619 68
imp 620 68
imp 614 621
imp 622 68
imp 623 68
imp 605 624
imp 625 68
imp 626 68
imp 291 627
imp 628 68
imp 629 68
all 630
imp 631 68
imp 632 68
all 633
imp 634 68
imp 279 635
all 636
imp 637 68
imp 274 638
imp 639 68
imp 640 68
imp 257 641
imp 642 68
imp 643 68
all 644
imp 645 68
imp 646 68
all 647
imp 648 68
= 112 261
imp 650 68
all 651
imp 652 68
+ 266 110
= 17 654
imp 655 68
all 656
imp 657 68
imp 658 68
imp 653 659
imp 660 68
v n14
* 214 662
s 663
= 83 664
imp 665 68
all 666
imp 667 68
* 1 664
+ 669 17
= 475 670
imp 671 68
all 672
imp 673 68
imp 674 68
imp 668 675
imp 676 68
imp 677 597
imp 678 68
imp 679 68
all 680
imp 681 68
imp 682 68
all 683
imp 684 68
imp 685 624
imp 686 68
imp 687 68
imp 291 688
imp 689 68
imp 690 68
all 691
imp 692 68
imp 693 68
all 694
imp 695 68
imp 279 696
all 697
imp 698 68
imp 661 699
imp 700 68
imp 701 68
imp 257 702
imp 703 68
imp 704 68
all 705
imp 706 68
imp 707 68
all 708
imp 709 68
+ 135 5
+ 110 25
= 711 712
imp 713 68
imp 710 714
imp 715 68
imp 716 68
imp 649 717
imp 718 68
imp 719 68
imp 244 720
imp 721 68
imp 722 68
all 723
imp 724 68
imp 725 68
all 726
imp 727 68
imp 728 68
all 729
imp 730 68
imp 731 68
imp 152 732
imp 733 68
imp 151 734
imp 134 735
imp 117 736
all 737
all 738
all 739
imp 740 68
all 741
imp 742 68
imp 743 68
all 744
imp 745 68
imp 746 68
all 747
imp 748 68
imp 749 68
all 750
imp 751 68
all 752
imp 753 753
= 245 6
imp 755 68
all 756
imp 757 68
all 758
= 7 111
imp 760 68
all 761
imp 762 68
* 111 1
+ 764 5
= 765 17
imp 766 68
all 767
imp 768 68
imp 769 68
imp 763 770
imp 771 68
imp 772 68
all 773
imp 774 68
all 775
all 776
* 177 1
+ 778 5
= 779 135
imp 780 68
all 781
imp 782 68
imp 783 68
imp 181 784
imp 785 68
imp 786 190
all 787
all 788
all 789
all 790
imp 190 68
all 792
imp 793 68
all 794
all 795
all 796
= 112 216
imp 798 68
all 799
imp 800 68
imp 801 736
all 802
all 803
all 804
imp 805 68
all 806
imp 807 68
imp 808 68
all 809
imp 810 68
imp 811 68
all 812
imp 813 68
imp 814 68
all 815
hyp
mp 753 817 817
spec 752 93 818
s 662
= 112 820
imp 821 68
all 822
imp 823 68
* 111 357
s 825
= 83 826
imp 827 68
all 828
imp 829 68
* 1 826
+ 831 17
= 424 832
imp 833 68
all 834
imp 835 68
imp 836 68
imp 830 837
imp 838 68
* 111 275
s 840
= 7 841
imp 842 68
all 843
imp 844 68
* 1 841
+ 846 5
= 170 847
imp 848 68
all 849
imp 850 68
imp 851 68
imp 845 852
imp 853 68
* 214 309
s 855
= 83 856
imp 857 68
all 858
imp 859 68
v n22
* 1 856
+ 862 17
= 861 863
imp 864 68
all 865
imp 866 68
imp 867 68
imp 860 868
imp 869 68
imp 870 597
imp 871 68
imp 872 68
all 873
imp 874 68
imp 875 68
all 876
imp 877 68
imp 878 624
imp 879 68
imp 880 68
imp 291 881
imp 882 68
imp 883 68
all 884
imp 885 68
imp 886 68
all 887
imp 888 68
imp 279 889
all 890
imp 891 68
imp 274 892
imp 893 68
imp 894 68
imp 257 895
imp 896 68
imp 897 68
all 898
imp 899 68
imp 900 68
all 901
imp 902 68
* 214 319
s 904
= 83 905
imp 906 68
all 907
imp 908 68
* 1 905
+ 910 17
= 426 911
imp 912 68
all 913
imp 914 68
imp 915 68
imp 909 916
imp 917 68
imp 918 597
imp 919 68
imp 920 68
all 921
imp 922 68
imp 923 68
all 924
imp 925 68
imp 926 624
imp 927 68
imp 928 68
imp 291 929
imp 930 68
imp 931 68
all 932
imp 933 68
imp 934 68
all 935
imp 936 68
imp 279 937
all 938
imp 939 68
imp 661 940
imp 941 68
imp 942 68
imp 257 943
imp 944 68
imp 945 68
all 946
imp 947 68
imp 948 68
all 949
imp 950 68
imp 951 714
imp 952 68
imp 953 68
imp 903 954
imp 955 68
imp 956 68
imp 244 957
imp 958 68
imp 959 68
all 960
imp 961 68
imp 962 68
all 963
imp 964 68
imp 965 68
all 966
imp 967 68
imp 968 68
imp 152 969
imp 970 68
imp 854 971
imp 839 972
imp 824 973
all 974
all 975
all 976
* 358 113
s 978
= 215 979
imp 980 68
all 981
imp 982 68
* 1 979
+ 984 142
= 275 985
imp 986 68
all 987
imp 988 68
imp 989 68
imp 983 990
imp 991 68
* 358 118
s 993
= 259 994
imp 995 68
all 996
imp 997 68
* 1 994
+ 999 135
= 125 1000
imp 1001 68
all 1002
imp 1003 68
imp 1004 68
imp 998 1005
imp 1006 68
= 83 476
imp 1008 68
all 1009
imp 1010 68
imp 1011 210
all 1012
all 1013
s 349
* 1015 5
s 1016
= 215 1017
imp 1018 68
all 1019
imp 1020 68
* 1 1017
+ 1022 142
= 17 1023
imp 1024 68
all 1025
imp 1026 68
imp 1027 68
imp 1021 1028
imp 1029 68
imp 1030 68
imp 1014 1031
imp 1032 68
imp 1033 68
imp 169 1034
imp 1035 68
imp 1036 68
all 1037
imp 1038 68
imp 1039 68
all 1040
imp 1041 68
* 349 5
s 1043
= 259 1044
imp 1045 68
all 1046
imp 1047 68
* 1 1044
+ 1049 135
= 17 1050
imp 1051 68
all 1052
imp 1053 68
imp 1054 68
imp 1048 1055
imp 1056 68
= 7 662
imp 1058 68
all 1059
imp 1060 68
* 214 475
s 1062
= 83 1063
imp 1064 68
all 1065
imp 1066 68
* 1 1063
+ 1068 17
= 292 1069
imp 1070 68
all 1071
imp 1072 68
imp 1073 68
imp 1067 1074
imp 1075 68
v n26
= 83 1077
imp 1078 68
all 1079
imp 1080 68
imp 1081 210
all 1082
all 1083
v n24
s 1085
* 1086 5
s 1087
= 318 1088
imp 1089 68
all 1090
imp 1091 68
* 1 1088
+ 1093 118
= 17 1094
imp 1095 68
all 1096
imp 1097 68
imp 1098 68
imp 1092 1099
imp 1100 68
imp 1101 68
imp 1084 1102
imp 1103 68
imp 1104 68
imp 169 1105
imp 1106 68
imp 1107 68
all 1108
imp 1109 68
imp 1110 68
all 1111
imp 1112 68
s 861
s 1114
+ 1115 1
= 1116 275
imp 1117 68
all 1118
imp 1119 68
imp 1120 91
= 419 1114
imp 1122 68
all 1123
imp 1124 68
= 425 430
v n30
s 1127
= 83 1128
imp 1129 68
all 1130
imp 1131 68
imp 1132 210
all 1133
all 1134
v n28
s 1136
s 1137
* 1138 5
s 1139
= 215 1140
imp 1141 68
all 1142
imp 1143 68
* 1 1140
+ 1145 142
= 17 1146
imp 1147 68
all 1148
imp 1149 68
imp 1150 68
imp 1144 1151
imp 1152 68
imp 1153 68
imp 1135 1154
imp 1155 68
imp 1156 68
imp 169 1157
imp 1158 68
imp 1159 68
all 1160
imp 1161 68
imp 1162 68
all 1163
imp 1164 68
imp 1165 546
imp 1166 68
imp 1167 68
imp 1126 1168
imp 1169 68
imp 1170 68
all 1171
imp 1172 68
imp 1173 68
all 1174
imp 1175 68
imp 1176 68
all 1177
imp 1178 68
imp 1179 68
all 1180
imp 1181 68
imp 1125 1182
imp 1183 68
imp 1121 1184
imp 1185 68
imp 1186 569
imp 1187 68
imp 1188 68
imp 410 1189
imp 1190 68
imp 1191 68
imp 386 1192
imp 1193 68
imp 1194 68
imp 1113 1195
imp 1196 68
imp 1197 68
all 1198
imp 1199 68
imp 1200 68
all 1201
imp 1202 68
imp 1203 68
all 1204
imp 1205 68
imp 1206 68
all 1207
imp 1208 68
imp 1209 594
imp 1210 68
imp 1211 68
imp 1076 1212
imp 1213 68
imp 1214 68
all 1215
imp 1216 68
imp 1217 68
all 1218
imp 1219 68
imp 1220 624
imp 1221 68
imp 1222 68
imp 291 1223
imp 1224 68
imp 1225 68
all 1226
imp 1227 68
imp 1228 68
all 1229
imp 1230 68
imp 1061 1231
all 1232
imp 1233 68
imp 1057 1234
imp 1235 68
imp 1236 68
imp 257 1237
imp 1238 68
imp 1239 68
all 1240
imp 1241 68
imp 1242 68
all 1243
imp 1244 68
= 112 1044
imp 1246 68
all 1247
imp 1248 68
+ 1049 110
= 17 1250
imp 1251 68
all 1252
imp 1253 68
imp 1254 68
imp 1249 1255
imp 1256 68
* 214 348
s 1258
= 83 1259
imp 1260 68
all 1261
imp 1262 68
* 1 1259
+ 1264 17
= 662 1265
imp 1266 68
all 1267
imp 1268 68
imp 1269 68
imp 1263 1270
imp 1271 68
imp 1272 1212
imp 1273 68
imp 1274 68
all 1275
imp 1276 68
imp 1277 68
all 1278
imp 1279 68
imp 1280 624
imp 1281 68
imp 1282 68
imp 291 1283
imp 1284 68
imp 1285 68
all 1286
imp 1287 68
imp 1288 68
all 1289
imp 1290 68
imp 1061 1291
all 1292
imp 1293 68
imp 1257 1294
imp 1295 68
imp 1296 68
imp 257 1297
imp 1298 68
imp 1299 68
all 1300
imp 1301 68
imp 1302 68
all 1303
imp 1304 68
* 171 5
* 171 135
+ 1306 1307
* 171 1
* 171 110
+ 1309 1310
* 171 17
+ 1311 1312
= 1308 1313
imp 1314 68
imp 1305 1315
imp 1316 68
imp 1317 68
imp 1245 1318
imp 1319 68
imp 1320 68
imp 1042 1321
imp 1322 68
imp 1323 68
imp 1007 1324
imp 1325 68
imp 1326 68
imp 992 1327
imp 1328 68
imp 1329 68
imp 977 1330
imp 1331 68
imp 1332 68
all 1333
imp 1334 68
imp 1335 68
all 1336
imp 1337 68
imp 1338 68
all 1339
imp 1340 68
imp 1341 68
all 1342
imp 1343 68
imp 1344 68
all 1345
imp 1346 68
imp 1347 68
all 1348
imp 1349 68
imp 1350 68
all 1351
imp 1352 68
imp 1353 68
all 1354
imp 1355 68
imp 1356 68
all 1357
imp 1358 68
= 112 476
imp 1360 68
all 1361
imp 1362 68
imp 1363 973
all 1364
all 1365
all 1366
s 424
* 1368 113
s 1369
= 215 1370
imp 1371 68
all 1372
imp 1373 68
* 1 1370
+ 1375 142
= 275 1376
imp 1377 68
all 1378
imp 1379 68
imp 1380 68
imp 1374 1381
imp 1382 68
* 1368 118
s 1384
= 259 1385
imp 1386 68
all 1387
imp 1388 68
* 1 1385
+ 1390 135
= 125 1391
imp 1392 68
all 1393
imp 1394 68
imp 1395 68
imp 1389 1396
imp 1397 68
s 292
= 83 1399
imp 1400 68
all 1401
imp 1402 68
imp 1403 210
all 1404
all 1405
s 820
* 1407 5
s 1408
= 215 1409
imp 1410 68
all 1411
imp 1412 68
* 1 1409
+ 1414 142
= 17 1415
imp 1416 68
all 1417
imp 1418 68
imp 1419 68
imp 1413 1420
imp 1421 68
imp 1422 68
imp 1406 1423
imp 1424 68
imp 1425 68
imp 169 1426
imp 1427 68
imp 1428 68
all 1429
imp 1430 68
imp 1431 68
all 1432
imp 1433 68
* 820 5
s 1435
= 259 1436
imp 1437 68
all 1438
imp 1439 68
* 1 1436
+ 1441 135
= 17 1442
imp 1443 68
all 1444
imp 1445 68
imp 1446 68
imp 1440 1447
imp 1448 68
= 7 475
imp 1450 68
all 1451
imp 1452 68
v n27
= 83 1454
imp 1455 68
all 1456
imp 1457 68
imp 1458 210
all 1459
all 1460
* 430 5
s 1462
= 318 1463
imp 1464 68
all 1465
imp 1466 68
* 1 1463
+ 1468 118
= 17 1469
imp 1470 68
all 1471
imp 1472 68
imp 1473 68
imp 1467 1474
imp 1475 68
imp 1476 68
imp 1461 1477
imp 1478 68
imp 1479 68
imp 169 1480
imp 1481 68
imp 1482 68
all 1483
imp 1484 68
imp 1485 68
all 1486
imp 1487 68
+ 440 1
= 1489 275
imp 1490 68
all 1491
imp 1492 68
imp 1493 91
= 419 439
imp 1495 68
all 1496
imp 1497 68
s 1077
= 425 1499
v n31
s 1501
= 83 1502
imp 1503 68
all 1504
imp 1505 68
imp 1506 210
all 1507
all 1508
v n29
s 1510
s 1511
* 1512 5
s 1513
= 215 1514
imp 1515 68
all 1516
imp 1517 68
* 1 1514
+ 1519 142
= 17 1520
imp 1521 68
all 1522
imp 1523 68
imp 1524 68
imp 1518 1525
imp 1526 68
imp 1527 68
imp 1509 1528
imp 1529 68
imp 1530 68
imp 169 1531
imp 1532 68
imp 1533 68
all 1534
imp 1535 68
imp 1536 68
all 1537
imp 1538 68
imp 1539 546
imp 1540 68
imp 1541 68
imp 1500 1542
imp 1543 68
imp 1544 68
all 1545
imp 1546 68
imp 1547 68
all 1548
imp 1549 68
imp 1550 68
all 1551
imp 1552 68
imp 1553 68
all 1554
imp 1555 68
imp 1498 1556
imp 1557 68
imp 1494 1558
imp 1559 68
imp 1560 569
imp 1561 68
imp 1562 68
imp 410 1563
imp 1564 68
imp 1565 68
imp 386 1566
imp 1567 68
imp 1568 68
imp 1488 1569
imp 1570 68
imp 1571 68
all 1572
imp 1573 68
imp 1574 68
all 1575
imp 1576 68
imp 1577 68
all 1578
imp 1579 68
imp 1580 68
all 1581
imp 1582 68
imp 1583 594
imp 1584 68
imp 1585 68
imp 1076 1586
imp 1587 68
imp 1588 68
all 1589
imp 1590 68
imp 1591 68
all 1592
imp 1593 68
imp 1594 624
imp 1595 68
imp 1596 68
imp 291 1597
imp 1598 68
imp 1599 68
all 1600
imp 1601 68
imp 1602 68
all 1603
imp 1604 68
imp 1453 1605
all 1606
imp 1607 68
imp 1449 1608
imp 1609 68
imp 1610 68
imp 257 1611
imp 1612 68
imp 1613 68
all 1614
imp 1615 68
imp 1616 68
all 1617
imp 1618 68
= 112 1436
imp 1620 68
all 1621
imp 1622 68
+ 1441 110
= 17 1624
imp 1625 68
all 1626
imp 1627 68
imp 1628 68
imp 1623 1629
imp 1630 68
imp 1272 1586
imp 1632 68
imp 1633 68
all 1634
imp 1635 68
imp 1636 68
all 1637
imp 1638 68
imp 1639 624
imp 1640 68
imp 1641 68
imp 291 1642
imp 1643 68
imp 1644 68
all 1645
imp 1646 68
imp 1647 68
all 1648
imp 1649 68
imp 1453 1650
all 1651
imp 1652 68
imp 1631 1653
imp 1654 68
imp 1655 68
imp 257 1656
imp 1657 68
imp 1658 68
all 1659
imp 1660 68
imp 1661 68
all 1662
imp 1663 68
* 358 5
* 358 135
+ 1665 1666
* 358 1
* 358 110
+ 1668 1669
* 358 17
+ 1670 1671
= 1667 1672
imp 1673 68
imp 1664 1674
imp 1675 68
imp 1676 68
imp 1619 1677
imp 1678 68
imp 1679 68
imp 1434 1680
imp 1681 68
imp 1682 68
imp 1398 1683
imp 1684 68
imp 1685 68
imp 1383 1686
imp 1687 68
imp 1688 68
imp 1367 1689
imp 1690 68
imp 1691 68
all 1692
imp 1693 68
imp 1694 68
all 1695
imp 1696 68
imp 1697 68
all 1698
imp 1699 68
imp 1700 68
all 1701
imp 1702 68
imp 1703 68
all 1704
imp 1705 68
imp 1706 68
all 1707
imp 1708 68
imp 1709 68
all 1710
imp 1711 68
imp 1712 68
all 1713
imp 1714 68
imp 1715 68
all 1716
imp 1717 68
= 112 1399
imp 1719 68
all 1720
imp 1721 68
imp 1722 973
all 1723
all 1724
all 1725
* 349 113
s 1727
= 215 1728
imp 1729 68
all 1730
imp 1731 68
* 1 1728
+ 1733 142
= 275 1734
imp 1735 68
all 1736
imp 1737 68
imp 1738 68
imp 1732 1739
imp 1740 68
* 349 118
s 1742
= 259 1743
imp 1744 68
all 1745
imp 1746 68
* 1 1743
+ 1748 135
= 125 1749
imp 1750 68
all 1751
imp 1752 68
imp 1753 68
imp 1747 1754
imp 1755 68
= 83 411
imp 1757 68
all 1758
imp 1759 68
imp 1760 210
all 1761
all 1762
s 476
* 1764 5
s 1765
= 215 1766
imp 1767 68
all 1768
imp 1769 68
* 1 1766
+ 1771 142
= 17 1772
imp 1773 68
all 1774
imp 1775 68
imp 1776 68
imp 1770 1777
imp 1778 68
imp 1779 68
imp 1763 1780
imp 1781 68
imp 1782 68
imp 169 1783
imp 1784 68
imp 1785 68
all 1786
imp 1787 68
imp 1788 68
all 1789
imp 1790 68
= 7 292
imp 1792 68
all 1793
imp 1794 68
= 83 1136
imp 1796 68
all 1797
imp 1798 68
imp 1799 210
all 1800
all 1801
* 1499 5
s 1803
= 318 1804
imp 1805 68
all 1806
imp 1807 68
* 1 1804
+ 1809 118
= 17 1810
imp 1811 68
all 1812
imp 1813 68
imp 1814 68
imp 1808 1815
imp 1816 68
imp 1817 68
imp 1802 1818
imp 1819 68
imp 1820 68
imp 169 1821
imp 1822 68
imp 1823 68
all 1824
imp 1825 68
imp 1826 68
all 1827
imp 1828 68
s 1086
+ 1830 1
= 1831 275
imp 1832 68
all 1833
imp 1834 68
imp 1835 91
= 419 1086
imp 1837 68
all 1838
imp 1839 68
s 1454
= 425 1841
v n32
s 1843
= 83 1844
imp 1845 68
all 1846
imp 1847 68
imp 1848 210
all 1849
all 1850
s 1128
* 1852 5
s 1853
= 215 1854
imp 1855 68
all 1856
imp 1857 68
* 1 1854
+ 1859 142
= 17 1860
imp 1861 68
all 1862
imp 1863 68
imp 1864 68
imp 1858 1865
imp 1866 68
imp 1867 68
imp 1851 1868
imp 1869 68
imp 1870 68
imp 169 1871
imp 1872 68
imp 1873 68
all 1874
imp 1875 68
imp 1876 68
all 1877
imp 1878 68
imp 1879 546
imp 1880 68
imp 1881 68
imp 1842 1882
imp 1883 68
imp 1884 68
all 1885
imp 1886 68
imp 1887 68
all 1888
imp 1889 68
imp 1890 68
all 1891
imp 1892 68
imp 1893 68
all 1894
imp 1895 68
imp 1840 1896
imp 1897 68
imp 1836 1898
imp 1899 68
imp 1900 569
imp 1901 68
imp 1902 68
imp 410 1903
imp 1904 68
imp 1905 68
imp 386 1906
imp 1907 68
imp 1908 68
imp 1829 1909
imp 1910 68
imp 1911 68
all 1912
imp 1913 68
imp 1914 68
all 1915
imp 1916 68
imp 1917 68
all 1918
imp 1919 68
imp 1920 68
all 1921
imp 1922 68
imp 1923 594
imp 1924 68
imp 1925 68
imp 1076 1926
imp 1927 68
imp 1928 68
all 1929
imp 1930 68
imp 1931 68
all 1932
imp 1933 68
imp 1934 624
imp 1935 68
imp 1936 68
imp 291 1937
imp 1938 68
imp 1939 68
all 1940
imp 1941 68
imp 1942 68
all 1943
imp 1944 68
imp 1795 1945
all 1946
imp 1947 68
imp 491 1948
imp 1949 68
imp 1950 68
imp 257 1951
imp 1952 68
imp 1953 68
all 1954
imp 1955 68
imp 1956 68
all 1957
imp 1958 68
= 112 478
imp 1960 68
all 1961
imp 1962 68
+ 483 110
= 17 1964
imp 1965 68
all 1966
imp 1967 68
imp 1968 68
imp 1963 1969
imp 1970 68
imp 1272 1926
imp 1972 68
imp 1973 68
all 1974
imp 1975 68
imp 1976 68
all 1977
imp 1978 68
imp 1979 624
imp 1980 68
imp 1981 68
imp 291 1982
imp 1983 68
imp 1984 68
all 1985
imp 1986 68
imp 1987 68
all 1988
imp 1989 68
imp 1795 1990
all 1991
imp 1992 68
imp 1971 1993
imp 1994 68
imp 1995 68
imp 257 1996
imp 1997 68
imp 1998 68
all 1999
imp 2000 68
imp 2001 68
all 2002
imp 2003 68
* 1368 5
* 1368 135
+ 2005 2006
* 1368 1
* 1368 110
+ 2008 2009
* 1368 17
+ 2010 2011
= 2007 2012
imp 2013 68
imp 2004 2014
imp 2015 68
imp 2016 68
imp 1959 2017
imp 2018 68
imp 2019 68
imp 1791 2020
imp 2021 68
imp 2022 68
imp 1756 2023
imp 2024 68
imp 2025 68
imp 1741 2026
imp 2027 68
imp 2028 68
imp 1726 2029
imp 2030 68
imp 2031 68
all 2032
imp 2033 68
imp 2034 68
all 2035
imp 2036 68
imp 2037 68
all 2038
imp 2039 68
imp 2040 68
all 2041
imp 2042 68
imp 2043 68
all 2044
imp 2045 68
imp 2046 68
all 2047
imp 2048 68
imp 2049 68
all 2050
imp 2051 68
imp 2052 68
all 2053
imp 2054 68
imp 2055 68
all 2056
imp 2057 68
= 112 411
imp 2059 68
all 2060
imp 2061 68
imp 2062 973
all 2063
all 2064
all 2065
* 820 113
s 2067
= 215 2068
imp 2069 68
all 2070
imp 2071 68
* 1 2068
+ 2073 142
= 275 2074
imp 2075 68
all 2076
imp 2077 68
imp 2078 68
imp 2072 2079
imp 2080 68
* 820 118
s 2082
= 259 2083
imp 2084 68
all 2085
imp 2086 68
* 1 2083
+ 2088 135
= 125 2089
imp 2090 68
all 2091
imp 2092 68
imp 2093 68
imp 2087 2094
imp 2095 68
v n18
s 2097
= 83 2098
imp 2099 68
all 2100
imp 2101 68
imp 2102 210
all 2103
all 2104
s 1399
* 2106 5
s 2107
= 215 2108
imp 2109 68
all 2110
imp 2111 68
* 1 2108
+ 2113 142
= 17 2114
imp 2115 68
all 2116
imp 2117 68
imp 2118 68
imp 2112 2119
imp 2120 68
imp 2121 68
imp 2105 2122
imp 2123 68
imp 2124 68
imp 169 2125
imp 2126 68
imp 2127 68
all 2128
imp 2129 68
imp 2130 68
all 2131
imp 2132 68
* 1399 5
s 2134
= 259 2135
imp 2136 68
all 2137
imp 2138 68
* 1 2135
+ 2140 135
= 17 2141
imp 2142 68
all 2143
imp 2144 68
imp 2145 68
imp 2139 2146
imp 2147 68
= 7 299
imp 2149 68
all 2150
imp 2151 68
= 83 1510
imp 2153 68
all 2154
imp 2155 68
imp 2156 210
all 2157
all 2158
* 1841 5
s 2160
= 318 2161
imp 2162 68
all 2163
imp 2164 68
* 1 2161
+ 2166 118
= 17 2167
imp 2168 68
all 2169
imp 2170 68
imp 2171 68
imp 2165 2172
imp 2173 68
imp 2174 68
imp 2159 2175
imp 2176 68
imp 2177 68
imp 169 2178
imp 2179 68
imp 2180 68
all 2181
imp 2182 68
imp 2183 68
all 2184
imp 2185 68
s 430
+ 2187 1
= 2188 275
imp 2189 68
all 2190
imp 2191 68
imp 2192 91
= 419 430
imp 2194 68
all 2195
imp 2196 68
= 425 1137
v n33
s 2199
= 83 2200
imp 2201 68
all 2202
imp 2203 68
imp 2204 210
all 2205
all 2206
s 1502
* 2208 5
s 2209
= 215 2210
imp 2211 68
all 2212
imp 2213 68
* 1 2210
+ 2215 142
= 17 2216
imp 2217 68
all 2218
imp 2219 68
imp 2220 68
imp 2214 2221
imp 2222 68
imp 2223 68
imp 2207 2224
imp 2225 68
imp 2226 68
imp 169 2227
imp 2228 68
imp 2229 68
all 2230
imp 2231 68
imp 2232 68
all 2233
imp 2234 68
imp 2235 546
imp 2236 68
imp 2237 68
imp 2198 2238
imp 2239 68
imp 2240 68
all 2241
imp 2242 68
imp 2243 68
all 2244
imp 2245 68
imp 2246 68
all 2247
imp 2248 68
imp 2249 68
all 2250
imp 2251 68
imp 2197 2252
imp 2253 68
imp 2193 2254
imp 2255 68
imp 2256 569
imp 2257 68
imp 2258 68
imp 410 2259
imp 2260 68
imp 2261 68
imp 386 2262
imp 2263 68
imp 2264 68
imp 2186 2265
imp 2266 68
imp 2267 68
all 2268
imp 2269 68
imp 2270 68
all 2271
imp 2272 68
imp 2273 68
all 2274
imp 2275 68
imp 2276 68
all 2277
imp 2278 68
imp 2279 594
imp 2280 68
imp 2281 68
imp 1076 2282
imp 2283 68
imp 2284 68
all 2285
imp 2286 68
imp 2287 68
all 2288
imp 2289 68
imp 2290 624
imp 2291 68
imp 2292 68
imp 291 2293
imp 2294 68
imp 2295 68
all 2296
imp 2297 68
imp 2298 68
all 2299
imp 2300 68
imp 2152 2301
all 2302
imp 2303 68
imp 2148 2304
imp 2305 68
imp 2306 68
imp 257 2307
imp 2308 68
imp 2309 68
all 2310
imp 2311 68
imp 2312 68
all 2313
imp 2314 68
= 112 2135
imp 2316 68
all 2317
imp 2318 68
+ 2140 110
= 17 2320
imp 2321 68
all 2322
imp 2323 68
imp 2324 68
imp 2319 2325
imp 2326 68
imp 1272 2282
imp 2328 68
imp 2329 68
all 2330
imp 2331 68
imp 2332 68
all 2333
imp 2334 68
imp 2335 624
imp 2336 68
imp 2337 68
imp 291 2338
imp 2339 68
imp 2340 68
all 2341
imp 2342 68
imp 2343 68
all 2344
imp 2345 68
imp 2152 2346
all 2347
imp 2348 68
imp 2327 2349
imp 2350 68
imp 2351 68
imp 257 2352
imp 2353 68
imp 2354 68
all 2355
imp 2356 68
imp 2357 68
all 2358
imp 2359 68
* 349 135
+ 1043 2361
* 349 1
* 349 110
+ 2363 2364
* 349 17
+ 2365 2366
= 2362 2367
imp 2368 68
imp 2360 2369
imp 2370 68
imp 2371 68
imp 2315 2372
imp 2373 68
imp 2374 68
imp 2133 2375
imp 2376 68
imp 2377 68
imp 2096 2378
imp 2379 68
imp 2380 68
imp 2081 2381
imp 2382 68
imp 2383 68
imp 2066 2384
imp 2385 68
imp 2386 68
all 2387
imp 2388 68
imp 2389 68
all 2390
imp 2391 68
imp 2392 68
all 2393
imp 2394 68
imp 2395 68
all 2396
imp 2397 68
imp 2398 68
all 2399
imp 2400 68
imp 2401 68
all 2402
imp 2403 68
imp 2404 68
all 2405
imp 2406 68
imp 2407 68
all 2408
imp 2409 68
imp 2410 68
all 2411
imp 2412 68
* 317 135
s 2414
= 7 2415
imp 2416 68
all 2417
imp 2418 68
* 1 2415
+ 2420 5
= 142 2421
imp 2422 68
all 2423
imp 2424 68
imp 2425 68
imp 2419 2426
imp 2427 68
imp 2428 68
all 2429
* 82 142
s 2431
= 7 2432
imp 2433 68
all 2434
imp 2435 68
* 1 2432
+ 2437 5
= 118 2438
imp 2439 68
all 2440
imp 2441 68
imp 2442 68
imp 2436 2443
imp 2444 68
imp 2445 68
all 2446
imp 2447 68
= 125 183
imp 2449 68
all 2450
imp 2451 68
imp 2452 68
imp 181 2453
imp 2454 68
imp 2455 68
all 2456
imp 2457 68
all 2458
spec 796 110 817
spec 2459 17 2460
spec 2448 135 2461
= 112 2098
imp 2463 68
all 2464
imp 2465 68
imp 2466 973
all 2467
all 2468
all 2469
* 476 113
s 2471
= 215 2472
imp 2473 68
all 2474
imp 2475 68
* 1 2472
+ 2477 142
= 275 2478
imp 2479 68
all 2480
imp 2481 68
imp 2482 68
imp 2476 2483
imp 2484 68
* 476 118
s 2486
= 259 2487
imp 2488 68
all 2489
imp 2490 68
* 1 2487
+ 2492 135
= 125 2493
imp 2494 68
all 2495
imp 2496 68
imp 2497 68
imp 2491 2498
imp 2499 68
= 83 320
imp 2501 68
all 2502
imp 2503 68
imp 2504 210
all 2505
all 2506
* 412 5
s 2508
= 215 2509
imp 2510 68
all 2511
imp 2512 68
* 1 2509
+ 2514 142
= 17 2515
imp 2516 68
all 2517
imp 2518 68
imp 2519 68
imp 2513 2520
imp 2521 68
imp 2522 68
imp 2507 2523
imp 2524 68
imp 2525 68
imp 169 2526
imp 2527 68
imp 2528 68
all 2529
imp 2530 68
imp 2531 68
all 2532
imp 2533 68
* 411 5
s 2535
= 259 2536
imp 2537 68
all 2538
imp 2539 68
* 1 2536
+ 2541 135
= 17 2542
imp 2543 68
all 2544
imp 2545 68
imp 2546 68
imp 2540 2547
imp 2548 68
= 7 2097
imp 2550 68
all 2551
imp 2552 68
= 83 1127
imp 2554 68
all 2555
imp 2556 68
imp 2557 210
all 2558
all 2559
* 1137 5
s 2561
= 318 2562
imp 2563 68
all 2564
imp 2565 68
* 1 2562
+ 2567 118
= 17 2568
imp 2569 68
all 2570
imp 2571 68
imp 2572 68
imp 2566 2573
imp 2574 68
imp 2575 68
imp 2560 2576
imp 2577 68
imp 2578 68
imp 169 2579
imp 2580 68
imp 2581 68
all 2582
imp 2583 68
imp 2584 68
all 2585
imp 2586 68
s 1499
+ 2588 1
= 2589 275
imp 2590 68
all 2591
imp 2592 68
imp 2593 91
= 419 1499
imp 2595 68
all 2596
imp 2597 68
= 425 1511
v n34
s 2600
= 83 2601
imp 2602 68
all 2603
imp 2604 68
imp 2605 210
all 2606
all 2607
s 1844
* 2609 5
s 2610
= 215 2611
imp 2612 68
all 2613
imp 2614 68
* 1 2611
+ 2616 142
= 17 2617
imp 2618 68
all 2619
imp 2620 68
imp 2621 68
imp 2615 2622
imp 2623 68
imp 2624 68
imp 2608 2625
imp 2626 68
imp 2627 68
imp 169 2628
imp 2629 68
imp 2630 68
all 2631
imp 2632 68
imp 2633 68
all 2634
imp 2635 68
imp 2636 546
imp 2637 68
imp 2638 68
imp 2599 2639
imp 2640 68
imp 2641 68
all 2642
imp 2643 68
imp 2644 68
all 2645
imp 2646 68
imp 2647 68
all 2648
imp 2649 68
imp 2650 68
all 2651
imp 2652 68
imp 2598 2653
imp 2654 68
imp 2594 2655
imp 2656 68
imp 2657 569
imp 2658 68
imp 2659 68
imp 410 2660
imp 2661 68
imp 2662 68
imp 386 2663
imp 2664 68
imp 2665 68
imp 2587 2666
imp 2667 68
imp 2668 68
all 2669
imp 2670 68
imp 2671 68
all 2672
imp 2673 68
imp 2674 68
all 2675
imp 2676 68
imp 2677 68
all 2678
imp 2679 68
imp 2680 594
imp 2681 68
imp 2682 68
imp 1076 2683
imp 2684 68
imp 2685 68
all 2686
imp 2687 68
imp 2688 68
all 2689
imp 2690 68
imp 2691 624
imp 2692 68
imp 2693 68
imp 291 2694
imp 2695 68
imp 2696 68
all 2697
imp 2698 68
imp 2699 68
all 2700
imp 2701 68
imp 2553 2702
all 2703
imp 2704 68
imp 2549 2705
imp 2706 68
imp 2707 68
imp 257 2708
imp 2709 68
imp 2710 68
all 2711
imp 2712 68
imp 2713 68
all 2714
imp 2715 68
= 112 2536
imp 2717 68
all 2718
imp 2719 68
+ 2541 110
= 17 2721
imp 2722 68
all 2723
imp 2724 68
imp 2725 68
imp 2720 2726
imp 2727 68
imp 1272 2683
imp 2729 68
imp 2730 68
all 2731
imp 2732 68
imp 2733 68
all 2734
imp 2735 68
imp 2736 624
imp 2737 68
imp 2738 68
imp 291 2739
imp 2740 68
imp 2741 68
all 2742
imp 2743 68
imp 2744 68
all 2745
imp 2746 68
imp 2553 2747
all 2748
imp 2749 68
imp 2728 2750
imp 2751 68
imp 2752 68
imp 257 2753
imp 2754 68
imp 2755 68
all 2756
imp 2757 68
imp 2758 68
all 2759
imp 2760 68
* 820 135
+ 1435 2762
* 820 1
* 820 110
+ 2764 2765
* 820 17
+ 2766 2767
= 2763 2768
imp 2769 68
imp 2761 2770
imp 2771 68
imp 2772 68
imp 2716 2773
imp 2774 68
imp 2775 68
imp 2534 2776
imp 2777 68
imp 2778 68
imp 2500 2779
imp 2780 68
imp 2781 68
imp 2485 2782
imp 2783 68
imp 2784 68
imp 2470 2785
imp 2786 68
imp 2787 68
all 2788
imp 2789 68
imp 2790 68
all 2791
imp 2792 68
imp 2793 68
all 2794
imp 2795 68
imp 2796 68
all 2797
imp 2798 68
imp 2799 68
all 2800
imp 2801 68
imp 2802 68
all 2803
imp 2804 68
imp 2805 68
all 2806
imp 2807 68
imp 2808 68
all 2809
imp 2810 68
imp 2811 68
all 2812
imp 2813 68
s 125
* 2815 110
s 2816
= 7 2817
imp 2818 68
all 2819
imp 2820 68
* 1 2817
+ 2822 5
= 135 2823
imp 2824 68
all 2825
imp 2826 68
imp 2827 68
imp 2821 2828
imp 2829 68
imp 2830 68
all 2831
* 82 135
s 2833
= 7 2834
imp 2835 68
all 2836
imp 2837 68
* 1 2834
+ 2839 5
= 142 2840
imp 2841 68
all 2842
imp 2843 68
imp 2844 68
imp 2838 2845
imp 2846 68
imp 2847 68
all 2848
imp 2849 68
= 118 183
imp 2851 68
all 2852
imp 2853 68
imp 2854 68
imp 181 2855
imp 2856 68
imp 2857 68
all 2858
imp 2859 68
all 2860
spec 796 17 817
spec 2861 5 2862
spec 2850 142 2863
= 112 320
imp 2865 68
all 2866
imp 2867 68
imp 2868 973
all 2869
all 2870
all 2871
* 1399 113
s 2873
= 215 2874
imp 2875 68
all 2876
imp 2877 68
* 1 2874
+ 2879 142
= 275 2880
imp 2881 68
all 2882
imp 2883 68
imp 2884 68
imp 2878 2885
imp 2886 68
* 1399 118
s 2888
= 259 2889
imp 2890 68
all 2891
imp 2892 68
* 1 2889
+ 2894 135
= 125 2895
imp 2896 68
all 2897
imp 2898 68
imp 2899 68
imp 2893 2900
imp 2901 68
= 83 427
imp 2903 68
all 2904
imp 2905 68
imp 2906 210
all 2907
all 2908
s 2098
* 2910 5
s 2911
= 215 2912
imp 2913 68
all 2914
imp 2915 68
* 1 2912
+ 2917 142
= 17 2918
imp 2919 68
all 2920
imp 2921 68
imp 2922 68
imp 2916 2923
imp 2924 68
imp 2925 68
imp 2909 2926
imp 2927 68
imp 2928 68
imp 169 2929
imp 2930 68
imp 2931 68
all 2932
imp 2933 68
imp 2934 68
all 2935
imp 2936 68
* 2098 5
s 2938
= 259 2939
imp 2940 68
all 2941
imp 2942 68
* 1 2939
+ 2944 135
= 17 2945
imp 2946 68
all 2947
imp 2948 68
imp 2949 68
imp 2943 2950
imp 2951 68
= 7 319
imp 2953 68
all 2954
imp 2955 68
= 83 1501
imp 2957 68
all 2958
imp 2959 68
imp 2960 210
all 2961
all 2962
* 1511 5
s 2964
= 318 2965
imp 2966 68
all 2967
imp 2968 68
* 1 2965
+ 2970 118
= 17 2971
imp 2972 68
all 2973
imp 2974 68
imp 2975 68
imp 2969 2976
imp 2977 68
imp 2978 68
imp 2963 2979
imp 2980 68
imp 2981 68
imp 169 2982
imp 2983 68
imp 2984 68
all 2985
imp 2986 68
imp 2987 68
all 2988
imp 2989 68
s 1841
+ 2991 1
= 2992 275
imp 2993 68
all 2994
imp 2995 68
imp 2996 91
= 419 1841
imp 2998 68
all 2999
imp 3000 68
= 425 1128
v n35
s 3003
= 83 3004
imp 3005 68
all 3006
imp 3007 68
imp 3008 210
all 3009
all 3010
s 2200
* 3012 5
s 3013
= 215 3014
imp 3015 68
all 3016
imp 3017 68
* 1 3014
+ 3019 142
= 17 3020
imp 3021 68
all 3022
imp 3023 68
imp 3024 68
imp 3018 3025
imp 3026 68
imp 3027 68
imp 3011 3028
imp 3029 68
imp 3030 68
imp 169 3031
imp 3032 68
imp 3033 68
all 3034
imp 3035 68
imp 3036 68
all 3037
imp 3038 68
imp 3039 546
imp 3040 68
imp 3041 68
imp 3002 3042
imp 3043 68
imp 3044 68
all 3045
imp 3046 68
imp 3047 68
all 3048
imp 3049 68
imp 3050 68
all 3051
imp 3052 68
imp 3053 68
all 3054
imp 3055 68
imp 3001 3056
imp 3057 68
imp 2997 3058
imp 3059 68
imp 3060 569
imp 3061 68
imp 3062 68
imp 410 3063
imp 3064 68
imp 3065 68
imp 386 3066
imp 3067 68
imp 3068 68
imp 2990 3069
imp 3070 68
imp 3071 68
all 3072
imp 3073 68
imp 3074 68
all 3075
imp 3076 68
imp 3077 68
all 3078
imp 3079 68
imp 3080 68
all 3081
imp 3082 68
imp 3083 594
imp 3084 68
imp 3085 68
imp 1076 3086
imp 3087 68
imp 3088 68
all 3089
imp 3090 68
imp 3091 68
all 3092
imp 3093 68
imp 3094 624
imp 3095 68
imp 3096 68
imp 291 3097
imp 3098 68
imp 3099 68
all 3100
imp 3101 68
imp 3102 68
all 3103
imp 3104 68
imp 2956 3105
all 3106
imp 3107 68
imp 2952 3108
imp 3109 68
imp 3110 68
imp 257 3111
imp 3112 68
imp 3113 68
all 3114
imp 3115 68
imp 3116 68
all 3117
imp 3118 68
= 112 2939
imp 3120 68
all 3121
imp 3122 68
+ 2944 110
= 17 3124
imp 3125 68
all 3126
imp 3127 68
imp 3128 68
imp 3123 3129
imp 3130 68
imp 1272 3086
imp 3132 68
imp 3133 68
all 3134
imp 3135 68
imp 3136 68
all 3137
imp 3138 68
imp 3139 624
imp 3140 68
imp 3141 68
imp 291 3142
imp 3143 68
imp 3144 68
all 3145
imp 3146 68
imp 3147 68
all 3148
imp 3149 68
imp 2956 3150
all 3151
imp 3152 68
imp 3131 3153
imp 3154 68
imp 3155 68
imp 257 3156
imp 3157 68
imp 3158 68
all 3159
imp 3160 68
imp 3161 68
all 3162
imp 3163 68
* 476 135
+ 477 3165
* 476 1
* 476 110
+ 3167 3168
* 476 17
+ 3169 3170
= 3166 3171
imp 3172 68
imp 3164 3173
imp 3174 68
imp 3175 68
imp 3119 3176
imp 3177 68
imp 3178 68
imp 2937 3179
imp 3180 68
imp 3181 68
imp 2902 3182
imp 3183 68
imp 3184 68
imp 2887 3185
imp 3186 68
imp 3187 68
imp 2872 3188
imp 3189 68
imp 3190 68
all 3191
imp 3192 68
imp 3193 68
all 3194
imp 3195 68
imp 3196 68
all 3197
imp 3198 68
imp 3199 68
all 3200
imp 3201 68
imp 3202 68
all 3203
imp 3204 68
imp 3205 68
all 3206
imp 3207 68
imp 3208 68
all 3209
imp 3210 68
imp 3211 68
all 3212
imp 3213 68
imp 3214 68
all 3215
imp 3216 68
= 83 820
imp 3218 68
all 3219
imp 3220 68
imp 3221 210
all 3222
all 3223
s 1368
* 3225 5
s 3226
= 215 3227
imp 3228 68
all 3229
imp 3230 68
* 1 3227
+ 3232 142
= 17 3233
imp 3234 68
all 3235
imp 3236 68
imp 3237 68
imp 3231 3238
imp 3239 68
imp 3240 68
imp 3224 3241
imp 3242 68
imp 3243 68
imp 169 3244
imp 3245 68
imp 3246 68
all 3247
imp 3248 68
imp 3249 68
all 3250
imp 3251 68
s 2005
= 259 3253
imp 3254 68
all 3255
imp 3256 68
* 1 3253
+ 3258 135
= 17 3259
imp 3260 68
all 3261
imp 3262 68
imp 3263 68
imp 3257 3264
imp 3265 68
= 7 348
imp 3267 68
all 3268
imp 3269 68
= 83 429
imp 3271 68
all 3272
imp 3273 68
imp 3274 210
all 3275
all 3276
* 439 5
s 3278
= 318 3279
imp 3280 68
all 3281
imp 3282 68
* 1 3279
+ 3284 118
= 17 3285
imp 3286 68
all 3287
imp 3288 68
imp 3289 68
imp 3283 3290
imp 3291 68
imp 3292 68
imp 3277 3293
imp 3294 68
imp 3295 68
imp 169 3296
imp 3297 68
imp 3298 68
all 3299
imp 3300 68
imp 3301 68
all 3302
imp 3303 68
s 309
s 3305
+ 3306 1
= 3307 275
imp 3308 68
all 3309
imp 3310 68
imp 3311 91
= 419 3305
imp 3313 68
all 3314
imp 3315 68
= 425 1086
= 83 1511
imp 3318 68
all 3319
imp 3320 68
imp 3321 210
all 3322
all 3323
* 2991 5
s 3325
= 215 3326
imp 3327 68
all 3328
imp 3329 68
* 1 3326
+ 3331 142
= 17 3332
imp 3333 68
all 3334
imp 3335 68
imp 3336 68
imp 3330 3337
imp 3338 68
imp 3339 68
imp 3324 3340
imp 3341 68
imp 3342 68
imp 169 3343
imp 3344 68
imp 3345 68
all 3346
imp 3347 68
imp 3348 68
all 3349
imp 3350 68
imp 3351 546
imp 3352 68
imp 3353 68
imp 3317 3354
imp 3355 68
imp 3356 68
all 3357
imp 3358 68
imp 3359 68
all 3360
imp 3361 68
imp 3362 68
all 3363
imp 3364 68
imp 3365 68
all 3366
imp 3367 68
imp 3316 3368
imp 3369 68
imp 3312 3370
imp 3371 68
imp 3372 569
imp 3373 68
imp 3374 68
imp 410 3375
imp 3376 68
imp 3377 68
imp 386 3378
imp 3379 68
imp 3380 68
imp 3304 3381
imp 3382 68
imp 3383 68
all 3384
imp 3385 68
imp 3386 68
all 3387
imp 3388 68
imp 3389 68
all 3390
imp 3391 68
imp 3392 68
all 3393
imp 3394 68
imp 3395 594
imp 3396 68
imp 3397 68
imp 1076 3398
imp 3399 68
imp 3400 68
all 3401
imp 3402 68
imp 3403 68
all 3404
imp 3405 68
imp 3406 624
imp 3407 68
imp 3408 68
imp 291 3409
imp 3410 68
imp 3411 68
all 3412
imp 3413 68
imp 3414 68
all 3415
imp 3416 68
imp 3270 3417
all 3418
imp 3419 68
imp 3266 3420
imp 3421 68
imp 3422 68
imp 257 3423
imp 3424 68
imp 3425 68
all 3426
imp 3427 68
imp 3428 68
all 3429
imp 3430 68
= 112 3253
imp 3432 68
all 3433
imp 3434 68
+ 3258 110
= 17 3436
imp 3437 68
all 3438
imp 3439 68
imp 3440 68
imp 3435 3441
imp 3442 68
imp 1272 3398
imp 3444 68
imp 3445 68
all 3446
imp 3447 68
imp 3448 68
all 3449
imp 3450 68
imp 3451 624
imp 3452 68
imp 3453 68
imp 291 3454
imp 3455 68
imp 3456 68
all 3457
imp 3458 68
imp 3459 68
all 3460
imp 3461 68
imp 3270 3462
all 3463
imp 3464 68
imp 3443 3465
imp 3466 68
imp 3467 68
imp 257 3468
imp 3469 68
imp 3470 68
all 3471
imp 3472 68
imp 3473 68
all 3474
imp 3475 68
imp 3476 714
imp 3477 68
imp 3478 68
imp 3431 3479
imp 3480 68
imp 3481 68
imp 3252 3482
imp 3483 68
imp 3484 68
all 3485
imp 3486 68
imp 3487 68
all 3488
imp 3489 68
imp 3490 68
all 3491
imp 3492 68
imp 3493 68
imp 152 3494
imp 3495 68
= 112 427
imp 3497 68
all 3498
imp 3499 68
imp 3500 973
all 3501
all 3502
all 3503
* 411 113
s 3505
= 215 3506
imp 3507 68
all 3508
imp 3509 68
* 1 3506
+ 3511 142
= 275 3512
imp 3513 68
all 3514
imp 3515 68
imp 3516 68
imp 3510 3517
imp 3518 68
* 411 118
s 3520
= 259 3521
imp 3522 68
all 3523
imp 3524 68
* 1 3521
+ 3526 135
= 125 3527
imp 3528 68
all 3529
imp 3530 68
imp 3531 68
imp 3525 3532
imp 3533 68
= 83 3305
imp 3535 68
all 3536
imp 3537 68
imp 3538 210
all 3539
all 3540
s 320
* 3542 5
s 3543
= 215 3544
imp 3545 68
all 3546
imp 3547 68
* 1 3544
+ 3549 142
= 17 3550
imp 3551 68
all 3552
imp 3553 68
imp 3554 68
imp 3548 3555
imp 3556 68
imp 3557 68
imp 3541 3558
imp 3559 68
imp 3560 68
imp 169 3561
imp 3562 68
imp 3563 68
all 3564
imp 3565 68
imp 3566 68
all 3567
imp 3568 68
= 259 322
imp 3570 68
all 3571
imp 3572 68
+ 327 135
= 17 3574
imp 3575 68
all 3576
imp 3577 68
imp 3578 68
imp 3573 3579
imp 3580 68
= 7 426
imp 3582 68
all 3583
imp 3584 68
= 83 1843
imp 3586 68
all 3587
imp 3588 68
imp 3589 210
all 3590
all 3591
* 1128 5
s 3593
= 318 3594
imp 3595 68
all 3596
imp 3597 68
* 1 3594
+ 3599 118
= 17 3600
imp 3601 68
all 3602
imp 3603 68
imp 3604 68
imp 3598 3605
imp 3606 68
imp 3607 68
imp 3592 3608
imp 3609 68
imp 3610 68
imp 169 3611
imp 3612 68
imp 3613 68
all 3614
imp 3615 68
imp 3616 68
all 3617
imp 3618 68
+ 1138 1
= 3620 275
imp 3621 68
all 3622
imp 3623 68
imp 3624 91
= 419 1137
imp 3626 68
all 3627
imp 3628 68
= 425 1502
v n36
s 3631
= 83 3632
imp 3633 68
all 3634
imp 3635 68
imp 3636 210
all 3637
all 3638
s 2601
* 3640 5
s 3641
= 215 3642
imp 3643 68
all 3644
imp 3645 68
* 1 3642
+ 3647 142
= 17 3648
imp 3649 68
all 3650
imp 3651 68
imp 3652 68
imp 3646 3653
imp 3654 68
imp 3655 68
imp 3639 3656
imp 3657 68
imp 3658 68
imp 169 3659
imp 3660 68
imp 3661 68
all 3662
imp 3663 68
imp 3664 68
all 3665
imp 3666 68
imp 3667 546
imp 3668 68
imp 3669 68
imp 3630 3670
imp 3671 68
imp 3672 68
all 3673
imp 3674 68
imp 3675 68
all 3676
imp 3677 68
imp 3678 68
all 3679
imp 3680 68
imp 3681 68
all 3682
imp 3683 68
imp 3629 3684
imp 3685 68
imp 3625 3686
imp 3687 68
imp 3688 569
imp 3689 68
imp 3690 68
imp 410 3691
imp 3692 68
imp 3693 68
imp 386 3694
imp 3695 68
imp 3696 68
imp 3619 3697
imp 3698 68
imp 3699 68
all 3700
imp 3701 68
imp 3702 68
all 3703
imp 3704 68
imp 3705 68
all 3706
imp 3707 68
imp 3708 68
all 3709
imp 3710 68
imp 3711 594
imp 3712 68
imp 3713 68
imp 1076 3714
imp 3715 68
imp 3716 68
all 3717
imp 3718 68
imp 3719 68
all 3720
imp 3721 68
imp 3722 624
imp 3723 68
imp 3724 68
imp 291 3725
imp 3726 68
imp 3727 68
all 3728
imp 3729 68
imp 3730 68
all 3731
imp 3732 68
imp 3585 3733
all 3734
imp 3735 68
imp 3581 3736
imp 3737 68
imp 3738 68
imp 257 3739
imp 3740 68
imp 3741 68
all 3742
imp 3743 68
imp 3744 68
all 3745
imp 3746 68
= 112 322
imp 3748 68
all 3749
imp 3750 68
+ 327 110
= 17 3752
imp 3753 68
all 3754
imp 3755 68
imp 3756 68
imp 3751 3757
imp 3758 68
imp 1272 3714
imp 3760 68
imp 3761 68
all 3762
imp 3763 68
imp 3764 68
all 3765
imp 3766 68
imp 3767 624
imp 3768 68
imp 3769 68
imp 291 3770
imp 3771 68
imp 3772 68
all 3773
imp 3774 68
imp 3775 68
all 3776
imp 3777 68
imp 3585 3778
all 3779
imp 3780 68
imp 3759 3781
imp 3782 68
imp 3783 68
imp 257 3784
imp 3785 68
imp 3786 68
all 3787
imp 3788 68
imp 3789 68
all 3790
imp 3791 68
* 1399 135
+ 2134 3793
* 1399 1
* 1399 110
+ 3795 3796
* 1399 17
+ 3797 3798
= 3794 3799
imp 3800 68
imp 3792 3801
imp 3802 68
imp 3803 68
imp 3747 3804
imp 3805 68
imp 3806 68
imp 3569 3807
imp 3808 68
imp 3809 68
imp 3534 3810
imp 3811 68
imp 3812 68
imp 3519 3813
imp 3814 68
imp 3815 68
imp 3504 3816
imp 3817 68
imp 3818 68
all 3819
imp 3820 68
imp 3821 68
all 3822
imp 3823 68
imp 3824 68
all 3825
imp 3826 68
imp 3827 68
all 3828
imp 3829 68
imp 3830 68
all 3831
imp 3832 68
imp 3833 68
all 3834
imp 3835 68
imp 3836 68
all 3837
imp 3838 68
imp 3839 68
all 3840
imp 3841 68
imp 3842 68
all 3843
imp 3844 68
= 112 3305
imp 3846 68
all 3847
imp 3848 68
imp 3849 973
all 3850
all 3851
all 3852
* 2098 113
s 3854
= 215 3855
imp 3856 68
all 3857
imp 3858 68
* 1 3855
+ 3860 142
= 275 3861
imp 3862 68
all 3863
imp 3864 68
imp 3865 68
imp 3859 3866
imp 3867 68
* 2098 118
s 3869
= 259 3870
imp 3871 68
all 3872
imp 3873 68
* 1 3870
+ 3875 135
= 125 3876
imp 3877 68
all 3878
imp 3879 68
imp 3880 68
imp 3874 3881
imp 3882 68
= 83 1114
imp 3884 68
all 3885
imp 3886 68
imp 3887 210
all 3888
all 3889
s 427
* 3891 5
s 3892
= 215 3893
imp 3894 68
all 3895
imp 3896 68
* 1 3893
+ 3898 142
= 17 3899
imp 3900 68
all 3901
imp 3902 68
imp 3903 68
imp 3897 3904
imp 3905 68
imp 3906 68
imp 3890 3907
imp 3908 68
imp 3909 68
imp 169 3910
imp 3911 68
imp 3912 68
all 3913
imp 3914 68
imp 3915 68
all 3916
imp 3917 68
* 427 5
s 3919
= 259 3920
imp 3921 68
all 3922
imp 3923 68
* 1 3920
+ 3925 135
= 17 3926
imp 3927 68
all 3928
imp 3929 68
imp 3930 68
imp 3924 3931
imp 3932 68
= 7 309
imp 3934 68
all 3935
imp 3936 68
= 83 2199
imp 3938 68
all 3939
imp 3940 68
imp 3941 210
all 3942
all 3943
* 1502 5
s 3945
= 318 3946
imp 3947 68
all 3948
imp 3949 68
* 1 3946
+ 3951 118
= 17 3952
imp 3953 68
all 3954
imp 3955 68
imp 3956 68
imp 3950 3957
imp 3958 68
imp 3959 68
imp 3944 3960
imp 3961 68
imp 3962 68
imp 169 3963
imp 3964 68
imp 3965 68
all 3966
imp 3967 68
imp 3968 68
all 3969
imp 3970 68
+ 1512 1
= 3972 275
imp 3973 68
all 3974
imp 3975 68
imp 3976 91
= 419 1511
imp 3978 68
all 3979
imp 3980 68
= 425 1844
v n37
s 3983
= 83 3984
imp 3985 68
all 3986
imp 3987 68
imp 3988 210
all 3989
all 3990
s 3004
* 3992 5
s 3993
= 215 3994
imp 3995 68
all 3996
imp 3997 68
* 1 3994
+ 3999 142
= 17 4000
imp 4001 68
all 4002
imp 4003 68
imp 4004 68
imp 3998 4005
imp 4006 68
imp 4007 68
imp 3991 4008
imp 4009 68
imp 4010 68
imp 169 4011
imp 4012 68
imp 4013 68
all 4014
imp 4015 68
imp 4016 68
all 4017
imp 4018 68
imp 4019 546
imp 4020 68
imp 4021 68
imp 3982 4022
imp 4023 68
imp 4024 68
all 4025
imp 4026 68
imp 4027 68
all 4028
imp 4029 68
imp 4030 68
all 4031
imp 4032 68
imp 4033 68
all 4034
imp 4035 68
imp 3981 4036
imp 4037 68
imp 3977 4038
imp 4039 68
imp 4040 569
imp 4041 68
imp 4042 68
imp 410 4043
imp 4044 68
imp 4045 68
imp 386 4046
imp 4047 68
imp 4048 68
imp 3971 4049
imp 4050 68
imp 4051 68
all 4052
imp 4053 68
imp 4054 68
all 4055
imp 4056 68
imp 4057 68
all 4058
imp 4059 68
imp 4060 68
all 4061
imp 4062 68
imp 4063 594
imp 4064 68
imp 4065 68
imp 1076 4066
imp 4067 68
imp 4068 68
all 4069
imp 4070 68
imp 4071 68
all 4072
imp 4073 68
imp 4074 624
imp 4075 68
imp 4076 68
imp 291 4077
imp 4078 68
imp 4079 68
all 4080
imp 4081 68
imp 4082 68
all 4083
imp 4084 68
imp 3937 4085
all 4086
imp 4087 68
imp 3933 4088
imp 4089 68
imp 4090 68
imp 257 4091
imp 4092 68
imp 4093 68
all 4094
imp 4095 68
imp 4096 68
all 4097
imp 4098 68
= 112 3920
imp 4100 68
all 4101
imp 4102 68
+ 3925 110
= 17 4104
imp 4105 68
all 4106
imp 4107 68
imp 4108 68
imp 4103 4109
imp 4110 68
imp 1272 4066
imp 4112 68
imp 4113 68
all 4114
imp 4115 68
imp 4116 68
all 4117
imp 4118 68
imp 4119 624
imp 4120 68
imp 4121 68
imp 291 4122
imp 4123 68
imp 4124 68
all 4125
imp 4126 68
imp 4127 68
all 4128
imp 4129 68
imp 3937 4130
all 4131
imp 4132 68
imp 4111 4133
imp 4134 68
imp 4135 68
imp 257 4136
imp 4137 68
imp 4138 68
all 4139
imp 4140 68
imp 4141 68
all 4142
imp 4143 68
* 411 135
+ 2535 4145
* 411 1
* 411 110
+ 4147 4148
* 411 17
+ 4149 4150
= 4146 4151
imp 4152 68
imp 4144 4153
imp 4154 68
imp 4155 68
imp 4099 4156
imp 4157 68
imp 4158 68
imp 3918 4159
imp 4160 68
imp 4161 68
imp 3883 4162
imp 4163 68
imp 4164 68
imp 3868 4165
imp 4166 68
imp 4167 68
imp 3853 4168
imp 4169 68
imp 4170 68
all 4171
imp 4172 68
imp 4173 68
all 4174
imp 4175 68
imp 4176 68
all 4177
imp 4178 68
imp 4179 68
all 4180
imp 4181 68
imp 4182 68
all 4183
imp 4184 68
imp 4185 68
all 4186
imp 4187 68
imp 4188 68
all 4189
imp 4190 68
imp 4191 68
all 4192
imp 4193 68
imp 4194 68
all 4195
imp 4196 68
= 112 1114
imp 4198 68
all 4199
imp 4200 68
imp 4201 973
all 4202
all 4203
all 4204
* 320 113
s 4206
= 215 4207
imp 4208 68
all 4209
imp 4210 68
* 1 4207
+ 4212 142
= 275 4213
imp 4214 68
all 4215
imp 4216 68
imp 4217 68
imp 4211 4218
imp 4219 68
* 320 118
s 4221
= 259 4222
imp 4223 68
all 4224
imp 4225 68
* 1 4222
+ 4227 135
= 125 4228
imp 4229 68
all 4230
imp 4231 68
imp 4232 68
imp 4226 4233
imp 4234 68
= 83 439
imp 4236 68
all 4237
imp 4238 68
imp 4239 210
all 4240
all 4241
* 3306 5
s 4243
= 215 4244
imp 4245 68
all 4246
imp 4247 68
* 1 4244
+ 4249 142
= 17 4250
imp 4251 68
all 4252
imp 4253 68
imp 4254 68
imp 4248 4255
imp 4256 68
imp 4257 68
imp 4242 4258
imp 4259 68
imp 4260 68
imp 169 4261
imp 4262 68
imp 4263 68
all 4264
imp 4265 68
imp 4266 68
all 4267
imp 4268 68
* 3305 5
s 4270
= 259 4271
imp 4272 68
all 4273
imp 4274 68
* 1 4271
+ 4276 135
= 17 4277
imp 4278 68
all 4279
imp 4280 68
imp 4281 68
imp 4275 4282
imp 4283 68
= 7 861
imp 4285 68
all 4286
imp 4287 68
= 83 2600
imp 4289 68
all 4290
imp 4291 68
imp 4292 210
all 4293
all 4294
* 1844 5
s 4296
= 318 4297
imp 4298 68
all 4299
imp 4300 68
* 1 4297
+ 4302 118
= 17 4303
imp 4304 68
all 4305
imp 4306 68
imp 4307 68
imp 4301 4308
imp 4309 68
imp 4310 68
imp 4295 4311
imp 4312 68
imp 4313 68
imp 169 4314
imp 4315 68
imp 4316 68
all 4317
imp 4318 68
imp 4319 68
all 4320
imp 4321 68
+ 1852 1
= 4323 275
imp 4324 68
all 4325
imp 4326 68
imp 4327 91
= 419 1128
imp 4329 68
all 4330
imp 4331 68
= 425 2200
v n38
s 4334
= 83 4335
imp 4336 68
all 4337
imp 4338 68
imp 4339 210
all 4340
all 4341
s 3632
* 4343 5
s 4344
= 215 4345
imp 4346 68
all 4347
imp 4348 68
* 1 4345
+ 4350 142
= 17 4351
imp 4352 68
all 4353
imp 4354 68
imp 4355 68
imp 4349 4356
imp 4357 68
imp 4358 68
imp 4342 4359
imp 4360 68
imp 4361 68
imp 169 4362
imp 4363 68
imp 4364 68
all 4365
imp 4366 68
imp 4367 68
all 4368
imp 4369 68
imp 4370 546
imp 4371 68
imp 4372 68
imp 4333 4373
imp 4374 68
imp 4375 68
all 4376
imp 4377 68
imp 4378 68
all 4379
imp 4380 68
imp 4381 68
all 4382
imp 4383 68
imp 4384 68
all 4385
imp 4386 68
imp 4332 4387
imp 4388 68
imp 4328 4389
imp 4390 68
imp 4391 569
imp 4392 68
imp 4393 68
imp 410 4394
imp 4395 68
imp 4396 68
imp 386 4397
imp 4398 68
imp 4399 68
imp 4322 4400
imp 4401 68
imp 4402 68
all 4403
imp 4404 68
imp 4405 68
all 4406
imp 4407 68
imp 4408 68
all 4409
imp 4410 68
imp 4411 68
all 4412
imp 4413 68
imp 4414 594
imp 4415 68
imp 4416 68
imp 1076 4417
imp 4418 68
imp 4419 68
all 4420
imp 4421 68
imp 4422 68
all 4423
imp 4424 68
imp 4425 624
imp 4426 68
imp 4427 68
imp 291 4428
imp 4429 68
imp 4430 68
all 4431
imp 4432 68
imp 4433 68
all 4434
imp 4435 68
imp 4288 4436
all 4437
imp 4438 68
imp 4284 4439
imp 4440 68
imp 4441 68
imp 257 4442
imp 4443 68
imp 4444 68
all 4445
imp 4446 68
imp 4447 68
all 4448
imp 4449 68
= 112 4271
imp 4451 68
all 4452
imp 4453 68
+ 4276 110
= 17 4455
imp 4456 68
all 4457
imp 4458 68
imp 4459 68
imp 4454 4460
imp 4461 68
imp 1272 4417
imp 4463 68
imp 4464 68
all 4465
imp 4466 68
imp 4467 68
all 4468
imp 4469 68
imp 4470 624
imp 4471 68
imp 4472 68
imp 291 4473
imp 4474 68
imp 4475 68
all 4476
imp 4477 68
imp 4478 68
all 4479
imp 4480 68
imp 4288 4481
all 4482
imp 4483 68
imp 4462 4484
imp 4485 68
imp 4486 68
imp 257 4487
imp 4488 68
imp 4489 68
all 4490
imp 4491 68
imp 4492 68
all 4493
imp 4494 68
* 2098 135
+ 2938 4496
* 2098 1
* 2098 110
+ 4498 4499
* 2098 17
+ 4500 4501
= 4497 4502
imp 4503 68
imp 4495 4504
imp 4505 68
imp 4506 68
imp 4450 4507
imp 4508 68
imp 4509 68
imp 4269 4510
imp 4511 68
imp 4512 68
imp 4235 4513
imp 4514 68
imp 4515 68
imp 4220 4516
imp 4517 68
imp 4518 68
imp 4205 4519
imp 4520 68
imp 4521 68
all 4522
imp 4523 68
imp 4524 68
all 4525
imp 4526 68
imp 4527 68
all 4528
imp 4529 68
imp 4530 68
all 4531
imp 4532 68
imp 4533 68
all 4534
imp 4535 68
imp 4536 68
all 4537
imp 4538 68
imp 4539 68
all 4540
imp 4541 68
imp 4542 68
all 4543
imp 4544 68
imp 4545 68
all 4546
imp 4547 68
= 426 832
imp 4549 68
all 4550
imp 4551 68
imp 4552 68
imp 830 4553
imp 4554 68
= 1127 863
imp 4556 68
all 4557
imp 4558 68
imp 4559 68
imp 860 4560
imp 4561 68
imp 4562 597
imp 4563 68
imp 4564 68
all 4565
imp 4566 68
imp 4567 68
all 4568
imp 4569 68
imp 4570 624
imp 4571 68
imp 4572 68
imp 291 4573
imp 4574 68
imp 4575 68
all 4576
imp 4577 68
imp 4578 68
all 4579
imp 4580 68
imp 279 4581
all 4582
imp 4583 68
imp 274 4584
imp 4585 68
imp 4586 68
imp 257 4587
imp 4588 68
imp 4589 68
all 4590
imp 4591 68
imp 4592 68
all 4593
imp 4594 68
imp 4595 954
imp 4596 68
imp 4597 68
imp 244 4598
imp 4599 68
imp 4600 68
all 4601
imp 4602 68
imp 4603 68
all 4604
imp 4605 68
imp 4606 68
all 4607
imp 4608 68
imp 4609 68
imp 152 4610
imp 4611 68
imp 854 4612
imp 4555 4613
imp 3849 4614
all 4615
all 4616
all 4617
= 299 3861
imp 4619 68
all 4620
imp 4621 68
imp 4622 68
imp 3859 4623
imp 4624 68
= 1085 1069
imp 4626 68
all 4627
imp 4628 68
imp 4629 68
imp 1067 4630
imp 4631 68
imp 4632 4066
imp 4633 68
imp 4634 68
all 4635
imp 4636 68
imp 4637 68
all 4638
imp 4639 68
imp 4640 624
imp 4641 68
imp 4642 68
imp 291 4643
imp 4644 68
imp 4645 68
all 4646
imp 4647 68
imp 4648 68
all 4649
imp 4650 68
imp 3937 4651
all 4652
imp 4653 68
imp 3933 4654
imp 4655 68
imp 4656 68
imp 257 4657
imp 4658 68
imp 4659 68
all 4660
imp 4661 68
imp 4662 68
all 4663
imp 4664 68
imp 4665 4156
imp 4666 68
imp 4667 68
imp 3918 4668
imp 4669 68
imp 4670 68
imp 3883 4671
imp 4672 68
imp 4673 68
imp 4625 4674
imp 4675 68
imp 4676 68
imp 4618 4677
imp 4678 68
imp 4679 68
all 4680
imp 4681 68
imp 4682 68
all 4683
imp 4684 68
imp 4685 68
all 4686
imp 4687 68
imp 4688 68
all 4689
imp 4690 68
imp 4691 68
all 4692
imp 4693 68
imp 4694 68
all 4695
imp 4696 68
imp 4697 68
all 4698
imp 4699 68
imp 4700 68
all 4701
imp 4702 68
spec 4546 113 817
* 111 2097
s 4705
= 83 4706
imp 4707 68
all 4708
imp 4709 68
* 1 4706
+ 4711 17
= 319 4712
imp 4713 68
all 4714
imp 4715 68
imp 4716 68
imp 4710 4717
imp 4718 68
* 214 1136
s 4720
= 83 4721
imp 4722 68
all 4723
imp 4724 68
* 1 4721
+ 4726 17
= 1510 4727
imp 4728 68
all 4729
imp 4730 68
imp 4731 68
imp 4725 4732
imp 4733 68
imp 4734 597
imp 4735 68
imp 4736 68
all 4737
imp 4738 68
imp 4739 68
all 4740
imp 4741 68
imp 4742 624
imp 4743 68
imp 4744 68
imp 291 4745
imp 4746 68
imp 4747 68
all 4748
imp 4749 68
imp 4750 68
all 4751
imp 4752 68
imp 279 4753
all 4754
imp 4755 68
imp 274 4756
imp 4757 68
imp 4758 68
imp 257 4759
imp 4760 68
imp 4761 68
all 4762
imp 4763 68
imp 4764 68
all 4765
imp 4766 68
imp 4767 954
imp 4768 68
imp 4769 68
imp 244 4770
imp 4771 68
imp 4772 68
all 4773
imp 4774 68
imp 4775 68
all 4776
imp 4777 68
imp 4778 68
all 4779
imp 4780 68
imp 4781 68
imp 152 4782
imp 4783 68
imp 854 4784
imp 4719 4785
imp 3500 4786
all 4787
all 4788
all 4789
* 411 475
s 4791
= 215 4792
imp 4793 68
all 4794
imp 4795 68
* 1 4792
+ 4797 142
= 292 4798
imp 4799 68
all 4800
imp 4801 68
imp 4802 68
imp 4796 4803
imp 4804 68
* 214 861
s 4806
= 83 4807
imp 4808 68
all 4809
imp 4810 68
* 1 4807
+ 4812 17
= 438 4813
imp 4814 68
all 4815
imp 4816 68
imp 4817 68
imp 4811 4818
imp 4819 68
imp 4820 3714
imp 4821 68
imp 4822 68
all 4823
imp 4824 68
imp 4825 68
all 4826
imp 4827 68
imp 4828 624
imp 4829 68
imp 4830 68
imp 291 4831
imp 4832 68
imp 4833 68
all 4834
imp 4835 68
imp 4836 68
all 4837
imp 4838 68
imp 3585 4839
all 4840
imp 4841 68
imp 3581 4842
imp 4843 68
imp 4844 68
imp 257 4845
imp 4846 68
imp 4847 68
all 4848
imp 4849 68
imp 4850 68
all 4851
imp 4852 68
imp 4853 3804
imp 4854 68
imp 4855 68
imp 3569 4856
imp 4857 68
imp 4858 68
imp 3534 4859
imp 4860 68
imp 4861 68
imp 4805 4862
imp 4863 68
imp 4864 68
imp 4790 4865
imp 4866 68
imp 4867 68
all 4868
imp 4869 68
imp 4870 68
all 4871
imp 4872 68
imp 4873 68
all 4874
imp 4875 68
imp 4876 68
all 4877
imp 4878 68
imp 4879 68
all 4880
imp 4881 68
imp 4882 68
all 4883
imp 4884 68
imp 4885 68
all 4886
imp 4887 68
spec 4701 125 817
* 111 299
s 4890
= 83 4891
imp 4892 68
all 4893
imp 4894 68
* 1 4891
+ 4896 17
= 2097 4897
imp 4898 68
all 4899
imp 4900 68
imp 4901 68
imp 4895 4902
imp 4903 68
= 292 847
imp 4905 68
all 4906
imp 4907 68
imp 4908 68
imp 845 4909
imp 4910 68
* 214 1454
s 4912
= 83 4913
imp 4914 68
all 4915
imp 4916 68
* 1 4913
+ 4918 17
= 1136 4919
imp 4920 68
all 4921
imp 4922 68
imp 4923 68
imp 4917 4924
imp 4925 68
imp 4926 597
imp 4927 68
imp 4928 68
all 4929
imp 4930 68
imp 4931 68
all 4932
imp 4933 68
imp 4934 624
imp 4935 68
imp 4936 68
imp 291 4937
imp 4938 68
imp 4939 68
all 4940
imp 4941 68
imp 4942 68
all 4943
imp 4944 68
imp 279 4945
all 4946
imp 4947 68
imp 274 4948
imp 4949 68
imp 4950 68
imp 257 4951
imp 4952 68
imp 4953 68
all 4954
imp 4955 68
imp 4956 68
all 4957
imp 4958 68
= 1077 911
imp 4960 68
all 4961
imp 4962 68
imp 4963 68
imp 909 4964
imp 4965 68
imp 4966 597
imp 4967 68
imp 4968 68
all 4969
imp 4970 68
imp 4971 68
all 4972
imp 4973 68
imp 4974 624
imp 4975 68
imp 4976 68
imp 291 4977
imp 4978 68
imp 4979 68
all 4980
imp 4981 68
imp 4982 68
all 4983
imp 4984 68
imp 279 4985
all 4986
imp 4987 68
imp 661 4988
imp 4989 68
imp 4990 68
imp 257 4991
imp 4992 68
imp 4993 68
all 4994
imp 4995 68
imp 4996 68
all 4997
imp 4998 68
imp 4999 714
imp 5000 68
imp 5001 68
imp 4959 5002
imp 5003 68
imp 5004 68
imp 244 5005
imp 5006 68
imp 5007 68
all 5008
imp 5009 68
imp 5010 68
all 5011
imp 5012 68
imp 5013 68
all 5014
imp 5015 68
imp 5016 68
imp 152 5017
imp 5018 68
imp 4911 5019
imp 4904 5020
imp 2868 5021
all 5022
all 5023
all 5024
* 1399 662
s 5026
= 215 5027
imp 5028 68
all 5029
imp 5030 68
* 1 5027
+ 5032 142
= 475 5033
imp 5034 68
all 5035
imp 5036 68
imp 5037 68
imp 5031 5038
imp 5039 68
= 348 2895
imp 5041 68
all 5042
imp 5043 68
imp 5044 68
imp 2893 5045
imp 5046 68
imp 870 3086
imp 5048 68
imp 5049 68
all 5050
imp 5051 68
imp 5052 68
all 5053
imp 5054 68
imp 5055 624
imp 5056 68
imp 5057 68
imp 291 5058
imp 5059 68
imp 5060 68
all 5061
imp 5062 68
imp 5063 68
all 5064
imp 5065 68
imp 2956 5066
all 5067
imp 5068 68
imp 2952 5069
imp 5070 68
imp 5071 68
imp 257 5072
imp 5073 68
imp 5074 68
all 5075
imp 5076 68
imp 5077 68
all 5078
imp 5079 68
= 426 1265
imp 5081 68
all 5082
imp 5083 68
imp 5084 68
imp 1263 5085
imp 5086 68
imp 5087 3086
imp 5088 68
imp 5089 68
all 5090
imp 5091 68
imp 5092 68
all 5093
imp 5094 68
imp 5095 624
imp 5096 68
imp 5097 68
imp 291 5098
imp 5099 68
imp 5100 68
all 5101
imp 5102 68
imp 5103 68
all 5104
imp 5105 68
imp 2956 5106
all 5107
imp 5108 68
imp 3131 5109
imp 5110 68
imp 5111 68
imp 257 5112
imp 5113 68
imp 5114 68
all 5115
imp 5116 68
imp 5117 68
all 5118
imp 5119 68
imp 5120 3173
imp 5121 68
imp 5122 68
imp 5080 5123
imp 5124 68
imp 5125 68
imp 2937 5126
imp 5127 68
imp 5128 68
imp 5047 5129
imp 5130 68
imp 5131 68
imp 5040 5132
imp 5133 68
imp 5134 68
imp 5025 5135
imp 5136 68
imp 5137 68
all 5138
imp 5139 68
imp 5140 68
all 5141
imp 5142 68
imp 5143 68
all 5144
imp 5145 68
imp 5146 68
all 5147
imp 5148 68
imp 5149 68
all 5150
imp 5151 68
imp 5152 68
all 5153
imp 5154 68
spec 4886 118 817
* 111 292
s 5157
= 83 5158
imp 5159 68
all 5160
imp 5161 68
* 1 5158
+ 5163 17
= 299 5164
imp 5165 68
all 5166
imp 5167 68
imp 5168 68
imp 5162 5169
imp 5170 68
* 111 662
s 5172
= 7 5173
imp 5174 68
all 5175
imp 5176 68
* 1 5173
+ 5178 5
= 475 5179
imp 5180 68
all 5181
imp 5182 68
imp 5183 68
imp 5177 5184
imp 5185 68
* 214 1077
s 5187
= 83 5188
imp 5189 68
all 5190
imp 5191 68
* 1 5188
+ 5193 17
= 1454 5194
imp 5195 68
all 5196
imp 5197 68
imp 5198 68
imp 5192 5199
imp 5200 68
imp 5201 597
imp 5202 68
imp 5203 68
all 5204
imp 5205 68
imp 5206 68
all 5207
imp 5208 68
imp 5209 624
imp 5210 68
imp 5211 68
imp 291 5212
imp 5213 68
imp 5214 68
all 5215
imp 5216 68
imp 5217 68
all 5218
imp 5219 68
imp 279 5220
all 5221
imp 5222 68
imp 274 5223
imp 5224 68
imp 5225 68
imp 257 5226
imp 5227 68
imp 5228 68
all 5229
imp 5230 68
imp 5231 68
all 5232
imp 5233 68
* 214 1085
s 5235
= 83 5236
imp 5237 68
all 5238
imp 5239 68
* 1 5236
+ 5241 17
= 429 5242
imp 5243 68
all 5244
imp 5245 68
imp 5246 68
imp 5240 5247
imp 5248 68
imp 5249 597
imp 5250 68
imp 5251 68
all 5252
imp 5253 68
imp 5254 68
all 5255
imp 5256 68
imp 5257 624
imp 5258 68
imp 5259 68
imp 291 5260
imp 5261 68
imp 5262 68
all 5263
imp 5264 68
imp 5265 68
all 5266
imp 5267 68
imp 279 5268
all 5269
imp 5270 68
imp 661 5271
imp 5272 68
imp 5273 68
imp 257 5274
imp 5275 68
imp 5276 68
all 5277
imp 5278 68
imp 5279 68
all 5280
imp 5281 68
imp 5282 714
imp 5283 68
imp 5284 68
imp 5234 5285
imp 5286 68
imp 5287 68
imp 244 5288
imp 5289 68
imp 5290 68
all 5291
imp 5292 68
imp 5293 68
all 5294
imp 5295 68
imp 5296 68
all 5297
imp 5298 68
imp 5299 68
imp 152 5300
imp 5301 68
imp 5186 5302
imp 5171 5303
imp 2466 5304
all 5305
all 5306
all 5307
* 476 348
s 5309
= 215 5310
imp 5311 68
all 5312
imp 5313 68
* 1 5310
+ 5315 142
= 662 5316
imp 5317 68
all 5318
imp 5319 68
imp 5320 68
imp 5314 5321
imp 5322 68
* 476 357
s 5324
= 259 5325
imp 5326 68
all 5327
imp 5328 68
* 1 5325
+ 5330 135
= 424 5331
imp 5332 68
all 5333
imp 5334 68
imp 5335 68
imp 5329 5336
imp 5337 68
* 214 426
s 5339
= 83 5340
imp 5341 68
all 5342
imp 5343 68
* 1 5340
+ 5345 17
= 309 5346
imp 5347 68
all 5348
imp 5349 68
imp 5350 68
imp 5344 5351
imp 5352 68
imp 5353 2683
imp 5354 68
imp 5355 68
all 5356
imp 5357 68
imp 5358 68
all 5359
imp 5360 68
imp 5361 624
imp 5362 68
imp 5363 68
imp 291 5364
imp 5365 68
imp 5366 68
all 5367
imp 5368 68
imp 5369 68
all 5370
imp 5371 68
imp 2553 5372
all 5373
imp 5374 68
imp 2549 5375
imp 5376 68
imp 5377 68
imp 257 5378
imp 5379 68
imp 5380 68
all 5381
imp 5382 68
imp 5383 68
all 5384
imp 5385 68
* 214 2097
s 5387
= 83 5388
imp 5389 68
all 5390
imp 5391 68
* 1 5388
+ 5393 17
= 319 5394
imp 5395 68
all 5396
imp 5397 68
imp 5398 68
imp 5392 5399
imp 5400 68
imp 5401 2683
imp 5402 68
imp 5403 68
all 5404
imp 5405 68
imp 5406 68
all 5407
imp 5408 68
imp 5409 624
imp 5410 68
imp 5411 68
imp 291 5412
imp 5413 68
imp 5414 68
all 5415
imp 5416 68
imp 5417 68
all 5418
imp 5419 68
imp 2553 5420
all 5421
imp 5422 68
imp 2728 5423
imp 5424 68
imp 5425 68
imp 257 5426
imp 5427 68
imp 5428 68
all 5429
imp 5430 68
imp 5431 68
all 5432
imp 5433 68
imp 5434 2770
imp 5435 68
imp 5436 68
imp 5386 5437
imp 5438 68
imp 5439 68
imp 2534 5440
imp 5441 68
imp 5442 68
imp 5338 5443
imp 5444 68
imp 5445 68
imp 5323 5446
imp 5447 68
imp 5448 68
imp 5308 5449
imp 5450 68
imp 5451 68
all 5452
imp 5453 68
imp 5454 68
all 5455
imp 5456 68
imp 5457 68
all 5458
imp 5459 68
imp 5460 68
all 5461
imp 5462 68
imp 5463 68
all 5464
imp 5465 68
spec 5153 142 817
* 111 475
s 5468
= 83 5469
imp 5470 68
all 5471
imp 5472 68
* 1 5469
+ 5474 17
= 292 5475
imp 5476 68
all 5477
imp 5478 68
imp 5479 68
imp 5473 5480
imp 5481 68
* 111 348
s 5483
= 7 5484
imp 5485 68
all 5486
imp 5487 68
* 1 5484
+ 5489 5
= 662 5490
imp 5491 68
all 5492
imp 5493 68
imp 5494 68
imp 5488 5495
imp 5496 68
* 214 429
s 5498
= 83 5499
imp 5500 68
all 5501
imp 5502 68
* 1 5499
+ 5504 17
= 1077 5505
imp 5506 68
all 5507
imp 5508 68
imp 5509 68
imp 5503 5510
imp 5511 68
imp 5512 597
imp 5513 68
imp 5514 68
all 5515
imp 5516 68
imp 5517 68
all 5518
imp 5519 68
imp 5520 624
imp 5521 68
imp 5522 68
imp 291 5523
imp 5524 68
imp 5525 68
all 5526
imp 5527 68
imp 5528 68
all 5529
imp 5530 68
imp 279 5531
all 5532
imp 5533 68
imp 274 5534
imp 5535 68
imp 5536 68
imp 257 5537
imp 5538 68
imp 5539 68
all 5540
imp 5541 68
imp 5542 68
all 5543
imp 5544 68
* 214 438
s 5546
= 83 5547
imp 5548 68
all 5549
imp 5550 68
* 1 5547
+ 5552 17
= 1085 5553
imp 5554 68
all 5555
imp 5556 68
imp 5557 68
imp 5551 5558
imp 5559 68
imp 5560 597
imp 5561 68
imp 5562 68
all 5563
imp 5564 68
imp 5565 68
all 5566
imp 5567 68
imp 5568 624
imp 5569 68
imp 5570 68
imp 291 5571
imp 5572 68
imp 5573 68
all 5574
imp 5575 68
imp 5576 68
all 5577
imp 5578 68
imp 279 5579
all 5580
imp 5581 68
imp 661 5582
imp 5583 68
imp 5584 68
imp 257 5585
imp 5586 68
imp 5587 68
all 5588
imp 5589 68
imp 5590 68
all 5591
imp 5592 68
imp 5593 714
imp 5594 68
imp 5595 68
imp 5545 5596
imp 5597 68
imp 5598 68
imp 244 5599
imp 5600 68
imp 5601 68
all 5602
imp 5603 68
imp 5604 68
all 5605
imp 5606 68
imp 5607 68
all 5608
imp 5609 68
imp 5610 68
imp 152 5611
imp 5612 68
imp 5497 5613
imp 5482 5614
imp 2062 5615
all 5616
all 5617
all 5618
s 275
+ 5620 1
* 820 424
s 5622
= 5621 5623
imp 5624 68
all 5625
imp 5626 68
* 1 5623
+ 5628 275
= 348 5629
imp 5630 68
all 5631
imp 5632 68
imp 5633 68
imp 5627 5634
imp 5635 68
* 820 170
s 5637
= 259 5638
imp 5639 68
all 5640
imp 5641 68
* 1 5638
+ 5643 135
= 357 5644
imp 5645 68
all 5646
imp 5647 68
imp 5648 68
imp 5642 5649
imp 5650 68
imp 918 2282
imp 5652 68
imp 5653 68
all 5654
imp 5655 68
imp 5656 68
all 5657
imp 5658 68
imp 5659 624
imp 5660 68
imp 5661 68
imp 291 5662
imp 5663 68
imp 5664 68
all 5665
imp 5666 68
imp 5667 68
all 5668
imp 5669 68
imp 2152 5670
all 5671
imp 5672 68
imp 2148 5673
imp 5674 68
imp 5675 68
imp 257 5676
imp 5677 68
imp 5678 68
all 5679
imp 5680 68
imp 5681 68
all 5682
imp 5683 68
* 214 299
s 5685
= 83 5686
imp 5687 68
all 5688
imp 5689 68
* 1 5686
+ 5691 17
= 2097 5692
imp 5693 68
all 5694
imp 5695 68
imp 5696 68
imp 5690 5697
imp 5698 68
imp 5699 2282
imp 5700 68
imp 5701 68
all 5702
imp 5703 68
imp 5704 68
all 5705
imp 5706 68
imp 5707 624
imp 5708 68
imp 5709 68
imp 291 5710
imp 5711 68
imp 5712 68
all 5713
imp 5714 68
imp 5715 68
all 5716
imp 5717 68
imp 2152 5718
all 5719
imp 5720 68
imp 2327 5721
imp 5722 68
imp 5723 68
imp 257 5724
imp 5725 68
imp 5726 68
all 5727
imp 5728 68
imp 5729 68
all 5730
imp 5731 68
+ 1043 1727
= 5733 2367
imp 5734 68
imp 5732 5735
imp 5736 68
imp 5737 68
imp 5684 5738
imp 5739 68
imp 5740 68
imp 2133 5741
imp 5742 68
imp 5743 68
imp 5651 5744
imp 5745 68
imp 5746 68
imp 5636 5747
imp 5748 68
imp 5749 68
imp 5619 5750
imp 5751 68
imp 5752 68
all 5753
imp 5754 68
imp 5755 68
all 5756
imp 5757 68
imp 5758 68
all 5759
imp 5760 68
imp 5761 68
all 5762
imp 5763 68
spec 5464 135 817
= 83 5173
imp 5766 68
all 5767
imp 5768 68
+ 5178 17
= 475 5770
imp 5771 68
all 5772
imp 5773 68
imp 5774 68
imp 5769 5775
imp 5776 68
* 111 424
s 5778
= 7 5779
imp 5780 68
all 5781
imp 5782 68
* 1 5779
+ 5784 5
= 348 5785
imp 5786 68
all 5787
imp 5788 68
imp 5789 68
imp 5783 5790
imp 5791 68
imp 274 5271
imp 5793 68
imp 5794 68
imp 257 5795
imp 5796 68
imp 5797 68
all 5798
imp 5799 68
imp 5800 68
all 5801
imp 5802 68
imp 4820 597
imp 5804 68
imp 5805 68
all 5806
imp 5807 68
imp 5808 68
all 5809
imp 5810 68
imp 5811 624
imp 5812 68
imp 5813 68
imp 291 5814
imp 5815 68
imp 5816 68
all 5817
imp 5818 68
imp 5819 68
all 5820
imp 5821 68
imp 279 5822
all 5823
imp 5824 68
imp 661 5825
imp 5826 68
imp 5827 68
imp 257 5828
imp 5829 68
imp 5830 68
all 5831
imp 5832 68
imp 5833 68
all 5834
imp 5835 68
imp 5836 714
imp 5837 68
imp 5838 68
imp 5803 5839
imp 5840 68
imp 5841 68
imp 244 5842
imp 5843 68
imp 5844 68
all 5845
imp 5846 68
imp 5847 68
all 5848
imp 5849 68
imp 5850 68
all 5851
imp 5852 68
imp 5853 68
imp 152 5854
imp 5855 68
imp 5792 5856
imp 5777 5857
imp 1722 5858
all 5859
all 5860
all 5861
+ 216 1
* 349 357
s 5864
= 5863 5865
imp 5866 68
all 5867
imp 5868 68
* 1 5865
+ 5870 113
= 424 5871
imp 5872 68
all 5873
imp 5874 68
imp 5875 68
imp 5869 5876
imp 5877 68
+ 2815 1
* 349 275
s 5880
= 5879 5881
imp 5882 68
all 5883
imp 5884 68
* 1 5881
+ 5886 125
= 170 5887
imp 5888 68
all 5889
imp 5890 68
imp 5891 68
imp 5885 5892
imp 5893 68
imp 5401 1926
imp 5895 68
imp 5896 68
all 5897
imp 5898 68
imp 5899 68
all 5900
imp 5901 68
imp 5902 624
imp 5903 68
imp 5904 68
imp 291 5905
imp 5906 68
imp 5907 68
all 5908
imp 5909 68
imp 5910 68
all 5911
imp 5912 68
imp 1795 5913
all 5914
imp 5915 68
imp 491 5916
imp 5917 68
imp 5918 68
imp 257 5919
imp 5920 68
imp 5921 68
all 5922
imp 5923 68
imp 5924 68
all 5925
imp 5926 68
imp 308 1926
imp 5928 68
imp 5929 68
all 5930
imp 5931 68
imp 5932 68
all 5933
imp 5934 68
imp 5935 624
imp 5936 68
imp 5937 68
imp 291 5938
imp 5939 68
imp 5940 68
all 5941
imp 5942 68
imp 5943 68
all 5944
imp 5945 68
imp 1795 5946
all 5947
imp 5948 68
imp 1971 5949
imp 5950 68
imp 5951 68
imp 257 5952
imp 5953 68
imp 5954 68
all 5955
imp 5956 68
imp 5957 68
all 5958
imp 5959 68
* 1368 125
+ 2005 5961
+ 2008 1384
+ 5963 2011
= 5962 5964
imp 5965 68
imp 5960 5966
imp 5967 68
imp 5968 68
imp 5927 5969
imp 5970 68
imp 5971 68
imp 1791 5972
imp 5973 68
imp 5974 68
imp 5894 5975
imp 5976 68
imp 5977 68
imp 5878 5978
imp 5979 68
imp 5980 68
imp 5862 5981
imp 5982 68
imp 5983 68
all 5984
imp 5985 68
imp 5986 68
all 5987
imp 5988 68
imp 5989 68
all 5990
imp 5991 68
spec 5762 110 817
= 83 5484
imp 5994 68
all 5995
imp 5996 68
+ 5489 17
= 662 5998
imp 5999 68
all 6000
imp 6001 68
imp 6002 68
imp 5997 6003
imp 6004 68
= 7 826
imp 6006 68
all 6007
imp 6008 68
+ 831 5
= 424 6010
imp 6011 68
all 6012
imp 6013 68
imp 6014 68
imp 6009 6015
imp 6016 68
imp 274 5582
imp 6018 68
imp 6019 68
imp 257 6020
imp 6021 68
imp 6022 68
all 6023
imp 6024 68
imp 6025 68
all 6026
imp 6027 68
imp 661 892
imp 6029 68
imp 6030 68
imp 257 6031
imp 6032 68
imp 6033 68
all 6034
imp 6035 68
imp 6036 68
all 6037
imp 6038 68
imp 6039 714
imp 6040 68
imp 6041 68
imp 6028 6042
imp 6043 68
imp 6044 68
imp 244 6045
imp 6046 68
imp 6047 68
all 6048
imp 6049 68
imp 6050 68
all 6051
imp 6052 68
imp 6053 68
all 6054
imp 6055 68
imp 6056 68
imp 152 6057
imp 6058 68
imp 6017 6059
imp 6005 6060
imp 1363 6061
all 6062
all 6063
all 6064
* 1368 170
s 6066
= 5879 6067
imp 6068 68
all 6069
imp 6070 68
* 1 6067
+ 6072 125
= 357 6073
imp 6074 68
all 6075
imp 6076 68
imp 6077 68
imp 6071 6078
imp 6079 68
= 318 1370
imp 6081 68
all 6082
imp 6083 68
+ 1375 118
= 275 6085
imp 6086 68
all 6087
imp 6088 68
imp 6089 68
imp 6084 6090
imp 6091 68
= 5879 1409
imp 6093 68
all 6094
imp 6095 68
+ 1414 125
= 17 6097
imp 6098 68
all 6099
imp 6100 68
imp 6101 68
imp 6096 6102
imp 6103 68
imp 6104 68
imp 1406 6105
imp 6106 68
imp 6107 68
imp 169 6108
imp 6109 68
imp 6110 68
all 6111
imp 6112 68
imp 6113 68
all 6114
imp 6115 68
imp 5699 1586
imp 6117 68
imp 6118 68
all 6119
imp 6120 68
imp 6121 68
all 6122
imp 6123 68
imp 6124 624
imp 6125 68
imp 6126 68
imp 291 6127
imp 6128 68
imp 6129 68
all 6130
imp 6131 68
imp 6132 68
all 6133
imp 6134 68
imp 1453 6135
all 6136
imp 6137 68
imp 1449 6138
imp 6139 68
imp 6140 68
imp 257 6141
imp 6142 68
imp 6143 68
all 6144
imp 6145 68
imp 6146 68
all 6147
imp 6148 68
imp 1631 1608
imp 6150 68
imp 6151 68
imp 257 6152
imp 6153 68
imp 6154 68
all 6155
imp 6156 68
imp 6157 68
all 6158
imp 6159 68
+ 1665 993
* 358 142
+ 1668 6162
+ 6163 1666
= 6161 6164
imp 6165 68
imp 6160 6166
imp 6167 68
imp 6168 68
imp 6149 6169
imp 6170 68
imp 6171 68
imp 6116 6172
imp 6173 68
imp 6174 68
imp 6092 6175
imp 6176 68
imp 6177 68
imp 6080 6178
imp 6179 68
imp 6180 68
imp 6065 6181
imp 6182 68
imp 6183 68
all 6184
imp 6185 68
imp 6186 68
all 6187
imp 6188 68
spec 5990 17 817
= 83 5779
imp 6191 68
all 6192
imp 6193 68
+ 5784 17
= 348 6195
imp 6196 68
all 6197
imp 6198 68
imp 6199 68
imp 6194 6200
imp 6201 68
* 111 170
s 6203
= 7 6204
imp 6205 68
all 6206
imp 6207 68
* 1 6204
+ 6209 5
= 357 6210
imp 6211 68
all 6212
imp 6213 68
imp 6214 68
imp 6208 6215
imp 6216 68
imp 274 5825
imp 6218 68
imp 6219 68
imp 257 6220
imp 6221 68
imp 6222 68
all 6223
imp 6224 68
imp 6225 68
all 6226
imp 6227 68
imp 5353 597
imp 6229 68
imp 6230 68
all 6231
imp 6232 68
imp 6233 68
all 6234
imp 6235 68
imp 6236 624
imp 6237 68
imp 6238 68
imp 291 6239
imp 6240 68
imp 6241 68
all 6242
imp 6243 68
imp 6244 68
all 6245
imp 6246 68
imp 279 6247
all 6248
imp 6249 68
imp 661 6250
imp 6251 68
imp 6252 68
imp 257 6253
imp 6254 68
imp 6255 68
all 6256
imp 6257 68
imp 6258 68
all 6259
imp 6260 68
imp 6261 714
imp 6262 68
imp 6263 68
imp 6228 6264
imp 6265 68
imp 6266 68
imp 244 6267
imp 6268 68
imp 6269 68
all 6270
imp 6271 68
imp 6272 68
all 6273
imp 6274 68
imp 6275 68
all 6276
imp 6277 68
imp 6278 68
imp 152 6279
imp 6280 68
imp 6217 6281
imp 6202 6282
imp 824 6283
all 6284
all 6285
all 6286
* 358 275
s 6288
= 318 6289
imp 6290 68
all 6291
imp 6292 68
* 1 6289
+ 6294 118
= 170 6295
imp 6296 68
all 6297
imp 6298 68
imp 6299 68
imp 6293 6300
imp 6301 68
* 358 125
s 6303
= 215 6304
imp 6305 68
all 6306
imp 6307 68
* 1 6304
+ 6309 142
= 113 6310
imp 6311 68
all 6312
imp 6313 68
imp 6314 68
imp 6308 6315
imp 6316 68
= 318 1017
imp 6318 68
all 6319
imp 6320 68
+ 1022 118
= 17 6322
imp 6323 68
all 6324
imp 6325 68
imp 6326 68
imp 6321 6327
imp 6328 68
imp 6329 68
imp 1014 6330
imp 6331 68
imp 6332 68
imp 169 6333
imp 6334 68
imp 6335 68
all 6336
imp 6337 68
imp 6338 68
all 6339
imp 6340 68
= 215 1044
imp 6342 68
all 6343
imp 6344 68
+ 1049 142
= 17 6346
imp 6347 68
all 6348
imp 6349 68
imp 6350 68
imp 6345 6351
imp 6352 68
imp 308 1212
imp 6354 68
imp 6355 68
all 6356
imp 6357 68
imp 6358 68
all 6359
imp 6360 68
imp 6361 624
imp 6362 68
imp 6363 68
imp 291 6364
imp 6365 68
imp 6366 68
all 6367
imp 6368 68
imp 6369 68
all 6370
imp 6371 68
imp 1061 6372
all 6373
imp 6374 68
imp 6353 6375
imp 6376 68
imp 6377 68
imp 257 6378
imp 6379 68
imp 6380 68
all 6381
imp 6382 68
imp 6383 68
all 6384
imp 6385 68
imp 677 1212
imp 6387 68
imp 6388 68
all 6389
imp 6390 68
imp 6391 68
all 6392
imp 6393 68
imp 6394 624
imp 6395 68
imp 6396 68
imp 291 6397
imp 6398 68
imp 6399 68
all 6400
imp 6401 68
imp 6402 68
all 6403
imp 6404 68
imp 1061 6405
all 6406
imp 6407 68
imp 1257 6408
imp 6409 68
imp 6410 68
imp 257 6411
imp 6412 68
imp 6413 68
all 6414
imp 6415 68
imp 6416 68
all 6417
imp 6418 68
* 171 142
+ 1312 6420
+ 1309 1307
+ 6422 1310
= 6421 6423
imp 6424 68
imp 6419 6425
imp 6426 68
imp 6427 68
imp 6386 6428
imp 6429 68
imp 6430 68
imp 6341 6431
imp 6432 68
imp 6433 68
imp 6317 6434
imp 6435 68
imp 6436 68
imp 6302 6437
imp 6438 68
imp 6439 68
imp 6287 6440
imp 6441 68
imp 6442 68
all 6443
imp 6444 68
spec 6187 5 817
= 112 349
imp 6447 68
all 6448
imp 6449 68
imp 6450 973
all 6451
all 6452
all 6453
* 171 113
s 6455
= 215 6456
imp 6457 68
all 6458
imp 6459 68
* 1 6456
+ 6461 142
= 275 6462
imp 6463 68
all 6464
imp 6465 68
imp 6466 68
imp 6460 6467
imp 6468 68
* 171 118
s 6470
= 259 6471
imp 6472 68
all 6473
imp 6474 68
* 1 6471
+ 6476 135
= 125 6477
imp 6478 68
all 6479
imp 6480 68
imp 6481 68
imp 6475 6482
imp 6483 68
* 5620 5
* 5620 135
+ 6485 6486
* 5620 1
* 5620 110
+ 6488 6489
* 5620 17
+ 6490 6491
= 6487 6492
imp 6493 68
imp 3476 6494
imp 6495 68
imp 6496 68
imp 3431 6497
imp 6498 68
imp 6499 68
imp 3252 6500
imp 6501 68
imp 6502 68
imp 6484 6503
imp 6504 68
imp 6505 68
imp 6469 6506
imp 6507 68
imp 6508 68
imp 6454 6509
imp 6510 68
spec 6443 1 817
mp 6454 817 817
mp 6469 817 817
mp 6484 817 817
mp 3252 817 817
mp 3431 817 817
mp 3476 817 817
= 6421 1
* 5620 711
+ 142 17
* 171 6521
= 6522 1
* 5620 712
+ 110 5
+ 135 6525
* 171 6526
= 6527 1
* 1 275
* 17 275
* 110 275
+ 110 6531
+ 6530 6532
+ 17 6533
+ 6529 6534
+ 1 6535
+ 1308 1310
= 1 6537
= 6537 1
+ 6529 6532
+ 1 6540
+ 17 6530
+ 6541 6542
* 5 170
* 135 170
+ 135 6545
+ 6544 6546
+ 5 6547
* 110 170
+ 110 6549
+ 6548 6550
= 6551 1
+ 6540 6542
+ 1 6553
+ 6547 6550
+ 5 6555
= 6556 8
= 6555 1
+ 6532 6542
+ 6529 6559
+ 6546 6550
+ 6544 6561
+ 6544 1
= 6562 6563
= 6561 1
+ 6530 6531
+ 17 6566
+ 110 6567
+ 6549 6545
+ 110 6569
+ 135 6570
= 6571 1
+ 110 6566
+ 17 6573
+ 135 6569
+ 110 6575
+ 110 1
= 6576 6577
+ 6549 1
+ 135 6579
+ 135 1
+ 6549 6581
= 6580 6582
+ 142 8
+ 142 1
+ 5 6585
= 6584 6586
all 6587
spec 34 110 817
spec 6588 6530 6589
spec 6583 6531 6590
refl 6574
law 6592
subst 6578 6573 6533 6591 6593
+ 135 6577
+ 110 6581
= 6595 6596
spec 6588 17 6589
spec 6597 6566 6598
subst 6572 6574 6534 6594 6599
+ 6531 6542
+ 110 6601
+ 6545 6550
+ 135 6603
= 6604 6581
= 6603 1
+ 6531 6530
+ 17 6607
+ 6545 6549
+ 110 6609
= 6610 6577
+ 6545 1
+ 1 6545
= 6612 6613
spec 15 6531 817
spec 6614 6530 6615
refl 6608
law 6617
subst 6611 6607 6566 6616 6618
+ 6545 6577
+ 110 6612
= 6620 6621
* 142 357
+ 6623 8
+ 6623 1
+ 5 6625
= 6624 6626
all 6627
spec 34 6531 817
spec 6628 17 6629
spec 6622 6530 6630
subst 6606 6608 6567 6619 6631
refl 6602
law 6633
subst 6605 6601 6567 6632 6634
+ 6546 1
+ 135 6612
= 6636 6637
+ 142 5
+ 6639 1
= 6640 6584
all 6641
spec 23 110 817
spec 6642 6531 6643
spec 6638 6542 6644
subst 6565 6602 6568 6635 6645
subst 6565 6568 6534 6600 6646
refl 6560
law 6648
subst 6564 6559 6534 6647 6649
+ 6547 1
+ 6544 6636
= 6651 6652
* 17 357
+ 6654 5
+ 6655 1
+ 6654 8
= 6656 6657
all 6658
spec 23 6529 817
spec 6659 6532 6660
spec 6653 6542 6661
subst 6558 6560 6535 6650 6662
refl 6554
law 6664
subst 6557 6553 6535 6663 6665
+ 6548 1
+ 5 6651
= 6667 6668
spec 23 1 817
spec 22 6540 6670
spec 6669 6542 6671
subst 6552 6554 6536 6666 6672
+ 6541 6491
+ 6548 1310
= 6675 6667
= 1310 1
+ 39 275
* 6678 17
+ 39 170
* 6680 110
= 6681 1
* 39 17
* 275 17
+ 6683 6684
* 39 110
* 170 110
+ 6686 6687
= 6688 1
+ 17 6684
+ 110 6687
= 6691 6577
* 170 1
* 1 170
= 6693 6694
spec 51 275 817
spec 6695 17 6696
refl 6690
law 6698
subst 6692 6684 6530 6697 6699
+ 1 6687
= 6688 6701
spec 41 17 817
refl 6685
law 6704
subst 6702 6683 17 6703 6705
subst 6689 6690 6542 6700 6706
* 6680 1
+ 40 6693
= 6708 6709
+ 39 5
* 6711 1
+ 40 44
= 6712 6713
all 6714
spec 65 39 817
spec 6715 275 6716
spec 6710 17 6717
subst 6682 6685 6542 6707 6718
* 1 110
= 1310 6720
= 171 1
+ 275 39
+ 170 1
+ 1 170
= 6724 6725
spec 15 275 817
spec 6726 39 6727
+ 170 39
= 1 6729
= 6729 1
+ 275 0
s 6732
+ 170 0
s 6734
= 6735 93
add0 275
law 6737
refl 6733
law 6739
subst 6736 6732 275 6738 6740
addS 275 0
law 6742
subst 6731 6733 5620 6741 6743
refl 6723
law 6745
subst 6730 6723 5620 6744 6746
subst 6722 6723 6678 6728 6747
refl 6491
law 6749
subst 6721 5620 6678 6748 6750
subst 6677 6679 6542 6719 6751
refl 6674
law 6753
subst 6676 6491 6542 6752 6754
+ 1 1310
= 6537 6756
= 1308 1
+ 1 6529
+ 6759 6532
+ 5 6544
+ 6761 1
+ 5 6563
= 6762 6763
spec 22 6529 6670
spec 6764 6532 6765
+ 6759 6489
+ 6761 1307
= 6768 6762
= 1307 1
* 6678 110
* 6680 135
= 6772 1
* 275 110
+ 6686 6774
* 39 135
* 170 135
+ 6776 6777
= 6778 1
+ 110 6774
+ 135 6777
= 6781 6581
spec 6695 110 6696
refl 6780
law 6784
subst 6782 6774 6531 6783 6785
+ 1 6777
= 6778 6787
spec 41 110 817
refl 6775
law 6790
subst 6788 6686 110 6789 6791
subst 6779 6780 6532 6786 6792
spec 6710 110 6717
subst 6773 6775 6532 6793 6794
* 1 135
= 1307 6796
refl 6489
law 6798
subst 6797 5620 6678 6748 6799
subst 6770 6771 6532 6795 6800
refl 6767
law 6802
subst 6769 6489 6532 6801 6803
+ 1 1307
= 1308 6805
= 1306 1
* 6678 1
* 6680 5
= 6809 1
* 275 1
+ 40 6811
* 170 5
+ 155 6813
= 6814 1
+ 1 6811
+ 5 6813
= 6817 8
spec 6695 1 6696
refl 6816
law 6820
subst 6818 6811 6529 6819 6821
+ 1 6813
= 6814 6823
spec 41 1 817
refl 6812
law 6826
subst 6824 40 1 6825 6827
subst 6815 6816 6759 6822 6828
spec 6710 1 6717
subst 6810 6812 6759 6829 6830
= 1306 49
refl 6488
law 6833
subst 6832 5620 6678 6748 6834
subst 6807 6808 6759 6831 6835
refl 6490
law 6837
subst 6806 6488 6759 6836 6838
subst 6758 6767 6760 6804 6839
subst 6758 6760 6541 6766 6840
refl 6492
law 6842
subst 6757 6490 6541 6841 6843
subst 6539 6674 6543 6755 6844
subst 6539 6543 6536 6673 6845
subst 6538 6492 6536 6846 6843
+ 17 110
+ 1 6848
* 6678 6849
+ 110 135
+ 5 6851
* 6680 6852
= 6853 1
+ 6529 6566
+ 6849 6855
+ 6544 6569
+ 6852 6857
= 6858 1
+ 6848 6855
+ 1 6860
+ 6851 6857
+ 5 6862
= 6863 8
= 6862 1
+ 6529 6533
+ 17 6866
+ 110 6563
+ 6544 6577
= 6868 6869
+ 135 8
+ 5 6581
= 6871 6872
all 6873
spec 34 17 817
spec 6874 6529 6875
spec 6870 6533 6876
+ 110 6855
+ 17 6878
+ 135 6857
+ 110 6880
= 6881 6577
= 6880 1
+ 6529 6573
+ 6544 6575
= 6885 6563
refl 6884
law 6887
subst 6886 6573 6533 6591 6888
+ 135 6563
+ 6544 6581
= 6890 6891
spec 6588 6529 6589
spec 6892 6566 6893
subst 6883 6884 6866 6889 6894
refl 6879
law 6896
subst 6882 6878 6866 6895 6897
+ 6851 1
= 6899 6596
+ 711 1
= 6901 6871
all 6902
spec 23 17 817
spec 6903 110 6904
spec 6900 6855 6905
subst 6865 6879 6867 6898 6906
subst 6865 6867 6535 6877 6907
refl 6861
law 6909
subst 6864 6860 6535 6908 6910
+ 6852 1
+ 5 6899
= 6912 6913
spec 22 6848 6670
spec 6914 6855 6915
subst 6859 6861 6536 6911 6916
* 39 6849
* 275 6849
+ 6918 6919
* 39 6852
* 170 6852
+ 6921 6922
= 6923 1
+ 6849 6919
+ 6852 6922
= 6926 6912
= 6922 1
* 275 6848
+ 6811 6929
* 170 6851
+ 6813 6931
= 6932 1
+ 6529 6929
+ 6544 6931
= 6935 6563
= 6931 1
+ 6684 6774
+ 6687 6777
= 6939 1
+ 6530 6774
+ 6549 6777
= 6942 6579
refl 6941
law 6944
subst 6943 6774 6531 6783 6945
= 6939 6787
refl 6938
law 6948
subst 6947 6684 6530 6697 6949
subst 6940 6941 6566 6946 6950
* 170 6577
+ 6687 6693
= 6952 6953
* 357 8
* 357 5
* 357 1
+ 6956 6957
= 6955 6958
all 6959
spec 59 275 817
spec 6960 17 6961
spec 6954 110 6962
subst 6937 6938 6566 6951 6963
refl 6934
law 6965
subst 6936 6929 6566 6964 6966
+ 1 6931
= 6932 6968
refl 6930
law 6970
subst 6969 6811 6529 6819 6971
subst 6933 6934 6855 6967 6972
* 170 8
+ 6813 6693
= 6974 6975
spec 6960 1 6961
spec 6976 6848 6977
subst 6928 6930 6855 6973 6978
refl 6925
law 6980
subst 6927 6919 6855 6979 6981
+ 1 6922
= 6923 6983
= 6921 1
* 39 6848
+ 40 6986
* 39 6851
+ 155 6988
= 6989 1
+ 1 6986
+ 5 6988
= 6992 8
= 6988 1
+ 6683 6686
+ 6686 6776
= 6996 1
+ 17 6686
+ 110 6776
= 6999 6577
refl 6998
law 7001
subst 7000 6686 110 6789 7002
+ 1 6776
= 6996 7004
refl 6995
law 7006
subst 7005 6683 17 6703 7007
subst 6997 6998 6848 7003 7008
* 39 6577
+ 6686 40
= 7010 7011
* 39 8
+ 155 40
= 7013 7014
all 7015
spec 59 39 817
spec 7016 17 7017
spec 7012 110 7018
subst 6994 6995 6848 7009 7019
refl 6991
law 7021
subst 6993 6986 6848 7020 7022
+ 1 6988
= 6989 7024
refl 6987
law 7026
subst 7025 40 1 6825 7027
subst 6990 6991 6849 7023 7028
spec 7016 1 7017
spec 7015 6848 7030
subst 6985 6987 6849 7029 7031
refl 6920
law 7033
subst 6984 6918 6849 7032 7034
subst 6924 6925 6856 6982 7035
spec 6710 6849 6717
subst 6854 6920 6856 7036 7037
subst 6854 6856 6536 6917 7038
* 6678 712
* 6680 6526
= 7041 6708
= 6526 1
+ 1 17
+ 110 7044
+ 5 110
+ 135 7046
= 7047 1
+ 110 17
+ 1 7049
+ 135 110
+ 5 7051
= 7052 8
+ 1 135
= 6581 7054
spec 15 110 817
spec 7055 17 7056
refl 7050
law 7058
subst 7053 7049 6848 7057 7059
spec 6588 1 6589
spec 6873 17 7061
subst 7048 7050 6849 7060 7062
= 6526 6581
+ 1 110
= 6577 7065
spec 15 17 817
spec 7066 1 7067
refl 712
law 7069
subst 7064 25 7044 7068 7070
subst 7043 7045 6849 7063 7071
refl 7040
law 7073
subst 7042 712 6849 7072 7074
* 1 6526
= 6527 7076
refl 6524
law 7078
subst 7077 5620 6678 6748 7079
subst 6528 7040 6850 7075 7080
subst 6528 6850 6536 7039 7081
subst 6528 6536 6492 6847 7082
= 6522 1309
refl 6520
law 7085
subst 7084 711 712 817 7086
subst 6523 6524 6492 7083 7087
* 5 275
* 135 275
+ 135 7090
+ 7089 7091
+ 5 7092
= 1 6522
+ 5 135
* 6678 7095
+ 17 142
* 6680 7097
= 7098 1
+ 7089 7090
+ 7095 7100
* 17 170
* 142 170
+ 7102 7103
+ 7097 7104
= 7105 1
+ 135 7100
+ 5 7107
+ 142 7104
+ 17 7109
= 7110 25
+ 7102 1
+ 142 7112
+ 7102 6585
= 7113 7114
+ 118 8
+ 118 1
+ 5 7117
= 7116 7118
all 7119
spec 34 135 817
spec 7120 7089 7121
spec 7115 7090 7122
refl 7108
law 7124
subst 7111 7107 7092 7123 7125
+ 7097 1
+ 17 6585
= 7127 7128
+ 6525 1
+ 110 8
= 7130 7131
all 7132
spec 23 5 817
spec 7133 135 7134
spec 7129 7100 7135
subst 7106 7108 7093 7126 7136
* 39 7095
* 275 7095
+ 7138 7139
* 39 7097
* 170 7097
+ 7141 7142
= 7143 1
+ 7095 7139
+ 7097 7142
= 7146 7127
= 7142 1
* 275 5
* 275 135
+ 7149 7150
* 170 17
* 170 142
+ 7152 7153
= 7154 1
+ 7089 7150
+ 7102 7153
= 7157 7112
spec 6695 135 6696
refl 7156
law 7160
subst 7158 7150 7090 7159 7161
+ 1 7153
= 7154 7163
spec 6695 5 6696
refl 7151
law 7166
subst 7164 7149 7089 7165 7167
subst 7155 7156 7100 7162 7168
* 170 25
+ 7152 6693
= 7170 7171
spec 6960 5 6961
spec 7172 135 7173
subst 7148 7151 7100 7169 7174
refl 7145
law 7176
subst 7147 7139 7100 7175 7177
+ 1 7142
= 7143 7179
= 7141 1
+ 155 6776
* 39 142
+ 6683 7183
= 7184 1
+ 5 6776
+ 17 7183
= 7187 25
spec 41 135 817
refl 7186
law 7190
subst 7188 6776 135 7189 7191
+ 1 7183
= 7184 7193
spec 41 5 817
refl 7182
law 7196
subst 7194 155 5 7195 7197
subst 7185 7186 7095 7192 7198
* 39 25
+ 6683 40
= 7200 7201
spec 7016 5 7017
spec 7202 135 7203
subst 7181 7182 7095 7199 7204
refl 7140
law 7206
subst 7180 7138 7095 7205 7207
subst 7144 7145 7101 7178 7208
spec 6710 7095 6717
subst 7099 7140 7101 7209 7210
subst 7099 7101 7093 7137 7211
* 6678 711
* 6680 6521
= 7214 6708
+ 1 142
= 6585 7216
spec 15 135 817
spec 7217 5 7218
refl 7213
law 7220
subst 7215 711 7095 7219 7221
* 1 6521
= 6522 7223
subst 7224 5620 6678 6748 7086
subst 6523 7213 7096 7222 7225
subst 6523 7096 7093 7212 7226
subst 7094 6520 7093 7227 7086
+ 5 7089
+ 7229 7091
+ 17 7102
+ 7231 1
+ 17 7112
= 7232 7233
spec 7133 7089 7134
spec 7234 7091 7235
+ 7229 6486
+ 7231 6420
= 7238 7232
= 6420 1
* 6678 135
* 6680 142
= 7242 1
+ 6776 7150
+ 7183 7153
= 7245 1
+ 135 7150
+ 142 7153
= 7248 6585
refl 7247
law 7250
subst 7249 7150 7090 7159 7251
= 7245 7163
refl 7244
law 7254
subst 7253 6776 135 7189 7255
subst 7246 7247 7091 7252 7256
spec 6710 135 6717
subst 7243 7244 7091 7257 7258
* 1 142
= 6420 7260
refl 6486
law 7262
subst 7261 5620 6678 6748 7263
subst 7240 7241 7091 7259 7264
refl 7237
law 7266
subst 7239 6486 7091 7265 7267
+ 1 6420
= 6421 7269
= 1312 1
* 6678 5
* 6680 17
= 7273 1
+ 155 7149
+ 6683 7152
= 7276 1
+ 5 7149
+ 17 7152
= 7279 25
refl 7278
law 7281
subst 7280 7149 7089 7165 7282
+ 1 7152
= 7276 7284
refl 7275
law 7286
subst 7285 155 5 7195 7287
subst 7277 7278 7229 7283 7288
spec 6710 5 6717
subst 7274 7275 7229 7289 7290
* 1 17
= 1312 7292
refl 6485
law 7294
subst 7293 5620 6678 6748 7295
subst 7271 7272 7229 7291 7296
refl 6487
law 7298
subst 7270 6485 7229 7297 7299
subst 6519 7237 7230 7268 7300
subst 6519 7230 7093 7236 7301
subst 6519 7093 6520 7228 7302
subst 6519 6520 6492 7088 7303
mp 6493 6518 7304
intro 7305
mp 6496 6517 7306
intro 7307
mp 6499 6516 7308
intro 7309
mp 6502 6515 7310
intro 7311
mp 6505 6514 7312
intro 7313
mp 6508 6513 7314
intro 7315
mp 6511 6512 7316
intro 7317
mp 6445 6446 7318
intro 7319
mp 6189 6190 7320
intro 7321
mp 5992 5993 7322
intro 7323
mp 5764 5765 7324
intro 7325
mp 5466 5467 7326
intro 7327
mp 5155 5156 7328
intro 7329
mp 4888 4889 7330
intro 7331
mp 4703 4704 7332
intro 7333
intro 7334
mp 713 817 817
intro 7336
intro 7337
mp 3477 817 7338
intro 7339
dne 7340
mp 713 7335 7341
intro 7342
intro 6518
intro 7344
mp 3477 817 7345
intro 7346
dne 7347
mp 3476 7343 7348
intro 7349
mp 3478 817 817
intro 7351
intro 7352
mp 3480 817 7353
intro 7354
dne 7355
mp 3478 7350 7356
intro 7357
intro 6517
intro 7359
mp 3480 817 7360
intro 7361
dne 7362
mp 3431 7358 7363
intro 7364
mp 3481 817 817
intro 7366
intro 7367
mp 3483 817 7368
intro 7369
dne 7370
mp 3481 7365 7371
intro 7372
intro 6516
intro 7374
mp 3483 817 7375
intro 7376
dne 7377
mp 3252 7373 7378
intro 7379
mp 3484 7380 817
mp 4548 817 7381
intro 7382
gen 7383
mp 3486 817 7384
intro 7385
dne 7386
mp 4197 817 7387
intro 7388
gen 7389
mp 3489 817 7390
intro 7391
dne 7392
mp 3845 817 7393
intro 7394
gen 7395
mp 3492 817 7396
intro 7397
dne 7398
intro 7399
mp 3493 817 817
intro 7401
intro 7402
mp 3495 817 7403
intro 7404
dne 7405
mp 3493 7400 7406
intro 7407
mp 152 817 817
intro 7409
intro 7410
mp 3495 817 7411
intro 7412
dne 7413
mp 152 7408 7414
intro 7415
* 2815 142
s 7417
= 83 7418
imp 7419 68
all 7420
imp 7421 68
* 1 7418
+ 7423 17
= 118 7424
imp 7425 68
all 7426
imp 7427 68
imp 7428 68
imp 7422 7429
imp 7430 68
= 5879 2815
imp 7432 68
all 7433
imp 7434 68
= 5863 216
imp 7436 68
all 7437
imp 7438 68
* 216 118
s 7440
= 112 7441
imp 7442 68
all 7443
imp 7444 68
* 1 7441
+ 7446 110
= 125 7447
imp 7448 68
all 7449
imp 7450 68
imp 7451 68
imp 7445 7452
imp 7453 68
* 216 135
s 7455
= 7 7456
imp 7457 68
all 7458
imp 7459 68
* 1 7456
+ 7461 5
= 142 7462
imp 7463 68
all 7464
imp 7465 68
imp 7466 68
imp 7460 7467
imp 7468 68
= 55 0
imp 1057 6375
imp 7471 68
imp 7472 68
imp 257 7473
imp 7474 68
imp 7475 68
all 7476
imp 7477 68
imp 7478 68
all 7479
imp 7480 68
= 6639 712
imp 7482 68
imp 6419 7483
imp 7484 68
imp 7485 68
imp 7481 7486
imp 7487 68
imp 7488 68
imp 1042 7489
imp 7490 68
imp 7491 68
all 7492
imp 7493 68
imp 7494 68
all 7495
imp 7496 68
imp 7497 68
all 7498
imp 7499 68
imp 7500 68
imp 7470 7501
imp 7502 68
imp 7469 7503
imp 7454 7504
imp 7439 7505
= 5621 5620
imp 7507 68
all 7508
imp 7509 68
* 5620 125
s 7511
= 83 7512
imp 7513 68
all 7514
imp 7515 68
* 1 7512
+ 7517 17
= 113 7518
imp 7519 68
all 7520
imp 7521 68
imp 7522 68
imp 7516 7523
imp 7524 68
* 5620 142
s 7526
= 7 7527
imp 7528 68
all 7529
imp 7530 68
* 1 7527
+ 7532 5
= 118 7533
imp 7534 68
all 7535
imp 7536 68
imp 7537 68
imp 7531 7538
imp 7539 68
imp 6160 714
imp 7541 68
imp 7542 68
imp 6149 7543
imp 7544 68
imp 7545 68
imp 1434 7546
imp 7547 68
imp 7548 68
all 7549
imp 7550 68
imp 7551 68
all 7552
imp 7553 68
imp 7554 68
all 7555
imp 7556 68
imp 7557 68
imp 152 7558
imp 7559 68
imp 7540 7560
imp 7525 7561
imp 7510 7562
all 7563
= 112 171
imp 7565 68
all 7566
imp 7567 68
* 111 113
s 7569
= 83 7570
imp 7571 68
all 7572
imp 7573 68
* 1 7570
+ 7575 17
= 275 7576
imp 7577 68
all 7578
imp 7579 68
imp 7580 68
imp 7574 7581
imp 7582 68
= 7 120
imp 7584 68
all 7585
imp 7586 68
+ 126 5
= 125 7588
imp 7589 68
all 7590
imp 7591 68
imp 7592 68
imp 7587 7593
imp 7594 68
imp 5401 597
imp 7596 68
imp 7597 68
all 7598
imp 7599 68
imp 7600 68
all 7601
imp 7602 68
imp 7603 624
imp 7604 68
imp 7605 68
imp 291 7606
imp 7607 68
imp 7608 68
all 7609
imp 7610 68
imp 7611 68
all 7612
imp 7613 68
imp 279 7614
all 7615
imp 7616 68
imp 274 7617
imp 7618 68
imp 7619 68
imp 257 7620
imp 7621 68
imp 7622 68
all 7623
imp 7624 68
imp 7625 68
all 7626
imp 7627 68
imp 661 638
imp 7629 68
imp 7630 68
imp 257 7631
imp 7632 68
imp 7633 68
all 7634
imp 7635 68
imp 7636 68
all 7637
imp 7638 68
imp 7639 714
imp 7640 68
imp 7641 68
imp 7628 7642
imp 7643 68
imp 7644 68
imp 244 7645
imp 7646 68
imp 7647 68
all 7648
imp 7649 68
imp 7650 68
all 7651
imp 7652 68
imp 7653 68
all 7654
imp 7655 68
imp 7656 68
imp 152 7657
imp 7658 68
imp 7595 7659
imp 7583 7660
imp 7568 7661
all 7662
all 7663
spec 7664 118 817
spec 7564 5 7665
spec 7506 1 7666
spec 71 317 817
mp 7435 7667 7668
mp 7431 7669 817
mp 2830 7670 817
mp 3496 7416 7671
mp 3217 817 7672
intro 7673
gen 7674
mp 2832 2864 7675
intro 7676
dne 7677
mp 2814 817 7678
intro 7679
gen 7680
mp 2430 2462 7681
intro 7682
dne 7683
mp 2413 817 7684
intro 7685
gen 7686
mp 807 817 7687
intro 7688
dne 7689
mp 2058 817 7690
intro 7691
gen 7692
mp 810 817 7693
intro 7694
dne 7695
mp 1718 817 7696
intro 7697
gen 7698
mp 813 817 7699
intro 7700
dne 7701
mp 1359 817 7702
intro 7703
gen 7704
mp 816 819 7705
intro 7706
dne 7707
gen 7708
intro 7709
intro 7710
imp 786 68
all 7712
* 137 1
+ 7714 5
= 7715 17
imp 7716 68
all 7717
imp 7718 68
imp 7719 68
imp 141 7720
imp 7721 68
imp 7722 68
all 7723
imp 7724 68
* 93 5
spec 776 7726 817
spec 7725 17 7727
imp 151 68
all 7729
imp 7730 68
spec 7729 1 817
= 7715 142
imp 7733 68
all 7734
imp 7735 68
imp 7736 68
imp 141 7737
imp 7738 68
imp 7739 151
* 2432 1
+ 7741 5
= 7742 118
imp 7743 68
all 7744
imp 7745 68
imp 7746 68
imp 2436 7747
imp 7748 68
imp 7749 2445
all 7750
= 779 125
imp 7752 68
all 7753
imp 7754 68
imp 7755 68
imp 181 7756
imp 7757 68
imp 7758 2455
all 7759
all 7760
spec 790 110 817
spec 7761 17 7762
spec 7751 5 7763
spec 7740 1 7764
mp 786 7765 817
mp 190 7732 7766
intro 7767
mp 7731 817 7768
intro 7769
gen 7770
mp 7713 7728 7771
intro 7772
dne 7773
gen 7774
gen 7775
gen 7776
mp 797 7711 7777
intro 7778
mp 181 817 817
intro 7780
intro 7781
mp 785 817 7782
intro 7783
dne 7784
mp 181 817 7785
mp 783 817 817
intro 7787
intro 7788
mp 785 817 7789
intro 7790
dne 7791
spec 286 1 817
= 142 1
* 137 5
+ 7795 17
= 7796 7044
= 7714 143
spec 51 177 817
spec 7798 1 7799
refl 779
law 7801
subst 7797 778 182 7800 7802
= 1 7796
subst 7804 779 135 817 7802
subst 7794 779 183 7803 7805
mp 184 7793 7806
intro 7807
mp 288 817 7808
intro 7809
gen 7810
mp 782 7792 7811
intro 7812
dne 7813
mp 187 7786 7814
intro 7815
intro 7816
gen 7817
gen 7818
gen 7819
gen 7820
mp 791 7779 7821
intro 7822
= 765 82
imp 7824 68
all 7825
imp 7826 68
imp 7827 68
imp 763 7828
imp 7829 68
imp 7830 68
all 7831
imp 7832 68
imp 775 7833
all 7834
= 7 82
imp 7836 68
all 7837
imp 7838 68
* 82 1
+ 7840 5
= 7841 0
imp 7842 68
all 7843
imp 7844 68
imp 7845 68
imp 7839 7846
imp 7847 68
imp 7848 68
all 7849
imp 7850 68
ind 775
+ 43 0
= 7853 0
imp 7854 68
all 7855
imp 7856 68
imp 7857 68
imp 758 7858
imp 7859 68
spec 7849 0 817
spec 758 1 817
mp 758 817 7862
* 93 0
+ 7864 0
= 7865 0
spec 7855 0 817
* 6 0
+ 7868 0
= 7869 1
mul0 93
law 7871
add0 7864
law 7873
subst 7870 7864 0 7872 7874
mp 7866 7867 7875
intro 7876
mp 7857 7863 7877
intro 7878
mp 7860 7861 7879
intro 7880
mp 7851 7852 7881
= 7 258
imp 7883 68
all 7884
imp 7885 68
* 258 1
+ 7887 5
= 7888 111
imp 7889 68
all 7890
imp 7891 68
imp 7892 68
imp 7886 7893
imp 7894 68
imp 7895 68
all 7896
imp 7897 68
mp 769 817 817
intro 7899
intro 7900
mp 771 817 7901
intro 7902
dne 7903
= 7 214
imp 7905 68
all 7906
imp 7907 68
* 214 1
+ 7909 5
= 7910 258
imp 7911 68
all 7912
imp 7913 68
imp 7914 68
imp 7908 7915
imp 7916 68
imp 7917 68
all 7918
imp 7919 68
= 6 111
imp 7921 68
+ 194 1
= 7923 258
imp 7924 68
all 7925
imp 7926 68
+ 7887 82
= 7928 111
imp 7929 68
all 7930
imp 7931 68
imp 7932 68
imp 7927 7933
imp 7934 68
spec 7918 6 817
= 83 258
imp 7937 68
all 7938
imp 7939 68
= 112 5
imp 7941 68
all 7942
imp 7943 68
= 82 1
imp 7945 68
+ 608 1
= 7947 5
imp 7948 68
all 7949
imp 7950 68
imp 7946 7951
imp 7944 7952
spec 108 6 817
spec 7953 111 7954
mp 7940 7955 817
mp 7922 7956 817
mp 7927 817 7957
+ 764 6
= 7959 82
spec 7930 1 817
* 258 5
+ 7962 82
= 7963 1
s 765
+ 7962 17
s 7966
= 7967 93
refl 7965
law 7969
subst 7968 765 17 817 7970
addS 764 5
law 7972
subst 7964 7965 82 7971 7973
mp 7960 7961 7974
intro 7975
mp 7932 7958 7976
intro 7977
mp 7935 7936 7978
intro 7979
mp 7920 817 7980
intro 7981
= 245 258
imp 7983 68
all 7984
imp 7985 68
+ 7887 0
= 7987 111
imp 7988 68
all 7989
imp 7990 68
imp 7991 68
imp 7986 7992
imp 7993 68
spec 7918 0 817
spec 758 110 817
mp 7986 817 7996
* 111 93
+ 7998 0
= 7999 82
spec 7989 93 817
* 258 6
+ 8002 0
= 8003 1
+ 764 111
+ 7962 258
= 8006 1
+ 49 1
+ 49 82
= 8008 8009
= 1 258
= 1 82
refl 6
law 8013
subst 8012 6 111 817 8014
refl 111
law 8016
subst 8011 111 6 8015 8017
+ 43 6
refl 8019
law 8020
subst 8010 6 111 8018 8021
subst 8007 7959 82 7974 8022
mulS 111 1
law 8024
add0 7998
law 8026
subst 8004 7998 8005 8025 8027
subst 8004 8005 82 8023 8028
mp 8000 8001 8029
intro 8030
mp 7991 7997 8031
intro 8032
mp 7994 7995 8033
intro 8034
mp 7920 817 8035
intro 8036
mp 7922 7982 8037
intro 8038
dne 8039
mp 7920 817 8040
intro 8041
gen 8042
mp 768 7904 8043
intro 8044
dne 8045
intro 8046
mp 763 817 817
intro 8048
intro 8049
mp 771 817 8050
intro 8051
dne 8052
mp 763 8047 8053
mp 7898 817 8054
intro 8055
gen 8056
mp 774 817 8057
intro 8058
dne 8059
intro 8060
gen 8061
mp 7835 7882 8062
gen 8063
mp 777 7823 8064
intro 8065
imp 76 758
spec 89 0 817
spec 8067 1 8068
spec 76 1 817
mp 76 8069 8070
gen 8071
mp 759 8066 8072
intro 8073
intro 817
mp 754 8074 8075
intro 8076
= 112 17
imp 8078 68
all 8079
imp 8080 68
spec 98 1 817
mp 92 8082 817
= 259 110
imp 8084 68
all 8085
imp 8086 68
spec 8085 1 817
+ 258 5
= 8089 1
= 1 110
+ 135 17
= 1 8092
refl 6525
law 8094
subst 8093 6525 17 817 8095
refl 17
law 8097
subst 8091 17 6525 8096 8098
= 8089 6581
= 1 17
refl 5
law 8102
subst 8101 5 93 817 8103
+ 39 7065
+ 110 93
+ 135 6
= 1 8107
= 8107 1
+ 110 245
+ 135 6711
= 8111 1
+ 39 6577
+ 39 711
= 8114 245
spec 7055 1 7056
refl 8113
law 8117
subst 8115 6577 7065 8116 8118
+ 135 245
+ 39 6581
= 8120 8121
spec 6588 39 6589
spec 8122 1 8123
subst 8112 8113 8105 8119 8124
= 8107 6581
= 6 1
+ 1 39
spec 15 1 817
spec 14 39 8129
+ 5 39
= 1 8131
= 8131 1
+ 1 0
s 8134
+ 5 0
s 8136
= 8137 93
add0 1
law 8139
refl 8135
law 8141
subst 8138 8134 1 8140 8142
addS 1 0
law 8144
subst 8133 8135 93 8143 8145
refl 8128
law 8147
subst 8132 8128 93 8146 8148
subst 8127 8128 245 8130 8149
refl 8106
law 8151
subst 8126 93 245 8150 8152
subst 8109 8110 8105 8125 8153
subst 8108 8106 8105 8154 8152
+ 39 110
+ 8156 1
+ 39 135
+ 8158 5
= 8159 1
+ 8158 1
= 8161 8121
+ 6711 1
+ 39 8
= 8163 8164
all 8165
spec 23 39 817
spec 8166 110 8167
spec 8162 1 8168
subst 8160 8113 8105 8119 8169
= 8089 13
= 258 1
+ 110 39
spec 7055 39 7056
+ 135 39
= 1 8175
= 8175 1
+ 110 0
s 8178
+ 135 0
s 8180
= 8181 93
add0 110
law 8183
refl 8179
law 8185
subst 8182 8178 110 8184 8186
addS 110 0
law 8188
subst 8177 8179 111 8187 8189
refl 8173
law 8191
subst 8176 8173 111 8190 8192
subst 8172 8173 8156 8174 8193
refl 112
law 8195
subst 8171 111 8156 8194 8196
subst 8090 8157 8105 8170 8197
subst 8090 8105 8106 8155 8198
subst 8100 93 5 8104 8199
subst 8090 6525 17 8099 8200
mp 8078 8088 8201
intro 8202
mp 8087 817 8203
intro 8204
gen 8205
mp 96 8083 8206
intro 8207
dne 8208
mp 8081 817 8209
intro 8210
= 17 5
= 110 1
= 110 6577
= 1 5
refl 1
law 8216
subst 8215 1 0 817 8217
= 1 8178
+ 17 0
add0 17
law 8221
refl 8220
law 8223
subst 8219 8220 17 8222 8224
subst 8214 0 1 8218 8225
subst 8213 25 5 817 8226
mp 8212 817 8227
intro 8228
dne 8229
mp 8081 817 8230
intro 8231
mp 92 8211 8232
intro 8233
dne 8234
mp 8081 817 8235
intro 8236
gen 8237
mp 80 817 8238
intro 8239
dne 8240
intro 8241
intro 8242
gen 8243
gen 8244
mp 109 8077 8245
intro 8246
= 93 0
imp 8248 68
= 6 93
imp 8250 68
all 8251
imp 8252 68
imp 8249 8253
imp 98 8254
all 8255
= 0 0
imp 8257 68
= 0 93
imp 8259 68
all 8260
imp 8261 68
imp 8258 8262
ind 98
refl 0
law 8265
mp 8257 817 8266
intro 8267
dne 8268
intro 8269
mp 8263 8264 8270
= 93 93
spec 8251 1 817
refl 93
law 8274
mp 8272 8273 8275
intro 8276
intro 8277
intro 8278
gen 8279
mp 8256 8271 8280
mp 99 8247 8281
intro 8282
= 112 82
imp 8284 68
all 8285
imp 8286 68
spec 8285 1 817
+ 111 5
= 8289 93
= 1 6525
refl 25
law 8292
subst 8291 25 5 817 8293
subst 8101 5 25 8294 8103
= 8289 1
+ 39 7044
s 25
s 6525
= 1 8299
= 8299 1
+ 7044 39
+ 7046 39
= 8303 1
+ 39 17
+ 1 8305
+ 5 245
= 8307 8164
spec 34 1 817
spec 33 39 8309
spec 8308 17 8310
+ 17 39
+ 1 8312
+ 5 8173
= 8314 8
spec 7066 39 7067
refl 8313
law 8317
subst 8315 8312 8305 8316 8318
+ 7046 1
+ 5 6577
= 8320 8321
spec 22 17 6670
spec 8322 39 8323
subst 8304 8313 8306 8319 8324
subst 8304 8306 8297 8311 8325
s 7044
= 1 8303
+ 7044 0
s 8329
+ 7046 0
s 8331
= 8332 93
add0 7044
law 8334
refl 8330
law 8336
subst 8333 8329 7044 8335 8337
addS 7044 0
law 8339
subst 8304 8330 8327 8338 8340
refl 8302
law 8342
subst 8328 8302 8327 8341 8343
= 8299 93
refl 8298
law 8346
subst 8345 25 7044 7068 8347
subst 8301 8327 8302 8344 8348
subst 8301 8302 8297 8326 8349
subst 8300 8298 8297 8350 8347
+ 8305 1
+ 8156 5
= 8353 1
+ 39 25
+ 39 6525
= 8356 245
refl 8355
law 8358
subst 8357 25 7044 7068 8359
= 8157 8113
spec 8166 17 8167
spec 8361 1 8362
subst 8354 8355 8297 8360 8363
= 8289 13
= 111 1
= 1 8173
= 8173 1
s 8220
= 8179 93
refl 8369
law 8371
subst 8370 8220 17 8222 8372
addS 17 0
law 8374
subst 8368 8369 82 8373 8375
refl 8312
law 8377
subst 8367 8312 82 8376 8378
subst 8366 8312 8305 8316 8379
refl 83
law 8381
subst 8365 82 8305 8380 8382
subst 8296 8352 8297 8364 8383
subst 8296 8297 8298 8351 8384
subst 8290 25 5 8295 8385
mp 84 8288 8386
intro 8387
mp 8287 817 8388
intro 8389
gen 8390
mp 80 817 8391
intro 8392
dne 8393
intro 8394
gen 8395
gen 8396
mp 90 8283 8397
intro 8398
spec 74 1 817
spec 3 1 817
mp 3 8400 8401
intro 8402
gen 8403
mp 77 8399 8404
intro 8405
= 8134 1
spec 69 0 817
mp 8407 8408 8140
intro 8409
gen 8410
mp 72 8406 8411
intro 8412
* 7049 5
= 8414 1
* 1 18
* 5 7049
= 8417 1
+ 7292 49
* 5 110
* 5 17
+ 8420 8421
= 8422 1
+ 55 49
* 110 5
+ 8425 8421
+ 8425 1
= 8426 8427
spec 51 1 817
spec 50 5 8429
refl 8424
law 8431
subst 8428 49 44 8430 8432
+ 1 8421
= 8422 8434
spec 50 17 8429
refl 8419
law 8437
subst 8435 7292 55 8436 8438
subst 8423 8424 62 8433 8439
* 5 6577
+ 8420 44
= 8441 8442
spec 59 1 817
spec 58 17 8444
spec 8443 5 8445
subst 8418 8419 62 8440 8446
* 7049 1
* 1 7049
= 8448 8449
spec 51 18 817
spec 8450 1 8451
subst 8415 8416 62 8447 8452
gen 8453
gen 8454
gen 8455
mp 66 8413 8456
intro 8457
+ 5 93
* 17 8459
* 17 93
+ 54 8461
= 8460 8462
imp 57 8463
all 8464
* 5 8134
* 5 0
+ 44 8467
= 8466 8468
ind 57
* 17 8136
= 8471 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 8475 8476
* 17 0
= 1 8478
mul0 5
law 8480
refl 8467
law 8482
subst 8479 8467 0 8481 8483
refl 8474
law 8485
subst 8477 0 8467 8484 8486
= 1 8475
add0 44
law 8489
subst 8488 8474 44 8490 8486
subst 8473 8474 8468 8487 8491
= 8471 55
refl 8466
law 8494
subst 8493 8134 1 8140 8495
subst 8472 44 8468 8492 8496
mp 8469 8470 8497
+ 17 6
* 110 8499
= 8500 1
* 17 9
* 110 606
= 8503 1
+ 53 17
* 110 18
+ 8506 110
= 8507 1
+ 56 17
+ 398 8425
+ 8510 110
= 8511 1
+ 55 17
+ 54 8513
+ 8425 110
+ 398 8515
= 8516 399
* 110 6
= 1 8518
mulS 17 1
law 8520
refl 8461
law 8522
subst 8519 8461 8513 8521 8523
refl 8514
law 8525
subst 8517 8513 8461 8524 8526
+ 8510 1
+ 398 8427
= 8528 8529
* 135 110
+ 8531 5
+ 8532 1
+ 8531 8
= 8533 8534
all 8535
spec 23 54 817
spec 8536 55 8537
spec 8530 17 8538
subst 8512 8514 8462 8527 8539
= 8507 7065
refl 8505
law 8542
subst 8541 53 56 817 8543
subst 8508 8509 8462 8540 8544
mulS 17 8
law 8546
subst 8504 8505 8462 8545 8547
* 110 1
= 8500 8549
addS 5 1
law 8551
refl 8460
law 8553
subst 8550 8459 9 8552 8554
subst 8501 8502 8462 8548 8555
intro 8556
gen 8557
mp 8465 8498 8558
gen 8559
gen 8560
mp 60 8458 8561
intro 8562
* 5 93
= 8564 7726
imp 50 8565
all 8566
* 1 0
= 8568 36
ind 50
= 8467 1
* 0 5
= 1 8572
spec 37 1 817
refl 36
law 8575
subst 8573 36 0 8574 8576
mul0 1
law 8578
subst 8571 0 36 8577 8579
mp 8569 8570 8580
* 17 6
= 8582 1
+ 44 5
+ 54 17
= 8585 1
+ 49 5
* 6 17
= 1 8588
spec 47 1 817
spec 46 5 8590
refl 7726
law 8592
subst 8589 7726 8587 8591 8593
= 8585 7044
refl 8584
law 8596
subst 8595 44 49 817 8597
subst 8586 8587 7726 8594 8598
mulS 5 1
law 8600
subst 8583 8584 7726 8599 8601
intro 8602
gen 8603
mp 8567 8581 8604
gen 8605
mp 52 8563 8606
intro 8607
* 6 93
+ 8564 93
= 8609 8610
imp 46 8611
all 8612
+ 8568 0
= 7864 8614
ind 46
= 7868 1
= 0 1
+ 8467 0
= 1 8619
add0 8568
law 8621
refl 8614
law 8623
subst 8620 8614 8568 8622 8624
= 1 8467
refl 8568
law 8627
subst 8626 8568 0 8579 8628
subst 8618 8568 8614 8625 8629
subst 8617 0 8614 8630 7872
mp 8615 8616 8631
* 82 6
= 8633 1
+ 191 82
= 8635 1
+ 45 6
+ 54 5
+ 8638 82
= 8639 1
+ 45 5
s 8641
+ 8638 17
s 8643
= 8644 1
+ 8584 1
s 8646
+ 8585 5
s 8648
= 8649 1
+ 8584 93
+ 8585 6
+ 1 6
= 8652 8653
= 1 8582
refl 8564
law 8656
subst 8655 8564 8584 8601 8657
refl 8651
law 8659
subst 8654 8584 8564 8658 8660
= 1 8652
addS 8584 1
law 8663
subst 8662 8651 8647 8664 8660
subst 8650 8651 8610 8661 8665
= 8644 93
+ 8638 1
+ 8476 5
= 8668 8669
+ 398 5
+ 8671 1
+ 399 5
= 8672 8673
all 8674
spec 29 44 817
spec 8675 1 8676
spec 8670 5 8677
refl 8642
law 8679
subst 8667 8641 8646 8678 8680
subst 8645 8647 8610 8666 8681
addS 45 5
law 8683
subst 8640 8642 8610 8682 8684
+ 1 82
= 8635 8686
subst 8687 43 45 817 8021
subst 8636 8637 8610 8685 8688
mulS 6 1
law 8690
subst 8634 8019 8610 8689 8691
intro 8692
gen 8693
mp 8613 8632 8694
gen 8695
mp 48 8608 8696
intro 8697
* 39 93
= 8699 93
imp 41 8700
all 8701
* 39 0
= 8703 0
ind 41
mul0 39
law 8706
mp 8704 8705 8707
* 39 6
= 8709 1
+ 40 39
+ 155 39
= 8712 1
+ 40 0
s 8714
+ 155 0
s 8716
= 8717 1
s 40
= 156 93
refl 8719
law 8721
subst 8720 40 1 817 8722
= 8717 93
add0 40
law 8725
refl 8715
law 8727
subst 8724 8714 40 8726 8728
subst 8718 8719 93 8723 8729
addS 40 0
law 8731
subst 8713 8715 93 8730 8732
mulS 39 1
law 8734
subst 8710 8711 93 8733 8735
intro 8736
gen 8737
mp 8702 8708 8738
mp 42 8698 8739
intro 8740
* 0 93
= 8742 0
imp 37 8743
all 8744
* 0 0
= 8746 0
ind 37
mul0 0
law 8749
mp 8747 8748 8750
* 0 6
= 8752 1
+ 36 0
+ 8572 0
= 8755 1
add0 36
law 8757
subst 8756 36 0 817 8758
mulS 0 1
law 8760
subst 8753 8754 0 8759 8761
intro 8762
gen 8763
mp 8745 8751 8764
mp 38 8741 8765
intro 8766
+ 110 18
= 8768 1
+ 7049 5
= 8770 1
+ 5 17
+ 8772 1
+ 6848 1
+ 17 6577
= 8774 8775
spec 7133 17 7134
spec 8776 1 8777
= 8770 13
spec 7066 5 7067
refl 19
law 8781
subst 8779 18 8772 8780 8782
subst 8771 8773 31 8778 8783
= 1 8770
+ 7049 1
= 8786 712
spec 6903 5 6904
spec 8787 1 8788
subst 8785 19 20 8789 8782
subst 8769 19 31 8784 8790
gen 8791
gen 8792
gen 8793
mp 35 8767 8794
intro 8795
+ 17 13
+ 6525 17
= 1 8798
spec 6903 1 6904
spec 7132 5 8800
refl 26
law 8802
subst 8799 26 8797 8801 8803
= 8768 6577
= 25 7044
spec 15 5 817
spec 8806 1 8807
refl 20
law 8809
subst 8805 8 13 8808 8810
subst 8769 8797 26 8804 8811
subst 8771 20 26 8812 8789
gen 8813
gen 8814
gen 8815
mp 30 8796 8816
intro 8817
+ 18 93
+ 17 8459
= 8819 8820
imp 21 8821
all 8822
+ 8 0
+ 5 8134
= 8824 8825
ind 21
+ 18 0
= 8828 1
= 18 25
= 1 8136
refl 8134
law 8832
subst 8831 8134 1 8140 8833
refl 8
law 8835
subst 8830 1 8134 8834 8836
add0 8
law 8838
subst 8829 8 8825 8837 8839
mp 8826 8827 8840
+ 7049 6
= 8842 1
s 19
s 8770
= 8845 1
s 20
s 8768
= 8848 1
+ 17 9
+ 110 606
= 8851 6577
= 1 8499
refl 8459
law 8854
subst 8853 8459 9 8552 8855
refl 8850
law 8857
subst 8852 9 8459 8856 8858
= 1 8851
addS 17 8
law 8861
subst 8860 8850 8847 8862 8858
subst 8849 8850 8820 8859 8863
= 8845 93
refl 8844
law 8866
subst 8865 19 20 817 8867
subst 8846 8847 8820 8864 8868
addS 18 1
law 8870
subst 8843 8844 8820 8869 8871
intro 8872
gen 8873
mp 8823 8841 8874
gen 8875
gen 8876
mp 24 8818 8877
intro 8878
+ 93 5
= 8459 8880
imp 14 8881
all 8882
= 8134 2
ind 14
= 8136 1
+ 0 5
= 1 8887
refl 2
law 8889
subst 8888 2 1 8401 8890
subst 8886 1 2 8891 8140
mp 8884 8885 8892
= 8499 1
= 606 1
s 13
+ 6 17
= 1 8897
spec 11 1 817
spec 10 5 8899
refl 8880
law 8901
subst 8898 8880 8896 8900 8902
= 606 93
refl 9
law 8905
subst 8904 8 13 817 8906
subst 8895 8896 8880 8903 8907
subst 8894 9 8880 8908 8552
intro 8909
gen 8910
mp 8883 8893 8911
gen 8912
mp 16 8879 8913
intro 8914
+ 6 93
s 8459
= 8916 8917
imp 10 8918
all 8919
+ 93 0
= 8921 8135
ind 10
+ 6 0
= 8924 1
subst 8250 1 8134 8834 8275
add0 93
law 8927
subst 8925 93 8135 8926 8928
mp 8922 8923 8929
+ 82 6
= 8931 1
s 7
+ 82 5
s 8934
= 8935 1
s 9
s 606
= 8938 93
refl 8937
law 8940
subst 8939 9 8459 8856 8941
= 8935 93
refl 8933
law 8944
subst 8943 7 9 817 8945
subst 8936 8937 8917 8942 8946
addS 6 1
law 8948
subst 8932 8933 8917 8947 8949
intro 8950
gen 8951
mp 8920 8930 8952
gen 8953
mp 12 8915 8954
intro 8955
+ 0 93
= 8957 93
imp 3 8958
all 8959
+ 0 0
= 8961 0
ind 3
add0 0
law 8964
mp 8962 8963 8965
+ 0 6
= 8967 1
s 2
s 8887
= 8970 93
refl 8969
law 8972
subst 8971 2 1 817 8973
addS 0 1
law 8975
subst 8968 8969 93 8974 8976
intro 8977
gen 8978
mp 8960 8966 8979
mp 4 8956 8980"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n2))) → False)) → False) → (((∀ n8 : Nat, ((n1 = ((n8 * (Nat.succ ((Nat.succ n5) * n2))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n7)) → False)) → False) → False)) → False) → ((((n6 * n7) = 0) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ n5)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n5) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n9)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n5) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n2))) → False)) → False) → (((∀ n18 : Nat, ((n1 = ((n18 * (Nat.succ ((Nat.succ n13) * n2))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n5) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n18) + n24) = (Nat.succ ((Nat.succ n5) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ n13)) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n19 = 0) → (n20 = 0)) → ((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = n19) → False)) → False) → ((∀ n22 : Nat, (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = n19) → False)) → False) → ((((n19 * n20) + n22) = n18) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ n5)) + n22) = n13) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n13 + n22) = (Nat.succ n5)) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n13 + n22) = (Nat.succ n5)) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ n5)) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n13) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n13) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n13) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n20 * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n15 = (n17 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n5) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n5) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n4))) → False)) → False) → (((∀ n18 : Nat, ((n3 = ((n18 * (Nat.succ ((Nat.succ n13) * n4))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n5) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n18) + n24) = (Nat.succ ((Nat.succ n5) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ n13)) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n19 = 0) → (n20 = 0)) → ((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = n19) → False)) → False) → ((∀ n22 : Nat, (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = n19) → False)) → False) → ((((n19 * n20) + n22) = n18) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ n5)) + n22) = n13) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n13 + n22) = (Nat.succ n5)) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n13 + n22) = (Nat.succ n5)) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ n5)) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n13) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n13) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n13) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n20 * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n15 = (n17 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 + n9) = (n7 + (n8 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ n0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n2))) → False)) → False) → (((∀ n13 : Nat, ((n1 = ((n13 * (Nat.succ ((Nat.succ n10) * n2))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n12)) → False)) → False) → False)) → False) → ((((n11 * n12) = 0) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ n10)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n10) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + n14)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n10) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n2))) → False)) → False) → (((∀ n23 : Nat, ((n1 = ((n23 * (Nat.succ ((Nat.succ n18) * n2))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n10) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n23) + n29) = (Nat.succ ((Nat.succ n10) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n10) * n28))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = (Nat.succ n18)) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n24 = 0) → (n25 = 0)) → ((((∀ n27 : Nat, ((((Nat.succ 0) + n27) = n24) → False)) → False) → ((∀ n27 : Nat, (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = n24) → False)) → False) → ((((n24 * n25) + n27) = n23) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ n10)) + n27) = n18) → False)) → False) → (n26 = 0)) → ((((∀ n27 : Nat, (((n18 + n27) = (Nat.succ n10)) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((((n18 + n27) = (Nat.succ n10)) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = (Nat.succ n10)) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n28) + n33) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n32))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = n18) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ n18) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ n18) * n32))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = n27) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ n27) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ n27) * n32))) + n30)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n29 * n30) * n26) = n28) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n22 = (n25 * n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n20 = (n22 * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n10) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + n15)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n10) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n4))) → False)) → False) → (((∀ n23 : Nat, ((n3 = ((n23 * (Nat.succ ((Nat.succ n18) * n4))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n10) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n23) + n29) = (Nat.succ ((Nat.succ n10) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n10) * n28))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = (Nat.succ n18)) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n24 = 0) → (n25 = 0)) → ((((∀ n27 : Nat, ((((Nat.succ 0) + n27) = n24) → False)) → False) → ((∀ n27 : Nat, (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = n24) → False)) → False) → ((((n24 * n25) + n27) = n23) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ n10)) + n27) = n18) → False)) → False) → (n26 = 0)) → ((((∀ n27 : Nat, (((n18 + n27) = (Nat.succ n10)) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((((n18 + n27) = (Nat.succ n10)) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = (Nat.succ n10)) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n28) + n33) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n32))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = n18) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ n18) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ n18) * n32))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = n27) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ n27) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ n27) * n32))) + n30)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n29 * n30) * n26) = n28) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n22 = (n25 * n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n20 = (n22 * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n11 + n14) = (n12 + (n13 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n10 : Nat, ((n1 = ((n10 * (Nat.succ ((Nat.succ n0) * n2))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ n0) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n0)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n2))) → False)) → False) → (((∀ n17 : Nat, ((n1 = ((n17 * (Nat.succ ((Nat.succ n12) * n2))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n0) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n17) + n23) = (Nat.succ ((Nat.succ n0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n0) * n22))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ n12)) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n18 = 0) → (n19 = 0)) → ((((∀ n21 : Nat, ((((Nat.succ 0) + n21) = n18) → False)) → False) → ((∀ n21 : Nat, (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = n18) → False)) → False) → ((((n18 * n19) + n21) = n17) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ n0)) + n21) = n12) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n12 + n21) = (Nat.succ n0)) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n12 + n21) = (Nat.succ n0)) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ n0)) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n12) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n12) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n12) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n16 = (n19 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n14 = (n16 * n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n4))) → False)) → False) → (((∀ n17 : Nat, ((n3 = ((n17 * (Nat.succ ((Nat.succ n12) * n4))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n0) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n17) + n23) = (Nat.succ ((Nat.succ n0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n0) * n22))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ n12)) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n18 = 0) → (n19 = 0)) → ((((∀ n21 : Nat, ((((Nat.succ 0) + n21) = n18) → False)) → False) → ((∀ n21 : Nat, (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = n18) → False)) → False) → ((((n18 * n19) + n21) = n17) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ n0)) + n21) = n12) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n12 + n21) = (Nat.succ n0)) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n12 + n21) = (Nat.succ n0)) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ n0)) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n12) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n12) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n12) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n16 = (n19 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n14 = (n16 * n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((Nat.succ n0) * n8) + ((Nat.succ n0) * n5)) = ((((Nat.succ n0) * n9) + ((Nat.succ n0) * n6)) + ((Nat.succ n0) * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n2)))) ∧ (∃ n8 : Nat, (n1 = ((n8 * (Nat.succ ((Nat.succ n5) * n2))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n7)))) → (((n6 * n7) = 0) ∧ (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ n5))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n5) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n9)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n5)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n2)))) ∧ (∃ n18 : Nat, (n1 = ((n18 * (Nat.succ ((Nat.succ n13) * n2))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n5)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n18) + n24) = (Nat.succ ((Nat.succ n5) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n18)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ n13))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n23))) + n19)))))))) ∧ ((((n19 = 0) → (n20 = 0)) ∧ ((∃ n22 : Nat, (((Nat.succ 0) + n22) = n19)) → (∃ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n22) + n23) = n19)) ∧ (((n19 * n20) + n22) = n18))))) ∧ ((((∃ n22 : Nat, (((Nat.succ (Nat.succ n5)) + n22) = n13)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n13 + n22) = (Nat.succ n5))) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n13 + n22) = (Nat.succ n5)) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ n5))) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n13)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n13) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n13) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ (n17 = (n20 * n21)))))))))) ∧ (n15 = (n17 * n16)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n5) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n5)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n4)))) ∧ (∃ n18 : Nat, (n3 = ((n18 * (Nat.succ ((Nat.succ n13) * n4))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n5)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n18) + n24) = (Nat.succ ((Nat.succ n5) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n18)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ n13))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n23))) + n19)))))))) ∧ ((((n19 = 0) → (n20 = 0)) ∧ ((∃ n22 : Nat, (((Nat.succ 0) + n22) = n19)) → (∃ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n22) + n23) = n19)) ∧ (((n19 * n20) + n22) = n18))))) ∧ ((((∃ n22 : Nat, (((Nat.succ (Nat.succ n5)) + n22) = n13)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n13 + n22) = (Nat.succ n5))) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n13 + n22) = (Nat.succ n5)) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ n5))) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n13)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n13) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n13) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ (n17 = (n20 * n21)))))))))) ∧ (n15 = (n17 * n16)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) ∧ ((n6 + n9) = (n7 + (n8 + n10))))))))))))))))))))) → (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ n0))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n2)))) ∧ (∃ n13 : Nat, (n1 = ((n13 * (Nat.succ ((Nat.succ n10) * n2))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n12)))) → (((n11 * n12) = 0) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ n10))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n10) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + n14)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n10)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n2)))) ∧ (∃ n23 : Nat, (n1 = ((n23 * (Nat.succ ((Nat.succ n18) * n2))) + n21)))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n10)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n23) + n29) = (Nat.succ ((Nat.succ n10) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n10) * n28))) + n23)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = (Nat.succ n18))) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n28))) + n24)))))))) ∧ ((((n24 = 0) → (n25 = 0)) ∧ ((∃ n27 : Nat, (((Nat.succ 0) + n27) = n24)) → (∃ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n27) + n28) = n24)) ∧ (((n24 * n25) + n27) = n23))))) ∧ ((((∃ n27 : Nat, (((Nat.succ (Nat.succ n10)) + n27) = n18)) → (n26 = 0)) ∧ ((∃ n27 : Nat, ((n18 + n27) = (Nat.succ n10))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (((n18 + n27) = (Nat.succ n10)) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = (Nat.succ n10))) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n28) + n33) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n32))) + n28)))))))) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = n18)) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ n18) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ n18) * n32))) + n29)))))))) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = n27)) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ n27) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ n27) * n32))) + n30)))))))) ∧ (((n29 * n30) * n26) = n28))))))))))) ∧ (n22 = (n25 * n26)))))))))) ∧ (n20 = (n22 * n21)))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))))))))))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n10) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + n15)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n10)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n4)))) ∧ (∃ n23 : Nat, (n3 = ((n23 * (Nat.succ ((Nat.succ n18) * n4))) + n21)))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n10)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n23) + n29) = (Nat.succ ((Nat.succ n10) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n10) * n28))) + n23)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = (Nat.succ n18))) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n28))) + n24)))))))) ∧ ((((n24 = 0) → (n25 = 0)) ∧ ((∃ n27 : Nat, (((Nat.succ 0) + n27) = n24)) → (∃ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n27) + n28) = n24)) ∧ (((n24 * n25) + n27) = n23))))) ∧ ((((∃ n27 : Nat, (((Nat.succ (Nat.succ n10)) + n27) = n18)) → (n26 = 0)) ∧ ((∃ n27 : Nat, ((n18 + n27) = (Nat.succ n10))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (((n18 + n27) = (Nat.succ n10)) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = (Nat.succ n10))) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n28) + n33) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n32))) + n28)))))))) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = n18)) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ n18) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ n18) * n32))) + n29)))))))) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = n27)) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ n27) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ n27) * n32))) + n30)))))))) ∧ (((n29 * n30) * n26) = n28))))))))))) ∧ (n22 = (n25 * n26)))))))))) ∧ (n20 = (n22 * n21)))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))))))))))))))) ∧ ((n11 + n14) = (n12 + (n13 + n15)))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n10 : Nat, (n1 = ((n10 * (Nat.succ ((Nat.succ n0) * n2))) + n5)))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ n0) * n4))) + n6)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n0))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n0)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n2)))) ∧ (∃ n17 : Nat, (n1 = ((n17 * (Nat.succ ((Nat.succ n12) * n2))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n0)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n17) + n23) = (Nat.succ ((Nat.succ n0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n0) * n22))) + n17)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ n12))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n22))) + n18)))))))) ∧ ((((n18 = 0) → (n19 = 0)) ∧ ((∃ n21 : Nat, (((Nat.succ 0) + n21) = n18)) → (∃ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n21) + n22) = n18)) ∧ (((n18 * n19) + n21) = n17))))) ∧ ((((∃ n21 : Nat, (((Nat.succ (Nat.succ n0)) + n21) = n12)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n12 + n21) = (Nat.succ n0))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n12 + n21) = (Nat.succ n0)) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ n0))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n12)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n12) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n12) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) ∧ (n16 = (n19 * n20)))))))))) ∧ (n14 = (n16 * n15)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n0)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n4)))) ∧ (∃ n17 : Nat, (n3 = ((n17 * (Nat.succ ((Nat.succ n12) * n4))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n0)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n17) + n23) = (Nat.succ ((Nat.succ n0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n0) * n22))) + n17)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ n12))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n22))) + n18)))))))) ∧ ((((n18 = 0) → (n19 = 0)) ∧ ((∃ n21 : Nat, (((Nat.succ 0) + n21) = n18)) → (∃ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n21) + n22) = n18)) ∧ (((n18 * n19) + n21) = n17))))) ∧ ((((∃ n21 : Nat, (((Nat.succ (Nat.succ n0)) + n21) = n12)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n12 + n21) = (Nat.succ n0))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n12 + n21) = (Nat.succ n0)) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ n0))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n12)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n12) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n12) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) ∧ (n16 = (n19 * n20)))))))))) ∧ (n14 = (n16 * n15)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) ∧ ((((Nat.succ n0) * n8) + ((Nat.succ n0) * n5)) = ((((Nat.succ n0) * n9) + ((Nat.succ n0) * n6)) + ((Nat.succ n0) * n7)))))))))))))))))))) :=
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
