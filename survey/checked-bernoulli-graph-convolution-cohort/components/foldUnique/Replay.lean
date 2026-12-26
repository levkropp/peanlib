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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n5
s 4
v n7
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n8
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
z
s 24
s 25
+ 26 2
v n1
* 25 28
s 29
= 27 30
imp 31 10
all 32
imp 33 10
* 2 30
+ 35 25
= 0 36
imp 37 10
all 38
imp 39 10
imp 40 10
imp 34 41
imp 42 10
v n14
= 3 44
imp 45 10
all 46
imp 47 10
s 28
+ 49 2
v n3
* 1 51
s 52
= 50 53
imp 54 10
all 55
imp 56 10
v n4
* 2 53
+ 59 28
= 58 60
imp 61 10
all 62
imp 63 10
imp 64 10
imp 57 65
imp 66 10
* 1 28
s 68
+ 69 2
s 1
* 71 51
s 72
= 70 73
imp 74 10
all 75
imp 76 10
* 2 73
+ 78 68
= 58 79
imp 80 10
all 81
imp 82 10
imp 83 10
imp 77 84
imp 85 10
imp 67 86
imp 48 87
all 88
all 89
v n6
s 91
+ 92 2
v n12
s 94
* 95 28
s 96
= 93 97
imp 98 10
all 99
imp 100 10
* 2 97
+ 102 91
= 0 103
imp 104 10
all 105
imp 106 10
imp 107 10
imp 101 108
imp 109 10
imp 110 10
imp 90 111
imp 112 10
imp 113 10
imp 43 114
imp 115 10
imp 116 10
all 117
imp 118 10
imp 119 10
all 120
imp 121 10
v n13
s 123
= 3 124
imp 125 10
all 126
imp 127 10
imp 128 87
all 129
all 130
+ 5 2
v n11
s 133
s 134
* 135 28
s 136
= 132 137
imp 138 10
all 139
imp 140 10
* 2 137
+ 142 4
= 0 143
imp 144 10
all 145
imp 146 10
imp 147 10
imp 141 148
imp 149 10
imp 150 10
imp 131 151
imp 152 10
imp 153 10
imp 43 154
imp 155 10
imp 156 10
all 157
imp 158 10
imp 159 10
all 160
imp 161 10
= 0 24
= 28 24
imp 163 164
+ 25 2
= 166 51
imp 167 10
all 168
imp 169 10
= 50 58
imp 171 10
all 172
imp 173 10
* 51 0
+ 175 2
= 176 58
imp 177 10
imp 174 178
imp 179 10
imp 180 10
all 181
imp 182 10
imp 170 183
imp 184 10
imp 165 185
imp 186 10
v n10
s 188
s 189
+ 190 2
v n9
= 191 192
imp 193 10
all 194
imp 195 10
= 2 24
imp 196 197
+ 192 2
= 199 189
imp 200 10
all 201
imp 202 10
+ 94 51
= 204 124
v n18
s 206
= 3 207
imp 208 10
all 209
imp 210 10
imp 211 87
all 212
all 213
v n16
s 215
s 216
* 217 28
s 218
= 132 219
imp 220 10
all 221
imp 222 10
* 2 219
+ 224 4
= 0 225
imp 226 10
all 227
imp 228 10
imp 229 10
imp 223 230
imp 231 10
imp 232 10
imp 214 233
imp 234 10
imp 235 10
imp 43 236
imp 237 10
imp 238 10
all 239
imp 240 10
imp 241 10
all 242
imp 243 10
v n17
= 3 245
imp 246 10
all 247
imp 248 10
imp 249 87
all 250
all 251
s 58
+ 253 2
v n15
s 255
* 256 28
s 257
= 254 258
imp 259 10
all 260
imp 261 10
* 2 258
+ 263 58
= 0 264
imp 265 10
all 266
imp 267 10
imp 268 10
imp 262 269
imp 270 10
imp 271 10
imp 252 272
imp 273 10
imp 274 10
imp 43 275
imp 276 10
imp 277 10
all 278
imp 279 10
imp 280 10
all 281
imp 282 10
= 3 14
imp 284 10
all 285
imp 286 10
imp 287 87
all 288
all 289
s 51
+ 291 2
* 92 28
s 293
= 292 294
imp 295 10
all 296
imp 297 10
* 2 294
+ 299 51
= 0 300
imp 301 10
all 302
imp 303 10
imp 304 10
imp 298 305
imp 306 10
imp 307 10
imp 290 308
imp 309 10
imp 310 10
imp 43 311
imp 312 10
imp 313 10
all 314
imp 315 10
imp 316 10
all 317
imp 318 10
* 28 2
* 320 58
= 321 0
imp 322 10
imp 319 323
imp 324 10
imp 325 10
imp 283 326
imp 327 10
imp 328 10
imp 244 329
imp 330 10
imp 331 10
imp 205 332
imp 333 10
imp 334 10
all 335
imp 336 10
imp 337 10
all 338
imp 339 10
imp 340 10
all 341
imp 342 10
imp 343 10
all 344
imp 345 10
imp 203 346
imp 347 10
imp 198 348
imp 349 10
= 58 320
imp 351 10
imp 350 352
imp 353 10
imp 354 10
imp 187 355
imp 356 10
imp 357 10
imp 162 358
imp 359 10
imp 360 10
imp 122 361
imp 362 10
imp 363 10
all 364
imp 365 10
imp 366 10
all 367
imp 368 10
imp 369 10
all 370
imp 371 10
imp 372 10
all 373
imp 374 10
* 2 28
= 51 376
imp 377 10
imp 375 378
imp 379 10
imp 380 10
imp 23 381
imp 382 10
imp 383 10
all 384
imp 385 10
imp 386 10
all 387
imp 388 10
= 0 376
imp 390 10
imp 375 391
imp 392 10
imp 393 10
imp 23 394
imp 395 10
imp 396 10
all 397
imp 398 10
imp 399 10
all 400
imp 401 10
= 28 2
imp 402 403
imp 389 404
all 405
all 406
all 407
all 408
all 409
all 410
= 166 30
imp 412 10
all 413
imp 414 10
+ 35 24
= 0 416
imp 417 10
all 418
imp 419 10
imp 420 10
imp 415 421
imp 422 10
= 292 30
imp 424 10
all 425
imp 426 10
+ 35 51
= 0 428
imp 429 10
all 430
imp 431 10
imp 432 10
imp 427 433
imp 434 10
= 50 24
imp 436 10
all 437
imp 438 10
* 291 58
s 440
= 3 441
imp 442 10
all 443
imp 444 10
* 2 441
+ 446 0
= 4 447
imp 448 10
all 449
imp 450 10
imp 451 10
imp 445 452
imp 453 10
* 5 188
s 455
= 3 456
imp 457 10
all 458
imp 459 10
* 2 456
+ 461 0
= 133 462
imp 463 10
all 464
imp 465 10
imp 466 10
imp 460 467
imp 468 10
= 93 258
imp 470 10
all 471
imp 472 10
+ 263 91
= 0 474
imp 475 10
all 476
imp 477 10
imp 478 10
imp 473 479
imp 480 10
imp 481 10
imp 252 482
imp 483 10
imp 484 10
imp 43 485
imp 486 10
imp 487 10
all 488
imp 489 10
imp 490 10
all 491
imp 492 10
s 124
+ 494 2
= 495 192
imp 496 10
all 497
imp 498 10
imp 499 197
= 199 124
imp 501 10
all 502
imp 503 10
= 204 216
v n21
s 506
= 3 507
imp 508 10
all 509
imp 510 10
imp 511 87
all 512
all 513
v n19
s 515
s 516
* 517 28
s 518
= 132 519
imp 520 10
all 521
imp 522 10
* 2 519
+ 524 4
= 0 525
imp 526 10
all 527
imp 528 10
imp 529 10
imp 523 530
imp 531 10
imp 532 10
imp 514 533
imp 534 10
imp 535 10
imp 43 536
imp 537 10
imp 538 10
all 539
imp 540 10
imp 541 10
all 542
imp 543 10
imp 544 329
imp 545 10
imp 546 10
imp 505 547
imp 548 10
imp 549 10
all 550
imp 551 10
imp 552 10
all 553
imp 554 10
imp 555 10
all 556
imp 557 10
imp 558 10
all 559
imp 560 10
imp 504 561
imp 562 10
imp 500 563
imp 564 10
imp 565 352
imp 566 10
imp 567 10
imp 187 568
imp 569 10
imp 570 10
imp 162 571
imp 572 10
imp 573 10
imp 493 574
imp 575 10
imp 576 10
all 577
imp 578 10
imp 579 10
all 580
imp 581 10
imp 582 10
all 583
imp 584 10
imp 585 10
all 586
imp 587 10
imp 588 391
imp 589 10
imp 590 10
imp 469 591
imp 592 10
imp 593 10
all 594
imp 595 10
imp 596 10
all 597
imp 598 10
+ 0 28
s 600
+ 601 2
s 291
* 603 58
s 604
= 602 605
imp 606 10
all 607
imp 608 10
* 2 605
+ 610 600
= 4 611
imp 612 10
all 613
imp 614 10
imp 615 10
imp 609 616
imp 617 10
imp 618 10
imp 599 619
imp 620 10
imp 621 10
imp 454 622
imp 623 10
imp 624 10
all 625
imp 626 10
imp 627 10
all 628
imp 629 10
imp 439 630
all 631
imp 632 10
imp 435 633
imp 634 10
imp 635 10
imp 423 636
imp 637 10
imp 638 10
all 639
imp 640 10
imp 641 10
all 642
imp 643 10
imp 644 197
all 645
all 646
all 647
all 648
s 253
* 650 28
s 651
= 292 652
imp 653 10
all 654
imp 655 10
* 2 652
+ 657 51
= 0 658
imp 659 10
all 660
imp 661 10
imp 662 10
imp 656 663
imp 664 10
= 50 5
imp 666 10
all 667
imp 668 10
* 5 133
s 670
= 3 671
imp 672 10
all 673
imp 674 10
* 2 671
+ 676 0
= 94 677
imp 678 10
all 679
imp 680 10
imp 681 10
imp 675 682
imp 683 10
= 3 206
imp 685 10
all 686
imp 687 10
imp 688 87
all 689
all 690
* 216 28
s 692
= 93 693
imp 694 10
all 695
imp 696 10
* 2 693
+ 698 91
= 0 699
imp 700 10
all 701
imp 702 10
imp 703 10
imp 697 704
imp 705 10
imp 706 10
imp 691 707
imp 708 10
imp 709 10
imp 43 710
imp 711 10
imp 712 10
all 713
imp 714 10
imp 715 10
all 716
imp 717 10
s 44
s 719
+ 720 2
= 721 192
imp 722 10
all 723
imp 724 10
imp 725 197
= 199 719
imp 727 10
all 728
imp 729 10
s 245
= 204 731
v n22
s 733
= 3 734
imp 735 10
all 736
imp 737 10
imp 738 87
all 739
all 740
v n20
s 742
s 743
* 744 28
s 745
= 132 746
imp 747 10
all 748
imp 749 10
* 2 746
+ 751 4
= 0 752
imp 753 10
all 754
imp 755 10
imp 756 10
imp 750 757
imp 758 10
imp 759 10
imp 741 760
imp 761 10
imp 762 10
imp 43 763
imp 764 10
imp 765 10
all 766
imp 767 10
imp 768 10
all 769
imp 770 10
imp 771 329
imp 772 10
imp 773 10
imp 732 774
imp 775 10
imp 776 10
all 777
imp 778 10
imp 779 10
all 780
imp 781 10
imp 782 10
all 783
imp 784 10
imp 785 10
all 786
imp 787 10
imp 730 788
imp 789 10
imp 726 790
imp 791 10
imp 792 352
imp 793 10
imp 794 10
imp 187 795
imp 796 10
imp 797 10
imp 162 798
imp 799 10
imp 800 10
imp 718 801
imp 802 10
imp 803 10
all 804
imp 805 10
imp 806 10
all 807
imp 808 10
imp 809 10
all 810
imp 811 10
imp 812 10
all 813
imp 814 10
imp 815 391
imp 816 10
imp 817 10
imp 684 818
imp 819 10
imp 820 10
all 821
imp 822 10
imp 823 10
all 824
imp 825 10
imp 826 619
imp 827 10
imp 828 10
imp 454 829
imp 830 10
imp 831 10
all 832
imp 833 10
imp 834 10
all 835
imp 836 10
imp 669 837
all 838
imp 839 10
imp 665 840
imp 841 10
imp 842 10
imp 423 843
imp 844 10
imp 845 10
all 846
imp 847 10
imp 848 10
all 849
imp 850 10
= 254 294
imp 852 10
all 853
imp 854 10
+ 299 58
= 0 856
imp 857 10
all 858
imp 859 10
imp 860 10
imp 855 861
imp 862 10
= 50 6
imp 864 10
all 865
imp 866 10
* 5 123
s 868
= 3 869
imp 870 10
all 871
imp 872 10
* 2 869
+ 874 0
= 44 875
imp 876 10
all 877
imp 878 10
imp 879 10
imp 873 880
imp 881 10
= 3 742
imp 883 10
all 884
imp 885 10
imp 886 87
all 887
all 888
* 207 28
s 890
= 93 891
imp 892 10
all 893
imp 894 10
* 2 891
+ 896 91
= 0 897
imp 898 10
all 899
imp 900 10
imp 901 10
imp 895 902
imp 903 10
imp 904 10
imp 889 905
imp 906 10
imp 907 10
imp 43 908
imp 909 10
imp 910 10
all 911
imp 912 10
imp 913 10
all 914
imp 915 10
+ 217 2
= 917 192
imp 918 10
all 919
imp 920 10
imp 921 197
= 199 216
imp 923 10
all 924
imp 925 10
= 204 516
v n24
s 928
= 3 929
imp 930 10
all 931
imp 932 10
imp 933 87
all 934
all 935
s 734
* 937 28
s 938
= 132 939
imp 940 10
all 941
imp 942 10
* 2 939
+ 944 4
= 0 945
imp 946 10
all 947
imp 948 10
imp 949 10
imp 943 950
imp 951 10
imp 952 10
imp 936 953
imp 954 10
imp 955 10
imp 43 956
imp 957 10
imp 958 10
all 959
imp 960 10
imp 961 10
all 962
imp 963 10
imp 964 329
imp 965 10
imp 966 10
imp 927 967
imp 968 10
imp 969 10
all 970
imp 971 10
imp 972 10
all 973
imp 974 10
imp 975 10
all 976
imp 977 10
imp 978 10
all 979
imp 980 10
imp 926 981
imp 982 10
imp 922 983
imp 984 10
imp 985 352
imp 986 10
imp 987 10
imp 187 988
imp 989 10
imp 990 10
imp 162 991
imp 992 10
imp 993 10
imp 916 994
imp 995 10
imp 996 10
all 997
imp 998 10
imp 999 10
all 1000
imp 1001 10
imp 1002 10
all 1003
imp 1004 10
imp 1005 10
all 1006
imp 1007 10
imp 1008 391
imp 1009 10
imp 1010 10
imp 882 1011
imp 1012 10
imp 1013 10
all 1014
imp 1015 10
imp 1016 10
all 1017
imp 1018 10
imp 1019 619
imp 1020 10
imp 1021 10
imp 454 1022
imp 1023 10
imp 1024 10
all 1025
imp 1026 10
imp 1027 10
all 1028
imp 1029 10
imp 867 1030
all 1031
imp 1032 10
imp 863 1033
imp 1034 10
imp 1035 10
imp 423 1036
imp 1037 10
imp 1038 10
all 1039
imp 1040 10
imp 1041 10
all 1042
imp 1043 10
* 92 14
s 1045
= 3 1046
imp 1047 10
all 1048
imp 1049 10
* 2 1046
+ 1051 0
= 192 1052
imp 1053 10
all 1054
imp 1055 10
imp 1056 10
imp 1050 1057
imp 1058 10
= 3 255
imp 1060 10
all 1061
imp 1062 10
imp 1063 87
all 1064
all 1065
* 124 28
s 1067
= 93 1068
imp 1069 10
all 1070
imp 1071 10
* 2 1068
+ 1073 91
= 0 1074
imp 1075 10
all 1076
imp 1077 10
imp 1078 10
imp 1072 1079
imp 1080 10
imp 1081 10
imp 1066 1082
imp 1083 10
imp 1084 10
imp 43 1085
imp 1086 10
imp 1087 10
all 1088
imp 1089 10
imp 1090 10
all 1091
imp 1092 10
= 3 719
imp 1094 10
all 1095
imp 1096 10
imp 1097 87
all 1098
all 1099
s 95
* 1101 28
s 1102
= 132 1103
imp 1104 10
all 1105
imp 1106 10
* 2 1103
+ 1108 4
= 0 1109
imp 1110 10
all 1111
imp 1112 10
imp 1113 10
imp 1107 1114
imp 1115 10
imp 1116 10
imp 1100 1117
imp 1118 10
imp 1119 10
imp 43 1120
imp 1121 10
imp 1122 10
all 1123
imp 1124 10
imp 1125 10
all 1126
imp 1127 10
+ 135 2
= 1129 188
imp 1130 10
all 1131
imp 1132 10
imp 1133 197
+ 188 2
= 1135 134
imp 1136 10
all 1137
imp 1138 10
+ 123 51
= 1140 719
= 3 516
imp 1142 10
all 1143
imp 1144 10
imp 1145 87
all 1146
all 1147
s 731
* 1149 28
s 1150
= 132 1151
imp 1152 10
all 1153
imp 1154 10
* 2 1151
+ 1156 4
= 0 1157
imp 1158 10
all 1159
imp 1160 10
imp 1161 10
imp 1155 1162
imp 1163 10
imp 1164 10
imp 1148 1165
imp 1166 10
imp 1167 10
imp 43 1168
imp 1169 10
imp 1170 10
all 1171
imp 1172 10
imp 1173 10
all 1174
imp 1175 10
= 254 693
imp 1177 10
all 1178
imp 1179 10
+ 698 58
= 0 1181
imp 1182 10
all 1183
imp 1184 10
imp 1185 10
imp 1180 1186
imp 1187 10
imp 1188 10
imp 691 1189
imp 1190 10
imp 1191 10
imp 43 1192
imp 1193 10
imp 1194 10
all 1195
imp 1196 10
imp 1197 10
all 1198
imp 1199 10
imp 1200 326
imp 1201 10
imp 1202 10
imp 1176 1203
imp 1204 10
imp 1205 10
imp 1141 1206
imp 1207 10
imp 1208 10
all 1209
imp 1210 10
imp 1211 10
all 1212
imp 1213 10
imp 1214 10
all 1215
imp 1216 10
imp 1217 10
all 1218
imp 1219 10
imp 1139 1220
imp 1221 10
imp 1134 1222
imp 1223 10
imp 1224 352
imp 1225 10
imp 1226 10
imp 187 1227
imp 1228 10
imp 1229 10
imp 1128 1230
imp 1231 10
imp 1232 10
imp 1093 1233
imp 1234 10
imp 1235 10
all 1236
imp 1237 10
imp 1238 10
all 1239
imp 1240 10
imp 1241 10
all 1242
imp 1243 10
imp 1244 10
all 1245
imp 1246 10
imp 1247 391
imp 1248 10
imp 1249 10
imp 1059 1250
imp 1251 10
imp 1252 10
all 1253
imp 1254 10
imp 1255 10
all 1256
imp 1257 10
+ 28 2
= 0 1259
imp 1260 10
imp 1258 1261
imp 1262 10
imp 1263 10
imp 1044 1264
imp 1265 10
imp 1266 10
all 1267
imp 1268 10
imp 1269 10
all 1270
imp 1271 10
imp 851 1272
all 1273
all 1274
all 1275
all 1276
all 1277
* 5 28
s 1279
= 254 1280
imp 1281 10
all 1282
imp 1283 10
* 2 1280
+ 1285 58
= 0 1286
imp 1287 10
all 1288
imp 1289 10
imp 1290 10
imp 1284 1291
imp 1292 10
= 50 91
imp 1294 10
all 1295
imp 1296 10
* 5 94
s 1298
= 3 1299
imp 1300 10
all 1301
imp 1302 10
* 2 1299
+ 1304 0
= 123 1305
imp 1306 10
all 1307
imp 1308 10
imp 1309 10
imp 1303 1310
imp 1311 10
= 3 515
imp 1313 10
all 1314
imp 1315 10
imp 1316 87
all 1317
all 1318
* 731 28
s 1320
= 93 1321
imp 1322 10
all 1323
imp 1324 10
* 2 1321
+ 1326 91
= 0 1327
imp 1328 10
all 1329
imp 1330 10
imp 1331 10
imp 1325 1332
imp 1333 10
imp 1334 10
imp 1319 1335
imp 1336 10
imp 1337 10
imp 43 1338
imp 1339 10
imp 1340 10
all 1341
imp 1342 10
imp 1343 10
all 1344
imp 1345 10
s 256
+ 1347 2
= 1348 192
imp 1349 10
all 1350
imp 1351 10
imp 1352 197
= 199 256
imp 1354 10
all 1355
imp 1356 10
= 204 207
v n23
s 1359
= 3 1360
imp 1361 10
all 1362
imp 1363 10
imp 1364 87
all 1365
all 1366
s 507
* 1368 28
s 1369
= 132 1370
imp 1371 10
all 1372
imp 1373 10
* 2 1370
+ 1375 4
= 0 1376
imp 1377 10
all 1378
imp 1379 10
imp 1380 10
imp 1374 1381
imp 1382 10
imp 1383 10
imp 1367 1384
imp 1385 10
imp 1386 10
imp 43 1387
imp 1388 10
imp 1389 10
all 1390
imp 1391 10
imp 1392 10
all 1393
imp 1394 10
imp 1395 329
imp 1396 10
imp 1397 10
imp 1358 1398
imp 1399 10
imp 1400 10
all 1401
imp 1402 10
imp 1403 10
all 1404
imp 1405 10
imp 1406 10
all 1407
imp 1408 10
imp 1409 10
all 1410
imp 1411 10
imp 1357 1412
imp 1413 10
imp 1353 1414
imp 1415 10
imp 1416 352
imp 1417 10
imp 1418 10
imp 187 1419
imp 1420 10
imp 1421 10
imp 162 1422
imp 1423 10
imp 1424 10
imp 1346 1425
imp 1426 10
imp 1427 10
all 1428
imp 1429 10
imp 1430 10
all 1431
imp 1432 10
imp 1433 10
all 1434
imp 1435 10
imp 1436 10
all 1437
imp 1438 10
imp 1439 391
imp 1440 10
imp 1441 10
imp 1312 1442
imp 1443 10
imp 1444 10
all 1445
imp 1446 10
imp 1447 10
all 1448
imp 1449 10
imp 1450 619
imp 1451 10
imp 1452 10
imp 454 1453
imp 1454 10
imp 1455 10
all 1456
imp 1457 10
imp 1458 10
all 1459
imp 1460 10
imp 1297 1461
all 1462
imp 1463 10
imp 1293 1464
imp 1465 10
imp 1466 10
imp 423 1467
imp 1468 10
imp 1469 10
all 1470
imp 1471 10
imp 1472 10
all 1473
imp 1474 10
= 292 1280
imp 1476 10
all 1477
imp 1478 10
+ 1285 51
= 0 1480
imp 1481 10
all 1482
imp 1483 10
imp 1484 10
imp 1479 1485
imp 1486 10
imp 1487 1464
imp 1488 10
imp 1489 10
imp 423 1490
imp 1491 10
imp 1492 10
all 1493
imp 1494 10
imp 1495 10
all 1496
imp 1497 10
imp 1498 403
imp 1475 1499
all 1500
all 1501
all 1502
all 1503
all 1504
all 1505
imp 1278 1506
imp 649 1507
imp 411 1508"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n3
s 22
+ 23 2
= 24 6
imp 25 8
all 26
imp 27 8
+ 13 22
= 12 29
imp 30 8
all 31
imp 32 8
imp 33 8
imp 28 34
imp 35 8
s 4
+ 37 2
= 38 0
imp 39 8
all 40
imp 41 8
s 12
+ 43 2
v n4
* 23 45
s 46
= 44 47
imp 48 8
all 49
imp 50 8
v n5
* 2 47
+ 53 12
= 52 54
imp 55 8
all 56
imp 57 8
imp 58 8
imp 51 59
imp 60 8
s 52
v n10
* 62 63
s 64
= 44 65
imp 66 8
all 67
imp 68 8
v n11
* 2 65
+ 71 12
= 70 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 69 77
imp 78 8
s 1
+ 80 2
= 81 6
imp 82 8
all 83
imp 84 8
+ 13 1
= 12 86
imp 87 8
all 88
imp 89 8
imp 90 8
imp 85 91
imp 92 8
v n17
= 44 94
imp 95 8
all 96
imp 97 8
* 43 22
s 99
= 38 100
imp 101 8
all 102
imp 103 8
* 2 100
+ 105 4
= 45 106
imp 107 8
all 108
imp 109 8
imp 110 8
imp 104 111
imp 112 8
* 43 4
s 114
+ 115 2
s 43
* 117 22
s 118
= 116 119
imp 120 8
all 121
imp 122 8
* 2 119
+ 124 114
= 45 125
imp 126 8
all 127
imp 128 8
imp 129 8
imp 123 130
imp 131 8
imp 113 132
imp 98 133
all 134
all 135
v n6
s 137
+ 138 2
v n15
s 140
* 141 4
s 142
= 139 143
imp 144 8
all 145
imp 146 8
* 2 143
+ 148 137
= 12 149
imp 150 8
all 151
imp 152 8
imp 153 8
imp 147 154
imp 155 8
imp 156 8
imp 136 157
imp 158 8
imp 159 8
imp 93 160
imp 161 8
imp 162 8
all 163
imp 164 8
imp 165 8
all 166
imp 167 8
v n13
s 169
= 44 170
imp 171 8
all 172
imp 173 8
imp 174 133
all 175
all 176
+ 62 2
s 70
s 179
* 180 4
s 181
= 178 182
imp 183 8
all 184
imp 185 8
* 2 182
+ 187 52
= 12 188
imp 189 8
all 190
imp 191 8
imp 192 8
imp 186 193
imp 194 8
imp 195 8
imp 177 196
imp 197 8
imp 198 8
imp 93 199
imp 200 8
imp 201 8
all 202
imp 203 8
imp 204 8
all 205
imp 206 8
= 12 0
= 4 0
imp 208 209
= 3 22
imp 211 8
all 212
imp 213 8
= 38 45
imp 215 8
all 216
imp 217 8
* 22 12
+ 219 2
= 220 45
imp 221 8
imp 218 222
imp 223 8
imp 224 8
all 225
imp 226 8
imp 214 227
imp 228 8
imp 210 229
imp 230 8
s 170
+ 232 2
v n9
= 233 234
imp 235 8
all 236
imp 237 8
= 2 0
imp 238 239
+ 234 2
= 241 170
imp 242 8
all 243
imp 244 8
v n12
+ 246 22
v n16
s 248
= 247 249
v n21
s 251
= 44 252
imp 253 8
all 254
imp 255 8
imp 256 133
all 257
all 258
v n19
s 260
s 261
* 262 4
s 263
= 178 264
imp 265 8
all 266
imp 267 8
* 2 264
+ 269 52
= 12 270
imp 271 8
all 272
imp 273 8
imp 274 8
imp 268 275
imp 276 8
imp 277 8
imp 259 278
imp 279 8
imp 280 8
imp 93 281
imp 282 8
imp 283 8
all 284
imp 285 8
imp 286 8
all 287
imp 288 8
s 45
+ 290 2
= 291 143
imp 292 8
all 293
imp 294 8
+ 148 45
= 12 296
imp 297 8
all 298
imp 299 8
imp 300 8
imp 295 301
imp 302 8
imp 303 8
imp 136 304
imp 305 8
imp 306 8
imp 93 307
imp 308 8
imp 309 8
all 310
imp 311 8
imp 312 8
all 313
imp 314 8
v n8
= 44 316
imp 317 8
all 318
imp 319 8
imp 320 133
all 321
all 322
* 138 4
s 324
= 24 325
imp 326 8
all 327
imp 328 8
* 2 325
+ 330 22
= 12 331
imp 332 8
all 333
imp 334 8
imp 335 8
imp 329 336
imp 337 8
imp 338 8
imp 323 339
imp 340 8
imp 341 8
imp 93 342
imp 343 8
imp 344 8
all 345
imp 346 8
imp 347 8
all 348
imp 349 8
* 4 2
* 351 45
= 352 12
imp 353 8
imp 350 354
imp 355 8
imp 356 8
imp 315 357
imp 358 8
imp 359 8
imp 289 360
imp 361 8
imp 362 8
imp 250 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
imp 371 8
all 372
imp 373 8
imp 374 8
all 375
imp 376 8
imp 245 377
imp 378 8
imp 240 379
imp 380 8
= 45 351
imp 382 8
imp 381 383
imp 384 8
imp 385 8
imp 231 386
imp 387 8
imp 388 8
imp 207 389
imp 390 8
imp 391 8
imp 168 392
imp 393 8
imp 394 8
all 395
imp 396 8
imp 397 8
all 398
imp 399 8
imp 400 8
all 401
imp 402 8
imp 403 8
all 404
imp 405 8
* 2 4
= 12 407
imp 408 8
imp 406 409
imp 410 8
imp 411 8
imp 79 412
imp 413 8
imp 414 8
all 415
imp 416 8
imp 417 8
all 418
imp 419 8
+ 12 4
s 421
+ 422 2
s 23
* 424 45
s 425
= 423 426
imp 427 8
all 428
imp 429 8
* 2 426
+ 431 421
= 52 432
imp 433 8
all 434
imp 435 8
imp 436 8
imp 430 437
imp 438 8
imp 439 8
imp 420 440
imp 441 8
imp 442 8
imp 61 443
imp 444 8
imp 445 8
all 446
imp 447 8
imp 448 8
all 449
imp 450 8
imp 42 451
all 452
imp 453 8
imp 36 454
imp 455 8
imp 456 8
imp 21 457
imp 458 8
imp 459 8
all 460
imp 461 8
imp 462 8
all 463
imp 464 8
imp 465 239
all 466
all 467
all 468
all 469
imp 470 470
s 290
* 472 4
s 473
= 24 474
imp 475 8
all 476
imp 477 8
* 2 474
+ 479 22
= 12 480
imp 481 8
all 482
imp 483 8
imp 484 8
imp 478 485
imp 486 8
= 38 62
imp 488 8
all 489
imp 490 8
* 62 70
s 492
= 44 493
imp 494 8
all 495
imp 496 8
* 2 493
+ 498 12
= 246 499
imp 500 8
all 501
imp 502 8
imp 503 8
imp 497 504
imp 505 8
v n18
= 44 507
imp 508 8
all 509
imp 510 8
imp 511 133
all 512
all 513
* 249 4
s 515
= 139 516
imp 517 8
all 518
imp 519 8
* 2 516
+ 521 137
= 12 522
imp 523 8
all 524
imp 525 8
imp 526 8
imp 520 527
imp 528 8
imp 529 8
imp 514 530
imp 531 8
imp 532 8
imp 93 533
imp 534 8
imp 535 8
all 536
imp 537 8
imp 538 8
all 539
imp 540 8
v n14
s 542
s 543
+ 544 2
= 545 234
imp 546 8
all 547
imp 548 8
imp 549 239
= 241 543
imp 551 8
all 552
imp 553 8
s 94
= 247 555
v n22
s 557
= 44 558
imp 559 8
all 560
imp 561 8
imp 562 133
all 563
all 564
v n20
s 566
s 567
* 568 4
s 569
= 178 570
imp 571 8
all 572
imp 573 8
* 2 570
+ 575 52
= 12 576
imp 577 8
all 578
imp 579 8
imp 580 8
imp 574 581
imp 582 8
imp 583 8
imp 565 584
imp 585 8
imp 586 8
imp 93 587
imp 588 8
imp 589 8
all 590
imp 591 8
imp 592 8
all 593
imp 594 8
imp 595 360
imp 596 8
imp 597 8
imp 556 598
imp 599 8
imp 600 8
all 601
imp 602 8
imp 603 8
all 604
imp 605 8
imp 606 8
all 607
imp 608 8
imp 609 8
all 610
imp 611 8
imp 554 612
imp 613 8
imp 550 614
imp 615 8
imp 616 383
imp 617 8
imp 618 8
imp 231 619
imp 620 8
imp 621 8
imp 207 622
imp 623 8
imp 624 8
imp 541 625
imp 626 8
imp 627 8
all 628
imp 629 8
imp 630 8
all 631
imp 632 8
imp 633 8
all 634
imp 635 8
imp 636 8
all 637
imp 638 8
imp 639 409
imp 640 8
imp 641 8
imp 506 642
imp 643 8
imp 644 8
all 645
imp 646 8
imp 647 8
all 648
imp 649 8
imp 650 440
imp 651 8
imp 652 8
imp 61 653
imp 654 8
imp 655 8
all 656
imp 657 8
imp 658 8
all 659
imp 660 8
imp 491 661
all 662
imp 663 8
imp 487 664
imp 665 8
imp 666 8
imp 21 667
imp 668 8
imp 669 8
all 670
imp 671 8
imp 672 8
all 673
imp 674 8
= 291 325
imp 676 8
all 677
imp 678 8
+ 330 45
= 12 680
imp 681 8
all 682
imp 683 8
imp 684 8
imp 679 685
imp 686 8
v n7
= 38 688
imp 689 8
all 690
imp 691 8
* 62 169
s 693
= 44 694
imp 695 8
all 696
imp 697 8
* 2 694
+ 699 12
= 542 700
imp 701 8
all 702
imp 703 8
imp 704 8
imp 698 705
imp 706 8
= 44 566
imp 708 8
all 709
imp 710 8
imp 711 133
all 712
all 713
s 507
* 715 4
s 716
= 139 717
imp 718 8
all 719
imp 720 8
* 2 717
+ 722 137
= 12 723
imp 724 8
all 725
imp 726 8
imp 727 8
imp 721 728
imp 729 8
imp 730 8
imp 714 731
imp 732 8
imp 733 8
imp 93 734
imp 735 8
imp 736 8
all 737
imp 738 8
imp 739 8
all 740
imp 741 8
s 249
+ 743 2
= 744 234
imp 745 8
all 746
imp 747 8
imp 748 239
= 241 249
imp 750 8
all 751
imp 752 8
= 247 261
v n24
s 755
= 44 756
imp 757 8
all 758
imp 759 8
imp 760 133
all 761
all 762
s 558
* 764 4
s 765
= 178 766
imp 767 8
all 768
imp 769 8
* 2 766
+ 771 52
= 12 772
imp 773 8
all 774
imp 775 8
imp 776 8
imp 770 777
imp 778 8
imp 779 8
imp 763 780
imp 781 8
imp 782 8
imp 93 783
imp 784 8
imp 785 8
all 786
imp 787 8
imp 788 8
all 789
imp 790 8
imp 791 360
imp 792 8
imp 793 8
imp 754 794
imp 795 8
imp 796 8
all 797
imp 798 8
imp 799 8
all 800
imp 801 8
imp 802 8
all 803
imp 804 8
imp 805 8
all 806
imp 807 8
imp 753 808
imp 809 8
imp 749 810
imp 811 8
imp 812 383
imp 813 8
imp 814 8
imp 231 815
imp 816 8
imp 817 8
imp 207 818
imp 819 8
imp 820 8
imp 742 821
imp 822 8
imp 823 8
all 824
imp 825 8
imp 826 8
all 827
imp 828 8
imp 829 8
all 830
imp 831 8
imp 832 8
all 833
imp 834 8
imp 835 409
imp 836 8
imp 837 8
imp 707 838
imp 839 8
imp 840 8
all 841
imp 842 8
imp 843 8
all 844
imp 845 8
imp 846 440
imp 847 8
imp 848 8
imp 61 849
imp 850 8
imp 851 8
all 852
imp 853 8
imp 854 8
all 855
imp 856 8
imp 692 857
all 858
imp 859 8
imp 687 860
imp 861 8
imp 862 8
imp 21 863
imp 864 8
imp 865 8
all 866
imp 867 8
imp 868 8
all 869
imp 870 8
* 138 316
s 872
= 44 873
imp 874 8
all 875
imp 876 8
* 2 873
+ 878 12
= 234 879
imp 880 8
all 881
imp 882 8
imp 883 8
imp 877 884
imp 885 8
= 44 140
imp 887 8
all 888
imp 889 8
imp 890 133
all 891
all 892
* 170 4
s 894
= 139 895
imp 896 8
all 897
imp 898 8
* 2 895
+ 900 137
= 12 901
imp 902 8
all 903
imp 904 8
imp 905 8
imp 899 906
imp 907 8
imp 908 8
imp 893 909
imp 910 8
imp 911 8
imp 93 912
imp 913 8
imp 914 8
all 915
imp 916 8
imp 917 8
all 918
imp 919 8
= 44 543
imp 921 8
all 922
imp 923 8
imp 924 133
all 925
all 926
s 246
s 928
* 929 4
s 930
= 178 931
imp 932 8
all 933
imp 934 8
* 2 931
+ 936 52
= 12 937
imp 938 8
all 939
imp 940 8
imp 941 8
imp 935 942
imp 943 8
imp 944 8
imp 927 945
imp 946 8
imp 947 8
imp 93 948
imp 949 8
imp 950 8
all 951
imp 952 8
imp 953 8
all 954
imp 955 8
+ 180 2
= 957 63
imp 958 8
all 959
imp 960 8
imp 961 239
+ 63 2
= 963 179
imp 964 8
all 965
imp 966 8
+ 169 22
= 968 543
= 44 261
imp 970 8
all 971
imp 972 8
imp 973 133
all 974
all 975
s 555
* 977 4
s 978
= 178 979
imp 980 8
all 981
imp 982 8
* 2 979
+ 984 52
= 12 985
imp 986 8
all 987
imp 988 8
imp 989 8
imp 983 990
imp 991 8
imp 992 8
imp 976 993
imp 994 8
imp 995 8
imp 93 996
imp 997 8
imp 998 8
all 999
imp 1000 8
imp 1001 8
all 1002
imp 1003 8
= 291 516
imp 1005 8
all 1006
imp 1007 8
+ 521 45
= 12 1009
imp 1010 8
all 1011
imp 1012 8
imp 1013 8
imp 1008 1014
imp 1015 8
imp 1016 8
imp 514 1017
imp 1018 8
imp 1019 8
imp 93 1020
imp 1021 8
imp 1022 8
all 1023
imp 1024 8
imp 1025 8
all 1026
imp 1027 8
imp 1028 357
imp 1029 8
imp 1030 8
imp 1004 1031
imp 1032 8
imp 1033 8
imp 969 1034
imp 1035 8
imp 1036 8
all 1037
imp 1038 8
imp 1039 8
all 1040
imp 1041 8
imp 1042 8
all 1043
imp 1044 8
imp 1045 8
all 1046
imp 1047 8
imp 967 1048
imp 1049 8
imp 962 1050
imp 1051 8
imp 1052 383
imp 1053 8
imp 1054 8
imp 231 1055
imp 1056 8
imp 1057 8
imp 956 1058
imp 1059 8
imp 1060 8
imp 920 1061
imp 1062 8
imp 1063 8
all 1064
imp 1065 8
imp 1066 8
all 1067
imp 1068 8
imp 1069 8
all 1070
imp 1071 8
imp 1072 8
all 1073
imp 1074 8
imp 1075 409
imp 1076 8
imp 1077 8
imp 886 1078
imp 1079 8
imp 1080 8
all 1081
imp 1082 8
imp 1083 8
all 1084
imp 1085 8
+ 4 2
= 12 1087
imp 1088 8
imp 1086 1089
imp 1090 8
imp 1091 8
imp 871 1092
imp 1093 8
imp 1094 8
all 1095
imp 1096 8
imp 1097 8
all 1098
imp 1099 8
imp 675 1100
all 1101
all 1102
all 1103
all 1104
all 1105
imp 1106 1106
* 62 688
s 1108
= 44 1109
imp 1110 8
all 1111
imp 1112 8
* 2 1109
+ 1114 12
= 316 1115
imp 1116 8
all 1117
imp 1118 8
imp 1119 8
imp 1113 1120
imp 1121 8
= 44 542
imp 1123 8
all 1124
imp 1125 8
imp 1126 133
all 1127
all 1128
* 928 4
s 1130
= 139 1131
imp 1132 8
all 1133
imp 1134 8
* 2 1131
+ 1136 137
= 12 1137
imp 1138 8
all 1139
imp 1140 8
imp 1141 8
imp 1135 1142
imp 1143 8
imp 1144 8
imp 1129 1145
imp 1146 8
imp 1147 8
imp 93 1148
imp 1149 8
imp 1150 8
all 1151
imp 1152 8
imp 1153 8
all 1154
imp 1155 8
s 63
s 1157
+ 1158 2
= 1159 234
imp 1160 8
all 1161
imp 1162 8
imp 1163 239
= 241 1157
imp 1165 8
all 1166
imp 1167 8
= 247 170
= 44 715
imp 1170 8
all 1171
imp 1172 8
imp 1173 133
all 1174
all 1175
* 743 4
s 1177
= 178 1178
imp 1179 8
all 1180
imp 1181 8
* 2 1178
+ 1183 52
= 12 1184
imp 1185 8
all 1186
imp 1187 8
imp 1188 8
imp 1182 1189
imp 1190 8
imp 1191 8
imp 1176 1192
imp 1193 8
imp 1194 8
imp 93 1195
imp 1196 8
imp 1197 8
all 1198
imp 1199 8
imp 1200 8
all 1201
imp 1202 8
imp 1203 360
imp 1204 8
imp 1205 8
imp 1169 1206
imp 1207 8
imp 1208 8
all 1209
imp 1210 8
imp 1211 8
all 1212
imp 1213 8
imp 1214 8
all 1215
imp 1216 8
imp 1217 8
all 1218
imp 1219 8
imp 1168 1220
imp 1221 8
imp 1164 1222
imp 1223 8
imp 1224 383
imp 1225 8
imp 1226 8
imp 231 1227
imp 1228 8
imp 1229 8
imp 207 1230
imp 1231 8
imp 1232 8
imp 1156 1233
imp 1234 8
imp 1235 8
all 1236
imp 1237 8
imp 1238 8
all 1239
imp 1240 8
imp 1241 8
all 1242
imp 1243 8
imp 1244 8
all 1245
imp 1246 8
= 22 407
imp 1248 8
imp 1247 1249
imp 1250 8
imp 1251 8
imp 1122 1252
imp 1253 8
imp 1254 8
all 1255
imp 1256 8
imp 1257 8
all 1258
imp 1259 8
imp 1247 409
imp 1261 8
imp 1262 8
imp 1122 1263
imp 1264 8
imp 1265 8
all 1266
imp 1267 8
imp 1268 8
all 1269
imp 1270 8
= 4 2
imp 1271 1272
imp 1260 1273
all 1274
all 1275
all 1276
all 1277
all 1278
all 1279
imp 1280 1280
* 62 4
s 1282
= 291 1283
imp 1284 8
all 1285
imp 1286 8
* 2 1283
+ 1288 45
= 12 1289
imp 1290 8
all 1291
imp 1292 8
imp 1293 8
imp 1287 1294
imp 1295 8
= 38 137
imp 1297 8
all 1298
imp 1299 8
* 62 246
s 1301
= 44 1302
imp 1303 8
all 1304
imp 1305 8
* 2 1302
+ 1307 12
= 169 1308
imp 1309 8
all 1310
imp 1311 8
imp 1312 8
imp 1306 1313
imp 1314 8
= 44 260
imp 1316 8
all 1317
imp 1318 8
imp 1319 133
all 1320
all 1321
* 555 4
s 1323
= 139 1324
imp 1325 8
all 1326
imp 1327 8
* 2 1324
+ 1329 137
= 12 1330
imp 1331 8
all 1332
imp 1333 8
imp 1334 8
imp 1328 1335
imp 1336 8
imp 1337 8
imp 1322 1338
imp 1339 8
imp 1340 8
imp 93 1341
imp 1342 8
imp 1343 8
all 1344
imp 1345 8
imp 1346 8
all 1347
imp 1348 8
s 141
+ 1350 2
= 1351 234
imp 1352 8
all 1353
imp 1354 8
imp 1355 239
= 241 141
imp 1357 8
all 1358
imp 1359 8
= 247 715
v n23
s 1362
= 44 1363
imp 1364 8
all 1365
imp 1366 8
imp 1367 133
all 1368
all 1369
s 252
* 1371 4
s 1372
= 178 1373
imp 1374 8
all 1375
imp 1376 8
* 2 1373
+ 1378 52
= 12 1379
imp 1380 8
all 1381
imp 1382 8
imp 1383 8
imp 1377 1384
imp 1385 8
imp 1386 8
imp 1370 1387
imp 1388 8
imp 1389 8
imp 93 1390
imp 1391 8
imp 1392 8
all 1393
imp 1394 8
imp 1395 8
all 1396
imp 1397 8
imp 1398 360
imp 1399 8
imp 1400 8
imp 1361 1401
imp 1402 8
imp 1403 8
all 1404
imp 1405 8
imp 1406 8
all 1407
imp 1408 8
imp 1409 8
all 1410
imp 1411 8
imp 1412 8
all 1413
imp 1414 8
imp 1360 1415
imp 1416 8
imp 1356 1417
imp 1418 8
imp 1419 383
imp 1420 8
imp 1421 8
imp 231 1422
imp 1423 8
imp 1424 8
imp 207 1425
imp 1426 8
imp 1427 8
imp 1349 1428
imp 1429 8
imp 1430 8
all 1431
imp 1432 8
imp 1433 8
all 1434
imp 1435 8
imp 1436 8
all 1437
imp 1438 8
imp 1439 8
all 1440
imp 1441 8
imp 1442 409
imp 1443 8
imp 1444 8
imp 1315 1445
imp 1446 8
imp 1447 8
all 1448
imp 1449 8
imp 1450 8
all 1451
imp 1452 8
imp 1453 440
imp 1454 8
imp 1455 8
imp 61 1456
imp 1457 8
imp 1458 8
all 1459
imp 1460 8
imp 1461 8
all 1462
imp 1463 8
imp 1300 1464
all 1465
imp 1466 8
imp 1296 1467
imp 1468 8
imp 1469 8
imp 21 1470
imp 1471 8
imp 1472 8
all 1473
imp 1474 8
imp 1475 8
all 1476
imp 1477 8
= 24 1283
imp 1479 8
all 1480
imp 1481 8
+ 1288 22
= 12 1483
imp 1484 8
all 1485
imp 1486 8
imp 1487 8
imp 1482 1488
imp 1489 8
imp 1490 1467
imp 1491 8
imp 1492 8
imp 21 1493
imp 1494 8
imp 1495 8
all 1496
imp 1497 8
imp 1498 8
all 1499
imp 1500 8
imp 1501 1272
imp 1478 1502
all 1503
all 1504
s 62
* 1506 4
s 1507
= 291 1508
imp 1509 8
all 1510
imp 1511 8
* 2 1508
+ 1513 45
= 12 1514
imp 1515 8
all 1516
imp 1517 8
imp 1518 8
imp 1512 1519
imp 1520 8
= 38 138
imp 1522 8
all 1523
imp 1524 8
imp 1525 1464
all 1526
imp 1527 8
imp 1521 1528
imp 1529 8
imp 1530 8
imp 21 1531
imp 1532 8
imp 1533 8
all 1534
imp 1535 8
imp 1536 8
all 1537
imp 1538 8
= 24 1508
imp 1540 8
all 1541
imp 1542 8
+ 1513 22
= 12 1544
imp 1545 8
all 1546
imp 1547 8
imp 1548 8
imp 1543 1549
imp 1550 8
imp 1551 1528
imp 1552 8
imp 1553 8
imp 21 1554
imp 1555 8
imp 1556 8
all 1557
imp 1558 8
imp 1559 8
all 1560
imp 1561 8
imp 1562 1272
imp 1539 1563
all 1564
all 1565
imp 1505 1566
all 1567
= 291 6
imp 1569 8
all 1570
imp 1571 8
+ 13 45
= 12 1573
imp 1574 8
all 1575
imp 1576 8
imp 1577 8
imp 1572 1578
imp 1579 8
imp 42 661
all 1581
imp 1582 8
imp 1580 1583
imp 1584 8
imp 1585 8
imp 21 1586
imp 1587 8
imp 1588 8
all 1589
imp 1590 8
imp 1591 8
all 1592
imp 1593 8
imp 36 1583
imp 1595 8
imp 1596 8
imp 21 1597
imp 1598 8
imp 1599 8
all 1600
imp 1601 8
imp 1602 8
all 1603
imp 1604 8
imp 1605 1272
imp 1594 1606
all 1607
all 1608
ind 1505
= 12 2
= 2 4
imp 42 1464
all 1613
imp 1614 8
imp 36 1615
imp 1616 8
imp 1617 8
imp 21 1618
imp 1619 8
imp 1620 8
all 1621
imp 1622 8
imp 1623 8
all 1624
imp 1625 8
imp 1626 239
imp 707 412
imp 1628 8
imp 1629 8
all 1630
imp 1631 8
imp 1632 8
all 1633
imp 1634 8
imp 1635 440
imp 1636 8
imp 1637 8
imp 61 1638
imp 1639 8
imp 1640 8
all 1641
imp 1642 8
imp 1643 8
all 1644
imp 1645 8
imp 42 1646
all 1647
imp 1648 8
imp 36 1649
imp 1650 8
imp 1651 8
imp 21 1652
imp 1653 8
imp 1654 8
all 1655
imp 1656 8
imp 1657 8
all 1658
imp 1659 8
imp 1660 239
all 1661
= 140 72
imp 1663 8
all 1664
imp 1665 8
imp 1666 8
imp 69 1667
imp 1668 8
imp 1669 412
imp 1670 8
imp 1671 8
all 1672
imp 1673 8
imp 1674 8
all 1675
imp 1676 8
imp 1677 440
imp 1678 8
imp 1679 8
imp 61 1680
imp 1681 8
imp 1682 8
all 1683
imp 1684 8
imp 1685 8
all 1686
imp 1687 8
imp 42 1688
all 1689
imp 1690 8
imp 36 1691
imp 1692 8
imp 1693 8
imp 21 1694
imp 1695 8
imp 1696 8
all 1697
imp 1698 8
imp 1699 8
all 1700
imp 1701 8
imp 1702 239
all 1703
all 1704
hyp
mp 470 1706 1706
spec 469 45 1707
spec 1705 22 1708
spec 1662 12 1709
spec 1627 2 1710
mp 1605 1711 1706
refl 2
law 1713
subst 1612 2 0 1712 1714
spec 1627 4 1710
mp 1594 1716 1706
subst 1611 0 2 1715 1717
intro 1718
intro 1719
gen 1720
gen 1721
mp 1609 1610 1722
s 688
* 1724 4
s 1725
= 291 1726
imp 1727 8
all 1728
imp 1729 8
* 2 1726
+ 1731 45
= 12 1732
imp 1733 8
all 1734
imp 1735 8
imp 1736 8
imp 1730 1737
imp 1738 8
= 38 316
imp 1740 8
all 1741
imp 1742 8
* 62 542
s 1744
= 44 1745
imp 1746 8
all 1747
imp 1748 8
* 2 1745
+ 1750 12
= 140 1751
imp 1752 8
all 1753
imp 1754 8
imp 1755 8
imp 1749 1756
imp 1757 8
= 44 251
imp 1759 8
all 1760
imp 1761 8
imp 1762 133
all 1763
all 1764
* 261 4
s 1766
= 139 1767
imp 1768 8
all 1769
imp 1770 8
* 2 1767
+ 1772 137
= 12 1773
imp 1774 8
all 1775
imp 1776 8
imp 1777 8
imp 1771 1778
imp 1779 8
imp 1780 8
imp 1765 1781
imp 1782 8
imp 1783 8
imp 93 1784
imp 1785 8
imp 1786 8
all 1787
imp 1788 8
imp 1789 8
all 1790
imp 1791 8
+ 977 2
= 1793 234
imp 1794 8
all 1795
imp 1796 8
imp 1797 239
= 241 555
imp 1799 8
all 1800
imp 1801 8
= 247 567
v n25
s 1804
= 44 1805
imp 1806 8
all 1807
imp 1808 8
imp 1809 133
all 1810
all 1811
s 1363
* 1813 4
s 1814
= 178 1815
imp 1816 8
all 1817
imp 1818 8
* 2 1815
+ 1820 52
= 12 1821
imp 1822 8
all 1823
imp 1824 8
imp 1825 8
imp 1819 1826
imp 1827 8
imp 1828 8
imp 1812 1829
imp 1830 8
imp 1831 8
imp 93 1832
imp 1833 8
imp 1834 8
all 1835
imp 1836 8
imp 1837 8
all 1838
imp 1839 8
imp 1840 360
imp 1841 8
imp 1842 8
imp 1803 1843
imp 1844 8
imp 1845 8
all 1846
imp 1847 8
imp 1848 8
all 1849
imp 1850 8
imp 1851 8
all 1852
imp 1853 8
imp 1854 8
all 1855
imp 1856 8
imp 1802 1857
imp 1858 8
imp 1798 1859
imp 1860 8
imp 1861 383
imp 1862 8
imp 1863 8
imp 231 1864
imp 1865 8
imp 1866 8
imp 207 1867
imp 1868 8
imp 1869 8
imp 1792 1870
imp 1871 8
imp 1872 8
all 1873
imp 1874 8
imp 1875 8
all 1876
imp 1877 8
imp 1878 8
all 1879
imp 1880 8
imp 1881 8
all 1882
imp 1883 8
imp 1884 409
imp 1885 8
imp 1886 8
imp 1758 1887
imp 1888 8
imp 1889 8
all 1890
imp 1891 8
imp 1892 8
all 1893
imp 1894 8
imp 1895 440
imp 1896 8
imp 1897 8
imp 61 1898
imp 1899 8
imp 1900 8
all 1901
imp 1902 8
imp 1903 8
all 1904
imp 1905 8
imp 1743 1906
all 1907
imp 1908 8
imp 1739 1909
imp 1910 8
imp 1911 8
imp 21 1912
imp 1913 8
imp 1914 8
all 1915
imp 1916 8
imp 1917 8
all 1918
imp 1919 8
* 1724 234
s 1921
= 44 1922
imp 1923 8
all 1924
imp 1925 8
* 2 1922
+ 1927 12
= 63 1928
imp 1929 8
all 1930
imp 1931 8
imp 1932 8
imp 1926 1933
imp 1934 8
= 44 248
imp 1936 8
all 1937
imp 1938 8
imp 1939 133
all 1940
all 1941
* 543 4
s 1943
= 139 1944
imp 1945 8
all 1946
imp 1947 8
* 2 1944
+ 1949 137
= 12 1950
imp 1951 8
all 1952
imp 1953 8
imp 1954 8
imp 1948 1955
imp 1956 8
imp 1957 8
imp 1942 1958
imp 1959 8
imp 1960 8
imp 93 1961
imp 1962 8
imp 1963 8
all 1964
imp 1965 8
imp 1966 8
all 1967
imp 1968 8
= 44 141
imp 1970 8
all 1971
imp 1972 8
imp 1973 133
all 1974
all 1975
* 232 4
s 1977
= 178 1978
imp 1979 8
all 1980
imp 1981 8
* 2 1978
+ 1983 52
= 12 1984
imp 1985 8
all 1986
imp 1987 8
imp 1988 8
imp 1982 1989
imp 1990 8
imp 1991 8
imp 1976 1992
imp 1993 8
imp 1994 8
imp 93 1995
imp 1996 8
imp 1997 8
all 1998
imp 1999 8
imp 2000 8
all 2001
imp 2002 8
+ 929 2
= 2004 70
imp 2005 8
all 2006
imp 2007 8
imp 2008 239
+ 70 2
= 2010 928
imp 2011 8
all 2012
imp 2013 8
+ 542 22
= 2015 141
= 44 567
imp 2017 8
all 2018
imp 2019 8
imp 2020 133
all 2021
all 2022
s 715
* 2024 4
s 2025
= 178 2026
imp 2027 8
all 2028
imp 2029 8
* 2 2026
+ 2031 52
= 12 2032
imp 2033 8
all 2034
imp 2035 8
imp 2036 8
imp 2030 2037
imp 2038 8
imp 2039 8
imp 2023 2040
imp 2041 8
imp 2042 8
imp 93 2043
imp 2044 8
imp 2045 8
all 2046
imp 2047 8
imp 2048 8
all 2049
imp 2050 8
= 291 1324
imp 2052 8
all 2053
imp 2054 8
+ 1329 45
= 12 2056
imp 2057 8
all 2058
imp 2059 8
imp 2060 8
imp 2055 2061
imp 2062 8
imp 2063 8
imp 1322 2064
imp 2065 8
imp 2066 8
imp 93 2067
imp 2068 8
imp 2069 8
all 2070
imp 2071 8
imp 2072 8
all 2073
imp 2074 8
imp 2075 357
imp 2076 8
imp 2077 8
imp 2051 2078
imp 2079 8
imp 2080 8
imp 2016 2081
imp 2082 8
imp 2083 8
all 2084
imp 2085 8
imp 2086 8
all 2087
imp 2088 8
imp 2089 8
all 2090
imp 2091 8
imp 2092 8
all 2093
imp 2094 8
imp 2014 2095
imp 2096 8
imp 2009 2097
imp 2098 8
imp 2099 383
imp 2100 8
imp 2101 8
imp 231 2102
imp 2103 8
imp 2104 8
imp 2003 2105
imp 2106 8
imp 2107 8
imp 1969 2108
imp 2109 8
imp 2110 8
all 2111
imp 2112 8
imp 2113 8
all 2114
imp 2115 8
imp 2116 8
all 2117
imp 2118 8
imp 2119 8
all 2120
imp 2121 8
imp 2122 409
imp 2123 8
imp 2124 8
imp 1935 2125
imp 2126 8
imp 2127 8
all 2128
imp 2129 8
imp 2130 8
all 2131
imp 2132 8
= 22 1087
imp 2134 8
imp 2133 2135
imp 2136 8
imp 2137 8
imp 1920 2138
imp 2139 8
imp 2140 8
all 2141
imp 2142 8
imp 2143 8
all 2144
s 138
* 2146 4
s 2147
= 24 2148
imp 2149 8
all 2150
imp 2151 8
* 2 2148
+ 2153 22
= 12 2154
imp 2155 8
all 2156
imp 2157 8
imp 2158 8
imp 2152 2159
imp 2160 8
= 38 1724
imp 2162 8
all 2163
imp 2164 8
imp 2165 857
all 2166
imp 2167 8
imp 2161 2168
imp 2169 8
imp 2170 8
imp 21 2171
imp 2172 8
imp 2173 8
all 2174
imp 2175 8
imp 2176 8
all 2177
imp 2178 8
s 316
* 2180 4
s 2181
= 291 2182
imp 2183 8
all 2184
imp 2185 8
* 2 2182
+ 2187 45
= 12 2188
imp 2189 8
all 2190
imp 2191 8
imp 2192 8
imp 2186 2193
imp 2194 8
= 38 234
imp 2196 8
all 2197
imp 2198 8
* 62 140
s 2200
= 44 2201
imp 2202 8
all 2203
imp 2204 8
* 2 2201
+ 2206 12
= 248 2207
imp 2208 8
all 2209
imp 2210 8
imp 2211 8
imp 2205 2212
imp 2213 8
= 44 557
imp 2215 8
all 2216
imp 2217 8
imp 2218 133
all 2219
all 2220
* 567 4
s 2222
= 139 2223
imp 2224 8
all 2225
imp 2226 8
* 2 2223
+ 2228 137
= 12 2229
imp 2230 8
all 2231
imp 2232 8
imp 2233 8
imp 2227 2234
imp 2235 8
imp 2236 8
imp 2221 2237
imp 2238 8
imp 2239 8
imp 93 2240
imp 2241 8
imp 2242 8
all 2243
imp 2244 8
imp 2245 8
all 2246
imp 2247 8
+ 2024 2
= 2249 234
imp 2250 8
all 2251
imp 2252 8
imp 2253 239
= 241 715
imp 2255 8
all 2256
imp 2257 8
= 247 252
v n26
s 2260
= 44 2261
imp 2262 8
all 2263
imp 2264 8
imp 2265 133
all 2266
all 2267
s 756
* 2269 4
s 2270
= 178 2271
imp 2272 8
all 2273
imp 2274 8
* 2 2271
+ 2276 52
= 12 2277
imp 2278 8
all 2279
imp 2280 8
imp 2281 8
imp 2275 2282
imp 2283 8
imp 2284 8
imp 2268 2285
imp 2286 8
imp 2287 8
imp 93 2288
imp 2289 8
imp 2290 8
all 2291
imp 2292 8
imp 2293 8
all 2294
imp 2295 8
imp 2296 360
imp 2297 8
imp 2298 8
imp 2259 2299
imp 2300 8
imp 2301 8
all 2302
imp 2303 8
imp 2304 8
all 2305
imp 2306 8
imp 2307 8
all 2308
imp 2309 8
imp 2310 8
all 2311
imp 2312 8
imp 2258 2313
imp 2314 8
imp 2254 2315
imp 2316 8
imp 2317 383
imp 2318 8
imp 2319 8
imp 231 2320
imp 2321 8
imp 2322 8
imp 207 2323
imp 2324 8
imp 2325 8
imp 2248 2326
imp 2327 8
imp 2328 8
all 2329
imp 2330 8
imp 2331 8
all 2332
imp 2333 8
imp 2334 8
all 2335
imp 2336 8
imp 2337 8
all 2338
imp 2339 8
imp 2340 409
imp 2341 8
imp 2342 8
imp 2214 2343
imp 2344 8
imp 2345 8
all 2346
imp 2347 8
imp 2348 8
all 2349
imp 2350 8
imp 2351 440
imp 2352 8
imp 2353 8
imp 61 2354
imp 2355 8
imp 2356 8
all 2357
imp 2358 8
imp 2359 8
all 2360
imp 2361 8
imp 2199 2362
all 2363
imp 2364 8
imp 2195 2365
imp 2366 8
imp 2367 8
imp 21 2368
imp 2369 8
imp 2370 8
all 2371
imp 2372 8
imp 2373 8
all 2374
imp 2375 8
* 2180 63
s 2377
= 44 2378
imp 2379 8
all 2380
imp 2381 8
* 2 2378
+ 2383 12
= 70 2384
imp 2385 8
all 2386
imp 2387 8
imp 2388 8
imp 2382 2389
imp 2390 8
= 44 249
imp 2392 8
all 2393
imp 2394 8
imp 2395 133
all 2396
all 2397
* 544 4
s 2399
= 178 2400
imp 2401 8
all 2402
imp 2403 8
* 2 2400
+ 2405 52
= 12 2406
imp 2407 8
all 2408
imp 2409 8
imp 2410 8
imp 2404 2411
imp 2412 8
imp 2413 8
imp 2398 2414
imp 2415 8
imp 2416 8
imp 93 2417
imp 2418 8
imp 2419 8
all 2420
imp 2421 8
imp 2422 8
all 2423
imp 2424 8
= 233 246
imp 2426 8
all 2427
imp 2428 8
imp 2429 239
+ 246 2
= 2431 170
imp 2432 8
all 2433
imp 2434 8
+ 140 22
= 2436 249
= 291 717
imp 2438 8
all 2439
imp 2440 8
+ 722 45
= 12 2442
imp 2443 8
all 2444
imp 2445 8
imp 2446 8
imp 2441 2447
imp 2448 8
imp 2449 8
imp 714 2450
imp 2451 8
imp 2452 8
imp 93 2453
imp 2454 8
imp 2455 8
all 2456
imp 2457 8
imp 2458 8
all 2459
imp 2460 8
imp 2461 357
imp 2462 8
imp 2463 8
imp 289 2464
imp 2465 8
imp 2466 8
imp 2437 2467
imp 2468 8
imp 2469 8
all 2470
imp 2471 8
imp 2472 8
all 2473
imp 2474 8
imp 2475 8
all 2476
imp 2477 8
imp 2478 8
all 2479
imp 2480 8
imp 2435 2481
imp 2482 8
imp 2430 2483
imp 2484 8
imp 2485 383
imp 2486 8
imp 2487 8
imp 231 2488
imp 2489 8
imp 2490 8
imp 2425 2491
imp 2492 8
imp 2493 8
imp 168 2494
imp 2495 8
imp 2496 8
all 2497
imp 2498 8
imp 2499 8
all 2500
imp 2501 8
imp 2502 8
all 2503
imp 2504 8
imp 2505 8
all 2506
imp 2507 8
imp 2508 409
imp 2509 8
imp 2510 8
imp 2391 2511
imp 2512 8
imp 2513 8
all 2514
imp 2515 8
imp 2516 8
all 2517
imp 2518 8
imp 2519 1089
imp 2520 8
imp 2521 8
imp 2376 2522
imp 2523 8
imp 2524 8
all 2525
imp 2526 8
imp 2527 8
all 2528
imp 2529 8
imp 2179 2530
imp 491 1906
all 2532
imp 2533 8
imp 487 2534
imp 2535 8
imp 2536 8
imp 21 2537
imp 2538 8
imp 2539 8
all 2540
imp 2541 8
imp 2542 8
all 2543
imp 2544 8
* 62 248
s 2546
= 44 2547
imp 2548 8
all 2549
imp 2550 8
* 2 2547
+ 2552 12
= 94 2553
imp 2554 8
all 2555
imp 2556 8
imp 2557 8
imp 2551 2558
imp 2559 8
= 44 1362
imp 2561 8
all 2562
imp 2563 8
imp 2564 133
all 2565
all 2566
* 252 4
s 2568
= 139 2569
imp 2570 8
all 2571
imp 2572 8
* 2 2569
+ 2574 137
= 12 2575
imp 2576 8
all 2577
imp 2578 8
imp 2579 8
imp 2573 2580
imp 2581 8
imp 2582 8
imp 2567 2583
imp 2584 8
imp 2585 8
imp 93 2586
imp 2587 8
imp 2588 8
all 2589
imp 2590 8
imp 2591 8
all 2592
imp 2593 8
+ 262 2
= 2595 234
imp 2596 8
all 2597
imp 2598 8
imp 2599 239
= 241 261
imp 2601 8
all 2602
imp 2603 8
= 247 558
v n27
s 2606
= 44 2607
imp 2608 8
all 2609
imp 2610 8
imp 2611 133
all 2612
all 2613
s 1805
* 2615 4
s 2616
= 178 2617
imp 2618 8
all 2619
imp 2620 8
* 2 2617
+ 2622 52
= 12 2623
imp 2624 8
all 2625
imp 2626 8
imp 2627 8
imp 2621 2628
imp 2629 8
imp 2630 8
imp 2614 2631
imp 2632 8
imp 2633 8
imp 93 2634
imp 2635 8
imp 2636 8
all 2637
imp 2638 8
imp 2639 8
all 2640
imp 2641 8
imp 2642 360
imp 2643 8
imp 2644 8
imp 2605 2645
imp 2646 8
imp 2647 8
all 2648
imp 2649 8
imp 2650 8
all 2651
imp 2652 8
imp 2653 8
all 2654
imp 2655 8
imp 2656 8
all 2657
imp 2658 8
imp 2604 2659
imp 2660 8
imp 2600 2661
imp 2662 8
imp 2663 383
imp 2664 8
imp 2665 8
imp 231 2666
imp 2667 8
imp 2668 8
imp 207 2669
imp 2670 8
imp 2671 8
imp 2594 2672
imp 2673 8
imp 2674 8
all 2675
imp 2676 8
imp 2677 8
all 2678
imp 2679 8
imp 2680 8
all 2681
imp 2682 8
imp 2683 8
all 2684
imp 2685 8
imp 2686 409
imp 2687 8
imp 2688 8
imp 2560 2689
imp 2690 8
imp 2691 8
all 2692
imp 2693 8
imp 2694 8
all 2695
imp 2696 8
imp 2697 440
imp 2698 8
imp 2699 8
imp 61 2700
imp 2701 8
imp 2702 8
all 2703
imp 2704 8
imp 2705 8
all 2706
imp 2707 8
imp 692 2708
all 2709
imp 2710 8
imp 687 2711
imp 2712 8
imp 2713 8
imp 21 2714
imp 2715 8
imp 2716 8
all 2717
imp 2718 8
imp 2719 8
all 2720
imp 2721 8
* 138 70
s 2723
= 44 2724
imp 2725 8
all 2726
imp 2727 8
* 2 2724
+ 2729 12
= 246 2730
imp 2731 8
all 2732
imp 2733 8
imp 2734 8
imp 2728 2735
imp 2736 8
= 545 63
imp 2738 8
all 2739
imp 2740 8
imp 2741 239
= 963 543
imp 2743 8
all 2744
imp 2745 8
= 968 555
imp 595 1031
imp 2748 8
imp 2749 8
imp 2747 2750
imp 2751 8
imp 2752 8
all 2753
imp 2754 8
imp 2755 8
all 2756
imp 2757 8
imp 2758 8
all 2759
imp 2760 8
imp 2761 8
all 2762
imp 2763 8
imp 2746 2764
imp 2765 8
imp 2742 2766
imp 2767 8
imp 2768 383
imp 2769 8
imp 2770 8
imp 231 2771
imp 2772 8
imp 2773 8
imp 956 2774
imp 2775 8
imp 2776 8
imp 541 2777
imp 2778 8
imp 2779 8
all 2780
imp 2781 8
imp 2782 8
all 2783
imp 2784 8
imp 2785 8
all 2786
imp 2787 8
imp 2788 8
all 2789
imp 2790 8
imp 2791 409
imp 2792 8
imp 2793 8
imp 2737 2794
imp 2795 8
imp 2796 8
all 2797
imp 2798 8
imp 2799 8
all 2800
imp 2801 8
imp 2802 1089
imp 2803 8
imp 2804 8
imp 2722 2805
imp 2806 8
imp 2807 8
all 2808
imp 2809 8
imp 2810 8
all 2811
imp 2812 8
imp 2545 2813
all 2814
imp 2214 642
imp 2816 8
imp 2817 8
all 2818
imp 2819 8
imp 2820 8
all 2821
imp 2822 8
imp 2823 440
imp 2824 8
imp 2825 8
imp 61 2826
imp 2827 8
imp 2828 8
all 2829
imp 2830 8
imp 2831 8
all 2832
imp 2833 8
imp 491 2834
all 2835
imp 2836 8
imp 487 2837
imp 2838 8
imp 2839 8
imp 21 2840
imp 2841 8
imp 2842 8
all 2843
imp 2844 8
imp 2845 8
all 2846
imp 2847 8
* 62 94
s 2849
= 44 2850
imp 2851 8
all 2852
imp 2853 8
* 2 2850
+ 2855 12
= 507 2856
imp 2857 8
all 2858
imp 2859 8
imp 2860 8
imp 2854 2861
imp 2862 8
imp 2863 838
imp 2864 8
imp 2865 8
all 2866
imp 2867 8
imp 2868 8
all 2869
imp 2870 8
imp 2871 440
imp 2872 8
imp 2873 8
imp 61 2874
imp 2875 8
imp 2876 8
all 2877
imp 2878 8
imp 2879 8
all 2880
imp 2881 8
imp 692 2882
all 2883
imp 2884 8
imp 687 2885
imp 2886 8
imp 2887 8
imp 21 2888
imp 2889 8
imp 2890 8
all 2891
imp 2892 8
imp 2893 8
all 2894
imp 2895 8
* 138 246
s 2897
= 44 2898
imp 2899 8
all 2900
imp 2901 8
* 2 2898
+ 2903 12
= 169 2904
imp 2905 8
all 2906
imp 2907 8
imp 2908 8
imp 2902 2909
imp 2910 8
imp 2911 1078
imp 2912 8
imp 2913 8
all 2914
imp 2915 8
imp 2916 8
all 2917
imp 2918 8
imp 2919 1089
imp 2920 8
imp 2921 8
imp 2896 2922
imp 2923 8
imp 2924 8
all 2925
imp 2926 8
imp 2927 8
all 2928
imp 2929 8
imp 2848 2930
all 2931
all 2932
= 94 499
imp 2934 8
all 2935
imp 2936 8
imp 2937 8
imp 497 2938
imp 2939 8
imp 2940 642
imp 2941 8
imp 2942 8
all 2943
imp 2944 8
imp 2945 8
all 2946
imp 2947 8
imp 2948 440
imp 2949 8
imp 2950 8
imp 61 2951
imp 2952 8
imp 2953 8
all 2954
imp 2955 8
imp 2956 8
all 2957
imp 2958 8
imp 491 2959
all 2960
imp 2961 8
imp 487 2962
imp 2963 8
imp 2964 8
imp 21 2965
imp 2966 8
imp 2967 8
all 2968
imp 2969 8
imp 2970 8
all 2971
imp 2972 8
= 260 700
imp 2974 8
all 2975
imp 2976 8
imp 2977 8
imp 698 2978
imp 2979 8
imp 2980 838
imp 2981 8
imp 2982 8
all 2983
imp 2984 8
imp 2985 8
all 2986
imp 2987 8
imp 2988 440
imp 2989 8
imp 2990 8
imp 61 2991
imp 2992 8
imp 2993 8
all 2994
imp 2995 8
imp 2996 8
all 2997
imp 2998 8
imp 692 2999
all 3000
imp 3001 8
imp 687 3002
imp 3003 8
imp 3004 8
imp 21 3005
imp 3006 8
imp 3007 8
all 3008
imp 3009 8
imp 3010 8
all 3011
imp 3012 8
= 542 879
imp 3014 8
all 3015
imp 3016 8
imp 3017 8
imp 877 3018
imp 3019 8
imp 3020 1078
imp 3021 8
imp 3022 8
all 3023
imp 3024 8
imp 3025 8
all 3026
imp 3027 8
imp 3028 1089
imp 3029 8
imp 3030 8
imp 3013 3031
imp 3032 8
imp 3033 8
all 3034
imp 3035 8
imp 3036 8
all 3037
imp 3038 8
imp 2973 3039
all 3040
all 3041
all 3042
mp 1106 1706 1706
spec 1105 52 3044
spec 3043 45 3045
spec 2933 22 3046
spec 2815 12 3047
spec 2531 4 3048
mp 1539 3049 1706
= 12 4
= 22 12
s 234
* 3053 4
s 3054
= 291 3055
imp 3056 8
all 3057
imp 3058 8
* 2 3055
+ 3060 45
= 12 3061
imp 3062 8
all 3063
imp 3064 8
imp 3065 8
imp 3059 3066
imp 3067 8
= 38 63
imp 3069 8
all 3070
imp 3071 8
imp 3072 2708
all 3073
imp 3074 8
imp 3068 3075
imp 3076 8
imp 3077 8
imp 21 3078
imp 3079 8
imp 3080 8
all 3081
imp 3082 8
imp 3083 8
all 3084
imp 3085 8
* 3053 70
s 3087
= 44 3088
imp 3089 8
all 3090
imp 3091 8
* 2 3088
+ 3093 12
= 246 3094
imp 3095 8
all 3096
imp 3097 8
imp 3098 8
imp 3092 3099
imp 3100 8
= 44 555
imp 3102 8
all 3103
imp 3104 8
imp 3105 133
all 3106
all 3107
* 1350 4
s 3109
= 178 3110
imp 3111 8
all 3112
imp 3113 8
* 2 3110
+ 3115 52
= 12 3116
imp 3117 8
all 3118
imp 3119 8
imp 3120 8
imp 3114 3121
imp 3122 8
imp 3123 8
imp 3108 3124
imp 3125 8
imp 3126 8
imp 93 3127
imp 3128 8
imp 3129 8
all 3130
imp 3131 8
imp 3132 8
all 3133
imp 3134 8
= 545 169
imp 3136 8
all 3137
imp 3138 8
imp 3139 239
+ 169 2
= 3141 543
imp 3142 8
all 3143
imp 3144 8
+ 248 22
= 3146 555
= 291 1767
imp 3148 8
all 3149
imp 3150 8
+ 1772 45
= 12 3152
imp 3153 8
all 3154
imp 3155 8
imp 3156 8
imp 3151 3157
imp 3158 8
imp 3159 8
imp 1765 3160
imp 3161 8
imp 3162 8
imp 93 3163
imp 3164 8
imp 3165 8
all 3166
imp 3167 8
imp 3168 8
all 3169
imp 3170 8
imp 3171 357
imp 3172 8
imp 3173 8
imp 595 3174
imp 3175 8
imp 3176 8
imp 3147 3177
imp 3178 8
imp 3179 8
all 3180
imp 3181 8
imp 3182 8
all 3183
imp 3184 8
imp 3185 8
all 3186
imp 3187 8
imp 3188 8
all 3189
imp 3190 8
imp 3145 3191
imp 3192 8
imp 3140 3193
imp 3194 8
imp 3195 383
imp 3196 8
imp 3197 8
imp 231 3198
imp 3199 8
imp 3200 8
imp 3135 3201
imp 3202 8
imp 3203 8
imp 541 3204
imp 3205 8
imp 3206 8
all 3207
imp 3208 8
imp 3209 8
all 3210
imp 3211 8
imp 3212 8
all 3213
imp 3214 8
imp 3215 8
all 3216
imp 3217 8
imp 3218 409
imp 3219 8
imp 3220 8
imp 3101 3221
imp 3222 8
imp 3223 8
all 3224
imp 3225 8
imp 3226 8
all 3227
imp 3228 8
= 45 1087
imp 3230 8
imp 3229 3231
imp 3232 8
imp 3233 8
imp 3086 3234
imp 3235 8
imp 3236 8
all 3237
imp 3238 8
imp 3239 8
all 3240
s 1724
* 3242 4
s 3243
= 178 3244
imp 3245 8
all 3246
imp 3247 8
* 2 3244
+ 3249 52
= 12 3250
imp 3251 8
all 3252
imp 3253 8
imp 3254 8
imp 3248 3255
imp 3256 8
= 38 2180
imp 3258 8
all 3259
imp 3260 8
imp 3261 1906
all 3262
imp 3263 8
imp 3257 3264
imp 3265 8
imp 3266 8
imp 21 3267
imp 3268 8
imp 3269 8
all 3270
imp 3271 8
imp 3272 8
all 3273
imp 3274 8
s 2180
* 3276 4
s 3277
= 24 3278
imp 3279 8
all 3280
imp 3281 8
* 2 3278
+ 3283 22
= 12 3284
imp 3285 8
all 3286
imp 3287 8
imp 3288 8
imp 3282 3289
imp 3290 8
= 38 3053
imp 3292 8
all 3293
imp 3294 8
imp 3295 2362
all 3296
imp 3297 8
imp 3291 3298
imp 3299 8
imp 3300 8
imp 21 3301
imp 3302 8
imp 3303 8
all 3304
imp 3305 8
imp 3306 8
all 3307
imp 3308 8
* 1157 4
s 3310
= 291 3311
imp 3312 8
all 3313
imp 3314 8
* 2 3311
+ 3316 45
= 12 3317
imp 3318 8
all 3319
imp 3320 8
imp 3321 8
imp 3315 3322
imp 3323 8
= 38 70
imp 3325 8
all 3326
imp 3327 8
= 44 755
imp 3329 8
all 3330
imp 3331 8
imp 3332 133
all 3333
all 3334
* 558 4
s 3336
= 139 3337
imp 3338 8
all 3339
imp 3340 8
* 2 3337
+ 3342 137
= 12 3343
imp 3344 8
all 3345
imp 3346 8
imp 3347 8
imp 3341 3348
imp 3349 8
imp 3350 8
imp 3335 3351
imp 3352 8
imp 3353 8
imp 93 3354
imp 3355 8
imp 3356 8
all 3357
imp 3358 8
imp 3359 8
all 3360
imp 3361 8
+ 568 2
= 3363 234
imp 3364 8
all 3365
imp 3366 8
imp 3367 239
= 241 567
imp 3369 8
all 3370
imp 3371 8
= 247 1363
v n28
s 3374
= 44 3375
imp 3376 8
all 3377
imp 3378 8
imp 3379 133
all 3380
all 3381
s 2261
* 3383 4
s 3384
= 178 3385
imp 3386 8
all 3387
imp 3388 8
* 2 3385
+ 3390 52
= 12 3391
imp 3392 8
all 3393
imp 3394 8
imp 3395 8
imp 3389 3396
imp 3397 8
imp 3398 8
imp 3382 3399
imp 3400 8
imp 3401 8
imp 93 3402
imp 3403 8
imp 3404 8
all 3405
imp 3406 8
imp 3407 8
all 3408
imp 3409 8
imp 3410 360
imp 3411 8
imp 3412 8
imp 3373 3413
imp 3414 8
imp 3415 8
all 3416
imp 3417 8
imp 3418 8
all 3419
imp 3420 8
imp 3421 8
all 3422
imp 3423 8
imp 3424 8
all 3425
imp 3426 8
imp 3372 3427
imp 3428 8
imp 3368 3429
imp 3430 8
imp 3431 383
imp 3432 8
imp 3433 8
imp 231 3434
imp 3435 8
imp 3436 8
imp 207 3437
imp 3438 8
imp 3439 8
imp 3362 3440
imp 3441 8
imp 3442 8
all 3443
imp 3444 8
imp 3445 8
all 3446
imp 3447 8
imp 3448 8
all 3449
imp 3450 8
imp 3451 8
all 3452
imp 3453 8
imp 3454 409
imp 3455 8
imp 3456 8
imp 2863 3457
imp 3458 8
imp 3459 8
all 3460
imp 3461 8
imp 3462 8
all 3463
imp 3464 8
imp 3465 440
imp 3466 8
imp 3467 8
imp 61 3468
imp 3469 8
imp 3470 8
all 3471
imp 3472 8
imp 3473 8
all 3474
imp 3475 8
imp 3328 3476
all 3477
imp 3478 8
imp 3324 3479
imp 3480 8
imp 3481 8
imp 21 3482
imp 3483 8
imp 3484 8
all 3485
imp 3486 8
imp 3487 8
all 3488
imp 3489 8
* 1157 246
s 3491
= 44 3492
imp 3493 8
all 3494
imp 3495 8
* 2 3492
+ 3497 12
= 169 3498
imp 3499 8
all 3500
imp 3501 8
imp 3502 8
imp 3496 3503
imp 3504 8
= 1351 542
imp 3506 8
all 3507
imp 3508 8
imp 3509 239
+ 542 2
= 3511 141
imp 3512 8
all 3513
imp 3514 8
+ 94 22
= 3516 715
= 291 2223
imp 3518 8
all 3519
imp 3520 8
+ 2228 45
= 12 3522
imp 3523 8
all 3524
imp 3525 8
imp 3526 8
imp 3521 3527
imp 3528 8
imp 3529 8
imp 2221 3530
imp 3531 8
imp 3532 8
imp 93 3533
imp 3534 8
imp 3535 8
all 3536
imp 3537 8
imp 3538 8
all 3539
imp 3540 8
imp 3541 357
imp 3542 8
imp 3543 8
imp 1398 3544
imp 3545 8
imp 3546 8
imp 3517 3547
imp 3548 8
imp 3549 8
all 3550
imp 3551 8
imp 3552 8
all 3553
imp 3554 8
imp 3555 8
all 3556
imp 3557 8
imp 3558 8
all 3559
imp 3560 8
imp 3515 3561
imp 3562 8
imp 3510 3563
imp 3564 8
imp 3565 383
imp 3566 8
imp 3567 8
imp 231 3568
imp 3569 8
imp 3570 8
imp 1203 3571
imp 3572 8
imp 3573 8
imp 1349 3574
imp 3575 8
imp 3576 8
all 3577
imp 3578 8
imp 3579 8
all 3580
imp 3581 8
imp 3582 8
all 3583
imp 3584 8
imp 3585 8
all 3586
imp 3587 8
imp 3588 409
imp 3589 8
imp 3590 8
imp 3505 3591
imp 3592 8
imp 3593 8
all 3594
imp 3595 8
imp 3596 8
all 3597
imp 3598 8
imp 3599 1089
imp 3600 8
imp 3601 8
imp 3490 3602
imp 3603 8
imp 3604 8
all 3605
imp 3606 8
imp 3607 8
all 3608
imp 3609 8
imp 3309 3610
imp 491 2708
all 3612
imp 3613 8
imp 487 3614
imp 3615 8
imp 3616 8
imp 21 3617
imp 3618 8
imp 3619 8
all 3620
imp 3621 8
imp 3622 8
all 3623
imp 3624 8
* 62 507
s 3626
= 44 3627
imp 3628 8
all 3629
imp 3630 8
* 2 3627
+ 3632 12
= 260 3633
imp 3634 8
all 3635
imp 3636 8
imp 3637 8
imp 3631 3638
imp 3639 8
= 44 1804
imp 3641 8
all 3642
imp 3643 8
imp 3644 133
all 3645
all 3646
* 1363 4
s 3648
= 139 3649
imp 3650 8
all 3651
imp 3652 8
* 2 3649
+ 3654 137
= 12 3655
imp 3656 8
all 3657
imp 3658 8
imp 3659 8
imp 3653 3660
imp 3661 8
imp 3662 8
imp 3647 3663
imp 3664 8
imp 3665 8
imp 93 3666
imp 3667 8
imp 3668 8
all 3669
imp 3670 8
imp 3671 8
all 3672
imp 3673 8
+ 1371 2
= 3675 234
imp 3676 8
all 3677
imp 3678 8
imp 3679 239
= 241 252
imp 3681 8
all 3682
imp 3683 8
= 247 756
v n29
s 3686
= 44 3687
imp 3688 8
all 3689
imp 3690 8
imp 3691 133
all 3692
all 3693
s 2607
* 3695 4
s 3696
= 178 3697
imp 3698 8
all 3699
imp 3700 8
* 2 3697
+ 3702 52
= 12 3703
imp 3704 8
all 3705
imp 3706 8
imp 3707 8
imp 3701 3708
imp 3709 8
imp 3710 8
imp 3694 3711
imp 3712 8
imp 3713 8
imp 93 3714
imp 3715 8
imp 3716 8
all 3717
imp 3718 8
imp 3719 8
all 3720
imp 3721 8
imp 3722 360
imp 3723 8
imp 3724 8
imp 3685 3725
imp 3726 8
imp 3727 8
all 3728
imp 3729 8
imp 3730 8
all 3731
imp 3732 8
imp 3733 8
all 3734
imp 3735 8
imp 3736 8
all 3737
imp 3738 8
imp 3684 3739
imp 3740 8
imp 3680 3741
imp 3742 8
imp 3743 383
imp 3744 8
imp 3745 8
imp 231 3746
imp 3747 8
imp 3748 8
imp 207 3749
imp 3750 8
imp 3751 8
imp 3674 3752
imp 3753 8
imp 3754 8
all 3755
imp 3756 8
imp 3757 8
all 3758
imp 3759 8
imp 3760 8
all 3761
imp 3762 8
imp 3763 8
all 3764
imp 3765 8
imp 3766 409
imp 3767 8
imp 3768 8
imp 3640 3769
imp 3770 8
imp 3771 8
all 3772
imp 3773 8
imp 3774 8
all 3775
imp 3776 8
imp 3777 440
imp 3778 8
imp 3779 8
imp 61 3780
imp 3781 8
imp 3782 8
all 3783
imp 3784 8
imp 3785 8
all 3786
imp 3787 8
imp 692 3788
all 3789
imp 3790 8
imp 687 3791
imp 3792 8
imp 3793 8
imp 21 3794
imp 3795 8
imp 3796 8
all 3797
imp 3798 8
imp 3799 8
all 3800
imp 3801 8
* 138 169
s 3803
= 44 3804
imp 3805 8
all 3806
imp 3807 8
* 2 3804
+ 3809 12
= 542 3810
imp 3811 8
all 3812
imp 3813 8
imp 3814 8
imp 3808 3815
imp 3816 8
= 744 63
imp 3818 8
all 3819
imp 3820 8
imp 3821 239
= 963 249
imp 3823 8
all 3824
imp 3825 8
= 968 261
imp 791 1031
imp 3828 8
imp 3829 8
imp 3827 3830
imp 3831 8
imp 3832 8
all 3833
imp 3834 8
imp 3835 8
all 3836
imp 3837 8
imp 3838 8
all 3839
imp 3840 8
imp 3841 8
all 3842
imp 3843 8
imp 3826 3844
imp 3845 8
imp 3822 3846
imp 3847 8
imp 3848 383
imp 3849 8
imp 3850 8
imp 231 3851
imp 3852 8
imp 3853 8
imp 956 3854
imp 3855 8
imp 3856 8
imp 742 3857
imp 3858 8
imp 3859 8
all 3860
imp 3861 8
imp 3862 8
all 3863
imp 3864 8
imp 3865 8
all 3866
imp 3867 8
imp 3868 8
all 3869
imp 3870 8
imp 3871 409
imp 3872 8
imp 3873 8
imp 3817 3874
imp 3875 8
imp 3876 8
all 3877
imp 3878 8
imp 3879 8
all 3880
imp 3881 8
imp 3882 1089
imp 3883 8
imp 3884 8
imp 3802 3885
imp 3886 8
imp 3887 8
all 3888
imp 3889 8
imp 3890 8
all 3891
imp 3892 8
imp 3625 3893
all 3894
imp 2863 642
imp 3896 8
imp 3897 8
all 3898
imp 3899 8
imp 3900 8
all 3901
imp 3902 8
imp 3903 440
imp 3904 8
imp 3905 8
imp 61 3906
imp 3907 8
imp 3908 8
all 3909
imp 3910 8
imp 3911 8
all 3912
imp 3913 8
imp 491 3914
all 3915
imp 3916 8
imp 487 3917
imp 3918 8
imp 3919 8
imp 21 3920
imp 3921 8
imp 3922 8
all 3923
imp 3924 8
imp 3925 8
all 3926
imp 3927 8
* 62 260
s 3929
= 44 3930
imp 3931 8
all 3932
imp 3933 8
* 2 3930
+ 3935 12
= 566 3936
imp 3937 8
all 3938
imp 3939 8
imp 3940 8
imp 3934 3941
imp 3942 8
imp 3943 838
imp 3944 8
imp 3945 8
all 3946
imp 3947 8
imp 3948 8
all 3949
imp 3950 8
imp 3951 440
imp 3952 8
imp 3953 8
imp 61 3954
imp 3955 8
imp 3956 8
all 3957
imp 3958 8
imp 3959 8
all 3960
imp 3961 8
imp 692 3962
all 3963
imp 3964 8
imp 687 3965
imp 3966 8
imp 3967 8
imp 21 3968
imp 3969 8
imp 3970 8
all 3971
imp 3972 8
imp 3973 8
all 3974
imp 3975 8
* 138 542
s 3977
= 44 3978
imp 3979 8
all 3980
imp 3981 8
* 2 3978
+ 3983 12
= 140 3984
imp 3985 8
all 3986
imp 3987 8
imp 3988 8
imp 3982 3989
imp 3990 8
imp 3991 1078
imp 3992 8
imp 3993 8
all 3994
imp 3995 8
imp 3996 8
all 3997
imp 3998 8
imp 3999 1089
imp 4000 8
imp 4001 8
imp 3976 4002
imp 4003 8
imp 4004 8
all 4005
imp 4006 8
imp 4007 8
all 4008
imp 4009 8
imp 3928 4010
all 4011
all 4012
= 260 499
imp 4014 8
all 4015
imp 4016 8
imp 4017 8
imp 497 4018
imp 4019 8
imp 4020 642
imp 4021 8
imp 4022 8
all 4023
imp 4024 8
imp 4025 8
all 4026
imp 4027 8
imp 4028 440
imp 4029 8
imp 4030 8
imp 61 4031
imp 4032 8
imp 4033 8
all 4034
imp 4035 8
imp 4036 8
all 4037
imp 4038 8
imp 491 4039
all 4040
imp 4041 8
imp 487 4042
imp 4043 8
imp 4044 8
imp 21 4045
imp 4046 8
imp 4047 8
all 4048
imp 4049 8
imp 4050 8
all 4051
imp 4052 8
= 251 700
imp 4054 8
all 4055
imp 4056 8
imp 4057 8
imp 698 4058
imp 4059 8
imp 4060 838
imp 4061 8
imp 4062 8
all 4063
imp 4064 8
imp 4065 8
all 4066
imp 4067 8
imp 4068 440
imp 4069 8
imp 4070 8
imp 61 4071
imp 4072 8
imp 4073 8
all 4074
imp 4075 8
imp 4076 8
all 4077
imp 4078 8
imp 692 4079
all 4080
imp 4081 8
imp 687 4082
imp 4083 8
imp 4084 8
imp 21 4085
imp 4086 8
imp 4087 8
all 4088
imp 4089 8
imp 4090 8
all 4091
imp 4092 8
= 248 879
imp 4094 8
all 4095
imp 4096 8
imp 4097 8
imp 877 4098
imp 4099 8
imp 4100 1078
imp 4101 8
imp 4102 8
all 4103
imp 4104 8
imp 4105 8
all 4106
imp 4107 8
imp 4108 1089
imp 4109 8
imp 4110 8
imp 4093 4111
imp 4112 8
imp 4113 8
all 4114
imp 4115 8
imp 4116 8
all 4117
imp 4118 8
imp 4053 4119
all 4120
all 4121
all 4122
spec 1105 688 3044
spec 4123 137 4124
spec 4013 52 4125
spec 3895 45 4126
spec 3611 12 4127
mp 3275 4128 1706
= 45 22
= 52 45
= 137 2
+ 22 12
+ 45 22
= 4134 2
= 2 52
refl 45
law 4137
subst 4136 45 1087 1706 4138
+ 2 22
= 4140 421
= 2 45
= 139 3055
imp 4143 8
all 4144
imp 4145 8
+ 3060 137
= 12 4147
imp 4148 8
all 4149
imp 4150 8
imp 4151 8
imp 4146 4152
imp 4153 8
imp 4154 3075
imp 4155 8
imp 4156 8
imp 21 4157
imp 4158 8
imp 4159 8
all 4160
imp 4161 8
imp 4162 8
all 4163
imp 4164 8
+ 1724 2
= 4166 3311
imp 4167 8
all 4168
imp 4169 8
+ 3316 688
= 12 4171
imp 4172 8
all 4173
imp 4174 8
imp 4175 8
imp 4170 4176
imp 4177 8
imp 4178 3479
imp 4179 8
imp 4180 8
imp 21 4181
imp 4182 8
imp 4183 8
all 4184
imp 4185 8
imp 4186 8
all 4187
imp 4188 8
= 24 3311
imp 4190 8
all 4191
imp 4192 8
+ 3316 22
= 12 4194
imp 4195 8
all 4196
imp 4197 8
imp 4198 8
imp 4193 4199
imp 4200 8
imp 4201 3479
imp 4202 8
imp 4203 8
imp 21 4204
imp 4205 8
imp 4206 8
all 4207
imp 4208 8
imp 4209 8
all 4210
imp 4211 8
= 45 2
imp 4212 4213
imp 4189 4214
* 179 4
s 4216
= 291 4217
imp 4218 8
all 4219
imp 4220 8
* 2 4217
+ 4222 45
= 12 4223
imp 4224 8
all 4225
imp 4226 8
imp 4227 8
imp 4221 4228
imp 4229 8
= 38 246
imp 4231 8
all 4232
imp 4233 8
imp 4234 3788
all 4235
imp 4236 8
imp 4230 4237
imp 4238 8
imp 4239 8
imp 21 4240
imp 4241 8
imp 4242 8
all 4243
imp 4244 8
imp 4245 8
all 4246
imp 4247 8
= 24 4217
imp 4249 8
all 4250
imp 4251 8
+ 4222 22
= 12 4253
imp 4254 8
all 4255
imp 4256 8
imp 4257 8
imp 4252 4258
imp 4259 8
imp 4260 4237
imp 4261 8
imp 4262 8
imp 21 4263
imp 4264 8
imp 4265 8
all 4266
imp 4267 8
imp 4268 8
all 4269
imp 4270 8
imp 4271 1272
imp 4248 4272
all 4273
spec 4274 22 1706
spec 4215 4 4275
mp 4165 4276 1706
mp 3086 4277 1706
refl 22
law 4279
subst 4142 22 4 4278 4280
+ 12 2
= 4282 421
= 2 22
= 45 407
imp 4285 8
imp 3218 4286
imp 4287 8
imp 4288 8
imp 3101 4289
imp 4290 8
imp 4291 8
all 4292
imp 4293 8
imp 4294 8
all 4295
imp 4296 8
= 52 407
imp 4298 8
imp 3588 4299
imp 4300 8
imp 4301 8
imp 3505 4302
imp 4303 8
imp 4304 8
all 4305
imp 4306 8
imp 4307 8
all 4308
imp 4309 8
= 22 2
imp 3599 4311
imp 4310 4312
* 179 169
s 4314
= 44 4315
imp 4316 8
all 4317
imp 4318 8
* 2 4315
+ 4320 12
= 542 4321
imp 4322 8
all 4323
imp 4324 8
imp 4325 8
imp 4319 4326
imp 4327 8
= 744 140
imp 4329 8
all 4330
imp 4331 8
imp 4332 239
+ 140 2
= 4334 249
imp 4335 8
all 4336
imp 4337 8
+ 507 22
= 4339 261
= 291 2569
imp 4341 8
all 4342
imp 4343 8
+ 2574 45
= 12 4345
imp 4346 8
all 4347
imp 4348 8
imp 4349 8
imp 4344 4350
imp 4351 8
imp 4352 8
imp 2567 4353
imp 4354 8
imp 4355 8
imp 93 4356
imp 4357 8
imp 4358 8
all 4359
imp 4360 8
imp 4361 8
all 4362
imp 4363 8
imp 4364 357
imp 4365 8
imp 4366 8
imp 791 4367
imp 4368 8
imp 4369 8
imp 4340 4370
imp 4371 8
imp 4372 8
all 4373
imp 4374 8
imp 4375 8
all 4376
imp 4377 8
imp 4378 8
all 4379
imp 4380 8
imp 4381 8
all 4382
imp 4383 8
imp 4338 4384
imp 4385 8
imp 4333 4386
imp 4387 8
imp 4388 383
imp 4389 8
imp 4390 8
imp 231 4391
imp 4392 8
imp 4393 8
imp 1004 4394
imp 4395 8
imp 4396 8
imp 742 4397
imp 4398 8
imp 4399 8
all 4400
imp 4401 8
imp 4402 8
all 4403
imp 4404 8
imp 4405 8
all 4406
imp 4407 8
imp 4408 8
all 4409
imp 4410 8
imp 4411 1249
imp 4412 8
imp 4413 8
imp 4328 4414
imp 4415 8
imp 4416 8
all 4417
imp 4418 8
imp 4419 8
all 4420
imp 4421 8
imp 4411 409
imp 4423 8
imp 4424 8
imp 4328 4425
imp 4426 8
imp 4427 8
all 4428
imp 4429 8
imp 4430 8
all 4431
imp 4432 8
imp 4433 1272
imp 4422 4434
all 4435
imp 1884 1249
imp 4437 8
imp 4438 8
imp 1758 4439
imp 4440 8
imp 4441 8
all 4442
imp 4443 8
imp 4444 8
all 4445
imp 4446 8
imp 1895 1272
imp 4447 4448
all 4449
all 4450
imp 2214 1252
imp 4452 8
imp 4453 8
all 4454
imp 4455 8
imp 4456 8
all 4457
imp 4458 8
imp 2214 1263
imp 4460 8
imp 4461 8
all 4462
imp 4463 8
imp 4464 8
all 4465
imp 4466 8
imp 4467 1272
imp 4459 4468
all 4469
all 4470
all 4471
= 94 1115
imp 4473 8
all 4474
imp 4475 8
imp 4476 8
imp 1113 4477
imp 4478 8
imp 4479 1252
imp 4480 8
imp 4481 8
all 4482
imp 4483 8
imp 4484 8
all 4485
imp 4486 8
imp 4479 1263
imp 4488 8
imp 4489 8
all 4490
imp 4491 8
imp 4492 8
all 4493
imp 4494 8
imp 4495 1272
imp 4487 4496
all 4497
all 4498
all 4499
all 4500
mp 1280 1706 1706
spec 1279 234 4502
spec 4501 316 4503
spec 4472 688 4504
spec 4451 137 4505
spec 4436 12 4506
spec 4313 2 4507
mp 4297 4508 1706
mp 3229 4509 1706
refl 12
law 4511
subst 4284 12 2 4510 4512
refl 1087
law 4514
subst 4283 2 12 4513 4515
subst 4141 4 22 4281 4516
subst 4135 1087 45 4139 4517
subst 4132 4133 45 4518 1706
intro 4519
mp 3230 1706 1706
intro 4521
intro 4522
mp 3232 1706 4523
intro 4524
dne 4525
mp 3230 4520 4526
intro 4527
mp 3229 1706 1706
intro 4529
intro 4530
mp 3232 1706 4531
intro 4532
dne 4533
mp 3229 4528 4534
intro 4535
mp 3233 1706 1706
intro 4537
intro 4538
mp 3235 1706 4539
intro 4540
dne 4541
mp 3233 4536 4542
intro 4543
mp 3086 1706 1706
intro 4545
intro 4546
mp 3235 1706 4547
intro 4548
dne 4549
mp 3086 4544 4550
intro 4551
mp 3236 4552 1706
mp 4131 1706 4553
intro 4554
gen 4555
mp 3238 1706 4556
intro 4557
dne 4558
mp 4130 1706 4559
intro 4560
gen 4561
mp 3241 4129 4562
intro 4563
dne 4564
intro 4565
mp 2134 1706 1706
intro 4567
intro 4568
mp 2136 1706 4569
intro 4570
dne 4571
mp 2134 4566 4572
intro 4573
mp 2133 1706 1706
intro 4575
intro 4576
mp 2136 1706 4577
intro 4578
dne 4579
mp 2133 4574 4580
intro 4581
mp 2137 1706 1706
intro 4583
intro 4584
mp 2139 1706 4585
intro 4586
dne 4587
mp 2137 4582 4588
intro 4589
mp 1920 1706 1706
intro 4591
intro 4592
mp 2139 1706 4593
intro 4594
dne 4595
mp 1920 4590 4596
intro 4597
mp 2140 4598 1706
mp 3052 1706 4599
intro 4600
gen 4601
mp 2142 1706 4602
intro 4603
dne 4604
mp 3051 1706 4605
intro 4606
gen 4607
mp 2145 3050 4608
intro 4609
dne 4610
intro 4611
intro 4612
gen 4613
gen 4614
intro 4615
gen 4616
mp 1568 1723 4617
gen 4618
gen 4619
gen 4620
intro 4621
intro 4622
intro 4623
intro 4624
intro 1706
mp 1281 4625 4626
intro 4627
mp 1107 4628 4626
intro 4629
mp 471 4630 4626"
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
