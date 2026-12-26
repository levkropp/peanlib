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
v n4
s 25
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 4
+ 43 2
v n5
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
* 23 25
s 53
= 52 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 45 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
v n11
* 46 68
s 69
= 52 70
imp 71 8
all 72
imp 73 8
v n12
* 2 70
+ 76 12
= 75 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 74 82
imp 83 8
s 1
+ 85 2
= 86 6
imp 87 8
all 88
imp 89 8
+ 13 1
= 12 91
imp 92 8
all 93
imp 94 8
imp 95 8
imp 90 96
imp 97 8
v n18
= 52 99
imp 100 8
all 101
imp 102 8
* 51 22
s 104
= 44 105
imp 106 8
all 107
imp 108 8
* 2 105
+ 110 4
= 25 111
imp 112 8
all 113
imp 114 8
imp 115 8
imp 109 116
imp 117 8
* 51 4
s 119
+ 120 2
s 51
* 122 22
s 123
= 121 124
imp 125 8
all 126
imp 127 8
* 2 124
+ 129 119
= 25 130
imp 131 8
all 132
imp 133 8
imp 134 8
imp 128 135
imp 136 8
imp 118 137
imp 103 138
all 139
all 140
v n6
s 142
+ 143 2
v n16
s 145
* 146 4
s 147
= 144 148
imp 149 8
all 150
imp 151 8
* 2 148
+ 153 142
= 12 154
imp 155 8
all 156
imp 157 8
imp 158 8
imp 152 159
imp 160 8
imp 161 8
imp 141 162
imp 163 8
imp 164 8
imp 98 165
imp 166 8
imp 167 8
all 168
imp 169 8
imp 170 8
all 171
imp 172 8
v n13
s 174
= 52 175
imp 176 8
all 177
imp 178 8
imp 179 138
all 180
all 181
+ 46 2
s 68
s 184
* 185 4
s 186
= 183 187
imp 188 8
all 189
imp 190 8
* 2 187
+ 192 45
= 12 193
imp 194 8
all 195
imp 196 8
imp 197 8
imp 191 198
imp 199 8
imp 200 8
imp 182 201
imp 202 8
imp 203 8
imp 98 204
imp 205 8
imp 206 8
all 207
imp 208 8
imp 209 8
all 210
imp 211 8
= 12 0
= 4 0
imp 213 214
= 3 22
imp 216 8
all 217
imp 218 8
= 44 25
imp 220 8
all 221
imp 222 8
* 22 12
+ 224 2
= 225 25
imp 226 8
imp 223 227
imp 228 8
imp 229 8
all 230
imp 231 8
imp 219 232
imp 233 8
imp 215 234
imp 235 8
v n14
s 237
s 238
+ 239 2
v n9
= 240 241
imp 242 8
all 243
imp 244 8
= 2 0
imp 245 246
+ 241 2
= 248 238
imp 249 8
all 250
imp 251 8
+ 75 22
v n17
s 254
= 253 255
v n22
s 257
= 52 258
imp 259 8
all 260
imp 261 8
imp 262 138
all 263
all 264
v n20
s 266
s 267
* 268 4
s 269
= 183 270
imp 271 8
all 272
imp 273 8
* 2 270
+ 275 45
= 12 276
imp 277 8
all 278
imp 279 8
imp 280 8
imp 274 281
imp 282 8
imp 283 8
imp 265 284
imp 285 8
imp 286 8
imp 98 287
imp 288 8
imp 289 8
all 290
imp 291 8
imp 292 8
all 293
imp 294 8
= 52 254
imp 296 8
all 297
imp 298 8
imp 299 138
all 300
all 301
+ 26 2
v n15
s 304
* 305 4
s 306
= 303 307
imp 308 8
all 309
imp 310 8
* 2 307
+ 312 25
= 12 313
imp 314 8
all 315
imp 316 8
imp 317 8
imp 311 318
imp 319 8
imp 320 8
imp 302 321
imp 322 8
imp 323 8
imp 98 324
imp 325 8
imp 326 8
all 327
imp 328 8
imp 329 8
all 330
imp 331 8
v n8
= 52 333
imp 334 8
all 335
imp 336 8
imp 337 138
all 338
all 339
* 143 4
s 341
= 24 342
imp 343 8
all 344
imp 345 8
* 2 342
+ 347 22
= 12 348
imp 349 8
all 350
imp 351 8
imp 352 8
imp 346 353
imp 354 8
imp 355 8
imp 340 356
imp 357 8
imp 358 8
imp 98 359
imp 360 8
imp 361 8
all 362
imp 363 8
imp 364 8
all 365
imp 366 8
* 4 2
* 368 25
= 369 12
imp 370 8
imp 367 371
imp 372 8
imp 373 8
imp 332 374
imp 375 8
imp 376 8
imp 295 377
imp 378 8
imp 379 8
imp 256 380
imp 381 8
imp 382 8
all 383
imp 384 8
imp 385 8
all 386
imp 387 8
imp 388 8
all 389
imp 390 8
imp 391 8
all 392
imp 393 8
imp 252 394
imp 395 8
imp 247 396
imp 397 8
= 25 368
imp 399 8
imp 398 400
imp 401 8
imp 402 8
imp 236 403
imp 404 8
imp 405 8
imp 212 406
imp 407 8
imp 408 8
imp 173 409
imp 410 8
imp 411 8
all 412
imp 413 8
imp 414 8
all 415
imp 416 8
imp 417 8
all 418
imp 419 8
imp 420 8
all 421
imp 422 8
* 2 4
= 12 424
imp 425 8
imp 423 426
imp 427 8
imp 428 8
imp 84 429
imp 430 8
imp 431 8
all 432
imp 433 8
imp 434 8
all 435
imp 436 8
+ 12 4
s 438
+ 439 2
s 23
* 441 25
s 442
= 440 443
imp 444 8
all 445
imp 446 8
* 2 443
+ 448 438
= 45 449
imp 450 8
all 451
imp 452 8
imp 453 8
imp 447 454
imp 455 8
imp 456 8
imp 437 457
imp 458 8
imp 459 8
imp 67 460
imp 461 8
imp 462 8
all 463
imp 464 8
imp 465 8
all 466
imp 467 8
imp 50 468
all 469
imp 470 8
imp 42 471
imp 472 8
imp 473 8
imp 21 474
imp 475 8
imp 476 8
all 477
imp 478 8
imp 479 8
all 480
imp 481 8
= 303 342
imp 483 8
all 484
imp 485 8
+ 347 25
= 12 487
imp 488 8
all 489
imp 490 8
imp 491 8
imp 486 492
imp 493 8
v n7
= 44 495
imp 496 8
all 497
imp 498 8
* 46 174
s 500
= 52 501
imp 502 8
all 503
imp 504 8
* 2 501
+ 506 12
= 237 507
imp 508 8
all 509
imp 510 8
imp 511 8
imp 505 512
imp 513 8
= 52 266
imp 515 8
all 516
imp 517 8
imp 518 138
all 519
all 520
s 99
* 522 4
s 523
= 144 524
imp 525 8
all 526
imp 527 8
* 2 524
+ 529 142
= 12 530
imp 531 8
all 532
imp 533 8
imp 534 8
imp 528 535
imp 536 8
imp 537 8
imp 521 538
imp 539 8
imp 540 8
imp 98 541
imp 542 8
imp 543 8
all 544
imp 545 8
imp 546 8
all 547
imp 548 8
s 146
+ 550 2
= 551 241
imp 552 8
all 553
imp 554 8
imp 555 246
= 248 146
imp 557 8
all 558
imp 559 8
v n19
s 561
= 253 562
v n24
s 564
= 52 565
imp 566 8
all 567
imp 568 8
imp 569 138
all 570
all 571
s 258
* 573 4
s 574
= 183 575
imp 576 8
all 577
imp 578 8
* 2 575
+ 580 45
= 12 581
imp 582 8
all 583
imp 584 8
imp 585 8
imp 579 586
imp 587 8
imp 588 8
imp 572 589
imp 590 8
imp 591 8
imp 98 592
imp 593 8
imp 594 8
all 595
imp 596 8
imp 597 8
all 598
imp 599 8
imp 600 377
imp 601 8
imp 602 8
imp 563 603
imp 604 8
imp 605 8
all 606
imp 607 8
imp 608 8
all 609
imp 610 8
imp 611 8
all 612
imp 613 8
imp 614 8
all 615
imp 616 8
imp 560 617
imp 618 8
imp 556 619
imp 620 8
imp 621 400
imp 622 8
imp 623 8
imp 236 624
imp 625 8
imp 626 8
imp 212 627
imp 628 8
imp 629 8
imp 549 630
imp 631 8
imp 632 8
all 633
imp 634 8
imp 635 8
all 636
imp 637 8
imp 638 8
all 639
imp 640 8
imp 641 8
all 642
imp 643 8
imp 644 426
imp 645 8
imp 646 8
imp 514 647
imp 648 8
imp 649 8
all 650
imp 651 8
imp 652 8
all 653
imp 654 8
imp 655 457
imp 656 8
imp 657 8
imp 67 658
imp 659 8
imp 660 8
all 661
imp 662 8
imp 663 8
all 664
imp 665 8
imp 499 666
all 667
imp 668 8
imp 494 669
imp 670 8
imp 671 8
imp 21 672
imp 673 8
imp 674 8
all 675
imp 676 8
imp 677 8
all 678
imp 679 8
* 143 333
s 681
= 52 682
imp 683 8
all 684
imp 685 8
* 2 682
+ 687 12
= 241 688
imp 689 8
all 690
imp 691 8
imp 692 8
imp 686 693
imp 694 8
= 52 304
imp 696 8
all 697
imp 698 8
imp 699 138
all 700
all 701
* 175 4
s 703
= 144 704
imp 705 8
all 706
imp 707 8
* 2 704
+ 709 142
= 12 710
imp 711 8
all 712
imp 713 8
imp 714 8
imp 708 715
imp 716 8
imp 717 8
imp 702 718
imp 719 8
imp 720 8
imp 98 721
imp 722 8
imp 723 8
all 724
imp 725 8
imp 726 8
all 727
imp 728 8
= 52 238
imp 730 8
all 731
imp 732 8
imp 733 138
all 734
all 735
s 75
s 737
* 738 4
s 739
= 183 740
imp 741 8
all 742
imp 743 8
* 2 740
+ 745 45
= 12 746
imp 747 8
all 748
imp 749 8
imp 750 8
imp 744 751
imp 752 8
imp 753 8
imp 736 754
imp 755 8
imp 756 8
imp 98 757
imp 758 8
imp 759 8
all 760
imp 761 8
imp 762 8
all 763
imp 764 8
+ 185 2
v n10
= 766 767
imp 768 8
all 769
imp 770 8
imp 771 246
+ 767 2
= 773 184
imp 774 8
all 775
imp 776 8
+ 174 22
= 778 238
= 52 562
imp 780 8
all 781
imp 782 8
imp 783 138
all 784
all 785
s 255
* 787 4
s 788
= 183 789
imp 790 8
all 791
imp 792 8
* 2 789
+ 794 45
= 12 795
imp 796 8
all 797
imp 798 8
imp 799 8
imp 793 800
imp 801 8
imp 802 8
imp 786 803
imp 804 8
imp 805 8
imp 98 806
imp 807 8
imp 808 8
all 809
imp 810 8
imp 811 8
all 812
imp 813 8
= 303 148
imp 815 8
all 816
imp 817 8
+ 153 25
= 12 819
imp 820 8
all 821
imp 822 8
imp 823 8
imp 818 824
imp 825 8
imp 826 8
imp 141 827
imp 828 8
imp 829 8
imp 98 830
imp 831 8
imp 832 8
all 833
imp 834 8
imp 835 8
all 836
imp 837 8
imp 838 374
imp 839 8
imp 840 8
imp 814 841
imp 842 8
imp 843 8
imp 779 844
imp 845 8
imp 846 8
all 847
imp 848 8
imp 849 8
all 850
imp 851 8
imp 852 8
all 853
imp 854 8
imp 855 8
all 856
imp 857 8
imp 777 858
imp 859 8
imp 772 860
imp 861 8
imp 862 400
imp 863 8
imp 864 8
imp 236 865
imp 866 8
imp 867 8
imp 765 868
imp 869 8
imp 870 8
imp 729 871
imp 872 8
imp 873 8
all 874
imp 875 8
imp 876 8
all 877
imp 878 8
imp 879 8
all 880
imp 881 8
imp 882 8
all 883
imp 884 8
imp 885 426
imp 886 8
imp 887 8
imp 695 888
imp 889 8
imp 890 8
all 891
imp 892 8
imp 893 8
all 894
imp 895 8
+ 4 2
= 12 897
imp 898 8
imp 896 899
imp 900 8
imp 901 8
imp 680 902
imp 903 8
imp 904 8
all 905
imp 906 8
imp 907 8
all 908
imp 909 8
imp 482 910
all 911
all 912
all 913
all 914
all 915"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
+ 51 1
* 51 5
s 330
= 329 331
imp 332 89
all 333
imp 334 89
* 1 331
+ 336 0
= 17 337
imp 338 89
all 339
imp 340 89
imp 341 89
imp 335 342
imp 343 89
+ 234 1
s 211
* 346 5
s 347
= 345 348
imp 349 89
all 350
imp 351 89
* 1 348
+ 353 112
= 17 354
imp 355 89
all 356
imp 357 89
imp 358 89
imp 352 359
imp 360 89
= 7 214
imp 362 89
all 363
imp 364 89
v n11
* 214 366
s 367
= 160 368
imp 369 89
all 370
imp 371 89
v n12
* 1 368
+ 374 17
= 373 375
imp 376 89
all 377
imp 378 89
imp 379 89
imp 372 380
imp 381 89
s 51
+ 383 1
= 384 331
imp 385 89
all 386
imp 387 89
+ 336 51
= 17 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 388 394
imp 395 89
v n18
= 160 397
imp 398 89
all 399
imp 400 89
* 159 5
s 402
+ 403 1
s 159
* 405 112
s 406
= 404 407
imp 408 89
all 409
imp 410 89
* 1 407
+ 412 402
= 127 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 411 418
imp 419 89
imp 280 420
imp 401 421
all 422
all 423
v n6
s 425
+ 426 1
v n16
s 428
* 429 5
s 430
= 427 431
imp 432 89
all 433
imp 434 89
* 1 431
+ 436 425
= 17 437
imp 438 89
all 439
imp 440 89
imp 441 89
imp 435 442
imp 443 89
imp 444 89
imp 424 445
imp 446 89
imp 447 89
imp 396 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 453 89
all 454
imp 455 89
v n13
s 457
= 160 458
imp 459 89
all 460
imp 461 89
imp 462 421
all 463
all 464
+ 214 1
s 366
s 467
* 468 5
s 469
= 466 470
imp 471 89
all 472
imp 473 89
* 1 470
+ 475 213
= 17 476
imp 477 89
all 478
imp 479 89
imp 480 89
imp 474 481
imp 482 89
imp 483 89
imp 465 484
imp 485 89
imp 486 89
imp 396 487
imp 488 89
imp 489 89
all 490
imp 491 89
imp 492 89
all 493
imp 494 89
= 17 0
= 5 0
imp 496 497
= 329 112
imp 499 89
all 500
imp 501 89
= 7 127
imp 503 89
all 504
imp 505 89
* 112 17
+ 507 1
= 508 127
imp 509 89
imp 506 510
imp 511 89
imp 512 89
all 513
imp 514 89
imp 502 515
imp 516 89
imp 498 517
imp 518 89
v n14
s 520
s 521
+ 522 1
v n9
= 523 524
imp 525 89
all 526
imp 527 89
imp 528 174
+ 524 1
= 530 521
imp 531 89
all 532
imp 533 89
+ 373 112
v n17
s 536
= 535 537
v n22
s 539
= 160 540
imp 541 89
all 542
imp 543 89
imp 544 421
all 545
all 546
v n20
s 548
s 549
* 550 5
s 551
= 466 552
imp 553 89
all 554
imp 555 89
* 1 552
+ 557 213
= 17 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 556 563
imp 564 89
imp 565 89
imp 547 566
imp 567 89
imp 568 89
imp 396 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 574 89
all 575
imp 576 89
= 160 536
imp 578 89
all 579
imp 580 89
imp 581 421
all 582
all 583
v n15
s 585
* 586 5
s 587
= 212 588
imp 589 89
all 590
imp 591 89
* 1 588
+ 593 127
= 17 594
imp 595 89
all 596
imp 597 89
imp 598 89
imp 592 599
imp 600 89
imp 601 89
imp 584 602
imp 603 89
imp 604 89
imp 396 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 89
all 611
imp 612 89
v n8
= 160 614
imp 615 89
all 616
imp 617 89
imp 618 421
all 619
all 620
* 426 5
s 622
= 345 623
imp 624 89
all 625
imp 626 89
* 1 623
+ 628 112
= 17 629
imp 630 89
all 631
imp 632 89
imp 633 89
imp 627 634
imp 635 89
imp 636 89
imp 621 637
imp 638 89
imp 639 89
imp 396 640
imp 641 89
imp 642 89
all 643
imp 644 89
imp 645 89
all 646
imp 647 89
* 59 127
= 649 17
imp 650 89
imp 648 651
imp 652 89
imp 653 89
imp 613 654
imp 655 89
imp 656 89
imp 577 657
imp 658 89
imp 659 89
imp 538 660
imp 661 89
imp 662 89
all 663
imp 664 89
imp 665 89
all 666
imp 667 89
imp 668 89
all 669
imp 670 89
imp 671 89
all 672
imp 673 89
imp 534 674
imp 675 89
imp 529 676
imp 677 89
= 127 59
imp 679 89
imp 678 680
imp 681 89
imp 682 89
imp 519 683
imp 684 89
imp 685 89
imp 495 686
imp 687 89
imp 688 89
imp 456 689
imp 690 89
imp 691 89
all 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 89
all 701
imp 702 89
= 17 64
imp 704 89
imp 703 705
imp 706 89
imp 707 89
imp 382 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
s 18
+ 717 1
s 234
* 719 127
s 720
= 718 721
imp 722 89
all 723
imp 724 89
* 1 721
+ 726 18
= 213 727
imp 728 89
all 729
imp 730 89
imp 731 89
imp 725 732
imp 733 89
imp 734 89
imp 716 735
imp 736 89
imp 737 89
imp 309 738
imp 739 89
imp 740 89
all 741
imp 742 89
imp 743 89
all 744
imp 745 89
imp 365 746
all 747
imp 748 89
imp 361 749
imp 750 89
imp 751 89
imp 344 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 757 89
all 758
hyp
v n7
s 761
* 762 5
s 763
= 212 764
imp 765 89
all 766
imp 767 89
* 1 764
+ 769 127
= 17 770
imp 771 89
all 772
imp 773 89
imp 774 89
imp 768 775
imp 776 89
= 7 614
imp 778 89
all 779
imp 780 89
* 214 520
s 782
= 160 783
imp 784 89
all 785
imp 786 89
* 1 783
+ 788 17
= 585 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 787 794
imp 795 89
v n21
= 160 797
imp 798 89
all 799
imp 800 89
imp 801 421
all 802
all 803
v n19
s 805
* 806 5
s 807
= 427 808
imp 809 89
all 810
imp 811 89
* 1 808
+ 813 425
= 17 814
imp 815 89
all 816
imp 817 89
imp 818 89
imp 812 819
imp 820 89
imp 821 89
imp 804 822
imp 823 89
imp 824 89
imp 396 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
s 537
+ 834 1
= 835 524
imp 836 89
all 837
imp 838 89
imp 839 174
= 530 537
imp 841 89
all 842
imp 843 89
= 535 549
v n25
s 846
= 160 847
imp 848 89
all 849
imp 850 89
imp 851 421
all 852
all 853
v n23
s 855
s 856
* 857 5
s 858
= 466 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 213
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 854 873
imp 874 89
imp 875 89
imp 396 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 884 657
imp 885 89
imp 886 89
imp 845 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 844 901
imp 902 89
imp 840 903
imp 904 89
imp 905 680
imp 906 89
imp 907 89
imp 519 908
imp 909 89
imp 910 89
imp 495 911
imp 912 89
imp 913 89
imp 833 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 705
imp 929 89
imp 930 89
imp 796 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 735
imp 940 89
imp 941 89
imp 309 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 781 950
all 951
imp 952 89
imp 777 953
imp 954 89
imp 955 89
imp 344 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
* 762 524
s 965
= 160 966
imp 967 89
all 968
imp 969 89
v n10
* 1 966
+ 972 17
= 971 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 970 978
imp 979 89
= 160 428
imp 981 89
all 982
imp 983 89
imp 984 421
all 985
all 986
* 521 5
s 988
= 427 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 425
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 1002 89
imp 987 1003
imp 1004 89
imp 1005 89
imp 396 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
= 160 586
imp 1015 89
all 1016
imp 1017 89
imp 1018 421
all 1019
all 1020
s 458
* 1022 5
s 1023
= 466 1024
imp 1025 89
all 1026
imp 1027 89
* 1 1024
+ 1029 213
= 17 1030
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 1028 1035
imp 1036 89
imp 1037 89
imp 1021 1038
imp 1039 89
imp 1040 89
imp 396 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
s 373
s 1050
+ 1051 1
= 1052 366
imp 1053 89
all 1054
imp 1055 89
imp 1056 174
+ 366 1
= 1058 1050
imp 1059 89
all 1060
imp 1061 89
+ 520 112
= 1063 586
= 160 549
imp 1065 89
all 1066
imp 1067 89
imp 1068 421
all 1069
all 1070
s 397
s 1072
* 1073 5
s 1074
= 466 1075
imp 1076 89
all 1077
imp 1078 89
* 1 1075
+ 1080 213
= 17 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
imp 1079 1086
imp 1087 89
imp 1088 89
imp 1071 1089
imp 1090 89
imp 1091 89
imp 396 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
= 160 805
imp 1101 89
all 1102
imp 1103 89
imp 1104 421
all 1105
all 1106
* 537 5
s 1108
= 212 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 127
= 17 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
imp 1122 89
imp 1107 1123
imp 1124 89
imp 1125 89
imp 396 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1134 654
imp 1135 89
imp 1136 89
imp 1100 1137
imp 1138 89
imp 1139 89
imp 1064 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1062 1154
imp 1155 89
imp 1057 1156
imp 1157 89
imp 1158 680
imp 1159 89
imp 1160 89
imp 519 1161
imp 1162 89
imp 1163 89
imp 1049 1164
imp 1165 89
imp 1166 89
imp 1014 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 705
imp 1182 89
imp 1183 89
imp 980 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
= 112 8
imp 1193 89
imp 1192 1194
imp 1195 89
imp 1196 89
imp 964 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
s 614
* 1206 5
s 1207
= 212 1208
imp 1209 89
all 1210
imp 1211 89
* 1 1208
+ 1213 127
= 17 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1212 1219
imp 1220 89
= 7 524
imp 1222 89
all 1223
imp 1224 89
* 214 585
s 1226
= 160 1227
imp 1228 89
all 1229
imp 1230 89
* 1 1227
+ 1232 17
= 428 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1231 1238
imp 1239 89
= 160 539
imp 1241 89
all 1242
imp 1243 89
imp 1244 421
all 1245
all 1246
* 549 5
s 1248
= 427 1249
imp 1250 89
all 1251
imp 1252 89
* 1 1249
+ 1254 425
= 17 1255
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
imp 1253 1260
imp 1261 89
imp 1262 89
imp 1247 1263
imp 1264 89
imp 1265 89
imp 396 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
+ 1073 1
= 1275 524
imp 1276 89
all 1277
imp 1278 89
imp 1279 174
= 530 1072
imp 1281 89
all 1282
imp 1283 89
s 797
= 535 1285
v n26
s 1287
= 160 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 421
all 1293
all 1294
v n24
s 1296
s 1297
* 1298 5
s 1299
= 466 1300
imp 1301 89
all 1302
imp 1303 89
* 1 1300
+ 1305 213
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1304 1311
imp 1312 89
imp 1313 89
imp 1295 1314
imp 1315 89
imp 1316 89
imp 396 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 657
imp 1326 89
imp 1327 89
imp 1286 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1284 1342
imp 1343 89
imp 1280 1344
imp 1345 89
imp 1346 680
imp 1347 89
imp 1348 89
imp 519 1349
imp 1350 89
imp 1351 89
imp 495 1352
imp 1353 89
imp 1354 89
imp 1274 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 705
imp 1370 89
imp 1371 89
imp 1240 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 735
imp 1381 89
imp 1382 89
imp 309 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1225 1391
all 1392
imp 1393 89
imp 1221 1394
imp 1395 89
imp 1396 89
imp 344 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
* 1206 971
s 1406
= 160 1407
imp 1408 89
all 1409
imp 1410 89
* 1 1407
+ 1412 17
= 366 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1411 1418
imp 1419 89
= 427 588
imp 1421 89
all 1422
imp 1423 89
+ 593 425
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1424 1430
imp 1431 89
imp 1432 89
imp 584 1433
imp 1434 89
imp 1435 89
imp 396 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
= 160 429
imp 1445 89
all 1446
imp 1447 89
imp 1448 421
all 1449
all 1450
* 522 5
s 1452
= 466 1453
imp 1454 89
all 1455
imp 1456 89
* 1 1453
+ 1458 213
= 17 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1457 1464
imp 1465 89
imp 1466 89
imp 1451 1467
imp 1468 89
imp 1469 89
imp 396 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
+ 1022 1
= 1479 373
imp 1480 89
all 1481
imp 1482 89
imp 1483 174
+ 373 1
= 1485 458
imp 1486 89
all 1487
imp 1488 89
+ 585 112
= 1490 429
= 160 1285
imp 1492 89
all 1493
imp 1494 89
imp 1495 421
all 1496
all 1497
s 806
* 1499 5
s 1500
= 466 1501
imp 1502 89
all 1503
imp 1504 89
* 1 1501
+ 1506 213
= 17 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
imp 1505 1512
imp 1513 89
imp 1514 89
imp 1498 1515
imp 1516 89
imp 1517 89
imp 396 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
= 160 548
imp 1527 89
all 1528
imp 1529 89
imp 1530 421
all 1531
all 1532
* 1072 5
s 1534
= 212 1535
imp 1536 89
all 1537
imp 1538 89
* 1 1535
+ 1540 127
= 17 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
imp 1548 89
imp 1533 1549
imp 1550 89
imp 1551 89
imp 396 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 654
imp 1561 89
imp 1562 89
imp 1526 1563
imp 1564 89
imp 1565 89
imp 1491 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1489 1580
imp 1581 89
imp 1484 1582
imp 1583 89
imp 1584 680
imp 1585 89
imp 1586 89
imp 519 1587
imp 1588 89
imp 1589 89
imp 1478 1590
imp 1591 89
imp 1592 89
imp 1444 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 705
imp 1608 89
imp 1609 89
imp 1420 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
= 127 8
imp 1619 89
imp 1618 1620
imp 1621 89
imp 1622 89
imp 1405 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
* 426 112
s 1632
= 160 1633
imp 1634 89
all 1635
imp 1636 89
* 1 1633
+ 1638 17
= 127 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1637 1644
imp 1645 89
s 426
* 1647 112
s 1648
= 718 1649
imp 1650 89
all 1651
imp 1652 89
* 1 1649
+ 1654 18
= 127 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1653 1660
imp 1661 89
imp 1662 89
imp 1618 1663
imp 1664 89
imp 1665 89
imp 1646 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
= 212 211
imp 1674 89
all 1675
imp 1676 89
spec 747 112 760
spec 92 234 760
mp 1677 1678 1679
s 524
* 1681 5
s 1682
= 212 1683
imp 1684 89
all 1685
imp 1686 89
* 1 1683
+ 1688 127
= 17 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1687 1694
imp 1695 89
= 7 971
imp 1697 89
all 1698
imp 1699 89
* 214 428
s 1701
= 160 1702
imp 1703 89
all 1704
imp 1705 89
* 1 1702
+ 1707 17
= 536 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1706 1713
imp 1714 89
= 160 855
imp 1716 89
all 1717
imp 1718 89
imp 1719 421
all 1720
all 1721
* 1285 5
s 1723
= 427 1724
imp 1725 89
all 1726
imp 1727 89
* 1 1724
+ 1729 425
= 17 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
imp 1737 89
imp 1722 1738
imp 1739 89
imp 1740 89
imp 396 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
+ 1499 1
= 1750 524
imp 1751 89
all 1752
imp 1753 89
imp 1754 174
= 530 806
imp 1756 89
all 1757
imp 1758 89
= 535 540
v n27
s 1761
= 160 1762
imp 1763 89
all 1764
imp 1765 89
imp 1766 421
all 1767
all 1768
s 847
* 1770 5
s 1771
= 466 1772
imp 1773 89
all 1774
imp 1775 89
* 1 1772
+ 1777 213
= 17 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1776 1783
imp 1784 89
imp 1785 89
imp 1769 1786
imp 1787 89
imp 1788 89
imp 396 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 657
imp 1798 89
imp 1799 89
imp 1760 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1759 1814
imp 1815 89
imp 1755 1816
imp 1817 89
imp 1818 680
imp 1819 89
imp 1820 89
imp 519 1821
imp 1822 89
imp 1823 89
imp 495 1824
imp 1825 89
imp 1826 89
imp 1749 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 705
imp 1842 89
imp 1843 89
imp 1715 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 735
imp 1853 89
imp 1854 89
imp 309 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1700 1863
all 1864
imp 1865 89
imp 1696 1866
imp 1867 89
imp 1868 89
imp 344 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
* 1681 366
s 1878
= 160 1879
imp 1880 89
all 1881
imp 1882 89
* 1 1879
+ 1884 17
= 373 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1883 1890
imp 1891 89
= 160 537
imp 1893 89
all 1894
imp 1895 89
imp 1896 421
all 1897
all 1898
s 586
* 1900 5
s 1901
= 466 1902
imp 1903 89
all 1904
imp 1905 89
* 1 1902
+ 1907 213
= 17 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1906 1913
imp 1914 89
imp 1915 89
imp 1899 1916
imp 1917 89
imp 1918 89
imp 396 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
= 523 457
imp 1928 89
all 1929
imp 1930 89
imp 1931 174
+ 457 1
= 1933 521
imp 1934 89
all 1935
imp 1936 89
+ 428 112
= 1938 537
= 212 808
imp 1940 89
all 1941
imp 1942 89
+ 813 127
= 17 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1943 1949
imp 1950 89
imp 1951 89
imp 804 1952
imp 1953 89
imp 1954 89
imp 396 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 654
imp 1964 89
imp 1965 89
imp 577 1966
imp 1967 89
imp 1968 89
imp 1939 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1937 1983
imp 1984 89
imp 1932 1985
imp 1986 89
imp 1987 680
imp 1988 89
imp 1989 89
imp 519 1990
imp 1991 89
imp 1992 89
imp 1927 1993
imp 1994 89
imp 1995 89
imp 456 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 705
imp 2011 89
imp 2012 89
imp 1892 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
= 213 8
imp 2022 89
imp 2021 2023
imp 2024 89
imp 2025 89
imp 1877 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
s 971
* 2035 5
s 2036
= 212 2037
imp 2038 89
all 2039
imp 2040 89
* 1 2037
+ 2042 127
= 17 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2041 2048
imp 2049 89
= 7 366
imp 2051 89
all 2052
imp 2053 89
* 214 536
s 2055
= 160 2056
imp 2057 89
all 2058
imp 2059 89
* 1 2056
+ 2061 17
= 397 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2060 2067
imp 2068 89
= 160 1296
imp 2070 89
all 2071
imp 2072 89
imp 2073 421
all 2074
all 2075
* 540 5
s 2077
= 427 2078
imp 2079 89
all 2080
imp 2081 89
* 1 2078
+ 2083 425
= 17 2084
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
imp 2082 2089
imp 2090 89
imp 2091 89
imp 2076 2092
imp 2093 89
imp 2094 89
imp 396 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
+ 550 1
= 2104 524
imp 2105 89
all 2106
imp 2107 89
imp 2108 174
= 530 549
imp 2110 89
all 2111
imp 2112 89
= 535 856
v n28
s 2115
= 160 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 421
all 2121
all 2122
s 1288
* 2124 5
s 2125
= 466 2126
imp 2127 89
all 2128
imp 2129 89
* 1 2126
+ 2131 213
= 17 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2130 2137
imp 2138 89
imp 2139 89
imp 2123 2140
imp 2141 89
imp 2142 89
imp 396 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 657
imp 2152 89
imp 2153 89
imp 2114 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2113 2168
imp 2169 89
imp 2109 2170
imp 2171 89
imp 2172 680
imp 2173 89
imp 2174 89
imp 519 2175
imp 2176 89
imp 2177 89
imp 495 2178
imp 2179 89
imp 2180 89
imp 2103 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 705
imp 2196 89
imp 2197 89
imp 2069 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 735
imp 2207 89
imp 2208 89
imp 309 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2054 2217
all 2218
imp 2219 89
imp 2050 2220
imp 2221 89
imp 2222 89
imp 344 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
* 2035 373
s 2232
= 160 2233
imp 2234 89
all 2235
imp 2236 89
* 1 2233
+ 2238 17
= 457 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2237 2244
imp 2245 89
= 427 1109
imp 2247 89
all 2248
imp 2249 89
+ 1114 425
= 17 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2250 2256
imp 2257 89
imp 2258 89
imp 1107 2259
imp 2260 89
imp 2261 89
imp 396 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
= 160 1072
imp 2271 89
all 2272
imp 2273 89
imp 2274 421
all 2275
all 2276
s 429
* 2278 5
s 2279
= 466 2280
imp 2281 89
all 2282
imp 2283 89
* 1 2280
+ 2285 213
= 17 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2284 2291
imp 2292 89
imp 2293 89
imp 2277 2294
imp 2295 89
imp 2296 89
imp 396 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
+ 1900 1
= 2306 520
imp 2307 89
all 2308
imp 2309 89
imp 2310 174
+ 520 1
= 2312 586
imp 2313 89
all 2314
imp 2315 89
+ 536 112
= 2317 1072
= 160 856
imp 2319 89
all 2320
imp 2321 89
imp 2322 421
all 2323
all 2324
s 1285
* 2326 5
s 2327
= 466 2328
imp 2329 89
all 2330
imp 2331 89
* 1 2328
+ 2333 213
= 17 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
imp 2341 89
imp 2325 2342
imp 2343 89
imp 2344 89
imp 396 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
= 212 1249
imp 2354 89
all 2355
imp 2356 89
+ 1254 127
= 17 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2357 2363
imp 2364 89
imp 2365 89
imp 1247 2366
imp 2367 89
imp 2368 89
imp 396 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 654
imp 2378 89
imp 2379 89
imp 2353 2380
imp 2381 89
imp 2382 89
imp 2318 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2316 2397
imp 2398 89
imp 2311 2399
imp 2400 89
imp 2401 680
imp 2402 89
imp 2403 89
imp 519 2404
imp 2405 89
imp 2406 89
imp 2305 2407
imp 2408 89
imp 2409 89
imp 2270 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 705
imp 2425 89
imp 2426 89
imp 2246 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
= 425 8
imp 2436 89
imp 2435 2437
imp 2438 89
imp 2439 89
imp 2231 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
= 466 1683
imp 2449 89
all 2450
imp 2451 89
+ 1688 213
= 17 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2452 2458
imp 2459 89
imp 2460 1866
imp 2461 89
imp 2462 89
imp 344 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
= 213 25
imp 2472 89
imp 2021 2473
imp 2474 89
imp 2475 89
imp 2471 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
spec 2446 5 760
spec 2479 1 760
= 213 337
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 335 2488
imp 2489 89
= 345 764
imp 2491 89
all 2492
imp 2493 89
+ 769 112
= 213 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2494 2500
imp 2501 89
= 614 302
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 300 2507
imp 2508 89
= 614 727
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 725 2514
imp 2515 89
imp 2516 89
imp 939 2517
imp 2518 89
imp 2519 89
imp 2509 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 781 2528
all 2529
imp 2530 89
imp 2502 2531
imp 2532 89
imp 2533 89
imp 2490 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
spec 1403 112 760
* 51 112
s 2541
= 329 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 0
= 127 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
= 7 761
imp 2556 89
all 2557
imp 2558 89
* 234 425
s 2560
= 160 2561
imp 2562 89
all 2563
imp 2564 89
* 1 2561
+ 2566 17
= 761 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2565 2572
imp 2573 89
* 214 457
s 2575
= 160 2576
imp 2577 89
all 2578
imp 2579 89
* 1 2576
+ 2581 17
= 520 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2580 2587
imp 2588 89
= 427 1535
imp 2590 89
all 2591
imp 2592 89
+ 1540 425
= 17 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2593 2599
imp 2600 89
imp 2601 89
imp 1533 2602
imp 2603 89
imp 2604 89
imp 396 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
+ 2278 1
= 2614 524
imp 2615 89
all 2616
imp 2617 89
imp 2618 174
= 530 429
imp 2620 89
all 2621
imp 2622 89
= 535 806
= 160 1297
imp 2625 89
all 2626
imp 2627 89
imp 2628 421
all 2629
all 2630
s 540
* 2632 5
s 2633
= 466 2634
imp 2635 89
all 2636
imp 2637 89
* 1 2634
+ 2639 213
= 17 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2638 2645
imp 2646 89
imp 2647 89
imp 2631 2648
imp 2649 89
imp 2650 89
imp 396 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 657
imp 2660 89
imp 2661 89
imp 2624 2662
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
imp 2623 2676
imp 2677 89
imp 2619 2678
imp 2679 89
imp 2680 680
imp 2681 89
imp 2682 89
imp 519 2683
imp 2684 89
imp 2685 89
imp 495 2686
imp 2687 89
imp 2688 89
imp 2613 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 705
imp 2704 89
imp 2705 89
imp 2589 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
* 719 425
s 2715
= 718 2716
imp 2717 89
all 2718
imp 2719 89
* 1 2716
+ 2721 18
= 761 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2720 2727
imp 2728 89
imp 2729 89
imp 2714 2730
imp 2731 89
imp 2732 89
imp 2574 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2559 2741
all 2742
imp 2743 89
imp 1646 2744
imp 2745 89
imp 2746 89
imp 2555 2747
imp 2748 89
spec 2537 17 760
mp 2555 760 760
mp 1646 760 760
= 7 762
imp 2753 89
all 2754
imp 2755 89
= 7 1206
imp 2757 89
all 2758
imp 2759 89
* 234 761
s 2761
= 160 2762
imp 2763 89
all 2764
imp 2765 89
* 1 2762
+ 2767 17
= 614 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2766 2773
imp 2774 89
* 719 761
s 2776
= 718 2777
imp 2778 89
all 2779
imp 2780 89
* 1 2777
+ 2782 18
= 614 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2781 2788
imp 2789 89
imp 2790 89
imp 939 2791
imp 2792 89
imp 2793 89
imp 2775 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2760 2802
spec 2803 1 760
+ 761 1
= 2805 762
imp 2806 89
all 2807
imp 2808 89
+ 614 1
= 2810 5
imp 2811 89
all 2812
imp 2813 89
imp 2814 195
imp 618 2815
= 345 17
imp 2817 89
all 2818
imp 2819 89
= 345 5
imp 2821 89
all 2822
imp 2823 89
imp 108 2824
imp 2820 2825
all 2826
spec 125 176 760
spec 2827 425 2828
spec 2816 426 2829
mp 2559 2830 760
spec 102 425 760
mp 2809 2831 2832
mp 2756 2804 2833
intro 2834
gen 2835
mp 2743 2752 2836
intro 2837
mp 2746 2751 2838
intro 2839
mp 2749 2750 2840
intro 2841
mp 2539 2540 2842
intro 2843
mp 1405 760 2844
mp 1618 760 760
= 466 1649
imp 2847 89
all 2848
imp 2849 89
+ 1654 213
= 127 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2850 2856
imp 2857 89
s 762
* 2859 127
s 2860
= 427 2861
imp 2862 89
all 2863
imp 2864 89
* 1 2861
+ 2866 425
= 213 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2865 2872
imp 2873 89
= 7 2861
imp 2875 89
all 2876
imp 2877 89
+ 2866 5
= 213 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2878 2884
imp 2885 89
= 213 1
imp 2886 2887
imp 2874 2888
s 1206
* 2890 213
s 2891
= 160 2892
imp 2893 89
all 2894
imp 2895 89
* 1 2892
+ 2897 17
= 425 2898
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
imp 2896 2903
imp 2904 89
= 7 2892
imp 2906 89
all 2907
imp 2908 89
+ 2897 5
= 425 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2909 2915
imp 2916 89
imp 2917 104
imp 2905 2918
all 2919
= 7 2561
imp 2921 89
all 2922
imp 2923 89
+ 2566 5
= 761 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
imp 2924 2930
imp 2931 89
imp 2932 104
imp 2574 2933
all 2934
all 2935
= 614 314
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 313 2941
imp 2942 89
imp 2943 104
imp 2509 2944
all 2945
all 2946
all 2947
spec 327 112 760
spec 2948 17 2949
spec 2936 214 2950
spec 2920 127 2951
spec 2889 8 2952
mp 2858 2953 760
mp 1662 2954 760
mp 1619 2846 2955
intro 2956
mp 1622 2845 2957
intro 2958
mp 1625 2483 2959
intro 2960
mp 2481 2482 2961
intro 2962
intro 2963
mp 1662 760 760
intro 2965
intro 2966
mp 1664 760 2967
intro 2968
dne 2969
mp 1662 2964 2970
intro 2971
intro 2846
intro 2973
mp 1664 760 2974
intro 2975
dne 2976
mp 1618 2972 2977
intro 2978
mp 1665 760 760
intro 2980
intro 2981
mp 1667 760 2982
intro 2983
dne 2984
mp 1665 2979 2985
intro 2986
intro 2752
intro 2988
mp 1667 760 2989
intro 2990
dne 2991
mp 1646 2987 2992
intro 2993
mp 1668 2994 760
mp 2448 760 2995
intro 2996
gen 2997
mp 1670 760 2998
intro 2999
dne 3000
mp 2034 760 3001
intro 3002
gen 3003
mp 1673 1680 3004
intro 3005
dne 3006
intro 3007
mp 748 760 760
intro 3009
intro 3010
mp 750 760 3011
intro 3012
dne 3013
mp 748 3008 3014
intro 3015
mp 361 760 760
intro 3017
intro 3018
mp 750 760 3019
intro 3020
dne 3021
mp 361 3016 3022
intro 3023
mp 751 760 760
intro 3025
intro 3026
mp 753 760 3027
intro 3028
dne 3029
mp 751 3024 3030
intro 3031
mp 344 760 760
intro 3033
intro 3034
mp 753 760 3035
intro 3036
dne 3037
mp 344 3032 3038
intro 3039
mp 754 3040 760
mp 1631 760 3041
intro 3042
gen 3043
mp 756 760 3044
intro 3045
dne 3046
mp 1205 760 3047
intro 3048
gen 3049
mp 759 760 3050
intro 3051
dne 3052
intro 3053
gen 3054
gen 3055
gen 3056
gen 3057
gen 3058
intro 3059
* 296 1
+ 3061 5
= 3062 213
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 313 3067
imp 3068 89
+ 3061 17
= 3070 213
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 300 3075
imp 3076 89
* 211 213
s 3078
= 345 3079
imp 3080 89
all 3081
imp 3082 89
* 3079 1
+ 3084 112
= 3085 425
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3083 3090
imp 3091 89
= 7 3079
imp 3093 89
all 3094
imp 3095 89
+ 3084 5
= 3097 425
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3096 3102
imp 3103 89
= 17 1
imp 3104 3105
imp 3092 3106
* 214 425
s 3108
= 160 3109
imp 3110 89
all 3111
imp 3112 89
* 3109 1
+ 3114 17
= 3115 761
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3113 3120
imp 3121 89
= 7 3109
imp 3123 89
all 3124
imp 3125 89
+ 3114 5
= 3127 761
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3126 3132
imp 3133 89
imp 3134 104
imp 3122 3135
all 3136
= 240 614
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 238 3142
imp 3143 89
= 252 614
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 251 3149
imp 3150 89
imp 3151 104
imp 3144 3152
all 3153
all 3154
spec 264 127 760
spec 3155 266 3156
spec 3137 5 3157
spec 3107 1 3158
* 1 3079
+ 3160 5
= 425 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 3096 3166
imp 3167 89
imp 3168 3104
* 159 425
s 3170
= 7 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 5
= 761 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
* 3171 1
+ 3185 5
= 3186 761
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3175 3191
imp 3192 89
imp 3184 3193
all 3194
= 614 273
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 271 3200
imp 3201 89
= 282 614
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 271 3207
imp 3208 89
imp 3202 3209
all 3210
all 3211
spec 293 127 760
spec 3212 112 3213
spec 3195 17 3214
spec 3169 5 3215
mp 309 3216 760
mp 3077 3159 3217
spec 3169 1 3215
mp 321 3219 760
mp 3069 3218 3220
intro 3221
intro 3222
gen 3223
gen 3224
gen 3225
gen 3226
gen 3227
mp 328 3060 3228
intro 3229
mp 271 760 760
intro 3231
intro 3232
mp 279 760 3233
intro 3234
dne 3235
mp 271 760 3236
mp 277 760 760
intro 3238
intro 3239
mp 279 760 3240
intro 3241
dne 3242
spec 3072 1 760
* 296 5
+ 3245 17
= 3246 1
= 1 213
refl 127
law 3249
subst 3248 127 273 760 3250
= 3246 42
= 3061 301
spec 66 267 760
spec 3253 1 3254
refl 282
law 3256
subst 3252 281 272 3255 3257
subst 3247 273 127 3251 3258
mp 283 3244 3259
intro 3260
mp 3074 760 3261
intro 3262
gen 3263
mp 276 3243 3264
intro 3265
dne 3266
mp 286 3237 3267
intro 3268
intro 3269
gen 3270
gen 3271
gen 3272
gen 3273
mp 294 3230 3274
intro 3275
imp 224 89
all 3277
= 112 17
+ 219 17
= 220 3280
+ 1 127
+ 1 112
= 3282 3283
= 127 112
imp 3284 3285
+ 1 213
= 3287 13
= 213 5
imp 3288 3289
all 3290
spec 46 112 760
spec 3291 17 3292
spec 3286 219 3293
* 214 17
+ 3295 127
= 3296 1
= 425 1
* 214 1
+ 3299 112
+ 3295 112
= 3300 3301
= 1 5
= 1 17
= 8 112
imp 3305 89
all 3306
imp 3307 89
imp 3308 3105
imp 121 3309
spec 202 5 760
spec 3310 1 3311
= 345 214
imp 3313 89
all 3314
imp 3315 89
= 212 426
imp 3317 89
all 3318
imp 3319 89
* 214 5
+ 3321 112
= 3322 425
+ 3299 127
= 3324 425
imp 3325 187
imp 3323 3326
imp 3320 3327
= 466 762
imp 3329 89
all 3330
imp 3331 89
+ 622 127
= 3333 761
* 426 1
+ 3335 213
= 3336 761
imp 3337 187
imp 3334 3338
imp 3332 3339
all 3340
= 427 1206
imp 3342 89
all 3343
imp 3344 89
+ 763 213
= 3346 614
* 762 1
+ 3348 17
= 3349 614
imp 3350 187
imp 3347 3351
imp 3345 3352
all 3353
all 3354
= 212 1681
imp 3356 89
all 3357
imp 3358 89
+ 1207 112
= 3360 524
* 1206 1
+ 3362 17
= 3363 524
imp 3364 187
imp 3361 3365
imp 3359 3366
all 3367
all 3368
all 3369
= 220 971
= 223 971
imp 3372 187
imp 3371 3373
imp 218 3374
all 3375
all 3376
all 3377
all 3378
spec 232 213 760
spec 3379 127 3380
spec 3370 17 3381
spec 3355 112 3382
spec 3341 1 3383
spec 3328 5 3384
mp 3316 3385 760
mp 224 3386 760
mp 221 3387 760
mp 108 3312 3388
= 466 426
imp 3390 89
all 3391
imp 3392 89
= 3296 425
= 3300 425
imp 3395 3308
imp 3394 3396
imp 3393 3397
= 427 762
imp 3399 89
all 3400
imp 3401 89
+ 622 213
= 3403 761
+ 3335 127
= 3405 761
imp 3406 187
imp 3404 3407
imp 3402 3408
all 3409
+ 762 1
= 3411 1206
imp 3412 89
all 3413
imp 3414 89
+ 763 425
= 3416 614
imp 3417 3351
imp 3415 3418
all 3419
all 3420
spec 3370 112 3381
spec 3421 17 3422
spec 3410 5 3423
spec 3398 1 3424
mp 218 3425 760
mp 221 3426 760
mp 224 3427 760
mp 187 3389 3428
refl 5
law 3430
subst 3304 5 1 3429 3431
refl 1
law 3433
subst 3303 1 5 3432 3434
refl 3280
law 3436
subst 3302 5 1 3435 3437
= 1 3322
refl 223
law 3440
subst 3439 223 213 760 3441
subst 3298 223 3280 3438 3442
subst 3297 213 3280 3443 760
mp 3281 3294 3444
mp 3279 760 3445
intro 3446
gen 3447
mp 3278 760 3448
intro 3449
dne 3450
mp 37 760 3451
intro 3452
gen 3453
mp 243 760 3454
intro 3455
dne 3456
intro 3457
mp 256 760 760
intro 3459
intro 3460
mp 258 760 3461
intro 3462
dne 3463
mp 256 3458 3464
intro 3465
mp 251 760 760
intro 3467
intro 3468
mp 258 760 3469
intro 3470
dne 3471
mp 251 3466 3472
intro 3473
mp 259 3474 760
intro 3475
mp 244 760 760
intro 3477
intro 3478
mp 246 760 3479
intro 3480
dne 3481
mp 244 3476 3482
intro 3483
mp 238 760 760
intro 3485
intro 3486
mp 246 760 3487
intro 3488
dne 3489
mp 238 3484 3490
intro 3491
mp 247 3492 760
intro 3493
intro 3494
gen 3495
gen 3496
gen 3497
gen 3498
mp 265 3276 3499
intro 3500
s 3296
+ 3502 1
= 3503 3296
imp 3504 89
all 3505
imp 3506 89
spec 172 220 760
+ 3322 1
= 3509 3296
imp 3510 89
all 3511
imp 3512 89
= 3503 3322
imp 3514 89
all 3515
imp 3516 89
+ 1632 213
s 3518
+ 3519 1
* 426 17
+ 3521 127
= 3520 3522
imp 3523 89
all 3524
imp 3525 89
+ 3522 1
= 3527 5
imp 3528 89
all 3529
imp 3530 89
= 3520 5
imp 3532 89
all 3533
imp 3534 89
imp 3531 3535
imp 3526 3536
* 762 127
+ 3538 425
s 3539
+ 3540 1
= 3541 17
imp 3542 89
all 3543
imp 3544 89
= 3541 5
imp 3546 89
all 3547
imp 3548 89
imp 108 3549
imp 3545 3550
all 3551
s 220
spec 125 3553 760
spec 3552 223 3554
spec 3537 220 3555
+ 3295 214
+ 3557 1
= 3558 3322
imp 3559 89
all 3560
imp 3561 89
= 3503 3557
imp 3563 89
all 3564
imp 3565 89
+ 1632 426
= 3520 3567
imp 3568 89
all 3569
imp 3570 89
+ 3567 1
= 3572 5
imp 3573 89
all 3574
imp 3575 89
imp 3576 3535
imp 3571 3577
+ 219 211
spec 3552 3579 3554
spec 3578 223 3580
+ 3295 211
+ 3582 1
= 3583 3557
imp 3584 89
all 3585
imp 3586 89
= 3503 3582
imp 3588 89
all 3589
imp 3590 89
+ 1632 214
= 3520 3592
imp 3593 89
all 3594
imp 3595 89
+ 3592 1
= 3597 5
imp 3598 89
all 3599
imp 3600 89
imp 3601 3535
imp 3596 3602
+ 219 234
spec 3552 3604 3554
spec 3603 3579 3605
= 3553 3604
= 3502 1
imp 3608 3535
spec 110 3553 760
spec 3609 3604 3610
= 1 3582
addS 219 112
law 3613
refl 3604
law 3615
subst 3612 3604 3553 3614 3616
mp 3607 3611 3617
mp 3591 3606 3618
+ 3295 1
= 3620 3295
imp 3621 89
all 3622
imp 3623 89
+ 1632 1
= 3625 1632
imp 3626 89
all 3627
imp 3628 89
= 466 5
imp 3630 89
all 3631
imp 3632 89
+ 1632 5
= 3597 3634
imp 3635 89
all 3636
imp 3637 89
imp 3633 3638
imp 3629 3639
+ 3538 1
= 3641 3538
imp 3642 89
all 3643
imp 3644 89
+ 3538 17
+ 3646 1
+ 3538 5
= 3647 3648
imp 3649 89
all 3650
imp 3651 89
imp 108 3652
imp 3645 3653
all 3654
* 1206 213
+ 3656 1
= 3657 112
imp 3658 89
all 3659
imp 3660 89
+ 3656 17
+ 3662 1
= 3663 135
imp 3664 89
all 3665
imp 3666 89
imp 108 3667
imp 3661 3668
all 3669
all 3670
spec 144 219 760
spec 3671 219 3672
spec 3655 234 3673
spec 3640 211 3674
spec 92 219 760
mp 3624 3675 3676
mp 218 3677 760
mp 3587 3619 3678
mp 3566 3581 3679
+ 3321 1
= 3681 3322
imp 3682 89
all 3683
imp 3684 89
= 3558 3321
imp 3686 89
all 3687
imp 3688 89
= 3572 3521
imp 3690 89
all 3691
imp 3692 89
+ 3521 1
= 3694 5
imp 3695 89
all 3696
imp 3697 89
imp 3698 3576
imp 3693 3699
+ 3538 762
+ 3701 1
= 3702 17
imp 3703 89
all 3704
imp 3705 89
= 3702 5
imp 3707 89
all 3708
imp 3709 89
imp 108 3710
imp 3706 3711
all 3712
spec 125 3579 760
spec 3713 222 3714
spec 3700 223 3715
* 214 159
+ 3717 1
= 3718 3321
imp 3719 89
all 3720
imp 3721 89
= 3558 3717
imp 3723 89
all 3724
imp 3725 89
* 426 234
= 3572 3727
imp 3728 89
all 3729
imp 3730 89
+ 3727 1
= 3732 5
imp 3733 89
all 3734
imp 3735 89
imp 3736 3576
imp 3731 3737
* 211 6
spec 3713 3739 3714
spec 3738 222 3740
= 3579 3739
= 3557 1
imp 3743 3576
spec 110 3579 760
spec 3744 3739 3745
= 1 3717
mulS 211 5
law 3748
refl 3739
law 3750
subst 3747 3739 3579 3749 3751
mp 3742 3746 3752
mp 3726 3741 3753
= 466 214
imp 3755 89
all 3756
imp 3757 89
= 427 426
imp 3759 89
all 3760
imp 3761 89
= 3732 622
imp 3763 89
all 3764
imp 3765 89
imp 2824 3766
imp 3762 3767
= 3411 762
imp 3769 89
all 3770
imp 3771 89
* 762 17
+ 3773 1
= 3774 763
imp 3775 89
all 3776
imp 3777 89
imp 108 3778
imp 3772 3779
all 3780
+ 1206 1
= 3782 112
imp 3783 89
all 3784
imp 3785 89
* 1206 17
+ 3787 1
= 3788 148
imp 3789 89
all 3790
imp 3791 89
imp 108 3792
imp 3786 3793
all 3794
all 3795
spec 157 211 760
spec 3796 211 3797
spec 3781 6 3798
spec 3768 1 3799
spec 92 211 760
mp 3758 3800 3801
mp 195 3802 760
mp 3722 3754 3803
mp 3689 3716 3804
= 223 223
spec 3683 17 760
mp 3806 3807 3441
intro 3808
mp 3685 3805 3809
mp 3562 3680 3810
mp 3517 3556 3811
= 223 220
= 3322 1
imp 3814 3531
spec 110 223 760
spec 3815 220 3816
= 1 3296
refl 220
law 3819
subst 3818 220 213 760 3820
subst 3814 213 220 3821 760
mp 3813 3817 3822
mp 3513 3812 3823
mp 3507 3508 3824
intro 3825
imp 187 89
spec 209 1 760
spec 208 5 3828
mp 3827 3829 760
mp 195 3826 3830
intro 3831
dne 3832
intro 3833
intro 3834
intro 3835
gen 3836
gen 3837
gen 3838
gen 3839
gen 3840
gen 3841
mp 233 3501 3842
intro 3843
imp 3303 89
spec 198 1 760
spec 197 5 3846
imp 121 89
imp 3848 3308
spec 189 5 760
spec 3849 1 3850
mp 183 3851 760
mp 187 3847 3852
imp 3105 121
spec 110 5 760
spec 3854 1 3855
subst 3303 1 5 760 3434
mp 104 3856 3857
mp 108 760 3858
intro 3859
mp 3845 3853 3860
intro 3861
gen 3862
gen 3863
mp 210 3844 3864
intro 3865
= 160 17
imp 3867 89
all 3868
imp 3869 89
spec 172 5 760
= 212 17
imp 3872 89
all 3873
imp 3874 89
= 212 5
imp 3876 89
all 3877
imp 3878 89
imp 108 3879
imp 3875 3880
all 3881
spec 125 6 760
spec 3882 1 3883
spec 2826 5 3884
imp 3105 89
imp 3886 2824
imp 121 3887
spec 198 5 760
spec 3888 1 3889
mp 108 3890 760
mp 191 3891 760
mp 195 3885 3892
mp 187 3893 760
mp 3870 3871 3894
intro 3895
dne 3896
intro 3897
intro 3898
gen 3899
gen 3900
mp 203 3866 3901
intro 3902
spec 181 1 760
mp 175 3904 760
= 212 112
imp 3906 89
all 3907
imp 3908 89
spec 3907 1 760
+ 211 5
= 3911 1
= 1 112
= 1 133
refl 135
law 3915
subst 3914 135 17 760 3916
refl 17
law 3918
subst 3913 17 135 3917 3919
= 3911 128
subst 3304 5 176 760 3431
+ 51 3283
+ 112 176
+ 127 6
= 1 3925
= 3925 1
+ 112 329
+ 51 5
+ 127 3929
= 3930 1
+ 51 113
+ 127 5
+ 51 3933
= 3934 329
= 128 3282
spec 15 112 760
spec 3936 1 3937
refl 3932
law 3939
subst 3935 113 3283 3938 3940
+ 127 329
+ 51 128
= 3942 3943
+ 213 8
+ 213 1
+ 5 3946
= 3945 3947
all 3948
spec 34 112 760
spec 3949 51 3950
spec 3944 1 3951
subst 3931 3932 3923 3941 3952
= 3925 128
= 6 1
+ 1 51
spec 15 1 760
spec 14 51 3957
+ 5 51
= 1 3959
= 3959 1
+ 1 0
s 3962
+ 5 0
s 3964
= 3965 176
add0 1
law 3967
refl 3963
law 3969
subst 3966 3962 1 3968 3970
addS 1 0
law 3972
subst 3961 3963 176 3971 3973
refl 3956
law 3975
subst 3960 3956 176 3974 3976
subst 3955 3956 329 3958 3977
refl 3924
law 3979
subst 3954 176 329 3978 3980
subst 3927 3928 3923 3953 3981
subst 3926 3924 3923 3982 3980
+ 51 112
+ 3984 1
+ 51 127
+ 3986 5
= 3987 1
+ 3986 1
= 3989 3943
+ 3929 1
+ 51 8
= 3991 3992
all 3993
spec 23 51 760
spec 3994 112 3995
spec 3990 1 3996
subst 3988 3932 3923 3941 3997
= 3911 13
= 211 1
+ 112 51
spec 3936 51 3937
+ 127 51
= 1 4003
= 4003 1
+ 112 0
s 4006
+ 127 0
s 4008
= 4009 176
add0 112
law 4011
refl 4007
law 4013
subst 4010 4006 112 4012 4014
addS 112 0
law 4016
subst 4005 4007 234 4015 4017
refl 4001
law 4019
subst 4004 4001 234 4018 4020
subst 4000 4001 3984 4002 4021
refl 345
law 4023
subst 3999 234 3984 4022 4024
subst 3912 3985 3923 3998 4025
subst 3912 3923 3924 3983 4026
subst 3921 176 5 3922 4027
subst 3912 135 17 3920 4028
mp 2817 3910 4029
intro 4030
mp 3909 760 4031
intro 4032
gen 4033
mp 179 3905 4034
intro 4035
dne 4036
mp 2820 760 4037
intro 4038
= 112 1
= 112 113
subst 3303 1 0 760 3434
= 1 4006
+ 17 0
add0 17
law 4045
refl 4044
law 4047
subst 4043 4044 17 4046 4048
subst 4041 0 1 4042 4049
subst 4040 25 5 760 4050
mp 37 760 4051
intro 4052
dne 4053
mp 2820 760 4054
intro 4055
mp 175 4039 4056
intro 4057
dne 4058
mp 2820 760 4059
intro 4060
gen 4061
mp 107 760 4062
intro 4063
dne 4064
intro 4065
intro 4066
gen 4067
gen 4068
mp 199 3903 4069
intro 4070
imp 195 89
= 8 159
imp 4073 89
all 4074
imp 4075 89
imp 4072 4076
all 4077
imp 189 4078
all 4079
imp 97 89
= 8 0
imp 4082 89
all 4083
imp 4084 89
imp 4081 4085
all 4086
ind 189
spec 97 1 760
mp 97 760 4089
intro 4090
dne 4091
intro 4092
gen 4093
mp 4087 4088 4094
= 25 234
imp 4096 89
all 4097
imp 4098 89
= 8 211
imp 4100 89
all 4101
imp 4102 89
spec 166 1 760
spec 165 17 4104
= 128 5
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
= 8 127
imp 4111 89
all 4112
imp 4113 89
imp 4110 4114
spec 4115 1 760
= 212 6
imp 4117 89
all 4118
imp 4119 89
imp 4109 4120
spec 166 17 760
spec 4121 1 4122
mp 121 4123 760
subst 3879 176 5 3922 4124
mp 2820 760 4125
intro 4126
mp 3848 4116 4127
mp 3308 4105 4128
subst 4103 176 5 3922 4129
mp 4099 760 4130
intro 4131
gen 4132
mp 179 3905 4133
intro 4134
dne 4135
mp 4076 760 4136
intro 4137
= 8 234
imp 4139 89
all 4140
imp 4141 89
spec 97 6 760
subst 4142 0 1 4042 4143
mp 4076 760 4144
intro 4145
mp 175 4138 4146
intro 4147
dne 4148
intro 4149
gen 4150
intro 4151
gen 4152
mp 4080 4095 4153
mp 190 4071 4154
intro 4155
= 176 0
imp 4157 89
= 6 176
imp 4159 89
all 4160
imp 4161 89
imp 4158 4162
imp 181 4163
all 4164
= 0 0
imp 4166 89
= 0 176
imp 4168 89
all 4169
imp 4170 89
imp 4167 4171
ind 181
refl 0
law 4174
mp 4166 760 4175
intro 4176
dne 4177
intro 4178
mp 4172 4173 4179
= 176 176
spec 4160 1 760
refl 176
law 4183
mp 4181 4182 4184
intro 4185
intro 4186
intro 4187
gen 4188
mp 4165 4180 4189
mp 182 4156 4190
intro 4191
nz 1
law 4193
+ 5 176
= 4195 3964
+ 1 6
= 4197 3962
= 6 0
imp 4198 4199
+ 1 159
= 4201 13
= 159 5
imp 4202 4203
all 4204
spec 46 176 760
spec 4205 0 4206
spec 4200 5 4207
+ 17 6
= 4209 1
+ 159 5
= 4211 1
= 1 4044
add0 5
law 4214
refl 3964
law 4216
subst 4213 3964 5 4215 4217
subst 4212 5 3964 4218 760
+ 51 13
= 1 4211
+ 51 17
+ 4222 5
= 4223 1
+ 51 18
= 4225 329
= 25 42
spec 15 5 760
spec 4227 1 4228
refl 3992
law 4230
subst 4226 8 13 4229 4231
+ 4222 1
+ 51 25
= 4233 4234
spec 3994 5 3995
spec 4235 1 4236
subst 4224 3992 4220 4232 4237
= 4211 13
= 159 1
spec 4227 51 4228
+ 17 51
= 1 4242
= 4242 1
s 4044
= 4245 176
refl 3965
law 4247
subst 4246 3964 5 4215 4248
addS 5 0
law 4250
subst 4244 3965 6 4249 4251
refl 3959
law 4253
subst 4243 3959 6 4252 4254
subst 4240 3959 3929 4241 4255
refl 7
law 4257
subst 4239 6 3929 4256 4258
subst 4212 3991 4220 4238 4259
subst 4221 7 4220 4260 4258
+ 5 329
+ 17 3929
= 4263 1
+ 17 329
= 4265 4234
+ 112 8
+ 5 113
= 4267 4268
all 4269
spec 34 5 760
spec 4270 51 4271
spec 4266 1 4272
subst 4264 3992 4220 4232 4273
= 4209 25
refl 4195
law 4276
subst 4275 176 329 3978 4277
subst 4210 4262 4220 4274 4278
subst 4210 4220 7 4261 4279
subst 4210 7 3964 4219 4280
mp 4196 4208 4281
mp 4157 4194 4282
mp 89 760 4283
intro 4284
gen 4285
mp 170 760 4286
intro 4287
dne 4288
intro 4289
gen 4290
mp 173 4192 4291
intro 4292
= 345 159
imp 4294 89
all 4295
imp 4296 89
spec 4295 1 760
+ 234 5
= 4299 176
= 1 135
refl 25
law 4302
subst 4301 25 5 760 4303
subst 3304 5 25 4304 3431
= 4299 1
+ 51 42
s 25
s 135
= 1 4309
= 4309 1
+ 42 51
+ 5 112
+ 4313 51
= 4314 1
+ 1 4222
= 4262 3992
spec 34 1 760
spec 33 51 4318
spec 4317 17 4319
+ 1 4242
+ 5 4001
= 4322 8
= 113 3283
spec 15 17 760
spec 4324 51 4325
refl 4321
law 4327
subst 4323 4242 4222 4326 4328
+ 4313 1
= 4330 4268
spec 23 1 760
spec 22 17 4332
spec 4331 51 4333
subst 4315 4321 4316 4329 4334
subst 4315 4316 4307 4320 4335
s 42
= 1 4314
+ 42 0
s 4339
+ 4313 0
s 4341
= 4342 176
add0 42
law 4344
refl 4340
law 4346
subst 4343 4339 42 4345 4347
addS 42 0
law 4349
subst 4315 4340 4337 4348 4350
refl 4312
law 4352
subst 4338 4312 4337 4351 4353
= 4309 176
spec 4324 1 4325
refl 4308
law 4357
subst 4355 25 42 4356 4358
subst 4311 4337 4312 4354 4359
subst 4311 4312 4307 4336 4360
subst 4310 4308 4307 4361 4358
+ 3984 5
= 4363 1
+ 51 135
= 4365 329
refl 4234
law 4367
subst 4366 25 42 4356 4368
= 3985 3932
spec 3994 17 3995
spec 4370 1 4371
subst 4364 4234 4307 4369 4372
= 4299 13
= 234 1
= 1 4001
= 4001 1
= 4007 176
refl 4245
law 4379
subst 4378 4044 17 4046 4380
addS 17 0
law 4382
subst 4377 4245 159 4381 4383
refl 4242
law 4385
subst 4376 4242 159 4384 4386
subst 4375 4242 4222 4326 4387
refl 160
law 4389
subst 4374 159 4222 4388 4390
subst 4306 4233 4307 4373 4391
subst 4306 4307 4308 4362 4392
subst 4300 25 5 4305 4393
mp 161 4298 4394
intro 4395
mp 4297 760 4396
intro 4397
gen 4398
mp 107 760 4399
intro 4400
dne 4401
intro 4402
gen 4403
gen 4404
mp 167 4293 4405
intro 4406
* 213 112
+ 4408 1
= 4409 146
imp 4410 89
all 4411
imp 4412 89
* 425 127
+ 4414 1
= 4415 4408
imp 4416 89
all 4417
imp 4418 89
* 5 112
* 127 1
+ 4420 4421
+ 4408 4422
= 4423 146
spec 4417 4422 760
* 17 127
+ 4426 64
+ 4414 4427
* 1 112
= 4428 4429
+ 213 5
+ 425 17
= 1 4432
refl 4431
law 4434
subst 4433 4431 127 760 4435
subst 3248 127 4431 4436 3250
* 4432 5
+ 4426 4438
+ 4414 4439
* 4432 1
= 4440 4441
= 1 3933
refl 113
law 4444
subst 4443 113 17 760 4445
subst 3913 17 113 4446 3919
= 4440 1
* 1 213
* 112 213
+ 4420 4450
+ 4449 4451
+ 64 4452
* 4431 113
* 4432 3933
= 1 4455
= 4455 1
+ 5 213
* 4458 3283
+ 17 425
+ 5 127
* 4460 4461
= 4462 1
+ 64 4420
+ 4449 4450
+ 4464 4465
* 5 17
+ 4467 4426
* 5 425
* 127 425
+ 4469 4470
+ 4468 4471
= 4472 1
+ 4420 4465
+ 64 4474
+ 4426 4471
+ 4467 4476
+ 4467 1
= 4477 4478
+ 4469 1
+ 4426 4480
+ 4426 1
+ 4469 4482
= 4481 4483
+ 4450 8
+ 4450 1
+ 5 4486
= 4485 4487
all 4488
spec 34 4420 760
spec 4489 4449 4490
spec 4484 4450 4491
refl 4475
law 4493
subst 4479 4474 4452 4492 4494
+ 4468 1
+ 4467 4482
= 4496 4497
* 17 112
+ 4499 5
+ 4500 1
+ 4499 8
= 4501 4502
all 4503
spec 23 64 760
spec 4504 4420 4505
spec 4498 4465 4506
subst 4473 4475 4453 4495 4507
* 5 3283
* 213 3283
+ 4509 4510
* 17 4461
* 425 4461
+ 4512 4513
= 4514 1
+ 4464 4510
+ 4468 4513
= 4517 4496
= 4513 1
* 213 1
+ 4520 4408
* 425 5
+ 4522 4414
= 4523 1
+ 4449 4408
+ 4469 4414
= 4526 4480
* 425 1
* 1 425
= 4528 4529
spec 66 213 760
spec 4530 112 4531
refl 4525
law 4533
subst 4527 4408 4450 4532 4534
+ 1 4414
= 4523 4536
spec 4530 1 4531
refl 4521
law 4539
subst 4537 4520 4449 4538 4540
subst 4524 4525 4465 4535 4541
* 425 8
+ 4522 4528
= 4543 4544
* 761 8
* 761 5
* 761 1
+ 4547 4548
= 4546 4549
all 4550
spec 74 213 760
spec 4551 1 4552
spec 4545 112 4553
subst 4519 4521 4465 4542 4554
refl 4516
law 4556
subst 4518 4510 4465 4555 4557
+ 1 4513
= 4514 4559
= 4512 1
+ 59 4420
+ 69 4426
+ 1 4426
= 4563 4564
* 1 17
= 70 4566
spec 66 5 760
spec 4567 1 4568
refl 4562
law 4570
subst 4565 59 64 4569 4571
* 112 8
* 112 1
+ 148 4574
= 4573 4575
all 4576
spec 74 5 760
spec 4577 1 4578
spec 72 112 4579
subst 4561 4562 4464 4572 4580
refl 4511
law 4582
subst 4560 4509 4464 4581 4583
subst 4515 4516 4466 4558 4584
* 4460 1
+ 70 4528
= 4586 4587
* 135 1
+ 4574 59
= 4589 4590
all 4591
spec 80 5 760
spec 4592 213 4593
spec 4588 3283 4594
subst 4463 4511 4466 4585 4595
subst 4463 4466 4453 4508 4596
* 4458 113
* 4460 3933
= 4599 4586
refl 4598
law 4601
subst 4600 113 3283 3938 4602
* 1 3933
= 4455 4604
+ 425 1
+ 1 425
= 4606 4607
spec 15 213 760
spec 4608 5 4609
refl 4454
law 4611
subst 4605 4431 4458 4610 4612
subst 4457 4598 4459 4603 4613
subst 4457 4459 4453 4597 4614
subst 4456 4454 4453 4615 4612
+ 4449 4420
+ 64 4617
+ 4450 4618
+ 4469 4426
+ 4467 4620
+ 4470 4621
= 4622 1
+ 4450 4617
+ 64 4624
+ 4470 4620
+ 4467 4626
= 4627 4478
= 4626 1
+ 4450 4420
+ 4449 4630
+ 4470 4426
+ 4469 4632
= 4633 4480
+ 4470 1
+ 1 4470
= 4635 4636
spec 15 4450 760
spec 4637 4420 4638
refl 4631
law 4640
subst 4634 4630 4451 4639 4641
+ 4470 4480
+ 4469 4635
= 4643 4644
* 213 761
+ 4646 8
+ 4646 1
+ 5 4648
= 4647 4649
all 4650
spec 34 4450 760
spec 4651 4449 4652
spec 4645 4420 4653
subst 4629 4631 4452 4642 4654
refl 4625
law 4656
subst 4628 4624 4452 4655 4657
+ 4470 4478
+ 4467 4635
= 4659 4660
spec 4651 64 4652
spec 4661 4617 4662
subst 4623 4625 4453 4658 4663
* 4431 1
+ 4420 4665
+ 4450 4666
+ 4470 4439
= 4668 4635
= 4439 1
+ 64 4449
+ 4420 4671
+ 4467 4469
+ 4426 4673
= 4674 1
+ 4420 4449
+ 64 4676
+ 4426 4469
+ 4467 4678
= 4679 4478
= 4482 4564
spec 15 4420 760
spec 4681 4449 4682
refl 4677
law 4684
subst 4680 4676 4617 4683 4685
+ 4426 4478
= 4687 4497
spec 4489 64 4490
spec 4688 4449 4689
subst 4675 4677 4618 4686 4690
= 4439 4482
= 4438 1
* 4458 1
* 4460 5
= 4695 1
+ 59 4520
+ 69 4522
= 4698 1
+ 64 4520
+ 4467 4522
= 4701 4478
refl 4700
law 4703
subst 4702 4520 4449 4538 4704
+ 1 4522
= 4698 4706
refl 4697
law 4708
subst 4707 59 64 4569 4709
subst 4699 4700 4671 4705 4710
spec 4588 1 4594
subst 4696 4697 4671 4711 4712
= 4438 64
refl 4665
law 4715
subst 4714 4431 4458 4610 4716
subst 4693 4694 4671 4713 4717
refl 4666
law 4719
subst 4692 4665 4671 4718 4720
subst 4670 4672 4618 4691 4721
refl 4667
law 4723
subst 4669 4666 4618 4722 4724
+ 1 4439
= 4440 4726
+ 4408 4666
refl 4728
law 4729
subst 4727 4408 4450 4532 4730
subst 4448 4667 4619 4725 4731
subst 4448 4619 4453 4664 4732
subst 4448 4453 4454 4616 4733
subst 4442 113 17 4447 4734
subst 4430 4431 127 4437 4735
mp 4424 4425 4736
intro 4737
mp 4419 760 4738
intro 4739
gen 4740
mp 116 760 4741
intro 4742
dne 4743
mp 4413 760 4744
intro 4745
gen 4746
mp 131 760 4747
intro 4748
dne 4749
intro 4750
intro 4751
gen 4752
gen 4753
gen 4754
gen 4755
mp 158 4407 4756
intro 4757
+ 213 112
+ 4759 1
= 4760 133
imp 4761 89
all 4762
imp 4763 89
+ 425 127
+ 4765 1
= 4766 4759
imp 4767 89
all 4768
imp 4769 89
+ 4759 8
= 4771 133
spec 4768 8 760
+ 4765 18
= 4774 3283
+ 4432 1
= 4774 4776
= 4774 1
+ 112 213
+ 5 4779
+ 1 4780
+ 4431 113
+ 4432 3933
= 1 4783
= 4783 1
+ 4458 3283
+ 4460 4461
= 4787 1
+ 1 4779
+ 5 4789
spec 4270 1 4271
spec 32 4779 4791
+ 213 3283
+ 5 4793
+ 425 4461
+ 17 4795
= 4796 25
= 4795 1
+ 1 4759
+ 5 4765
= 4800 8
spec 4608 112 4609
refl 4799
law 4803
subst 4801 4759 4779 4802 4804
+ 425 8
+ 5 4606
= 4806 4807
+ 761 8
+ 5 2805
= 4809 4810
all 4811
spec 34 213 760
spec 4812 1 4813
spec 4808 112 4814
subst 4798 4799 4789 4805 4815
refl 4794
law 4817
subst 4797 4793 4789 4816 4818
+ 4460 1
+ 17 4606
= 4820 4821
+ 135 1
= 4823 4267
all 4824
spec 23 5 760
spec 4825 213 4826
spec 4822 3283 4827
subst 4788 4794 4790 4819 4828
subst 4788 4790 4781 4792 4829
+ 4458 113
+ 4460 3933
= 4832 4820
refl 4831
law 4834
subst 4833 113 3283 3938 4835
+ 1 3933
= 4783 4837
refl 4782
law 4839
subst 4838 4431 4458 4610 4840
subst 4785 4831 4786 4836 4841
subst 4785 4786 4781 4830 4842
subst 4784 4782 4781 4843 4840
+ 4779 13
+ 127 425
+ 5 17
+ 4846 4847
= 4848 1
+ 1 4458
+ 112 4850
+ 5 4460
+ 127 4852
= 4853 1
+ 112 4458
+ 1 4855
+ 127 4460
+ 5 4857
= 4858 8
+ 127 25
+ 17 128
= 4860 4861
spec 3949 5 3950
spec 4862 213 4863
refl 4856
law 4865
subst 4859 4855 4780 4864 4866
+ 127 8
+ 5 128
= 4868 4869
spec 3949 1 3950
spec 4870 4458 4871
subst 4854 4856 4781 4867 4872
+ 213 13
+ 112 4874
+ 425 4847
+ 127 4876
= 4877 128
= 4876 1
+ 1 4431
+ 5 4432
= 4881 8
refl 4880
law 4883
subst 4882 4431 4458 4610 4884
spec 4808 5 4814
subst 4879 4880 4850 4885 4886
refl 4875
law 4888
subst 4878 4874 4850 4887 4889
+ 4846 1
+ 127 4606
= 4891 4892
+ 4431 1
= 4894 3945
all 4895
spec 23 112 760
spec 4896 213 4897
spec 4893 13 4898
subst 4849 4875 4851 4890 4899
subst 4849 4851 4781 4873 4900
+ 4779 8
+ 4846 18
= 4903 4891
refl 4902
law 4905
subst 4904 8 13 4229 4906
+ 1 18
= 4774 4908
refl 4771
law 4910
subst 4909 4759 4779 4802 4911
subst 4778 4902 4845 4907 4912
subst 4778 4845 4781 4901 4913
subst 4778 4781 4782 4844 4914
subst 4777 113 17 4447 4915
subst 4775 4431 127 4437 4916
mp 4772 4773 4917
intro 4918
mp 4770 760 4919
intro 4920
gen 4921
mp 116 760 4922
intro 4923
dne 4924
mp 4764 760 4925
intro 4926
gen 4927
mp 131 760 4928
intro 4929
dne 4930
intro 4931
intro 4932
gen 4933
gen 4934
gen 4935
gen 4936
mp 145 4758 4937
intro 4938
= 128 17
imp 4940 89
all 4941
imp 4942 89
= 3946 112
imp 4944 89
all 4945
imp 4946 89
= 4868 17
spec 4945 8 760
+ 213 18
= 4950 1
= 4950 13
= 1 127
+ 213 17
= 1 4954
refl 3933
law 4956
subst 4955 3933 112 760 4957
refl 112
law 4959
subst 4953 112 3933 4958 4960
+ 1 4461
+ 3933 1
+ 4954 5
= 1 4964
= 4964 1
+ 4461 1
+ 17 213
+ 4968 5
= 4969 1
+ 5 3282
spec 32 127 4791
+ 17 4431
= 4973 25
= 3946 3287
spec 15 127 760
spec 4975 1 4976
refl 4869
law 4978
subst 4974 128 3282 4977 4979
+ 4968 1
+ 17 3946
= 4981 4982
spec 4825 127 4826
spec 4983 1 4984
subst 4970 4869 4971 4980 4985
subst 4970 4971 4962 4972 4986
= 4964 13
spec 4975 5 4976
refl 4963
law 4990
subst 4988 3933 4461 4989 4991
subst 4966 4967 4962 4987 4992
subst 4965 4963 4962 4993 4991
+ 127 13
+ 213 4847
= 4996 1
+ 5 4954
= 4998 8
refl 4837
law 5000
subst 4999 3933 4461 4989 5001
all 4808
spec 34 127 760
spec 5003 1 5004
spec 3948 5 5005
subst 4997 4837 4962 5002 5006
= 4950 3946
refl 4868
law 5009
subst 5008 8 13 4229 5010
subst 4951 4995 4962 5007 5011
subst 4951 4962 4963 4994 5012
subst 4952 3933 112 4961 5013
subst 4951 113 17 4447 5014
mp 4948 4949 5015
intro 5016
mp 4947 760 5017
intro 5018
gen 5019
mp 116 760 5020
intro 5021
dne 5022
mp 4943 760 5023
intro 5024
gen 5025
mp 116 760 5026
intro 5027
dne 5028
intro 5029
intro 5030
gen 5031
gen 5032
gen 5033
mp 126 4939 5034
intro 5035
= 3964 1
spec 106 0 760
= 4044 1
subst 5039 5 1 760 4215
mp 5037 5038 5040
intro 5041
intro 5042
gen 5043
gen 5044
mp 111 5036 5045
intro 5046
= 3956 176
spec 100 51 760
= 1 6
subst 5050 176 329 3978 4184
subst 3961 329 176 5051 3958
mp 5048 5049 5052
intro 5053
gen 5054
mp 103 5047 5055
intro 5056
spec 95 1 760
spec 3 1 760
mp 3 5058 5059
intro 5060
gen 5061
mp 98 5057 5062
intro 5063
= 3962 1
spec 90 0 760
mp 5065 5066 3968
intro 5067
gen 5068
mp 93 5064 5069
intro 5070
* 69 176
* 5 176
* 17 5073
= 5072 5074
imp 84 5075
all 5076
* 59 0
* 1 0
* 5 5079
= 5078 5080
ind 84
* 69 0
= 5083 1
= 0 1
* 5 0
* 17 0
= 5087 70
= 1 5086
mul0 1
law 5090
refl 5079
law 5092
subst 5089 5079 0 5091 5093
refl 5086
law 5095
subst 5088 0 5079 5094 5096
= 1 5087
mul0 5
law 5099
subst 5098 5086 0 5100 5096
subst 5085 5086 5080 5097 5101
mul0 59
law 5103
subst 5084 0 5080 5102 5104
mp 5081 5082 5105
* 507 6
= 5107 1
+ 82 69
* 507 5
+ 5110 507
= 5111 1
+ 83 69
* 112 69
+ 5114 507
= 5115 1
+ 59 5
* 17 5117
+ 69 17
* 112 5119
= 5120 4574
* 17 6
= 1 5122
mulS 5 1
law 5124
refl 5073
law 5126
subst 5123 5073 5117 5125 5127
refl 5118
law 5129
subst 5121 5117 5073 5128 5130
= 1 5120
+ 69 1
* 112 5133
+ 5114 4574
= 5134 5135
* 127 8
* 127 5
+ 5138 4421
= 5137 5139
all 5140
spec 74 17 760
spec 5141 59 5142
spec 5136 5 5143
subst 5132 5118 5113 5144 5130
subst 5116 5118 5074 5131 5145
+ 1 507
= 5111 5147
refl 5109
law 5149
subst 5148 82 83 760 5150
subst 5112 5113 5074 5146 5151
mulS 69 1
law 5153
subst 5108 5109 5074 5152 5154
intro 5155
gen 5156
mp 5077 5106 5157
gen 5158
gen 5159
mp 87 5071 5160
intro 5161
+ 112 17
* 5163 5
= 5164 1
* 1 18
* 5 5163
= 5167 1
+ 4566 64
+ 4420 4467
= 5170 1
+ 70 64
+ 148 4467
+ 148 1
= 5173 5174
spec 66 1 760
spec 65 5 5176
refl 5172
law 5178
subst 5175 64 59 5177 5179
+ 1 4467
= 5170 5181
spec 65 17 5176
refl 5169
law 5184
subst 5182 4566 70 5183 5185
subst 5171 5172 77 5180 5186
* 5 113
+ 4420 59
= 5188 5189
spec 74 1 760
spec 73 17 5191
spec 5190 5 5192
subst 5168 5169 77 5187 5193
* 5163 1
* 1 5163
= 5195 5196
spec 66 18 760
spec 5197 1 5198
subst 5165 5166 77 5194 5199
gen 5200
gen 5201
gen 5202
mp 81 5162 5203
intro 5204
* 17 4195
* 17 176
+ 69 5207
= 5206 5208
imp 72 5209
all 5210
* 5 3962
+ 59 5086
= 5212 5213
ind 72
* 17 3964
= 5216 1
= 69 1
+ 59 0
+ 69 0
= 5220 5133
refl 5219
law 5222
subst 5221 0 5086 5101 5223
= 1 5220
add0 59
law 5226
subst 5225 5219 59 5227 5223
subst 5218 5219 5213 5224 5228
= 5216 70
refl 5212
law 5231
subst 5230 3962 1 3968 5232
subst 5217 59 5213 5229 5233
mp 5214 5215 5234
* 112 4209
= 5236 1
* 17 9
* 112 717
= 5239 1
+ 68 17
* 112 18
+ 5242 112
= 5243 1
+ 71 17
+ 507 148
+ 5246 112
= 5247 1
+ 70 17
+ 69 5249
+ 148 112
+ 507 5251
= 5252 508
* 112 6
= 1 5254
mulS 17 1
law 5256
refl 5207
law 5258
subst 5255 5207 5249 5257 5259
refl 5250
law 5261
subst 5253 5249 5207 5260 5262
+ 5246 1
+ 507 5174
= 5264 5265
* 127 112
+ 5267 5
+ 5268 1
+ 5267 8
= 5269 5270
all 5271
spec 23 69 760
spec 5272 70 5273
spec 5266 17 5274
subst 5248 5250 5208 5263 5275
= 5243 3283
refl 5241
law 5278
subst 5277 68 71 760 5279
subst 5244 5245 5208 5276 5280
mulS 17 8
law 5282
subst 5240 5241 5208 5281 5283
= 5236 4574
addS 5 1
law 5286
refl 5206
law 5288
subst 5285 4195 9 5287 5289
subst 5237 5238 5208 5284 5290
intro 5291
gen 5292
mp 5211 5235 5293
gen 5294
gen 5295
mp 75 5205 5296
intro 5297
* 176 5
= 5073 5299
imp 65 5300
all 5301
= 5079 48
ind 65
= 5086 1
* 0 5
= 1 5306
spec 49 1 760
refl 48
law 5309
subst 5307 48 0 5308 5310
subst 5305 0 48 5311 5091
mp 5303 5304 5312
= 5122 1
= 5119 1
+ 64 5
* 6 17
= 1 5317
spec 62 1 760
spec 61 5 5319
refl 5299
law 5321
subst 5318 5299 5316 5320 5322
= 5119 42
refl 5117
law 5325
subst 5324 59 64 760 5326
subst 5315 5316 5299 5323 5327
subst 5314 5117 5299 5328 5125
intro 5329
gen 5330
mp 5302 5313 5331
gen 5332
mp 67 5298 5333
intro 5334
* 6 176
+ 5073 176
= 5336 5337
imp 61 5338
all 5339
* 176 0
+ 5079 0
= 5341 5342
ind 61
* 6 0
= 5345 1
+ 5086 0
= 1 5347
add0 5079
law 5349
refl 5342
law 5351
subst 5348 5342 5079 5350 5352
subst 5085 5079 5342 5353 5094
mul0 176
law 5355
subst 5346 0 5342 5354 5356
mp 5343 5344 5357
* 159 6
= 5359 1
+ 58 6
+ 402 159
= 5362 1
+ 60 6
+ 69 5
+ 5365 159
= 5366 1
+ 60 5
s 5368
+ 5365 17
s 5370
= 5371 1
+ 5117 1
s 5373
+ 5119 5
s 5375
= 5376 1
+ 5117 176
+ 5119 6
= 5379 4197
refl 5378
law 5381
subst 5380 5117 5073 5128 5382
= 1 5379
addS 5117 1
law 5385
subst 5384 5378 5374 5386 5382
subst 5377 5378 5337 5383 5387
= 5371 176
+ 5365 1
+ 5133 5
= 5390 5391
+ 507 5
+ 5393 1
+ 508 5
= 5394 5395
all 5396
spec 29 59 760
spec 5397 1 5398
spec 5392 5 5399
refl 5369
law 5401
subst 5389 5368 5373 5400 5402
subst 5372 5374 5337 5388 5403
addS 60 5
law 5405
subst 5367 5369 5337 5404 5406
= 5362 4201
refl 5361
law 5409
subst 5408 58 60 760 5410
subst 5363 5364 5337 5407 5411
mulS 6 1
law 5413
subst 5360 5361 5337 5412 5414
intro 5415
gen 5416
mp 5340 5358 5417
gen 5418
mp 63 5335 5419
intro 5420
* 51 176
= 5422 176
imp 56 5423
all 5424
* 51 0
= 5426 0
ind 56
mul0 51
law 5429
mp 5427 5428 5430
* 51 6
= 5432 1
+ 55 51
+ 330 51
= 5435 1
+ 55 0
s 5437
+ 330 0
s 5439
= 5440 1
s 55
= 331 176
refl 5442
law 5444
subst 5443 55 1 760 5445
= 5440 176
add0 55
law 5448
refl 5438
law 5450
subst 5447 5437 55 5449 5451
subst 5441 5442 176 5446 5452
addS 55 0
law 5454
subst 5436 5438 176 5453 5455
mulS 51 1
law 5457
subst 5433 5434 176 5456 5458
intro 5459
gen 5460
mp 5425 5431 5461
mp 57 5421 5462
intro 5463
* 5 51
= 5465 1
+ 5079 1
+ 5086 5
= 5468 1
= 5468 13
refl 5467
law 5471
subst 5470 5079 0 5091 5472
subst 5469 2 1 5059 5473
mulS 1 0
law 5475
subst 5466 5467 1 5474 5476
gen 5477
mp 54 5464 5478
intro 5479
* 0 176
= 5481 0
imp 49 5482
all 5483
* 0 0
= 5485 0
ind 49
mul0 0
law 5488
mp 5486 5487 5489
* 0 6
= 5491 1
+ 48 0
+ 5306 0
= 5494 1
add0 48
law 5496
subst 5495 48 0 760 5497
mulS 0 1
law 5499
subst 5492 5493 0 5498 5500
intro 5501
gen 5502
mp 5484 5490 5503
mp 50 5480 5504
intro 5505
= 113 25
imp 5507 3279
= 128 8
= 127 5
imp 5509 5510
all 5511
spec 40 17 760
spec 5512 5 5513
spec 5508 1 5514
= 135 1
= 4313 1
spec 14 5 3957
subst 5517 13 8 5518 760
subst 5516 42 8 5519 4356
mp 36 5515 5520
intro 5521
gen 5522
gen 5523
gen 5524
mp 47 5506 5525
intro 5526
+ 17 176
= 5528 4195
imp 5529 37
imp 38 5530
all 5531
= 3964 3962
imp 5533 104
ind 38
subst 5039 3962 1 3968 760
subst 3105 3964 1 5536 4218
intro 5537
mp 5534 5535 5538
= 4308 9
inj 25 8
law 5541
+ 112 6
= 5543 1
subst 5544 4195 9 5287 760
= 1 5543
addS 17 1
law 5547
refl 5528
law 5549
subst 5546 5528 4308 5548 5550
subst 4311 5528 9 5545 5551
mp 5540 5542 5552
mp 36 760 5553
intro 5554
intro 5555
gen 5556
mp 5532 5539 5557
gen 5558
gen 5559
mp 41 5527 5560
intro 5561
+ 112 18
= 5563 1
+ 5163 5
= 5565 1
+ 4847 1
+ 17 112
+ 5568 1
+ 17 113
= 5569 5570
spec 4825 17 4826
spec 5571 1 5572
= 5565 13
spec 4324 5 4325
refl 19
law 5576
subst 5574 18 4847 5575 5577
subst 5566 5567 31 5573 5578
= 1 5565
+ 5163 1
+ 112 25
= 5581 5582
= 4963 4868
all 5584
spec 23 17 760
spec 5585 5 5586
spec 5583 1 5587
subst 5580 19 20 5588 5577
subst 5564 19 31 5579 5589
gen 5590
gen 5591
gen 5592
mp 35 5562 5593
intro 5594
+ 17 13
+ 135 17
= 1 5597
spec 5585 1 5586
spec 4824 5 5599
refl 26
law 5601
subst 5598 26 5596 5600 5602
= 5563 113
refl 20
law 5605
subst 5604 8 13 4229 5606
subst 5564 5596 26 5603 5607
subst 5566 20 26 5608 5588
gen 5609
gen 5610
gen 5611
mp 30 5595 5612
intro 5613
+ 18 176
+ 17 4195
= 5615 5616
imp 21 5617
all 5618
+ 8 0
+ 5 3962
= 5620 5621
ind 21
+ 18 0
= 5624 1
= 18 25
= 1 3964
refl 3962
law 5628
subst 5627 3962 1 3968 5629
refl 8
law 5631
subst 5626 1 3962 5630 5632
add0 8
law 5634
subst 5625 8 5621 5633 5635
mp 5622 5623 5636
+ 5163 6
= 5638 1
s 19
s 5565
= 5641 1
s 20
s 5563
= 5644 1
+ 17 9
+ 112 717
= 5647 113
= 1 4209
subst 5649 4195 9 5287 4277
refl 5646
law 5651
subst 5648 9 4195 5650 5652
= 1 5647
addS 17 8
law 5655
subst 5654 5646 5643 5656 5652
subst 5645 5646 5616 5653 5657
= 5641 176
refl 5640
law 5660
subst 5659 19 20 760 5661
subst 5642 5643 5616 5658 5662
addS 18 1
law 5664
subst 5639 5640 5616 5663 5665
intro 5666
gen 5667
mp 5619 5637 5668
gen 5669
gen 5670
mp 24 5614 5671
intro 5672
+ 176 5
= 4195 5674
imp 14 5675
all 5676
= 3962 2
ind 14
+ 0 5
= 1 5680
refl 2
law 5682
subst 5681 2 1 5059 5683
subst 5037 1 2 5684 3968
mp 5678 5679 5685
= 717 1
s 13
+ 6 17
= 1 5689
spec 11 1 760
spec 10 5 5691
refl 5674
law 5693
subst 5690 5674 5688 5692 5694
= 717 176
refl 9
law 5697
subst 5696 8 13 760 5698
subst 5687 5688 5674 5695 5699
subst 4210 9 5674 5700 5287
intro 5701
gen 5702
mp 5677 5686 5703
gen 5704
mp 16 5673 5705
intro 5706
+ 6 176
s 4195
= 5708 5709
imp 10 5710
all 5711
+ 176 0
= 5713 3963
ind 10
+ 6 0
= 5716 1
subst 4159 1 3962 5630 4184
add0 176
law 5719
subst 5717 176 3963 5718 5720
mp 5714 5715 5721
+ 159 6
= 5723 1
s 7
s 4211
= 5726 1
s 9
s 717
= 5729 176
refl 5728
law 5731
subst 5730 9 4195 5650 5732
= 5726 176
refl 5725
law 5735
subst 5734 7 9 760 5736
subst 5727 5728 5709 5733 5737
addS 6 1
law 5739
subst 5724 5725 5709 5738 5740
intro 5741
gen 5742
mp 5712 5722 5743
gen 5744
mp 12 5707 5745
intro 5746
+ 0 176
= 5748 176
imp 3 5749
all 5750
+ 0 0
= 5752 0
ind 3
add0 0
law 5755
mp 5753 5754 5756
+ 0 6
= 5758 1
s 2
s 5680
= 5761 176
refl 5760
law 5763
subst 5762 2 1 760 5764
addS 0 1
law 5766
subst 5759 5760 176 5765 5767
intro 5768
gen 5769
mp 5751 5757 5770
mp 4 5747 5771"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n3)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ n7)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n13 = 0) → (n14 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n13) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n13) → False)) → False) → ((((n13 * n14) + n16) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ n2)) + n16) = n7) → False)) → False) → (n15 = 0)) → ((((∀ n16 : Nat, (((n7 + n16) = (Nat.succ n2)) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((n7 + n16) = (Nat.succ n2)) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = (Nat.succ n2)) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n17) + n22) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n21))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n7) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n7) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n7) * n21))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n16) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n16) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n16) * n21))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n18 * n19) * n15) = n17) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n14 * n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n9 = (n11 * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n14) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ n9)) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n15 = 0) → (n16 = 0)) → ((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n15) → False)) → False) → ((∀ n18 : Nat, (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n15) → False)) → False) → ((((n15 * n16) + n18) = n14) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ n2)) + n18) = n9) → False)) → False) → (n17 = 0)) → ((((∀ n18 : Nat, (((n9 + n18) = (Nat.succ n2)) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n9 + n18) = (Nat.succ n2)) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ n2)) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n9) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n9) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n17) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n13 = (n16 * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n11 = (n13 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ n3)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n10 = 0) → (n11 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n10) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n10) → False)) → False) → ((((n10 * n11) + n13) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ n2)) + n13) = n3) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n3 + n13) = (Nat.succ n2)) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n3 + n13) = (Nat.succ n2)) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ n2)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n3) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n3) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n3) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n8 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n6 = (n8 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n3))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n12)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ n7))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n17))) + n13)))))))) ∧ ((((n13 = 0) → (n14 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n13)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n13)) ∧ (((n13 * n14) + n16) = n12))))) ∧ ((((∃ n16 : Nat, (((Nat.succ (Nat.succ n2)) + n16) = n7)) → (n15 = 0)) ∧ ((∃ n16 : Nat, ((n7 + n16) = (Nat.succ n2))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n7 + n16) = (Nat.succ n2)) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = (Nat.succ n2))) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n17) + n22) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n21))) + n17)))))))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n7)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n7) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n7) * n21))) + n18)))))))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n16)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n16) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n16) * n21))) + n19)))))))) ∧ (((n18 * n19) * n15) = n17))))))))))) ∧ (n11 = (n14 * n15)))))))))) ∧ (n9 = (n11 * n10)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n14) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n14)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ n9))) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n19))) + n15)))))))) ∧ ((((n15 = 0) → (n16 = 0)) ∧ ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n15)) → (∃ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n15)) ∧ (((n15 * n16) + n18) = n14))))) ∧ ((((∃ n18 : Nat, (((Nat.succ (Nat.succ n2)) + n18) = n9)) → (n17 = 0)) ∧ ((∃ n18 : Nat, ((n9 + n18) = (Nat.succ n2))) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n9 + n18) = (Nat.succ n2)) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ n2))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n9)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n9) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n17) = n19))))))))))) ∧ (n13 = (n16 * n17)))))))))) ∧ (n11 = (n13 * n12)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n9)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ n3))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n14))) + n10)))))))) ∧ ((((n10 = 0) → (n11 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n10)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n10)) ∧ (((n10 * n11) + n13) = n9))))) ∧ ((((∃ n13 : Nat, (((Nat.succ (Nat.succ n2)) + n13) = n3)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n3 + n13) = (Nat.succ n2))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n3 + n13) = (Nat.succ n2)) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ n2))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n3)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n3) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n3) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ (n8 = (n11 * n12)))))))))) ∧ (n6 = (n8 * n7)))))) ∧ (n4 = (n5 + n6)))))))))))) :=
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
