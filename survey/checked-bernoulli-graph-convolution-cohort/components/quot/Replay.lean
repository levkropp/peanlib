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
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
s 11
+ 12 2
v n1
* 11 14
s 15
= 13 16
imp 17 6
all 18
imp 19 6
v n2
* 2 16
+ 22 11
= 21 23
imp 24 6
all 25
imp 26 6
imp 27 6
imp 20 28
imp 29 6
s 21
+ 31 2
v n9
= 32 33
imp 34 6
all 35
imp 36 6
s 14
+ 38 2
v n3
* 31 40
s 41
= 39 42
imp 43 6
all 44
imp 45 6
* 2 42
+ 47 14
= 0 48
imp 49 6
all 50
imp 51 6
imp 52 6
imp 46 53
imp 54 6
* 31 14
s 56
+ 57 2
s 31
* 59 40
s 60
= 58 61
imp 62 6
all 63
imp 64 6
* 2 61
+ 66 56
= 0 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
imp 55 74
imp 37 75
all 76
all 77
s 4
+ 79 2
v n7
s 81
* 82 14
s 83
= 80 84
imp 85 6
all 86
imp 87 6
* 2 84
+ 89 4
= 21 90
imp 91 6
all 92
imp 93 6
imp 94 6
imp 88 95
imp 96 6
imp 97 6
imp 78 98
imp 99 6
imp 100 6
imp 30 101
imp 102 6
imp 103 6
all 104
imp 105 6
imp 106 6
all 107
imp 108 6
v n8
s 110
= 32 111
imp 112 6
all 113
imp 114 6
imp 115 75
all 116
all 117
v n6
s 119
s 120
* 121 14
s 122
= 3 123
imp 124 6
all 125
imp 126 6
* 2 123
+ 128 0
= 21 129
imp 130 6
all 131
imp 132 6
imp 133 6
imp 127 134
imp 135 6
imp 136 6
imp 118 137
imp 138 6
imp 139 6
imp 30 140
imp 141 6
imp 142 6
all 143
imp 144 6
imp 145 6
all 146
imp 147 6
= 14 10
= 2 10
imp 149 150
+ 11 2
= 152 21
imp 153 6
all 154
imp 155 6
= 39 40
imp 157 6
all 158
imp 159 6
* 21 14
+ 161 2
= 162 40
imp 163 6
imp 160 164
imp 165 6
imp 166 6
all 167
imp 168 6
imp 156 169
imp 170 6
imp 151 171
imp 172 6
* 14 2
= 174 21
imp 173 175
imp 148 176
imp 109 177
imp 9 178
all 179
all 180
all 181
all 182
all 183"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 89
all 167
imp 168 89
imp 113 169
all 170
all 171
= 7 5
imp 173 89
all 174
imp 175 89
imp 176 89
all 177
= 165 5
imp 179 89
all 180
imp 181 89
imp 109 89
imp 182 183
all 184
all 185
= 1 0
imp 187 89
s 1
= 5 189
imp 190 89
all 191
imp 192 89
imp 188 193
all 194
imp 113 89
= 8 17
imp 197 89
all 198
imp 199 89
imp 196 200
all 201
all 202
imp 183 182
imp 113 204
all 205
all 206
imp 200 109
imp 113 208
all 209
all 210
= 70 5
imp 212 89
all 213
imp 214 89
imp 109 215
all 216
all 217
= 7 17
imp 219 89
all 220
imp 221 89
imp 196 222
all 223
all 224
s 132
+ 226 1
v n5
s 228
= 227 229
imp 230 89
all 231
imp 232 89
* 226 5
+ 234 117
= 235 228
* 226 1
+ 237 17
= 238 228
imp 239 200
imp 236 240
imp 233 241
all 242
all 243
all 244
all 245
all 246
all 247
s 117
= 165 249
imp 250 89
all 251
imp 252 89
* 249 1
+ 254 17
= 255 132
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 7 249
imp 263 89
all 264
imp 265 89
+ 254 5
= 267 132
imp 268 89
all 269
imp 270 89
imp 271 89
imp 266 272
imp 273 89
imp 274 109
imp 262 275
all 276
all 277
all 278
all 279
* 164 117
s 281
= 7 282
imp 283 89
all 284
imp 285 89
* 1 282
+ 287 5
= 132 288
imp 289 89
all 290
imp 291 89
imp 292 89
imp 286 293
imp 294 89
* 282 1
+ 296 5
= 297 132
imp 298 89
all 299
imp 300 89
imp 301 89
imp 286 302
imp 303 89
imp 295 304
all 305
all 306
all 307
all 308
* 249 132
s 310
= 165 311
imp 312 89
all 313
imp 314 89
* 1 311
+ 316 17
= 228 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 315 322
imp 323 89
= 7 311
imp 325 89
all 326
imp 327 89
+ 316 5
= 228 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 328 334
imp 335 89
imp 336 109
imp 324 337
all 338
all 339
all 340
all 341
all 342
s 51
+ 344 1
* 51 5
s 346
= 345 347
imp 348 89
all 349
imp 350 89
* 1 347
+ 352 51
= 17 353
imp 354 89
all 355
imp 356 89
imp 357 89
imp 351 358
imp 359 89
= 165 0
imp 361 89
all 362
imp 363 89
* 164 5
s 365
+ 366 1
s 164
* 368 117
s 369
= 367 370
imp 371 89
all 372
imp 373 89
* 1 370
+ 375 365
= 132 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
imp 295 383
imp 364 384
all 385
all 386
+ 249 1
= 388 347
imp 389 89
all 390
imp 391 89
+ 352 117
= 17 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 392 398
imp 399 89
imp 400 89
imp 387 401
imp 402 89
imp 403 89
imp 360 404
imp 405 89
imp 406 89
all 407
imp 408 89
imp 409 89
all 410
imp 411 89
= 1 51
imp 412 413
all 414
+ 51 1
= 416 6
imp 417 89
all 418
imp 419 89
all 420
= 267 17
imp 422 89
all 423
imp 424 89
imp 425 89
imp 266 426
imp 427 89
imp 428 89
all 429
imp 430 89
all 431
all 432
imp 304 295
all 434
all 435
all 436
all 437
imp 295 89
all 439
imp 440 89
all 441
all 442
all 443
v n6
s 445
= 165 446
imp 447 89
all 448
imp 449 89
imp 450 384
all 451
all 452
s 226
* 454 5
s 455
= 388 456
imp 457 89
all 458
imp 459 89
* 1 456
+ 461 117
= 17 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
imp 469 89
imp 453 470
imp 471 89
imp 472 89
imp 360 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
v n7
= 165 482
imp 483 89
all 484
imp 485 89
imp 486 384
all 487
all 488
* 229 5
s 490
= 388 491
imp 492 89
all 493
imp 494 89
* 1 491
+ 496 117
= 17 497
imp 498 89
all 499
imp 500 89
imp 501 89
imp 495 502
imp 503 89
imp 504 89
imp 489 505
imp 506 89
imp 507 89
imp 360 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 513 89
all 514
imp 515 89
* 164 1
= 5 517
imp 518 89
imp 516 519
imp 520 89
imp 521 89
all 522
imp 523 89
imp 481 524
all 525
all 526
= 227 491
imp 528 89
all 529
imp 530 89
+ 496 132
= 17 532
imp 533 89
all 534
imp 535 89
imp 536 89
imp 531 537
imp 538 89
imp 539 89
imp 489 540
imp 541 89
imp 542 89
imp 360 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 516 109
imp 551 552
all 553
all 554
all 555
* 117 1
= 557 17
imp 558 89
all 559
imp 560 89
= 557 69
imp 562 89
all 563
imp 564 89
imp 561 565
all 566
all 567
all 568
= 165 445
imp 570 89
all 571
imp 572 89
imp 573 384
all 574
all 575
s 234
= 388 577
imp 578 89
all 579
imp 580 89
* 1 577
+ 582 117
= 17 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 581 588
imp 589 89
imp 590 89
imp 576 591
imp 592 89
imp 593 89
imp 360 594
imp 595 89
imp 596 89
all 597
imp 598 89
imp 599 89
all 600
imp 601 89
v n8
+ 603 445
= 165 604
imp 605 89
all 606
imp 607 89
imp 608 384
all 609
all 610
+ 445 132
s 612
* 613 5
s 614
= 388 615
imp 616 89
all 617
imp 618 89
* 1 615
+ 620 117
= 17 621
imp 622 89
all 623
imp 624 89
imp 625 89
imp 619 626
imp 627 89
imp 628 89
imp 611 629
imp 630 89
imp 631 89
imp 360 632
imp 633 89
imp 634 89
all 635
imp 636 89
imp 637 89
all 638
imp 639 89
= 557 5
imp 641 89
all 642
imp 643 89
imp 640 644
all 645
all 646
imp 602 647
all 648
all 649
= 165 603
imp 651 89
all 652
imp 653 89
imp 654 384
all 655
all 656
* 446 5
s 658
= 227 659
imp 660 89
all 661
imp 662 89
* 1 659
+ 664 132
= 17 665
imp 666 89
all 667
imp 668 89
imp 669 89
imp 663 670
imp 671 89
imp 672 89
imp 657 673
imp 674 89
imp 675 89
imp 360 676
imp 677 89
imp 678 89
all 679
imp 680 89
imp 681 89
all 682
imp 683 89
imp 516 215
imp 684 685
all 686
all 687
imp 113 688
all 689
all 690
= 416 5
imp 692 89
all 693
imp 694 89
imp 695 193
all 696
= 388 228
imp 698 89
all 699
imp 700 89
* 132 117
+ 702 17
= 703 228
imp 704 89
imp 701 705
imp 706 89
= 7 228
imp 708 89
all 709
imp 710 89
* 132 5
+ 712 1
= 713 228
imp 714 89
imp 711 715
imp 716 89
= 117 5
= 17 1
imp 719 89
imp 718 720
imp 721 89
imp 717 722
imp 707 723
all 724
all 725
all 726
all 727
all 728
all 729
= 17 0
= 5 0
imp 731 732
= 416 117
imp 734 89
all 735
imp 736 89
= 7 132
imp 738 89
all 739
imp 740 89
* 117 17
+ 742 1
= 743 132
imp 744 89
imp 741 745
imp 746 89
imp 747 89
all 748
imp 749 89
imp 737 750
imp 751 89
imp 733 752
imp 753 89
imp 731 187
+ 153 1
= 756 132
imp 757 89
imp 741 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 737 763
imp 764 89
imp 755 765
imp 766 89
imp 767 109
imp 754 768
all 769
all 770
all 771
all 772
= 7 117
imp 774 89
all 775
imp 776 89
+ 69 1
= 778 117
imp 779 89
imp 777 780
imp 781 89
imp 782 754
all 783
all 784
all 785
all 786
= 416 17
imp 788 89
all 789
imp 790 89
= 416 69
imp 792 89
all 793
imp 794 89
imp 695 795
imp 791 796
all 797
all 798
imp 602 695
all 800
all 801
= 70 117
imp 803 89
all 804
v n9
= 165 806
imp 807 89
all 808
imp 809 89
imp 810 384
all 811
all 812
+ 229 1
s 482
* 815 5
s 816
= 814 817
imp 818 89
all 819
imp 820 89
* 1 817
+ 822 228
= 17 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 821 828
imp 829 89
imp 830 89
imp 813 831
imp 832 89
imp 833 89
imp 360 834
imp 835 89
imp 836 89
all 837
imp 838 89
imp 839 89
all 840
imp 841 89
s 603
= 165 843
imp 844 89
all 845
imp 846 89
imp 847 384
all 848
all 849
s 446
* 851 5
s 852
= 227 853
imp 854 89
all 855
imp 856 89
* 1 853
+ 858 132
= 17 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 857 864
imp 865 89
imp 866 89
imp 850 867
imp 868 89
imp 869 89
imp 360 870
imp 871 89
imp 872 89
all 873
imp 874 89
imp 875 89
all 876
imp 877 89
s 806
= 165 879
imp 880 89
all 881
imp 882 89
imp 883 384
all 884
all 885
s 815
* 887 5
s 888
= 814 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 228
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 886 903
imp 904 89
imp 905 89
imp 360 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
v n10
= 165 915
imp 916 89
all 917
imp 918 89
imp 919 384
all 920
all 921
* 843 5
s 923
= 388 924
imp 925 89
all 926
imp 927 89
* 1 924
+ 929 117
= 17 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 928 935
imp 936 89
imp 937 89
imp 922 938
imp 939 89
imp 940 89
imp 360 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 644
imp 914 950
s 915
= 165 952
imp 953 89
all 954
imp 955 89
imp 956 384
all 957
all 958
s 843
* 960 5
s 961
= 227 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 132
= 17 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
imp 975 89
imp 959 976
imp 977 89
imp 978 89
imp 360 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
v n11
= 165 988
imp 989 89
all 990
imp 991 89
imp 992 384
all 993
all 994
* 879 5
s 996
= 388 997
imp 998 89
all 999
imp 1000 89
* 1 997
+ 1002 117
= 17 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1001 1008
imp 1009 89
imp 1010 89
imp 995 1011
imp 1012 89
imp 1013 89
imp 360 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 215
imp 987 1023
all 1024
= 227 228
imp 1026 89
all 1027
imp 1028 89
= 814 5
imp 1030 89
all 1031
imp 1032 89
s 988
= 165 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 384
all 1039
all 1040
s 879
* 1042 5
s 1043
= 227 1044
imp 1045 89
all 1046
imp 1047 89
* 1 1044
+ 1049 132
= 17 1050
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
imp 1048 1055
imp 1056 89
imp 1057 89
imp 1041 1058
imp 1059 89
imp 1060 89
imp 360 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1069 685
all 1070
all 1071
imp 1033 1072
hyp
spec 690 249 1074
spec 1073 132 1075
mp 1029 1076 1074
spec 1025 5 1077
spec 951 17 1078
mp 878 1079 1074
mp 842 1080 1074
= 69 117
= 742 1
= 557 153
= 1 17
= 117 0
imp 1086 731
= 416 132
imp 1088 89
all 1089
imp 1090 89
+ 702 1
= 1092 228
imp 1093 89
imp 711 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1091 1099
imp 1100 89
imp 1087 1101
imp 1102 89
imp 1086 187
imp 717 89
all 1105
imp 1106 89
imp 1091 1107
imp 1108 89
imp 1104 1109
imp 1110 89
imp 1111 719
imp 1103 1112
= 132 0
imp 1114 732
= 416 228
imp 1116 89
all 1117
imp 1118 89
= 7 445
imp 1120 89
all 1121
imp 1122 89
* 228 17
+ 1124 1
= 1125 445
imp 1126 89
imp 1123 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1119 1132
imp 1133 89
imp 1115 1134
imp 1135 89
imp 1114 187
* 228 5
+ 1138 1
= 1139 445
imp 1140 89
imp 1123 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1119 1146
imp 1147 89
imp 1137 1148
imp 1149 89
imp 1150 109
imp 1136 1151
all 1152
= 743 482
imp 1154 89
imp 741 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 737 1160
imp 1161 89
imp 733 1162
imp 1163 89
= 756 482
imp 1165 89
imp 741 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 737 1171
imp 1172 89
imp 755 1173
imp 1174 89
imp 1175 109
imp 1164 1176
all 1177
all 1178
spec 772 117 1074
spec 1179 17 1180
spec 1153 5 1181
spec 1113 1 1182
mp 754 1183 1074
+ 70 0
= 1185 117
imp 1186 89
imp 737 1187
imp 1188 89
imp 1086 732
= 152 228
imp 1191 89
imp 711 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1091 1197
imp 1198 89
imp 1190 1199
imp 1200 89
imp 760 1201
imp 717 1136
all 1203
= 778 445
imp 1205 89
imp 777 1206
imp 1207 89
imp 1208 1164
all 1209
all 1210
spec 786 117 1074
spec 1211 17 1212
spec 1204 1 1213
spec 1202 0 1214
= 388 962
imp 1216 89
all 1217
imp 1218 89
+ 967 117
= 17 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1219 1225
imp 1226 89
imp 1227 89
imp 959 1228
imp 1229 89
imp 1230 89
imp 360 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 695
spec 801 226 1074
spec 1240 17 1241
mp 914 1242 1074
mp 737 1074 1243
+ 153 0
= 1245 1
* 1 17
= 1 153
* 1 117
= 557 1249
spec 66 17 1074
spec 1250 1 1251
refl 70
law 1253
subst 1248 70 1247 1252 1254
+ 1247 0
add0 1247
law 1257
+ 1 0
= 1245 1259
refl 1185
law 1261
subst 1260 70 1247 1252 1262
subst 1246 1256 1247 1258 1263
subst 1246 1247 70 1255 1264
subst 1246 70 117 1074 1265
mp 1186 1244 1266
intro 1267
mp 1189 1215 1268
mp 767 1184 1269
refl 5
law 1271
subst 1085 5 1 1270 1272
subst 1084 1 5 1273 1254
subst 1083 70 117 1074 1274
mp 1082 1074 1275
intro 1276
gen 1277
mp 805 1081 1278
intro 1279
dne 1280
intro 1281
intro 1282
intro 1283
intro 1284
gen 1285
gen 1286
gen 1287
gen 1288
gen 1289
intro 1290
imp 481 695
all 1292
imp 801 1293
all 1294
imp 412 695
all 1296
ind 801
= 1 5
spec 414 1 1074
mp 412 1300 1074
refl 1
law 1302
subst 1299 1 51 1301 1303
spec 420 0 1074
subst 695 51 1 1304 1305
intro 1306
gen 1307
mp 1297 1298 1308
= 165 815
imp 1310 89
all 1311
imp 1312 89
imp 1313 384
all 1314
all 1315
s 229
* 1317 5
s 1318
= 388 1319
imp 1320 89
all 1321
imp 1322 89
* 1 1319
+ 1324 117
= 17 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1323 1330
imp 1331 89
imp 1332 89
imp 1316 1333
imp 1334 89
imp 1335 89
imp 360 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
= 388 659
imp 1345 89
all 1346
imp 1347 89
+ 664 117
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 657 1357
imp 1358 89
imp 1359 89
imp 360 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 5 254
imp 1369 89
imp 1368 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1344 1375
spec 526 5 1074
spec 1376 1 1377
mp 481 1378 1074
subst 1085 5 517 1074 1272
= 416 249
imp 1381 89
all 1382
imp 1383 89
= 416 226
imp 1385 89
all 1386
imp 1387 89
= 416 234
imp 1389 89
all 1390
imp 1391 89
imp 695 1392
imp 1388 1393
spec 798 164 1074
spec 1394 1 1395
spec 420 17 1074
mp 1384 1396 1397
imp 1368 695
spec 1399 1 1074
mp 516 1400 1074
mp 695 1398 1401
subst 695 517 5 1380 1402
intro 1403
mp 518 1074 1074
intro 1405
intro 1406
mp 520 1074 1407
intro 1408
dne 1409
mp 518 1404 1410
intro 1411
mp 516 1074 1074
intro 1413
intro 1414
mp 520 1074 1415
intro 1416
dne 1417
mp 516 1412 1418
intro 1419
mp 521 1420 1074
mp 791 1074 1421
intro 1422
gen 1423
mp 523 1379 1424
intro 1425
dne 1426
intro 1427
gen 1428
intro 1429
gen 1430
mp 1295 1309 1431
mp 802 1291 1432
intro 1433
* 51 51
+ 1435 1
= 1436 69
imp 1437 89
all 1438
imp 1439 89
= 416 1435
imp 1441 89
all 1442
imp 1443 89
= 1436 5
imp 1445 89
all 1446
imp 1447 89
imp 1448 695
imp 1444 1449
imp 113 695
imp 791 1451
all 1452
spec 130 51 1074
spec 1453 1435 1454
spec 1450 59 1455
= 51 1435
= 51 1
imp 1458 695
spec 115 51 1074
spec 1459 1435 1460
= 1 1435
spec 56 51 1074
refl 1435
law 1464
subst 1462 1435 51 1463 1465
mp 1457 1461 1466
mp 1444 1456 1467
= 1436 153
imp 1469 89
all 1470
imp 1471 89
imp 695 1472
imp 737 1473
* 51 17
+ 1475 1
= 1476 712
imp 1477 89
all 1478
imp 1479 89
imp 113 1480
imp 1091 1481
all 1482
= 1476 153
imp 1484 89
all 1485
imp 1486 89
imp 113 1487
imp 737 1488
all 1489
all 1490
spec 162 51 1074
spec 1491 5 1492
spec 1483 51 1493
spec 1474 1 1494
mp 791 1495 1074
mp 695 1496 1074
mp 1440 1468 1497
intro 1498
intro 1499
gen 1500
gen 1501
mp 799 1434 1502
intro 1503
= 0 17
= 0 1
imp 1506 89
imp 695 1507
spec 185 0 1074
spec 1508 17 1509
= 416 164
imp 1511 89
all 1512
imp 1513 89
imp 182 695
imp 1514 1515
spec 1453 189 1454
spec 1516 17 1517
imp 102 420
spec 171 0 1074
spec 1519 1 1520
spec 102 1 1074
mp 102 1521 1522
mp 420 1518 1523
mp 777 1074 1074
intro 1525
intro 1526
mp 781 1074 1527
intro 1528
dne 1529
mp 777 1524 1530
mp 737 1510 1531
= 1 117
refl 17
law 1534
subst 1533 17 0 1074 1535
mp 1505 1532 1536
intro 1537
dne 1538
intro 1539
mp 733 1074 1540
spec 748 1 1074
mp 782 1542 1074
intro 1543
intro 1544
mp 751 1541 1545
intro 1546
intro 1547
gen 1548
gen 1549
gen 1550
gen 1551
mp 787 1504 1552
intro 1553
imp 731 89
mp 751 1074 1074
intro 1556
intro 1557
mp 753 1074 1558
intro 1559
dne 1560
imp 1505 89
= 2 117
imp 1563 89
all 1564
imp 1565 89
imp 1507 695
imp 102 1567
spec 206 0 1074
spec 1568 17 1569
spec 102 17 1074
mp 1566 1570 1571
refl 0
law 1573
subst 187 0 17 1074 1574
mp 731 1074 1575
intro 1576
mp 1562 1572 1577
mp 737 1561 1578
mp 1198 1074 1074
intro 1580
intro 1581
mp 1200 1074 1582
intro 1583
dne 1584
= 0 117
imp 1586 89
= 2 132
imp 1588 89
all 1589
imp 1590 89
spec 1568 117 1569
spec 102 117 1074
mp 1591 1592 1593
subst 187 0 117 1074 1574
mp 1086 1074 1595
intro 1596
mp 1587 1594 1597
mp 1091 1585 1598
= 117 17
imp 1600 183
= 165 228
imp 1602 89
all 1603
imp 1604 89
+ 702 5
= 1606 228
imp 1607 89
imp 1605 1608
imp 1609 89
= 388 445
imp 1611 89
all 1612
imp 1613 89
* 228 132
+ 1615 17
= 1616 445
imp 1617 89
imp 1614 1618
imp 1619 89
* 228 117
+ 1621 1
= 1622 445
imp 1623 89
imp 1123 1624
imp 1625 89
= 132 117
imp 1627 720
imp 1628 89
imp 1626 1629
imp 1620 1630
= 227 482
imp 1632 89
all 1633
imp 1634 89
* 445 228
+ 1636 117
= 1637 482
imp 1638 89
imp 1635 1639
imp 1640 89
= 7 482
imp 1642 89
all 1643
imp 1644 89
* 445 5
+ 1646 1
= 1647 482
imp 1648 89
imp 1645 1649
imp 1650 89
= 228 5
= 117 1
imp 1653 89
imp 1652 1654
imp 1655 89
imp 1651 1656
imp 1641 1657
all 1658
= 388 603
imp 1660 89
all 1661
imp 1662 89
* 482 445
+ 1664 17
= 1665 603
imp 1666 89
imp 1663 1667
imp 1668 89
= 7 603
imp 1670 89
all 1671
imp 1672 89
* 482 5
+ 1674 1
= 1675 603
imp 1676 89
imp 1673 1677
imp 1678 89
= 445 5
imp 1680 720
imp 1681 89
imp 1679 1682
imp 1669 1683
all 1684
all 1685
= 388 806
imp 1687 89
all 1688
imp 1689 89
* 603 117
+ 1691 17
= 1692 806
imp 1693 89
imp 1690 1694
imp 1695 89
= 7 806
imp 1697 89
all 1698
imp 1699 89
* 603 5
+ 1701 1
= 1702 806
imp 1703 89
imp 1700 1704
imp 1705 89
imp 1706 722
imp 1696 1707
all 1708
all 1709
all 1710
= 703 915
imp 1712 89
imp 701 1713
imp 1714 89
= 713 915
imp 1716 89
imp 711 1717
imp 1718 89
imp 1719 722
imp 1715 1720
all 1721
all 1722
all 1723
all 1724
spec 729 228 1074
spec 1725 132 1726
spec 1711 117 1727
spec 1686 5 1728
spec 1659 17 1729
spec 1631 1 1730
mp 1610 1731 1074
mp 1194 1732 1074
mp 1600 1074 1074
intro 1734
intro 1735
mp 1601 1733 1736
intro 1737
dne 1738
intro 1739
mp 1191 1074 1074
intro 1741
intro 1742
mp 1193 1074 1743
intro 1744
dne 1745
mp 1191 1740 1746
intro 1747
mp 711 1074 1074
intro 1749
intro 1750
mp 1193 1074 1751
intro 1752
dne 1753
mp 711 1748 1754
intro 1755
mp 1194 1756 1074
mp 1600 1074 1757
intro 1758
gen 1759
mp 1196 1599 1760
intro 1761
dne 1762
intro 1763
mp 744 1074 1074
intro 1765
intro 1766
mp 746 1074 1767
intro 1768
dne 1769
mp 744 1764 1770
intro 1771
mp 741 1074 1074
intro 1773
intro 1774
mp 746 1074 1775
intro 1776
dne 1777
mp 741 1772 1778
intro 1779
mp 747 1780 1074
mp 37 1074 1781
intro 1782
gen 1783
mp 749 1579 1784
intro 1785
dne 1786
mp 109 1074 1787
intro 1788
mp 755 1074 1074
intro 1790
intro 1791
mp 766 1074 1792
intro 1793
dne 1794
mp 731 1795 1074
subst 1299 1 0 1796 1303
mp 733 1074 1074
intro 1798
intro 1799
mp 753 1074 1800
intro 1801
dne 1802
mp 731 1803 1074
subst 719 0 1 1797 1804
mp 109 1074 1805
intro 1806
mp 1555 1789 1807
intro 1808
dne 1809
intro 1810
intro 1811
gen 1812
gen 1813
gen 1814
gen 1815
mp 773 1554 1816
intro 1817
= 228 189
imp 1819 89
all 1820
spec 696 132 1074
= 227 5
imp 1823 89
all 1824
imp 1825 89
imp 1826 695
imp 1388 1827
spec 1453 164 1454
spec 1828 132 1829
spec 1519 17 1520
mp 1566 1831 1571
mp 1384 1830 1832
mp 701 1074 1074
intro 1834
intro 1835
mp 706 1074 1836
intro 1837
dne 1838
mp 701 1833 1839
mp 1119 1822 1840
= 132 17
imp 718 89
imp 1842 1843
imp 1844 89
= 227 6
imp 1846 89
all 1847
imp 1848 89
* 189 132
+ 1850 117
= 1851 445
imp 1852 89
imp 1849 1853
imp 1854 89
* 189 17
+ 1856 5
= 1857 445
imp 1858 89
imp 169 1859
imp 1860 89
= 118 228
imp 1862 89
all 1863
imp 1864 89
+ 228 1
= 1866 117
imp 1867 89
all 1868
imp 1869 89
+ 445 1
= 1871 5
imp 1872 89
all 1873
imp 1874 89
= 8 445
imp 1876 89
all 1877
imp 1878 89
= 228 1
imp 1879 1880
imp 1875 1881
spec 210 132 1074
spec 1882 17 1883
= 388 164
imp 1885 89
all 1886
imp 1887 89
* 6 117
+ 1889 17
= 1890 482
+ 58 132
= 1892 482
= 8 132
imp 1894 89
all 1895
imp 1896 89
imp 1893 1897
imp 1891 1898
imp 1888 1899
= 227 249
imp 1901 89
all 1902
imp 1903 89
+ 365 117
= 1905 603
+ 517 228
= 1907 603
imp 1908 200
imp 1906 1909
imp 1904 1910
all 1911
= 814 226
imp 1913 89
all 1914
imp 1915 89
* 249 5
+ 1917 132
= 1918 806
= 255 806
imp 1920 200
imp 1919 1921
imp 1916 1922
all 1923
all 1924
= 235 915
= 238 915
imp 1927 200
imp 1926 1928
imp 233 1929
all 1930
all 1931
all 1932
= 235 988
= 238 988
imp 1935 200
imp 1934 1936
imp 233 1937
all 1938
all 1939
all 1940
all 1941
spec 247 445 1074
spec 1942 1 1943
spec 1933 5 1944
spec 1925 117 1945
spec 1912 17 1946
spec 1900 132 1947
mp 169 1948 1074
mp 1858 1949 1074
mp 1852 1950 1074
mp 1870 1884 1951
= 814 164
imp 1953 89
all 1954
imp 1955 89
* 6 228
+ 1957 132
= 1958 482
+ 58 17
= 1960 482
imp 1961 1879
imp 1959 1962
imp 1956 1963
+ 446 1
= 1965 249
imp 1966 89
all 1967
imp 1968 89
+ 365 228
= 1970 603
+ 517 117
= 1972 603
imp 1973 200
imp 1971 1974
imp 1969 1975
all 1976
+ 815 1
= 1978 226
imp 1979 89
all 1980
imp 1981 89
+ 1917 445
= 1983 806
imp 1984 1921
imp 1982 1985
all 1986
all 1987
spec 1933 117 1944
spec 1988 5 1989
spec 1977 132 1990
spec 1964 17 1991
mp 1849 1992 1074
mp 1852 1993 1074
mp 1858 1994 1074
mp 1865 1952 1995
mp 1842 1074 1996
+ 1850 5
= 1851 1998
+ 1 132
= 2000 42
imp 2001 1842
+ 1 228
= 2003 13
imp 2004 1652
all 2005
spec 46 117 1074
spec 2006 5 2007
spec 2002 1850 2008
= 1958 1
= 482 1
= 1890 1960
= 1 228
refl 132
law 2014
subst 2013 132 17 1996 2015
refl 1857
law 2017
subst 2012 17 132 2016 2018
= 1 1890
subst 2020 1857 445 1074 2018
subst 2011 1857 1998 2019 2021
subst 2010 445 1998 2022 1074
mp 1999 2009 2023
mp 718 1997 2024
intro 2025
intro 2026
mp 1858 1074 1074
intro 2028
intro 2029
mp 1860 1074 2030
intro 2031
dne 2032
mp 1858 2027 2033
intro 2034
mp 169 1074 1074
intro 2036
intro 2037
mp 1860 1074 2038
intro 2039
dne 2040
mp 169 2035 2041
intro 2042
= 388 5
imp 2044 89
all 2045
imp 2046 89
+ 1249 17
= 2048 482
imp 2049 89
imp 2047 2050
imp 2051 89
subst 2052 228 189 1074 1074
mp 1861 2043 2053
intro 2054
mp 1852 1074 1074
intro 2056
intro 2057
mp 1854 1074 2058
intro 2059
dne 2060
mp 1852 2055 2061
intro 2062
mp 1849 1074 1074
intro 2064
intro 2065
mp 1854 1074 2066
intro 2067
dne 2068
mp 1849 2063 2069
intro 2070
* 1 228
+ 2072 132
= 2073 482
imp 2074 89
imp 1033 2075
imp 2076 89
subst 2077 228 189 1074 1074
mp 1855 2071 2078
mp 1845 1074 2079
intro 2080
gen 2081
mp 1821 1841 2082
intro 2083
dne 2084
intro 2085
intro 2086
gen 2087
gen 2088
gen 2089
gen 2090
gen 2091
gen 2092
mp 730 1818 2093
intro 2094
spec 194 1 1074
spec 1508 1 1509
mp 695 2097 1074
subst 1299 1 0 1074 1303
mp 1506 2098 2099
intro 2100
mp 188 2096 2101
intro 2102
gen 2103
mp 697 2095 2104
intro 2105
+ 806 228
= 165 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 384
all 2112
all 2113
+ 482 117
s 2115
* 2116 5
s 2117
= 227 2118
imp 2119 89
all 2120
imp 2121 89
* 1 2118
+ 2123 132
= 17 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2122 2129
imp 2130 89
imp 2131 89
imp 2114 2132
imp 2133 89
imp 2134 89
imp 360 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
+ 915 445
= 165 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 384
all 2149
all 2150
+ 603 132
s 2152
* 2153 5
s 2154
= 388 2155
imp 2156 89
all 2157
imp 2158 89
* 1 2155
+ 2160 117
= 17 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2159 2166
imp 2167 89
imp 2168 89
imp 2151 2169
imp 2170 89
imp 2171 89
imp 360 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
* 132 1
= 2181 5
imp 2182 89
all 2183
imp 2184 89
imp 2180 2185
+ 988 445
= 165 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 384
all 2192
all 2193
+ 806 132
s 2195
* 2196 5
s 2197
= 388 2198
imp 2199 89
all 2200
imp 2201 89
* 1 2198
+ 2203 117
= 17 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2202 2209
imp 2210 89
imp 2211 89
imp 2194 2212
imp 2213 89
imp 2214 89
imp 360 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
* 228 1
= 2224 5
imp 2225 89
all 2226
imp 2227 89
imp 2223 2228
all 2229
v n12
+ 2231 445
= 165 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 384
all 2237
all 2238
+ 915 132
s 2240
* 2241 5
s 2242
= 388 2243
imp 2244 89
all 2245
imp 2246 89
* 1 2243
+ 2248 117
= 17 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2247 2254
imp 2255 89
imp 2256 89
imp 2239 2257
imp 2258 89
imp 2259 89
imp 360 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 644
all 2269
all 2270
imp 949 2271
spec 649 132 1074
spec 2272 17 2273
mp 842 2274 1074
spec 2230 1 2275
spec 2186 5 2276
imp 1605 384
all 2278
all 2279
s 1917
= 814 2281
imp 2282 89
all 2283
imp 2284 89
* 1 2281
+ 2286 228
= 17 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2285 2292
imp 2293 89
imp 2294 89
imp 2280 2295
imp 2296 89
imp 2297 89
imp 360 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
+ 228 5
= 1 2307
refl 133
law 2309
subst 2308 133 117 1074 2310
subst 2306 117 133 2311 1074
mp 2143 2277 2312
mp 561 1074 2313
intro 2314
gen 2315
mp 136 1074 2316
intro 2317
dne 2318
intro 2319
intro 2320
gen 2321
gen 2322
intro 2323
gen 2324
gen 2325
mp 691 2106 2326
intro 2327
+ 603 446
= 165 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 384
all 2334
all 2335
+ 445 226
s 2337
* 2338 5
s 2339
= 388 2340
imp 2341 89
all 2342
imp 2343 89
* 1 2340
+ 2345 117
= 17 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2344 2351
imp 2352 89
imp 2353 89
imp 2336 2354
imp 2355 89
imp 2356 89
imp 360 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 644
all 2366
imp 646 2367
all 2368
+ 482 0
= 165 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 384
all 2375
all 2376
+ 228 0
s 2378
* 2379 5
s 2380
= 388 2381
imp 2382 89
all 2383
imp 2384 89
* 1 2381
+ 2386 117
= 17 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2385 2392
imp 2393 89
imp 2394 89
imp 2377 2395
imp 2396 89
imp 2397 89
imp 360 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 215
all 2407
ind 646
imp 719 644
spec 217 5 1074
spec 2410 1 2411
= 814 659
imp 2413 89
all 2414
imp 2415 89
+ 664 228
= 17 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 2416 2422
imp 2423 89
imp 2424 89
imp 657 2425
imp 2426 89
imp 2427 89
imp 360 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 1368 719
imp 2436 2437
= 227 817
imp 2439 89
all 2440
imp 2441 89
+ 822 132
= 17 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2442 2448
imp 2449 89
imp 2450 89
imp 813 2451
imp 2452 89
imp 2453 89
imp 360 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
= 388 817
imp 2463 89
all 2464
imp 2465 89
+ 822 117
= 17 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2466 2472
imp 2473 89
imp 2474 89
imp 813 2475
imp 2476 89
imp 2477 89
imp 360 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 109
imp 2462 2487
all 2488
spec 555 17 1074
spec 2489 5 2490
spec 2438 1 2491
mp 551 2492 1074
= 227 2281
imp 2494 89
all 2495
imp 2496 89
+ 2286 132
= 17 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2497 2503
imp 2504 89
imp 2505 89
imp 2280 2506
imp 2507 89
imp 2508 89
imp 360 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
+ 17 0
add0 17
law 2519
subst 2517 2518 17 2520 1074
mp 516 2493 2521
mp 109 2412 2522
intro 2523
gen 2524
mp 2408 2409 2525
+ 806 482
= 165 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 384
all 2532
all 2533
+ 482 228
s 2535
* 2536 5
s 2537
= 388 2538
imp 2539 89
all 2540
imp 2541 89
* 1 2538
+ 2543 117
= 17 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 2542 2549
imp 2550 89
imp 2551 89
imp 2534 2552
imp 2553 89
imp 2554 89
imp 360 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
s 138
* 2564 1
= 5 2565
imp 2566 89
imp 2563 2567
imp 2568 89
imp 2569 89
all 2570
s 604
= 165 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 384
all 2577
all 2578
s 613
* 2580 5
s 2581
= 388 2582
imp 2583 89
all 2584
imp 2585 89
* 1 2582
+ 2587 117
= 17 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2586 2593
imp 2594 89
imp 2595 89
imp 2579 2596
imp 2597 89
imp 2598 89
imp 360 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
s 2527
= 165 2608
imp 2609 89
all 2610
imp 2611 89
imp 2612 384
all 2613
all 2614
s 2536
* 2616 5
s 2617
= 388 2618
imp 2619 89
all 2620
imp 2621 89
* 1 2618
+ 2623 117
= 17 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2622 2629
imp 2630 89
imp 2631 89
imp 2615 2632
imp 2633 89
imp 2634 89
imp 360 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
+ 915 603
= 165 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 384
all 2649
all 2650
* 2572 5
s 2652
= 388 2653
imp 2654 89
all 2655
imp 2656 89
* 1 2653
+ 2658 117
= 17 2659
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 2657 2664
imp 2665 89
imp 2666 89
imp 2651 2667
imp 2668 89
imp 2669 89
imp 360 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
+ 228 117
s 2679
* 2680 1
= 5 2681
imp 2682 89
imp 2678 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2643 2688
spec 526 140 1074
spec 2689 1 2690
+ 117 6
s 140
+ 132 164
= 2694 1
+ 5 117
+ 51 2696
= 1 2564
= 2564 1
+ 2696 51
+ 17 132
+ 2701 51
= 2702 1
+ 51 117
+ 5 2704
+ 17 416
+ 51 25
= 2706 2707
+ 117 8
+ 5 118
= 2709 2710
all 2711
spec 34 5 1074
spec 2712 51 2713
spec 2708 117 2714
+ 117 51
+ 5 2716
+ 132 51
+ 17 2718
= 2719 25
= 133 2000
spec 15 117 1074
spec 2721 51 2722
refl 2717
law 2724
subst 2720 2716 2704 2723 2725
+ 2701 1
+ 17 133
= 2727 2728
+ 140 1
= 2730 2709
all 2731
spec 23 5 1074
spec 2732 117 2733
spec 2729 51 2734
subst 2703 2717 2705 2726 2735
subst 2703 2705 2697 2715 2736
s 2696
= 1 2702
+ 2696 0
s 2740
+ 2701 0
s 2742
= 2743 189
add0 2696
law 2745
refl 2741
law 2747
subst 2744 2740 2696 2746 2748
addS 2696 0
law 2750
subst 2703 2741 2738 2749 2751
refl 2700
law 2753
subst 2739 2700 2738 2752 2754
= 2564 189
spec 2721 5 2722
refl 2693
law 2758
subst 2756 140 2696 2757 2759
subst 2699 2738 2700 2755 2760
subst 2699 2700 2697 2737 2761
subst 2698 2693 2697 2762 2759
+ 51 5
+ 117 2764
+ 51 17
+ 132 2766
= 2767 1
+ 51 140
+ 51 138
= 2770 416
refl 2769
law 2772
subst 2771 140 2696 2757 2773
+ 132 416
+ 51 133
= 2775 2776
+ 228 8
+ 5 1866
= 2778 2779
all 2780
spec 34 117 1074
spec 2781 51 2782
spec 2777 5 2783
subst 2768 2769 2697 2774 2784
= 2694 133
= 164 1
+ 5 51
= 25 42
spec 15 5 1074
spec 2789 51 2790
+ 17 51
= 1 2792
= 2792 1
+ 5 0
s 2795
s 2518
= 2797 189
add0 5
law 2799
refl 2796
law 2801
subst 2798 2795 5 2800 2802
addS 5 0
law 2804
subst 2794 2796 6 2803 2805
refl 2788
law 2807
subst 2793 2788 6 2806 2808
subst 2787 2788 2764 2791 2809
refl 2692
law 2811
subst 2786 6 2764 2810 2812
subst 2695 2765 2697 2785 2813
subst 2695 2697 2693 2763 2814
subst 2517 2692 2693 2815 1074
mp 2607 2691 2816
= 2181 17
imp 2818 89
all 2819
imp 2820 89
subst 1085 5 2565 1074 1272
* 1 2564
* 5 2680
= 2824 1
* 1 132
+ 1247 2826
+ 1 2827
* 2680 5
= 1 2829
= 2829 1
+ 51 2701
* 2832 1
+ 117 228
+ 51 2834
* 2835 5
= 2836 1
* 2701 1
+ 55 2838
* 2834 5
+ 346 2840
= 2841 1
+ 1 2838
+ 5 2840
= 2844 8
= 2840 1
+ 70 2181
+ 153 1138
= 2848 1
+ 1247 2181
* 5 117
+ 2851 1138
+ 2851 1
= 2852 2853
= 2224 2072
spec 66 132 1074
spec 2855 1 2856
refl 2850
law 2858
subst 2854 2181 2826 2857 2859
+ 1 1138
= 2848 2861
refl 2847
law 2863
subst 2862 70 1247 1252 2864
subst 2849 2850 2827 2860 2865
* 2834 1
+ 557 2224
= 2867 2868
+ 132 5
* 2870 1
+ 2181 59
= 2871 2872
all 2873
spec 80 17 1074
spec 2874 132 2875
spec 2869 1 2876
subst 2846 2847 2827 2866 2877
refl 2843
law 2879
subst 2845 2838 2827 2878 2880
+ 1 2840
= 2841 2882
spec 56 1 1074
refl 2839
law 2885
subst 2883 55 1 2884 2886
subst 2842 2843 2828 2881 2887
* 2835 1
+ 55 2867
= 2889 2890
* 2764 1
+ 55 59
= 2892 2893
all 2894
spec 80 51 1074
spec 2895 2701 2896
spec 2891 1 2897
subst 2837 2839 2828 2888 2898
= 2829 64
= 2680 1
+ 2834 51
= 2902 1
+ 51 132
+ 17 2904
+ 117 416
+ 51 118
= 2906 2907
+ 132 8
+ 5 133
= 2909 2910
all 2911
spec 34 17 1074
spec 2912 51 2913
spec 2908 132 2914
+ 228 51
+ 117 2916
= 2917 118
= 1866 2003
spec 15 132 1074
spec 2919 51 2920
refl 2719
law 2922
subst 2918 2718 2904 2921 2923
+ 2834 1
+ 117 1866
= 2925 2926
+ 2870 1
= 2928 2909
all 2929
spec 23 17 1074
spec 2930 132 2931
spec 2927 51 2932
subst 2903 2719 2905 2924 2933
subst 2903 2905 2832 2915 2934
s 2701
= 1 2902
+ 2834 0
s 2938
= 2939 189
add0 2701
law 2941
refl 2743
law 2943
subst 2940 2742 2701 2942 2944
addS 2701 0
law 2946
subst 2903 2743 2936 2945 2947
refl 2702
law 2949
subst 2937 2702 2936 2948 2950
= 2680 189
spec 2919 17 2920
refl 2564
law 2954
subst 2952 138 2701 2953 2955
subst 2901 2936 2702 2951 2956
subst 2901 2702 2832 2935 2957
refl 2565
law 2959
subst 2900 2564 2832 2958 2960
subst 2831 2833 2828 2899 2961
subst 2830 2565 2828 2962 2960
* 1 2832
* 5 2835
= 2965 1
* 1 2701
+ 52 2967
* 5 51
* 5 2834
+ 2969 2970
= 2971 1
+ 1 2967
+ 5 2970
= 2974 8
* 5 118
+ 2851 59
= 2976 2977
spec 74 1 1074
spec 73 17 2979
spec 2978 132 2980
refl 2973
law 2982
subst 2975 2967 2827 2981 2983
+ 1 2970
= 2971 2985
spec 53 1 1074
refl 2968
law 2988
subst 2986 52 1 2987 2989
subst 2972 2973 2828 2984 2990
* 5 416
+ 2969 59
= 2992 2993
spec 73 51 2979
spec 2994 2701 2995
subst 2966 2968 2828 2991 2996
= 2824 59
refl 2823
law 2999
subst 2998 2564 2832 2958 3000
subst 2825 2964 2828 2997 3001
subst 2825 2828 2565 2963 3002
= 2224 17
imp 3004 89
all 3005
imp 3006 89
= 2224 69
imp 3008 89
all 3009
imp 3010 89
imp 3007 3011
* 445 1
= 3013 17
imp 3014 89
all 3015
imp 3016 89
= 3013 69
imp 3018 89
all 3019
imp 3020 89
imp 3017 3021
all 3022
spec 568 117 1074
spec 3023 1 3024
spec 3012 2564 3025
imp 2678 2228
spec 3027 1 1074
mp 2563 3028 1074
mp 2185 3026 3029
subst 2228 2823 2565 3003 3030
subst 2228 2565 5 2822 3031
intro 3032
mp 2566 1074 1074
intro 3034
intro 3035
mp 2568 1074 3036
intro 3037
dne 3038
mp 2566 3033 3039
intro 3040
mp 2563 1074 1074
intro 3042
intro 3043
mp 2568 1074 3044
intro 3045
dne 3046
mp 2563 3041 3047
intro 3048
mp 2569 3049 1074
mp 2821 1074 3050
intro 3051
gen 3052
mp 2571 2817 3053
intro 3054
dne 3055
intro 3056
gen 3057
intro 3058
gen 3059
mp 2369 2526 3060
intro 3061
gen 3062
gen 3063
mp 650 2328 3064
intro 3065
= 2181 742
imp 3067 89
all 3068
imp 3069 89
* 117 64
= 3071 69
spec 3068 64 1074
* 5 17
* 132 3074
= 3075 1
* 557 5
* 712 17
= 3078 1247
refl 3077
law 3080
subst 3079 557 17 1074 3081
= 1 3078
* 712 1
* 132 59
= 3084 3085
* 1138 1
* 228 59
= 3087 3088
all 3089
spec 86 117 1074
spec 3090 1 3091
spec 3086 5 3092
subst 3083 3077 3071 3093 3081
subst 3076 3077 69 3082 3094
mp 3072 3073 3095
intro 3096
mp 3070 1074 3097
intro 3098
gen 3099
mp 560 1074 3100
intro 3101
dne 3102
intro 3103
gen 3104
gen 3105
gen 3106
mp 569 3066 3107
intro 3108
= 227 1319
imp 3110 89
all 3111
imp 3112 89
+ 1324 132
= 17 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3113 3119
imp 3120 89
imp 3121 89
imp 1316 3122
imp 3123 89
imp 3124 89
imp 360 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 1344 109
imp 3133 3134
all 3135
all 3136
imp 555 3137
all 3138
= 227 347
imp 3140 89
all 3141
imp 3142 89
+ 352 132
= 17 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3143 3149
imp 3150 89
imp 3151 89
imp 387 3152
imp 3153 89
imp 3154 89
imp 360 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 412 109
imp 3163 3164
all 3165
all 3166
ind 555
spec 414 5 1074
mp 3163 3169 1074
subst 719 51 1 1304 3170
intro 3171
intro 3172
gen 3173
gen 3174
mp 3167 3168 3175
= 17 254
imp 3177 89
imp 1368 3178
imp 3179 89
imp 3180 89
all 3181
= 388 853
imp 3183 89
all 3184
imp 3185 89
+ 858 117
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3186 3192
imp 3193 89
imp 3194 89
imp 850 3195
imp 3196 89
imp 3197 89
imp 360 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
= 5 237
imp 3207 89
imp 2486 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3206 3213
spec 526 17 1074
spec 3214 5 3215
mp 3133 3216 1074
= 17 237
imp 3218 89
imp 2486 3219
imp 3220 89
imp 3221 89
all 3222
= 388 889
imp 3224 89
all 3225
imp 3226 89
+ 894 117
= 17 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3227 3233
imp 3234 89
imp 3235 89
imp 886 3236
imp 3237 89
imp 3238 89
imp 360 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
* 229 1
= 5 3248
imp 3249 89
imp 949 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3247 3255
spec 526 117 1074
spec 3256 5 3257
mp 878 3258 1074
= 132 1
* 229 17
= 3261 1
mp 3218 1074 1074
intro 3263
intro 3264
mp 3220 1074 3265
intro 3266
dne 3267
subst 1533 17 237 3268 1535
= 3261 3248
= 814 924
imp 3271 89
all 3272
imp 3273 89
+ 929 228
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3274 3280
imp 3281 89
imp 3282 89
imp 922 3283
imp 3284 89
imp 3285 89
imp 360 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 949 719
imp 3294 3295
= 227 997
imp 3297 89
all 3298
imp 3299 89
+ 1002 132
= 17 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3300 3306
imp 3307 89
imp 3308 89
imp 995 3309
imp 3310 89
imp 3311 89
imp 360 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 1022 109
imp 3320 3321
all 3322
spec 3323 5 1074
spec 3296 1 3324
= 117 234
imp 3326 89
imp 2462 3327
mp 2462 1074 1074
intro 3329
intro 3330
mp 3328 1074 3331
intro 3332
dne 3333
mp 2462 3325 3334
mp 2486 1074 1074
intro 3336
intro 3337
mp 3220 1074 3338
intro 3339
dne 3340
mp 2486 3335 3341
refl 234
law 3343
subst 3270 5 1 3342 3344
subst 3262 237 17 3269 3345
mp 3326 1074 1074
intro 3347
intro 3348
mp 3328 1074 3349
intro 3350
dne 3351
subst 3260 234 17 3346 3352
mp 1600 1074 3353
intro 3354
gen 3355
mp 3223 3259 3356
intro 3357
dne 3358
mp 37 1074 3359
intro 3360
gen 3361
mp 3182 3217 3362
intro 3363
dne 3364
intro 3365
intro 3366
gen 3367
gen 3368
intro 3369
gen 3370
mp 3139 3176 3371
mp 556 3109 3372
intro 3373
imp 3182 89
= 117 237
imp 3376 89
imp 2486 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
s 3261
= 7 3383
imp 3384 89
all 3385
imp 3386 89
* 1 3383
+ 3388 5
= 117 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3387 3394
imp 3395 89
imp 3396 89
all 3397
= 228 288
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 286 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
all 3408
spec 443 5 1074
spec 3409 1 3410
spec 441 117 3411
= 132 3248
imp 3413 89
imp 949 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
spec 3417 1 1074
= 132 353
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 351 3425
imp 3426 89
= 445 288
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 286 3432
imp 3433 89
= 445 376
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 374 3439
imp 3440 89
imp 3434 3441
imp 654 3442
all 3443
all 3444
= 165 659
imp 3446 89
all 3447
imp 3448 89
+ 664 17
= 132 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3449 3455
imp 3456 89
imp 3457 89
imp 3445 3458
imp 3459 89
imp 3460 89
imp 3427 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
spec 2484 17 1074
s 1475
= 345 3468
imp 3469 89
all 3470
imp 3471 89
* 1 3468
+ 3473 51
= 117 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3472 3479
imp 3480 89
* 164 132
s 3482
= 7 3483
imp 3484 89
all 3485
imp 3486 89
* 1 3483
+ 3488 5
= 228 3489
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 3487 3494
imp 3495 89
* 368 132
s 3497
= 367 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 365
= 228 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
imp 3496 3511
imp 486 3512
all 3513
all 3514
imp 3515 3397
imp 3516 89
imp 3517 89
imp 3481 3518
imp 3519 89
spec 3464 5 1074
mp 3481 1074 1074
= 388 843
imp 3523 89
all 3524
imp 3525 89
* 249 228
s 3527
= 7 3528
imp 3529 89
all 3530
imp 3531 89
* 1 3528
+ 3533 5
= 445 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3532 3539
imp 3540 89
+ 2281 1
s 249
* 3543 228
s 3544
= 3542 3545
imp 3546 89
all 3547
imp 3548 89
* 1 3545
+ 3550 1917
= 445 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3549 3556
imp 3557 89
imp 3541 3558
imp 3526 3559
* 164 445
s 3561
= 7 3562
imp 3563 89
all 3564
imp 3565 89
* 1 3562
+ 3567 5
= 482 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3566 3573
imp 3574 89
* 368 445
s 3576
= 367 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 365
= 482 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
imp 3575 3590
imp 883 3591
all 3592
spec 3593 5 1074
spec 3560 1 3594
+ 482 1
= 3596 815
imp 3597 89
all 3598
imp 3599 89
+ 603 1
= 3601 5
imp 3602 89
all 3603
imp 3604 89
imp 3605 2047
imp 1663 3606
= 227 17
imp 3608 89
all 3609
imp 3610 89
imp 113 1826
imp 3611 3612
all 3613
spec 130 6 1074
spec 3614 445 3615
spec 3607 446 3616
mp 486 3617 1074
spec 107 445 1074
mp 3600 3618 3619
mp 1313 3595 3620
mp 3496 3621 1074
intro 3622
intro 3623
gen 3624
gen 3625
mp 3515 1074 3626
mp 3396 3627 1074
intro 3628
mp 3517 3522 3629
intro 3630
mp 3520 3521 3631
intro 3632
mp 3466 3467 3633
intro 3634
mp 2486 1074 3635
+ 491 1
* 1317 17
s 3638
= 3637 3639
imp 3640 89
all 3641
imp 3642 89
* 1 3639
+ 3644 490
= 117 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3643 3650
imp 3651 89
= 227 3639
imp 3653 89
all 3654
imp 3655 89
+ 3644 132
= 117 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3656 3662
imp 3663 89
* 851 117
s 3665
= 814 3666
imp 3667 89
all 3668
imp 3669 89
* 1 3666
+ 3671 228
= 132 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 3670 3677
imp 3678 89
= 7 3666
imp 3680 89
all 3681
imp 3682 89
+ 3671 5
= 132 3684
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
imp 3683 3689
imp 3690 89
imp 3691 3260
imp 3679 3692
* 887 132
s 3694
= 165 3695
imp 3696 89
all 3697
imp 3698 89
* 1 3695
+ 3700 17
= 228 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3699 3706
imp 3707 89
= 7 3695
imp 3709 89
all 3710
imp 3711 89
+ 3700 5
= 228 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3712 3718
imp 3719 89
imp 3720 109
imp 3708 3721
all 3722
= 165 3528
imp 3724 89
all 3725
imp 3726 89
+ 3533 17
= 445 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3727 3733
imp 3734 89
imp 3541 109
imp 3735 3736
all 3737
all 3738
= 482 317
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 315 3744
imp 3745 89
= 482 329
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 328 3751
imp 3752 89
imp 3753 109
imp 3746 3754
all 3755
all 3756
all 3757
spec 342 17 1074
spec 3758 5 3759
spec 3739 226 3760
spec 3723 117 3761
spec 3693 237 3762
mp 3664 3763 1074
= 814 229
imp 3765 89
all 3766
imp 3767 89
= 1965 446
imp 3769 89
all 3770
imp 3771 89
* 446 117
s 3773
= 7 3774
imp 3775 89
all 3776
imp 3777 89
* 1 3774
+ 3779 5
= 132 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3778 3785
imp 3786 89
+ 659 1
= 3788 3666
imp 3789 89
all 3790
imp 3791 89
+ 3671 658
= 132 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3792 3798
imp 3799 89
imp 3787 3800
imp 3772 3801
imp 1313 3512
all 3803
spec 3804 132 1074
spec 3802 1 3805
spec 97 226 1074
mp 3768 3806 3807
mp 3396 3808 1074
mp 3652 3764 3809
mp 3376 3636 3810
intro 3811
mp 3379 3420 3812
intro 3813
mp 3419 1074 3814
intro 3815
gen 3816
mp 3398 3412 3817
intro 3818
dne 3819
intro 3820
mp 469 1074 1074
intro 3822
intro 3823
mp 471 1074 3824
intro 3825
dne 3826
mp 469 3821 3827
intro 3828
mp 453 1074 1074
intro 3830
intro 3831
mp 471 1074 3832
intro 3833
dne 3834
mp 453 3829 3835
intro 3836
mp 472 1074 1074
intro 3838
intro 3839
mp 474 1074 3840
intro 3841
dne 3842
mp 472 3837 3843
intro 3844
mp 360 1074 1074
intro 3846
intro 3847
mp 474 1074 3848
intro 3849
dne 3850
mp 360 3845 3851
intro 3852
mp 475 3853 1074
mp 3382 1074 3854
intro 3855
gen 3856
mp 477 1074 3857
intro 3858
dne 3859
mp 3375 1074 3860
intro 3861
gen 3862
mp 480 1074 3863
intro 3864
dne 3865
intro 3866
gen 3867
gen 3868
mp 527 3374 3869
intro 3870
imp 304 89
all 3872
* 311 1
+ 3874 5
= 3875 17
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 328 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
* 189 5
spec 432 3886 1074
spec 3885 17 3887
imp 336 89
all 3889
imp 3890 89
spec 3889 1 1074
= 3875 228
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 328 3897
imp 3898 89
imp 3899 336
* 164 228
s 3901
= 7 3902
imp 3903 89
all 3904
imp 3905 89
* 3902 1
+ 3907 5
= 3908 445
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 3906 3913
imp 3914 89
* 1 3902
+ 3916 5
= 445 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 3906 3922
imp 3923 89
imp 3915 3924
all 3925
= 297 482
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 286 3931
imp 3932 89
= 482 288
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 286 3938
imp 3939 89
imp 3933 3940
all 3941
all 3942
spec 437 117 1074
spec 3943 17 3944
spec 3926 5 3945
spec 3900 1 3946
mp 304 3947 1074
mp 295 3892 3948
intro 3949
mp 3891 1074 3950
intro 3951
gen 3952
mp 3873 3888 3953
intro 3954
dne 3955
gen 3956
gen 3957
gen 3958
mp 444 3871 3959
intro 3960
mp 286 1074 1074
intro 3962
intro 3963
mp 303 1074 3964
intro 3965
dne 3966
mp 286 1074 3967
mp 301 1074 1074
intro 3969
intro 3970
mp 303 1074 3971
intro 3972
dne 3973
spec 319 1 1074
* 311 5
+ 3976 17
= 3977 42
= 3874 316
spec 66 282 1074
spec 3979 1 3980
refl 297
law 3982
subst 3978 296 287 3981 3983
= 1 3977
subst 3985 297 132 1074 3983
subst 1880 297 288 3984 3986
mp 289 3975 3987
intro 3988
mp 321 1074 3989
intro 3990
gen 3991
mp 300 3974 3992
intro 3993
dne 3994
mp 292 3968 3995
intro 3996
intro 3997
gen 3998
gen 3999
gen 4000
gen 4001
mp 438 3961 4002
intro 4003
= 267 164
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 266 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 431 4014
all 4015
= 7 164
imp 4017 89
all 4018
imp 4019 89
+ 517 5
= 4021 0
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
ind 431
+ 58 0
= 4033 0
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 420 4038
imp 4039 89
spec 4029 0 1074
spec 420 1 1074
mp 420 1074 4042
* 189 0
+ 4044 0
= 4045 0
spec 4035 0 1074
* 6 0
+ 4048 0
= 4049 1
mul0 189
law 4051
add0 4044
law 4053
subst 4050 4044 0 4052 4054
mp 4046 4047 4055
intro 4056
mp 4037 4043 4057
intro 4058
mp 4040 4041 4059
intro 4060
mp 4031 4032 4061
= 7 226
imp 4063 89
all 4064
imp 4065 89
+ 237 5
= 4067 249
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4066 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
mp 425 1074 1074
intro 4078
intro 4079
mp 427 1074 4080
intro 4081
dne 4082
= 7 229
imp 4084 89
all 4085
imp 4086 89
+ 3248 5
= 4088 226
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
imp 4087 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
= 6 249
imp 4099 89
+ 368 1
= 4101 226
imp 4102 89
all 4103
imp 4104 89
+ 237 164
= 4106 249
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4105 4111
imp 4112 89
spec 4096 6 1074
= 165 226
imp 4115 89
all 4116
imp 4117 89
imp 2787 89
+ 3543 1
= 4120 5
imp 4121 89
all 4122
imp 4123 89
imp 4119 4124
imp 2047 4125
spec 206 6 1074
spec 4126 249 4127
mp 4118 4128 1074
mp 4100 4129 1074
mp 4105 1074 4130
+ 254 6
= 4132 164
spec 4108 1 1074
+ 234 164
= 4135 1
s 267
+ 234 17
s 4138
= 4139 189
refl 4137
law 4141
subst 4140 267 17 1074 4142
addS 254 5
law 4144
subst 4136 4137 164 4143 4145
mp 4133 4134 4146
intro 4147
mp 4110 4131 4148
intro 4149
mp 4113 4114 4150
intro 4151
mp 4098 1074 4152
intro 4153
+ 237 0
= 4155 249
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 1388 4160
imp 4161 89
spec 4096 0 1074
spec 420 117 1074
mp 1388 1074 4164
* 249 189
+ 4166 0
= 4167 164
spec 4157 189 1074
* 226 6
+ 4170 0
= 4171 1
+ 254 249
+ 234 226
= 4174 1
+ 64 1
+ 64 164
= 4176 4177
= 1 226
= 1 164
refl 6
law 4181
subst 4180 6 249 1074 4182
refl 249
law 4184
subst 4179 249 6 4183 4185
+ 58 6
refl 4187
law 4188
subst 4178 6 249 4186 4189
subst 4175 4132 164 4146 4190
mulS 249 1
law 4192
add0 4166
law 4194
subst 4172 4166 4173 4193 4195
subst 4172 4173 164 4191 4196
mp 4168 4169 4197
intro 4198
mp 4159 4165 4199
intro 4200
mp 4162 4163 4201
intro 4202
mp 4098 1074 4203
intro 4204
mp 4100 4154 4205
intro 4206
dne 4207
mp 4098 1074 4208
intro 4209
gen 4210
mp 424 4083 4211
intro 4212
dne 4213
intro 4214
mp 266 1074 1074
intro 4216
intro 4217
mp 427 1074 4218
intro 4219
dne 4220
mp 266 4215 4221
mp 4077 1074 4222
intro 4223
gen 4224
mp 430 1074 4225
intro 4226
dne 4227
intro 4228
gen 4229
mp 4016 4062 4230
gen 4231
mp 433 4004 4232
intro 4233
gen 1523
mp 421 4234 4235
intro 4236
= 5 51
= 17 51
= 227 3468
imp 4240 89
all 4241
imp 4242 89
+ 3473 132
= 117 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4243 4249
imp 4250 89
= 7 3468
imp 4252 89
all 4253
imp 4254 89
+ 3473 5
= 117 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4255 4261
imp 4262 89
imp 4263 1653
imp 4251 4264
* 51 117
s 4266
= 165 4267
imp 4268 89
all 4269
imp 4270 89
* 1 4267
+ 4272 17
= 132 4273
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 4271 4278
imp 4279 89
= 7 4267
imp 4281 89
all 4282
imp 4283 89
+ 4272 5
= 132 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4284 4290
imp 4291 89
imp 4292 109
imp 4280 4293
all 4294
= 445 317
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 315 4300
imp 4301 89
= 445 329
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 328 4307
imp 4308 89
imp 4309 109
imp 4302 4310
all 4311
all 4312
all 4313
spec 342 5 1074
spec 4314 1 4315
spec 340 0 4316
spec 4295 17 4317
spec 4265 51 4318
mp 400 4319 1074
mp 360 4320 1074
intro 4321
mp 400 1074 1074
intro 4323
intro 4324
mp 402 1074 4325
intro 4326
dne 4327
mp 400 4322 4328
intro 4329
mp 387 1074 1074
intro 4331
intro 4332
mp 402 1074 4333
intro 4334
dne 4335
mp 387 4330 4336
intro 4337
mp 403 1074 1074
intro 4339
intro 4340
mp 405 1074 4341
intro 4342
dne 4343
mp 403 4338 4344
intro 4345
mp 405 1074 3848
intro 4347
dne 4348
mp 360 4346 4349
intro 4350
mp 406 4351 1074
mp 4239 1074 4352
intro 4353
gen 4354
mp 408 1074 4355
intro 4356
dne 4357
mp 4238 1074 4358
intro 4359
gen 4360
mp 411 1074 4361
intro 4362
dne 4363
intro 4364
gen 4365
mp 415 4237 4366
intro 4367
+ 3874 17
= 4369 228
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 315 4374
imp 4375 89
* 226 228
s 4377
= 388 4378
imp 4379 89
all 4380
imp 4381 89
* 4378 1
+ 4383 117
= 4384 445
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 4382 4389
imp 4390 89
= 7 4378
imp 4392 89
all 4393
imp 4394 89
+ 4383 5
= 4396 445
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4395 4401
imp 4402 89
imp 4403 719
imp 4391 4404
* 229 445
s 4406
= 165 4407
imp 4408 89
all 4409
imp 4410 89
* 4407 1
+ 4412 17
= 4413 482
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4411 4418
imp 4419 89
= 7 4407
imp 4421 89
all 4422
imp 4423 89
+ 4412 5
= 4425 482
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4424 4430
imp 4431 89
imp 4432 109
imp 4420 4433
all 4434
= 255 603
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
imp 253 4440
imp 4441 89
= 267 603
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 266 4447
imp 4448 89
imp 4449 109
imp 4442 4450
all 4451
all 4452
spec 279 132 1074
spec 4453 281 4454
spec 4435 5 4455
spec 4405 1 4456
* 1 4378
+ 4458 5
= 445 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4395 4464
imp 4465 89
imp 4466 4403
* 3562 1
+ 4468 5
= 4469 482
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 3566 4474
imp 4475 89
imp 3575 4476
all 4477
= 603 288
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 286 4483
imp 4484 89
= 297 603
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 286 4490
imp 4491 89
imp 4485 4492
all 4493
all 4494
spec 308 132 1074
spec 4495 117 4496
spec 4478 17 4497
spec 4467 5 4498
mp 324 4499 1074
mp 4376 4457 4500
spec 4467 1 4498
mp 336 4502 1074
mp 3899 4501 4503
intro 4504
intro 4505
gen 4506
gen 4507
gen 4508
gen 4509
gen 4510
mp 343 4368 4511
intro 4512
mp 294 1074 3964
intro 4514
dne 4515
mp 286 1074 4516
mp 292 1074 1074
intro 4518
intro 4519
mp 294 1074 4520
intro 4521
dne 4522
spec 4371 1 1074
= 3977 1
subst 2013 132 288 1074 2015
subst 4525 288 132 4526 3984
mp 298 4524 4527
intro 4528
mp 4373 1074 4529
intro 4530
gen 4531
mp 291 4523 4532
intro 4533
dne 4534
mp 301 4517 4535
intro 4536
intro 4537
gen 4538
gen 4539
gen 4540
gen 4541
mp 309 4513 4542
intro 4543
imp 239 89
all 4545
= 235 4138
+ 1 117
= 2000 4548
imp 4549 1627
spec 2006 17 2007
spec 4550 234 4551
+ 3261 132
= 4553 1
= 445 1
+ 3248 117
+ 3261 117
= 4556 4557
= 8 117
imp 4559 89
all 4560
imp 4561 89
imp 4562 719
imp 126 4563
spec 210 5 1074
spec 4564 1 4565
= 388 229
imp 4567 89
all 4568
imp 4569 89
= 227 446
imp 4571 89
all 4572
imp 4573 89
+ 490 117
= 4575 445
+ 3248 132
= 4577 445
imp 4578 200
imp 4576 4579
imp 4574 4580
= 814 815
imp 4582 89
all 4583
imp 4584 89
+ 658 132
= 4586 482
* 446 1
+ 4588 228
= 4589 482
imp 4590 200
imp 4587 4591
imp 4585 4592
all 4593
= 1965 843
imp 4595 89
all 4596
imp 4597 89
+ 816 228
= 4599 603
* 815 1
+ 4601 17
= 4602 603
imp 4603 200
imp 4600 4604
imp 4598 4605
all 4606
all 4607
= 227 879
imp 4609 89
all 4610
imp 4611 89
+ 923 117
= 4613 806
* 843 1
+ 4615 17
= 4616 806
imp 4617 200
imp 4614 4618
imp 4612 4619
all 4620
all 4621
all 4622
all 1933
spec 247 228 1074
spec 4624 132 4625
spec 4623 17 4626
spec 4608 117 4627
spec 4594 1 4628
spec 4581 5 4629
mp 4570 4630 1074
mp 239 4631 1074
mp 236 4632 1074
mp 113 4566 4633
= 814 446
imp 4635 89
all 4636
imp 4637 89
= 4553 445
= 4556 445
imp 4640 4562
imp 4639 4641
imp 4638 4642
= 1965 815
imp 4644 89
all 4645
imp 4646 89
+ 658 228
= 4648 482
+ 4588 132
= 4650 482
imp 4651 200
imp 4649 4652
imp 4647 4653
all 4654
= 1978 843
imp 4656 89
all 4657
imp 4658 89
+ 816 445
= 4660 603
imp 4661 4604
imp 4659 4662
all 4663
all 4664
spec 4623 117 4626
spec 4665 17 4666
spec 4655 5 4667
spec 4643 1 4668
mp 233 4669 1074
mp 236 4670 1074
mp 239 4671 1074
mp 200 4634 4672
subst 1085 5 1 4673 1272
subst 1299 1 5 4674 1303
refl 4138
law 4676
subst 4558 5 1 4675 4677
= 1 4575
refl 238
law 4680
subst 4679 238 228 1074 4681
subst 4555 238 4138 4678 4682
subst 4554 228 4138 4683 1074
mp 4547 4552 4684
mp 1600 1074 4685
intro 4686
gen 4687
mp 4546 1074 4688
intro 4689
dne 4690
mp 37 1074 4691
intro 4692
gen 4693
mp 258 1074 4694
intro 4695
dne 4696
intro 4697
mp 271 1074 1074
intro 4699
intro 4700
mp 273 1074 4701
intro 4702
dne 4703
mp 271 4698 4704
intro 4705
mp 273 1074 4218
intro 4707
dne 4708
mp 266 4706 4709
intro 4710
mp 274 4711 1074
intro 4712
mp 259 1074 1074
intro 4714
intro 4715
mp 261 1074 4716
intro 4717
dne 4718
mp 259 4713 4719
intro 4720
mp 253 1074 1074
intro 4722
intro 4723
mp 261 1074 4724
intro 4725
dne 4726
mp 253 4721 4727
intro 4728
mp 262 4729 1074
intro 4730
intro 4731
gen 4732
gen 4733
gen 4734
gen 4735
mp 280 4544 4736
intro 4737
s 4553
+ 4739 1
= 4740 4553
imp 4741 89
all 4742
imp 4743 89
spec 177 235 1074
+ 4575 1
= 4746 4553
imp 4747 89
all 4748
imp 4749 89
= 4740 4575
imp 4751 89
all 4752
imp 4753 89
+ 3773 228
s 4755
+ 4756 1
* 446 17
+ 4758 132
= 4757 4759
imp 4760 89
all 4761
imp 4762 89
+ 4759 1
= 4764 5
imp 4765 89
all 4766
imp 4767 89
= 4757 5
imp 4769 89
all 4770
imp 4771 89
imp 4768 4772
imp 4763 4773
* 815 132
+ 4775 445
s 4776
+ 4777 1
= 4778 17
imp 4779 89
all 4780
imp 4781 89
= 4778 5
imp 4783 89
all 4784
imp 4785 89
imp 113 4786
imp 4782 4787
all 4788
s 235
spec 130 4790 1074
spec 4789 238 4791
spec 4774 235 4792
+ 3261 229
+ 4794 1
= 4795 4575
imp 4796 89
all 4797
imp 4798 89
= 4740 4794
imp 4800 89
all 4801
imp 4802 89
+ 3773 446
= 4757 4804
imp 4805 89
all 4806
imp 4807 89
+ 4804 1
= 4809 5
imp 4810 89
all 4811
imp 4812 89
imp 4813 4772
imp 4808 4814
spec 4789 4174 4791
spec 4815 238 4816
+ 3261 226
+ 4818 1
= 4819 4794
imp 4820 89
all 4821
imp 4822 89
= 4740 4818
imp 4824 89
all 4825
imp 4826 89
+ 3773 229
= 4757 4828
imp 4829 89
all 4830
imp 4831 89
+ 4828 1
= 4833 5
imp 4834 89
all 4835
imp 4836 89
imp 4837 4772
imp 4832 4838
+ 234 249
spec 4789 4840 4791
spec 4839 4174 4841
= 4790 4840
= 4739 1
imp 4844 4772
spec 115 4790 1074
spec 4845 4840 4846
= 1 4818
addS 234 117
law 4849
refl 4840
law 4851
subst 4848 4840 4790 4850 4852
mp 4843 4847 4853
mp 4827 4842 4854
+ 3261 1
= 4856 3261
imp 4857 89
all 4858
imp 4859 89
+ 3773 1
= 4861 3773
imp 4862 89
all 4863
imp 4864 89
+ 3773 5
= 4833 4866
imp 4867 89
all 4868
imp 4869 89
imp 1033 4870
imp 4865 4871
+ 4775 1
= 4873 4775
imp 4874 89
all 4875
imp 4876 89
+ 4775 17
+ 4878 1
+ 4775 5
= 4879 4880
imp 4881 89
all 4882
imp 4883 89
imp 113 4884
imp 4877 4885
all 4886
* 843 228
+ 4888 1
= 4889 117
imp 4890 89
all 4891
imp 4892 89
+ 4888 17
+ 4894 1
= 4895 140
imp 4896 89
all 4897
imp 4898 89
imp 113 4899
imp 4893 4900
all 4901
all 4902
spec 149 234 1074
spec 4903 234 4904
spec 4887 249 4905
spec 4872 226 4906
spec 97 234 1074
mp 4860 4907 4908
mp 233 4909 1074
mp 4823 4855 4910
mp 4803 4817 4911
+ 490 1
= 4913 4575
imp 4914 89
all 4915
imp 4916 89
= 4795 490
imp 4918 89
all 4919
imp 4920 89
= 4809 4758
imp 4922 89
all 4923
imp 4924 89
+ 4758 1
= 4926 5
imp 4927 89
all 4928
imp 4929 89
imp 4930 4813
imp 4925 4931
+ 4775 815
+ 4933 1
= 4934 17
imp 4935 89
all 4936
imp 4937 89
= 4934 5
imp 4939 89
all 4940
imp 4941 89
imp 113 4942
imp 4938 4943
all 4944
spec 130 4174 1074
spec 4945 237 4946
spec 4932 238 4947
* 229 164
+ 4949 1
= 4950 490
imp 4951 89
all 4952
imp 4953 89
= 4795 4949
imp 4955 89
all 4956
imp 4957 89
* 446 249
= 4809 4959
imp 4960 89
all 4961
imp 4962 89
+ 4959 1
= 4964 5
imp 4965 89
all 4966
imp 4967 89
imp 4968 4813
imp 4963 4969
spec 4945 4170 4946
spec 4970 237 4971
= 4174 4170
= 4794 1
imp 4974 4813
spec 115 4174 1074
spec 4975 4170 4976
= 1 4949
mulS 226 5
law 4979
refl 4170
law 4981
subst 4978 4170 4174 4980 4982
mp 4973 4977 4983
mp 4958 4972 4984
= 4964 658
imp 4986 89
all 4987
imp 4988 89
imp 2047 4989
imp 3772 4990
= 1978 815
imp 4992 89
all 4993
imp 4994 89
* 815 17
+ 4996 1
= 4997 816
imp 4998 89
all 4999
imp 5000 89
imp 113 5001
imp 4995 5002
all 5003
+ 843 1
= 5005 117
imp 5006 89
all 5007
imp 5008 89
* 843 17
+ 5010 1
= 5011 153
imp 5012 89
all 5013
imp 5014 89
imp 113 5015
imp 5009 5016
all 5017
all 5018
spec 162 226 1074
spec 5019 226 5020
spec 5004 6 5021
spec 4991 1 5022
mp 3768 5023 3807
mp 182 5024 1074
mp 4954 4985 5025
mp 4921 4948 5026
= 238 238
spec 4915 17 1074
mp 5028 5029 4681
intro 5030
mp 4917 5027 5031
mp 4799 4912 5032
mp 4754 4793 5033
= 238 235
= 4575 1
imp 5036 4768
spec 115 238 1074
spec 5037 235 5038
= 1 4553
refl 235
law 5041
subst 5040 235 228 1074 5042
subst 5036 228 235 5043 1074
mp 5035 5039 5044
mp 4750 5034 5045
mp 4744 4745 5046
intro 5047
imp 200 89
spec 224 1 1074
spec 223 5 5050
mp 5049 5051 1074
mp 182 5048 5052
intro 5053
dne 5054
intro 5055
intro 5056
intro 5057
gen 5058
gen 5059
gen 5060
gen 5061
gen 5062
gen 5063
mp 248 4738 5064
intro 5065
imp 1299 89
spec 206 1 1074
spec 205 5 5068
imp 126 89
imp 5070 4562
spec 202 5 1074
spec 5071 1 5072
mp 196 5073 1074
mp 200 5069 5074
imp 719 126
spec 115 5 1074
spec 5076 1 5077
subst 1299 1 5 1074 1303
mp 109 5078 5079
mp 113 1074 5080
intro 5081
mp 5067 5075 5082
intro 5083
gen 5084
gen 5085
mp 225 5066 5086
intro 5087
spec 92 5 1074
subst 644 5 1 1074 5089
intro 5090
gen 5091
gen 5092
mp 218 5088 5093
intro 5094
= 165 17
imp 5096 89
all 5097
imp 5098 89
spec 177 5 1074
= 388 17
imp 5101 89
all 5102
imp 5103 89
imp 113 2047
imp 5104 5105
spec 3614 1 3615
spec 5106 5 5107
imp 720 2047
imp 126 5109
spec 206 5 1074
spec 5110 1 5111
mp 113 5112 1074
mp 183 5113 1074
mp 182 5108 5114
mp 200 5115 1074
mp 5099 5100 5116
intro 5117
dne 5118
intro 5119
intro 5120
gen 5121
gen 5122
mp 211 5095 5123
intro 5124
mp 188 2096 1074
= 227 117
imp 5127 89
all 5128
imp 5129 89
spec 5128 1 1074
+ 226 5
= 5132 1
= 1 138
refl 140
law 5135
subst 5134 140 17 1074 5136
subst 1533 17 140 5137 1535
= 5132 133
subst 1085 5 189 1074 1272
+ 51 4548
+ 117 189
+ 132 6
= 1 5143
= 5143 1
+ 132 2764
= 5146 1
+ 51 2870
= 5148 416
spec 2721 1 2722
refl 2907
law 5151
subst 5149 118 4548 5150 5152
spec 2777 1 2783
subst 5147 2907 5141 5153 5154
= 5143 133
= 6 1
+ 1 51
spec 15 1 1074
spec 14 51 5159
= 1 2788
= 2788 1
s 1259
= 2796 189
add0 1
law 5165
refl 5163
law 5167
subst 5164 1259 1 5166 5168
addS 1 0
law 5170
subst 5162 5163 189 5169 5171
refl 5158
law 5173
subst 5161 5158 189 5172 5174
subst 5157 5158 416 5160 5175
refl 5142
law 5177
subst 5156 189 416 5176 5178
subst 5145 2906 5141 5155 5179
subst 5144 5142 5141 5180 5178
+ 2704 1
+ 2904 5
= 5183 1
+ 2904 1
= 5185 2776
+ 2764 1
+ 51 8
= 5187 5188
all 5189
spec 23 51 1074
spec 5190 117 5191
spec 5186 1 5192
subst 5184 2907 5141 5153 5193
= 5132 13
= 226 1
= 1 2718
= 2718 1
+ 117 0
s 5199
+ 132 0
s 5201
= 5202 189
add0 117
law 5204
refl 5200
law 5206
subst 5203 5199 117 5205 5207
addS 117 0
law 5209
subst 5198 5200 249 5208 5210
refl 2716
law 5212
subst 5197 2716 249 5211 5213
subst 5196 2716 2704 2723 5214
refl 388
law 5216
subst 5195 249 2704 5215 5217
subst 5133 5182 5141 5194 5218
subst 5133 5141 5142 5181 5219
subst 5139 189 5 5140 5220
subst 5133 140 17 5138 5221
mp 5101 5131 5222
intro 5223
mp 5130 1074 5224
intro 5225
gen 5226
mp 192 5126 5227
intro 5228
dne 5229
mp 5104 1074 5230
intro 5231
= 117 118
= 1 5199
refl 2518
law 5235
subst 5234 2518 17 2520 5236
subst 5233 0 1 2099 5237
subst 1653 25 5 1074 5238
mp 37 1074 5239
intro 5240
dne 5241
mp 5104 1074 5242
intro 5243
mp 188 5232 5244
intro 5245
dne 5246
mp 5104 1074 5247
intro 5248
gen 5249
mp 112 1074 5250
intro 5251
dne 5252
intro 5253
intro 5254
gen 5255
gen 5256
mp 207 5125 5257
intro 5258
imp 182 89
= 8 164
imp 5261 89
all 5262
imp 5263 89
imp 5260 5264
all 5265
imp 202 5266
all 5267
imp 102 89
= 8 0
imp 5270 89
all 5271
imp 5272 89
imp 5269 5273
all 5274
ind 202
mp 102 1074 1522
intro 5277
dne 5278
intro 5279
gen 5280
mp 5275 5276 5281
= 25 249
imp 5283 89
all 5284
imp 5285 89
= 8 226
imp 5287 89
all 5288
imp 5289 89
spec 171 1 1074
spec 170 17 5291
= 133 5
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5297 1897
spec 5298 1 1074
imp 5296 1849
spec 171 17 1074
spec 5300 1 5301
mp 126 5302 1074
subst 1826 189 5 5140 5303
mp 5104 1074 5304
intro 5305
mp 5070 5299 5306
mp 4562 5292 5307
subst 5290 189 5 5140 5308
mp 5286 1074 5309
intro 5310
gen 5311
mp 192 5126 5312
intro 5313
dne 5314
mp 5264 1074 5315
intro 5316
= 8 249
imp 5318 89
all 5319
imp 5320 89
spec 102 6 1074
subst 5321 0 1 2099 5322
mp 5264 1074 5323
intro 5324
mp 188 5317 5325
intro 5326
dne 5327
intro 5328
gen 5329
intro 5330
gen 5331
mp 5268 5282 5332
mp 203 5259 5333
intro 5334
= 189 0
imp 5336 89
= 6 189
imp 5338 89
all 5339
imp 5340 89
imp 5337 5341
imp 194 5342
all 5343
= 0 0
imp 5345 89
= 0 189
imp 5347 89
all 5348
imp 5349 89
imp 5346 5350
ind 194
mp 5345 1074 1574
intro 5353
dne 5354
intro 5355
mp 5351 5352 5356
= 189 189
spec 5339 1 1074
refl 189
law 5360
mp 5358 5359 5361
intro 5362
intro 5363
intro 5364
gen 5365
mp 5344 5357 5366
mp 195 5335 5367
intro 5368
mp 182 5108 1074
spec 115 1 1074
spec 114 5 5371
subst 1085 5 1 1074 1272
mp 1299 5372 5373
mp 200 5370 5374
mp 5099 5100 5375
intro 5376
intro 5377
gen 5378
gen 5379
mp 186 5369 5380
intro 5381
nz 1
law 5383
+ 5 189
= 5385 2795
+ 1 6
= 5387 1259
= 6 0
imp 5388 5389
+ 1 164
= 5391 13
= 164 5
imp 5392 5393
all 5394
spec 46 189 1074
spec 5395 0 5396
spec 5390 5 5397
+ 17 6
= 5399 1
+ 164 5
= 5401 1
= 1 2518
refl 2795
law 5404
subst 5403 2795 5 2800 5405
subst 5402 5 2795 5406 1074
+ 51 13
= 1 5401
+ 2766 5
= 5410 1
+ 51 18
= 5412 416
spec 2789 1 2790
refl 5188
law 5415
subst 5413 8 13 5414 5416
+ 2766 1
= 5418 2707
spec 5190 5 5191
spec 5419 1 5420
subst 5411 5188 5408 5417 5421
= 5401 13
refl 7
law 5424
subst 5423 6 2764 2810 5425
subst 5402 5187 5408 5422 5426
subst 5409 7 5408 5427 5425
+ 5 416
+ 17 2764
= 5430 1
spec 2708 1 2714
subst 5431 5188 5408 5417 5432
= 5399 25
refl 5385
law 5435
subst 5434 189 416 5176 5436
subst 5400 5429 5408 5433 5437
subst 5400 5408 7 5428 5438
subst 5400 7 2795 5407 5439
mp 5386 5398 5440
mp 5336 5384 5441
mp 89 1074 5442
intro 5443
gen 5444
mp 175 1074 5445
intro 5446
dne 5447
intro 5448
gen 5449
mp 178 5382 5450
intro 5451
spec 1886 1 1074
+ 249 5
= 5454 189
= 1 140
refl 25
law 5457
subst 5456 25 5 1074 5458
subst 1085 5 25 5459 1272
= 5454 1
+ 51 42
s 25
= 1 2693
= 2693 1
+ 42 51
= 2700 1
+ 1 2766
= 5429 5188
spec 34 1 1074
spec 33 51 5470
spec 5469 17 5471
+ 1 2792
= 2717 8
= 118 4548
spec 15 17 1074
spec 5475 51 5476
refl 5473
law 5478
subst 5474 2792 2766 5477 5479
+ 2696 1
= 5481 2710
spec 23 1 1074
spec 22 17 5483
spec 5482 51 5484
subst 5467 5473 5468 5480 5485
subst 5467 5468 5462 5472 5486
s 42
= 1 2700
+ 42 0
s 5490
= 2741 189
add0 42
law 5493
refl 5491
law 5495
subst 5492 5490 42 5494 5496
addS 42 0
law 5498
subst 5467 5491 5488 5497 5499
refl 5466
law 5501
subst 5489 5466 5488 5500 5502
= 2693 189
spec 5475 1 5476
refl 5463
law 5506
subst 5504 25 42 5505 5507
subst 5465 5488 5466 5503 5508
subst 5465 5466 5462 5487 5509
subst 5464 5463 5462 5510 5507
+ 2704 5
= 5512 1
= 2769 416
refl 2707
law 5515
subst 5514 25 42 5505 5516
= 5182 2907
spec 5190 17 5191
spec 5518 1 5519
subst 5513 2707 5462 5517 5520
= 5454 13
= 249 1
= 1 2716
= 2716 1
= 5200 189
refl 2797
law 5527
subst 5526 2518 17 2520 5528
addS 17 0
law 5530
subst 5525 2797 164 5529 5531
refl 2792
law 5533
subst 5524 2792 164 5532 5534
subst 5523 2792 2766 5477 5535
refl 165
law 5537
subst 5522 164 2766 5536 5538
subst 5461 5418 5462 5521 5539
subst 5461 5462 5463 5511 5540
subst 5455 25 5 5460 5541
mp 166 5453 5542
intro 5543
mp 1888 1074 5544
intro 5545
gen 5546
mp 112 1074 5547
intro 5548
dne 5549
intro 5550
gen 5551
gen 5552
mp 172 5452 5553
intro 5554
= 1622 151
imp 5556 89
all 5557
imp 5558 89
* 445 132
+ 5560 1
= 5561 1621
imp 5562 89
all 5563
imp 5564 89
+ 2851 2181
+ 1621 5566
= 5567 151
spec 5563 5566 1074
* 17 132
+ 5570 64
+ 5560 5571
= 5572 1249
+ 445 17
= 1 5574
refl 2307
law 5576
subst 5575 2307 132 1074 5577
subst 2013 132 2307 5578 2015
* 5574 5
+ 5570 5580
+ 5560 5581
* 5574 1
= 5582 5583
= 1 2870
refl 118
law 5586
subst 5585 118 17 1074 5587
subst 1533 17 118 5588 1535
= 5582 1
* 117 228
+ 2851 5591
+ 2072 5592
+ 64 5593
* 2307 118
* 5574 2870
= 1 5596
= 5596 1
+ 5 228
* 5599 4548
+ 17 445
+ 5 132
* 5601 5602
= 5603 1
+ 64 2851
+ 2072 5591
+ 5605 5606
+ 3074 5570
* 5 445
* 132 445
+ 5609 5610
+ 5608 5611
= 5612 1
+ 2851 5606
+ 64 5614
+ 5570 5611
+ 3074 5616
+ 3074 1
= 5617 5618
+ 5609 1
+ 5570 5620
+ 5570 1
+ 5609 5622
= 5621 5623
+ 5591 8
+ 5591 1
+ 5 5626
= 5625 5627
all 5628
spec 34 2851 1074
spec 5629 2072 5630
spec 5624 5591 5631
refl 5615
law 5633
subst 5619 5614 5593 5632 5634
+ 5608 1
+ 3074 5622
= 5636 5637
* 17 117
+ 5639 5
+ 5640 1
+ 5639 8
= 5641 5642
all 5643
spec 23 64 1074
spec 5644 2851 5645
spec 5638 5606 5646
subst 5613 5615 5594 5635 5647
* 5 4548
* 228 4548
+ 5649 5650
* 17 5602
* 445 5602
+ 5652 5653
= 5654 1
+ 5605 5650
+ 5608 5653
= 5657 5636
= 5653 1
+ 2224 1621
+ 1646 5560
= 5661 1
+ 2072 1621
+ 5609 5560
= 5664 5620
* 1 445
= 3013 5666
spec 66 228 1074
spec 5667 117 5668
refl 5663
law 5670
subst 5665 1621 5591 5669 5671
+ 1 5560
= 5661 5673
spec 5667 1 5668
refl 5660
law 5676
subst 5674 2224 2072 5675 5677
subst 5662 5663 5606 5672 5678
* 445 8
+ 1646 3013
= 5680 5681
* 482 8
* 482 1
+ 1674 5684
= 5683 5685
all 5686
spec 74 228 1074
spec 5687 1 5688
spec 5682 117 5689
subst 5659 5660 5606 5679 5690
refl 5656
law 5692
subst 5658 5650 5606 5691 5693
+ 1 5653
= 5654 5695
= 5652 1
+ 59 2851
+ 69 5570
+ 1 5570
= 5699 5700
= 70 1247
spec 66 5 1074
spec 5702 1 5703
refl 5698
law 5705
subst 5701 59 64 5704 5706
* 117 8
+ 153 557
= 5708 5709
all 5710
spec 74 5 1074
spec 5711 1 5712
spec 72 117 5713
subst 5697 5698 5605 5707 5714
refl 5651
law 5716
subst 5696 5649 5605 5715 5717
subst 5655 5656 5607 5694 5718
* 5601 1
+ 70 3013
= 5720 5721
* 140 1
+ 557 59
= 5723 5724
all 5725
spec 80 5 1074
spec 5726 228 5727
spec 5722 4548 5728
subst 5604 5651 5607 5719 5729
subst 5604 5607 5594 5648 5730
* 5599 118
* 5601 2870
= 5733 5720
refl 5732
law 5735
subst 5734 118 4548 5150 5736
* 1 2870
= 5596 5738
+ 1 445
= 1871 5740
spec 15 228 1074
spec 5741 5 5742
refl 5595
law 5744
subst 5739 2307 5599 5743 5745
subst 5598 5732 5600 5737 5746
subst 5598 5600 5594 5731 5747
subst 5597 5595 5594 5748 5745
+ 2072 2851
+ 64 5750
+ 5591 5751
+ 5609 5570
+ 3074 5753
+ 5610 5754
= 5755 1
+ 5591 5750
+ 64 5757
+ 5610 5753
+ 3074 5759
= 5760 5618
= 5759 1
+ 5591 2851
+ 2072 5763
+ 5610 5570
+ 5609 5765
= 5766 5620
+ 5610 1
+ 1 5610
= 5768 5769
spec 15 5591 1074
spec 5770 2851 5771
refl 5764
law 5773
subst 5767 5763 5592 5772 5774
+ 5610 5620
+ 5609 5768
= 5776 5777
* 228 482
+ 5779 8
+ 5779 1
+ 5 5781
= 5780 5782
all 5783
spec 34 5591 1074
spec 5784 2072 5785
spec 5778 2851 5786
subst 5762 5764 5593 5775 5787
refl 5758
law 5789
subst 5761 5757 5593 5788 5790
+ 5610 5618
+ 3074 5768
= 5792 5793
spec 5784 64 5785
spec 5794 5750 5795
subst 5756 5758 5594 5791 5796
* 2307 1
+ 2851 5798
+ 5591 5799
+ 5610 5581
= 5801 5768
= 5581 1
+ 64 2072
+ 2851 5804
+ 3074 5609
+ 5570 5806
= 5807 1
+ 2851 2072
+ 64 5809
+ 5570 5609
+ 3074 5811
= 5812 5618
= 5622 5700
spec 15 2851 1074
spec 5814 2072 5815
refl 5810
law 5817
subst 5813 5809 5750 5816 5818
+ 5570 5618
= 5820 5637
spec 5629 64 5630
spec 5821 2072 5822
subst 5808 5810 5751 5819 5823
= 5581 5622
= 5580 1
* 5599 1
* 5601 5
= 5828 1
+ 59 2224
+ 69 1646
= 5831 1
+ 64 2224
+ 3074 1646
= 5834 5618
refl 5833
law 5836
subst 5835 2224 2072 5675 5837
+ 1 1646
= 5831 5839
refl 5830
law 5841
subst 5840 59 64 5704 5842
subst 5832 5833 5804 5838 5843
spec 5722 1 5728
subst 5829 5830 5804 5844 5845
= 5580 64
refl 5798
law 5848
subst 5847 2307 5599 5743 5849
subst 5826 5827 5804 5846 5850
refl 5799
law 5852
subst 5825 5798 5804 5851 5853
subst 5803 5805 5751 5824 5854
refl 5800
law 5856
subst 5802 5799 5751 5855 5857
+ 1 5581
= 5582 5859
+ 1621 5799
refl 5861
law 5862
subst 5860 1621 5591 5669 5863
subst 5590 5800 5752 5858 5864
subst 5590 5752 5594 5797 5865
subst 5590 5594 5595 5749 5866
subst 5584 118 17 5589 5867
subst 5573 2307 132 5579 5868
mp 5568 5569 5869
intro 5870
mp 5565 1074 5871
intro 5872
gen 5873
mp 121 1074 5874
intro 5875
dne 5876
mp 5559 1074 5877
intro 5878
gen 5879
mp 136 1074 5880
intro 5881
dne 5882
intro 5883
intro 5884
gen 5885
gen 5886
gen 5887
gen 5888
mp 163 5555 5889
intro 5890
+ 2679 1
= 5892 138
imp 5893 89
all 5894
imp 5895 89
+ 612 1
= 5897 2679
imp 5898 89
all 5899
imp 5900 89
+ 2679 8
= 5902 138
spec 5899 8 1074
+ 612 18
= 5905 4548
+ 5574 1
= 5905 5907
= 5905 1
+ 5 2834
+ 1 5910
+ 2307 118
+ 5574 2870
= 1 5913
= 5913 1
+ 5599 4548
+ 5601 5602
= 5917 1
+ 1 2834
+ 5 5919
spec 2712 1 2713
spec 32 2834 5921
+ 228 4548
+ 5 5923
+ 445 5602
+ 17 5925
= 5926 25
= 5925 1
+ 1 2679
+ 5 612
= 5930 8
spec 5741 117 5742
refl 5929
law 5933
subst 5931 2679 2834 5932 5934
+ 445 8
+ 5 1871
= 5936 5937
+ 482 8
+ 5 3596
= 5939 5940
all 5941
spec 34 228 1074
spec 5942 1 5943
spec 5938 117 5944
subst 5928 5929 5919 5935 5945
refl 5924
law 5947
subst 5927 5923 5919 5946 5948
+ 5601 1
+ 17 1871
= 5950 5951
spec 2732 228 2733
spec 5952 4548 5953
subst 5918 5924 5920 5949 5954
subst 5918 5920 5911 5922 5955
+ 5599 118
+ 5601 2870
= 5958 5950
refl 5957
law 5960
subst 5959 118 4548 5150 5961
+ 1 2870
= 5913 5963
refl 5912
law 5965
subst 5964 2307 5599 5743 5966
subst 5915 5957 5916 5962 5967
subst 5915 5916 5911 5956 5968
subst 5914 5912 5911 5969 5966
+ 2834 13
+ 132 445
+ 5 17
+ 5972 5973
= 5974 1
+ 1 5599
+ 117 5976
+ 5 5601
+ 132 5978
= 5979 1
+ 117 5599
+ 1 5981
+ 132 5601
+ 5 5983
= 5984 8
+ 132 25
= 5986 2728
spec 2781 5 2782
spec 5987 228 5988
refl 5982
law 5990
subst 5985 5981 5910 5989 5991
spec 2781 1 2782
spec 2911 5599 5993
subst 5980 5982 5911 5992 5994
+ 228 13
+ 117 5996
+ 445 5973
+ 132 5998
= 5999 133
= 5998 1
+ 1 2307
+ 5 5574
= 6003 8
refl 6002
law 6005
subst 6004 2307 5599 5743 6006
spec 5938 5 5944
subst 6001 6002 5976 6007 6008
refl 5997
law 6010
subst 6000 5996 5976 6009 6011
+ 5972 1
+ 132 1871
= 6013 6014
+ 2307 1
= 6016 2778
all 6017
spec 23 117 1074
spec 6018 228 6019
spec 6015 13 6020
subst 5975 5997 5977 6012 6021
subst 5975 5977 5911 5995 6022
+ 2834 8
+ 5972 18
= 6025 6013
refl 6024
law 6027
subst 6026 8 13 5414 6028
+ 1 18
= 5905 6030
refl 5902
law 6032
subst 6031 2679 2834 5932 6033
subst 5909 6024 5971 6029 6034
subst 5909 5971 5911 6023 6035
subst 5909 5911 5912 5970 6036
subst 5908 118 17 5589 6037
subst 5906 2307 132 5579 6038
mp 5903 5904 6039
intro 6040
mp 5901 1074 6041
intro 6042
gen 6043
mp 121 1074 6044
intro 6045
dne 6046
mp 5896 1074 6047
intro 6048
gen 6049
mp 136 1074 6050
intro 6051
dne 6052
intro 6053
intro 6054
gen 6055
gen 6056
gen 6057
gen 6058
mp 150 5891 6059
intro 6060
= 133 17
imp 6062 89
all 6063
imp 6064 89
= 2909 17
spec 1868 8 1074
+ 228 18
= 6068 1
= 6068 13
= 1 132
+ 228 17
= 1 6072
refl 2870
law 6074
subst 6073 2870 117 1074 6075
refl 117
law 6077
subst 6071 117 2870 6076 6078
+ 1 5602
+ 6072 5
= 1 6081
= 6081 1
+ 5602 1
+ 17 228
+ 6085 5
= 6086 1
+ 5 2000
spec 32 132 5921
+ 17 2307
= 6090 25
spec 2919 1 2920
refl 2910
law 6093
subst 6091 133 2000 6092 6094
+ 6085 1
+ 17 1866
= 6096 6097
spec 2732 132 2733
spec 6098 1 6099
subst 6087 2910 6088 6095 6100
subst 6087 6088 6080 6089 6101
= 6081 13
spec 2919 5 2920
refl 2928
law 6105
subst 6103 2870 5602 6104 6106
subst 6083 6084 6080 6102 6107
subst 6082 2928 6080 6108 6106
+ 132 13
+ 228 5973
= 6111 1
+ 5 6072
= 6113 8
refl 5963
law 6115
subst 6114 2870 5602 6104 6116
all 5938
spec 34 132 1074
spec 6118 1 6119
spec 2780 5 6120
subst 6112 5963 6080 6117 6121
= 6068 1866
refl 2909
law 6124
subst 6123 8 13 5414 6125
subst 6069 6110 6080 6122 6126
subst 6069 6080 2928 6109 6127
subst 6070 2870 117 6079 6128
subst 6069 118 17 5589 6129
mp 6066 6067 6130
intro 6131
mp 1870 1074 6132
intro 6133
gen 6134
mp 121 1074 6135
intro 6136
dne 6137
mp 6065 1074 6138
intro 6139
gen 6140
mp 121 1074 6141
intro 6142
dne 6143
intro 6144
intro 6145
gen 6146
gen 6147
gen 6148
mp 131 6061 6149
intro 6150
= 2795 1
spec 111 0 1074
= 2518 1
subst 6154 5 1 1074 2800
mp 6152 6153 6155
intro 6156
intro 6157
gen 6158
gen 6159
mp 116 6151 6160
intro 6161
= 5158 189
spec 105 51 1074
= 1 6
subst 6165 189 416 5176 5361
subst 5162 416 189 6166 5160
mp 6163 6164 6167
intro 6168
gen 6169
mp 108 6162 6170
intro 6171
spec 100 1 1074
spec 3 1 1074
mp 3 6173 6174
intro 6175
gen 6176
mp 103 6172 6177
intro 6178
= 1259 1
spec 95 0 1074
mp 6180 6181 5166
intro 6182
gen 6183
mp 98 6179 6184
intro 6185
spec 90 51 1074
mp 53 6187 2987
intro 6188
gen 6189
mp 93 6186 6190
intro 6191
* 69 189
* 5 189
* 17 6194
= 6193 6195
imp 84 6196
all 6197
* 59 0
* 1 0
* 5 6200
= 6199 6201
ind 84
* 69 0
= 6204 1
* 5 0
* 17 0
= 6207 70
= 1 6206
mul0 1
law 6210
refl 6200
law 6212
subst 6209 6200 0 6211 6213
refl 6206
law 6215
subst 6208 0 6200 6214 6216
= 1 6207
mul0 5
law 6219
subst 6218 6206 0 6220 6216
subst 1506 6206 6201 6217 6221
mul0 59
law 6223
subst 6205 0 6201 6222 6224
mp 6202 6203 6225
* 742 6
= 6227 1
+ 82 69
* 742 5
+ 6230 742
= 6231 1
+ 83 69
* 117 69
+ 6234 742
= 6235 1
+ 59 5
* 17 6237
+ 69 17
* 117 6239
= 6240 557
* 17 6
= 1 6242
mulS 5 1
law 6244
refl 6194
law 6246
subst 6243 6194 6237 6245 6247
refl 6238
law 6249
subst 6241 6237 6194 6248 6250
= 1 6240
* 117 778
+ 6234 557
= 6253 6254
* 132 8
+ 712 2181
= 6256 6257
all 6258
spec 74 17 1074
spec 6259 59 6260
spec 6255 5 6261
subst 6252 6238 6233 6262 6250
subst 6236 6238 6195 6251 6263
+ 1 742
= 6231 6265
refl 6229
law 6267
subst 6266 82 83 1074 6268
subst 6232 6233 6195 6264 6269
mulS 69 1
law 6271
subst 6228 6229 6195 6270 6272
intro 6273
gen 6274
mp 6198 6226 6275
gen 6276
gen 6277
mp 87 6192 6278
intro 6279
+ 117 17
* 6281 5
= 6282 1
* 1 18
* 5 6281
= 6285 1
+ 1247 64
+ 2851 3074
= 6288 1
+ 70 64
+ 153 3074
= 6291 756
spec 66 1 1074
spec 65 5 6293
refl 6290
law 6295
subst 6292 64 59 6294 6296
+ 1 3074
= 6288 6298
spec 65 17 6293
refl 6287
law 6301
subst 6299 1247 70 6300 6302
subst 6289 6290 77 6297 6303
spec 2978 5 2980
subst 6286 6287 77 6304 6305
* 6281 1
* 1 6281
= 6307 6308
spec 66 18 1074
spec 6309 1 6310
subst 6283 6284 77 6306 6311
gen 6312
gen 6313
gen 6314
mp 81 6280 6315
intro 6316
* 17 5385
* 17 189
+ 69 6319
= 6318 6320
imp 72 6321
all 6322
* 5 1259
+ 59 6206
= 6324 6325
ind 72
* 17 2795
= 6328 1
= 69 1
+ 59 0
+ 69 0
= 6332 778
refl 6331
law 6334
subst 6333 0 6206 6221 6335
= 1 6332
add0 59
law 6338
subst 6337 6331 59 6339 6335
subst 6330 6331 6325 6336 6340
= 6328 70
refl 6324
law 6343
subst 6342 1259 1 5166 6344
subst 6329 59 6325 6341 6345
mp 6326 6327 6346
* 117 5399
= 6348 1
* 17 9
s 18
* 117 6351
= 6352 1
+ 68 17
* 117 18
+ 6355 117
= 6356 1
+ 71 17
+ 742 153
+ 6359 117
= 6360 1
+ 70 17
+ 69 6362
+ 153 117
+ 742 6364
= 6365 743
* 117 6
= 1 6367
mulS 17 1
law 6369
refl 6319
law 6371
subst 6368 6319 6362 6370 6372
refl 6363
law 6374
subst 6366 6362 6319 6373 6375
+ 6359 1
+ 742 756
= 6377 6378
+ 1606 1
+ 702 8
= 6380 6381
all 6382
spec 23 69 1074
spec 6383 70 6384
spec 6379 17 6385
subst 6361 6363 6320 6376 6386
= 6356 4548
refl 6354
law 6389
subst 6388 68 71 1074 6390
subst 6357 6358 6320 6387 6391
mulS 17 8
law 6393
subst 6353 6354 6320 6392 6394
= 6348 557
addS 5 1
law 6397
refl 6318
law 6399
subst 6396 5385 9 6398 6400
subst 6349 6350 6320 6395 6401
intro 6402
gen 6403
mp 6323 6347 6404
gen 6405
gen 6406
mp 75 6317 6407
intro 6408
= 6194 3886
imp 65 6410
all 6411
= 6200 48
ind 65
= 6206 1
* 0 5
= 1 6416
spec 49 1 1074
refl 48
law 6419
subst 6417 48 0 6418 6420
subst 6415 0 48 6421 6211
mp 6413 6414 6422
= 6242 1
= 6239 1
+ 64 5
* 6 17
= 1 6427
spec 62 1 1074
spec 61 5 6429
refl 3886
law 6431
subst 6428 3886 6426 6430 6432
= 6239 42
refl 6237
law 6435
subst 6434 59 64 1074 6436
subst 6425 6426 3886 6433 6437
subst 6424 6237 3886 6438 6245
intro 6439
gen 6440
mp 6412 6423 6441
gen 6442
mp 67 6409 6443
intro 6444
* 6 189
+ 6194 189
= 6446 6447
imp 61 6448
all 6449
+ 6200 0
= 4044 6451
ind 61
= 4048 1
+ 6206 0
= 1 6455
add0 6200
law 6457
refl 6451
law 6459
subst 6456 6451 6200 6458 6460
subst 1506 6200 6451 6461 6214
subst 6454 0 6451 6462 4052
mp 6452 6453 6463
* 164 6
= 6465 1
+ 365 164
= 6467 1
+ 60 6
+ 69 5
+ 6470 164
= 6471 1
+ 60 5
s 6473
+ 6470 17
s 6475
= 6476 1
+ 6237 1
s 6478
+ 6239 5
s 6480
= 6481 1
+ 6237 189
+ 6239 6
= 6484 5387
refl 6483
law 6486
subst 6485 6237 6194 6248 6487
= 1 6484
addS 6237 1
law 6490
subst 6489 6483 6479 6491 6487
subst 6482 6483 6447 6488 6492
= 6476 189
+ 6470 1
+ 778 5
= 6495 6496
+ 742 5
+ 6498 1
+ 743 5
= 6499 6500
all 6501
spec 29 59 1074
spec 6502 1 6503
spec 6497 5 6504
refl 6474
law 6506
subst 6494 6473 6478 6505 6507
subst 6477 6479 6447 6493 6508
addS 60 5
law 6510
subst 6472 6474 6447 6509 6511
= 6467 5391
subst 6513 58 60 1074 4189
subst 6468 6469 6447 6512 6514
mulS 6 1
law 6516
subst 6466 4187 6447 6515 6517
intro 6518
gen 6519
mp 6450 6464 6520
gen 6521
mp 63 6445 6522
intro 6523
* 51 189
= 6525 189
imp 56 6526
all 6527
* 51 0
= 6529 0
ind 56
mul0 51
law 6532
mp 6530 6531 6533
* 51 6
= 6535 1
+ 55 51
+ 346 51
= 6538 1
+ 55 0
s 6540
+ 346 0
s 6542
= 6543 1
s 55
= 347 189
refl 6545
law 6547
subst 6546 55 1 1074 6548
= 6543 189
add0 55
law 6551
refl 6541
law 6553
subst 6550 6540 55 6552 6554
subst 6544 6545 189 6549 6555
addS 55 0
law 6557
subst 6539 6541 189 6556 6558
mulS 51 1
law 6560
subst 6536 6537 189 6559 6561
intro 6562
gen 6563
mp 6528 6534 6564
mp 57 6524 6565
intro 6566
= 2969 1
+ 6200 1
+ 6206 5
= 6570 1
= 6570 13
refl 6569
law 6573
subst 6572 6200 0 6211 6574
subst 6571 2 1 6174 6575
mulS 1 0
law 6577
subst 6568 6569 1 6576 6578
gen 6579
mp 54 6567 6580
intro 6581
* 0 189
= 6583 0
imp 49 6584
all 6585
* 0 0
= 6587 0
ind 49
mul0 0
law 6590
mp 6588 6589 6591
* 0 6
= 6593 1
+ 48 0
+ 6416 0
= 6596 1
add0 48
law 6598
subst 6597 48 0 1074 6599
mulS 0 1
law 6601
subst 6594 6595 0 6600 6602
intro 6603
gen 6604
mp 6586 6592 6605
mp 50 6582 6606
intro 6607
= 118 25
imp 6609 1600
= 133 8
= 132 5
imp 6611 6612
all 6613
spec 40 17 1074
spec 6614 5 6615
spec 6610 1 6616
= 140 1
= 2696 1
spec 14 5 5159
subst 6619 13 8 6620 1074
subst 6618 42 8 6621 5505
mp 36 6617 6622
intro 6623
gen 6624
gen 6625
gen 6626
mp 47 6608 6627
intro 6628
+ 17 189
= 6630 5385
imp 6631 37
imp 38 6632
all 6633
= 2795 1259
imp 6635 109
ind 38
subst 6154 1259 1 5166 1074
subst 719 2795 1 6638 5406
intro 6639
mp 6636 6637 6640
= 5463 9
inj 25 8
law 6643
= 2692 1
subst 6645 5385 9 6398 1074
= 1 2692
addS 17 1
law 6648
refl 6630
law 6650
subst 6647 6630 5463 6649 6651
subst 5465 6630 9 6646 6652
mp 6642 6644 6653
mp 36 1074 6654
intro 6655
intro 6656
gen 6657
mp 6634 6641 6658
gen 6659
gen 6660
mp 41 6629 6661
intro 6662
+ 117 18
= 6664 1
+ 6281 5
= 6666 1
+ 5973 1
+ 17 117
+ 6669 1
+ 17 118
= 6670 6671
spec 2732 17 2733
spec 6672 1 6673
= 6666 13
spec 5475 5 5476
refl 19
law 6677
subst 6675 18 5973 6676 6678
subst 6667 6668 31 6674 6679
= 1 6666
+ 6281 1
+ 117 25
= 6682 6683
spec 2930 5 2931
spec 6684 1 6685
subst 6681 19 20 6686 6678
subst 6665 19 31 6680 6687
gen 6688
gen 6689
gen 6690
mp 35 6663 6691
intro 6692
+ 17 13
+ 140 17
= 1 6695
spec 2930 1 2931
spec 2731 5 6697
refl 26
law 6699
subst 6696 26 6694 6698 6700
= 6664 118
refl 20
law 6703
subst 6702 8 13 5414 6704
subst 6665 6694 26 6701 6705
subst 6667 20 26 6706 6686
gen 6707
gen 6708
gen 6709
mp 30 6693 6710
intro 6711
+ 18 189
+ 17 5385
= 6713 6714
imp 21 6715
all 6716
+ 8 0
+ 5 1259
= 6718 6719
ind 21
+ 18 0
= 6722 1
= 18 25
= 1 2795
refl 1259
law 6726
subst 6725 1259 1 5166 6727
refl 8
law 6729
subst 6724 1 1259 6728 6730
add0 8
law 6732
subst 6723 8 6719 6731 6733
mp 6720 6721 6734
+ 6281 6
= 6736 1
s 19
s 6666
= 6739 1
s 20
s 6664
= 6742 1
+ 17 9
+ 117 6351
= 6745 118
= 1 5399
subst 6747 5385 9 6398 5436
refl 6744
law 6749
subst 6746 9 5385 6748 6750
= 1 6745
addS 17 8
law 6753
subst 6752 6744 6741 6754 6750
subst 6743 6744 6714 6751 6755
= 6739 189
refl 6738
law 6758
subst 6757 19 20 1074 6759
subst 6740 6741 6714 6756 6760
addS 18 1
law 6762
subst 6737 6738 6714 6761 6763
intro 6764
gen 6765
mp 6717 6735 6766
gen 6767
gen 6768
mp 24 6712 6769
intro 6770
+ 189 5
= 5385 6772
imp 14 6773
all 6774
= 1259 2
ind 14
+ 0 5
= 1 6778
refl 2
law 6780
subst 6779 2 1 6174 6781
subst 6152 1 2 6782 5166
mp 6776 6777 6783
= 6351 1
s 13
+ 6 17
= 1 6787
spec 11 1 1074
spec 10 5 6789
refl 6772
law 6791
subst 6788 6772 6786 6790 6792
= 6351 189
refl 9
law 6795
subst 6794 8 13 1074 6796
subst 6785 6786 6772 6793 6797
subst 5400 9 6772 6798 6398
intro 6799
gen 6800
mp 6775 6784 6801
gen 6802
mp 16 6771 6803
intro 6804
+ 6 189
s 5385
= 6806 6807
imp 10 6808
all 6809
+ 189 0
= 6811 5163
ind 10
+ 6 0
= 6814 1
subst 5338 1 1259 6728 5361
add0 189
law 6817
subst 6815 189 5163 6816 6818
mp 6812 6813 6819
+ 164 6
= 6821 1
s 7
s 5401
= 6824 1
s 9
s 6351
= 6827 189
refl 6826
law 6829
subst 6828 9 5385 6748 6830
= 6824 189
refl 6823
law 6833
subst 6832 7 9 1074 6834
subst 6825 6826 6807 6831 6835
addS 6 1
law 6837
subst 6822 6823 6807 6836 6838
intro 6839
gen 6840
mp 6810 6820 6841
gen 6842
mp 12 6805 6843
intro 6844
+ 0 189
= 6846 189
imp 3 6847
all 6848
+ 0 0
= 6850 0
ind 3
add0 0
law 6853
mp 6851 6852 6854
+ 0 6
= 6856 1
s 2
s 6778
= 6859 189
refl 6858
law 6861
subst 6860 2 1 1074 6862
addS 0 1
law 6864
subst 6857 6858 189 6863 6865
intro 6866
gen 6867
mp 6849 6855 6868
mp 4 6845 6869"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((n3 * n4) = n2)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (((n3 * n4) + n5) = n2))))) → ((n3 * n4) = n2)))))))))) :=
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
