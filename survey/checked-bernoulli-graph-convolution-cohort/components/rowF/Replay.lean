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
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n9
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n10
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n7
* 1 30
s 31
= 12 32
imp 33 6
all 34
imp 35 6
v n8
* 2 32
+ 38 10
= 37 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 36 44
imp 45 6
imp 29 46
imp 9 47
all 48
all 49
+ 0 2
v n3
= 51 52
imp 53 6
all 54
imp 55 6
z
s 57
+ 58 2
* 58 10
s 60
= 59 61
imp 62 6
all 63
imp 64 6
* 2 61
+ 66 57
= 0 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
s 52
+ 75 2
v n4
s 77
* 78 10
s 79
= 76 80
imp 81 6
all 82
imp 83 6
* 2 80
+ 85 52
= 0 86
imp 87 6
all 88
imp 89 6
imp 90 6
imp 84 91
imp 92 6
= 12 4
imp 94 6
all 95
imp 96 6
* 75 77
s 98
= 3 99
imp 100 6
all 101
imp 102 6
* 2 99
+ 104 0
= 4 105
imp 106 6
all 107
imp 108 6
imp 109 6
imp 103 110
imp 111 6
s 4
v n14
* 113 114
s 115
= 3 116
imp 117 6
all 118
imp 119 6
v n15
* 2 116
+ 122 0
= 121 123
imp 124 6
all 125
imp 126 6
imp 127 6
imp 120 128
imp 129 6
s 58
+ 131 2
= 132 61
imp 133 6
all 134
imp 135 6
+ 66 58
= 0 137
imp 138 6
all 139
imp 140 6
imp 141 6
imp 136 142
imp 143 6
v n19
= 3 145
imp 146 6
all 147
imp 148 6
* 1 52
s 150
= 12 151
imp 152 6
all 153
imp 154 6
* 2 151
+ 156 10
= 77 157
imp 158 6
all 159
imp 160 6
imp 161 6
imp 155 162
imp 163 6
* 1 10
s 165
+ 166 2
s 1
* 168 52
s 169
= 167 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 165
= 77 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 164 183
imp 149 184
all 185
all 186
v n6
s 188
+ 189 2
v n17
s 191
* 192 10
s 193
= 190 194
imp 195 6
all 196
imp 197 6
* 2 194
+ 199 188
= 0 200
imp 201 6
all 202
imp 203 6
imp 204 6
imp 198 205
imp 206 6
imp 207 6
imp 187 208
imp 209 6
imp 210 6
imp 144 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
v n13
s 220
= 3 221
imp 222 6
all 223
imp 224 6
imp 225 184
all 226
all 227
+ 113 2
v n11
s 230
s 231
* 232 10
s 233
= 229 234
imp 235 6
all 236
imp 237 6
* 2 234
+ 239 4
= 0 240
imp 241 6
all 242
imp 243 6
imp 244 6
imp 238 245
imp 246 6
imp 247 6
imp 228 248
imp 249 6
imp 250 6
imp 144 251
imp 252 6
imp 253 6
all 254
imp 255 6
imp 256 6
all 257
imp 258 6
= 0 57
= 10 57
imp 260 261
= 59 52
imp 263 6
all 264
imp 265 6
= 12 77
imp 267 6
all 268
imp 269 6
* 52 0
+ 271 2
= 272 77
imp 273 6
imp 270 274
imp 275 6
imp 276 6
all 277
imp 278 6
imp 266 279
imp 280 6
imp 262 281
imp 282 6
s 121
s 284
+ 285 2
= 286 13
imp 287 6
all 288
imp 289 6
= 2 57
imp 290 291
+ 13 2
= 293 284
imp 294 6
all 295
imp 296 6
v n12
+ 298 52
v n18
s 300
= 299 301
v n23
s 303
= 3 304
imp 305 6
all 306
imp 307 6
imp 308 184
all 309
all 310
v n21
s 312
s 313
* 314 10
s 315
= 229 316
imp 317 6
all 318
imp 319 6
* 2 316
+ 321 4
= 0 322
imp 323 6
all 324
imp 325 6
imp 326 6
imp 320 327
imp 328 6
imp 329 6
imp 311 330
imp 331 6
imp 332 6
imp 144 333
imp 334 6
imp 335 6
all 336
imp 337 6
imp 338 6
all 339
imp 340 6
= 3 191
imp 342 6
all 343
imp 344 6
imp 345 184
all 346
all 347
+ 78 2
* 284 10
s 350
= 349 351
imp 352 6
all 353
imp 354 6
* 2 351
+ 356 77
= 0 357
imp 358 6
all 359
imp 360 6
imp 361 6
imp 355 362
imp 363 6
imp 364 6
imp 348 365
imp 366 6
imp 367 6
imp 144 368
imp 369 6
imp 370 6
all 371
imp 372 6
imp 373 6
all 374
imp 375 6
= 3 37
imp 377 6
all 378
imp 379 6
imp 380 184
all 381
all 382
* 189 10
s 384
= 76 385
imp 386 6
all 387
imp 388 6
* 2 385
+ 390 52
= 0 391
imp 392 6
all 393
imp 394 6
imp 395 6
imp 389 396
imp 397 6
imp 398 6
imp 383 399
imp 400 6
imp 401 6
imp 144 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
* 10 2
* 411 77
= 412 0
imp 413 6
imp 410 414
imp 415 6
imp 416 6
imp 376 417
imp 418 6
imp 419 6
imp 341 420
imp 421 6
imp 422 6
imp 302 423
imp 424 6
imp 425 6
all 426
imp 427 6
imp 428 6
all 429
imp 430 6
imp 431 6
all 432
imp 433 6
imp 434 6
all 435
imp 436 6
imp 297 437
imp 438 6
imp 292 439
imp 440 6
= 77 411
imp 442 6
imp 441 443
imp 444 6
imp 445 6
imp 283 446
imp 447 6
imp 448 6
imp 259 449
imp 450 6
imp 451 6
imp 219 452
imp 453 6
imp 454 6
all 455
imp 456 6
imp 457 6
all 458
imp 459 6
imp 460 6
all 461
imp 462 6
imp 463 6
all 464
imp 465 6
* 2 10
= 0 467
imp 468 6
imp 466 469
imp 470 6
imp 471 6
imp 130 472
imp 473 6
imp 474 6
all 475
imp 476 6
imp 477 6
all 478
imp 479 6
+ 0 10
s 481
+ 482 2
s 75
* 484 77
s 485
= 483 486
imp 487 6
all 488
imp 489 6
* 2 486
+ 491 481
= 4 492
imp 493 6
all 494
imp 495 6
imp 496 6
imp 490 497
imp 498 6
imp 499 6
imp 480 500
imp 501 6
imp 502 6
imp 112 503
imp 504 6
imp 505 6
all 506
imp 507 6
imp 508 6
all 509
imp 510 6
imp 97 511
all 512
imp 513 6
imp 93 514
imp 515 6
imp 516 6
imp 74 517
imp 518 6
imp 519 6
all 520
imp 521 6
imp 522 6
all 523
imp 524 6
* 113 298
s 526
= 3 527
imp 528 6
all 529
imp 530 6
* 2 527
+ 532 0
= 220 533
imp 534 6
all 535
imp 536 6
imp 537 6
imp 531 538
imp 539 6
imp 540 472
imp 541 6
imp 542 6
all 543
imp 544 6
imp 545 6
all 546
imp 547 6
imp 548 500
imp 549 6
imp 550 6
imp 112 551
imp 552 6
imp 553 6
all 554
imp 555 6
imp 556 6
all 557
imp 558 6
imp 97 559
all 560
imp 561 6
imp 93 562
imp 563 6
imp 564 6
imp 74 565
imp 566 6
imp 567 6
all 568
imp 569 6
imp 570 6
all 571
imp 572 6
imp 525 573
imp 56 574
imp 50 575
all 576
all 577
all 578
all 579
all 580
all 581
all 582
all 583
= 3 188
imp 585 6
all 586
imp 587 6
* 1 220
s 589
= 12 590
imp 591 6
all 592
imp 593 6
* 2 590
+ 595 10
= 114 596
imp 597 6
all 598
imp 599 6
imp 600 6
imp 594 601
imp 602 6
imp 603 29
imp 588 604
all 605
all 606
* 1 230
s 608
= 12 609
imp 610 6
all 611
imp 612 6
* 2 609
+ 614 10
= 298 615
imp 616 6
all 617
imp 618 6
imp 619 6
imp 613 620
imp 621 6
imp 622 46
imp 588 623
all 624
all 625
+ 52 2
= 627 77
imp 628 6
all 629
imp 630 6
= 411 57
s 20
= 3 633
imp 634 6
all 635
imp 636 6
imp 637 184
all 638
all 639
s 37
s 641
* 642 10
s 643
= 229 644
imp 645 6
all 646
imp 647 6
* 2 644
+ 649 4
= 0 650
imp 651 6
all 652
imp 653 6
imp 654 6
imp 648 655
imp 656 6
imp 657 6
imp 640 658
imp 659 6
imp 660 6
imp 144 661
imp 662 6
imp 663 6
all 664
imp 665 6
imp 666 6
all 667
imp 668 6
* 641 10
s 670
= 349 671
imp 672 6
all 673
imp 674 6
* 2 671
+ 676 77
= 0 677
imp 678 6
all 679
imp 680 6
imp 681 6
imp 675 682
imp 683 6
= 12 13
imp 685 6
all 686
imp 687 6
* 113 312
s 689
= 3 690
imp 691 6
all 692
imp 693 6
v n22
* 2 690
+ 696 0
= 695 697
imp 698 6
all 699
imp 700 6
imp 701 6
imp 694 702
imp 703 6
= 3 312
imp 705 6
all 706
imp 707 6
imp 708 184
all 709
all 710
s 145
* 712 10
s 713
= 190 714
imp 715 6
all 716
imp 717 6
* 2 714
+ 719 188
= 0 720
imp 721 6
all 722
imp 723 6
imp 724 6
imp 718 725
imp 726 6
imp 727 6
imp 711 728
imp 729 6
imp 730 6
imp 144 731
imp 732 6
imp 733 6
all 734
imp 735 6
imp 736 6
all 737
imp 738 6
s 192
+ 740 2
= 741 13
imp 742 6
all 743
imp 744 6
imp 745 291
= 293 192
imp 747 6
all 748
imp 749 6
v n20
s 751
= 299 752
v n25
s 754
= 3 755
imp 756 6
all 757
imp 758 6
imp 759 184
all 760
all 761
s 304
* 763 10
s 764
= 229 765
imp 766 6
all 767
imp 768 6
* 2 765
+ 770 4
= 0 771
imp 772 6
all 773
imp 774 6
imp 775 6
imp 769 776
imp 777 6
imp 778 6
imp 762 779
imp 780 6
imp 781 6
imp 144 782
imp 783 6
imp 784 6
all 785
imp 786 6
imp 787 6
all 788
imp 789 6
imp 790 420
imp 791 6
imp 792 6
imp 753 793
imp 794 6
imp 795 6
all 796
imp 797 6
imp 798 6
all 799
imp 800 6
imp 801 6
all 802
imp 803 6
imp 804 6
all 805
imp 806 6
imp 750 807
imp 808 6
imp 746 809
imp 810 6
imp 811 443
imp 812 6
imp 813 6
imp 283 814
imp 815 6
imp 816 6
imp 259 817
imp 818 6
imp 819 6
imp 739 820
imp 821 6
imp 822 6
all 823
imp 824 6
imp 825 6
all 826
imp 827 6
imp 828 6
all 829
imp 830 6
imp 831 6
all 832
imp 833 6
imp 834 469
imp 835 6
imp 836 6
imp 704 837
imp 838 6
imp 839 6
all 840
imp 841 6
imp 842 6
all 843
imp 844 6
imp 845 500
imp 846 6
imp 847 6
imp 112 848
imp 849 6
imp 850 6
all 851
imp 852 6
imp 853 6
all 854
imp 855 6
imp 688 856
all 857
imp 858 6
imp 684 859
imp 860 6
imp 861 6
imp 74 862
imp 863 6
imp 864 6
all 865
imp 866 6
imp 867 6
all 868
imp 869 6
= 76 671
imp 871 6
all 872
imp 873 6
+ 676 52
= 0 875
imp 876 6
all 877
imp 878 6
imp 879 6
imp 874 880
imp 881 6
* 113 145
s 883
= 3 884
imp 885 6
all 886
imp 887 6
* 2 884
+ 889 0
= 751 890
imp 891 6
all 892
imp 893 6
imp 894 6
imp 888 895
imp 896 6
imp 897 837
imp 898 6
imp 899 6
all 900
imp 901 6
imp 902 6
all 903
imp 904 6
imp 905 500
imp 906 6
imp 907 6
imp 112 908
imp 909 6
imp 910 6
all 911
imp 912 6
imp 913 6
all 914
imp 915 6
imp 688 916
all 917
imp 918 6
imp 882 919
imp 920 6
imp 921 6
imp 74 922
imp 923 6
imp 924 6
all 925
imp 926 6
imp 927 6
all 928
imp 929 6
+ 77 10
+ 52 51
= 931 932
imp 933 6
imp 930 934
imp 935 6
imp 936 6
imp 870 937
imp 938 6
imp 939 6
imp 669 940
imp 941 6
imp 942 6
all 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 951 6
imp 632 952
imp 953 6
* 113 191
s 955
= 3 956
imp 957 6
all 958
imp 959 6
* 2 956
+ 961 0
= 300 962
imp 963 6
all 964
imp 965 6
imp 966 6
imp 960 967
imp 968 6
imp 969 837
imp 970 6
imp 971 6
all 972
imp 973 6
imp 974 6
all 975
imp 976 6
imp 977 500
imp 978 6
imp 979 6
imp 112 980
imp 981 6
imp 982 6
all 983
imp 984 6
imp 985 6
all 986
imp 987 6
imp 688 988
all 989
imp 990 6
imp 684 991
imp 992 6
imp 993 6
imp 74 994
imp 995 6
imp 996 6
all 997
imp 998 6
imp 999 6
all 1000
imp 1001 6
* 113 121
s 1003
= 3 1004
imp 1005 6
all 1006
imp 1007 6
v n16
* 2 1004
+ 1010 0
= 1009 1011
imp 1012 6
all 1013
imp 1014 6
imp 1015 6
imp 1008 1016
imp 1017 6
imp 1018 837
imp 1019 6
imp 1020 6
all 1021
imp 1022 6
imp 1023 6
all 1024
imp 1025 6
imp 1026 500
imp 1027 6
imp 1028 6
imp 112 1029
imp 1030 6
imp 1031 6
all 1032
imp 1033 6
imp 1034 6
all 1035
imp 1036 6
imp 688 1037
all 1038
imp 1039 6
imp 882 1040
imp 1041 6
imp 1042 6
imp 74 1043
imp 1044 6
imp 1045 6
all 1046
imp 1047 6
imp 1048 6
all 1049
imp 1050 6
imp 1051 934
imp 1052 6
imp 1053 6
imp 1002 1054
imp 1055 6
imp 1056 6
imp 669 1057
imp 1058 6
imp 1059 6
all 1060
imp 1061 6
imp 1062 6
all 1063
imp 1064 6
imp 1065 6
all 1066
imp 1067 6
imp 1068 6
imp 632 1069
imp 1070 6
imp 954 1071
imp 631 1072
imp 626 1073
imp 607 1074
all 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
all 1083
all 1084
all 1085
all 1086
imp 584 1087"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n9
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n10
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n7
* 1 30
s 31
= 12 32
imp 33 6
all 34
imp 35 6
v n8
* 2 32
+ 38 10
= 37 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 36 44
imp 45 6
imp 29 46
imp 9 47
all 48
all 49
+ 0 2
v n3
= 51 52
imp 53 6
all 54
imp 55 6
z
s 57
+ 58 2
* 58 10
s 60
= 59 61
imp 62 6
all 63
imp 64 6
* 2 61
+ 66 57
= 0 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
s 52
+ 75 2
v n4
s 77
* 78 10
s 79
= 76 80
imp 81 6
all 82
imp 83 6
* 2 80
+ 85 52
= 0 86
imp 87 6
all 88
imp 89 6
imp 90 6
imp 84 91
imp 92 6
= 12 4
imp 94 6
all 95
imp 96 6
* 75 77
s 98
= 3 99
imp 100 6
all 101
imp 102 6
* 2 99
+ 104 0
= 4 105
imp 106 6
all 107
imp 108 6
imp 109 6
imp 103 110
imp 111 6
s 4
v n14
* 113 114
s 115
= 3 116
imp 117 6
all 118
imp 119 6
v n15
* 2 116
+ 122 0
= 121 123
imp 124 6
all 125
imp 126 6
imp 127 6
imp 120 128
imp 129 6
s 58
+ 131 2
= 132 61
imp 133 6
all 134
imp 135 6
+ 66 58
= 0 137
imp 138 6
all 139
imp 140 6
imp 141 6
imp 136 142
imp 143 6
v n19
= 3 145
imp 146 6
all 147
imp 148 6
* 1 52
s 150
= 12 151
imp 152 6
all 153
imp 154 6
* 2 151
+ 156 10
= 77 157
imp 158 6
all 159
imp 160 6
imp 161 6
imp 155 162
imp 163 6
* 1 10
s 165
+ 166 2
s 1
* 168 52
s 169
= 167 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 165
= 77 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 164 183
imp 149 184
all 185
all 186
v n6
s 188
+ 189 2
v n17
s 191
* 192 10
s 193
= 190 194
imp 195 6
all 196
imp 197 6
* 2 194
+ 199 188
= 0 200
imp 201 6
all 202
imp 203 6
imp 204 6
imp 198 205
imp 206 6
imp 207 6
imp 187 208
imp 209 6
imp 210 6
imp 144 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
v n13
s 220
= 3 221
imp 222 6
all 223
imp 224 6
imp 225 184
all 226
all 227
+ 113 2
v n11
s 230
s 231
* 232 10
s 233
= 229 234
imp 235 6
all 236
imp 237 6
* 2 234
+ 239 4
= 0 240
imp 241 6
all 242
imp 243 6
imp 244 6
imp 238 245
imp 246 6
imp 247 6
imp 228 248
imp 249 6
imp 250 6
imp 144 251
imp 252 6
imp 253 6
all 254
imp 255 6
imp 256 6
all 257
imp 258 6
= 0 57
= 10 57
imp 260 261
= 59 52
imp 263 6
all 264
imp 265 6
= 12 77
imp 267 6
all 268
imp 269 6
* 52 0
+ 271 2
= 272 77
imp 273 6
imp 270 274
imp 275 6
imp 276 6
all 277
imp 278 6
imp 266 279
imp 280 6
imp 262 281
imp 282 6
s 121
s 284
+ 285 2
= 286 13
imp 287 6
all 288
imp 289 6
= 2 57
imp 290 291
+ 13 2
= 293 284
imp 294 6
all 295
imp 296 6
v n12
+ 298 52
v n18
s 300
= 299 301
v n23
s 303
= 3 304
imp 305 6
all 306
imp 307 6
imp 308 184
all 309
all 310
v n21
s 312
s 313
* 314 10
s 315
= 229 316
imp 317 6
all 318
imp 319 6
* 2 316
+ 321 4
= 0 322
imp 323 6
all 324
imp 325 6
imp 326 6
imp 320 327
imp 328 6
imp 329 6
imp 311 330
imp 331 6
imp 332 6
imp 144 333
imp 334 6
imp 335 6
all 336
imp 337 6
imp 338 6
all 339
imp 340 6
= 3 191
imp 342 6
all 343
imp 344 6
imp 345 184
all 346
all 347
+ 78 2
* 284 10
s 350
= 349 351
imp 352 6
all 353
imp 354 6
* 2 351
+ 356 77
= 0 357
imp 358 6
all 359
imp 360 6
imp 361 6
imp 355 362
imp 363 6
imp 364 6
imp 348 365
imp 366 6
imp 367 6
imp 144 368
imp 369 6
imp 370 6
all 371
imp 372 6
imp 373 6
all 374
imp 375 6
= 3 37
imp 377 6
all 378
imp 379 6
imp 380 184
all 381
all 382
* 189 10
s 384
= 76 385
imp 386 6
all 387
imp 388 6
* 2 385
+ 390 52
= 0 391
imp 392 6
all 393
imp 394 6
imp 395 6
imp 389 396
imp 397 6
imp 398 6
imp 383 399
imp 400 6
imp 401 6
imp 144 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
* 10 2
* 411 77
= 412 0
imp 413 6
imp 410 414
imp 415 6
imp 416 6
imp 376 417
imp 418 6
imp 419 6
imp 341 420
imp 421 6
imp 422 6
imp 302 423
imp 424 6
imp 425 6
all 426
imp 427 6
imp 428 6
all 429
imp 430 6
imp 431 6
all 432
imp 433 6
imp 434 6
all 435
imp 436 6
imp 297 437
imp 438 6
imp 292 439
imp 440 6
= 77 411
imp 442 6
imp 441 443
imp 444 6
imp 445 6
imp 283 446
imp 447 6
imp 448 6
imp 259 449
imp 450 6
imp 451 6
imp 219 452
imp 453 6
imp 454 6
all 455
imp 456 6
imp 457 6
all 458
imp 459 6
imp 460 6
all 461
imp 462 6
imp 463 6
all 464
imp 465 6
* 2 10
= 0 467
imp 468 6
imp 466 469
imp 470 6
imp 471 6
imp 130 472
imp 473 6
imp 474 6
all 475
imp 476 6
imp 477 6
all 478
imp 479 6
+ 0 10
s 481
+ 482 2
s 75
* 484 77
s 485
= 483 486
imp 487 6
all 488
imp 489 6
* 2 486
+ 491 481
= 4 492
imp 493 6
all 494
imp 495 6
imp 496 6
imp 490 497
imp 498 6
imp 499 6
imp 480 500
imp 501 6
imp 502 6
imp 112 503
imp 504 6
imp 505 6
all 506
imp 507 6
imp 508 6
all 509
imp 510 6
imp 97 511
all 512
imp 513 6
imp 93 514
imp 515 6
imp 516 6
imp 74 517
imp 518 6
imp 519 6
all 520
imp 521 6
imp 522 6
all 523
imp 524 6
* 113 298
s 526
= 3 527
imp 528 6
all 529
imp 530 6
* 2 527
+ 532 0
= 220 533
imp 534 6
all 535
imp 536 6
imp 537 6
imp 531 538
imp 539 6
imp 540 472
imp 541 6
imp 542 6
all 543
imp 544 6
imp 545 6
all 546
imp 547 6
imp 548 500
imp 549 6
imp 550 6
imp 112 551
imp 552 6
imp 553 6
all 554
imp 555 6
imp 556 6
all 557
imp 558 6
imp 97 559
all 560
imp 561 6
imp 93 562
imp 563 6
imp 564 6
imp 74 565
imp 566 6
imp 567 6
all 568
imp 569 6
imp 570 6
all 571
imp 572 6
imp 525 573
imp 56 574
imp 50 575
all 576
all 577
all 578
all 579
all 580
all 581
all 582
all 583
imp 584 584
= 411 57
s 20
= 3 587
imp 588 6
all 589
imp 590 6
imp 591 184
all 592
all 593
s 37
s 595
* 596 10
s 597
= 229 598
imp 599 6
all 600
imp 601 6
* 2 598
+ 603 4
= 0 604
imp 605 6
all 606
imp 607 6
imp 608 6
imp 602 609
imp 610 6
imp 611 6
imp 594 612
imp 613 6
imp 614 6
imp 144 615
imp 616 6
imp 617 6
all 618
imp 619 6
imp 620 6
all 621
imp 622 6
* 595 10
s 624
= 349 625
imp 626 6
all 627
imp 628 6
* 2 625
+ 630 77
= 0 631
imp 632 6
all 633
imp 634 6
imp 635 6
imp 629 636
imp 637 6
= 12 13
imp 639 6
all 640
imp 641 6
* 113 312
s 643
= 3 644
imp 645 6
all 646
imp 647 6
v n22
* 2 644
+ 650 0
= 649 651
imp 652 6
all 653
imp 654 6
imp 655 6
imp 648 656
imp 657 6
= 3 312
imp 659 6
all 660
imp 661 6
imp 662 184
all 663
all 664
s 145
* 666 10
s 667
= 190 668
imp 669 6
all 670
imp 671 6
* 2 668
+ 673 188
= 0 674
imp 675 6
all 676
imp 677 6
imp 678 6
imp 672 679
imp 680 6
imp 681 6
imp 665 682
imp 683 6
imp 684 6
imp 144 685
imp 686 6
imp 687 6
all 688
imp 689 6
imp 690 6
all 691
imp 692 6
s 192
+ 694 2
= 695 13
imp 696 6
all 697
imp 698 6
imp 699 291
= 293 192
imp 701 6
all 702
imp 703 6
v n20
s 705
= 299 706
v n25
s 708
= 3 709
imp 710 6
all 711
imp 712 6
imp 713 184
all 714
all 715
s 304
* 717 10
s 718
= 229 719
imp 720 6
all 721
imp 722 6
* 2 719
+ 724 4
= 0 725
imp 726 6
all 727
imp 728 6
imp 729 6
imp 723 730
imp 731 6
imp 732 6
imp 716 733
imp 734 6
imp 735 6
imp 144 736
imp 737 6
imp 738 6
all 739
imp 740 6
imp 741 6
all 742
imp 743 6
imp 744 420
imp 745 6
imp 746 6
imp 707 747
imp 748 6
imp 749 6
all 750
imp 751 6
imp 752 6
all 753
imp 754 6
imp 755 6
all 756
imp 757 6
imp 758 6
all 759
imp 760 6
imp 704 761
imp 762 6
imp 700 763
imp 764 6
imp 765 443
imp 766 6
imp 767 6
imp 283 768
imp 769 6
imp 770 6
imp 259 771
imp 772 6
imp 773 6
imp 693 774
imp 775 6
imp 776 6
all 777
imp 778 6
imp 779 6
all 780
imp 781 6
imp 782 6
all 783
imp 784 6
imp 785 6
all 786
imp 787 6
imp 788 469
imp 789 6
imp 790 6
imp 658 791
imp 792 6
imp 793 6
all 794
imp 795 6
imp 796 6
all 797
imp 798 6
imp 799 500
imp 800 6
imp 801 6
imp 112 802
imp 803 6
imp 804 6
all 805
imp 806 6
imp 807 6
all 808
imp 809 6
imp 642 810
all 811
imp 812 6
imp 638 813
imp 814 6
imp 815 6
imp 74 816
imp 817 6
imp 818 6
all 819
imp 820 6
imp 821 6
all 822
imp 823 6
= 76 625
imp 825 6
all 826
imp 827 6
+ 630 52
= 0 829
imp 830 6
all 831
imp 832 6
imp 833 6
imp 828 834
imp 835 6
* 113 145
s 837
= 3 838
imp 839 6
all 840
imp 841 6
* 2 838
+ 843 0
= 705 844
imp 845 6
all 846
imp 847 6
imp 848 6
imp 842 849
imp 850 6
imp 851 791
imp 852 6
imp 853 6
all 854
imp 855 6
imp 856 6
all 857
imp 858 6
imp 859 500
imp 860 6
imp 861 6
imp 112 862
imp 863 6
imp 864 6
all 865
imp 866 6
imp 867 6
all 868
imp 869 6
imp 642 870
all 871
imp 872 6
imp 836 873
imp 874 6
imp 875 6
imp 74 876
imp 877 6
imp 878 6
all 879
imp 880 6
imp 881 6
all 882
imp 883 6
+ 77 10
+ 52 51
= 885 886
imp 887 6
imp 884 888
imp 889 6
imp 890 6
imp 824 891
imp 892 6
imp 893 6
imp 623 894
imp 895 6
imp 896 6
all 897
imp 898 6
imp 899 6
all 900
imp 901 6
imp 902 6
all 903
imp 904 6
imp 905 6
imp 586 906
imp 907 6
hyp
* 0 10
= 910 57
= 3 231
imp 912 6
all 913
imp 914 6
imp 915 184
all 916
all 917
s 13
s 919
* 920 10
s 921
= 229 922
imp 923 6
all 924
imp 925 6
* 2 922
+ 927 4
= 0 928
imp 929 6
all 930
imp 931 6
imp 932 6
imp 926 933
imp 934 6
imp 935 6
imp 918 936
imp 937 6
imp 938 6
imp 144 939
imp 940 6
imp 941 6
all 942
imp 943 6
imp 944 6
all 945
imp 946 6
* 919 10
s 948
= 349 949
imp 950 6
all 951
imp 952 6
* 2 949
+ 954 77
= 0 955
imp 956 6
all 957
imp 958 6
imp 959 6
imp 953 960
imp 961 6
= 12 20
imp 963 6
all 964
imp 965 6
* 113 300
s 967
= 3 968
imp 969 6
all 970
imp 971 6
* 2 968
+ 973 0
= 145 974
imp 975 6
all 976
imp 977 6
imp 978 6
imp 972 979
imp 980 6
= 3 649
imp 982 6
all 983
imp 984 6
imp 985 184
all 986
all 987
* 706 10
s 989
= 190 990
imp 991 6
all 992
imp 993 6
* 2 990
+ 995 188
= 0 996
imp 997 6
all 998
imp 999 6
imp 1000 6
imp 994 1001
imp 1002 6
imp 1003 6
imp 988 1004
imp 1005 6
imp 1006 6
imp 144 1007
imp 1008 6
imp 1009 6
all 1010
imp 1011 6
imp 1012 6
all 1013
imp 1014 6
s 301
+ 1016 2
= 1017 13
imp 1018 6
all 1019
imp 1020 6
imp 1021 291
= 293 301
imp 1023 6
all 1024
imp 1025 6
= 299 313
v n26
s 1028
= 3 1029
imp 1030 6
all 1031
imp 1032 6
imp 1033 184
all 1034
all 1035
v n24
s 1037
s 1038
* 1039 10
s 1040
= 229 1041
imp 1042 6
all 1043
imp 1044 6
* 2 1041
+ 1046 4
= 0 1047
imp 1048 6
all 1049
imp 1050 6
imp 1051 6
imp 1045 1052
imp 1053 6
imp 1054 6
imp 1036 1055
imp 1056 6
imp 1057 6
imp 144 1058
imp 1059 6
imp 1060 6
all 1061
imp 1062 6
imp 1063 6
all 1064
imp 1065 6
imp 1066 420
imp 1067 6
imp 1068 6
imp 1027 1069
imp 1070 6
imp 1071 6
all 1072
imp 1073 6
imp 1074 6
all 1075
imp 1076 6
imp 1077 6
all 1078
imp 1079 6
imp 1080 6
all 1081
imp 1082 6
imp 1026 1083
imp 1084 6
imp 1022 1085
imp 1086 6
imp 1087 443
imp 1088 6
imp 1089 6
imp 283 1090
imp 1091 6
imp 1092 6
imp 259 1093
imp 1094 6
imp 1095 6
imp 1015 1096
imp 1097 6
imp 1098 6
all 1099
imp 1100 6
imp 1101 6
all 1102
imp 1103 6
imp 1104 6
all 1105
imp 1106 6
imp 1107 6
all 1108
imp 1109 6
imp 1110 469
imp 1111 6
imp 1112 6
imp 981 1113
imp 1114 6
imp 1115 6
all 1116
imp 1117 6
imp 1118 6
all 1119
imp 1120 6
imp 1121 500
imp 1122 6
imp 1123 6
imp 112 1124
imp 1125 6
imp 1126 6
all 1127
imp 1128 6
imp 1129 6
all 1130
imp 1131 6
imp 966 1132
all 1133
imp 1134 6
imp 962 1135
imp 1136 6
imp 1137 6
imp 74 1138
imp 1139 6
imp 1140 6
all 1141
imp 1142 6
imp 1143 6
all 1144
imp 1145 6
= 76 949
imp 1147 6
all 1148
imp 1149 6
+ 954 52
= 0 1151
imp 1152 6
all 1153
imp 1154 6
imp 1155 6
imp 1150 1156
imp 1157 6
v n16
* 113 1159
s 1160
= 3 1161
imp 1162 6
all 1163
imp 1164 6
* 2 1161
+ 1166 0
= 191 1167
imp 1168 6
all 1169
imp 1170 6
imp 1171 6
imp 1165 1172
imp 1173 6
imp 1174 1113
imp 1175 6
imp 1176 6
all 1177
imp 1178 6
imp 1179 6
all 1180
imp 1181 6
imp 1182 500
imp 1183 6
imp 1184 6
imp 112 1185
imp 1186 6
imp 1187 6
all 1188
imp 1189 6
imp 1190 6
all 1191
imp 1192 6
imp 966 1193
all 1194
imp 1195 6
imp 1158 1196
imp 1197 6
imp 1198 6
imp 74 1199
imp 1200 6
imp 1201 6
all 1202
imp 1203 6
imp 1204 6
all 1205
imp 1206 6
+ 4 10
+ 77 51
= 1208 1209
imp 1210 6
imp 1207 1211
imp 1212 6
imp 1213 6
imp 1146 1214
imp 1215 6
imp 1216 6
imp 947 1217
imp 1218 6
imp 1219 6
all 1220
imp 1221 6
imp 1222 6
all 1223
imp 1224 6
imp 1225 6
all 1226
imp 1227 6
imp 1228 6
imp 911 1229
imp 1230 6
= 271 57
s 298
= 3 1233
imp 1234 6
all 1235
imp 1236 6
imp 1237 184
all 1238
all 1239
s 587
* 1241 10
s 1242
= 229 1243
imp 1244 6
all 1245
imp 1246 6
* 2 1243
+ 1248 4
= 0 1249
imp 1250 6
all 1251
imp 1252 6
imp 1253 6
imp 1247 1254
imp 1255 6
imp 1256 6
imp 1240 1257
imp 1258 6
imp 1259 6
imp 144 1260
imp 1261 6
imp 1262 6
all 1263
imp 1264 6
imp 1265 6
all 1266
imp 1267 6
* 587 10
s 1269
= 349 1270
imp 1271 6
all 1272
imp 1273 6
* 2 1270
+ 1275 77
= 0 1276
imp 1277 6
all 1278
imp 1279 6
imp 1280 6
imp 1274 1281
imp 1282 6
= 12 230
imp 1284 6
all 1285
imp 1286 6
= 3 303
imp 1288 6
all 1289
imp 1290 6
imp 1291 184
all 1292
all 1293
* 313 10
s 1295
= 190 1296
imp 1297 6
all 1298
imp 1299 6
* 2 1296
+ 1301 188
= 0 1302
imp 1303 6
all 1304
imp 1305 6
imp 1306 6
imp 1300 1307
imp 1308 6
imp 1309 6
imp 1294 1310
imp 1311 6
imp 1312 6
imp 144 1313
imp 1314 6
imp 1315 6
all 1316
imp 1317 6
imp 1318 6
all 1319
imp 1320 6
s 666
+ 1322 2
= 1323 13
imp 1324 6
all 1325
imp 1326 6
imp 1327 291
= 293 666
imp 1329 6
all 1330
imp 1331 6
s 649
= 299 1333
v n27
s 1335
= 3 1336
imp 1337 6
all 1338
imp 1339 6
imp 1340 184
all 1341
all 1342
s 709
* 1344 10
s 1345
= 229 1346
imp 1347 6
all 1348
imp 1349 6
* 2 1346
+ 1351 4
= 0 1352
imp 1353 6
all 1354
imp 1355 6
imp 1356 6
imp 1350 1357
imp 1358 6
imp 1359 6
imp 1343 1360
imp 1361 6
imp 1362 6
imp 144 1363
imp 1364 6
imp 1365 6
all 1366
imp 1367 6
imp 1368 6
all 1369
imp 1370 6
imp 1371 420
imp 1372 6
imp 1373 6
imp 1334 1374
imp 1375 6
imp 1376 6
all 1377
imp 1378 6
imp 1379 6
all 1380
imp 1381 6
imp 1382 6
all 1383
imp 1384 6
imp 1385 6
all 1386
imp 1387 6
imp 1332 1388
imp 1389 6
imp 1328 1390
imp 1391 6
imp 1392 443
imp 1393 6
imp 1394 6
imp 283 1395
imp 1396 6
imp 1397 6
imp 259 1398
imp 1399 6
imp 1400 6
imp 1321 1401
imp 1402 6
imp 1403 6
all 1404
imp 1405 6
imp 1406 6
all 1407
imp 1408 6
imp 1409 6
all 1410
imp 1411 6
imp 1412 6
all 1413
imp 1414 6
imp 1415 469
imp 1416 6
imp 1417 6
imp 851 1418
imp 1419 6
imp 1420 6
all 1421
imp 1422 6
imp 1423 6
all 1424
imp 1425 6
imp 1426 500
imp 1427 6
imp 1428 6
imp 112 1429
imp 1430 6
imp 1431 6
all 1432
imp 1433 6
imp 1434 6
all 1435
imp 1436 6
imp 1287 1437
all 1438
imp 1439 6
imp 1283 1440
imp 1441 6
imp 1442 6
imp 74 1443
imp 1444 6
imp 1445 6
all 1446
imp 1447 6
imp 1448 6
all 1449
imp 1450 6
= 76 1270
imp 1452 6
all 1453
imp 1454 6
+ 1275 52
= 0 1456
imp 1457 6
all 1458
imp 1459 6
imp 1460 6
imp 1455 1461
imp 1462 6
* 113 191
s 1464
= 3 1465
imp 1466 6
all 1467
imp 1468 6
* 2 1465
+ 1470 0
= 300 1471
imp 1472 6
all 1473
imp 1474 6
imp 1475 6
imp 1469 1476
imp 1477 6
imp 1478 1418
imp 1479 6
imp 1480 6
all 1481
imp 1482 6
imp 1483 6
all 1484
imp 1485 6
imp 1486 500
imp 1487 6
imp 1488 6
imp 112 1489
imp 1490 6
imp 1491 6
all 1492
imp 1493 6
imp 1494 6
all 1495
imp 1496 6
imp 1287 1497
all 1498
imp 1499 6
imp 1463 1500
imp 1501 6
imp 1502 6
imp 74 1503
imp 1504 6
imp 1505 6
all 1506
imp 1507 6
imp 1508 6
all 1509
imp 1510 6
+ 188 10
+ 4 51
= 1512 1513
imp 1514 6
imp 1511 1515
imp 1516 6
imp 1517 6
imp 1451 1518
imp 1519 6
imp 1520 6
imp 1268 1521
imp 1522 6
imp 1523 6
all 1524
imp 1525 6
imp 1526 6
all 1527
imp 1528 6
imp 1529 6
all 1530
imp 1531 6
imp 1532 6
imp 1232 1533
imp 1534 6
* 77 52
= 1536 57
* 231 10
s 1538
= 349 1539
imp 1540 6
all 1541
imp 1542 6
* 2 1539
+ 1544 77
= 0 1545
imp 1546 6
all 1547
imp 1548 6
imp 1549 6
imp 1543 1550
imp 1551 6
= 12 298
imp 1553 6
all 1554
imp 1555 6
* 113 705
s 1557
= 3 1558
imp 1559 6
all 1560
imp 1561 6
* 2 1558
+ 1563 0
= 312 1564
imp 1565 6
all 1566
imp 1567 6
imp 1568 6
imp 1562 1569
imp 1570 6
= 3 1037
imp 1572 6
all 1573
imp 1574 6
imp 1575 184
all 1576
all 1577
* 1333 10
s 1579
= 190 1580
imp 1581 6
all 1582
imp 1583 6
* 2 1580
+ 1585 188
= 0 1586
imp 1587 6
all 1588
imp 1589 6
imp 1590 6
imp 1584 1591
imp 1592 6
imp 1593 6
imp 1578 1594
imp 1595 6
imp 1596 6
imp 144 1597
imp 1598 6
imp 1599 6
all 1600
imp 1601 6
imp 1602 6
all 1603
imp 1604 6
s 706
+ 1606 2
= 1607 13
imp 1608 6
all 1609
imp 1610 6
imp 1611 291
= 293 706
imp 1613 6
all 1614
imp 1615 6
= 299 304
v n28
s 1618
= 3 1619
imp 1620 6
all 1621
imp 1622 6
imp 1623 184
all 1624
all 1625
s 1029
* 1627 10
s 1628
= 229 1629
imp 1630 6
all 1631
imp 1632 6
* 2 1629
+ 1634 4
= 0 1635
imp 1636 6
all 1637
imp 1638 6
imp 1639 6
imp 1633 1640
imp 1641 6
imp 1642 6
imp 1626 1643
imp 1644 6
imp 1645 6
imp 144 1646
imp 1647 6
imp 1648 6
all 1649
imp 1650 6
imp 1651 6
all 1652
imp 1653 6
imp 1654 420
imp 1655 6
imp 1656 6
imp 1617 1657
imp 1658 6
imp 1659 6
all 1660
imp 1661 6
imp 1662 6
all 1663
imp 1664 6
imp 1665 6
all 1666
imp 1667 6
imp 1668 6
all 1669
imp 1670 6
imp 1616 1671
imp 1672 6
imp 1612 1673
imp 1674 6
imp 1675 443
imp 1676 6
imp 1677 6
imp 283 1678
imp 1679 6
imp 1680 6
imp 259 1681
imp 1682 6
imp 1683 6
imp 1605 1684
imp 1685 6
imp 1686 6
all 1687
imp 1688 6
imp 1689 6
all 1690
imp 1691 6
imp 1692 6
all 1693
imp 1694 6
imp 1695 6
all 1696
imp 1697 6
imp 1698 469
imp 1699 6
imp 1700 6
imp 1571 1701
imp 1702 6
imp 1703 6
all 1704
imp 1705 6
imp 1706 6
all 1707
imp 1708 6
imp 1709 500
imp 1710 6
imp 1711 6
imp 112 1712
imp 1713 6
imp 1714 6
all 1715
imp 1716 6
imp 1717 6
all 1718
imp 1719 6
imp 1556 1720
all 1721
imp 1722 6
imp 1552 1723
imp 1724 6
imp 1725 6
imp 74 1726
imp 1727 6
imp 1728 6
all 1729
imp 1730 6
imp 1731 6
all 1732
imp 1733 6
= 76 1539
imp 1735 6
all 1736
imp 1737 6
+ 1544 52
= 0 1739
imp 1740 6
all 1741
imp 1742 6
imp 1743 6
imp 1738 1744
imp 1745 6
imp 981 1701
imp 1747 6
imp 1748 6
all 1749
imp 1750 6
imp 1751 6
all 1752
imp 1753 6
imp 1754 500
imp 1755 6
imp 1756 6
imp 112 1757
imp 1758 6
imp 1759 6
all 1760
imp 1761 6
imp 1762 6
all 1763
imp 1764 6
imp 1556 1765
all 1766
imp 1767 6
imp 1746 1768
imp 1769 6
imp 1770 6
imp 74 1771
imp 1772 6
imp 1773 6
all 1774
imp 1775 6
imp 1776 6
all 1777
imp 1778 6
+ 30 10
+ 188 51
= 1780 1781
imp 1782 6
imp 1779 1783
imp 1784 6
imp 1785 6
imp 1734 1786
imp 1787 6
imp 1788 6
imp 259 1789
imp 1790 6
imp 1791 6
all 1792
imp 1793 6
imp 1794 6
all 1795
imp 1796 6
imp 1797 6
all 1798
imp 1799 6
imp 1800 6
imp 1537 1801
imp 1802 6
mp 1537 909 909
s 30
+ 1805 2
= 1806 1243
imp 1807 6
all 1808
imp 1809 6
+ 1248 30
= 0 1811
imp 1812 6
all 1813
imp 1814 6
imp 1815 6
imp 1810 1816
imp 1817 6
imp 1818 6
imp 1240 1819
imp 1820 6
imp 1821 6
imp 144 1822
imp 1823 6
imp 1824 6
all 1825
imp 1826 6
imp 1827 6
all 1828
imp 1829 6
+ 77 2
+ 4 1831
= 1512 1832
imp 1833 6
imp 1511 1834
imp 1835 6
imp 1836 6
imp 1451 1837
imp 1838 6
imp 1839 6
imp 1830 1840
imp 1841 6
imp 1842 6
all 1843
imp 1844 6
imp 1845 6
all 1846
imp 1847 6
spec 1798 0 909
= 190 922
imp 1850 6
all 1851
imp 1852 6
+ 927 188
= 0 1854
imp 1855 6
all 1856
imp 1857 6
imp 1858 6
imp 1853 1859
imp 1860 6
imp 1861 6
imp 918 1862
imp 1863 6
imp 1864 6
imp 144 1865
imp 1866 6
imp 1867 6
all 1868
imp 1869 6
imp 1870 6
all 1871
imp 1872 6
= 229 949
imp 1874 6
all 1875
imp 1876 6
+ 954 4
= 0 1878
imp 1879 6
all 1880
imp 1881 6
imp 1882 6
imp 1877 1883
imp 1884 6
imp 1885 1135
imp 1886 6
imp 1887 6
imp 74 1888
imp 1889 6
imp 1890 6
all 1891
imp 1892 6
imp 1893 6
all 1894
imp 1895 6
+ 4 0
+ 52 2
+ 77 1898
= 1897 1899
imp 1900 6
imp 1207 1901
imp 1902 6
imp 1903 6
imp 1896 1904
imp 1905 6
imp 1906 6
imp 1873 1907
imp 1908 6
imp 1909 6
all 1910
imp 1911 6
spec 1846 10 909
imp 1478 791
imp 1914 6
imp 1915 6
all 1916
imp 1917 6
imp 1918 6
all 1919
imp 1920 6
imp 1921 500
imp 1922 6
imp 1923 6
imp 112 1924
imp 1925 6
imp 1926 6
all 1927
imp 1928 6
imp 1929 6
all 1930
imp 1931 6
imp 642 1932
all 1933
imp 1934 6
imp 638 1935
imp 1936 6
imp 1937 6
imp 74 1938
imp 1939 6
imp 1940 6
all 1941
imp 1942 6
imp 1943 6
all 1944
imp 1945 6
* 113 121
s 1947
= 3 1948
imp 1949 6
all 1950
imp 1951 6
* 2 1948
+ 1953 0
= 1159 1954
imp 1955 6
all 1956
imp 1957 6
imp 1958 6
imp 1952 1959
imp 1960 6
imp 1961 791
imp 1962 6
imp 1963 6
all 1964
imp 1965 6
imp 1966 6
all 1967
imp 1968 6
imp 1969 500
imp 1970 6
imp 1971 6
imp 112 1972
imp 1973 6
imp 1974 6
all 1975
imp 1976 6
imp 1977 6
all 1978
imp 1979 6
imp 642 1980
all 1981
imp 1982 6
imp 836 1983
imp 1984 6
imp 1985 6
imp 74 1986
imp 1987 6
imp 1988 6
all 1989
imp 1990 6
imp 1991 6
all 1992
imp 1993 6
imp 1994 888
imp 1995 6
imp 1996 6
imp 1946 1997
imp 1998 6
imp 1999 6
imp 623 2000
imp 2001 6
spec 1910 2 909
mp 623 909 909
+ 188 2
= 2005 30
imp 2006 6
all 2007
imp 2008 6
= 3 13
imp 2010 6
all 2011
imp 2012 6
* 1 1159
s 2014
= 12 2015
imp 2016 6
all 2017
imp 2018 6
* 2 2015
+ 2020 10
= 191 2021
imp 2022 6
all 2023
imp 2024 6
imp 2025 6
imp 2019 2026
imp 2027 6
* 1 298
s 2029
= 12 2030
imp 2031 6
all 2032
imp 2033 6
* 2 2030
+ 2035 10
= 220 2036
imp 2037 6
all 2038
imp 2039 6
imp 2040 6
imp 2034 2041
imp 2042 6
imp 2028 2043
imp 2013 2044
all 2045
all 2046
= 3 20
imp 2048 6
all 2049
imp 2050 6
* 1 191
s 2052
= 12 2053
imp 2054 6
all 2055
imp 2056 6
* 2 2053
+ 2058 10
= 300 2059
imp 2060 6
all 2061
imp 2062 6
imp 2063 6
imp 2057 2064
imp 2065 6
* 1 220
s 2067
= 12 2068
imp 2069 6
all 2070
imp 2071 6
* 2 2068
+ 2073 10
= 114 2074
imp 2075 6
all 2076
imp 2077 6
imp 2078 6
imp 2072 2079
imp 2080 6
imp 2066 2081
imp 2051 2082
all 2083
all 2084
+ 30 2
= 2086 37
imp 2087 6
all 2088
imp 2089 6
* 113 649
s 2091
= 3 2092
imp 2093 6
all 2094
imp 2095 6
* 2 2092
+ 2097 0
= 303 2098
imp 2099 6
all 2100
imp 2101 6
imp 2102 6
imp 2096 2103
imp 2104 6
imp 2105 1113
imp 2106 6
imp 2107 6
all 2108
imp 2109 6
imp 2110 6
all 2111
imp 2112 6
imp 2113 500
imp 2114 6
imp 2115 6
imp 112 2116
imp 2117 6
imp 2118 6
all 2119
imp 2120 6
imp 2121 6
all 2122
imp 2123 6
imp 966 2124
all 2125
imp 2126 6
imp 1158 2127
imp 2128 6
imp 2129 6
imp 74 2130
imp 2131 6
imp 2132 6
all 2133
imp 2134 6
imp 2135 6
all 2136
imp 2137 6
imp 1158 1135
imp 2139 6
imp 2140 6
imp 74 2141
imp 2142 6
imp 2143 6
all 2144
imp 2145 6
imp 2146 6
all 2147
imp 2148 6
imp 2138 2149
imp 2090 2150
imp 2085 2151
= 3 230
imp 2153 6
all 2154
imp 2155 6
* 1 300
s 2157
= 12 2158
imp 2159 6
all 2160
imp 2161 6
* 2 2158
+ 2163 10
= 145 2164
imp 2165 6
all 2166
imp 2167 6
imp 2168 6
imp 2162 2169
imp 2170 6
* 1 114
s 2172
= 12 2173
imp 2174 6
all 2175
imp 2176 6
* 2 2173
+ 2178 10
= 121 2179
imp 2180 6
all 2181
imp 2182 6
imp 2183 6
imp 2177 2184
imp 2185 6
imp 2171 2186
imp 2156 2187
all 2188
all 2189
= 51 13
imp 2191 6
all 2192
imp 2193 6
* 113 303
s 2195
= 3 2196
imp 2197 6
all 2198
imp 2199 6
* 2 2196
+ 2201 0
= 1037 2202
imp 2203 6
all 2204
imp 2205 6
imp 2206 6
imp 2200 2207
imp 2208 6
imp 2209 1418
imp 2210 6
imp 2211 6
all 2212
imp 2213 6
imp 2214 6
all 2215
imp 2216 6
imp 2217 500
imp 2218 6
imp 2219 6
imp 112 2220
imp 2221 6
imp 2222 6
all 2223
imp 2224 6
imp 2225 6
all 2226
imp 2227 6
imp 97 2228
all 2229
imp 2230 6
imp 93 2231
imp 2232 6
imp 2233 6
imp 74 2234
imp 2235 6
imp 2236 6
all 2237
imp 2238 6
imp 2239 6
all 2240
imp 2241 6
imp 97 1437
all 2243
imp 2244 6
imp 93 2245
imp 2246 6
imp 2247 6
imp 74 2248
imp 2249 6
imp 2250 6
all 2251
imp 2252 6
imp 2253 6
all 2254
imp 2255 6
imp 2242 2256
imp 2194 2257
imp 2190 2258
all 2259
* 1 145
s 2261
= 12 2262
imp 2263 6
all 2264
imp 2265 6
* 2 2262
+ 2267 10
= 705 2268
imp 2269 6
all 2270
imp 2271 6
imp 2272 6
imp 2266 2273
imp 2274 6
* 1 121
s 2276
= 12 2277
imp 2278 6
all 2279
imp 2280 6
* 2 2277
+ 2282 10
= 1159 2283
imp 2284 6
all 2285
imp 2286 6
imp 2287 6
imp 2281 2288
imp 2289 6
imp 2275 2290
imp 9 2291
all 2292
all 2293
* 113 1037
s 2295
= 3 2296
imp 2297 6
all 2298
imp 2299 6
* 2 2296
+ 2301 0
= 708 2302
imp 2303 6
all 2304
imp 2305 6
imp 2306 6
imp 2300 2307
imp 2308 6
imp 2309 1701
imp 2310 6
imp 2311 6
all 2312
imp 2313 6
imp 2314 6
all 2315
imp 2316 6
imp 2317 500
imp 2318 6
imp 2319 6
imp 112 2320
imp 2321 6
imp 2322 6
all 2323
imp 2324 6
imp 2325 6
all 2326
imp 2327 6
imp 97 2328
all 2329
imp 2330 6
imp 93 2331
imp 2332 6
imp 2333 6
imp 74 2334
imp 2335 6
imp 2336 6
all 2337
imp 2338 6
imp 2339 6
all 2340
imp 2341 6
imp 97 1720
all 2343
imp 2344 6
imp 93 2345
imp 2346 6
imp 2347 6
imp 74 2348
imp 2349 6
imp 2350 6
all 2351
imp 2352 6
imp 2353 6
all 2354
imp 2355 6
imp 2342 2356
imp 56 2357
imp 2294 2358
all 2359
all 2360
* 1 705
s 2362
= 12 2363
imp 2364 6
all 2365
imp 2366 6
* 2 2363
+ 2368 10
= 312 2369
imp 2370 6
all 2371
imp 2372 6
imp 2373 6
imp 2367 2374
imp 2375 6
imp 2376 2028
imp 9 2377
all 2378
all 2379
* 113 708
s 2381
= 3 2382
imp 2383 6
all 2384
imp 2385 6
* 2 2382
+ 2387 0
= 1028 2388
imp 2389 6
all 2390
imp 2391 6
imp 2392 6
imp 2386 2393
imp 2394 6
imp 2395 472
imp 2396 6
imp 2397 6
all 2398
imp 2399 6
imp 2400 6
all 2401
imp 2402 6
imp 2403 500
imp 2404 6
imp 2405 6
imp 112 2406
imp 2407 6
imp 2408 6
all 2409
imp 2410 6
imp 2411 6
all 2412
imp 2413 6
imp 97 2414
all 2415
imp 2416 6
imp 93 2417
imp 2418 6
imp 2419 6
imp 74 2420
imp 2421 6
imp 2422 6
all 2423
imp 2424 6
imp 2425 6
all 2426
imp 2427 6
imp 658 472
imp 2429 6
imp 2430 6
all 2431
imp 2432 6
imp 2433 6
all 2434
imp 2435 6
imp 2436 500
imp 2437 6
imp 2438 6
imp 112 2439
imp 2440 6
imp 2441 6
all 2442
imp 2443 6
imp 2444 6
all 2445
imp 2446 6
imp 97 2447
all 2448
imp 2449 6
imp 93 2450
imp 2451 6
imp 2452 6
imp 74 2453
imp 2454 6
imp 2455 6
all 2456
imp 2457 6
imp 2458 6
all 2459
imp 2460 6
imp 2428 2461
imp 56 2462
imp 2380 2463
all 2464
all 2465
all 2466
* 1 312
s 2468
= 12 2469
imp 2470 6
all 2471
imp 2472 6
* 2 2469
+ 2474 10
= 649 2475
imp 2476 6
all 2477
imp 2478 6
imp 2479 6
imp 2473 2480
imp 2481 6
= 300 39
imp 2483 6
all 2484
imp 2485 6
imp 2486 6
imp 36 2487
imp 2488 6
imp 2482 2489
imp 9 2490
all 2491
all 2492
* 113 1028
s 2494
= 3 2495
imp 2496 6
all 2497
imp 2498 6
* 2 2495
+ 2500 0
= 1335 2501
imp 2502 6
all 2503
imp 2504 6
imp 2505 6
imp 2499 2506
imp 2507 6
imp 2508 472
imp 2509 6
imp 2510 6
all 2511
imp 2512 6
imp 2513 6
all 2514
imp 2515 6
imp 2516 500
imp 2517 6
imp 2518 6
imp 112 2519
imp 2520 6
imp 2521 6
all 2522
imp 2523 6
imp 2524 6
all 2525
imp 2526 6
imp 97 2527
all 2528
imp 2529 6
imp 93 2530
imp 2531 6
imp 2532 6
imp 74 2533
imp 2534 6
imp 2535 6
all 2536
imp 2537 6
imp 2538 6
all 2539
imp 2540 6
= 303 533
imp 2542 6
all 2543
imp 2544 6
imp 2545 6
imp 531 2546
imp 2547 6
imp 2548 472
imp 2549 6
imp 2550 6
all 2551
imp 2552 6
imp 2553 6
all 2554
imp 2555 6
imp 2556 500
imp 2557 6
imp 2558 6
imp 112 2559
imp 2560 6
imp 2561 6
all 2562
imp 2563 6
imp 2564 6
all 2565
imp 2566 6
imp 97 2567
all 2568
imp 2569 6
imp 93 2570
imp 2571 6
imp 2572 6
imp 74 2573
imp 2574 6
imp 2575 6
all 2576
imp 2577 6
imp 2578 6
all 2579
imp 2580 6
imp 2541 2581
imp 56 2582
imp 2493 2583
all 2584
all 2585
all 2586
all 2587
* 1 649
s 2589
= 12 2590
imp 2591 6
all 2592
imp 2593 6
* 2 2590
+ 2595 10
= 303 2596
imp 2597 6
all 2598
imp 2599 6
imp 2600 6
imp 2594 2601
imp 2602 6
imp 2603 46
imp 9 2604
all 2605
all 2606
* 113 1335
s 2608
= 3 2609
imp 2610 6
all 2611
imp 2612 6
* 2 2609
+ 2614 0
= 1618 2615
imp 2616 6
all 2617
imp 2618 6
imp 2619 6
imp 2613 2620
imp 2621 6
imp 2622 472
imp 2623 6
imp 2624 6
all 2625
imp 2626 6
imp 2627 6
all 2628
imp 2629 6
imp 2630 500
imp 2631 6
imp 2632 6
imp 112 2633
imp 2634 6
imp 2635 6
all 2636
imp 2637 6
imp 2638 6
all 2639
imp 2640 6
imp 97 2641
all 2642
imp 2643 6
imp 93 2644
imp 2645 6
imp 2646 6
imp 74 2647
imp 2648 6
imp 2649 6
all 2650
imp 2651 6
imp 2652 6
all 2653
imp 2654 6
imp 2655 573
imp 56 2656
imp 2607 2657
all 2658
all 2659
all 2660
all 2661
all 2662
= 1037 22
imp 2664 6
all 2665
imp 2666 6
imp 2667 6
imp 19 2668
imp 2669 6
imp 2670 46
imp 9 2671
all 2672
all 2673
v n29
= 2675 123
imp 2676 6
all 2677
imp 2678 6
imp 2679 6
imp 120 2680
imp 2681 6
imp 2682 472
imp 2683 6
imp 2684 6
all 2685
imp 2686 6
imp 2687 6
all 2688
imp 2689 6
imp 2690 500
imp 2691 6
imp 2692 6
imp 112 2693
imp 2694 6
imp 2695 6
all 2696
imp 2697 6
imp 2698 6
all 2699
imp 2700 6
imp 97 2701
all 2702
imp 2703 6
imp 93 2704
imp 2705 6
imp 2706 6
imp 74 2707
imp 2708 6
imp 2709 6
all 2710
imp 2711 6
imp 2712 6
all 2713
imp 2714 6
imp 2715 573
imp 56 2716
imp 2674 2717
all 2718
all 2719
all 2720
all 2721
all 2722
all 2723
mp 584 909 909
spec 583 114 2725
spec 2724 220 2726
spec 2663 20 2727
spec 2588 13 2728
spec 2467 4 2729
spec 2361 188 2730
spec 2260 4 2731
spec 2152 10 2732
mp 2047 2733 909
mp 2009 2734 909
mp 824 2735 909
mp 1946 909 2736
* 1 20
s 2738
= 12 2739
imp 2740 6
all 2741
imp 2742 6
* 2 2739
+ 2744 10
= 230 2745
imp 2746 6
all 2747
imp 2748 6
imp 2749 6
imp 2743 2750
imp 2751 6
imp 2186 2752
imp 2013 2753
all 2754
all 2755
* 1 230
s 2757
= 12 2758
imp 2759 6
all 2760
imp 2761 6
* 2 2758
+ 2763 10
= 298 2764
imp 2765 6
all 2766
imp 2767 6
imp 2768 6
imp 2762 2769
imp 2770 6
imp 2290 2771
imp 2051 2772
all 2773
all 2774
imp 1571 1113
imp 2776 6
imp 2777 6
all 2778
imp 2779 6
imp 2780 6
all 2781
imp 2782 6
imp 2783 500
imp 2784 6
imp 2785 6
imp 112 2786
imp 2787 6
imp 2788 6
all 2789
imp 2790 6
imp 2791 6
all 2792
imp 2793 6
imp 966 2794
all 2795
imp 2796 6
imp 1158 2797
imp 2798 6
imp 2799 6
imp 74 2800
imp 2801 6
imp 2802 6
all 2803
imp 2804 6
imp 2805 6
all 2806
imp 2807 6
imp 2808 1207
imp 2090 2809
imp 2775 2810
imp 2156 2044
all 2812
all 2813
imp 658 1418
imp 2815 6
imp 2816 6
all 2817
imp 2818 6
imp 2819 6
all 2820
imp 2821 6
imp 2822 500
imp 2823 6
imp 2824 6
imp 112 2825
imp 2826 6
imp 2827 6
all 2828
imp 2829 6
imp 2830 6
all 2831
imp 2832 6
imp 97 2833
all 2834
imp 2835 6
imp 93 2836
imp 2837 6
imp 2838 6
imp 74 2839
imp 2840 6
imp 2841 6
all 2842
imp 2843 6
imp 2844 6
all 2845
imp 2846 6
imp 97 1497
all 2848
imp 2849 6
imp 93 2850
imp 2851 6
imp 2852 6
imp 74 2853
imp 2854 6
imp 2855 6
all 2856
imp 2857 6
imp 2858 6
all 2859
imp 2860 6
imp 2847 2861
imp 2194 2862
imp 2814 2863
all 2864
imp 9 2082
all 2866
all 2867
imp 2105 1701
imp 2869 6
imp 2870 6
all 2871
imp 2872 6
imp 2873 6
all 2874
imp 2875 6
imp 2876 500
imp 2877 6
imp 2878 6
imp 112 2879
imp 2880 6
imp 2881 6
all 2882
imp 2883 6
imp 2884 6
all 2885
imp 2886 6
imp 97 2887
all 2888
imp 2889 6
imp 93 2890
imp 2891 6
imp 2892 6
imp 74 2893
imp 2894 6
imp 2895 6
all 2896
imp 2897 6
imp 2898 6
all 2899
imp 2900 6
imp 97 1765
all 2902
imp 2903 6
imp 93 2904
imp 2905 6
imp 2906 6
imp 74 2907
imp 2908 6
imp 2909 6
all 2910
imp 2911 6
imp 2912 6
all 2913
imp 2914 6
imp 2901 2915
imp 56 2916
imp 2868 2917
all 2918
all 2919
imp 9 2187
all 2921
all 2922
imp 2209 472
imp 2924 6
imp 2925 6
all 2926
imp 2927 6
imp 2928 6
all 2929
imp 2930 6
imp 2931 500
imp 2932 6
imp 2933 6
imp 112 2934
imp 2935 6
imp 2936 6
all 2937
imp 2938 6
imp 2939 6
all 2940
imp 2941 6
imp 97 2942
all 2943
imp 2944 6
imp 93 2945
imp 2946 6
imp 2947 6
imp 74 2948
imp 2949 6
imp 2950 6
all 2951
imp 2952 6
imp 2953 6
all 2954
imp 2955 6
imp 851 472
imp 2957 6
imp 2958 6
all 2959
imp 2960 6
imp 2961 6
all 2962
imp 2963 6
imp 2964 500
imp 2965 6
imp 2966 6
imp 112 2967
imp 2968 6
imp 2969 6
all 2970
imp 2971 6
imp 2972 6
all 2973
imp 2974 6
imp 97 2975
all 2976
imp 2977 6
imp 93 2978
imp 2979 6
imp 2980 6
imp 74 2981
imp 2982 6
imp 2983 6
all 2984
imp 2985 6
imp 2986 6
all 2987
imp 2988 6
imp 2956 2989
imp 56 2990
imp 2923 2991
all 2992
all 2993
all 2994
= 1159 39
imp 2996 6
all 2997
imp 2998 6
imp 2999 6
imp 36 3000
imp 3001 6
imp 2275 3002
imp 9 3003
all 3004
all 3005
imp 2309 472
imp 3007 6
imp 3008 6
all 3009
imp 3010 6
imp 3011 6
all 3012
imp 3013 6
imp 3014 500
imp 3015 6
imp 3016 6
imp 112 3017
imp 3018 6
imp 3019 6
all 3020
imp 3021 6
imp 3022 6
all 3023
imp 3024 6
imp 97 3025
all 3026
imp 3027 6
imp 93 3028
imp 3029 6
imp 3030 6
imp 74 3031
imp 3032 6
imp 3033 6
all 3034
imp 3035 6
imp 3036 6
all 3037
imp 3038 6
= 312 533
imp 3040 6
all 3041
imp 3042 6
imp 3043 6
imp 531 3044
imp 3045 6
imp 3046 472
imp 3047 6
imp 3048 6
all 3049
imp 3050 6
imp 3051 6
all 3052
imp 3053 6
imp 3054 500
imp 3055 6
imp 3056 6
imp 112 3057
imp 3058 6
imp 3059 6
all 3060
imp 3061 6
imp 3062 6
all 3063
imp 3064 6
imp 97 3065
all 3066
imp 3067 6
imp 93 3068
imp 3069 6
imp 3070 6
imp 74 3071
imp 3072 6
imp 3073 6
all 3074
imp 3075 6
imp 3076 6
all 3077
imp 3078 6
imp 3039 3079
imp 56 3080
imp 3006 3081
all 3082
all 3083
all 3084
all 3085
imp 2376 46
imp 9 3087
all 3088
all 3089
imp 2428 573
imp 56 3091
imp 3090 3092
all 3093
all 3094
all 3095
all 3096
all 3097
= 649 22
imp 3099 6
all 3100
imp 3101 6
imp 3102 6
imp 19 3103
imp 3104 6
imp 3105 46
imp 9 3106
all 3107
all 3108
= 1335 123
imp 3110 6
all 3111
imp 3112 6
imp 3113 6
imp 120 3114
imp 3115 6
imp 3116 472
imp 3117 6
imp 3118 6
all 3119
imp 3120 6
imp 3121 6
all 3122
imp 3123 6
imp 3124 500
imp 3125 6
imp 3126 6
imp 112 3127
imp 3128 6
imp 3129 6
all 3130
imp 3131 6
imp 3132 6
all 3133
imp 3134 6
imp 97 3135
all 3136
imp 3137 6
imp 93 3138
imp 3139 6
imp 3140 6
imp 74 3141
imp 3142 6
imp 3143 6
all 3144
imp 3145 6
imp 3146 6
all 3147
imp 3148 6
imp 3149 573
imp 56 3150
imp 3109 3151
all 3152
all 3153
all 3154
all 3155
all 3156
all 3157
spec 583 298 2725
spec 3158 230 3159
spec 3098 37 3160
spec 3086 30 3161
spec 2995 4 3162
spec 2920 188 3163
spec 2865 4 3164
spec 2811 2 3165
mp 2756 3166 909
mp 2009 3167 909
mp 884 3168 909
mp 1994 909 3169
mp 887 3170 909
intro 3171
mp 1996 2737 3172
intro 3173
mp 1999 2004 3174
intro 3175
mp 2002 2003 3176
intro 3177
mp 1912 1913 3178
intro 3179
mp 1848 1849 3180
intro 3181
mp 1800 1804 3182
intro 3183
intro 3184
mp 887 909 909
intro 3186
intro 3187
mp 889 909 3188
intro 3189
dne 3190
mp 887 3185 3191
intro 3192
mp 884 909 909
intro 3194
intro 3195
mp 889 909 3196
intro 3197
dne 3198
mp 884 3193 3199
intro 3200
mp 890 909 909
intro 3202
intro 3203
mp 892 909 3204
intro 3205
dne 3206
mp 890 3201 3207
intro 3208
mp 824 909 909
intro 3210
intro 3211
mp 892 909 3212
intro 3213
dne 3214
mp 824 3209 3215
intro 3216
mp 893 909 909
intro 3218
intro 3219
mp 895 909 3220
intro 3221
dne 3222
mp 893 3217 3223
intro 3224
intro 2004
intro 3226
mp 895 909 3227
intro 3228
dne 3229
mp 623 3225 3230
intro 3231
mp 896 3232 909
mp 1803 909 3233
intro 3234
gen 3235
mp 898 909 3236
intro 3237
dne 3238
mp 1535 909 3239
intro 3240
gen 3241
mp 901 909 3242
intro 3243
dne 3244
mp 1231 909 3245
intro 3246
gen 3247
mp 904 909 3248
intro 3249
dne 3250
intro 3251
mp 905 909 909
intro 3253
intro 3254
mp 907 909 3255
intro 3256
dne 3257
mp 905 3252 3258
intro 3259
mp 586 909 909
intro 3261
intro 3262
mp 907 909 3263
intro 3264
dne 3265
mp 586 3260 3266
intro 3267
mp 908 3268 909
intro 3269
intro 3270
intro 3271
intro 3272
gen 3273
gen 3274
gen 3275
gen 3276
gen 3277
gen 3278
gen 3279
gen 3280
gen 3281
gen 3282
gen 3283
gen 3284
intro 3285
intro 3286
intro 909
mp 585 3287 3288"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False))))) → (((∀ n8 : Nat, (((n6 + n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n6) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n15) + n21) = (Nat.succ ((Nat.succ n4) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ n10)) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n16 = 0) → (n17 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n16) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n16) → False)) → False) → ((((n16 * n17) + n19) = n15) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ n4)) + n19) = n10) → False)) → False) → (n18 = 0)) → ((((∀ n19 : Nat, (((n10 + n19) = (Nat.succ n4)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n10 + n19) = (Nat.succ n4)) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ n4)) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n10) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n18) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n14 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n12 = (n14 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n6) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n15) + n21) = (Nat.succ ((Nat.succ n4) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ n10)) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n16 = 0) → (n17 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n16) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n16) → False)) → False) → ((((n16 * n17) + n19) = n15) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ n4)) + n19) = n10) → False)) → False) → (n18 = 0)) → ((((∀ n19 : Nat, (((n10 + n19) = (Nat.succ n4)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n10 + n19) = (Nat.succ n4)) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ n4)) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n10) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n18) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n14 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n12 = (n14 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n12) * n1))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n12) * n5))) + n13)) → False)) → False) → False)) → False))))) → ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n12) * n3))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n12) * n7))) + n13)) → False)) → False) → False)) → False))))) → (((∀ n12 : Nat, (((n9 + n12) = n8) → False)) → False) → (((((n10 * n11) = 0) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n9)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n9) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n9) * n16))) + n13)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n17) + n18) = n9) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n1))) → False)) → False) → (((∀ n22 : Nat, ((n0 = ((n22 * (Nat.succ ((Nat.succ n17) * n1))) + n20)) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n9) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n22) + n28) = (Nat.succ ((Nat.succ n9) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n9) * n27))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ n17)) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n23 = 0) → (n24 = 0)) → ((((∀ n26 : Nat, ((((Nat.succ 0) + n26) = n23) → False)) → False) → ((∀ n26 : Nat, (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = n23) → False)) → False) → ((((n23 * n24) + n26) = n22) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ n9)) + n26) = n17) → False)) → False) → (n25 = 0)) → ((((∀ n26 : Nat, (((n17 + n26) = (Nat.succ n9)) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((n17 + n26) = (Nat.succ n9)) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = (Nat.succ n9)) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n31))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n17) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n17) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n17) * n31))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n26) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n28 * n29) * n25) = n27) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n21 = (n24 * n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n19 = (n21 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n9) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n9) * n16))) + n14)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n17) + n18) = n9) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n3))) → False)) → False) → (((∀ n22 : Nat, ((n2 = ((n22 * (Nat.succ ((Nat.succ n17) * n3))) + n20)) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n9) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n22) + n28) = (Nat.succ ((Nat.succ n9) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n9) * n27))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ n17)) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n23 = 0) → (n24 = 0)) → ((((∀ n26 : Nat, ((((Nat.succ 0) + n26) = n23) → False)) → False) → ((∀ n26 : Nat, (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = n23) → False)) → False) → ((((n23 * n24) + n26) = n22) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ n9)) + n26) = n17) → False)) → False) → (n25 = 0)) → ((((∀ n26 : Nat, (((n17 + n26) = (Nat.succ n9)) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((n17 + n26) = (Nat.succ n9)) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = (Nat.succ n9)) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n31))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n17) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n17) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n17) * n31))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n26) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n28 * n29) * n25) = n27) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n21 = (n24 * n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n19 = (n21 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 + n13) = (n11 + (n12 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) = 0) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n9)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n9) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n9) * n16))) + n13)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n17) + n18) = n9) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n5))) → False)) → False) → (((∀ n22 : Nat, ((n4 = ((n22 * (Nat.succ ((Nat.succ n17) * n5))) + n20)) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n9) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n22) + n28) = (Nat.succ ((Nat.succ n9) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n9) * n27))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ n17)) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n23 = 0) → (n24 = 0)) → ((((∀ n26 : Nat, ((((Nat.succ 0) + n26) = n23) → False)) → False) → ((∀ n26 : Nat, (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = n23) → False)) → False) → ((((n23 * n24) + n26) = n22) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ n9)) + n26) = n17) → False)) → False) → (n25 = 0)) → ((((∀ n26 : Nat, (((n17 + n26) = (Nat.succ n9)) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((n17 + n26) = (Nat.succ n9)) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = (Nat.succ n9)) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n31))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n17) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n17) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n17) * n31))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n26) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n28 * n29) * n25) = n27) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n21 = (n24 * n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n19 = (n21 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n9) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n9) * n16))) + n14)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n17) + n18) = n9) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n7))) → False)) → False) → (((∀ n22 : Nat, ((n6 = ((n22 * (Nat.succ ((Nat.succ n17) * n7))) + n20)) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n9) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n22) + n28) = (Nat.succ ((Nat.succ n9) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n9) * n27))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ n17)) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n23 = 0) → (n24 = 0)) → ((((∀ n26 : Nat, ((((Nat.succ 0) + n26) = n23) → False)) → False) → ((∀ n26 : Nat, (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = n23) → False)) → False) → ((((n23 * n24) + n26) = n22) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ n9)) + n26) = n17) → False)) → False) → (n25 = 0)) → ((((∀ n26 : Nat, (((n17 + n26) = (Nat.succ n9)) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((n17 + n26) = (Nat.succ n9)) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = (Nat.succ n9)) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n31))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n17) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n17) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n17) * n31))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n26) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n28 * n29) * n25) = n27) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n21 = (n24 * n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n19 = (n21 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 + n13) = (n11 + (n12 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))))))) → ((∃ n8 : Nat, ((n6 + n8) = n5)) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n6)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n15) + n21) = (Nat.succ ((Nat.succ n4) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n15)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ n10))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n20))) + n16)))))))) ∧ ((((n16 = 0) → (n17 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n16)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n16)) ∧ (((n16 * n17) + n19) = n15))))) ∧ ((((∃ n19 : Nat, (((Nat.succ (Nat.succ n4)) + n19) = n10)) → (n18 = 0)) ∧ ((∃ n19 : Nat, ((n10 + n19) = (Nat.succ n4))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n10 + n19) = (Nat.succ n4)) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ n4))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n10)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n18) = n20))))))))))) ∧ (n14 = (n17 * n18)))))))))) ∧ (n12 = (n14 * n13)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n6)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n15) + n21) = (Nat.succ ((Nat.succ n4) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n15)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ n10))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n20))) + n16)))))))) ∧ ((((n16 = 0) → (n17 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n16)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n16)) ∧ (((n16 * n17) + n19) = n15))))) ∧ ((((∃ n19 : Nat, (((Nat.succ (Nat.succ n4)) + n19) = n10)) → (n18 = 0)) ∧ ((∃ n19 : Nat, ((n10 + n19) = (Nat.succ n4))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n10 + n19) = (Nat.succ n4)) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ n4))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n10)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n18) = n20))))))))))) ∧ (n14 = (n17 * n18)))))))))) ∧ (n12 = (n14 * n13)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12)))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n12) * n1))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n12) * n5))) + n13)))))))) → ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n12) * n3))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n12) * n7))) + n13)))))))) → ((∃ n12 : Nat, ((n9 + n12) = n8)) → ((((n10 * n11) = 0) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n9))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)))) ∧ (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n9) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n9) * n16))) + n13)))) ∧ (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n17) + n18) = n9)) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n1)))) ∧ (∃ n22 : Nat, (n0 = ((n22 * (Nat.succ ((Nat.succ n17) * n1))) + n20)))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n9)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n22) + n28) = (Nat.succ ((Nat.succ n9) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n9) * n27))) + n22)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ n17))) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n27))) + n23)))))))) ∧ ((((n23 = 0) → (n24 = 0)) ∧ ((∃ n26 : Nat, (((Nat.succ 0) + n26) = n23)) → (∃ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n26) + n27) = n23)) ∧ (((n23 * n24) + n26) = n22))))) ∧ ((((∃ n26 : Nat, (((Nat.succ (Nat.succ n9)) + n26) = n17)) → (n25 = 0)) ∧ ((∃ n26 : Nat, ((n17 + n26) = (Nat.succ n9))) → (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((n17 + n26) = (Nat.succ n9)) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = (Nat.succ n9))) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n31))) + n27)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n17)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n17) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n17) * n31))) + n28)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n26)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)))))))) ∧ (((n28 * n29) * n25) = n27))))))))))) ∧ (n21 = (n24 * n25)))))))))) ∧ (n19 = (n21 * n20)))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))))))))))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)))) ∧ (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n9) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n9) * n16))) + n14)))) ∧ (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n17) + n18) = n9)) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n3)))) ∧ (∃ n22 : Nat, (n2 = ((n22 * (Nat.succ ((Nat.succ n17) * n3))) + n20)))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n9)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n22) + n28) = (Nat.succ ((Nat.succ n9) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n9) * n27))) + n22)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ n17))) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n27))) + n23)))))))) ∧ ((((n23 = 0) → (n24 = 0)) ∧ ((∃ n26 : Nat, (((Nat.succ 0) + n26) = n23)) → (∃ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n26) + n27) = n23)) ∧ (((n23 * n24) + n26) = n22))))) ∧ ((((∃ n26 : Nat, (((Nat.succ (Nat.succ n9)) + n26) = n17)) → (n25 = 0)) ∧ ((∃ n26 : Nat, ((n17 + n26) = (Nat.succ n9))) → (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((n17 + n26) = (Nat.succ n9)) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = (Nat.succ n9))) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n31))) + n27)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n17)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n17) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n17) * n31))) + n28)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n26)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)))))))) ∧ (((n28 * n29) * n25) = n27))))))))))) ∧ (n21 = (n24 * n25)))))))))) ∧ (n19 = (n21 * n20)))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))))))))))))))) ∧ ((n10 + n13) = (n11 + (n12 + n14)))))))))) → (((n10 * n11) = 0) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n9))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)))) ∧ (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n9) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n9) * n16))) + n13)))) ∧ (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n17) + n18) = n9)) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n5)))) ∧ (∃ n22 : Nat, (n4 = ((n22 * (Nat.succ ((Nat.succ n17) * n5))) + n20)))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n9)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n22) + n28) = (Nat.succ ((Nat.succ n9) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n9) * n27))) + n22)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ n17))) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n27))) + n23)))))))) ∧ ((((n23 = 0) → (n24 = 0)) ∧ ((∃ n26 : Nat, (((Nat.succ 0) + n26) = n23)) → (∃ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n26) + n27) = n23)) ∧ (((n23 * n24) + n26) = n22))))) ∧ ((((∃ n26 : Nat, (((Nat.succ (Nat.succ n9)) + n26) = n17)) → (n25 = 0)) ∧ ((∃ n26 : Nat, ((n17 + n26) = (Nat.succ n9))) → (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((n17 + n26) = (Nat.succ n9)) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = (Nat.succ n9))) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n31))) + n27)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n17)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n17) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n17) * n31))) + n28)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n26)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)))))))) ∧ (((n28 * n29) * n25) = n27))))))))))) ∧ (n21 = (n24 * n25)))))))))) ∧ (n19 = (n21 * n20)))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))))))))))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)))) ∧ (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n9) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n9) * n16))) + n14)))) ∧ (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n17) + n18) = n9)) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n7)))) ∧ (∃ n22 : Nat, (n6 = ((n22 * (Nat.succ ((Nat.succ n17) * n7))) + n20)))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n9)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n22) + n28) = (Nat.succ ((Nat.succ n9) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n9) * n27))) + n22)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ n17))) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n27))) + n23)))))))) ∧ ((((n23 = 0) → (n24 = 0)) ∧ ((∃ n26 : Nat, (((Nat.succ 0) + n26) = n23)) → (∃ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n26) + n27) = n23)) ∧ (((n23 * n24) + n26) = n22))))) ∧ ((((∃ n26 : Nat, (((Nat.succ (Nat.succ n9)) + n26) = n17)) → (n25 = 0)) ∧ ((∃ n26 : Nat, ((n17 + n26) = (Nat.succ n9))) → (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((n17 + n26) = (Nat.succ n9)) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = (Nat.succ n9))) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n31))) + n27)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n17)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n17) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n17) * n31))) + n28)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n26)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)))))))) ∧ (((n28 * n29) * n25) = n27))))))))))) ∧ (n21 = (n24 * n25)))))))))) ∧ (n19 = (n21 * n20)))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))))))))))))))) ∧ ((n10 + n13) = (n11 + (n12 + n14))))))))))))))))))))))))))) :=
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
