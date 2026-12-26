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
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
s 4
+ 42 2
v n5
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
* 23 25
s 51
= 50 52
imp 53 8
all 54
imp 55 8
* 2 52
+ 57 12
= 44 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 56 63
imp 64 8
s 44
v n11
* 66 67
s 68
= 50 69
imp 70 8
all 71
imp 72 8
v n12
* 2 69
+ 75 12
= 74 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 73 81
imp 82 8
s 1
+ 84 2
= 85 6
imp 86 8
all 87
imp 88 8
+ 13 1
= 12 90
imp 91 8
all 92
imp 93 8
imp 94 8
imp 89 95
imp 96 8
v n18
= 50 98
imp 99 8
all 100
imp 101 8
* 49 22
s 103
= 43 104
imp 105 8
all 106
imp 107 8
* 2 104
+ 109 4
= 25 110
imp 111 8
all 112
imp 113 8
imp 114 8
imp 108 115
imp 116 8
* 49 4
s 118
+ 119 2
s 49
* 121 22
s 122
= 120 123
imp 124 8
all 125
imp 126 8
* 2 123
+ 128 118
= 25 129
imp 130 8
all 131
imp 132 8
imp 133 8
imp 127 134
imp 135 8
imp 117 136
imp 102 137
all 138
all 139
v n6
s 141
+ 142 2
v n16
s 144
* 145 4
s 146
= 143 147
imp 148 8
all 149
imp 150 8
* 2 147
+ 152 141
= 12 153
imp 154 8
all 155
imp 156 8
imp 157 8
imp 151 158
imp 159 8
imp 160 8
imp 140 161
imp 162 8
imp 163 8
imp 97 164
imp 165 8
imp 166 8
all 167
imp 168 8
imp 169 8
all 170
imp 171 8
v n13
s 173
= 50 174
imp 175 8
all 176
imp 177 8
imp 178 137
all 179
all 180
+ 66 2
s 67
s 183
* 184 4
s 185
= 182 186
imp 187 8
all 188
imp 189 8
* 2 186
+ 191 44
= 12 192
imp 193 8
all 194
imp 195 8
imp 196 8
imp 190 197
imp 198 8
imp 199 8
imp 181 200
imp 201 8
imp 202 8
imp 97 203
imp 204 8
imp 205 8
all 206
imp 207 8
imp 208 8
all 209
imp 210 8
= 12 0
= 4 0
imp 212 213
= 3 22
imp 215 8
all 216
imp 217 8
= 43 25
imp 219 8
all 220
imp 221 8
* 22 12
+ 223 2
= 224 25
imp 225 8
imp 222 226
imp 227 8
imp 228 8
all 229
imp 230 8
imp 218 231
imp 232 8
imp 214 233
imp 234 8
v n14
s 236
s 237
+ 238 2
v n9
= 239 240
imp 241 8
all 242
imp 243 8
= 2 0
imp 244 245
+ 240 2
= 247 237
imp 248 8
all 249
imp 250 8
+ 74 22
v n17
s 253
= 252 254
v n22
s 256
= 50 257
imp 258 8
all 259
imp 260 8
imp 261 137
all 262
all 263
v n20
s 265
s 266
* 267 4
s 268
= 182 269
imp 270 8
all 271
imp 272 8
* 2 269
+ 274 44
= 12 275
imp 276 8
all 277
imp 278 8
imp 279 8
imp 273 280
imp 281 8
imp 282 8
imp 264 283
imp 284 8
imp 285 8
imp 97 286
imp 287 8
imp 288 8
all 289
imp 290 8
imp 291 8
all 292
imp 293 8
= 50 253
imp 295 8
all 296
imp 297 8
imp 298 137
all 299
all 300
+ 26 2
v n15
s 303
* 304 4
s 305
= 302 306
imp 307 8
all 308
imp 309 8
* 2 306
+ 311 25
= 12 312
imp 313 8
all 314
imp 315 8
imp 316 8
imp 310 317
imp 318 8
imp 319 8
imp 301 320
imp 321 8
imp 322 8
imp 97 323
imp 324 8
imp 325 8
all 326
imp 327 8
imp 328 8
all 329
imp 330 8
v n8
= 50 332
imp 333 8
all 334
imp 335 8
imp 336 137
all 337
all 338
* 142 4
s 340
= 24 341
imp 342 8
all 343
imp 344 8
* 2 341
+ 346 22
= 12 347
imp 348 8
all 349
imp 350 8
imp 351 8
imp 345 352
imp 353 8
imp 354 8
imp 339 355
imp 356 8
imp 357 8
imp 97 358
imp 359 8
imp 360 8
all 361
imp 362 8
imp 363 8
all 364
imp 365 8
* 4 2
* 367 25
= 368 12
imp 369 8
imp 366 370
imp 371 8
imp 372 8
imp 331 373
imp 374 8
imp 375 8
imp 294 376
imp 377 8
imp 378 8
imp 255 379
imp 380 8
imp 381 8
all 382
imp 383 8
imp 384 8
all 385
imp 386 8
imp 387 8
all 388
imp 389 8
imp 390 8
all 391
imp 392 8
imp 251 393
imp 394 8
imp 246 395
imp 396 8
= 25 367
imp 398 8
imp 397 399
imp 400 8
imp 401 8
imp 235 402
imp 403 8
imp 404 8
imp 211 405
imp 406 8
imp 407 8
imp 172 408
imp 409 8
imp 410 8
all 411
imp 412 8
imp 413 8
all 414
imp 415 8
imp 416 8
all 417
imp 418 8
imp 419 8
all 420
imp 421 8
* 2 4
= 12 423
imp 424 8
imp 422 425
imp 426 8
imp 427 8
imp 83 428
imp 429 8
imp 430 8
all 431
imp 432 8
imp 433 8
all 434
imp 435 8
+ 12 4
s 437
+ 438 2
s 23
* 440 25
s 441
= 439 442
imp 443 8
all 444
imp 445 8
* 2 442
+ 447 437
= 44 448
imp 449 8
all 450
imp 451 8
imp 452 8
imp 446 453
imp 454 8
imp 455 8
imp 436 456
imp 457 8
imp 458 8
imp 65 459
imp 460 8
imp 461 8
all 462
imp 463 8
imp 464 8
all 465
imp 466 8
imp 48 467
all 468
imp 469 8
imp 41 470
imp 471 8
imp 472 8
imp 21 473
imp 474 8
imp 475 8
all 476
imp 477 8
imp 478 8
all 479
imp 480 8
imp 481 8
all 482
imp 483 8
all 484
all 485
all 486
all 487
= 367 0
v n10
s 490
= 50 491
imp 492 8
all 493
imp 494 8
imp 495 137
all 496
all 497
s 332
s 499
* 500 4
s 501
= 182 502
imp 503 8
all 504
imp 505 8
* 2 502
+ 507 44
= 12 508
imp 509 8
all 510
imp 511 8
imp 512 8
imp 506 513
imp 514 8
imp 515 8
imp 498 516
imp 517 8
imp 518 8
imp 97 519
imp 520 8
imp 521 8
all 522
imp 523 8
imp 524 8
all 525
imp 526 8
* 499 4
s 528
= 302 529
imp 530 8
all 531
imp 532 8
* 2 529
+ 534 25
= 12 535
imp 536 8
all 537
imp 538 8
imp 539 8
imp 533 540
imp 541 8
= 43 240
imp 543 8
all 544
imp 545 8
* 66 144
s 547
= 50 548
imp 549 8
all 550
imp 551 8
* 2 548
+ 553 12
= 253 554
imp 555 8
all 556
imp 557 8
imp 558 8
imp 552 559
imp 560 8
v n21
= 50 562
imp 563 8
all 564
imp 565 8
imp 566 137
all 567
all 568
v n19
s 570
* 571 4
s 572
= 143 573
imp 574 8
all 575
imp 576 8
* 2 573
+ 578 141
= 12 579
imp 580 8
all 581
imp 582 8
imp 583 8
imp 577 584
imp 585 8
imp 586 8
imp 569 587
imp 588 8
imp 589 8
imp 97 590
imp 591 8
imp 592 8
all 593
imp 594 8
imp 595 8
all 596
imp 597 8
s 254
+ 599 2
= 600 240
imp 601 8
all 602
imp 603 8
imp 604 245
= 247 254
imp 606 8
all 607
imp 608 8
= 252 266
v n25
s 611
= 50 612
imp 613 8
all 614
imp 615 8
imp 616 137
all 617
all 618
v n23
s 620
s 621
* 622 4
s 623
= 182 624
imp 625 8
all 626
imp 627 8
* 2 624
+ 629 44
= 12 630
imp 631 8
all 632
imp 633 8
imp 634 8
imp 628 635
imp 636 8
imp 637 8
imp 619 638
imp 639 8
imp 640 8
imp 97 641
imp 642 8
imp 643 8
all 644
imp 645 8
imp 646 8
all 647
imp 648 8
imp 649 376
imp 650 8
imp 651 8
imp 610 652
imp 653 8
imp 654 8
all 655
imp 656 8
imp 657 8
all 658
imp 659 8
imp 660 8
all 661
imp 662 8
imp 663 8
all 664
imp 665 8
imp 609 666
imp 667 8
imp 605 668
imp 669 8
imp 670 399
imp 671 8
imp 672 8
imp 235 673
imp 674 8
imp 675 8
imp 211 676
imp 677 8
imp 678 8
imp 598 679
imp 680 8
imp 681 8
all 682
imp 683 8
imp 684 8
all 685
imp 686 8
imp 687 8
all 688
imp 689 8
imp 690 8
all 691
imp 692 8
imp 693 425
imp 694 8
imp 695 8
imp 561 696
imp 697 8
imp 698 8
all 699
imp 700 8
imp 701 8
all 702
imp 703 8
imp 704 456
imp 705 8
imp 706 8
imp 65 707
imp 708 8
imp 709 8
all 710
imp 711 8
imp 712 8
all 713
imp 714 8
imp 546 715
all 716
imp 717 8
imp 542 718
imp 719 8
imp 720 8
imp 21 721
imp 722 8
imp 723 8
all 724
imp 725 8
imp 726 8
all 727
imp 728 8
= 24 529
imp 730 8
all 731
imp 732 8
+ 534 22
= 12 734
imp 735 8
all 736
imp 737 8
imp 738 8
imp 733 739
imp 740 8
* 66 236
s 742
= 50 743
imp 744 8
all 745
imp 746 8
* 2 743
+ 748 12
= 303 749
imp 750 8
all 751
imp 752 8
imp 753 8
imp 747 754
imp 755 8
imp 756 696
imp 757 8
imp 758 8
all 759
imp 760 8
imp 761 8
all 762
imp 763 8
imp 764 456
imp 765 8
imp 766 8
imp 65 767
imp 768 8
imp 769 8
all 770
imp 771 8
imp 772 8
all 773
imp 774 8
imp 546 775
all 776
imp 777 8
imp 741 778
imp 779 8
imp 780 8
imp 21 781
imp 782 8
imp 783 8
all 784
imp 785 8
imp 786 8
all 787
imp 788 8
+ 25 4
+ 12 2
+ 22 791
= 790 792
imp 793 8
imp 789 794
imp 795 8
imp 796 8
imp 729 797
imp 798 8
imp 799 8
imp 527 800
imp 801 8
imp 802 8
all 803
imp 804 8
imp 805 8
all 806
imp 807 8
imp 808 8
all 809
imp 810 8
imp 811 8
imp 489 812
imp 813 8
imp 814 8
all 815
imp 816 8
imp 817 8
all 818
imp 819 8
all 820
all 821
all 822
all 823
all 824
imp 488 825"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 11 9
imp 105 95
all 106
imp 107 95
all 108
= 8 0
= 28 8
imp 111 95
all 112
imp 113 95
imp 110 114
all 115
all 116
v n3
+ 118 0
= 119 20
imp 120 95
all 121
imp 122 95
= 119 8
imp 124 95
all 125
imp 126 95
imp 114 127
imp 123 128
all 129
all 130
all 131
v n4
+ 133 0
= 134 118
imp 135 95
all 136
imp 137 95
+ 133 20
+ 139 0
+ 118 8
= 140 141
imp 142 95
all 143
imp 144 95
imp 114 145
imp 138 146
all 147
all 148
all 149
all 150
* 133 20
+ 152 0
* 118 8
= 153 154
imp 155 95
all 156
imp 157 95
imp 114 158
imp 138 159
all 160
all 161
all 162
all 163
+ 141 0
= 165 21
imp 166 95
all 167
imp 168 95
imp 169 123
all 170
all 171
all 172
s 20
+ 174 0
= 175 9
imp 176 95
all 177
imp 178 95
imp 114 179
all 180
all 181
= 10 8
imp 183 95
all 184
imp 185 95
imp 186 95
all 187
= 175 8
imp 189 95
all 190
imp 191 95
imp 110 95
imp 192 193
all 194
all 195
= 0 1
imp 197 95
s 0
= 8 199
imp 200 95
all 201
imp 202 95
imp 198 203
all 204
imp 114 95
= 11 20
imp 207 95
all 208
imp 209 95
imp 206 210
all 211
all 212
imp 193 192
imp 114 214
all 215
all 216
imp 210 110
imp 114 218
all 219
all 220
s 57
+ 222 0
* 57 8
s 224
= 223 225
imp 226 95
all 227
imp 228 95
* 0 225
+ 230 57
= 20 231
imp 232 95
all 233
imp 234 95
imp 235 95
imp 229 236
imp 237 95
= 175 1
imp 239 95
all 240
imp 241 95
* 174 118
s 243
= 10 244
imp 245 95
all 246
imp 247 95
* 0 244
+ 249 8
= 133 250
imp 251 95
all 252
imp 253 95
imp 254 95
imp 248 255
imp 256 95
* 174 8
s 258
+ 259 0
s 174
* 261 118
s 262
= 260 263
imp 264 95
all 265
imp 266 95
* 0 263
+ 268 258
= 133 269
imp 270 95
all 271
imp 272 95
imp 273 95
imp 267 274
imp 275 95
imp 257 276
imp 242 277
all 278
all 279
imp 238 95
imp 280 281
imp 282 95
imp 283 95
imp 238 284
imp 285 95
imp 286 95
all 287
imp 288 95
imp 289 95
all 290
imp 291 95
+ 57 0
= 293 9
imp 294 95
all 295
imp 296 95
all 297
= 293 20
imp 299 95
all 300
imp 301 95
= 293 8
imp 303 95
all 304
imp 305 95
= 293 75
imp 307 95
all 308
imp 309 95
imp 306 310
imp 302 311
all 312
all 313
* 118 0
= 315 20
imp 316 95
all 317
imp 318 95
= 315 75
imp 320 95
all 321
imp 322 95
imp 319 323
all 324
all 325
all 326
imp 179 114
all 328
all 329
= 28 75
imp 331 95
all 332
imp 333 95
imp 306 334
all 335
all 336
= 11 118
imp 338 95
all 339
imp 340 95
= 65 20
imp 342 95
all 343
imp 344 95
imp 341 345
imp 306 346
all 347
imp 127 95
imp 348 349
imp 350 95
imp 351 95
imp 306 352
imp 353 95
imp 354 95
all 355
imp 356 95
all 357
all 358
s 118
= 10 360
imp 361 95
all 362
imp 363 95
* 360 0
+ 365 8
= 366 20
imp 367 95
all 368
imp 369 95
imp 370 95
imp 364 371
imp 372 95
imp 373 95
all 374
imp 375 95
all 376
all 377
* 244 0
+ 379 8
= 380 133
imp 381 95
all 382
imp 383 95
imp 384 95
imp 248 385
imp 386 95
imp 387 257
all 388
all 389
all 390
all 391
imp 257 95
all 393
imp 394 95
all 395
all 396
all 397
imp 306 203
all 399
* 8 8
* 8 401
s 402
= 64 403
imp 404 95
all 405
imp 406 95
imp 306 407
all 408
* 118 20
* 410 65
* 154 76
= 411 412
all 413
all 414
all 415
all 416
= 293 133
imp 418 95
all 419
imp 420 95
= 11 133
imp 422 95
all 423
imp 424 95
v n5
= 65 426
imp 427 95
all 428
imp 429 95
imp 425 430
imp 306 431
all 432
= 28 118
imp 434 95
all 435
imp 436 95
= 10 20
imp 438 95
all 439
imp 440 95
* 174 426
s 442
* 443 8
* 360 426
s 445
* 446 0
s 447
= 444 448
imp 449 95
all 450
imp 451 95
imp 452 95
all 453
imp 454 95
imp 441 455
imp 437 456
imp 433 457
imp 421 458
all 459
all 460
all 461
all 462
s 76
* 8 464
+ 465 0
* 20 466
s 467
s 75
* 469 464
= 468 470
all 471
all 472
all 473
= 65 118
imp 475 95
all 476
imp 477 95
imp 210 478
imp 306 479
all 480
= 10 118
imp 482 95
all 483
imp 484 95
* 9 133
s 486
* 487 0
* 360 133
s 489
* 490 20
s 491
= 488 492
imp 493 95
all 494
imp 495 95
imp 485 496
all 497
imp 498 95
all 499
imp 500 95
imp 481 501
imp 302 502
all 503
all 504
s 365
+ 410 8
* 506 507
+ 20 508
* 0 507
+ 510 20
* 511 360
+ 512 8
= 509 513
all 514
all 515
all 516
all 517
= 175 490
imp 519 95
all 520
imp 521 95
* 0 490
+ 523 20
= 426 524
imp 525 95
all 526
imp 527 95
imp 528 95
imp 522 529
imp 530 95
* 490 0
= 532 8
imp 533 95
all 534
imp 535 95
+ 426 8
= 537 524
imp 538 95
all 539
imp 540 95
imp 541 95
imp 522 542
imp 543 95
imp 536 544
imp 531 545
all 546
all 547
all 548
all 549
all 550
= 293 118
imp 552 95
all 553
imp 554 95
= 65 133
imp 556 95
all 557
imp 558 95
imp 341 559
imp 306 560
all 561
= 8 524
imp 563 95
all 564
imp 565 95
imp 566 95
imp 522 567
imp 568 95
= 175 426
imp 570 95
all 571
imp 572 95
v n6
* 174 574
s 575
= 10 576
imp 577 95
all 578
imp 579 95
v n7
* 0 576
+ 582 8
= 581 583
imp 584 95
all 585
imp 586 95
imp 587 95
imp 580 588
imp 589 95
= 118 583
imp 591 95
all 592
imp 593 95
imp 594 95
imp 580 595
imp 596 95
imp 590 597
imp 573 598
all 599
all 600
imp 601 95
imp 569 602
imp 603 95
imp 604 95
all 605
imp 606 95
imp 341 607
imp 562 608
imp 555 609
all 610
all 611
all 612
all 613
imp 257 425
all 615
all 616
all 617
all 618
imp 206 441
all 620
all 621
s 133
+ 623 0
s 426
= 624 625
imp 626 95
all 627
imp 628 95
* 623 8
+ 630 118
= 631 426
* 623 0
+ 633 20
= 634 426
imp 635 210
imp 632 636
imp 629 637
all 638
all 639
all 640
all 641
all 642
all 643
= 175 360
imp 645 95
all 646
imp 647 95
+ 365 20
= 649 133
imp 650 95
all 651
imp 652 95
imp 653 95
imp 648 654
imp 655 95
= 366 133
imp 657 95
all 658
imp 659 95
imp 660 95
imp 364 661
imp 662 95
imp 663 110
imp 656 664
all 665
all 666
all 667
all 668
imp 257 387
all 670
all 671
all 672
all 673
= 10 490
imp 675 95
all 676
imp 677 95
+ 523 8
= 426 679
imp 680 95
all 681
imp 682 95
imp 683 95
imp 678 684
imp 685 95
imp 686 110
imp 531 687
all 688
all 689
all 690
all 691
all 692
= 134 8
imp 694 95
all 695
imp 696 95
* 174 133
s 698
= 10 699
imp 700 95
all 701
imp 702 95
* 0 699
+ 704 8
= 118 705
imp 706 95
all 707
imp 708 95
imp 709 95
imp 703 710
imp 711 95
imp 590 712
imp 573 713
all 714
all 715
imp 716 95
all 717
imp 718 95
imp 697 719
imp 348 720
imp 306 721
all 722
all 723
all 724
all 725
+ 360 0
s 630
= 727 728
imp 729 95
all 730
imp 731 95
* 0 728
+ 733 118
= 20 734
imp 735 95
all 736
imp 737 95
imp 738 95
imp 732 739
imp 740 95
= 175 574
imp 742 95
all 743
imp 744 95
* 174 581
s 746
= 10 747
imp 748 95
all 749
imp 750 95
v n8
* 0 747
+ 753 8
= 752 754
imp 755 95
all 756
imp 757 95
imp 758 95
imp 751 759
imp 760 95
imp 761 257
imp 745 762
all 763
all 764
imp 765 95
imp 741 766
imp 767 95
imp 768 95
all 769
imp 770 95
imp 771 95
all 772
imp 773 95
all 774
all 775
all 776
all 777
* 174 752
s 779
= 10 780
imp 781 95
all 782
imp 783 95
v n9
* 0 780
+ 786 8
= 785 787
imp 788 95
all 789
imp 790 95
imp 791 95
imp 784 792
imp 793 95
imp 794 590
imp 573 795
all 796
all 797
= 175 118
imp 799 95
all 800
imp 801 95
= 426 705
imp 803 95
all 804
imp 805 95
imp 806 95
imp 703 807
imp 808 95
imp 809 590
imp 802 810
imp 798 811
all 812
all 813
all 814
all 815
all 816
all 817
all 818
imp 745 277
all 820
all 821
imp 741 95
imp 822 823
imp 824 95
imp 825 95
imp 238 826
imp 827 95
imp 828 95
all 829
imp 830 95
imp 831 95
all 832
imp 833 95
s 574
= 175 835
imp 836 95
all 837
imp 838 95
imp 839 277
all 840
all 841
* 623 118
s 843
+ 844 0
s 623
* 846 8
s 847
= 845 848
imp 849 95
all 850
imp 851 95
* 0 848
+ 853 843
= 20 854
imp 855 95
all 856
imp 857 95
imp 858 95
imp 852 859
imp 860 95
imp 861 95
imp 842 862
imp 863 95
imp 864 95
imp 238 865
imp 866 95
imp 867 95
all 868
imp 869 95
imp 870 95
all 871
imp 872 95
imp 834 873
all 874
all 875
imp 834 95
all 877
imp 878 95
all 879
= 293 225
imp 881 95
all 882
imp 883 95
+ 230 1
= 20 885
imp 886 95
all 887
imp 888 95
imp 889 95
imp 884 890
imp 891 95
= 10 426
imp 893 95
all 894
imp 895 95
v n11
* 625 897
s 898
= 175 899
imp 900 95
all 901
imp 902 95
v n12
* 0 899
+ 905 20
= 904 906
imp 907 95
all 908
imp 909 95
imp 910 95
imp 903 911
imp 912 95
v n18
= 175 914
imp 915 95
all 916
imp 917 95
imp 918 277
all 919
all 920
+ 835 0
v n16
s 923
* 924 8
s 925
= 922 926
imp 927 95
all 928
imp 929 95
* 0 926
+ 931 574
= 20 932
imp 933 95
all 934
imp 935 95
imp 936 95
imp 930 937
imp 938 95
imp 939 95
imp 921 940
imp 941 95
imp 942 95
imp 238 943
imp 944 95
imp 945 95
all 946
imp 947 95
imp 948 95
all 949
imp 950 95
v n13
s 952
= 175 953
imp 954 95
all 955
imp 956 95
imp 957 277
all 958
all 959
+ 625 0
s 897
s 962
* 963 8
s 964
= 961 965
imp 966 95
all 967
imp 968 95
* 0 965
+ 970 426
= 20 971
imp 972 95
all 973
imp 974 95
imp 975 95
imp 969 976
imp 977 95
imp 978 95
imp 960 979
imp 980 95
imp 981 95
imp 238 982
imp 983 95
imp 984 95
all 985
imp 986 95
imp 987 95
all 988
imp 989 95
= 20 1
= 8 1
imp 991 992
= 10 133
imp 994 95
all 995
imp 996 95
+ 410 0
= 998 133
imp 999 95
imp 997 1000
imp 1001 95
imp 1002 95
all 1003
imp 1004 95
imp 555 1005
imp 1006 95
imp 993 1007
imp 1008 95
v n14
s 1010
s 1011
+ 1012 0
= 1013 785
imp 1014 95
all 1015
imp 1016 95
imp 1017 197
+ 785 0
= 1019 1011
imp 1020 95
all 1021
imp 1022 95
+ 904 118
v n17
s 1025
= 1024 1026
v n22
s 1028
= 175 1029
imp 1030 95
all 1031
imp 1032 95
imp 1033 277
all 1034
all 1035
v n20
s 1037
s 1038
* 1039 8
s 1040
= 961 1041
imp 1042 95
all 1043
imp 1044 95
* 0 1041
+ 1046 426
= 20 1047
imp 1048 95
all 1049
imp 1050 95
imp 1051 95
imp 1045 1052
imp 1053 95
imp 1054 95
imp 1036 1055
imp 1056 95
imp 1057 95
imp 238 1058
imp 1059 95
imp 1060 95
all 1061
imp 1062 95
imp 1063 95
all 1064
imp 1065 95
= 175 1025
imp 1067 95
all 1068
imp 1069 95
imp 1070 277
all 1071
all 1072
v n15
s 1074
* 1075 8
s 1076
= 624 1077
imp 1078 95
all 1079
imp 1080 95
* 0 1077
+ 1082 133
= 20 1083
imp 1084 95
all 1085
imp 1086 95
imp 1087 95
imp 1081 1088
imp 1089 95
imp 1090 95
imp 1073 1091
imp 1092 95
imp 1093 95
imp 238 1094
imp 1095 95
imp 1096 95
all 1097
imp 1098 95
imp 1099 95
all 1100
imp 1101 95
= 175 752
imp 1103 95
all 1104
imp 1105 95
imp 1106 277
all 1107
all 1108
* 835 8
s 1110
= 727 1111
imp 1112 95
all 1113
imp 1114 95
* 0 1111
+ 1116 118
= 20 1117
imp 1118 95
all 1119
imp 1120 95
imp 1121 95
imp 1115 1122
imp 1123 95
imp 1124 95
imp 1109 1125
imp 1126 95
imp 1127 95
imp 238 1128
imp 1129 95
imp 1130 95
all 1131
imp 1132 95
imp 1133 95
all 1134
imp 1135 95
* 65 133
= 1137 20
imp 1138 95
imp 1136 1139
imp 1140 95
imp 1141 95
imp 1102 1142
imp 1143 95
imp 1144 95
imp 1066 1145
imp 1146 95
imp 1147 95
imp 1027 1148
imp 1149 95
imp 1150 95
all 1151
imp 1152 95
imp 1153 95
all 1154
imp 1155 95
imp 1156 95
all 1157
imp 1158 95
imp 1159 95
all 1160
imp 1161 95
imp 1023 1162
imp 1163 95
imp 1018 1164
imp 1165 95
= 133 65
imp 1167 95
imp 1166 1168
imp 1169 95
imp 1170 95
imp 1009 1171
imp 1172 95
imp 1173 95
imp 990 1174
imp 1175 95
imp 1176 95
imp 951 1177
imp 1178 95
imp 1179 95
all 1180
imp 1181 95
imp 1182 95
all 1183
imp 1184 95
imp 1185 95
all 1186
imp 1187 95
imp 1188 95
all 1189
imp 1190 95
= 20 70
imp 1192 95
imp 1191 1193
imp 1194 95
imp 1195 95
imp 913 1196
imp 1197 95
imp 1198 95
all 1199
imp 1200 95
imp 1201 95
all 1202
imp 1203 95
s 21
+ 1205 0
s 360
* 1207 133
s 1208
= 1206 1209
imp 1210 95
all 1211
imp 1212 95
* 0 1209
+ 1214 21
= 426 1215
imp 1216 95
all 1217
imp 1218 95
imp 1219 95
imp 1213 1220
imp 1221 95
imp 1222 95
imp 1204 1223
imp 1224 95
imp 1225 95
imp 531 1226
imp 1227 95
imp 1228 95
all 1229
imp 1230 95
imp 1231 95
all 1232
imp 1233 95
imp 896 1234
all 1235
imp 1236 95
imp 741 1237
imp 1238 95
imp 1239 95
imp 892 1240
imp 1241 95
imp 1242 95
all 1243
imp 1244 95
imp 1245 95
all 1246
imp 1247 95
imp 1248 95
all 1249
imp 1250 95
all 1251
all 1252
all 1253
all 1254
imp 1255 1255
= 65 1
= 119 21
imp 1258 95
imp 1257 1259
imp 1260 95
imp 1261 95
all 1262
imp 1263 95
imp 1264 95
all 1265
imp 1266 95
all 1267
all 1268
= 727 848
imp 1270 95
all 1271
imp 1272 95
+ 853 118
= 20 1274
imp 1275 95
all 1276
imp 1277 95
imp 1278 95
imp 1273 1279
imp 1280 95
imp 1281 95
imp 842 1282
imp 1283 95
imp 1284 95
imp 238 1285
imp 1286 95
imp 1287 95
all 1288
imp 1289 95
imp 1290 95
all 1291
imp 1292 95
imp 1293 95
all 1294
hyp
spec 879 199 1296
= 175 962
imp 1298 95
all 1299
imp 1300 95
imp 1301 277
all 1302
all 1303
s 785
s 1305
* 1306 8
s 1307
= 961 1308
imp 1309 95
all 1310
imp 1311 95
* 0 1308
+ 1313 426
= 20 1314
imp 1315 95
all 1316
imp 1317 95
imp 1318 95
imp 1312 1319
imp 1320 95
imp 1321 95
imp 1304 1322
imp 1323 95
imp 1324 95
imp 238 1325
imp 1326 95
imp 1327 95
all 1328
imp 1329 95
imp 1330 95
all 1331
imp 1332 95
* 1305 8
s 1334
= 624 1335
imp 1336 95
all 1337
imp 1338 95
* 0 1335
+ 1340 133
= 20 1341
imp 1342 95
all 1343
imp 1344 95
imp 1345 95
imp 1339 1346
imp 1347 95
v n10
= 10 1349
imp 1350 95
all 1351
imp 1352 95
* 625 1025
s 1354
= 175 1355
imp 1356 95
all 1357
imp 1358 95
* 0 1355
+ 1360 20
= 914 1361
imp 1362 95
all 1363
imp 1364 95
imp 1365 95
imp 1359 1366
imp 1367 95
= 175 1028
imp 1369 95
all 1370
imp 1371 95
imp 1372 277
all 1373
all 1374
* 1038 8
s 1376
= 922 1377
imp 1378 95
all 1379
imp 1380 95
* 0 1377
+ 1382 574
= 20 1383
imp 1384 95
all 1385
imp 1386 95
imp 1387 95
imp 1381 1388
imp 1389 95
imp 1390 95
imp 1375 1391
imp 1392 95
imp 1393 95
imp 238 1394
imp 1395 95
imp 1396 95
all 1397
imp 1398 95
imp 1399 95
all 1400
imp 1401 95
s 914
s 1403
+ 1404 0
= 1405 785
imp 1406 95
all 1407
imp 1408 95
imp 1409 197
= 1019 1403
imp 1411 95
all 1412
imp 1413 95
v n21
s 1415
= 1024 1416
v n26
s 1418
= 175 1419
imp 1420 95
all 1421
imp 1422 95
imp 1423 277
all 1424
all 1425
v n24
s 1427
s 1428
* 1429 8
s 1430
= 961 1431
imp 1432 95
all 1433
imp 1434 95
* 0 1431
+ 1436 426
= 20 1437
imp 1438 95
all 1439
imp 1440 95
imp 1441 95
imp 1435 1442
imp 1443 95
imp 1444 95
imp 1426 1445
imp 1446 95
imp 1447 95
imp 238 1448
imp 1449 95
imp 1450 95
all 1451
imp 1452 95
imp 1453 95
all 1454
imp 1455 95
imp 1456 1145
imp 1457 95
imp 1458 95
imp 1417 1459
imp 1460 95
imp 1461 95
all 1462
imp 1463 95
imp 1464 95
all 1465
imp 1466 95
imp 1467 95
all 1468
imp 1469 95
imp 1470 95
all 1471
imp 1472 95
imp 1414 1473
imp 1474 95
imp 1410 1475
imp 1476 95
imp 1477 1168
imp 1478 95
imp 1479 95
imp 1009 1480
imp 1481 95
imp 1482 95
imp 990 1483
imp 1484 95
imp 1485 95
imp 1402 1486
imp 1487 95
imp 1488 95
all 1489
imp 1490 95
imp 1491 95
all 1492
imp 1493 95
imp 1494 95
all 1495
imp 1496 95
imp 1497 95
all 1498
imp 1499 95
imp 1500 1193
imp 1501 95
imp 1502 95
imp 1368 1503
imp 1504 95
imp 1505 95
all 1506
imp 1507 95
imp 1508 95
all 1509
imp 1510 95
imp 1511 1223
imp 1512 95
imp 1513 95
imp 531 1514
imp 1515 95
imp 1516 95
all 1517
imp 1518 95
imp 1519 95
all 1520
imp 1521 95
imp 1353 1522
all 1523
imp 1524 95
imp 1348 1525
imp 1526 95
imp 1527 95
imp 892 1528
imp 1529 95
imp 1530 95
all 1531
imp 1532 95
imp 1533 95
all 1534
imp 1535 95
= 727 1335
imp 1537 95
all 1538
imp 1539 95
+ 1340 118
= 20 1541
imp 1542 95
all 1543
imp 1544 95
imp 1545 95
imp 1540 1546
imp 1547 95
* 625 1074
s 1549
= 175 1550
imp 1551 95
all 1552
imp 1553 95
* 0 1550
+ 1555 20
= 923 1556
imp 1557 95
all 1558
imp 1559 95
imp 1560 95
imp 1554 1561
imp 1562 95
imp 1563 1503
imp 1564 95
imp 1565 95
all 1566
imp 1567 95
imp 1568 95
all 1569
imp 1570 95
imp 1571 1223
imp 1572 95
imp 1573 95
imp 531 1574
imp 1575 95
imp 1576 95
all 1577
imp 1578 95
imp 1579 95
all 1580
imp 1581 95
imp 1353 1582
all 1583
imp 1584 95
imp 1548 1585
imp 1586 95
imp 1587 95
imp 892 1588
imp 1589 95
imp 1590 95
all 1591
imp 1592 95
imp 1593 95
all 1594
imp 1595 95
+ 133 8
+ 118 28
= 1597 1598
imp 1599 95
imp 1596 1600
imp 1601 95
imp 1602 95
imp 1536 1603
imp 1604 95
imp 1605 95
imp 1333 1606
imp 1607 95
imp 1608 95
all 1609
imp 1610 95
imp 1611 95
all 1612
imp 1613 95
imp 1614 95
all 1615
imp 1616 95
imp 1617 95
imp 1257 1618
imp 1619 95
imp 1620 95
all 1621
imp 1622 95
imp 1623 95
all 1624
imp 1625 95
* 625 8
s 1627
= 727 1628
imp 1629 95
all 1630
imp 1631 95
* 0 1628
+ 1633 118
= 20 1634
imp 1635 95
all 1636
imp 1637 95
imp 1638 95
imp 1632 1639
imp 1640 95
= 10 574
imp 1642 95
all 1643
imp 1644 95
* 625 952
s 1646
= 175 1647
imp 1648 95
all 1649
imp 1650 95
* 0 1647
+ 1652 20
= 1010 1653
imp 1654 95
all 1655
imp 1656 95
imp 1657 95
imp 1651 1658
imp 1659 95
imp 1660 1196
imp 1661 95
imp 1662 95
all 1663
imp 1664 95
imp 1665 95
all 1666
imp 1667 95
imp 1668 1223
imp 1669 95
imp 1670 95
imp 531 1671
imp 1672 95
imp 1673 95
all 1674
imp 1675 95
imp 1676 95
all 1677
imp 1678 95
imp 1645 1679
all 1680
imp 1681 95
imp 1641 1682
imp 1683 95
imp 1684 95
imp 892 1685
imp 1686 95
imp 1687 95
all 1688
imp 1689 95
imp 1690 95
all 1691
imp 1692 95
imp 1693 95
all 1694
* 625 1010
s 1696
= 175 1697
imp 1698 95
all 1699
imp 1700 95
* 0 1697
+ 1702 20
= 1074 1703
imp 1704 95
all 1705
imp 1706 95
imp 1707 95
imp 1701 1708
imp 1709 95
v n19
= 175 1711
imp 1712 95
all 1713
imp 1714 95
imp 1715 277
all 1716
all 1717
* 1026 8
s 1719
= 922 1720
imp 1721 95
all 1722
imp 1723 95
* 0 1720
+ 1725 574
= 20 1726
imp 1727 95
all 1728
imp 1729 95
imp 1730 95
imp 1724 1731
imp 1732 95
imp 1733 95
imp 1718 1734
imp 1735 95
imp 1736 95
imp 238 1737
imp 1738 95
imp 1739 95
all 1740
imp 1741 95
imp 1742 95
all 1743
imp 1744 95
s 1075
+ 1746 0
= 1747 785
imp 1748 95
all 1749
imp 1750 95
imp 1751 197
= 1019 1075
imp 1753 95
all 1754
imp 1755 95
= 1024 1403
v n23
s 1758
= 175 1759
imp 1760 95
all 1761
imp 1762 95
imp 1763 277
all 1764
all 1765
s 1416
* 1767 8
s 1768
= 961 1769
imp 1770 95
all 1771
imp 1772 95
* 0 1769
+ 1774 426
= 20 1775
imp 1776 95
all 1777
imp 1778 95
imp 1779 95
imp 1773 1780
imp 1781 95
imp 1782 95
imp 1766 1783
imp 1784 95
imp 1785 95
imp 238 1786
imp 1787 95
imp 1788 95
all 1789
imp 1790 95
imp 1791 95
all 1792
imp 1793 95
imp 1794 1145
imp 1795 95
imp 1796 95
imp 1757 1797
imp 1798 95
imp 1799 95
all 1800
imp 1801 95
imp 1802 95
all 1803
imp 1804 95
imp 1805 95
all 1806
imp 1807 95
imp 1808 95
all 1809
imp 1810 95
imp 1756 1811
imp 1812 95
imp 1752 1813
imp 1814 95
imp 1815 1168
imp 1816 95
imp 1817 95
imp 1009 1818
imp 1819 95
imp 1820 95
imp 990 1821
imp 1822 95
imp 1823 95
imp 1745 1824
imp 1825 95
imp 1826 95
all 1827
imp 1828 95
imp 1829 95
all 1830
imp 1831 95
imp 1832 95
all 1833
imp 1834 95
imp 1835 95
all 1836
imp 1837 95
imp 1838 1193
imp 1839 95
imp 1840 95
imp 1710 1841
imp 1842 95
imp 1843 95
all 1844
imp 1845 95
imp 1846 95
all 1847
imp 1848 95
imp 1849 1223
imp 1850 95
imp 1851 95
imp 531 1852
imp 1853 95
imp 1854 95
all 1855
imp 1856 95
imp 1857 95
all 1858
imp 1859 95
imp 896 1860
all 1861
imp 1862 95
imp 741 1863
imp 1864 95
imp 1865 95
imp 892 1866
imp 1867 95
imp 1868 95
all 1869
imp 1870 95
imp 1871 95
all 1872
imp 1873 95
imp 1874 95
all 1875
imp 1876 95
imp 1563 1196
imp 1878 95
imp 1879 95
all 1880
imp 1881 95
imp 1882 95
all 1883
imp 1884 95
imp 1885 1223
imp 1886 95
imp 1887 95
imp 531 1888
imp 1889 95
imp 1890 95
all 1891
imp 1892 95
imp 1893 95
all 1894
imp 1895 95
imp 896 1896
all 1897
imp 1898 95
imp 741 1899
imp 1900 95
imp 1901 95
imp 892 1902
imp 1903 95
imp 1904 95
all 1905
imp 1906 95
imp 1907 95
all 1908
imp 1909 95
imp 1910 95
all 1911
imp 1912 95
all 1913
= 1025 906
imp 1915 95
all 1916
imp 1917 95
imp 1918 95
imp 903 1919
imp 1920 95
imp 1921 1196
imp 1922 95
imp 1923 95
all 1924
imp 1925 95
imp 1926 95
all 1927
imp 1928 95
imp 1929 1223
imp 1930 95
imp 1931 95
imp 531 1932
imp 1933 95
imp 1934 95
all 1935
imp 1936 95
imp 1937 95
all 1938
imp 1939 95
imp 896 1940
all 1941
imp 1942 95
imp 741 1943
imp 1944 95
imp 1945 95
imp 892 1946
imp 1947 95
imp 1948 95
all 1949
imp 1950 95
imp 1951 95
all 1952
imp 1953 95
imp 1954 95
all 1955
imp 1956 95
all 1957
all 1958
mp 1255 1296 1296
spec 1254 426 1960
spec 1959 133 1961
spec 1914 8 1962
spec 1877 8 1963
s 904
= 175 1965
imp 1966 95
all 1967
imp 1968 95
imp 1969 277
all 1970
all 1971
s 1349
s 1973
* 1974 8
s 1975
= 961 1976
imp 1977 95
all 1978
imp 1979 95
* 0 1976
+ 1981 426
= 20 1982
imp 1983 95
all 1984
imp 1985 95
imp 1986 95
imp 1980 1987
imp 1988 95
imp 1989 95
imp 1972 1990
imp 1991 95
imp 1992 95
imp 238 1993
imp 1994 95
imp 1995 95
all 1996
imp 1997 95
imp 1998 95
all 1999
imp 2000 95
* 1973 8
s 2002
= 624 2003
imp 2004 95
all 2005
imp 2006 95
* 0 2003
+ 2008 133
= 20 2009
imp 2010 95
all 2011
imp 2012 95
imp 2013 95
imp 2007 2014
imp 2015 95
= 10 897
imp 2017 95
all 2018
imp 2019 95
* 625 914
s 2021
= 175 2022
imp 2023 95
all 2024
imp 2025 95
* 0 2022
+ 2027 20
= 1711 2028
imp 2029 95
all 2030
imp 2031 95
imp 2032 95
imp 2026 2033
imp 2034 95
= 175 1758
imp 2036 95
all 2037
imp 2038 95
imp 2039 277
all 2040
all 2041
* 1416 8
s 2043
= 922 2044
imp 2045 95
all 2046
imp 2047 95
* 0 2044
+ 2049 574
= 20 2050
imp 2051 95
all 2052
imp 2053 95
imp 2054 95
imp 2048 2055
imp 2056 95
imp 2057 95
imp 2042 2058
imp 2059 95
imp 2060 95
imp 238 2061
imp 2062 95
imp 2063 95
all 2064
imp 2065 95
imp 2066 95
all 2067
imp 2068 95
s 1711
s 2070
+ 2071 0
= 2072 785
imp 2073 95
all 2074
imp 2075 95
imp 2076 197
= 1019 2070
imp 2078 95
all 2079
imp 2080 95
= 1024 1029
v n27
s 2083
= 175 2084
imp 2085 95
all 2086
imp 2087 95
imp 2088 277
all 2089
all 2090
v n25
s 2092
s 2093
* 2094 8
s 2095
= 961 2096
imp 2097 95
all 2098
imp 2099 95
* 0 2096
+ 2101 426
= 20 2102
imp 2103 95
all 2104
imp 2105 95
imp 2106 95
imp 2100 2107
imp 2108 95
imp 2109 95
imp 2091 2110
imp 2111 95
imp 2112 95
imp 238 2113
imp 2114 95
imp 2115 95
all 2116
imp 2117 95
imp 2118 95
all 2119
imp 2120 95
imp 2121 1145
imp 2122 95
imp 2123 95
imp 2082 2124
imp 2125 95
imp 2126 95
all 2127
imp 2128 95
imp 2129 95
all 2130
imp 2131 95
imp 2132 95
all 2133
imp 2134 95
imp 2135 95
all 2136
imp 2137 95
imp 2081 2138
imp 2139 95
imp 2077 2140
imp 2141 95
imp 2142 1168
imp 2143 95
imp 2144 95
imp 1009 2145
imp 2146 95
imp 2147 95
imp 990 2148
imp 2149 95
imp 2150 95
imp 2069 2151
imp 2152 95
imp 2153 95
all 2154
imp 2155 95
imp 2156 95
all 2157
imp 2158 95
imp 2159 95
all 2160
imp 2161 95
imp 2162 95
all 2163
imp 2164 95
imp 2165 1193
imp 2166 95
imp 2167 95
imp 2035 2168
imp 2169 95
imp 2170 95
all 2171
imp 2172 95
imp 2173 95
all 2174
imp 2175 95
imp 2176 1223
imp 2177 95
imp 2178 95
imp 531 2179
imp 2180 95
imp 2181 95
all 2182
imp 2183 95
imp 2184 95
all 2185
imp 2186 95
imp 2020 2187
all 2188
imp 2189 95
imp 2016 2190
imp 2191 95
imp 2192 95
imp 892 2193
imp 2194 95
imp 2195 95
all 2196
imp 2197 95
imp 2198 95
all 2199
imp 2200 95
= 727 2003
imp 2202 95
all 2203
imp 2204 95
+ 2008 118
= 20 2206
imp 2207 95
all 2208
imp 2209 95
imp 2210 95
imp 2205 2211
imp 2212 95
* 625 923
s 2214
= 175 2215
imp 2216 95
all 2217
imp 2218 95
* 0 2215
+ 2220 20
= 1025 2221
imp 2222 95
all 2223
imp 2224 95
imp 2225 95
imp 2219 2226
imp 2227 95
imp 2228 2168
imp 2229 95
imp 2230 95
all 2231
imp 2232 95
imp 2233 95
all 2234
imp 2235 95
imp 2236 1223
imp 2237 95
imp 2238 95
imp 531 2239
imp 2240 95
imp 2241 95
all 2242
imp 2243 95
imp 2244 95
all 2245
imp 2246 95
imp 2020 2247
all 2248
imp 2249 95
imp 2213 2250
imp 2251 95
imp 2252 95
imp 892 2253
imp 2254 95
imp 2255 95
all 2256
imp 2257 95
imp 2258 95
all 2259
imp 2260 95
imp 2261 1600
imp 2262 95
imp 2263 95
imp 2201 2264
imp 2265 95
imp 2266 95
imp 2001 2267
imp 2268 95
imp 2269 95
all 2270
imp 2271 95
imp 2272 95
all 2273
imp 2274 95
imp 2275 95
all 2276
imp 2277 95
imp 2278 95
imp 1257 2279
imp 2280 95
imp 2281 95
all 2282
imp 2283 95
imp 2284 95
all 2285
imp 2286 95
= 10 581
imp 2288 95
all 2289
imp 2290 95
* 625 904
s 2292
= 175 2293
imp 2294 95
all 2295
imp 2296 95
* 0 2293
+ 2298 20
= 952 2299
imp 2300 95
all 2301
imp 2302 95
imp 2303 95
imp 2297 2304
imp 2305 95
imp 2306 1841
imp 2307 95
imp 2308 95
all 2309
imp 2310 95
imp 2311 95
all 2312
imp 2313 95
imp 2314 1223
imp 2315 95
imp 2316 95
imp 531 2317
imp 2318 95
imp 2319 95
all 2320
imp 2321 95
imp 2322 95
all 2323
imp 2324 95
imp 2291 2325
all 2326
imp 2327 95
imp 1124 2328
imp 2329 95
imp 2330 95
imp 892 2331
imp 2332 95
imp 2333 95
all 2334
imp 2335 95
imp 2336 95
all 2337
imp 2338 95
imp 2339 95
all 2340
= 175 1037
imp 2342 95
all 2343
imp 2344 95
imp 2345 277
all 2346
all 2347
* 1403 8
s 2349
= 922 2350
imp 2351 95
all 2352
imp 2353 95
* 0 2350
+ 2355 574
= 20 2356
imp 2357 95
all 2358
imp 2359 95
imp 2360 95
imp 2354 2361
imp 2362 95
imp 2363 95
imp 2348 2364
imp 2365 95
imp 2366 95
imp 238 2367
imp 2368 95
imp 2369 95
all 2370
imp 2371 95
imp 2372 95
all 2373
imp 2374 95
s 924
+ 2376 0
= 2377 785
imp 2378 95
all 2379
imp 2380 95
imp 2381 197
= 1019 924
imp 2383 95
all 2384
imp 2385 95
= 1024 2070
= 175 1428
imp 2388 95
all 2389
imp 2390 95
imp 2391 277
all 2392
all 2393
s 1029
* 2395 8
s 2396
= 961 2397
imp 2398 95
all 2399
imp 2400 95
* 0 2397
+ 2402 426
= 20 2403
imp 2404 95
all 2405
imp 2406 95
imp 2407 95
imp 2401 2408
imp 2409 95
imp 2410 95
imp 2394 2411
imp 2412 95
imp 2413 95
imp 238 2414
imp 2415 95
imp 2416 95
all 2417
imp 2418 95
imp 2419 95
all 2420
imp 2421 95
imp 2422 1145
imp 2423 95
imp 2424 95
imp 2387 2425
imp 2426 95
imp 2427 95
all 2428
imp 2429 95
imp 2430 95
all 2431
imp 2432 95
imp 2433 95
all 2434
imp 2435 95
imp 2436 95
all 2437
imp 2438 95
imp 2386 2439
imp 2440 95
imp 2382 2441
imp 2442 95
imp 2443 1168
imp 2444 95
imp 2445 95
imp 1009 2446
imp 2447 95
imp 2448 95
imp 990 2449
imp 2450 95
imp 2451 95
imp 2375 2452
imp 2453 95
imp 2454 95
all 2455
imp 2456 95
imp 2457 95
all 2458
imp 2459 95
imp 2460 95
all 2461
imp 2462 95
imp 2463 95
all 2464
imp 2465 95
imp 2466 1193
imp 2467 95
imp 2468 95
imp 1660 2469
imp 2470 95
imp 2471 95
all 2472
imp 2473 95
imp 2474 95
all 2475
imp 2476 95
imp 2477 1223
imp 2478 95
imp 2479 95
imp 531 2480
imp 2481 95
imp 2482 95
all 2483
imp 2484 95
imp 2485 95
all 2486
imp 2487 95
imp 896 2488
all 2489
imp 2490 95
imp 741 2491
imp 2492 95
imp 2493 95
imp 892 2494
imp 2495 95
imp 2496 95
all 2497
imp 2498 95
imp 2499 95
all 2500
imp 2501 95
imp 2502 95
all 2503
imp 2504 95
imp 1710 1196
imp 2506 95
imp 2507 95
all 2508
imp 2509 95
imp 2510 95
all 2511
imp 2512 95
imp 2513 1223
imp 2514 95
imp 2515 95
imp 531 2516
imp 2517 95
imp 2518 95
all 2519
imp 2520 95
imp 2521 95
all 2522
imp 2523 95
imp 896 2524
all 2525
imp 2526 95
imp 741 2527
imp 2528 95
imp 2529 95
imp 892 2530
imp 2531 95
imp 2532 95
all 2533
imp 2534 95
imp 2535 95
all 2536
imp 2537 95
imp 2538 95
all 2539
imp 2540 95
all 2541
= 923 906
imp 2543 95
all 2544
imp 2545 95
imp 2546 95
imp 903 2547
imp 2548 95
imp 2549 1196
imp 2550 95
imp 2551 95
all 2552
imp 2553 95
imp 2554 95
all 2555
imp 2556 95
imp 2557 1223
imp 2558 95
imp 2559 95
imp 531 2560
imp 2561 95
imp 2562 95
all 2563
imp 2564 95
imp 2565 95
all 2566
imp 2567 95
imp 896 2568
all 2569
imp 2570 95
imp 741 2571
imp 2572 95
imp 2573 95
imp 892 2574
imp 2575 95
imp 2576 95
all 2577
imp 2578 95
imp 2579 95
all 2580
imp 2581 95
imp 2582 95
all 2583
imp 2584 95
all 2585
all 2586
spec 1254 133 1960
spec 2587 118 2588
spec 2542 20 2589
spec 2505 20 2590
* 962 8
s 2592
= 624 2593
imp 2594 95
all 2595
imp 2596 95
* 0 2593
+ 2598 133
= 20 2599
imp 2600 95
all 2601
imp 2602 95
imp 2603 95
imp 2597 2604
imp 2605 95
= 10 904
imp 2607 95
all 2608
imp 2609 95
* 625 1711
s 2611
= 175 2612
imp 2613 95
all 2614
imp 2615 95
* 0 2612
+ 2617 20
= 1037 2618
imp 2619 95
all 2620
imp 2621 95
imp 2622 95
imp 2616 2623
imp 2624 95
= 175 1427
imp 2626 95
all 2627
imp 2628 95
imp 2629 277
all 2630
all 2631
* 1029 8
s 2633
= 922 2634
imp 2635 95
all 2636
imp 2637 95
* 0 2634
+ 2639 574
= 20 2640
imp 2641 95
all 2642
imp 2643 95
imp 2644 95
imp 2638 2645
imp 2646 95
imp 2647 95
imp 2632 2648
imp 2649 95
imp 2650 95
imp 238 2651
imp 2652 95
imp 2653 95
all 2654
imp 2655 95
imp 2656 95
all 2657
imp 2658 95
+ 1039 0
= 2660 785
imp 2661 95
all 2662
imp 2663 95
imp 2664 197
= 1019 1038
imp 2666 95
all 2667
imp 2668 95
= 1024 1759
v n28
s 2671
= 175 2672
imp 2673 95
all 2674
imp 2675 95
imp 2676 277
all 2677
all 2678
s 1419
* 2680 8
s 2681
= 961 2682
imp 2683 95
all 2684
imp 2685 95
* 0 2682
+ 2687 426
= 20 2688
imp 2689 95
all 2690
imp 2691 95
imp 2692 95
imp 2686 2693
imp 2694 95
imp 2695 95
imp 2679 2696
imp 2697 95
imp 2698 95
imp 238 2699
imp 2700 95
imp 2701 95
all 2702
imp 2703 95
imp 2704 95
all 2705
imp 2706 95
imp 2707 1145
imp 2708 95
imp 2709 95
imp 2670 2710
imp 2711 95
imp 2712 95
all 2713
imp 2714 95
imp 2715 95
all 2716
imp 2717 95
imp 2718 95
all 2719
imp 2720 95
imp 2721 95
all 2722
imp 2723 95
imp 2669 2724
imp 2725 95
imp 2665 2726
imp 2727 95
imp 2728 1168
imp 2729 95
imp 2730 95
imp 1009 2731
imp 2732 95
imp 2733 95
imp 990 2734
imp 2735 95
imp 2736 95
imp 2659 2737
imp 2738 95
imp 2739 95
all 2740
imp 2741 95
imp 2742 95
all 2743
imp 2744 95
imp 2745 95
all 2746
imp 2747 95
imp 2748 95
all 2749
imp 2750 95
imp 2751 1193
imp 2752 95
imp 2753 95
imp 2625 2754
imp 2755 95
imp 2756 95
all 2757
imp 2758 95
imp 2759 95
all 2760
imp 2761 95
imp 2762 1223
imp 2763 95
imp 2764 95
imp 531 2765
imp 2766 95
imp 2767 95
all 2768
imp 2769 95
imp 2770 95
all 2771
imp 2772 95
imp 2610 2773
all 2774
imp 2775 95
imp 2606 2776
imp 2777 95
imp 2778 95
imp 892 2779
imp 2780 95
imp 2781 95
all 2782
imp 2783 95
imp 2784 95
all 2785
imp 2786 95
= 727 2593
imp 2788 95
all 2789
imp 2790 95
+ 2598 118
= 20 2792
imp 2793 95
all 2794
imp 2795 95
imp 2796 95
imp 2791 2797
imp 2798 95
imp 1368 2754
imp 2800 95
imp 2801 95
all 2802
imp 2803 95
imp 2804 95
all 2805
imp 2806 95
imp 2807 1223
imp 2808 95
imp 2809 95
imp 531 2810
imp 2811 95
imp 2812 95
all 2813
imp 2814 95
imp 2815 95
all 2816
imp 2817 95
imp 2610 2818
all 2819
imp 2820 95
imp 2799 2821
imp 2822 95
imp 2823 95
imp 892 2824
imp 2825 95
imp 2826 95
all 2827
imp 2828 95
imp 2829 95
all 2830
imp 2831 95
imp 2832 1600
imp 2833 95
imp 2834 95
imp 2787 2835
imp 2836 95
imp 2837 95
imp 990 2838
imp 2839 95
imp 2840 95
all 2841
imp 2842 95
imp 2843 95
all 2844
imp 2845 95
imp 2846 95
all 2847
imp 2848 95
imp 2849 95
imp 1257 2850
imp 2851 95
imp 2852 95
all 2853
imp 2854 95
imp 2855 95
all 2856
imp 2857 95
imp 1257 143
imp 2859 95
imp 2860 95
all 2861
imp 2862 95
imp 2863 95
all 2864
+ 426 118
+ 2866 0
= 2867 21
imp 2868 95
imp 1257 2869
imp 2870 95
imp 2871 95
all 2872
imp 2873 95
imp 2874 95
all 2875
imp 2876 95
spec 1268 28 1296
spec 2877 8 2878
= 175 1011
imp 2880 95
all 2881
imp 2882 95
imp 2883 277
all 2884
all 2885
s 1965
* 2887 8
s 2888
= 961 2889
imp 2890 95
all 2891
imp 2892 95
* 0 2889
+ 2894 426
= 20 2895
imp 2896 95
all 2897
imp 2898 95
imp 2899 95
imp 2893 2900
imp 2901 95
imp 2902 95
imp 2886 2903
imp 2904 95
imp 2905 95
imp 238 2906
imp 2907 95
imp 2908 95
all 2909
imp 2910 95
imp 2911 95
all 2912
imp 2913 95
* 1965 8
s 2915
= 624 2916
imp 2917 95
all 2918
imp 2919 95
* 0 2916
+ 2921 133
= 20 2922
imp 2923 95
all 2924
imp 2925 95
imp 2926 95
imp 2920 2927
imp 2928 95
= 10 952
imp 2930 95
all 2931
imp 2932 95
* 625 1037
s 2934
= 175 2935
imp 2936 95
all 2937
imp 2938 95
* 0 2935
+ 2940 20
= 1415 2941
imp 2942 95
all 2943
imp 2944 95
imp 2945 95
imp 2939 2946
imp 2947 95
= 175 2092
imp 2949 95
all 2950
imp 2951 95
imp 2952 277
all 2953
all 2954
* 1759 8
s 2956
= 922 2957
imp 2958 95
all 2959
imp 2960 95
* 0 2957
+ 2962 574
= 20 2963
imp 2964 95
all 2965
imp 2966 95
imp 2967 95
imp 2961 2968
imp 2969 95
imp 2970 95
imp 2955 2971
imp 2972 95
imp 2973 95
imp 238 2974
imp 2975 95
imp 2976 95
all 2977
imp 2978 95
imp 2979 95
all 2980
imp 2981 95
+ 1767 0
= 2983 785
imp 2984 95
all 2985
imp 2986 95
imp 2987 197
= 1019 1416
imp 2989 95
all 2990
imp 2991 95
= 1024 1428
v n29
s 2994
= 175 2995
imp 2996 95
all 2997
imp 2998 95
imp 2999 277
all 3000
all 3001
s 2084
* 3003 8
s 3004
= 961 3005
imp 3006 95
all 3007
imp 3008 95
* 0 3005
+ 3010 426
= 20 3011
imp 3012 95
all 3013
imp 3014 95
imp 3015 95
imp 3009 3016
imp 3017 95
imp 3018 95
imp 3002 3019
imp 3020 95
imp 3021 95
imp 238 3022
imp 3023 95
imp 3024 95
all 3025
imp 3026 95
imp 3027 95
all 3028
imp 3029 95
imp 3030 1145
imp 3031 95
imp 3032 95
imp 2993 3033
imp 3034 95
imp 3035 95
all 3036
imp 3037 95
imp 3038 95
all 3039
imp 3040 95
imp 3041 95
all 3042
imp 3043 95
imp 3044 95
all 3045
imp 3046 95
imp 2992 3047
imp 3048 95
imp 2988 3049
imp 3050 95
imp 3051 1168
imp 3052 95
imp 3053 95
imp 1009 3054
imp 3055 95
imp 3056 95
imp 990 3057
imp 3058 95
imp 3059 95
imp 2982 3060
imp 3061 95
imp 3062 95
all 3063
imp 3064 95
imp 3065 95
all 3066
imp 3067 95
imp 3068 95
all 3069
imp 3070 95
imp 3071 95
all 3072
imp 3073 95
imp 3074 1193
imp 3075 95
imp 3076 95
imp 2948 3077
imp 3078 95
imp 3079 95
all 3080
imp 3081 95
imp 3082 95
all 3083
imp 3084 95
imp 3085 1223
imp 3086 95
imp 3087 95
imp 531 3088
imp 3089 95
imp 3090 95
all 3091
imp 3092 95
imp 3093 95
all 3094
imp 3095 95
imp 2933 3096
all 3097
imp 3098 95
imp 2929 3099
imp 3100 95
imp 3101 95
imp 892 3102
imp 3103 95
imp 3104 95
all 3105
imp 3106 95
imp 3107 95
all 3108
imp 3109 95
= 727 2916
imp 3111 95
all 3112
imp 3113 95
+ 2921 118
= 20 3115
imp 3116 95
all 3117
imp 3118 95
imp 3119 95
imp 3114 3120
imp 3121 95
imp 2035 3077
imp 3123 95
imp 3124 95
all 3125
imp 3126 95
imp 3127 95
all 3128
imp 3129 95
imp 3130 1223
imp 3131 95
imp 3132 95
imp 531 3133
imp 3134 95
imp 3135 95
all 3136
imp 3137 95
imp 3138 95
all 3139
imp 3140 95
imp 2933 3141
all 3142
imp 3143 95
imp 3122 3144
imp 3145 95
imp 3146 95
imp 892 3147
imp 3148 95
imp 3149 95
all 3150
imp 3151 95
imp 3152 95
all 3153
imp 3154 95
imp 3155 1600
imp 3156 95
imp 3157 95
imp 3110 3158
imp 3159 95
imp 3160 95
imp 2914 3161
imp 3162 95
imp 3163 95
all 3164
imp 3165 95
imp 3166 95
all 3167
imp 3168 95
imp 3169 95
all 3170
imp 3171 95
imp 3172 95
imp 1257 3173
imp 3174 95
imp 3175 95
all 3176
imp 3177 95
imp 3178 95
all 3179
imp 3180 95
= 175 1075
imp 3182 95
all 3183
imp 3184 95
imp 3185 277
all 3186
all 3187
s 953
* 3189 8
s 3190
= 961 3191
imp 3192 95
all 3193
imp 3194 95
* 0 3191
+ 3196 426
= 20 3197
imp 3198 95
all 3199
imp 3200 95
imp 3201 95
imp 3195 3202
imp 3203 95
imp 3204 95
imp 3188 3205
imp 3206 95
imp 3207 95
imp 238 3208
imp 3209 95
imp 3210 95
all 3211
imp 3212 95
imp 3213 95
all 3214
imp 3215 95
* 953 8
s 3217
= 624 3218
imp 3219 95
all 3220
imp 3221 95
* 0 3218
+ 3223 133
= 20 3224
imp 3225 95
all 3226
imp 3227 95
imp 3228 95
imp 3222 3229
imp 3230 95
= 10 1010
imp 3232 95
all 3233
imp 3234 95
* 625 1415
s 3236
= 175 3237
imp 3238 95
all 3239
imp 3240 95
* 0 3237
+ 3242 20
= 1028 3243
imp 3244 95
all 3245
imp 3246 95
imp 3247 95
imp 3241 3248
imp 3249 95
= 175 1418
imp 3251 95
all 3252
imp 3253 95
imp 3254 277
all 3255
all 3256
* 1428 8
s 3258
= 922 3259
imp 3260 95
all 3261
imp 3262 95
* 0 3259
+ 3264 574
= 20 3265
imp 3266 95
all 3267
imp 3268 95
imp 3269 95
imp 3263 3270
imp 3271 95
imp 3272 95
imp 3257 3273
imp 3274 95
imp 3275 95
imp 238 3276
imp 3277 95
imp 3278 95
all 3279
imp 3280 95
imp 3281 95
all 3282
imp 3283 95
+ 2395 0
= 3285 785
imp 3286 95
all 3287
imp 3288 95
imp 3289 197
= 1019 1029
imp 3291 95
all 3292
imp 3293 95
= 1024 2093
v n30
s 3296
= 175 3297
imp 3298 95
all 3299
imp 3300 95
imp 3301 277
all 3302
all 3303
s 2672
* 3305 8
s 3306
= 961 3307
imp 3308 95
all 3309
imp 3310 95
* 0 3307
+ 3312 426
= 20 3313
imp 3314 95
all 3315
imp 3316 95
imp 3317 95
imp 3311 3318
imp 3319 95
imp 3320 95
imp 3304 3321
imp 3322 95
imp 3323 95
imp 238 3324
imp 3325 95
imp 3326 95
all 3327
imp 3328 95
imp 3329 95
all 3330
imp 3331 95
imp 3332 1145
imp 3333 95
imp 3334 95
imp 3295 3335
imp 3336 95
imp 3337 95
all 3338
imp 3339 95
imp 3340 95
all 3341
imp 3342 95
imp 3343 95
all 3344
imp 3345 95
imp 3346 95
all 3347
imp 3348 95
imp 3294 3349
imp 3350 95
imp 3290 3351
imp 3352 95
imp 3353 1168
imp 3354 95
imp 3355 95
imp 1009 3356
imp 3357 95
imp 3358 95
imp 990 3359
imp 3360 95
imp 3361 95
imp 3284 3362
imp 3363 95
imp 3364 95
all 3365
imp 3366 95
imp 3367 95
all 3368
imp 3369 95
imp 3370 95
all 3371
imp 3372 95
imp 3373 95
all 3374
imp 3375 95
imp 3376 1193
imp 3377 95
imp 3378 95
imp 3250 3379
imp 3380 95
imp 3381 95
all 3382
imp 3383 95
imp 3384 95
all 3385
imp 3386 95
imp 3387 1223
imp 3388 95
imp 3389 95
imp 531 3390
imp 3391 95
imp 3392 95
all 3393
imp 3394 95
imp 3395 95
all 3396
imp 3397 95
imp 3235 3398
all 3399
imp 3400 95
imp 3231 3401
imp 3402 95
imp 3403 95
imp 892 3404
imp 3405 95
imp 3406 95
all 3407
imp 3408 95
imp 3409 95
all 3410
imp 3411 95
= 727 3218
imp 3413 95
all 3414
imp 3415 95
+ 3223 118
= 20 3417
imp 3418 95
all 3419
imp 3420 95
imp 3421 95
imp 3416 3422
imp 3423 95
imp 2625 3379
imp 3425 95
imp 3426 95
all 3427
imp 3428 95
imp 3429 95
all 3430
imp 3431 95
imp 3432 1223
imp 3433 95
imp 3434 95
imp 531 3435
imp 3436 95
imp 3437 95
all 3438
imp 3439 95
imp 3440 95
all 3441
imp 3442 95
imp 3235 3443
all 3444
imp 3445 95
imp 3424 3446
imp 3447 95
imp 3448 95
imp 892 3449
imp 3450 95
imp 3451 95
all 3452
imp 3453 95
imp 3454 95
all 3455
imp 3456 95
imp 3457 1600
imp 3458 95
imp 3459 95
imp 3412 3460
imp 3461 95
imp 3462 95
imp 3216 3463
imp 3464 95
imp 3465 95
all 3466
imp 3467 95
imp 3468 95
all 3469
imp 3470 95
imp 3471 95
all 3472
imp 3473 95
imp 3474 95
imp 1257 3475
imp 3476 95
imp 3477 95
all 3478
imp 3479 95
imp 3480 95
all 3481
imp 3482 95
= 76 1
= 537 1598
imp 3485 95
imp 3155 3486
imp 3487 95
imp 3488 95
imp 3110 3489
imp 3490 95
imp 3491 95
imp 2914 3492
imp 3493 95
imp 3494 95
all 3495
imp 3496 95
imp 3497 95
all 3498
imp 3499 95
imp 3500 95
all 3501
imp 3502 95
imp 3503 95
imp 3484 3504
imp 3505 95
imp 3506 95
all 3507
imp 3508 95
spec 3481 8 1296
spec 3507 0 1296
mp 1257 1296 1296
+ 1305 0
= 3513 1976
imp 3514 95
all 3515
imp 3516 95
+ 1981 785
= 20 3518
imp 3519 95
all 3520
imp 3521 95
imp 3522 95
imp 3517 3523
imp 3524 95
imp 3525 95
imp 1972 3526
imp 3527 95
imp 3528 95
imp 238 3529
imp 3530 95
imp 3531 95
all 3532
imp 3533 95
imp 3534 95
all 3535
imp 3536 95
+ 574 0
+ 20 3538
= 141 3539
imp 3540 95
imp 2261 3541
imp 3542 95
imp 3543 95
imp 2201 3544
imp 3545 95
imp 3546 95
imp 3537 3547
imp 3548 95
imp 3549 95
all 3550
imp 3551 95
imp 3552 95
all 3553
imp 3554 95
spec 2847 133 1296
s 752
+ 3557 0
= 3558 1308
imp 3559 95
all 3560
imp 3561 95
+ 1313 752
= 20 3563
imp 3564 95
all 3565
imp 3566 95
imp 3567 95
imp 3562 3568
imp 3569 95
imp 3570 95
imp 1304 3571
imp 3572 95
imp 3573 95
imp 238 3574
imp 3575 95
imp 3576 95
all 3577
imp 3578 95
imp 3579 95
all 3580
imp 3581 95
s 581
+ 3583 0
= 3584 1335
imp 3585 95
all 3586
imp 3587 95
+ 1340 581
= 20 3589
imp 3590 95
all 3591
imp 3592 95
imp 3593 95
imp 3588 3594
imp 3595 95
imp 3596 1525
imp 3597 95
imp 3598 95
imp 892 3599
imp 3600 95
imp 3601 95
all 3602
imp 3603 95
imp 3604 95
all 3605
imp 3606 95
+ 20 133
+ 426 0
+ 8 3609
= 3608 3610
imp 3611 95
imp 1596 3612
imp 3613 95
imp 3614 95
imp 3607 3615
imp 3616 95
imp 3617 95
imp 3582 3618
imp 3619 95
imp 3620 95
all 3621
imp 3622 95
spec 3553 118 1296
= 175 1973
imp 3625 95
all 3626
imp 3627 95
imp 3628 277
all 3629
all 3630
s 3557
* 3632 8
s 3633
= 3584 3634
imp 3635 95
all 3636
imp 3637 95
* 0 3634
+ 3639 581
= 20 3640
imp 3641 95
all 3642
imp 3643 95
imp 3644 95
imp 3638 3645
imp 3646 95
imp 3647 95
imp 3631 3648
imp 3649 95
imp 3650 95
imp 238 3651
imp 3652 95
imp 3653 95
all 3654
imp 3655 95
imp 3656 95
all 3657
imp 3658 95
* 3557 8
s 3660
= 922 3661
imp 3662 95
all 3663
imp 3664 95
* 0 3661
+ 3666 574
= 20 3667
imp 3668 95
all 3669
imp 3670 95
imp 3671 95
imp 3665 3672
imp 3673 95
= 10 785
imp 3675 95
all 3676
imp 3677 95
= 175 1415
imp 3679 95
all 3680
imp 3681 95
imp 3682 277
all 3683
all 3684
* 2070 8
s 3686
= 922 3687
imp 3688 95
all 3689
imp 3690 95
* 0 3687
+ 3692 574
= 20 3693
imp 3694 95
all 3695
imp 3696 95
imp 3697 95
imp 3691 3698
imp 3699 95
imp 3700 95
imp 3685 3701
imp 3702 95
imp 3703 95
imp 238 3704
imp 3705 95
imp 3706 95
all 3707
imp 3708 95
imp 3709 95
all 3710
imp 3711 95
s 1026
+ 3713 0
= 3714 785
imp 3715 95
all 3716
imp 3717 95
imp 3718 197
= 1019 1026
imp 3720 95
all 3721
imp 3722 95
= 1024 1038
= 175 2093
imp 3725 95
all 3726
imp 3727 95
imp 3728 277
all 3729
all 3730
s 1759
* 3732 8
s 3733
= 961 3734
imp 3735 95
all 3736
imp 3737 95
* 0 3734
+ 3739 426
= 20 3740
imp 3741 95
all 3742
imp 3743 95
imp 3744 95
imp 3738 3745
imp 3746 95
imp 3747 95
imp 3731 3748
imp 3749 95
imp 3750 95
imp 238 3751
imp 3752 95
imp 3753 95
all 3754
imp 3755 95
imp 3756 95
all 3757
imp 3758 95
imp 3759 1145
imp 3760 95
imp 3761 95
imp 3724 3762
imp 3763 95
imp 3764 95
all 3765
imp 3766 95
imp 3767 95
all 3768
imp 3769 95
imp 3770 95
all 3771
imp 3772 95
imp 3773 95
all 3774
imp 3775 95
imp 3723 3776
imp 3777 95
imp 3719 3778
imp 3779 95
imp 3780 1168
imp 3781 95
imp 3782 95
imp 1009 3783
imp 3784 95
imp 3785 95
imp 990 3786
imp 3787 95
imp 3788 95
imp 3712 3789
imp 3790 95
imp 3791 95
all 3792
imp 3793 95
imp 3794 95
all 3795
imp 3796 95
imp 3797 95
all 3798
imp 3799 95
imp 3800 95
all 3801
imp 3802 95
imp 3803 1193
imp 3804 95
imp 3805 95
imp 2228 3806
imp 3807 95
imp 3808 95
all 3809
imp 3810 95
imp 3811 95
all 3812
imp 3813 95
imp 3814 1223
imp 3815 95
imp 3816 95
imp 531 3817
imp 3818 95
imp 3819 95
all 3820
imp 3821 95
imp 3822 95
all 3823
imp 3824 95
imp 3678 3825
all 3826
imp 3827 95
imp 3674 3828
imp 3829 95
imp 3830 95
imp 892 3831
imp 3832 95
imp 3833 95
all 3834
imp 3835 95
imp 3836 95
all 3837
imp 3838 95
= 961 3661
imp 3840 95
all 3841
imp 3842 95
+ 3666 426
= 20 3844
imp 3845 95
all 3846
imp 3847 95
imp 3848 95
imp 3843 3849
imp 3850 95
imp 1710 3806
imp 3852 95
imp 3853 95
all 3854
imp 3855 95
imp 3856 95
all 3857
imp 3858 95
imp 3859 1223
imp 3860 95
imp 3861 95
imp 531 3862
imp 3863 95
imp 3864 95
all 3865
imp 3866 95
imp 3867 95
all 3868
imp 3869 95
imp 3678 3870
all 3871
imp 3872 95
imp 3851 3873
imp 3874 95
imp 3875 95
imp 892 3876
imp 3877 95
imp 3878 95
all 3879
imp 3880 95
imp 3881 95
all 3882
imp 3883 95
+ 8 118
+ 0 139
= 3885 3886
imp 3887 95
imp 3884 3888
imp 3889 95
imp 3890 95
imp 3839 3891
imp 3892 95
imp 3893 95
imp 3659 3894
imp 3895 95
spec 3621 20 1296
mp 3659 1296 1296
mp 3839 1296 1296
mp 3884 1296 1296
= 3608 0
= 139 0
+ 2866 8
= 3903 0
+ 0 3608
+ 8 2866
= 0 3906
= 3906 11
+ 0 426
= 3609 3909
spec 18 133 1296
spec 3910 20 3911
refl 3886
law 3913
subst 3908 139 3608 3912 3914
subst 3907 3886 3905 3915 3914
+ 3608 0
+ 118 426
+ 3918 8
= 3919 0
+ 0 133
+ 20 3921
+ 118 11
+ 8 119
= 3923 3924
+ 133 11
+ 8 134
= 3926 3927
all 3928
spec 37 20 1296
spec 3929 0 3930
spec 3925 133 3931
+ 20 134
+ 118 537
= 3934 119
spec 3910 0 3911
refl 3933
law 3937
subst 3935 134 3921 3936 3938
+ 3918 0
+ 118 3609
= 3940 3941
+ 1597 0
= 3943 3926
all 3944
spec 26 20 1296
spec 3945 133 3946
spec 3942 0 3947
subst 3920 3933 3922 3939 3948
subst 3920 3922 3905 3932 3949
= 3903 16
refl 140
law 3952
subst 3951 139 3608 3912 3953
subst 3904 3917 3905 3950 3954
subst 3904 3905 3886 3916 3955
= 0 3903
subst 3957 140 141 1296 3953
subst 3902 140 3886 3956 3958
= 0 139
= 134 3921
spec 18 118 1296
spec 3961 8 3962
refl 141
law 3964
subst 3960 141 3885 3963 3965
subst 3901 141 3886 3959 3966
mp 3887 3900 3967
intro 3968
mp 3890 3899 3969
intro 3970
mp 3893 3898 3971
intro 3972
mp 3896 3897 3973
intro 3974
mp 3623 3624 3975
intro 3976
mp 3555 3556 3977
intro 3978
mp 2849 3512 3979
intro 3980
mp 2852 3511 3981
intro 3982
mp 3509 3510 3983
intro 3984
intro 3985
mp 142 1296 1296
intro 3987
intro 3988
mp 2859 1296 3989
intro 3990
dne 3991
mp 142 3986 3992
intro 3993
intro 3512
intro 3995
mp 2859 1296 3996
intro 3997
dne 3998
mp 1257 3994 3999
intro 4000
mp 2860 4001 1296
mp 3483 1296 4002
intro 4003
gen 4004
mp 2862 1296 4005
intro 4006
dne 4007
mp 3181 1296 4008
intro 4009
gen 4010
mp 2865 2879 4011
intro 4012
dne 4013
mp 2858 1296 4014
intro 4015
gen 4016
mp 2341 2591 4017
intro 4018
dne 4019
mp 2287 1296 4020
intro 4021
gen 4022
mp 1695 1964 4023
intro 4024
dne 4025
mp 1626 1296 4026
intro 4027
gen 4028
mp 1295 1297 4029
intro 4030
dne 4031
gen 4032
gen 4033
gen 4034
gen 4035
gen 4036
intro 4037
intro 4038
imp 210 95
= 134 141
imp 4041 95
imp 1257 4042
imp 4043 95
imp 4044 95
all 4045
imp 4046 95
imp 4047 95
all 4048
imp 4049 95
+ 20 1
= 119 4051
imp 4052 95
imp 55 4053
imp 4054 95
imp 4055 95
all 4056
imp 4057 95
spec 4048 1 1296
+ 8 1
= 28 4060
imp 4061 95
imp 55 4062
imp 4063 95
spec 4056 0 1296
spec 55 0 1296
mp 55 1296 4066
= 141 0
= 0 4051
spec 3 8 1296
refl 4060
law 4071
subst 4069 4060 8 4070 4072
subst 4068 8 4060 4073 1296
mp 4061 4067 4074
intro 4075
mp 4064 4065 4076
intro 4077
mp 4058 4059 4078
intro 4079
mp 4050 1296 4080
mp 95 1296 4081
intro 4082
gen 4083
mp 113 1296 4084
intro 4085
dne 4086
intro 4087
spec 212 0 1296
spec 211 8 4089
mp 4040 4090 1296
mp 114 4088 4091
intro 4092
spec 4048 0 1296
= 4051 11
imp 4095 95
imp 52 4096
imp 4097 95
spec 1262 1 1296
spec 52 0 1296
mp 52 1296 4100
+ 118 1
= 4102 0
= 0 21
refl 11
law 4105
subst 4104 11 20 1296 4106
spec 3 20 1296
subst 4103 20 11 4107 4108
mp 4095 4101 4109
intro 4110
mp 4098 4099 4111
intro 4112
mp 1264 4094 4113
intro 4114
mp 4050 1296 4115
mp 95 1296 4116
intro 4117
gen 4118
mp 209 1296 4119
intro 4120
dne 4121
intro 4122
mp 4040 4093 4123
intro 4124
dne 4125
gen 4126
gen 4127
mp 1269 4039 4128
intro 4129
intro 1296
mp 1256 4130 4131
intro 4132
imp 1295 95
imp 879 4134
all 4135
= 727 225
imp 4137 95
all 4138
imp 4139 95
+ 230 118
= 20 4141
imp 4142 95
all 4143
imp 4144 95
imp 4145 95
imp 4140 4146
imp 4147 95
imp 4148 95
imp 280 4149
imp 4150 95
imp 4151 95
imp 238 4152
imp 4153 95
imp 4154 95
all 4155
imp 4156 95
imp 4157 95
all 4158
imp 4159 95
imp 4160 95
all 4161
imp 4162 95
ind 879
spec 4161 57 1296
mp 292 4165 1296
intro 4166
mp 4163 4164 4167
= 175 3583
imp 4169 95
all 4170
imp 4171 95
imp 4172 277
all 4173
all 4174
s 625
* 4176 8
s 4177
= 727 4178
imp 4179 95
all 4180
imp 4181 95
* 0 4178
+ 4183 118
= 20 4184
imp 4185 95
all 4186
imp 4187 95
imp 4188 95
imp 4182 4189
imp 4190 95
imp 4191 95
imp 4175 4192
imp 4193 95
imp 4194 95
imp 238 4195
imp 4196 95
imp 4197 95
all 4198
imp 4199 95
imp 4200 95
all 4201
imp 4202 95
imp 4203 95
all 4204
imp 4205 95
spec 4204 64 1296
= 175 581
imp 4208 95
all 4209
imp 4210 95
imp 4211 277
all 4212
all 4213
imp 1641 95
imp 4214 4215
imp 4216 95
imp 4217 95
imp 238 4218
imp 4219 95
imp 4220 95
all 4221
imp 4222 95
imp 4223 95
all 4224
imp 4225 95
* 625 118
s 4227
+ 4228 0
= 4229 4178
imp 4230 95
all 4231
imp 4232 95
+ 4183 4227
= 20 4234
imp 4235 95
all 4236
imp 4237 95
imp 4238 95
imp 4233 4239
imp 4240 95
imp 4241 95
imp 4175 4242
imp 4243 95
imp 4244 95
imp 238 4245
imp 4246 95
imp 4247 95
all 4248
imp 4249 95
imp 4250 95
all 4251
imp 4252 95
imp 4226 4253
spec 875 8 1296
spec 4254 0 4255
mp 834 4256 1296
mp 873 4207 4257
intro 4258
mp 4206 1296 4259
intro 4260
gen 4261
mp 878 1296 4262
intro 4263
dne 4264
intro 4265
gen 4266
mp 4136 4168 4267
mp 880 4133 4268
intro 4269
* 625 133
s 4271
+ 4272 0
= 4273 4178
imp 4274 95
all 4275
imp 4276 95
+ 4183 4271
= 20 4278
imp 4279 95
all 4280
imp 4281 95
imp 4282 95
imp 4277 4283
imp 4284 95
imp 4285 95
imp 4175 4286
imp 4287 95
imp 4288 95
imp 238 4289
imp 4290 95
imp 4291 95
all 4292
imp 4293 95
imp 4294 95
all 4295
imp 4296 95
= 175 3557
imp 4298 95
all 4299
imp 4300 95
imp 4301 277
all 4302
all 4303
* 835 426
s 4305
+ 4306 0
s 835
* 4308 8
s 4309
= 4307 4310
imp 4311 95
all 4312
imp 4313 95
* 0 4310
+ 4315 4305
= 20 4316
imp 4317 95
all 4318
imp 4319 95
imp 4320 95
imp 4314 4321
imp 4322 95
imp 4323 95
imp 4304 4324
imp 4325 95
imp 4326 95
imp 238 4327
imp 4328 95
imp 4329 95
all 4330
imp 4331 95
imp 4332 95
all 4333
imp 4334 95
= 10 443
imp 4336 95
all 4337
imp 4338 95
* 0 443
+ 4340 8
= 574 4341
imp 4342 95
all 4343
imp 4344 95
imp 4345 95
imp 4339 4346
imp 4347 95
imp 4348 257
imp 4301 4349
all 4350
all 4351
imp 4352 95
imp 4323 4353
imp 4354 95
imp 4355 95
all 4356
imp 4357 95
imp 4358 95
all 4359
s 3583
* 4361 8
s 4362
= 727 4363
imp 4364 95
all 4365
imp 4366 95
* 0 4363
+ 4368 118
= 20 4369
imp 4370 95
all 4371
imp 4372 95
imp 4373 95
imp 4367 4374
imp 4375 95
= 175 1305
imp 4377 95
all 4378
imp 4379 95
imp 590 257
imp 4380 4381
all 4382
all 4383
imp 4384 95
imp 4376 4385
imp 4386 95
imp 4387 95
all 4388
imp 4389 95
imp 4390 95
all 4391
imp 4392 95
* 360 20
= 785 754
imp 4395 95
all 4396
imp 4397 95
imp 4398 95
imp 751 4399
imp 4400 95
imp 4401 257
imp 745 4402
all 4403
all 4404
imp 4405 95
imp 741 4406
imp 4407 95
imp 4408 95
all 4409
imp 4410 95
imp 4411 95
all 4412
imp 4413 95
all 4414
all 4415
spec 777 8 1296
spec 4416 0 4417
spec 775 360 4418
spec 4393 4394 4419
imp 4380 277
all 4421
all 4422
* 3583 574
s 4424
+ 4425 0
= 4426 4363
imp 4427 95
all 4428
imp 4429 95
+ 4368 4424
= 20 4431
imp 4432 95
all 4433
imp 4434 95
imp 4435 95
imp 4430 4436
imp 4437 95
imp 4438 95
imp 4423 4439
imp 4440 95
imp 4441 95
imp 238 4442
imp 4443 95
imp 4444 95
all 4445
imp 4446 95
imp 4447 95
all 4448
imp 4449 95
* 3557 581
s 4451
+ 4452 0
= 4453 3634
imp 4454 95
all 4455
imp 4456 95
+ 3639 4451
= 20 4458
imp 4459 95
all 4460
imp 4461 95
imp 4462 95
imp 4457 4463
imp 4464 95
imp 4465 95
imp 3631 4466
imp 4467 95
imp 4468 95
imp 238 4469
imp 4470 95
imp 4471 95
all 4472
imp 4473 95
imp 4474 95
all 4475
imp 4476 95
= 118 231
imp 4478 95
all 4479
imp 4480 95
imp 4481 95
imp 229 4482
imp 4483 95
= 426 250
imp 4485 95
all 4486
imp 4487 95
imp 4488 95
imp 248 4489
imp 4490 95
= 426 269
imp 4492 95
all 4493
imp 4494 95
imp 4495 95
imp 267 4496
imp 4497 95
imp 4491 4498
imp 4380 4499
all 4500
all 4501
= 118 4431
imp 4503 95
all 4504
imp 4505 95
imp 4506 95
imp 4430 4507
imp 4508 95
imp 4509 95
imp 4502 4510
imp 4511 95
imp 4512 95
imp 4484 4513
imp 4514 95
imp 4515 95
all 4516
imp 4517 95
spec 4475 8 1296
spec 4516 0 1296
* 57 118
s 4521
= 223 4522
imp 4523 95
all 4524
imp 4525 95
* 0 4522
+ 4527 57
= 133 4528
imp 4529 95
all 4530
imp 4531 95
imp 4532 95
imp 4526 4533
imp 4534 95
= 293 835
imp 4536 95
all 4537
imp 4538 95
= 293 3583
imp 4540 95
all 4541
imp 4542 95
* 57 133
s 4544
= 10 4545
imp 4546 95
all 4547
imp 4548 95
* 0 4545
+ 4550 8
= 426 4551
imp 4552 95
all 4553
imp 4554 95
imp 4555 95
imp 4549 4556
imp 4557 95
* 57 20
s 4559
= 10 4560
imp 4561 95
all 4562
imp 4563 95
* 0 4560
+ 4565 8
= 118 4566
imp 4567 95
all 4568
imp 4569 95
imp 4570 95
imp 4564 4571
imp 4572 95
imp 4558 4573
imp 4543 4574
spec 4351 1 1296
spec 4575 57 4576
spec 297 426 1296
mp 4539 4577 4578
mp 4535 4579 1296
mp 238 1296 4580
= 8 581
imp 4582 95
* 261 426
s 4584
= 260 4585
imp 4586 95
all 4587
imp 4588 95
* 0 4585
+ 4590 258
= 574 4591
imp 4592 95
all 4593
imp 4594 95
imp 4595 95
imp 4589 4596
imp 4597 95
+ 261 0
= 4599 3557
imp 4600 95
all 4601
imp 4602 95
+ 1207 0
= 4604 1305
imp 4605 95
all 4606
imp 4607 95
* 1207 574
s 4609
= 10 4610
imp 4611 95
all 4612
imp 4613 95
* 0 4610
+ 4615 8
= 581 4616
imp 4617 95
all 4618
imp 4619 95
imp 4620 95
imp 4614 4621
imp 4622 95
= 10 1209
imp 4624 95
all 4625
imp 4626 95
+ 1214 8
= 426 4628
imp 4629 95
all 4630
imp 4631 95
imp 4632 95
imp 4627 4633
imp 4634 95
imp 4623 4635
imp 4608 4636
imp 761 4348
imp 3628 4638
all 4639
spec 4640 9 1296
spec 4637 64 4641
= 727 8
imp 4643 95
all 4644
imp 4645 95
= 4604 9
imp 4647 95
all 4648
imp 4649 95
imp 4646 4650
spec 181 9 1296
spec 4651 581 4652
mp 1106 4653 1296
mp 4603 4642 4654
= 727 785
imp 4656 95
all 4657
imp 4658 95
* 360 574
s 4660
= 10 4661
imp 4662 95
all 4663
imp 4664 95
* 0 4661
+ 4666 8
= 581 4667
imp 4668 95
all 4669
imp 4670 95
imp 4671 95
imp 4665 4672
imp 4673 95
* 360 8
s 4675
+ 4676 0
= 4677 4610
imp 4678 95
all 4679
imp 4680 95
+ 4615 4675
= 581 4682
imp 4683 95
all 4684
imp 4685 95
imp 4686 95
imp 4681 4687
imp 4688 95
imp 4674 4689
imp 4659 4690
= 175 1349
imp 4692 95
all 4693
imp 4694 95
* 261 581
s 4696
= 260 4697
imp 4698 95
all 4699
imp 4700 95
* 0 4697
+ 4702 258
= 752 4703
imp 4704 95
all 4705
imp 4706 95
imp 4707 95
imp 4701 4708
imp 4709 95
imp 761 4710
imp 4695 4711
all 4712
spec 4713 8 1296
spec 4691 0 4714
mp 1106 4715 1296
all 4640
imp 1301 795
all 4718
all 4719
= 727 1305
imp 4721 95
all 4722
imp 4723 95
imp 686 4674
imp 4724 4725
imp 4720 4726
* 174 785
s 4728
= 10 4729
imp 4730 95
all 4731
imp 4732 95
* 0 4729
+ 4734 8
= 1349 4735
imp 4736 95
all 4737
imp 4738 95
imp 4739 95
imp 4733 4740
imp 4741 95
imp 4742 761
imp 1969 4743
all 4744
all 4745
imp 4348 761
imp 3628 4747
imp 4746 4748
all 4749
* 174 1349
s 4751
= 10 4752
imp 4753 95
all 4754
imp 4755 95
* 0 4752
+ 4757 8
= 897 4758
imp 4759 95
all 4760
imp 4761 95
imp 4762 95
imp 4756 4763
imp 4764 95
imp 4765 794
imp 573 4766
all 4767
all 4768
imp 590 794
imp 802 4770
imp 4769 4771
all 4772
all 4773
* 174 897
s 4775
= 10 4776
imp 4777 95
all 4778
imp 4779 95
* 0 4776
+ 4781 8
= 904 4782
imp 4783 95
all 4784
imp 4785 95
imp 4786 95
imp 4780 4787
imp 4788 95
= 1349 583
imp 4790 95
all 4791
imp 4792 95
imp 4793 95
imp 580 4794
imp 4795 95
imp 4789 4796
imp 573 4797
all 4798
all 4799
= 752 705
imp 4801 95
all 4802
imp 4803 95
imp 4804 95
imp 703 4805
imp 4806 95
imp 4807 4742
imp 802 4808
imp 4800 4809
all 4810
all 4811
all 4812
* 174 904
s 4814
= 10 4815
imp 4816 95
all 4817
imp 4818 95
* 0 4815
+ 4820 8
= 952 4821
imp 4822 95
all 4823
imp 4824 95
imp 4825 95
imp 4819 4826
imp 4827 95
imp 4828 590
imp 573 4829
all 4830
all 4831
imp 809 4765
imp 802 4833
imp 4832 4834
all 4835
all 4836
all 4837
all 4838
= 1010 787
imp 4840 95
all 4841
imp 4842 95
imp 4843 95
imp 784 4844
imp 4845 95
imp 4846 590
imp 573 4847
all 4848
all 4849
= 904 583
imp 4851 95
all 4852
imp 4853 95
imp 4854 95
imp 580 4855
imp 4856 95
imp 809 4857
imp 802 4858
imp 4850 4859
all 4860
all 4861
all 4862
all 4863
all 4864
spec 818 426 1296
spec 4865 133 4866
spec 4839 118 4867
spec 4813 20 4868
spec 4774 3583 4869
spec 4750 8 4870
spec 4727 0 4871
mp 4717 4872 1296
mp 4301 4873 1296
mp 257 4874 1296
mp 4348 4716 4875
mp 4598 4655 4876
intro 4877
= 28 752
imp 4879 95
all 4880
imp 4881 95
= 20 0
imp 4883 95
imp 4884 4646
imp 127 4885
spec 216 8 1296
spec 4886 581 4887
= 727 9
imp 4889 95
all 4890
imp 4891 95
imp 4892 127
spec 329 8 1296
spec 4893 581 4894
mp 4301 4895 1296
mp 4882 4888 4896
mp 4583 4897 1296
mp 1106 4878 4898
mp 276 1296 4899
intro 4900
* 9 20
s 4902
+ 4903 0
s 9
* 4905 133
s 4906
= 4904 4907
imp 4908 95
all 4909
imp 4910 95
* 0 4907
+ 4912 4902
= 426 4913
imp 4914 95
all 4915
imp 4916 95
imp 4917 95
imp 4911 4918
imp 4919 95
= 0 20
refl 8
law 4922
subst 4921 8 581 1296 4923
+ 1335 0
* 1306 133
s 4926
= 4925 4927
imp 4928 95
all 4929
imp 4930 95
* 0 4927
+ 4932 1334
= 426 4933
imp 4934 95
all 4935
imp 4936 95
imp 4937 95
imp 4931 4938
imp 4939 95
* 3557 118
s 4941
= 10 4942
imp 4943 95
all 4944
imp 4945 95
* 0 4942
+ 4947 8
= 133 4948
imp 4949 95
all 4950
imp 4951 95
imp 4952 95
imp 4946 4953
imp 4954 95
= 3584 4942
imp 4956 95
all 4957
imp 4958 95
+ 4947 581
= 133 4960
imp 4961 95
all 4962
imp 4963 95
imp 4964 95
imp 4959 4965
imp 4966 95
* 1305 133
s 4968
= 3558 4969
imp 4970 95
all 4971
imp 4972 95
* 0 4969
+ 4974 752
= 426 4975
imp 4976 95
all 4977
imp 4978 95
imp 4979 95
imp 4973 4980
imp 4981 95
= 10 4969
imp 4983 95
all 4984
imp 4985 95
+ 4974 8
= 426 4987
imp 4988 95
all 4989
imp 4990 95
imp 4991 95
imp 4986 4992
imp 4993 95
= 581 0
imp 4994 4995
imp 4982 4996
* 1973 426
s 4998
= 175 4999
imp 5000 95
all 5001
imp 5002 95
* 0 4999
+ 5004 20
= 574 5005
imp 5006 95
all 5007
imp 5008 95
imp 5009 95
imp 5003 5010
imp 5011 95
= 10 4999
imp 5013 95
all 5014
imp 5015 95
+ 5004 8
= 574 5017
imp 5018 95
all 5019
imp 5020 95
imp 5021 95
imp 5016 5022
imp 5023 95
imp 5024 110
imp 5012 5025
all 5026
= 175 4661
imp 5028 95
all 5029
imp 5030 95
+ 4666 20
= 581 5032
imp 5033 95
all 5034
imp 5035 95
imp 5036 95
imp 5031 5037
imp 5038 95
imp 4674 110
imp 5039 5040
all 5041
all 5042
= 752 524
imp 5044 95
all 5045
imp 5046 95
imp 5047 95
imp 522 5048
imp 5049 95
= 752 679
imp 5051 95
all 5052
imp 5053 95
imp 5054 95
imp 678 5055
imp 5056 95
imp 5057 110
imp 5050 5058
all 5059
all 5060
all 5061
spec 692 118 1296
spec 5062 20 5063
spec 5043 581 5064
spec 5027 574 5065
spec 4997 0 5066
* 3557 426
s 5068
= 3584 5069
imp 5070 95
all 5071
imp 5072 95
* 0 5069
+ 5074 581
= 574 5075
imp 5076 95
all 5077
imp 5078 95
imp 5079 95
imp 5073 5080
imp 5081 95
= 3558 3557
imp 5083 95
all 5084
imp 5085 95
= 3513 1305
imp 5087 95
all 5088
imp 5089 95
* 1305 574
s 5091
= 10 5092
imp 5093 95
all 5094
imp 5095 95
* 0 5092
+ 5097 8
= 581 5098
imp 5099 95
all 5100
imp 5101 95
imp 5102 95
imp 5096 5103
imp 5104 95
imp 5105 4994
imp 5090 5106
spec 4640 581 1296
spec 5107 574 5108
spec 98 3583 1296
mp 5086 5109 5110
mp 5082 5111 1296
mp 4967 5067 5112
= 175 487
imp 5114 95
all 5115
imp 5116 95
* 0 487
+ 5118 20
= 426 5119
imp 5120 95
all 5121
imp 5122 95
imp 5123 95
imp 5117 5124
imp 5125 95
subst 5126 8 581 1296 1296
mp 4955 5113 5127
subst 4940 574 0 5128 1296
subst 4920 581 8 4924 5129
mp 276 1296 5130
intro 5131
mp 4583 4901 5132
intro 5133
dne 5134
intro 5135
intro 5136
gen 5137
gen 5138
mp 4304 1296 5139
mp 4323 5140 1296
intro 5141
mp 4326 4581 5142
intro 5143
mp 4329 4520 5144
intro 5145
mp 4518 4519 5146
intro 5147
intro 5148
mp 4352 1296 1296
intro 5150
intro 5151
mp 4354 1296 5152
intro 5153
dne 5154
mp 4352 5149 5155
intro 5156
mp 4323 1296 1296
intro 5158
intro 5159
mp 4354 1296 5160
intro 5161
dne 5162
mp 4323 5157 5163
intro 5164
mp 4355 5165 1296
mp 4477 1296 5166
intro 5167
gen 5168
mp 4357 1296 5169
intro 5170
dne 5171
mp 4450 1296 5172
intro 5173
gen 5174
mp 4360 4420 5175
intro 5176
dne 5177
intro 5178
mp 741 1296 1296
intro 5180
intro 5181
mp 824 1296 5182
intro 5183
dne 5184
mp 741 5179 5185
intro 5186
mp 822 1296 1296
intro 5188
intro 5189
mp 824 1296 5190
intro 5191
dne 5192
mp 822 5187 5193
intro 5194
mp 825 1296 1296
intro 5196
intro 5197
mp 827 1296 5198
intro 5199
dne 5200
mp 825 5195 5201
intro 5202
mp 238 1296 1296
intro 5204
intro 5205
mp 827 1296 5206
intro 5207
dne 5208
mp 238 5203 5209
intro 5210
mp 828 5211 1296
mp 4335 1296 5212
intro 5213
gen 5214
mp 830 1296 5215
intro 5216
dne 5217
mp 4297 1296 5218
intro 5219
gen 5220
mp 833 1296 5221
intro 5222
dne 5223
intro 5224
gen 5225
gen 5226
mp 876 4270 5227
intro 5228
* 360 581
s 5230
= 10 5231
imp 5232 95
all 5233
imp 5234 95
* 0 5231
+ 5236 8
= 752 5237
imp 5238 95
all 5239
imp 5240 95
imp 5241 95
imp 5235 5242
imp 5243 95
imp 5244 95
all 5245
imp 794 95
all 5247
imp 5248 95
= 1349 250
imp 5250 95
all 5251
imp 5252 95
imp 5253 95
imp 248 5254
imp 5255 95
imp 5256 95
all 5257
imp 5258 95
all 5259
spec 397 574 1296
spec 5260 426 5261
spec 5249 8 5262
= 175 5231
imp 5264 95
all 5265
imp 5266 95
+ 5236 20
= 752 5268
imp 5269 95
all 5270
imp 5271 95
imp 5272 95
imp 5267 5273
imp 5274 95
* 623 752
s 5276
= 10 5277
imp 5278 95
all 5279
imp 5280 95
* 0 5277
+ 5282 8
= 785 5283
imp 5284 95
all 5285
imp 5286 95
imp 5287 95
imp 5281 5288
imp 5289 95
= 175 446
imp 5291 95
all 5292
imp 5293 95
* 0 446
+ 5295 20
= 574 5296
imp 5297 95
all 5298
imp 5299 95
imp 5300 95
imp 5294 5301
imp 5302 95
= 10 446
imp 5304 95
all 5305
imp 5306 95
+ 5295 8
= 574 5308
imp 5309 95
all 5310
imp 5311 95
imp 5312 95
imp 5307 5313
imp 5314 95
* 623 574
s 5316
= 175 5317
imp 5318 95
all 5319
imp 5320 95
* 0 5317
+ 5322 20
= 581 5323
imp 5324 95
all 5325
imp 5326 95
imp 5327 95
imp 5321 5328
imp 5329 95
= 10 5317
imp 5331 95
all 5332
imp 5333 95
+ 5322 8
= 581 5335
imp 5336 95
all 5337
imp 5338 95
imp 5339 95
imp 5334 5340
imp 5341 95
imp 5342 110
imp 5330 5343
* 625 581
s 5345
= 175 5346
imp 5347 95
all 5348
imp 5349 95
* 0 5346
+ 5351 20
= 752 5352
imp 5353 95
all 5354
imp 5355 95
imp 5356 95
imp 5350 5357
imp 5358 95
= 10 5346
imp 5360 95
all 5361
imp 5362 95
+ 5351 8
= 752 5364
imp 5365 95
all 5366
imp 5367 95
imp 5368 95
imp 5363 5369
imp 5370 95
imp 5371 110
imp 5359 5372
all 5373
* 360 752
s 5375
= 175 5376
imp 5377 95
all 5378
imp 5379 95
* 0 5376
+ 5381 20
= 785 5382
imp 5383 95
all 5384
imp 5385 95
imp 5386 95
imp 5380 5387
imp 5388 95
= 10 5376
imp 5390 95
all 5391
imp 5392 95
+ 5381 8
= 785 5394
imp 5395 95
all 5396
imp 5397 95
imp 5398 95
imp 5393 5399
imp 5400 95
imp 5401 110
imp 5389 5402
all 5403
all 5404
= 1349 524
imp 5406 95
all 5407
imp 5408 95
imp 5409 95
imp 522 5410
imp 5411 95
= 1349 679
imp 5413 95
all 5414
imp 5415 95
imp 5416 95
imp 678 5417
imp 5418 95
imp 5419 110
imp 5412 5420
all 5421
all 5422
all 5423
spec 692 426 1296
spec 5424 133 5425
spec 5405 20 5426
spec 5374 0 5427
spec 5344 8 5428
= 727 133
imp 5430 95
all 5431
imp 5432 95
= 624 426
imp 5434 95
all 5435
imp 5436 95
imp 5290 5342
imp 5437 5438
imp 745 4743
all 5440
spec 5441 20 1296
spec 5439 0 5442
mp 5433 5443 1296
mp 5244 5444 1296
mp 5315 5429 5445
mp 5303 5446 1296
subst 5290 0 8 5447 1296
mp 5275 1296 5448
intro 5449
gen 5450
mp 5246 5263 5451
intro 5452
dne 5453
intro 5454
intro 5455
intro 5456
gen 5457
gen 5458
gen 5459
gen 5460
gen 5461
gen 5462
gen 5463
mp 819 5229 5464
intro 5465
imp 425 345
imp 306 5467
all 5468
+ 426 20
+ 5470 0
= 5471 8
imp 5472 95
all 5473
imp 5474 95
imp 5475 95
imp 5469 5476
imp 5477 95
imp 5478 95
imp 306 5479
imp 5480 95
imp 5481 95
all 5482
+ 574 118
+ 5484 0
= 5485 8
imp 5486 95
all 5487
imp 5488 95
imp 5489 95
imp 348 5490
imp 5491 95
imp 5492 95
imp 306 5493
imp 5494 95
imp 5495 95
all 5496
imp 5497 95
spec 358 119 1296
spec 5498 8 5499
= 624 1628
imp 5501 95
all 5502
imp 5503 95
+ 1633 133
= 20 5505
imp 5506 95
all 5507
imp 5508 95
imp 5509 95
imp 5504 5510
imp 5511 95
imp 794 257
imp 4211 5513
all 5514
all 5515
imp 5516 95
imp 5512 5517
imp 5518 95
imp 5519 95
all 5520
imp 5521 95
imp 5522 95
all 5523
imp 5524 95
imp 761 712
imp 745 5526
all 5527
all 5528
imp 5529 95
all 5530
= 3609 8
imp 5532 95
all 5533
imp 5534 95
= 11 426
imp 5536 95
all 5537
imp 5538 95
imp 5539 345
imp 306 5540
all 5541
= 3538 8
imp 5543 95
all 5544
imp 5545 95
imp 794 712
imp 4211 5547
all 5548
all 5549
imp 5550 95
all 5551
imp 5552 95
imp 5546 5553
imp 5542 5554
imp 306 5555
+ 581 0
= 5557 8
imp 5558 95
all 5559
imp 5560 95
imp 4742 712
imp 573 5562
all 5563
all 5564
imp 5565 95
all 5566
imp 5567 95
imp 5561 5568
imp 348 5569
imp 306 5570
all 5571
+ 752 0
= 5573 8
imp 5574 95
all 5575
imp 5576 95
= 897 583
imp 5578 95
all 5579
imp 5580 95
imp 5581 95
imp 580 5582
imp 5583 95
imp 5584 712
imp 573 5585
all 5586
all 5587
imp 5588 95
all 5589
imp 5590 95
imp 5577 5591
imp 348 5592
imp 306 5593
all 5594
all 5595
spec 725 133 1296
spec 5596 118 5597
spec 5572 20 5598
spec 5556 0 5599
mp 306 5600 1296
mp 5469 5601 1296
= 3609 5470
imp 5603 95
all 5604
imp 5605 95
= 3538 5484
imp 5607 95
all 5608
imp 5609 95
imp 5489 5546
imp 5610 5611
= 5557 20
imp 5613 95
all 5614
imp 5615 95
imp 114 5561
imp 5616 5617
all 5618
spec 131 133 1296
spec 5619 1597 5620
spec 5612 0 5621
= 1597 1597
spec 5604 8 1296
refl 1597
law 5625
mp 5623 5624 5626
intro 5627
mp 5606 5622 5628
mp 5475 5629 1296
mp 5535 5602 5630
= 961 1111
imp 5632 95
all 5633
imp 5634 95
+ 1116 426
= 20 5636
imp 5637 95
all 5638
imp 5639 95
imp 5640 95
imp 5635 5641
imp 5642 95
imp 4742 257
imp 1106 5644
all 5645
all 5646
imp 5647 95
imp 5643 5648
imp 5649 95
imp 5650 95
all 5651
imp 5652 95
imp 5653 95
all 5654
imp 5655 95
= 624 4228
imp 5657 95
all 5658
imp 5659 95
* 0 4228
+ 5661 133
= 8 5662
imp 5663 95
all 5664
imp 5665 95
imp 5666 95
imp 5660 5667
imp 5668 95
= 133 4341
imp 5670 95
all 5671
imp 5672 95
imp 5673 95
imp 4339 5674
imp 5675 95
= 118 4341
imp 5677 95
all 5678
imp 5679 95
imp 5680 95
imp 4339 5681
imp 5682 95
imp 5676 5683
imp 4211 5684
all 5685
all 5686
imp 5687 95
imp 5669 5688
imp 5689 95
imp 5690 95
all 5691
imp 5539 478
imp 306 5693
all 5694
= 11 574
imp 5696 95
all 5697
imp 5698 95
imp 5699 559
imp 306 5700
all 5701
* 835 133
s 5703
= 175 5704
imp 5705 95
all 5706
imp 5707 95
* 0 5704
+ 5709 20
= 8 5710
imp 5711 95
all 5712
imp 5713 95
imp 5714 95
imp 5708 5715
imp 5716 95
= 426 583
imp 5718 95
all 5719
imp 5720 95
imp 5721 95
imp 580 5722
imp 5723 95
imp 5724 597
imp 1106 5725
all 5726
all 5727
imp 5728 95
imp 5717 5729
imp 5730 95
imp 5731 95
all 5732
imp 5733 95
imp 341 5734
imp 5702 5735
imp 555 5736
imp 341 430
imp 306 5738
all 5739
= 8 5296
imp 5741 95
all 5742
imp 5743 95
imp 5744 95
imp 5294 5745
imp 5746 95
= 574 754
imp 5748 95
all 5749
imp 5750 95
imp 5751 95
imp 751 5752
imp 5753 95
= 118 754
imp 5755 95
all 5756
imp 5757 95
imp 5758 95
imp 751 5759
imp 5760 95
imp 5754 5761
imp 573 5762
all 5763
all 5764
imp 5765 95
imp 5747 5766
imp 5767 95
imp 5768 95
all 5769
imp 5770 95
imp 425 5771
imp 5740 5772
imp 421 5773
all 5774
spec 613 0 1296
spec 612 8 5776
spec 5775 118 5777
spec 5737 20 5778
mp 302 5779 1296
mp 5695 5780 1296
= 5485 20
imp 5782 95
all 5783
imp 5784 95
= 119 5484
imp 5786 95
all 5787
imp 5788 95
+ 581 133
= 134 5790
imp 5791 95
all 5792
imp 5793 95
+ 5790 0
= 5795 8
imp 5796 95
all 5797
imp 5798 95
imp 5799 697
imp 5794 5800
= 3609 20
imp 5802 95
all 5803
imp 5804 95
imp 114 5535
imp 5805 5806
all 5807
spec 131 20 1296
spec 5808 5470 5809
spec 5801 8 5810
+ 20 426
= 5812 5470
spec 5787 426 1296
+ 0 118
= 119 5815
spec 18 20 1296
spec 5816 426 5817
mp 5813 5814 5818
intro 5819
mp 5789 5811 5820
mp 5785 5821 1296
mp 123 5781 5822
* 3583 8
s 5824
= 922 5825
imp 5826 95
all 5827
imp 5828 95
* 0 5825
+ 5830 574
= 20 5831
imp 5832 95
all 5833
imp 5834 95
imp 5835 95
imp 5829 5836
imp 5837 95
= 175 785
imp 5839 95
all 5840
imp 5841 95
imp 4765 257
imp 5842 5843
all 5844
all 5845
imp 5846 95
imp 5838 5847
imp 5848 95
imp 5849 95
all 5850
imp 5851 95
imp 5852 95
all 5853
imp 5854 95
spec 5853 0 1296
imp 794 5683
imp 4211 5857
all 5858
all 5859
imp 5860 95
imp 5669 5861
imp 5862 95
spec 5651 20 1296
mp 5669 1296 1296
= 727 752
imp 5866 95
all 5867
imp 5868 95
= 426 4667
imp 5870 95
all 5871
imp 5872 95
imp 5873 95
imp 4665 5874
imp 5875 95
= 133 4667
imp 5877 95
all 5878
imp 5879 95
imp 5880 95
imp 4665 5881
imp 5882 95
imp 5876 5883
imp 5869 5884
= 426 754
imp 5886 95
all 5887
imp 5888 95
imp 5889 95
imp 751 5890
imp 5891 95
imp 5754 5892
imp 5842 5893
all 5894
spec 5895 8 1296
spec 5885 0 5896
mp 4211 5897 1296
* 360 785
s 5899
= 10 5900
imp 5901 95
all 5902
imp 5903 95
* 0 5900
+ 5905 8
= 1349 5906
imp 5907 95
all 5908
imp 5909 95
imp 5910 95
imp 5904 5911
imp 5912 95
imp 5913 5876
imp 5869 5914
imp 4765 5754
imp 5842 5916
all 5917
spec 5918 8 1296
spec 5915 0 5919
mp 4211 5920 1296
mp 794 5921 1296
mp 5676 5898 5922
intro 5923
intro 5924
gen 5925
gen 5926
mp 5860 5865 5927
intro 5928
mp 5863 5864 5929
intro 5930
mp 5653 5856 5931
intro 5932
intro 5933
mp 5687 1296 1296
intro 5935
intro 5936
mp 5689 1296 5937
intro 5938
dne 5939
mp 5687 5934 5940
intro 5941
intro 5865
intro 5943
mp 5689 1296 5944
intro 5945
dne 5946
mp 5669 5942 5947
intro 5948
mp 5690 5949 1296
mp 5855 1296 5950
intro 5951
gen 5952
mp 5692 5823 5953
intro 5954
dne 5955
mp 5656 1296 5956
intro 5957
gen 5958
mp 5531 5631 5959
intro 5960
dne 5961
intro 5962
mp 5475 1296 1296
intro 5964
intro 5965
mp 5477 1296 5966
intro 5967
dne 5968
mp 5475 5963 5969
intro 5970
mp 5469 1296 1296
intro 5972
intro 5973
mp 5477 1296 5974
intro 5975
dne 5976
mp 5469 5971 5977
intro 5978
mp 5478 1296 1296
intro 5980
intro 5981
mp 5480 1296 5982
intro 5983
dne 5984
mp 5478 5979 5985
intro 5986
mp 306 1296 1296
intro 5988
intro 5989
mp 5480 1296 5990
intro 5991
dne 5992
mp 306 5987 5993
intro 5994
mp 5481 5995 1296
mp 5525 1296 5996
intro 5997
gen 5998
mp 5483 5500 5999
intro 6000
dne 6001
gen 6002
gen 6003
gen 6004
gen 6005
mp 778 5466 6006
intro 6007
= 175 133
imp 6009 95
all 6010
imp 6011 95
imp 761 5683
imp 6012 6013
all 6014
all 6015
imp 6016 95
all 6017
imp 6018 95
imp 341 6019
all 6020
= 28 20
imp 6022 95
all 6023
imp 6024 95
spec 6020 8 1296
spec 98 8 1296
mp 6025 6026 6027
intro 6028
= 175 623
imp 6030 95
all 6031
imp 6032 95
imp 6033 6013
all 6034
all 6035
imp 6036 95
all 6037
imp 6038 95
imp 485 6039
imp 6020 6040
all 6041
= 5 20
imp 6043 95
all 6044
imp 6045 95
imp 242 713
all 6047
all 6048
imp 6049 95
all 6050
imp 6051 95
imp 6046 6052
ind 6020
= 1 250
imp 6055 95
all 6056
imp 6057 95
imp 6058 95
imp 248 6059
imp 6060 95
imp 4348 6061
imp 242 6062
all 6063
all 6064
spec 6050 1 1296
= 175 20
imp 6067 95
all 6068
imp 6069 95
spec 187 8 1296
= 727 1
imp 6072 95
all 6073
imp 6074 95
imp 103 4646
imp 6075 6076
= 624 20
imp 6078 95
all 6079
imp 6080 95
= 624 8
imp 6082 95
all 6083
imp 6084 95
imp 114 6085
imp 6081 6086
all 6087
spec 131 9 1296
spec 6088 1 6089
spec 6077 8 6090
mp 242 6091 1296
spec 103 8 1296
mp 6046 6092 6093
mp 6070 6071 6094
intro 6095
dne 6096
intro 6097
intro 6098
gen 6099
gen 6100
mp 6065 6066 6101
intro 6102
intro 6103
mp 6053 6054 6104
mp 341 1296 1296
= 175 625
imp 6107 95
all 6108
imp 6109 95
imp 794 597
imp 6110 6111
all 6112
all 6113
imp 6114 95
all 6115
imp 6116 95
imp 4674 95
all 6118
imp 761 95
all 6120
imp 6121 95
= 785 250
imp 6123 95
all 6124
imp 6125 95
imp 6126 95
imp 248 6127
imp 6128 95
imp 6129 95
all 6130
imp 6131 95
all 6132
spec 397 426 1296
spec 6133 133 6134
spec 6122 8 6135
imp 4742 5761
imp 839 6137
all 6138
all 6139
imp 6140 95
all 6141
imp 6142 95
* 623 426
s 6144
= 175 6145
imp 6146 95
all 6147
imp 6148 95
* 0 6145
+ 6150 20
= 8 6151
imp 6152 95
all 6153
imp 6154 95
imp 6155 95
imp 6149 6156
imp 6157 95
imp 5892 5761
imp 745 6159
all 6160
all 6161
imp 6162 95
imp 6158 6163
imp 6164 95
imp 6165 95
all 6166
= 293 426
imp 6168 95
all 6169
imp 6170 95
= 65 574
imp 6172 95
all 6173
imp 6174 95
imp 5539 6175
imp 306 6176
all 6177
* 625 574
s 6179
= 175 6180
imp 6181 95
all 6182
imp 6183 95
* 0 6180
+ 6185 20
= 8 6186
imp 6187 95
all 6188
imp 6189 95
imp 6190 95
imp 6184 6191
imp 6192 95
= 574 787
imp 6194 95
all 6195
imp 6196 95
imp 6197 95
imp 784 6198
imp 6199 95
= 118 787
imp 6201 95
all 6202
imp 6203 95
imp 6204 95
imp 784 6205
imp 6206 95
imp 6200 6207
imp 4211 6208
all 6209
all 6210
imp 6211 95
imp 6193 6212
imp 6213 95
imp 6214 95
all 6215
imp 6216 95
imp 5539 6217
imp 6178 6218
imp 6171 6219
= 293 574
imp 6221 95
all 6222
imp 6223 95
= 65 581
imp 6225 95
all 6226
imp 6227 95
imp 341 6228
imp 306 6229
all 6230
= 8 5268
imp 6232 95
all 6233
imp 6234 95
imp 6235 95
imp 5267 6236
imp 6237 95
= 581 4735
imp 6239 95
all 6240
imp 6241 95
imp 6242 95
imp 4733 6243
imp 6244 95
= 118 4735
imp 6246 95
all 6247
imp 6248 95
imp 6249 95
imp 4733 6250
imp 6251 95
imp 6245 6252
imp 573 6253
all 6254
all 6255
imp 6256 95
imp 6238 6257
imp 6258 95
imp 6259 95
all 6260
imp 6261 95
imp 5699 6262
imp 6231 6263
imp 6224 6264
all 6265
= 752 583
imp 6267 95
all 6268
imp 6269 95
imp 6270 95
imp 580 6271
imp 6272 95
imp 6273 597
imp 573 6274
all 6275
all 6276
imp 6277 95
imp 569 6278
imp 6279 95
imp 6280 95
all 6281
imp 6282 95
imp 341 6283
imp 562 6284
imp 555 6285
all 6286
all 6287
spec 613 8 1296
spec 6288 118 6289
spec 6266 20 6290
spec 6220 0 6291
mp 421 6292 1296
= 11 581
imp 6294 95
all 6295
imp 6296 95
imp 6297 6175
imp 306 6298
spec 6299 0 1296
mp 306 6300 1296
= 134 574
imp 6302 95
all 6303
imp 6304 95
= 28 426
imp 6306 95
all 6307
imp 6308 95
imp 5535 114
imp 6309 6310
spec 131 0 1296
spec 130 118 6312
spec 6311 426 6313
mp 425 6314 1296
mp 6305 6315 1296
mp 5699 6301 6316
intro 6317
intro 6318
gen 6319
mp 433 6293 6320
= 5557 133
imp 6322 95
all 6323
imp 6324 95
imp 5577 114
imp 4882 6326
spec 130 574 6312
spec 6327 118 6328
* 623 581
s 6330
= 10 6331
imp 6332 95
all 6333
imp 6334 95
* 0 6331
+ 6336 8
= 752 6337
imp 6338 95
all 6339
imp 6340 95
imp 6341 95
imp 6335 6342
imp 6343 95
= 11 752
imp 6345 95
all 6346
imp 6347 95
imp 6344 6348
= 11 785
imp 6350 95
all 6351
imp 6352 95
imp 794 6353
all 6354
= 11 1349
imp 6356 95
all 6357
imp 6358 95
imp 5256 6359
all 6360
all 6361
spec 618 574 1296
spec 6362 426 6363
spec 6355 20 6364
spec 6349 0 6365
mp 4674 6366 1296
mp 6297 6329 6367
mp 6325 6368 1296
mp 425 6321 6369
imp 4765 6207
imp 4172 6371
all 6372
all 6373
imp 6374 95
all 6375
imp 6376 95
spec 6375 0 1296
= 8 426
imp 6379 95
= 727 581
imp 6381 95
all 6382
imp 6383 95
= 574 5394
imp 6385 95
all 6386
imp 6387 95
imp 6388 95
imp 5393 6389
imp 6390 95
= 133 5394
imp 6392 95
all 6393
imp 6394 95
imp 6395 95
imp 5393 6396
imp 6397 95
imp 6391 6398
imp 6384 6399
= 426 4735
imp 6401 95
all 6402
imp 6403 95
imp 6404 95
imp 4733 6405
imp 6406 95
imp 6245 6407
imp 1106 6408
all 6409
spec 6410 8 1296
spec 6400 0 6411
mp 745 6412 1296
* 360 1349
s 6414
= 10 6415
imp 6416 95
all 6417
imp 6418 95
* 0 6415
+ 6420 8
= 897 6421
imp 6422 95
all 6423
imp 6424 95
imp 6425 95
imp 6419 6426
imp 6427 95
imp 6428 6391
imp 6384 6429
imp 4789 6245
imp 1106 6431
all 6432
spec 6433 8 1296
spec 6430 0 6434
mp 745 6435 1296
mp 4742 6436 1296
mp 5892 6413 6437
intro 6438
= 28 574
imp 6440 95
all 6441
imp 6442 95
spec 4886 426 4887
spec 4893 426 4894
mp 839 6445 1296
mp 6443 6444 6446
mp 6380 6447 1296
mp 745 6439 6448
mp 5761 1296 6449
intro 6450
* 9 752
s 6452
= 175 6453
imp 6454 95
all 6455
imp 6456 95
* 0 6453
+ 6458 20
= 133 6459
imp 6460 95
all 6461
imp 6462 95
imp 6463 95
imp 6457 6464
imp 6465 95
subst 4921 8 426 1296 4923
* 835 785
s 6468
= 10 6469
imp 6470 95
all 6471
imp 6472 95
* 0 6469
+ 6474 8
= 1349 6475
imp 6476 95
all 6477
imp 6478 95
imp 6479 95
imp 6473 6480
imp 6481 95
* 3583 752
s 6483
= 10 6484
imp 6485 95
all 6486
imp 6487 95
* 0 6484
+ 6489 8
= 133 6490
imp 6491 95
all 6492
imp 6493 95
imp 6494 95
imp 6488 6495
imp 6496 95
= 624 6469
imp 6498 95
all 6499
imp 6500 95
+ 6474 133
= 1349 6502
imp 6503 95
all 6504
imp 6505 95
imp 6506 95
imp 6501 6507
imp 6508 95
* 3583 1349
s 6510
= 961 6511
imp 6512 95
all 6513
imp 6514 95
* 0 6511
+ 6516 426
= 897 6517
imp 6518 95
all 6519
imp 6520 95
imp 6521 95
imp 6515 6522
imp 6523 95
= 10 6511
imp 6525 95
all 6526
imp 6527 95
+ 6516 8
= 897 6529
imp 6530 95
all 6531
imp 6532 95
imp 6533 95
imp 6528 6534
imp 6535 95
= 133 0
imp 6536 6537
imp 6524 6538
* 3557 897
s 6540
= 175 6541
imp 6542 95
all 6543
imp 6544 95
* 0 6541
+ 6546 20
= 904 6547
imp 6548 95
all 6549
imp 6550 95
imp 6551 95
imp 6545 6552
imp 6553 95
= 10 6541
imp 6555 95
all 6556
imp 6557 95
+ 6546 8
= 904 6559
imp 6560 95
all 6561
imp 6562 95
imp 6563 95
imp 6558 6564
imp 6565 95
imp 6566 110
imp 6554 6567
all 6568
* 360 904
s 6570
= 175 6571
imp 6572 95
all 6573
imp 6574 95
* 0 6571
+ 6576 20
= 952 6577
imp 6578 95
all 6579
imp 6580 95
imp 6581 95
imp 6575 6582
imp 6583 95
= 10 6571
imp 6585 95
all 6586
imp 6587 95
+ 6576 8
= 952 6589
imp 6590 95
all 6591
imp 6592 95
imp 6593 95
imp 6588 6594
imp 6595 95
imp 6596 110
imp 6584 6597
all 6598
all 6599
= 1010 524
imp 6601 95
all 6602
imp 6603 95
imp 6604 95
imp 522 6605
imp 6606 95
= 1010 679
imp 6608 95
all 6609
imp 6610 95
imp 6611 95
imp 678 6612
imp 6613 95
imp 6614 110
imp 6607 6615
all 6616
all 6617
all 6618
spec 692 785 1296
spec 6619 752 6620
spec 6600 426 6621
spec 6569 118 6622
spec 6539 0 6623
mp 6509 6624 1296
mp 6482 6625 1296
subst 6497 118 0 6626 1296
intro 6627
* 9 1349
s 6629
= 175 6630
imp 6631 95
all 6632
imp 6633 95
* 0 6630
+ 6635 20
= 897 6636
imp 6637 95
all 6638
imp 6639 95
imp 6640 95
imp 6634 6641
imp 6642 95
= 0 574
refl 426
law 6645
subst 6644 426 8 6467 6646
subst 6643 8 426 6647 1296
mp 6482 6628 6648
subst 6466 426 8 6467 6649
mp 5761 1296 6650
intro 6651
mp 6380 6451 6652
intro 6653
dne 6654
intro 6655
intro 6656
gen 6657
gen 6658
mp 6140 6378 6659
intro 6660
intro 6661
mp 6162 1296 1296
intro 6663
intro 6664
mp 6164 1296 6665
intro 6666
dne 6667
mp 6162 6662 6668
intro 6669
mp 6158 1296 1296
intro 6671
intro 6672
mp 6164 1296 6673
intro 6674
dne 6675
mp 6158 6670 6676
intro 6677
mp 6165 6678 1296
mp 6377 1296 6679
intro 6680
gen 6681
mp 6167 6370 6682
intro 6683
dne 6684
mp 6143 1296 6685
intro 6686
gen 6687
mp 6119 6136 6688
intro 6689
dne 6690
mp 6117 1296 6691
intro 6692
gen 6693
mp 6018 6106 6694
intro 6695
dne 6696
intro 6697
= 28 174
imp 6699 95
all 6700
imp 6701 95
imp 192 114
imp 6702 6703
spec 130 199 6312
spec 6704 20 6705
spec 108 0 1296
mp 108 6706 6707
mp 485 6708 1296
mp 341 6698 6709
intro 6710
intro 6711
gen 6712
mp 6042 6105 6713
mp 6021 6029 6714
intro 6715
intro 6716
intro 6717
gen 6718
gen 6719
gen 6720
gen 6721
mp 726 6008 6722
intro 6723
+ 532 8
= 6725 426
imp 6726 95
all 6727
imp 6728 95
imp 6729 95
imp 678 6730
imp 6731 95
+ 532 20
= 6733 426
imp 6734 95
all 6735
imp 6736 95
imp 6737 95
imp 522 6738
imp 6739 95
= 727 6145
imp 6741 95
all 6742
imp 6743 95
* 6145 0
+ 6745 118
= 6746 574
imp 6747 95
all 6748
imp 6749 95
imp 6750 95
imp 6744 6751
imp 6752 95
= 10 6145
imp 6754 95
all 6755
imp 6756 95
+ 6745 8
= 6758 574
imp 6759 95
all 6760
imp 6761 95
imp 6762 95
imp 6757 6763
imp 6764 95
imp 6765 4883
imp 6753 6766
* 6180 0
+ 6768 20
= 6769 581
imp 6770 95
all 6771
imp 6772 95
imp 6773 95
imp 6184 6774
imp 6775 95
= 10 6180
imp 6777 95
all 6778
imp 6779 95
+ 6768 8
= 6781 581
imp 6782 95
all 6783
imp 6784 95
imp 6785 95
imp 6780 6786
imp 6787 95
imp 6788 110
imp 6776 6789
all 6790
= 649 752
imp 6792 95
all 6793
imp 6794 95
imp 6795 95
imp 648 6796
imp 6797 95
= 366 752
imp 6799 95
all 6800
imp 6801 95
imp 6802 95
imp 364 6803
imp 6804 95
imp 6805 110
imp 6798 6806
all 6807
all 6808
spec 668 133 1296
spec 6809 243 6810
spec 6791 8 6811
spec 6767 0 6812
+ 6150 8
= 574 6814
imp 6815 95
all 6816
imp 6817 95
imp 6818 95
imp 6757 6819
imp 6820 95
imp 6821 6765
* 576 0
+ 6823 8
= 6824 581
imp 6825 95
all 6826
imp 6827 95
imp 6828 95
imp 580 6829
imp 6830 95
imp 590 6831
all 6832
= 752 250
imp 6834 95
all 6835
imp 6836 95
imp 6837 95
imp 248 6838
imp 6839 95
= 380 752
imp 6841 95
all 6842
imp 6843 95
imp 6844 95
imp 248 6845
imp 6846 95
imp 6840 6847
all 6848
all 6849
spec 673 133 1296
spec 6850 118 6851
spec 6833 20 6852
spec 6822 8 6853
mp 531 6854 1296
mp 6740 6813 6855
spec 6822 0 6853
mp 686 6857 1296
mp 6732 6856 6858
intro 6859
intro 6860
gen 6861
gen 6862
gen 6863
gen 6864
gen 6865
mp 693 6724 6866
intro 6867
mp 248 1296 1296
intro 6869
intro 6870
mp 256 1296 6871
intro 6872
dne 6873
mp 248 1296 6874
mp 254 1296 1296
intro 6876
intro 6877
mp 256 1296 6878
intro 6879
dne 6880
spec 6735 0 1296
* 490 8
+ 6883 20
= 6884 0
= 0 426
refl 133
law 6887
subst 6886 133 250 1296 6888
= 6884 45
= 532 523
spec 72 244 1296
spec 6891 0 6892
refl 380
law 6894
subst 6890 379 249 6893 6895
subst 6885 250 133 6889 6896
mp 381 6882 6897
intro 6898
mp 6737 1296 6899
intro 6900
gen 6901
mp 253 6881 6902
intro 6903
dne 6904
mp 384 6875 6905
intro 6906
intro 6907
gen 6908
gen 6909
gen 6910
gen 6911
mp 674 6868 6912
intro 6913
imp 635 95
all 6915
= 118 20
+ 630 20
= 631 6918
= 3921 5815
= 133 118
imp 6920 6921
= 3909 16
= 426 8
imp 6923 6924
all 6925
spec 49 118 1296
spec 6926 20 6927
spec 6922 630 6928
* 625 20
+ 6930 133
= 6931 0
= 574 0
* 625 0
+ 6934 118
+ 6930 118
= 6935 6936
= 0 8
imp 341 4883
imp 127 6939
spec 220 8 1296
spec 6940 0 6941
= 727 625
imp 6943 95
all 6944
imp 6945 95
= 624 835
imp 6947 95
all 6948
imp 6949 95
+ 1627 118
= 6951 574
+ 6934 133
= 6953 574
imp 6954 210
imp 6952 6955
imp 6950 6956
= 961 3583
imp 6958 95
all 6959
imp 6960 95
+ 1110 133
= 6962 581
* 835 0
+ 6964 426
= 6965 581
imp 6966 210
imp 6963 6967
imp 6961 6968
all 6969
= 922 3557
imp 6971 95
all 6972
imp 6973 95
+ 5824 426
= 6975 752
* 3583 0
+ 6977 20
= 6978 752
imp 6979 210
imp 6976 6980
imp 6974 6981
all 6982
all 6983
= 624 1305
imp 6985 95
all 6986
imp 6987 95
+ 3660 118
= 6989 785
* 3557 0
+ 6991 20
= 6992 785
imp 6993 210
imp 6990 6994
imp 6988 6995
all 6996
all 6997
all 6998
= 631 1349
= 634 1349
imp 7001 210
imp 7000 7002
imp 629 7003
all 7004
all 7005
all 7006
all 7007
spec 643 426 1296
spec 7008 133 7009
spec 6999 20 7010
spec 6984 118 7011
spec 6970 0 7012
spec 6957 8 7013
mp 6946 7014 1296
mp 635 7015 1296
mp 632 7016 1296
mp 114 6942 7017
= 961 835
imp 7019 95
all 7020
imp 7021 95
= 6931 574
= 6935 574
imp 7024 341
imp 7023 7025
imp 7022 7026
= 922 3583
imp 7028 95
all 7029
imp 7030 95
+ 1110 426
= 7032 581
+ 6964 133
= 7034 581
imp 7035 210
imp 7033 7036
imp 7031 7037
all 7038
= 3584 3557
imp 7040 95
all 7041
imp 7042 95
+ 5824 574
= 7044 752
imp 7045 6980
imp 7043 7046
all 7047
all 7048
spec 6999 118 7010
spec 7049 20 7050
spec 7039 8 7051
spec 7027 0 7052
mp 629 7053 1296
mp 632 7054 1296
mp 635 7055 1296
mp 210 7018 7056
subst 4921 8 0 7057 4923
refl 0
law 7059
subst 6938 0 8 7058 7060
refl 6918
law 7062
subst 6937 8 0 7061 7063
= 0 6951
refl 634
law 7066
subst 7065 634 426 1296 7067
subst 6933 634 6918 7064 7068
subst 6932 426 6918 7069 1296
mp 6919 6929 7070
mp 6917 1296 7071
intro 7072
gen 7073
mp 6916 1296 7074
intro 7075
dne 7076
mp 40 1296 7077
intro 7078
gen 7079
mp 652 1296 7080
intro 7081
dne 7082
intro 7083
mp 660 1296 1296
intro 7085
intro 7086
mp 662 1296 7087
intro 7088
dne 7089
mp 660 7084 7090
intro 7091
mp 364 1296 1296
intro 7093
intro 7094
mp 662 1296 7095
intro 7096
dne 7097
mp 364 7092 7098
intro 7099
mp 663 7100 1296
intro 7101
mp 653 1296 1296
intro 7103
intro 7104
mp 655 1296 7105
intro 7106
dne 7107
mp 653 7102 7108
intro 7109
mp 648 1296 1296
intro 7111
intro 7112
mp 655 1296 7113
intro 7114
dne 7115
mp 648 7110 7116
intro 7117
mp 656 7118 1296
intro 7119
intro 7120
gen 7121
gen 7122
gen 7123
gen 7124
mp 669 6914 7125
intro 7126
s 6931
+ 7128 0
= 7129 6931
imp 7130 95
all 7131
imp 7132 95
spec 187 631 1296
+ 6951 0
= 7135 6931
imp 7136 95
all 7137
imp 7138 95
= 7129 6951
imp 7140 95
all 7141
imp 7142 95
* 835 118
+ 7144 426
s 7145
+ 7146 0
* 835 20
+ 7148 133
= 7147 7149
imp 7150 95
all 7151
imp 7152 95
+ 7149 0
= 7154 8
imp 7155 95
all 7156
imp 7157 95
= 7147 8
imp 7159 95
all 7160
imp 7161 95
imp 7158 7162
imp 7153 7163
* 3583 133
+ 7165 574
s 7166
+ 7167 0
= 7168 20
imp 7169 95
all 7170
imp 7171 95
= 7168 8
imp 7173 95
all 7174
imp 7175 95
imp 114 7176
imp 7172 7177
all 7178
s 631
spec 131 7180 1296
spec 7179 634 7181
spec 7164 631 7182
+ 6930 625
+ 7184 0
= 7185 6951
imp 7186 95
all 7187
imp 7188 95
= 7129 7184
imp 7190 95
all 7191
imp 7192 95
+ 7144 835
= 7147 7194
imp 7195 95
all 7196
imp 7197 95
+ 7194 0
= 7199 8
imp 7200 95
all 7201
imp 7202 95
imp 7203 7162
imp 7198 7204
+ 630 623
spec 7179 7206 7181
spec 7205 634 7207
+ 6930 623
+ 7209 0
= 7210 7184
imp 7211 95
all 7212
imp 7213 95
= 7129 7209
imp 7215 95
all 7216
imp 7217 95
+ 7144 625
= 7147 7219
imp 7220 95
all 7221
imp 7222 95
+ 7219 0
= 7224 8
imp 7225 95
all 7226
imp 7227 95
imp 7228 7162
imp 7223 7229
+ 630 360
spec 7179 7231 7181
spec 7230 7206 7232
= 7180 7231
= 7128 0
imp 7235 7162
spec 116 7180 1296
spec 7236 7231 7237
= 0 7209
addS 630 118
law 7240
refl 7231
law 7242
subst 7239 7231 7180 7241 7243
mp 7234 7238 7244
mp 7218 7233 7245
+ 6930 0
= 7247 6930
imp 7248 95
all 7249
imp 7250 95
+ 7144 0
= 7252 7144
imp 7253 95
all 7254
imp 7255 95
= 961 8
imp 7257 95
all 7258
imp 7259 95
+ 7144 8
= 7224 7261
imp 7262 95
all 7263
imp 7264 95
imp 7260 7265
imp 7256 7266
+ 7165 0
= 7268 7165
imp 7269 95
all 7270
imp 7271 95
+ 7165 20
+ 7273 0
+ 7165 8
= 7274 7275
imp 7276 95
all 7277
imp 7278 95
imp 114 7279
imp 7272 7280
all 7281
+ 5068 0
= 7283 118
imp 7284 95
all 7285
imp 7286 95
+ 5068 20
+ 7288 0
= 7289 141
imp 7290 95
all 7291
imp 7292 95
imp 114 7293
imp 7287 7294
all 7295
all 7296
spec 150 630 1296
spec 7297 630 7298
spec 7282 360 7299
spec 7267 623 7300
spec 98 630 1296
mp 7251 7301 7302
mp 629 7303 1296
mp 7214 7246 7304
mp 7193 7208 7305
+ 1627 0
= 7307 6951
imp 7308 95
all 7309
imp 7310 95
= 7185 1627
imp 7312 95
all 7313
imp 7314 95
= 7199 7148
imp 7316 95
all 7317
imp 7318 95
+ 7148 0
= 7320 8
imp 7321 95
all 7322
imp 7323 95
imp 7324 7203
imp 7319 7325
+ 7165 3583
+ 7327 0
= 7328 20
imp 7329 95
all 7330
imp 7331 95
= 7328 8
imp 7333 95
all 7334
imp 7335 95
imp 114 7336
imp 7332 7337
all 7338
spec 131 7206 1296
spec 7339 633 7340
spec 7326 634 7341
* 625 174
+ 7343 0
= 7344 1627
imp 7345 95
all 7346
imp 7347 95
= 7185 7343
imp 7349 95
all 7350
imp 7351 95
* 835 360
= 7199 7353
imp 7354 95
all 7355
imp 7356 95
+ 7353 0
= 7358 8
imp 7359 95
all 7360
imp 7361 95
imp 7362 7203
imp 7357 7363
* 623 9
spec 7339 7365 7340
spec 7364 633 7366
= 7206 7365
= 7184 0
imp 7369 7203
spec 116 7206 1296
spec 7370 7365 7371
= 0 7343
mulS 623 8
law 7374
refl 7365
law 7376
subst 7373 7365 7206 7375 7377
mp 7368 7372 7378
mp 7352 7367 7379
= 961 625
imp 7381 95
all 7382
imp 7383 95
= 922 835
imp 7385 95
all 7386
imp 7387 95
= 7358 1110
imp 7389 95
all 7390
imp 7391 95
imp 4646 7392
imp 7388 7393
= 3584 3583
imp 7395 95
all 7396
imp 7397 95
* 3583 20
+ 7399 0
= 7400 5824
imp 7401 95
all 7402
imp 7403 95
imp 114 7404
imp 7398 7405
all 7406
= 3558 118
imp 7408 95
all 7409
imp 7410 95
* 3557 20
+ 7412 0
= 7413 154
imp 7414 95
all 7415
imp 7416 95
imp 114 7417
imp 7411 7418
all 7419
all 7420
spec 163 623 1296
spec 7421 623 7422
spec 7407 9 7423
spec 7394 0 7424
spec 98 623 1296
mp 7384 7425 7426
mp 192 7427 1296
mp 7348 7380 7428
mp 7315 7342 7429
= 634 634
spec 7309 20 1296
mp 7431 7432 7067
intro 7433
mp 7311 7430 7434
mp 7189 7306 7435
mp 7143 7183 7436
= 634 631
= 6951 0
imp 7439 7158
spec 116 634 1296
spec 7440 631 7441
= 0 6931
refl 631
law 7444
subst 7443 631 426 1296 7445
subst 7439 426 631 7446 1296
mp 7438 7442 7447
mp 7139 7437 7448
mp 7133 7134 7449
intro 7450
spec 621 0 1296
spec 620 8 7452
mp 4040 7453 1296
mp 192 7451 7454
intro 7455
dne 7456
intro 7457
intro 7458
intro 7459
gen 7460
gen 7461
gen 7462
gen 7463
gen 7464
gen 7465
mp 644 7127 7466
intro 7467
imp 6938 95
spec 216 0 1296
spec 215 8 7470
imp 349 341
spec 212 8 1296
spec 7472 0 7473
mp 206 7474 1296
mp 210 7471 7475
imp 4883 127
spec 116 8 1296
spec 7477 0 7478
subst 6938 0 8 1296 7060
mp 110 7479 7480
mp 114 1296 7481
intro 7482
mp 7469 7476 7483
intro 7484
gen 7485
gen 7486
mp 622 7468 7487
intro 7488
+ 8 249
= 7490 133
spec 6307 249 1296
* 8 490
+ 20 7493
= 7494 0
= 28 45
spec 18 8 1296
spec 7496 249 7497
subst 7495 250 133 6889 7498
mp 7491 7492 7499
intro 7500
mp 6309 1296 7501
intro 7502
gen 7503
mp 253 6881 7504
intro 7505
dne 7506
intro 7507
gen 7508
gen 7509
gen 7510
gen 7511
mp 619 7489 7512
intro 7513
* 9 426
s 7515
* 7516 0
* 6145 20
s 7518
= 7517 7519
imp 7520 95
all 7521
imp 7522 95
imp 997 7523
all 7524
imp 7525 95
all 7526
imp 210 430
imp 306 7528
all 7529
* 9 574
s 7531
* 7532 0
* 4661 20
s 7534
= 7533 7535
imp 7536 95
all 7537
imp 7538 95
imp 485 7539
all 7540
imp 7541 95
all 7542
imp 7543 95
imp 7530 7544
imp 421 7545
spec 504 20 1296
spec 7546 8 7547
mp 555 7548 1296
mp 562 7549 1296
+ 6150 118
= 8 7551
imp 7552 95
all 7553
imp 7554 95
imp 7555 95
imp 6744 7556
imp 7557 95
imp 761 5761
imp 745 7559
all 7560
all 7561
imp 7562 95
imp 7558 7563
imp 7564 95
imp 7565 95
all 7566
imp 7567 95
s 6883
* 489 426
+ 7570 20
* 7569 7571
+ 426 7572
= 7573 524
imp 7574 95
all 7575
imp 7576 95
imp 7577 95
imp 522 7578
imp 7579 95
* 6180 118
s 7581
* 6179 581
+ 7583 133
* 7582 7584
+ 581 7585
= 7586 583
imp 7587 95
all 7588
imp 7589 95
imp 7590 95
imp 580 7591
imp 7592 95
imp 590 7593
imp 573 7594
all 7595
all 7596
imp 7597 95
imp 7580 7598
imp 7599 95
s 379
* 243 133
+ 7602 8
* 7601 7603
+ 133 7604
spec 7566 7605 1296
= 28 489
imp 7607 95
all 7608
imp 7609 95
imp 127 4892
spec 181 8 1296
spec 7611 243 7612
= 134 489
imp 7614 95
all 7615
imp 7616 95
= 28 133
imp 7618 95
all 7619
imp 7620 95
= 119 426
imp 7622 95
all 7623
imp 7624 95
imp 5535 127
imp 7625 7626
= 134 20
imp 7628 95
all 7629
imp 7630 95
imp 114 697
imp 7631 7632
all 7633
spec 131 8 1296
spec 7634 118 7635
spec 7627 243 7636
mp 7621 7637 1296
+ 4544 0
= 7639 489
imp 7640 95
all 7641
imp 7642 95
= 134 4544
imp 7644 95
all 7645
imp 7646 95
* 57 426
= 3609 7648
imp 7649 95
all 7650
imp 7651 95
+ 7648 0
= 7653 8
imp 7654 95
all 7655
imp 7656 95
imp 7657 5535
imp 7652 7658
= 3538 20
imp 7660 95
all 7661
imp 7662 95
imp 114 5546
imp 7663 7664
all 7665
spec 131 118 1296
spec 7666 4521 7667
spec 7659 243 7668
= 118 4521
imp 6537 5535
spec 116 118 1296
spec 7671 4521 7672
= 0 4544
spec 62 118 1296
refl 4521
law 7676
subst 7674 4521 118 7675 7677
mp 7670 7673 7678
mp 7647 7669 7679
= 134 133
imp 7681 95
all 7682
imp 7683 95
= 293 360
imp 7685 95
all 7686
imp 7687 95
= 293 623
imp 7689 95
all 7690
imp 7691 95
= 7653 630
imp 7693 95
all 7694
imp 7695 95
imp 5535 7696
imp 7692 7697
= 293 625
imp 7699 95
all 7700
imp 7701 95
+ 4559 0
= 7703 1627
imp 7704 95
all 7705
imp 7706 95
imp 114 7707
imp 7702 7708
all 7709
= 7703 154
imp 7711 95
all 7712
imp 7713 95
imp 114 7714
imp 555 7715
all 7716
all 7717
spec 163 57 1296
spec 7718 174 7719
spec 7710 118 7720
spec 7698 118 7721
spec 297 20 1296
mp 7688 7722 7723
spec 98 118 1296
mp 7684 7724 7725
mp 7643 7680 7726
mp 7617 7638 7727
mp 7610 7613 7728
mp 522 1296 7729
* 0 7603
+ 7731 133
* 7732 244
+ 7733 8
= 7605 7734
spec 7575 7732 1296
s 532
* 7737 7571
+ 426 7738
* 0 7571
+ 7740 426
* 7741 490
+ 7742 20
= 7739 7743
s 6745
* 6144 574
+ 7746 8
* 7745 7747
+ 574 7748
* 0 7747
+ 7750 574
* 7751 6145
+ 7752 8
= 7749 7753
all 7754
s 6768
* 6179 20
+ 7757 8
* 7756 7758
+ 20 7759
* 0 7758
+ 7761 20
* 7762 6180
+ 7763 8
= 7760 7764
all 7765
all 7766
spec 517 243 1296
spec 7767 133 7768
spec 7755 8 7769
spec 7744 0 7770
mp 7735 7736 7771
intro 7772
mp 7577 7730 7773
intro 7774
mp 7580 1296 7775
= 6823 7585
imp 7777 95
all 7778
imp 7779 95
* 5231 0
= 7781 8
imp 7782 95
all 7783
imp 7784 95
+ 752 8
= 7786 5268
imp 7787 95
all 7788
imp 7789 95
imp 7790 95
imp 5267 7791
imp 7792 95
imp 7785 7793
imp 5275 7794
+ 7746 118
* 7519 7796
= 175 5277
imp 7798 95
all 7799
imp 7800 95
+ 5282 20
= 785 7802
imp 7803 95
all 7804
imp 7805 95
imp 7806 95
imp 7801 7807
imp 7808 95
* 5277 0
= 7810 8
imp 7811 95
all 7812
imp 7813 95
+ 785 8
= 7815 7802
imp 7816 95
all 7817
imp 7818 95
imp 7819 95
imp 7801 7820
imp 7821 95
imp 7814 7822
imp 7809 7823
all 7824
= 175 5900
imp 7826 95
all 7827
imp 7828 95
+ 5905 20
= 1349 7830
imp 7831 95
all 7832
imp 7833 95
imp 7834 95
imp 7829 7835
imp 7836 95
* 5900 0
= 7838 8
imp 7839 95
all 7840
imp 7841 95
+ 1349 8
= 7843 7830
imp 7844 95
all 7845
imp 7846 95
imp 7847 95
imp 7829 7848
imp 7849 95
imp 7842 7850
imp 7837 7851
all 7852
all 7853
= 897 524
imp 7855 95
all 7856
imp 7857 95
imp 7858 95
imp 522 7859
imp 7860 95
+ 897 8
= 7862 524
imp 7863 95
all 7864
imp 7865 95
imp 7866 95
imp 522 7867
imp 7868 95
imp 536 7869
imp 7861 7870
all 7871
all 7872
all 7873
spec 550 574 1296
spec 7874 426 7875
spec 7854 8 7876
spec 7825 0 7877
spec 7795 7797 7878
mp 590 7879 1296
= 6823 7582
imp 7881 95
all 7882
imp 7883 95
* 835 581
s 7885
* 7886 133
s 7887
= 7781 7888
imp 7889 95
all 7890
imp 7891 95
* 7888 8
= 7781 7893
imp 7894 95
all 7895
imp 7896 95
imp 7892 7897
= 7810 20
imp 7899 95
all 7900
imp 7901 95
= 7810 75
imp 7903 95
all 7904
imp 7905 95
imp 7902 7906
all 7907
spec 326 7516 1296
spec 7908 7519 7909
spec 7898 7796 7910
* 9 581
s 7912
* 7913 0
= 7914 7888
imp 7915 95
all 7916
imp 7917 95
imp 1645 7918
spec 7919 8 1296
mp 573 7920 1296
mp 7884 7911 7921
mp 7780 7880 7922
intro 7923
intro 7924
gen 7925
gen 7926
mp 7597 7776 7927
intro 7928
mp 7600 7606 7929
intro 7930
mp 7568 1296 7931
intro 7932
gen 7933
mp 7527 7550 7934
intro 7935
dne 7936
intro 7937
intro 7938
intro 7939
gen 7940
gen 7941
gen 7942
gen 7943
mp 614 7514 7944
intro 7945
mp 522 1296 1296
intro 7947
intro 7948
mp 530 1296 7949
intro 7950
dne 7951
mp 522 1296 7952
mp 528 1296 1296
intro 7954
intro 7955
mp 530 1296 7956
intro 7957
dne 7958
+ 574 20
= 7960 7551
imp 7961 95
all 7962
imp 7963 95
= 6745 20
imp 7965 95
all 7966
+ 581 118
+ 6185 133
= 7968 7969
imp 7970 95
all 7971
imp 7972 95
* 11 6145
+ 7974 118
= 7960 7975
spec 7971 11 1296
* 21 6180
+ 7978 133
= 5815 7979
* 8 6145
+ 7981 118
= 0 581
refl 574
law 7984
subst 7983 574 7982 1296 7985
* 20 6180
+ 7987 133
+ 7988 0
= 7989 7979
= 0 118
* 6180 8
= 0 7992
refl 6745
law 7994
subst 7993 6745 20 1296 7995
refl 20
law 7997
subst 7991 20 6745 7996 7998
+ 7988 7992
= 8000 0
* 133 426
* 0 8002
* 0 426
* 8 8002
* 8 426
+ 8006 118
+ 8005 8007
+ 8 8008
+ 8004 8009
+ 8003 8010
+ 0 8011
= 0 7979
= 7979 0
+ 8005 8006
+ 8 8015
+ 8004 8016
+ 8003 8017
+ 0 8018
+ 8019 118
* 426 574
* 8 8021
* 8 574
* 20 8021
* 20 574
+ 8024 8025
+ 20 8026
+ 8023 8027
+ 8022 8028
+ 8 8029
+ 8030 133
= 8031 0
+ 8018 118
+ 0 8033
+ 8029 133
+ 8 8035
= 8036 11
= 8035 0
+ 8017 118
+ 8003 8039
+ 8028 133
+ 8022 8041
+ 8022 0
= 8042 8043
= 8041 0
+ 8016 118
+ 8004 8046
+ 8027 133
+ 8023 8048
+ 8023 0
= 8049 8050
= 8048 0
+ 8015 118
+ 8 8053
+ 8026 133
+ 20 8055
= 8056 28
+ 8026 0
+ 8025 0
+ 8024 8059
= 8058 8060
* 574 581
* 118 8062
+ 8063 8
+ 8064 0
+ 8063 11
= 8065 8066
all 8067
spec 26 8005 1296
spec 8068 8006 8069
spec 8061 118 8070
refl 8054
law 8072
subst 8057 8053 8008 8071 8073
+ 8027 0
+ 20 8058
= 8075 8076
= 165 3923
all 8078
spec 26 8 1296
spec 8079 8015 8080
spec 8077 118 8081
subst 8052 8054 8009 8074 8082
refl 8047
law 8084
subst 8051 8046 8009 8083 8085
+ 8028 0
+ 8023 8075
= 8087 8088
* 20 581
+ 8090 8
+ 8091 0
+ 8090 11
= 8092 8093
all 8094
spec 26 8004 1296
spec 8095 8016 8096
spec 8089 118 8097
subst 8045 8047 8010 8086 8098
refl 8040
law 8100
subst 8044 8039 8010 8099 8101
+ 8029 0
+ 8022 8087
= 8103 8104
* 20 8062
+ 8106 8
+ 8107 0
+ 8106 11
= 8108 8109
all 8110
spec 26 8003 1296
spec 8111 8017 8112
spec 8105 118 8113
subst 8038 8040 8011 8102 8114
refl 8034
law 8116
subst 8037 8033 8011 8115 8117
+ 8030 0
+ 8 8103
= 8119 8120
spec 26 0 1296
spec 25 8018 8122
spec 8121 118 8123
subst 8032 8034 8012 8118 8124
= 7979 3921
= 7978 0
+ 8002 426
+ 57 8128
* 16 8129
+ 8 20
+ 8021 574
+ 57 8132
* 8131 8133
= 8134 0
+ 8003 8004
+ 0 8136
+ 8137 8016
+ 8022 8023
+ 8 8139
+ 8140 8027
= 8141 0
+ 8136 8016
+ 0 8143
+ 8139 8027
+ 8 8145
= 8146 11
+ 8139 0
+ 8022 8050
= 8148 8149
spec 8111 8004 8112
spec 8150 8016 8151
refl 8144
law 8153
subst 8147 8143 8018 8152 8154
+ 8140 0
+ 8 8148
= 8156 8157
spec 25 8136 8122
spec 8158 8016 8159
subst 8142 8144 8019 8155 8160
* 0 8129
* 8 8129
+ 8162 8163
* 8 8133
* 20 8133
+ 8165 8166
= 8167 0
+ 8137 8163
+ 8140 8166
= 8170 8156
= 8166 0
* 8 57
* 8 8128
+ 8173 8174
* 20 57
* 20 8132
+ 8176 8177
= 8178 0
+ 8 8174
+ 20 8177
= 8181 28
+ 8021 0
* 20 8183
+ 8024 76
= 8184 8185
* 118 11
+ 154 315
= 8187 8188
all 8189
spec 80 8 1296
spec 8190 8002 8191
spec 8186 426 8192
refl 8180
law 8194
subst 8182 8174 8015 8193 8195
+ 0 8177
= 8178 8197
spec 59 8 1296
refl 8175
law 8200
subst 8198 8173 8 8199 8201
subst 8179 8180 8016 8196 8202
* 20 293
+ 8176 76
= 8204 8205
spec 8190 57 8191
spec 8206 8128 8207
subst 8172 8175 8016 8203 8208
refl 8169
law 8210
subst 8171 8163 8016 8209 8211
+ 0 8166
= 8167 8213
= 8165 0
* 0 8128
+ 58 8216
* 8 8132
+ 8173 8218
= 8219 0
+ 0 8216
+ 8 8218
= 8222 11
* 8 8183
+ 8022 65
= 8224 8225
spec 80 0 1296
spec 79 8002 8227
spec 8226 426 8228
refl 8221
law 8230
subst 8223 8216 8136 8229 8231
+ 0 8218
= 8219 8233
spec 59 0 1296
refl 8217
law 8236
subst 8234 58 0 8235 8237
subst 8220 8221 8137 8232 8238
* 8 293
+ 8173 65
= 8240 8241
spec 79 57 8227
spec 8242 8128 8243
subst 8215 8217 8137 8239 8244
refl 8164
law 8246
subst 8214 8162 8137 8245 8247
subst 8168 8169 8138 8212 8248
* 8131 0
+ 65 76
= 8250 8251
spec 86 0 1296
spec 85 8 8253
spec 8252 8129 8254
subst 8135 8164 8138 8249 8255
subst 8135 8138 8019 8161 8256
* 16 6145
* 8131 6180
= 8259 8250
= 6180 0
+ 8128 57
+ 8132 57
= 8263 0
+ 57 426
+ 8002 8265
+ 8021 293
+ 57 8183
= 8267 8268
+ 8062 11
+ 8062 0
+ 8 8271
= 8270 8272
all 8273
spec 37 8002 1296
spec 8274 57 8275
spec 8269 426 8276
+ 426 57
+ 8002 8278
+ 574 57
+ 8021 8280
= 8281 8183
+ 0 574
= 3538 8283
spec 18 426 1296
spec 8284 57 8285
refl 8279
law 8287
subst 8282 8278 8265 8286 8288
+ 8132 0
+ 8021 3538
= 8290 8291
+ 8062 8
+ 8293 0
= 8294 8270
all 8295
spec 26 8002 1296
spec 8296 426 8297
spec 8292 57 8298
subst 8264 8279 8266 8289 8299
subst 8264 8266 8129 8277 8300
s 8128
= 0 8263
+ 8128 1
s 8304
+ 8132 1
s 8306
= 8307 199
add0 8128
law 8309
refl 8305
law 8311
subst 8308 8304 8128 8310 8312
addS 8128 1
law 8314
subst 8264 8305 8302 8313 8315
refl 8262
law 8317
subst 8303 8262 8302 8316 8318
= 6180 199
= 6179 0
+ 57 133
* 8322 426
* 8265 574
= 8324 0
+ 426 8002
spec 8284 8002 8285
+ 7648 8002
* 57 574
+ 8329 8021
+ 0 8021
= 8330 8331
spec 62 426 1296
refl 8328
law 8334
subst 8332 7648 426 8333 8335
* 8265 0
* 426 0
+ 61 8338
= 8337 8339
+ 57 8
* 8341 0
+ 61 65
= 8342 8343
all 8344
spec 86 57 1296
spec 8345 133 8346
spec 8340 426 8347
subst 8325 8328 8326 8336 8348
subst 8325 8326 8128 8327 8349
* 0 574
= 6179 8351
= 625 0
+ 133 57
spec 3910 57 3911
= 0 8278
= 8278 0
+ 133 1
s 8358
+ 426 1
s 8360
= 8361 199
add0 133
law 8363
refl 8359
law 8365
subst 8362 8358 133 8364 8366
addS 133 1
law 8368
subst 8357 8359 623 8367 8369
refl 8354
law 8371
subst 8356 8354 623 8370 8372
subst 8353 8354 8322 8355 8373
refl 6144
law 8375
subst 8352 623 8322 8374 8376
subst 8321 8323 8128 8350 8377
refl 6145
law 8379
subst 8320 6144 8128 8378 8380
subst 8261 8302 8262 8319 8381
subst 8261 8262 8129 8301 8382
refl 8258
law 8384
subst 8260 6145 8129 8383 8385
= 7978 6185
spec 7496 0 7497
refl 7974
law 8389
subst 8387 11 16 8388 8390
subst 8127 8258 8130 8386 8391
subst 8127 8130 8019 8257 8392
refl 7975
law 8394
subst 8126 7974 8019 8393 8395
subst 8014 8020 8012 8125 8396
subst 8013 7975 8012 8397 8395
+ 8009 8137
+ 8025 133
+ 8024 8400
+ 20 8401
+ 8402 8140
= 8403 0
+ 8004 8008
+ 8003 8405
+ 0 8406
+ 8 8407
+ 8023 8401
+ 8022 8409
+ 8 8410
+ 20 8411
= 8412 0
+ 8 8406
+ 0 8414
+ 20 8410
+ 8 8416
= 8417 11
= 8416 0
+ 8 8405
+ 8003 8420
+ 20 8409
+ 8022 8422
= 8423 8043
+ 20 8050
+ 8023 28
= 8425 8426
all 3925
spec 37 8 1296
spec 8428 8004 8429
spec 8427 8008 8430
refl 8421
law 8432
subst 8424 8420 8010 8431 8433
+ 20 8043
+ 8022 28
= 8435 8436
spec 8428 8003 8429
spec 8437 8405 8438
subst 8419 8421 8011 8434 8439
refl 8415
law 8441
subst 8418 8414 8011 8440 8442
spec 8428 0 8429
spec 35 8406 8444
subst 8413 8415 8012 8443 8445
+ 8008 8137
+ 8 8447
+ 8401 8140
+ 20 8449
= 8450 28
= 8449 0
+ 8004 8007
+ 8003 8453
+ 0 8454
+ 8005 8455
+ 8023 8400
+ 8022 8457
+ 8 8458
+ 8024 8459
= 8460 0
+ 8005 8454
+ 0 8462
+ 8024 8458
+ 8 8464
= 8465 11
= 8464 0
+ 8005 8453
+ 8003 8468
+ 8024 8457
+ 8022 8470
= 8471 8043
+ 8024 8050
+ 8024 0
+ 8023 8474
= 8473 8475
+ 8063 0
+ 8 8477
= 8066 8478
all 8479
spec 37 8005 1296
spec 8480 8004 8481
spec 8476 8007 8482
refl 8469
law 8484
subst 8472 8468 8405 8483 8485
+ 8024 8043
+ 8022 8474
= 8487 8488
spec 8480 8003 8481
spec 8489 8453 8490
subst 8467 8469 8406 8486 8491
refl 8463
law 8493
subst 8466 8462 8406 8492 8494
+ 8024 11
+ 8 8474
= 8496 8497
spec 8480 0 8481
spec 8498 8454 8499
subst 8461 8463 8407 8495 8500
+ 8007 8137
+ 8005 8502
+ 8400 8140
+ 8024 8504
= 8505 8474
= 8504 0
+ 8004 118
+ 8003 8508
+ 0 8509
+ 8006 8510
+ 8023 133
+ 8022 8512
+ 8 8513
+ 8025 8514
= 8515 0
+ 8006 8509
+ 0 8517
+ 8025 8513
+ 8 8519
= 8520 11
= 8519 0
+ 8006 8508
+ 8003 8523
+ 8025 8512
+ 8022 8525
= 8526 8043
+ 8025 8050
+ 8023 8059
= 8528 8529
* 118 581
+ 8531 11
+ 8531 0
+ 8 8533
= 8532 8534
all 8535
spec 37 8006 1296
spec 8536 8004 8537
spec 8530 118 8538
refl 8524
law 8540
subst 8527 8523 8453 8539 8541
+ 8025 8043
+ 8022 8059
= 8543 8544
spec 8536 8003 8537
spec 8545 8508 8546
subst 8522 8524 8454 8542 8547
refl 8518
law 8549
subst 8521 8517 8454 8548 8550
+ 8025 11
+ 8 8059
= 8552 8553
spec 8536 0 8537
spec 8554 8509 8555
subst 8516 8518 8455 8551 8556
+ 118 8137
+ 8006 8558
+ 133 8140
+ 8025 8560
= 8561 8059
= 8560 0
+ 118 8136
+ 0 8564
+ 133 8139
+ 8 8566
= 8567 11
= 8566 0
+ 118 8004
+ 8003 8570
+ 133 8023
+ 8022 8572
= 8573 8043
spec 3961 8004 3962
refl 8571
law 8576
subst 8574 8570 8508 8575 8577
+ 133 8043
+ 8022 134
= 8579 8580
+ 426 11
= 8582 3610
all 8583
spec 37 118 1296
spec 8584 8003 8585
spec 8581 8004 8586
subst 8569 8571 8509 8578 8587
refl 8565
law 8589
subst 8568 8564 8509 8588 8590
spec 8584 0 8585
spec 3928 8136 8592
subst 8563 8565 8510 8591 8593
refl 8559
law 8595
subst 8562 8558 8510 8594 8596
+ 8400 0
+ 8025 134
= 8598 8599
+ 8531 8
+ 8601 0
= 8602 8532
all 8603
spec 26 8006 1296
spec 8604 118 8605
spec 8600 8137 8606
subst 8507 8559 8511 8597 8607
subst 8507 8511 8455 8557 8608
refl 8503
law 8610
subst 8506 8502 8455 8609 8611
+ 8401 0
+ 8024 8598
= 8613 8614
spec 8068 8007 8069
spec 8615 8137 8616
subst 8452 8503 8456 8612 8617
subst 8452 8456 8407 8501 8618
refl 8448
law 8620
subst 8451 8447 8407 8619 8621
+ 8402 0
+ 20 8613
= 8623 8624
spec 8079 8008 8080
spec 8625 8137 8626
subst 8404 8448 8408 8622 8627
subst 8404 8408 8012 8446 8628
+ 8009 6745
+ 8402 7992
= 8631 8623
= 7992 0
* 8129 0
* 8133 8
= 8635 0
* 8128 0
+ 61 8637
* 8132 8
+ 224 8639
= 8640 0
+ 0 8637
+ 8 8639
= 8643 11
= 8639 0
* 8002 0
+ 8646 8338
* 8021 8
* 574 8
+ 8648 8649
= 8650 0
+ 8003 8338
+ 8022 8649
= 8653 8043
* 574 0
= 8655 8351
spec 72 426 1296
spec 8656 0 8657
refl 8652
law 8659
subst 8654 8338 8004 8658 8660
+ 0 8649
= 8650 8662
= 8648 0
* 133 8004
* 426 8023
= 8666 0
* 0 133
* 8668 426
* 8006 0
* 8 8338
= 8670 8671
spec 92 0 1296
spec 91 133 8673
spec 8672 426 8674
* 133 0
* 8676 426
* 426 8
* 8678 574
= 8679 8351
= 8338 8004
spec 72 133 1296
spec 8681 0 8682
refl 8677
law 8684
subst 8680 8676 8668 8683 8685
= 0 8679
* 8678 0
* 426 65
= 8688 8689
* 8649 0
* 574 65
= 8691 8692
all 8693
spec 92 133 1296
spec 8694 0 8695
spec 8690 426 8696
subst 8687 8677 8665 8697 8685
subst 8667 8677 8669 8686 8698
subst 8667 8669 8003 8675 8699
* 133 8338
* 426 8649
= 8702 8338
refl 8701
law 8704
subst 8703 8338 8004 8658 8705
* 8021 0
* 426 8655
= 8707 8708
spec 8694 426 8695
spec 8709 0 8710
subst 8664 8701 8665 8706 8711
subst 8664 8665 8003 8700 8712
refl 8647
law 8714
subst 8663 8646 8003 8713 8715
subst 8651 8652 8136 8661 8716
* 8132 0
+ 8707 8655
= 8718 8719
* 8293 0
* 8062 0
+ 8722 65
= 8721 8723
all 8724
spec 86 8002 1296
spec 8725 426 8726
spec 8720 0 8727
subst 8645 8647 8136 8717 8728
refl 8642
law 8730
subst 8644 8637 8136 8729 8731
+ 0 8639
= 8640 8733
spec 62 0 1296
refl 8638
law 8736
subst 8734 61 0 8735 8737
subst 8641 8642 8137 8732 8738
* 8133 0
+ 61 8718
= 8740 8741
spec 8345 8128 8346
spec 8742 0 8743
subst 8636 8638 8137 8739 8744
= 7992 70
subst 8746 6145 8129 8383 7995
subst 8633 8634 8137 8745 8747
refl 8630
law 8749
subst 8632 6745 8137 8748 8750
+ 0 7992
= 8000 8752
= 7988 0
= 7988 3921
= 7987 0
= 7987 76
refl 7981
law 8758
subst 8757 6145 8129 8383 8759
subst 8756 8163 8016 8209 8760
refl 7982
law 8762
subst 8755 7981 8016 8761 8763
subst 8754 8046 8009 8083 8764
+ 7982 6745
refl 8766
law 8767
subst 8753 7982 8009 8765 8768
subst 8001 8630 8399 8751 8769
subst 8001 8399 8012 8629 8770
subst 8001 8012 7975 8398 8771
subst 7990 6745 20 7999 8772
subst 7980 7982 574 7986 8773
mp 7976 7977 8774
intro 8775
mp 7973 1296 8776
intro 8777
gen 8778
mp 7967 1296 8779
intro 8780
dne 8781
mp 7964 1296 8782
intro 8783
gen 8784
mp 527 7959 8785
intro 8786
dne 8787
mp 541 7953 8788
intro 8789
intro 8790
intro 8791
gen 8792
gen 8793
gen 8794
gen 8795
gen 8796
mp 551 7946 8797
intro 8798
* 133 118
+ 8800 20
* 728 8801
+ 118 8802
= 8803 0
* 8 118
* 0 8805
* 20 118
* 0 8807
* 118 118
* 20 8809
* 0 8810
+ 20 8807
+ 8 8812
+ 8811 8813
+ 8808 8814
+ 8806 8815
+ 70 8816
* 8 8801
+ 8818 118
* 8819 623
+ 8820 20
= 0 8821
= 8821 0
+ 8811 8812
+ 8808 8824
+ 8806 8825
+ 70 8826
+ 8827 8
* 8 20
* 20 133
* 8 8830
* 118 133
* 8 8832
* 133 133
* 118 8834
* 8 8835
+ 118 8832
+ 8836 8837
+ 8833 8838
+ 8831 8839
+ 8829 8840
+ 8841 20
= 8842 0
+ 8826 8
+ 70 8844
+ 8840 20
+ 8829 8846
+ 8829 0
= 8847 8848
= 8846 0
+ 8825 8
+ 8806 8851
+ 8839 20
+ 8831 8853
+ 8831 0
= 8854 8855
= 8853 0
+ 8824 8
+ 8808 8858
+ 8838 20
+ 8833 8860
+ 8833 0
= 8861 8862
= 8860 0
+ 8812 8
+ 8811 8865
+ 8837 20
+ 8836 8867
+ 8836 0
= 8868 8869
= 8867 0
+ 8 8807
+ 20 8872
+ 20 119
= 1598 8874
spec 3929 8 3930
spec 8875 8807 8876
+ 8807 8
+ 20 8878
+ 8832 20
+ 118 8880
= 8881 119
+ 8832 0
+ 0 8832
= 8883 8884
spec 18 8807 1296
spec 8885 8 8886
refl 8879
law 8888
subst 8882 8878 8872 8887 8889
+ 8837 0
+ 118 8883
= 8891 8892
spec 3945 8807 3946
spec 8893 8 8894
subst 8871 8879 8873 8890 8895
subst 8871 8873 8813 8877 8896
refl 8866
law 8898
subst 8870 8865 8813 8897 8899
+ 8838 0
+ 8836 8891
= 8901 8902
* 426 426
* 133 8904
* 20 8905
+ 8906 8
+ 8907 0
+ 8906 11
= 8908 8909
all 8910
spec 26 8811 1296
spec 8911 8812 8912
spec 8903 8 8913
subst 8864 8866 8814 8900 8914
refl 8859
law 8916
subst 8863 8858 8814 8915 8917
+ 8839 0
+ 8833 8901
= 8919 8920
* 20 8002
+ 8922 8
+ 8923 0
+ 8922 11
= 8924 8925
all 8926
spec 26 8808 1296
spec 8927 8824 8928
spec 8921 8 8929
subst 8857 8859 8815 8918 8930
refl 8852
law 8932
subst 8856 8851 8815 8931 8933
+ 8840 0
+ 8831 8919
= 8935 8936
* 118 426
* 20 8938
+ 8939 8
+ 8940 0
+ 8939 11
= 8941 8942
all 8943
spec 26 8806 1296
spec 8944 8825 8945
spec 8937 8 8946
subst 8850 8852 8816 8934 8947
refl 8845
law 8949
subst 8849 8844 8816 8948 8950
+ 8841 0
+ 8829 8935
= 8952 8953
+ 8878 0
+ 8807 11
= 8955 8956
all 8957
spec 26 70 1296
spec 8958 8826 8959
spec 8954 8 8960
subst 8843 8845 8817 8951 8961
= 8821 45
= 8820 0
+ 8808 20
+ 70 8965
+ 57 118
* 8966 8967
+ 8833 118
+ 8829 8969
* 8970 8322
= 8971 0
+ 70 8806
+ 8973 8825
+ 8829 8831
+ 8975 0
+ 8829 8855
= 8976 8977
spec 8958 8806 8959
spec 8978 8825 8979
* 70 8967
* 8965 8967
+ 8981 8982
* 8829 8322
* 8969 8322
+ 8984 8985
= 8986 0
+ 8973 8982
+ 8975 8985
= 8989 8976
= 8985 0
+ 8808 8811
+ 8992 8812
+ 8833 8836
+ 8994 0
+ 8833 8869
= 8995 8996
spec 8927 8811 8928
spec 8997 8812 8998
* 8808 8967
* 20 8967
+ 9000 9001
* 8833 8322
* 118 8322
+ 9003 9004
= 9005 0
+ 8992 9001
+ 8994 9004
= 9008 8995
= 9004 0
+ 8176 8807
* 118 57
+ 9012 8832
= 9013 8884
spec 59 20 1296
refl 9011
law 9016
subst 9014 8176 20 9015 9017
* 118 293
+ 9012 315
= 9019 9020
* 133 11
* 133 8
+ 9023 8676
= 9022 9024
all 9025
spec 80 20 1296
spec 9026 57 9027
spec 9021 118 9028
subst 9010 9011 8812 9018 9029
refl 9007
law 9031
subst 9009 9001 8812 9030 9032
+ 0 9004
= 9005 9034
= 9003 0
* 8808 57
* 8808 118
+ 9037 9038
* 8833 57
* 8833 133
+ 9040 9041
= 9042 0
+ 8808 9038
+ 8833 9041
= 9045 8862
= 9041 0
* 8807 118
* 0 9048
* 8832 133
* 8 9050
= 9051 65
* 8832 0
* 118 8676
= 9053 9054
* 9023 0
* 133 65
= 9056 9057
all 9058
spec 92 20 1296
spec 9059 118 9060
spec 9055 118 9061
refl 9049
law 9063
subst 9052 9048 8810 9062 9064
* 8833 0
* 8 9053
= 9066 9067
spec 91 8807 8673
spec 9068 118 9069
subst 9047 9049 8811 9065 9070
refl 9044
law 9072
subst 9046 9038 8811 9071 9073
+ 0 9041
= 9042 9075
spec 59 8808 1296
refl 9039
law 9078
subst 9076 9037 8808 9077 9079
subst 9043 9044 8992 9074 9080
* 8833 293
+ 9040 9066
= 9082 9083
* 8922 11
* 8922 8
* 8922 0
+ 9086 9087
= 9085 9088
all 9089
spec 80 8808 1296
spec 9090 57 9091
spec 9084 118 9092
subst 9036 9039 8992 9081 9093
refl 9002
law 9095
subst 9035 9000 8992 9094 9096
subst 9006 9007 8993 9033 9097
* 8969 0
+ 9066 315
= 9099 9100
* 8923 0
+ 9087 65
= 9102 9103
all 9104
spec 86 8808 1296
spec 9105 20 9106
spec 9101 8967 9107
subst 8991 9002 8993 9098 9108
subst 8991 8993 8825 8999 9109
refl 8988
law 9111
subst 8990 8982 8825 9110 9112
+ 0 8985
= 8986 9114
= 8984 0
* 70 57
* 70 118
+ 9117 9118
* 8829 57
* 8829 133
+ 9120 9121
= 9122 0
+ 70 9118
+ 8829 9121
= 9125 8848
* 8829 0
* 8 76
= 9127 9128
spec 91 8 8673
spec 9129 118 9130
refl 9124
law 9132
subst 9126 9118 8806 9131 9133
+ 0 9121
= 9122 9135
spec 59 70 1296
refl 9119
law 9138
subst 9136 9117 70 9137 9139
subst 9123 9124 8973 9134 9140
* 8829 293
+ 9120 9127
= 9142 9143
* 8807 11
* 8807 8
* 8807 0
+ 9146 9147
= 9145 9148
all 9149
spec 80 70 1296
spec 9150 57 9151
spec 9144 118 9152
subst 9116 9119 8973 9141 9153
refl 8983
law 9155
subst 9115 8981 8973 9154 9156
subst 8987 8988 8974 9113 9157
* 8970 0
+ 9127 9099
= 9159 9160
* 8878 0
+ 9147 65
= 9162 9163
all 9164
spec 86 70 1296
spec 9165 8965 9166
spec 9161 8967 9167
subst 8972 8983 8974 9158 9168
subst 8972 8974 8827 8980 9169
* 8966 360
* 8970 623
= 9172 9159
= 623 0
+ 118 57
spec 3961 57 3962
= 0 8354
= 8354 0
s 4102
= 8359 199
add0 118
law 9181
refl 9179
law 9183
subst 9180 4102 118 9182 9184
addS 118 1
law 9186
subst 9178 9179 360 9185 9187
refl 9175
law 9189
subst 9177 9175 360 9188 9190
subst 9174 9175 8967 9176 9191
refl 9171
law 9193
subst 9173 360 8967 9192 9194
* 0 623
= 8820 9196
= 8819 0
+ 70 8808
+ 9199 20
+ 8829 8833
+ 9201 0
+ 8829 8862
= 9202 9203
spec 8958 8808 8959
spec 9204 20 9205
= 8819 5815
= 8818 0
* 0 8872
* 8 28
+ 8829 65
= 9210 9211
spec 79 8 8227
spec 9212 8807 9213
= 8818 65
= 8801 0
= 8801 45
= 8676 8668
spec 72 118 1296
spec 9218 20 9219
refl 507
law 9221
subst 9217 410 8807 9220 9222
subst 9216 8878 8872 8887 9223
refl 510
law 9225
subst 9215 507 8872 9224 9226
subst 9208 9209 9199 9214 9227
refl 511
law 9229
subst 9207 510 9199 9228 9230
subst 9198 9200 8966 9206 9231
refl 512
law 9233
subst 9197 511 8966 9232 9234
subst 8964 9171 8968 9195 9235
subst 8964 8968 8827 9170 9236
refl 513
law 9238
subst 8963 512 8827 9237 9239
subst 8823 8828 8817 8962 9240
subst 8822 513 8817 9241 9239
+ 8811 8872
+ 8808 9243
+ 8806 9244
+ 70 9245
+ 20 9246
+ 20 8832
+ 8836 9248
+ 8833 9249
+ 8831 9250
+ 8829 9251
+ 118 9252
= 9253 0
+ 20 9245
+ 70 9255
+ 118 9251
+ 8829 9257
= 9258 8848
= 9257 0
+ 20 9244
+ 8806 9261
+ 118 9250
+ 8831 9263
= 9264 8855
= 9263 0
+ 20 9243
+ 8808 9267
+ 118 9249
+ 8833 9269
= 9270 8862
= 9269 0
+ 8811 8873
+ 118 9248
+ 8836 9274
= 9275 8869
refl 9273
law 9277
subst 9276 8873 8813 8877 9278
+ 118 8869
+ 8836 119
= 9280 9281
spec 3929 8811 3930
spec 9282 8872 9283
subst 9272 9273 8814 9279 9284
refl 9268
law 9286
subst 9271 9267 8814 9285 9287
+ 118 8862
+ 8833 119
= 9289 9290
spec 3929 8808 3930
spec 9291 9243 9292
subst 9266 9268 8815 9288 9293
refl 9262
law 9295
subst 9265 9261 8815 9294 9296
+ 118 8855
+ 8831 119
= 9298 9299
spec 3929 8806 3930
spec 9300 9244 9301
subst 9260 9262 8816 9297 9302
refl 9256
law 9304
subst 9259 9255 8816 9303 9305
+ 118 8848
+ 8829 119
= 9307 9308
spec 3929 70 3930
spec 9309 9245 9310
subst 9254 9256 8817 9306 9311
= 8803 119
= 8802 0
* 0 118
+ 0 9315
+ 57 9316
* 9317 8872
* 8 133
+ 8 9319
+ 57 9320
* 9321 9248
= 9322 0
+ 8806 8992
+ 70 9324
+ 8872 9325
+ 8831 8994
+ 8829 9327
+ 9248 9328
= 9329 0
+ 8811 8807
+ 8808 9331
+ 8806 9332
+ 70 9333
+ 8 9334
+ 8836 8832
+ 8833 9336
+ 8831 9337
+ 8829 9338
+ 20 9339
= 9340 0
+ 8 9333
+ 70 9342
+ 20 9338
+ 8829 9344
= 9345 8848
= 9344 0
+ 8 9332
+ 8806 9348
+ 20 9337
+ 8831 9350
= 9351 8855
= 9350 0
+ 8 9331
+ 8808 9354
+ 20 9336
+ 8833 9356
= 9357 8862
+ 20 8869
+ 8836 28
= 9359 9360
spec 8428 8811 8429
spec 9361 8807 9362
refl 9355
law 9364
subst 9358 9354 9243 9363 9365
+ 20 8862
+ 8833 28
= 9367 9368
spec 8428 8808 8429
spec 9369 9331 9370
subst 9353 9355 9244 9366 9371
refl 9349
law 9373
subst 9352 9348 9244 9372 9374
+ 20 8855
+ 8831 28
= 9376 9377
spec 8428 8806 8429
spec 9378 9332 9379
subst 9347 9349 9245 9375 9380
refl 9343
law 9382
subst 9346 9342 9245 9381 9383
+ 20 8848
+ 8829 28
= 9385 9386
spec 8428 70 8429
spec 9387 9333 9388
subst 9341 9343 9246 9384 9389
+ 8807 9325
+ 8 9391
+ 8832 9328
+ 20 9393
= 9394 28
= 9393 0
+ 8807 9324
+ 70 9397
+ 8832 9327
+ 8829 9399
= 9400 8848
= 9399 0
+ 8807 8992
+ 8806 9403
+ 8832 8994
+ 8831 9405
= 9406 8855
= 9405 0
+ 8807 8811
+ 8808 9409
+ 8832 8836
+ 8833 9411
= 9412 8862
spec 8885 8811 8886
refl 9410
law 9415
subst 9413 9409 9331 9414 9416
+ 8832 8862
+ 8833 8883
= 9418 9419
+ 8002 11
+ 8002 0
+ 8 9422
= 9421 9423
all 9424
spec 37 8807 1296
spec 9425 8808 9426
spec 9420 8811 9427
subst 9408 9410 9332 9417 9428
refl 9404
law 9430
subst 9407 9403 9332 9429 9431
+ 8832 8855
+ 8831 8883
= 9433 9434
spec 9425 8806 9426
spec 9435 8992 9436
subst 9402 9404 9333 9432 9437
refl 9398
law 9439
subst 9401 9397 9333 9438 9440
+ 8832 8848
+ 8829 8883
= 9442 9443
spec 9425 70 9426
spec 9444 9324 9445
subst 9396 9398 9334 9441 9446
refl 9392
law 9448
subst 9395 9391 9334 9447 9449
+ 9248 0
+ 20 8883
= 9451 9452
spec 8079 8807 8080
spec 9453 9325 9454
subst 9330 9392 9335 9450 9455
subst 9330 9335 9246 9390 9456
* 57 8872
* 9316 8872
+ 9458 9459
* 57 9248
* 9320 9248
+ 9461 9462
= 9463 0
+ 8872 9459
+ 9248 9462
= 9466 9451
= 9462 0
+ 8806 8811
+ 9199 9469
+ 8831 8836
+ 9201 9471
= 9472 0
+ 8808 9469
+ 70 9474
+ 8833 9471
+ 8829 9476
= 9477 8848
+ 8833 8855
+ 8831 8862
= 9479 9480
+ 8922 0
+ 8 9482
= 8925 9483
all 9484
spec 37 8808 1296
spec 9485 8806 9486
spec 9481 8811 9487
refl 9475
law 9489
subst 9478 9474 9324 9488 9490
spec 9204 9469 9205
subst 9473 9475 9325 9491 9492
* 9315 8872
+ 9209 9494
* 8 9248
* 9319 9248
+ 9496 9497
= 9498 0
+ 9199 9494
+ 9201 9497
= 9501 9202
= 9497 0
* 9315 8
* 9315 8807
+ 9504 9505
* 9319 20
* 9319 8832
+ 9507 9508
= 9509 0
+ 8806 9505
+ 8831 9508
= 9512 8855
= 9508 0
* 118 8807
* 0 9515
* 133 8832
* 8 9517
= 9518 65
= 9517 0
* 410 118
* 8800 133
= 9522 8668
refl 9521
law 9524
subst 9523 410 8807 9220 9525
= 0 9522
* 8800 0
* 133 315
= 9528 9529
all 8690
spec 92 118 1296
spec 9531 20 9532
spec 9530 118 9533
subst 9527 9521 9515 9534 9525
subst 9520 9521 9048 9526 9535
subst 9520 9048 8810 9062 9536
refl 9516
law 9538
subst 9519 9515 8810 9537 9539
* 9319 0
* 8 8676
= 9541 9542
spec 91 118 8673
spec 9543 8807 9544
subst 9514 9516 8811 9540 9545
refl 9511
law 9547
subst 9513 9505 8811 9546 9548
+ 0 9508
= 9509 9550
= 9507 0
* 0 154
* 8 152
= 9554 65
spec 9218 8 9219
refl 9553
law 9557
subst 9555 154 8805 9556 9558
spec 9543 8 9544
subst 9552 9553 8806 9559 9560
refl 9506
law 9562
subst 9551 9504 8806 9561 9563
subst 9510 9511 9469 9549 9564
* 9319 28
+ 9507 9541
= 9566 9567
* 20 426
* 9569 11
* 9569 8
* 9569 0
+ 9571 9572
= 9570 9573
all 9574
spec 80 9315 1296
spec 9575 8 9576
spec 9568 8807 9577
subst 9503 9506 9469 9565 9578
refl 9500
law 9580
subst 9502 9494 9469 9579 9581
+ 0 9497
= 9498 9583
refl 9495
law 9585
subst 9584 9209 9199 9214 9586
subst 9499 9500 9470 9582 9587
* 9320 0
+ 65 9541
= 9589 9590
spec 85 9315 8253
spec 9591 8872 9592
subst 9468 9495 9470 9588 9593
subst 9468 9470 9325 9493 9594
refl 9465
law 9596
subst 9467 9459 9325 9595 9597
+ 0 9462
= 9463 9599
= 9461 0
* 57 8807
+ 224 9602
* 57 8832
+ 4559 9604
= 9605 0
+ 8 9602
+ 20 9604
= 9608 28
spec 62 8807 1296
refl 9607
law 9611
subst 9609 9602 8807 9610 9612
+ 0 9604
= 9605 9614
spec 62 8 1296
refl 9603
law 9617
subst 9615 224 8 9616 9618
subst 9606 9607 8872 9613 9619
* 57 28
+ 4559 61
= 9621 9622
* 57 11
+ 224 61
= 9624 9625
all 9626
spec 80 57 1296
spec 9627 8 9628
spec 9623 8807 9629
subst 9601 9603 8872 9620 9630
refl 9460
law 9632
subst 9600 9458 8872 9631 9633
subst 9464 9465 9326 9598 9634
* 9321 0
+ 61 9589
= 9636 9637
spec 8345 9316 8346
spec 9638 8872 9639
subst 9323 9460 9326 9635 9640
subst 9323 9326 9246 9457 9641
* 9317 507
* 9321 8801
= 9644 9636
refl 9643
law 9646
subst 9645 507 8872 9224 9647
* 0 8801
= 8802 9649
= 728 0
+ 9316 57
+ 9320 57
= 9653 0
+ 57 9315
+ 0 9655
+ 8 293
+ 57 11
= 9657 9658
spec 37 0 1296
spec 36 57 9660
spec 9659 9315 9661
+ 9315 57
+ 0 9663
+ 9319 57
+ 8 9665
= 9666 11
+ 9319 0
+ 0 9319
= 9668 9669
spec 18 9315 1296
spec 9670 57 9671
refl 9664
law 9673
subst 9667 9663 9655 9672 9674
+ 9320 0
+ 8 9668
= 9676 9677
spec 25 9315 8122
spec 9678 57 9679
subst 9654 9664 9656 9675 9680
subst 9654 9656 9317 9662 9681
s 9316
= 0 9653
+ 9316 1
s 9685
+ 9320 1
s 9687
= 9688 199
add0 9316
law 9690
refl 9686
law 9692
subst 9689 9685 9316 9691 9693
addS 9316 1
law 9695
subst 9654 9686 9683 9694 9696
refl 9652
law 9698
subst 9684 9652 9683 9697 9699
= 728 199
= 630 0
* 8967 0
* 8322 8
= 9704 0
+ 61 315
+ 224 9023
= 9707 0
+ 0 315
+ 8 9023
= 9710 11
spec 9218 0 9219
refl 9709
law 9713
subst 9711 315 9315 9712 9714
+ 0 9023
= 9707 9716
refl 9706
law 9718
subst 9717 61 0 8735 9719
subst 9708 9709 9316 9715 9720
* 8322 0
+ 61 8676
= 9722 9723
spec 8345 118 8346
spec 9724 0 9725
subst 9705 9706 9316 9721 9726
= 630 70
refl 365
law 9729
subst 9728 360 8967 9192 9730
subst 9702 9703 9316 9727 9731
refl 506
law 9733
subst 9701 365 9316 9732 9734
subst 9651 9683 9652 9700 9735
subst 9651 9652 9317 9682 9736
refl 508
law 9738
subst 9650 506 9317 9737 9739
subst 9314 9643 9318 9648 9740
subst 9314 9318 9246 9642 9741
refl 509
law 9743
subst 9313 508 9246 9742 9744
subst 8804 9247 8817 9312 9745
subst 8804 8817 513 9242 9746
gen 9747
gen 9748
gen 9749
gen 9750
mp 518 8799 9751
intro 9752
imp 485 7523
all 9754
imp 9755 95
all 9756
imp 9757 95
imp 210 9758
all 9759
spec 9759 0 1296
spec 98 0 1296
mp 98 9761 9762
intro 9763
imp 364 7523
all 9765
imp 9766 95
all 9767
imp 9768 95
imp 441 9769
imp 9759 9770
all 9771
= 10 1
imp 9773 95
all 9774
imp 9775 95
imp 9776 496
all 9777
imp 9778 95
all 9779
imp 9780 95
imp 103 9781
ind 9759
* 9 118
s 9784
* 9785 0
* 244 1
s 9787
= 9786 9788
imp 9789 95
all 9790
imp 9791 95
imp 9776 9792
all 9793
spec 9779 1 1296
spec 187 0 1296
imp 103 192
imp 242 9797
= 727 20
imp 9799 95
all 9800
imp 9801 95
imp 114 4646
imp 9802 9803
all 9804
spec 131 199 1296
spec 9805 1 9806
spec 9798 0 9807
mp 9776 9808 1296
spec 103 0 1296
mp 103 9809 9810
mp 186 9796 9811
intro 9812
dne 9813
intro 9814
gen 9815
mp 9794 9795 9816
intro 9817
intro 9818
mp 9782 9783 9819
spec 6704 8 6705
mp 108 9821 6707
mp 441 9822 1296
mp 210 1296 9823
= 10 623
imp 9825 95
all 9826
imp 9827 95
* 6180 20
s 9829
= 7533 9830
imp 9831 95
all 9832
imp 9833 95
imp 9828 9834
all 9835
imp 9836 95
all 9837
imp 9838 95
* 446 8
= 9840 7745
imp 9841 95
all 9842
imp 9843 95
imp 9844 95
all 9845
= 119 118
imp 9847 95
all 9848
imp 9849 95
* 576 8
= 9851 7756
imp 9852 95
all 9853
imp 9854 95
imp 9855 95
all 9856
imp 9857 95
imp 997 9858
imp 7684 9859
imp 6178 9860
imp 6171 9861
imp 5699 6228
imp 306 9863
all 9864
* 747 8
s 7781
= 9866 9867
imp 9868 95
all 9869
imp 9870 95
imp 9871 95
all 9872
imp 9873 95
imp 441 9874
imp 6309 9875
imp 9865 9876
imp 6224 9877
all 9878
= 293 581
imp 9880 95
all 9881
imp 9882 95
= 65 752
imp 9884 95
all 9885
imp 9886 95
imp 425 9887
imp 306 9888
all 9889
* 780 8
* 5376 0
s 9892
= 9891 9893
imp 9894 95
all 9895
imp 9896 95
imp 9897 95
all 9898
imp 9899 95
imp 441 9900
imp 437 9901
imp 9890 9902
imp 9883 9903
all 9904
all 9905
spec 462 118 1296
spec 9906 20 9907
spec 9879 20 9908
spec 9862 8 9909
mp 421 9910 1296
mp 433 9911 1296
spec 98 20 1296
mp 9850 9912 9913
mp 802 9914 1296
= 10 625
imp 9916 95
all 9917
imp 9918 95
* 7886 20
s 9920
= 7914 9921
imp 9922 95
all 9923
imp 9924 95
imp 9919 9925
all 9926
imp 9927 95
all 9928
imp 9929 95
= 10 835
imp 9931 95
all 9932
imp 9933 95
* 6453 0
* 6484 20
s 9936
= 9935 9937
imp 9938 95
all 9939
imp 9940 95
imp 9934 9941
all 9942
imp 9943 95
all 9944
imp 9945 95
* 133 9921
+ 9947 20
* 7886 9948
s 9949
= 7914 9950
imp 9951 95
all 9952
imp 9953 95
imp 9919 9954
all 9955
* 20 7745
+ 9957 0
spec 9944 9958 1296
* 780 0
= 9960 8
imp 9961 95
all 9962
imp 9963 95
s 7992
* 7582 9965
* 118 9965
+ 9967 8
* 6180 9968
s 9969
= 0 9950
* 7886 0
s 9972
* 133 9973
+ 9974 0
* 7886 9975
s 9976
* 7888 9973
= 9977 9978
* 6484 0
s 9980
* 8 9981
+ 9982 0
* 6484 9983
s 9984
* 6484 8
s 9986
* 9987 9981
= 9985 9988
all 9989
spec 473 6180 1296
spec 9990 118 9991
spec 9979 8 9992
refl 9970
law 9994
subst 9971 9970 9966 9993 9995
= 0 133
imp 9997 95
* 7888 9921
= 7914 9999
imp 10000 95
all 10001
imp 10002 95
* 6484 426
s 10004
= 9960 10005
imp 10006 95
all 10007
imp 10008 95
* 10005 8
= 9960 10010
imp 10011 95
all 10012
imp 10013 95
imp 10009 10014
= 7838 20
imp 10016 95
all 10017
imp 10018 95
= 7838 75
imp 10020 95
all 10021
imp 10022 95
imp 10019 10023
all 10024
* 199 574
s 10026
spec 326 10027 1296
spec 10025 7582 10028
spec 10015 9965 10029
= 9935 10005
imp 10031 95
all 10032
imp 10033 95
imp 1645 10034
spec 10035 0 1296
spec 215 133 7470
spec 329 0 1296
spec 328 133 10038
mp 9919 10039 1296
mp 5539 10037 10040
mp 9998 10041 1296
mp 896 10036 10042
mp 7918 10030 10043
mp 10003 1296 10044
intro 10045
* 6484 118
s 10047
* 10005 10048
= 9935 10049
imp 10050 95
all 10051
imp 10052 95
subst 6938 0 133 1296 7060
* 835 752
s 10055
* 10056 0
= 10057 8
imp 10058 95
all 10059
imp 10060 95
* 9965 7582
= 0 9999
* 7888 0
* 0 7888
= 10064 10065
spec 72 7582 1296
spec 10066 9965 10067
refl 9966
law 10069
subst 10063 9966 10062 10068 10070
* 5346 0
= 10072 9921
imp 10073 95
all 10074
imp 10075 95
= 10057 10048
imp 10077 95
all 10078
imp 10079 95
* 10048 8
= 10057 10081
imp 10082 95
all 10083
imp 10084 95
imp 10080 10085
* 3583 785
s 10087
* 10088 0
= 10089 20
imp 10090 95
all 10091
imp 10092 95
= 10089 75
imp 10094 95
all 10095
imp 10096 95
imp 10093 10097
all 10098
spec 326 5317 1296
spec 10099 9965 10100
spec 10086 7582 10101
* 5317 20
= 10103 9965
spec 10074 20 1296
mp 10104 10105 1296
intro 10106
mp 10076 10102 10107
subst 10061 10062 9966 10071 10108
subst 10053 133 0 10054 10109
mp 10003 1296 10110
intro 10111
mp 9998 10046 10112
intro 10113
dne 10114
subst 9964 9966 9970 9996 10115
intro 10116
gen 10117
mp 9956 9959 10118
intro 10119
mp 9946 1296 10120
intro 10121
gen 10122
mp 9843 1296 10123
intro 10124
dne 10125
mp 9930 1296 10126
intro 10127
gen 10128
mp 9846 9915 10129
intro 10130
dne 10131
mp 9839 1296 10132
intro 10133
gen 10134
mp 9757 9824 10135
intro 10136
dne 10137
intro 10138
intro 10139
gen 10140
mp 9772 9820 10141
mp 9760 9764 10142
intro 10143
intro 10144
gen 10145
gen 10146
mp 505 9753 10147
intro 10148
s 154
* 20 10150
+ 10151 8
* 118 10152
s 10153
= 10154 0
* 20 20
* 8 10156
* 0 10157
* 0 20
+ 10159 8829
+ 10158 10160
+ 57 10161
s 410
* 10163 10150
= 0 10164
= 10164 0
+ 57 8829
+ 57 10159
* 10167 10168
+ 57 8807
+ 57 8805
* 10170 10171
= 10172 0
+ 10158 8829
+ 10168 10174
* 8 8810
+ 10176 8807
+ 10171 10177
= 10178 0
+ 10159 10174
+ 57 10180
+ 8805 10177
+ 57 10182
= 10183 293
+ 10176 0
+ 8805 10185
+ 8805 0
+ 10176 10187
= 10186 10188
+ 8830 11
+ 8830 0
+ 8 10191
= 10190 10192
all 10193
spec 37 10159 1296
spec 10194 10158 10195
spec 10189 8829 10196
refl 10181
law 10198
subst 10184 10180 10161 10197 10199
+ 10171 0
+ 57 10187
= 10201 10202
+ 8341 0
= 10204 9658
all 10205
spec 26 57 1296
spec 10206 10159 10207
spec 10203 10174 10208
subst 10179 10181 10162 10200 10209
* 57 10168
* 8829 10168
+ 10211 10212
* 57 10171
* 8807 10171
+ 10214 10215
= 10216 0
+ 10168 10212
+ 10171 10215
= 10219 10201
= 10215 0
+ 8829 10158
+ 8807 0
+ 0 8807
= 10223 10224
spec 18 8829 1296
spec 10225 10158 10226
* 8829 10159
+ 9120 10228
* 8807 57
* 8807 8805
+ 10230 10231
= 10232 0
+ 8829 10228
+ 8807 10231
= 10235 10223
= 10231 0
* 0 10156
* 8 10238
* 8 8809
* 20 10240
= 10241 0
* 70 10156
spec 9129 10156 9130
* 65 10156
* 75 8809
* 0 8809
= 10246 10247
= 76 10159
spec 72 8 1296
spec 10249 0 10250
refl 10245
law 10252
subst 10248 65 70 10251 10253
= 0 10246
* 154 0
* 118 65
= 10256 10257
all 10258
spec 92 8 1296
spec 10259 0 10260
spec 90 10156 10261
subst 10255 10245 10239 10262 10253
subst 10242 10245 10243 10254 10263
subst 10242 10243 10158 10244 10264
* 20 10159
* 8 10266
* 118 8805
* 20 10268
= 10269 76
= 10268 0
* 10159 20
* 8805 0
* 8 315
= 10273 10274
spec 91 20 8673
spec 10275 20 10276
* 76 20
* 154 118
= 10279 9315
= 315 9315
spec 72 20 1296
spec 10281 0 10282
refl 10278
law 10284
subst 10280 76 10159 10283 10285
= 0 10279
spec 9059 0 9060
spec 10258 20 10288
subst 10287 10278 10266 10289 10285
subst 10271 10278 10272 10286 10290
subst 10271 10272 10238 10277 10291
refl 10267
law 10293
subst 10270 10266 10238 10292 10294
* 20 315
= 9147 10296
spec 10259 20 10260
spec 10297 10159 10298
subst 10237 10267 10239 10295 10299
subst 10237 10239 10158 10265 10300
refl 10234
law 10302
subst 10236 10228 10158 10301 10303
+ 0 10231
= 10232 10305
spec 59 8829 1296
refl 10229
law 10308
subst 10306 9120 8829 10307 10309
subst 10233 10234 10222 10304 10310
* 8807 293
+ 10230 9147
= 10312 10313
* 8832 11
* 8832 8
+ 10316 9053
= 10315 10317
all 10318
spec 80 8829 1296
spec 10319 57 10320
spec 10314 10159 10321
subst 10221 10229 10222 10311 10322
subst 10221 10222 10174 10227 10323
refl 10218
law 10325
subst 10220 10212 10174 10324 10326
+ 0 10215
= 10216 10328
= 10214 0
* 57 57
* 57 10159
+ 10331 10332
* 57 8805
+ 10331 10334
= 10335 0
+ 57 10332
+ 57 10334
= 10338 293
spec 62 10159 1296
refl 10337
law 10341
subst 10339 10332 10159 10340 10342
+ 0 10334
= 10335 10344
spec 62 57 1296
refl 10333
law 10347
subst 10345 10331 57 10346 10348
subst 10336 10337 10168 10343 10349
* 57 293
+ 10331 61
= 10351 10352
spec 9627 57 9628
spec 10353 10159 10354
subst 10330 10333 10168 10350 10355
refl 10213
law 10357
subst 10329 10211 10168 10356 10358
subst 10217 10218 10175 10327 10359
* 10170 0
+ 61 9147
= 10361 10362
spec 8345 8829 8346
spec 10363 10168 10364
subst 10173 10213 10175 10360 10365
subst 10173 10175 10162 10210 10366
* 10167 464
* 10170 10150
= 10369 10361
= 10150 0
+ 10159 57
+ 0 8805
= 10187 10373
spec 18 10159 1296
spec 10374 57 10375
s 10159
+ 8805 57
= 0 10378
= 10378 0
+ 10159 1
s 10381
+ 8805 1
s 10383
= 10384 199
add0 10159
law 10386
refl 10382
law 10388
subst 10385 10381 10159 10387 10389
addS 10159 1
law 10391
subst 10380 10382 10377 10390 10392
refl 10372
law 10394
subst 10379 10372 10377 10393 10395
= 10150 199
refl 464
law 10398
subst 10397 76 10159 10283 10399
subst 10371 10377 10372 10396 10400
subst 10371 10372 10168 10376 10401
refl 10368
law 10403
subst 10370 464 10168 10402 10404
* 0 10150
= 10164 10406
= 10163 0
+ 8829 57
spec 10225 57 10226
s 8829
+ 8807 57
= 0 10412
= 10412 0
+ 8829 1
s 10415
+ 8807 1
s 10417
= 10418 199
add0 8829
law 10420
refl 10416
law 10422
subst 10419 10415 8829 10421 10423
addS 8829 1
law 10425
subst 10414 10416 10411 10424 10426
refl 10409
law 10428
subst 10413 10409 10411 10427 10429
= 10163 199
spec 10281 8 10282
refl 469
law 10433
subst 10431 75 8829 10432 10434
subst 10408 10411 10409 10430 10435
subst 10408 10409 10167 10410 10436
refl 470
law 10438
subst 10407 469 10167 10437 10439
subst 10166 10368 10169 10405 10440
subst 10166 10169 10162 10367 10441
subst 10165 470 10162 10442 10439
+ 10161 57
+ 8805 8807
+ 10176 10445
+ 10446 57
= 10447 0
+ 57 10160
+ 10158 10449
+ 10176 293
+ 57 10185
= 10451 10452
* 20 8835
+ 10454 11
+ 10454 0
+ 8 10456
= 10455 10457
all 10458
spec 37 10158 1296
spec 10459 57 10460
spec 10453 10160 10461
+ 10160 57
+ 10158 10463
+ 10445 57
+ 10176 10465
= 10466 10185
= 10465 0
+ 10159 10167
+ 8805 293
= 10470 10202
spec 10194 57 10195
spec 10471 8829 10472
+ 10159 10409
+ 8805 10412
= 10475 10187
refl 10474
law 10477
subst 10476 10409 10167 10410 10478
+ 10445 0
+ 8805 10223
= 10480 10481
+ 8830 8
+ 10483 0
= 10484 10190
all 10485
spec 26 10159 1296
spec 10486 8829 10487
spec 10482 57 10488
subst 10468 10474 10469 10479 10489
subst 10468 10469 10449 10473 10490
refl 10464
law 10492
subst 10467 10463 10449 10491 10493
+ 10446 0
+ 10176 10480
= 10495 10496
+ 10454 8
+ 10498 0
= 10499 10455
all 10500
spec 26 10158 1296
spec 10501 10160 10502
spec 10497 57 10503
subst 10448 10464 10450 10494 10504
subst 10448 10450 10162 10462 10505
s 10161
= 0 10447
+ 10161 1
s 10509
+ 10446 1
s 10511
= 10512 199
add0 10161
law 10514
refl 10510
law 10516
subst 10513 10509 10161 10515 10517
addS 10161 1
law 10519
subst 10448 10510 10507 10518 10520
refl 10444
law 10522
subst 10508 10444 10507 10521 10523
= 10154 199
= 10153 0
* 0 8829
+ 10527 8
+ 0 10528
* 20 10529
* 8 8807
+ 10531 20
+ 8 10532
* 118 10533
= 10534 0
* 20 10528
+ 76 10536
* 118 10532
+ 154 10538
= 10539 0
+ 10159 10536
+ 8805 10538
= 10542 10187
= 10538 0
* 20 10527
+ 10545 75
* 118 10531
+ 10547 410
= 10548 0
+ 10158 75
+ 10176 410
= 10551 10185
refl 10550
law 10553
subst 10552 75 8829 10432 10554
+ 0 410
= 10548 10556
= 10547 0
* 20 8829
* 0 10559
* 8 9515
= 10561 65
= 9515 0
* 8829 20
spec 10297 20 10298
* 75 20
= 9521 9315
refl 10566
law 10568
subst 10567 75 8829 10432 10569
= 0 9521
* 410 0
* 118 76
= 10572 10573
spec 9059 8 9060
spec 10574 20 10575
subst 10571 10566 10559 10576 10569
subst 10563 10566 10564 10570 10577
subst 10563 10564 10157 10565 10578
refl 10560
law 10580
subst 10562 10559 10157 10579 10581
* 10159 8829
spec 10275 8829 10276
* 76 8829
* 154 8807
= 10586 8808
refl 10585
law 10588
subst 10587 76 10159 10283 10589
= 0 10586
spec 10258 8829 10288
subst 10591 10585 10545 10592 10589
subst 10558 10585 10583 10590 10593
subst 10558 10583 10560 10584 10594
subst 10558 10560 10158 10582 10595
refl 10546
law 10597
subst 10557 10545 10158 10596 10598
subst 10549 10550 10174 10555 10599
+ 10531 0
* 118 10601
+ 10547 315
= 10602 10603
spec 9026 10527 9027
spec 10604 8 10605
subst 10544 10546 10174 10600 10606
refl 10541
law 10608
subst 10543 10536 10174 10607 10609
+ 0 10538
= 10539 10611
refl 10537
law 10613
subst 10612 76 10159 10283 10614
subst 10540 10541 10180 10610 10615
spec 9026 0 9027
spec 8189 10528 10617
subst 10535 10537 10180 10616 10618
subst 10535 10180 10161 10197 10619
= 10153 315
= 10152 0
+ 10528 0
+ 10532 8
= 10624 0
+ 10527 16
+ 10531 11
+ 8 10601
= 10627 10628
* 20 8832
+ 10630 11
+ 10630 0
+ 8 10632
= 10631 10633
all 10634
spec 37 10527 1296
spec 10635 0 10636
spec 10629 8 10637
+ 10527 11
+ 10531 21
= 10640 10601
refl 10639
law 10642
subst 10641 11 16 8388 10643
+ 10532 0
+ 10531 28
= 10645 10646
+ 10630 8
+ 10648 0
= 10649 10631
all 10650
spec 26 10527 1296
spec 10651 8 10652
spec 10647 0 10653
subst 10625 10639 10626 10644 10654
subst 10625 10626 10529 10638 10655
= 10152 16
= 10151 0
* 8 10168
* 20 10171
= 10660 0
+ 8 10527
spec 7496 10527 7497
* 8 10159
+ 8173 10664
* 20 8805
+ 8176 10666
= 10667 0
+ 8 10664
+ 20 10666
= 10670 28
= 10666 0
* 70 20
spec 9129 20 9130
* 65 20
* 75 118
= 10676 9315
refl 10675
law 10678
subst 10677 65 70 10251 10679
= 0 10676
spec 90 20 10261
subst 10681 10675 10664 10682 10679
subst 10672 10675 10673 10680 10683
subst 10672 10673 10527 10674 10684
refl 10669
law 10686
subst 10671 10664 10527 10685 10687
+ 0 10666
= 10667 10689
refl 10665
law 10691
subst 10690 8173 8 8199 10692
subst 10668 10669 10662 10688 10693
spec 8206 10159 8207
subst 10661 10665 10662 10694 10695
subst 10661 10662 10528 10663 10696
= 10151 76
refl 465
law 10699
subst 10698 464 10168 10402 10700
subst 10658 10659 10528 10697 10701
refl 466
law 10703
subst 10657 465 10528 10702 10704
subst 10622 10623 10529 10656 10705
refl 467
law 10707
subst 10621 466 10529 10706 10708
subst 10526 10530 10161 10620 10709
refl 468
law 10711
subst 10525 467 10161 10710 10712
subst 10155 10507 10444 10524 10713
subst 10155 10444 10162 10506 10714
subst 10155 10162 470 10443 10715
gen 10716
gen 10717
gen 10718
mp 474 10149 10719
intro 10720
* 4661 8
* 5317 0
s 10723
= 10722 10724
imp 10725 95
all 10726
imp 10727 95
imp 10728 95
all 10729
imp 10730 95
= 64 426
imp 10732 95
all 10733
spec 6177 199 1296
spec 297 0 1296
mp 297 10735 10736
= 119 133
imp 10738 95
all 10739
imp 10740 95
imp 697 192
imp 6012 10742
spec 9805 20 9806
spec 10743 118 10744
+ 199 8
= 10746 20
spec 483 8 1296
+ 9 20
= 10749 0
+ 57 16
+ 174 8
= 0 10752
= 10752 0
+ 57 20
+ 10755 8
= 10756 0
+ 57 21
= 10758 293
refl 9658
law 10760
subst 10759 11 16 8388 10761
+ 10755 0
+ 57 28
= 10763 10764
spec 10206 8 10207
spec 10765 0 10766
subst 10757 9658 10751 10762 10767
= 10752 16
= 174 0
+ 8 57
spec 7496 57 7497
+ 20 57
= 0 10773
= 10773 0
s 4060
s 4051
= 10777 199
add0 8
law 10779
refl 10776
law 10781
subst 10778 4060 8 10780 10782
addS 8 1
law 10784
subst 10775 10776 9 10783 10785
refl 10771
law 10787
subst 10774 10771 9 10786 10788
subst 10770 10771 8341 10772 10789
refl 10
law 10791
subst 10769 9 8341 10790 10792
subst 10754 10204 10751 10768 10793
subst 10753 10 10751 10794 10792
+ 293 8
spec 10206 0 10207
spec 10205 8 10797
= 10749 45
= 9 0
+ 0 57
spec 18 0 1296
spec 17 57 10802
= 0 10771
= 10771 0
s 2
= 10776 199
add0 0
law 10808
refl 10806
law 10810
subst 10807 2 0 10809 10811
addS 0 1
law 10813
subst 10805 10806 199 10812 10814
refl 10801
law 10816
subst 10804 10801 199 10815 10817
subst 10800 10801 293 10803 10818
refl 10746
law 10820
subst 10799 199 293 10819 10821
subst 10750 10796 10751 10798 10822
subst 10750 10751 10 10795 10823
subst 10750 10 20 1296 10824
mp 10747 10748 10825
intro 10826
mp 485 10745 10827
mp 10741 10828 1296
mp 997 10737 10829
* 6331 8
s 10072
= 10831 10832
imp 10833 95
all 10834
imp 10835 95
imp 10836 95
all 10837
imp 10838 95
* 4661 0
* 4660 4660
* 4660 10841
s 10842
= 10840 10843
imp 10844 95
all 10845
= 293 4660
imp 10847 95
all 10848
imp 10849 95
spec 408 442 1296
= 293 630
imp 10852 95
all 10853
imp 10854 95
imp 306 10855
imp 7692 10856
spec 313 174 1296
spec 10857 426 10858
mp 7688 10859 7723
mp 6224 10860 1296
mp 10850 10851 10861
* 625 752
s 10863
* 10864 8
s 10057
= 10865 10866
imp 10867 95
all 10868
imp 10869 95
imp 10870 95
all 10871
imp 10872 95
* 623 20
* 623 6330
* 10874 10875
+ 10876 8
* 6331 10877
= 10878 10832
imp 10879 95
all 10880
imp 10881 95
* 360 4660
* 4675 10883
+ 10884 0
spec 10871 10885 1296
* 4661 10885
* 5317 10884
s 10888
= 10887 10889
spec 10880 10884 1296
= 10878 0
* 4661 10884
+ 10893 10840
* 6331 10876
+ 10895 10831
= 10896 0
+ 10893 10843
* 6330 6330
* 6330 10899
s 10900
+ 10895 10901
= 10902 0
* 575 10884
s 10904
+ 10893 10905
* 5230 10876
s 10907
+ 10895 10908
= 10909 0
+ 4661 575
* 10911 10884
s 10912
+ 6331 5230
* 10914 10876
s 10915
* 0 10876
s 10917
= 10916 10918
= 0 5346
= 5346 0
+ 360 174
* 10922 574
s 10923
+ 623 360
* 10925 581
s 10926
= 10927 0
+ 4660 575
s 10929
= 0 10914
+ 6331 0
+ 6330 0
s 10933
= 10932 10934
spec 14 4660 1296
spec 10935 575 10936
refl 10911
law 10938
subst 10931 10911 10930 10937 10939
= 10927 199
* 10925 0
+ 633 365
= 10942 10943
+ 625 8
* 10945 0
+ 6934 65
= 10946 10947
all 10948
spec 86 360 1296
spec 10949 174 10950
spec 10944 574 10951
refl 10924
law 10953
subst 10941 10923 10929 10952 10954
subst 10928 10930 10911 10940 10955
* 0 581
s 10957
= 5346 10958
+ 360 20
s 10960
= 0 10925
addS 360 20
law 10963
refl 10922
law 10965
subst 10962 10922 10961 10964 10966
= 625 199
+ 623 118
= 0 10969
refl 10960
law 10971
subst 10970 10960 133 1296 10972
refl 623
law 10974
subst 10968 133 10960 10973 10975
subst 8353 10961 10922 10967 10976
refl 5317
law 10978
subst 10959 623 10922 10977 10979
subst 10921 10924 10911 10956 10980
subst 10920 5317 10911 10981 10979
refl 10913
law 10983
subst 10919 10911 5317 10982 10984
+ 10893 10904
s 10986
+ 10895 10907
s 10988
= 10989 199
= 0 10915
* 10914 0
* 6331 0
* 5230 0
+ 10993 10994
= 10992 10995
+ 10864 8
* 10997 0
* 10864 0
+ 10999 65
= 10998 11000
all 11001
spec 86 4661 1296
spec 11002 575 11003
spec 10996 10884 11004
refl 10912
law 11006
subst 10991 10912 10986 11005 11007
refl 10987
law 11009
subst 10990 10986 10912 11008 11010
addS 10893 10904
law 11012
subst 10910 10987 10913 11011 11013
subst 10910 10913 10889 10985 11014
+ 10895 199
= 10902 11016
= 0 10907
= 10907 0
* 174 4675
* 574 10883
* 11020 11021
* 581 10875
* 0 11023
= 11024 10900
* 360 10874
= 0 11026
= 11026 0
* 360 258
* 623 4394
= 11030 633
refl 11029
law 11032
subst 11031 258 574 1296 11033
+ 10531 8805
+ 8829 11035
+ 8 11036
= 0 11030
= 11030 0
+ 8 8829
* 8967 11040
* 8322 8812
= 11042 0
+ 11040 11035
+ 8812 0
+ 20 10223
= 11045 11046
spec 8079 8829 8080
spec 11047 11035 11048
* 57 11040
* 118 11040
+ 11050 11051
* 57 8812
* 133 8812
+ 11053 11054
= 11055 0
+ 11040 11051
+ 8812 11054
= 11058 11045
= 11054 0
+ 8805 10531
+ 0 8830
= 10191 11062
spec 18 8805 1296
spec 11063 10531 11064
* 118 8829
+ 154 11066
* 133 8807
+ 152 11068
= 11069 0
+ 8805 11066
+ 8830 11068
= 11072 10191
= 11068 0
* 8 410
* 20 8800
= 11076 76
refl 11075
law 11078
subst 11077 410 8807 9220 11079
* 8805 20
* 8830 0
* 20 8676
= 11082 11083
spec 10259 118 10260
spec 11084 20 11085
* 154 20
* 152 118
= 11088 9315
refl 11087
law 11090
subst 11089 154 8805 9556 11091
= 0 11088
* 152 0
* 133 76
= 11094 11095
spec 9531 8 9532
spec 11096 20 11097
subst 11093 11087 11066 11098 11091
subst 11074 11087 11081 11092 11099
subst 11074 11081 11075 11086 11100
subst 11074 11075 10531 11080 11101
refl 11071
law 11103
subst 11073 11066 10531 11102 11104
+ 0 11068
= 11069 11106
refl 11067
law 11108
subst 11107 154 8805 9556 11109
subst 11070 11071 11061 11105 11110
* 133 28
+ 152 8676
= 11112 11113
* 426 11
+ 8678 8338
= 11115 11116
all 11117
spec 80 118 1296
spec 11118 8 11119
spec 11114 8829 11120
subst 11060 11067 11061 11111 11121
subst 11060 11061 11035 11065 11122
refl 11057
law 11124
subst 11059 11051 11035 11123 11125
+ 0 11054
= 11055 11127
= 11053 0
* 57 8829
+ 224 11130
+ 4559 9602
= 11132 0
+ 8 11130
+ 20 9602
= 11135 28
spec 62 8829 1296
refl 11134
law 11138
subst 11136 11130 8829 11137 11139
+ 0 9602
= 11132 11141
refl 11131
law 11143
subst 11142 224 8 9616 11144
subst 11133 11134 11040 11140 11145
spec 9623 8829 9629
subst 11129 11131 11040 11146 11147
refl 11052
law 11149
subst 11128 11050 11040 11148 11150
subst 11056 11057 11044 11126 11151
spec 9724 11040 9725
subst 11043 11052 11044 11152 11153
subst 11043 11044 11037 11049 11154
* 8967 258
* 8322 4394
= 11157 9722
= 4394 0
* 10755 8
* 8967 20
= 11161 0
+ 224 75
+ 4559 410
= 11164 0
+ 8 75
+ 20 410
= 11167 28
refl 11166
law 11169
subst 11168 75 8829 10432 11170
= 11164 10556
refl 11163
law 11173
subst 11172 224 8 9616 11174
subst 11165 11166 11040 11171 11175
= 9703 9706
spec 8345 20 8346
spec 11177 8 11178
subst 11162 11163 11040 11176 11179
= 4394 10159
= 360 0
spec 5816 57 5817
= 0 9175
= 9175 0
= 9179 199
add0 20
law 11187
refl 10777
law 11189
subst 11186 4051 20 11188 11190
addS 20 1
law 11192
subst 11185 10777 174 11191 11193
refl 10773
law 11195
subst 11184 10773 174 11194 11196
subst 11182 10773 10755 11183 11197
refl 258
law 11199
subst 11181 174 10755 11198 11200
subst 11159 11160 11040 11180 11201
refl 11156
law 11203
subst 11158 258 11040 11202 11204
* 0 4394
= 11030 11206
subst 11207 360 8967 9192 11033
subst 11039 11156 11041 11205 11208
subst 11039 11041 11037 11155 11209
subst 11038 11029 11037 11210 11033
+ 8 8805
* 10755 11212
+ 20 8830
* 8967 11214
= 11215 0
+ 8829 10531
+ 11212 11217
+ 8807 10630
+ 11214 11219
= 11220 0
+ 8805 11217
+ 8 11222
+ 8830 11219
+ 20 11224
= 11225 28
= 11224 0
+ 8829 11061
+ 8830 10630
+ 8807 11229
= 11230 10223
refl 11228
law 11232
subst 11231 11061 11035 11065 11233
+ 8830 10223
+ 8807 10191
= 11235 11236
+ 8938 11
+ 8938 0
+ 8 11239
= 11238 11240
all 11241
spec 37 8805 1296
spec 11242 8829 11243
spec 11237 10531 11244
subst 11227 11228 11036 11234 11245
refl 11223
law 11247
subst 11226 11222 11036 11246 11248
+ 11214 0
+ 20 10191
= 11250 11251
spec 8079 8805 8080
spec 11252 11217 11253
subst 11221 11223 11037 11249 11254
* 57 11212
* 20 11212
+ 11256 11257
* 57 11214
* 118 11214
+ 11259 11260
= 11261 0
+ 11212 11257
+ 11214 11260
= 11264 11250
= 11260 0
+ 75 10666
* 118 8830
+ 410 11268
= 11269 0
+ 8829 10666
+ 8807 11268
= 11272 10223
= 11268 0
* 8829 118
spec 10297 118 10298
* 410 133
= 11277 8668
refl 10676
law 11279
subst 11278 75 8829 10432 11280
= 0 11277
spec 10574 118 10575
subst 11282 10676 10666 11283 11280
subst 11274 10676 11275 11281 11284
subst 11274 11275 10531 11276 11285
refl 11271
law 11287
subst 11273 10666 10531 11286 11288
+ 0 11268
= 11269 11290
refl 11267
law 11292
subst 11291 75 8829 10432 11293
subst 11270 11271 11217 11289 11294
* 118 28
+ 410 315
= 11296 11297
spec 9026 8 9027
spec 11298 8805 11299
subst 11266 11267 11217 11295 11300
refl 11263
law 11302
subst 11265 11257 11217 11301 11303
+ 0 11260
= 11261 11305
= 11259 0
+ 224 10334
* 57 8830
+ 4559 11309
= 11310 0
+ 8 10334
+ 20 11309
= 11313 28
spec 62 8805 1296
refl 11312
law 11316
subst 11314 10334 8805 11315 11317
+ 0 11309
= 11310 11319
refl 11308
law 11321
subst 11320 224 8 9616 11322
subst 11311 11312 11212 11318 11323
spec 9623 8805 9629
subst 11307 11308 11212 11324 11325
refl 11258
law 11327
subst 11306 11256 11212 11326 11328
subst 11262 11263 11218 11304 11329
spec 11177 11212 11178
subst 11216 11258 11218 11330 11331
subst 11216 11218 11037 11255 11332
* 10755 4675
* 8967 10874
= 11335 9703
= 10874 0
* 8967 8
* 8322 20
= 11339 0
+ 224 154
+ 4559 152
= 11342 0
+ 8 154
+ 20 152
= 11345 28
refl 11344
law 11347
subst 11346 154 8805 9556 11348
+ 0 152
= 11342 11350
refl 11341
law 11352
subst 11351 224 8 9616 11353
subst 11343 11344 11212 11349 11354
spec 9724 8 9725
subst 11340 11341 11212 11355 11356
= 10874 10159
refl 4675
law 11359
subst 11358 360 8967 9192 11360
subst 11337 11338 11212 11357 11361
refl 11334
law 11363
subst 11336 4675 11212 11362 11364
* 0 10874
= 11026 11366
refl 11020
law 11368
subst 11367 174 10755 11198 11369
subst 11028 11334 11213 11365 11370
subst 11028 11213 11037 11333 11371
subst 11028 11037 11029 11211 11372
subst 11028 11029 4660 11034 11373
subst 11027 11020 4660 11374 11369
* 6330 0
= 11376 10900
= 0 11023
= 11023 0
* 574 360
* 11380 4660
* 581 623
* 11382 6330
* 0 6330
= 11383 11384
* 581 0
= 11386 10957
spec 72 574 1296
spec 11387 360 11388
refl 11381
law 11390
subst 11385 11380 4660 11389 11391
= 0 11383
* 11382 0
* 581 633
= 11394 11395
* 752 8
* 11397 0
* 752 65
= 11398 11399
all 11400
spec 92 574 1296
spec 11401 360 11402
spec 11396 4660 11403
subst 11393 11381 11021 11404 11391
subst 11379 11381 10841 11392 11405
refl 11021
law 11407
subst 11378 11021 10841 11406 11408
refl 10842
law 11410
subst 11377 10841 11021 11409 11411
subst 11025 4660 11020 11375 11412
* 10874 0
* 5230 11414
* 11026 11386
= 11415 11416
* 5276 65
* 752 0
* 630 11419
= 11418 11420
all 11421
* 6930 65
* 1627 76
= 11423 11424
all 11425
all 11426
spec 416 174 1296
spec 11427 574 11428
spec 11422 4675 11429
spec 11417 10883 11430
subst 11019 11022 10842 11413 11431
refl 10904
law 11433
subst 11018 10904 10842 11432 11434
refl 10898
law 11436
subst 11017 10842 10904 11435 11437
subst 10903 10906 10889 11015 11438
+ 10895 0
= 10896 11440
refl 10894
law 11442
subst 11441 10840 10843 1296 11443
subst 10897 10898 10889 11439 11444
+ 10876 0
* 6331 11446
+ 10895 10993
= 11447 11448
* 10864 11
+ 10865 10999
= 11450 11451
all 11452
spec 80 4661 1296
spec 11453 10884 11454
spec 11449 0 11455
subst 10892 10894 10889 11445 11456
mp 10890 10891 11457
intro 11458
mp 10882 10886 11459
intro 11460
mp 10873 1296 11461
intro 11462
gen 11463
mp 10846 10862 11464
intro 11465
dne 11466
mp 10839 1296 11467
intro 11468
gen 11469
mp 10734 10830 11470
intro 11471
dne 11472
mp 10731 1296 11473
intro 11474
gen 11475
mp 440 1296 11476
intro 11477
dne 11478
intro 11479
intro 11480
intro 11481
intro 11482
gen 11483
gen 11484
gen 11485
gen 11486
mp 463 10721 11487
intro 11488
* 8800 75
= 11490 0
* 118 89
* 118 75
* 133 11493
= 11494 0
* 118 9128
* 152 154
= 0 11497
spec 11096 76 11097
refl 412
law 11500
subst 11498 412 11496 11499 11501
= 11494 8676
= 11493 0
* 20 154
= 0 11505
= 11505 0
= 11505 76
refl 9128
law 11509
subst 11508 76 10159 10283 11510
subst 11507 10664 10527 10685 11511
subst 11506 9128 10527 11512 11510
* 20 70
= 11066 0
* 0 75
= 11075 65
refl 11516
law 11518
subst 11517 75 8829 10432 11519
* 10159 8
spec 10275 8 10276
* 76 8
= 11087 10159
refl 11523
law 11525
subst 11524 76 10159 10283 11526
= 0 11087
spec 10258 8 10288
subst 11528 11523 11514 11529 11526
subst 11515 11523 11521 11527 11530
subst 11515 11521 11516 11522 11531
subst 11515 11516 10527 11520 11532
= 11493 315
refl 89
law 11535
subst 11534 65 70 10251 11536
subst 11504 11514 10527 11533 11537
subst 11504 10527 9128 11513 11538
refl 11492
law 11540
subst 11503 89 9128 11539 11541
subst 11495 11496 412 11502 11542
spec 9530 65 9533
subst 11491 11492 412 11543 11544
gen 11545
gen 11546
gen 11547
gen 11548
mp 417 11489 11549
intro 11550
spec 399 0 1296
mp 306 11552 1296
* 174 0
* 20 10156
s 11555
= 11554 11556
imp 11557 95
all 11558
imp 11559 95
s 65
* 9 11561
= 11562 403
spec 11558 11561 1296
s 70
* 199 11565
* 0 0
* 0 11567
s 11568
= 11566 11569
subst 4921 8 199 1296 4923
* 9 8
s 11572
* 4905 11573
= 11574 0
+ 11567 11568
+ 11567 11576
+ 11567 11577
+ 0 11578
+ 0 11579
+ 0 11580
+ 57 11581
+ 57 11582
* 199 199
* 199 11584
s 11585
* 9 9
* 9 11587
s 11588
= 0 11589
= 11589 0
+ 11582 57
+ 401 402
+ 401 11593
+ 401 11594
+ 8 11595
+ 8 11596
+ 8 11597
+ 57 11598
+ 11599 57
= 11600 0
+ 11581 57
+ 57 11602
+ 11598 57
+ 57 11604
= 11605 293
= 11604 0
+ 57 11580
+ 0 11608
spec 9659 11580 9661
+ 11580 57
+ 0 11611
+ 11597 57
+ 8 11613
= 11614 11
= 11613 0
+ 57 11579
+ 0 11617
spec 9659 11579 9661
+ 11579 57
+ 0 11620
+ 11596 57
+ 8 11622
= 11623 11
= 11622 0
+ 57 11578
+ 0 11626
spec 9659 11578 9661
+ 11578 57
+ 0 11629
+ 11595 57
+ 8 11631
= 11632 11
= 11631 0
+ 57 11577
+ 11567 11635
+ 401 293
+ 401 0
+ 57 11638
= 11637 11639
+ 10156 11
+ 10156 0
+ 8 11642
= 11641 11643
all 11644
spec 37 11567 1296
spec 11645 57 11646
spec 11640 11577 11647
+ 11577 57
+ 11567 11649
+ 11594 57
+ 401 11651
= 11652 11638
= 11651 0
+ 57 11576
+ 11567 11655
spec 11640 11576 11647
+ 11576 57
+ 11567 11658
+ 11593 57
+ 401 11660
= 11661 11638
= 11660 0
+ 57 11568
+ 11567 11664
spec 11640 11568 11647
+ 11568 57
+ 11567 11667
+ 402 57
+ 401 11669
= 11670 11638
+ 402 0
+ 0 402
= 11672 11673
spec 18 11568 1296
spec 11674 57 11675
refl 11668
law 11677
subst 11671 11667 11664 11676 11678
+ 11593 0
+ 401 11672
= 11680 11681
+ 10156 8
+ 11683 0
= 11684 11641
all 11685
spec 26 11567 1296
spec 11686 11568 11687
spec 11682 57 11688
subst 11663 11668 11665 11679 11689
subst 11663 11665 11655 11666 11690
refl 11659
law 11692
subst 11662 11658 11655 11691 11693
+ 11594 0
+ 401 11680
= 11695 11696
spec 11686 11576 11687
spec 11697 57 11698
subst 11654 11659 11656 11694 11699
subst 11654 11656 11635 11657 11700
refl 11650
law 11702
subst 11653 11649 11635 11701 11703
+ 11595 0
+ 401 11695
= 11705 11706
spec 11686 11577 11687
spec 11707 57 11708
subst 11634 11650 11636 11704 11709
subst 11634 11636 11626 11648 11710
refl 11630
law 11712
subst 11633 11629 11626 11711 11713
+ 11596 0
+ 8 11705
= 11715 11716
spec 25 11578 8122
spec 11717 57 11718
subst 11625 11630 11627 11714 11719
subst 11625 11627 11617 11628 11720
refl 11621
law 11722
subst 11624 11620 11617 11721 11723
+ 11597 0
+ 8 11715
= 11725 11726
spec 25 11579 8122
spec 11727 57 11728
subst 11616 11621 11618 11724 11729
subst 11616 11618 11608 11619 11730
refl 11612
law 11732
subst 11615 11611 11608 11731 11733
+ 11598 0
+ 8 11725
= 11735 11736
spec 25 11580 8122
spec 11737 57 11738
subst 11607 11612 11609 11734 11739
subst 11607 11609 11582 11610 11740
refl 11603
law 11742
subst 11606 11602 11582 11741 11743
+ 11599 0
+ 57 11735
= 11745 11746
spec 10206 11581 10207
spec 11747 57 11748
subst 11601 11603 11583 11744 11749
s 11582
= 0 11600
+ 11582 1
s 11753
+ 11599 1
s 11755
= 11756 199
add0 11582
law 11758
refl 11754
law 11760
subst 11757 11753 11582 11759 11761
addS 11582 1
law 11763
subst 11601 11754 11751 11762 11764
refl 11592
law 11766
subst 11752 11592 11751 11765 11767
= 11589 199
= 11588 0
+ 0 11567
+ 0 11771
+ 57 11772
* 293 11773
+ 8 401
+ 8 11775
+ 57 11776
* 8341 11777
= 11778 0
+ 0 11577
+ 11773 11780
+ 8 11594
+ 11777 11782
= 11783 0
+ 11772 11780
+ 57 11785
+ 11776 11782
+ 57 11787
= 11788 293
= 11787 0
+ 11771 11780
+ 0 11791
+ 11775 11782
+ 8 11793
= 11794 11
= 11793 0
+ 11567 11780
+ 0 11797
+ 401 11782
+ 8 11799
= 11800 11
+ 401 11
+ 8 11638
= 11802 11803
spec 11645 0 11646
spec 11804 11577 11805
refl 11798
law 11807
subst 11801 11797 11579 11806 11808
+ 11775 0
= 11810 11803
spec 25 11567 8122
spec 11811 11780 11812
subst 11796 11798 11580 11809 11813
refl 11792
law 11815
subst 11795 11791 11580 11814 11816
+ 11776 0
+ 8 11810
= 11818 11819
spec 25 11771 8122
spec 11820 11780 11821
subst 11790 11792 11581 11817 11822
refl 11786
law 11824
subst 11789 11785 11581 11823 11825
+ 11777 0
+ 57 11818
= 11827 11828
spec 10206 11772 10207
spec 11829 11780 11830
subst 11784 11786 11582 11826 11831
* 57 11773
* 0 11773
+ 11833 11834
* 57 11777
* 8 11777
+ 11836 11837
= 11838 0
+ 11773 11834
+ 11777 11837
= 11841 11827
= 11837 0
* 0 11772
+ 58 11844
* 8 11776
+ 8173 11846
= 11847 0
+ 0 11844
+ 8 11846
= 11850 11
= 11846 0
* 0 11771
+ 11567 11853
* 8 11775
+ 401 11855
= 11856 11638
* 8 11
+ 401 65
= 11858 11859
spec 79 0 8227
spec 11860 11567 11861
refl 11854
law 11863
subst 11857 11853 11576 11862 11864
spec 11860 11771 11861
subst 11852 11854 11577 11865 11866
refl 11849
law 11868
subst 11851 11844 11577 11867 11869
+ 0 11846
= 11847 11871
refl 11845
law 11873
subst 11872 58 0 8235 11874
subst 11848 11849 11780 11870 11875
spec 8242 11772 8243
subst 11843 11845 11780 11876 11877
refl 11840
law 11879
subst 11842 11834 11780 11878 11880
+ 0 11837
= 11838 11882
= 11836 0
* 57 11772
+ 10331 11885
* 57 11776
+ 10331 11887
= 11888 0
+ 57 11885
+ 57 11887
= 11891 293
= 11887 0
* 57 11771
+ 61 11894
* 57 11775
+ 224 11896
= 11897 0
+ 0 11894
+ 8 11896
= 11900 11
= 11896 0
* 57 11567
+ 61 11903
* 57 401
+ 224 11905
= 11906 0
+ 0 11903
+ 8 11905
= 11909 11
spec 62 11567 1296
refl 11908
law 11912
subst 11910 11903 11567 11911 11913
+ 0 11905
= 11906 11915
refl 11904
law 11917
subst 11916 61 0 8735 11918
subst 11907 11908 11771 11914 11919
spec 9627 0 9628
spec 9626 11567 11921
subst 11902 11904 11771 11920 11922
refl 11899
law 11924
subst 11901 11894 11771 11923 11925
+ 0 11896
= 11897 11927
refl 11895
law 11929
subst 11928 61 0 8735 11930
subst 11898 11899 11772 11926 11931
spec 9626 11771 11921
subst 11893 11895 11772 11932 11933
refl 11890
law 11935
subst 11892 11885 11772 11934 11936
+ 0 11887
= 11888 11938
refl 11886
law 11940
subst 11939 10331 57 10346 11941
subst 11889 11890 11773 11937 11942
spec 10353 11772 10354
subst 11884 11886 11773 11943 11944
refl 11835
law 11946
subst 11883 11833 11773 11945 11947
subst 11839 11840 11781 11881 11948
spec 8345 0 8346
spec 8344 11773 11950
subst 11779 11835 11781 11949 11951
subst 11779 11781 11582 11832 11952
* 293 11584
* 8341 11587
= 11955 8342
= 11587 0
* 293 293
* 8341 8341
= 11959 0
+ 293 11771
spec 10205 11771 10797
* 0 293
+ 10351 11963
* 57 8341
* 8 8341
+ 11965 11966
= 11967 0
+ 293 11963
+ 8341 11966
= 11970 10204
= 11966 0
+ 58 11567
+ 8173 401
+ 0 401
= 11974 11975
refl 11973
law 11977
subst 11976 58 0 8235 11978
spec 8242 0 8243
subst 11972 11973 11771 11979 11980
refl 11969
law 11982
subst 11971 11963 11771 11981 11983
+ 0 11966
= 11967 11985
= 11965 0
+ 10331 224
= 11988 0
+ 57 61
+ 57 224
= 11991 293
refl 11990
law 11993
subst 11992 61 0 8735 11994
+ 0 224
= 11988 11996
refl 10352
law 11998
subst 11997 10331 57 10346 11999
subst 11989 11990 293 11995 12000
spec 10353 0 10354
subst 11987 10352 293 12001 12002
refl 11964
law 12004
subst 11986 10351 293 12003 12005
subst 11968 11969 11961 11984 12006
spec 8344 293 11950
subst 11960 11964 11961 12007 12008
subst 11960 11961 11773 11962 12009
* 293 199
* 8341 9
= 12012 8342
refl 12011
law 12014
subst 12013 199 293 10819 12015
* 0 9
= 11587 12017
refl 11584
law 12019
subst 12018 199 293 10819 12020
subst 11957 12011 11958 12016 12021
subst 11957 11958 11773 12010 12022
refl 11954
law 12024
subst 11956 11584 11773 12023 12025
* 0 11587
= 11588 12027
refl 11585
law 12029
subst 12028 199 293 10819 12030
subst 11770 11954 11774 12026 12031
subst 11770 11774 11582 11953 12032
refl 11586
law 12034
subst 11769 11585 11582 12033 12035
subst 11591 11751 11592 11768 12036
subst 11591 11592 11583 11750 12037
subst 11590 11586 11583 12038 12035
+ 57 293
+ 57 11771
* 12040 12041
+ 57 8341
+ 57 11775
* 12043 12044
= 12045 0
+ 0 11780
+ 57 12047
+ 12041 12048
+ 8 11782
+ 57 12050
+ 12044 12051
= 12052 0
+ 11771 12048
+ 57 12054
+ 11775 12051
+ 57 12056
= 12057 293
= 12056 0
+ 11567 12048
+ 0 12060
+ 401 12051
+ 8 12062
= 12063 11
= 12062 0
+ 11567 12047
+ 57 12066
+ 401 12050
+ 57 12068
= 12069 293
= 12068 0
spec 11804 11780 11805
subst 12071 11798 11580 11809 12072
refl 12067
law 12074
subst 12070 12066 11580 12073 12075
spec 11640 12047 11647
subst 12065 12067 11608 12076 12077
refl 12061
law 12079
subst 12064 12060 11608 12078 12080
spec 11811 12048 11812
subst 12059 12061 11609 12081 12082
subst 12059 11609 11582 11610 12083
refl 12055
law 12085
subst 12058 12054 11582 12084 12086
+ 12044 0
+ 57 11810
= 12088 12089
spec 10206 11771 10207
spec 12090 12048 12091
subst 12053 12055 11583 12087 12092
* 57 12041
* 293 12041
+ 12094 12095
* 57 12044
* 8341 12044
+ 12097 12098
= 12099 0
+ 12041 12095
+ 12044 12098
= 12102 12088
= 12098 0
+ 0 11576
+ 12041 12105
+ 8 11593
+ 12044 12107
= 12108 0
+ 11771 12105
+ 57 12110
+ 11775 12107
+ 57 12112
= 12113 293
= 12112 0
+ 11567 12105
+ 0 12116
+ 401 12107
+ 8 12118
= 12119 11
spec 11804 11576 11805
refl 12117
law 12122
subst 12120 12116 11780 12121 12123
spec 11811 12105 11812
subst 12115 12117 12047 12124 12125
refl 12111
law 12127
subst 12114 12110 12047 12126 12128
spec 12090 12105 12091
subst 12109 12111 12048 12129 12130
* 0 12041
+ 12094 12132
* 8 12044
+ 12097 12134
= 12135 0
+ 12041 12132
+ 12044 12134
= 12138 12088
= 12134 0
+ 58 11853
+ 8173 11855
= 12142 0
+ 0 11853
+ 8 11855
= 12145 11
refl 12144
law 12147
subst 12146 11853 11576 11862 12148
+ 0 11855
= 12142 12150
refl 12141
law 12152
subst 12151 58 0 8235 12153
subst 12143 12144 12105 12149 12154
spec 8242 11771 8243
subst 12140 12141 12105 12155 12156
refl 12137
law 12158
subst 12139 12132 12105 12157 12159
+ 0 12134
= 12135 12161
= 12097 0
+ 10331 11894
+ 10331 11896
= 12165 0
+ 57 11894
+ 57 11896
= 12168 293
refl 12167
law 12170
subst 12169 11894 11771 11923 12171
= 12165 11927
refl 12164
law 12174
subst 12173 10331 57 10346 12175
subst 12166 12167 12041 12172 12176
spec 10353 11771 10354
subst 12163 12164 12041 12177 12178
refl 12133
law 12180
subst 12162 12094 12041 12179 12181
subst 12136 12137 12106 12160 12182
spec 8344 12041 11950
subst 12104 12133 12106 12183 12184
subst 12104 12106 12048 12131 12185
refl 12101
law 12187
subst 12103 12095 12048 12186 12188
+ 0 12098
= 12099 12190
refl 12096
law 12192
subst 12191 12094 12041 12179 12193
subst 12100 12101 12049 12189 12194
* 12043 0
+ 61 8342
= 12196 12197
spec 8345 293 8346
spec 12198 12041 12199
subst 12046 12096 12049 12195 12200
subst 12046 12049 11583 12093 12201
* 199 0
s 12203
* 12040 12204
* 12043 11573
= 12206 12196
= 11573 0
+ 11771 57
+ 11775 57
= 12210 0
+ 57 11567
+ 0 12212
spec 9659 11567 9661
+ 11567 57
+ 0 12215
+ 401 57
+ 8 12217
= 12218 11
= 11638 11975
spec 18 11567 1296
spec 12220 57 12221
refl 12216
law 12223
subst 12219 12215 12212 12222 12224
spec 11811 57 11812
subst 12211 12216 12213 12225 12226
subst 12211 12213 12041 12214 12227
s 11771
= 0 12210
+ 11771 1
s 12231
+ 11775 1
s 12233
= 12234 199
add0 11771
law 12236
refl 12232
law 12238
subst 12235 12231 11771 12237 12239
addS 11771 1
law 12241
subst 12211 12232 12229 12240 12242
refl 12209
law 12244
subst 12230 12209 12229 12243 12245
= 11573 199
= 11572 0
* 293 0
* 8341 8
= 12250 0
+ 61 11567
+ 224 401
= 12253 11975
refl 12252
law 12255
subst 12254 61 0 8735 12256
spec 8344 0 11950
subst 12251 12252 11771 12257 12258
= 11572 70
refl 12203
law 12261
subst 12260 199 293 10819 12262
subst 12248 12249 11771 12259 12263
refl 12204
law 12265
subst 12247 12203 11771 12264 12266
subst 12208 12229 12209 12246 12267
subst 12208 12209 12041 12228 12268
refl 12205
law 12270
subst 12207 12204 12041 12269 12271
* 0 11573
= 11574 12273
s 199
= 4905 0
+ 293 57
+ 8341 57
= 12278 0
+ 57 10801
+ 57 10771
= 12281 293
refl 12280
law 12283
subst 12282 10801 293 10803 12284
spec 10205 57 10797
subst 12279 12280 12040 12285 12286
s 293
= 0 12278
+ 293 1
s 12290
+ 8341 1
s 12292
= 12293 199
add0 293
law 12295
refl 12291
law 12297
subst 12294 12290 293 12296 12298
addS 293 1
law 12300
subst 12279 12291 12288 12299 12301
refl 12277
law 12303
subst 12289 12277 12288 12302 12304
= 4905 199
refl 12275
law 12307
subst 12306 199 293 10819 12308
subst 12276 12288 12277 12305 12309
subst 12276 12277 12040 12287 12310
* 12275 12204
refl 12312
law 12313
subst 12274 12275 12040 12311 12314
subst 11575 12205 12042 12272 12315
subst 11575 12042 11583 12202 12316
subst 11575 11583 11586 12039 12317
subst 11570 199 8 11571 12318
mp 11563 11564 12319
intro 12320
mp 11560 1296 12321
intro 12322
gen 12323
mp 202 11553 12324
intro 12325
dne 12326
intro 12327
gen 12328
mp 409 11551 12329
intro 12330
spec 204 0 1296
= 1 0
imp 12333 95
imp 306 12334
spec 195 1 1296
spec 12335 0 12336
mp 306 12337 1296
subst 6938 0 1 1296 7060
mp 12333 12338 12339
intro 12340
mp 198 12332 12341
intro 12342
gen 12343
mp 400 12331 12344
intro 12345
imp 387 95
all 12347
= 6725 20
imp 12349 95
all 12350
imp 12351 95
imp 12352 95
imp 678 12353
imp 12354 95
imp 12355 95
all 12356
imp 12357 95
* 199 8
spec 377 12359 1296
spec 12358 20 12360
imp 686 95
all 12362
imp 12363 95
spec 12362 0 1296
imp 6732 686
* 443 0
+ 12367 8
= 12368 574
imp 12369 95
all 12370
imp 12371 95
imp 12372 95
imp 4339 12373
imp 12374 95
imp 12375 4348
all 12376
= 380 581
imp 12378 95
all 12379
imp 12380 95
imp 12381 95
imp 248 12382
imp 12383 95
= 581 250
imp 12385 95
all 12386
imp 12387 95
imp 12388 95
imp 248 12389
imp 12390 95
imp 12384 12391
all 12392
all 12393
spec 391 118 1296
spec 12394 20 12395
spec 12377 8 12396
spec 12366 0 12397
mp 387 12398 1296
mp 257 12365 12399
intro 12400
mp 12364 1296 12401
intro 12402
gen 12403
mp 12348 12361 12404
intro 12405
dne 12406
gen 12407
gen 12408
gen 12409
mp 398 12346 12410
intro 12411
mp 386 1296 6871
intro 12413
dne 12414
mp 248 1296 12415
mp 384 1296 1296
intro 12417
intro 12418
mp 386 1296 12419
intro 12420
dne 12421
spec 526 0 1296
= 426 0
= 0 6884
subst 12425 380 133 1296 6895
subst 12424 380 250 6896 12426
mp 251 12423 12427
intro 12428
mp 528 1296 12429
intro 12430
gen 12431
mp 383 12422 12432
intro 12433
dne 12434
mp 254 12416 12435
intro 12436
intro 12437
gen 12438
gen 12439
gen 12440
gen 12441
mp 392 12412 12442
intro 12443
= 366 174
imp 12445 95
all 12446
imp 12447 95
imp 12448 95
imp 364 12449
imp 12450 95
imp 12451 95
all 12452
imp 12453 95
imp 376 12454
all 12455
= 10 174
imp 12457 95
all 12458
imp 12459 95
+ 11554 8
= 12461 1
imp 12462 95
all 12463
imp 12464 95
imp 12465 95
imp 12460 12466
imp 12467 95
imp 12468 95
all 12469
imp 12470 95
ind 376
+ 64 1
= 12473 1
imp 12474 95
all 12475
imp 12476 95
imp 12477 95
imp 297 12478
imp 12479 95
spec 12469 1 1296
mp 297 1296 10736
* 199 1
+ 12483 1
= 12484 1
spec 12475 1 1296
* 9 1
+ 12487 1
= 12488 0
mul0 199
law 12490
add0 12483
law 12492
subst 12489 12483 1 12491 12493
mp 12485 12486 12494
intro 12495
mp 12477 12482 12496
intro 12497
mp 12480 12481 12498
intro 12499
mp 12471 12472 12500
+ 633 8
= 12502 360
imp 12503 95
all 12504
imp 12505 95
imp 12506 95
imp 9828 12507
imp 12508 95
imp 12509 95
all 12510
imp 12511 95
mp 370 1296 1296
intro 12513
intro 12514
mp 372 1296 12515
intro 12516
dne 12517
+ 6934 8
= 12519 623
imp 12520 95
all 12521
imp 12522 95
imp 12523 95
imp 9919 12524
imp 12525 95
imp 12526 95
all 12527
imp 12528 95
= 9 360
imp 12530 95
= 4599 623
imp 12532 95
all 12533
imp 12534 95
+ 633 174
= 12536 360
imp 12537 95
all 12538
imp 12539 95
imp 12540 95
imp 12535 12541
imp 12542 95
spec 12527 9 1296
imp 10770 95
= 4604 8
imp 12546 95
all 12547
imp 12548 95
imp 12545 12549
imp 4646 12550
spec 216 9 1296
spec 12551 360 12552
mp 6033 12553 1296
mp 12531 12554 1296
mp 12535 1296 12555
+ 365 9
= 12557 174
spec 12538 0 1296
+ 630 174
= 12560 0
s 366
s 6918
= 12563 199
refl 12562
law 12565
subst 12564 366 20 1296 12566
addS 365 8
law 12568
subst 12561 12562 174 12567 12569
mp 12558 12559 12570
intro 12571
mp 12540 12556 12572
intro 12573
mp 12543 12544 12574
intro 12575
mp 12529 1296 12576
intro 12577
+ 633 1
= 12579 360
imp 12580 95
all 12581
imp 12582 95
imp 12583 95
imp 7692 12584
imp 12585 95
spec 12527 1 1296
spec 297 118 1296
mp 7692 1296 12588
* 360 199
+ 12590 1
= 12591 174
spec 12581 199 1296
+ 7365 1
= 12594 0
+ 365 360
= 7206 0
+ 70 0
+ 70 174
= 12598 12599
= 0 623
= 0 174
refl 9
law 12603
subst 12602 9 360 1296 12604
refl 360
law 12606
subst 12601 360 9 12605 12607
+ 64 9
refl 12609
law 12610
subst 12600 9 360 12608 12611
subst 12597 12557 174 12570 12612
mulS 360 0
law 12614
add0 12590
law 12616
subst 12595 12590 12596 12615 12617
subst 12595 12596 174 12613 12618
mp 12592 12593 12619
intro 12620
mp 12583 12589 12621
intro 12622
mp 12586 12587 12623
intro 12624
mp 12529 1296 12625
intro 12626
mp 12531 12578 12627
intro 12628
dne 12629
mp 12529 1296 12630
intro 12631
gen 12632
mp 369 12518 12633
intro 12634
dne 12635
intro 12636
mp 372 1296 7095
intro 12638
dne 12639
mp 364 12637 12640
mp 12512 1296 12641
intro 12642
gen 12643
mp 375 1296 12644
intro 12645
dne 12646
intro 12647
gen 12648
mp 12456 12501 12649
gen 12650
mp 378 12444 12651
intro 12652
= 11 360
imp 12654 95
all 12655
imp 12656 95
imp 12657 345
imp 306 12658
all 12659
imp 12660 349
imp 12661 95
imp 12662 95
imp 306 12663
imp 12664 95
imp 12665 95
all 12666
imp 12667 95
imp 357 12668
all 12669
= 11 1
imp 12671 95
all 12672
imp 12673 95
imp 12674 345
imp 306 12675
all 12676
imp 12677 206
imp 12678 95
imp 12679 95
imp 306 12680
imp 12681 95
imp 12682 95
all 12683
imp 12684 95
ind 357
= 65 174
imp 12687 95
all 12688
imp 12689 95
imp 12674 12690
imp 306 12691
all 12692
imp 108 95
imp 12693 12694
imp 12695 95
imp 12696 95
imp 297 12697
imp 12698 95
spec 12683 199 1296
= 293 1
imp 12701 95
all 12702
imp 12703 95
spec 187 1 1296
imp 114 306
imp 302 12706
all 12707
spec 131 57 1296
spec 12708 0 12709
spec 12707 1 12710
mp 306 12711 1296
mp 12674 12712 1296
mp 12704 12705 12713
intro 12714
dne 12715
intro 12716
intro 12717
gen 12718
mp 12693 1296 12719
mp 108 12720 6707
intro 12721
mp 12696 12482 12722
intro 12723
mp 12699 12700 12724
intro 12725
mp 12685 12686 12726
= 11 623
imp 12728 95
all 12729
imp 12730 95
imp 12731 345
imp 306 12732
all 12733
imp 697 95
imp 12734 12735
imp 12736 95
imp 12737 95
imp 306 12738
imp 12739 95
imp 12740 95
all 12741
imp 12742 95
* 8 174
= 293 12744
imp 12745 95
all 12746
imp 12747 95
* 20 360
= 65 12749
imp 12750 95
all 12751
imp 12752 95
imp 12657 12753
imp 306 12754
all 12755
= 119 12744
imp 12757 95
all 12758
imp 12759 95
imp 12760 95
imp 12756 12761
imp 12762 95
imp 12763 95
imp 12748 12764
imp 12765 95
spec 12741 12017 1296
= 293 174
imp 12768 95
all 12769
imp 12770 95
spec 313 0 1296
spec 312 9 12772
mp 306 12773 1296
spec 297 8 1296
mp 12771 12774 12775
mp 12748 1296 12776
imp 12602 95
= 76 118
imp 12779 95
all 12780
imp 12781 95
= 76 154
imp 12783 95
all 12784
imp 12785 95
imp 12782 12786
spec 326 0 1296
spec 325 8 12788
spec 12787 174 12789
imp 425 478
imp 306 12791
spec 12792 0 1296
mp 306 12793 1296
spec 328 20 10038
spec 215 174 7470
mp 12657 12796 1296
mp 12778 12797 1296
mp 364 12795 12798
mp 341 12794 12799
mp 345 12790 12800
mp 12753 1296 12801
intro 12802
= 70 12744
spec 12751 8 1296
= 10159 12749
subst 6938 0 174 1296 7060
* 0 360
= 365 12808
spec 72 174 1296
spec 12809 8 12810
subst 12806 174 0 12807 12811
mp 12804 12805 12812
intro 12813
mp 12753 1296 12814
intro 12815
mp 12778 12803 12816
intro 12817
dne 12818
intro 12819
intro 12820
gen 12821
mp 12756 1296 12822
= 11 12744
imp 12824 95
all 12825
imp 12826 95
spec 5808 0 5809
spec 7633 12017 12828
mp 127 12829 1296
spec 336 0 1296
spec 335 9 12831
mp 12771 12832 12775
mp 12827 12830 12833
mp 12760 12823 12834
intro 12835
mp 12763 12777 12836
intro 12837
mp 12766 12767 12838
intro 12839
intro 12840
mp 127 1296 1296
intro 12842
intro 12843
mp 350 1296 12844
intro 12845
dne 12846
mp 127 12841 12847
intro 12848
mp 348 1296 1296
intro 12850
intro 12851
mp 350 1296 12852
intro 12853
dne 12854
mp 348 12849 12855
intro 12856
mp 351 1296 1296
intro 12858
intro 12859
mp 353 1296 12860
intro 12861
dne 12862
mp 351 12857 12863
intro 12864
mp 353 1296 5990
intro 12866
dne 12867
mp 306 12865 12868
intro 12869
mp 354 12870 1296
mp 12743 1296 12871
intro 12872
gen 12873
mp 356 1296 12874
intro 12875
dne 12876
intro 12877
gen 12878
mp 12670 12727 12879
gen 12880
mp 359 12653 12881
intro 12882
+ 8176 0
= 12884 75
imp 12885 95
all 12886
imp 12887 95
= 28 8176
imp 12889 95
all 12890
imp 12891 95
= 119 9012
imp 12893 95
all 12894
imp 12895 95
+ 9012 0
= 12897 8
imp 12898 95
all 12899
imp 12900 95
imp 12901 127
imp 12896 12902
spec 7634 8173 7635
spec 12903 65 12904
= 8 8173
spec 7477 8173 7478
= 0 8176
refl 8173
law 12909
subst 12908 8173 8 8199 12910
mp 12906 12907 12911
mp 12892 12905 12912
= 12897 154
imp 12914 95
all 12915
imp 12916 95
imp 306 12917
imp 9850 12918
= 153 9023
imp 12920 95
all 12921
imp 12922 95
imp 114 12923
imp 7684 12924
all 12925
= 3609 118
imp 12927 95
all 12928
imp 12929 95
* 426 20
+ 12931 0
= 12932 154
imp 12933 95
all 12934
imp 12935 95
imp 114 12936
imp 12930 12937
all 12938
all 12939
spec 163 8 1296
spec 12940 8 12941
spec 12926 57 12942
spec 12919 0 12943
mp 6025 12944 6027
mp 306 12945 1296
mp 12888 12913 12946
intro 12947
gen 12948
gen 12949
mp 337 12883 12950
intro 12951
+ 10773 0
= 12953 10771
imp 12954 95
all 12955
imp 12956 95
= 3943 21
imp 12958 95
all 12959
imp 12960 95
imp 12961 7631
all 12962
spec 172 8 1296
spec 12963 0 12964
spec 170 57 12965
= 175 10771
imp 12967 95
all 12968
imp 12969 95
= 12953 174
imp 12971 95
all 12972
imp 12973 95
+ 9175 0
= 12975 360
imp 12976 95
all 12977
imp 12978 95
= 12975 8
imp 12980 95
all 12981
imp 12982 95
imp 4646 12983
imp 12979 12984
+ 8354 0
= 12986 20
imp 12987 95
all 12988
imp 12989 95
= 12986 8
imp 12991 95
all 12992
imp 12993 95
imp 114 12994
imp 12990 12995
all 12996
spec 131 10771 1296
spec 12997 9 12998
spec 12985 10801 12999
= 10771 9
imp 10775 12983
spec 116 10771 1296
spec 13002 9 13003
subst 12602 9 8341 10790 12604
subst 10775 8341 9 13005 10772
mp 13001 13004 13006
mp 12974 13000 13007
= 10 10771
imp 13009 95
all 13010
imp 13011 95
= 727 174
imp 13013 95
all 13014
imp 13015 95
imp 192 4646
imp 13016 13017
spec 6088 199 6089
spec 13018 10801 13019
mp 179 13020 1296
= 199 10801
imp 10800 192
spec 116 199 1296
spec 13023 10801 13024
subst 10804 10801 293 10803 10817
subst 10800 293 10801 13026 10819
mp 13022 13025 13027
mp 13012 13021 13028
mp 12970 13008 13029
mp 12957 12966 13030
intro 13031
gen 13032
gen 13033
mp 330 12952 13034
intro 13035
= 8676 410
imp 13037 95
all 13038
imp 13039 95
* 118 70
= 13041 75
spec 13038 70 1296
* 133 8829
= 13044 0
* 315 8
* 9023 20
= 13047 10159
refl 13046
law 13049
subst 13048 315 20 1296 13050
= 0 13047
spec 9531 0 9532
spec 9058 8 13053
subst 13052 13046 13041 13054 13050
subst 13045 13046 75 13051 13055
mp 13042 13043 13056
intro 13057
mp 13040 1296 13058
intro 13059
gen 13060
mp 318 1296 13061
intro 13062
dne 13063
intro 13064
gen 13065
gen 13066
gen 13067
mp 327 13036 13068
intro 13069
+ 10331 0
= 13071 75
imp 13072 95
all 13073
imp 13074 95
= 293 10331
imp 13076 95
all 13077
imp 13078 95
= 13071 8
imp 13080 95
all 13081
imp 13082 95
imp 13083 306
imp 13079 13084
spec 12708 10331 12709
spec 13085 65 13086
= 57 10331
= 57 0
imp 13089 306
spec 116 57 1296
spec 13090 10331 13091
= 0 10331
refl 10331
law 13094
subst 13093 10331 57 10346 13095
mp 13088 13092 13096
mp 13079 13087 13097
= 13071 154
imp 13099 95
all 13100
imp 13101 95
imp 306 13102
imp 555 13103
= 7703 9023
imp 13105 95
all 13106
imp 13107 95
imp 114 13108
imp 421 13109
all 13110
spec 7718 8 7719
spec 13111 57 13112
spec 13104 0 13113
mp 302 13114 1296
mp 306 13115 1296
mp 13075 13098 13116
intro 13117
intro 13118
gen 13119
gen 13120
mp 314 13070 13121
intro 13122
imp 103 297
spec 181 1 1296
spec 13124 0 13125
mp 103 13126 9810
gen 13127
mp 298 13123 13128
intro 13129
= 57 231
imp 13131 95
all 13132
imp 13133 95
imp 13134 95
imp 229 13135
imp 13136 95
= 57 250
imp 13138 95
all 13139
imp 13140 95
imp 13141 95
imp 248 13142
imp 13143 95
= 57 269
imp 13145 95
all 13146
imp 13147 95
imp 13148 95
imp 267 13149
imp 13150 95
imp 13144 13151
imp 242 13152
all 13153
all 13154
imp 13137 95
imp 13155 13156
imp 13157 95
imp 13158 95
imp 13137 13159
imp 13160 95
imp 13161 95
all 13162
imp 13163 95
spec 290 57 1296
s 10331
= 223 13166
imp 13167 95
all 13168
imp 13169 95
* 0 13166
+ 13171 57
= 57 13172
imp 13173 95
all 13174
imp 13175 95
imp 13176 95
imp 13170 13177
imp 13178 95
* 174 57
s 13180
= 10 13181
imp 13182 95
all 13183
imp 13184 95
* 0 13181
+ 13186 8
= 57 13187
imp 13188 95
all 13189
imp 13190 95
imp 13191 95
imp 13185 13192
imp 13193 95
* 261 57
s 13195
= 260 13196
imp 13197 95
all 13198
imp 13199 95
* 0 13196
+ 13201 258
= 57 13202
imp 13203 95
all 13204
imp 13205 95
imp 13206 95
imp 13200 13207
imp 13208 95
imp 13194 13209
imp 242 13210
all 13211
all 13212
imp 13179 95
imp 13213 13214
imp 13215 95
imp 13216 95
imp 13179 13217
imp 13218 95
spec 13162 57 1296
+ 222 1
= 13221 13166
spec 13168 1 1296
= 13221 0
+ 57 57
= 0 13166
= 13166 0
= 0 13225
= 13225 0
+ 57 1
s 13230
= 13231 199
add0 57
law 13233
refl 13231
law 13235
subst 13232 13230 57 13234 13236
addS 57 1
law 13238
subst 13229 13231 222 13237 13239
refl 13225
law 13241
subst 13228 13225 222 13240 13242
= 13166 199
refl 13166
law 13245
subst 13244 10331 57 10346 13246
subst 13227 222 13225 13243 13247
subst 13226 13166 13225 13248 13246
+ 13225 1
add0 13225
law 13251
= 13221 2
refl 13221
law 13254
subst 13253 222 13225 13243 13255
subst 13224 13250 13225 13252 13256
subst 13224 13225 13166 13249 13257
mp 13222 13223 13258
intro 13259
mp 13170 1296 13260
* 1 13166
+ 13262 57
= 57 13263
spec 13174 1 1296
= 0 13263
= 13263 0
+ 1 57
spec 6 57 1296
= 13263 10801
= 13262 0
* 1 13225
spec 55 13225 1296
= 13262 54
refl 13262
law 13275
subst 13274 13166 13225 13248 13276
subst 13271 13272 1 13273 13277
refl 13263
law 13279
subst 13270 13262 1 13278 13280
subst 13267 13268 57 13269 13281
subst 13266 13263 57 13282 13280
mp 13264 13265 13283
intro 13284
mp 13176 13261 13285
intro 13286
mp 13179 1296 13287
mp 13213 1296 6101
mp 13179 13289 13287
intro 13290
mp 13216 13288 13291
intro 13292
mp 13219 13220 13293
intro 13294
mp 13164 13165 13295
intro 13296
mp 292 13130 13297
intro 13298
spec 6088 0 6089
spec 9804 8 13300
spec 4886 0 4887
mp 114 13302 1296
mp 193 13303 1296
mp 192 13301 13304
mp 210 13305 1296
mp 6070 6071 13306
intro 13307
dne 13308
intro 13309
intro 13310
gen 13311
gen 13312
mp 221 13299 13313
intro 13314
mp 198 12332 1296
= 624 118
imp 13317 95
all 13318
imp 13319 95
spec 13318 0 1296
+ 623 8
= 13322 0
subst 3960 141 20 1296 3965
subst 7991 20 141 13324 7998
= 13322 134
+ 57 5815
+ 118 199
+ 133 9
= 0 13329
= 13329 0
+ 118 293
+ 133 8341
= 13333 0
+ 57 119
+ 57 1597
= 13336 293
spec 3961 0 3962
refl 13335
law 13339
subst 13337 119 5815 13338 13340
+ 133 293
+ 57 134
= 13342 13343
spec 8584 57 8585
spec 13344 0 13345
subst 13334 13335 13327 13341 13346
= 13329 134
refl 13328
law 13349
subst 13348 199 293 10819 13350
subst 13331 13332 13327 13347 13351
subst 13330 13328 13327 13352 13350
+ 8967 0
+ 8322 8
= 13355 0
+ 8322 0
= 13357 13343
spec 10206 118 10207
spec 13358 0 13359
subst 13356 13335 13327 13341 13360
= 13322 16
refl 727
law 13363
subst 13362 360 8967 9192 13364
subst 13323 13354 13327 13361 13365
subst 13323 13327 13328 13353 13366
subst 13326 199 8 11571 13367
subst 13323 141 20 13325 13368
mp 9799 13321 13369
intro 13370
mp 13320 1296 13371
intro 13372
gen 13373
mp 202 13316 13374
intro 13375
dne 13376
mp 9802 1296 13377
intro 13378
= 118 0
= 118 119
= 0 4102
refl 4051
law 13383
subst 13382 4051 20 11188 13384
subst 13381 1 0 12339 13385
subst 13380 28 8 1296 13386
mp 40 1296 13387
intro 13388
dne 13389
mp 9802 1296 13390
intro 13391
mp 198 13379 13392
intro 13393
dne 13394
mp 9802 1296 13395
intro 13396
gen 13397
mp 113 1296 13398
intro 13399
dne 13400
intro 13401
intro 13402
gen 13403
gen 13404
mp 217 13315 13405
intro 13406
imp 192 95
= 11 174
imp 13409 95
all 13410
imp 13411 95
imp 13408 13412
all 13413
imp 212 13414
all 13415
imp 103 95
imp 13417 12674
all 13418
ind 212
mp 103 1296 9810
intro 13421
dne 13422
intro 13423
gen 13424
mp 13419 13420 13425
= 28 360
imp 13427 95
all 13428
imp 13429 95
spec 181 0 1296
spec 180 20 13431
imp 12735 425
spec 13433 0 1296
= 624 9
imp 13435 95
all 13436
imp 13437 95
imp 697 13438
spec 181 20 1296
spec 13439 0 13440
mp 127 13441 1296
subst 6085 199 8 11571 13442
mp 9802 1296 13443
intro 13444
mp 349 13434 13445
mp 341 13432 13446
subst 12731 199 8 11571 13447
mp 13430 1296 13448
intro 13449
gen 13450
mp 202 13316 13451
intro 13452
dne 13453
mp 13412 1296 13454
intro 13455
spec 103 9 1296
subst 12657 1 0 12339 13457
mp 13412 1296 13458
intro 13459
mp 198 13456 13460
intro 13461
dne 13462
intro 13463
gen 13464
intro 13465
gen 13466
mp 13416 13426 13467
mp 213 13407 13468
intro 13469
= 199 1
imp 13471 95
= 9 199
imp 13473 95
all 13474
imp 13475 95
imp 13472 13476
imp 204 13477
all 13478
= 1 1
imp 13480 95
= 1 199
imp 13482 95
all 13483
imp 13484 95
imp 13481 13485
ind 204
refl 1
law 13488
mp 13480 1296 13489
intro 13490
dne 13491
intro 13492
mp 13486 13487 13493
= 199 199
spec 13474 0 1296
refl 199
law 13497
mp 13495 13496 13498
intro 13499
intro 13500
intro 13501
gen 13502
mp 13479 13494 13503
mp 205 13470 13504
intro 13505
mp 192 13301 1296
spec 116 0 1296
spec 115 8 13508
subst 4921 8 0 1296 4923
mp 6938 13509 13510
mp 210 13507 13511
mp 6070 6071 13512
intro 13513
intro 13514
gen 13515
gen 13516
mp 196 13506 13517
intro 13518
nz 0
law 13520
+ 8 199
= 13522 4060
+ 0 9
= 13524 2
= 9 1
imp 13525 13526
+ 0 174
= 13528 16
= 174 8
imp 13529 13530
all 13531
spec 49 199 1296
spec 13532 1 13533
spec 13527 8 13534
+ 20 9
= 13536 0
subst 4069 4060 8 10780 4072
subst 10754 8 4060 13538 1296
+ 20 8341
= 13540 0
+ 20 293
= 13542 10764
spec 8428 57 8429
spec 13543 0 13544
subst 13541 9658 10751 10762 13545
= 13536 28
refl 13522
law 13548
subst 13547 199 293 10819 13549
subst 13537 9657 10751 13546 13550
subst 13537 10751 10 10795 13551
subst 13537 10 4060 13539 13552
mp 13523 13535 13553
mp 13471 13521 13554
mp 95 1296 13555
intro 13556
gen 13557
mp 185 1296 13558
intro 13559
dne 13560
intro 13561
gen 13562
mp 188 13519 13563
intro 13564
spec 13014 0 1296
+ 360 8
= 13567 199
= 0 141
refl 28
law 13570
subst 13569 28 8 1296 13571
subst 4921 8 28 13572 4923
= 13567 0
+ 57 45
s 28
s 141
= 0 13577
= 13577 0
+ 45 57
+ 3885 57
= 13581 0
+ 0 10755
spec 9659 20 9661
+ 0 10773
+ 8 9175
= 13586 11
refl 13585
law 13588
subst 13587 10773 10755 11183 13589
+ 3885 0
= 13591 3924
spec 25 20 8122
spec 13592 57 13593
subst 13582 13585 13583 13590 13594
subst 13582 13583 13575 13584 13595
s 45
= 0 13581
+ 45 1
s 13599
+ 3885 1
s 13601
= 13602 199
add0 45
law 13604
refl 13600
law 13606
subst 13603 13599 45 13605 13607
addS 45 1
law 13609
subst 13582 13600 13597 13608 13610
refl 13580
law 13612
subst 13598 13580 13597 13611 13613
= 13577 199
spec 5816 0 5817
refl 13576
law 13617
subst 13615 28 45 13616 13618
subst 13579 13597 13580 13614 13619
subst 13579 13580 13575 13596 13620
subst 13578 13576 13575 13621 13618
+ 8967 8
= 13623 0
+ 57 141
= 13625 293
refl 10764
law 13627
subst 13626 28 45 13616 13628
= 13354 13335
spec 10206 20 10207
spec 13630 0 13631
subst 13624 10764 13575 13629 13632
= 13567 16
refl 175
law 13635
subst 13634 174 10755 11198 13636
subst 13574 10763 13575 13633 13637
subst 13574 13575 13576 13622 13638
subst 13568 28 8 13573 13639
mp 176 13566 13640
intro 13641
mp 13016 1296 13642
intro 13643
gen 13644
mp 113 1296 13645
intro 13646
dne 13647
intro 13648
gen 13649
gen 13650
mp 182 13565 13651
intro 13652
spec 136 0 1296
+ 119 8
= 13655 21
= 3943 119
= 1597 118
imp 13657 13658
= 5471 11
= 5470 8
imp 13660 13661
all 13662
spec 43 119 1296
spec 13663 20 13664
spec 13659 8 13665
+ 1597 20
= 13667 0
+ 0 3885
+ 139 8
= 0 13670
= 13670 0
+ 3608 8
= 13673 0
+ 8 5815
spec 35 118 8444
+ 20 1597
= 13677 28
refl 3924
law 13679
subst 13678 119 5815 13338 13680
= 3917 3933
spec 8079 118 8080
spec 13682 0 13683
subst 13674 3924 13675 13681 13684
subst 13674 13675 13669 13676 13685
= 13670 16
refl 165
law 13688
subst 13687 141 3885 3963 13689
subst 13672 13591 13669 13686 13690
subst 13671 165 13669 13691 13689
+ 5815 8
+ 8 133
+ 13694 20
= 13695 0
+ 0 141
+ 8 139
= 13698 11
refl 13697
law 13700
subst 13699 141 3885 3963 13701
+ 13694 0
= 13703 3927
spec 25 118 8122
spec 13704 8 13705
subst 13696 13697 13669 13702 13706
= 13667 45
refl 13655
law 13709
subst 13708 119 5815 13338 13710
subst 13668 13693 13669 13707 13711
subst 13668 13669 165 13692 13712
subst 13668 165 21 1296 13713
mp 13656 13666 13714
mp 120 13654 13715
intro 13716
mp 138 1296 13717
intro 13718
gen 13719
mp 168 1296 13720
intro 13721
dne 13722
intro 13723
gen 13724
gen 13725
gen 13726
mp 173 13653 13727
intro 13728
* 426 118
+ 13730 0
= 13731 152
imp 13732 95
all 13733
imp 13734 95
* 574 133
+ 13736 0
= 13737 13730
imp 13738 95
all 13739
imp 13740 95
+ 8805 8676
+ 13730 13742
= 13743 152
spec 13739 13742 1296
+ 8830 70
+ 13736 13746
= 13747 9315
= 0 7960
refl 537
law 13750
subst 13749 537 133 1296 13751
subst 6886 133 537 13752 6888
* 7960 8
+ 8830 13754
+ 13736 13755
* 7960 0
= 13756 13757
= 0 1597
refl 119
law 13760
subst 13759 119 20 1296 13761
subst 7991 20 119 13762 7998
= 13756 0
+ 8805 8938
+ 8004 13765
+ 70 13766
* 537 119
* 7960 1597
= 0 13769
= 13769 0
+ 8 426
* 13772 5815
+ 20 574
* 13774 13694
= 13775 0
+ 70 8805
+ 8004 8938
+ 13777 13778
+ 8829 8830
* 133 574
+ 8023 13781
+ 13780 13782
= 13783 0
+ 8805 13778
+ 70 13785
+ 8830 13782
+ 8829 13787
= 13788 8848
+ 8830 8050
+ 8023 10191
= 13790 13791
spec 11242 8004 11243
spec 13792 8938 13793
refl 13786
law 13795
subst 13789 13785 13766 13794 13796
+ 13780 0
+ 8829 10191
= 13798 13799
spec 8958 8805 8959
spec 13800 13778 13801
subst 13784 13786 13767 13797 13802
* 8 5815
* 426 5815
+ 13804 13805
* 20 13694
* 574 13694
+ 13807 13808
= 13809 0
+ 13777 13805
+ 13780 13808
= 13812 13798
= 13808 0
+ 8338 13730
+ 8649 13736
= 13816 0
+ 8004 13730
+ 8023 13736
= 13819 8050
spec 8656 118 8657
refl 13818
law 13822
subst 13820 13730 8938 13821 13823
+ 0 13736
= 13816 13825
refl 13815
law 13827
subst 13826 8338 8004 8658 13828
subst 13817 13818 13778 13824 13829
* 574 11
+ 8649 8655
= 13831 13832
* 581 11
* 581 8
+ 13835 11386
= 13834 13836
all 13837
spec 80 426 1296
spec 13838 0 13839
spec 13833 118 13840
subst 13814 13815 13778 13830 13841
refl 13811
law 13843
subst 13813 13805 13778 13842 13844
+ 0 13808
= 13809 13846
= 13807 0
+ 65 8805
+ 75 8830
= 13850 11062
refl 13849
law 13852
subst 13851 65 70 10251 13853
spec 8190 0 8191
spec 78 118 13855
subst 13848 13849 13777 13854 13856
refl 13806
law 13858
subst 13847 13804 13777 13857 13859
subst 13810 13811 13779 13845 13860
* 13774 0
+ 76 8655
= 13862 13863
* 141 0
+ 315 65
= 13865 13866
all 13867
spec 86 8 1296
spec 13868 426 13869
spec 13864 5815 13870
subst 13776 13806 13779 13861 13871
subst 13776 13779 13767 13803 13872
* 13772 119
* 13774 1597
= 13875 13862
refl 13874
law 13877
subst 13876 119 5815 13338 13878
* 0 1597
= 13769 13880
spec 8284 8 8285
refl 13768
law 13883
subst 13881 537 13772 13882 13884
subst 13771 13874 13773 13879 13885
subst 13771 13773 13767 13873 13886
subst 13770 13768 13767 13887 13884
+ 8004 8805
+ 70 13889
+ 8938 13890
+ 8023 8830
+ 8829 13892
+ 13781 13893
= 13894 0
+ 8938 13889
+ 70 13896
+ 13781 13892
+ 8829 13898
= 13899 8848
= 13898 0
+ 8938 8805
+ 8004 13902
+ 13781 8830
+ 8023 13904
= 13905 8050
+ 13781 0
+ 0 13781
= 13907 13908
spec 18 8938 1296
spec 13909 8805 13910
refl 13903
law 13912
subst 13906 13902 13765 13911 13913
+ 13781 8050
+ 8023 13907
= 13915 13916
* 426 581
+ 13918 11
+ 13918 0
+ 8 13920
= 13919 13921
all 13922
spec 37 8938 1296
spec 13923 8004 13924
spec 13917 8805 13925
subst 13901 13903 13766 13914 13926
refl 13897
law 13928
subst 13900 13896 13766 13927 13929
+ 13781 8848
+ 8829 13907
= 13931 13932
spec 13923 70 13924
spec 13933 13889 13934
subst 13895 13897 13767 13930 13935
* 537 0
+ 8805 13937
+ 8938 13938
+ 13781 13755
= 13940 13907
= 13755 0
+ 70 8004
+ 8805 13943
+ 8829 8023
+ 8830 13945
= 13946 0
+ 8805 8004
+ 70 13948
+ 8830 8023
+ 8829 13950
= 13951 8848
spec 11063 8004 11064
refl 13949
law 13954
subst 13952 13948 13889 13953 13955
+ 8830 8848
= 13957 13799
spec 11242 70 11243
spec 13958 8004 13959
subst 13947 13949 13890 13956 13960
= 13755 10191
= 13754 0
* 13772 0
* 13774 8
= 13965 0
+ 65 8338
+ 75 8649
= 13968 0
+ 70 8338
+ 8829 8649
= 13971 8848
refl 13970
law 13973
subst 13972 8338 8004 8658 13974
= 13968 8662
refl 13967
law 13977
subst 13976 65 70 10251 13978
subst 13969 13970 13943 13975 13979
spec 13864 0 13870
subst 13966 13967 13943 13980 13981
= 13754 70
refl 13937
law 13984
subst 13983 537 13772 13882 13985
subst 13963 13964 13943 13982 13986
refl 13938
law 13988
subst 13962 13937 13943 13987 13989
subst 13942 13944 13890 13961 13990
refl 13939
law 13992
subst 13941 13938 13890 13991 13993
+ 0 13755
= 13756 13995
+ 13730 13938
refl 13997
law 13998
subst 13996 13730 8938 13821 13999
subst 13764 13939 13891 13994 14000
subst 13764 13891 13767 13936 14001
subst 13764 13767 13768 13888 14002
subst 13758 119 20 13763 14003
subst 13748 537 133 13753 14004
mp 13744 13745 14005
intro 14006
mp 13741 1296 14007
intro 14008
gen 14009
mp 122 1296 14010
intro 14011
dne 14012
mp 13735 1296 14013
intro 14014
gen 14015
mp 137 1296 14016
intro 14017
dne 14018
intro 14019
intro 14020
gen 14021
gen 14022
gen 14023
gen 14024
mp 164 13729 14025
intro 14026
= 2867 139
imp 14028 95
all 14029
imp 14030 95
+ 574 133
+ 14032 0
= 14033 2866
imp 14034 95
all 14035
imp 14036 95
+ 2866 11
= 14038 139
spec 14035 11 1296
+ 14032 21
= 14041 5815
+ 7960 0
= 14041 14043
= 14041 0
+ 8 3918
+ 0 14046
+ 537 119
+ 7960 1597
= 0 14049
= 14049 0
+ 13772 5815
+ 13774 13694
= 14053 0
+ 0 3918
+ 8 14055
spec 35 3918 8444
+ 426 5815
+ 8 14058
+ 574 13694
+ 20 14060
= 14061 28
= 14060 0
+ 0 2866
+ 8 14032
= 14065 11
spec 8284 118 8285
refl 14064
law 14068
subst 14066 2866 3918 14067 14069
+ 574 11
+ 8 3538
= 14071 14072
+ 581 11
+ 8 5557
= 14074 14075
all 14076
spec 37 426 1296
spec 14077 0 14078
spec 14073 118 14079
subst 14063 14064 14055 14070 14080
refl 14059
law 14082
subst 14062 14058 14055 14081 14083
+ 13774 0
= 14085 3539
spec 8079 426 8080
spec 14086 5815 14087
subst 14054 14059 14056 14084 14088
subst 14054 14056 14047 14057 14089
+ 13772 119
+ 13774 1597
= 14092 14085
refl 14091
law 14094
subst 14093 119 5815 13338 14095
+ 0 1597
= 14049 14097
refl 14048
law 14099
subst 14098 537 13772 13882 14100
subst 14051 14091 14052 14096 14101
subst 14051 14052 14047 14090 14102
subst 14050 14048 14047 14103 14100
+ 3918 16
+ 133 574
+ 14106 8131
= 14107 0
+ 0 13772
+ 118 14109
+ 8 13774
+ 133 14111
= 14112 0
+ 118 13772
+ 0 14114
+ 133 13774
+ 8 14116
= 14117 11
+ 133 28
= 14119 3933
spec 8584 8 8585
spec 14120 426 14121
refl 14115
law 14123
subst 14118 14114 14046 14122 14124
spec 3928 13772 8592
subst 14113 14115 14047 14125 14126
+ 426 16
+ 118 14128
+ 574 8131
+ 133 14130
= 14131 134
= 14130 0
+ 0 537
+ 8 7960
= 14135 11
refl 14134
law 14137
subst 14136 537 13772 13882 14138
spec 14073 8 14079
subst 14133 14134 14109 14139 14140
refl 14129
law 14142
subst 14132 14128 14109 14141 14143
+ 14106 0
+ 133 3538
= 14145 14146
+ 537 0
= 14148 8582
all 14149
spec 26 118 1296
spec 14150 426 14151
spec 14147 16 14152
subst 14108 14129 14110 14144 14153
subst 14108 14110 14047 14127 14154
+ 3918 11
+ 14106 21
= 14157 14145
refl 14156
law 14159
subst 14158 11 16 8388 14160
+ 0 21
= 14041 14162
refl 14038
law 14164
subst 14163 2866 3918 14067 14165
subst 14045 14156 14105 14161 14166
subst 14045 14105 14047 14155 14167
subst 14045 14047 14048 14104 14168
subst 14044 119 20 13763 14169
subst 14042 537 133 13753 14170
mp 14039 14040 14171
intro 14172
mp 14037 1296 14173
intro 14174
gen 14175
mp 122 1296 14176
intro 14177
dne 14178
mp 14031 1296 14179
intro 14180
gen 14181
mp 137 1296 14182
intro 14183
dne 14184
intro 14185
intro 14186
gen 14187
gen 14188
gen 14189
gen 14190
mp 151 14027 14191
intro 14192
= 3926 20
spec 12928 11 1296
+ 426 21
= 14196 0
= 14196 16
= 0 5470
subst 14199 1597 118 1296 5626
refl 118
law 14201
subst 9997 118 1597 14200 14202
+ 0 13694
+ 5470 8
= 0 14205
= 14205 0
+ 5812 8
= 14208 0
+ 8 3921
spec 35 133 8444
+ 20 537
= 14212 28
refl 3927
law 14214
subst 14213 134 3921 3936 14215
+ 5812 0
+ 20 3609
= 14217 14218
spec 8079 133 8080
spec 14219 0 14220
subst 14209 3927 14210 14216 14221
subst 14209 14210 14204 14211 14222
= 14205 16
spec 3910 8 3911
refl 3943
law 14226
subst 14224 1597 13694 14225 14227
subst 14207 13703 14204 14223 14228
subst 14206 3943 14204 14229 14227
+ 133 16
+ 426 8131
= 14232 0
+ 8 5470
= 14234 11
refl 14097
law 14236
subst 14235 1597 13694 14225 14237
all 14073
spec 37 133 1296
spec 14239 0 14240
spec 8583 8 14241
subst 14233 14097 14204 14238 14242
= 14196 3609
refl 3926
law 14245
subst 14244 11 16 8388 14246
subst 14197 14231 14204 14243 14247
subst 14197 14204 3943 14230 14248
subst 14198 1597 118 14203 14249
subst 14197 119 20 13763 14250
mp 14194 14195 14251
intro 14252
mp 12930 1296 14253
intro 14254
gen 14255
mp 122 1296 14256
intro 14257
dne 14258
mp 7631 1296 14259
intro 14260
gen 14261
mp 122 1296 14262
intro 14263
dne 14264
intro 14265
intro 14266
gen 14267
gen 14268
gen 14269
mp 132 14193 14270
intro 14271
= 4060 0
spec 112 1 1296
= 4051 0
subst 14275 8 0 1296 10780
mp 14273 14274 14276
intro 14277
intro 14278
gen 14279
gen 14280
mp 117 14272 14281
intro 14282
= 10801 199
spec 106 57 1296
= 0 9
subst 14286 199 293 10819 13498
subst 10805 293 199 14287 10803
mp 14284 14285 14288
intro 14289
gen 14290
mp 109 14283 14291
intro 14292
spec 101 0 1296
spec 6 0 1296
mp 6 14294 14295
intro 14296
gen 14297
mp 104 14293 14298
intro 14299
spec 96 1 1296
mp 3 14301 10809
intro 14302
gen 14303
mp 99 14300 14304
intro 14305
* 75 199
* 8 199
* 20 14308
= 14307 14309
imp 90 14310
all 14311
* 65 1
* 8 51
= 14313 14314
ind 90
* 75 1
= 14317 0
* 8 1
* 20 1
= 14320 76
= 0 14319
mul0 0
law 14323
refl 51
law 14325
subst 14322 51 1 14324 14326
refl 14319
law 14328
subst 14321 1 51 14327 14329
= 0 14320
mul0 8
law 14332
subst 14331 14319 1 14333 14329
subst 12333 14319 14314 14330 14334
mul0 65
law 14336
subst 14318 1 14314 14335 14337
mp 14315 14316 14338
* 410 9
= 14340 0
+ 88 75
* 410 8
+ 14343 410
= 14344 0
+ 89 75
+ 11493 410
= 14347 0
+ 65 8
* 20 14349
+ 75 20
* 118 14351
= 14352 315
* 20 9
= 0 14354
mulS 8 0
law 14356
refl 14308
law 14358
subst 14355 14308 14349 14357 14359
refl 14350
law 14361
subst 14353 14349 14308 14360 14362
= 0 14352
+ 75 0
* 118 14365
+ 11493 315
= 14366 14367
spec 9026 65 9027
spec 14368 8 14369
subst 14364 14350 14346 14370 14362
subst 14348 14350 14309 14363 14371
= 14344 10556
refl 14342
law 14374
subst 14373 88 89 1296 14375
subst 14345 14346 14309 14372 14376
mulS 75 0
law 14378
subst 14341 14342 14309 14377 14379
intro 14380
gen 14381
mp 14312 14339 14382
gen 14383
gen 14384
mp 93 14306 14385
intro 14386
+ 118 20
* 14388 8
= 14389 0
* 0 21
* 8 14388
= 14392 0
+ 10159 70
+ 8805 8829
= 14395 0
+ 76 70
+ 154 8829
+ 154 0
= 14398 14399
spec 72 0 1296
spec 71 8 14401
refl 14397
law 14403
subst 14400 70 65 14402 14404
+ 0 8829
= 14395 14406
spec 71 20 14401
refl 14394
law 14409
subst 14407 10159 76 14408 14410
subst 14396 14397 83 14405 14411
* 8 119
+ 8805 65
= 14413 14414
spec 79 20 8227
spec 14415 8 14416
subst 14393 14394 83 14412 14417
* 14388 0
* 0 14388
= 14419 14420
spec 72 21 1296
spec 14421 0 14422
subst 14390 14391 83 14418 14423
gen 14424
gen 14425
gen 14426
mp 87 14387 14427
intro 14428
* 20 13522
* 20 199
+ 75 14431
= 14430 14432
imp 78 14433
all 14434
* 8 2
+ 65 14319
= 14436 14437
ind 78
* 20 4060
= 14440 0
= 75 0
+ 65 1
+ 75 1
= 14444 14365
refl 14443
law 14446
subst 14445 1 14319 14334 14447
= 0 14444
add0 65
law 14450
subst 14449 14443 65 14451 14447
subst 14442 14443 14437 14448 14452
= 14440 76
refl 14436
law 14455
subst 14454 2 0 10809 14456
subst 14441 65 14437 14453 14457
mp 14438 14439 14458
* 118 13536
= 14460 0
* 20 12
* 118 1205
= 14463 0
+ 74 20
* 118 21
+ 14466 118
= 14467 0
+ 77 20
+ 410 154
+ 14470 118
= 14471 0
+ 76 20
+ 75 14473
+ 154 118
+ 410 14475
= 14476 998
* 118 9
= 0 14478
mulS 20 0
law 14480
refl 14431
law 14482
subst 14479 14431 14473 14481 14483
refl 14474
law 14485
subst 14477 14473 14431 14484 14486
+ 14470 0
+ 410 14399
= 14488 14489
+ 8800 8
+ 14491 0
+ 8800 11
= 14492 14493
all 14494
spec 26 75 1296
spec 14495 76 14496
spec 14490 20 14497
subst 14472 14474 14432 14487 14498
= 14467 5815
refl 14465
law 14501
subst 14500 74 77 1296 14502
subst 14468 14469 14432 14499 14503
mulS 20 11
law 14505
subst 14464 14465 14432 14504 14506
= 14460 315
addS 8 0
law 14509
refl 14430
law 14511
subst 14508 13522 12 14510 14512
subst 14461 14462 14432 14507 14513
intro 14514
gen 14515
mp 14435 14459 14516
gen 14517
gen 14518
mp 81 14429 14519
intro 14520
= 14308 12359
imp 71 14522
all 14523
= 51 54
ind 71
= 14319 0
* 1 8
= 0 14528
refl 54
law 14530
subst 14529 54 1 4066 14531
subst 14527 1 54 14532 14324
mp 14525 14526 14533
= 14354 0
= 14351 0
+ 70 8
= 0 4902
spec 68 0 1296
spec 67 8 14539
refl 12359
law 14541
subst 14538 12359 14537 14540 14542
= 14351 45
refl 14349
law 14545
subst 14544 65 70 1296 14546
subst 14536 14537 12359 14543 14547
subst 14535 14349 12359 14548 14357
intro 14549
gen 14550
mp 14524 14534 14551
gen 14552
mp 73 14521 14553
intro 14554
* 9 199
+ 14308 199
= 14556 14557
imp 67 14558
all 14559
+ 51 1
= 12483 14561
ind 67
= 12487 0
+ 14319 1
= 0 14565
add0 51
law 14567
refl 14561
law 14569
subst 14566 14561 51 14568 14570
subst 12333 51 14561 14571 14327
subst 14564 1 14561 14572 12491
mp 14562 14563 14573
* 174 9
= 14575 0
+ 258 174
= 14577 0
+ 66 9
+ 75 8
+ 14580 174
= 14581 0
+ 66 8
s 14583
+ 14580 20
s 14585
= 14586 0
+ 14349 0
s 14588
+ 14351 8
s 14590
= 14591 0
+ 14349 199
+ 14351 9
= 14594 13524
refl 14593
law 14596
subst 14595 14349 14308 14360 14597
= 0 14594
addS 14349 0
law 14600
subst 14599 14593 14589 14601 14597
subst 14592 14593 14557 14598 14602
= 14586 199
+ 14580 0
+ 14365 8
= 14605 14606
+ 507 0
+ 998 8
= 14608 14609
all 14610
spec 32 65 1296
spec 14611 0 14612
spec 14607 8 14613
refl 14584
law 14615
subst 14604 14583 14588 14614 14616
subst 14587 14589 14557 14603 14617
addS 66 8
law 14619
subst 14582 14584 14557 14618 14620
= 14577 13528
subst 14622 64 66 1296 12611
subst 14578 14579 14557 14621 14623
mulS 9 0
law 14625
subst 14576 12609 14557 14624 14626
intro 14627
gen 14628
mp 14560 14574 14629
gen 14630
mp 69 14555 14631
intro 14632
* 57 199
= 14634 199
imp 62 14635
all 14636
* 57 1
= 14638 1
ind 62
mul0 57
law 14641
mp 14639 14640 14642
* 57 9
= 14644 0
+ 61 57
+ 224 57
= 14647 0
+ 61 1
s 14649
+ 224 1
s 14651
= 14652 0
s 61
= 225 199
refl 14654
law 14656
subst 14655 61 0 1296 14657
= 14652 199
add0 61
law 14660
refl 14650
law 14662
subst 14659 14649 61 14661 14663
subst 14653 14654 199 14658 14664
addS 61 1
law 14666
subst 14648 14650 199 14665 14667
mulS 57 0
law 14669
subst 14645 14646 199 14668 14670
intro 14671
gen 14672
mp 14637 14643 14673
mp 63 14633 14674
intro 14675
= 8173 0
+ 51 0
+ 14319 8
= 14679 0
= 14679 16
refl 14678
law 14682
subst 14681 51 1 14324 14683
subst 14680 5 0 14295 14684
mulS 0 1
law 14686
subst 14677 14678 0 14685 14687
gen 14688
mp 60 14676 14689
intro 14690
* 1 199
= 14692 1
imp 55 14693
all 14694
* 1 1
= 14696 1
ind 55
mul0 1
law 14699
mp 14697 14698 14700
* 1 9
= 14702 0
+ 54 1
+ 14528 1
= 14705 0
add0 54
law 14707
subst 14706 54 1 1296 14708
mulS 1 0
law 14710
subst 14703 14704 1 14709 14711
intro 14712
gen 14713
mp 14695 14701 14714
mp 56 14691 14715
intro 14716
gen 14324
mp 53 14717 14718
intro 14719
= 119 28
imp 14721 6917
= 134 11
= 133 8
imp 14723 14724
all 14725
spec 43 20 1296
spec 14726 8 14727
spec 14722 0 14728
= 3885 0
spec 17 8 10802
subst 14730 16 11 14731 1296
subst 4068 45 11 14732 13616
mp 39 14729 14733
intro 14734
gen 14735
gen 14736
gen 14737
mp 50 14720 14738
intro 14739
+ 20 199
= 14741 13522
imp 14742 40
imp 41 14743
all 14744
= 4060 2
imp 14746 110
ind 41
subst 14275 2 0 10809 1296
subst 4883 4060 0 14749 13538
intro 14750
mp 14747 14748 14751
= 13576 12
inj 28 11
law 14754
+ 118 9
= 14756 0
subst 14757 13522 12 14510 1296
= 0 14756
addS 20 0
law 14760
refl 14741
law 14762
subst 14759 14741 13576 14761 14763
subst 13579 14741 12 14758 14764
mp 14753 14755 14765
mp 39 1296 14766
intro 14767
intro 14768
gen 14769
mp 14745 14752 14770
gen 14771
gen 14772
mp 44 14740 14773
intro 14774
+ 118 21
= 14776 0
+ 14388 8
= 14778 0
+ 8131 0
+ 20 118
+ 14781 0
= 14782 8874
spec 8079 20 8080
spec 14783 0 14784
= 14778 16
spec 5816 8 5817
refl 22
law 14788
subst 14786 21 8131 14787 14789
subst 14779 14780 34 14785 14790
= 0 14778
+ 14388 0
= 14793 1598
spec 3945 8 3946
spec 14794 0 14795
subst 14792 22 23 14796 14789
subst 14777 22 34 14791 14797
gen 14798
gen 14799
gen 14800
mp 38 14775 14801
intro 14802
+ 20 16
+ 141 20
= 0 14805
spec 3945 0 3946
spec 8078 8 14807
refl 29
law 14809
subst 14806 29 14804 14808 14810
= 14776 119
refl 23
law 14813
subst 14812 11 16 8388 14814
subst 14777 14804 29 14811 14815
subst 14779 23 29 14816 14796
gen 14817
gen 14818
gen 14819
mp 33 14803 14820
intro 14821
+ 21 199
+ 20 13522
= 14823 14824
imp 24 14825
all 14826
+ 11 1
+ 8 2
= 14828 14829
ind 24
+ 21 1
= 14832 0
= 21 28
= 0 4060
refl 2
law 14836
subst 14835 2 0 10809 14837
subst 14834 0 2 14838 4106
add0 11
law 14840
subst 14833 11 14829 14839 14841
mp 14830 14831 14842
+ 14388 9
= 14844 0
s 22
s 14778
= 14847 0
s 23
s 14776
= 14850 0
+ 20 12
+ 118 1205
= 14853 119
= 0 13536
subst 14855 13522 12 14510 13549
refl 14852
law 14857
subst 14854 12 13522 14856 14858
= 0 14853
addS 20 11
law 14861
subst 14860 14852 14849 14862 14858
subst 14851 14852 14824 14859 14863
= 14847 199
refl 14846
law 14866
subst 14865 22 23 1296 14867
subst 14848 14849 14824 14864 14868
addS 21 0
law 14870
subst 14845 14846 14824 14869 14871
intro 14872
gen 14873
mp 14827 14843 14874
gen 14875
gen 14876
mp 27 14822 14877
intro 14878
= 13522 10746
imp 17 14880
all 14881
= 2 5
ind 17
+ 1 8
= 0 14885
refl 5
law 14887
subst 14886 5 0 14295 14888
subst 14273 0 5 14889 10809
mp 14883 14884 14890
= 1205 0
s 16
= 0 10749
spec 14 0 1296
spec 13 8 14895
subst 14894 10746 14893 14896 10821
= 1205 199
refl 12
law 14899
subst 14898 11 16 1296 14900
subst 14892 14893 10746 14897 14901
subst 13537 12 10746 14902 14510
intro 14903
gen 14904
mp 14882 14891 14905
gen 14906
mp 19 14879 14907
intro 14908
+ 9 199
s 13522
= 14910 14911
imp 13 14912
all 14913
+ 199 1
= 14915 10806
ind 13
+ 9 1
= 14918 0
subst 13473 0 2 14838 13498
add0 199
law 14921
subst 14919 199 10806 14920 14922
mp 14916 14917 14923
+ 174 9
= 14925 0
s 10
s 10752
= 14928 0
s 12
s 1205
= 14931 199
refl 14930
law 14933
subst 14932 12 13522 14856 14934
= 14928 199
refl 14927
law 14937
subst 14936 10 12 1296 14938
subst 14929 14930 14911 14935 14939
addS 9 0
law 14941
subst 14926 14927 14911 14940 14942
intro 14943
gen 14944
mp 14914 14924 14945
gen 14946
mp 15 14909 14947
intro 14948
+ 1 199
= 14950 199
imp 6 14951
all 14952
+ 1 1
= 14954 1
ind 6
add0 1
law 14957
mp 14955 14956 14958
+ 1 9
= 14960 0
s 5
s 14885
= 14963 199
refl 14962
law 14965
subst 14964 5 0 1296 14966
addS 1 0
law 14968
subst 14961 14962 199 14967 14969
intro 14970
gen 14971
mp 14953 14959 14972
mp 7 14949 14973
intro 14974
gen 10809
mp 4 14975 14976"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ n7)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n13 = 0) → (n14 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n13) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n13) → False)) → False) → ((((n13 * n14) + n16) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ n2)) + n16) = n7) → False)) → False) → (n15 = 0)) → ((((∀ n16 : Nat, (((n7 + n16) = (Nat.succ n2)) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((n7 + n16) = (Nat.succ n2)) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = (Nat.succ n2)) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n17) + n22) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n21))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n7) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n7) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n7) * n21))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n16) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n16) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n16) * n21))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n18 * n19) * n15) = n17) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n14 * n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n9 = (n11 * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((((n5 * n6) = 0) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n4)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n8)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n4) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n4) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n17) + n23) = (Nat.succ ((Nat.succ n4) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ n12)) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n18 = 0) → (n19 = 0)) → ((((∀ n21 : Nat, ((((Nat.succ 0) + n21) = n18) → False)) → False) → ((∀ n21 : Nat, (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = n18) → False)) → False) → ((((n18 * n19) + n21) = n17) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ n4)) + n21) = n12) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n12 + n21) = (Nat.succ n4)) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n12 + n21) = (Nat.succ n4)) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ n4)) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n12) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n12) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n12) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n16 = (n19 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n14 = (n16 * n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n4) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ n12) * n3))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n4) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n17) + n23) = (Nat.succ ((Nat.succ n4) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ n12)) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n18 = 0) → (n19 = 0)) → ((((∀ n21 : Nat, ((((Nat.succ 0) + n21) = n18) → False)) → False) → ((∀ n21 : Nat, (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = n18) → False)) → False) → ((((n18 * n19) + n21) = n17) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ n4)) + n21) = n12) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n12 + n21) = (Nat.succ n4)) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n12 + n21) = (Nat.succ n4)) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = (Nat.succ n4)) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n12) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n12) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n12) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n16 = (n19 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n14 = (n16 * n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 + n8) = (n6 + (n7 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n12)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ n7))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n17))) + n13)))))))) ∧ ((((n13 = 0) → (n14 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n13)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n13)) ∧ (((n13 * n14) + n16) = n12))))) ∧ ((((∃ n16 : Nat, (((Nat.succ (Nat.succ n2)) + n16) = n7)) → (n15 = 0)) ∧ ((∃ n16 : Nat, ((n7 + n16) = (Nat.succ n2))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n7 + n16) = (Nat.succ n2)) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = (Nat.succ n2))) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n17) + n22) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n21))) + n17)))))))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n7)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n7) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n7) * n21))) + n18)))))))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n16)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n16) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n16) * n21))) + n19)))))))) ∧ (((n18 * n19) * n15) = n17))))))))))) ∧ (n11 = (n14 * n15)))))))))) ∧ (n9 = (n11 * n10)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9)))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n5 * n6) = 0) ∧ (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n4))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n8)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n4)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n4)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n17) + n23) = (Nat.succ ((Nat.succ n4) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n17)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ n12))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n22))) + n18)))))))) ∧ ((((n18 = 0) → (n19 = 0)) ∧ ((∃ n21 : Nat, (((Nat.succ 0) + n21) = n18)) → (∃ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n21) + n22) = n18)) ∧ (((n18 * n19) + n21) = n17))))) ∧ ((((∃ n21 : Nat, (((Nat.succ (Nat.succ n4)) + n21) = n12)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n12 + n21) = (Nat.succ n4))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n12 + n21) = (Nat.succ n4)) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ n4))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n12)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n12) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n12) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) ∧ (n16 = (n19 * n20)))))))))) ∧ (n14 = (n16 * n15)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n4)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ n12) * n3))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n4)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n17) + n23) = (Nat.succ ((Nat.succ n4) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n17)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ n12))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n22))) + n18)))))))) ∧ ((((n18 = 0) → (n19 = 0)) ∧ ((∃ n21 : Nat, (((Nat.succ 0) + n21) = n18)) → (∃ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n21) + n22) = n18)) ∧ (((n18 * n19) + n21) = n17))))) ∧ ((((∃ n21 : Nat, (((Nat.succ (Nat.succ n4)) + n21) = n12)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n12 + n21) = (Nat.succ n4))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n12 + n21) = (Nat.succ n4)) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = (Nat.succ n4))) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n12)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n12) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n12) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) ∧ (n16 = (n19 * n20)))))))))) ∧ (n14 = (n16 * n15)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 + n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 + n14))))))))))))))) ∧ ((n5 + n8) = (n6 + (n7 + n9)))))))))))))))))) :=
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
