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
v n4
s 22
+ 23 2
v n5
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
v n6
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n3
s 51
* 52 22
s 53
= 50 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 25 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
v n12
* 26 68
s 69
= 50 70
imp 71 8
all 72
imp 73 8
v n13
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
v n19
= 50 99
imp 100 8
all 101
imp 102 8
* 49 51
s 104
= 43 105
imp 106 8
all 107
imp 108 8
* 2 105
+ 110 4
= 22 111
imp 112 8
all 113
imp 114 8
imp 115 8
imp 109 116
imp 117 8
* 49 4
s 119
+ 120 2
s 49
* 122 51
s 123
= 121 124
imp 125 8
all 126
imp 127 8
* 2 124
+ 129 119
= 22 130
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
s 44
+ 142 2
v n17
s 144
* 145 4
s 146
= 143 147
imp 148 8
all 149
imp 150 8
* 2 147
+ 152 44
= 12 153
imp 154 8
all 155
imp 156 8
imp 157 8
imp 151 158
imp 159 8
imp 160 8
imp 141 161
imp 162 8
imp 163 8
imp 98 164
imp 165 8
imp 166 8
all 167
imp 168 8
imp 169 8
all 170
imp 171 8
s 75
= 50 173
imp 174 8
all 175
imp 176 8
imp 177 138
all 178
all 179
+ 26 2
v n11
s 182
s 183
* 184 4
s 185
= 181 186
imp 187 8
all 188
imp 189 8
* 2 186
+ 191 25
= 12 192
imp 193 8
all 194
imp 195 8
imp 196 8
imp 190 197
imp 198 8
imp 199 8
imp 180 200
imp 201 8
imp 202 8
imp 98 203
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
= 3 51
imp 215 8
all 216
imp 217 8
= 43 22
imp 219 8
all 220
imp 221 8
* 51 12
+ 223 2
= 224 22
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
v n15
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
+ 68 51
v n18
s 253
= 252 254
v n23
s 256
= 50 257
imp 258 8
all 259
imp 260 8
imp 261 138
all 262
all 263
v n21
s 265
s 266
* 267 4
s 268
= 181 269
imp 270 8
all 271
imp 272 8
* 2 269
+ 274 25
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
imp 98 286
imp 287 8
imp 288 8
all 289
imp 290 8
imp 291 8
all 292
imp 293 8
= 50 144
imp 295 8
all 296
imp 297 8
imp 298 138
all 299
all 300
* 237 4
s 302
= 24 303
imp 304 8
all 305
imp 306 8
* 2 303
+ 308 22
= 12 309
imp 310 8
all 311
imp 312 8
imp 313 8
imp 307 314
imp 315 8
imp 316 8
imp 301 317
imp 318 8
imp 319 8
imp 98 320
imp 321 8
imp 322 8
all 323
imp 324 8
imp 325 8
all 326
imp 327 8
v n8
= 50 329
imp 330 8
all 331
imp 332 8
imp 333 138
all 334
all 335
+ 52 2
* 142 4
s 338
= 337 339
imp 340 8
all 341
imp 342 8
* 2 339
+ 344 51
= 12 345
imp 346 8
all 347
imp 348 8
imp 349 8
imp 343 350
imp 351 8
imp 352 8
imp 336 353
imp 354 8
imp 355 8
imp 98 356
imp 357 8
imp 358 8
all 359
imp 360 8
imp 361 8
all 362
imp 363 8
* 4 2
* 365 22
= 366 12
imp 367 8
imp 364 368
imp 369 8
imp 370 8
imp 328 371
imp 372 8
imp 373 8
imp 294 374
imp 375 8
imp 376 8
imp 255 377
imp 378 8
imp 379 8
all 380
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
imp 251 391
imp 392 8
imp 246 393
imp 394 8
= 22 365
imp 396 8
imp 395 397
imp 398 8
imp 399 8
imp 235 400
imp 401 8
imp 402 8
imp 211 403
imp 404 8
imp 405 8
imp 172 406
imp 407 8
imp 408 8
all 409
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
* 2 4
= 12 421
imp 422 8
imp 420 423
imp 424 8
imp 425 8
imp 84 426
imp 427 8
imp 428 8
all 429
imp 430 8
imp 431 8
all 432
imp 433 8
+ 12 4
s 435
+ 436 2
s 52
* 438 22
s 439
= 437 440
imp 441 8
all 442
imp 443 8
* 2 440
+ 445 435
= 25 446
imp 447 8
all 448
imp 449 8
imp 450 8
imp 444 451
imp 452 8
imp 453 8
imp 434 454
imp 455 8
imp 456 8
imp 67 457
imp 458 8
imp 459 8
all 460
imp 461 8
imp 462 8
all 463
imp 464 8
imp 48 465
all 466
imp 467 8
imp 41 468
imp 469 8
imp 470 8
imp 21 471
imp 472 8
imp 473 8
all 474
imp 475 8
imp 476 8
all 477
imp 478 8
= 337 28
imp 480 8
all 481
imp 482 8
+ 33 51
= 12 484
imp 485 8
all 486
imp 487 8
imp 488 8
imp 483 489
imp 490 8
imp 491 468
imp 492 8
imp 493 8
imp 21 494
imp 495 8
imp 496 8
all 497
imp 498 8
imp 499 8
all 500
imp 501 8
= 4 2
imp 502 503
imp 479 504
all 505
all 506
all 507
all 508
all 509
all 510
= 223 0
s 68
= 50 513
imp 514 8
all 515
imp 516 8
imp 517 138
all 518
all 519
v n10
s 521
s 522
* 523 4
s 524
= 181 525
imp 526 8
all 527
imp 528 8
* 2 525
+ 530 25
= 12 531
imp 532 8
all 533
imp 534 8
imp 535 8
imp 529 536
imp 537 8
imp 538 8
imp 520 539
imp 540 8
imp 541 8
imp 98 542
imp 543 8
imp 544 8
all 545
imp 546 8
imp 547 8
all 548
imp 549 8
* 522 4
s 551
= 24 552
imp 553 8
all 554
imp 555 8
* 2 552
+ 557 22
= 12 558
imp 559 8
all 560
imp 561 8
imp 562 8
imp 556 563
imp 564 8
= 43 182
imp 566 8
all 567
imp 568 8
* 26 253
s 570
= 50 571
imp 572 8
all 573
imp 574 8
* 2 571
+ 576 12
= 99 577
imp 578 8
all 579
imp 580 8
imp 581 8
imp 575 582
imp 583 8
= 50 256
imp 585 8
all 586
imp 587 8
imp 588 138
all 589
all 590
* 266 4
s 592
= 143 593
imp 594 8
all 595
imp 596 8
* 2 593
+ 598 44
= 12 599
imp 600 8
all 601
imp 602 8
imp 603 8
imp 597 604
imp 605 8
imp 606 8
imp 591 607
imp 608 8
imp 609 8
imp 98 610
imp 611 8
imp 612 8
all 613
imp 614 8
imp 615 8
all 616
imp 617 8
s 99
s 619
+ 620 2
= 621 240
imp 622 8
all 623
imp 624 8
imp 625 245
= 247 619
imp 627 8
all 628
imp 629 8
v n22
s 631
= 252 632
v n27
s 634
= 50 635
imp 636 8
all 637
imp 638 8
imp 639 138
all 640
all 641
v n25
s 643
s 644
* 645 4
s 646
= 181 647
imp 648 8
all 649
imp 650 8
* 2 647
+ 652 25
= 12 653
imp 654 8
all 655
imp 656 8
imp 657 8
imp 651 658
imp 659 8
imp 660 8
imp 642 661
imp 662 8
imp 663 8
imp 98 664
imp 665 8
imp 666 8
all 667
imp 668 8
imp 669 8
all 670
imp 671 8
imp 672 374
imp 673 8
imp 674 8
imp 633 675
imp 676 8
imp 677 8
all 678
imp 679 8
imp 680 8
all 681
imp 682 8
imp 683 8
all 684
imp 685 8
imp 686 8
all 687
imp 688 8
imp 630 689
imp 690 8
imp 626 691
imp 692 8
imp 693 397
imp 694 8
imp 695 8
imp 235 696
imp 697 8
imp 698 8
imp 211 699
imp 700 8
imp 701 8
imp 618 702
imp 703 8
imp 704 8
all 705
imp 706 8
imp 707 8
all 708
imp 709 8
imp 710 8
all 711
imp 712 8
imp 713 8
all 714
imp 715 8
imp 716 423
imp 717 8
imp 718 8
imp 584 719
imp 720 8
imp 721 8
all 722
imp 723 8
imp 724 8
all 725
imp 726 8
imp 727 454
imp 728 8
imp 729 8
imp 67 730
imp 731 8
imp 732 8
all 733
imp 734 8
imp 735 8
all 736
imp 737 8
imp 569 738
all 739
imp 740 8
imp 565 741
imp 742 8
imp 743 8
imp 21 744
imp 745 8
imp 746 8
all 747
imp 748 8
imp 749 8
all 750
imp 751 8
= 337 552
imp 753 8
all 754
imp 755 8
+ 557 51
= 12 757
imp 758 8
all 759
imp 760 8
imp 761 8
imp 756 762
imp 763 8
v n16
* 26 765
s 766
= 50 767
imp 768 8
all 769
imp 770 8
* 2 767
+ 772 12
= 144 773
imp 774 8
all 775
imp 776 8
imp 777 8
imp 771 778
imp 779 8
imp 780 719
imp 781 8
imp 782 8
all 783
imp 784 8
imp 785 8
all 786
imp 787 8
imp 788 454
imp 789 8
imp 790 8
imp 67 791
imp 792 8
imp 793 8
all 794
imp 795 8
imp 796 8
all 797
imp 798 8
imp 569 799
all 800
imp 801 8
imp 764 802
imp 803 8
imp 804 8
imp 21 805
imp 806 8
imp 807 8
all 808
imp 809 8
imp 810 8
all 811
imp 812 8
+ 44 4
+ 12 2
+ 25 815
= 814 816
imp 817 8
imp 813 818
imp 819 8
imp 820 8
imp 752 821
imp 822 8
imp 823 8
imp 550 824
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
imp 835 8
imp 512 836
imp 837 8
= 365 0
+ 22 4
+ 51 815
= 840 841
imp 842 8
imp 813 843
imp 844 8
imp 845 8
imp 752 846
imp 847 8
imp 848 8
imp 550 849
imp 850 8
imp 851 8
all 852
imp 853 8
imp 854 8
all 855
imp 856 8
imp 857 8
all 858
imp 859 8
imp 860 8
imp 839 861
imp 862 8
= 51 4
= 12 2
imp 865 8
imp 864 866
imp 867 8
imp 863 868
imp 838 869
all 870
all 871
all 872
all 873
all 874
all 875
all 876
all 877
all 878
imp 511 879"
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
* 1 0
= 51 1
all 52
s 1
* 0 54
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 11 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 8
imp 88 83
all 89
imp 90 83
all 91
= 11 9
imp 93 83
all 94
imp 95 83
all 96
= 8 0
= 28 8
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 0
= 107 20
imp 108 83
all 109
imp 110 83
= 107 8
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 0
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 20
+ 127 0
+ 106 8
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 20
+ 140 0
* 106 8
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 20
+ 153 0
= 154 9
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 10 8
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 0 1
imp 168 83
s 0
= 8 170
imp 171 83
all 172
imp 173 83
imp 169 174
all 175
imp 102 83
= 11 20
imp 178 83
all 179
imp 180 83
imp 177 181
all 182
all 183
imp 98 83
= 154 8
imp 186 83
all 187
imp 188 83
imp 185 189
imp 102 190
all 191
all 192
imp 181 98
imp 102 194
all 195
all 196
= 11 1
imp 198 168
all 199
all 200
* 20 170
* 8 170
= 202 203
imp 204 40
imp 111 205
all 206
all 207
all 208
all 205
all 210
all 211
= 10 20
imp 213 83
all 214
imp 215 83
imp 177 216
all 217
all 218
s 121
+ 220 0
v n5
s 222
= 221 223
imp 224 83
all 225
imp 226 83
* 220 8
+ 228 106
= 229 222
* 220 0
+ 231 20
= 232 222
imp 233 181
imp 230 234
imp 227 235
all 236
all 237
all 238
all 239
all 240
all 241
s 106
= 154 243
imp 244 83
all 245
imp 246 83
* 243 0
+ 248 20
= 249 121
imp 250 83
all 251
imp 252 83
imp 253 83
imp 247 254
imp 255 83
= 10 243
imp 257 83
all 258
imp 259 83
+ 248 8
= 261 121
imp 262 83
all 263
imp 264 83
imp 265 83
imp 260 266
imp 267 83
imp 268 98
imp 256 269
all 270
all 271
all 272
all 273
* 153 106
s 275
= 10 276
imp 277 83
all 278
imp 279 83
* 0 276
+ 281 8
= 121 282
imp 283 83
all 284
imp 285 83
imp 286 83
imp 280 287
imp 288 83
* 276 0
+ 290 8
= 291 121
imp 292 83
all 293
imp 294 83
imp 295 83
imp 280 296
imp 297 83
imp 289 298
all 299
all 300
all 301
all 302
* 243 121
s 304
= 154 305
imp 306 83
all 307
imp 308 83
* 0 305
+ 310 20
= 222 311
imp 312 83
all 313
imp 314 83
imp 315 83
imp 309 316
imp 317 83
= 10 305
imp 319 83
all 320
imp 321 83
+ 310 8
= 222 323
imp 324 83
all 325
imp 326 83
imp 327 83
imp 322 328
imp 329 83
imp 330 98
imp 318 331
all 332
all 333
all 334
all 335
all 336
s 54
+ 338 0
* 54 8
s 340
= 339 341
imp 342 83
all 343
imp 344 83
* 0 341
+ 346 54
= 20 347
imp 348 83
all 349
imp 350 83
imp 351 83
imp 345 352
imp 353 83
= 154 1
imp 355 83
all 356
imp 357 83
* 153 8
s 359
+ 360 0
s 153
* 362 106
s 363
= 361 364
imp 365 83
all 366
imp 367 83
* 0 364
+ 369 359
= 121 370
imp 371 83
all 372
imp 373 83
imp 374 83
imp 368 375
imp 376 83
imp 289 377
imp 358 378
all 379
all 380
+ 243 0
= 382 341
imp 383 83
all 384
imp 385 83
+ 346 106
= 20 387
imp 388 83
all 389
imp 390 83
imp 391 83
imp 386 392
imp 393 83
imp 394 83
imp 381 395
imp 396 83
imp 397 83
imp 354 398
imp 399 83
imp 400 83
all 401
imp 402 83
imp 403 83
all 404
imp 405 83
= 0 54
imp 406 407
all 408
+ 54 0
= 410 9
imp 411 83
all 412
imp 413 83
all 414
= 261 20
imp 416 83
all 417
imp 418 83
imp 419 83
imp 260 420
imp 421 83
imp 422 83
all 423
imp 424 83
all 425
all 426
imp 298 289
all 428
all 429
all 430
all 431
imp 289 83
all 433
imp 434 83
all 435
all 436
all 437
v n6
s 439
= 154 440
imp 441 83
all 442
imp 443 83
imp 444 378
all 445
all 446
s 220
* 448 8
s 449
= 382 450
imp 451 83
all 452
imp 453 83
* 0 450
+ 455 106
= 20 456
imp 457 83
all 458
imp 459 83
imp 460 83
imp 454 461
imp 462 83
imp 463 83
imp 447 464
imp 465 83
imp 466 83
imp 354 467
imp 468 83
imp 469 83
all 470
imp 471 83
imp 472 83
all 473
imp 474 83
v n7
= 154 476
imp 477 83
all 478
imp 479 83
imp 480 378
all 481
all 482
* 223 8
s 484
= 382 485
imp 486 83
all 487
imp 488 83
* 0 485
+ 490 106
= 20 491
imp 492 83
all 493
imp 494 83
imp 495 83
imp 489 496
imp 497 83
imp 498 83
imp 483 499
imp 500 83
imp 501 83
imp 354 502
imp 503 83
imp 504 83
all 505
imp 506 83
imp 507 83
all 508
imp 509 83
* 153 0
= 8 511
imp 512 83
imp 510 513
imp 514 83
imp 515 83
all 516
imp 517 83
imp 475 518
all 519
all 520
= 221 485
imp 522 83
all 523
imp 524 83
+ 490 121
= 20 526
imp 527 83
all 528
imp 529 83
imp 530 83
imp 525 531
imp 532 83
imp 533 83
imp 483 534
imp 535 83
imp 536 83
imp 354 537
imp 538 83
imp 539 83
all 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 510 98
imp 545 546
all 547
all 548
all 549
= 410 341
imp 551 83
all 552
imp 553 83
+ 346 1
= 20 555
imp 556 83
all 557
imp 558 83
imp 559 83
imp 554 560
imp 561 83
= 10 439
imp 563 83
all 564
imp 565 83
v n12
* 223 567
s 568
= 154 569
imp 570 83
all 571
imp 572 83
v n13
* 0 569
+ 575 20
= 574 576
imp 577 83
all 578
imp 579 83
imp 580 83
imp 573 581
imp 582 83
v n19
= 154 584
imp 585 83
all 586
imp 587 83
imp 588 378
all 589
all 590
+ 440 0
v n17
s 593
* 594 8
s 595
= 592 596
imp 597 83
all 598
imp 599 83
* 0 596
+ 601 439
= 20 602
imp 603 83
all 604
imp 605 83
imp 606 83
imp 600 607
imp 608 83
imp 609 83
imp 591 610
imp 611 83
imp 612 83
imp 354 613
imp 614 83
imp 615 83
all 616
imp 617 83
imp 618 83
all 619
imp 620 83
s 574
= 154 622
imp 623 83
all 624
imp 625 83
imp 626 378
all 627
all 628
+ 223 0
v n11
s 631
s 632
* 633 8
s 634
= 630 635
imp 636 83
all 637
imp 638 83
* 0 635
+ 640 222
= 20 641
imp 642 83
all 643
imp 644 83
imp 645 83
imp 639 646
imp 647 83
imp 648 83
imp 629 649
imp 650 83
imp 651 83
imp 354 652
imp 653 83
imp 654 83
all 655
imp 656 83
imp 657 83
all 658
imp 659 83
= 20 1
= 8 1
imp 661 662
= 410 106
imp 664 83
all 665
imp 666 83
= 10 121
imp 668 83
all 669
imp 670 83
* 106 20
+ 672 0
= 673 121
imp 674 83
imp 671 675
imp 676 83
imp 677 83
all 678
imp 679 83
imp 667 680
imp 681 83
imp 663 682
imp 683 83
v n15
s 685
s 686
+ 687 0
v n9
= 688 689
imp 690 83
all 691
imp 692 83
imp 693 168
+ 689 0
= 695 686
imp 696 83
all 697
imp 698 83
+ 567 106
v n18
s 701
= 700 702
v n23
s 704
= 154 705
imp 706 83
all 707
imp 708 83
imp 709 378
all 710
all 711
v n21
s 713
s 714
* 715 8
s 716
= 630 717
imp 718 83
all 719
imp 720 83
* 0 717
+ 722 222
= 20 723
imp 724 83
all 725
imp 726 83
imp 727 83
imp 721 728
imp 729 83
imp 730 83
imp 712 731
imp 732 83
imp 733 83
imp 354 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 83
all 740
imp 741 83
= 154 593
imp 743 83
all 744
imp 745 83
imp 746 378
all 747
all 748
* 686 8
s 750
= 221 751
imp 752 83
all 753
imp 754 83
* 0 751
+ 756 121
= 20 757
imp 758 83
all 759
imp 760 83
imp 761 83
imp 755 762
imp 763 83
imp 764 83
imp 749 765
imp 766 83
imp 767 83
imp 354 768
imp 769 83
imp 770 83
all 771
imp 772 83
imp 773 83
all 774
imp 775 83
v n8
= 154 777
imp 778 83
all 779
imp 780 83
imp 781 378
all 782
all 783
* 440 8
s 785
= 382 786
imp 787 83
all 788
imp 789 83
* 0 786
+ 791 106
= 20 792
imp 793 83
all 794
imp 795 83
imp 796 83
imp 790 797
imp 798 83
imp 799 83
imp 784 800
imp 801 83
imp 802 83
imp 354 803
imp 804 83
imp 805 83
all 806
imp 807 83
imp 808 83
all 809
imp 810 83
* 59 121
= 812 20
imp 813 83
imp 811 814
imp 815 83
imp 816 83
imp 776 817
imp 818 83
imp 819 83
imp 742 820
imp 821 83
imp 822 83
imp 703 823
imp 824 83
imp 825 83
all 826
imp 827 83
imp 828 83
all 829
imp 830 83
imp 831 83
all 832
imp 833 83
imp 834 83
all 835
imp 836 83
imp 699 837
imp 838 83
imp 694 839
imp 840 83
= 121 59
imp 842 83
imp 841 843
imp 844 83
imp 845 83
imp 684 846
imp 847 83
imp 848 83
imp 660 849
imp 850 83
imp 851 83
imp 621 852
imp 853 83
imp 854 83
all 855
imp 856 83
imp 857 83
all 858
imp 859 83
imp 860 83
all 861
imp 862 83
imp 863 83
all 864
imp 865 83
= 20 64
imp 867 83
imp 866 868
imp 869 83
imp 870 83
imp 583 871
imp 872 83
imp 873 83
all 874
imp 875 83
imp 876 83
all 877
imp 878 83
s 21
+ 880 0
s 243
* 882 121
s 883
= 881 884
imp 885 83
all 886
imp 887 83
* 0 884
+ 889 21
= 222 890
imp 891 83
all 892
imp 893 83
imp 894 83
imp 888 895
imp 896 83
imp 897 83
imp 879 898
imp 899 83
imp 900 83
imp 318 901
imp 902 83
imp 903 83
all 904
imp 905 83
imp 906 83
all 907
imp 908 83
imp 566 909
all 910
imp 911 83
imp 533 912
imp 913 83
imp 914 83
imp 562 915
imp 916 83
imp 917 83
all 918
imp 919 83
imp 920 83
all 921
imp 922 83
imp 498 912
imp 924 83
imp 925 83
imp 562 926
imp 927 83
imp 928 83
all 929
imp 930 83
imp 931 83
all 932
imp 933 83
imp 934 98
imp 923 935
all 936
all 937
all 938
all 939
all 940
all 941
imp 942 942
= 107 21
+ 8 20
+ 0 106
= 945 946
imp 944 947
all 948
all 949
all 950
all 951
+ 222 20
+ 121 106
= 953 954
+ 222 0
+ 121 8
= 956 957
imp 944 958
imp 955 959
all 960
all 961
all 962
all 963
all 964
all 965
= 59 1
imp 169 662
imp 967 968
all 969
all 970
= 672 1
= 106 8
= 20 0
imp 974 83
imp 973 975
imp 976 83
imp 944 977
imp 967 978
imp 972 979
all 980
all 981
all 982
all 983
imp 958 977
imp 955 985
imp 967 986
imp 972 987
all 988
all 989
all 990
all 991
all 992
all 993
s 567
= 154 995
imp 996 83
all 997
imp 998 83
imp 999 378
all 1000
all 1001
v n10
s 1003
s 1004
* 1005 8
s 1006
= 630 1007
imp 1008 83
all 1009
imp 1010 83
* 0 1007
+ 1012 222
= 20 1013
imp 1014 83
all 1015
imp 1016 83
imp 1017 83
imp 1011 1018
imp 1019 83
imp 1020 83
imp 1002 1021
imp 1022 83
imp 1023 83
imp 354 1024
imp 1025 83
imp 1026 83
all 1027
imp 1028 83
imp 1029 83
all 1030
imp 1031 83
* 1004 8
s 1033
= 221 1034
imp 1035 83
all 1036
imp 1037 83
* 0 1034
+ 1039 121
= 20 1040
imp 1041 83
all 1042
imp 1043 83
imp 1044 83
imp 1038 1045
imp 1046 83
= 10 631
imp 1048 83
all 1049
imp 1050 83
* 223 701
s 1052
= 154 1053
imp 1054 83
all 1055
imp 1056 83
* 0 1053
+ 1058 20
= 584 1059
imp 1060 83
all 1061
imp 1062 83
imp 1063 83
imp 1057 1064
imp 1065 83
= 154 704
imp 1067 83
all 1068
imp 1069 83
imp 1070 378
all 1071
all 1072
* 714 8
s 1074
= 592 1075
imp 1076 83
all 1077
imp 1078 83
* 0 1075
+ 1080 439
= 20 1081
imp 1082 83
all 1083
imp 1084 83
imp 1085 83
imp 1079 1086
imp 1087 83
imp 1088 83
imp 1073 1089
imp 1090 83
imp 1091 83
imp 354 1092
imp 1093 83
imp 1094 83
all 1095
imp 1096 83
imp 1097 83
all 1098
imp 1099 83
s 584
s 1101
+ 1102 0
= 1103 689
imp 1104 83
all 1105
imp 1106 83
imp 1107 168
= 695 1101
imp 1109 83
all 1110
imp 1111 83
v n22
s 1113
= 700 1114
v n27
s 1116
= 154 1117
imp 1118 83
all 1119
imp 1120 83
imp 1121 378
all 1122
all 1123
v n25
s 1125
s 1126
* 1127 8
s 1128
= 630 1129
imp 1130 83
all 1131
imp 1132 83
* 0 1129
+ 1134 222
= 20 1135
imp 1136 83
all 1137
imp 1138 83
imp 1139 83
imp 1133 1140
imp 1141 83
imp 1142 83
imp 1124 1143
imp 1144 83
imp 1145 83
imp 354 1146
imp 1147 83
imp 1148 83
all 1149
imp 1150 83
imp 1151 83
all 1152
imp 1153 83
imp 1154 820
imp 1155 83
imp 1156 83
imp 1115 1157
imp 1158 83
imp 1159 83
all 1160
imp 1161 83
imp 1162 83
all 1163
imp 1164 83
imp 1165 83
all 1166
imp 1167 83
imp 1168 83
all 1169
imp 1170 83
imp 1112 1171
imp 1172 83
imp 1108 1173
imp 1174 83
imp 1175 843
imp 1176 83
imp 1177 83
imp 684 1178
imp 1179 83
imp 1180 83
imp 660 1181
imp 1182 83
imp 1183 83
imp 1100 1184
imp 1185 83
imp 1186 83
all 1187
imp 1188 83
imp 1189 83
all 1190
imp 1191 83
imp 1192 83
all 1193
imp 1194 83
imp 1195 83
all 1196
imp 1197 83
imp 1198 868
imp 1199 83
imp 1200 83
imp 1066 1201
imp 1202 83
imp 1203 83
all 1204
imp 1205 83
imp 1206 83
all 1207
imp 1208 83
imp 1209 898
imp 1210 83
imp 1211 83
imp 318 1212
imp 1213 83
imp 1214 83
all 1215
imp 1216 83
imp 1217 83
all 1218
imp 1219 83
imp 1051 1220
all 1221
imp 1222 83
imp 1047 1223
imp 1224 83
imp 1225 83
imp 562 1226
imp 1227 83
imp 1228 83
all 1229
imp 1230 83
imp 1231 83
all 1232
imp 1233 83
= 382 1034
imp 1235 83
all 1236
imp 1237 83
+ 1039 106
= 20 1239
imp 1240 83
all 1241
imp 1242 83
imp 1243 83
imp 1238 1244
imp 1245 83
v n16
* 223 1247
s 1248
= 154 1249
imp 1250 83
all 1251
imp 1252 83
* 0 1249
+ 1254 20
= 593 1255
imp 1256 83
all 1257
imp 1258 83
imp 1259 83
imp 1253 1260
imp 1261 83
imp 1262 1201
imp 1263 83
imp 1264 83
all 1265
imp 1266 83
imp 1267 83
all 1268
imp 1269 83
imp 1270 898
imp 1271 83
imp 1272 83
imp 318 1273
imp 1274 83
imp 1275 83
all 1276
imp 1277 83
imp 1278 83
all 1279
imp 1280 83
imp 1051 1281
all 1282
imp 1283 83
imp 1246 1284
imp 1285 83
imp 1286 83
imp 562 1287
imp 1288 83
imp 1289 83
all 1290
imp 1291 83
imp 1292 83
all 1293
imp 1294 83
+ 439 8
+ 222 28
= 1296 1297
imp 1298 83
imp 1295 1299
imp 1300 83
imp 1301 83
imp 1234 1302
imp 1303 83
imp 1304 83
imp 1032 1305
imp 1306 83
imp 1307 83
all 1308
imp 1309 83
imp 1310 83
all 1311
imp 1312 83
imp 1313 83
all 1314
imp 1315 83
imp 1316 83
imp 972 1317
imp 1318 83
+ 106 28
= 957 1320
imp 1321 83
imp 1295 1322
imp 1323 83
imp 1324 83
imp 1234 1325
imp 1326 83
imp 1327 83
imp 1032 1328
imp 1329 83
imp 1330 83
all 1331
imp 1332 83
imp 1333 83
all 1334
imp 1335 83
imp 1336 83
all 1337
imp 1338 83
imp 1339 83
imp 967 1340
imp 1341 83
hyp
= 121 20
imp 973 83
imp 1344 1345
imp 1346 83
= 222 106
imp 1344 83
imp 1348 1349
imp 1350 83
= 439 121
imp 1348 83
imp 1352 1353
imp 1354 83
= 154 686
imp 1356 83
all 1357
imp 1358 83
imp 1359 378
all 1360
all 1361
s 622
* 1363 8
s 1364
= 630 1365
imp 1366 83
all 1367
imp 1368 83
* 0 1365
+ 1370 222
= 20 1371
imp 1372 83
all 1373
imp 1374 83
imp 1375 83
imp 1369 1376
imp 1377 83
imp 1378 83
imp 1362 1379
imp 1380 83
imp 1381 83
imp 354 1382
imp 1383 83
imp 1384 83
all 1385
imp 1386 83
imp 1387 83
all 1388
imp 1389 83
* 622 8
s 1391
= 221 1392
imp 1393 83
all 1394
imp 1395 83
* 0 1392
+ 1397 121
= 20 1398
imp 1399 83
all 1400
imp 1401 83
imp 1402 83
imp 1396 1403
imp 1404 83
v n14
= 10 1406
imp 1407 83
all 1408
imp 1409 83
* 223 713
s 1411
= 154 1412
imp 1413 83
all 1414
imp 1415 83
* 0 1412
+ 1417 20
= 1113 1418
imp 1419 83
all 1420
imp 1421 83
imp 1422 83
imp 1416 1423
imp 1424 83
v n26
= 154 1426
imp 1427 83
all 1428
imp 1429 83
imp 1430 378
all 1431
all 1432
v n24
s 1434
* 1435 8
s 1436
= 592 1437
imp 1438 83
all 1439
imp 1440 83
* 0 1437
+ 1442 439
= 20 1443
imp 1444 83
all 1445
imp 1446 83
imp 1447 83
imp 1441 1448
imp 1449 83
imp 1450 83
imp 1433 1451
imp 1452 83
imp 1453 83
imp 354 1454
imp 1455 83
imp 1456 83
all 1457
imp 1458 83
imp 1459 83
all 1460
imp 1461 83
s 1114
+ 1463 0
= 1464 689
imp 1465 83
all 1466
imp 1467 83
imp 1468 168
= 695 1114
imp 1470 83
all 1471
imp 1472 83
= 700 1126
v n30
s 1475
= 154 1476
imp 1477 83
all 1478
imp 1479 83
imp 1480 378
all 1481
all 1482
v n28
s 1484
s 1485
* 1486 8
s 1487
= 630 1488
imp 1489 83
all 1490
imp 1491 83
* 0 1488
+ 1493 222
= 20 1494
imp 1495 83
all 1496
imp 1497 83
imp 1498 83
imp 1492 1499
imp 1500 83
imp 1501 83
imp 1483 1502
imp 1503 83
imp 1504 83
imp 354 1505
imp 1506 83
imp 1507 83
all 1508
imp 1509 83
imp 1510 83
all 1511
imp 1512 83
imp 1513 820
imp 1514 83
imp 1515 83
imp 1474 1516
imp 1517 83
imp 1518 83
all 1519
imp 1520 83
imp 1521 83
all 1522
imp 1523 83
imp 1524 83
all 1525
imp 1526 83
imp 1527 83
all 1528
imp 1529 83
imp 1473 1530
imp 1531 83
imp 1469 1532
imp 1533 83
imp 1534 843
imp 1535 83
imp 1536 83
imp 684 1537
imp 1538 83
imp 1539 83
imp 660 1540
imp 1541 83
imp 1542 83
imp 1462 1543
imp 1544 83
imp 1545 83
all 1546
imp 1547 83
imp 1548 83
all 1549
imp 1550 83
imp 1551 83
all 1552
imp 1553 83
imp 1554 83
all 1555
imp 1556 83
imp 1557 868
imp 1558 83
imp 1559 83
imp 1425 1560
imp 1561 83
imp 1562 83
all 1563
imp 1564 83
imp 1565 83
all 1566
imp 1567 83
imp 1568 898
imp 1569 83
imp 1570 83
imp 318 1571
imp 1572 83
imp 1573 83
all 1574
imp 1575 83
imp 1576 83
all 1577
imp 1578 83
imp 1410 1579
all 1580
imp 1581 83
imp 1405 1582
imp 1583 83
imp 1584 83
imp 562 1585
imp 1586 83
imp 1587 83
all 1588
imp 1589 83
imp 1590 83
all 1591
imp 1592 83
= 382 1392
imp 1594 83
all 1595
imp 1596 83
+ 1397 106
= 20 1598
imp 1599 83
all 1600
imp 1601 83
imp 1602 83
imp 1597 1603
imp 1604 83
* 223 584
s 1606
= 154 1607
imp 1608 83
all 1609
imp 1610 83
v n20
* 0 1607
+ 1613 20
= 1612 1614
imp 1615 83
all 1616
imp 1617 83
imp 1618 83
imp 1611 1619
imp 1620 83
imp 1621 1560
imp 1622 83
imp 1623 83
all 1624
imp 1625 83
imp 1626 83
all 1627
imp 1628 83
imp 1629 898
imp 1630 83
imp 1631 83
imp 318 1632
imp 1633 83
imp 1634 83
all 1635
imp 1636 83
imp 1637 83
all 1638
imp 1639 83
imp 1410 1640
all 1641
imp 1642 83
imp 1605 1643
imp 1644 83
imp 1645 83
imp 562 1646
imp 1647 83
imp 1648 83
all 1649
imp 1650 83
imp 1651 83
all 1652
imp 1653 83
+ 476 8
+ 439 28
= 1655 1656
imp 1657 83
imp 1654 1658
imp 1659 83
imp 1660 83
imp 1593 1661
imp 1662 83
imp 1663 83
imp 1390 1664
imp 1665 83
imp 1666 83
all 1667
imp 1668 83
imp 1669 83
all 1670
imp 1671 83
imp 1672 83
all 1673
= 476 222
imp 1352 83
imp 1675 1676
imp 1677 83
= 777 439
imp 1675 83
imp 1679 1680
imp 1681 83
= 689 476
imp 1679 83
imp 1683 1684
imp 1685 83
= 222 20
= 121 8
= 106 0
+ 222 106
+ 1690 439
+ 121 476
= 1691 1692
+ 1690 777
+ 121 689
= 1694 1695
* 476 439
= 1697 1
* 689 777
= 1699 1
* 1003 689
= 1701 1
* 777 0
= 1703 1
+ 439 121
+ 1705 689
+ 222 1003
= 1706 1707
+ 1705 0
+ 222 777
= 1709 1710
= 1003 777
= 689 0
imp 1713 83
imp 1712 1714
imp 1715 83
imp 1711 1716
imp 1708 1717
imp 1704 1718
imp 1702 1719
* 631 1003
= 1721 1
+ 476 222
+ 1723 1003
+ 439 631
= 1724 1725
+ 1723 0
= 1727 1296
= 631 8
= 1003 0
imp 1730 83
imp 1729 1731
imp 1732 83
imp 1728 1733
imp 1726 1734
imp 967 1735
imp 1722 1736
all 1737
* 567 20
= 1739 1
+ 777 439
+ 1741 20
+ 476 567
= 1742 1743
+ 1741 0
= 1745 1655
= 567 8
imp 1747 975
imp 1748 83
imp 1746 1749
imp 1744 1750
imp 967 1751
imp 1740 1752
all 1753
all 1754
+ 689 476
+ 1756 20
+ 777 106
= 1757 1758
+ 1756 0
+ 777 8
= 1760 1761
imp 1762 977
imp 1759 1763
imp 967 1764
imp 972 1765
all 1766
all 1767
all 1768
+ 1003 777
+ 1770 20
= 1771 954
+ 1770 0
= 1773 957
imp 1774 977
imp 1772 1775
imp 967 1776
imp 972 1777
all 1778
all 1779
all 1780
all 1781
spec 993 1690 1343
spec 1782 121 1783
spec 1769 689 1784
spec 1755 777 1785
spec 1738 476 1786
spec 1720 439 1787
mp 1700 1788 1343
mp 1698 1789 1343
= 1706 0
+ 777 1690
+ 689 1705
= 1793 0
+ 689 121
+ 1003 0
+ 0 1003
= 1796 1797
spec 18 689 1343
spec 1798 121 1799
+ 1003 222
= 0 1801
refl 1795
law 1803
subst 1802 1795 1792 1343 1804
subst 1794 1795 1695 1800 1805
+ 106 1710
= 0 1793
+ 106 222
+ 777 1809
+ 121 439
+ 689 1811
= 1812 0
+ 777 222
+ 106 1814
+ 689 439
+ 121 1816
= 1817 122
+ 0 689
= 695 1819
spec 18 777 1343
spec 1820 222 1821
refl 1815
law 1823
subst 1818 1814 1710 1822 1824
+ 689 122
+ 121 695
= 1826 1827
+ 1003 11
+ 8 1796
= 1829 1830
all 1831
spec 37 777 1343
spec 1832 106 1833
spec 1828 222 1834
subst 1813 1815 1807 1825 1835
= 1793 695
+ 439 0
+ 0 439
= 1838 1839
spec 18 222 1343
spec 1840 106 1841
refl 1792
law 1843
subst 1837 1690 1809 1842 1844
subst 1794 1810 1807 1836 1845
subst 1808 1792 1807 1846 1844
+ 1809 777
+ 1811 0
+ 121 1838
= 1849 1850
+ 222 8
+ 1852 0
+ 222 11
= 1853 1854
all 1855
spec 26 106 1343
spec 1856 222 1857
spec 1851 777 1858
= 1706 1819
refl 1694
law 1861
subst 1860 1690 1809 1842 1862
subst 1791 1848 1807 1859 1863
subst 1791 1807 1792 1847 1864
subst 1791 1792 1695 1806 1865
mp 1696 1790 1866
+ 1705 476
= 1868 0
+ 476 129
= 1870 0
+ 777 20
+ 0 777
= 1872 1873
= 0 222
refl 121
law 1876
subst 1875 121 8 1343 1877
+ 777 0
= 1879 1873
spec 18 476 1343
spec 1880 8 1881
subst 1874 8 121 1878 1882
= 0 1872
refl 1655
law 1885
subst 1884 1655 1656 1343 1886
subst 1871 1655 1692 1883 1887
refl 1656
law 1889
subst 1871 1656 1692 1888 1890
+ 0 121
+ 1892 476
= 1893 1870
= 0 439
refl 222
law 1896
subst 1895 222 20 1343 1897
+ 107 476
= 1899 1870
= 0 121
refl 106
law 1902
subst 1901 106 0 1343 1903
+ 129 476
= 1905 0
+ 20 439
+ 0 1907
= 0 1870
+ 439 45
+ 8 106
+ 476 1911
= 1912 0
+ 439 20
+ 0 1914
+ 476 106
+ 8 1916
= 1917 11
+ 476 0
+ 0 476
= 1919 1920
spec 18 439 1343
spec 1921 20 1922
refl 1915
law 1924
subst 1918 1914 1907 1923 1925
+ 476 11
+ 8 1919
= 1927 1928
+ 777 11
+ 8 1879
= 1930 1931
all 1932
spec 37 439 1343
spec 1933 0 1934
spec 1929 20 1935
subst 1913 1915 1908 1926 1936
= 1870 1919
= 107 946
spec 18 20 1343
spec 1939 0 1940
subst 1938 28 45 1941 1890
subst 1871 1910 1908 1937 1942
subst 1909 1656 1908 1943 1890
+ 45 439
+ 1911 0
+ 8 107
= 1946 1947
spec 26 0 1343
spec 25 20 1949
spec 1948 439 1950
= 1905 1920
+ 28 439
refl 1953
law 1954
subst 1952 28 45 1941 1955
subst 1906 1945 1908 1951 1956
subst 1906 1908 1656 1944 1957
subst 1900 0 106 1904 1958
subst 1894 20 222 1898 1959
subst 1869 1656 1692 1891 1960
mp 1693 1867 1961
intro 1962
= 592 1392
imp 1964 83
all 1965
imp 1966 83
+ 1397 439
= 20 1968
imp 1969 83
all 1970
imp 1971 83
imp 1972 83
imp 1967 1973
imp 1974 83
imp 1975 1643
imp 1976 83
imp 1977 83
imp 562 1978
imp 1979 83
imp 1980 83
all 1981
imp 1982 83
imp 1983 83
all 1984
imp 1985 83
s 476
+ 1987 0
s 1406
* 1989 8
s 1990
= 1988 1991
imp 1992 83
all 1993
imp 1994 83
* 0 1991
+ 1996 476
= 20 1997
imp 1998 83
all 1999
imp 2000 83
imp 2001 83
imp 1995 2002
imp 2003 83
= 10 685
imp 2005 83
all 2006
imp 2007 83
* 223 1612
s 2009
= 154 2010
imp 2011 83
all 2012
imp 2013 83
* 0 2010
+ 2015 20
= 713 2016
imp 2017 83
all 2018
imp 2019 83
imp 2020 83
imp 2014 2021
imp 2022 83
= 154 1116
imp 2024 83
all 2025
imp 2026 83
imp 2027 378
all 2028
all 2029
* 1126 8
s 2031
= 592 2032
imp 2033 83
all 2034
imp 2035 83
* 0 2032
+ 2037 439
= 20 2038
imp 2039 83
all 2040
imp 2041 83
imp 2042 83
imp 2036 2043
imp 2044 83
imp 2045 83
imp 2030 2046
imp 2047 83
imp 2048 83
imp 354 2049
imp 2050 83
imp 2051 83
all 2052
imp 2053 83
imp 2054 83
all 2055
imp 2056 83
s 705
+ 2058 0
= 2059 689
imp 2060 83
all 2061
imp 2062 83
imp 2063 168
= 695 705
imp 2065 83
all 2066
imp 2067 83
s 1426
= 700 2069
v n31
s 2071
= 154 2072
imp 2073 83
all 2074
imp 2075 83
imp 2076 378
all 2077
all 2078
v n29
s 2080
s 2081
* 2082 8
s 2083
= 630 2084
imp 2085 83
all 2086
imp 2087 83
* 0 2084
+ 2089 222
= 20 2090
imp 2091 83
all 2092
imp 2093 83
imp 2094 83
imp 2088 2095
imp 2096 83
imp 2097 83
imp 2079 2098
imp 2099 83
imp 2100 83
imp 354 2101
imp 2102 83
imp 2103 83
all 2104
imp 2105 83
imp 2106 83
all 2107
imp 2108 83
imp 2109 820
imp 2110 83
imp 2111 83
imp 2070 2112
imp 2113 83
imp 2114 83
all 2115
imp 2116 83
imp 2117 83
all 2118
imp 2119 83
imp 2120 83
all 2121
imp 2122 83
imp 2123 83
all 2124
imp 2125 83
imp 2068 2126
imp 2127 83
imp 2064 2128
imp 2129 83
imp 2130 843
imp 2131 83
imp 2132 83
imp 684 2133
imp 2134 83
imp 2135 83
imp 660 2136
imp 2137 83
imp 2138 83
imp 2057 2139
imp 2140 83
imp 2141 83
all 2142
imp 2143 83
imp 2144 83
all 2145
imp 2146 83
imp 2147 83
all 2148
imp 2149 83
imp 2150 83
all 2151
imp 2152 83
imp 2153 868
imp 2154 83
imp 2155 83
imp 2023 2156
imp 2157 83
imp 2158 83
all 2159
imp 2160 83
imp 2161 83
all 2162
imp 2163 83
imp 2164 898
imp 2165 83
imp 2166 83
imp 318 2167
imp 2168 83
imp 2169 83
all 2170
imp 2171 83
imp 2172 83
all 2173
imp 2174 83
imp 2008 2175
all 2176
imp 2177 83
imp 2004 2178
imp 2179 83
imp 2180 83
imp 562 2181
imp 2182 83
imp 2183 83
all 2184
imp 2185 83
imp 2186 83
all 2187
imp 2188 83
= 382 1991
imp 2190 83
all 2191
imp 2192 83
+ 1996 106
= 20 2194
imp 2195 83
all 2196
imp 2197 83
imp 2198 83
imp 2193 2199
imp 2200 83
imp 2201 2178
imp 2202 83
imp 2203 83
imp 562 2204
imp 2205 83
imp 2206 83
all 2207
imp 2208 83
imp 2209 83
all 2210
imp 2211 83
= 121 0
imp 2212 2213
imp 2189 2214
= 10 1247
imp 2216 83
all 2217
imp 2218 83
= 154 1484
imp 2220 83
all 2221
imp 2222 83
imp 2223 378
all 2224
all 2225
* 2069 8
s 2227
= 592 2228
imp 2229 83
all 2230
imp 2231 83
* 0 2228
+ 2233 439
= 20 2234
imp 2235 83
all 2236
imp 2237 83
imp 2238 83
imp 2232 2239
imp 2240 83
imp 2241 83
imp 2226 2242
imp 2243 83
imp 2244 83
imp 354 2245
imp 2246 83
imp 2247 83
all 2248
imp 2249 83
imp 2250 83
all 2251
imp 2252 83
s 1435
+ 2254 0
= 2255 689
imp 2256 83
all 2257
imp 2258 83
imp 2259 168
= 695 1435
imp 2261 83
all 2262
imp 2263 83
= 700 1117
v n32
s 2266
= 154 2267
imp 2268 83
all 2269
imp 2270 83
imp 2271 378
all 2272
all 2273
s 1476
* 2275 8
s 2276
= 630 2277
imp 2278 83
all 2279
imp 2280 83
* 0 2277
+ 2282 222
= 20 2283
imp 2284 83
all 2285
imp 2286 83
imp 2287 83
imp 2281 2288
imp 2289 83
imp 2290 83
imp 2274 2291
imp 2292 83
imp 2293 83
imp 354 2294
imp 2295 83
imp 2296 83
all 2297
imp 2298 83
imp 2299 83
all 2300
imp 2301 83
imp 2302 820
imp 2303 83
imp 2304 83
imp 2265 2305
imp 2306 83
imp 2307 83
all 2308
imp 2309 83
imp 2310 83
all 2311
imp 2312 83
imp 2313 83
all 2314
imp 2315 83
imp 2316 83
all 2317
imp 2318 83
imp 2264 2319
imp 2320 83
imp 2260 2321
imp 2322 83
imp 2323 843
imp 2324 83
imp 2325 83
imp 684 2326
imp 2327 83
imp 2328 83
imp 660 2329
imp 2330 83
imp 2331 83
imp 2253 2332
imp 2333 83
imp 2334 83
all 2335
imp 2336 83
imp 2337 83
all 2338
imp 2339 83
imp 2340 83
all 2341
imp 2342 83
imp 2343 83
all 2344
imp 2345 83
imp 2346 868
imp 2347 83
imp 2348 83
imp 1425 2349
imp 2350 83
imp 2351 83
all 2352
imp 2353 83
imp 2354 83
all 2355
imp 2356 83
imp 2357 898
imp 2358 83
imp 2359 83
imp 318 2360
imp 2361 83
imp 2362 83
all 2363
imp 2364 83
imp 2365 83
all 2366
imp 2367 83
imp 2219 2368
all 2369
imp 2370 83
imp 764 2371
imp 2372 83
imp 2373 83
imp 562 2374
imp 2375 83
imp 2376 83
all 2377
imp 2378 83
imp 2379 83
all 2380
imp 2381 83
= 382 751
imp 2383 83
all 2384
imp 2385 83
+ 756 106
= 20 2387
imp 2388 83
all 2389
imp 2390 83
imp 2391 83
imp 2386 2392
imp 2393 83
imp 2394 2371
imp 2395 83
imp 2396 83
imp 562 2397
imp 2398 83
imp 2399 83
all 2400
imp 2401 83
imp 2402 83
all 2403
imp 2404 83
imp 2405 98
imp 2382 2406
all 2407
* 223 1113
s 2409
= 154 2410
imp 2411 83
all 2412
imp 2413 83
* 0 2410
+ 2415 20
= 704 2416
imp 2417 83
all 2418
imp 2419 83
imp 2420 83
imp 2414 2421
imp 2422 83
= 154 2080
imp 2424 83
all 2425
imp 2426 83
imp 2427 378
all 2428
all 2429
* 1117 8
s 2431
= 592 2432
imp 2433 83
all 2434
imp 2435 83
* 0 2432
+ 2437 439
= 20 2438
imp 2439 83
all 2440
imp 2441 83
imp 2442 83
imp 2436 2443
imp 2444 83
imp 2445 83
imp 2430 2446
imp 2447 83
imp 2448 83
imp 354 2449
imp 2450 83
imp 2451 83
all 2452
imp 2453 83
imp 2454 83
all 2455
imp 2456 83
+ 1127 0
= 2458 689
imp 2459 83
all 2460
imp 2461 83
imp 2462 168
= 695 1126
imp 2464 83
all 2465
imp 2466 83
= 700 1485
v n33
s 2469
= 154 2470
imp 2471 83
all 2472
imp 2473 83
imp 2474 378
all 2475
all 2476
s 2072
* 2478 8
s 2479
= 630 2480
imp 2481 83
all 2482
imp 2483 83
* 0 2480
+ 2485 222
= 20 2486
imp 2487 83
all 2488
imp 2489 83
imp 2490 83
imp 2484 2491
imp 2492 83
imp 2493 83
imp 2477 2494
imp 2495 83
imp 2496 83
imp 354 2497
imp 2498 83
imp 2499 83
all 2500
imp 2501 83
imp 2502 83
all 2503
imp 2504 83
imp 2505 820
imp 2506 83
imp 2507 83
imp 2468 2508
imp 2509 83
imp 2510 83
all 2511
imp 2512 83
imp 2513 83
all 2514
imp 2515 83
imp 2516 83
all 2517
imp 2518 83
imp 2519 83
all 2520
imp 2521 83
imp 2467 2522
imp 2523 83
imp 2463 2524
imp 2525 83
imp 2526 843
imp 2527 83
imp 2528 83
imp 684 2529
imp 2530 83
imp 2531 83
imp 660 2532
imp 2533 83
imp 2534 83
imp 2457 2535
imp 2536 83
imp 2537 83
all 2538
imp 2539 83
imp 2540 83
all 2541
imp 2542 83
imp 2543 83
all 2544
imp 2545 83
imp 2546 83
all 2547
imp 2548 83
imp 2549 868
imp 2550 83
imp 2551 83
imp 2423 2552
imp 2553 83
imp 2554 83
all 2555
imp 2556 83
imp 2557 83
all 2558
imp 2559 83
imp 2560 898
imp 2561 83
imp 2562 83
imp 318 2563
imp 2564 83
imp 2565 83
all 2566
imp 2567 83
imp 2568 83
all 2569
imp 2570 83
imp 566 2571
all 2572
imp 2573 83
imp 533 2574
imp 2575 83
imp 2576 83
imp 562 2577
imp 2578 83
imp 2579 83
all 2580
imp 2581 83
imp 2582 83
all 2583
imp 2584 83
imp 498 2574
imp 2586 83
imp 2587 83
imp 562 2588
imp 2589 83
imp 2590 83
all 2591
imp 2592 83
imp 2593 83
all 2594
imp 2595 83
imp 2596 98
imp 2585 2597
all 2598
all 2599
* 223 704
s 2601
= 154 2602
imp 2603 83
all 2604
imp 2605 83
* 0 2602
+ 2607 20
= 1434 2608
imp 2609 83
all 2610
imp 2611 83
imp 2612 83
imp 2606 2613
imp 2614 83
imp 2615 871
imp 2616 83
imp 2617 83
all 2618
imp 2619 83
imp 2620 83
all 2621
imp 2622 83
imp 2623 898
imp 2624 83
imp 2625 83
imp 318 2626
imp 2627 83
imp 2628 83
all 2629
imp 2630 83
imp 2631 83
all 2632
imp 2633 83
imp 566 2634
all 2635
imp 2636 83
imp 533 2637
imp 2638 83
imp 2639 83
imp 562 2640
imp 2641 83
imp 2642 83
all 2643
imp 2644 83
imp 2645 83
all 2646
imp 2647 83
imp 498 2637
imp 2649 83
imp 2650 83
imp 562 2651
imp 2652 83
imp 2653 83
all 2654
imp 2655 83
imp 2656 83
all 2657
imp 2658 83
imp 2659 98
imp 2648 2660
all 2661
all 2662
all 2663
= 1125 576
imp 2665 83
all 2666
imp 2667 83
imp 2668 83
imp 573 2669
imp 2670 83
imp 2671 871
imp 2672 83
imp 2673 83
all 2674
imp 2675 83
imp 2676 83
all 2677
imp 2678 83
imp 2679 898
imp 2680 83
imp 2681 83
imp 318 2682
imp 2683 83
imp 2684 83
all 2685
imp 2686 83
imp 2687 83
all 2688
imp 2689 83
imp 566 2690
all 2691
imp 2692 83
imp 533 2693
imp 2694 83
imp 2695 83
imp 562 2696
imp 2697 83
imp 2698 83
all 2699
imp 2700 83
imp 2701 83
all 2702
imp 2703 83
imp 498 2693
imp 2705 83
imp 2706 83
imp 562 2707
imp 2708 83
imp 2709 83
all 2710
imp 2711 83
imp 2712 83
all 2713
imp 2714 83
imp 2715 98
imp 2704 2716
all 2717
all 2718
all 2719
all 2720
mp 942 1343 1343
spec 941 567 2722
spec 2721 631 2723
spec 2664 1003 2724
spec 2600 1003 2725
spec 2408 106 2726
spec 2215 0 2727
mp 1986 2728 1343
mp 1654 2729 1343
mp 1689 1963 2730
intro 2731
= 1988 1392
imp 2733 83
all 2734
imp 2735 83
+ 1397 476
= 20 2737
imp 2738 83
all 2739
imp 2740 83
imp 2741 83
imp 2736 2742
imp 2743 83
imp 2744 1582
imp 2745 83
imp 2746 83
imp 562 2747
imp 2748 83
imp 2749 83
all 2750
imp 2751 83
imp 2752 83
all 2753
imp 2754 83
s 777
+ 2756 0
= 2757 1991
imp 2758 83
all 2759
imp 2760 83
+ 1996 777
= 20 2762
imp 2763 83
all 2764
imp 2765 83
imp 2766 83
imp 2761 2767
imp 2768 83
imp 2423 2156
imp 2770 83
imp 2771 83
all 2772
imp 2773 83
imp 2774 83
all 2775
imp 2776 83
imp 2777 898
imp 2778 83
imp 2779 83
imp 318 2780
imp 2781 83
imp 2782 83
all 2783
imp 2784 83
imp 2785 83
all 2786
imp 2787 83
imp 2008 2788
all 2789
imp 2790 83
imp 2769 2791
imp 2792 83
imp 2793 83
imp 562 2794
imp 2795 83
imp 2796 83
all 2797
imp 2798 83
imp 2799 83
all 2800
imp 2801 83
imp 2201 2791
imp 2803 83
imp 2804 83
imp 562 2805
imp 2806 83
imp 2807 83
all 2808
imp 2809 83
imp 2810 83
all 2811
imp 2812 83
= 222 0
imp 2813 2814
imp 2802 2815
imp 2615 2349
imp 2817 83
imp 2818 83
all 2819
imp 2820 83
imp 2821 83
all 2822
imp 2823 83
imp 2824 898
imp 2825 83
imp 2826 83
imp 318 2827
imp 2828 83
imp 2829 83
all 2830
imp 2831 83
imp 2832 83
all 2833
imp 2834 83
imp 2219 2835
all 2836
imp 2837 83
imp 764 2838
imp 2839 83
imp 2840 83
imp 562 2841
imp 2842 83
imp 2843 83
all 2844
imp 2845 83
imp 2846 83
all 2847
imp 2848 83
imp 2394 2838
imp 2850 83
imp 2851 83
imp 562 2852
imp 2853 83
imp 2854 83
all 2855
imp 2856 83
imp 2857 83
all 2858
imp 2859 83
imp 2860 98
imp 2849 2861
all 2862
* 223 1434
s 2864
= 154 2865
imp 2866 83
all 2867
imp 2868 83
* 0 2865
+ 2870 20
= 1125 2871
imp 2872 83
all 2873
imp 2874 83
imp 2875 83
imp 2869 2876
imp 2877 83
imp 2878 2552
imp 2879 83
imp 2880 83
all 2881
imp 2882 83
imp 2883 83
all 2884
imp 2885 83
imp 2886 898
imp 2887 83
imp 2888 83
imp 318 2889
imp 2890 83
imp 2891 83
all 2892
imp 2893 83
imp 2894 83
all 2895
imp 2896 83
imp 566 2897
all 2898
imp 2899 83
imp 533 2900
imp 2901 83
imp 2902 83
imp 562 2903
imp 2904 83
imp 2905 83
all 2906
imp 2907 83
imp 2908 83
all 2909
imp 2910 83
imp 498 2900
imp 2912 83
imp 2913 83
imp 562 2914
imp 2915 83
imp 2916 83
all 2917
imp 2918 83
imp 2919 83
all 2920
imp 2921 83
imp 2922 98
imp 2911 2923
all 2924
all 2925
* 223 1125
s 2927
= 154 2928
imp 2929 83
all 2930
imp 2931 83
* 0 2928
+ 2933 20
= 1426 2934
imp 2935 83
all 2936
imp 2937 83
imp 2938 83
imp 2932 2939
imp 2940 83
imp 2941 871
imp 2942 83
imp 2943 83
all 2944
imp 2945 83
imp 2946 83
all 2947
imp 2948 83
imp 2949 898
imp 2950 83
imp 2951 83
imp 318 2952
imp 2953 83
imp 2954 83
all 2955
imp 2956 83
imp 2957 83
all 2958
imp 2959 83
imp 566 2960
all 2961
imp 2962 83
imp 533 2963
imp 2964 83
imp 2965 83
imp 562 2966
imp 2967 83
imp 2968 83
all 2969
imp 2970 83
imp 2971 83
all 2972
imp 2973 83
imp 498 2963
imp 2975 83
imp 2976 83
imp 562 2977
imp 2978 83
imp 2979 83
all 2980
imp 2981 83
imp 2982 83
all 2983
imp 2984 83
imp 2985 98
imp 2974 2986
all 2987
all 2988
all 2989
= 1116 576
imp 2991 83
all 2992
imp 2993 83
imp 2994 83
imp 573 2995
imp 2996 83
imp 2997 871
imp 2998 83
imp 2999 83
all 3000
imp 3001 83
imp 3002 83
all 3003
imp 3004 83
imp 3005 898
imp 3006 83
imp 3007 83
imp 318 3008
imp 3009 83
imp 3010 83
all 3011
imp 3012 83
imp 3013 83
all 3014
imp 3015 83
imp 566 3016
all 3017
imp 3018 83
imp 533 3019
imp 3020 83
imp 3021 83
imp 562 3022
imp 3023 83
imp 3024 83
all 3025
imp 3026 83
imp 3027 83
all 3028
imp 3029 83
imp 498 3019
imp 3031 83
imp 3032 83
imp 562 3033
imp 3034 83
imp 3035 83
all 3036
imp 3037 83
imp 3038 83
all 3039
imp 3040 83
imp 3041 98
imp 3030 3042
all 3043
all 3044
all 3045
all 3046
spec 941 1406 2722
spec 3047 574 3048
spec 2990 1003 3049
spec 2926 1003 3050
spec 2863 121 3051
spec 2816 8 3052
mp 2755 3053 1343
mp 1593 3054 1343
mp 1688 2732 3055
intro 3056
= 2757 1365
imp 3058 83
all 3059
imp 3060 83
+ 1370 777
= 20 3062
imp 3063 83
all 3064
imp 3065 83
imp 3066 83
imp 3061 3067
imp 3068 83
imp 3069 83
imp 1362 3070
imp 3071 83
imp 3072 83
imp 354 3073
imp 3074 83
imp 3075 83
all 3076
imp 3077 83
imp 3078 83
all 3079
imp 3080 83
s 1247
= 154 3082
imp 3083 83
all 3084
imp 3085 83
imp 3086 378
all 3087
all 3088
s 689
+ 3090 0
s 1989
* 3092 8
s 3093
= 3091 3094
imp 3095 83
all 3096
imp 3097 83
* 0 3094
+ 3099 689
= 20 3100
imp 3101 83
all 3102
imp 3103 83
imp 3104 83
imp 3098 3105
imp 3106 83
imp 3107 83
imp 3089 3108
imp 3109 83
imp 3110 83
imp 354 3111
imp 3112 83
imp 3113 83
all 3114
imp 3115 83
imp 3116 83
all 3117
imp 3118 83
= 382 3094
imp 3120 83
all 3121
imp 3122 83
+ 3099 106
= 20 3124
imp 3125 83
all 3126
imp 3127 83
imp 3128 83
imp 3123 3129
imp 3130 83
imp 3131 83
imp 3089 3132
imp 3133 83
imp 3134 83
imp 354 3135
imp 3136 83
imp 3137 83
all 3138
imp 3139 83
imp 3140 83
all 3141
imp 3142 83
= 439 0
imp 3143 3144
imp 3119 3145
= 154 594
imp 3147 83
all 3148
imp 3149 83
imp 3150 378
all 3151
all 3152
* 687 8
s 3154
= 221 3155
imp 3156 83
all 3157
imp 3158 83
* 0 3155
+ 3160 121
= 20 3161
imp 3162 83
all 3163
imp 3164 83
imp 3165 83
imp 3159 3166
imp 3167 83
imp 3168 83
imp 3153 3169
imp 3170 83
imp 3171 83
imp 354 3172
imp 3173 83
imp 3174 83
all 3175
imp 3176 83
imp 3177 83
all 3178
imp 3179 83
= 382 3155
imp 3181 83
all 3182
imp 3183 83
+ 3160 106
= 20 3185
imp 3186 83
all 3187
imp 3188 83
imp 3189 83
imp 3184 3190
imp 3191 83
imp 3192 83
imp 3153 3193
imp 3194 83
imp 3195 83
imp 354 3196
imp 3197 83
imp 3198 83
all 3199
imp 3200 83
imp 3201 83
all 3202
imp 3203 83
imp 3204 98
imp 3180 3205
all 3206
spec 549 1004 1343
spec 3207 222 3208
spec 3146 20 3209
mp 3081 3210 1343
mp 1390 3211 1343
mp 1687 3057 3212
intro 3213
mp 1657 1343 1343
intro 3215
intro 3216
mp 1659 1343 3217
intro 3218
dne 3219
mp 1657 3214 3220
intro 3221
mp 1654 1343 1343
intro 3223
intro 3224
mp 1659 1343 3225
intro 3226
dne 3227
mp 1654 3222 3228
intro 3229
mp 1660 1343 1343
intro 3231
intro 3232
mp 1662 1343 3233
intro 3234
dne 3235
mp 1660 3230 3236
intro 3237
mp 1593 1343 1343
intro 3239
intro 3240
mp 1662 1343 3241
intro 3242
dne 3243
mp 1593 3238 3244
intro 3245
mp 1663 1343 1343
intro 3247
intro 3248
mp 1665 1343 3249
intro 3250
dne 3251
mp 1663 3246 3252
intro 3253
mp 1390 1343 1343
intro 3255
intro 3256
mp 1665 1343 3257
intro 3258
dne 3259
mp 1390 3254 3260
intro 3261
mp 1666 3262 1343
mp 1686 1343 3263
intro 3264
gen 3265
mp 1668 1343 3266
intro 3267
dne 3268
mp 1682 1343 3269
intro 3270
gen 3271
mp 1671 1343 3272
intro 3273
dne 3274
mp 1678 1343 3275
intro 3276
gen 3277
mp 1674 1343 3278
intro 3279
dne 3280
intro 3281
mp 1298 1343 1343
intro 3283
intro 3284
mp 1300 1343 3285
intro 3286
dne 3287
mp 1298 3282 3288
intro 3289
mp 1295 1343 1343
intro 3291
intro 3292
mp 1300 1343 3293
intro 3294
dne 3295
mp 1295 3290 3296
intro 3297
mp 1301 1343 1343
intro 3299
intro 3300
mp 1303 1343 3301
intro 3302
dne 3303
mp 1301 3298 3304
intro 3305
mp 1234 1343 1343
intro 3307
intro 3308
mp 1303 1343 3309
intro 3310
dne 3311
mp 1234 3306 3312
intro 3313
mp 1304 1343 1343
intro 3315
intro 3316
mp 1306 1343 3317
intro 3318
dne 3319
mp 1304 3314 3320
intro 3321
mp 1032 1343 1343
intro 3323
intro 3324
mp 1306 1343 3325
intro 3326
dne 3327
mp 1032 3322 3328
intro 3329
mp 1307 3330 1343
mp 1355 1343 3331
intro 3332
gen 3333
mp 1309 1343 3334
intro 3335
dne 3336
mp 1351 1343 3337
intro 3338
gen 3339
mp 1312 1343 3340
intro 3341
dne 3342
mp 1347 1343 3343
intro 3344
gen 3345
mp 1315 1343 3346
intro 3347
dne 3348
intro 3349
mp 1339 1343 1343
intro 3351
intro 3352
mp 1341 1343 3353
intro 3354
dne 3355
mp 1339 3350 3356
intro 3357
mp 967 1343 1343
intro 3359
intro 3360
mp 1341 1343 3361
intro 3362
dne 3363
mp 967 3358 3364
intro 3365
mp 1342 3366 1343
intro 3367
mp 1316 1343 1343
intro 3369
intro 3370
mp 1318 1343 3371
intro 3372
dne 3373
mp 1316 3368 3374
intro 3375
mp 972 1343 1343
intro 3377
intro 3378
mp 1318 1343 3379
intro 3380
dne 3381
mp 972 3376 3382
intro 3383
mp 1319 3384 1343
intro 3385
intro 3386
gen 3387
gen 3388
gen 3389
gen 3390
gen 3391
gen 3392
gen 3393
gen 3394
gen 3395
intro 3396
intro 3397
+ 106 121
+ 20 222
= 3399 3400
* 121 106
= 3402 1
= 70 1
+ 106 20
= 122 3405
imp 1689 83
imp 1344 3407
imp 3408 83
imp 3406 3409
imp 3404 3410
imp 3403 3411
* 222 121
= 3413 1
= 222 8
imp 2213 83
imp 3415 3416
imp 3417 83
imp 958 3418
imp 967 3419
imp 3414 3420
all 3421
* 439 20
= 3423 1
= 1838 21
= 439 8
imp 3426 975
imp 3427 83
imp 3425 3428
imp 967 3429
imp 3424 3430
all 3431
all 3432
spec 983 106 1343
spec 3433 20 3434
spec 3422 8 3435
spec 3412 0 3436
mp 972 3437 1343
mp 967 3438 1343
mp 944 3439 1343
intro 3440
+ 121 222
+ 106 439
= 3442 3443
= 1838 953
imp 3445 3406
imp 3444 3446
+ 222 439
= 3448 1692
= 1919 1296
imp 3450 958
imp 3449 3451
all 3452
= 1914 1710
= 1879 21
= 1838 1852
imp 3455 3456
imp 3454 3457
all 3458
all 3459
+ 476 20
+ 439 106
= 3461 3462
imp 944 3450
imp 3463 3464
all 3465
all 3466
all 3467
= 1872 954
= 1879 957
imp 944 3470
imp 3469 3471
all 3472
all 3473
all 3474
all 3475
spec 965 106 1343
spec 3476 20 3477
spec 3468 222 3478
spec 3460 121 3479
spec 3453 8 3480
spec 3447 0 3481
mp 3401 3482 1343
mp 958 3483 1343
mp 944 3441 3484
intro 3485
+ 222 121
= 1838 3487
= 3442 1839
imp 3488 3489
+ 8 439
= 3491 1920
imp 3450 3492
all 3493
= 945 1873
imp 3455 3495
all 3496
all 3497
spec 951 222 1343
spec 3498 121 3499
spec 3494 106 3500
spec 3490 20 3501
mp 955 3502 1343
mp 3401 3486 3503
intro 3504
intro 3505
intro 3506
intro 3507
gen 3508
gen 3509
gen 3510
gen 3511
gen 3512
gen 3513
mp 994 3398 3514
intro 3515
= 106 1
imp 3517 83
imp 662 83
= 957 0
= 45 20
= 0 106
refl 20
law 3523
subst 3522 20 1 1343 3524
spec 6 8 1343
subst 3521 1 20 3525 3526
subst 3520 21 8 3527 1343
= 121 122
= 0 8
refl 0
law 3531
subst 3530 0 1 1343 3532
+ 121 1
= 0 3534
+ 106 1
spec 3 106 1343
refl 3536
law 3538
subst 3535 3536 106 3537 3539
subst 3529 1 0 3533 3540
subst 2213 107 8 3528 3541
mp 973 1343 3542
subst 1689 1 0 3533 1343
mp 974 3543 3544
intro 3545
intro 3546
= 64 1
spec 970 0 1343
spec 969 8 3549
mp 3548 3550 1343
mp 3519 3551 1343
intro 3552
* 8 20
= 3554 0
spec 66 0 1343
spec 65 8 3556
subst 3555 59 1 1343 3557
mp 3548 3553 3558
mp 168 3547 3559
intro 3560
* 20 106
= 3562 1
* 106 0
= 3564 1
imp 169 3517
imp 3565 3566
spec 970 20 1343
spec 3567 106 3568
mp 3563 3569 1343
mp 3518 3570 1343
intro 3571
* 106 121
= 3573 0
* 0 106
= 3564 3575
spec 66 20 1343
spec 3576 106 3577
subst 3574 672 1 1343 3578
mp 3563 3572 3579
mp 661 3561 3580
mp 977 1343 3581
intro 3582
= 946 1
spec 200 0 1343
spec 199 106 3585
mp 3584 3586 1343
mp 3517 1343 3587
intro 3588
dne 3589
intro 3590
+ 8 121
= 3592 0
= 45 1
= 5 1
= 0 20
refl 8
law 3597
subst 3596 8 1 1343 3598
spec 3 1 1343
subst 3595 1 8 3599 3600
subst 3594 1 20 3525 3601
subst 3520 21 1 3602 1343
spec 18 0 1343
spec 17 106 3604
subst 3593 107 1 3603 3605
mp 3584 3591 3606
intro 3607
mp 661 3608 3580
mp 977 1343 3609
intro 3610
mp 3519 3583 3611
intro 3612
dne 3613
mp 977 1343 3614
intro 3615
= 21 1
= 107 1
imp 3618 168
spec 200 20 1343
spec 3619 8 3620
mp 3617 3621 1343
mp 662 1343 3622
intro 3623
dne 3624
intro 3625
= 3405 0
= 16 1
subst 1901 106 1 1343 1903
subst 3595 1 0 3533 3600
subst 3628 1 106 3629 3630
= 0 957
refl 107
law 3633
subst 3632 107 21 1343 3634
subst 3627 107 1 3631 3635
mp 3617 3626 3636
intro 3637
mp 168 3638 3559
mp 977 1343 3639
intro 3640
subst 2213 1 8 3599 1343
mp 973 1343 3642
= 16 8
spec 6 0 1343
subst 3644 1 106 3629 3645
subst 3627 107 0 3646 3635
= 106 107
= 0 3536
+ 20 1
spec 3 20 1343
refl 3650
law 3652
subst 3649 3650 20 3651 3653
subst 3648 1 8 3599 3654
subst 1689 21 0 3647 3655
mp 974 3643 3656
intro 3657
mp 977 1343 3658
intro 3659
mp 3519 3641 3660
intro 3661
dne 3662
mp 977 1343 3663
intro 3664
mp 3518 3616 3665
intro 3666
dne 3667
intro 3668
intro 3669
intro 3670
gen 3671
gen 3672
gen 3673
gen 3674
mp 984 3516 3675
intro 3676
spec 175 0 1343
mp 169 3678 1343
* 1 170
= 202 3680
* 106 170
= 3682 3680
imp 3683 3517
* 121 170
= 3685 203
imp 3686 1688
all 3687
spec 211 20 1343
spec 3688 1 3689
spec 3684 0 3690
mp 3681 3691 1343
intro 3692
* 106 9
= 3694 0
= 672 0
* 1 9
= 0 3697
spec 52 170 1343
refl 3680
law 3700
subst 3698 3680 1 3699 3701
subst 3696 1 3680 3702 1343
= 3694 3564
subst 3596 8 170 1343 3598
refl 202
law 3706
subst 3704 170 8 3705 3707
subst 3695 69 3680 3703 3708
mp 3681 3693 3709
mp 661 1343 3710
intro 3711
gen 3712
mp 173 3679 3713
intro 3714
dne 3715
intro 3716
intro 3717
gen 3718
gen 3719
mp 971 3677 3720
intro 3721
+ 956 3405
+ 957 3405
= 3723 3724
+ 1296 0
+ 953 0
= 3726 3727
= 1296 953
imp 3728 3729
+ 3461 0
= 3731 11
= 3461 8
imp 3732 3733
all 3734
spec 43 956 1343
spec 3735 957 3736
spec 3730 3405 3737
mp 3725 3738 1343
intro 3739
+ 1296 954
= 3741 0
+ 953 107
+ 3462 957
= 3744 0
+ 954 21
+ 3487 3405
= 3747 0
+ 20 3399
+ 8 3749
+ 953 954
= 0 3751
= 3751 0
+ 20 106
+ 3592 3754
+ 3400 3399
= 3756 0
+ 121 3754
+ 8 3758
+ 222 3399
+ 20 3760
= 3761 28
= 3760 0
+ 20 954
+ 106 3487
= 3765 107
+ 0 222
= 956 3767
spec 18 121 1343
spec 3768 106 3769
refl 3764
law 3771
subst 3766 954 3399 3770 3772
+ 222 107
+ 106 956
= 3774 3775
+ 439 11
+ 8 1838
= 3777 3778
all 3779
spec 37 121 1343
spec 3780 20 3781
spec 3776 106 3782
subst 3763 3764 3749 3773 3783
refl 3759
law 3785
subst 3762 3758 3749 3784 3786
+ 3400 0
+ 20 956
= 3788 3789
+ 129 0
+ 106 11
= 3791 3792
all 3793
spec 26 8 1343
spec 3794 121 3795
spec 3790 3754 3796
subst 3757 3759 3750 3787 3797
+ 3592 3405
+ 3400 954
= 3800 3788
= 122 1892
spec 18 106 1343
spec 3802 20 3803
refl 3799
law 3805
subst 3801 3405 3754 3804 3806
+ 0 954
= 3751 3808
spec 3768 8 3769
refl 3724
law 3811
subst 3809 957 3592 3810 3812
subst 3753 3799 3755 3807 3813
subst 3753 3755 3750 3798 3814
subst 3752 3724 3750 3815 3812
+ 3399 945
+ 3442 3754
= 3818 0
+ 20 121
+ 8 3820
+ 106 3821
+ 20 1809
+ 121 3823
= 3824 0
+ 106 3820
+ 8 3826
+ 121 1809
+ 20 3828
= 3829 28
+ 121 107
+ 106 122
= 3831 3832
+ 8 956
= 1854 3834
all 3835
spec 37 106 1343
spec 3836 20 3837
spec 3833 121 3838
refl 3827
law 3840
subst 3830 3826 3749 3839 3841
+ 121 28
+ 20 122
= 3843 3844
spec 3836 8 3837
spec 3845 3820 3846
subst 3825 3827 3750 3842 3847
+ 121 945
+ 106 3849
+ 222 3754
+ 121 3851
= 3852 122
= 3851 0
+ 8 127
+ 20 1690
= 3856 28
spec 3768 20 3769
refl 3855
law 3859
subst 3857 127 3820 3858 3860
= 1297 3789
spec 3780 8 3781
spec 3862 20 3863
subst 3854 3855 3821 3861 3864
refl 3850
law 3866
subst 3853 3849 3821 3865 3867
+ 3442 0
+ 121 956
= 3869 3870
spec 1856 121 1857
spec 3871 945 3872
subst 3819 3850 3822 3868 3873
subst 3819 3822 3750 3848 3874
+ 3399 21
+ 3442 3405
= 3877 3869
spec 1939 8 1940
refl 3876
law 3880
subst 3878 21 945 3879 3881
+ 0 3405
= 3747 3883
refl 3746
law 3885
subst 3884 954 3399 3770 3886
subst 3748 3876 3817 3882 3887
subst 3748 3817 3750 3875 3888
subst 3748 3750 3724 3816 3889
+ 0 957
= 3891 3747
= 0 3462
refl 953
law 3894
subst 3893 953 954 1343 3895
+ 3487 0
= 3897 3747
subst 3898 21 107 3635 3886
subst 3892 954 953 3896 3899
subst 3745 3746 3724 3890 3900
+ 0 3823
= 0 3744
+ 3400 946
+ 3443 3592
= 3905 0
+ 0 1809
+ 20 3907
= 3792 1947
+ 121 11
+ 8 122
= 3910 3911
all 3912
spec 37 20 1343
spec 3913 0 3914
spec 3909 1809 3915
+ 222 946
+ 20 3917
+ 439 3592
+ 106 3919
= 3920 107
= 3919 0
+ 0 1690
+ 8 1705
= 3924 11
refl 3923
law 3926
subst 3925 1690 1809 1842 3927
all 1929
spec 37 222 1343
spec 3929 0 3930
spec 3779 106 3931
subst 3922 3923 3907 3928 3932
refl 3918
law 3934
subst 3921 3917 3907 3933 3935
+ 3443 0
+ 106 1838
= 3937 3938
+ 957 0
= 3940 3910
all 3941
spec 26 20 1343
spec 3942 222 3943
spec 3939 946 3944
subst 3906 3918 3908 3936 3945
subst 3906 3908 3902 3916 3946
+ 3400 107
+ 3443 957
= 3949 3937
spec 3802 0 3803
refl 3948
law 3952
subst 3950 107 946 3951 3953
= 3744 3891
spec 1840 20 1841
refl 3743
law 3957
subst 3955 953 3400 3956 3958
subst 3745 3948 3904 3954 3959
subst 3745 3904 3902 3947 3960
subst 3903 3743 3902 3961 3958
+ 3767 3754
+ 3491 3399
= 3964 0
+ 0 3851
+ 439 3399
+ 8 3967
= 3968 11
= 3967 0
+ 106 1705
= 3971 107
refl 3856
law 3973
subst 3972 1690 1809 1842 3974
+ 439 107
= 3976 3938
spec 3929 20 3930
spec 3977 106 3978
subst 3970 3856 3823 3975 3979
refl 3966
law 3981
subst 3969 3851 3823 3980 3982
+ 3491 0
= 3984 3778
spec 25 222 1949
spec 3985 3754 3986
subst 3965 3966 3902 3983 3987
+ 3767 3405
+ 3491 954
= 3990 3984
refl 3989
law 3992
subst 3991 3405 3754 3804 3993
= 3741 3808
spec 1840 0 1841
refl 3723
law 3997
subst 3995 956 3767 3996 3998
subst 3742 3989 3963 3994 3999
subst 3742 3963 3902 3988 4000
subst 3742 3902 3743 3962 4001
subst 3742 3743 3724 3901 4002
mp 3725 3740 4003
intro 4004
intro 4005
gen 4006
gen 4007
gen 4008
gen 4009
gen 4010
gen 4011
mp 966 3722 4012
intro 4013
= 3754 0
subst 3627 107 946 3951 3635
= 0 3405
refl 21
law 4018
subst 4017 21 945 3879 4019
subst 4015 21 946 4016 4020
intro 4021
gen 4022
gen 4023
gen 4024
gen 4025
mp 952 4014 4026
intro 4027
intro 1343
mp 943 4028 4029
intro 4030
= 154 1987
imp 4032 83
all 4033
imp 4034 83
imp 4035 378
all 4036
all 4037
s 223
* 4039 8
s 4040
= 221 4041
imp 4042 83
all 4043
imp 4044 83
* 0 4041
+ 4046 121
= 20 4047
imp 4048 83
all 4049
imp 4050 83
imp 4051 83
imp 4045 4052
imp 4053 83
imp 4054 83
imp 4038 4055
imp 4056 83
imp 4057 83
imp 354 4058
imp 4059 83
imp 4060 83
all 4061
imp 4062 83
imp 4063 83
all 4064
imp 4065 83
= 382 4041
imp 4067 83
all 4068
imp 4069 83
+ 4046 106
= 20 4071
imp 4072 83
all 4073
imp 4074 83
imp 4075 83
imp 4070 4076
imp 4077 83
imp 4078 83
imp 4038 4079
imp 4080 83
imp 4081 83
imp 354 4082
imp 4083 83
imp 4084 83
all 4085
imp 4086 83
imp 4087 83
all 4088
imp 4089 83
imp 4090 98
imp 4066 4091
all 4092
all 4093
imp 549 4094
all 4095
= 221 341
imp 4097 83
all 4098
imp 4099 83
+ 346 121
= 20 4101
imp 4102 83
all 4103
imp 4104 83
imp 4105 83
imp 4100 4106
imp 4107 83
imp 4108 83
imp 381 4109
imp 4110 83
imp 4111 83
imp 354 4112
imp 4113 83
imp 4114 83
all 4115
imp 4116 83
imp 4117 83
all 4118
imp 4119 83
imp 406 98
imp 4120 4121
all 4122
all 4123
ind 549
spec 408 0 1343
mp 406 4126 1343
subst 3530 0 54 4127 3532
spec 408 8 1343
mp 4120 4129 1343
subst 974 54 0 4128 4130
intro 4131
intro 4132
gen 4133
gen 4134
mp 4124 4125 4135
= 20 248
imp 4137 83
imp 811 4138
imp 4139 83
imp 4140 83
all 4141
= 154 2756
imp 4143 83
all 4144
imp 4145 83
imp 4146 378
all 4147
all 4148
s 440
* 4150 8
s 4151
= 382 4152
imp 4153 83
all 4154
imp 4155 83
* 0 4152
+ 4157 106
= 20 4158
imp 4159 83
all 4160
imp 4161 83
imp 4162 83
imp 4156 4163
imp 4164 83
imp 4165 83
imp 4149 4166
imp 4167 83
imp 4168 83
imp 354 4169
imp 4170 83
imp 4171 83
all 4172
imp 4173 83
imp 4174 83
all 4175
imp 4176 83
= 154 689
imp 4178 83
all 4179
imp 4180 83
imp 4181 378
all 4182
all 4183
* 1987 8
s 4185
= 382 4186
imp 4187 83
all 4188
imp 4189 83
* 0 4186
+ 4191 106
= 20 4192
imp 4193 83
all 4194
imp 4195 83
imp 4196 83
imp 4190 4197
imp 4198 83
imp 4199 83
imp 4184 4200
imp 4201 83
imp 4202 83
imp 354 4203
imp 4204 83
imp 4205 83
all 4206
imp 4207 83
imp 4208 83
all 4209
imp 4210 83
= 8 231
imp 4212 83
imp 4211 4213
imp 4214 83
imp 4215 83
all 4216
imp 4217 83
imp 4177 4218
spec 520 20 1343
spec 4219 8 4220
mp 4066 4221 1343
= 20 231
imp 4223 83
imp 4211 4224
imp 4225 83
imp 4226 83
all 4227
= 221 4152
imp 4229 83
all 4230
imp 4231 83
+ 4157 121
= 20 4233
imp 4234 83
all 4235
imp 4236 83
imp 4237 83
imp 4232 4238
imp 4239 83
imp 4240 83
imp 4149 4241
imp 4242 83
imp 4243 83
imp 354 4244
imp 4245 83
imp 4246 83
all 4247
imp 4248 83
imp 4249 83
all 4250
imp 4251 83
= 154 3090
imp 4253 83
all 4254
imp 4255 83
imp 4256 378
all 4257
all 4258
s 1987
* 4260 8
s 4261
= 382 4262
imp 4263 83
all 4264
imp 4265 83
* 0 4262
+ 4267 106
= 20 4268
imp 4269 83
all 4270
imp 4271 83
imp 4272 83
imp 4266 4273
imp 4274 83
imp 4275 83
imp 4259 4276
imp 4277 83
imp 4278 83
imp 354 4279
imp 4280 83
imp 4281 83
all 4282
imp 4283 83
imp 4284 83
all 4285
imp 4286 83
= 154 1003
imp 4288 83
all 4289
imp 4290 83
imp 4291 378
all 4292
all 4293
* 2756 8
s 4295
= 382 4296
imp 4297 83
all 4298
imp 4299 83
* 0 4296
+ 4301 106
= 20 4302
imp 4303 83
all 4304
imp 4305 83
imp 4306 83
imp 4300 4307
imp 4308 83
imp 4309 83
imp 4294 4310
imp 4311 83
imp 4312 83
imp 354 4313
imp 4314 83
imp 4315 83
all 4316
imp 4317 83
imp 4318 83
all 4319
imp 4320 83
* 223 0
= 8 4322
imp 4323 83
imp 4321 4324
imp 4325 83
imp 4326 83
all 4327
imp 4328 83
imp 4287 4329
spec 520 106 1343
spec 4330 8 4331
mp 4252 4332 1343
= 106 20
* 223 20
= 4335 0
mp 4223 1343 1343
intro 4337
intro 4338
mp 4225 1343 4339
intro 4340
dne 4341
subst 3522 20 231 4342 3524
= 4335 4322
= 221 4186
imp 4345 83
all 4346
imp 4347 83
+ 4191 121
= 20 4349
imp 4350 83
all 4351
imp 4352 83
imp 4353 83
imp 4348 4354
imp 4355 83
imp 4356 83
imp 4184 4357
imp 4358 83
imp 4359 83
imp 354 4360
imp 4361 83
imp 4362 83
all 4363
imp 4364 83
imp 4365 83
all 4366
imp 4367 83
= 630 4296
imp 4369 83
all 4370
imp 4371 83
+ 4301 222
= 20 4373
imp 4374 83
all 4375
imp 4376 83
imp 4377 83
imp 4372 4378
imp 4379 83
imp 4380 83
imp 4294 4381
imp 4382 83
imp 4383 83
imp 354 4384
imp 4385 83
imp 4386 83
all 4387
imp 4388 83
imp 4389 83
all 4390
imp 4391 83
imp 4321 974
imp 4392 4393
= 154 631
imp 4395 83
all 4396
imp 4397 83
imp 4398 378
all 4399
all 4400
* 3090 8
s 4402
= 221 4403
imp 4404 83
all 4405
imp 4406 83
* 0 4403
+ 4408 121
= 20 4409
imp 4410 83
all 4411
imp 4412 83
imp 4413 83
imp 4407 4414
imp 4415 83
imp 4416 83
imp 4401 4417
imp 4418 83
imp 4419 83
imp 354 4420
imp 4421 83
imp 4422 83
all 4423
imp 4424 83
imp 4425 83
all 4426
imp 4427 83
= 382 4403
imp 4429 83
all 4430
imp 4431 83
+ 4408 106
= 20 4433
imp 4434 83
all 4435
imp 4436 83
imp 4437 83
imp 4432 4438
imp 4439 83
imp 4440 83
imp 4401 4441
imp 4442 83
imp 4443 83
imp 354 4444
imp 4445 83
imp 4446 83
all 4447
imp 4448 83
imp 4449 83
all 4450
imp 4451 83
imp 4452 98
imp 4428 4453
all 4454
spec 4455 8 1343
spec 4394 0 4456
= 106 228
imp 4458 83
imp 4368 4459
mp 4368 1343 1343
intro 4461
intro 4462
mp 4460 1343 4463
intro 4464
dne 4465
mp 4368 4457 4466
mp 4211 1343 1343
intro 4468
intro 4469
mp 4225 1343 4470
intro 4471
dne 4472
mp 4211 4467 4473
refl 228
law 4475
subst 4344 8 0 4474 4476
subst 4336 231 20 4343 4477
mp 4458 1343 1343
intro 4479
intro 4480
mp 4460 1343 4481
intro 4482
dne 4483
subst 2213 228 20 4478 4484
mp 4334 1343 4485
intro 4486
gen 4487
mp 4228 4333 4488
intro 4489
dne 4490
mp 40 1343 4491
intro 4492
gen 4493
mp 4142 4222 4494
intro 4495
dne 4496
intro 4497
intro 4498
gen 4499
gen 4500
intro 4501
gen 4502
mp 4096 4136 4503
mp 550 4031 4504
intro 4505
imp 4142 83
= 106 231
imp 4508 83
imp 4211 4509
imp 4510 83
imp 4511 83
all 4512
imp 4513 83
s 4335
= 10 4515
imp 4516 83
all 4517
imp 4518 83
* 0 4515
+ 4520 8
= 106 4521
imp 4522 83
all 4523
imp 4524 83
imp 4525 83
imp 4519 4526
imp 4527 83
imp 4528 83
all 4529
= 222 282
imp 4531 83
all 4532
imp 4533 83
imp 4534 83
imp 280 4535
imp 4536 83
imp 4537 83
all 4538
imp 4539 83
all 4540
spec 437 8 1343
spec 4541 0 4542
spec 435 106 4543
= 121 4322
imp 4545 83
imp 4321 4546
imp 4547 83
imp 4548 83
all 4549
imp 4550 83
spec 4549 0 1343
= 121 347
imp 4553 83
all 4554
imp 4555 83
imp 4556 83
imp 345 4557
imp 4558 83
= 439 282
imp 4560 83
all 4561
imp 4562 83
imp 4563 83
imp 280 4564
imp 4565 83
= 439 370
imp 4567 83
all 4568
imp 4569 83
imp 4570 83
imp 368 4571
imp 4572 83
imp 4566 4573
imp 781 4574
all 4575
all 4576
= 154 786
imp 4578 83
all 4579
imp 4580 83
+ 791 20
= 121 4582
imp 4583 83
all 4584
imp 4585 83
imp 4586 83
imp 4581 4587
imp 4588 83
imp 4589 83
imp 4577 4590
imp 4591 83
imp 4592 83
imp 4559 4593
imp 4594 83
imp 4595 83
all 4596
imp 4597 83
spec 4209 20 1343
* 54 20
s 4600
= 339 4601
imp 4602 83
all 4603
imp 4604 83
* 0 4601
+ 4606 54
= 106 4607
imp 4608 83
all 4609
imp 4610 83
imp 4611 83
imp 4605 4612
imp 4613 83
* 153 121
s 4615
= 10 4616
imp 4617 83
all 4618
imp 4619 83
* 0 4616
+ 4621 8
= 222 4622
imp 4623 83
all 4624
imp 4625 83
imp 4626 83
imp 4620 4627
imp 4628 83
* 362 121
s 4630
= 361 4631
imp 4632 83
all 4633
imp 4634 83
* 0 4631
+ 4636 359
= 222 4637
imp 4638 83
all 4639
imp 4640 83
imp 4641 83
imp 4635 4642
imp 4643 83
imp 4629 4644
imp 480 4645
all 4646
all 4647
imp 4648 4529
imp 4649 83
imp 4650 83
imp 4614 4651
imp 4652 83
spec 4596 8 1343
mp 4614 1343 1343
= 382 2756
imp 4656 83
all 4657
imp 4658 83
* 243 222
s 4660
= 10 4661
imp 4662 83
all 4663
imp 4664 83
* 0 4661
+ 4666 8
= 439 4667
imp 4668 83
all 4669
imp 4670 83
imp 4671 83
imp 4665 4672
imp 4673 83
* 243 8
s 4675
+ 4676 0
* 882 222
s 4678
= 4677 4679
imp 4680 83
all 4681
imp 4682 83
* 0 4679
+ 4684 4675
= 439 4685
imp 4686 83
all 4687
imp 4688 83
imp 4689 83
imp 4683 4690
imp 4691 83
imp 4674 4692
imp 4659 4693
* 153 439
s 4695
= 10 4696
imp 4697 83
all 4698
imp 4699 83
* 0 4696
+ 4701 8
= 476 4702
imp 4703 83
all 4704
imp 4705 83
imp 4706 83
imp 4700 4707
imp 4708 83
* 362 439
s 4710
= 361 4711
imp 4712 83
all 4713
imp 4714 83
* 0 4711
+ 4716 359
= 476 4717
imp 4718 83
all 4719
imp 4720 83
imp 4721 83
imp 4715 4722
imp 4723 83
imp 4709 4724
imp 4256 4725
all 4726
spec 4727 8 1343
spec 4694 0 4728
= 1919 1987
imp 4730 83
all 4731
imp 4732 83
= 382 777
imp 4734 83
all 4735
imp 4736 83
= 1879 8
imp 4738 83
all 4739
imp 4740 83
= 382 8
imp 4742 83
all 4743
imp 4744 83
imp 4741 4745
imp 4737 4746
= 221 20
imp 4748 83
all 4749
imp 4750 83
= 221 8
imp 4752 83
all 4753
imp 4754 83
imp 102 4755
imp 4751 4756
all 4757
spec 119 9 1343
spec 4758 439 4759
spec 4747 440 4760
mp 480 4761 1343
spec 96 439 1343
mp 4733 4762 4763
mp 4035 4729 4764
mp 4629 4765 1343
intro 4766
intro 4767
gen 4768
gen 4769
mp 4648 1343 4770
mp 4528 4771 1343
intro 4772
mp 4650 4655 4773
intro 4774
mp 4653 4654 4775
intro 4776
mp 4598 4599 4777
intro 4778
mp 4211 1343 4779
+ 485 0
* 4039 20
s 4782
= 4781 4783
imp 4784 83
all 4785
imp 4786 83
* 0 4783
+ 4788 484
= 106 4789
imp 4790 83
all 4791
imp 4792 83
imp 4793 83
imp 4787 4794
imp 4795 83
= 221 4783
imp 4797 83
all 4798
imp 4799 83
+ 4788 121
= 106 4801
imp 4802 83
all 4803
imp 4804 83
imp 4805 83
imp 4800 4806
imp 4807 83
* 4150 106
s 4809
= 630 4810
imp 4811 83
all 4812
imp 4813 83
* 0 4810
+ 4815 222
= 121 4816
imp 4817 83
all 4818
imp 4819 83
imp 4820 83
imp 4814 4821
imp 4822 83
= 10 4810
imp 4824 83
all 4825
imp 4826 83
+ 4815 8
= 121 4828
imp 4829 83
all 4830
imp 4831 83
imp 4832 83
imp 4827 4833
imp 4834 83
imp 4835 2213
imp 4823 4836
* 4260 121
s 4838
= 154 4839
imp 4840 83
all 4841
imp 4842 83
* 0 4839
+ 4844 20
= 222 4845
imp 4846 83
all 4847
imp 4848 83
imp 4849 83
imp 4843 4850
imp 4851 83
= 10 4839
imp 4853 83
all 4854
imp 4855 83
+ 4844 8
= 222 4857
imp 4858 83
all 4859
imp 4860 83
imp 4861 83
imp 4856 4862
imp 4863 83
imp 4864 98
imp 4852 4865
all 4866
= 154 4661
imp 4868 83
all 4869
imp 4870 83
+ 4666 20
= 439 4872
imp 4873 83
all 4874
imp 4875 83
imp 4876 83
imp 4871 4877
imp 4878 83
imp 4674 98
imp 4879 4880
all 4881
all 4882
= 476 311
imp 4884 83
all 4885
imp 4886 83
imp 4887 83
imp 309 4888
imp 4889 83
= 476 323
imp 4891 83
all 4892
imp 4893 83
imp 4894 83
imp 322 4895
imp 4896 83
imp 4897 98
imp 4890 4898
all 4899
all 4900
all 4901
spec 336 20 1343
spec 4902 8 4903
spec 4883 220 4904
spec 4867 106 4905
spec 4837 231 4906
mp 4808 4907 1343
= 630 223
imp 4909 83
all 4910
imp 4911 83
= 592 440
imp 4913 83
all 4914
imp 4915 83
* 440 106
s 4917
= 10 4918
imp 4919 83
all 4920
imp 4921 83
* 0 4918
+ 4923 8
= 121 4924
imp 4925 83
all 4926
imp 4927 83
imp 4928 83
imp 4922 4929
imp 4930 83
+ 786 0
= 4932 4810
imp 4933 83
all 4934
imp 4935 83
+ 4815 785
= 121 4937
imp 4938 83
all 4939
imp 4940 83
imp 4941 83
imp 4936 4942
imp 4943 83
imp 4931 4944
imp 4916 4945
imp 4035 4645
all 4947
spec 4948 121 1343
spec 4946 0 4949
spec 86 220 1343
mp 4912 4950 4951
mp 4528 4952 1343
mp 4796 4908 4953
mp 4508 4780 4954
intro 4955
mp 4511 4552 4956
intro 4957
mp 4551 1343 4958
intro 4959
gen 4960
mp 4530 4544 4961
intro 4962
dne 4963
intro 4964
mp 463 1343 1343
intro 4966
intro 4967
mp 465 1343 4968
intro 4969
dne 4970
mp 463 4965 4971
intro 4972
mp 447 1343 1343
intro 4974
intro 4975
mp 465 1343 4976
intro 4977
dne 4978
mp 447 4973 4979
intro 4980
mp 466 1343 1343
intro 4982
intro 4983
mp 468 1343 4984
intro 4985
dne 4986
mp 466 4981 4987
intro 4988
mp 354 1343 1343
intro 4990
intro 4991
mp 468 1343 4992
intro 4993
dne 4994
mp 354 4989 4995
intro 4996
mp 469 4997 1343
mp 4514 1343 4998
intro 4999
gen 5000
mp 471 1343 5001
intro 5002
dne 5003
mp 4507 1343 5004
intro 5005
gen 5006
mp 474 1343 5007
intro 5008
dne 5009
intro 5010
gen 5011
gen 5012
mp 521 4506 5013
intro 5014
imp 298 83
all 5016
* 305 0
+ 5018 8
= 5019 20
imp 5020 83
all 5021
imp 5022 83
imp 5023 83
imp 322 5024
imp 5025 83
imp 5026 83
all 5027
imp 5028 83
* 170 8
spec 426 5030 1343
spec 5029 20 5031
imp 330 83
all 5033
imp 5034 83
spec 5033 0 1343
= 5019 222
imp 5037 83
all 5038
imp 5039 83
imp 5040 83
imp 322 5041
imp 5042 83
imp 5043 330
* 153 222
s 5045
= 10 5046
imp 5047 83
all 5048
imp 5049 83
* 5046 0
+ 5051 8
= 5052 439
imp 5053 83
all 5054
imp 5055 83
imp 5056 83
imp 5050 5057
imp 5058 83
* 0 5046
+ 5060 8
= 439 5061
imp 5062 83
all 5063
imp 5064 83
imp 5065 83
imp 5050 5066
imp 5067 83
imp 5059 5068
all 5069
= 291 476
imp 5071 83
all 5072
imp 5073 83
imp 5074 83
imp 280 5075
imp 5076 83
= 476 282
imp 5078 83
all 5079
imp 5080 83
imp 5081 83
imp 280 5082
imp 5083 83
imp 5077 5084
all 5085
all 5086
spec 431 106 1343
spec 5087 20 5088
spec 5070 8 5089
spec 5044 0 5090
mp 298 5091 1343
mp 289 5036 5092
intro 5093
mp 5035 1343 5094
intro 5095
gen 5096
mp 5017 5032 5097
intro 5098
dne 5099
gen 5100
gen 5101
gen 5102
mp 438 5015 5103
intro 5104
mp 280 1343 1343
intro 5106
intro 5107
mp 297 1343 5108
intro 5109
dne 5110
mp 280 1343 5111
mp 295 1343 1343
intro 5113
intro 5114
mp 297 1343 5115
intro 5116
dne 5117
spec 313 0 1343
* 305 8
+ 5120 20
= 5121 45
= 5018 310
spec 66 276 1343
spec 5123 0 5124
refl 291
law 5126
subst 5122 290 281 5125 5127
= 0 5121
subst 5129 291 121 1343 5127
subst 2814 291 282 5128 5130
mp 283 5119 5131
intro 5132
mp 315 1343 5133
intro 5134
gen 5135
mp 294 5118 5136
intro 5137
dne 5138
mp 286 5112 5139
intro 5140
intro 5141
gen 5142
gen 5143
gen 5144
gen 5145
mp 432 5105 5146
intro 5147
= 261 153
imp 5149 83
all 5150
imp 5151 83
imp 5152 83
imp 260 5153
imp 5154 83
imp 5155 83
all 5156
imp 5157 83
imp 425 5158
all 5159
= 10 153
imp 5161 83
all 5162
imp 5163 83
+ 511 8
= 5165 1
imp 5166 83
all 5167
imp 5168 83
imp 5169 83
imp 5164 5170
imp 5171 83
imp 5172 83
all 5173
imp 5174 83
ind 425
+ 58 1
= 5177 1
imp 5178 83
all 5179
imp 5180 83
imp 5181 83
imp 414 5182
imp 5183 83
spec 5173 1 1343
spec 414 0 1343
mp 414 1343 5186
* 170 1
+ 5188 1
= 5189 1
spec 5179 1 1343
* 9 1
+ 5192 1
= 5193 0
mul0 170
law 5195
add0 5188
law 5197
subst 5194 5188 1 5196 5198
mp 5190 5191 5199
intro 5200
mp 5181 5187 5201
intro 5202
mp 5184 5185 5203
intro 5204
mp 5175 5176 5205
= 10 220
imp 5207 83
all 5208
imp 5209 83
+ 231 8
= 5211 243
imp 5212 83
all 5213
imp 5214 83
imp 5215 83
imp 5210 5216
imp 5217 83
imp 5218 83
all 5219
imp 5220 83
mp 419 1343 1343
intro 5222
intro 5223
mp 421 1343 5224
intro 5225
dne 5226
= 10 223
imp 5228 83
all 5229
imp 5230 83
+ 4322 8
= 5232 220
imp 5233 83
all 5234
imp 5235 83
imp 5236 83
imp 5231 5237
imp 5238 83
imp 5239 83
all 5240
imp 5241 83
= 9 243
imp 5243 83
+ 362 0
= 5245 220
imp 5246 83
all 5247
imp 5248 83
+ 231 153
= 5250 243
imp 5251 83
all 5252
imp 5253 83
imp 5254 83
imp 5249 5255
imp 5256 83
spec 5240 9 1343
= 154 220
imp 5259 83
all 5260
imp 5261 83
= 153 0
imp 5263 83
+ 882 0
= 5265 8
imp 5266 83
all 5267
imp 5268 83
imp 5264 5269
imp 4745 5270
spec 192 9 1343
spec 5271 243 5272
mp 5262 5273 1343
mp 5244 5274 1343
mp 5249 1343 5275
+ 248 9
= 5277 153
spec 5252 0 1343
+ 228 153
= 5280 0
s 261
+ 228 20
s 5283
= 5284 170
refl 5282
law 5286
subst 5285 261 20 1343 5287
addS 248 8
law 5289
subst 5281 5282 153 5288 5290
mp 5278 5279 5291
intro 5292
mp 5254 5276 5293
intro 5294
mp 5257 5258 5295
intro 5296
mp 5242 1343 5297
intro 5298
= 410 220
imp 5300 83
all 5301
imp 5302 83
+ 231 1
= 5304 243
imp 5305 83
all 5306
imp 5307 83
imp 5308 83
imp 5303 5309
imp 5310 83
spec 5240 1 1343
spec 414 106 1343
mp 5303 1343 5313
* 243 170
+ 5315 1
= 5316 153
spec 5306 170 1343
* 220 9
+ 5319 1
= 5320 0
+ 248 243
+ 228 220
= 5323 0
+ 64 0
+ 64 153
= 5325 5326
= 0 220
= 0 153
refl 9
law 5330
subst 5329 9 243 1343 5331
refl 243
law 5333
subst 5328 243 9 5332 5334
+ 58 9
refl 5336
law 5337
subst 5327 9 243 5335 5338
subst 5324 5277 153 5291 5339
mulS 243 0
law 5341
add0 5315
law 5343
subst 5321 5315 5322 5342 5344
subst 5321 5322 153 5340 5345
mp 5317 5318 5346
intro 5347
mp 5308 5314 5348
intro 5349
mp 5311 5312 5350
intro 5351
mp 5242 1343 5352
intro 5353
mp 5244 5299 5354
intro 5355
dne 5356
mp 5242 1343 5357
intro 5358
gen 5359
mp 418 5227 5360
intro 5361
dne 5362
intro 5363
mp 260 1343 1343
intro 5365
intro 5366
mp 421 1343 5367
intro 5368
dne 5369
mp 260 5364 5370
mp 5221 1343 5371
intro 5372
gen 5373
mp 424 1343 5374
intro 5375
dne 5376
intro 5377
gen 5378
mp 5160 5206 5379
gen 5380
mp 427 5148 5381
intro 5382
imp 91 414
spec 160 1 1343
spec 5384 0 5385
spec 91 0 1343
mp 91 5386 5387
gen 5388
mp 415 5383 5389
intro 5390
= 8 54
= 20 54
= 221 4601
imp 5394 83
all 5395
imp 5396 83
+ 4606 121
= 106 5398
imp 5399 83
all 5400
imp 5401 83
imp 5402 83
imp 5397 5403
imp 5404 83
= 10 4601
imp 5406 83
all 5407
imp 5408 83
+ 4606 8
= 106 5410
imp 5411 83
all 5412
imp 5413 83
imp 5414 83
imp 5409 5415
imp 5416 83
imp 5417 1689
imp 5405 5418
* 54 106
s 5420
= 154 5421
imp 5422 83
all 5423
imp 5424 83
* 0 5421
+ 5426 20
= 121 5427
imp 5428 83
all 5429
imp 5430 83
imp 5431 83
imp 5425 5432
imp 5433 83
= 10 5421
imp 5435 83
all 5436
imp 5437 83
+ 5426 8
= 121 5439
imp 5440 83
all 5441
imp 5442 83
imp 5443 83
imp 5438 5444
imp 5445 83
imp 5446 98
imp 5434 5447
all 5448
= 439 311
imp 5450 83
all 5451
imp 5452 83
imp 5453 83
imp 309 5454
imp 5455 83
= 439 323
imp 5457 83
all 5458
imp 5459 83
imp 5460 83
imp 322 5461
imp 5462 83
imp 5463 98
imp 5456 5464
all 5465
all 5466
all 5467
spec 336 8 1343
spec 5468 0 5469
spec 334 1 5470
spec 5449 20 5471
spec 5419 54 5472
mp 394 5473 1343
mp 354 5474 1343
intro 5475
mp 394 1343 1343
intro 5477
intro 5478
mp 396 1343 5479
intro 5480
dne 5481
mp 394 5476 5482
intro 5483
mp 381 1343 1343
intro 5485
intro 5486
mp 396 1343 5487
intro 5488
dne 5489
mp 381 5484 5490
intro 5491
mp 397 1343 1343
intro 5493
intro 5494
mp 399 1343 5495
intro 5496
dne 5497
mp 397 5492 5498
intro 5499
mp 399 1343 4992
intro 5501
dne 5502
mp 354 5500 5503
intro 5504
mp 400 5505 1343
mp 5393 1343 5506
intro 5507
gen 5508
mp 402 1343 5509
intro 5510
dne 5511
mp 5392 1343 5512
intro 5513
gen 5514
mp 405 1343 5515
intro 5516
dne 5517
intro 5518
gen 5519
mp 409 5391 5520
intro 5521
+ 5018 20
= 5523 222
imp 5524 83
all 5525
imp 5526 83
imp 5527 83
imp 309 5528
imp 5529 83
* 220 222
s 5531
= 382 5532
imp 5533 83
all 5534
imp 5535 83
* 5532 0
+ 5537 106
= 5538 439
imp 5539 83
all 5540
imp 5541 83
imp 5542 83
imp 5536 5543
imp 5544 83
= 10 5532
imp 5546 83
all 5547
imp 5548 83
+ 5537 8
= 5550 439
imp 5551 83
all 5552
imp 5553 83
imp 5554 83
imp 5549 5555
imp 5556 83
imp 5557 974
imp 5545 5558
* 223 439
s 5560
= 154 5561
imp 5562 83
all 5563
imp 5564 83
* 5561 0
+ 5566 20
= 5567 476
imp 5568 83
all 5569
imp 5570 83
imp 5571 83
imp 5565 5572
imp 5573 83
= 10 5561
imp 5575 83
all 5576
imp 5577 83
+ 5566 8
= 5579 476
imp 5580 83
all 5581
imp 5582 83
imp 5583 83
imp 5578 5584
imp 5585 83
imp 5586 98
imp 5574 5587
all 5588
= 249 777
imp 5590 83
all 5591
imp 5592 83
imp 5593 83
imp 247 5594
imp 5595 83
= 261 777
imp 5597 83
all 5598
imp 5599 83
imp 5600 83
imp 260 5601
imp 5602 83
imp 5603 98
imp 5596 5604
all 5605
all 5606
spec 273 121 1343
spec 5607 275 5608
spec 5589 8 5609
spec 5559 0 5610
* 0 5532
+ 5612 8
= 439 5613
imp 5614 83
all 5615
imp 5616 83
imp 5617 83
imp 5549 5618
imp 5619 83
imp 5620 5557
* 4696 0
+ 5622 8
= 5623 476
imp 5624 83
all 5625
imp 5626 83
imp 5627 83
imp 4700 5628
imp 5629 83
imp 4709 5630
all 5631
= 777 282
imp 5633 83
all 5634
imp 5635 83
imp 5636 83
imp 280 5637
imp 5638 83
= 291 777
imp 5640 83
all 5641
imp 5642 83
imp 5643 83
imp 280 5644
imp 5645 83
imp 5639 5646
all 5647
all 5648
spec 302 121 1343
spec 5649 106 5650
spec 5632 20 5651
spec 5621 8 5652
mp 318 5653 1343
mp 5530 5611 5654
spec 5621 0 5652
mp 330 5656 1343
mp 5043 5655 5657
intro 5658
intro 5659
gen 5660
gen 5661
gen 5662
gen 5663
gen 5664
mp 337 5522 5665
intro 5666
mp 288 1343 5108
intro 5668
dne 5669
mp 280 1343 5670
mp 286 1343 1343
intro 5672
intro 5673
mp 288 1343 5674
intro 5675
dne 5676
spec 5525 0 1343
= 5121 0
subst 1875 121 282 1343 1877
subst 5679 282 121 5680 5128
mp 292 5678 5681
intro 5682
mp 5527 1343 5683
intro 5684
gen 5685
mp 285 5677 5686
intro 5687
dne 5688
mp 295 5671 5689
intro 5690
intro 5691
gen 5692
gen 5693
gen 5694
gen 5695
mp 303 5667 5696
intro 5697
imp 233 83
all 5699
= 229 5283
= 1892 946
= 121 106
imp 5702 5703
= 3767 16
imp 5705 3415
all 5706
spec 49 106 1343
spec 5707 20 5708
spec 5704 228 5709
+ 4335 121
= 5711 0
+ 4322 106
+ 4335 106
= 5713 5714
= 11 106
imp 5716 83
all 5717
imp 5718 83
imp 5719 974
imp 115 5720
spec 196 8 1343
spec 5721 0 5722
= 382 223
imp 5724 83
all 5725
imp 5726 83
= 221 440
imp 5728 83
all 5729
imp 5730 83
+ 484 106
= 5732 439
+ 4322 121
= 5734 439
imp 5735 181
imp 5733 5736
imp 5731 5737
= 630 1987
imp 5739 83
all 5740
imp 5741 83
+ 785 121
= 5743 476
* 440 0
+ 5745 222
= 5746 476
imp 5747 181
imp 5744 5748
imp 5742 5749
all 5750
= 592 2756
imp 5752 83
all 5753
imp 5754 83
+ 4185 222
= 5756 777
* 1987 0
+ 5758 20
= 5759 777
imp 5760 181
imp 5757 5761
imp 5755 5762
all 5763
all 5764
= 221 3090
imp 5766 83
all 5767
imp 5768 83
+ 4295 106
= 5770 689
* 2756 0
+ 5772 20
= 5773 689
imp 5774 181
imp 5771 5775
imp 5769 5776
all 5777
all 5778
all 5779
= 229 1003
= 232 1003
imp 5782 181
imp 5781 5783
imp 227 5784
all 5785
all 5786
all 5787
all 5788
spec 241 222 1343
spec 5789 121 5790
spec 5780 20 5791
spec 5765 106 5792
spec 5751 0 5793
spec 5738 8 5794
mp 5727 5795 1343
mp 233 5796 1343
mp 230 5797 1343
mp 102 5723 5798
= 630 440
imp 5800 83
all 5801
imp 5802 83
= 5711 439
= 5713 439
imp 5805 5719
imp 5804 5806
imp 5803 5807
= 592 1987
imp 5809 83
all 5810
imp 5811 83
+ 785 222
= 5813 476
+ 5745 121
= 5815 476
imp 5816 181
imp 5814 5817
imp 5812 5818
all 5819
= 1988 2756
imp 5821 83
all 5822
imp 5823 83
+ 4185 439
= 5825 777
imp 5826 5761
imp 5824 5827
all 5828
all 5829
spec 5780 106 5791
spec 5830 20 5831
spec 5820 8 5832
spec 5808 0 5833
mp 227 5834 1343
mp 230 5835 1343
mp 233 5836 1343
mp 181 5799 5837
subst 3596 8 0 5838 3598
subst 3530 0 8 5839 3532
refl 5283
law 5841
subst 5715 8 0 5840 5842
= 0 5732
refl 232
law 5845
subst 5844 232 222 1343 5846
subst 3144 232 5283 5843 5847
subst 5712 222 5283 5848 1343
mp 5701 5710 5849
mp 4334 1343 5850
intro 5851
gen 5852
mp 5700 1343 5853
intro 5854
dne 5855
mp 40 1343 5856
intro 5857
gen 5858
mp 252 1343 5859
intro 5860
dne 5861
intro 5862
mp 265 1343 1343
intro 5864
intro 5865
mp 267 1343 5866
intro 5867
dne 5868
mp 265 5863 5869
intro 5870
mp 267 1343 5367
intro 5872
dne 5873
mp 260 5871 5874
intro 5875
mp 268 5876 1343
intro 5877
mp 253 1343 1343
intro 5879
intro 5880
mp 255 1343 5881
intro 5882
dne 5883
mp 253 5878 5884
intro 5885
mp 247 1343 1343
intro 5887
intro 5888
mp 255 1343 5889
intro 5890
dne 5891
mp 247 5886 5892
intro 5893
mp 256 5894 1343
intro 5895
intro 5896
gen 5897
gen 5898
gen 5899
gen 5900
mp 274 5698 5901
intro 5902
s 5711
+ 5904 0
= 5905 5711
imp 5906 83
all 5907
imp 5908 83
spec 166 229 1343
+ 5732 0
= 5911 5711
imp 5912 83
all 5913
imp 5914 83
= 5905 5732
imp 5916 83
all 5917
imp 5918 83
+ 4917 222
s 5920
+ 5921 0
* 440 20
+ 5923 121
= 5922 5924
imp 5925 83
all 5926
imp 5927 83
+ 5924 0
= 5929 8
imp 5930 83
all 5931
imp 5932 83
= 5922 8
imp 5934 83
all 5935
imp 5936 83
imp 5933 5937
imp 5928 5938
* 1987 121
+ 5940 439
s 5941
+ 5942 0
= 5943 20
imp 5944 83
all 5945
imp 5946 83
= 5943 8
imp 5948 83
all 5949
imp 5950 83
imp 102 5951
imp 5947 5952
all 5953
s 229
spec 119 5955 1343
spec 5954 232 5956
spec 5939 229 5957
+ 4335 223
+ 5959 0
= 5960 5732
imp 5961 83
all 5962
imp 5963 83
= 5905 5959
imp 5965 83
all 5966
imp 5967 83
+ 4917 440
= 5922 5969
imp 5970 83
all 5971
imp 5972 83
+ 5969 0
= 5974 8
imp 5975 83
all 5976
imp 5977 83
imp 5978 5937
imp 5973 5979
spec 5954 5323 5956
spec 5980 232 5981
+ 4335 220
+ 5983 0
= 5984 5959
imp 5985 83
all 5986
imp 5987 83
= 5905 5983
imp 5989 83
all 5990
imp 5991 83
+ 4917 223
= 5922 5993
imp 5994 83
all 5995
imp 5996 83
+ 5993 0
= 5998 8
imp 5999 83
all 6000
imp 6001 83
imp 6002 5937
imp 5997 6003
+ 228 243
spec 5954 6005 5956
spec 6004 5323 6006
= 5955 6005
= 5904 0
imp 6009 5937
spec 104 5955 1343
spec 6010 6005 6011
= 0 5983
addS 228 106
law 6014
refl 6005
law 6016
subst 6013 6005 5955 6015 6017
mp 6008 6012 6018
mp 5992 6007 6019
+ 4335 0
= 6021 4335
imp 6022 83
all 6023
imp 6024 83
+ 4917 0
= 6026 4917
imp 6027 83
all 6028
imp 6029 83
= 630 8
imp 6031 83
all 6032
imp 6033 83
+ 4917 8
= 5998 6035
imp 6036 83
all 6037
imp 6038 83
imp 6034 6039
imp 6030 6040
+ 5940 0
= 6042 5940
imp 6043 83
all 6044
imp 6045 83
+ 5940 20
+ 6047 0
+ 5940 8
= 6048 6049
imp 6050 83
all 6051
imp 6052 83
imp 102 6053
imp 6046 6054
all 6055
* 2756 222
+ 6057 0
= 6058 106
imp 6059 83
all 6060
imp 6061 83
+ 6057 20
+ 6063 0
= 6064 129
imp 6065 83
all 6066
imp 6067 83
imp 102 6068
imp 6062 6069
all 6070
all 6071
spec 138 228 1343
spec 6072 228 6073
spec 6056 243 6074
spec 6041 220 6075
spec 86 228 1343
mp 6025 6076 6077
mp 227 6078 1343
mp 5988 6020 6079
mp 5968 5982 6080
+ 484 0
= 6082 5732
imp 6083 83
all 6084
imp 6085 83
= 5960 484
imp 6087 83
all 6088
imp 6089 83
= 5974 5923
imp 6091 83
all 6092
imp 6093 83
+ 5923 0
= 6095 8
imp 6096 83
all 6097
imp 6098 83
imp 6099 5978
imp 6094 6100
+ 5940 1987
+ 6102 0
= 6103 20
imp 6104 83
all 6105
imp 6106 83
= 6103 8
imp 6108 83
all 6109
imp 6110 83
imp 102 6111
imp 6107 6112
all 6113
spec 119 5323 1343
spec 6114 231 6115
spec 6101 232 6116
* 223 153
+ 6118 0
= 6119 484
imp 6120 83
all 6121
imp 6122 83
= 5960 6118
imp 6124 83
all 6125
imp 6126 83
* 440 243
= 5974 6128
imp 6129 83
all 6130
imp 6131 83
+ 6128 0
= 6133 8
imp 6134 83
all 6135
imp 6136 83
imp 6137 5978
imp 6132 6138
spec 6114 5319 6115
spec 6139 231 6140
= 5323 5319
= 5959 0
imp 6143 5978
spec 104 5323 1343
spec 6144 5319 6145
= 0 6118
mulS 220 8
law 6148
refl 5319
law 6150
subst 6147 5319 5323 6149 6151
mp 6142 6146 6152
mp 6127 6141 6153
= 6133 785
imp 6155 83
all 6156
imp 6157 83
imp 4745 6158
imp 4916 6159
= 1988 1987
imp 6161 83
all 6162
imp 6163 83
* 1987 20
+ 6165 0
= 6166 4185
imp 6167 83
all 6168
imp 6169 83
imp 102 6170
imp 6164 6171
all 6172
= 2757 106
imp 6174 83
all 6175
imp 6176 83
* 2756 20
+ 6178 0
= 6179 142
imp 6180 83
all 6181
imp 6182 83
imp 102 6183
imp 6177 6184
all 6185
all 6186
spec 151 220 1343
spec 6187 220 6188
spec 6173 9 6189
spec 6160 0 6190
mp 4912 6191 4951
mp 189 6192 1343
mp 6123 6154 6193
mp 6090 6117 6194
= 232 232
spec 6084 20 1343
mp 6196 6197 5846
intro 6198
mp 6086 6195 6199
mp 5964 6081 6200
mp 5919 5958 6201
= 232 229
= 5732 0
imp 6204 5933
spec 104 232 1343
spec 6205 229 6206
= 0 5711
refl 229
law 6209
subst 6208 229 222 1343 6210
subst 6204 222 229 6211 1343
mp 6203 6207 6212
mp 5915 6202 6213
mp 5909 5910 6214
intro 6215
imp 181 83
spec 218 0 1343
spec 217 8 6218
mp 6217 6219 1343
mp 189 6216 6220
intro 6221
dne 6222
intro 6223
intro 6224
intro 6225
gen 6226
gen 6227
gen 6228
gen 6229
gen 6230
gen 6231
mp 242 5903 6232
intro 6233
imp 3530 83
spec 192 0 1343
spec 191 8 6236
imp 115 83
imp 6238 5719
spec 183 8 1343
spec 6239 0 6240
mp 177 6241 1343
mp 181 6237 6242
imp 974 115
spec 104 8 1343
spec 6244 0 6245
subst 3530 0 8 1343 3532
mp 98 6246 6247
mp 102 1343 6248
intro 6249
mp 6235 6243 6250
intro 6251
gen 6252
gen 6253
mp 219 6234 6254
intro 6255
imp 111 83
= 203 202
= 28 106
imp 6259 83
all 6260
imp 6261 83
= 107 121
imp 6263 83
all 6264
imp 6265 83
= 202 3682
= 20 106
imp 6267 6268
imp 6266 6269
= 122 20
imp 6271 83
all 6272
imp 6273 83
= 3682 203
imp 6275 973
imp 6274 6276
all 6277
spec 208 8 1343
spec 6278 20 6279
spec 6270 0 6280
= 122 8
imp 6282 83
all 6283
imp 6284 83
imp 6285 83
= 11 121
imp 6287 83
all 6288
imp 6289 83
imp 6286 6290
spec 183 20 1343
spec 6291 8 6292
mp 6257 6293 1343
mp 6262 6281 6294
= 0 3694
subst 6296 202 203 1343 3707
mp 6258 6295 6297
subst 3596 8 20 6298 3598
mp 40 1343 6299
intro 6300
= 3682 202
imp 6302 4334
imp 126 6303
= 956 20
imp 6305 83
all 6306
imp 6307 83
imp 6308 3687
all 6309
spec 208 20 1343
spec 6310 8 6311
spec 6304 0 6312
mp 111 6313 1343
mp 204 6314 1343
mp 40 1343 6315
intro 6316
mp 6257 6301 6317
intro 6318
dne 6319
intro 6320
gen 6321
gen 6322
gen 6323
mp 212 6256 6324
intro 6325
* 0 9
= 6327 1
add0 106
law 6329
subst 3535 3536 106 6330 3539
subst 3529 1 0 3533 6331
subst 2213 107 20 1343 6332
intro 6333
= 5325 1
+ 3554 0
= 6336 1
imp 6337 168
spec 200 64 1343
spec 6338 0 6339
+ 3554 8
= 6341 0
* 8 153
= 0 6343
mulS 0 8
law 6345
refl 6327
law 6347
subst 6344 6327 5325 6346 6348
subst 6342 6327 1 1343 6349
mp 6335 6340 6350
mp 168 6334 6351
intro 6352
+ 3694 6327
+ 3694 1
= 6354 6355
+ 0 6343
= 6357 2
= 6343 1
imp 6358 6359
* 20 243
+ 0 6361
= 6362 16
= 6361 8
imp 6363 6364
all 6365
spec 49 6327 1343
spec 6366 1 6367
spec 6360 3694 6368
* 121 153
+ 6370 6343
= 6371 0
* 107 9
* 957 153
= 6374 0
* 20 9
* 106 153
= 6377 0
+ 6370 1
= 0 6379
add0 3694
law 6381
refl 6355
law 6383
subst 6380 6355 3694 6382 6384
= 0 6370
refl 3694
law 6387
subst 6386 3694 6376 1343 6388
subst 6378 3694 6355 6385 6389
* 0 153
= 6374 6391
refl 6373
law 6393
subst 6392 107 20 1343 6394
subst 6375 6376 6355 6390 6395
* 8 106
+ 6397 106
+ 64 6398
+ 0 6399
= 0 6374
+ 54 8
* 946 6402
+ 54 20
* 3592 6404
= 6405 0
+ 0 64
+ 6407 6398
+ 8 3554
+ 6409 0
+ 8 6336
= 6410 6411
spec 25 64 1949
spec 6412 6398 6413
* 0 6402
* 106 6402
+ 6415 6416
* 8 6404
* 121 6404
+ 6418 6419
= 6420 0
+ 6407 6416
+ 6409 6419
= 6423 6410
= 6419 0
+ 106 6397
spec 3802 6397 3803
* 106 54
+ 6428 142
* 121 54
+ 6430 140
= 6431 0
+ 106 142
+ 121 140
= 6434 122
* 121 0
* 0 121
= 6436 6437
spec 66 106 1343
spec 6438 8 6439
refl 6433
law 6441
subst 6435 142 6397 6440 6442
+ 0 140
= 6431 6444
spec 56 106 1343
refl 6429
law 6447
subst 6445 6428 106 6446 6448
subst 6432 6433 6426 6443 6449
* 121 410
+ 6430 6436
= 6451 6452
* 222 11
* 222 8
* 222 0
+ 6455 6456
= 6454 6457
all 6458
spec 74 106 1343
spec 6459 54 6460
spec 6453 8 6461
subst 6425 6429 6426 6450 6462
subst 6425 6426 6398 6427 6463
refl 6422
law 6465
subst 6424 6416 6398 6464 6466
+ 0 6419
= 6420 6468
= 6418 0
+ 55 64
* 8 54
+ 6472 3554
+ 0 3554
= 6473 6474
spec 56 0 1343
refl 6471
law 6477
subst 6475 55 0 6476 6478
* 8 410
+ 6472 59
= 6480 6481
spec 74 0 1343
spec 73 54 6483
spec 6482 8 6484
subst 6470 6471 6407 6479 6485
refl 6417
law 6487
subst 6469 6415 6407 6486 6488
subst 6421 6422 6408 6467 6489
* 3592 0
+ 59 6436
= 6491 6492
spec 80 0 1343
spec 79 106 6494
spec 6493 6402 6495
subst 6406 6417 6408 6490 6496
subst 6406 6408 6400 6414 6497
* 946 9
* 3592 153
= 6500 6491
+ 8 54
= 28 45
spec 18 8 1343
spec 6503 54 6504
+ 20 54
= 0 6506
= 6506 0
+ 8 1
s 6509
s 3650
= 6511 170
add0 8
law 6513
refl 6510
law 6515
subst 6512 6509 8 6514 6516
addS 8 1
law 6518
subst 6508 6510 9 6517 6519
refl 6502
law 6521
subst 6507 6502 9 6520 6522
subst 5263 6502 6402 6505 6523
refl 6499
law 6525
subst 6501 9 6402 6524 6526
subst 6392 107 946 3951 6394
subst 6375 6499 6403 6527 6528
subst 6375 6403 6400 6498 6529
subst 6401 6373 6400 6530 6394
+ 6398 6407
* 20 121
+ 6533 121
+ 6534 6409
= 6535 0
+ 64 106
+ 0 6537
+ 6397 6538
+ 3554 121
+ 8 6540
+ 6533 6541
= 6542 0
+ 6397 6537
+ 0 6544
+ 6533 6540
+ 8 6546
= 6547 11
+ 6533 6336
+ 6533 0
+ 3554 6550
= 6549 6551
* 106 222
+ 6553 11
+ 6553 0
+ 8 6555
= 6554 6556
all 6557
spec 37 6397 1343
spec 6558 64 6559
spec 6552 106 6560
refl 6545
law 6562
subst 6548 6544 6399 6561 6563
+ 6533 11
+ 8 6550
= 6565 6566
spec 6558 0 6559
spec 6567 6537 6568
subst 6543 6545 6400 6564 6569
+ 106 6407
+ 6397 6571
+ 121 6409
+ 6533 6573
= 6574 6550
= 6573 0
+ 106 64
+ 0 6577
+ 121 3554
+ 8 6579
= 6580 11
spec 3802 64 3803
refl 6578
law 6583
subst 6581 6577 6537 6582 6584
spec 3836 0 3837
spec 3912 64 6586
subst 6576 6578 6538 6585 6587
refl 6572
law 6589
subst 6575 6571 6538 6588 6590
+ 6534 0
+ 6533 122
= 6592 6593
+ 6553 8
+ 6595 0
= 6596 6554
all 6597
spec 26 6397 1343
spec 6598 106 6599
spec 6594 6407 6600
subst 6536 6572 6539 6591 6601
subst 6536 6539 6400 6570 6602
+ 6398 6327
+ 6534 6343
= 6605 6592
= 6343 0
= 6343 59
subst 6608 9 6402 6524 6348
subst 6607 6415 6407 6486 6609
refl 6604
law 6611
subst 6606 6327 6407 6610 6612
= 6371 6357
= 6370 0
= 6370 6436
subst 6616 9 6402 6524 6388
subst 6615 6416 6398 6464 6617
refl 6354
law 6619
subst 6614 3694 6398 6618 6620
subst 6372 6604 6532 6613 6621
subst 6372 6532 6400 6603 6622
subst 6372 6400 6373 6531 6623
subst 6372 6373 6355 6396 6624
mp 6356 6369 6625
mp 6328 6353 6626
mp 4334 1343 6627
intro 6628
gen 6629
mp 110 1343 6630
intro 6631
dne 6632
intro 6633
intro 6634
gen 6635
gen 6636
gen 6637
mp 209 6326 6638
intro 6639
+ 8 170
= 6641 1
= 170 1
imp 6642 6643
imp 199 6644
all 6645
= 2 1
= 1 1
imp 6647 6648
ind 199
refl 1
law 6651
intro 6652
mp 6649 6650 6653
= 12 1
nz 11
law 6656
= 880 0
+ 20 9
= 0 6659
addS 8 0
law 6661
refl 6641
law 6663
subst 6660 6641 12 6662 6664
subst 6658 6641 1 1343 6665
mp 6655 6657 6666
intro 6667
dne 6668
intro 6669
intro 6670
gen 6671
mp 6646 6654 6672
gen 6673
mp 201 6640 6674
intro 6675
= 154 20
imp 6677 83
all 6678
imp 6679 83
spec 166 8 1343
= 382 20
imp 6682 83
all 6683
imp 6684 83
imp 102 4745
imp 6685 6686
spec 4758 0 4759
spec 6687 8 6688
imp 975 4745
imp 115 6690
spec 192 8 1343
spec 6691 0 6692
mp 102 6693 1343
mp 185 6694 1343
mp 189 6689 6695
mp 181 6696 1343
mp 6680 6681 6697
intro 6698
dne 6699
intro 6700
intro 6701
gen 6702
gen 6703
mp 197 6676 6704
intro 6705
= 221 106
imp 6707 83
all 6708
imp 6709 83
spec 6708 0 1343
+ 220 8
= 6712 0
= 0 127
refl 129
law 6715
subst 6714 129 20 1343 6716
subst 3522 20 129 6717 3524
= 6712 122
+ 54 946
+ 106 170
+ 121 9
= 0 6722
= 6722 0
+ 106 410
+ 121 6402
= 6726 0
+ 54 107
+ 54 957
= 6729 410
refl 6728
law 6731
subst 6730 107 946 3951 6732
+ 121 410
+ 54 122
= 6734 6735
spec 3836 54 3837
spec 6736 0 6737
subst 6727 6728 6720 6733 6738
= 6722 122
= 9 0
+ 0 54
spec 17 54 3604
= 0 6502
= 6502 0
s 2
= 6510 170
add0 0
law 6748
refl 6746
law 6750
subst 6747 2 0 6749 6751
addS 0 1
law 6753
subst 6745 6746 170 6752 6754
refl 6742
law 6756
subst 6744 6742 170 6755 6757
subst 6741 6742 410 6743 6758
refl 6721
law 6760
subst 6740 170 410 6759 6761
subst 6724 6725 6720 6739 6762
subst 6723 6721 6720 6763 6761
+ 54 106
+ 6765 0
+ 54 121
+ 6767 8
= 6768 0
+ 6767 0
= 6770 6735
+ 6402 0
+ 54 11
= 6772 6773
all 6774
spec 26 54 1343
spec 6775 106 6776
spec 6771 0 6777
subst 6769 6728 6720 6733 6778
= 6712 16
= 220 0
+ 106 54
spec 3802 54 3803
+ 121 54
= 0 6784
= 6784 0
s 3536
s 3534
= 6788 170
refl 6787
law 6790
subst 6789 3536 106 6330 6791
addS 106 1
law 6793
subst 6786 6787 243 6792 6794
refl 6782
law 6796
subst 6785 6782 243 6795 6797
subst 6781 6782 6765 6783 6798
refl 382
law 6800
subst 6780 243 6765 6799 6801
subst 6713 6766 6720 6779 6802
subst 6713 6720 6721 6764 6803
subst 6719 170 8 3705 6804
subst 6713 129 20 6718 6805
mp 6682 6711 6806
intro 6807
mp 6710 1343 6808
intro 6809
gen 6810
mp 173 3679 6811
intro 6812
dne 6813
mp 6685 1343 6814
intro 6815
add0 20
law 6817
subst 3649 3650 20 6818 3653
subst 3648 1 0 3533 6819
subst 1689 28 8 1343 6820
mp 40 1343 6821
intro 6822
dne 6823
mp 6685 1343 6824
intro 6825
mp 169 6816 6826
intro 6827
dne 6828
mp 6685 1343 6829
intro 6830
gen 6831
mp 101 1343 6832
intro 6833
dne 6834
intro 6835
intro 6836
gen 6837
gen 6838
mp 193 6706 6839
intro 6840
imp 189 83
= 11 153
imp 6843 83
all 6844
imp 6845 83
imp 6842 6846
all 6847
imp 183 6848
all 6849
imp 91 83
imp 198 83
all 6852
imp 6853 83
imp 6851 6854
all 6855
ind 183
mp 91 1343 5387
intro 6858
dne 6859
intro 6860
gen 6861
mp 6856 6857 6862
= 28 243
imp 6864 83
all 6865
imp 6866 83
= 11 220
imp 6868 83
all 6869
imp 6870 83
spec 160 0 1343
spec 159 20 6872
spec 6291 0 1343
= 221 9
imp 6875 83
all 6876
imp 6877 83
imp 6285 6878
spec 160 20 1343
spec 6879 0 6880
mp 115 6881 1343
subst 4755 170 8 3705 6882
mp 6685 1343 6883
intro 6884
mp 6238 6874 6885
mp 5719 6873 6886
subst 6871 170 8 3705 6887
mp 6867 1343 6888
intro 6889
gen 6890
mp 173 3679 6891
intro 6892
dne 6893
mp 6846 1343 6894
intro 6895
= 11 243
imp 6897 83
all 6898
imp 6899 83
spec 91 9 1343
subst 6900 1 0 3533 6901
mp 6846 1343 6902
intro 6903
mp 169 6896 6904
intro 6905
dne 6906
intro 6907
gen 6908
intro 6909
gen 6910
mp 6850 6863 6911
mp 184 6841 6912
intro 6913
imp 6643 83
= 9 170
imp 6916 83
all 6917
imp 6918 83
imp 6915 6919
imp 175 6920
all 6921
imp 6648 83
= 1 170
imp 6924 83
all 6925
imp 6926 83
imp 6923 6927
ind 175
mp 6648 1343 6652
intro 6930
dne 6931
intro 6932
mp 6928 6929 6933
= 170 170
spec 6917 0 1343
refl 170
law 6937
mp 6935 6936 6938
intro 6939
intro 6940
intro 6941
gen 6942
mp 6922 6934 6943
mp 176 6914 6944
intro 6945
nz 0
law 6947
= 6641 6509
+ 0 9
= 6950 2
= 9 1
imp 6951 6952
+ 0 153
= 6954 16
= 153 8
imp 6955 6956
all 6957
spec 49 170 1343
spec 6958 1 6959
spec 6953 8 6960
= 6659 0
+ 153 8
= 6963 0
= 0 3650
refl 6509
law 6966
subst 6965 6509 8 6514 6967
subst 6964 8 6509 6968 1343
+ 54 16
= 0 6963
+ 6404 8
= 6972 0
+ 54 21
= 6974 410
spec 6503 0 6504
refl 6773
law 6977
subst 6975 11 16 6976 6978
+ 6404 0
+ 54 28
= 6980 6981
spec 6775 8 6776
spec 6982 0 6983
subst 6973 6773 6970 6979 6984
= 6963 16
refl 10
law 6987
subst 6986 9 6402 6524 6988
subst 6964 6772 6970 6985 6989
subst 6971 10 6970 6990 6988
+ 8 410
+ 20 6402
= 6993 0
+ 20 410
= 6995 6981
all 3909
spec 37 8 1343
spec 6997 54 6998
spec 6996 0 6999
subst 6994 6773 6970 6979 7000
= 6659 28
subst 7002 170 410 6759 6664
subst 6962 6992 6970 7001 7003
subst 6962 6970 10 6991 7004
subst 6962 10 6509 6969 7005
mp 6949 6961 7006
mp 6643 6948 7007
mp 83 1343 7008
intro 7009
gen 7010
mp 164 1343 7011
intro 7012
dne 7013
intro 7014
gen 7015
mp 167 6946 7016
intro 7017
= 382 153
imp 7019 83
all 7020
imp 7021 83
spec 7020 0 1343
+ 243 8
= 7024 170
= 0 129
refl 28
law 7027
subst 7026 28 8 1343 7028
subst 3596 8 28 7029 3598
= 7024 0
+ 54 45
s 28
s 129
= 0 7034
= 7034 0
+ 45 54
+ 1911 54
= 7038 0
+ 0 6404
= 6992 6773
spec 37 0 1343
spec 36 54 7042
spec 7041 20 7043
+ 0 6506
+ 8 6782
= 7046 11
spec 1939 54 1940
refl 7045
law 7049
subst 7047 6506 6404 7048 7050
spec 1948 54 1950
subst 7039 7045 7040 7051 7052
subst 7039 7040 7032 7044 7053
s 45
= 0 7038
+ 45 1
s 7057
+ 1911 1
s 7059
= 7060 170
add0 45
law 7062
refl 7058
law 7064
subst 7061 7057 45 7063 7065
addS 45 1
law 7067
subst 7039 7058 7055 7066 7068
refl 7037
law 7070
subst 7056 7037 7055 7069 7071
= 7034 170
refl 7033
law 7074
subst 7073 28 45 1941 7075
subst 7036 7055 7037 7072 7076
subst 7036 7037 7032 7054 7077
subst 7035 7033 7032 7078 7075
+ 6765 8
= 7080 0
+ 54 129
= 7082 410
refl 6981
law 7084
subst 7083 28 45 1941 7085
= 6766 6728
spec 6775 20 6776
spec 7087 0 7088
subst 7081 6981 7032 7086 7089
= 7024 16
= 243 0
= 0 6782
= 6782 0
= 6787 170
refl 6511
law 7096
subst 7095 3650 20 6818 7097
addS 20 1
law 7099
subst 7094 6511 153 7098 7100
refl 6506
law 7102
subst 7093 6506 153 7101 7103
subst 7092 6506 6404 7048 7104
refl 154
law 7106
subst 7091 153 6404 7105 7107
subst 7031 6980 7032 7090 7108
subst 7031 7032 7033 7079 7109
subst 7025 28 8 7030 7110
mp 155 7023 7111
intro 7112
mp 7022 1343 7113
intro 7114
gen 7115
mp 101 1343 7116
intro 7117
dne 7118
intro 7119
gen 7120
gen 7121
mp 161 7018 7122
intro 7123
* 222 106
+ 7125 0
= 7126 140
imp 7127 83
all 7128
imp 7129 83
* 439 121
+ 7131 0
= 7132 7125
imp 7133 83
all 7134
imp 7135 83
+ 6397 6436
+ 7125 7137
= 7138 140
spec 7134 7137 1343
+ 6533 64
+ 7131 7141
= 7142 3575
= 0 1914
refl 1852
law 7145
subst 7144 1852 121 1343 7146
subst 1875 121 1852 7147 1877
* 1914 8
+ 6533 7149
+ 7131 7150
* 1914 0
= 7151 7152
subst 3632 107 20 1343 3634
subst 3522 20 107 7154 3524
= 7151 0
* 0 222
+ 6397 6553
+ 7157 7158
+ 64 7159
* 1852 107
* 1914 957
= 0 7162
= 7162 0
+ 8 222
* 7165 946
* 1907 3592
= 7167 0
+ 64 6397
+ 7157 6553
+ 7169 7170
+ 3554 6533
* 8 439
* 121 439
+ 7173 7174
+ 7172 7175
= 7176 0
+ 6397 7170
+ 64 7178
+ 6533 7175
+ 3554 7180
= 7181 6336
+ 7173 0
+ 6533 7183
+ 7173 6550
= 7184 7185
spec 6558 7157 6559
spec 7186 6553 7187
refl 7179
law 7189
subst 7182 7178 7159 7188 7190
+ 7172 0
= 7192 6551
+ 3562 8
+ 7194 0
+ 3562 11
= 7195 7196
all 7197
spec 26 64 1343
spec 7198 6397 7199
spec 7193 7170 7200
subst 7177 7179 7160 7191 7201
* 8 946
* 222 946
+ 7203 7204
* 20 3592
* 439 3592
+ 7206 7207
= 7208 0
+ 7169 7204
+ 7172 7207
= 7211 7192
= 7207 0
+ 6456 7125
* 439 8
+ 7215 7131
= 7216 0
+ 7157 7125
+ 7173 7131
= 7219 7183
* 439 0
* 0 439
= 7221 7222
spec 66 222 1343
spec 7223 106 7224
refl 7218
law 7226
subst 7220 7125 6553 7225 7227
+ 0 7131
= 7216 7229
spec 7223 0 7224
refl 7214
law 7232
subst 7230 6456 7157 7231 7233
subst 7217 7218 7170 7228 7234
* 439 11
+ 7215 7221
= 7236 7237
* 476 11
* 476 8
* 476 0
+ 7240 7241
= 7239 7242
all 7243
spec 74 222 1343
spec 7244 0 7245
spec 7238 106 7246
subst 7213 7214 7170 7235 7247
refl 7210
law 7249
subst 7212 7204 7170 7248 7250
+ 0 7207
= 7208 7252
= 7206 0
+ 59 6397
+ 69 6533
+ 0 6533
= 7256 7257
* 0 20
= 70 7259
spec 66 8 1343
spec 7260 0 7261
refl 7255
law 7263
subst 7258 59 64 7262 7264
* 106 11
+ 142 3564
= 7266 7267
all 7268
spec 74 8 1343
spec 7269 0 7270
spec 72 106 7271
subst 7254 7255 7169 7265 7272
refl 7205
law 7274
subst 7253 7203 7169 7273 7275
subst 7209 7210 7171 7251 7276
* 1907 0
+ 70 7221
= 7278 7279
* 129 0
+ 3564 59
= 7281 7282
all 7283
spec 80 8 1343
spec 7284 222 7285
spec 7280 946 7286
subst 7168 7205 7171 7277 7287
subst 7168 7171 7160 7202 7288
* 7165 107
* 1907 957
= 7291 7278
refl 7290
law 7293
subst 7292 107 946 3951 7294
* 0 957
= 7162 7296
spec 1840 8 1841
refl 7161
law 7299
subst 7297 1852 7165 7298 7300
subst 7164 7290 7166 7295 7301
subst 7164 7166 7160 7289 7302
subst 7163 7161 7160 7303 7300
+ 7157 6397
+ 64 7305
+ 6553 7306
+ 7173 6533
+ 3554 7308
+ 7174 7309
= 7310 0
+ 6553 7305
+ 64 7312
+ 7174 7308
+ 3554 7314
= 7315 6336
= 7314 0
+ 6553 6397
+ 7157 7318
+ 7174 6533
+ 7173 7320
= 7321 7183
+ 7174 0
+ 0 7174
= 7323 7324
spec 18 6553 1343
spec 7325 6397 7326
refl 7319
law 7328
subst 7322 7318 7158 7327 7329
+ 7174 7183
+ 7173 7323
= 7331 7332
* 222 476
+ 7334 11
+ 7334 0
+ 8 7336
= 7335 7337
all 7338
spec 37 6553 1343
spec 7339 7157 7340
spec 7333 6397 7341
subst 7317 7319 7159 7330 7342
refl 7313
law 7344
subst 7316 7312 7159 7343 7345
+ 7174 6336
+ 3554 7323
= 7347 7348
spec 7339 64 7340
spec 7349 7305 7350
subst 7311 7313 7160 7346 7351
* 1852 0
+ 6397 7353
+ 6553 7354
+ 7174 7150
= 7356 7323
= 7150 0
+ 64 7157
+ 6397 7359
+ 3554 7173
+ 6533 7361
= 7362 0
+ 6397 7157
+ 64 7364
+ 6533 7173
+ 3554 7366
= 7367 6336
= 6550 7257
spec 18 6397 1343
spec 7369 7157 7370
refl 7365
law 7372
subst 7368 7364 7305 7371 7373
spec 6552 7157 6560
subst 7363 7365 7306 7374 7375
= 7150 6550
= 7149 0
* 7165 0
* 1907 8
= 7380 0
+ 59 6456
+ 69 7215
= 7383 0
+ 64 6456
+ 3554 7215
= 7386 6336
refl 7385
law 7388
subst 7387 6456 7157 7231 7389
+ 0 7215
= 7383 7391
refl 7382
law 7393
subst 7392 59 64 7262 7394
subst 7384 7385 7359 7390 7395
spec 7280 0 7286
subst 7381 7382 7359 7396 7397
= 7149 64
refl 7353
law 7400
subst 7399 1852 7165 7298 7401
subst 7378 7379 7359 7398 7402
refl 7354
law 7404
subst 7377 7353 7359 7403 7405
subst 7358 7360 7306 7376 7406
refl 7355
law 7408
subst 7357 7354 7306 7407 7409
+ 0 7150
= 7151 7411
+ 7125 7354
refl 7413
law 7414
subst 7412 7125 6553 7225 7415
subst 7156 7355 7307 7410 7416
subst 7156 7307 7160 7352 7417
subst 7156 7160 7161 7304 7418
subst 7153 107 20 7155 7419
subst 7143 1852 121 7148 7420
mp 7139 7140 7421
intro 7422
mp 7136 1343 7423
intro 7424
gen 7425
mp 110 1343 7426
intro 7427
dne 7428
mp 7130 1343 7429
intro 7430
gen 7431
mp 125 1343 7432
intro 7433
dne 7434
intro 7435
intro 7436
gen 7437
gen 7438
gen 7439
gen 7440
mp 152 7124 7441
intro 7442
+ 1690 0
= 7444 127
imp 7445 83
all 7446
imp 7447 83
= 1709 1690
imp 7449 83
all 7450
imp 7451 83
+ 1690 11
= 7453 127
spec 7450 11 1343
+ 1705 21
= 7456 946
+ 1914 0
= 7456 7458
= 7456 0
+ 8 1809
+ 0 7461
+ 1852 107
+ 1914 957
= 0 7464
= 7464 0
+ 7165 946
+ 1907 3592
= 7468 0
+ 8 3907
spec 6997 0 6998
spec 35 1809 7471
+ 8 3917
+ 20 3919
= 7474 28
refl 7473
law 7476
subst 7475 3917 3907 3933 7477
+ 1907 0
+ 20 1838
= 7479 7480
spec 3794 222 3795
spec 7481 946 7482
subst 7469 7473 7470 7478 7483
subst 7469 7470 7462 7472 7484
+ 7165 107
+ 1907 957
= 7487 7479
refl 7486
law 7489
subst 7488 107 946 3951 7490
= 7464 3891
refl 7463
law 7493
subst 7492 1852 7165 7298 7494
subst 7466 7486 7467 7491 7495
subst 7466 7467 7462 7485 7496
subst 7465 7463 7462 7497 7494
+ 1809 16
+ 1811 945
= 7500 0
+ 0 7165
+ 106 7502
+ 8 1907
+ 121 7504
= 7505 0
+ 106 7165
+ 0 7507
+ 121 1907
+ 8 7509
= 7510 11
spec 3845 222 3846
refl 7508
law 7513
subst 7511 7507 7461 7512 7514
spec 3912 7165 6586
subst 7506 7508 7462 7515 7516
+ 222 16
+ 106 7518
+ 439 945
+ 121 7520
= 7521 122
= 7520 0
+ 0 1852
+ 8 1914
= 7525 11
refl 7524
law 7527
subst 7526 1852 7165 7298 7528
spec 3779 8 3931
subst 7523 7524 7502 7529 7530
refl 7519
law 7532
subst 7522 7518 7502 7531 7533
spec 1851 16 1858
subst 7501 7519 7503 7534 7535
subst 7501 7503 7462 7517 7536
+ 1809 11
+ 1811 21
= 7539 1849
refl 7538
law 7541
subst 7540 11 16 6976 7542
+ 0 21
= 7456 7544
refl 7453
law 7546
subst 7545 1690 1809 1842 7547
subst 7460 7538 7499 7543 7548
subst 7460 7499 7462 7537 7549
subst 7460 7462 7463 7498 7550
subst 7459 107 20 7155 7551
subst 7457 1852 121 7148 7552
mp 7454 7455 7553
intro 7554
mp 7452 1343 7555
intro 7556
gen 7557
mp 110 1343 7558
intro 7559
dne 7560
mp 7448 1343 7561
intro 7562
gen 7563
mp 125 1343 7564
intro 7565
dne 7566
intro 7567
intro 7568
gen 7569
gen 7570
gen 7571
gen 7572
mp 139 7443 7573
intro 7574
= 956 106
imp 7576 83
all 7577
imp 7578 83
= 3910 20
spec 7577 11 1343
+ 222 21
= 7582 0
= 7582 16
= 0 953
refl 957
law 7586
subst 7585 957 106 1343 7587
subst 1901 106 957 7588 1903
+ 0 3592
+ 953 8
= 0 7591
= 7591 0
+ 3592 0
+ 3400 8
= 7595 0
+ 8 1892
spec 35 121 7471
+ 20 1852
= 7599 28
spec 3768 0 3769
refl 3911
law 7602
subst 7600 122 1892 7601 7603
spec 3790 0 3796
subst 7596 3911 7597 7604 7605
subst 7596 7597 7590 7598 7606
= 7591 16
refl 3940
law 7609
subst 7608 957 3592 3810 7610
subst 7593 7594 7590 7607 7611
subst 7592 3940 7590 7612 7610
+ 121 16
+ 222 945
= 7615 0
+ 8 953
= 7617 11
refl 3891
law 7619
subst 7618 957 3592 3810 7620
spec 3780 0 3781
spec 3835 8 7622
subst 7616 3891 7590 7621 7623
= 7582 956
refl 3910
law 7626
subst 7625 11 16 6976 7627
subst 7583 7614 7590 7624 7628
subst 7583 7590 3940 7613 7629
subst 7584 957 106 7589 7630
subst 7583 107 20 7155 7631
mp 7580 7581 7632
intro 7633
mp 7579 1343 7634
intro 7635
gen 7636
mp 110 1343 7637
intro 7638
dne 7639
mp 6274 1343 7640
intro 7641
gen 7642
mp 110 1343 7643
intro 7644
dne 7645
intro 7646
intro 7647
gen 7648
gen 7649
gen 7650
mp 120 7575 7651
intro 7652
= 6509 0
spec 100 1 1343
= 3650 0
subst 7656 8 0 1343 6514
mp 7654 7655 7657
intro 7658
intro 7659
gen 7660
gen 7661
mp 105 7653 7662
intro 7663
= 6742 170
spec 94 54 1343
= 0 9
subst 7667 170 410 6759 6938
subst 6745 410 170 7668 6743
mp 7665 7666 7669
intro 7670
gen 7671
mp 97 7664 7672
intro 7673
spec 89 0 1343
mp 6 7675 3645
intro 7676
gen 7677
mp 92 7674 7678
intro 7679
spec 84 1 1343
mp 3 7681 6749
intro 7682
gen 7683
mp 87 7680 7684
intro 7685
* 3405 8
= 7687 0
* 0 21
* 8 3405
= 7690 0
+ 7259 64
+ 6397 3554
= 7693 0
+ 70 64
+ 142 3554
+ 142 0
= 7696 7697
refl 7695
law 7699
subst 7698 64 59 3557 7700
= 7693 6474
spec 65 20 3556
refl 7692
law 7704
subst 7702 7259 70 7703 7705
subst 7694 7695 77 7701 7706
* 8 107
+ 6397 59
= 7708 7709
spec 73 20 6483
spec 7710 8 7711
subst 7691 7692 77 7707 7712
* 3405 0
* 0 3405
= 7714 7715
spec 66 21 1343
spec 7716 0 7717
subst 7688 7689 77 7713 7718
gen 7719
gen 7720
gen 7721
mp 81 7686 7722
intro 7723
* 20 6641
+ 69 202
= 7725 7726
imp 72 7727
all 7728
* 8 2
* 8 1
+ 59 7731
= 7730 7732
ind 72
* 20 6509
= 7735 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 7739 7740
* 20 1
= 0 7742
mul0 8
law 7744
refl 7731
law 7746
subst 7743 7731 1 7745 7747
refl 7738
law 7749
subst 7741 1 7731 7748 7750
= 0 7739
add0 59
law 7753
subst 7752 7738 59 7754 7750
subst 7737 7738 7732 7751 7755
= 7735 70
refl 7730
law 7758
subst 7757 2 0 6749 7759
subst 7736 59 7732 7756 7760
mp 7733 7734 7761
* 106 6659
= 7763 0
* 20 12
* 106 880
= 7766 0
+ 68 20
* 106 21
+ 7769 106
= 7770 0
+ 71 20
+ 672 142
+ 7773 106
= 7774 0
+ 70 20
+ 69 7776
+ 142 106
+ 672 7778
= 7779 673
mulS 20 0
law 7781
subst 6296 202 7776 7782 3707
refl 7777
law 7784
subst 7780 7776 202 7783 7785
+ 7773 0
+ 672 7697
= 7787 7788
+ 3402 8
+ 7790 0
+ 3402 11
= 7791 7792
all 7793
spec 26 69 1343
spec 7794 70 7795
spec 7789 20 7796
subst 7775 7777 7726 7786 7797
= 7770 946
refl 7768
law 7800
subst 7799 68 71 1343 7801
subst 7771 7772 7726 7798 7802
mulS 20 11
law 7804
subst 7767 7768 7726 7803 7805
= 7763 3564
refl 7725
law 7808
subst 7807 6641 12 6662 7809
subst 7764 7765 7726 7806 7810
intro 7811
gen 7812
mp 7729 7762 7813
gen 7814
gen 7815
mp 75 7724 7816
intro 7817
= 203 5030
imp 65 7819
all 7820
* 0 1
= 7822 51
ind 65
= 7731 0
* 1 8
= 0 7826
spec 52 0 1343
refl 51
law 7829
subst 7827 51 1 7828 7830
mul0 0
law 7832
subst 7825 1 51 7831 7833
mp 7823 7824 7834
= 6376 0
+ 59 8
+ 69 20
= 7838 0
+ 64 8
* 9 20
= 0 7841
spec 62 0 1343
spec 61 8 7843
refl 5030
law 7845
subst 7842 5030 7840 7844 7846
= 7838 45
refl 7837
law 7849
subst 7848 59 64 1343 7850
subst 7839 7840 5030 7847 7851
mulS 8 0
law 7853
subst 7836 7837 5030 7852 7854
intro 7855
gen 7856
mp 7821 7835 7857
gen 7858
mp 67 7818 7859
intro 7860
* 9 170
+ 203 170
= 7862 7863
imp 61 7864
all 7865
+ 7822 1
= 5188 7867
ind 61
= 5192 0
= 1 0
+ 7731 1
= 0 7872
add0 7822
law 7874
refl 7867
law 7876
subst 7873 7867 7822 7875 7877
= 0 7731
refl 7822
law 7880
subst 7879 7822 1 7833 7881
subst 7871 7822 7867 7878 7882
subst 7870 1 7867 7883 5196
mp 7868 7869 7884
* 153 9
= 7886 0
+ 359 153
= 7888 0
+ 60 9
+ 69 8
+ 7891 153
= 7892 0
+ 60 8
s 7894
+ 7891 20
s 7896
= 7897 0
+ 7837 0
s 7899
+ 7838 8
s 7901
= 7902 0
+ 7837 170
+ 7838 9
= 7905 6950
= 0 6376
refl 203
law 7908
subst 7907 203 7837 7854 7909
refl 7904
law 7911
subst 7906 7837 203 7910 7912
= 0 7905
addS 7837 0
law 7915
subst 7914 7904 7900 7916 7912
subst 7903 7904 7863 7913 7917
= 7897 170
+ 7891 0
+ 7740 8
= 7920 7921
+ 672 8
+ 7923 0
+ 673 8
= 7924 7925
all 7926
spec 32 59 1343
spec 7927 0 7928
spec 7922 8 7929
refl 7895
law 7931
subst 7919 7894 7899 7930 7932
subst 7898 7900 7863 7918 7933
addS 60 8
law 7935
subst 7893 7895 7863 7934 7936
= 7888 6954
subst 7938 58 60 1343 5338
subst 7889 7890 7863 7937 7939
mulS 9 0
law 7941
subst 7887 5336 7863 7940 7942
intro 7943
gen 7944
mp 7866 7885 7945
gen 7946
mp 63 7861 7947
intro 7948
= 6472 0
+ 7822 0
+ 7731 8
= 7952 0
= 7952 16
refl 7951
law 7955
subst 7954 7822 1 7833 7956
subst 7953 5 0 3645 7957
mulS 0 1
law 7959
subst 7950 7951 0 7958 7960
gen 7961
mp 57 7949 7962
intro 7963
= 3680 1
imp 52 7965
all 7966
* 1 1
= 7968 1
ind 52
mul0 1
law 7971
mp 7969 7970 7972
= 3697 0
+ 51 1
+ 7826 1
= 7976 0
add0 51
law 7978
subst 7977 51 1 1343 7979
mulS 1 0
law 7981
subst 7974 7975 1 7980 7982
intro 7983
gen 7984
mp 7967 7973 7985
mp 53 7964 7986
intro 7987
= 107 28
imp 7989 4334
= 122 11
imp 7991 1688
all 7992
spec 43 20 1343
spec 7993 8 7994
spec 7990 0 7995
= 129 0
= 1911 0
spec 17 8 3604
subst 7998 16 11 7999 1343
subst 7997 45 11 8000 1941
mp 39 7996 8001
intro 8002
gen 8003
gen 8004
gen 8005
mp 50 7988 8006
intro 8007
+ 20 170
= 8009 6641
imp 8010 40
imp 41 8011
all 8012
= 6509 2
imp 8014 98
ind 41
subst 7656 2 0 6749 1343
subst 974 6509 0 8017 6968
intro 8018
mp 8015 8016 8019
= 7033 12
inj 28 11
law 8022
+ 106 9
= 8024 0
subst 8025 6641 12 6662 1343
= 0 8024
addS 20 0
law 8028
refl 8009
law 8030
subst 8027 8009 7033 8029 8031
subst 7036 8009 12 8026 8032
mp 8021 8023 8033
mp 39 1343 8034
intro 8035
intro 8036
gen 8037
mp 8013 8020 8038
gen 8039
gen 8040
mp 44 8008 8041
intro 8042
+ 106 21
= 8044 0
+ 3405 8
= 8046 0
+ 945 0
+ 3754 0
+ 20 107
= 8049 8050
spec 3794 20 3795
spec 8051 0 8052
= 8046 16
refl 22
law 8055
subst 8054 21 945 3879 8056
subst 8047 8048 34 8053 8057
= 0 8046
+ 3405 0
= 8060 1320
spec 3942 8 3943
spec 8061 0 8062
subst 8059 22 23 8063 8056
subst 8045 22 34 8058 8064
gen 8065
gen 8066
gen 8067
mp 38 8043 8068
intro 8069
+ 20 16
+ 129 20
= 0 8072
spec 3942 0 3943
spec 3793 8 8074
refl 29
law 8076
subst 8073 29 8071 8075 8077
= 8044 107
refl 23
law 8080
subst 8079 11 16 6976 8081
subst 8045 8071 29 8078 8082
subst 8047 23 29 8083 8063
gen 8084
gen 8085
gen 8086
mp 33 8070 8087
intro 8088
+ 21 170
+ 20 6641
= 8090 8091
imp 24 8092
all 8093
+ 11 1
+ 8 2
= 8095 8096
ind 24
+ 21 1
= 8099 0
= 21 28
= 0 6509
refl 2
law 8103
subst 8102 2 0 6749 8104
refl 11
law 8106
subst 8101 0 2 8105 8107
add0 11
law 8109
subst 8100 11 8096 8108 8110
mp 8097 8098 8111
+ 3405 9
= 8113 0
s 22
s 8046
= 8116 0
s 23
s 8044
= 8119 0
+ 20 12
+ 106 880
= 8122 107
refl 8121
law 8124
subst 8123 12 6641 6665 8125
= 0 8122
addS 20 11
law 8128
subst 8127 8121 8118 8129 8125
subst 8120 8121 8091 8126 8130
= 8116 170
refl 8115
law 8133
subst 8132 22 23 1343 8134
subst 8117 8118 8091 8131 8135
addS 21 0
law 8137
subst 8114 8115 8091 8136 8138
intro 8139
gen 8140
mp 8094 8112 8141
gen 8142
gen 8143
mp 27 8089 8144
intro 8145
+ 170 8
= 6641 8147
imp 17 8148
all 8149
= 2 5
ind 17
+ 1 8
= 0 8153
refl 5
law 8155
subst 8154 5 0 3645 8156
subst 7654 0 5 8157 6749
mp 8151 8152 8158
s 16
+ 9 20
= 0 8161
spec 14 0 1343
spec 13 8 8163
refl 8147
law 8165
subst 8162 8147 8160 8164 8166
= 880 170
refl 12
law 8169
subst 8168 11 16 1343 8170
subst 6658 8160 8147 8167 8171
subst 6962 12 8147 8172 6662
intro 8173
gen 8174
mp 8150 8159 8175
gen 8176
mp 19 8146 8177
intro 8178
+ 9 170
s 6641
= 8180 8181
imp 13 8182
all 8183
+ 170 1
= 8185 6746
ind 13
+ 9 1
= 8188 0
subst 6916 0 2 8105 6938
add0 170
law 8191
subst 8189 170 6746 8190 8192
mp 8186 8187 8193
+ 153 9
= 8195 0
s 10
s 6963
= 8198 0
s 12
s 880
= 8201 170
refl 8200
law 8203
subst 8202 12 6641 6665 8204
= 8198 170
refl 8197
law 8207
subst 8206 10 12 1343 8208
subst 8199 8200 8181 8205 8209
addS 9 0
law 8211
subst 8196 8197 8181 8210 8212
intro 8213
gen 8214
mp 8184 8194 8215
gen 8216
mp 15 8179 8217
intro 8218
+ 1 170
= 8220 170
imp 6 8221
all 8222
+ 1 1
= 8224 1
ind 6
add0 1
law 8227
mp 8225 8226 8228
+ 1 9
= 8230 0
s 5
s 8153
= 8233 170
refl 8232
law 8235
subst 8234 5 0 1343 8236
addS 1 0
law 8238
subst 8231 8232 170 8237 8239
intro 8240
gen 8241
mp 8223 8229 8242
mp 7 8219 8243
intro 8244
gen 6749
mp 4 8245 8246"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n2) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n13) + n19) = (Nat.succ ((Nat.succ n2) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ n8)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n14 = 0) → (n15 = 0)) → ((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = n14) → False)) → False) → ((∀ n17 : Nat, (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = n14) → False)) → False) → ((((n14 * n15) + n17) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ n2)) + n17) = n8) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n8 + n17) = (Nat.succ n2)) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n8 + n17) = (Nat.succ n2)) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ n2)) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n8) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n8) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n8) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n12 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n12 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n2) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n13) + n19) = (Nat.succ ((Nat.succ n2) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ n8)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n14 = 0) → (n15 = 0)) → ((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = n14) → False)) → False) → ((∀ n17 : Nat, (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = n14) → False)) → False) → ((((n14 * n15) + n17) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ n2)) + n17) = n8) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n8 + n17) = (Nat.succ n2)) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n8 + n17) = (Nat.succ n2)) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ n2)) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n8) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n8) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n8) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n12 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n12 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((n5 * n6) = 0) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n4)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n10)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n4) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n14) * n1))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n4) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n19) + n25) = (Nat.succ ((Nat.succ n4) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n4) * n24))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ n14)) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n20 = 0) → (n21 = 0)) → ((((∀ n23 : Nat, ((((Nat.succ 0) + n23) = n20) → False)) → False) → ((∀ n23 : Nat, (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = n20) → False)) → False) → ((((n20 * n21) + n23) = n19) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ n4)) + n23) = n14) → False)) → False) → (n22 = 0)) → ((((∀ n23 : Nat, (((n14 + n23) = (Nat.succ n4)) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n14 + n23) = (Nat.succ n4)) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = (Nat.succ n4)) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n14) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n14) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n14) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n22) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n18 = (n21 * n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n16 = (n18 * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n4) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n3))) → False)) → False) → (((∀ n19 : Nat, ((n2 = ((n19 * (Nat.succ ((Nat.succ n14) * n3))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n4) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n19) + n25) = (Nat.succ ((Nat.succ n4) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n4) * n24))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ n14)) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n20 = 0) → (n21 = 0)) → ((((∀ n23 : Nat, ((((Nat.succ 0) + n23) = n20) → False)) → False) → ((∀ n23 : Nat, (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = n20) → False)) → False) → ((((n20 * n21) + n23) = n19) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ n4)) + n23) = n14) → False)) → False) → (n22 = 0)) → ((((∀ n23 : Nat, (((n14 + n23) = (Nat.succ n4)) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n14 + n23) = (Nat.succ n4)) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = (Nat.succ n4)) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n14) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n14) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n14) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n22) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n18 = (n21 * n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n16 = (n18 * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 + n10) = (n6 + (n9 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n7 * n8) = 0) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n4)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n10)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n4) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n14) * n1))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n4) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n19) + n25) = (Nat.succ ((Nat.succ n4) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n4) * n24))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ n14)) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n20 = 0) → (n21 = 0)) → ((((∀ n23 : Nat, ((((Nat.succ 0) + n23) = n20) → False)) → False) → ((∀ n23 : Nat, (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = n20) → False)) → False) → ((((n20 * n21) + n23) = n19) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ n4)) + n23) = n14) → False)) → False) → (n22 = 0)) → ((((∀ n23 : Nat, (((n14 + n23) = (Nat.succ n4)) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n14 + n23) = (Nat.succ n4)) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = (Nat.succ n4)) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n14) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n14) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n14) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n22) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n18 = (n21 * n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n16 = (n18 * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n4) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n3))) → False)) → False) → (((∀ n19 : Nat, ((n2 = ((n19 * (Nat.succ ((Nat.succ n14) * n3))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n4) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n19) + n25) = (Nat.succ ((Nat.succ n4) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n4) * n24))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ n14)) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n20 = 0) → (n21 = 0)) → ((((∀ n23 : Nat, ((((Nat.succ 0) + n23) = n20) → False)) → False) → ((∀ n23 : Nat, (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = n20) → False)) → False) → ((((n20 * n21) + n23) = n19) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ n4)) + n23) = n14) → False)) → False) → (n22 = 0)) → ((((∀ n23 : Nat, (((n14 + n23) = (Nat.succ n4)) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n14 + n23) = (Nat.succ n4)) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = (Nat.succ n4)) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n14) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n14) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n14) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n22) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n18 = (n21 * n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n16 = (n18 * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 + n10) = (n8 + (n9 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 = n7) → ((n6 = n8) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n2)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n13) + n19) = (Nat.succ ((Nat.succ n2) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n13)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ n8))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n18))) + n14)))))))) ∧ ((((n14 = 0) → (n15 = 0)) ∧ ((∃ n17 : Nat, (((Nat.succ 0) + n17) = n14)) → (∃ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n17) + n18) = n14)) ∧ (((n14 * n15) + n17) = n13))))) ∧ ((((∃ n17 : Nat, (((Nat.succ (Nat.succ n2)) + n17) = n8)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n8 + n17) = (Nat.succ n2))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n8 + n17) = (Nat.succ n2)) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ n2))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n8)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n8) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n8) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n12 = (n15 * n16)))))))))) ∧ (n10 = (n12 * n11)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n2)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n13) + n19) = (Nat.succ ((Nat.succ n2) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n13)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ n8))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n18))) + n14)))))))) ∧ ((((n14 = 0) → (n15 = 0)) ∧ ((∃ n17 : Nat, (((Nat.succ 0) + n17) = n14)) → (∃ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n17) + n18) = n14)) ∧ (((n14 * n15) + n17) = n13))))) ∧ ((((∃ n17 : Nat, (((Nat.succ (Nat.succ n2)) + n17) = n8)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n8 + n17) = (Nat.succ n2))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n8 + n17) = (Nat.succ n2)) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ n2))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n8)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n8) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n8) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n12 = (n15 * n16)))))))))) ∧ (n10 = (n12 * n11)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (n4 = n5))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n5 * n6) = 0) ∧ (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n4))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n10)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n4)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n14) * n1))) + n17)))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n4)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n19) + n25) = (Nat.succ ((Nat.succ n4) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n4) * n24))) + n19)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ n14))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n24))) + n20)))))))) ∧ ((((n20 = 0) → (n21 = 0)) ∧ ((∃ n23 : Nat, (((Nat.succ 0) + n23) = n20)) → (∃ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n23) + n24) = n20)) ∧ (((n20 * n21) + n23) = n19))))) ∧ ((((∃ n23 : Nat, (((Nat.succ (Nat.succ n4)) + n23) = n14)) → (n22 = 0)) ∧ ((∃ n23 : Nat, ((n14 + n23) = (Nat.succ n4))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n14 + n23) = (Nat.succ n4)) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = (Nat.succ n4))) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n14)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n14) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n14) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n22) = n24))))))))))) ∧ (n18 = (n21 * n22)))))))))) ∧ (n16 = (n18 * n17)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n4)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n3)))) ∧ (∃ n19 : Nat, (n2 = ((n19 * (Nat.succ ((Nat.succ n14) * n3))) + n17)))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n4)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n19) + n25) = (Nat.succ ((Nat.succ n4) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n4) * n24))) + n19)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ n14))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n24))) + n20)))))))) ∧ ((((n20 = 0) → (n21 = 0)) ∧ ((∃ n23 : Nat, (((Nat.succ 0) + n23) = n20)) → (∃ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n23) + n24) = n20)) ∧ (((n20 * n21) + n23) = n19))))) ∧ ((((∃ n23 : Nat, (((Nat.succ (Nat.succ n4)) + n23) = n14)) → (n22 = 0)) ∧ ((∃ n23 : Nat, ((n14 + n23) = (Nat.succ n4))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n14 + n23) = (Nat.succ n4)) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = (Nat.succ n4))) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n14)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n14) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n14) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n22) = n24))))))))))) ∧ (n18 = (n21 * n22)))))))))) ∧ (n16 = (n18 * n17)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) ∧ ((n5 + n10) = (n6 + (n9 + n11)))))))))) → ((((n7 * n8) = 0) ∧ (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n4))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n10)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n4)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n14) * n1))) + n17)))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n4)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n19) + n25) = (Nat.succ ((Nat.succ n4) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n4) * n24))) + n19)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ n14))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n24))) + n20)))))))) ∧ ((((n20 = 0) → (n21 = 0)) ∧ ((∃ n23 : Nat, (((Nat.succ 0) + n23) = n20)) → (∃ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n23) + n24) = n20)) ∧ (((n20 * n21) + n23) = n19))))) ∧ ((((∃ n23 : Nat, (((Nat.succ (Nat.succ n4)) + n23) = n14)) → (n22 = 0)) ∧ ((∃ n23 : Nat, ((n14 + n23) = (Nat.succ n4))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n14 + n23) = (Nat.succ n4)) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = (Nat.succ n4))) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n14)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n14) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n14) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n22) = n24))))))))))) ∧ (n18 = (n21 * n22)))))))))) ∧ (n16 = (n18 * n17)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n4)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n3)))) ∧ (∃ n19 : Nat, (n2 = ((n19 * (Nat.succ ((Nat.succ n14) * n3))) + n17)))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n4)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n19) + n25) = (Nat.succ ((Nat.succ n4) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n4) * n24))) + n19)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ n14))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n24))) + n20)))))))) ∧ ((((n20 = 0) → (n21 = 0)) ∧ ((∃ n23 : Nat, (((Nat.succ 0) + n23) = n20)) → (∃ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n23) + n24) = n20)) ∧ (((n20 * n21) + n23) = n19))))) ∧ ((((∃ n23 : Nat, (((Nat.succ (Nat.succ n4)) + n23) = n14)) → (n22 = 0)) ∧ ((∃ n23 : Nat, ((n14 + n23) = (Nat.succ n4))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n14 + n23) = (Nat.succ n4)) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = (Nat.succ n4))) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n14)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n14) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n14) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n22) = n24))))))))))) ∧ (n18 = (n21 * n22)))))))))) ∧ (n16 = (n18 * n17)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) ∧ ((n7 + n10) = (n8 + (n9 + n11)))))))))) → ((n5 = n7) ∧ (n6 = n8)))))))))))))) :=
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
