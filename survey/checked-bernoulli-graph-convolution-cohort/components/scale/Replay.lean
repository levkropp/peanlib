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
all 183
= 80 119
imp 185 6
all 186
imp 187 6
v n10
= 32 189
imp 190 6
all 191
imp 192 6
imp 193 75
all 194
all 195
* 111 14
s 197
= 80 198
imp 199 6
all 200
imp 201 6
* 2 198
+ 203 4
= 21 204
imp 205 6
all 206
imp 207 6
imp 208 6
imp 202 209
imp 210 6
imp 211 6
imp 196 212
imp 213 6
imp 214 6
imp 30 215
imp 216 6
imp 217 6
all 218
imp 219 6
imp 220 6
all 221
imp 222 6
s 33
= 32 224
imp 225 6
all 226
imp 227 6
imp 228 75
all 229
all 230
s 82
* 232 14
s 233
= 3 234
imp 235 6
all 236
imp 237 6
* 2 234
+ 239 0
= 21 240
imp 241 6
all 242
imp 243 6
imp 244 6
imp 238 245
imp 246 6
imp 247 6
imp 231 248
imp 249 6
imp 250 6
imp 30 251
imp 252 6
imp 253 6
all 254
imp 255 6
imp 256 6
all 257
imp 258 6
+ 121 2
= 260 4
imp 261 6
all 262
imp 263 6
imp 264 150
+ 4 2
= 266 120
imp 267 6
all 268
imp 269 6
+ 110 40
= 271 224
v n14
s 273
= 32 274
imp 275 6
all 276
imp 277 6
imp 278 75
all 279
all 280
v n12
s 282
s 283
* 284 14
s 285
= 80 286
imp 287 6
all 288
imp 289 6
* 2 286
+ 291 4
= 21 292
imp 293 6
all 294
imp 295 6
imp 296 6
imp 290 297
imp 298 6
imp 299 6
imp 281 300
imp 301 6
imp 302 6
imp 30 303
imp 304 6
imp 305 6
all 306
imp 307 6
imp 308 6
all 309
imp 310 6
v n13
= 32 312
imp 313 6
all 314
imp 315 6
imp 316 75
all 317
all 318
v n11
s 320
* 321 14
s 322
= 3 323
imp 324 6
all 325
imp 326 6
* 2 323
+ 328 0
= 21 329
imp 330 6
all 331
imp 332 6
imp 333 6
imp 327 334
imp 335 6
imp 336 6
imp 319 337
imp 338 6
imp 339 6
imp 30 340
imp 341 6
imp 342 6
all 343
imp 344 6
imp 345 6
all 346
imp 347 6
= 32 110
imp 349 6
all 350
imp 351 6
imp 352 75
all 353
all 354
s 40
+ 356 2
* 120 14
s 358
= 357 359
imp 360 6
all 361
imp 362 6
* 2 359
+ 364 40
= 21 365
imp 366 6
all 367
imp 368 6
imp 369 6
imp 363 370
imp 371 6
imp 372 6
imp 355 373
imp 374 6
imp 375 6
imp 30 376
imp 377 6
imp 378 6
all 379
imp 380 6
imp 381 6
all 382
imp 383 6
* 174 0
= 385 21
imp 386 6
imp 384 387
imp 388 6
imp 389 6
imp 348 390
imp 391 6
imp 392 6
imp 311 393
imp 394 6
imp 395 6
imp 272 396
imp 397 6
imp 398 6
all 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 270 410
imp 411 6
imp 265 412
imp 413 6
= 32 273
imp 415 6
all 416
imp 417 6
imp 418 75
all 419
all 420
+ 120 2
* 283 14
s 423
= 422 424
imp 425 6
all 426
imp 427 6
* 2 424
+ 429 119
= 21 430
imp 431 6
all 432
imp 433 6
imp 434 6
imp 428 435
imp 436 6
imp 437 6
imp 421 438
imp 439 6
imp 440 6
imp 30 441
imp 442 6
imp 443 6
all 444
imp 445 6
imp 446 6
all 447
imp 448 6
s 312
= 32 450
imp 451 6
all 452
imp 453 6
imp 454 75
all 455
all 456
s 321
* 458 14
s 459
= 80 460
imp 461 6
all 462
imp 463 6
* 2 460
+ 465 4
= 21 466
imp 467 6
all 468
imp 469 6
imp 470 6
imp 464 471
imp 472 6
imp 473 6
imp 457 474
imp 475 6
imp 476 6
imp 30 477
imp 478 6
imp 479 6
all 480
imp 481 6
imp 482 6
all 483
imp 484 6
= 21 10
imp 486 149
= 152 40
imp 488 6
all 489
imp 490 6
= 39 0
imp 492 6
all 493
imp 494 6
* 40 21
+ 496 2
= 497 0
imp 498 6
imp 495 499
imp 500 6
imp 501 6
all 502
imp 503 6
imp 491 504
imp 505 6
imp 487 506
imp 507 6
s 189
s 509
+ 510 2
= 511 33
imp 512 6
all 513
imp 514 6
imp 515 150
+ 33 2
= 517 509
imp 518 6
all 519
imp 520 6
+ 282 40
= 522 450
v n18
s 524
= 32 525
imp 526 6
all 527
imp 528 6
imp 529 75
all 530
all 531
v n16
s 533
s 534
* 535 14
s 536
= 80 537
imp 538 6
all 539
imp 540 6
* 2 537
+ 542 4
= 21 543
imp 544 6
all 545
imp 546 6
imp 547 6
imp 541 548
imp 549 6
imp 550 6
imp 532 551
imp 552 6
imp 553 6
imp 30 554
imp 555 6
imp 556 6
all 557
imp 558 6
imp 559 6
all 560
imp 561 6
v n17
= 32 563
imp 564 6
all 565
imp 566 6
imp 567 75
all 568
all 569
v n15
s 571
* 572 14
s 573
= 3 574
imp 575 6
all 576
imp 577 6
* 2 574
+ 579 0
= 21 580
imp 581 6
all 582
imp 583 6
imp 584 6
imp 578 585
imp 586 6
imp 587 6
imp 570 588
imp 589 6
imp 590 6
imp 30 591
imp 592 6
imp 593 6
all 594
imp 595 6
imp 596 6
all 597
imp 598 6
imp 599 390
imp 600 6
imp 601 6
imp 562 602
imp 603 6
imp 604 6
imp 523 605
imp 606 6
imp 607 6
all 608
imp 609 6
imp 610 6
all 611
imp 612 6
imp 613 6
all 614
imp 615 6
imp 616 6
all 617
imp 618 6
imp 521 619
imp 620 6
imp 516 621
imp 622 6
= 81 174
imp 624 6
imp 623 625
imp 626 6
imp 627 6
imp 508 628
imp 629 6
imp 630 6
imp 485 631
imp 632 6
imp 633 6
imp 449 634
imp 635 6
imp 636 6
all 637
imp 638 6
imp 639 6
all 640
imp 641 6
imp 642 6
all 643
imp 644 6
imp 645 6
all 646
imp 647 6
* 40 14
* 21 2
= 649 650
imp 648 651
imp 414 652
imp 259 653
imp 223 654
imp 188 655
all 656
all 657
all 658
all 659
all 660
all 661
imp 184 662"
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
s 51
+ 356 1
* 51 5
s 358
= 357 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 51
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 169 0
imp 373 89
all 374
imp 375 89
* 168 5
s 377
+ 378 1
s 168
* 380 112
s 381
= 379 382
imp 383 89
all 384
imp 385 89
* 1 382
+ 387 377
= 127 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
imp 307 395
imp 376 396
all 397
all 398
+ 261 1
= 400 359
imp 401 89
all 402
imp 403 89
+ 364 112
= 17 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 404 410
imp 411 89
imp 412 89
imp 399 413
imp 414 89
imp 415 89
imp 372 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 421 89
all 422
imp 423 89
= 1 51
imp 424 425
all 426
+ 51 1
= 428 6
imp 429 89
all 430
imp 431 89
all 432
= 279 17
imp 434 89
all 435
imp 436 89
imp 437 89
imp 278 438
imp 439 89
imp 440 89
all 441
imp 442 89
all 443
all 444
imp 316 307
all 446
all 447
all 448
all 449
imp 307 89
all 451
imp 452 89
all 453
all 454
all 455
v n6
s 457
= 169 458
imp 459 89
all 460
imp 461 89
imp 462 396
all 463
all 464
s 238
* 466 5
s 467
= 400 468
imp 469 89
all 470
imp 471 89
* 1 468
+ 473 112
= 17 474
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
imp 481 89
imp 465 482
imp 483 89
imp 484 89
imp 372 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
v n7
= 169 494
imp 495 89
all 496
imp 497 89
imp 498 396
all 499
all 500
* 241 5
s 502
= 400 503
imp 504 89
all 505
imp 506 89
* 1 503
+ 508 112
= 17 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 507 514
imp 515 89
imp 516 89
imp 501 517
imp 518 89
imp 519 89
imp 372 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 525 89
all 526
imp 527 89
* 168 1
= 5 529
imp 530 89
imp 528 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 493 536
all 537
all 538
= 239 503
imp 540 89
all 541
imp 542 89
+ 508 127
= 17 544
imp 545 89
all 546
imp 547 89
imp 548 89
imp 543 549
imp 550 89
imp 551 89
imp 501 552
imp 553 89
imp 554 89
imp 372 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 560 89
all 561
imp 562 89
imp 528 104
imp 563 564
all 565
all 566
all 567
imp 186 89
imp 569 204
all 570
all 571
imp 372 89
imp 399 573
imp 574 89
imp 575 89
imp 372 576
imp 577 89
imp 578 89
all 579
imp 580 89
imp 581 89
all 582
imp 583 89
= 428 17
imp 585 89
all 586
imp 587 89
= 428 5
imp 589 89
all 590
imp 591 89
= 428 69
imp 593 89
all 594
imp 595 89
imp 592 596
imp 588 597
all 598
all 599
* 112 1
= 601 17
imp 602 89
all 603
imp 604 89
= 601 69
imp 606 89
all 607
imp 608 89
imp 605 609
all 610
all 611
all 612
imp 173 108
all 614
all 615
= 25 69
imp 617 89
all 618
imp 619 89
imp 592 620
all 621
all 622
= 8 112
imp 624 89
all 625
imp 626 89
= 59 17
imp 628 89
all 629
imp 630 89
imp 627 631
imp 592 632
all 633
imp 121 89
imp 634 635
imp 636 89
imp 637 89
imp 592 638
imp 639 89
imp 640 89
all 641
imp 642 89
all 643
all 644
imp 592 197
all 646
* 5 5
* 5 648
s 649
= 58 650
imp 651 89
all 652
imp 653 89
imp 592 654
all 655
* 112 17
* 657 59
* 148 70
= 658 659
all 660
all 661
all 662
all 663
= 428 127
imp 665 89
all 666
imp 667 89
= 8 127
imp 669 89
all 670
imp 671 89
= 59 240
imp 673 89
all 674
imp 675 89
imp 672 676
imp 592 677
all 678
= 25 112
imp 680 89
all 681
imp 682 89
* 168 240
s 684
* 685 5
* 261 240
s 687
* 688 1
s 689
= 686 690
imp 691 89
all 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 234 697
imp 683 698
imp 679 699
imp 668 700
all 701
all 702
all 703
all 704
s 70
* 5 706
+ 707 1
* 17 708
s 709
s 69
* 711 706
= 710 712
all 713
all 714
all 715
= 59 112
imp 717 89
all 718
imp 719 89
imp 204 720
imp 592 721
all 722
= 7 112
imp 724 89
all 725
imp 726 89
* 6 127
s 728
* 729 1
* 323 17
s 731
= 730 732
imp 733 89
all 734
imp 735 89
imp 727 736
all 737
imp 738 89
all 739
imp 740 89
imp 723 741
imp 588 742
all 743
all 744
s 266
+ 657 5
* 746 747
+ 17 748
* 1 747
+ 750 17
* 751 261
+ 752 5
= 749 753
all 754
all 755
all 756
all 757
* 323 1
= 759 5
imp 760 89
all 761
imp 762 89
+ 240 5
= 764 329
imp 765 89
all 766
imp 767 89
imp 768 89
imp 327 769
imp 770 89
imp 763 771
imp 336 772
all 773
all 774
all 775
all 776
all 777
= 428 112
imp 779 89
all 780
imp 781 89
= 59 127
imp 783 89
all 784
imp 785 89
imp 627 786
imp 592 787
all 788
= 5 329
imp 790 89
all 791
imp 792 89
imp 793 89
imp 327 794
imp 795 89
= 169 240
imp 797 89
all 798
imp 799 89
* 168 457
s 801
= 7 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 5
= 494 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
= 112 808
imp 816 89
all 817
imp 818 89
imp 819 89
imp 806 820
imp 821 89
imp 815 822
imp 800 823
all 824
all 825
imp 826 89
imp 796 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 627 832
imp 789 833
imp 782 834
all 835
all 836
all 837
all 838
imp 307 672
all 840
all 841
all 842
all 843
= 128 5
imp 845 89
all 846
imp 847 89
* 168 127
s 849
= 7 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 5
= 112 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
imp 815 863
imp 800 864
all 865
all 866
imp 867 89
all 868
imp 869 89
imp 848 870
imp 634 871
imp 592 872
all 873
all 874
all 875
all 876
s 246
= 400 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 112
= 17 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 169 457
imp 892 89
all 893
imp 894 89
* 168 494
s 896
= 7 897
imp 898 89
all 899
imp 900 89
v n8
* 1 897
+ 903 5
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 901 909
imp 910 89
imp 911 307
imp 895 912
all 913
all 914
imp 915 89
imp 891 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
all 924
all 925
all 926
all 927
* 168 902
s 929
= 7 930
imp 931 89
all 932
imp 933 89
v n9
* 1 930
+ 936 5
= 935 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 934 942
imp 943 89
imp 944 815
imp 800 945
all 946
all 947
= 169 112
imp 949 89
all 950
imp 951 89
= 240 856
imp 953 89
all 954
imp 955 89
imp 956 89
imp 854 957
imp 958 89
imp 959 815
imp 952 960
imp 948 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
imp 895 396
all 970
all 971
imp 891 89
imp 972 973
imp 974 89
imp 975 89
imp 372 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
* 238 112
s 985
+ 986 1
= 987 468
imp 988 89
all 989
imp 990 89
+ 473 985
= 17 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 991 997
imp 998 89
imp 999 89
imp 465 1000
imp 1001 89
imp 1002 89
imp 372 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 984 1011
all 1012
all 1013
imp 984 89
all 1015
imp 1016 89
all 1017
imp 984 592
all 1019
all 1020
s 494
+ 1022 1
= 1023 457
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 457 1
= 1030 494
imp 1031 89
all 1032
imp 1033 89
+ 935 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 396
all 1043
all 1044
+ 241 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 240
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 372 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 396
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 239 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 372 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 902
imp 1113 89
all 1114
imp 1115 89
imp 1116 396
all 1117
all 1118
* 458 5
s 1120
= 400 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 372 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 902
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 240 112
= 1177 457
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 396
all 1184
all 1185
s 935
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 240
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 372 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 396
all 1219
all 1220
s 902
* 1222 5
s 1223
= 239 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 372 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 400 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 683 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 239 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 457 112
= 1312 494
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 396
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 240
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 372 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 239 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 372 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 240
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
= 239 240
imp 1434 89
all 1435
imp 1436 89
= 169 935
imp 1438 89
all 1439
imp 1440 89
imp 1441 396
all 1442
all 1443
* 1022 5
s 1445
= 1046 1446
imp 1447 89
all 1448
imp 1449 89
* 1 1446
+ 1451 240
= 17 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1450 1457
imp 1458 89
imp 1459 89
imp 1444 1460
imp 1461 89
imp 1462 89
imp 372 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
= 169 1222
imp 1472 89
all 1473
imp 1474 89
imp 1475 396
all 1476
all 1477
s 458
* 1479 5
s 1480
= 239 1481
imp 1482 89
all 1483
imp 1484 89
* 1 1481
+ 1486 127
= 17 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1485 1492
imp 1493 89
imp 1494 89
imp 1478 1495
imp 1496 89
imp 1497 89
imp 372 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1306 191
+ 69 1
= 1508 112
imp 1509 89
imp 727 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 588 1515
imp 1516 89
imp 1507 1517
imp 1518 89
imp 1519 628
imp 1506 1520
imp 1471 1521
imp 1437 1522
all 1523
all 1524
all 1525
all 1526
all 1527
imp 1528 1528
+ 458 1
= 1530 1087
imp 1531 89
all 1532
imp 1533 89
+ 1092 457
= 17 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1534 1540
imp 1541 89
imp 1542 89
imp 1083 1543
imp 1544 89
imp 1545 89
imp 372 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
= 169 1048
imp 1555 89
all 1556
imp 1557 89
imp 1558 396
all 1559
all 1560
s 1179
s 1562
* 1563 5
s 1564
= 1046 1565
imp 1566 89
all 1567
imp 1568 89
* 1 1565
+ 1570 240
= 17 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1569 1576
imp 1577 89
imp 1578 89
imp 1561 1579
imp 1580 89
imp 1581 89
imp 372 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
= 17 0
imp 1591 1306
= 7 127
imp 1593 89
all 1594
imp 1595 89
+ 657 1
= 1597 127
imp 1598 89
imp 1596 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 782 1604
imp 1605 89
imp 1592 1606
imp 1607 89
s 1321
+ 1609 1
= 1610 935
imp 1611 89
all 1612
imp 1613 89
imp 1614 191
+ 935 1
= 1616 1321
imp 1617 89
all 1618
imp 1619 89
+ 1084 112
= 1621 1048
v n18
s 1623
= 169 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 396
all 1629
all 1630
v n16
s 1632
s 1633
* 1634 5
s 1635
= 1046 1636
imp 1637 89
all 1638
imp 1639 89
* 1 1636
+ 1641 240
= 17 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1640 1647
imp 1648 89
imp 1649 89
imp 1631 1650
imp 1651 89
imp 1652 89
imp 372 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
v n17
= 169 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 396
all 1667
all 1668
s 1038
* 1670 5
s 1671
= 239 1672
imp 1673 89
all 1674
imp 1675 89
* 1 1672
+ 1677 127
= 17 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1676 1683
imp 1684 89
imp 1685 89
imp 1669 1686
imp 1687 89
imp 1688 89
imp 372 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 1272
imp 1698 89
imp 1699 89
imp 1661 1700
imp 1701 89
imp 1702 89
imp 1622 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1620 1717
imp 1718 89
imp 1615 1719
imp 1720 89
= 494 59
imp 1722 89
imp 1721 1723
imp 1724 89
imp 1725 89
imp 1608 1726
imp 1727 89
imp 1728 89
imp 1590 1729
imp 1730 89
imp 1731 89
imp 1554 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
hyp
= 146 148
* 240 112
= 1748 146
* 457 127
= 1750 1748
* 494 240
= 1752 1750
= 457 112
= 240 17
= 127 1
= 69 112
* 902 457
= 1758 1
* 59 17
* 69 112
= 1761 1
* 657 5
= 1763 1
* 127 5
* 1 240
= 1765 1766
= 1 494
refl 457
law 1769
subst 1768 457 112 1746 1770
* 127 1
= 1765 1772
= 1 240
refl 127
law 1775
subst 1774 127 1 1746 1776
refl 601
law 1778
subst 1773 1 127 1777 1779
subst 1767 112 457 1771 1780
= 64 1765
= 1 657
refl 69
law 1784
subst 1783 69 112 1746 1785
subst 1782 112 69 1786 1779
subst 1764 601 1750 1781 1787
* 5 17
* 1 1789
= 1 1763
* 1789 1
* 17 112
* 1793 5
= 1794 1
* 1 17
* 5 1796
* 5 112
* 17 1798
= 1799 1
* 64 17
* 5 70
= 1792 1802
spec 86 1 1746
spec 85 5 1804
spec 1803 17 1805
* 1 112
= 1761 1807
= 70 1796
spec 66 5 1746
spec 1809 1 1810
refl 1760
law 1812
subst 1808 59 64 1811 1813
= 1 1761
* 148 1
* 112 59
= 1816 1817
all 1818
spec 86 5 1746
spec 1819 1 1820
spec 84 17 1821
subst 1815 1760 1797 1822 1813
subst 1800 1760 1801 1814 1823
subst 1800 1801 1790 1806 1824
* 17 148
= 1826 70
= 601 1807
spec 66 17 1746
spec 1828 1 1829
refl 1802
law 1831
subst 1827 70 1796 1830 1832
* 1793 1
* 17 601
= 1834 1835
spec 1819 17 1820
spec 1836 1 1837
subst 1795 1802 1797 1833 1838
subst 1795 1797 1790 1825 1839
= 1763 64
spec 1828 5 1829
refl 82
law 1843
subst 1841 69 1789 1842 1844
subst 1764 1792 1790 1840 1845
subst 1791 82 1790 1846 1844
subst 1762 1801 1790 1806 1814
subst 1762 1790 82 1847 1848
subst 1762 82 1750 1788 1849
* 1 457
= 1851 1761
= 1 902
refl 494
law 1854
subst 1853 494 59 1746 1855
= 82 1761
= 1 457
refl 240
law 1859
subst 1858 240 17 1746 1860
subst 1857 17 240 1861 1813
subst 1852 59 494 1856 1862
subst 1759 1760 1750 1850 1863
intro 1864
+ 1187 1
= 1866 1036
imp 1867 89
all 1868
imp 1869 89
+ 1321 1
= 1871 1179
imp 1872 89
all 1873
imp 1874 89
= 1023 1050
imp 1876 89
all 1877
imp 1878 89
+ 1055 494
= 17 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1879 1885
imp 1886 89
imp 1887 89
imp 1045 1888
imp 1889 89
imp 1890 89
imp 372 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
s 1076
= 169 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 396
all 1905
all 1906
s 1085
* 1908 5
s 1909
= 1530 1910
imp 1911 89
all 1912
imp 1913 89
* 1 1910
+ 1915 457
= 17 1916
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 1914 1921
imp 1922 89
imp 1923 89
imp 1907 1924
imp 1925 89
imp 1926 89
imp 372 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
= 112 0
imp 1936 191
= 7 240
imp 1938 89
all 1939
imp 1940 89
+ 1765 1
= 1942 240
imp 1943 89
imp 1941 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 668 1949
imp 1950 89
imp 1937 1951
imp 1952 89
= 601 127
imp 1953 1954
imp 1935 1955
imp 1899 1956
imp 1875 1957
+ 1562 1
= 1959 1084
imp 1960 89
all 1961
imp 1962 89
= 169 1632
imp 1964 89
all 1965
imp 1966 89
imp 1967 396
all 1968
all 1969
+ 1222 1
* 1900 5
s 1972
= 1971 1973
imp 1974 89
all 1975
imp 1976 89
* 1 1973
+ 1978 902
= 17 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1977 1984
imp 1985 89
imp 1986 89
imp 1970 1987
imp 1988 89
imp 1989 89
imp 372 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
= 169 1670
imp 1999 89
all 2000
imp 2001 89
imp 2002 396
all 2003
all 2004
s 1048
* 2006 5
s 2007
= 239 2008
imp 2009 89
all 2010
imp 2011 89
* 1 2008
+ 2013 127
= 17 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2012 2019
imp 2020 89
imp 2021 89
imp 2005 2022
imp 2023 89
imp 2024 89
imp 372 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
= 1508 457
imp 2034 89
imp 727 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 588 2040
imp 2041 89
imp 1507 2042
imp 2043 89
imp 2044 673
imp 2033 2045
imp 1998 2046
imp 1963 2047
all 2048
+ 1085 1
= 2050 1047
imp 2051 89
all 2052
imp 2053 89
= 1046 1672
imp 2055 89
all 2056
imp 2057 89
+ 1677 240
= 17 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2058 2064
imp 2065 89
imp 2066 89
imp 1669 2067
imp 2068 89
imp 2069 89
imp 372 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
= 169 1633
imp 2079 89
all 2080
imp 2081 89
imp 2082 396
all 2083
all 2084
s 1900
* 2086 5
s 2087
= 239 2088
imp 2089 89
all 2090
imp 2091 89
* 1 2088
+ 2093 127
= 17 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2092 2099
imp 2100 89
imp 2101 89
imp 2085 2102
imp 2103 89
imp 2104 89
imp 372 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 1520
imp 2078 2114
imp 2054 2115
all 2116
all 2117
= 239 1076
imp 2119 89
all 2120
imp 2121 89
= 169 1623
imp 2123 89
all 2124
imp 2125 89
imp 2126 396
all 2127
all 2128
* 1633 5
s 2130
= 1046 2131
imp 2132 89
all 2133
imp 2134 89
* 1 2131
+ 2136 240
= 17 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2135 2142
imp 2143 89
imp 2144 89
imp 2129 2145
imp 2146 89
imp 2147 89
imp 372 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 1521
imp 2122 2157
all 2158
all 2159
all 2160
mp 1528 1746 1746
spec 1527 935 2162
spec 2161 902 2163
spec 2118 112 2164
spec 2049 17 2165
spec 1958 5 2166
mp 1870 2167 1746
mp 1554 2168 1746
mp 1590 2169 1746
mp 1608 2170 1746
mp 1757 1865 2171
intro 2172
imp 1614 1028
imp 1697 1152
imp 2175 89
imp 2176 89
imp 1661 2177
imp 2178 89
imp 2179 89
imp 1622 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 1620 2194
imp 2195 89
imp 2174 2196
imp 2197 89
+ 1563 1
= 2199 1036
imp 2200 89
all 2201
imp 2202 89
= 240 0
imp 2203 2204
+ 1036 1
= 2206 1562
imp 2207 89
all 2208
imp 2209 89
+ 1047 112
= 2211 1900
v n19
s 2213
= 169 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 396
all 2219
all 2220
s 1662
s 2222
* 2223 5
s 2224
= 1046 2225
imp 2226 89
all 2227
imp 2228 89
* 1 2225
+ 2230 240
= 17 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2229 2236
imp 2237 89
imp 2238 89
imp 2221 2239
imp 2240 89
imp 2241 89
imp 372 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
= 239 2131
imp 2251 89
all 2252
imp 2253 89
+ 2136 127
= 17 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2254 2260
imp 2261 89
imp 2262 89
imp 2129 2263
imp 2264 89
imp 2265 89
imp 372 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
* 59 935
= 2275 17
imp 2276 89
imp 1146 2277
imp 2278 89
imp 2279 89
imp 2274 2280
imp 2281 89
imp 2282 89
imp 2250 2283
imp 2284 89
imp 2285 89
imp 2212 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2210 2300
imp 2301 89
imp 2205 2302
imp 2303 89
imp 2203 191
imp 2274 1272
imp 2306 89
imp 2307 89
imp 2250 2308
imp 2309 89
imp 2310 89
imp 2212 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2210 2325
imp 2326 89
imp 2305 2327
imp 2328 89
= 240 1
imp 2329 2330
imp 2304 2331
+ 1908 1
= 2333 1179
imp 2334 89
all 2335
imp 2336 89
imp 2337 1306
+ 1179 1
= 2339 1085
imp 2340 89
all 2341
imp 2342 89
+ 1076 112
= 2344 1670
v n20
s 2346
= 169 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 396
all 2352
all 2353
s 1624
* 2355 5
s 2356
= 1046 2357
imp 2358 89
all 2359
imp 2360 89
* 1 2357
+ 2362 240
= 17 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2361 2368
imp 2369 89
imp 2370 89
imp 2354 2371
imp 2372 89
imp 2373 89
imp 372 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
= 169 2213
imp 2383 89
all 2384
imp 2385 89
imp 2386 396
all 2387
all 2388
* 2222 5
s 2390
= 239 2391
imp 2392 89
all 2393
imp 2394 89
* 1 2391
+ 2396 127
= 17 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2395 2402
imp 2403 89
imp 2404 89
imp 2389 2405
imp 2406 89
imp 2407 89
imp 372 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 1378
imp 2417 89
imp 2418 89
imp 2382 2419
imp 2420 89
imp 2421 89
imp 2345 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2343 2436
imp 2437 89
imp 2338 2438
imp 2439 89
imp 2337 191
imp 2416 1272
imp 2442 89
imp 2443 89
imp 2382 2444
imp 2445 89
imp 2446 89
imp 2345 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2343 2461
imp 2462 89
imp 2441 2463
imp 2464 89
imp 2465 104
imp 2440 2466
all 2467
+ 2006 1
= 2469 112
imp 2470 89
all 2471
imp 2472 89
imp 2473 1306
= 113 1048
imp 2475 89
all 2476
imp 2477 89
= 1312 1633
v n21
s 2480
= 169 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 396
all 2486
all 2487
s 2214
* 2489 5
s 2490
= 1046 2491
imp 2492 89
all 2493
imp 2494 89
* 1 2491
+ 2496 240
= 17 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2495 2502
imp 2503 89
imp 2504 89
imp 2488 2505
imp 2506 89
imp 2507 89
imp 372 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 1381
imp 2517 89
imp 2518 89
imp 2479 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2478 2533
imp 2534 89
imp 2474 2535
imp 2536 89
imp 2473 191
imp 2516 1406
imp 2539 89
imp 2540 89
imp 2479 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2478 2555
imp 2556 89
imp 2538 2557
imp 2558 89
imp 2559 104
imp 2537 2560
all 2561
all 2562
spec 1432 1187 1746
spec 2563 902 2564
spec 2468 127 2565
spec 2332 1 2566
mp 2198 2567 1746
mp 1721 2568 1746
mp 1756 2173 2569
intro 2570
= 1971 1565
imp 2572 89
all 2573
imp 2574 89
+ 1570 902
= 17 2576
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 2575 2581
imp 2582 89
imp 2583 89
imp 1561 2584
imp 2585 89
imp 2586 89
imp 372 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
= 1866 1910
imp 2596 89
all 2597
imp 2598 89
+ 1915 935
= 17 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
imp 2607 89
imp 1907 2608
imp 2609 89
imp 2610 89
imp 372 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
= 400 1910
imp 2620 89
all 2621
imp 2622 89
+ 1915 112
= 17 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2623 2629
imp 2630 89
imp 2631 89
imp 1907 2632
imp 2633 89
imp 2634 89
imp 372 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
= 457 1
imp 2643 2644
imp 2619 2645
= 400 2008
imp 2647 89
all 2648
imp 2649 89
+ 2013 112
= 17 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2650 2656
imp 2657 89
imp 2658 89
imp 2005 2659
imp 2660 89
imp 2661 89
imp 372 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 104
imp 2033 2671
all 2672
spec 567 1222 1746
spec 2673 240 2674
spec 2646 17 2675
mp 2595 2676 1746
mp 1590 2677 1746
mp 1755 2571 2678
intro 2679
= 1866 1087
imp 2681 89
all 2682
imp 2683 89
+ 1092 935
= 17 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2684 2690
imp 2691 89
imp 2692 89
imp 1083 2693
imp 2694 89
imp 2695 89
imp 372 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
= 1871 1050
imp 2705 89
all 2706
imp 2707 89
+ 1055 1036
= 17 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2708 2714
imp 2715 89
imp 2716 89
imp 1045 2717
imp 2718 89
imp 2719 89
imp 372 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
= 400 1050
imp 2729 89
all 2730
imp 2731 89
+ 1055 112
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2732 2738
imp 2739 89
imp 2740 89
imp 1045 2741
imp 2742 89
imp 2743 89
imp 372 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
= 494 1
imp 2752 2753
imp 2728 2754
= 239 1973
imp 2756 89
all 2757
imp 2758 89
+ 1978 127
= 17 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2759 2765
imp 2766 89
imp 2767 89
imp 1970 2768
imp 2769 89
imp 2770 89
imp 372 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
= 400 1973
imp 2780 89
all 2781
imp 2782 89
+ 1978 112
= 17 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2783 2789
imp 2790 89
imp 2791 89
imp 1970 2792
imp 2793 89
imp 2794 89
imp 372 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 104
imp 2779 2804
all 2805
spec 567 935 1746
spec 2806 457 2807
spec 2755 112 2808
mp 2704 2809 1746
mp 1554 2810 1746
mp 1754 2680 2811
intro 2812
mp 1722 1746 1746
intro 2814
intro 2815
mp 1724 1746 2816
intro 2817
dne 2818
mp 1722 2813 2819
intro 2820
mp 1721 1746 1746
intro 2822
intro 2823
mp 1724 1746 2824
intro 2825
dne 2826
mp 1721 2821 2827
intro 2828
mp 1725 1746 1746
intro 2830
intro 2831
mp 1727 1746 2832
intro 2833
dne 2834
mp 1725 2829 2835
intro 2836
mp 1608 1746 1746
intro 2838
intro 2839
mp 1727 1746 2840
intro 2841
dne 2842
mp 1608 2837 2843
intro 2844
mp 1728 1746 1746
intro 2846
intro 2847
mp 1730 1746 2848
intro 2849
dne 2850
mp 1728 2845 2851
intro 2852
mp 1590 1746 1746
intro 2854
intro 2855
mp 1730 1746 2856
intro 2857
dne 2858
mp 1590 2853 2859
intro 2860
mp 1731 1746 1746
intro 2862
intro 2863
mp 1733 1746 2864
intro 2865
dne 2866
mp 1731 2861 2867
intro 2868
mp 1554 1746 1746
intro 2870
intro 2871
mp 1733 1746 2872
intro 2873
dne 2874
mp 1554 2869 2875
intro 2876
mp 1734 2877 1746
mp 1753 1746 2878
intro 2879
gen 2880
mp 1736 1746 2881
intro 2882
dne 2883
mp 1751 1746 2884
intro 2885
gen 2886
mp 1739 1746 2887
intro 2888
dne 2889
mp 1749 1746 2890
intro 2891
gen 2892
mp 1742 1746 2893
intro 2894
dne 2895
mp 1747 1746 2896
intro 2897
gen 2898
mp 1745 1746 2899
intro 2900
dne 2901
intro 2902
intro 2903
intro 2904
intro 2905
intro 2906
gen 2907
gen 2908
gen 2909
gen 2910
gen 2911
gen 2912
intro 2913
intro 2914
intro 1746
mp 1529 2915 2916
intro 2917
imp 1305 89
= 1046 5
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
= 8 240
imp 2925 89
all 2926
imp 2927 89
imp 2924 2928
spec 571 112 1746
spec 2929 17 2930
mp 2919 2931 1746
= 400 1224
imp 2933 89
all 2934
imp 2935 89
+ 1229 112
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2936 2942
imp 2943 89
imp 2944 89
imp 1221 2945
imp 2946 89
imp 2947 89
imp 372 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
spec 1017 127 1746
= 112 17
= 127 112
imp 1146 89
all 2962
spec 1017 17 1746
= 240 127
= 69 193
imp 2966 89
all 2967
= 59 0
imp 2969 89
spec 198 59 1746
= 0 59
= 0 1
imp 2973 89
imp 592 2974
spec 189 0 1746
spec 2975 59 2976
= 428 148
imp 2978 89
all 2979
imp 2980 89
imp 592 2981
imp 782 2982
spec 599 5 1746
spec 2983 1 2984
= 400 1323
imp 2986 89
all 2987
imp 2988 89
+ 1328 112
= 17 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2989 2995
imp 2996 89
imp 2997 89
imp 1320 2998
imp 2999 89
imp 3000 89
imp 372 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 592
spec 1020 457 1746
spec 3010 5 3011
mp 1372 3012 1746
mp 588 2985 3013
= 400 1446
imp 3015 89
all 3016
imp 3017 89
+ 1451 112
= 17 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3018 3024
imp 3025 89
imp 3026 89
imp 1444 3027
imp 3028 89
imp 3029 89
imp 372 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 592
spec 1020 112 1746
spec 3039 1 3040
mp 1146 3041 1746
mp 592 3014 3042
mp 596 2977 3043
= 1 69
refl 59
law 3046
subst 3045 59 0 1746 3047
mp 2972 3044 3048
intro 3049
mp 2970 2971 3050
= 457 240
* 457 193
* 240 193
= 3053 3054
* 494 193
= 3056 3053
= 494 457
imp 3057 3058
* 902 193
= 3060 221
= 902 5
imp 3061 3062
all 3063
spec 229 457 1746
spec 3064 240 3065
spec 3059 1 3066
* 494 1
* 457 1
= 3068 3069
* 494 657
= 3071 1
* 69 457
* 240 69
* 657 494
= 3075 1
* 69 240
* 657 457
= 3078 1
* 17 240
* 5 3080
* 457 657
= 1 3082
= 3082 1
* 240 1789
* 457 1793
= 3086 1
* 240 17
* 5 3088
* 457 112
* 17 3090
= 3091 70
= 3069 1851
spec 66 240 1746
spec 3093 17 3094
refl 3089
law 3096
subst 3092 3088 3080 3095 3097
* 5 240
* 3099 17
* 17 457
* 3101 1
* 17 3069
= 3102 3103
spec 1819 240 1820
spec 3104 17 3105
* 240 5
* 3107 17
* 457 17
* 3109 112
= 3110 1807
spec 3093 5 3094
refl 3108
law 3113
subst 3111 3107 3099 3112 3114
= 1 3110
* 3109 1
* 457 70
= 3117 3118
* 494 5
* 3120 1
* 494 59
= 3121 3122
all 3123
spec 86 240 1746
spec 3124 5 3125
spec 3119 17 3126
subst 3116 3108 3085 3127 3114
subst 3087 3108 3100 3115 3128
subst 3087 3100 3089 3106 3129
subst 3087 3089 3081 3098 3130
= 3082 3069
refl 3074
law 3133
subst 3132 69 1789 1842 3134
subst 3084 3085 3081 3131 3135
subst 3083 3074 3081 3136 3134
* 1789 240
spec 1836 240 1837
= 3078 1851
refl 3077
law 3141
subst 3140 69 1789 1842 3142
subst 3079 3138 3081 3139 3143
subst 3079 3081 3074 3137 3144
= 1 3078
= 239 1446
imp 3147 89
all 3148
imp 3149 89
+ 1451 127
= 17 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
imp 3158 89
imp 1444 3159
imp 3160 89
imp 3161 89
imp 372 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
= 169 1047
imp 3171 89
all 3172
imp 3173 89
imp 3174 396
all 3175
all 3176
* 1562 5
s 3178
= 1530 3179
imp 3180 89
all 3181
imp 3182 89
* 1 3179
+ 3184 457
= 17 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3183 3190
imp 3191 89
imp 3192 89
imp 3177 3193
imp 3194 89
imp 3195 89
imp 372 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
+ 494 127
= 3205 902
= 1866 902
imp 3207 89
all 3208
imp 3209 89
imp 3210 2204
+ 902 1
= 3212 935
imp 3213 89
all 3214
imp 3215 89
+ 1179 112
= 3217 1084
imp 2779 2280
imp 3219 89
imp 3220 89
imp 2078 3221
imp 3222 89
imp 3223 89
imp 3218 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3216 3238
imp 3239 89
imp 3211 3240
imp 3241 89
= 1871 935
imp 3243 89
all 3244
imp 3245 89
= 457 0
imp 3246 3247
= 1616 1036
imp 3249 89
all 3250
imp 3251 89
= 1621 1047
* 59 1036
= 3254 17
imp 3255 89
imp 1146 3256
imp 3257 89
imp 3258 89
imp 1697 3259
imp 3260 89
imp 3261 89
imp 2156 3262
imp 3263 89
imp 3264 89
imp 3253 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3252 3279
imp 3280 89
imp 3248 3281
imp 3282 89
+ 902 240
= 3284 935
= 1023 1087
imp 3286 89
all 3287
imp 3288 89
+ 1092 494
= 17 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3289 3295
imp 3296 89
imp 3297 89
imp 1083 3298
imp 3299 89
imp 3300 89
imp 372 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
* 601 457
= 3310 127
imp 2956 3311
imp 3204 3312
imp 3309 3313
imp 3285 3314
imp 3283 3315
= 1959 1036
imp 3317 89
all 3318
imp 3319 89
= 494 0
imp 3320 3321
= 2206 1179
imp 3323 89
all 3324
imp 3325 89
= 2211 1076
= 1046 2391
imp 3328 89
all 3329
imp 3330 89
+ 2396 240
= 17 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 3331 3337
imp 3338 89
imp 3339 89
imp 2389 3340
imp 3341 89
imp 3342 89
imp 372 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
* 59 1179
= 3352 17
imp 3353 89
imp 1146 3354
imp 3355 89
imp 3356 89
imp 2274 3357
imp 3358 89
imp 3359 89
imp 3351 3360
imp 3361 89
imp 3362 89
imp 3327 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3326 3377
imp 3378 89
imp 3322 3379
imp 3380 89
+ 935 457
= 3382 1036
= 1971 1050
imp 3384 89
all 3385
imp 3386 89
+ 1055 902
= 17 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3387 3393
imp 3394 89
imp 3395 89
imp 1045 3396
imp 3397 89
imp 3398 89
imp 372 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
= 400 1189
imp 3408 89
all 3409
imp 3410 89
+ 1194 112
= 17 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3411 3417
imp 3418 89
imp 3419 89
imp 1186 3420
imp 3421 89
imp 3422 89
imp 372 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
* 59 494
= 3432 240
imp 3431 3433
imp 1112 3434
imp 3407 3435
imp 3383 3436
imp 3381 3437
all 3438
= 2050 1179
imp 3440 89
all 3441
imp 3442 89
= 902 0
imp 3443 3444
= 2339 1084
imp 3446 89
all 3447
imp 3448 89
= 2344 1038
= 169 2346
imp 3451 89
all 3452
imp 3453 89
imp 3454 396
all 3455
all 3456
* 1624 5
s 3458
= 1046 3459
imp 3460 89
all 3461
imp 3462 89
* 1 3459
+ 3464 240
= 17 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 3463 3470
imp 3471 89
imp 3472 89
imp 3457 3473
imp 3474 89
imp 3475 89
imp 372 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
* 59 1084
= 3485 17
imp 3486 89
imp 1146 3487
imp 3488 89
imp 3489 89
imp 2416 3490
imp 3491 89
imp 3492 89
imp 3484 3493
imp 3494 89
imp 3495 89
imp 3450 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3449 3510
imp 3511 89
imp 3445 3512
imp 3513 89
+ 1036 494
= 3515 1179
= 1046 1973
imp 3517 89
all 3518
imp 3519 89
+ 1978 240
= 17 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 3520 3526
imp 3527 89
imp 3528 89
imp 1970 3529
imp 3530 89
imp 3531 89
imp 372 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
= 239 1050
imp 3541 89
all 3542
imp 3543 89
+ 1055 127
= 17 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3544 3550
imp 3551 89
imp 3552 89
imp 1045 3553
imp 3554 89
imp 3555 89
imp 372 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3009 1148
imp 3564 3565
imp 3540 3566
imp 3516 3567
imp 3514 3568
all 3569
all 3570
+ 1048 1
= 3572 1084
imp 3573 89
all 3574
imp 3575 89
= 935 0
imp 3576 3577
+ 1084 1
= 3579 1047
imp 3580 89
all 3581
imp 3582 89
+ 1038 112
= 3584 1632
= 169 2480
imp 3586 89
all 3587
imp 3588 89
imp 3589 396
all 3590
all 3591
* 2214 5
s 3593
= 1046 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 240
= 17 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
imp 3607 89
imp 3592 3608
imp 3609 89
imp 3610 89
imp 372 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
= 239 3459
imp 3620 89
all 3621
imp 3622 89
+ 3464 127
= 17 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3623 3629
imp 3630 89
imp 3631 89
imp 3457 3632
imp 3633 89
imp 3634 89
imp 372 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
* 59 1047
= 3644 17
imp 3645 89
imp 1146 3646
imp 3647 89
imp 3648 89
imp 3643 3649
imp 3650 89
imp 3651 89
imp 3619 3652
imp 3653 89
imp 3654 89
imp 3585 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3583 3669
imp 3670 89
imp 3578 3671
imp 3672 89
imp 1146 2276
imp 2779 3674
imp 2078 3675
imp 3218 3676
imp 3673 3677
all 3678
all 3679
all 3680
+ 1900 1
= 3682 1047
imp 3683 89
all 3684
imp 3685 89
imp 3686 1028
+ 1047 1
= 3688 1076
imp 3689 89
all 3690
imp 3691 89
+ 1632 112
= 3693 1662
v n22
= 169 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 396
all 3700
all 3701
* 2347 5
s 3703
= 1046 3704
imp 3705 89
all 3706
imp 3707 89
* 1 3704
+ 3709 240
= 17 3710
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
imp 3708 3715
imp 3716 89
imp 3717 89
imp 3702 3718
imp 3719 89
imp 3720 89
imp 372 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
= 239 3594
imp 3730 89
all 3731
imp 3732 89
+ 3599 127
= 17 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3733 3739
imp 3740 89
imp 3741 89
imp 3592 3742
imp 3743 89
imp 3744 89
imp 372 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 1152
imp 3754 89
imp 3755 89
imp 3729 3756
imp 3757 89
imp 3758 89
imp 3694 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3692 3773
imp 3774 89
imp 3687 3775
imp 3776 89
imp 1697 1252
imp 2156 3778
imp 3253 3779
imp 3777 3780
all 3781
all 3782
all 3783
all 3784
+ 1670 1
= 3786 457
imp 3787 89
all 3788
imp 3789 89
imp 3790 1028
= 1030 1038
imp 3792 89
all 3793
imp 3794 89
= 1035 1623
v n23
= 169 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 396
all 3802
all 3803
* 2481 5
s 3805
= 1046 3806
imp 3807 89
all 3808
imp 3809 89
* 1 3806
+ 3811 240
= 17 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3810 3817
imp 3818 89
imp 3819 89
imp 3804 3820
imp 3821 89
imp 3822 89
imp 372 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 1155
imp 3832 89
imp 3833 89
imp 3796 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3795 3848
imp 3849 89
imp 3791 3850
imp 3851 89
= 1177 1076
imp 3351 1253
imp 3853 3854
imp 3852 3855
all 3856
all 3857
all 3858
all 3859
all 3860
spec 1262 902 1746
spec 3861 494 3862
spec 3785 240 3863
spec 3681 127 3864
spec 3571 112 3865
spec 3439 17 3866
spec 3316 5 3867
mp 3242 3868 1746
mp 3206 3869 1746
mp 3204 3870 1746
mp 1348 3871 1746
mp 3170 3872 1746
subst 3146 3077 112 3873 3142
subst 1756 3077 3074 3145 3874
imp 3210 3247
imp 2779 3259
imp 3877 89
imp 3878 89
imp 2078 3879
imp 3880 89
imp 3881 89
imp 3218 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3216 3896
imp 3897 89
imp 3876 3898
imp 3899 89
imp 3246 3321
imp 1697 3357
imp 3902 89
imp 3903 89
imp 2156 3904
imp 3905 89
imp 3906 89
imp 3253 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3252 3921
imp 3922 89
imp 3901 3923
imp 3924 89
* 601 494
= 3926 127
imp 2956 3927
imp 3204 3928
imp 3309 3929
imp 3285 3930
imp 3925 3931
imp 3320 3444
imp 2274 3490
imp 3934 89
imp 3935 89
imp 3351 3936
imp 3937 89
imp 3938 89
imp 3327 3939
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
imp 3326 3953
imp 3954 89
imp 3933 3955
imp 3956 89
= 1147 240
imp 3431 3958
imp 1112 3959
imp 3407 3960
imp 3383 3961
imp 3957 3962
all 3963
imp 3443 3577
imp 2416 3649
imp 3966 89
imp 3967 89
imp 3484 3968
imp 3969 89
imp 3970 89
imp 3450 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3449 3985
imp 3986 89
imp 3965 3987
imp 3988 89
imp 3009 2276
imp 3564 3990
imp 3540 3991
imp 3516 3992
imp 3989 3993
all 3994
all 3995
= 1036 0
imp 3576 3997
* 59 1076
= 3999 17
imp 4000 89
imp 1146 4001
imp 4002 89
imp 4003 89
imp 3643 4004
imp 4005 89
imp 4006 89
imp 3619 4007
imp 4008 89
imp 4009 89
imp 3585 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 3583 4024
imp 4025 89
imp 3998 4026
imp 4027 89
imp 1146 3255
imp 2779 4029
imp 2078 4030
imp 3218 4031
imp 4028 4032
all 4033
all 4034
all 4035
spec 3785 457 3863
spec 4036 127 4037
spec 3996 112 4038
spec 3964 17 4039
spec 3932 5 4040
mp 3900 4041 1746
mp 3206 4042 1746
mp 3204 4043 1746
mp 1348 4044 1746
mp 3170 4045 1746
subst 3076 112 3074 3875 4046
* 5 3101
= 1 3075
* 1789 457
spec 1836 457 1837
* 1 494
= 3075 4052
refl 3073
law 4054
subst 4053 69 1789 1842 4055
subst 3076 4050 4048 4051 4056
subst 4049 3073 4048 4057 4055
* 457 1789
* 494 1793
= 4060 1
* 5 3109
* 494 112
* 17 4063
= 4064 70
= 3068 4052
spec 66 457 1746
spec 4066 17 4067
refl 4062
law 4069
subst 4065 3109 3101 4068 4070
* 5 457
* 4072 17
* 17 494
* 4074 1
* 17 3068
= 4075 4076
spec 1819 457 1820
spec 4077 17 4078
* 457 5
* 4080 17
* 494 17
* 4082 112
= 4083 1807
spec 4066 5 4067
refl 4081
law 4086
subst 4084 4080 4072 4085 4087
= 1 4083
* 4082 1
* 494 70
= 4090 4091
* 902 5
* 4093 1
* 902 59
= 4094 4095
all 4096
spec 86 457 1746
spec 4097 5 4098
spec 4092 17 4099
subst 4089 4081 4059 4100 4087
subst 4061 4081 4073 4088 4101
subst 4061 4073 4062 4079 4102
subst 4061 4062 4048 4071 4103
= 3071 3068
* 457 69
refl 4106
law 4107
subst 4105 69 1789 1842 4108
subst 3072 4059 4048 4104 4109
subst 3072 4048 3073 4058 4110
subst 3072 3073 3074 4047 4111
subst 3070 69 193 1746 4112
mp 3055 3067 4113
mp 3052 1746 4114
intro 4115
gen 4116
mp 2968 3051 4117
intro 4118
dne 4119
mp 2965 1746 4120
intro 4121
gen 4122
mp 2963 2964 4123
intro 4124
dne 4125
mp 2961 1746 4126
intro 4127
gen 4128
mp 2958 2959 4129
intro 4130
dne 4131
mp 2960 1746 4132
intro 4133
gen 4134
mp 2958 2959 4135
intro 4136
dne 4137
mp 37 1746 4138
intro 4139
gen 4140
mp 1310 2932 4141
intro 4142
dne 4143
mp 104 1746 4144
intro 4145
= 17 1
= 1 5
= 1046 127
imp 4149 89
all 4150
imp 4151 89
imp 4152 191
= 128 240
imp 4154 89
all 4155
imp 4156 89
+ 494 112
= 4158 902
= 1046 3179
imp 4160 89
all 4161
imp 4162 89
+ 3184 240
= 17 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4163 4169
imp 4170 89
imp 4171 89
imp 3177 4172
imp 4173 89
imp 4174 89
imp 372 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
= 239 1323
imp 4184 89
all 4185
imp 4186 89
+ 1328 127
= 17 4188
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
imp 4187 4193
imp 4194 89
imp 4195 89
imp 1320 4196
imp 4197 89
imp 4198 89
imp 372 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 1272
imp 4208 89
imp 4209 89
imp 4183 4210
imp 4211 89
imp 4212 89
imp 4159 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4157 4227
imp 4228 89
imp 4153 4229
imp 4230 89
imp 4231 191
imp 4152 4232
= 1530 17
imp 4234 89
all 4235
imp 4236 89
imp 4237 191
= 25 457
imp 4239 89
all 4240
imp 4241 89
= 1177 935
= 1046 1087
imp 4244 89
all 4245
imp 4246 89
+ 1092 240
= 17 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4247 4253
imp 4254 89
imp 4255 89
imp 1083 4256
imp 4257 89
imp 4258 89
imp 372 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 1275
imp 4268 89
imp 4269 89
imp 4243 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4242 4284
imp 4285 89
imp 4238 4286
imp 4287 89
imp 4288 191
imp 4237 4289
all 4290
spec 1300 112 1746
spec 4291 17 4292
spec 4233 1 4293
mp 1305 4294 1746
mp 1427 4295 1746
refl 1
law 4297
subst 4148 1 0 4296 4298
spec 4233 5 4293
mp 1305 4300 1746
mp 1402 4301 1746
subst 4147 0 1 4299 4302
mp 104 1746 4303
intro 4304
mp 2919 4146 4305
intro 4306
dne 4307
intro 4308
intro 4309
gen 4310
gen 4311
gen 4312
gen 4313
mp 1433 2918 4314
intro 4315
mp 1268 1746 1746
intro 4317
intro 4318
mp 1295 1746 4319
intro 4320
dne 4321
mp 1267 4322 1746
intro 4323
intro 4324
gen 4325
gen 4326
gen 4327
mp 1301 4316 4328
intro 4329
mp 1173 1746 1746
intro 4331
intro 4332
mp 1175 1746 4333
intro 4334
dne 4335
spec 1032 112 1746
mp 1178 4337 1746
intro 4338
mp 1034 4336 4339
= 3077 112
= 3078 127
* 127 112
* 4343 494
= 4344 240
* 240 127
* 4346 902
= 4347 457
* 457 240
* 4349 935
= 4350 1
= 1866 1050
imp 4352 89
all 4353
imp 4354 89
+ 1055 935
= 17 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 4355 4361
imp 4362 89
imp 4363 89
imp 1045 4364
imp 4365 89
imp 4366 89
imp 372 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
= 1871 1973
imp 4376 89
all 4377
imp 4378 89
+ 1978 1036
= 17 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4379 4385
imp 4386 89
imp 4387 89
imp 1970 4388
imp 4389 89
imp 4390 89
imp 372 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 2803 2753
imp 4399 4400
= 400 1672
imp 4402 89
all 4403
imp 4404 89
+ 1677 112
= 17 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 4405 4411
imp 4412 89
imp 4413 89
imp 1669 4414
imp 4415 89
imp 4416 89
imp 372 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 104
imp 1697 4426
all 4427
spec 567 1036 1746
spec 4428 457 4429
spec 4401 17 4430
mp 4375 4431 1746
mp 1075 4432 1746
subst 1768 457 17 4433 1770
* 1766 935
= 4435 112
= 1971 1087
imp 4437 89
all 4438
imp 4439 89
+ 1092 902
= 17 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4440 4446
imp 4447 89
imp 4448 89
imp 1083 4449
imp 4450 89
imp 4451 89
imp 372 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 2752 2644
imp 4375 4461
spec 2806 240 2807
spec 4462 5 4463
mp 4460 4464 1746
mp 1112 4465 1746
subst 1858 240 5 4466 1860
* 70 935
= 4468 112
= 1023 1323
imp 4470 89
all 4471
imp 4472 89
+ 1328 494
= 17 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4473 4479
imp 4480 89
imp 4481 89
imp 1320 4482
imp 4483 89
imp 4484 89
imp 372 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
= 1971 3179
imp 4494 89
all 4495
imp 4496 89
+ 3184 902
= 17 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4497 4503
imp 4504 89
imp 4505 89
imp 3177 4506
imp 4507 89
imp 4508 89
imp 372 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
= 400 3179
imp 4518 89
all 4519
imp 4520 89
+ 3184 112
= 17 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4521 4527
imp 4528 89
imp 4529 89
imp 3177 4530
imp 4531 89
imp 4532 89
imp 372 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 2330
imp 4517 4542
= 400 1087
imp 4544 89
all 4545
imp 4546 89
+ 1092 112
= 17 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4547 4553
imp 4554 89
imp 4555 89
imp 1083 4556
imp 4557 89
imp 4558 89
imp 372 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 104
imp 1112 4568
all 4569
spec 567 494 1746
spec 4570 127 4571
spec 4543 1 4572
mp 4493 4573 1746
imp 800 396
all 4575
all 4576
* 261 5
s 4578
= 239 4579
imp 4580 89
all 4581
imp 4582 89
* 1 4579
+ 4584 127
= 17 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4583 4590
imp 4591 89
imp 4592 89
imp 4577 4593
imp 4594 89
imp 4595 89
imp 372 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
+ 935 494
= 1035 4605
+ 1 127
+ 1 902
= 4607 4608
= 127 902
imp 4609 4610
+ 1 240
= 4612 13
= 240 5
imp 4613 4614
all 4615
spec 46 112 1746
spec 4616 494 4617
spec 4611 935 4618
+ 1036 127
= 4620 1
+ 1036 902
= 1 4622
refl 4605
law 4624
subst 4623 4605 1036 1746 4625
subst 4621 1036 4605 4626 1746
mp 4606 4619 4627
subst 4604 112 494 4628 1746
mp 3009 4574 4629
subst 1774 127 1 4630 1776
subst 4469 1 127 4631 1746
subst 4436 5 240 4467 4632
subst 4351 17 457 4434 4633
intro 4634
mp 1148 1746 1746
intro 4636
intro 4637
mp 1150 1746 4638
intro 4639
dne 4640
mp 1148 4635 4641
intro 4642
mp 1146 1746 1746
intro 4644
intro 4645
mp 1150 1746 4646
intro 4647
dne 4648
mp 1146 4643 4649
intro 4650
mp 1151 1746 1746
intro 4652
intro 4653
mp 1153 1746 4654
intro 4655
dne 4656
mp 1151 4651 4657
intro 4658
mp 1112 1746 1746
intro 4660
intro 4661
mp 1153 1746 4662
intro 4663
dne 4664
mp 1112 4659 4665
intro 4666
mp 1154 1746 1746
intro 4668
intro 4669
mp 1156 1746 4670
intro 4671
dne 4672
mp 1154 4667 4673
intro 4674
mp 1075 1746 1746
intro 4676
intro 4677
mp 1156 1746 4678
intro 4679
dne 4680
mp 1075 4675 4681
intro 4682
mp 1157 1746 1746
intro 4684
intro 4685
mp 1159 1746 4686
intro 4687
dne 4688
mp 1157 4683 4689
intro 4690
mp 1037 1746 1746
intro 4692
intro 4693
mp 1159 1746 4694
intro 4695
dne 4696
mp 1037 4691 4697
intro 4698
mp 1160 4699 1746
mp 4348 1746 4700
intro 4701
gen 4702
mp 1162 1746 4703
intro 4704
dne 4705
mp 4345 1746 4706
intro 4707
gen 4708
mp 1165 1746 4709
intro 4710
dne 4711
mp 4342 1746 4712
intro 4713
gen 4714
mp 1168 1746 4715
intro 4716
dne 4717
mp 4341 1746 4718
intro 4719
gen 4720
mp 1171 4340 4721
intro 4722
dne 4723
intro 4724
intro 4725
intro 4726
intro 4727
intro 4728
gen 4729
gen 4730
gen 4731
gen 4732
gen 4733
gen 4734
gen 4735
mp 1263 4330 4736
intro 4737
imp 493 592
all 4739
imp 1020 4740
all 4741
imp 424 592
all 4743
ind 1020
spec 426 1 1746
mp 424 4746 1746
subst 4148 1 51 4747 4298
spec 432 0 1746
subst 592 51 1 4748 4749
intro 4750
gen 4751
mp 4744 4745 4752
= 169 1022
imp 4754 89
all 4755
imp 4756 89
imp 4757 396
all 4758
all 4759
s 241
* 4761 5
s 4762
= 400 4763
imp 4764 89
all 4765
imp 4766 89
* 1 4763
+ 4768 112
= 17 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
imp 4767 4774
imp 4775 89
imp 4776 89
imp 4760 4777
imp 4778 89
imp 4779 89
imp 372 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
= 5 266
imp 4789 89
imp 1146 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4788 4795
spec 538 5 1746
spec 4796 1 4797
mp 493 4798 1746
= 1 17
refl 5
law 4801
subst 4800 5 529 1746 4802
= 428 261
imp 4804 89
all 4805
imp 4806 89
= 428 238
imp 4808 89
all 4809
imp 4810 89
= 428 246
imp 4812 89
all 4813
imp 4814 89
imp 592 4815
imp 4811 4816
spec 599 168 1746
spec 4817 1 4818
spec 432 17 1746
mp 4807 4819 4820
imp 1146 592
spec 4822 1 1746
mp 528 4823 1746
mp 592 4821 4824
subst 592 529 5 4803 4825
intro 4826
mp 530 1746 1746
intro 4828
intro 4829
mp 532 1746 4830
intro 4831
dne 4832
mp 530 4827 4833
intro 4834
mp 528 1746 1746
intro 4836
intro 4837
mp 532 1746 4838
intro 4839
dne 4840
mp 528 4835 4841
intro 4842
mp 533 4843 1746
mp 588 1746 4844
intro 4845
gen 4846
mp 535 4799 4847
intro 4848
dne 4849
intro 4850
gen 4851
intro 4852
gen 4853
mp 4742 4753 4854
mp 1021 4738 4855
intro 4856
imp 493 89
all 4858
imp 4859 89
imp 1017 4860
all 4861
imp 424 89
all 4863
imp 4864 89
ind 1017
spec 4863 51 1746
mp 584 4867 1746
intro 4868
mp 4865 4866 4869
imp 4788 89
all 4871
imp 4872 89
spec 4871 58 1746
* 241 112
s 4875
+ 4876 1
= 4877 4763
imp 4878 89
all 4879
imp 4880 89
+ 4768 4875
= 17 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4881 4887
imp 4888 89
imp 4889 89
imp 4760 4890
imp 4891 89
imp 4892 89
imp 372 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 528 4901
spec 1013 5 1746
spec 4902 1 4903
mp 984 4904 1746
mp 1011 4874 4905
intro 4906
mp 4873 1746 4907
intro 4908
gen 4909
mp 1016 1746 4910
intro 4911
dne 4912
intro 4913
gen 4914
mp 4862 4870 4915
mp 1018 4857 4916
intro 4917
* 241 127
s 4919
+ 4920 1
= 4921 4763
imp 4922 89
all 4923
imp 4924 89
+ 4768 4919
= 17 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4925 4931
imp 4932 89
imp 4933 89
imp 4760 4934
imp 4935 89
imp 4936 89
imp 372 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
* 458 240
s 4946
+ 4947 1
= 4948 1481
imp 4949 89
all 4950
imp 4951 89
+ 1486 4946
= 17 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 4952 4958
imp 4959 89
imp 4960 89
imp 1478 4961
imp 4962 89
imp 4963 89
imp 372 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
= 7 685
imp 4973 89
all 4974
imp 4975 89
* 1 685
+ 4977 5
= 457 4978
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4976 4983
imp 4984 89
imp 4985 307
imp 1475 4986
all 4987
all 4988
imp 4989 89
imp 4960 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
s 1022
* 4998 5
s 4999
= 400 5000
imp 5001 89
all 5002
imp 5003 89
* 1 5000
+ 5005 112
= 17 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 5004 5011
imp 5012 89
= 169 1187
imp 5014 89
all 5015
imp 5016 89
imp 815 307
imp 5017 5018
all 5019
all 5020
imp 5021 89
imp 5013 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
* 261 17
= 935 904
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 901 5036
imp 5037 89
imp 5038 307
imp 895 5039
all 5040
all 5041
imp 5042 89
imp 891 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
all 5051
all 5052
spec 927 5 1746
spec 5053 1 5054
spec 925 261 5055
spec 5030 5031 5056
imp 5017 396
all 5058
all 5059
* 1022 457
s 5061
+ 5062 1
= 5063 5000
imp 5064 89
all 5065
imp 5066 89
+ 5005 5061
= 17 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5067 5073
imp 5074 89
imp 5075 89
imp 5060 5076
imp 5077 89
imp 5078 89
imp 372 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
= 169 1321
imp 5088 89
all 5089
imp 5090 89
imp 5091 396
all 5092
all 5093
* 1222 494
s 5095
+ 5096 1
s 1222
* 5098 5
s 5099
= 5097 5100
imp 5101 89
all 5102
imp 5103 89
* 1 5100
+ 5105 5095
= 17 5106
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 5104 5111
imp 5112 89
imp 5113 89
imp 5094 5114
imp 5115 89
imp 5116 89
imp 372 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
= 112 365
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 363 5130
imp 5131 89
= 240 300
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 298 5137
imp 5138 89
= 240 388
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 386 5144
imp 5145 89
imp 5139 5146
imp 5017 5147
all 5148
all 5149
= 112 5068
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 5067 5155
imp 5156 89
imp 5157 89
imp 5150 5158
imp 5159 89
imp 5160 89
imp 5132 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
spec 5123 5 1746
spec 5164 1 1746
* 51 112
s 5169
= 357 5170
imp 5171 89
all 5172
imp 5173 89
* 1 5170
+ 5175 51
= 127 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5174 5181
imp 5182 89
= 428 458
imp 5184 89
all 5185
imp 5186 89
= 428 1022
imp 5188 89
all 5189
imp 5190 89
* 51 127
s 5192
= 7 5193
imp 5194 89
all 5195
imp 5196 89
* 1 5193
+ 5198 5
= 240 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5197 5204
imp 5205 89
* 51 17
s 5207
= 7 5208
imp 5209 89
all 5210
imp 5211 89
* 1 5208
+ 5213 5
= 112 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5212 5219
imp 5220 89
imp 5206 5221
imp 5191 5222
spec 4988 0 1746
spec 5223 51 5224
spec 432 240 1746
mp 5187 5225 5226
mp 5183 5227 1746
mp 372 1746 5228
= 5 494
imp 5230 89
* 380 240
s 5232
= 379 5233
imp 5234 89
all 5235
imp 5236 89
* 1 5233
+ 5238 377
= 457 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5237 5244
imp 5245 89
+ 380 1
= 5247 1222
imp 5248 89
all 5249
imp 5250 89
s 261
+ 5252 1
= 5253 1187
imp 5254 89
all 5255
imp 5256 89
* 5252 457
s 5258
= 7 5259
imp 5260 89
all 5261
imp 5262 89
* 1 5259
+ 5264 5
= 494 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5263 5270
imp 5271 89
* 5252 127
s 5273
= 7 5274
imp 5275 89
all 5276
imp 5277 89
* 1 5274
+ 5279 5
= 240 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5278 5285
imp 5286 89
imp 5272 5287
imp 5257 5288
imp 911 4985
imp 5091 5290
all 5291
spec 5292 6 1746
spec 5289 58 5293
= 400 5
imp 5295 89
all 5296
imp 5297 89
= 5253 6
imp 5299 89
all 5300
imp 5301 89
imp 5298 5302
spec 175 6 1746
spec 5303 494 5304
mp 1116 5305 1746
mp 5251 5294 5306
= 400 935
imp 5308 89
all 5309
imp 5310 89
* 261 457
s 5312
= 7 5313
imp 5314 89
all 5315
imp 5316 89
* 1 5313
+ 5318 5
= 494 5319
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 5317 5324
imp 5325 89
+ 4579 1
= 5327 5259
imp 5328 89
all 5329
imp 5330 89
+ 5264 4578
= 494 5332
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 5331 5337
imp 5338 89
imp 5326 5339
imp 5311 5340
* 380 494
s 5342
= 379 5343
imp 5344 89
all 5345
imp 5346 89
* 1 5343
+ 5348 377
= 902 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 5347 5354
imp 5355 89
imp 911 5356
imp 1218 5357
all 5358
spec 5359 5 1746
spec 5341 1 5360
mp 1116 5361 1746
all 5292
= 169 1562
imp 5364 89
all 5365
imp 5366 89
imp 5367 945
all 5368
all 5369
= 400 1187
imp 5371 89
all 5372
imp 5373 89
imp 348 5326
imp 5374 5375
imp 5370 5376
= 169 1085
imp 5378 89
all 5379
imp 5380 89
* 168 935
s 5382
= 7 5383
imp 5384 89
all 5385
imp 5386 89
* 1 5383
+ 5388 5
= 1036 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5387 5394
imp 5395 89
imp 5396 911
imp 5381 5397
all 5398
all 5399
imp 4985 911
imp 5091 5401
imp 5400 5402
all 5403
* 168 1036
s 5405
= 7 5406
imp 5407 89
all 5408
imp 5409 89
* 1 5406
+ 5411 5
= 1179 5412
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 5410 5417
imp 5418 89
imp 5419 944
imp 800 5420
all 5421
all 5422
imp 815 944
imp 952 5424
imp 5423 5425
all 5426
all 5427
* 168 1179
s 5429
= 7 5430
imp 5431 89
all 5432
imp 5433 89
* 1 5430
+ 5435 5
= 1084 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5434 5441
imp 5442 89
= 1036 808
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 806 5448
imp 5449 89
imp 5443 5450
imp 800 5451
all 5452
all 5453
= 902 856
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
imp 854 5459
imp 5460 89
imp 5461 5396
imp 952 5462
imp 5454 5463
all 5464
all 5465
all 5466
* 168 1084
s 5468
= 7 5469
imp 5470 89
all 5471
imp 5472 89
* 1 5469
+ 5474 5
= 1047 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
imp 5482 815
imp 800 5483
all 5484
all 5485
imp 959 5419
imp 952 5487
imp 5486 5488
all 5489
all 5490
all 5491
all 5492
= 1076 937
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
imp 934 5498
imp 5499 89
imp 5500 815
imp 800 5501
all 5502
all 5503
= 1084 808
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 806 5509
imp 5510 89
imp 959 5511
imp 952 5512
imp 5504 5513
all 5514
all 5515
all 5516
all 5517
all 5518
spec 968 240 1746
spec 5519 127 5520
spec 5493 112 5521
spec 5467 17 5522
spec 5428 1022 5523
spec 5404 5 5524
spec 5377 1 5525
mp 5363 5526 1746
mp 1475 5527 1746
mp 307 5528 1746
mp 4985 5362 5529
mp 5246 5307 5530
intro 5531
= 25 902
imp 5533 89
all 5534
imp 5535 89
imp 4147 89
imp 5537 5298
imp 121 5538
spec 210 5 1746
spec 5539 494 5540
= 400 6
imp 5542 89
all 5543
imp 5544 89
imp 5545 121
spec 615 5 1746
spec 5546 494 5547
mp 1475 5548 1746
mp 5536 5541 5549
mp 5231 5550 1746
mp 1116 5532 5551
mp 395 1746 5552
intro 5553
* 6 17
s 5555
+ 5556 1
s 6
* 5558 127
s 5559
= 5557 5560
imp 5561 89
all 5562
imp 5563 89
* 1 5560
+ 5565 5555
= 240 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5564 5571
imp 5572 89
subst 4800 5 494 1746 4802
+ 1189 1
s 1187
* 5576 127
s 5577
= 5575 5578
imp 5579 89
all 5580
imp 5581 89
* 1 5578
+ 5583 1188
= 240 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5582 5589
imp 5590 89
* 1222 112
s 5592
= 7 5593
imp 5594 89
all 5595
imp 5596 89
* 1 5593
+ 5598 5
= 127 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5597 5604
imp 5605 89
= 1023 5593
imp 5607 89
all 5608
imp 5609 89
+ 5598 494
= 127 5611
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 5610 5616
imp 5617 89
* 1187 127
s 5619
= 1971 5620
imp 5621 89
all 5622
imp 5623 89
* 1 5620
+ 5625 902
= 240 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5624 5631
imp 5632 89
= 7 5620
imp 5634 89
all 5635
imp 5636 89
+ 5625 5
= 240 5638
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
imp 5637 5643
imp 5644 89
imp 5645 2753
imp 5633 5646
* 1321 240
s 5648
= 169 5649
imp 5650 89
all 5651
imp 5652 89
* 1 5649
+ 5654 17
= 457 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5653 5660
imp 5661 89
= 7 5649
imp 5663 89
all 5664
imp 5665 89
+ 5654 5
= 457 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5666 5672
imp 5673 89
imp 5674 104
imp 5662 5675
all 5676
= 169 5313
imp 5678 89
all 5679
imp 5680 89
+ 5318 17
= 494 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5681 5687
imp 5688 89
imp 5326 104
imp 5689 5690
all 5691
all 5692
= 902 329
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 327 5698
imp 5699 89
= 902 341
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 340 5705
imp 5706 89
imp 5707 104
imp 5700 5708
all 5709
all 5710
all 5711
spec 354 112 1746
spec 5712 17 5713
spec 5693 494 5714
spec 5677 457 5715
spec 5647 1 5716
* 1222 240
s 5718
= 1023 5719
imp 5720 89
all 5721
imp 5722 89
* 1 5719
+ 5724 494
= 457 5725
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 5723 5730
imp 5731 89
= 1971 1222
imp 5733 89
all 5734
imp 5735 89
= 1866 1187
imp 5737 89
all 5738
imp 5739 89
* 1187 457
s 5741
= 7 5742
imp 5743 89
all 5744
imp 5745 89
* 1 5742
+ 5747 5
= 494 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5746 5753
imp 5754 89
imp 5755 5645
imp 5740 5756
spec 5292 494 1746
spec 5757 457 5758
spec 92 1022 1746
mp 5736 5759 5760
mp 5732 5761 1746
mp 5618 5717 5762
= 169 729
imp 5764 89
all 5765
imp 5766 89
* 1 729
+ 5768 17
= 240 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5767 5774
imp 5775 89
subst 5776 5 494 1746 1746
mp 5606 5763 5777
subst 5591 457 1 5778 1746
subst 5573 494 5 5574 5779
mp 395 1746 5780
intro 5781
mp 5231 5554 5782
intro 5783
dne 5784
intro 5785
intro 5786
gen 5787
gen 5788
mp 1478 1746 5789
mp 4960 5790 1746
intro 5791
mp 4963 5229 5792
intro 5793
mp 4966 5168 5794
intro 5795
mp 5166 5167 5796
intro 5797
intro 5798
mp 4989 1746 1746
intro 5800
intro 5801
mp 4991 1746 5802
intro 5803
dne 5804
mp 4989 5799 5805
intro 5806
mp 4960 1746 1746
intro 5808
intro 5809
mp 4991 1746 5810
intro 5811
dne 5812
mp 4960 5807 5813
intro 5814
mp 4992 5815 1746
mp 5125 1746 5816
intro 5817
gen 5818
mp 4994 1746 5819
intro 5820
dne 5821
mp 5087 1746 5822
intro 5823
gen 5824
mp 4997 5057 5825
intro 5826
dne 5827
intro 5828
mp 891 1746 1746
intro 5830
intro 5831
mp 974 1746 5832
intro 5833
dne 5834
mp 891 5829 5835
intro 5836
mp 972 1746 1746
intro 5838
intro 5839
mp 974 1746 5840
intro 5841
dne 5842
mp 972 5837 5843
intro 5844
mp 975 1746 1746
intro 5846
intro 5847
mp 977 1746 5848
intro 5849
dne 5850
mp 975 5845 5851
intro 5852
mp 372 1746 1746
intro 5854
intro 5855
mp 977 1746 5856
intro 5857
dne 5858
mp 372 5853 5859
intro 5860
mp 978 5861 1746
mp 4972 1746 5862
intro 5863
gen 5864
mp 980 1746 5865
intro 5866
dne 5867
mp 4945 1746 5868
intro 5869
gen 5870
mp 983 1746 5871
intro 5872
dne 5873
intro 5874
gen 5875
gen 5876
mp 1014 4918 5877
intro 5878
* 261 494
s 5880
= 7 5881
imp 5882 89
all 5883
imp 5884 89
* 1 5881
+ 5886 5
= 902 5887
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 5885 5892
imp 5893 89
imp 5894 89
all 5895
imp 944 89
all 5897
imp 5898 89
= 1036 300
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 298 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
all 5909
spec 455 457 1746
spec 5910 240 5911
spec 5899 5 5912
= 169 5881
imp 5914 89
all 5915
imp 5916 89
+ 5886 17
= 902 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5917 5923
imp 5924 89
* 238 902
s 5926
= 7 5927
imp 5928 89
all 5929
imp 5930 89
* 1 5927
+ 5932 5
= 935 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 5931 5938
imp 5939 89
= 169 688
imp 5941 89
all 5942
imp 5943 89
* 1 688
+ 5945 17
= 457 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5944 5951
imp 5952 89
= 7 688
imp 5954 89
all 5955
imp 5956 89
+ 5945 5
= 457 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5957 5963
imp 5964 89
* 238 457
s 5966
= 169 5967
imp 5968 89
all 5969
imp 5970 89
* 1 5967
+ 5972 17
= 494 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5971 5978
imp 5979 89
= 7 5967
imp 5981 89
all 5982
imp 5983 89
+ 5972 5
= 494 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 5984 5990
imp 5991 89
imp 5992 104
imp 5980 5993
* 241 494
s 5995
= 169 5996
imp 5997 89
all 5998
imp 5999 89
* 1 5996
+ 6001 17
= 902 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6000 6007
imp 6008 89
= 7 5996
imp 6010 89
all 6011
imp 6012 89
+ 6001 5
= 902 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6013 6019
imp 6020 89
imp 6021 104
imp 6009 6022
all 6023
* 261 902
s 6025
= 169 6026
imp 6027 89
all 6028
imp 6029 89
* 1 6026
+ 6031 17
= 935 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6030 6037
imp 6038 89
= 7 6026
imp 6040 89
all 6041
imp 6042 89
+ 6031 5
= 935 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6043 6049
imp 6050 89
imp 6051 104
imp 6039 6052
all 6053
all 6054
= 1036 329
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 327 6060
imp 6061 89
= 1036 341
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 340 6067
imp 6068 89
imp 6069 104
imp 6062 6070
all 6071
all 6072
all 6073
spec 354 240 1746
spec 6074 127 6075
spec 6055 17 6076
spec 6024 1 6077
spec 5994 5 6078
= 400 127
imp 6080 89
all 6081
imp 6082 89
imp 5940 5992
imp 1437 6084
imp 895 5397
all 6086
spec 6087 17 1746
spec 6085 1 6088
mp 6083 6089 1746
mp 5894 6090 1746
mp 5965 6079 6091
mp 5953 6092 1746
subst 5940 1 5 6093 1746
mp 5925 1746 6094
intro 6095
gen 6096
mp 5896 5913 6097
intro 6098
dne 6099
intro 6100
intro 6101
intro 6102
gen 6103
gen 6104
gen 6105
gen 6106
gen 6107
gen 6108
gen 6109
mp 969 5879 6110
intro 6111
imp 672 631
imp 592 6113
all 6114
+ 240 17
+ 6116 1
= 6117 5
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 6115 6122
imp 6123 89
imp 6124 89
imp 592 6125
imp 6126 89
imp 6127 89
all 6128
+ 1312 1
= 6130 5
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
imp 634 6135
imp 6136 89
imp 6137 89
imp 592 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
spec 644 113 1746
spec 6143 5 6144
imp 944 307
imp 498 6146
all 6147
all 6148
imp 6149 89
imp 551 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 911 863
imp 895 6159
all 6160
all 6161
imp 6162 89
all 6163
+ 240 1
= 6165 5
imp 6166 89
all 6167
imp 6168 89
imp 2928 631
imp 592 6170
all 6171
= 1030 5
imp 6173 89
all 6174
imp 6175 89
imp 944 863
imp 498 6177
all 6178
all 6179
imp 6180 89
all 6181
imp 6182 89
imp 6176 6183
imp 6172 6184
imp 592 6185
+ 494 1
= 6187 5
imp 6188 89
all 6189
imp 6190 89
imp 5396 863
imp 800 6192
all 6193
all 6194
imp 6195 89
all 6196
imp 6197 89
imp 6191 6198
imp 634 6199
imp 592 6200
all 6201
= 3212 5
imp 6203 89
all 6204
imp 6205 89
= 1179 808
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 806 6211
imp 6212 89
imp 6213 863
imp 800 6214
all 6215
all 6216
imp 6217 89
all 6218
imp 6219 89
imp 6206 6220
imp 634 6221
imp 592 6222
all 6223
all 6224
spec 876 127 1746
spec 6225 112 6226
spec 6202 17 6227
spec 6186 1 6228
mp 592 6229 1746
mp 6115 6230 1746
= 6165 6116
imp 6232 89
all 6233
imp 6234 89
= 1030 1312
imp 6236 89
all 6237
imp 6238 89
imp 6134 6176
imp 6239 6240
= 6187 17
imp 6242 89
all 6243
imp 6244 89
imp 108 6191
imp 6245 6246
all 6247
+ 127 5
spec 125 127 1746
spec 6248 6249 6250
spec 6241 1 6251
= 6249 6249
spec 6233 5 1746
refl 6249
law 6255
mp 6253 6254 6256
intro 6257
mp 6235 6252 6258
mp 6121 6259 1746
mp 6169 6231 6260
= 1046 1121
imp 6262 89
all 6263
imp 6264 89
+ 1126 240
= 17 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6265 6271
imp 6272 89
imp 5396 307
imp 1116 6274
all 6275
all 6276
imp 6277 89
imp 6273 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
= 239 4876
imp 6287 89
all 6288
imp 6289 89
* 1 4876
+ 6291 127
= 5 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 6290 6297
imp 6298 89
= 127 4978
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 4976 6304
imp 6305 89
= 112 4978
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 4976 6311
imp 6312 89
imp 6306 6313
imp 498 6314
all 6315
all 6316
imp 6317 89
imp 6299 6318
imp 6319 89
imp 6320 89
all 6321
imp 2928 720
imp 592 6323
all 6324
= 8 457
imp 6326 89
all 6327
imp 6328 89
imp 6329 786
imp 592 6330
all 6331
* 458 127
s 6333
= 169 6334
imp 6335 89
all 6336
imp 6337 89
* 1 6334
+ 6339 17
= 5 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6338 6345
imp 6346 89
= 240 808
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 806 6352
imp 6353 89
imp 6354 822
imp 1116 6355
all 6356
all 6357
imp 6358 89
imp 6347 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 627 6364
imp 6332 6365
imp 782 6366
imp 627 676
imp 592 6368
all 6369
= 5 5946
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 5944 6375
imp 6376 89
= 457 904
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
imp 901 6382
imp 6383 89
= 112 904
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 901 6389
imp 6390 89
imp 6384 6391
imp 800 6392
all 6393
all 6394
imp 6395 89
imp 6377 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 672 6401
imp 6370 6402
imp 668 6403
all 6404
spec 838 1 1746
spec 837 5 6406
spec 6405 112 6407
spec 6367 17 6408
mp 588 6409 1746
mp 6325 6410 1746
= 6130 17
imp 6412 89
all 6413
imp 6414 89
= 113 1312
imp 6416 89
all 6417
imp 6418 89
= 128 3205
imp 6420 89
all 6421
imp 6422 89
+ 3205 1
= 6424 5
imp 6425 89
all 6426
imp 6427 89
imp 6428 848
imp 6423 6429
= 6165 17
imp 6431 89
all 6432
imp 6433 89
imp 108 6169
imp 6434 6435
all 6436
spec 125 17 1746
spec 6437 6116 6438
spec 6430 5 6439
+ 17 240
= 6441 6116
spec 6417 240 1746
+ 1 112
= 113 6444
spec 15 17 1746
spec 6445 240 6446
mp 6442 6443 6447
intro 6448
mp 6419 6440 6449
mp 6415 6450 1746
mp 117 6411 6451
= 1530 1446
imp 6453 89
all 6454
imp 6455 89
+ 1451 457
= 17 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6456 6462
imp 6463 89
imp 5419 307
imp 1441 6465
all 6466
all 6467
imp 6468 89
imp 6464 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
spec 6475 1 1746
imp 944 6313
imp 498 6479
all 6480
all 6481
imp 6482 89
imp 6299 6483
imp 6484 89
spec 6281 17 1746
mp 6299 1746 1746
= 400 902
imp 6488 89
all 6489
imp 6490 89
= 240 5319
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 5317 6496
imp 6497 89
= 127 5319
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 5317 6503
imp 6504 89
imp 6498 6505
imp 6491 6506
= 240 904
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 901 6512
imp 6513 89
imp 6384 6514
imp 1441 6515
all 6516
spec 6517 5 1746
spec 6507 1 6518
mp 498 6519 1746
* 261 935
s 6521
= 7 6522
imp 6523 89
all 6524
imp 6525 89
* 1 6522
+ 6527 5
= 1036 6528
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 6526 6533
imp 6534 89
imp 6535 6498
imp 6491 6536
imp 5419 6384
imp 1441 6538
all 6539
spec 6540 5 1746
spec 6537 1 6541
mp 498 6542 1746
mp 944 6543 1746
mp 6306 6520 6544
intro 6545
intro 6546
gen 6547
gen 6548
mp 6482 6487 6549
intro 6550
mp 6485 6486 6551
intro 6552
mp 6283 6478 6553
intro 6554
intro 6555
mp 6317 1746 1746
intro 6557
intro 6558
mp 6319 1746 6559
intro 6560
dne 6561
mp 6317 6556 6562
intro 6563
intro 6487
intro 6565
mp 6319 1746 6566
intro 6567
dne 6568
mp 6299 6564 6569
intro 6570
mp 6320 6571 1746
mp 6477 1746 6572
intro 6573
gen 6574
mp 6322 6452 6575
intro 6576
dne 6577
mp 6286 1746 6578
intro 6579
gen 6580
mp 6164 6261 6581
intro 6582
dne 6583
intro 6584
mp 6121 1746 1746
intro 6586
intro 6587
mp 6123 1746 6588
intro 6589
dne 6590
mp 6121 6585 6591
intro 6592
mp 6115 1746 1746
intro 6594
intro 6595
mp 6123 1746 6596
intro 6597
dne 6598
mp 6115 6593 6599
intro 6600
mp 6124 1746 1746
intro 6602
intro 6603
mp 6126 1746 6604
intro 6605
dne 6606
mp 6124 6601 6607
intro 6608
mp 592 1746 1746
intro 6610
intro 6611
mp 6126 1746 6612
intro 6613
dne 6614
mp 592 6609 6615
intro 6616
mp 6127 6617 1746
mp 6158 1746 6618
intro 6619
gen 6620
mp 6129 6145 6621
intro 6622
dne 6623
gen 6624
gen 6625
gen 6626
gen 6627
mp 928 6112 6628
intro 6629
= 169 127
imp 6631 89
all 6632
imp 6633 89
imp 911 6313
imp 6634 6635
all 6636
all 6637
imp 6638 89
all 6639
imp 6640 89
imp 627 6641
all 6642
= 25 17
imp 6644 89
all 6645
imp 6646 89
spec 6642 5 1746
spec 92 5 1746
mp 6647 6648 6649
intro 6650
= 169 238
imp 6652 89
all 6653
imp 6654 89
imp 6655 6635
all 6656
all 6657
imp 6658 89
all 6659
imp 6660 89
imp 727 6661
imp 6642 6662
all 6663
= 2 17
imp 6665 89
all 6666
imp 6667 89
imp 376 864
all 6669
all 6670
imp 6671 89
all 6672
imp 6673 89
imp 6668 6674
ind 6642
= 0 300
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 298 6681
imp 6682 89
imp 4985 6683
imp 376 6684
all 6685
all 6686
spec 6672 0 1746
= 169 17
imp 6689 89
all 6690
imp 6691 89
spec 181 5 1746
= 400 0
imp 6694 89
all 6695
imp 6696 89
imp 97 5298
imp 6697 6698
= 239 17
imp 6700 89
all 6701
imp 6702 89
= 239 5
imp 6704 89
all 6705
imp 6706 89
imp 108 6707
imp 6703 6708
all 6709
spec 125 6 1746
spec 6710 0 6711
spec 6699 5 6712
mp 376 6713 1746
spec 97 5 1746
mp 6668 6714 6715
mp 6692 6693 6716
intro 6717
dne 6718
intro 6719
intro 6720
gen 6721
gen 6722
mp 6687 6688 6723
intro 6724
intro 6725
mp 6675 6676 6726
mp 627 1746 1746
= 169 241
imp 6729 89
all 6730
imp 6731 89
imp 944 822
imp 6732 6733
all 6734
all 6735
imp 6736 89
all 6737
imp 6738 89
imp 5326 89
all 6740
imp 911 89
all 6742
imp 6743 89
= 935 300
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 298 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
all 6754
spec 455 240 1746
spec 6755 127 6756
spec 6744 5 6757
imp 5396 6391
imp 462 6759
all 6760
all 6761
imp 6762 89
all 6763
imp 6764 89
* 238 240
s 6766
= 169 6767
imp 6768 89
all 6769
imp 6770 89
* 1 6767
+ 6772 17
= 5 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6771 6778
imp 6779 89
imp 6514 6391
imp 895 6781
all 6782
all 6783
imp 6784 89
imp 6780 6785
imp 6786 89
imp 6787 89
all 6788
= 428 240
imp 6790 89
all 6791
imp 6792 89
= 59 457
imp 6794 89
all 6795
imp 6796 89
imp 2928 6797
imp 592 6798
all 6799
* 241 457
s 6801
= 169 6802
imp 6803 89
all 6804
imp 6805 89
* 1 6802
+ 6807 17
= 5 6808
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6806 6813
imp 6814 89
= 457 937
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 934 6820
imp 6821 89
= 112 937
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 934 6827
imp 6828 89
imp 6822 6829
imp 498 6830
all 6831
all 6832
imp 6833 89
imp 6815 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 2928 6839
imp 6800 6840
imp 6793 6841
= 428 457
imp 6843 89
all 6844
imp 6845 89
= 59 494
imp 6847 89
all 6848
imp 6849 89
imp 627 6850
imp 592 6851
all 6852
= 5 5918
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 5917 6858
imp 6859 89
= 494 5389
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
imp 5387 6865
imp 6866 89
= 112 5389
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 5387 6872
imp 6873 89
imp 6867 6874
imp 800 6875
all 6876
all 6877
imp 6878 89
imp 6860 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6329 6884
imp 6853 6885
imp 6846 6886
all 6887
= 902 808
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 806 6893
imp 6894 89
imp 6895 822
imp 800 6896
all 6897
all 6898
imp 6899 89
imp 796 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 627 6905
imp 789 6906
imp 782 6907
all 6908
all 6909
spec 838 5 1746
spec 6910 112 6911
spec 6888 17 6912
spec 6842 1 6913
mp 668 6914 1746
= 8 494
imp 6916 89
all 6917
imp 6918 89
imp 6919 6797
imp 592 6920
spec 6921 1 1746
mp 592 6922 1746
= 128 457
imp 6924 89
all 6925
imp 6926 89
= 25 240
imp 6928 89
all 6929
imp 6930 89
imp 6169 108
imp 6931 6932
spec 125 1 1746
spec 124 112 6934
spec 6933 240 6935
mp 672 6936 1746
mp 6927 6937 1746
mp 6329 6923 6938
intro 6939
intro 6940
gen 6941
mp 679 6915 6942
= 6187 127
imp 6944 89
all 6945
imp 6946 89
imp 6206 108
imp 5536 6948
spec 124 457 6934
spec 6949 112 6950
* 238 494
s 6952
= 7 6953
imp 6954 89
all 6955
imp 6956 89
* 1 6953
+ 6958 5
= 902 6959
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 6957 6964
imp 6965 89
= 8 902
imp 6967 89
all 6968
imp 6969 89
imp 6966 6970
= 8 935
imp 6972 89
all 6973
imp 6974 89
imp 944 6975
all 6976
= 8 1036
imp 6978 89
all 6979
imp 6980 89
imp 5906 6981
all 6982
all 6983
spec 843 457 1746
spec 6984 240 6985
spec 6977 17 6986
spec 6971 1 6987
mp 5326 6988 1746
mp 6919 6951 6989
mp 6947 6990 1746
mp 672 6943 6991
imp 5419 6829
imp 4757 6993
all 6994
all 6995
imp 6996 89
all 6997
imp 6998 89
spec 6997 1 1746
= 5 240
imp 7001 89
= 400 494
imp 7003 89
all 7004
imp 7005 89
= 457 6044
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 6043 7011
imp 7012 89
= 127 6044
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 6043 7018
imp 7019 89
imp 7013 7020
imp 7006 7021
= 240 5389
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 5387 7027
imp 7028 89
imp 6867 7029
imp 1116 7030
all 7031
spec 7032 5 1746
spec 7022 1 7033
mp 895 7034 1746
* 261 1036
s 7036
= 7 7037
imp 7038 89
all 7039
imp 7040 89
* 1 7037
+ 7042 5
= 1179 7043
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 7041 7048
imp 7049 89
imp 7050 7013
imp 7006 7051
imp 5443 6867
imp 1116 7053
all 7054
spec 7055 5 1746
spec 7052 1 7056
mp 895 7057 1746
mp 5396 7058 1746
mp 6514 7035 7059
intro 7060
spec 5539 240 5540
spec 5546 240 5547
mp 462 7063 1746
mp 4242 7062 7064
mp 7002 7065 1746
mp 895 7061 7066
mp 6391 1746 7067
intro 7068
* 6 902
s 7070
= 169 7071
imp 7072 89
all 7073
imp 7074 89
* 1 7071
+ 7076 17
= 127 7077
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 7075 7082
imp 7083 89
subst 4800 5 240 1746 4802
* 458 935
s 7086
= 7 7087
imp 7088 89
all 7089
imp 7090 89
* 1 7087
+ 7092 5
= 1036 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7091 7098
imp 7099 89
* 1022 902
s 7101
= 7 7102
imp 7103 89
all 7104
imp 7105 89
* 1 7102
+ 7107 5
= 127 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7106 7113
imp 7114 89
= 239 7087
imp 7116 89
all 7117
imp 7118 89
+ 7092 127
= 1036 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7119 7125
imp 7126 89
* 1022 1036
s 7128
= 1046 7129
imp 7130 89
all 7131
imp 7132 89
* 1 7129
+ 7134 240
= 1179 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7133 7140
imp 7141 89
= 7 7129
imp 7143 89
all 7144
imp 7145 89
+ 7134 5
= 1179 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 7146 7152
imp 7153 89
imp 7154 1756
imp 7142 7155
* 1222 1179
s 7157
= 169 7158
imp 7159 89
all 7160
imp 7161 89
* 1 7158
+ 7163 17
= 1084 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 7162 7169
imp 7170 89
= 7 7158
imp 7172 89
all 7173
imp 7174 89
+ 7163 5
= 1084 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 7175 7181
imp 7182 89
imp 7183 104
imp 7171 7184
all 7185
* 261 1084
s 7187
= 169 7188
imp 7189 89
all 7190
imp 7191 89
* 1 7188
+ 7193 17
= 1047 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
imp 7192 7199
imp 7200 89
= 7 7188
imp 7202 89
all 7203
imp 7204 89
+ 7193 5
= 1047 7206
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
imp 7205 7211
imp 7212 89
imp 7213 104
imp 7201 7214
all 7215
all 7216
= 1076 329
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 327 7222
imp 7223 89
= 1076 341
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 340 7229
imp 7230 89
imp 7231 104
imp 7224 7232
all 7233
all 7234
all 7235
spec 354 935 1746
spec 7236 902 7237
spec 7217 240 7238
spec 7186 112 7239
spec 7156 1 7240
mp 7127 7241 1746
mp 7100 7242 1746
subst 7115 112 1 7243 1746
intro 7244
* 6 1036
s 7246
= 169 7247
imp 7248 89
all 7249
imp 7250 89
* 1 7247
+ 7252 17
= 1179 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 7251 7258
imp 7259 89
subst 1858 240 5 7085 1860
subst 7260 5 240 7261 1746
mp 7100 7245 7262
subst 7084 240 5 7085 7263
mp 6391 1746 7264
intro 7265
mp 7002 7069 7266
intro 7267
dne 7268
intro 7269
intro 7270
gen 7271
gen 7272
mp 6762 7000 7273
intro 7274
intro 7275
mp 6784 1746 1746
intro 7277
intro 7278
mp 6786 1746 7279
intro 7280
dne 7281
mp 6784 7276 7282
intro 7283
mp 6780 1746 1746
intro 7285
intro 7286
mp 6786 1746 7287
intro 7288
dne 7289
mp 6780 7284 7290
intro 7291
mp 6787 7292 1746
mp 6999 1746 7293
intro 7294
gen 7295
mp 6789 6992 7296
intro 7297
dne 7298
mp 6765 1746 7299
intro 7300
gen 7301
mp 6741 6758 7302
intro 7303
dne 7304
mp 6739 1746 7305
intro 7306
gen 7307
mp 6640 6728 7308
intro 7309
dne 7310
intro 7311
= 25 168
imp 7313 89
all 7314
imp 7315 89
imp 186 108
imp 7316 7317
spec 124 193 6934
spec 7318 17 7319
spec 102 1 1746
mp 102 7320 7321
mp 727 7322 1746
mp 627 7312 7323
intro 7324
intro 7325
gen 7326
mp 6664 6727 7327
mp 6643 6651 7328
intro 7329
intro 7330
intro 7331
gen 7332
gen 7333
gen 7334
gen 7335
mp 877 6630 7336
intro 7337
mp 304 1746 1746
intro 7339
intro 7340
mp 306 1746 7341
intro 7342
dne 7343
+ 5 299
= 7345 127
spec 6929 299 1746
* 5 323
+ 17 7348
= 7349 1
subst 1774 127 300 1746 1776
= 25 42
spec 15 5 1746
spec 7352 299 7353
subst 7350 300 127 7351 7354
mp 7346 7347 7355
intro 7356
mp 6931 1746 7357
intro 7358
gen 7359
mp 303 7344 7360
intro 7361
dne 7362
intro 7363
gen 7364
gen 7365
gen 7366
gen 7367
mp 844 7338 7368
intro 7369
* 6 240
s 7371
* 7372 1
* 6767 17
s 7374
= 7373 7375
imp 7376 89
all 7377
imp 7378 89
imp 1596 7379
all 7380
imp 7381 89
all 7382
imp 204 676
imp 592 7384
all 7385
* 6 457
s 7387
* 7388 1
* 5313 17
s 7390
= 7389 7391
imp 7392 89
all 7393
imp 7394 89
imp 727 7395
all 7396
imp 7397 89
all 7398
imp 7399 89
imp 7386 7400
imp 668 7401
spec 744 17 1746
spec 7402 5 7403
mp 782 7404 1746
mp 789 7405 1746
= 400 6767
imp 7407 89
all 7408
imp 7409 89
+ 6772 112
= 5 7411
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 7410 7416
imp 7417 89
imp 911 6391
imp 895 7419
all 7420
all 7421
imp 7422 89
imp 7418 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
* 323 5
s 7429
* 322 240
+ 7431 17
* 7430 7432
+ 240 7433
= 7434 329
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 327 7439
imp 7440 89
* 6802 112
s 7442
* 6801 494
+ 7444 127
* 7443 7445
+ 494 7446
= 7447 808
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
imp 806 7452
imp 7453 89
imp 815 7454
imp 800 7455
all 7456
all 7457
imp 7458 89
imp 7441 7459
imp 7460 89
s 308
* 293 127
+ 7463 5
* 7462 7464
+ 127 7465
spec 7426 7466 1746
= 25 322
imp 7468 89
all 7469
imp 7470 89
imp 121 5545
spec 175 5 1746
spec 7472 293 7473
= 128 322
imp 7475 89
all 7476
imp 7477 89
= 25 127
imp 7479 89
all 7480
imp 7481 89
= 113 240
imp 7483 89
all 7484
imp 7485 89
imp 6169 121
imp 7486 7487
= 128 17
imp 7489 89
all 7490
imp 7491 89
imp 108 848
imp 7492 7493
all 7494
spec 125 5 1746
spec 7495 112 7496
spec 7488 293 7497
mp 7482 7498 1746
+ 5192 1
= 7500 322
imp 7501 89
all 7502
imp 7503 89
= 128 5192
imp 7505 89
all 7506
imp 7507 89
* 51 240
= 6165 7509
imp 7510 89
all 7511
imp 7512 89
+ 7509 1
= 7514 5
imp 7515 89
all 7516
imp 7517 89
imp 7518 6169
imp 7513 7519
= 1030 17
imp 7521 89
all 7522
imp 7523 89
imp 108 6176
imp 7524 7525
all 7526
spec 125 112 1746
spec 7527 5169 7528
spec 7520 293 7529
= 112 5169
imp 1756 6169
spec 110 112 1746
spec 7532 5169 7533
= 1 5192
spec 56 112 1746
refl 5169
law 7537
subst 7535 5169 112 7536 7538
mp 7531 7534 7539
mp 7508 7530 7540
= 128 127
imp 7542 89
all 7543
imp 7544 89
= 7514 246
imp 7546 89
all 7547
imp 7548 89
imp 6169 7549
imp 4811 7550
= 428 241
imp 7552 89
all 7553
imp 7554 89
+ 5207 1
= 7556 502
imp 7557 89
all 7558
imp 7559 89
imp 108 7560
imp 7555 7561
all 7562
= 7556 148
imp 7564 89
all 7565
imp 7566 89
imp 108 7567
imp 782 7568
all 7569
all 7570
spec 157 51 1746
spec 7571 168 7572
spec 7563 112 7573
spec 7551 112 7574
mp 4807 7575 4820
spec 92 112 1746
mp 7545 7576 7577
mp 7504 7541 7578
mp 7478 7499 7579
mp 7471 7474 7580
mp 327 1746 7581
* 1 7464
+ 7583 127
* 7584 294
+ 7585 5
= 7466 7586
spec 7436 7584 1746
s 759
* 7589 7432
+ 240 7590
* 1 7432
+ 7592 240
* 7593 323
+ 7594 17
= 7591 7595
* 6767 1
s 7597
* 6766 457
+ 7599 5
* 7598 7600
+ 457 7601
* 1 7600
+ 7603 457
* 7604 6767
+ 7605 5
= 7602 7606
all 7607
* 6802 1
s 7609
* 6801 17
+ 7611 5
* 7610 7612
+ 17 7613
* 1 7612
+ 7615 17
* 7616 6802
+ 7617 5
= 7614 7618
all 7619
all 7620
spec 757 293 1746
spec 7621 127 7622
spec 7608 5 7623
spec 7596 1 7624
mp 7587 7588 7625
intro 7626
mp 7438 7582 7627
intro 7628
mp 7441 1746 7629
* 802 1
= 7631 7446
imp 7632 89
all 7633
imp 7634 89
* 5881 1
= 7636 5
imp 7637 89
all 7638
imp 7639 89
+ 902 5
= 7641 5918
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 5917 7646
imp 7647 89
imp 7640 7648
imp 5925 7649
+ 7599 112
* 7375 7651
= 169 5927
imp 7653 89
all 7654
imp 7655 89
+ 5932 17
= 935 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 7656 7662
imp 7663 89
* 5927 1
= 7665 5
imp 7666 89
all 7667
imp 7668 89
+ 935 5
= 7670 7657
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 7656 7675
imp 7676 89
imp 7669 7677
imp 7664 7678
all 7679
= 169 6522
imp 7681 89
all 7682
imp 7683 89
+ 6527 17
= 1036 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7684 7690
imp 7691 89
* 6522 1
= 7693 5
imp 7694 89
all 7695
imp 7696 89
+ 1036 5
= 7698 7685
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 7684 7703
imp 7704 89
imp 7697 7705
imp 7692 7706
all 7707
all 7708
= 1179 329
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 327 7714
imp 7715 89
+ 1179 5
= 7717 329
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 327 7722
imp 7723 89
imp 763 7724
imp 7716 7725
all 7726
all 7727
all 7728
spec 777 457 1746
spec 7729 240 7730
spec 7709 5 7731
spec 7680 1 7732
spec 7650 7652 7733
mp 815 7734 1746
= 7631 7443
imp 7736 89
all 7737
imp 7738 89
* 458 494
s 7740
* 7741 127
s 7742
= 7636 7743
imp 7744 89
all 7745
imp 7746 89
* 7743 5
= 7636 7748
imp 7749 89
all 7750
imp 7751 89
imp 7747 7752
= 7665 17
imp 7754 89
all 7755
imp 7756 89
= 7665 69
imp 7758 89
all 7759
imp 7760 89
imp 7757 7761
all 7762
spec 612 7372 1746
spec 7763 7375 7764
spec 7753 7651 7765
= 7 457
imp 7767 89
all 7768
imp 7769 89
* 6 494
s 7771
* 7772 1
= 7773 7743
imp 7774 89
all 7775
imp 7776 89
imp 7770 7777
spec 7778 5 1746
mp 800 7779 1746
mp 7739 7766 7780
mp 7635 7735 7781
intro 7782
intro 7783
gen 7784
gen 7785
mp 7458 7630 7786
intro 7787
mp 7461 7467 7788
intro 7789
mp 7428 1746 7790
intro 7791
gen 7792
mp 7383 7406 7793
intro 7794
dne 7795
intro 7796
intro 7797
intro 7798
gen 7799
gen 7800
gen 7801
gen 7802
mp 839 7370 7803
intro 7804
mp 327 1746 1746
intro 7806
intro 7807
mp 335 1746 7808
intro 7809
dne 7810
mp 327 1746 7811
mp 333 1746 1746
intro 7813
intro 7814
mp 335 1746 7815
intro 7816
dne 7817
+ 457 17
= 7819 7411
imp 7820 89
all 7821
imp 7822 89
= 7597 17
imp 7824 89
all 7825
+ 6807 127
= 4158 7827
imp 7828 89
all 7829
imp 7830 89
* 8 6767
+ 7832 112
= 7819 7833
spec 7829 8 1746
* 18 6802
+ 7836 127
= 6444 7837
* 5 6767
+ 7839 112
subst 1768 457 7840 1746 1770
* 17 6802
+ 7842 127
+ 7843 1
= 7844 7837
= 1 112
* 6802 5
= 1 7847
refl 7597
law 7849
subst 7848 7597 17 1746 7850
refl 17
law 7852
subst 7846 17 7597 7851 7853
+ 7843 7847
= 7855 1
* 127 240
* 1 7857
* 5 7857
+ 3099 112
+ 7859 7860
+ 5 7861
+ 1766 7862
+ 7858 7863
+ 1 7864
= 1 7837
= 7837 1
+ 7859 3099
+ 5 7868
+ 1766 7869
+ 7858 7870
+ 1 7871
+ 7872 112
* 240 457
* 5 7874
* 17 7874
+ 7876 3101
+ 17 7877
+ 4072 7878
+ 7875 7879
+ 5 7880
+ 7881 127
= 7882 1
+ 7871 112
+ 1 7884
+ 7880 127
+ 5 7886
= 7887 8
= 7886 1
+ 7870 112
+ 7858 7890
+ 7879 127
+ 7875 7892
+ 7875 1
= 7893 7894
= 7892 1
+ 7869 112
+ 1766 7897
+ 7878 127
+ 4072 7899
+ 4072 1
= 7900 7901
= 7899 1
+ 7868 112
+ 5 7904
+ 7877 127
+ 17 7906
= 7907 25
+ 7877 1
+ 3101 1
+ 7876 7910
= 7909 7911
* 457 494
* 112 7913
+ 7914 5
+ 7915 1
+ 7914 8
= 7916 7917
all 7918
spec 23 7859 1746
spec 7919 3099 7920
spec 7912 112 7921
refl 7905
law 7923
subst 7908 7904 7861 7922 7924
+ 7878 1
+ 17 7909
= 7926 7927
+ 112 8
= 159 7929
all 7930
spec 23 5 1746
spec 7931 7868 7932
spec 7928 112 7933
subst 7903 7905 7862 7925 7934
refl 7898
law 7936
subst 7902 7897 7862 7935 7937
+ 7879 1
+ 4072 7926
= 7939 7940
+ 4074 5
+ 7942 1
+ 4074 8
= 7943 7944
all 7945
spec 23 1766 1746
spec 7946 7869 7947
spec 7941 112 7948
subst 7896 7898 7863 7938 7949
refl 7891
law 7951
subst 7895 7890 7863 7950 7952
+ 7880 1
+ 7875 7939
= 7954 7955
* 17 7913
+ 7957 5
+ 7958 1
+ 7957 8
= 7959 7960
all 7961
spec 23 7858 1746
spec 7962 7870 7963
spec 7956 112 7964
subst 7889 7891 7864 7953 7965
refl 7885
law 7967
subst 7888 7884 7864 7966 7968
+ 7881 1
+ 5 7954
= 7970 7971
spec 23 1 1746
spec 22 7871 7973
spec 7972 112 7974
subst 7883 7885 7865 7969 7975
= 7837 4607
= 7836 1
+ 7857 240
+ 51 7979
* 13 7980
+ 5 17
+ 7874 457
+ 51 7983
* 7982 7984
= 7985 1
+ 7858 1766
+ 1 7987
+ 7988 7869
+ 7875 4072
+ 5 7990
+ 7991 7878
= 7992 1
+ 7987 7869
+ 1 7994
+ 7990 7878
+ 5 7996
= 7997 8
+ 7990 1
+ 7875 7901
= 7999 8000
spec 7962 1766 7963
spec 8001 7869 8002
refl 7995
law 8004
subst 7998 7994 7871 8003 8005
+ 7991 1
+ 5 7999
= 8007 8008
spec 22 7987 7973
spec 8009 7869 8010
subst 7993 7995 7872 8006 8011
* 1 7980
* 5 7980
+ 8013 8014
* 5 7984
* 17 7984
+ 8016 8017
= 8018 1
+ 7988 8014
+ 7991 8017
= 8021 8007
= 8017 1
* 5 51
* 5 7979
+ 8024 8025
* 17 51
* 17 7983
+ 8027 8028
= 8029 1
+ 5 8025
+ 17 8028
= 8032 25
+ 7874 1
* 17 8034
+ 7876 70
= 8035 8036
* 112 8
+ 148 601
= 8038 8039
all 8040
spec 74 5 1746
spec 8041 7857 8042
spec 8037 240 8043
refl 8031
law 8045
subst 8033 8025 7868 8044 8046
+ 1 8028
= 8029 8048
spec 53 5 1746
refl 8026
law 8051
subst 8049 8024 5 8050 8052
subst 8030 8031 7869 8047 8053
* 17 428
+ 8027 70
= 8055 8056
spec 8041 51 8042
spec 8057 7979 8058
subst 8023 8026 7869 8054 8059
refl 8020
law 8061
subst 8022 8014 7869 8060 8062
+ 1 8017
= 8018 8064
= 8016 1
* 1 7979
+ 52 8067
* 5 7983
+ 8024 8069
= 8070 1
+ 1 8067
+ 5 8069
= 8073 8
* 5 8034
+ 7875 59
= 8075 8076
spec 74 1 1746
spec 73 7857 8078
spec 8077 240 8079
refl 8072
law 8081
subst 8074 8067 7987 8080 8082
+ 1 8069
= 8070 8084
spec 53 1 1746
refl 8068
law 8087
subst 8085 52 1 8086 8088
subst 8071 8072 7988 8083 8089
* 5 428
+ 8024 59
= 8091 8092
spec 73 51 8078
spec 8093 7979 8094
subst 8066 8068 7988 8090 8095
refl 8015
law 8097
subst 8065 8013 7988 8096 8098
subst 8019 8020 7989 8063 8099
* 7982 1
+ 59 70
= 8101 8102
spec 80 1 1746
spec 79 5 8104
spec 8103 7980 8105
subst 7986 8015 7989 8100 8106
subst 7986 7989 7872 8012 8107
* 13 6767
* 7982 6802
= 8110 8101
= 6802 1
+ 7979 51
+ 7983 51
= 8114 1
+ 51 240
+ 7857 8116
+ 7874 428
+ 51 8034
= 8118 8119
+ 7913 8
+ 7913 1
+ 5 8122
= 8121 8123
all 8124
spec 34 7857 1746
spec 8125 51 8126
spec 8120 240 8127
+ 240 51
+ 7857 8129
+ 457 51
+ 7874 8131
= 8132 8034
+ 1 457
= 1030 8134
spec 15 240 1746
spec 8135 51 8136
refl 8130
law 8138
subst 8133 8129 8116 8137 8139
+ 7983 1
+ 7874 1030
= 8141 8142
+ 7913 5
+ 8144 1
= 8145 8121
all 8146
spec 23 7857 1746
spec 8147 240 8148
spec 8143 51 8149
subst 8115 8130 8117 8140 8150
subst 8115 8117 7980 8128 8151
s 7979
= 1 8114
+ 7979 0
s 8155
+ 7983 0
s 8157
= 8158 193
add0 7979
law 8160
refl 8156
law 8162
subst 8159 8155 7979 8161 8163
addS 7979 0
law 8165
subst 8115 8156 8153 8164 8166
refl 8113
law 8168
subst 8154 8113 8153 8167 8169
= 6802 193
= 6801 1
+ 51 127
* 8173 240
* 8116 457
= 8175 1
+ 240 7857
spec 8135 7857 8136
+ 7509 7857
* 51 457
+ 8180 7874
+ 1 7874
= 8181 8182
spec 56 240 1746
refl 8179
law 8185
subst 8183 7509 240 8184 8186
* 8116 1
* 240 1
+ 55 8189
= 8188 8190
+ 51 5
* 8192 1
+ 55 59
= 8193 8194
all 8195
spec 80 51 1746
spec 8196 127 8197
spec 8191 240 8198
subst 8176 8179 8177 8187 8199
subst 8176 8177 7979 8178 8200
= 6801 1851
= 241 1
+ 127 51
= 6165 4612
spec 15 127 1746
spec 8205 51 8206
= 1 8129
= 8129 1
+ 127 0
s 8210
+ 240 0
s 8212
= 8213 193
add0 127
law 8215
refl 8211
law 8217
subst 8214 8210 127 8216 8218
addS 127 0
law 8220
subst 8209 8211 238 8219 8221
refl 8204
law 8223
subst 8208 8204 238 8222 8224
subst 8203 8204 8173 8207 8225
refl 6766
law 8227
subst 8202 238 8173 8226 8228
subst 8172 8174 7979 8201 8229
refl 6767
law 8231
subst 8171 6766 7979 8230 8232
subst 8112 8153 8113 8170 8233
subst 8112 8113 7980 8152 8234
refl 8109
law 8236
subst 8111 6767 7980 8235 8237
= 7836 6807
spec 7352 1 7353
refl 7832
law 8241
subst 8239 8 13 8240 8242
subst 7978 8109 7981 8238 8243
subst 7978 7981 7872 8108 8244
refl 7833
law 8246
subst 7977 7832 7872 8245 8247
subst 7867 7873 7865 7976 8248
subst 7866 7833 7865 8249 8247
+ 7862 7988
+ 3101 127
+ 7876 8252
+ 17 8253
+ 8254 7991
= 8255 1
+ 1766 7861
+ 7858 8257
+ 1 8258
+ 5 8259
+ 4072 8253
+ 7875 8261
+ 5 8262
+ 17 8263
= 8264 1
+ 5 8258
+ 1 8266
+ 17 8262
+ 5 8268
= 8269 8
= 8268 1
+ 5 8257
+ 7858 8272
+ 17 8261
+ 7875 8274
= 8275 7894
+ 17 7901
+ 4072 25
= 8277 8278
+ 5 113
= 7929 8280
all 8281
spec 34 5 1746
spec 8282 1766 8283
spec 8279 7861 8284
refl 8273
law 8286
subst 8276 8272 7863 8285 8287
+ 17 7894
+ 7875 25
= 8289 8290
spec 8282 7858 8283
spec 8291 8257 8292
subst 8271 8273 7864 8288 8293
refl 8267
law 8295
subst 8270 8266 7864 8294 8296
spec 8282 1 8283
spec 32 8258 8298
subst 8265 8267 7865 8297 8299
+ 7861 7988
+ 5 8301
+ 8253 7991
+ 17 8303
= 8304 25
= 8303 1
+ 1766 7860
+ 7858 8307
+ 1 8308
+ 7859 8309
+ 4072 8252
+ 7875 8311
+ 5 8312
+ 7876 8313
= 8314 1
+ 7859 8308
+ 1 8316
+ 7876 8312
+ 5 8318
= 8319 8
= 8318 1
+ 7859 8307
+ 7858 8322
+ 7876 8311
+ 7875 8324
= 8325 7894
+ 7876 7901
+ 7876 1
+ 4072 8328
= 8327 8329
+ 7914 1
+ 5 8331
= 7917 8332
all 8333
spec 34 7859 1746
spec 8334 1766 8335
spec 8330 7860 8336
refl 8323
law 8338
subst 8326 8322 8257 8337 8339
+ 7876 7894
+ 7875 8328
= 8341 8342
spec 8334 7858 8335
spec 8343 8307 8344
subst 8321 8323 8258 8340 8345
refl 8317
law 8347
subst 8320 8316 8258 8346 8348
+ 7876 8
+ 5 8328
= 8350 8351
spec 8334 1 8335
spec 8352 8308 8353
subst 8315 8317 8259 8349 8354
+ 7860 7988
+ 7859 8356
+ 8252 7991
+ 7876 8358
= 8359 8328
= 8358 1
+ 1766 112
+ 7858 8362
+ 1 8363
+ 3099 8364
+ 4072 127
+ 7875 8366
+ 5 8367
+ 3101 8368
= 8369 1
+ 3099 8363
+ 1 8371
+ 3101 8367
+ 5 8373
= 8374 8
= 8373 1
+ 3099 8362
+ 7858 8377
+ 3101 8366
+ 7875 8379
= 8380 7894
+ 3101 7901
+ 4072 7910
= 8382 8383
* 112 494
+ 8385 8
+ 8385 1
+ 5 8387
= 8386 8388
all 8389
spec 34 3099 1746
spec 8390 1766 8391
spec 8384 112 8392
refl 8378
law 8394
subst 8381 8377 8307 8393 8395
+ 3101 7894
+ 7875 7910
= 8397 8398
spec 8390 7858 8391
spec 8399 8362 8400
subst 8376 8378 8308 8396 8401
refl 8372
law 8403
subst 8375 8371 8308 8402 8404
+ 3101 8
+ 5 7910
= 8406 8407
spec 8390 1 8391
spec 8408 8363 8409
subst 8370 8372 8309 8405 8410
+ 112 7988
+ 3099 8412
+ 127 7991
+ 3101 8414
= 8415 7910
= 8414 1
+ 112 7987
+ 1 8418
+ 127 7990
+ 5 8420
= 8421 8
= 8420 1
+ 112 1766
+ 7858 8424
+ 127 4072
+ 7875 8426
= 8427 7894
= 128 4607
spec 15 112 1746
spec 8429 1766 8430
refl 8425
law 8432
subst 8428 8424 8362 8431 8433
+ 127 7894
+ 7875 128
= 8435 8436
+ 240 8
+ 5 6165
= 8438 8439
all 8440
spec 34 112 1746
spec 8441 7858 8442
spec 8437 1766 8443
subst 8423 8425 8363 8434 8444
refl 8419
law 8446
subst 8422 8418 8363 8445 8447
+ 127 8
+ 5 128
= 8449 8450
spec 8441 1 8442
spec 8451 7987 8452
subst 8417 8419 8364 8448 8453
refl 8413
law 8455
subst 8416 8412 8364 8454 8456
+ 8252 1
+ 3101 128
= 8458 8459
+ 8385 5
+ 8461 1
= 8462 8386
all 8463
spec 23 3099 1746
spec 8464 112 8465
spec 8460 7988 8466
subst 8361 8413 8365 8457 8467
subst 8361 8365 8309 8411 8468
refl 8357
law 8470
subst 8360 8356 8309 8469 8471
+ 8253 1
+ 7876 8458
= 8473 8474
spec 7919 7860 7920
spec 8475 7988 8476
subst 8306 8357 8310 8472 8477
subst 8306 8310 8259 8355 8478
refl 8302
law 8480
subst 8305 8301 8259 8479 8481
+ 8254 1
+ 17 8473
= 8483 8484
spec 7931 7861 7932
spec 8485 7988 8486
subst 8256 8302 8260 8482 8487
subst 8256 8260 7865 8300 8488
+ 7862 7597
+ 8254 7847
= 8491 8483
= 7847 1
* 7980 1
* 7984 5
= 8495 1
* 7979 1
+ 55 8497
* 7983 5
+ 358 8499
= 8500 1
+ 1 8497
+ 5 8499
= 8503 8
= 8499 1
* 7857 1
+ 8506 8189
* 7874 5
+ 8508 4080
= 8509 1
+ 7858 8189
+ 7875 4080
= 8512 7894
spec 3093 1 3094
refl 8511
law 8515
subst 8513 8189 1766 8514 8516
+ 1 4080
= 8509 8518
= 8508 1
* 127 1766
* 240 4072
= 8522 1
* 1 127
* 8524 240
* 3099 1
* 5 8189
= 8526 8527
spec 85 127 1804
spec 8528 240 8529
* 1772 240
* 3107 457
= 8532 1851
= 8189 1766
spec 66 127 1746
spec 8534 1 8535
refl 8531
law 8537
subst 8533 1772 8524 8536 8538
= 1 8532
* 3107 1
* 240 59
= 8541 8542
* 4080 1
* 457 59
= 8544 8545
all 8546
spec 86 127 1746
spec 8547 1 8548
spec 8543 240 8549
subst 8540 8531 8521 8550 8538
subst 8523 8531 8525 8539 8551
subst 8523 8525 7858 8530 8552
* 127 8189
* 240 4080
= 8555 8189
refl 8554
law 8557
subst 8556 8189 1766 8514 8558
* 7874 1
* 240 3069
= 8560 8561
spec 8547 240 8548
spec 8562 1 8563
subst 8520 8554 8521 8559 8564
subst 8520 8521 7858 8553 8565
refl 8507
law 8567
subst 8519 8506 7858 8566 8568
subst 8510 8511 7987 8517 8569
* 7983 1
+ 8560 3069
= 8571 8572
* 8144 1
* 7913 1
+ 8575 59
= 8574 8576
all 8577
spec 80 7857 1746
spec 8578 240 8579
spec 8573 1 8580
subst 8505 8507 7987 8570 8581
refl 8502
law 8583
subst 8504 8497 7987 8582 8584
+ 1 8499
= 8500 8586
spec 56 1 1746
refl 8498
law 8589
subst 8587 55 1 8588 8590
subst 8501 8502 7988 8585 8591
* 7984 1
+ 55 8571
= 8593 8594
spec 8196 7979 8197
spec 8595 1 8596
subst 8496 8498 7988 8592 8597
= 7847 64
subst 8599 6767 7980 8235 7850
subst 8493 8494 7988 8598 8600
refl 8490
law 8602
subst 8492 7597 7988 8601 8603
+ 1 7847
= 7855 8605
= 7843 1
= 7843 4607
= 7842 1
= 7842 70
refl 7839
law 8611
subst 8610 6767 7980 8235 8612
subst 8609 8014 7869 8060 8613
refl 7840
law 8615
subst 8608 7839 7869 8614 8616
subst 8607 7897 7862 7935 8617
+ 7840 7597
refl 8619
law 8620
subst 8606 7840 7862 8618 8621
subst 7856 8490 8251 8604 8622
subst 7856 8251 7865 8489 8623
subst 7856 7865 7833 8250 8624
subst 7845 7597 17 7854 8625
subst 7838 7840 457 7841 8626
mp 7834 7835 8627
intro 8628
mp 7831 1746 8629
intro 8630
gen 8631
mp 7826 1746 8632
intro 8633
dne 8634
mp 7823 1746 8635
intro 8636
gen 8637
mp 332 7818 8638
intro 8639
dne 8640
mp 768 7812 8641
intro 8642
intro 8643
intro 8644
gen 8645
gen 8646
gen 8647
gen 8648
gen 8649
mp 778 7805 8650
intro 8651
+ 4343 17
* 878 8653
+ 112 8654
= 8655 1
* 1 1798
* 1 1793
* 112 112
* 17 8659
* 1 8660
+ 17 1793
+ 5 8662
+ 8661 8663
+ 8658 8664
+ 8657 8665
+ 64 8666
* 5 8653
+ 8668 112
* 8669 238
+ 8670 17
= 1 8671
= 8671 1
+ 8661 8662
+ 8658 8674
+ 8657 8675
+ 64 8676
+ 8677 5
* 17 127
* 5 8679
* 112 127
* 5 8681
* 127 127
* 112 8683
* 5 8684
+ 112 8681
+ 8685 8686
+ 8682 8687
+ 8680 8688
+ 1789 8689
+ 8690 17
= 8691 1
+ 8676 5
+ 64 8693
+ 8689 17
+ 1789 8695
+ 1789 1
= 8696 8697
= 8695 1
+ 8675 5
+ 8657 8700
+ 8688 17
+ 8680 8702
+ 8680 1
= 8703 8704
= 8702 1
+ 8674 5
+ 8658 8707
+ 8687 17
+ 8682 8709
+ 8682 1
= 8710 8711
= 8709 1
+ 8662 5
+ 8661 8714
+ 8686 17
+ 8685 8716
+ 8685 1
= 8717 8718
= 8716 1
+ 5 1793
+ 17 8721
+ 112 25
+ 17 113
= 8723 8724
all 8451
spec 34 17 1746
spec 8726 5 8727
spec 8725 1793 8728
+ 1793 5
+ 17 8730
+ 8681 17
+ 112 8732
= 8733 113
+ 8681 1
+ 1 8681
= 8735 8736
spec 15 1793 1746
spec 8737 5 8738
refl 8731
law 8740
subst 8734 8730 8721 8739 8741
+ 8686 1
+ 112 8735
= 8743 8744
+ 6249 1
= 8746 8449
all 8747
spec 23 17 1746
spec 8748 1793 8749
spec 8745 5 8750
subst 8720 8731 8722 8742 8751
subst 8720 8722 8663 8729 8752
refl 8715
law 8754
subst 8719 8714 8663 8753 8755
+ 8687 1
+ 8685 8743
= 8757 8758
* 240 240
* 127 8760
* 17 8761
+ 8762 5
+ 8763 1
+ 8762 8
= 8764 8765
all 8766
spec 23 8661 1746
spec 8767 8662 8768
spec 8759 5 8769
subst 8713 8715 8664 8756 8770
refl 8708
law 8772
subst 8712 8707 8664 8771 8773
+ 8688 1
+ 8682 8757
= 8775 8776
* 17 7857
+ 8778 5
+ 8779 1
+ 8778 8
= 8780 8781
all 8782
spec 23 8658 1746
spec 8783 8674 8784
spec 8777 5 8785
subst 8706 8708 8665 8774 8786
refl 8701
law 8788
subst 8705 8700 8665 8787 8789
+ 8689 1
+ 8680 8775
= 8791 8792
* 112 240
* 17 8794
+ 8795 5
+ 8796 1
+ 8795 8
= 8797 8798
all 8799
spec 23 8657 1746
spec 8800 8675 8801
spec 8793 5 8802
subst 8699 8701 8666 8790 8803
refl 8694
law 8805
subst 8698 8693 8666 8804 8806
+ 8690 1
+ 1789 8791
= 8808 8809
+ 8730 1
+ 1793 8
= 8811 8812
all 8813
spec 23 64 1746
spec 8814 8676 8815
spec 8810 5 8816
subst 8692 8694 8667 8807 8817
= 8671 42
= 8670 1
+ 8658 17
+ 64 8821
+ 51 112
* 8822 8823
+ 8682 112
+ 1789 8825
* 8826 8173
= 8827 1
+ 64 8657
+ 8829 8675
+ 1789 8680
+ 8831 1
+ 1789 8704
= 8832 8833
spec 8814 8657 8815
spec 8834 8675 8835
* 64 8823
* 8821 8823
+ 8837 8838
* 1789 8173
* 8825 8173
+ 8840 8841
= 8842 1
+ 8829 8838
+ 8831 8841
= 8845 8832
= 8841 1
+ 8658 8661
+ 8848 8662
+ 8682 8685
+ 8850 1
+ 8682 8718
= 8851 8852
spec 8783 8661 8784
spec 8853 8662 8854
* 8658 8823
* 17 8823
+ 8856 8857
* 8682 8173
* 112 8173
+ 8859 8860
= 8861 1
+ 8848 8857
+ 8850 8860
= 8864 8851
= 8860 1
+ 8027 1793
* 112 51
+ 8868 8681
= 8869 8736
spec 53 17 1746
refl 8867
law 8872
subst 8870 8027 17 8871 8873
* 112 428
+ 8868 601
= 8875 8876
* 127 8
+ 1765 1772
= 8878 8879
all 8880
spec 74 17 1746
spec 8881 51 8882
spec 8877 112 8883
subst 8866 8867 8662 8874 8884
refl 8863
law 8886
subst 8865 8857 8662 8885 8887
+ 1 8860
= 8861 8889
= 8859 1
* 8658 51
* 8658 112
+ 8892 8893
* 8682 51
* 8682 127
+ 8895 8896
= 8897 1
+ 8658 8893
+ 8682 8896
= 8900 8711
= 8896 1
* 1793 112
* 1 8903
* 8681 127
* 5 8905
= 8906 59
* 8681 1
* 112 1772
= 8908 8909
* 1765 1
* 127 59
= 8911 8912
all 8913
spec 86 17 1746
spec 8914 112 8915
spec 8910 112 8916
refl 8904
law 8918
subst 8907 8903 8660 8917 8919
* 8682 1
* 5 8908
= 8921 8922
spec 85 1793 1804
spec 8923 112 8924
subst 8902 8904 8661 8920 8925
refl 8899
law 8927
subst 8901 8893 8661 8926 8928
+ 1 8896
= 8897 8930
spec 53 8658 1746
refl 8894
law 8933
subst 8931 8892 8658 8932 8934
subst 8898 8899 8848 8929 8935
* 8682 428
+ 8895 8921
= 8937 8938
* 8778 8
* 8778 5
* 8778 1
+ 8941 8942
= 8940 8943
all 8944
spec 74 8658 1746
spec 8945 51 8946
spec 8939 112 8947
subst 8891 8894 8848 8936 8948
refl 8858
law 8950
subst 8890 8856 8848 8949 8951
subst 8862 8863 8849 8888 8952
* 8825 1
+ 8921 601
= 8954 8955
* 8779 1
+ 8942 59
= 8957 8958
all 8959
spec 80 8658 1746
spec 8960 17 8961
spec 8956 8823 8962
subst 8847 8858 8849 8953 8963
subst 8847 8849 8675 8855 8964
refl 8844
law 8966
subst 8846 8838 8675 8965 8967
+ 1 8841
= 8842 8969
= 8840 1
* 64 51
* 64 112
+ 8972 8973
* 1789 51
* 1789 127
+ 8975 8976
= 8977 1
+ 64 8973
+ 1789 8976
= 8980 8697
spec 1803 112 1805
refl 8979
law 8983
subst 8981 8973 8657 8982 8984
+ 1 8976
= 8977 8986
spec 53 64 1746
refl 8974
law 8989
subst 8987 8972 64 8988 8990
subst 8978 8979 8829 8985 8991
* 1789 428
+ 8975 1792
= 8993 8994
* 1793 8
+ 1794 1834
= 8996 8997
all 8998
spec 74 64 1746
spec 8999 51 9000
spec 8995 112 9001
subst 8971 8974 8829 8992 9002
refl 8839
law 9004
subst 8970 8837 8829 9003 9005
subst 8843 8844 8830 8968 9006
* 8826 1
+ 1792 8954
= 9008 9009
* 8730 1
+ 1834 59
= 9011 9012
all 9013
spec 80 64 1746
spec 9014 8821 9015
spec 9010 8823 9016
subst 8828 8839 8830 9007 9017
subst 8828 8830 8677 8836 9018
* 8822 261
* 8826 238
= 9021 9008
= 238 1
+ 112 51
spec 8429 51 8430
= 1 8204
= 8204 1
+ 112 0
s 9028
= 8211 193
add0 112
law 9031
refl 9029
law 9033
subst 9030 9028 112 9032 9034
addS 112 0
law 9036
subst 9027 9029 261 9035 9037
refl 9024
law 9039
subst 9026 9024 261 9038 9040
subst 9023 9024 8823 9025 9041
refl 9020
law 9043
subst 9022 261 8823 9042 9044
* 1 238
= 8670 9046
= 8669 1
+ 64 8658
+ 9049 17
+ 1789 8682
+ 9051 1
+ 1789 8711
= 9052 9053
spec 8814 8658 8815
spec 9054 17 9055
= 8669 6444
= 8668 1
* 1 8721
* 5 25
+ 1789 59
= 9060 9061
spec 73 5 8078
spec 9062 1793 9063
= 8668 59
= 8653 1
= 8653 42
= 1772 8524
spec 66 112 1746
spec 9068 17 9069
refl 747
law 9071
subst 9067 657 1793 9070 9072
subst 9066 8730 8721 8739 9073
refl 750
law 9075
subst 9065 747 8721 9074 9076
subst 9058 9059 9049 9064 9077
refl 751
law 9079
subst 9057 750 9049 9078 9080
subst 9048 9050 8822 9056 9081
refl 752
law 9083
subst 9047 751 8822 9082 9084
subst 8820 9020 8824 9045 9085
subst 8820 8824 8677 9019 9086
refl 753
law 9088
subst 8819 752 8677 9087 9089
subst 8673 8678 8667 8818 9090
subst 8672 753 8667 9091 9089
+ 8661 8721
+ 8658 9093
+ 8657 9094
+ 64 9095
+ 17 9096
+ 17 8681
+ 8685 9098
+ 8682 9099
+ 8680 9100
+ 1789 9101
+ 112 9102
= 9103 1
+ 17 9095
+ 64 9105
+ 112 9101
+ 1789 9107
= 9108 8697
= 9107 1
+ 17 9094
+ 8657 9111
+ 112 9100
+ 8680 9113
= 9114 8704
= 9113 1
+ 17 9093
+ 8658 9117
+ 112 9099
+ 8682 9119
= 9120 8711
= 9119 1
+ 8661 8722
+ 112 9098
+ 8685 9124
= 9125 8718
refl 9123
law 9127
subst 9126 8722 8663 8729 9128
+ 112 8718
+ 8685 113
= 9130 9131
spec 8726 8661 8727
spec 9132 8721 9133
subst 9122 9123 8664 9129 9134
refl 9118
law 9136
subst 9121 9117 8664 9135 9137
+ 112 8711
+ 8682 113
= 9139 9140
spec 8726 8658 8727
spec 9141 9093 9142
subst 9116 9118 8665 9138 9143
refl 9112
law 9145
subst 9115 9111 8665 9144 9146
+ 112 8704
+ 8680 113
= 9148 9149
spec 8726 8657 8727
spec 9150 9094 9151
subst 9110 9112 8666 9147 9152
refl 9106
law 9154
subst 9109 9105 8666 9153 9155
+ 112 8697
+ 1789 113
= 9157 9158
spec 8726 64 8727
spec 9159 9095 9160
subst 9104 9106 8667 9156 9161
= 8655 113
= 8654 1
+ 1 1807
+ 51 9165
* 9166 8721
* 5 127
+ 5 9168
+ 51 9169
* 9170 9098
= 9171 1
+ 8657 8848
+ 64 9173
+ 8721 9174
+ 8680 8850
+ 1789 9176
+ 9098 9177
= 9178 1
+ 8661 1793
+ 8658 9180
+ 8657 9181
+ 64 9182
+ 5 9183
+ 8685 8681
+ 8682 9185
+ 8680 9186
+ 1789 9187
+ 17 9188
= 9189 1
+ 5 9182
+ 64 9191
+ 17 9187
+ 1789 9193
= 9194 8697
= 9193 1
+ 5 9181
+ 8657 9197
+ 17 9186
+ 8680 9199
= 9200 8704
= 9199 1
+ 5 9180
+ 8658 9203
+ 17 9185
+ 8682 9205
= 9206 8711
+ 17 8718
+ 8685 25
= 9208 9209
spec 8282 8661 8283
spec 9210 1793 9211
refl 9204
law 9213
subst 9207 9203 9093 9212 9214
+ 17 8711
+ 8682 25
= 9216 9217
spec 8282 8658 8283
spec 9218 9180 9219
subst 9202 9204 9094 9215 9220
refl 9198
law 9222
subst 9201 9197 9094 9221 9223
+ 17 8704
+ 8680 25
= 9225 9226
spec 8282 8657 8283
spec 9227 9181 9228
subst 9196 9198 9095 9224 9229
refl 9192
law 9231
subst 9195 9191 9095 9230 9232
+ 17 8697
+ 1789 25
= 9234 9235
spec 8282 64 8283
spec 9236 9182 9237
subst 9190 9192 9096 9233 9238
+ 1793 9174
+ 5 9240
+ 8681 9177
+ 17 9242
= 9243 25
= 9242 1
+ 1793 9173
+ 64 9246
+ 8681 9176
+ 1789 9248
= 9249 8697
= 9248 1
+ 1793 8848
+ 8657 9252
+ 8681 8850
+ 8680 9254
= 9255 8704
= 9254 1
+ 1793 8661
+ 8658 9258
+ 8681 8685
+ 8682 9260
= 9261 8711
spec 8737 8661 8738
refl 9259
law 9264
subst 9262 9258 9180 9263 9265
+ 8681 8711
+ 8682 8735
= 9267 9268
+ 7857 8
+ 7857 1
+ 5 9271
= 9270 9272
all 9273
spec 34 1793 1746
spec 9274 8658 9275
spec 9269 8661 9276
subst 9257 9259 9181 9266 9277
refl 9253
law 9279
subst 9256 9252 9181 9278 9280
+ 8681 8704
+ 8680 8735
= 9282 9283
spec 9274 8657 9275
spec 9284 8848 9285
subst 9251 9253 9182 9281 9286
refl 9247
law 9288
subst 9250 9246 9182 9287 9289
+ 8681 8697
+ 1789 8735
= 9291 9292
spec 9274 64 9275
spec 9293 9173 9294
subst 9245 9247 9183 9290 9295
refl 9241
law 9297
subst 9244 9240 9183 9296 9298
+ 9098 1
+ 17 8735
= 9300 9301
spec 7931 1793 7932
spec 9302 9174 9303
subst 9179 9241 9184 9299 9304
subst 9179 9184 9096 9239 9305
* 51 8721
* 9165 8721
+ 9307 9308
* 51 9098
* 9169 9098
+ 9310 9311
= 9312 1
+ 8721 9308
+ 9098 9311
= 9315 9300
= 9311 1
+ 8657 8661
+ 9049 9318
+ 8680 8685
+ 9051 9320
= 9321 1
+ 8658 9318
+ 64 9323
+ 8682 9320
+ 1789 9325
= 9326 8697
+ 8682 8704
+ 8680 8711
= 9328 9329
+ 8778 1
+ 5 9331
= 8781 9332
all 9333
spec 34 8658 1746
spec 9334 8657 9335
spec 9330 8661 9336
refl 9324
law 9338
subst 9327 9323 9173 9337 9339
spec 9054 9318 9055
subst 9322 9324 9174 9340 9341
* 1807 8721
+ 9059 9343
* 5 9098
* 9168 9098
+ 9345 9346
= 9347 1
+ 9049 9343
+ 9051 9346
= 9350 9052
= 9346 1
* 1807 5
* 1807 1793
+ 9353 9354
* 9168 17
* 9168 8681
+ 9356 9357
= 9358 1
+ 8657 9354
+ 8680 9357
= 9361 8704
= 9357 1
* 112 1793
* 1 9364
* 127 8681
* 5 9366
= 9367 59
= 9366 1
* 657 112
* 4343 127
= 9371 8524
refl 9370
law 9373
subst 9372 657 1793 9070 9374
= 1 9371
* 4343 1
* 127 601
= 9377 9378
all 8543
spec 86 112 1746
spec 9380 17 9381
spec 9379 112 9382
subst 9376 9370 9364 9383 9374
subst 9369 9370 8903 9375 9384
subst 9369 8903 8660 8917 9385
refl 9365
law 9387
subst 9368 9364 8660 9386 9388
* 9168 1
* 5 1772
= 9390 9391
spec 85 112 1804
spec 9392 1793 9393
subst 9363 9365 8661 9389 9394
refl 9360
law 9396
subst 9362 9354 8661 9395 9397
+ 1 9357
= 9358 9399
= 9356 1
* 1 148
* 5 146
= 9403 59
spec 9068 5 9069
refl 9402
law 9406
subst 9404 148 1798 9405 9407
spec 9392 5 9393
subst 9401 9402 8657 9408 9409
refl 9355
law 9411
subst 9400 9353 8657 9410 9412
subst 9359 9360 9318 9398 9413
* 9168 25
+ 9356 9390
= 9415 9416
* 3080 8
* 3080 5
* 3080 1
+ 9419 9420
= 9418 9421
all 9422
spec 74 1807 1746
spec 9423 5 9424
spec 9417 1793 9425
subst 9352 9355 9318 9414 9426
refl 9349
law 9428
subst 9351 9343 9318 9427 9429
+ 1 9346
= 9347 9431
refl 9344
law 9433
subst 9432 9059 9049 9064 9434
subst 9348 9349 9319 9430 9435
* 9169 1
+ 59 9390
= 9437 9438
spec 79 1807 8104
spec 9439 8721 9440
subst 9317 9344 9319 9436 9441
subst 9317 9319 9174 9342 9442
refl 9314
law 9444
subst 9316 9308 9174 9443 9445
+ 1 9311
= 9312 9447
= 9310 1
* 51 1793
+ 358 9450
* 51 8681
+ 5207 9452
= 9453 1
+ 5 9450
+ 17 9452
= 9456 25
spec 56 1793 1746
refl 9455
law 9459
subst 9457 9450 1793 9458 9460
+ 1 9452
= 9453 9462
spec 56 5 1746
refl 9451
law 9465
subst 9463 358 5 9464 9466
subst 9454 9455 8721 9461 9467
* 51 25
+ 5207 55
= 9469 9470
* 51 8
+ 358 55
= 9472 9473
all 9474
spec 74 51 1746
spec 9475 5 9476
spec 9471 1793 9477
subst 9449 9451 8721 9468 9478
refl 9309
law 9480
subst 9448 9307 8721 9479 9481
subst 9313 9314 9175 9446 9482
* 9170 1
+ 55 9437
= 9484 9485
spec 8196 9165 8197
spec 9486 8721 9487
subst 9172 9309 9175 9483 9488
subst 9172 9175 9096 9306 9489
* 9166 747
* 9170 8653
= 9492 9484
refl 9491
law 9494
subst 9493 747 8721 9074 9495
* 1 8653
= 8654 9497
= 878 1
+ 9165 51
+ 9169 51
= 9501 1
+ 51 1807
+ 1 9503
+ 5 428
+ 51 8
= 9505 9506
spec 34 1 1746
spec 33 51 9508
spec 9507 1807 9509
+ 1807 51
+ 1 9511
+ 9168 51
+ 5 9513
= 9514 8
+ 9168 1
+ 1 9168
= 9516 9517
spec 15 1807 1746
spec 9518 51 9519
refl 9512
law 9521
subst 9515 9511 9503 9520 9522
+ 9169 1
+ 5 9516
= 9524 9525
spec 22 1807 7973
spec 9526 51 9527
subst 9502 9512 9504 9523 9528
subst 9502 9504 9166 9510 9529
s 9165
= 1 9501
+ 9165 0
s 9533
+ 9169 0
s 9535
= 9536 193
add0 9165
law 9538
refl 9534
law 9540
subst 9537 9533 9165 9539 9541
addS 9165 0
law 9543
subst 9502 9534 9531 9542 9544
refl 9500
law 9546
subst 9532 9500 9531 9545 9547
= 878 193
= 246 1
* 8823 1
* 8173 5
= 9552 1
+ 55 601
+ 358 1765
= 9555 1
+ 1 601
+ 5 1765
= 9558 8
spec 9068 1 9069
refl 9557
law 9561
subst 9559 601 1807 9560 9562
+ 1 1765
= 9555 9564
refl 9554
law 9566
subst 9565 55 1 8588 9567
subst 9556 9557 9165 9563 9568
* 8173 1
+ 55 1772
= 9570 9571
spec 8196 112 8197
spec 9572 1 9573
subst 9553 9554 9165 9569 9574
= 246 64
refl 266
law 9577
subst 9576 261 8823 9042 9578
subst 9550 9551 9165 9575 9579
refl 746
law 9581
subst 9549 266 9165 9580 9582
subst 9499 9531 9500 9548 9583
subst 9499 9500 9166 9530 9584
refl 748
law 9586
subst 9498 746 9166 9585 9587
subst 9164 9491 9167 9496 9588
subst 9164 9167 9096 9490 9589
refl 749
law 9591
subst 9163 748 9096 9590 9592
subst 8656 9097 8667 9162 9593
subst 8656 8667 753 9092 9594
gen 9595
gen 9596
gen 9597
gen 9598
mp 758 8652 9599
intro 9600
imp 727 7379
all 9602
imp 9603 89
all 9604
imp 9605 89
imp 204 9606
all 9607
spec 9607 1 1746
spec 92 1 1746
mp 92 9609 9610
intro 9611
imp 278 7379
all 9613
imp 9614 89
all 9615
imp 9616 89
imp 234 9617
imp 9607 9618
all 9619
= 7 0
imp 9621 89
all 9622
imp 9623 89
imp 9624 736
all 9625
imp 9626 89
all 9627
imp 9628 89
imp 97 9629
ind 9607
* 6 112
s 9632
* 9633 1
* 294 0
s 9635
= 9634 9636
imp 9637 89
all 9638
imp 9639 89
imp 9624 9640
all 9641
spec 9627 0 1746
spec 181 1 1746
imp 97 186
imp 376 9645
imp 108 5298
imp 1267 9647
all 9648
spec 125 193 1746
spec 9649 0 9650
spec 9646 1 9651
mp 9624 9652 1746
spec 97 1 1746
mp 97 9653 9654
mp 180 9644 9655
intro 9656
dne 9657
intro 9658
gen 9659
mp 9642 9643 9660
intro 9661
intro 9662
mp 9630 9631 9663
spec 7318 5 7319
mp 102 9665 7321
mp 234 9666 1746
mp 204 1746 9667
= 7 238
imp 9669 89
all 9670
imp 9671 89
* 6802 17
s 9673
= 7389 9674
imp 9675 89
all 9676
imp 9677 89
imp 9672 9678
all 9679
imp 9680 89
all 9681
imp 9682 89
* 688 5
= 9684 7598
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
= 113 112
imp 9691 89
all 9692
imp 9693 89
* 802 5
= 9695 7610
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 1596 9702
imp 7545 9703
imp 6800 9704
imp 6793 9705
imp 6329 6850
imp 592 9707
all 9708
* 897 5
s 7636
= 9710 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 234 9718
imp 6931 9719
imp 9709 9720
imp 6846 9721
all 9722
= 428 494
imp 9724 89
all 9725
imp 9726 89
= 59 902
imp 9728 89
all 9729
imp 9730 89
imp 672 9731
imp 592 9732
all 9733
* 930 5
* 6026 1
s 9736
= 9735 9737
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 234 9744
imp 683 9745
imp 9734 9746
imp 9727 9747
all 9748
all 9749
spec 704 112 1746
spec 9750 17 9751
spec 9723 17 9752
spec 9706 5 9753
mp 668 9754 1746
mp 679 9755 1746
spec 92 17 1746
mp 9694 9756 9757
mp 952 9758 1746
= 7 241
imp 9760 89
all 9761
imp 9762 89
* 7741 17
s 9764
= 7773 9765
imp 9766 89
all 9767
imp 9768 89
imp 9763 9769
all 9770
imp 9771 89
all 9772
imp 9773 89
= 7 458
imp 9775 89
all 9776
imp 9777 89
* 7071 1
* 7102 17
s 9780
= 9779 9781
imp 9782 89
all 9783
imp 9784 89
imp 9778 9785
all 9786
imp 9787 89
all 9788
imp 9789 89
* 127 9765
+ 9791 17
* 7741 9792
s 9793
= 7773 9794
imp 9795 89
all 9796
imp 9797 89
imp 9763 9798
all 9799
* 17 7598
+ 9801 1
spec 9788 9802 1746
* 930 1
= 9804 5
imp 9805 89
all 9806
imp 9807 89
s 7847
* 7443 9809
* 112 9809
+ 9811 5
* 6802 9812
s 9813
= 1 9794
* 7741 1
s 9816
* 127 9817
+ 9818 1
* 7741 9819
s 9820
* 7743 9817
= 9821 9822
* 7102 1
s 9824
* 5 9825
+ 9826 1
* 7102 9827
s 9828
* 7102 5
s 9830
* 9831 9825
= 9829 9832
all 9833
spec 715 6802 1746
spec 9834 112 9835
spec 9823 5 9836
refl 9814
law 9838
subst 9815 9814 9810 9837 9839
= 1 127
imp 9841 89
* 7743 9765
= 7773 9843
imp 9844 89
all 9845
imp 9846 89
* 7102 240
s 9848
= 9804 9849
imp 9850 89
all 9851
imp 9852 89
* 9849 5
= 9804 9854
imp 9855 89
all 9856
imp 9857 89
imp 9853 9858
= 7693 17
imp 9860 89
all 9861
imp 9862 89
= 7693 69
imp 9864 89
all 9865
imp 9866 89
imp 9863 9867
all 9868
* 193 457
s 9870
spec 612 9871 1746
spec 9869 7443 9872
spec 9859 9809 9873
= 9779 9849
imp 9875 89
all 9876
imp 9877 89
imp 7770 9878
spec 9879 1 1746
spec 210 1 1746
spec 209 127 9881
spec 615 1 1746
spec 614 127 9883
mp 9763 9884 1746
mp 2928 9882 9885
mp 9842 9886 1746
mp 1941 9880 9887
mp 7777 9874 9888
mp 9847 1746 9889
intro 9890
* 7102 112
s 9892
* 9849 9893
= 9779 9894
imp 9895 89
all 9896
imp 9897 89
subst 4148 1 127 1746 4298
* 458 902
s 9900
* 9901 1
= 9902 5
imp 9903 89
all 9904
imp 9905 89
* 9809 7443
= 1 9843
* 7743 1
* 1 7743
= 9909 9910
spec 66 7443 1746
spec 9911 9809 9912
refl 9810
law 9914
subst 9908 9810 9907 9913 9915
* 5996 1
= 9917 9765
imp 9918 89
all 9919
imp 9920 89
= 9902 9893
imp 9922 89
all 9923
imp 9924 89
* 9893 5
= 9902 9926
imp 9927 89
all 9928
imp 9929 89
imp 9925 9930
* 1022 935
s 9932
* 9933 1
= 9934 17
imp 9935 89
all 9936
imp 9937 89
= 9934 69
imp 9939 89
all 9940
imp 9941 89
imp 9938 9942
all 9943
spec 612 5967 1746
spec 9944 9809 9945
spec 9931 7443 9946
* 5967 17
= 9948 9809
spec 9919 17 1746
mp 9949 9950 1746
intro 9951
mp 9921 9947 9952
subst 9906 9907 9810 9916 9953
subst 9898 127 1 9899 9954
mp 9847 1746 9955
intro 9956
mp 9842 9891 9957
intro 9958
dne 9959
subst 9808 9810 9814 9840 9960
intro 9961
gen 9962
mp 9800 9803 9963
intro 9964
mp 9790 1746 9965
intro 9966
gen 9967
mp 9687 1746 9968
intro 9969
dne 9970
mp 9774 1746 9971
intro 9972
gen 9973
mp 9690 9759 9974
intro 9975
dne 9976
mp 9683 1746 9977
intro 9978
gen 9979
mp 9605 9668 9980
intro 9981
dne 9982
intro 9983
intro 9984
gen 9985
mp 9620 9664 9986
mp 9608 9612 9987
intro 9988
intro 9989
gen 9990
gen 9991
mp 745 9601 9992
intro 9993
s 148
* 17 9995
+ 9996 5
* 112 9997
s 9998
= 9999 1
* 17 17
* 5 10001
* 1 10002
+ 1796 1789
+ 10003 10004
+ 51 10005
s 657
* 10007 9995
= 1 10008
= 10008 1
+ 51 1789
+ 51 1796
* 10011 10012
+ 51 1793
+ 51 1798
* 10014 10015
= 10016 1
+ 10003 1789
+ 10012 10018
* 5 8660
+ 10020 1793
+ 10015 10021
= 10022 1
+ 1796 10018
+ 51 10024
+ 1798 10021
+ 51 10026
= 10027 428
+ 10020 1
+ 1798 10029
+ 1798 1
+ 10020 10031
= 10030 10032
+ 8679 8
+ 8679 1
+ 5 10035
= 10034 10036
all 10037
spec 34 1796 1746
spec 10038 10003 10039
spec 10033 1789 10040
refl 10025
law 10042
subst 10028 10024 10005 10041 10043
+ 10015 1
+ 51 10031
= 10045 10046
+ 8192 1
= 10048 9506
all 10049
spec 23 51 1746
spec 10050 1796 10051
spec 10047 10018 10052
subst 10023 10025 10006 10044 10053
* 51 10012
* 1789 10012
+ 10055 10056
* 51 10015
* 1793 10015
+ 10058 10059
= 10060 1
+ 10012 10056
+ 10015 10059
= 10063 10045
= 10059 1
+ 1789 10003
+ 1793 1
+ 1 1793
= 10067 10068
spec 15 1789 1746
spec 10069 10003 10070
* 1789 1796
+ 8975 10072
* 1793 51
* 1793 1798
+ 10074 10075
= 10076 1
+ 1789 10072
+ 1793 10075
= 10079 10067
= 10075 1
* 1 10001
* 5 10082
* 5 8659
* 17 10084
= 10085 1
* 64 10001
spec 1803 10001 1805
* 59 10001
* 69 8659
* 1 8659
= 10090 10091
refl 10089
law 10093
subst 10092 59 64 1811 10094
= 1 10090
spec 84 10001 1821
subst 10096 10089 10083 10097 10094
subst 10086 10089 10087 10095 10098
subst 10086 10087 10003 10088 10099
* 17 1796
* 5 10101
* 112 1798
* 17 10103
= 10104 70
= 10103 1
* 1796 17
* 1798 1
* 5 601
= 10108 10109
spec 85 17 1804
spec 10110 17 10111
* 70 17
* 148 112
= 10114 1807
refl 10113
law 10116
subst 10115 70 1796 1830 10117
= 1 10114
spec 8914 1 8915
spec 1818 17 10120
subst 10119 10113 10101 10121 10117
subst 10106 10113 10107 10118 10122
subst 10106 10107 10082 10112 10123
refl 10102
law 10125
subst 10105 10101 10082 10124 10126
spec 1836 1796 1837
subst 10081 10102 10083 10127 10128
subst 10081 10083 10003 10100 10129
refl 10078
law 10131
subst 10080 10072 10003 10130 10132
+ 1 10075
= 10076 10134
spec 53 1789 1746
refl 10073
law 10137
subst 10135 8975 1789 10136 10138
subst 10077 10078 10066 10133 10139
* 1793 428
+ 10074 1834
= 10141 10142
* 8681 8
* 8681 5
+ 10145 8908
= 10144 10146
all 10147
spec 74 1789 1746
spec 10148 51 10149
spec 10143 1796 10150
subst 10065 10073 10066 10140 10151
subst 10065 10066 10018 10071 10152
refl 10062
law 10154
subst 10064 10056 10018 10153 10155
+ 1 10059
= 10060 10157
= 10058 1
* 51 51
* 51 1796
+ 10160 10161
* 51 1798
+ 10160 10163
= 10164 1
+ 51 10161
+ 51 10163
= 10167 428
spec 56 1796 1746
refl 10166
law 10170
subst 10168 10161 1796 10169 10171
+ 1 10163
= 10164 10173
spec 56 51 1746
refl 10162
law 10176
subst 10174 10160 51 10175 10177
subst 10165 10166 10012 10172 10178
* 51 428
+ 10160 55
= 10180 10181
spec 9475 51 9476
spec 10182 1796 10183
subst 10159 10162 10012 10179 10184
refl 10057
law 10186
subst 10158 10055 10012 10185 10187
subst 10061 10062 10019 10156 10188
* 10014 1
+ 55 1834
= 10190 10191
spec 8196 1789 8197
spec 10192 10012 10193
subst 10017 10057 10019 10189 10194
subst 10017 10019 10006 10054 10195
* 10011 706
* 10014 9995
= 10198 10190
= 9995 1
+ 1796 51
+ 1 1798
= 10031 10202
spec 15 1796 1746
spec 10203 51 10204
s 1796
+ 1798 51
= 1 10207
= 10207 1
+ 1796 0
s 10210
+ 1798 0
s 10212
= 10213 193
add0 1796
law 10215
refl 10211
law 10217
subst 10214 10210 1796 10216 10218
addS 1796 0
law 10220
subst 10209 10211 10206 10219 10221
refl 10201
law 10223
subst 10208 10201 10206 10222 10224
= 9995 193
refl 706
law 10227
subst 10226 70 1796 1830 10228
subst 10200 10206 10201 10225 10229
subst 10200 10201 10012 10205 10230
refl 10197
law 10232
subst 10199 706 10012 10231 10233
* 1 9995
= 10008 10235
= 10007 1
+ 1789 51
spec 10069 51 10070
s 1789
+ 1793 51
= 1 10241
= 10241 1
+ 1789 0
s 10244
+ 1793 0
s 10246
= 10247 193
add0 1789
law 10249
refl 10245
law 10251
subst 10248 10244 1789 10250 10252
addS 1789 0
law 10254
subst 10243 10245 10240 10253 10255
refl 10238
law 10257
subst 10242 10238 10240 10256 10258
= 10007 193
refl 711
law 10261
subst 10260 69 1789 1842 10262
subst 10237 10240 10238 10259 10263
subst 10237 10238 10011 10239 10264
refl 712
law 10266
subst 10236 711 10011 10265 10267
subst 10010 10197 10013 10234 10268
subst 10010 10013 10006 10196 10269
subst 10009 712 10006 10270 10267
+ 10005 51
+ 1798 1793
+ 10020 10273
+ 10274 51
= 10275 1
+ 51 10004
+ 10003 10277
+ 10020 428
+ 51 10029
= 10279 10280
* 17 8684
+ 10282 8
+ 10282 1
+ 5 10284
= 10283 10285
all 10286
spec 34 10003 1746
spec 10287 51 10288
spec 10281 10004 10289
+ 10004 51
+ 10003 10291
+ 10273 51
+ 10020 10293
= 10294 10029
= 10293 1
+ 1796 10011
+ 1798 428
= 10298 10046
spec 10038 51 10039
spec 10299 1789 10300
+ 1796 10238
+ 1798 10241
= 10303 10031
refl 10302
law 10305
subst 10304 10238 10011 10239 10306
+ 10273 1
+ 1798 10067
= 10308 10309
+ 8679 5
+ 10311 1
= 10312 10034
all 10313
spec 23 1796 1746
spec 10314 1789 10315
spec 10310 51 10316
subst 10296 10302 10297 10307 10317
subst 10296 10297 10277 10301 10318
refl 10292
law 10320
subst 10295 10291 10277 10319 10321
+ 10274 1
+ 10020 10308
= 10323 10324
+ 10282 5
+ 10326 1
= 10327 10283
all 10328
spec 23 10003 1746
spec 10329 10004 10330
spec 10325 51 10331
subst 10276 10292 10278 10322 10332
subst 10276 10278 10006 10290 10333
s 10005
= 1 10275
+ 10005 0
s 10337
+ 10274 0
s 10339
= 10340 193
add0 10005
law 10342
refl 10338
law 10344
subst 10341 10337 10005 10343 10345
addS 10005 0
law 10347
subst 10276 10338 10335 10346 10348
refl 10272
law 10350
subst 10336 10272 10335 10349 10351
= 9999 193
= 9998 1
+ 1790 5
+ 1 10355
* 17 10356
* 5 1793
+ 10358 17
+ 5 10359
* 112 10360
= 10361 1
* 17 10355
+ 70 10363
* 112 10359
+ 148 10365
= 10366 1
+ 1796 10363
+ 1798 10365
= 10369 10031
= 10365 1
* 17 1790
+ 10372 69
* 112 10358
+ 10374 657
= 10375 1
+ 10003 69
+ 10020 657
= 10378 10029
refl 10377
law 10380
subst 10379 69 1789 1842 10381
+ 1 657
= 10375 10383
= 10374 1
* 17 1789
* 1 10386
* 5 9364
= 10388 59
= 9364 1
* 1789 17
spec 1836 17 1837
* 69 17
= 9370 1807
refl 10393
law 10395
subst 10394 69 1789 1842 10396
= 1 9370
* 657 1
* 112 70
= 10399 10400
spec 8914 5 8915
spec 10401 17 10402
subst 10398 10393 10386 10403 10396
subst 10390 10393 10391 10397 10404
subst 10390 10391 10002 10392 10405
refl 10387
law 10407
subst 10389 10386 10002 10406 10408
* 1796 1789
spec 10110 1789 10111
* 70 1789
* 148 1793
= 10413 8658
refl 10412
law 10415
subst 10414 70 1796 1830 10416
= 1 10413
spec 1818 1789 10120
subst 10418 10412 10372 10419 10416
subst 10385 10412 10410 10417 10420
subst 10385 10410 10387 10411 10421
subst 10385 10387 10003 10409 10422
refl 10373
law 10424
subst 10384 10372 10003 10423 10425
subst 10376 10377 10018 10382 10426
+ 10358 1
* 112 10428
+ 10374 601
= 10429 10430
spec 8881 1790 8882
spec 10431 5 10432
subst 10371 10373 10018 10427 10433
refl 10368
law 10435
subst 10370 10363 10018 10434 10436
+ 1 10365
= 10366 10438
refl 10364
law 10440
subst 10439 70 1796 1830 10441
subst 10367 10368 10024 10437 10442
spec 8881 1 8882
spec 8040 10355 10444
subst 10362 10364 10024 10443 10445
subst 10362 10024 10005 10041 10446
= 9998 601
= 9997 1
+ 10355 1
+ 10359 5
= 10451 1
+ 1790 13
+ 10358 8
+ 5 10428
= 10454 10455
* 17 8681
+ 10457 8
+ 10457 1
+ 5 10459
= 10458 10460
all 10461
spec 34 1790 1746
spec 10462 1 10463
spec 10456 5 10464
+ 1790 8
+ 10358 18
= 10467 10428
refl 10466
law 10469
subst 10468 8 13 8240 10470
+ 10359 1
+ 10358 25
= 10472 10473
+ 10457 5
+ 10475 1
= 10476 10458
all 10477
spec 23 1790 1746
spec 10478 5 10479
spec 10474 1 10480
subst 10452 10466 10453 10471 10481
subst 10452 10453 10356 10465 10482
= 9997 13
= 9996 1
* 5 10012
* 17 10015
= 10487 1
+ 5 1790
spec 7352 1790 7353
+ 8024 1797
+ 8027 1799
= 10492 1
+ 5 1797
+ 17 1799
= 10495 25
refl 10494
law 10497
subst 10496 1797 1790 1825 10498
+ 1 1799
= 10492 10500
refl 10491
law 10502
subst 10501 8024 5 8050 10503
subst 10493 10494 10489 10499 10504
spec 8057 1796 8058
subst 10488 10491 10489 10505 10506
subst 10488 10489 10355 10490 10507
= 9996 70
refl 707
law 10510
subst 10509 706 10012 10231 10511
subst 10485 10486 10355 10508 10512
refl 708
law 10514
subst 10484 707 10355 10513 10515
subst 10449 10450 10356 10483 10516
refl 709
law 10518
subst 10448 708 10356 10517 10519
subst 10354 10357 10005 10447 10520
refl 710
law 10522
subst 10353 709 10005 10521 10523
subst 10000 10335 10272 10352 10524
subst 10000 10272 10006 10334 10525
subst 10000 10006 712 10271 10526
gen 10527
gen 10528
gen 10529
mp 716 9994 10530
intro 10531
* 5313 5
* 5967 1
s 10534
= 10533 10535
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
= 58 240
imp 10543 89
all 10544
spec 6799 193 1746
spec 432 1 1746
mp 432 10546 10547
imp 848 186
imp 6634 10549
spec 9649 17 9650
spec 10550 112 10551
+ 193 5
= 10553 17
spec 725 5 1746
+ 6 17
= 10556 1
+ 51 13
+ 168 5
= 1 10559
= 10559 1
+ 51 17
+ 10562 5
= 10563 1
+ 51 18
= 10565 428
refl 9506
law 10567
subst 10566 8 13 8240 10568
+ 10562 1
+ 51 25
= 10570 10571
spec 10050 5 10051
spec 10572 1 10573
subst 10564 9506 10558 10569 10574
= 10559 13
= 168 1
+ 5 51
spec 7352 51 7353
+ 17 51
= 1 10580
= 10580 1
+ 5 0
s 10583
+ 17 0
s 10585
= 10586 193
add0 5
law 10588
refl 10584
law 10590
subst 10587 10583 5 10589 10591
addS 5 0
law 10593
subst 10582 10584 6 10592 10594
refl 10578
law 10596
subst 10581 10578 6 10595 10597
subst 10577 10578 8192 10579 10598
refl 7
law 10600
subst 10576 6 8192 10599 10601
subst 10561 10048 10558 10575 10602
subst 10560 7 10558 10603 10601
+ 428 5
spec 10050 1 10051
spec 10049 5 10606
= 10556 42
= 6 1
+ 1 51
spec 15 1 1746
spec 14 51 10611
= 1 10578
= 10578 1
+ 1 0
s 10615
= 10584 193
add0 1
law 10618
refl 10616
law 10620
subst 10617 10615 1 10619 10621
addS 1 0
law 10623
subst 10614 10616 193 10622 10624
refl 10610
law 10626
subst 10613 10610 193 10625 10627
subst 10609 10610 428 10612 10628
refl 10553
law 10630
subst 10608 193 428 10629 10631
subst 10557 10605 10558 10607 10632
subst 10557 10558 7 10604 10633
subst 10557 7 17 1746 10634
mp 10554 10555 10635
intro 10636
mp 727 10552 10637
mp 1311 10638 1746
mp 1596 10548 10639
* 6953 5
s 9917
= 10641 10642
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
* 5313 1
* 5312 5312
* 5312 10651
s 10652
= 10650 10653
imp 10654 89
all 10655
= 428 5312
imp 10657 89
all 10658
imp 10659 89
spec 655 684 1746
spec 4817 240 4818
mp 4807 10662 4820
mp 6846 10663 1746
mp 10660 10661 10664
* 241 902
s 10666
* 10667 5
s 9902
= 10668 10669
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
* 238 17
* 238 6952
* 10677 10678
+ 10679 5
* 6953 10680
= 10681 10642
imp 10682 89
all 10683
imp 10684 89
* 261 5312
* 4578 10686
+ 10687 1
spec 10674 10688 1746
* 5313 10688
* 5967 10687
s 10691
= 10690 10692
spec 10683 10687 1746
= 10681 1
* 5313 10687
+ 10696 10650
* 6953 10679
+ 10698 10641
= 10699 1
+ 10696 10653
* 6952 6952
* 6952 10702
s 10703
+ 10698 10704
= 10705 1
* 801 10687
s 10707
+ 10696 10708
* 5880 10679
s 10710
+ 10698 10711
= 10712 1
+ 5313 801
* 10714 10687
s 10715
+ 6953 5880
* 10717 10679
s 10718
* 1 10679
s 10720
= 10719 10721
= 1 5996
= 5996 1
+ 261 168
* 10725 457
s 10726
+ 238 261
* 10728 494
s 10729
= 10730 1
+ 5312 801
s 10732
= 1 10717
+ 6953 1
+ 6952 1
s 10736
= 10735 10737
spec 11 5312 1746
spec 10738 801 10739
refl 10714
law 10741
subst 10734 10714 10733 10740 10742
= 10730 193
* 10728 1
+ 249 266
= 10745 10746
+ 241 5
* 10748 1
* 241 1
+ 10750 59
= 10749 10751
all 10752
spec 80 261 1746
spec 10753 168 10754
spec 10747 457 10755
refl 10727
law 10757
subst 10744 10726 10732 10756 10758
subst 10731 10733 10714 10743 10759
s 4052
= 5996 10761
+ 261 17
s 10763
= 1 10728
addS 261 17
law 10766
refl 10725
law 10768
subst 10765 10725 10764 10767 10769
= 241 193
+ 238 112
= 1 10772
refl 10763
law 10774
subst 10773 10763 127 1746 10775
refl 238
law 10777
subst 10771 127 10763 10776 10778
subst 8203 10764 10725 10770 10779
refl 5967
law 10781
subst 10762 238 10725 10780 10782
subst 10724 10727 10714 10760 10783
subst 10723 5967 10714 10784 10782
refl 10716
law 10786
subst 10722 10714 5967 10785 10787
+ 10696 10707
s 10789
+ 10698 10710
s 10791
= 10792 193
= 1 10718
* 10717 1
* 6953 1
* 5880 1
+ 10796 10797
= 10795 10798
+ 10667 5
* 10800 1
* 10667 1
+ 10802 59
= 10801 10803
all 10804
spec 80 5313 1746
spec 10805 801 10806
spec 10799 10687 10807
refl 10715
law 10809
subst 10794 10715 10789 10808 10810
refl 10790
law 10812
subst 10793 10789 10715 10811 10813
addS 10696 10707
law 10815
subst 10713 10790 10716 10814 10816
subst 10713 10716 10692 10788 10817
+ 10698 193
= 10705 10819
= 1 10710
= 10710 1
* 168 4578
* 457 10686
* 10823 10824
* 494 10678
* 1 10826
= 10827 10703
* 261 10677
= 1 10829
= 10829 1
* 261 377
* 238 5031
= 10833 249
refl 10832
law 10835
subst 10834 377 457 1746 10836
+ 10358 1798
+ 1789 10838
+ 5 10839
= 1 10833
= 10833 1
+ 5 1789
* 8823 10843
* 8173 8662
= 10845 1
+ 10843 10838
+ 8662 1
+ 17 10067
= 10848 10849
spec 7931 1789 7932
spec 10850 10838 10851
* 51 10843
* 112 10843
+ 10853 10854
* 51 8662
* 127 8662
+ 10856 10857
= 10858 1
+ 10843 10854
+ 8662 10857
= 10861 10848
= 10857 1
+ 1798 10358
+ 1 8679
= 10035 10865
spec 15 1798 1746
spec 10866 10358 10867
* 112 1789
+ 148 10869
* 127 1793
+ 146 10871
= 10872 1
+ 1798 10869
+ 8679 10871
= 10875 10035
= 10871 1
* 5 657
* 17 4343
= 10879 70
refl 10878
law 10881
subst 10880 657 1793 9070 10882
* 1798 17
* 8679 1
* 17 1772
= 10885 10886
spec 1819 112 1820
spec 10887 17 10888
* 148 17
* 146 112
= 10891 1807
refl 10890
law 10893
subst 10892 148 1798 9405 10894
= 1 10891
* 146 1
* 127 70
= 10897 10898
spec 9380 5 9381
spec 10899 17 10900
subst 10896 10890 10869 10901 10894
subst 10877 10890 10884 10895 10902
subst 10877 10884 10878 10889 10903
subst 10877 10878 10358 10883 10904
refl 10874
law 10906
subst 10876 10869 10358 10905 10907
+ 1 10871
= 10872 10909
refl 10870
law 10911
subst 10910 148 1798 9405 10912
subst 10873 10874 10864 10908 10913
* 127 25
+ 146 1772
= 10915 10916
* 240 8
+ 3107 8189
= 10918 10919
all 10920
spec 74 112 1746
spec 10921 5 10922
spec 10917 1789 10923
subst 10863 10870 10864 10914 10924
subst 10863 10864 10838 10868 10925
refl 10860
law 10927
subst 10862 10854 10838 10926 10928
+ 1 10857
= 10858 10930
= 10856 1
* 51 1789
+ 358 10933
+ 5207 9450
= 10935 1
+ 5 10933
+ 17 9450
= 10938 25
spec 56 1789 1746
refl 10937
law 10941
subst 10939 10933 1789 10940 10942
+ 1 9450
= 10935 10944
refl 10934
law 10946
subst 10945 358 5 9464 10947
subst 10936 10937 10843 10943 10948
spec 9471 1789 9477
subst 10932 10934 10843 10949 10950
refl 10855
law 10952
subst 10931 10853 10843 10951 10953
subst 10859 10860 10847 10929 10954
spec 9572 10843 9573
subst 10846 10855 10847 10955 10956
subst 10846 10847 10840 10852 10957
* 8823 377
* 8173 5031
= 10960 9570
= 5031 1
* 10562 5
* 8823 17
= 10964 1
+ 358 69
+ 5207 657
= 10967 1
+ 5 69
+ 17 657
= 10970 25
refl 10969
law 10972
subst 10971 69 1789 1842 10973
= 10967 10383
refl 10966
law 10976
subst 10975 358 5 9464 10977
subst 10968 10969 10843 10974 10978
= 9551 9554
spec 8196 17 8197
spec 10980 5 10981
subst 10965 10966 10843 10979 10982
= 5031 1796
= 261 1
spec 6445 51 6446
= 1 9024
= 9024 1
= 9029 193
add0 17
law 10990
refl 10586
law 10992
subst 10989 10585 17 10991 10993
addS 17 0
law 10995
subst 10988 10586 168 10994 10996
refl 10580
law 10998
subst 10987 10580 168 10997 10999
subst 10985 10580 10562 10986 11000
refl 377
law 11002
subst 10984 168 10562 11001 11003
subst 10962 10963 10843 10983 11004
refl 10959
law 11006
subst 10961 377 10843 11005 11007
* 1 5031
= 10833 11009
subst 11010 261 8823 9042 10836
subst 10842 10959 10844 11008 11011
subst 10842 10844 10840 10958 11012
subst 10841 10832 10840 11013 10836
+ 5 1798
* 10562 11015
+ 17 8679
* 8823 11017
= 11018 1
+ 1789 10358
+ 11015 11020
+ 1793 10457
+ 11017 11022
= 11023 1
+ 1798 11020
+ 5 11025
+ 8679 11022
+ 17 11027
= 11028 25
= 11027 1
+ 1789 10864
+ 8679 10457
+ 1793 11032
= 11033 10067
refl 11031
law 11035
subst 11034 10864 10838 10868 11036
+ 8679 10067
+ 1793 10035
= 11038 11039
+ 8794 8
+ 8794 1
+ 5 11042
= 11041 11043
all 11044
spec 34 1798 1746
spec 11045 1789 11046
spec 11040 10358 11047
subst 11030 11031 10839 11037 11048
refl 11026
law 11050
subst 11029 11025 10839 11049 11051
+ 11017 1
+ 17 10035
= 11053 11054
spec 7931 1798 7932
spec 11055 11020 11056
subst 11024 11026 10840 11052 11057
* 51 11015
* 17 11015
+ 11059 11060
* 51 11017
* 112 11017
+ 11062 11063
= 11064 1
+ 11015 11060
+ 11017 11063
= 11067 11053
= 11063 1
+ 69 1799
* 112 8679
+ 657 11071
= 11072 1
+ 1789 1799
+ 1793 11071
= 11075 10067
= 11071 1
* 1789 112
spec 1836 112 1837
* 657 127
= 11080 8524
refl 1761
law 11082
subst 11081 69 1789 1842 11083
= 1 11080
spec 10401 112 10402
subst 11085 1761 1799 11086 11083
subst 11077 1761 11078 11084 11087
subst 11077 11078 10358 11079 11088
refl 11074
law 11090
subst 11076 1799 10358 11089 11091
+ 1 11071
= 11072 11093
refl 11070
law 11095
subst 11094 69 1789 1842 11096
subst 11073 11074 11020 11092 11097
* 112 25
+ 657 601
= 11099 11100
spec 8881 5 8882
spec 11101 1798 11102
subst 11069 11070 11020 11098 11103
refl 11066
law 11105
subst 11068 11060 11020 11104 11106
+ 1 11063
= 11064 11108
= 11062 1
+ 358 10163
* 51 8679
+ 5207 11112
= 11113 1
+ 5 10163
+ 17 11112
= 11116 25
spec 56 1798 1746
refl 11115
law 11119
subst 11117 10163 1798 11118 11120
+ 1 11112
= 11113 11122
refl 11111
law 11124
subst 11123 358 5 9464 11125
subst 11114 11115 11015 11121 11126
spec 9471 1798 9477
subst 11110 11111 11015 11127 11128
refl 11061
law 11130
subst 11109 11059 11015 11129 11131
subst 11065 11066 11021 11107 11132
spec 10980 11015 10981
subst 11019 11061 11021 11133 11134
subst 11019 11021 10840 11058 11135
* 10562 4578
* 8823 10677
= 11138 9551
= 10677 1
* 8823 5
* 8173 17
= 11142 1
+ 358 148
+ 5207 146
= 11145 1
+ 5 148
+ 17 146
= 11148 25
refl 11147
law 11150
subst 11149 148 1798 9405 11151
+ 1 146
= 11145 11153
refl 11144
law 11155
subst 11154 358 5 9464 11156
subst 11146 11147 11015 11152 11157
spec 9572 5 9573
subst 11143 11144 11015 11158 11159
= 10677 1796
refl 4578
law 11162
subst 11161 261 8823 9042 11163
subst 11140 11141 11015 11160 11164
refl 11137
law 11166
subst 11139 4578 11015 11165 11167
* 1 10677
= 10829 11169
refl 10823
law 11171
subst 11170 168 10562 11001 11172
subst 10831 11137 11016 11168 11173
subst 10831 11016 10840 11136 11174
subst 10831 10840 10832 11014 11175
subst 10831 10832 5312 10837 11176
subst 10830 10823 5312 11177 11172
* 6952 1
= 11179 10703
= 1 10826
= 10826 1
* 457 261
* 11183 5312
* 494 238
* 11185 6952
* 1 6952
= 11186 11187
spec 4066 261 4067
refl 11184
law 11190
subst 11188 11183 5312 11189 11191
= 1 11186
* 11185 1
* 494 249
= 11194 11195
spec 4097 261 4098
spec 11196 5312 11197
subst 11193 11184 10824 11198 11191
subst 11182 11184 10651 11192 11199
refl 10824
law 11201
subst 11181 10824 10651 11200 11202
refl 10652
law 11204
subst 11180 10651 10824 11203 11205
subst 10828 5312 10823 11178 11206
* 10677 1
* 5880 11208
* 10829 3068
= 11209 11210
* 5926 59
* 902 1
* 246 11213
= 11212 11214
all 11215
* 241 17
* 11217 59
* 502 70
= 11218 11219
all 11220
all 11221
spec 663 168 1746
spec 11222 457 11223
spec 11216 4578 11224
spec 11211 10686 11225
subst 10822 10825 10652 11207 11226
refl 10707
law 11228
subst 10821 10707 10652 11227 11229
refl 10701
law 11231
subst 10820 10652 10707 11230 11232
subst 10706 10709 10692 10818 11233
+ 10698 1
= 10699 11235
refl 10697
law 11237
subst 11236 10650 10653 1746 11238
subst 10700 10701 10692 11234 11239
+ 10679 1
* 6953 11241
+ 10698 10796
= 11242 11243
* 10667 8
+ 10668 10802
= 11245 11246
all 11247
spec 74 5313 1746
spec 11248 10687 11249
spec 11244 1 11250
subst 10695 10697 10692 11240 11251
mp 10693 10694 11252
intro 11253
mp 10685 10689 11254
intro 11255
mp 10676 1746 11256
intro 11257
gen 11258
mp 10656 10665 11259
intro 11260
dne 11261
mp 10649 1746 11262
intro 11263
gen 11264
mp 10545 10640 11265
intro 11266
dne 11267
mp 10542 1746 11268
intro 11269
gen 11270
mp 233 1746 11271
intro 11272
dne 11273
intro 11274
intro 11275
intro 11276
intro 11277
gen 11278
gen 11279
gen 11280
gen 11281
mp 705 10532 11282
intro 11283
* 4343 69
= 11285 1
* 112 83
* 112 69
* 127 11288
= 11289 1
* 112 1802
* 146 148
= 1 11292
spec 10899 70 10900
refl 659
law 11295
subst 11293 659 11291 11294 11296
= 11289 1772
= 11288 1
= 1 1826
= 1826 1
subst 11301 1797 1790 1825 1833
subst 11300 1802 1790 11302 1832
* 17 64
= 10869 1
* 1 69
= 10878 59
refl 11306
law 11308
subst 11307 69 1789 1842 11309
* 1796 5
spec 10110 5 10111
* 70 5
= 10890 1796
refl 11313
law 11315
subst 11314 70 1796 1830 11316
= 1 10890
spec 1818 5 10120
subst 11318 11313 11304 11319 11316
subst 11305 11313 11311 11317 11320
subst 11305 11311 11306 11312 11321
subst 11305 11306 1790 11310 11322
= 11288 601
refl 83
law 11325
subst 11324 59 64 1811 11326
subst 11299 11304 1790 11323 11327
subst 11299 1790 1802 11303 11328
refl 11287
law 11330
subst 11298 83 1802 11329 11331
subst 11290 11291 659 11297 11332
spec 9379 59 9382
subst 11286 11287 659 11333 11334
gen 11335
gen 11336
gen 11337
gen 11338
mp 664 11284 11339
intro 11340
spec 646 1 1746
mp 592 11342 1746
* 17 10001
s 11344
= 529 11345
imp 11346 89
all 11347
imp 11348 89
s 59
* 6 11350
= 11351 650
spec 11347 11350 1746
s 64
* 193 11354
* 1 1
* 1 11356
s 11357
= 11355 11358
subst 4800 5 193 1746 4802
* 6 5
s 11361
* 5558 11362
= 11363 1
+ 11356 11357
+ 11356 11365
+ 11356 11366
+ 1 11367
+ 1 11368
+ 1 11369
+ 51 11370
+ 51 11371
* 193 193
* 193 11373
s 11374
* 6 6
* 6 11376
s 11377
= 1 11378
= 11378 1
+ 11371 51
+ 648 649
+ 648 11382
+ 648 11383
+ 5 11384
+ 5 11385
+ 5 11386
+ 51 11387
+ 11388 51
= 11389 1
+ 11370 51
+ 51 11391
+ 11387 51
+ 51 11393
= 11394 428
= 11393 1
+ 51 11369
+ 1 11397
spec 9507 11369 9509
+ 11369 51
+ 1 11400
+ 11386 51
+ 5 11402
= 11403 8
= 11402 1
+ 51 11368
+ 1 11406
spec 9507 11368 9509
+ 11368 51
+ 1 11409
+ 11385 51
+ 5 11411
= 11412 8
= 11411 1
+ 51 11367
+ 1 11415
spec 9507 11367 9509
+ 11367 51
+ 1 11418
+ 11384 51
+ 5 11420
= 11421 8
= 11420 1
+ 51 11366
+ 11356 11424
+ 648 428
+ 648 1
+ 51 11427
= 11426 11428
+ 10001 8
+ 10001 1
+ 5 11431
= 11430 11432
all 11433
spec 34 11356 1746
spec 11434 51 11435
spec 11429 11366 11436
+ 11366 51
+ 11356 11438
+ 11383 51
+ 648 11440
= 11441 11427
= 11440 1
+ 51 11365
+ 11356 11444
spec 11429 11365 11436
+ 11365 51
+ 11356 11447
+ 11382 51
+ 648 11449
= 11450 11427
= 11449 1
+ 51 11357
+ 11356 11453
spec 11429 11357 11436
+ 11357 51
+ 11356 11456
+ 649 51
+ 648 11458
= 11459 11427
+ 649 1
+ 1 649
= 11461 11462
spec 15 11357 1746
spec 11463 51 11464
refl 11457
law 11466
subst 11460 11456 11453 11465 11467
+ 11382 1
+ 648 11461
= 11469 11470
+ 10001 5
+ 11472 1
= 11473 11430
all 11474
spec 23 11356 1746
spec 11475 11357 11476
spec 11471 51 11477
subst 11452 11457 11454 11468 11478
subst 11452 11454 11444 11455 11479
refl 11448
law 11481
subst 11451 11447 11444 11480 11482
+ 11383 1
+ 648 11469
= 11484 11485
spec 11475 11365 11476
spec 11486 51 11487
subst 11443 11448 11445 11483 11488
subst 11443 11445 11424 11446 11489
refl 11439
law 11491
subst 11442 11438 11424 11490 11492
+ 11384 1
+ 648 11484
= 11494 11495
spec 11475 11366 11476
spec 11496 51 11497
subst 11423 11439 11425 11493 11498
subst 11423 11425 11415 11437 11499
refl 11419
law 11501
subst 11422 11418 11415 11500 11502
+ 11385 1
+ 5 11494
= 11504 11505
spec 22 11367 7973
spec 11506 51 11507
subst 11414 11419 11416 11503 11508
subst 11414 11416 11406 11417 11509
refl 11410
law 11511
subst 11413 11409 11406 11510 11512
+ 11386 1
+ 5 11504
= 11514 11515
spec 22 11368 7973
spec 11516 51 11517
subst 11405 11410 11407 11513 11518
subst 11405 11407 11397 11408 11519
refl 11401
law 11521
subst 11404 11400 11397 11520 11522
+ 11387 1
+ 5 11514
= 11524 11525
spec 22 11369 7973
spec 11526 51 11527
subst 11396 11401 11398 11523 11528
subst 11396 11398 11371 11399 11529
refl 11392
law 11531
subst 11395 11391 11371 11530 11532
+ 11388 1
+ 51 11524
= 11534 11535
spec 10050 11370 10051
spec 11536 51 11537
subst 11390 11392 11372 11533 11538
s 11371
= 1 11389
+ 11371 0
s 11542
+ 11388 0
s 11544
= 11545 193
add0 11371
law 11547
refl 11543
law 11549
subst 11546 11542 11371 11548 11550
addS 11371 0
law 11552
subst 11390 11543 11540 11551 11553
refl 11381
law 11555
subst 11541 11381 11540 11554 11556
= 11378 193
= 11377 1
+ 1 11356
+ 1 11560
+ 51 11561
* 428 11562
+ 5 648
+ 5 11564
+ 51 11565
* 8192 11566
= 11567 1
+ 1 11366
+ 11562 11569
+ 5 11383
+ 11566 11571
= 11572 1
+ 11561 11569
+ 51 11574
+ 11565 11571
+ 51 11576
= 11577 428
= 11576 1
+ 11560 11569
+ 1 11580
+ 11564 11571
+ 5 11582
= 11583 8
= 11582 1
+ 11356 11569
+ 1 11586
+ 648 11571
+ 5 11588
= 11589 8
+ 648 8
+ 5 11427
= 11591 11592
spec 11434 1 11435
spec 11593 11366 11594
refl 11587
law 11596
subst 11590 11586 11368 11595 11597
+ 11564 1
= 11599 11592
spec 22 11356 7973
spec 11600 11569 11601
subst 11585 11587 11369 11598 11602
refl 11581
law 11604
subst 11584 11580 11369 11603 11605
+ 11565 1
+ 5 11599
= 11607 11608
spec 22 11560 7973
spec 11609 11569 11610
subst 11579 11581 11370 11606 11611
refl 11575
law 11613
subst 11578 11574 11370 11612 11614
+ 11566 1
+ 51 11607
= 11616 11617
spec 10050 11561 10051
spec 11618 11569 11619
subst 11573 11575 11371 11615 11620
* 51 11562
* 1 11562
+ 11622 11623
* 51 11566
* 5 11566
+ 11625 11626
= 11627 1
+ 11562 11623
+ 11566 11626
= 11630 11616
= 11626 1
* 1 11561
+ 52 11633
* 5 11565
+ 8024 11635
= 11636 1
+ 1 11633
+ 5 11635
= 11639 8
= 11635 1
* 1 11560
+ 11356 11642
* 5 11564
+ 648 11644
= 11645 11427
* 5 8
+ 648 59
= 11647 11648
spec 73 1 8078
spec 11649 11356 11650
refl 11643
law 11652
subst 11646 11642 11365 11651 11653
spec 11649 11560 11650
subst 11641 11643 11366 11654 11655
refl 11638
law 11657
subst 11640 11633 11366 11656 11658
+ 1 11635
= 11636 11660
refl 11634
law 11662
subst 11661 52 1 8086 11663
subst 11637 11638 11569 11659 11664
spec 8093 11561 8094
subst 11632 11634 11569 11665 11666
refl 11629
law 11668
subst 11631 11623 11569 11667 11669
+ 1 11626
= 11627 11671
= 11625 1
* 51 11561
+ 10160 11674
* 51 11565
+ 10160 11676
= 11677 1
+ 51 11674
+ 51 11676
= 11680 428
= 11676 1
* 51 11560
+ 55 11683
* 51 11564
+ 358 11685
= 11686 1
+ 1 11683
+ 5 11685
= 11689 8
= 11685 1
* 51 11356
+ 55 11692
* 51 648
+ 358 11694
= 11695 1
+ 1 11692
+ 5 11694
= 11698 8
spec 56 11356 1746
refl 11697
law 11701
subst 11699 11692 11356 11700 11702
+ 1 11694
= 11695 11704
refl 11693
law 11706
subst 11705 55 1 8588 11707
subst 11696 11697 11560 11703 11708
spec 9475 1 9476
spec 9474 11356 11710
subst 11691 11693 11560 11709 11711
refl 11688
law 11713
subst 11690 11683 11560 11712 11714
+ 1 11685
= 11686 11716
refl 11684
law 11718
subst 11717 55 1 8588 11719
subst 11687 11688 11561 11715 11720
spec 9474 11560 11710
subst 11682 11684 11561 11721 11722
refl 11679
law 11724
subst 11681 11674 11561 11723 11725
+ 1 11676
= 11677 11727
refl 11675
law 11729
subst 11728 10160 51 10175 11730
subst 11678 11679 11562 11726 11731
spec 10182 11561 10183
subst 11673 11675 11562 11732 11733
refl 11624
law 11735
subst 11672 11622 11562 11734 11736
subst 11628 11629 11570 11670 11737
spec 8196 1 8197
spec 8195 11562 11739
subst 11568 11624 11570 11738 11740
subst 11568 11570 11371 11621 11741
* 428 11373
* 8192 11376
= 11744 8193
= 11376 1
* 428 428
* 8192 8192
= 11748 1
+ 428 11560
spec 10049 11560 10606
* 1 428
+ 10180 11752
* 51 8192
* 5 8192
+ 11754 11755
= 11756 1
+ 428 11752
+ 8192 11755
= 11759 10048
= 11755 1
+ 52 11356
+ 8024 648
+ 1 648
= 11763 11764
refl 11762
law 11766
subst 11765 52 1 8086 11767
spec 8093 1 8094
subst 11761 11762 11560 11768 11769
refl 11758
law 11771
subst 11760 11752 11560 11770 11772
+ 1 11755
= 11756 11774
= 11754 1
+ 10160 358
= 11777 1
+ 51 55
+ 51 358
= 11780 428
refl 11779
law 11782
subst 11781 55 1 8588 11783
+ 1 358
= 11777 11785
refl 10181
law 11787
subst 11786 10160 51 10175 11788
subst 11778 11779 428 11784 11789
spec 10182 1 10183
subst 11776 10181 428 11790 11791
refl 11753
law 11793
subst 11775 10180 428 11792 11794
subst 11757 11758 11750 11773 11795
spec 8195 428 11739
subst 11749 11753 11750 11796 11797
subst 11749 11750 11562 11751 11798
* 428 193
* 8192 6
= 11801 8193
refl 11800
law 11803
subst 11802 193 428 10629 11804
* 1 6
= 11376 11806
refl 11373
law 11808
subst 11807 193 428 10629 11809
subst 11746 11800 11747 11805 11810
subst 11746 11747 11562 11799 11811
refl 11743
law 11813
subst 11745 11373 11562 11812 11814
* 1 11376
= 11377 11816
refl 11374
law 11818
subst 11817 193 428 10629 11819
subst 11559 11743 11563 11815 11820
subst 11559 11563 11371 11742 11821
refl 11375
law 11823
subst 11558 11374 11371 11822 11824
subst 11380 11540 11381 11557 11825
subst 11380 11381 11372 11539 11826
subst 11379 11375 11372 11827 11824
+ 51 428
+ 51 11560
* 11829 11830
+ 51 8192
+ 51 11564
* 11832 11833
= 11834 1
+ 1 11569
+ 51 11836
+ 11830 11837
+ 5 11571
+ 51 11839
+ 11833 11840
= 11841 1
+ 11560 11837
+ 51 11843
+ 11564 11840
+ 51 11845
= 11846 428
= 11845 1
+ 11356 11837
+ 1 11849
+ 648 11840
+ 5 11851
= 11852 8
= 11851 1
+ 11356 11836
+ 51 11855
+ 648 11839
+ 51 11857
= 11858 428
= 11857 1
spec 11593 11569 11594
subst 11860 11587 11369 11598 11861
refl 11856
law 11863
subst 11859 11855 11369 11862 11864
spec 11429 11836 11436
subst 11854 11856 11397 11865 11866
refl 11850
law 11868
subst 11853 11849 11397 11867 11869
spec 11600 11837 11601
subst 11848 11850 11398 11870 11871
subst 11848 11398 11371 11399 11872
refl 11844
law 11874
subst 11847 11843 11371 11873 11875
+ 11833 1
+ 51 11599
= 11877 11878
spec 10050 11560 10051
spec 11879 11837 11880
subst 11842 11844 11372 11876 11881
* 51 11830
* 428 11830
+ 11883 11884
* 51 11833
* 8192 11833
+ 11886 11887
= 11888 1
+ 11830 11884
+ 11833 11887
= 11891 11877
= 11887 1
+ 1 11365
+ 11830 11894
+ 5 11382
+ 11833 11896
= 11897 1
+ 11560 11894
+ 51 11899
+ 11564 11896
+ 51 11901
= 11902 428
= 11901 1
+ 11356 11894
+ 1 11905
+ 648 11896
+ 5 11907
= 11908 8
spec 11593 11365 11594
refl 11906
law 11911
subst 11909 11905 11569 11910 11912
spec 11600 11894 11601
subst 11904 11906 11836 11913 11914
refl 11900
law 11916
subst 11903 11899 11836 11915 11917
spec 11879 11894 11880
subst 11898 11900 11837 11918 11919
* 1 11830
+ 11883 11921
* 5 11833
+ 11886 11923
= 11924 1
+ 11830 11921
+ 11833 11923
= 11927 11877
= 11923 1
+ 52 11642
+ 8024 11644
= 11931 1
+ 1 11642
+ 5 11644
= 11934 8
refl 11933
law 11936
subst 11935 11642 11365 11651 11937
+ 1 11644
= 11931 11939
refl 11930
law 11941
subst 11940 52 1 8086 11942
subst 11932 11933 11894 11938 11943
spec 8093 11560 8094
subst 11929 11930 11894 11944 11945
refl 11926
law 11947
subst 11928 11921 11894 11946 11948
+ 1 11923
= 11924 11950
= 11886 1
+ 10160 11683
+ 10160 11685
= 11954 1
+ 51 11683
+ 51 11685
= 11957 428
refl 11956
law 11959
subst 11958 11683 11560 11712 11960
= 11954 11716
refl 11953
law 11963
subst 11962 10160 51 10175 11964
subst 11955 11956 11830 11961 11965
spec 10182 11560 10183
subst 11952 11953 11830 11966 11967
refl 11922
law 11969
subst 11951 11883 11830 11968 11970
subst 11925 11926 11895 11949 11971
spec 8195 11830 11739
subst 11893 11922 11895 11972 11973
subst 11893 11895 11837 11920 11974
refl 11890
law 11976
subst 11892 11884 11837 11975 11977
+ 1 11887
= 11888 11979
refl 11885
law 11981
subst 11980 11883 11830 11968 11982
subst 11889 11890 11838 11978 11983
* 11832 1
+ 55 8193
= 11985 11986
spec 8196 428 8197
spec 11987 11830 11988
subst 11835 11885 11838 11984 11989
subst 11835 11838 11372 11882 11990
* 193 1
s 11992
* 11829 11993
* 11832 11362
= 11995 11985
= 11362 1
+ 11560 51
+ 11564 51
= 11999 1
+ 51 11356
+ 1 12001
spec 9507 11356 9509
+ 11356 51
+ 1 12004
+ 648 51
+ 5 12006
= 12007 8
= 11427 11764
spec 15 11356 1746
spec 12009 51 12010
refl 12005
law 12012
subst 12008 12004 12001 12011 12013
spec 11600 51 11601
subst 12000 12005 12002 12014 12015
subst 12000 12002 11830 12003 12016
s 11560
= 1 11999
+ 11560 0
s 12020
+ 11564 0
s 12022
= 12023 193
add0 11560
law 12025
refl 12021
law 12027
subst 12024 12020 11560 12026 12028
addS 11560 0
law 12030
subst 12000 12021 12018 12029 12031
refl 11998
law 12033
subst 12019 11998 12018 12032 12034
= 11362 193
= 11361 1
* 428 1
* 8192 5
= 12039 1
+ 55 11356
+ 358 648
= 12042 11764
refl 12041
law 12044
subst 12043 55 1 8588 12045
spec 8195 1 11739
subst 12040 12041 11560 12046 12047
= 11361 64
refl 11992
law 12050
subst 12049 193 428 10629 12051
subst 12037 12038 11560 12048 12052
refl 11993
law 12054
subst 12036 11992 11560 12053 12055
subst 11997 12018 11998 12035 12056
subst 11997 11998 11830 12017 12057
refl 11994
law 12059
subst 11996 11993 11830 12058 12060
* 1 11362
= 11363 12062
s 193
= 5558 1
+ 428 51
+ 8192 51
= 12067 1
+ 51 10610
+ 51 10578
= 12070 428
refl 12069
law 12072
subst 12071 10610 428 10612 12073
spec 10049 51 10606
subst 12068 12069 11829 12074 12075
s 428
= 1 12067
+ 428 0
s 12079
+ 8192 0
s 12081
= 12082 193
add0 428
law 12084
refl 12080
law 12086
subst 12083 12079 428 12085 12087
addS 428 0
law 12089
subst 12068 12080 12077 12088 12090
refl 12066
law 12092
subst 12078 12066 12077 12091 12093
= 5558 193
refl 12064
law 12096
subst 12095 193 428 10629 12097
subst 12065 12077 12066 12094 12098
subst 12065 12066 11829 12076 12099
* 12064 11993
refl 12101
law 12102
subst 12063 12064 11829 12100 12103
subst 11364 11994 11831 12061 12104
subst 11364 11831 11372 11991 12105
subst 11364 11372 11375 11828 12106
subst 11359 193 5 11360 12107
mp 11352 11353 12108
intro 12109
mp 11349 1746 12110
intro 12111
gen 12112
mp 196 11343 12113
intro 12114
dne 12115
intro 12116
gen 12117
mp 656 11341 12118
intro 12119
spec 198 1 1746
spec 2975 1 2976
mp 592 12122 1746
subst 4148 1 0 1746 4298
mp 2973 12123 12124
intro 12125
mp 192 12121 12126
intro 12127
gen 12128
mp 647 12120 12129
intro 12130
= 8 261
imp 12132 89
all 12133
imp 12134 89
imp 12135 631
imp 592 12136
all 12137
imp 12138 635
imp 12139 89
imp 12140 89
imp 592 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 643 12146
all 12147
imp 216 89
all 12149
imp 12150 89
imp 12151 631
imp 592 12152
all 12153
imp 12154 200
imp 12155 89
imp 12156 89
imp 592 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
ind 643
= 59 168
imp 12164 89
all 12165
imp 12166 89
imp 12151 12167
imp 592 12168
all 12169
imp 102 89
imp 12170 12171
imp 12172 89
imp 12173 89
imp 432 12174
imp 12175 89
spec 12160 193 1746
mp 432 1746 10547
= 428 0
imp 12179 89
all 12180
imp 12181 89
spec 181 0 1746
imp 108 592
imp 588 12184
all 12185
spec 125 51 1746
spec 12186 1 12187
spec 12185 0 12188
mp 592 12189 1746
mp 12151 12190 1746
mp 12182 12183 12191
intro 12192
dne 12193
intro 12194
intro 12195
gen 12196
mp 12170 1746 12197
mp 102 12198 7321
intro 12199
mp 12173 12178 12200
intro 12201
mp 12176 12177 12202
intro 12203
mp 12162 12163 12204
= 8 238
imp 12206 89
all 12207
imp 12208 89
imp 12209 631
imp 592 12210
all 12211
imp 848 89
imp 12212 12213
imp 12214 89
imp 12215 89
imp 592 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
* 5 168
= 428 12222
imp 12223 89
all 12224
imp 12225 89
* 17 261
= 59 12227
imp 12228 89
all 12229
imp 12230 89
imp 12135 12231
imp 592 12232
all 12233
= 113 12222
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
imp 12234 12239
imp 12240 89
imp 12241 89
imp 12226 12242
imp 12243 89
spec 12219 11806 1746
= 428 168
imp 12246 89
all 12247
imp 12248 89
spec 599 1 1746
spec 598 6 12250
mp 592 12251 1746
spec 432 5 1746
mp 12249 12252 12253
mp 12226 1746 12254
= 1 168
imp 12256 89
= 70 112
imp 12258 89
all 12259
imp 12260 89
= 70 148
imp 12262 89
all 12263
imp 12264 89
imp 12261 12265
spec 612 1 1746
spec 611 5 12267
spec 12266 168 12268
imp 672 720
imp 592 12270
spec 12271 1 1746
mp 592 12272 1746
spec 614 17 9883
spec 209 168 9881
mp 12135 12275 1746
mp 12257 12276 1746
mp 278 12274 12277
mp 627 12273 12278
mp 631 12269 12279
mp 12231 1746 12280
intro 12281
= 64 12222
spec 12229 5 1746
= 1796 12227
subst 4148 1 168 1746 4298
* 1 261
= 266 12287
spec 66 168 1746
spec 12288 5 12289
subst 12285 168 1 12286 12290
mp 12283 12284 12291
intro 12292
mp 12231 1746 12293
intro 12294
mp 12257 12282 12295
intro 12296
dne 12297
intro 12298
intro 12299
gen 12300
mp 12234 1746 12301
= 8 12222
imp 12303 89
all 12304
imp 12305 89
spec 6437 1 6438
spec 7494 11806 12307
mp 121 12308 1746
spec 622 1 1746
spec 621 6 12310
mp 12249 12311 12253
mp 12306 12309 12312
mp 12238 12302 12313
intro 12314
mp 12241 12255 12315
intro 12316
mp 12244 12245 12317
intro 12318
intro 12319
mp 121 1746 1746
intro 12321
intro 12322
mp 636 1746 12323
intro 12324
dne 12325
mp 121 12320 12326
intro 12327
mp 634 1746 1746
intro 12329
intro 12330
mp 636 1746 12331
intro 12332
dne 12333
mp 634 12328 12334
intro 12335
mp 637 1746 1746
intro 12337
intro 12338
mp 639 1746 12339
intro 12340
dne 12341
mp 637 12336 12342
intro 12343
mp 639 1746 6612
intro 12345
dne 12346
mp 592 12344 12347
intro 12348
mp 640 12349 1746
mp 12221 1746 12350
intro 12351
gen 12352
mp 642 1746 12353
intro 12354
dne 12355
intro 12356
gen 12357
mp 12148 12205 12358
gen 12359
mp 645 12131 12360
intro 12361
+ 8027 1
= 12363 69
imp 12364 89
all 12365
imp 12366 89
= 25 8027
imp 12368 89
all 12369
imp 12370 89
= 113 8868
imp 12372 89
all 12373
imp 12374 89
+ 8868 1
= 12376 5
imp 12377 89
all 12378
imp 12379 89
imp 12380 121
imp 12375 12381
spec 7495 8024 7496
spec 12382 59 12383
= 5 8024
imp 4147 121
spec 110 5 1746
spec 12386 8024 12387
= 1 8027
refl 8024
law 12390
subst 12389 8024 5 8050 12391
mp 12385 12388 12392
mp 12371 12384 12393
= 12376 148
imp 12395 89
all 12396
imp 12397 89
imp 592 12398
imp 9694 12399
= 147 1765
imp 12401 89
all 12402
imp 12403 89
imp 108 12404
imp 7545 12405
all 12406
= 6165 112
imp 12408 89
all 12409
imp 12410 89
+ 3088 1
= 12412 148
imp 12413 89
all 12414
imp 12415 89
imp 108 12416
imp 12411 12417
all 12418
all 12419
spec 157 5 1746
spec 12420 5 12421
spec 12407 51 12422
spec 12400 1 12423
mp 6647 12424 6649
mp 592 12425 1746
mp 12367 12394 12426
intro 12427
gen 12428
gen 12429
mp 623 12362 12430
intro 12431
+ 10580 1
= 12433 10578
imp 12434 89
all 12435
imp 12436 89
= 8746 18
imp 12438 89
all 12439
imp 12440 89
imp 12441 7492
all 12442
spec 166 5 1746
spec 12443 1 12444
spec 164 51 12445
= 169 10578
imp 12447 89
all 12448
imp 12449 89
= 12433 168
imp 12451 89
all 12452
imp 12453 89
+ 9024 1
= 12455 261
imp 12456 89
all 12457
imp 12458 89
= 12455 5
imp 12460 89
all 12461
imp 12462 89
imp 5298 12463
imp 12459 12464
+ 8204 1
= 12466 17
imp 12467 89
all 12468
imp 12469 89
= 12466 5
imp 12471 89
all 12472
imp 12473 89
imp 108 12474
imp 12470 12475
all 12476
spec 125 10578 1746
spec 12477 6 12478
spec 12465 10610 12479
= 10578 6
imp 10582 12463
spec 110 10578 1746
spec 12482 6 12483
refl 6
law 12485
subst 12256 6 8192 10599 12486
subst 10582 8192 6 12487 10579
mp 12481 12484 12488
mp 12454 12480 12489
= 7 10578
imp 12491 89
all 12492
imp 12493 89
= 400 168
imp 12495 89
all 12496
imp 12497 89
imp 186 5298
imp 12498 12499
spec 6710 193 6711
spec 12500 10610 12501
mp 173 12502 1746
= 193 10610
imp 10609 186
spec 110 193 1746
spec 12505 10610 12506
subst 10613 10610 428 10612 10627
subst 10609 428 10610 12508 10629
mp 12504 12507 12509
mp 12494 12503 12510
mp 12450 12490 12511
mp 12437 12446 12512
intro 12513
gen 12514
gen 12515
mp 616 12432 12516
intro 12517
= 1772 657
imp 12519 89
all 12520
imp 12521 89
* 112 64
= 12523 69
spec 12520 64 1746
* 127 1789
= 12526 1
* 601 5
* 1765 17
= 12529 1796
refl 12528
law 12531
subst 12530 601 17 1746 12532
= 1 12529
spec 9380 1 9381
spec 8913 5 12535
subst 12534 12528 12523 12536 12532
subst 12527 12528 69 12533 12537
mp 12524 12525 12538
intro 12539
mp 12522 1746 12540
intro 12541
gen 12542
mp 604 1746 12543
intro 12544
dne 12545
intro 12546
gen 12547
gen 12548
gen 12549
mp 613 12518 12550
intro 12551
+ 10160 1
= 12553 69
imp 12554 89
all 12555
imp 12556 89
= 428 10160
imp 12558 89
all 12559
imp 12560 89
= 12553 5
imp 12562 89
all 12563
imp 12564 89
imp 12565 592
imp 12561 12566
spec 12186 10160 12187
spec 12567 59 12568
= 51 10160
= 51 1
imp 12571 592
spec 110 51 1746
spec 12572 10160 12573
= 1 10160
refl 10160
law 12576
subst 12575 10160 51 10175 12577
mp 12570 12574 12578
mp 12561 12569 12579
= 12553 148
imp 12581 89
all 12582
imp 12583 89
imp 592 12584
imp 782 12585
= 7556 1765
imp 12587 89
all 12588
imp 12589 89
imp 108 12590
imp 668 12591
all 12592
spec 7571 5 7572
spec 12593 51 12594
spec 12586 1 12595
mp 588 12596 1746
mp 592 12597 1746
mp 12557 12580 12598
intro 12599
intro 12600
gen 12601
gen 12602
mp 600 12552 12603
intro 12604
= 51 365
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
imp 363 12610
imp 12611 89
= 51 300
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
imp 298 12617
imp 12618 89
= 51 388
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
imp 386 12624
imp 12625 89
imp 12619 12626
imp 376 12627
all 12628
all 12629
imp 12612 89
imp 12630 12631
imp 12632 89
imp 12633 89
imp 12612 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
spec 582 51 1746
s 10160
= 357 12641
imp 12642 89
all 12643
imp 12644 89
* 1 12641
+ 12646 51
= 51 12647
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
imp 12645 12652
imp 12653 89
* 168 51
s 12655
= 7 12656
imp 12657 89
all 12658
imp 12659 89
* 1 12656
+ 12661 5
= 51 12662
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
imp 12660 12667
imp 12668 89
* 380 51
s 12670
= 379 12671
imp 12672 89
all 12673
imp 12674 89
* 1 12671
+ 12676 377
= 51 12677
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
imp 12675 12682
imp 12683 89
imp 12669 12684
imp 376 12685
all 12686
all 12687
imp 12654 89
imp 12688 12689
imp 12690 89
imp 12691 89
imp 12654 12692
imp 12693 89
spec 12637 51 1746
+ 356 0
= 12696 12641
spec 12643 0 1746
= 12696 1
+ 51 51
= 1 12641
= 12641 1
= 1 12700
= 12700 1
+ 51 0
s 12705
= 12706 193
add0 51
law 12708
refl 12706
law 12710
subst 12707 12705 51 12709 12711
addS 51 0
law 12713
subst 12704 12706 356 12712 12714
refl 12700
law 12716
subst 12703 12700 356 12715 12717
= 12641 193
refl 12641
law 12720
subst 12719 10160 51 10175 12721
subst 12702 356 12700 12718 12722
subst 12701 12641 12700 12723 12721
+ 12700 0
add0 12700
law 12726
= 12696 10615
refl 12696
law 12729
subst 12728 356 12700 12718 12730
subst 12699 12725 12700 12727 12731
subst 12699 12700 12641 12724 12732
mp 12697 12698 12733
intro 12734
mp 12645 1746 12735
* 0 12641
+ 12737 51
= 51 12738
spec 12649 0 1746
= 1 12738
= 12738 1
+ 0 51
spec 3 51 1746
= 12738 10610
= 12737 1
* 0 12700
spec 49 12700 1746
= 12737 48
refl 12737
law 12750
subst 12749 12641 12700 12723 12751
subst 12746 12747 0 12748 12752
refl 12738
law 12754
subst 12745 12737 0 12753 12755
subst 12742 12743 51 12744 12756
subst 12741 12738 51 12757 12755
mp 12739 12740 12758
intro 12759
mp 12651 12736 12760
intro 12761
mp 12654 1746 12762
mp 12688 1746 6723
mp 12654 12764 12762
intro 12765
mp 12691 12763 12766
intro 12767
mp 12694 12695 12768
intro 12769
mp 12639 12640 12770
intro 12771
mp 584 12605 12772
intro 12773
imp 204 89
spec 236 1 1746
spec 235 5 12776
mp 12775 12777 1746
mp 186 1746 12778
intro 12779
dne 12780
intro 12781
gen 12782
gen 12783
mp 572 12774 12784
intro 12785
= 239 4763
imp 12787 89
all 12788
imp 12789 89
+ 4768 127
= 17 12791
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
imp 12790 12796
imp 12797 89
imp 12798 89
imp 4760 12799
imp 12800 89
imp 12801 89
imp 372 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 4788 104
imp 12810 12811
all 12812
all 12813
imp 567 12814
all 12815
= 239 359
imp 12817 89
all 12818
imp 12819 89
+ 364 127
= 17 12821
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
imp 12820 12826
imp 12827 89
imp 12828 89
imp 399 12829
imp 12830 89
imp 12831 89
imp 372 12832
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
imp 424 104
imp 12840 12841
all 12842
all 12843
ind 567
spec 426 5 1746
mp 12840 12846 1746
subst 4147 51 1 4748 12847
intro 12848
intro 12849
gen 12850
gen 12851
mp 12844 12845 12852
= 17 266
imp 12854 89
imp 1146 12855
imp 12856 89
imp 12857 89
all 12858
= 400 1481
imp 12860 89
all 12861
imp 12862 89
+ 1486 112
= 17 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12863 12869
imp 12870 89
imp 12871 89
imp 1478 12872
imp 12873 89
imp 12874 89
imp 372 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
= 5 249
imp 12884 89
imp 3038 12885
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
imp 12883 12890
spec 538 17 1746
spec 12891 5 12892
mp 12810 12893 1746
= 17 249
imp 12895 89
imp 3038 12896
imp 12897 89
imp 12898 89
all 12899
imp 5013 89
imp 5060 12901
imp 12902 89
imp 12903 89
imp 372 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
= 5 10750
imp 12913 89
imp 2956 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 12912 12919
spec 538 112 1746
spec 12920 5 12921
mp 1506 12922 1746
= 11217 1
mp 12895 1746 1746
intro 12925
intro 12926
mp 12897 1746 12927
intro 12928
dne 12929
subst 7846 17 249 12930 7853
= 11217 10750
= 1046 1224
imp 12933 89
all 12934
imp 12935 89
+ 1229 240
= 17 12937
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
imp 12936 12942
imp 12943 89
imp 12944 89
imp 1221 12945
imp 12946 89
imp 12947 89
imp 372 12948
imp 12949 89
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
all 12954
imp 12955 89
imp 2956 4147
imp 12956 12957
imp 3431 104
imp 1372 12959
all 12960
spec 12961 5 1746
spec 12958 1 12962
= 112 246
imp 12964 89
imp 3170 12965
mp 3170 1746 1746
intro 12967
intro 12968
mp 12966 1746 12969
intro 12970
dne 12971
mp 3170 12963 12972
mp 3038 1746 1746
intro 12974
intro 12975
mp 12897 1746 12976
intro 12977
dne 12978
mp 3038 12973 12979
refl 246
law 12981
subst 12932 5 1 12980 12982
subst 12924 249 17 12931 12983
mp 12964 1746 1746
intro 12985
intro 12986
mp 12966 1746 12987
intro 12988
dne 12989
subst 1756 246 17 12984 12990
mp 2960 1746 12991
intro 12992
gen 12993
mp 12900 12923 12994
intro 12995
dne 12996
mp 37 1746 12997
intro 12998
gen 12999
mp 12859 12894 13000
intro 13001
dne 13002
intro 13003
intro 13004
gen 13005
gen 13006
intro 13007
gen 13008
mp 12816 12853 13009
mp 568 12786 13010
intro 13011
imp 12859 89
= 112 249
imp 13014 89
imp 3038 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
s 11217
= 7 13021
imp 13022 89
all 13023
imp 13024 89
* 1 13021
+ 13026 5
= 112 13027
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
imp 13025 13032
imp 13033 89
imp 13034 89
all 13035
imp 5139 89
all 13037
imp 13038 89
all 13039
spec 455 5 1746
spec 13040 1 13041
spec 453 112 13042
= 127 10750
imp 13044 89
imp 2956 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
spec 13048 1 1746
= 127 365
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
imp 363 13056
imp 13057 89
= 457 300
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
imp 298 13063
imp 13064 89
= 457 388
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
imp 386 13070
imp 13071 89
imp 13065 13072
imp 1116 13073
all 13074
all 13075
= 169 1121
imp 13077 89
all 13078
imp 13079 89
+ 1126 17
= 127 13081
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
imp 13080 13086
imp 13087 89
imp 13088 89
imp 13076 13089
imp 13090 89
imp 13091 89
imp 13058 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
spec 3036 17 1746
= 357 5208
imp 13099 89
all 13100
imp 13101 89
+ 5213 51
= 112 13103
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
imp 13102 13108
imp 13109 89
* 380 127
s 13111
= 379 13112
imp 13113 89
all 13114
imp 13115 89
* 1 13112
+ 13117 377
= 240 13118
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
imp 13116 13123
imp 13124 89
imp 959 13125
imp 498 13126
all 13127
all 13128
imp 13129 13035
imp 13130 89
imp 13131 89
imp 13110 13132
imp 13133 89
spec 13095 5 1746
mp 13110 1746 1746
= 400 1222
imp 13137 89
all 13138
imp 13139 89
* 5252 240
s 13141
= 5327 13142
imp 13143 89
all 13144
imp 13145 89
* 1 13142
+ 13147 4578
= 457 13148
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
imp 13146 13153
imp 13154 89
imp 5965 13155
imp 13140 13156
* 380 457
s 13158
= 379 13159
imp 13160 89
all 13161
imp 13162 89
* 1 13159
+ 13164 377
= 494 13165
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
imp 13163 13170
imp 13171 89
imp 815 13172
imp 5017 13173
all 13174
spec 13175 5 1746
spec 13157 1 13176
= 6187 1022
imp 13178 89
all 13179
imp 13180 89
imp 6206 5298
imp 6491 13182
spec 6710 457 6711
spec 13183 458 13184
mp 498 13185 1746
spec 102 457 1746
mp 13181 13186 13187
mp 4757 13177 13188
mp 959 13189 1746
intro 13190
intro 13191
gen 13192
gen 13193
mp 13129 1746 13194
mp 13034 13195 1746
intro 13196
mp 13131 13136 13197
intro 13198
mp 13134 13135 13199
intro 13200
mp 13097 13098 13201
intro 13202
mp 3038 1746 13203
+ 503 1
* 4761 17
s 13206
= 13205 13207
imp 13208 89
all 13209
imp 13210 89
* 1 13207
+ 13212 502
= 112 13213
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
imp 13211 13218
imp 13219 89
= 239 13207
imp 13221 89
all 13222
imp 13223 89
+ 13212 127
= 112 13225
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
imp 13224 13230
imp 13231 89
* 1479 112
s 13233
= 1046 13234
imp 13235 89
all 13236
imp 13237 89
* 1 13234
+ 13239 240
= 127 13240
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
imp 13238 13245
imp 13246 89
= 7 13234
imp 13248 89
all 13249
imp 13250 89
+ 13239 5
= 127 13252
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
imp 13251 13257
imp 13258 89
imp 13259 1756
imp 13247 13260
* 4998 127
s 13262
= 169 13263
imp 13264 89
all 13265
imp 13266 89
* 1 13263
+ 13268 17
= 240 13269
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 13267 13274
imp 13275 89
= 7 13263
imp 13277 89
all 13278
imp 13279 89
+ 13268 5
= 240 13281
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
imp 13280 13286
imp 13287 89
imp 13288 104
imp 13276 13289
all 13290
imp 5965 104
imp 5953 13292
all 13293
all 13294
= 494 329
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 327 13300
imp 13301 89
= 494 341
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
imp 340 13307
imp 13308 89
imp 13309 104
imp 13302 13310
all 13311
all 13312
all 13313
spec 354 17 1746
spec 13314 5 13315
spec 13295 238 13316
spec 13291 112 13317
spec 13261 249 13318
mp 13232 13319 1746
= 1046 241
imp 13321 89
all 13322
imp 13323 89
= 1530 458
imp 13325 89
all 13326
imp 13327 89
* 458 112
s 13329
= 7 13330
imp 13331 89
all 13332
imp 13333 89
* 1 13330
+ 13335 5
= 127 13336
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 13334 13341
imp 13342 89
+ 1121 1
= 13344 13234
imp 13345 89
all 13346
imp 13347 89
+ 13239 1120
= 127 13349
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
imp 13348 13354
imp 13355 89
imp 13343 13356
imp 13328 13357
imp 4757 13126
all 13359
spec 13360 127 1746
spec 13358 1 13361
spec 92 238 1746
mp 13324 13362 13363
mp 13034 13364 1746
mp 13220 13320 13365
mp 13014 13204 13366
intro 13367
mp 13017 13051 13368
intro 13369
mp 13050 1746 13370
intro 13371
gen 13372
mp 13036 13043 13373
intro 13374
dne 13375
intro 13376
mp 481 1746 1746
intro 13378
intro 13379
mp 483 1746 13380
intro 13381
dne 13382
mp 481 13377 13383
intro 13384
mp 465 1746 1746
intro 13386
intro 13387
mp 483 1746 13388
intro 13389
dne 13390
mp 465 13385 13391
intro 13392
mp 484 1746 1746
intro 13394
intro 13395
mp 486 1746 13396
intro 13397
dne 13398
mp 484 13393 13399
intro 13400
mp 486 1746 5856
intro 13402
dne 13403
mp 372 13401 13404
intro 13405
mp 487 13406 1746
mp 13020 1746 13407
intro 13408
gen 13409
mp 489 1746 13410
intro 13411
dne 13412
mp 13013 1746 13413
intro 13414
gen 13415
mp 492 1746 13416
intro 13417
dne 13418
intro 13419
gen 13420
gen 13421
mp 539 13012 13422
intro 13423
imp 316 89
all 13425
+ 759 5
= 13427 17
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
imp 340 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
* 193 5
spec 444 13438 1746
spec 13437 17 13439
imp 348 89
all 13441
imp 13442 89
spec 13441 1 1746
= 13427 240
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
imp 340 13449
imp 13450 89
imp 13451 348
* 685 1
+ 13453 5
= 13454 457
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
imp 4976 13459
imp 13460 89
imp 13461 4985
all 13462
= 309 494
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
imp 298 13468
imp 13469 89
= 494 300
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 298 13475
imp 13476 89
imp 13470 13477
all 13478
all 13479
spec 449 112 1746
spec 13480 17 13481
spec 13463 5 13482
spec 13452 1 13483
mp 316 13484 1746
mp 307 13444 13485
intro 13486
mp 13443 1746 13487
intro 13488
gen 13489
mp 13426 13440 13490
intro 13491
dne 13492
gen 13493
gen 13494
gen 13495
mp 456 13424 13496
intro 13497
mp 298 1746 1746
intro 13499
intro 13500
mp 315 1746 13501
intro 13502
dne 13503
mp 298 1746 13504
mp 313 1746 1746
intro 13506
intro 13507
mp 315 1746 13508
intro 13509
dne 13510
spec 331 1 1746
+ 7429 17
= 13513 42
= 759 328
spec 66 294 1746
spec 13515 1 13516
refl 309
law 13518
subst 13514 308 299 13517 13519
= 1 13513
subst 13521 309 127 1746 13519
subst 2330 309 300 13520 13522
mp 301 13512 13523
intro 13524
mp 333 1746 13525
intro 13526
gen 13527
mp 312 13511 13528
intro 13529
dne 13530
mp 304 13505 13531
intro 13532
intro 13533
gen 13534
gen 13535
gen 13536
gen 13537
mp 450 13498 13538
intro 13539
= 279 168
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 278 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
imp 443 13550
all 13551
= 7 168
imp 13553 89
all 13554
imp 13555 89
+ 529 5
= 13557 0
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
imp 13556 13562
imp 13563 89
imp 13564 89
all 13565
imp 13566 89
ind 443
+ 58 0
= 13569 0
imp 13570 89
all 13571
imp 13572 89
imp 13573 89
imp 432 13574
imp 13575 89
spec 13565 0 1746
* 193 0
+ 13578 0
= 13579 0
spec 13571 0 1746
* 6 0
+ 13582 0
= 13583 1
mul0 193
law 13585
add0 13578
law 13587
subst 13584 13578 0 13586 13588
mp 13580 13581 13589
intro 13590
mp 13573 12178 13591
intro 13592
mp 13576 13577 13593
intro 13594
mp 13567 13568 13595
+ 249 5
= 13597 261
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 9672 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
mp 437 1746 1746
intro 13608
intro 13609
mp 439 1746 13610
intro 13611
dne 13612
+ 10750 5
= 13614 238
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 9763 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
= 6 261
imp 13625 89
= 5247 238
imp 13627 89
all 13628
imp 13629 89
+ 249 168
= 13631 261
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
imp 13630 13636
imp 13637 89
spec 13622 6 1746
imp 10577 89
= 5253 5
imp 13641 89
all 13642
imp 13643 89
imp 13640 13644
imp 5298 13645
spec 210 6 1746
spec 13646 261 13647
mp 6655 13648 1746
mp 13626 13649 1746
mp 13630 1746 13650
+ 266 6
= 13652 168
spec 13633 1 1746
+ 246 168
= 13655 1
s 279
+ 246 17
s 13658
= 13659 193
refl 13657
law 13661
subst 13660 279 17 1746 13662
addS 266 5
law 13664
subst 13656 13657 168 13663 13665
mp 13653 13654 13666
intro 13667
mp 13635 13651 13668
intro 13669
mp 13638 13639 13670
intro 13671
mp 13624 1746 13672
intro 13673
+ 249 0
= 13675 261
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
imp 4811 13680
imp 13681 89
spec 13622 0 1746
spec 432 112 1746
mp 4811 1746 13684
* 261 193
+ 13686 0
= 13687 168
spec 13677 193 1746
* 238 6
+ 13690 0
= 13691 1
+ 266 261
+ 246 238
= 13694 1
+ 64 1
+ 64 168
= 13696 13697
= 1 238
subst 12256 6 261 1746 12486
refl 261
law 13701
subst 13699 261 6 13700 13702
+ 58 6
refl 13704
law 13705
subst 13698 6 261 13703 13706
subst 13695 13652 168 13666 13707
mulS 261 1
law 13709
add0 13686
law 13711
subst 13692 13686 13693 13710 13712
subst 13692 13693 168 13708 13713
mp 13688 13689 13714
intro 13715
mp 13679 13685 13716
intro 13717
mp 13682 13683 13718
intro 13719
mp 13624 1746 13720
intro 13721
mp 13626 13674 13722
intro 13723
dne 13724
mp 13624 1746 13725
intro 13726
gen 13727
mp 436 13613 13728
intro 13729
dne 13730
intro 13731
mp 278 1746 1746
intro 13733
intro 13734
mp 439 1746 13735
intro 13736
dne 13737
mp 278 13732 13738
mp 13607 1746 13739
intro 13740
gen 13741
mp 442 1746 13742
intro 13743
dne 13744
intro 13745
gen 13746
mp 13552 13596 13747
gen 13748
mp 445 13540 13749
intro 13750
imp 97 432
spec 175 0 1746
spec 13752 1 13753
mp 97 13754 9654
gen 13755
mp 433 13751 13756
intro 13757
= 5 51
= 17 51
= 239 5208
imp 13761 89
all 13762
imp 13763 89
+ 5213 127
= 112 13765
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 13764 13770
imp 13771 89
= 112 1
imp 5221 13773
imp 13772 13774
= 169 5170
imp 13776 89
all 13777
imp 13778 89
+ 5175 17
= 127 13780
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
imp 13779 13785
imp 13786 89
= 7 5170
imp 13788 89
all 13789
imp 13790 89
+ 5175 5
= 127 13792
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
imp 13791 13797
imp 13798 89
imp 13799 104
imp 13787 13800
all 13801
= 457 329
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
imp 327 13807
imp 13808 89
= 457 341
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
imp 340 13814
imp 13815 89
imp 13816 104
imp 13809 13817
all 13818
all 13819
all 13820
spec 354 5 1746
spec 13821 1 13822
spec 352 0 13823
spec 13802 17 13824
spec 13775 51 13825
mp 412 13826 1746
mp 372 13827 1746
intro 13828
mp 412 1746 1746
intro 13830
intro 13831
mp 414 1746 13832
intro 13833
dne 13834
mp 412 13829 13835
intro 13836
mp 399 1746 1746
intro 13838
intro 13839
mp 414 1746 13840
intro 13841
dne 13842
mp 399 13837 13843
intro 13844
mp 415 1746 1746
intro 13846
intro 13847
mp 417 1746 13848
intro 13849
dne 13850
mp 415 13845 13851
intro 13852
mp 417 1746 5856
intro 13854
dne 13855
mp 372 13853 13856
intro 13857
mp 418 13858 1746
mp 13760 1746 13859
intro 13860
gen 13861
mp 420 1746 13862
intro 13863
dne 13864
mp 13759 1746 13865
intro 13866
gen 13867
mp 423 1746 13868
intro 13869
dne 13870
intro 13871
gen 13872
mp 427 13758 13873
intro 13874
+ 759 17
= 13876 240
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
imp 327 13881
imp 13882 89
+ 7597 112
= 13884 457
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
imp 7410 13889
imp 13890 89
= 7 6767
imp 13892 89
all 13893
imp 13894 89
+ 7597 5
= 13896 457
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
imp 13895 13901
imp 13902 89
imp 13903 4147
imp 13891 13904
+ 7609 17
= 13906 494
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
imp 6806 13911
imp 13912 89
= 7 6802
imp 13914 89
all 13915
imp 13916 89
+ 7609 5
= 13918 494
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
imp 13917 13923
imp 13924 89
imp 13925 104
imp 13913 13926
all 13927
= 267 902
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
imp 265 13933
imp 13934 89
= 279 902
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 278 13940
imp 13941 89
imp 13942 104
imp 13935 13943
all 13944
all 13945
spec 291 127 1746
spec 13946 293 13947
spec 13928 5 13948
spec 13905 1 13949
+ 6772 5
= 457 13951
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
imp 13895 13956
imp 13957 89
imp 13958 13903
+ 7631 5
= 13960 494
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
imp 806 13965
imp 13966 89
imp 815 13967
all 13968
= 902 300
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
imp 298 13974
imp 13975 89
= 309 902
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
imp 298 13981
imp 13982 89
imp 13976 13983
all 13984
all 13985
spec 320 127 1746
spec 13986 112 13987
spec 13969 17 13988
spec 13959 5 13989
mp 336 13990 1746
mp 13883 13950 13991
spec 13959 1 13989
mp 348 13993 1746
mp 13451 13992 13994
intro 13995
intro 13996
gen 13997
gen 13998
gen 13999
gen 14000
gen 14001
mp 355 13875 14002
intro 14003
mp 306 1746 13501
intro 14005
dne 14006
mp 298 1746 14007
spec 13878 1 1746
= 13513 1
subst 14010 300 127 7351 13520
mp 310 14009 14011
intro 14012
mp 13880 1746 14013
intro 14014
gen 14015
mp 303 7344 14016
intro 14017
dne 14018
mp 313 14008 14019
intro 14020
intro 14021
gen 14022
gen 14023
gen 14024
gen 14025
mp 321 14004 14026
intro 14027
imp 251 89
all 14029
= 247 13658
= 4607 6444
imp 14032 2961
spec 4616 17 4617
spec 14033 246 14034
+ 11217 127
= 14036 1
+ 10750 112
+ 11217 112
= 14038 14039
imp 627 4147
imp 121 14041
spec 214 5 1746
spec 14042 1 14043
= 400 241
imp 14045 89
all 14046
imp 14047 89
= 239 458
imp 14049 89
all 14050
imp 14051 89
+ 502 112
= 14053 457
+ 10750 127
= 14055 457
imp 14056 204
imp 14054 14057
imp 14052 14058
= 1046 1022
imp 14060 89
all 14061
imp 14062 89
+ 1120 127
= 14064 494
* 458 1
+ 14066 240
= 14067 494
imp 14068 204
imp 14065 14069
imp 14063 14070
all 14071
= 1530 1222
imp 14073 89
all 14074
imp 14075 89
+ 1445 240
= 14077 902
* 1022 1
+ 14079 17
= 14080 902
imp 14081 204
imp 14078 14082
imp 14076 14083
all 14084
all 14085
= 239 1187
imp 14087 89
all 14088
imp 14089 89
+ 1223 112
= 14091 935
* 1222 1
+ 14093 17
= 14094 935
imp 14095 204
imp 14092 14096
imp 14090 14097
all 14098
all 14099
all 14100
= 247 1036
= 250 1036
imp 14103 204
imp 14102 14104
imp 245 14105
all 14106
all 14107
all 14108
all 14109
spec 259 240 1746
spec 14110 127 14111
spec 14101 17 14112
spec 14086 112 14113
spec 14072 1 14114
spec 14059 5 14115
mp 14048 14116 1746
mp 251 14117 1746
mp 248 14118 1746
mp 108 14044 14119
= 1046 458
imp 14121 89
all 14122
imp 14123 89
= 14036 457
= 14038 457
imp 14126 627
imp 14125 14127
imp 14124 14128
= 1530 1022
imp 14130 89
all 14131
imp 14132 89
+ 1120 240
= 14134 494
+ 14066 127
= 14136 494
imp 14137 204
imp 14135 14138
imp 14133 14139
all 14140
= 1023 1222
imp 14142 89
all 14143
imp 14144 89
+ 1445 457
= 14146 902
imp 14147 14082
imp 14145 14148
all 14149
all 14150
spec 14101 112 14112
spec 14151 17 14152
spec 14141 5 14153
spec 14129 1 14154
mp 245 14155 1746
mp 248 14156 1746
mp 251 14157 1746
mp 204 14120 14158
subst 4800 5 1 14159 4802
subst 4148 1 5 14160 4298
refl 13658
law 14162
subst 14040 5 1 14161 14163
= 1 14053
refl 250
law 14166
subst 14165 250 240 1746 14167
subst 2644 250 13658 14164 14168
subst 14037 240 13658 14169 1746
mp 14031 14035 14170
mp 2960 1746 14171
intro 14172
gen 14173
mp 14030 1746 14174
intro 14175
dne 14176
mp 37 1746 14177
intro 14178
gen 14179
mp 270 1746 14180
intro 14181
dne 14182
intro 14183
mp 283 1746 1746
intro 14185
intro 14186
mp 285 1746 14187
intro 14188
dne 14189
mp 283 14184 14190
intro 14191
mp 285 1746 13735
intro 14193
dne 14194
mp 278 14192 14195
intro 14196
mp 286 14197 1746
intro 14198
mp 271 1746 1746
intro 14200
intro 14201
mp 273 1746 14202
intro 14203
dne 14204
mp 271 14199 14205
intro 14206
mp 265 1746 1746
intro 14208
intro 14209
mp 273 1746 14210
intro 14211
dne 14212
mp 265 14207 14213
intro 14214
mp 274 14215 1746
intro 14216
intro 14217
gen 14218
gen 14219
gen 14220
gen 14221
mp 292 14028 14222
intro 14223
s 14036
+ 14225 1
= 14226 14036
imp 14227 89
all 14228
imp 14229 89
spec 181 247 1746
+ 14053 1
= 14232 14036
imp 14233 89
all 14234
imp 14235 89
= 14226 14053
imp 14237 89
all 14238
imp 14239 89
+ 13329 240
s 14241
+ 14242 1
* 458 17
+ 14244 127
= 14243 14245
imp 14246 89
all 14247
imp 14248 89
+ 14245 1
= 14250 5
imp 14251 89
all 14252
imp 14253 89
= 14243 5
imp 14255 89
all 14256
imp 14257 89
imp 14254 14258
imp 14249 14259
* 1022 127
+ 14261 457
s 14262
+ 14263 1
= 14264 17
imp 14265 89
all 14266
imp 14267 89
= 14264 5
imp 14269 89
all 14270
imp 14271 89
imp 108 14272
imp 14268 14273
all 14274
s 247
spec 125 14276 1746
spec 14275 250 14277
spec 14260 247 14278
+ 11217 241
+ 14280 1
= 14281 14053
imp 14282 89
all 14283
imp 14284 89
= 14226 14280
imp 14286 89
all 14287
imp 14288 89
+ 13329 458
= 14243 14290
imp 14291 89
all 14292
imp 14293 89
+ 14290 1
= 14295 5
imp 14296 89
all 14297
imp 14298 89
imp 14299 14258
imp 14294 14300
spec 14275 13694 14277
spec 14301 250 14302
+ 11217 238
+ 14304 1
= 14305 14280
imp 14306 89
all 14307
imp 14308 89
= 14226 14304
imp 14310 89
all 14311
imp 14312 89
+ 13329 241
= 14243 14314
imp 14315 89
all 14316
imp 14317 89
+ 14314 1
= 14319 5
imp 14320 89
all 14321
imp 14322 89
imp 14323 14258
imp 14318 14324
+ 246 261
spec 14275 14326 14277
spec 14325 13694 14327
= 14276 14326
= 14225 1
imp 14330 14258
spec 110 14276 1746
spec 14331 14326 14332
= 1 14304
addS 246 112
law 14335
refl 14326
law 14337
subst 14334 14326 14276 14336 14338
mp 14329 14333 14339
mp 14313 14328 14340
+ 11217 1
= 14342 11217
imp 14343 89
all 14344
imp 14345 89
+ 13329 1
= 14347 13329
imp 14348 89
all 14349
imp 14350 89
+ 13329 5
= 14319 14352
imp 14353 89
all 14354
imp 14355 89
imp 2923 14356
imp 14351 14357
+ 14261 1
= 14359 14261
imp 14360 89
all 14361
imp 14362 89
+ 14261 17
+ 14364 1
+ 14261 5
= 14365 14366
imp 14367 89
all 14368
imp 14369 89
imp 108 14370
imp 14363 14371
all 14372
+ 5718 1
= 14374 112
imp 14375 89
all 14376
imp 14377 89
+ 5718 17
+ 14379 1
= 14380 135
imp 14381 89
all 14382
imp 14383 89
imp 108 14384
imp 14378 14385
all 14386
all 14387
spec 144 246 1746
spec 14388 246 14389
spec 14373 261 14390
spec 14358 238 14391
spec 92 246 1746
mp 14346 14392 14393
mp 245 14394 1746
mp 14309 14341 14395
mp 14289 14303 14396
+ 502 1
= 14398 14053
imp 14399 89
all 14400
imp 14401 89
= 14281 502
imp 14403 89
all 14404
imp 14405 89
= 14295 14244
imp 14407 89
all 14408
imp 14409 89
+ 14244 1
= 14411 5
imp 14412 89
all 14413
imp 14414 89
imp 14415 14299
imp 14410 14416
+ 14261 1022
+ 14418 1
= 14419 17
imp 14420 89
all 14421
imp 14422 89
= 14419 5
imp 14424 89
all 14425
imp 14426 89
imp 108 14427
imp 14423 14428
all 14429
spec 125 13694 1746
spec 14430 249 14431
spec 14417 250 14432
* 241 168
+ 14434 1
= 14435 502
imp 14436 89
all 14437
imp 14438 89
= 14281 14434
imp 14440 89
all 14441
imp 14442 89
* 458 261
= 14295 14444
imp 14445 89
all 14446
imp 14447 89
+ 14444 1
= 14449 5
imp 14450 89
all 14451
imp 14452 89
imp 14453 14299
imp 14448 14454
spec 14430 13690 14431
spec 14455 249 14456
= 13694 13690
= 14280 1
imp 14459 14299
spec 110 13694 1746
spec 14460 13690 14461
= 1 14434
mulS 238 5
law 14464
refl 13690
law 14466
subst 14463 13690 13694 14465 14467
mp 14458 14462 14468
mp 14443 14457 14469
= 14449 1120
imp 14471 89
all 14472
imp 14473 89
imp 5298 14474
imp 13328 14475
= 1023 1022
imp 14477 89
all 14478
imp 14479 89
* 1022 17
+ 14481 1
= 14482 1445
imp 14483 89
all 14484
imp 14485 89
imp 108 14486
imp 14480 14487
all 14488
= 1971 112
imp 14490 89
all 14491
imp 14492 89
* 1222 17
+ 14494 1
= 14495 148
imp 14496 89
all 14497
imp 14498 89
imp 108 14499
imp 14493 14500
all 14501
all 14502
spec 157 238 1746
spec 14503 238 14504
spec 14489 6 14505
spec 14476 1 14506
mp 13324 14507 13363
mp 186 14508 1746
mp 14439 14470 14509
mp 14406 14433 14510
= 250 250
spec 14400 17 1746
mp 14512 14513 14167
intro 14514
mp 14402 14511 14515
mp 14285 14397 14516
mp 14240 14279 14517
= 250 247
= 14053 1
imp 14520 14254
spec 110 250 1746
spec 14521 247 14522
= 1 14036
refl 247
law 14525
subst 14524 247 240 1746 14526
subst 14520 240 247 14527 1746
mp 14519 14523 14528
mp 14236 14518 14529
mp 14230 14231 14530
intro 14531
mp 186 14532 12778
intro 14533
dne 14534
intro 14535
intro 14536
intro 14537
gen 14538
gen 14539
gen 14540
gen 14541
gen 14542
gen 14543
mp 260 14224 14544
intro 14545
imp 4148 89
spec 209 5 9881
imp 635 627
spec 206 5 1746
spec 14549 1 14550
mp 200 14551 1746
mp 204 14548 14552
spec 12386 1 12387
subst 4148 1 5 1746 4298
mp 104 14554 14555
mp 108 1746 14556
intro 14557
mp 14547 14553 14558
intro 14559
gen 14560
gen 14561
mp 237 14546 14562
intro 14563
imp 117 89
= 221 220
* 112 193
= 220 14567
= 17 112
imp 14568 14569
imp 1311 14570
= 14567 221
= 112 5
imp 14572 14573
imp 7492 14574
all 14575
spec 226 5 1746
spec 14576 17 14577
spec 14571 1 14578
imp 12213 672
spec 206 17 1746
spec 14580 5 14581
mp 14565 14582 1746
mp 683 14579 14583
* 112 6
= 1 14585
refl 220
law 14587
subst 14586 220 221 1746 14588
mp 14566 14584 14589
subst 4800 5 17 14590 4802
mp 37 1746 14591
intro 14592
= 14567 220
imp 14594 2960
imp 132 14595
* 127 193
= 14597 221
= 127 5
imp 14598 14599
imp 6434 14600
all 14601
spec 226 17 1746
spec 14602 5 14603
spec 14596 1 14604
mp 117 14605 1746
mp 222 14606 1746
mp 37 1746 14607
intro 14608
mp 14565 14593 14609
intro 14610
dne 14611
intro 14612
gen 14613
gen 14614
gen 14615
mp 230 14564 14616
intro 14617
= 11806 0
= 127 128
= 1 8210
refl 9028
law 14622
subst 14621 9028 112 9032 14623
subst 14620 0 1 12124 14624
subst 1756 113 17 1746 14625
intro 14626
= 13696 0
= 8697 0
imp 14629 191
spec 218 64 1746
spec 14630 1 14631
+ 1789 5
= 14633 1
= 1 12222
mulS 1 5
law 14636
refl 11806
law 14638
subst 14635 11806 13696 14637 14639
subst 14634 11806 0 1746 14640
mp 14628 14632 14641
mp 191 14627 14642
intro 14643
+ 14585 11806
+ 14585 0
= 14645 14646
+ 1 12222
= 14648 10615
= 12222 0
imp 14649 14650
+ 1 12227
= 14652 13
= 12227 5
imp 14653 14654
all 14655
spec 46 11806 1746
spec 14656 0 14657
spec 14651 14585 14658
* 127 168
+ 14660 12222
= 14661 1
* 113 6
* 6249 168
= 14664 1
* 17 6
* 112 168
= 14667 1
+ 14660 0
= 1 14669
add0 14585
law 14671
refl 14646
law 14673
subst 14670 14646 14585 14672 14674
= 1 14660
refl 14585
law 14677
subst 14676 14585 14666 1746 14678
subst 14668 14585 14646 14675 14679
* 1 168
= 14664 14681
refl 14663
law 14683
subst 14682 113 17 1746 14684
subst 14665 14666 14646 14680 14685
+ 1798 112
+ 64 14687
+ 1 14688
= 1 14664
* 6444 8192
+ 5 127
* 14692 10562
= 14693 1
+ 1 64
+ 14695 14687
+ 10843 1
+ 5 8697
= 14697 14698
spec 22 64 7973
spec 14699 14687 14700
* 1 8192
* 112 8192
+ 14702 14703
* 5 10562
* 127 10562
+ 14705 14706
= 14707 1
+ 14695 14703
+ 10843 14706
= 14710 14697
= 14706 1
+ 112 1798
spec 8429 1798 8430
+ 8868 148
* 127 51
+ 14716 146
= 14717 1
+ 112 148
+ 127 146
= 14720 128
refl 14719
law 14722
subst 14721 148 1798 9405 14723
= 14717 11153
spec 53 112 1746
refl 14715
law 14727
subst 14725 8868 112 14726 14728
subst 14718 14719 14713 14724 14729
* 127 428
+ 14716 1772
= 14731 14732
spec 10921 51 10922
spec 14733 5 14734
subst 14712 14715 14713 14730 14735
subst 14712 14713 14687 14714 14736
refl 14709
law 14738
subst 14711 14703 14687 14737 14739
+ 1 14706
= 14707 14741
= 14705 1
+ 52 64
+ 8024 1789
+ 1 1789
= 14745 14746
refl 14744
law 14748
subst 14747 52 1 8086 14749
spec 8093 5 8094
subst 14743 14744 14695 14750 14751
refl 14704
law 14753
subst 14742 14702 14695 14752 14754
subst 14708 14709 14696 14740 14755
* 14692 1
+ 59 1772
= 14757 14758
spec 79 112 8104
spec 14759 8192 14760
subst 14694 14704 14696 14756 14761
subst 14694 14696 14689 14701 14762
* 6444 6
* 14692 168
= 14765 14757
refl 14764
law 14767
subst 14766 6 8192 10599 14768
spec 8429 1 8430
subst 14682 113 6444 14770 14684
subst 14665 14764 14691 14769 14771
subst 14665 14691 14689 14763 14772
subst 14690 14663 14689 14773 14684
+ 14687 14695
+ 8679 127
+ 14776 10843
= 14777 1
+ 64 112
+ 1 14779
+ 1798 14780
+ 1789 127
+ 5 14782
+ 8679 14783
= 14784 1
+ 1798 14779
+ 1 14786
+ 8679 14782
+ 5 14788
= 14789 8
+ 8679 8697
+ 1789 10035
= 14791 14792
spec 11045 64 11046
spec 14793 112 14794
refl 14787
law 14796
subst 14790 14786 14688 14795 14797
spec 11045 1 11046
spec 10037 14779 14799
subst 14785 14787 14689 14798 14800
+ 112 14695
+ 1798 14802
+ 127 10843
+ 8679 14804
= 14805 10035
= 14804 1
+ 112 64
+ 1 14808
+ 127 1789
+ 5 14810
= 14811 8
spec 8429 64 8430
refl 14809
law 14814
subst 14812 14808 14779 14813 14815
spec 8451 64 8452
subst 14807 14809 14780 14816 14817
refl 14803
law 14819
subst 14806 14802 14780 14818 14820
+ 14776 1
+ 8679 128
= 14822 14823
+ 8794 5
+ 14825 1
= 14826 11041
all 14827
spec 23 1798 1746
spec 14828 112 14829
spec 14824 14695 14830
subst 14778 14803 14781 14821 14831
subst 14778 14781 14689 14801 14832
+ 14687 11806
+ 14776 12222
= 14835 14822
= 12222 1
= 12222 59
subst 14838 6 8192 10599 14639
subst 14837 14702 14695 14752 14839
refl 14834
law 14841
subst 14836 11806 14695 14840 14842
= 14661 14648
= 14660 1
= 14660 1772
subst 14846 6 8192 10599 14678
subst 14845 14703 14687 14737 14847
refl 14645
law 14849
subst 14844 14585 14687 14848 14850
subst 14662 14834 14775 14843 14851
subst 14662 14775 14689 14833 14852
subst 14662 14689 14663 14774 14853
subst 14662 14663 14646 14686 14854
mp 14647 14659 14855
mp 14619 14644 14856
mp 2960 1746 14857
intro 14858
gen 14859
mp 116 1746 14860
intro 14861
dne 14862
intro 14863
intro 14864
gen 14865
gen 14866
gen 14867
mp 227 14618 14868
intro 14869
+ 5 193
= 14871 0
= 193 0
imp 14872 14873
imp 217 14874
all 14875
= 10615 0
= 0 0
imp 14877 14878
ind 217
refl 0
law 14881
intro 14882
mp 14879 14880 14883
= 9 0
nz 8
law 14886
s 18
= 14888 1
+ 17 6
= 1 14890
addS 5 1
law 14892
refl 14871
law 14894
subst 14891 14871 9 14893 14895
subst 14889 14871 0 1746 14896
mp 14885 14887 14897
intro 14898
dne 14899
intro 14900
intro 14901
gen 14902
mp 14876 14884 14903
gen 14904
mp 219 14870 14905
intro 14906
spec 6710 1 6711
spec 9648 5 14908
spec 5539 1 5540
mp 108 14910 1746
mp 187 14911 1746
mp 186 14909 14912
mp 204 14913 1746
mp 6692 6693 14914
intro 14915
dne 14916
intro 14917
intro 14918
gen 14919
gen 14920
mp 215 14907 14921
intro 14922
mp 192 12121 1746
spec 1303 1 1746
+ 238 5
= 14926 1
= 1 133
refl 135
law 14929
subst 14928 135 17 1746 14930
subst 7846 17 135 14931 7853
= 14926 128
+ 51 6444
+ 112 193
+ 127 6
= 1 14936
= 14936 1
+ 112 428
+ 127 8192
= 14940 1
+ 51 113
+ 51 6249
= 14943 428
refl 14942
law 14945
subst 14944 113 6444 14770 14946
+ 127 428
+ 51 128
= 14948 14949
spec 8441 51 8442
spec 14950 1 14951
subst 14941 14942 14934 14947 14952
= 14936 128
refl 14935
law 14955
subst 14954 193 428 10629 14956
subst 14938 14939 14934 14953 14957
subst 14937 14935 14934 14958 14956
+ 8823 1
+ 8173 5
= 14961 1
+ 8173 1
= 14963 14949
spec 10050 112 10051
spec 14964 1 14965
subst 14962 14942 14934 14947 14966
= 14926 13
refl 400
law 14969
subst 14968 261 8823 9042 14970
subst 14927 14960 14934 14967 14971
subst 14927 14934 14935 14959 14972
subst 14933 193 5 11360 14973
subst 14927 135 17 14932 14974
mp 1264 14925 14975
intro 14976
mp 1305 1746 14977
intro 14978
gen 14979
mp 196 14924 14980
intro 14981
dne 14982
mp 1267 1746 14983
intro 14984
= 112 113
= 1 9028
refl 10585
law 14988
subst 14987 10585 17 10991 14989
subst 14986 0 1 12124 14990
subst 13773 25 5 1746 14991
mp 37 1746 14992
intro 14993
dne 14994
mp 1267 1746 14995
intro 14996
mp 192 14985 14997
intro 14998
dne 14999
mp 1267 1746 15000
intro 15001
gen 15002
mp 107 1746 15003
intro 15004
dne 15005
intro 15006
intro 15007
gen 15008
gen 15009
mp 211 14923 15010
intro 15011
= 8 168
imp 15013 89
all 15014
imp 15015 89
imp 569 15016
all 15017
imp 206 15018
all 15019
imp 97 89
imp 15021 12151
all 15022
ind 206
mp 97 1746 9654
intro 15025
dne 15026
intro 15027
gen 15028
mp 15023 15024 15029
= 25 261
imp 15031 89
all 15032
imp 15033 89
spec 175 1 1746
spec 174 17 15035
spec 14580 1 1746
= 239 6
imp 15038 89
all 15039
imp 15040 89
imp 848 15041
spec 175 17 1746
spec 15042 1 15043
mp 121 15044 1746
subst 6707 193 5 11360 15045
mp 1267 1746 15046
intro 15047
mp 635 15037 15048
mp 627 15036 15049
subst 12209 193 5 11360 15050
mp 15034 1746 15051
intro 15052
gen 15053
mp 196 14924 15054
intro 15055
dne 15056
mp 15016 1746 15057
intro 15058
spec 97 6 1746
subst 12135 0 1 12124 15060
mp 15016 1746 15061
intro 15062
mp 192 15059 15063
intro 15064
dne 15065
intro 15066
gen 15067
intro 15068
gen 15069
mp 15020 15030 15070
mp 207 15012 15071
intro 15072
imp 14873 89
= 6 193
imp 15075 89
all 15076
imp 15077 89
imp 15074 15078
imp 198 15079
all 15080
imp 14878 89
= 0 193
imp 15083 89
all 15084
imp 15085 89
imp 15082 15086
ind 198
mp 14878 1746 14882
intro 15089
dne 15090
intro 15091
mp 15087 15088 15092
= 193 193
spec 15076 1 1746
refl 193
law 15096
mp 15094 15095 15097
intro 15098
intro 15099
intro 15100
gen 15101
mp 15081 15093 15102
mp 199 15073 15103
intro 15104
mp 186 14909 1746
spec 110 1 1746
spec 109 5 15107
subst 4800 5 1 1746 4802
mp 4148 15108 15109
mp 204 15106 15110
mp 6692 6693 15111
intro 15112
intro 15113
gen 15114
gen 15115
mp 190 15105 15116
intro 15117
nz 1
law 15119
= 14871 10583
+ 1 6
= 15122 10615
= 6 0
imp 15123 15124
+ 1 168
= 15126 13
= 168 5
imp 15127 15128
all 15129
spec 46 193 1746
spec 15130 0 15131
spec 15125 5 15132
= 14890 1
= 1 10585
refl 10583
law 15136
subst 15135 10583 5 10589 15137
subst 10561 5 10583 15138 1746
+ 17 8192
= 15140 1
+ 17 428
= 15142 10571
spec 8282 51 8283
spec 15143 1 15144
subst 15141 9506 10558 10569 15145
= 14890 25
subst 15147 193 428 10629 14895
subst 15134 9505 10558 15146 15148
subst 15134 10558 7 10604 15149
subst 15134 7 10583 15139 15150
mp 15121 15133 15151
mp 14873 15120 15152
mp 89 1746 15153
intro 15154
gen 15155
mp 179 1746 15156
intro 15157
dne 15158
intro 15159
gen 15160
mp 182 15118 15161
intro 15162
spec 12496 1 1746
+ 261 5
= 15165 193
= 1 135
refl 25
law 15168
subst 15167 25 5 1746 15169
subst 4800 5 25 15170 4802
= 15165 1
+ 51 42
s 25
s 135
= 1 15175
= 15175 1
+ 42 51
+ 5 112
+ 15179 51
= 15180 1
+ 1 10562
spec 9507 17 9509
+ 1 10580
+ 5 9024
= 15185 8
refl 15184
law 15187
subst 15186 10580 10562 10986 15188
+ 15179 1
= 15190 8280
spec 22 17 7973
spec 15191 51 15192
subst 15181 15184 15182 15189 15193
subst 15181 15182 15173 15183 15194
s 42
= 1 15180
+ 42 0
s 15198
+ 15179 0
s 15200
= 15201 193
add0 42
law 15203
refl 15199
law 15205
subst 15202 15198 42 15204 15206
addS 42 0
law 15208
subst 15181 15199 15196 15207 15209
refl 15178
law 15211
subst 15197 15178 15196 15210 15212
= 15175 193
spec 6445 1 6446
refl 15174
law 15216
subst 15214 25 42 15215 15217
subst 15177 15196 15178 15213 15218
subst 15177 15178 15173 15195 15219
subst 15176 15174 15173 15220 15217
+ 8823 5
= 15222 1
+ 51 135
= 15224 428
refl 10571
law 15226
subst 15225 25 42 15215 15227
= 14960 14942
spec 10050 17 10051
spec 15229 1 15230
subst 15223 10571 15173 15228 15231
= 15165 13
refl 169
law 15234
subst 15233 168 10562 11001 15235
subst 15172 10570 15173 15232 15236
subst 15172 15173 15174 15221 15237
subst 15166 25 5 15171 15238
mp 170 15164 15239
intro 15240
mp 12498 1746 15241
intro 15242
gen 15243
mp 107 1746 15244
intro 15245
dne 15246
intro 15247
gen 15248
gen 15249
mp 176 15163 15250
intro 15251
spec 130 1 1746
+ 113 5
= 15254 18
= 8746 113
= 6249 112
imp 15256 15257
= 6117 8
= 6116 5
imp 15259 15260
all 15261
spec 40 113 1746
spec 15262 17 15263
spec 15258 5 15264
+ 6249 17
= 15266 1
+ 1 15179
+ 133 5
= 1 15269
= 15269 1
+ 17 127
+ 15272 5
= 15273 1
+ 5 6444
spec 32 112 8298
+ 17 6249
= 15277 25
refl 8280
law 15279
subst 15278 113 6444 14770 15280
+ 15272 1
+ 17 128
= 15282 15283
spec 7931 112 7932
spec 15284 1 15285
subst 15274 8280 15275 15281 15286
subst 15274 15275 15268 15276 15287
= 15269 13
spec 8429 5 8430
refl 159
law 15291
subst 15289 135 15179 15290 15292
subst 15271 15190 15268 15288 15293
subst 15270 159 15268 15294 15292
+ 6444 5
+ 14692 17
= 15297 1
+ 1 135
+ 5 133
= 15300 8
refl 15299
law 15302
subst 15301 135 15179 15290 15303
+ 14692 1
= 15305 8450
spec 22 112 7973
spec 15306 5 15307
subst 15298 15299 15268 15304 15308
= 15266 42
refl 15254
law 15311
subst 15310 113 6444 14770 15312
subst 15267 15296 15268 15309 15313
subst 15267 15268 159 15295 15314
subst 15267 159 18 1746 15315
mp 15255 15265 15316
mp 114 15253 15317
intro 15318
mp 132 1746 15319
intro 15320
gen 15321
mp 162 1746 15322
intro 15323
dne 15324
intro 15325
gen 15326
gen 15327
gen 15328
mp 167 15252 15329
intro 15330
+ 1748 1
= 15332 146
imp 15333 89
all 15334
imp 15335 89
+ 1750 1
= 15337 1748
imp 15338 89
all 15339
imp 15340 89
+ 1798 1772
+ 1748 15342
= 15343 146
spec 15339 15342 1746
+ 8679 64
+ 1750 15346
= 15347 1807
= 1 7819
refl 764
law 15350
subst 15349 764 127 1746 15351
subst 1774 127 764 15352 1776
* 7819 5
+ 8679 15354
+ 1750 15355
* 7819 1
= 15356 15357
= 1 6249
refl 113
law 15360
subst 15359 113 17 1746 15361
subst 7846 17 113 15362 7853
= 15356 1
+ 1798 8794
+ 1766 15365
+ 64 15366
* 764 113
* 7819 6249
= 1 15369
= 15369 1
+ 5 240
* 15372 6444
+ 17 457
* 15374 14692
= 15375 1
+ 64 1798
+ 1766 8794
+ 15377 15378
+ 1789 8679
* 127 457
+ 4072 15381
+ 15380 15382
= 15383 1
+ 1798 15378
+ 64 15385
+ 8679 15382
+ 1789 15387
= 15388 8697
+ 8679 7901
+ 4072 10035
= 15390 15391
spec 11045 1766 11046
spec 15392 8794 15393
refl 15386
law 15395
subst 15389 15385 15366 15394 15396
+ 15380 1
= 15398 14792
spec 8814 1798 8815
spec 15399 15378 15400
subst 15384 15386 15367 15397 15401
* 5 6444
* 240 6444
+ 15403 15404
* 17 14692
* 457 14692
+ 15406 15407
= 15408 1
+ 15377 15404
+ 15380 15407
= 15411 15398
= 15407 1
+ 8189 1748
+ 4080 1750
= 15415 1
+ 1766 1748
+ 4072 1750
= 15418 7901
spec 3093 112 3094
refl 15417
law 15421
subst 15419 1748 8794 15420 15422
+ 1 1750
= 15415 15424
refl 15414
law 15426
subst 15425 8189 1766 8514 15427
subst 15416 15417 15378 15423 15428
* 457 8
+ 4080 3069
= 15430 15431
* 494 8
+ 3120 3068
= 15433 15434
all 15435
spec 74 240 1746
spec 15436 1 15437
spec 15432 112 15438
subst 15413 15414 15378 15429 15439
refl 15410
law 15441
subst 15412 15404 15378 15440 15442
+ 1 15407
= 15408 15444
= 15406 1
+ 59 1798
+ 69 8679
= 15448 10865
refl 15447
law 15450
subst 15449 59 64 1811 15451
spec 8041 1 8042
spec 72 112 15453
subst 15446 15447 15377 15452 15454
refl 15405
law 15456
subst 15445 15403 15377 15455 15457
subst 15409 15410 15379 15443 15458
* 15374 1
+ 70 3069
= 15460 15461
* 135 1
+ 601 59
= 15463 15464
all 15465
spec 80 5 1746
spec 15466 240 15467
spec 15462 6444 15468
subst 15376 15405 15379 15459 15469
subst 15376 15379 15367 15402 15470
* 15372 113
* 15374 6249
= 15473 15460
refl 15472
law 15475
subst 15474 113 6444 14770 15476
* 1 6249
= 15369 15478
spec 8135 5 8136
refl 15368
law 15481
subst 15479 764 15372 15480 15482
subst 15371 15472 15373 15477 15483
subst 15371 15373 15367 15471 15484
subst 15370 15368 15367 15485 15482
+ 1766 1798
+ 64 15487
+ 8794 15488
+ 4072 8679
+ 1789 15490
+ 15381 15491
= 15492 1
+ 8794 15487
+ 64 15494
+ 15381 15490
+ 1789 15496
= 15497 8697
= 15496 1
+ 8794 1798
+ 1766 15500
+ 15381 8679
+ 4072 15502
= 15503 7901
+ 15381 1
+ 1 15381
= 15505 15506
spec 15 8794 1746
spec 15507 1798 15508
refl 15501
law 15510
subst 15504 15500 15365 15509 15511
+ 15381 7901
+ 4072 15505
= 15513 15514
* 240 494
+ 15516 8
+ 15516 1
+ 5 15518
= 15517 15519
all 15520
spec 34 8794 1746
spec 15521 1766 15522
spec 15515 1798 15523
subst 15499 15501 15366 15512 15524
refl 15495
law 15526
subst 15498 15494 15366 15525 15527
+ 15381 8697
+ 1789 15505
= 15529 15530
spec 15521 64 15522
spec 15531 15487 15532
subst 15493 15495 15367 15528 15533
* 764 1
+ 1798 15535
+ 8794 15536
+ 15381 15355
= 15538 15505
= 15355 1
+ 64 1766
+ 1798 15541
+ 1789 4072
+ 8679 15543
= 15544 1
+ 1798 1766
+ 64 15546
+ 8679 4072
+ 1789 15548
= 15549 8697
spec 10866 1766 10867
refl 15547
law 15552
subst 15550 15546 15487 15551 15553
spec 14793 1766 14794
subst 15545 15547 15488 15554 15555
= 15355 10035
= 15354 1
* 15372 1
* 15374 5
= 15560 1
+ 59 8189
+ 69 4080
= 15563 1
+ 64 8189
+ 1789 4080
= 15566 8697
refl 15565
law 15568
subst 15567 8189 1766 8514 15569
= 15563 8518
refl 15562
law 15572
subst 15571 59 64 1811 15573
subst 15564 15565 15541 15570 15574
spec 15462 1 15468
subst 15561 15562 15541 15575 15576
= 15354 64
refl 15535
law 15579
subst 15578 764 15372 15480 15580
subst 15558 15559 15541 15577 15581
refl 15536
law 15583
subst 15557 15535 15541 15582 15584
subst 15540 15542 15488 15556 15585
refl 15537
law 15587
subst 15539 15536 15488 15586 15588
+ 1 15355
= 15356 15590
+ 1748 15536
refl 15592
law 15593
subst 15591 1748 8794 15420 15594
subst 15364 15537 15489 15589 15595
subst 15364 15489 15367 15534 15596
subst 15364 15367 15368 15486 15597
subst 15358 113 17 15363 15598
subst 15348 764 127 15353 15599
mp 15344 15345 15600
intro 15601
mp 15341 1746 15602
intro 15603
gen 15604
mp 116 1746 15605
intro 15606
dne 15607
mp 15336 1746 15608
intro 15609
gen 15610
mp 131 1746 15611
intro 15612
dne 15613
intro 15614
intro 15615
gen 15616
gen 15617
gen 15618
gen 15619
mp 158 15331 15620
intro 15621
+ 1177 1
= 15623 133
imp 15624 89
all 15625
imp 15626 89
+ 457 127
+ 15628 1
= 15629 1177
imp 15630 89
all 15631
imp 15632 89
+ 1177 8
= 15634 133
spec 15631 8 1746
+ 15628 18
= 15637 6444
+ 7819 1
= 15637 15639
= 15637 1
+ 112 240
+ 5 15642
+ 1 15643
+ 764 113
+ 7819 6249
= 1 15646
= 15646 1
+ 15372 6444
+ 15374 14692
= 15650 1
+ 1 15642
+ 5 15652
spec 32 15642 8298
+ 240 6444
+ 5 15655
+ 457 14692
+ 17 15657
= 15658 25
= 15657 1
+ 1 1177
+ 5 15628
= 15662 8
spec 8135 112 8136
refl 15661
law 15665
subst 15663 1177 15642 15664 15666
+ 457 8
+ 5 1030
= 15668 15669
+ 494 8
+ 5 6187
= 15671 15672
all 15673
spec 34 240 1746
spec 15674 1 15675
spec 15670 112 15676
subst 15660 15661 15652 15667 15677
refl 15656
law 15679
subst 15659 15655 15652 15678 15680
+ 15374 1
+ 17 1030
= 15682 15683
spec 7931 240 7932
spec 15684 6444 15685
subst 15651 15656 15653 15681 15686
subst 15651 15653 15644 15654 15687
+ 15372 113
+ 15374 6249
= 15690 15682
refl 15689
law 15692
subst 15691 113 6444 14770 15693
+ 1 6249
= 15646 15695
refl 15645
law 15697
subst 15696 764 15372 15480 15698
subst 15648 15689 15649 15694 15699
subst 15648 15649 15644 15688 15700
subst 15647 15645 15644 15701 15698
+ 15642 13
+ 127 457
+ 15704 7982
= 15705 1
+ 1 15372
+ 112 15707
+ 5 15374
+ 127 15709
= 15710 1
+ 112 15372
+ 1 15712
+ 127 15374
+ 5 15714
= 15715 8
+ 127 25
= 15717 15283
spec 8441 5 8442
spec 15718 240 15719
refl 15713
law 15721
subst 15716 15712 15643 15720 15722
spec 8451 15372 8452
subst 15711 15713 15644 15723 15724
+ 240 13
+ 112 15726
+ 457 7982
+ 127 15728
= 15729 128
= 15728 1
+ 1 764
+ 5 7819
= 15733 8
refl 15732
law 15735
subst 15734 764 15372 15480 15736
spec 15670 5 15676
subst 15731 15732 15707 15737 15738
refl 15727
law 15740
subst 15730 15726 15707 15739 15741
+ 15704 1
+ 127 1030
= 15743 15744
+ 764 1
= 15746 8438
all 15747
spec 23 112 1746
spec 15748 240 15749
spec 15745 13 15750
subst 15706 15727 15708 15742 15751
subst 15706 15708 15644 15725 15752
+ 15642 8
+ 15704 18
= 15755 15743
refl 15754
law 15757
subst 15756 8 13 8240 15758
+ 1 18
= 15637 15760
refl 15634
law 15762
subst 15761 1177 15642 15664 15763
subst 15641 15754 15703 15759 15764
subst 15641 15703 15644 15753 15765
subst 15641 15644 15645 15702 15766
subst 15640 113 17 15363 15767
subst 15638 764 127 15353 15768
mp 15635 15636 15769
intro 15770
mp 15633 1746 15771
intro 15772
gen 15773
mp 116 1746 15774
intro 15775
dne 15776
mp 15627 1746 15777
intro 15778
gen 15779
mp 131 1746 15780
intro 15781
dne 15782
intro 15783
intro 15784
gen 15785
gen 15786
gen 15787
gen 15788
mp 145 15622 15789
intro 15790
= 8449 17
spec 12409 8 1746
+ 240 18
= 15794 1
= 15794 13
= 1 6116
subst 15797 6249 112 1746 6256
refl 112
law 15799
subst 9841 112 6249 15798 15800
+ 1 14692
+ 6116 5
= 1 15803
= 15803 1
+ 6441 5
= 15806 1
+ 5 4607
spec 32 127 8298
+ 17 764
= 15810 25
spec 8205 1 8206
refl 8450
law 15813
subst 15811 128 4607 15812 15814
+ 6441 1
+ 17 6165
= 15816 15817
spec 7931 127 7932
spec 15818 1 15819
subst 15807 8450 15808 15815 15820
subst 15807 15808 15802 15809 15821
= 15803 13
spec 8205 5 8206
refl 8746
law 15825
subst 15823 6249 14692 15824 15826
subst 15805 15305 15802 15822 15827
subst 15804 8746 15802 15828 15826
+ 127 13
+ 240 7982
= 15831 1
+ 5 6116
= 15833 8
refl 15695
law 15835
subst 15834 6249 14692 15824 15836
all 15670
spec 34 127 1746
spec 15838 1 15839
spec 8440 5 15840
subst 15832 15695 15802 15837 15841
= 15794 6165
refl 8449
law 15844
subst 15843 8 13 8240 15845
subst 15795 15830 15802 15842 15846
subst 15795 15802 8746 15829 15847
subst 15796 6249 112 15801 15848
subst 15795 113 17 15363 15849
mp 15792 15793 15850
intro 15851
mp 12411 1746 15852
intro 15853
gen 15854
mp 116 1746 15855
intro 15856
dne 15857
mp 7492 1746 15858
intro 15859
gen 15860
mp 116 1746 15861
intro 15862
dne 15863
intro 15864
intro 15865
gen 15866
gen 15867
gen 15868
mp 126 15791 15869
intro 15870
= 10583 1
spec 106 0 1746
= 10585 1
subst 15874 5 1 1746 10589
mp 15872 15873 15875
intro 15876
intro 15877
gen 15878
gen 15879
mp 111 15871 15880
intro 15881
= 10610 193
spec 100 51 1746
= 1 6
subst 15885 193 428 10629 15097
subst 10614 428 193 15886 10612
mp 15883 15884 15887
intro 15888
gen 15889
mp 103 15882 15890
intro 15891
spec 95 1 1746
spec 3 1 1746
mp 3 15893 15894
intro 15895
gen 15896
mp 98 15892 15897
intro 15898
= 10615 1
spec 90 0 1746
mp 15900 15901 10619
intro 15902
gen 15903
mp 93 15899 15904
intro 15905
* 69 193
* 17 221
= 15907 15908
imp 84 15909
all 15910
* 59 0
* 1 0
* 5 15913
= 15912 15914
ind 84
* 69 0
= 15917 1
* 5 0
* 17 0
= 15920 70
= 1 15919
mul0 1
law 15923
refl 15913
law 15925
subst 15922 15913 0 15924 15926
refl 15919
law 15928
subst 15921 0 15913 15927 15929
= 1 15920
mul0 5
law 15932
subst 15931 15919 0 15933 15929
subst 2973 15919 15914 15930 15934
mul0 59
law 15936
subst 15918 0 15914 15935 15937
mp 15915 15916 15938
* 657 6
= 15940 1
+ 82 69
+ 1763 657
= 15943 1
+ 83 69
+ 11288 657
= 15946 1
+ 59 5
* 17 15948
+ 69 17
* 112 15950
= 15951 601
= 1 14666
mulS 5 1
law 15954
refl 221
law 15956
subst 15953 221 15948 15955 15957
refl 15949
law 15959
subst 15952 15948 221 15958 15960
= 1 15951
* 112 1508
+ 11288 601
= 15963 15964
spec 8881 59 8882
spec 15965 5 15966
subst 15962 15949 15945 15967 15960
subst 15947 15949 15908 15961 15968
= 15943 10383
refl 15942
law 15971
subst 15970 82 83 1746 15972
subst 15944 15945 15908 15969 15973
mulS 69 1
law 15975
subst 15941 15942 15908 15974 15976
intro 15977
gen 15978
mp 15911 15939 15979
gen 15980
gen 15981
mp 87 15906 15982
intro 15983
+ 112 17
* 15985 5
= 15986 1
* 1 18
* 5 15985
= 15989 1
+ 1796 64
+ 1798 1789
= 15992 1
+ 70 64
+ 148 1789
+ 148 1
= 15995 15996
spec 66 1 1746
spec 65 5 15998
refl 15994
law 16000
subst 15997 64 59 15999 16001
= 15992 14746
spec 65 17 15998
refl 15991
law 16005
subst 16003 1796 70 16004 16006
subst 15993 15994 77 16002 16007
* 5 113
+ 1798 59
= 16009 16010
spec 73 17 8078
spec 16011 5 16012
subst 15990 15991 77 16008 16013
* 15985 1
* 1 15985
= 16015 16016
spec 66 18 1746
spec 16017 1 16018
subst 15987 15988 77 16014 16019
gen 16020
gen 16021
gen 16022
mp 81 15984 16023
intro 16024
* 17 14871
+ 69 220
= 16026 16027
imp 72 16028
all 16029
* 5 10615
+ 59 15919
= 16031 16032
ind 72
* 17 10583
= 16035 1
= 69 1
+ 59 0
+ 69 0
= 16039 1508
refl 16038
law 16041
subst 16040 0 15919 15934 16042
= 1 16039
add0 59
law 16045
subst 16044 16038 59 16046 16042
subst 16037 16038 16032 16043 16047
= 16035 70
refl 16031
law 16050
subst 16049 10615 1 10619 16051
subst 16036 59 16032 16048 16052
mp 16033 16034 16053
* 112 14890
= 16055 1
* 17 9
* 112 14888
= 16058 1
+ 68 17
* 112 18
+ 16061 112
= 16062 1
+ 71 17
+ 657 148
+ 16065 112
= 16066 1
+ 70 17
+ 69 16068
+ 148 112
+ 657 16070
= 16071 1597
mulS 17 1
law 16073
subst 14586 220 16068 16074 14588
refl 16069
law 16076
subst 16072 16068 220 16075 16077
+ 16065 1
+ 657 15996
= 16079 16080
+ 4343 5
+ 16082 1
+ 4343 8
= 16083 16084
all 16085
spec 23 69 1746
spec 16086 70 16087
spec 16081 17 16088
subst 16067 16069 16027 16078 16089
= 16062 6444
refl 16060
law 16092
subst 16091 68 71 1746 16093
subst 16063 16064 16027 16090 16094
mulS 17 8
law 16096
subst 16059 16060 16027 16095 16097
= 16055 601
refl 16026
law 16100
subst 16099 14871 9 14893 16101
subst 16056 16057 16027 16098 16102
intro 16103
gen 16104
mp 16030 16054 16105
gen 16106
gen 16107
mp 75 16025 16108
intro 16109
= 221 13438
imp 65 16111
all 16112
= 15913 48
ind 65
= 15919 1
* 0 5
= 1 16117
spec 49 1 1746
refl 48
law 16120
subst 16118 48 0 16119 16121
subst 16116 0 48 16122 15924
mp 16114 16115 16123
= 14666 1
= 15950 1
+ 64 5
= 1 5555
spec 62 1 1746
spec 61 5 16129
refl 13438
law 16131
subst 16128 13438 16127 16130 16132
= 15950 42
refl 15948
law 16135
subst 16134 59 64 1746 16136
subst 16126 16127 13438 16133 16137
subst 16125 15948 13438 16138 15955
intro 16139
gen 16140
mp 16113 16124 16141
gen 16142
mp 67 16110 16143
intro 16144
* 6 193
+ 221 193
= 16146 16147
imp 61 16148
all 16149
+ 15913 0
= 13578 16151
ind 61
= 13582 1
+ 15919 0
= 1 16155
add0 15913
law 16157
refl 16151
law 16159
subst 16156 16151 15913 16158 16160
subst 2973 15913 16151 16161 15927
subst 16154 0 16151 16162 13586
mp 16152 16153 16163
* 168 6
= 16165 1
+ 377 168
= 16167 1
+ 60 6
+ 69 5
+ 16170 168
= 16171 1
+ 60 5
s 16173
+ 16170 17
s 16175
= 16176 1
+ 15948 1
s 16178
+ 15950 5
s 16180
= 16181 1
+ 15948 193
+ 15950 6
= 16184 15122
refl 16183
law 16186
subst 16185 15948 221 15958 16187
= 1 16184
addS 15948 1
law 16190
subst 16189 16183 16179 16191 16187
subst 16182 16183 16147 16188 16192
= 16176 193
+ 16170 1
+ 1508 5
= 16195 16196
+ 747 1
+ 1597 5
= 16198 16199
all 16200
spec 29 59 1746
spec 16201 1 16202
spec 16197 5 16203
refl 16174
law 16205
subst 16194 16173 16178 16204 16206
subst 16177 16179 16147 16193 16207
addS 60 5
law 16209
subst 16172 16174 16147 16208 16210
= 16167 15126
subst 16212 58 60 1746 13706
subst 16168 16169 16147 16211 16213
mulS 6 1
law 16215
subst 16166 13704 16147 16214 16216
intro 16217
gen 16218
mp 16150 16164 16219
gen 16220
mp 63 16145 16221
intro 16222
* 51 193
= 16224 193
imp 56 16225
all 16226
* 51 0
= 16228 0
ind 56
mul0 51
law 16231
mp 16229 16230 16232
* 51 6
= 16234 1
+ 55 51
+ 358 51
= 16237 1
+ 55 0
s 16239
+ 358 0
s 16241
= 16242 1
s 55
= 359 193
refl 16244
law 16246
subst 16245 55 1 1746 16247
= 16242 193
add0 55
law 16250
refl 16240
law 16252
subst 16249 16239 55 16251 16253
subst 16243 16244 193 16248 16254
addS 55 0
law 16256
subst 16238 16240 193 16255 16257
mulS 51 1
law 16259
subst 16235 16236 193 16258 16260
intro 16261
gen 16262
mp 16227 16233 16263
mp 57 16223 16264
intro 16265
= 8024 1
+ 15913 1
+ 15919 5
= 16269 1
= 16269 13
refl 16268
law 16272
subst 16271 15913 0 15924 16273
subst 16270 2 1 15894 16274
mulS 1 0
law 16276
subst 16267 16268 1 16275 16277
gen 16278
mp 54 16266 16279
intro 16280
* 0 193
= 16282 0
imp 49 16283
all 16284
* 0 0
= 16286 0
ind 49
mul0 0
law 16289
mp 16287 16288 16290
* 0 6
= 16292 1
+ 48 0
+ 16117 0
= 16295 1
add0 48
law 16297
subst 16296 48 0 1746 16298
mulS 0 1
law 16300
subst 16293 16294 0 16299 16301
intro 16302
gen 16303
mp 16285 16291 16304
mp 50 16281 16305
intro 16306
= 113 25
imp 16308 2960
= 128 8
imp 16310 14599
all 16311
spec 40 17 1746
spec 16312 5 16313
spec 16309 1 16314
= 135 1
= 15179 1
spec 14 5 10611
subst 16317 13 8 16318 1746
subst 16316 42 8 16319 15215
mp 36 16315 16320
intro 16321
gen 16322
gen 16323
gen 16324
mp 47 16307 16325
intro 16326
+ 17 193
= 16328 14871
imp 16329 37
imp 38 16330
all 16331
= 10583 10615
imp 16333 104
ind 38
subst 15874 10615 1 10619 1746
subst 4147 10583 1 16336 15138
intro 16337
mp 16334 16335 16338
= 15174 9
inj 25 8
law 16341
+ 112 6
= 16343 1
subst 16344 14871 9 14893 1746
= 1 16343
addS 17 1
law 16347
refl 16328
law 16349
subst 16346 16328 15174 16348 16350
subst 15177 16328 9 16345 16351
mp 16340 16342 16352
mp 36 1746 16353
intro 16354
intro 16355
gen 16356
mp 16332 16339 16357
gen 16358
gen 16359
mp 41 16327 16360
intro 16361
+ 112 18
= 16363 1
+ 15985 5
= 16365 1
+ 7982 1
+ 17 112
+ 16368 1
= 16369 8724
spec 7931 17 7932
spec 16370 1 16371
= 16365 13
spec 6445 5 6446
refl 19
law 16375
subst 16373 18 7982 16374 16376
subst 16366 16367 31 16372 16377
= 1 16365
+ 15985 1
= 16380 8723
spec 8748 5 8749
spec 16381 1 16382
subst 16379 19 20 16383 16376
subst 16364 19 31 16378 16384
gen 16385
gen 16386
gen 16387
mp 35 16362 16388
intro 16389
+ 17 13
+ 135 17
= 1 16392
spec 8748 1 8749
spec 7930 5 16394
refl 26
law 16396
subst 16393 26 16391 16395 16397
= 16363 113
refl 20
law 16400
subst 16399 8 13 8240 16401
subst 16364 16391 26 16398 16402
subst 16366 20 26 16403 16383
gen 16404
gen 16405
gen 16406
mp 30 16390 16407
intro 16408
+ 18 193
+ 17 14871
= 16410 16411
imp 21 16412
all 16413
+ 8 0
+ 5 10615
= 16415 16416
ind 21
+ 18 0
= 16419 1
= 18 25
= 1 10583
refl 10615
law 16423
subst 16422 10615 1 10619 16424
refl 8
law 16426
subst 16421 1 10615 16425 16427
add0 8
law 16429
subst 16420 8 16416 16428 16430
mp 16417 16418 16431
+ 15985 6
= 16433 1
s 19
s 16365
= 16436 1
s 20
s 16363
= 16439 1
+ 17 9
+ 112 14888
= 16442 113
refl 16441
law 16444
subst 16443 9 14871 14896 16445
= 1 16442
addS 17 8
law 16448
subst 16447 16441 16438 16449 16445
subst 16440 16441 16411 16446 16450
= 16436 193
refl 16435
law 16453
subst 16452 19 20 1746 16454
subst 16437 16438 16411 16451 16455
addS 18 1
law 16457
subst 16434 16435 16411 16456 16458
intro 16459
gen 16460
mp 16414 16432 16461
gen 16462
gen 16463
mp 24 16409 16464
intro 16465
= 14871 10553
imp 14 16467
all 16468
= 10615 2
ind 14
+ 0 5
= 1 16472
refl 2
law 16474
subst 16473 2 1 15894 16475
subst 15872 1 2 16476 10619
mp 16470 16471 16477
s 13
= 1 10556
spec 11 1 1746
spec 10 5 16481
subst 16480 10553 16479 16482 10631
= 14888 193
refl 9
law 16485
subst 16484 8 13 1746 16486
subst 14889 16479 10553 16483 16487
subst 15134 9 10553 16488 14893
intro 16489
gen 16490
mp 16469 16478 16491
gen 16492
mp 16 16466 16493
intro 16494
+ 6 193
s 14871
= 16496 16497
imp 10 16498
all 16499
+ 193 0
= 16501 10616
ind 10
+ 6 0
= 16504 1
subst 15075 1 10615 16425 15097
add0 193
law 16507
subst 16505 193 10616 16506 16508
mp 16502 16503 16509
+ 168 6
= 16511 1
s 7
s 10559
= 16514 1
s 9
s 14888
= 16517 193
refl 16516
law 16519
subst 16518 9 14871 14896 16520
= 16514 193
refl 16513
law 16523
subst 16522 7 9 1746 16524
subst 16515 16516 16497 16521 16525
addS 6 1
law 16527
subst 16512 16513 16497 16526 16528
intro 16529
gen 16530
mp 16500 16510 16531
gen 16532
mp 12 16495 16533
intro 16534
+ 0 193
= 16536 193
imp 3 16537
all 16538
+ 0 0
= 16540 0
ind 3
add0 0
law 16543
mp 16541 16542 16544
+ 0 6
= 16546 1
s 2
s 16472
= 16549 193
refl 16548
law 16551
subst 16550 2 1 1746 16552
addS 0 1
law 16554
subst 16547 16548 193 16553 16555
intro 16556
gen 16557
mp 16539 16545 16558
mp 4 16535 16559"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((n3 * n4) = n2)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n1)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n0)) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ n0)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = (Nat.succ n0)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n0)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n7 = 0) → (n8 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n7) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n7) → False)) → False) → ((((n7 * n8) + n10) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ n0)) + n10) = n1) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, (((n1 + n10) = (Nat.succ n0)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n1 + n10) = (Nat.succ n0)) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ n0)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n8 * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 * n4) = (n3 * n5)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (((n3 * n4) + n5) = n2))))) → ((n3 * n4) = n2)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n1))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n4)))))))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ n0)) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ n0))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = (Nat.succ n0)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n0))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n6)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n7)))))))) ∧ ((((n7 = 0) → (n8 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n7)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n7)) ∧ (((n7 * n8) + n10) = n6))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ n0)) + n10) = n1)) → (n9 = 0)) ∧ ((∃ n10 : Nat, ((n1 + n10) = (Nat.succ n0))) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n1 + n10) = (Nat.succ n0)) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ n0))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) ∧ (n2 = (n8 * n9)))))))))) → ((n2 * n4) = (n3 * n5)))))))))))))) :=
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
