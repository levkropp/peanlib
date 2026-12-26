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
v n7
* 26 480
s 481
= 50 482
imp 483 8
all 484
imp 485 8
* 2 482
+ 487 12
= 329 488
imp 489 8
all 490
imp 491 8
imp 492 8
imp 486 493
imp 494 8
v n14
= 50 496
imp 497 8
all 498
imp 499 8
imp 500 138
all 501
all 502
s 68
* 504 4
s 505
= 143 506
imp 507 8
all 508
imp 509 8
* 2 506
+ 511 44
= 12 512
imp 513 8
all 514
imp 515 8
imp 516 8
imp 510 517
imp 518 8
imp 519 8
imp 503 520
imp 521 8
imp 522 8
imp 98 523
imp 524 8
imp 525 8
all 526
imp 527 8
imp 528 8
all 529
imp 530 8
v n10
s 532
s 533
+ 534 2
= 535 240
imp 536 8
all 537
imp 538 8
imp 539 245
= 247 533
imp 541 8
all 542
imp 543 8
= 252 173
= 50 254
imp 546 8
all 547
imp 548 8
imp 549 138
all 550
all 551
v n16
s 553
s 554
* 555 4
s 556
= 181 557
imp 558 8
all 559
imp 560 8
* 2 557
+ 562 25
= 12 563
imp 564 8
all 565
imp 566 8
imp 567 8
imp 561 568
imp 569 8
imp 570 8
imp 552 571
imp 572 8
imp 573 8
imp 98 574
imp 575 8
imp 576 8
all 577
imp 578 8
imp 579 8
all 580
imp 581 8
imp 582 374
imp 583 8
imp 584 8
imp 545 585
imp 586 8
imp 587 8
all 588
imp 589 8
imp 590 8
all 591
imp 592 8
imp 593 8
all 594
imp 595 8
imp 596 8
all 597
imp 598 8
imp 544 599
imp 600 8
imp 540 601
imp 602 8
imp 603 397
imp 604 8
imp 605 8
imp 235 606
imp 607 8
imp 608 8
imp 211 609
imp 610 8
imp 611 8
imp 531 612
imp 613 8
imp 614 8
all 615
imp 616 8
imp 617 8
all 618
imp 619 8
imp 620 8
all 621
imp 622 8
imp 623 8
all 624
imp 625 8
imp 626 423
imp 627 8
imp 628 8
imp 495 629
imp 630 8
imp 631 8
all 632
imp 633 8
imp 634 8
all 635
imp 636 8
+ 22 51
s 638
+ 639 2
s 26
* 641 4
s 642
= 640 643
imp 644 8
all 645
imp 646 8
* 2 643
+ 648 638
= 12 649
imp 650 8
all 651
imp 652 8
imp 653 8
imp 647 654
imp 655 8
= 43 142
imp 657 8
all 658
imp 659 8
imp 660 465
all 661
imp 662 8
imp 656 663
imp 664 8
imp 665 8
imp 21 666
imp 667 8
imp 668 8
all 669
imp 670 8
imp 671 8
all 672
imp 673 8
imp 637 674
imp 479 675
all 676
all 677
all 678
all 679
all 680
all 681"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 51 5
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 17 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
* 563 5
s 732
= 562 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 127
= 17 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
= 7 512
imp 747 89
all 748
imp 749 89
v n12
* 563 751
s 752
= 169 753
imp 754 89
all 755
imp 756 89
v n13
* 1 753
+ 759 17
= 758 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 757 765
imp 766 89
s 51
+ 768 1
= 769 718
imp 770 89
all 771
imp 772 89
+ 723 51
= 17 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 773 779
imp 780 89
v n19
= 169 782
imp 783 89
all 784
imp 785 89
* 168 5
s 787
+ 788 1
s 168
* 790 112
s 791
= 789 792
imp 793 89
all 794
imp 795 89
* 1 792
+ 797 787
= 127 798
imp 799 89
all 800
imp 801 89
imp 802 89
imp 796 803
imp 804 89
imp 325 805
imp 786 806
all 807
all 808
s 512
+ 810 1
v n17
s 812
* 813 5
s 814
= 811 815
imp 816 89
all 817
imp 818 89
* 1 815
+ 820 512
= 17 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
imp 828 89
imp 809 829
imp 830 89
imp 831 89
imp 781 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 837 89
all 838
imp 839 89
s 758
= 169 841
imp 842 89
all 843
imp 844 89
imp 845 806
all 846
all 847
+ 563 1
v n11
s 850
s 851
* 852 5
s 853
= 849 854
imp 855 89
all 856
imp 857 89
* 1 854
+ 859 364
= 17 860
imp 861 89
all 862
imp 863 89
imp 864 89
imp 858 865
imp 866 89
imp 867 89
imp 848 868
imp 869 89
imp 870 89
imp 781 871
imp 872 89
imp 873 89
all 874
imp 875 89
imp 876 89
all 877
imp 878 89
= 17 0
= 5 0
imp 880 881
= 7 127
imp 883 89
all 884
imp 885 89
+ 348 1
= 887 127
imp 888 89
imp 886 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 493 894
imp 895 89
imp 882 896
imp 897 89
v n15
s 899
s 900
+ 901 1
v n9
= 902 903
imp 904 89
all 905
imp 906 89
imp 907 191
+ 903 1
= 909 900
imp 910 89
all 911
imp 912 89
+ 751 112
v n18
s 915
= 914 916
v n23
s 918
= 169 919
imp 920 89
all 921
imp 922 89
imp 923 806
all 924
all 925
v n21
s 927
s 928
* 929 5
s 930
= 849 931
imp 932 89
all 933
imp 934 89
* 1 931
+ 936 364
= 17 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 935 942
imp 943 89
imp 944 89
imp 926 945
imp 946 89
imp 947 89
imp 781 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
= 169 812
imp 957 89
all 958
imp 959 89
imp 960 806
all 961
all 962
* 900 5
s 964
= 562 965
imp 966 89
all 967
imp 968 89
* 1 965
+ 970 127
= 17 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 969 976
imp 977 89
imp 978 89
imp 963 979
imp 980 89
imp 981 89
imp 781 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
= 169 690
imp 991 89
all 992
imp 993 89
imp 994 806
all 995
all 996
* 810 5
s 998
= 665 999
imp 1000 89
all 1001
imp 1002 89
* 1 999
+ 1004 112
= 17 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1003 1010
imp 1011 89
imp 1012 89
imp 997 1013
imp 1014 89
imp 1015 89
imp 781 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
* 59 127
= 1025 17
imp 1026 89
imp 1024 1027
imp 1028 89
imp 1029 89
imp 990 1030
imp 1031 89
imp 1032 89
imp 956 1033
imp 1034 89
imp 1035 89
imp 917 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 913 1050
imp 1051 89
imp 908 1052
imp 1053 89
= 127 59
imp 1055 89
imp 1054 1056
imp 1057 89
imp 1058 89
imp 898 1059
imp 1060 89
imp 1061 89
imp 879 1062
imp 1063 89
imp 1064 89
imp 840 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
= 17 64
imp 1080 89
imp 1079 1081
imp 1082 89
imp 1083 89
imp 767 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
s 18
+ 1093 1
s 283
* 1095 127
s 1096
= 1094 1097
imp 1098 89
all 1099
imp 1100 89
* 1 1097
+ 1102 18
= 364 1103
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 1101 1108
imp 1109 89
imp 1110 89
imp 1092 1111
imp 1112 89
imp 1113 89
imp 469 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 750 1122
all 1123
imp 1124 89
imp 746 1125
imp 1126 89
imp 1127 89
imp 731 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
hyp
+ 364 127
s 1137
+ 1138 1
s 810
* 1140 5
s 1141
= 1139 1142
imp 1143 89
all 1144
imp 1145 89
* 1 1142
+ 1147 1137
= 17 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1146 1153
imp 1154 89
s 519
= 7 1156
imp 1157 89
all 1158
imp 1159 89
* 563 758
s 1161
= 169 1162
imp 1163 89
all 1164
imp 1165 89
v n14
* 1 1162
+ 1168 17
= 1167 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1166 1174
imp 1175 89
v n20
= 169 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 806
all 1182
all 1183
* 916 5
s 1185
= 811 1186
imp 1187 89
all 1188
imp 1189 89
* 1 1186
+ 1191 512
= 17 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1190 1197
imp 1198 89
imp 1199 89
imp 1184 1200
imp 1201 89
imp 1202 89
imp 781 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
v n16
s 1212
s 1213
+ 1214 1
= 1215 903
imp 1216 89
all 1217
imp 1218 89
imp 1219 191
= 909 1213
imp 1221 89
all 1222
imp 1223 89
s 782
= 914 1225
v n24
s 1227
= 169 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 806
all 1233
all 1234
v n22
s 1236
s 1237
* 1238 5
s 1239
= 849 1240
imp 1241 89
all 1242
imp 1243 89
* 1 1240
+ 1245 364
= 17 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1244 1251
imp 1252 89
imp 1253 89
imp 1235 1254
imp 1255 89
imp 1256 89
imp 781 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 1033
imp 1266 89
imp 1267 89
imp 1226 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1224 1282
imp 1283 89
imp 1220 1284
imp 1285 89
imp 1286 1056
imp 1287 89
imp 1288 89
imp 898 1289
imp 1290 89
imp 1291 89
imp 879 1292
imp 1293 89
imp 1294 89
imp 1211 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 1081
imp 1310 89
imp 1311 89
imp 1176 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 1111
imp 1321 89
imp 1322 89
imp 469 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1160 1331
all 1332
imp 1333 89
imp 1155 1334
imp 1335 89
imp 1336 89
imp 731 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
+ 512 364
s 1346
+ 1347 1
s 1156
* 1349 5
s 1350
= 1348 1351
imp 1352 89
all 1353
imp 1354 89
* 1 1351
+ 1356 1346
= 17 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1355 1362
imp 1363 89
s 690
= 7 1365
imp 1366 89
all 1367
imp 1368 89
* 563 1167
s 1370
= 169 1371
imp 1372 89
all 1373
imp 1374 89
* 1 1371
+ 1376 17
= 899 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1375 1382
imp 1383 89
= 169 927
imp 1385 89
all 1386
imp 1387 89
imp 1388 806
all 1389
all 1390
* 1225 5
s 1392
= 811 1393
imp 1394 89
all 1395
imp 1396 89
* 1 1393
+ 1398 512
= 17 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
imp 1406 89
imp 1391 1407
imp 1408 89
imp 1409 89
imp 781 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
s 813
+ 1419 1
= 1420 903
imp 1421 89
all 1422
imp 1423 89
imp 1424 191
= 909 813
imp 1426 89
all 1427
imp 1428 89
s 1177
= 914 1430
v n25
s 1432
= 169 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 806
all 1438
all 1439
s 919
* 1441 5
s 1442
= 849 1443
imp 1444 89
all 1445
imp 1446 89
* 1 1443
+ 1448 364
= 17 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1447 1454
imp 1455 89
imp 1456 89
imp 1440 1457
imp 1458 89
imp 1459 89
imp 781 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 1033
imp 1469 89
imp 1470 89
imp 1431 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1429 1485
imp 1486 89
imp 1425 1487
imp 1488 89
imp 1489 1056
imp 1490 89
imp 1491 89
imp 898 1492
imp 1493 89
imp 1494 89
imp 879 1495
imp 1496 89
imp 1497 89
imp 1418 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 1081
imp 1513 89
imp 1514 89
imp 1384 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 1111
imp 1524 89
imp 1525 89
imp 469 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1369 1534
all 1535
imp 1536 89
imp 1364 1537
imp 1538 89
imp 1539 89
imp 731 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
s 903
= 169 1549
imp 1550 89
all 1551
imp 1552 89
= 7 381
imp 1554 89
all 1555
imp 1556 89
* 1 381
+ 1558 5
= 512 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
imp 1566 325
imp 1553 1567
all 1568
all 1569
imp 1570 89
imp 1364 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
s 1365
* 1579 5
s 1580
= 665 1581
imp 1582 89
all 1583
imp 1584 89
* 1 1581
+ 1586 112
= 17 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1585 1592
imp 1593 89
v n10
s 1595
= 169 1596
imp 1597 89
all 1598
imp 1599 89
imp 528 325
imp 1600 1601
all 1602
all 1603
imp 1604 89
imp 1594 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
+ 112 17
= 903 692
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 689 1619
imp 1620 89
imp 1621 325
imp 683 1622
all 1623
all 1624
imp 1625 89
imp 679 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
all 1634
all 1635
spec 715 5 1136
spec 1636 1 1637
spec 713 561 1638
spec 1613 1614 1639
+ 519 512
s 1641
+ 1642 1
= 1643 1581
imp 1644 89
all 1645
imp 1646 89
+ 1586 1641
= 17 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1647 1653
imp 1654 89
= 7 1549
imp 1656 89
all 1657
imp 1658 89
* 563 899
s 1660
= 169 1661
imp 1662 89
all 1663
imp 1664 89
* 1 1661
+ 1666 17
= 1212 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1665 1672
imp 1673 89
= 169 1236
imp 1675 89
all 1676
imp 1677 89
imp 1678 806
all 1679
all 1680
* 1430 5
s 1682
= 811 1683
imp 1684 89
all 1685
imp 1686 89
* 1 1683
+ 1688 512
= 17 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1696 89
imp 1681 1697
imp 1698 89
imp 1699 89
imp 781 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
s 916
+ 1709 1
= 1710 903
imp 1711 89
all 1712
imp 1713 89
imp 1714 191
= 909 916
imp 1716 89
all 1717
imp 1718 89
= 914 928
v n26
s 1721
= 169 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 806
all 1727
all 1728
s 1228
* 1730 5
s 1731
= 849 1732
imp 1733 89
all 1734
imp 1735 89
* 1 1732
+ 1737 364
= 17 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1736 1743
imp 1744 89
imp 1745 89
imp 1729 1746
imp 1747 89
imp 1748 89
imp 781 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 1033
imp 1758 89
imp 1759 89
imp 1720 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1719 1774
imp 1775 89
imp 1715 1776
imp 1777 89
imp 1778 1056
imp 1779 89
imp 1780 89
imp 898 1781
imp 1782 89
imp 1783 89
imp 879 1784
imp 1785 89
imp 1786 89
imp 1708 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 1081
imp 1802 89
imp 1803 89
imp 1674 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 1111
imp 1813 89
imp 1814 89
imp 469 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1659 1823
all 1824
imp 1825 89
imp 1655 1826
imp 1827 89
imp 1828 89
imp 731 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
+ 690 519
s 1838
+ 1839 1
s 1549
* 1841 5
s 1842
= 1840 1843
imp 1844 89
all 1845
imp 1846 89
* 1 1843
+ 1848 1838
= 17 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1847 1854
imp 1855 89
= 7 1596
imp 1857 89
all 1858
imp 1859 89
* 563 1212
s 1861
= 169 1862
imp 1863 89
all 1864
imp 1865 89
* 1 1862
+ 1867 17
= 812 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1866 1873
imp 1874 89
= 169 918
imp 1876 89
all 1877
imp 1878 89
imp 1879 806
all 1880
all 1881
* 928 5
s 1883
= 811 1884
imp 1885 89
all 1886
imp 1887 89
* 1 1884
+ 1889 512
= 17 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1888 1895
imp 1896 89
imp 1897 89
imp 1882 1898
imp 1899 89
imp 1900 89
imp 781 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
s 1225
+ 1910 1
= 1911 903
imp 1912 89
all 1913
imp 1914 89
imp 1915 191
= 909 1225
imp 1917 89
all 1918
imp 1919 89
= 914 1237
v n27
s 1922
= 169 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 806
all 1928
all 1929
s 1433
* 1931 5
s 1932
= 849 1933
imp 1934 89
all 1935
imp 1936 89
* 1 1933
+ 1938 364
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1937 1944
imp 1945 89
imp 1946 89
imp 1930 1947
imp 1948 89
imp 1949 89
imp 781 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 1033
imp 1959 89
imp 1960 89
imp 1921 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1920 1975
imp 1976 89
imp 1916 1977
imp 1978 89
imp 1979 1056
imp 1980 89
imp 1981 89
imp 898 1982
imp 1983 89
imp 1984 89
imp 879 1985
imp 1986 89
imp 1987 89
imp 1909 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 1081
imp 2003 89
imp 2004 89
imp 1875 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 1111
imp 2014 89
imp 2015 89
imp 469 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 1860 2024
all 2025
imp 2026 89
imp 1856 2027
imp 2028 89
imp 2029 89
imp 731 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
= 112 724
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 722 2043
imp 2044 89
= 112 1648
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 1647 2050
imp 2051 89
= 512 462
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 460 2057
imp 2058 89
= 512 1103
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 1101 2064
imp 2065 89
imp 2066 89
imp 1812 2067
imp 2068 89
imp 2069 89
imp 2059 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 1659 2078
all 2079
imp 2080 89
imp 2052 2081
imp 2082 89
imp 2083 89
imp 2045 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
spec 2036 5 1136
spec 2087 1 1136
* 51 112
s 2092
= 216 2093
imp 2094 89
all 2095
imp 2096 89
* 1 2093
+ 2098 0
= 127 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2097 2104
imp 2105 89
= 216 1156
imp 2107 89
all 2108
imp 2109 89
= 216 1365
imp 2111 89
all 2112
imp 2113 89
* 51 127
s 2115
= 7 2116
imp 2117 89
all 2118
imp 2119 89
* 1 2116
+ 2121 5
= 364 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2120 2127
imp 2128 89
* 51 17
s 2130
= 7 2131
imp 2132 89
all 2133
imp 2134 89
* 1 2131
+ 2136 5
= 112 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2135 2142
imp 2143 89
imp 2129 2144
imp 2114 2145
spec 1569 0 1136
spec 2146 0 2147
spec 220 512 1136
mp 2110 2148 2149
mp 2106 2150 1136
mp 731 1136 2151
mp 1364 1136 1136
= 1 519
imp 2154 89
= 7 690
imp 2156 89
all 2157
imp 2158 89
* 283 512
s 2160
= 169 2161
imp 2162 89
all 2163
imp 2164 89
* 1 2161
+ 2166 17
= 519 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2165 2172
imp 2173 89
* 1095 512
s 2175
= 1094 2176
imp 2177 89
all 2178
imp 2179 89
* 1 2176
+ 2181 18
= 519 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2180 2187
imp 2188 89
imp 2189 89
imp 1523 2190
imp 2191 89
imp 2192 89
imp 2174 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
= 7 903
imp 2201 89
all 2202
imp 2203 89
* 283 519
s 2205
= 169 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 17
= 690 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
* 1095 519
s 2220
= 1094 2221
imp 2222 89
all 2223
imp 2224 89
* 1 2221
+ 2226 18
= 690 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2225 2232
imp 2233 89
imp 2234 89
imp 1812 2235
imp 2236 89
imp 2237 89
imp 2219 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2204 2246
spec 2247 1 1136
mp 2159 2248 1136
* 561 364
s 2250
= 169 2251
imp 2252 89
all 2253
imp 2254 89
* 1 2251
+ 2256 17
= 512 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2255 2262
imp 2263 89
* 810 899
s 2265
= 169 2266
imp 2267 89
all 2268
imp 2269 89
* 1 2266
+ 2271 17
= 1212 2272
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
imp 2270 2277
imp 2278 89
s 1167
= 169 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 806
all 2285
all 2286
s 751
s 2288
* 2289 5
s 2290
= 849 2291
imp 2292 89
all 2293
imp 2294 89
* 1 2291
+ 2296 364
= 17 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2295 2302
imp 2303 89
imp 2304 89
imp 2287 2305
imp 2306 89
imp 2307 89
imp 781 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
= 1710 1595
imp 2317 89
all 2318
imp 2319 89
imp 2320 191
+ 1595 1
= 2322 916
imp 2323 89
all 2324
imp 2325 89
+ 758 112
= 2327 928
= 169 915
imp 2329 89
all 2330
imp 2331 89
imp 2332 806
all 2333
all 2334
* 1213 5
s 2336
= 562 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 127
= 17 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
imp 2350 89
imp 2335 2351
imp 2352 89
imp 2353 89
imp 781 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 1030
imp 2363 89
imp 2364 89
imp 1757 2365
imp 2366 89
imp 2367 89
imp 2328 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2326 2382
imp 2383 89
imp 2321 2384
imp 2385 89
imp 2386 1056
imp 2387 89
imp 2388 89
imp 898 2389
imp 2390 89
imp 2391 89
imp 2316 2392
imp 2393 89
imp 2394 89
imp 1708 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 1081
imp 2410 89
imp 2411 89
imp 2279 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
s 561
* 2421 364
s 2422
= 1094 2423
imp 2424 89
all 2425
imp 2426 89
* 1 2423
+ 2428 18
= 512 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2427 2434
imp 2435 89
imp 2436 89
imp 2420 2437
imp 2438 89
imp 2439 89
imp 2264 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
* 563 512
s 2449
= 169 2450
imp 2451 89
all 2452
imp 2453 89
* 1 2450
+ 2455 17
= 519 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2454 2461
imp 2462 89
* 1156 1212
s 2464
= 169 2465
imp 2466 89
all 2467
imp 2468 89
* 1 2465
+ 2470 17
= 812 2471
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2469 2476
imp 2477 89
= 169 900
imp 2479 89
all 2480
imp 2481 89
imp 2482 806
all 2483
all 2484
s 841
* 2486 5
s 2487
= 849 2488
imp 2489 89
all 2490
imp 2491 89
* 1 2488
+ 2493 364
= 17 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2492 2499
imp 2500 89
imp 2501 89
imp 2485 2502
imp 2503 89
imp 2504 89
imp 781 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
= 1911 850
imp 2514 89
all 2515
imp 2516 89
imp 2517 191
+ 850 1
= 2519 1225
imp 2520 89
all 2521
imp 2522 89
+ 1167 112
= 2524 1237
= 562 815
imp 2526 89
all 2527
imp 2528 89
+ 820 127
= 17 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2529 2535
imp 2536 89
imp 2537 89
imp 809 2538
imp 2539 89
imp 2540 89
imp 781 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 1030
imp 2550 89
imp 2551 89
imp 1958 2552
imp 2553 89
imp 2554 89
imp 2525 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2523 2569
imp 2570 89
imp 2518 2571
imp 2572 89
imp 2573 1056
imp 2574 89
imp 2575 89
imp 898 2576
imp 2577 89
imp 2578 89
imp 2513 2579
imp 2580 89
imp 2581 89
imp 1909 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 1081
imp 2597 89
imp 2598 89
imp 2478 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
s 563
* 2608 512
s 2609
= 1094 2610
imp 2611 89
all 2612
imp 2613 89
* 1 2610
+ 2615 18
= 519 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2614 2621
imp 2622 89
imp 2623 89
imp 2607 2624
imp 2625 89
imp 2626 89
imp 2463 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
= 665 2251
imp 2636 89
all 2637
imp 2638 89
+ 2256 112
= 512 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2639 2645
imp 2646 89
s 135
+ 2648 1
= 2649 2423
imp 2650 89
all 2651
imp 2652 89
+ 2428 135
= 512 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2653 2659
imp 2660 89
imp 2661 89
imp 2420 2662
imp 2663 89
imp 2664 89
imp 2647 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
spec 2633 5 1136
spec 2668 1 1136
= 665 1596
imp 2673 89
all 2674
imp 2675 89
= 562 851
imp 2677 89
all 2678
imp 2679 89
* 561 519
s 2681
= 7 2682
imp 2683 89
all 2684
imp 2685 89
* 1 2682
+ 2687 5
= 690 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2686 2693
imp 2694 89
= 7 2251
imp 2696 89
all 2697
imp 2698 89
+ 2256 5
= 512 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2699 2705
imp 2706 89
imp 2695 2707
imp 2680 2708
= 169 2288
imp 2710 89
all 2711
imp 2712 89
* 168 690
s 2714
= 7 2715
imp 2716 89
all 2717
imp 2718 89
* 1 2715
+ 2720 5
= 903 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2719 2726
imp 2727 89
imp 2728 528
imp 2713 2729
all 2730
spec 2731 17 1136
spec 2709 5 2732
mp 2676 2733 1136
mp 2174 2734 1136
mp 469 1136 2735
mp 1523 1136 1136
+ 1095 1
= 2738 1596
imp 2739 89
all 2740
imp 2741 89
+ 2421 1
= 2743 851
imp 2744 89
all 2745
imp 2746 89
* 2421 519
s 2748
= 7 2749
imp 2750 89
all 2751
imp 2752 89
* 1 2749
+ 2754 5
= 690 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2753 2760
imp 2761 89
= 7 2423
imp 2763 89
all 2764
imp 2765 89
+ 2428 5
= 512 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2766 2772
imp 2773 89
imp 2762 2774
imp 2747 2775
spec 2731 168 1136
spec 2776 8 2777
= 665 1595
imp 2779 89
all 2780
imp 2781 89
= 562 5
imp 2783 89
all 2784
imp 2785 89
= 2743 6
imp 2787 89
all 2788
imp 2789 89
imp 2786 2790
spec 175 168 1136
spec 2791 903 2792
mp 2782 2793 1136
mp 2742 2778 2794
mp 2189 2795 1136
mp 1110 2737 2796
intro 2797
mp 1525 2736 2798
intro 2799
mp 1528 2672 2800
intro 2801
mp 2670 2671 2802
intro 2803
intro 2804
mp 2189 1136 1136
intro 2806
intro 2807
mp 2191 1136 2808
intro 2809
dne 2810
mp 2189 2805 2811
intro 2812
intro 2737
intro 2814
mp 2191 1136 2815
intro 2816
dne 2817
mp 1523 2813 2818
intro 2819
mp 2192 1136 1136
intro 2821
intro 2822
mp 2194 1136 2823
intro 2824
dne 2825
mp 2192 2820 2826
intro 2827
mp 2174 1136 1136
intro 2829
intro 2830
mp 2194 1136 2831
intro 2832
dne 2833
mp 2174 2828 2834
intro 2835
mp 2195 2836 1136
mp 2635 1136 2837
intro 2838
gen 2839
mp 2197 1136 2840
intro 2841
dne 2842
mp 2448 1136 2843
intro 2844
gen 2845
mp 2200 2249 2846
intro 2847
dne 2848
intro 2849
= 8 690
imp 2851 89
all 2852
imp 2853 89
spec 210 1 1136
spec 209 519 2855
spec 252 1 1136
spec 251 519 2857
mp 1369 2858 1136
mp 2854 2856 2859
mp 2155 2860 1136
mp 2159 2850 2861
mp 1534 1136 2862
intro 2863
= 169 384
imp 2865 89
all 2866
imp 2867 89
* 1 384
+ 2869 17
= 512 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2868 2875
imp 2876 89
* 1095 364
s 2878
= 1094 2879
imp 2880 89
all 2881
imp 2882 89
* 1 2879
+ 2884 18
= 512 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2883 2890
imp 2891 89
imp 2892 89
imp 1812 2893
imp 2894 89
imp 2895 89
imp 2877 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
= 1 5
refl 1
law 2906
subst 2905 1 519 1136 2907
+ 1365 1
* 1549 112
s 2910
= 2909 2911
imp 2912 89
all 2913
imp 2914 89
* 1 2911
+ 2916 690
= 127 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2915 2922
imp 2923 89
* 851 758
s 2925
= 169 2926
imp 2927 89
all 2928
imp 2929 89
* 1 2926
+ 2931 17
= 1167 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2930 2937
imp 2938 89
= 169 1225
imp 2940 89
all 2941
imp 2942 89
imp 2943 806
all 2944
all 2945
* 1419 5
s 2947
= 849 2948
imp 2949 89
all 2950
imp 2951 89
* 1 2948
+ 2953 364
= 17 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2952 2959
imp 2960 89
imp 2961 89
imp 2946 2962
imp 2963 89
imp 2964 89
imp 781 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
= 1215 899
imp 2974 89
all 2975
imp 2976 89
imp 2977 191
+ 899 1
= 2979 1213
imp 2980 89
all 2981
imp 2982 89
+ 915 112
= 2984 1225
= 562 1884
imp 2986 89
all 2987
imp 2988 89
+ 1889 127
= 17 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2989 2995
imp 2996 89
imp 2997 89
imp 1882 2998
imp 2999 89
imp 3000 89
imp 781 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 1030
imp 3010 89
imp 3011 89
imp 1265 3012
imp 3013 89
imp 3014 89
imp 2985 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 2983 3029
imp 3030 89
imp 2978 3031
imp 3032 89
imp 3033 1056
imp 3034 89
imp 3035 89
imp 898 3036
imp 3037 89
imp 3038 89
imp 2973 3039
imp 3040 89
imp 3041 89
imp 1211 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 1081
imp 3057 89
imp 3058 89
imp 2939 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
+ 690 5
s 3068
+ 3069 1
* 1841 112
s 3071
= 3070 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 3068
= 127 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
imp 3085 89
imp 3067 3086
imp 3087 89
imp 3088 89
imp 2924 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
* 1596 127
s 3095
= 169 3096
imp 3097 89
all 3098
imp 3099 89
* 1 3096
+ 3101 17
= 364 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3100 3107
imp 3108 89
* 2288 1167
s 3110
= 169 3111
imp 3112 89
all 3113
imp 3114 89
* 1 3111
+ 3116 17
= 899 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3115 3122
imp 3123 89
= 169 1430
imp 3125 89
all 3126
imp 3127 89
imp 3128 806
all 3129
all 3130
* 1709 5
s 3132
= 849 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 364
= 17 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
imp 3146 89
imp 3131 3147
imp 3148 89
imp 3149 89
imp 781 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
= 1420 1212
imp 3159 89
all 3160
imp 3161 89
imp 3162 191
+ 1212 1
= 3164 813
imp 3165 89
all 3166
imp 3167 89
+ 782 112
= 3169 1430
= 169 1227
imp 3171 89
all 3172
imp 3173 89
imp 3174 806
all 3175
all 3176
* 1237 5
s 3178
= 562 3179
imp 3180 89
all 3181
imp 3182 89
* 1 3179
+ 3184 127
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
imp 781 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 1030
imp 3205 89
imp 3206 89
imp 1468 3207
imp 3208 89
imp 3209 89
imp 3170 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3168 3224
imp 3225 89
imp 3163 3226
imp 3227 89
imp 3228 1056
imp 3229 89
imp 3230 89
imp 898 3231
imp 3232 89
imp 3233 89
imp 3158 3234
imp 3235 89
imp 3236 89
imp 1418 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 1081
imp 3252 89
imp 3253 89
imp 3124 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
s 1596
* 3263 127
s 3264
= 1094 3265
imp 3266 89
all 3267
imp 3268 89
* 1 3265
+ 3270 18
= 364 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3269 3276
imp 3277 89
imp 3278 89
imp 3262 3279
imp 3280 89
imp 3281 89
imp 3109 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
spec 3288 512 1136
+ 1156 1
* 1365 17
s 3291
= 3290 3292
imp 3293 89
all 3294
imp 3295 89
* 1 3292
+ 3297 519
= 112 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3296 3303
imp 3304 89
* 1596 751
s 3306
= 169 3307
imp 3308 89
all 3309
imp 3310 89
* 1 3307
+ 3312 17
= 758 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3311 3318
imp 3319 89
= 169 916
imp 3321 89
all 3322
imp 3323 89
imp 3324 806
all 3325
all 3326
* 1214 5
s 3328
= 849 3329
imp 3330 89
all 3331
imp 3332 89
* 1 3329
+ 3334 364
= 17 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3333 3340
imp 3341 89
imp 3342 89
imp 3327 3343
imp 3344 89
imp 3345 89
imp 781 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
= 902 1167
imp 3355 89
all 3356
imp 3357 89
imp 3358 191
+ 1167 1
= 3360 900
imp 3361 89
all 3362
imp 3363 89
+ 812 112
= 3365 916
= 562 1683
imp 3367 89
all 3368
imp 3369 89
+ 1688 127
= 17 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3370 3376
imp 3377 89
imp 3378 89
imp 1681 3379
imp 3380 89
imp 3381 89
imp 781 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 1030
imp 3391 89
imp 3392 89
imp 956 3393
imp 3394 89
imp 3395 89
imp 3366 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3364 3410
imp 3411 89
imp 3359 3412
imp 3413 89
imp 3414 1056
imp 3415 89
imp 3416 89
imp 898 3417
imp 3418 89
imp 3419 89
imp 3354 3420
imp 3421 89
imp 3422 89
imp 840 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
= 519 64
imp 3438 89
imp 3437 3439
imp 3440 89
imp 3441 89
imp 3320 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
* 1579 17
s 3451
= 1643 3452
imp 3453 89
all 3454
imp 3455 89
* 1 3452
+ 3457 1641
= 112 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 3456 3463
imp 3464 89
imp 3465 89
imp 3450 3466
imp 3467 89
imp 3468 89
imp 3305 3469
imp 3470 89
spec 3092 364 1136
* 1365 127
s 3473
= 3290 3474
imp 3475 89
all 3476
imp 3477 89
* 1 3474
+ 3479 519
= 364 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 3478 3485
imp 3486 89
= 2909 1365
imp 3488 89
all 3489
imp 3490 89
+ 1549 1
= 3492 1549
imp 3493 89
all 3494
imp 3495 89
* 1549 364
s 3497
= 7 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 5
= 512 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
= 7 2911
imp 3512 89
all 3513
imp 3514 89
+ 2916 5
= 127 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3515 3521
imp 3522 89
imp 3511 3523
imp 3496 3524
= 364 643
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 641 3530
imp 3531 89
imp 528 3532
imp 1600 3533
all 3534
spec 3535 519 1136
spec 3525 512 3536
spec 92 1156 1136
mp 3491 3537 3538
mp 3487 3539 1136
mp 3305 1136 3540
mp 3450 1136 1136
mp 3465 3542 1136
intro 3543
mp 3468 3541 3544
intro 3545
mp 3471 3472 3546
intro 3547
mp 3094 3289 3548
intro 3549
subst 2904 519 1 2908 3550
mp 1534 1136 3551
intro 3552
mp 2155 2864 3553
intro 3554
dne 3555
intro 3556
gen 3557
mp 1536 2153 3558
intro 3559
mp 1539 2152 3560
intro 3561
mp 1542 2091 3562
intro 3563
mp 2089 2090 3564
intro 3565
intro 3566
mp 1570 1136 1136
intro 3568
intro 3569
mp 1572 1136 3570
intro 3571
dne 3572
mp 1570 3567 3573
intro 3574
intro 2153
intro 3576
mp 1572 1136 3577
intro 3578
dne 3579
mp 1364 3575 3580
intro 3581
mp 1573 3582 1136
mp 2038 1136 3583
intro 3584
gen 3585
mp 1575 1136 3586
intro 3587
dne 3588
mp 1837 1136 3589
intro 3590
gen 3591
mp 1578 1640 3592
intro 3593
dne 3594
intro 3595
mp 1124 1136 1136
intro 3597
intro 3598
mp 1126 1136 3599
intro 3600
dne 3601
mp 1124 3596 3602
intro 3603
mp 746 1136 1136
intro 3605
intro 3606
mp 1126 1136 3607
intro 3608
dne 3609
mp 746 3604 3610
intro 3611
mp 1127 1136 1136
intro 3613
intro 3614
mp 1129 1136 3615
intro 3616
dne 3617
mp 1127 3612 3618
intro 3619
mp 731 1136 1136
intro 3621
intro 3622
mp 1129 1136 3623
intro 3624
dne 3625
mp 731 3620 3626
intro 3627
mp 1130 3628 1136
mp 1548 1136 3629
intro 3630
gen 3631
mp 1132 1136 3632
intro 3633
dne 3634
mp 1345 1136 3635
intro 3636
gen 3637
mp 1135 1136 3638
intro 3639
dne 3640
intro 3641
intro 3642
gen 3643
gen 3644
gen 3645
gen 3646
gen 3647
gen 3648
intro 3649
imp 363 268
imp 229 3651
all 3652
+ 364 17
+ 3654 1
= 3655 5
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3653 3660
imp 3661 89
imp 3662 89
imp 229 3663
imp 3664 89
imp 3665 89
all 3666
+ 512 112
+ 3668 1
= 3669 5
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 271 3674
imp 3675 89
imp 3676 89
imp 229 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
spec 281 113 1136
spec 3682 5 3683
= 169 519
imp 3685 89
all 3686
imp 3687 89
imp 2728 325
imp 3688 3689
all 3690
all 3691
imp 3692 89
imp 746 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 699 650
imp 683 3702
all 3703
all 3704
imp 3705 89
all 3706
+ 364 1
= 3708 5
imp 3709 89
all 3710
imp 3711 89
= 8 364
imp 3713 89
all 3714
imp 3715 89
imp 3716 268
imp 229 3717
all 3718
+ 512 1
= 3720 5
imp 3721 89
all 3722
imp 3723 89
imp 2728 650
imp 3688 3725
all 3726
all 3727
imp 3728 89
all 3729
imp 3730 89
imp 3724 3731
imp 3719 3732
imp 229 3733
+ 519 1
= 3735 5
imp 3736 89
all 3737
imp 3738 89
* 168 903
s 3740
= 7 3741
imp 3742 89
all 3743
imp 3744 89
* 1 3741
+ 3746 5
= 1595 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3745 3752
imp 3753 89
imp 3754 650
imp 511 3755
all 3756
all 3757
imp 3758 89
all 3759
imp 3760 89
imp 3739 3761
imp 271 3762
imp 229 3763
all 3764
+ 690 1
= 3766 5
imp 3767 89
all 3768
imp 3769 89
= 850 521
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 518 3775
imp 3776 89
imp 3777 650
imp 511 3778
all 3779
all 3780
imp 3781 89
all 3782
imp 3783 89
imp 3770 3784
imp 271 3785
imp 229 3786
all 3787
all 3788
spec 663 127 1136
spec 3789 112 3790
spec 3765 17 3791
spec 3734 1 3792
mp 229 3793 1136
mp 3653 3794 1136
= 3708 3654
imp 3796 89
all 3797
imp 3798 89
= 3720 3668
imp 3800 89
all 3801
imp 3802 89
imp 3673 3724
imp 3803 3804
= 3735 17
imp 3806 89
all 3807
imp 3808 89
imp 108 3739
imp 3809 3810
all 3811
+ 127 5
spec 125 127 1136
spec 3812 3813 3814
spec 3805 1 3815
= 3813 3813
spec 3797 5 1136
refl 3813
law 3819
mp 3817 3818 3820
intro 3821
mp 3799 3816 3822
mp 3659 3823 1136
mp 3712 3795 3824
= 849 999
imp 3826 89
all 3827
imp 3828 89
+ 1004 364
= 17 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3829 3835
imp 3836 89
imp 3754 325
imp 994 3838
all 3839
all 3840
imp 3841 89
imp 3837 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
* 563 112
s 3851
= 562 3852
imp 3853 89
all 3854
imp 3855 89
* 1 3852
+ 3857 127
= 5 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3856 3863
imp 3864 89
= 127 1559
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 1557 3870
imp 3871 89
= 112 1559
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 1557 3877
imp 3878 89
imp 3872 3879
imp 3688 3880
all 3881
all 3882
imp 3883 89
imp 3865 3884
imp 3885 89
imp 3886 89
all 3887
imp 3716 416
imp 229 3889
all 3890
= 8 512
imp 3892 89
all 3893
imp 3894 89
imp 3895 497
imp 229 3896
all 3897
* 810 127
s 3899
= 169 3900
imp 3901 89
all 3902
imp 3903 89
* 1 3900
+ 3905 17
= 5 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3904 3911
imp 3912 89
= 364 521
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 518 3918
imp 3919 89
imp 3920 535
imp 994 3921
all 3922
all 3923
imp 3924 89
imp 3913 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 264 3930
imp 3898 3931
imp 493 3932
imp 264 368
imp 229 3934
all 3935
= 5 2870
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 2868 3941
imp 3942 89
= 512 692
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 689 3948
imp 3949 89
= 112 692
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 689 3955
imp 3956 89
imp 3950 3957
imp 511 3958
all 3959
all 3960
imp 3961 89
imp 3943 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 363 3967
imp 3936 3968
imp 359 3969
all 3970
spec 551 1 1136
spec 550 5 3972
spec 3971 112 3973
spec 3933 17 3974
mp 225 3975 1136
mp 3891 3976 1136
= 3669 17
imp 3978 89
all 3979
imp 3980 89
= 113 3668
imp 3982 89
all 3983
imp 3984 89
+ 519 127
= 128 3986
imp 3987 89
all 3988
imp 3989 89
+ 3986 1
= 3991 5
imp 3992 89
all 3993
imp 3994 89
imp 3995 635
imp 3990 3996
= 3708 17
imp 3998 89
all 3999
imp 4000 89
imp 108 3712
imp 4001 4002
all 4003
spec 125 17 1136
spec 4004 3654 4005
spec 3997 5 4006
+ 17 364
= 4008 3654
spec 3983 364 1136
+ 1 112
= 113 4011
spec 15 17 1136
spec 4012 364 4013
mp 4009 4010 4014
intro 4015
mp 3985 4007 4016
mp 3981 4017 1136
mp 117 3977 4018
* 1156 5
s 4020
= 811 4021
imp 4022 89
all 4023
imp 4024 89
* 1 4021
+ 4026 512
= 17 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 4025 4032
imp 4033 89
= 169 903
imp 4035 89
all 4036
imp 4037 89
* 168 1595
s 4039
= 7 4040
imp 4041 89
all 4042
imp 4043 89
* 1 4040
+ 4045 5
= 850 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4044 4051
imp 4052 89
imp 4053 325
imp 4038 4054
all 4055
all 4056
imp 4057 89
imp 4034 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
spec 4064 1 1136
imp 2728 3879
imp 3688 4068
all 4069
all 4070
imp 4071 89
imp 3865 4072
imp 4073 89
spec 3845 17 1136
mp 3865 1136 1136
= 665 690
imp 4077 89
all 4078
imp 4079 89
= 7 2161
imp 4081 89
all 4082
imp 4083 89
+ 2166 5
= 364 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 4084 4090
imp 4091 89
= 127 4085
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4084 4097
imp 4098 89
imp 4092 4099
imp 4080 4100
= 364 692
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 689 4106
imp 4107 89
imp 3950 4108
imp 4038 4109
all 4110
spec 4111 5 1136
spec 4101 1 4112
mp 3688 4113 1136
* 283 903
s 4115
= 7 4116
imp 4117 89
all 4118
imp 4119 89
* 1 4116
+ 4121 5
= 1595 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4120 4127
imp 4128 89
imp 4129 4092
imp 4080 4130
imp 4053 3950
imp 4038 4132
all 4133
spec 4134 5 1136
spec 4131 1 4135
mp 3688 4136 1136
mp 2728 4137 1136
mp 3872 4114 4138
intro 4139
intro 4140
gen 4141
gen 4142
mp 4071 4076 4143
intro 4144
mp 4074 4075 4145
intro 4146
mp 3847 4067 4147
intro 4148
intro 4149
mp 3883 1136 1136
intro 4151
intro 4152
mp 3885 1136 4153
intro 4154
dne 4155
mp 3883 4150 4156
intro 4157
intro 4076
intro 4159
mp 3885 1136 4160
intro 4161
dne 4162
mp 3865 4158 4163
intro 4164
mp 3886 4165 1136
mp 4066 1136 4166
intro 4167
gen 4168
mp 3888 4019 4169
intro 4170
dne 4171
mp 3850 1136 4172
intro 4173
gen 4174
mp 3707 3825 4175
intro 4176
dne 4177
intro 4178
mp 3659 1136 1136
intro 4180
intro 4181
mp 3661 1136 4182
intro 4183
dne 4184
mp 3659 4179 4185
intro 4186
mp 3653 1136 1136
intro 4188
intro 4189
mp 3661 1136 4190
intro 4191
dne 4192
mp 3653 4187 4193
intro 4194
mp 3662 1136 1136
intro 4196
intro 4197
mp 3664 1136 4198
intro 4199
dne 4200
mp 3662 4195 4201
intro 4202
mp 229 1136 1136
intro 4204
intro 4205
mp 3664 1136 4206
intro 4207
dne 4208
mp 229 4203 4209
intro 4210
mp 3665 4211 1136
mp 3701 1136 4212
intro 4213
gen 4214
mp 3667 3684 4215
intro 4216
dne 4217
gen 4218
gen 4219
gen 4220
gen 4221
mp 716 3650 4222
intro 4223
= 169 127
imp 4225 89
all 4226
imp 4227 89
imp 699 3879
imp 4228 4229
all 4230
all 4231
imp 4232 89
all 4233
imp 4234 89
imp 264 4235
all 4236
= 25 17
imp 4238 89
all 4239
imp 4240 89
spec 4236 5 1136
spec 92 5 1136
mp 4241 4242 4243
intro 4244
= 169 561
imp 4246 89
all 4247
imp 4248 89
imp 4249 4229
all 4250
all 4251
imp 4252 89
all 4253
imp 4254 89
imp 423 4255
imp 4236 4256
all 4257
= 2 17
imp 4259 89
all 4260
imp 4261 89
= 169 0
imp 4263 89
all 4264
imp 4265 89
imp 4266 651
all 4267
all 4268
imp 4269 89
all 4270
imp 4271 89
imp 4262 4272
ind 4236
= 0 318
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 307 4279
imp 4280 89
imp 1566 4281
imp 4266 4282
all 4283
all 4284
spec 4270 0 1136
= 169 17
imp 4287 89
all 4288
imp 4289 89
spec 181 5 1136
= 665 0
imp 4292 89
all 4293
imp 4294 89
= 665 5
imp 4296 89
all 4297
imp 4298 89
imp 97 4299
imp 4295 4300
= 562 17
imp 4302 89
all 4303
imp 4304 89
imp 108 2786
imp 4305 4306
all 4307
spec 125 6 1136
spec 4308 0 4309
spec 4301 5 4310
mp 4266 4311 1136
spec 97 5 1136
mp 4262 4312 4313
mp 4290 4291 4314
intro 4315
dne 4316
intro 4317
intro 4318
gen 4319
gen 4320
mp 4285 4286 4321
intro 4322
intro 4323
mp 4273 4274 4324
mp 264 1136 1136
= 169 563
imp 4327 89
all 4328
imp 4329 89
imp 2728 535
imp 4330 4331
all 4332
all 4333
imp 4334 89
all 4335
imp 4336 89
= 519 4085
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4084 4342
imp 4343 89
imp 4344 89
all 4345
imp 699 89
all 4347
imp 4348 89
= 903 318
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 307 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
all 4359
spec 335 364 1136
spec 4360 127 4361
spec 4349 5 4362
= 169 810
imp 4364 89
all 4365
imp 4366 89
imp 3754 3957
imp 4367 4368
all 4369
all 4370
imp 4371 89
all 4372
imp 4373 89
= 5 2257
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 2255 4379
imp 4380 89
imp 4108 3957
imp 683 4382
all 4383
all 4384
imp 4385 89
imp 4381 4386
imp 4387 89
imp 4388 89
all 4389
= 216 364
imp 4391 89
all 4392
imp 4393 89
= 59 512
imp 4395 89
all 4396
imp 4397 89
imp 3716 4398
imp 229 4399
all 4400
= 5 2456
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 2454 4406
imp 4407 89
= 512 2721
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 2719 4413
imp 4414 89
= 112 2721
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 2719 4420
imp 4421 89
imp 4415 4422
imp 3688 4423
all 4424
all 4425
imp 4426 89
imp 4408 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 3716 4432
imp 4401 4433
imp 4394 4434
= 216 512
imp 4436 89
all 4437
imp 4438 89
= 59 519
imp 4440 89
all 4441
imp 4442 89
imp 264 4443
imp 229 4444
all 4445
= 5 2212
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 2210 4451
imp 4452 89
= 519 3747
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 3745 4458
imp 4459 89
= 112 3747
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 3745 4465
imp 4466 89
imp 4460 4467
imp 511 4468
all 4469
all 4470
imp 4471 89
imp 4453 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 3895 4477
imp 4446 4478
imp 4439 4479
all 4480
= 690 521
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 518 4486
imp 4487 89
imp 4488 535
imp 511 4489
all 4490
all 4491
imp 4492 89
imp 507 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 264 4498
imp 500 4499
imp 493 4500
all 4501
all 4502
spec 551 5 1136
spec 4503 112 4504
spec 4481 17 4505
spec 4435 1 4506
mp 359 4507 1136
= 8 519
imp 4509 89
all 4510
imp 4511 89
imp 4512 4398
imp 229 4513
spec 4514 1 1136
mp 229 4515 1136
= 128 512
imp 4517 89
all 4518
imp 4519 89
= 25 364
imp 4521 89
all 4522
imp 4523 89
imp 3712 108
imp 4524 4525
spec 125 1 1136
spec 124 112 4527
spec 4526 364 4528
mp 363 4529 1136
mp 4520 4530 1136
mp 3895 4516 4531
intro 4532
intro 4533
gen 4534
mp 371 4508 4535
= 3735 127
imp 4537 89
all 4538
imp 4539 89
= 25 690
imp 4541 89
all 4542
imp 4543 89
imp 3770 108
imp 4544 4545
spec 124 512 4527
spec 4546 112 4547
imp 2695 2854
= 8 903
imp 4550 89
all 4551
imp 4552 89
imp 2728 4553
all 4554
= 1595 318
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 307 4560
imp 4561 89
= 8 1595
imp 4563 89
all 4564
imp 4565 89
imp 4562 4566
all 4567
all 4568
spec 556 512 1136
spec 4569 364 4570
spec 4555 17 4571
spec 4549 1 4572
mp 4344 4573 1136
mp 4512 4548 4574
mp 4540 4575 1136
mp 363 4536 4576
= 169 1156
imp 4578 89
all 4579
imp 4580 89
imp 4053 4422
imp 4581 4582
all 4583
all 4584
imp 4585 89
all 4586
imp 4587 89
spec 4586 1 1136
= 5 364
imp 4590 89
= 665 519
imp 4592 89
all 4593
imp 4594 89
* 283 690
s 4596
= 7 4597
imp 4598 89
all 4599
imp 4600 89
* 1 4597
+ 4602 5
= 512 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4601 4608
imp 4609 89
= 127 4603
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4601 4615
imp 4616 89
imp 4610 4617
imp 4595 4618
= 364 3747
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 3745 4624
imp 4625 89
imp 4460 4626
imp 994 4627
all 4628
spec 4629 5 1136
spec 4619 1 4630
mp 683 4631 1136
* 283 1595
s 4633
= 7 4634
imp 4635 89
all 4636
imp 4637 89
* 1 4634
+ 4639 5
= 850 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4638 4645
imp 4646 89
imp 4647 4610
imp 4595 4648
* 168 850
s 4650
= 7 4651
imp 4652 89
all 4653
imp 4654 89
* 1 4651
+ 4656 5
= 751 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4655 4662
imp 4663 89
imp 4664 4460
imp 994 4665
all 4666
spec 4667 5 1136
spec 4649 1 4668
mp 683 4669 1136
mp 3754 4670 1136
mp 4108 4632 4671
intro 4672
= 25 512
imp 4674 89
all 4675
imp 4676 89
= 17 1
imp 4678 89
imp 4679 4299
imp 121 4680
spec 210 5 1136
spec 4681 364 4682
= 665 6
imp 4684 89
all 4685
imp 4686 89
imp 4687 121
spec 252 5 1136
spec 4688 364 4689
mp 4367 4690 1136
mp 4677 4683 4691
mp 4591 4692 1136
mp 683 4673 4693
mp 3957 1136 4694
intro 4695
* 6 690
s 4697
= 169 4698
imp 4699 89
all 4700
imp 4701 89
* 1 4698
+ 4703 17
= 127 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 4702 4709
imp 4710 89
= 1 17
refl 5
law 4713
subst 4712 5 364 1136 4714
* 810 903
s 4716
= 7 4717
imp 4718 89
all 4719
imp 4720 89
* 1 4717
+ 4722 5
= 1595 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4721 4728
imp 4729 89
* 1156 690
s 4731
= 7 4732
imp 4733 89
all 4734
imp 4735 89
* 1 4732
+ 4737 5
= 127 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4736 4743
imp 4744 89
= 562 4717
imp 4746 89
all 4747
imp 4748 89
+ 4722 127
= 1595 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4749 4755
imp 4756 89
* 1156 1595
s 4758
= 849 4759
imp 4760 89
all 4761
imp 4762 89
* 1 4759
+ 4764 364
= 850 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4763 4770
imp 4771 89
= 7 4759
imp 4773 89
all 4774
imp 4775 89
+ 4764 5
= 850 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4776 4782
imp 4783 89
= 127 1
imp 4784 4785
imp 4772 4786
* 1365 850
s 4788
= 169 4789
imp 4790 89
all 4791
imp 4792 89
* 1 4789
+ 4794 17
= 751 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
= 7 4789
imp 4803 89
all 4804
imp 4805 89
+ 4794 5
= 751 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4806 4812
imp 4813 89
imp 4814 104
imp 4802 4815
all 4816
* 283 751
s 4818
= 169 4819
imp 4820 89
all 4821
imp 4822 89
* 1 4819
+ 4824 17
= 758 4825
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
imp 4823 4830
imp 4831 89
= 7 4819
imp 4833 89
all 4834
imp 4835 89
+ 4824 5
= 758 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4836 4842
imp 4843 89
imp 4844 104
imp 4832 4845
all 4846
all 4847
= 1167 462
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 460 4853
imp 4854 89
= 1167 617
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
imp 616 4860
imp 4861 89
imp 4862 104
imp 4855 4863
all 4864
all 4865
all 4866
spec 630 903 1136
spec 4867 690 4868
spec 4848 364 4869
spec 4817 112 4870
spec 4787 1 4871
mp 4757 4872 1136
mp 4730 4873 1136
subst 4745 112 1 4874 1136
intro 4875
* 6 1595
s 4877
= 169 4878
imp 4879 89
all 4880
imp 4881 89
* 1 4878
+ 4883 17
= 850 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4882 4889
imp 4890 89
= 1 512
refl 364
law 4893
subst 4892 364 5 4715 4894
subst 4891 5 364 4895 1136
mp 4730 4876 4896
subst 4711 364 5 4715 4897
mp 3957 1136 4898
intro 4899
mp 4591 4696 4900
intro 4901
dne 4902
intro 4903
intro 4904
gen 4905
gen 4906
mp 4371 4589 4907
intro 4908
intro 4909
mp 4385 1136 1136
intro 4911
intro 4912
mp 4387 1136 4913
intro 4914
dne 4915
mp 4385 4910 4916
intro 4917
mp 4381 1136 1136
intro 4919
intro 4920
mp 4387 1136 4921
intro 4922
dne 4923
mp 4381 4918 4924
intro 4925
mp 4388 4926 1136
mp 4588 1136 4927
intro 4928
gen 4929
mp 4390 4577 4930
intro 4931
dne 4932
mp 4374 1136 4933
intro 4934
gen 4935
mp 4346 4363 4936
intro 4937
dne 4938
mp 4337 1136 4939
intro 4940
gen 4941
mp 4234 4326 4942
intro 4943
dne 4944
intro 4945
= 25 168
imp 4947 89
all 4948
imp 4949 89
imp 186 108
imp 4950 4951
spec 124 193 4527
spec 4952 17 4953
spec 102 1 1136
mp 102 4954 4955
mp 423 4956 1136
mp 264 4946 4957
intro 4958
intro 4959
gen 4960
mp 4258 4325 4961
mp 4237 4245 4962
intro 4963
intro 4964
intro 4965
gen 4966
gen 4967
gen 4968
gen 4969
mp 664 4224 4970
intro 4971
+ 470 5
= 4973 364
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 616 4978
imp 4979 89
+ 470 17
= 4981 364
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 460 4986
imp 4987 89
* 2251 1
+ 4989 112
= 4990 512
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 2639 4995
imp 4996 89
+ 4989 5
= 4998 512
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 2699 5003
imp 5004 89
imp 5005 4678
imp 4997 5006
* 2450 1
+ 5008 17
= 5009 519
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 2454 5014
imp 5015 89
= 7 2450
imp 5017 89
all 5018
imp 5019 89
+ 5008 5
= 5021 519
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5020 5026
imp 5027 89
imp 5028 104
imp 5016 5029
all 5030
= 587 690
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 586 5036
imp 5037 89
= 289 690
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 287 5043
imp 5044 89
imp 5045 104
imp 5038 5046
all 5047
all 5048
spec 606 127 1136
spec 5049 302 5050
spec 5031 5 5051
spec 5007 1 5052
imp 2707 5005
* 514 1
+ 5055 5
= 5056 519
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 518 5061
imp 5062 89
imp 528 5063
all 5064
= 690 318
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 307 5070
imp 5071 89
= 309 690
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 307 5077
imp 5078 89
imp 5072 5079
all 5080
all 5081
spec 611 127 1136
spec 5082 112 5083
spec 5065 17 5084
spec 5054 5 5085
mp 469 5086 1136
mp 4988 5053 5087
spec 5054 1 5085
mp 624 5089 1136
mp 4980 5088 5090
intro 5091
intro 5092
gen 5093
gen 5094
gen 5095
gen 5096
gen 5097
mp 631 4972 5098
intro 5099
mp 307 1136 1136
intro 5101
intro 5102
mp 324 1136 5103
intro 5104
dne 5105
mp 307 1136 5106
mp 322 1136 1136
intro 5108
intro 5109
mp 324 1136 5110
intro 5111
dne 5112
spec 4983 1 1136
* 428 5
+ 5115 17
= 5116 1
= 1 364
refl 127
law 5119
subst 5118 127 318 1136 5120
= 5116 42
= 470 461
spec 66 303 1136
spec 5123 1 5124
refl 309
law 5126
subst 5122 308 317 5125 5127
subst 5117 318 127 5121 5128
mp 310 5114 5129
intro 5130
mp 4985 1136 5131
intro 5132
gen 5133
mp 321 5113 5134
intro 5135
dne 5136
mp 313 5107 5137
intro 5138
intro 5139
gen 5140
gen 5141
gen 5142
gen 5143
mp 612 5100 5144
intro 5145
imp 573 89
all 5147
= 112 17
+ 568 17
= 569 5150
+ 1 127
= 5152 4011
= 127 112
imp 5153 5154
+ 1 364
= 5156 13
= 364 5
imp 5157 5158
all 5159
spec 46 112 1136
spec 5160 17 5161
spec 5155 568 5162
* 563 17
+ 5164 127
= 5165 1
= 512 1
* 563 1
+ 5168 112
+ 5164 112
= 5169 5170
imp 264 4678
imp 121 5172
spec 214 5 1136
spec 5173 1 5174
= 665 563
imp 5176 89
all 5177
imp 5178 89
= 562 810
imp 5180 89
all 5181
imp 5182 89
+ 732 112
= 5184 512
+ 5168 127
= 5186 512
imp 5187 204
imp 5185 5188
imp 5183 5189
= 849 1156
imp 5191 89
all 5192
imp 5193 89
+ 998 127
= 5195 519
* 810 1
+ 5197 364
= 5198 519
imp 5199 204
imp 5196 5200
imp 5194 5201
all 5202
= 811 1365
imp 5204 89
all 5205
imp 5206 89
+ 4020 364
= 5208 690
* 1156 1
+ 5210 17
= 5211 690
imp 5212 204
imp 5209 5213
imp 5207 5214
all 5215
all 5216
= 562 1549
imp 5218 89
all 5219
imp 5220 89
* 1365 5
+ 5222 112
= 5223 903
* 1365 1
+ 5225 17
= 5226 903
imp 5227 204
imp 5224 5228
imp 5221 5229
all 5230
all 5231
all 5232
= 569 1595
= 572 1595
imp 5235 204
imp 5234 5236
imp 567 5237
all 5238
all 5239
all 5240
all 5241
spec 581 364 1136
spec 5242 127 5243
spec 5233 17 5244
spec 5217 112 5245
spec 5203 1 5246
spec 5190 5 5247
mp 5179 5248 1136
mp 573 5249 1136
mp 570 5250 1136
mp 108 5175 5251
= 849 810
imp 5253 89
all 5254
imp 5255 89
= 5165 512
= 5169 512
imp 5258 264
imp 5257 5259
imp 5256 5260
= 811 1156
imp 5262 89
all 5263
imp 5264 89
+ 998 364
= 5266 519
+ 5197 127
= 5268 519
imp 5269 204
imp 5267 5270
imp 5265 5271
all 5272
= 3290 1365
imp 5274 89
all 5275
imp 5276 89
+ 4020 512
= 5278 690
imp 5279 5213
imp 5277 5280
all 5281
all 5282
spec 5233 112 5244
spec 5283 17 5284
spec 5273 5 5285
spec 5261 1 5286
mp 567 5287 1136
mp 570 5288 1136
mp 573 5289 1136
mp 204 5252 5290
subst 4712 5 1 5291 4714
subst 2905 1 5 5292 2907
refl 5150
law 5294
subst 5171 5 1 5293 5295
= 1 5184
refl 572
law 5298
subst 5297 572 364 1136 5299
subst 5167 572 5150 5296 5300
subst 5166 364 5150 5301 1136
mp 5151 5163 5302
mp 5149 1136 5303
intro 5304
gen 5305
mp 5148 1136 5306
intro 5307
dne 5308
mp 37 1136 5309
intro 5310
gen 5311
mp 590 1136 5312
intro 5313
dne 5314
intro 5315
mp 598 1136 1136
intro 5317
intro 5318
mp 600 1136 5319
intro 5320
dne 5321
mp 598 5316 5322
intro 5323
mp 287 1136 1136
intro 5325
intro 5326
mp 600 1136 5327
intro 5328
dne 5329
mp 287 5324 5330
intro 5331
mp 601 5332 1136
intro 5333
mp 591 1136 1136
intro 5335
intro 5336
mp 593 1136 5337
intro 5338
dne 5339
mp 591 5334 5340
intro 5341
mp 586 1136 1136
intro 5343
intro 5344
mp 593 1136 5345
intro 5346
dne 5347
mp 586 5342 5348
intro 5349
mp 594 5350 1136
intro 5351
intro 5352
gen 5353
gen 5354
gen 5355
gen 5356
mp 607 5146 5357
intro 5358
s 5165
+ 5360 1
= 5361 5165
imp 5362 89
all 5363
imp 5364 89
spec 181 569 1136
+ 5184 1
= 5367 5165
imp 5368 89
all 5369
imp 5370 89
= 5361 5184
imp 5372 89
all 5373
imp 5374 89
* 810 112
+ 5376 364
s 5377
+ 5378 1
* 810 17
+ 5380 127
= 5379 5381
imp 5382 89
all 5383
imp 5384 89
+ 5381 1
= 5386 5
imp 5387 89
all 5388
imp 5389 89
= 5379 5
imp 5391 89
all 5392
imp 5393 89
imp 5390 5394
imp 5385 5395
* 1156 127
+ 5397 512
s 5398
+ 5399 1
= 5400 17
imp 5401 89
all 5402
imp 5403 89
= 5400 5
imp 5405 89
all 5406
imp 5407 89
imp 108 5408
imp 5404 5409
all 5410
s 569
spec 125 5412 1136
spec 5411 572 5413
spec 5396 569 5414
+ 5164 563
+ 5416 1
= 5417 5184
imp 5418 89
all 5419
imp 5420 89
= 5361 5416
imp 5422 89
all 5423
imp 5424 89
+ 5376 810
= 5379 5426
imp 5427 89
all 5428
imp 5429 89
+ 5426 1
= 5431 5
imp 5432 89
all 5433
imp 5434 89
imp 5435 5394
imp 5430 5436
+ 568 561
spec 5411 5438 5413
spec 5437 572 5439
+ 5164 561
+ 5441 1
= 5442 5416
imp 5443 89
all 5444
imp 5445 89
= 5361 5441
imp 5447 89
all 5448
imp 5449 89
+ 5376 563
= 5379 5451
imp 5452 89
all 5453
imp 5454 89
+ 5451 1
= 5456 5
imp 5457 89
all 5458
imp 5459 89
imp 5460 5394
imp 5455 5461
+ 568 283
spec 5411 5463 5413
spec 5462 5438 5464
= 5412 5463
= 5360 1
imp 5467 5394
spec 110 5412 1136
spec 5468 5463 5469
= 1 5441
addS 568 112
law 5472
refl 5463
law 5474
subst 5471 5463 5412 5473 5475
mp 5466 5470 5476
mp 5450 5465 5477
+ 5164 1
= 5479 5164
imp 5480 89
all 5481
imp 5482 89
+ 5376 1
= 5484 5376
imp 5485 89
all 5486
imp 5487 89
= 849 5
imp 5489 89
all 5490
imp 5491 89
+ 5376 5
= 5456 5493
imp 5494 89
all 5495
imp 5496 89
imp 5492 5497
imp 5488 5498
+ 5397 1
= 5500 5397
imp 5501 89
all 5502
imp 5503 89
+ 5397 17
+ 5505 1
+ 5397 5
= 5506 5507
imp 5508 89
all 5509
imp 5510 89
imp 108 5511
imp 5504 5512
all 5513
* 1365 364
+ 5515 1
= 5516 112
imp 5517 89
all 5518
imp 5519 89
+ 5515 17
+ 5521 1
= 5522 135
imp 5523 89
all 5524
imp 5525 89
imp 108 5526
imp 5520 5527
all 5528
all 5529
spec 144 568 1136
spec 5530 568 5531
spec 5514 283 5532
spec 5499 561 5533
spec 92 568 1136
mp 5483 5534 5535
mp 567 5536 1136
mp 5446 5478 5537
mp 5425 5440 5538
+ 732 1
= 5540 5184
imp 5541 89
all 5542
imp 5543 89
= 5417 732
imp 5545 89
all 5546
imp 5547 89
= 5431 5380
imp 5549 89
all 5550
imp 5551 89
+ 5380 1
= 5553 5
imp 5554 89
all 5555
imp 5556 89
imp 5557 5435
imp 5552 5558
+ 5397 1156
+ 5560 1
= 5561 17
imp 5562 89
all 5563
imp 5564 89
= 5561 5
imp 5566 89
all 5567
imp 5568 89
imp 108 5569
imp 5565 5570
all 5571
spec 125 5438 1136
spec 5572 571 5573
spec 5559 572 5574
* 563 168
+ 5576 1
= 5577 732
imp 5578 89
all 5579
imp 5580 89
= 5417 5576
imp 5582 89
all 5583
imp 5584 89
* 810 283
= 5431 5586
imp 5587 89
all 5588
imp 5589 89
+ 5586 1
= 5591 5
imp 5592 89
all 5593
imp 5594 89
imp 5595 5435
imp 5590 5596
* 561 6
spec 5572 5598 5573
spec 5597 571 5599
= 5438 5598
= 5416 1
imp 5602 5435
spec 110 5438 1136
spec 5603 5598 5604
= 1 5576
mulS 561 5
law 5607
refl 5598
law 5609
subst 5606 5598 5438 5608 5610
mp 5601 5605 5611
mp 5585 5600 5612
= 849 563
imp 5614 89
all 5615
imp 5616 89
= 811 810
imp 5618 89
all 5619
imp 5620 89
= 5591 998
imp 5622 89
all 5623
imp 5624 89
imp 4299 5625
imp 5621 5626
= 3290 1156
imp 5628 89
all 5629
imp 5630 89
* 1156 17
+ 5632 1
= 5633 4020
imp 5634 89
all 5635
imp 5636 89
imp 108 5637
imp 5631 5638
all 5639
= 2909 112
imp 5641 89
all 5642
imp 5643 89
+ 3291 1
= 5645 148
imp 5646 89
all 5647
imp 5648 89
imp 108 5649
imp 5644 5650
all 5651
all 5652
spec 157 561 1136
spec 5653 561 5654
spec 5640 6 5655
spec 5627 1 5656
spec 92 561 1136
mp 5617 5657 5658
mp 186 5659 1136
mp 5581 5613 5660
mp 5548 5575 5661
= 572 572
spec 5542 17 1136
mp 5663 5664 5299
intro 5665
mp 5544 5662 5666
mp 5421 5539 5667
mp 5375 5415 5668
= 572 569
= 5184 1
imp 5671 5390
spec 110 572 1136
spec 5672 569 5673
= 1 5165
refl 569
law 5676
subst 5675 569 364 1136 5677
subst 5671 364 569 5678 1136
mp 5670 5674 5679
mp 5371 5669 5680
mp 5365 5366 5681
intro 5682
imp 204 89
spec 559 1 1136
spec 558 5 5685
mp 5684 5686 1136
mp 186 5683 5687
intro 5688
dne 5689
intro 5690
intro 5691
intro 5692
gen 5693
gen 5694
gen 5695
gen 5696
gen 5697
gen 5698
mp 582 5359 5699
intro 5700
imp 2905 89
spec 209 5 2855
imp 272 264
spec 206 5 1136
spec 5704 1 5705
mp 200 5706 1136
mp 204 5703 5707
imp 4678 121
spec 110 5 1136
spec 5709 1 5710
subst 2905 1 5 1136 2907
mp 104 5711 5712
mp 108 1136 5713
intro 5714
mp 5702 5708 5715
intro 5716
gen 5717
gen 5718
mp 560 5701 5719
intro 5720
+ 5 317
= 5722 127
spec 4522 317 1136
* 5 428
+ 17 5725
= 5726 1
= 25 42
spec 15 5 1136
spec 5728 317 5729
subst 5727 318 127 5121 5730
mp 5723 5724 5731
intro 5732
mp 4524 1136 5733
intro 5734
gen 5735
mp 321 5113 5736
intro 5737
dne 5738
intro 5739
gen 5740
gen 5741
gen 5742
gen 5743
mp 557 5721 5744
intro 5745
* 6 364
s 5747
* 5748 1
* 2251 17
s 5750
= 5749 5751
imp 5752 89
all 5753
imp 5754 89
imp 886 5755
all 5756
imp 5757 89
all 5758
imp 204 368
imp 229 5760
all 5761
* 6 512
s 5763
* 5764 1
* 2161 17
s 5766
= 5765 5767
imp 5768 89
all 5769
imp 5770 89
imp 423 5771
all 5772
imp 5773 89
all 5774
imp 5775 89
imp 5762 5776
imp 359 5777
spec 442 17 1136
spec 5778 5 5779
mp 493 5780 1136
mp 500 5781 1136
= 5 2640
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 2639 5787
imp 5788 89
imp 699 3957
imp 683 5790
all 5791
all 5792
imp 5793 89
imp 5789 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
s 5115
* 427 364
+ 5801 17
* 5800 5802
+ 364 5803
= 5804 462
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 460 5809
imp 5810 89
* 2450 112
s 5812
* 2449 519
+ 5814 127
* 5813 5815
+ 519 5816
= 5817 521
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 518 5822
imp 5823 89
imp 528 5824
imp 511 5825
all 5826
all 5827
imp 5828 89
imp 5811 5829
imp 5830 89
s 308
* 302 127
+ 5833 5
* 5832 5834
+ 127 5835
spec 5797 5836 1136
= 25 427
imp 5838 89
all 5839
imp 5840 89
imp 121 4687
spec 175 5 1136
spec 5842 302 5843
= 128 427
imp 5845 89
all 5846
imp 5847 89
= 25 127
imp 5849 89
all 5850
imp 5851 89
= 113 364
imp 5853 89
all 5854
imp 5855 89
imp 3712 121
imp 5856 5857
= 128 17
imp 5859 89
all 5860
imp 5861 89
imp 108 635
imp 5862 5863
all 5864
spec 125 5 1136
spec 5865 112 5866
spec 5858 302 5867
mp 5852 5868 1136
+ 2115 1
= 5870 427
imp 5871 89
all 5872
imp 5873 89
= 128 2115
imp 5875 89
all 5876
imp 5877 89
* 51 364
= 3708 5879
imp 5880 89
all 5881
imp 5882 89
+ 5879 1
= 5884 5
imp 5885 89
all 5886
imp 5887 89
imp 5888 3712
imp 5883 5889
= 3720 17
imp 5891 89
all 5892
imp 5893 89
imp 108 3724
imp 5894 5895
all 5896
spec 125 112 1136
spec 5897 2092 5898
spec 5890 302 5899
= 112 2092
imp 4785 3712
spec 110 112 1136
spec 5902 2092 5903
= 1 2115
spec 56 112 1136
refl 2092
law 5907
subst 5905 2092 112 5906 5908
mp 5901 5904 5909
mp 5878 5900 5910
= 128 127
imp 5912 89
all 5913
imp 5914 89
= 216 283
imp 5916 89
all 5917
imp 5918 89
= 216 561
imp 5920 89
all 5921
imp 5922 89
= 5884 568
imp 5924 89
all 5925
imp 5926 89
imp 3712 5927
imp 5923 5928
= 216 563
imp 5930 89
all 5931
imp 5932 89
+ 2130 1
= 5934 732
imp 5935 89
all 5936
imp 5937 89
imp 108 5938
imp 5933 5939
all 5940
= 5934 148
imp 5942 89
all 5943
imp 5944 89
imp 108 5945
imp 493 5946
all 5947
all 5948
spec 157 51 1136
spec 5949 168 5950
spec 5941 112 5951
spec 5929 112 5952
spec 220 17 1136
mp 5919 5953 5954
spec 92 112 1136
mp 5915 5955 5956
mp 5874 5911 5957
mp 5848 5869 5958
mp 5841 5844 5959
mp 460 1136 5960
* 1 5834
+ 5962 127
* 5963 303
+ 5964 5
= 5836 5965
spec 5806 5963 1136
s 470
* 5968 5802
+ 364 5969
* 1 5802
+ 5971 364
* 5972 428
+ 5973 17
= 5970 5974
s 4989
* 2250 512
+ 5977 5
* 5976 5978
+ 512 5979
* 1 5978
+ 5981 512
* 5982 2251
+ 5983 5
= 5980 5984
all 5985
s 5008
* 2449 17
+ 5988 5
* 5987 5989
+ 17 5990
* 1 5989
+ 5992 17
* 5993 2450
+ 5994 5
= 5991 5995
all 5996
all 5997
spec 455 302 1136
spec 5998 127 5999
spec 5986 5 6000
spec 5975 1 6001
mp 5966 5967 6002
intro 6003
mp 5808 5961 6004
intro 6005
mp 5811 1136 6006
= 5055 5816
imp 6008 89
all 6009
imp 6010 89
* 2206 1
= 6012 5
imp 6013 89
all 6014
imp 6015 89
= 3068 2212
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 2210 6021
imp 6022 89
imp 6016 6023
imp 2219 6024
+ 5977 112
* 5751 6026
* 561 690
s 6028
= 169 6029
imp 6030 89
all 6031
imp 6032 89
* 1 6029
+ 6034 17
= 903 6035
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 6033 6040
imp 6041 89
* 6029 1
= 6043 5
imp 6044 89
all 6045
imp 6046 89
+ 903 5
= 6048 6035
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 6033 6053
imp 6054 89
imp 6047 6055
imp 6042 6056
all 6057
= 169 4116
imp 6059 89
all 6060
imp 6061 89
+ 4121 17
= 1595 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6062 6068
imp 6069 89
* 4116 1
= 6071 5
imp 6072 89
all 6073
imp 6074 89
+ 1595 5
= 6076 6063
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6062 6081
imp 6082 89
imp 6075 6083
imp 6070 6084
all 6085
all 6086
= 850 462
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 460 6092
imp 6093 89
+ 850 5
= 6095 462
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 460 6100
imp 6101 89
imp 474 6102
imp 6094 6103
all 6104
all 6105
all 6106
spec 488 512 1136
spec 6107 364 6108
spec 6087 5 6109
spec 6058 1 6110
spec 6025 6027 6111
mp 528 6112 1136
= 5055 5813
imp 6114 89
all 6115
imp 6116 89
* 810 519
s 6118
* 6119 127
s 6120
= 6012 6121
imp 6122 89
all 6123
imp 6124 89
* 6121 5
= 6012 6126
imp 6127 89
all 6128
imp 6129 89
imp 6125 6130
= 6043 17
imp 6132 89
all 6133
imp 6134 89
= 6043 69
imp 6136 89
all 6137
imp 6138 89
imp 6135 6139
all 6140
spec 249 5748 1136
spec 6141 5751 6142
spec 6131 6026 6143
* 6 519
s 6145
* 6146 1
= 6147 6121
imp 6148 89
all 6149
imp 6150 89
imp 750 6151
spec 6152 5 1136
mp 511 6153 1136
mp 6117 6144 6154
mp 6011 6113 6155
intro 6156
intro 6157
gen 6158
gen 6159
mp 5828 6007 6160
intro 6161
mp 5831 5837 6162
intro 6163
mp 5799 1136 6164
intro 6165
gen 6166
mp 5759 5782 6167
intro 6168
dne 6169
intro 6170
intro 6171
intro 6172
gen 6173
gen 6174
gen 6175
gen 6176
mp 552 5746 6177
intro 6178
mp 460 1136 1136
intro 6180
intro 6181
mp 468 1136 6182
intro 6183
dne 6184
mp 460 1136 6185
mp 466 1136 1136
intro 6187
intro 6188
mp 468 1136 6189
intro 6190
dne 6191
+ 512 17
= 6193 2640
imp 6194 89
all 6195
imp 6196 89
= 4989 17
imp 6198 89
all 6199
+ 519 112
+ 2455 127
= 6201 6202
imp 6203 89
all 6204
imp 6205 89
* 8 2251
+ 6207 112
= 6193 6208
spec 6204 8 1136
* 18 2450
+ 6211 127
= 4011 6212
* 5 2251
+ 6214 112
refl 512
law 6216
subst 2154 512 6215 1136 6217
* 17 2450
+ 6219 127
+ 6220 1
= 6221 6212
= 1 112
* 2450 5
= 1 6224
refl 4989
law 6226
subst 6225 4989 17 1136 6227
refl 17
law 6229
subst 6223 17 4989 6228 6230
+ 6220 6224
= 6232 1
* 127 364
* 1 6234
* 1 364
* 5 6234
* 5 364
+ 6238 112
+ 6237 6239
+ 5 6240
+ 6236 6241
+ 6235 6242
+ 1 6243
= 1 6212
= 6212 1
+ 6237 6238
+ 5 6247
+ 6236 6248
+ 6235 6249
+ 1 6250
+ 6251 112
* 364 512
* 5 6253
* 5 512
* 17 6253
* 17 512
+ 6256 6257
+ 17 6258
+ 6255 6259
+ 6254 6260
+ 5 6261
+ 6262 127
= 6263 1
+ 6250 112
+ 1 6265
+ 6261 127
+ 5 6267
= 6268 8
= 6267 1
+ 6249 112
+ 6235 6271
+ 6260 127
+ 6254 6273
+ 6254 1
= 6274 6275
= 6273 1
+ 6248 112
+ 6236 6278
+ 6259 127
+ 6255 6280
+ 6255 1
= 6281 6282
= 6280 1
+ 6247 112
+ 5 6285
+ 6258 127
+ 17 6287
= 6288 25
+ 6258 1
+ 6257 1
+ 6256 6291
= 6290 6292
* 512 519
* 112 6294
+ 6295 5
+ 6296 1
+ 6295 8
= 6297 6298
all 6299
spec 23 6237 1136
spec 6300 6238 6301
spec 6293 112 6302
refl 6286
law 6304
subst 6289 6285 6240 6303 6305
+ 6259 1
+ 17 6290
= 6307 6308
+ 112 8
= 159 6310
all 6311
spec 23 5 1136
spec 6312 6247 6313
spec 6309 112 6314
subst 6284 6286 6241 6306 6315
refl 6279
law 6317
subst 6283 6278 6241 6316 6318
+ 6260 1
+ 6255 6307
= 6320 6321
* 17 519
+ 6323 5
+ 6324 1
+ 6323 8
= 6325 6326
all 6327
spec 23 6236 1136
spec 6328 6248 6329
spec 6322 112 6330
subst 6277 6279 6242 6319 6331
refl 6272
law 6333
subst 6276 6271 6242 6332 6334
+ 6261 1
+ 6254 6320
= 6336 6337
* 17 6294
+ 6339 5
+ 6340 1
+ 6339 8
= 6341 6342
all 6343
spec 23 6235 1136
spec 6344 6249 6345
spec 6338 112 6346
subst 6270 6272 6243 6335 6347
refl 6266
law 6349
subst 6269 6265 6243 6348 6350
+ 6262 1
+ 5 6336
= 6352 6353
spec 23 1 1136
spec 22 6250 6355
spec 6354 112 6356
subst 6264 6266 6244 6351 6357
= 6212 5152
= 6211 1
+ 6234 364
+ 51 6361
* 13 6362
+ 5 17
+ 6253 512
+ 51 6365
* 6364 6366
= 6367 1
+ 6235 6236
+ 1 6369
+ 6370 6248
+ 6254 6255
+ 5 6372
+ 6373 6259
= 6374 1
+ 6369 6248
+ 1 6376
+ 6372 6259
+ 5 6378
= 6379 8
+ 6372 1
+ 6254 6282
= 6381 6382
spec 6344 6236 6345
spec 6383 6248 6384
refl 6377
law 6386
subst 6380 6376 6250 6385 6387
+ 6373 1
+ 5 6381
= 6389 6390
spec 22 6369 6355
spec 6391 6248 6392
subst 6375 6377 6251 6388 6393
* 1 6362
* 5 6362
+ 6395 6396
* 5 6366
* 17 6366
+ 6398 6399
= 6400 1
+ 6370 6396
+ 6373 6399
= 6403 6389
= 6399 1
* 5 51
* 5 6361
+ 6406 6407
* 17 51
* 17 6365
+ 6409 6410
= 6411 1
+ 5 6407
+ 17 6410
= 6414 25
+ 6253 1
* 17 6416
+ 6256 70
= 6417 6418
* 112 8
+ 148 238
= 6420 6421
all 6422
spec 74 5 1136
spec 6423 6234 6424
spec 6419 364 6425
refl 6413
law 6427
subst 6415 6407 6247 6426 6428
+ 1 6410
= 6411 6430
spec 53 5 1136
refl 6408
law 6433
subst 6431 6406 5 6432 6434
subst 6412 6413 6248 6429 6435
* 17 216
+ 6409 70
= 6437 6438
spec 6423 51 6424
spec 6439 6361 6440
subst 6405 6408 6248 6436 6441
refl 6402
law 6443
subst 6404 6396 6248 6442 6444
+ 1 6399
= 6400 6446
= 6398 1
* 1 6361
+ 52 6449
* 5 6365
+ 6406 6451
= 6452 1
+ 1 6449
+ 5 6451
= 6455 8
* 5 6416
+ 6254 59
= 6457 6458
spec 74 1 1136
spec 73 6234 6460
spec 6459 364 6461
refl 6454
law 6463
subst 6456 6449 6369 6462 6464
+ 1 6451
= 6452 6466
spec 53 1 1136
refl 6450
law 6469
subst 6467 52 1 6468 6470
subst 6453 6454 6370 6465 6471
* 5 216
+ 6406 59
= 6473 6474
spec 73 51 6460
spec 6475 6361 6476
subst 6448 6450 6370 6472 6477
refl 6397
law 6479
subst 6447 6395 6370 6478 6480
subst 6401 6402 6371 6445 6481
* 6364 1
+ 59 70
= 6483 6484
spec 80 1 1136
spec 79 5 6486
spec 6485 6362 6487
subst 6368 6397 6371 6482 6488
subst 6368 6371 6251 6394 6489
* 13 2251
* 6364 2450
= 6492 6483
= 2450 1
+ 6361 51
+ 6365 51
= 6496 1
+ 51 364
+ 6234 6498
+ 6253 216
+ 51 6416
= 6500 6501
+ 6294 8
+ 6294 1
+ 5 6504
= 6503 6505
all 6506
spec 34 6234 1136
spec 6507 51 6508
spec 6502 364 6509
+ 364 51
+ 6234 6511
+ 512 51
+ 6253 6513
= 6514 6416
+ 1 512
= 3720 6516
spec 15 364 1136
spec 6517 51 6518
refl 6512
law 6520
subst 6515 6511 6498 6519 6521
+ 6365 1
+ 6253 3720
= 6523 6524
+ 6294 5
+ 6526 1
= 6527 6503
all 6528
spec 23 6234 1136
spec 6529 364 6530
spec 6525 51 6531
subst 6497 6512 6499 6522 6532
subst 6497 6499 6362 6510 6533
s 6361
= 1 6496
+ 6361 0
s 6537
+ 6365 0
s 6539
= 6540 193
add0 6361
law 6542
refl 6538
law 6544
subst 6541 6537 6361 6543 6545
addS 6361 0
law 6547
subst 6497 6538 6535 6546 6548
refl 6495
law 6550
subst 6536 6495 6535 6549 6551
= 2450 193
= 2449 1
+ 51 127
* 6555 364
* 6498 512
= 6557 1
+ 364 6234
spec 6517 6234 6518
+ 5879 6234
* 51 512
+ 6562 6253
+ 1 6253
= 6563 6564
spec 56 364 1136
refl 6561
law 6567
subst 6565 5879 364 6566 6568
* 6498 1
* 364 1
+ 55 6571
= 6570 6572
+ 51 5
* 6574 1
+ 55 59
= 6575 6576
all 6577
spec 80 51 1136
spec 6578 127 6579
spec 6573 364 6580
subst 6558 6561 6559 6569 6581
subst 6558 6559 6361 6560 6582
* 1 512
= 2449 6584
= 563 1
+ 127 51
= 3708 5156
spec 15 127 1136
spec 6588 51 6589
= 1 6511
= 6511 1
+ 127 0
s 6593
+ 364 0
s 6595
= 6596 193
add0 127
law 6598
refl 6594
law 6600
subst 6597 6593 127 6599 6601
addS 127 0
law 6603
subst 6592 6594 561 6602 6604
refl 6587
law 6606
subst 6591 6587 561 6605 6607
subst 6586 6587 6555 6590 6608
refl 2250
law 6610
subst 6585 561 6555 6609 6611
subst 6554 6556 6361 6583 6612
refl 2251
law 6614
subst 6553 2250 6361 6613 6615
subst 6494 6535 6495 6552 6616
subst 6494 6495 6362 6534 6617
refl 6491
law 6619
subst 6493 2251 6362 6618 6620
= 6211 2455
spec 5728 1 5729
refl 6207
law 6624
subst 6622 8 13 6623 6625
subst 6360 6491 6363 6621 6626
subst 6360 6363 6251 6490 6627
refl 6208
law 6629
subst 6359 6207 6251 6628 6630
subst 6246 6252 6244 6358 6631
subst 6245 6208 6244 6632 6630
+ 6241 6370
+ 6257 127
+ 6256 6635
+ 17 6636
+ 6637 6373
= 6638 1
+ 6236 6240
+ 6235 6640
+ 1 6641
+ 5 6642
+ 6255 6636
+ 6254 6644
+ 5 6645
+ 17 6646
= 6647 1
+ 5 6641
+ 1 6649
+ 17 6645
+ 5 6651
= 6652 8
= 6651 1
+ 5 6640
+ 6235 6655
+ 17 6644
+ 6254 6657
= 6658 6275
+ 17 6282
+ 6255 25
= 6660 6661
+ 5 113
= 6310 6663
all 6664
spec 34 5 1136
spec 6665 6236 6666
spec 6662 6240 6667
refl 6656
law 6669
subst 6659 6655 6242 6668 6670
+ 17 6275
+ 6254 25
= 6672 6673
spec 6665 6235 6666
spec 6674 6640 6675
subst 6654 6656 6243 6671 6676
refl 6650
law 6678
subst 6653 6649 6243 6677 6679
spec 6665 1 6666
spec 32 6641 6681
subst 6648 6650 6244 6680 6682
+ 6240 6370
+ 5 6684
+ 6636 6373
+ 17 6686
= 6687 25
= 6686 1
+ 6236 6239
+ 6235 6690
+ 1 6691
+ 6237 6692
+ 6255 6635
+ 6254 6694
+ 5 6695
+ 6256 6696
= 6697 1
+ 6237 6691
+ 1 6699
+ 6256 6695
+ 5 6701
= 6702 8
= 6701 1
+ 6237 6690
+ 6235 6705
+ 6256 6694
+ 6254 6707
= 6708 6275
+ 6256 6282
+ 6256 1
+ 6255 6711
= 6710 6712
+ 6295 1
+ 5 6714
= 6298 6715
all 6716
spec 34 6237 1136
spec 6717 6236 6718
spec 6713 6239 6719
refl 6706
law 6721
subst 6709 6705 6640 6720 6722
+ 6256 6275
+ 6254 6711
= 6724 6725
spec 6717 6235 6718
spec 6726 6690 6727
subst 6704 6706 6641 6723 6728
refl 6700
law 6730
subst 6703 6699 6641 6729 6731
+ 6256 8
+ 5 6711
= 6733 6734
spec 6717 1 6718
spec 6735 6691 6736
subst 6698 6700 6642 6732 6737
+ 6239 6370
+ 6237 6739
+ 6635 6373
+ 6256 6741
= 6742 6711
= 6741 1
+ 6236 112
+ 6235 6745
+ 1 6746
+ 6238 6747
+ 6255 127
+ 6254 6749
+ 5 6750
+ 6257 6751
= 6752 1
+ 6238 6746
+ 1 6754
+ 6257 6750
+ 5 6756
= 6757 8
= 6756 1
+ 6238 6745
+ 6235 6760
+ 6257 6749
+ 6254 6762
= 6763 6275
+ 6257 6282
+ 6255 6291
= 6765 6766
* 112 519
+ 6768 8
+ 6768 1
+ 5 6770
= 6769 6771
all 6772
spec 34 6238 1136
spec 6773 6236 6774
spec 6767 112 6775
refl 6761
law 6777
subst 6764 6760 6690 6776 6778
+ 6257 6275
+ 6254 6291
= 6780 6781
spec 6773 6235 6774
spec 6782 6745 6783
subst 6759 6761 6691 6779 6784
refl 6755
law 6786
subst 6758 6754 6691 6785 6787
+ 6257 8
+ 5 6291
= 6789 6790
spec 6773 1 6774
spec 6791 6746 6792
subst 6753 6755 6692 6788 6793
+ 112 6370
+ 6238 6795
+ 127 6373
+ 6257 6797
= 6798 6291
= 6797 1
+ 112 6369
+ 1 6801
+ 127 6372
+ 5 6803
= 6804 8
= 6803 1
+ 112 6236
+ 6235 6807
+ 127 6255
+ 6254 6809
= 6810 6275
= 128 5152
spec 15 112 1136
spec 6812 6236 6813
refl 6808
law 6815
subst 6811 6807 6745 6814 6816
+ 127 6275
+ 6254 128
= 6818 6819
+ 364 8
+ 5 3708
= 6821 6822
all 6823
spec 34 112 1136
spec 6824 6235 6825
spec 6820 6236 6826
subst 6806 6808 6746 6817 6827
refl 6802
law 6829
subst 6805 6801 6746 6828 6830
+ 127 8
+ 5 128
= 6832 6833
spec 6824 1 6825
spec 6834 6369 6835
subst 6800 6802 6747 6831 6836
refl 6796
law 6838
subst 6799 6795 6747 6837 6839
+ 6635 1
+ 6257 128
= 6841 6842
+ 6768 5
+ 6844 1
= 6845 6769
all 6846
spec 23 6238 1136
spec 6847 112 6848
spec 6843 6370 6849
subst 6744 6796 6748 6840 6850
subst 6744 6748 6692 6794 6851
refl 6740
law 6853
subst 6743 6739 6692 6852 6854
+ 6636 1
+ 6256 6841
= 6856 6857
spec 6300 6239 6301
spec 6858 6370 6859
subst 6689 6740 6693 6855 6860
subst 6689 6693 6642 6738 6861
refl 6685
law 6863
subst 6688 6684 6642 6862 6864
+ 6637 1
+ 17 6856
= 6866 6867
spec 6312 6240 6313
spec 6868 6370 6869
subst 6639 6685 6643 6865 6870
subst 6639 6643 6244 6683 6871
+ 6241 4989
+ 6637 6224
= 6874 6866
= 6224 1
* 6362 1
* 6366 5
= 6878 1
* 6361 1
+ 55 6880
* 6365 5
+ 717 6882
= 6883 1
+ 1 6880
+ 5 6882
= 6886 8
= 6882 1
* 6234 1
+ 6889 6571
* 6253 5
* 512 5
+ 6891 6892
= 6893 1
+ 6235 6571
+ 6254 6892
= 6896 6275
* 512 1
= 6898 6584
spec 66 364 1136
spec 6899 1 6900
refl 6895
law 6902
subst 6897 6571 6236 6901 6903
+ 1 6892
= 6893 6905
= 6891 1
* 127 6236
* 364 6255
= 6909 1
* 1 127
* 6911 364
* 6238 1
* 5 6571
= 6913 6914
spec 86 1 1136
spec 85 127 6916
spec 6915 364 6917
* 127 1
* 6919 364
* 364 5
* 6921 512
= 6922 6584
= 6571 6236
spec 66 127 1136
spec 6924 1 6925
refl 6920
law 6927
subst 6923 6919 6911 6926 6928
= 1 6922
* 6921 1
* 364 59
= 6931 6932
* 6892 1
* 512 59
= 6934 6935
all 6936
spec 86 127 1136
spec 6937 1 6938
spec 6933 364 6939
subst 6930 6920 6908 6940 6928
subst 6910 6920 6912 6929 6941
subst 6910 6912 6235 6918 6942
* 127 6571
* 364 6892
= 6945 6571
refl 6944
law 6947
subst 6946 6571 6236 6901 6948
* 6253 1
* 364 6898
= 6950 6951
spec 6937 364 6938
spec 6952 1 6953
subst 6907 6944 6908 6949 6954
subst 6907 6908 6235 6943 6955
refl 6890
law 6957
subst 6906 6889 6235 6956 6958
subst 6894 6895 6369 6904 6959
* 6365 1
+ 6950 6898
= 6961 6962
* 6526 1
* 6294 1
+ 6965 59
= 6964 6966
all 6967
spec 80 6234 1136
spec 6968 364 6969
spec 6963 1 6970
subst 6888 6890 6369 6960 6971
refl 6885
law 6973
subst 6887 6880 6369 6972 6974
+ 1 6882
= 6883 6976
spec 56 1 1136
refl 6881
law 6979
subst 6977 55 1 6978 6980
subst 6884 6885 6370 6975 6981
* 6366 1
+ 55 6961
= 6983 6984
spec 6578 6361 6579
spec 6985 1 6986
subst 6879 6881 6370 6982 6987
= 6224 64
subst 6989 2251 6362 6618 6227
subst 6876 6877 6370 6988 6990
refl 6873
law 6992
subst 6875 4989 6370 6991 6993
+ 1 6224
= 6232 6995
= 6220 1
= 6220 5152
= 6219 1
= 6219 70
refl 6214
law 7001
subst 7000 2251 6362 6618 7002
subst 6999 6396 6248 6442 7003
refl 6215
law 7005
subst 6998 6214 6248 7004 7006
subst 6997 6278 6241 6316 7007
+ 6215 4989
refl 7009
law 7010
subst 6996 6215 6241 7008 7011
subst 6233 6873 6634 6994 7012
subst 6233 6634 6244 6872 7013
subst 6233 6244 6208 6633 7014
subst 6222 4989 17 6231 7015
subst 6213 6215 512 6218 7016
mp 6209 6210 7017
intro 7018
mp 6206 1136 7019
intro 7020
gen 7021
mp 6200 1136 7022
intro 7023
dne 7024
mp 6197 1136 7025
intro 7026
gen 7027
mp 465 6192 7028
intro 7029
dne 7030
mp 479 6186 7031
intro 7032
intro 7033
intro 7034
gen 7035
gen 7036
gen 7037
gen 7038
gen 7039
mp 489 6179 7040
intro 7041
* 127 112
+ 7043 17
* 666 7044
+ 112 7045
= 7046 1
* 5 112
* 1 7048
* 17 112
* 1 7050
* 112 112
* 17 7052
* 1 7053
+ 17 7050
+ 5 7055
+ 7054 7056
+ 7051 7057
+ 7049 7058
+ 64 7059
* 5 7044
+ 7061 112
* 7062 561
+ 7063 17
= 1 7064
= 7064 1
+ 7054 7055
+ 7051 7067
+ 7049 7068
+ 64 7069
+ 7070 5
* 5 17
* 17 127
* 5 7073
* 112 127
* 5 7075
* 127 127
* 112 7077
* 5 7078
+ 112 7075
+ 7079 7080
+ 7076 7081
+ 7074 7082
+ 7072 7083
+ 7084 17
= 7085 1
+ 7069 5
+ 64 7087
+ 7083 17
+ 7072 7089
+ 7072 1
= 7090 7091
= 7089 1
+ 7068 5
+ 7049 7094
+ 7082 17
+ 7074 7096
+ 7074 1
= 7097 7098
= 7096 1
+ 7067 5
+ 7051 7101
+ 7081 17
+ 7076 7103
+ 7076 1
= 7104 7105
= 7103 1
+ 7055 5
+ 7054 7108
+ 7080 17
+ 7079 7110
+ 7079 1
= 7111 7112
= 7110 1
+ 5 7050
+ 17 7115
+ 112 25
+ 17 113
= 7117 7118
all 6834
spec 34 17 1136
spec 7120 5 7121
spec 7119 7050 7122
+ 7050 5
+ 17 7124
+ 7075 17
+ 112 7126
= 7127 113
+ 7075 1
+ 1 7075
= 7129 7130
spec 15 7050 1136
spec 7131 5 7132
refl 7125
law 7134
subst 7128 7124 7115 7133 7135
+ 7080 1
+ 112 7129
= 7137 7138
+ 3813 1
= 7140 6832
all 7141
spec 23 17 1136
spec 7142 7050 7143
spec 7139 5 7144
subst 7114 7125 7116 7136 7145
subst 7114 7116 7056 7123 7146
refl 7109
law 7148
subst 7113 7108 7056 7147 7149
+ 7081 1
+ 7079 7137
= 7151 7152
* 364 364
* 127 7154
* 17 7155
+ 7156 5
+ 7157 1
+ 7156 8
= 7158 7159
all 7160
spec 23 7054 1136
spec 7161 7055 7162
spec 7153 5 7163
subst 7107 7109 7057 7150 7164
refl 7102
law 7166
subst 7106 7101 7057 7165 7167
+ 7082 1
+ 7076 7151
= 7169 7170
* 17 6234
+ 7172 5
+ 7173 1
+ 7172 8
= 7174 7175
all 7176
spec 23 7051 1136
spec 7177 7067 7178
spec 7171 5 7179
subst 7100 7102 7058 7168 7180
refl 7095
law 7182
subst 7099 7094 7058 7181 7183
+ 7083 1
+ 7074 7169
= 7185 7186
* 112 364
* 17 7188
+ 7189 5
+ 7190 1
+ 7189 8
= 7191 7192
all 7193
spec 23 7049 1136
spec 7194 7068 7195
spec 7187 5 7196
subst 7093 7095 7059 7184 7197
refl 7088
law 7199
subst 7092 7087 7059 7198 7200
+ 7084 1
+ 7072 7185
= 7202 7203
+ 7124 1
+ 7050 8
= 7205 7206
all 7207
spec 23 64 1136
spec 7208 7069 7209
spec 7204 5 7210
subst 7086 7088 7060 7201 7211
= 7064 42
= 7063 1
+ 7051 17
+ 64 7215
+ 51 112
* 7216 7217
+ 7076 112
+ 7072 7219
* 7220 6555
= 7221 1
+ 64 7049
+ 7223 7068
+ 7072 7074
+ 7225 1
+ 7072 7098
= 7226 7227
spec 7208 7049 7209
spec 7228 7068 7229
* 64 7217
* 7215 7217
+ 7231 7232
* 7072 6555
* 7219 6555
+ 7234 7235
= 7236 1
+ 7223 7232
+ 7225 7235
= 7239 7226
= 7235 1
+ 7051 7054
+ 7242 7055
+ 7076 7079
+ 7244 1
+ 7076 7112
= 7245 7246
spec 7177 7054 7178
spec 7247 7055 7248
* 7051 7217
* 17 7217
+ 7250 7251
* 7076 6555
* 112 6555
+ 7253 7254
= 7255 1
+ 7242 7251
+ 7244 7254
= 7258 7245
= 7254 1
+ 6409 7050
* 112 51
+ 7262 7075
= 7263 7130
spec 53 17 1136
refl 7261
law 7266
subst 7264 6409 17 7265 7267
* 112 216
+ 7262 238
= 7269 7270
* 127 8
* 127 5
+ 7273 6919
= 7272 7274
all 7275
spec 74 17 1136
spec 7276 51 7277
spec 7271 112 7278
subst 7260 7261 7055 7268 7279
refl 7257
law 7281
subst 7259 7251 7055 7280 7282
+ 1 7254
= 7255 7284
= 7253 1
* 7051 51
* 7051 112
+ 7287 7288
* 7076 51
* 7076 127
+ 7290 7291
= 7292 1
+ 7051 7288
+ 7076 7291
= 7295 7105
= 7291 1
* 7050 112
* 1 7298
* 7075 127
* 5 7300
= 7301 59
* 7075 1
* 112 6919
= 7303 7304
* 7273 1
* 127 59
= 7306 7307
all 7308
spec 86 17 1136
spec 7309 112 7310
spec 7305 112 7311
refl 7299
law 7313
subst 7302 7298 7053 7312 7314
* 7076 1
* 5 7303
= 7316 7317
spec 85 7050 6916
spec 7318 112 7319
subst 7297 7299 7054 7315 7320
refl 7294
law 7322
subst 7296 7288 7054 7321 7323
+ 1 7291
= 7292 7325
spec 53 7051 1136
refl 7289
law 7328
subst 7326 7287 7051 7327 7329
subst 7293 7294 7242 7324 7330
* 7076 216
+ 7290 7316
= 7332 7333
* 7172 8
* 7172 5
* 7172 1
+ 7336 7337
= 7335 7338
all 7339
spec 74 7051 1136
spec 7340 51 7341
spec 7334 112 7342
subst 7286 7289 7242 7331 7343
refl 7252
law 7345
subst 7285 7250 7242 7344 7346
subst 7256 7257 7243 7283 7347
* 7219 1
+ 7316 238
= 7349 7350
* 7173 1
+ 7337 59
= 7352 7353
all 7354
spec 80 7051 1136
spec 7355 17 7356
spec 7351 7217 7357
subst 7241 7252 7243 7348 7358
subst 7241 7243 7068 7249 7359
refl 7238
law 7361
subst 7240 7232 7068 7360 7362
+ 1 7235
= 7236 7364
= 7234 1
* 64 51
* 64 112
+ 7367 7368
* 7072 51
* 7072 127
+ 7370 7371
= 7372 1
+ 64 7368
+ 7072 7371
= 7375 7091
* 7072 1
* 5 70
= 7377 7378
spec 85 5 6916
spec 7379 112 7380
refl 7374
law 7382
subst 7376 7368 7049 7381 7383
+ 1 7371
= 7372 7385
spec 53 64 1136
refl 7369
law 7388
subst 7386 7367 64 7387 7389
subst 7373 7374 7223 7384 7390
* 7072 216
+ 7370 7377
= 7392 7393
* 7050 8
* 7050 5
* 7050 1
+ 7396 7397
= 7395 7398
all 7399
spec 74 64 1136
spec 7400 51 7401
spec 7394 112 7402
subst 7366 7369 7223 7391 7403
refl 7233
law 7405
subst 7365 7231 7223 7404 7406
subst 7237 7238 7224 7363 7407
* 7220 1
+ 7377 7349
= 7409 7410
* 7124 1
+ 7397 59
= 7412 7413
all 7414
spec 80 64 1136
spec 7415 7215 7416
spec 7411 7217 7417
subst 7222 7233 7224 7408 7418
subst 7222 7224 7070 7230 7419
* 7216 283
* 7220 561
= 7422 7409
= 561 1
+ 112 51
spec 6812 51 6813
= 1 6587
= 6587 1
+ 112 0
s 7429
= 6594 193
add0 112
law 7432
refl 7430
law 7434
subst 7431 7429 112 7433 7435
addS 112 0
law 7437
subst 7428 7430 283 7436 7438
refl 7425
law 7440
subst 7427 7425 283 7439 7441
subst 7424 7425 7217 7426 7442
refl 7421
law 7444
subst 7423 283 7217 7443 7445
* 1 561
= 7063 7447
= 7062 1
+ 64 7051
+ 7450 17
+ 7072 7076
+ 7452 1
+ 7072 7105
= 7453 7454
spec 7208 7051 7209
spec 7455 17 7456
= 7062 4011
= 7061 1
* 1 7115
* 5 25
+ 7072 59
= 7461 7462
spec 73 5 6460
spec 7463 7050 7464
= 7061 59
= 7044 1
= 7044 42
= 6919 6911
spec 66 112 1136
spec 7469 17 7470
refl 445
law 7472
subst 7468 348 7050 7471 7473
subst 7467 7124 7115 7133 7474
refl 448
law 7476
subst 7466 445 7115 7475 7477
subst 7459 7460 7450 7465 7478
refl 449
law 7480
subst 7458 448 7450 7479 7481
subst 7449 7451 7216 7457 7482
refl 450
law 7484
subst 7448 449 7216 7483 7485
subst 7214 7421 7218 7446 7486
subst 7214 7218 7070 7420 7487
refl 451
law 7489
subst 7213 450 7070 7488 7490
subst 7066 7071 7060 7212 7491
subst 7065 451 7060 7492 7490
+ 7054 7115
+ 7051 7494
+ 7049 7495
+ 64 7496
+ 17 7497
+ 17 7075
+ 7079 7499
+ 7076 7500
+ 7074 7501
+ 7072 7502
+ 112 7503
= 7504 1
+ 17 7496
+ 64 7506
+ 112 7502
+ 7072 7508
= 7509 7091
= 7508 1
+ 17 7495
+ 7049 7512
+ 112 7501
+ 7074 7514
= 7515 7098
= 7514 1
+ 17 7494
+ 7051 7518
+ 112 7500
+ 7076 7520
= 7521 7105
= 7520 1
+ 7054 7116
+ 112 7499
+ 7079 7525
= 7526 7112
refl 7524
law 7528
subst 7527 7116 7056 7123 7529
+ 112 7112
+ 7079 113
= 7531 7532
spec 7120 7054 7121
spec 7533 7115 7534
subst 7523 7524 7057 7530 7535
refl 7519
law 7537
subst 7522 7518 7057 7536 7538
+ 112 7105
+ 7076 113
= 7540 7541
spec 7120 7051 7121
spec 7542 7494 7543
subst 7517 7519 7058 7539 7544
refl 7513
law 7546
subst 7516 7512 7058 7545 7547
+ 112 7098
+ 7074 113
= 7549 7550
spec 7120 7049 7121
spec 7551 7495 7552
subst 7511 7513 7059 7548 7553
refl 7507
law 7555
subst 7510 7506 7059 7554 7556
+ 112 7091
+ 7072 113
= 7558 7559
spec 7120 64 7121
spec 7560 7496 7561
subst 7505 7507 7060 7557 7562
= 7046 113
= 7045 1
* 1 112
+ 1 7566
+ 51 7567
* 7568 7115
* 5 127
+ 5 7570
+ 51 7571
* 7572 7499
= 7573 1
+ 7049 7242
+ 64 7575
+ 7115 7576
+ 7074 7244
+ 7072 7578
+ 7499 7579
= 7580 1
+ 7054 7050
+ 7051 7582
+ 7049 7583
+ 64 7584
+ 5 7585
+ 7079 7075
+ 7076 7587
+ 7074 7588
+ 7072 7589
+ 17 7590
= 7591 1
+ 5 7584
+ 64 7593
+ 17 7589
+ 7072 7595
= 7596 7091
= 7595 1
+ 5 7583
+ 7049 7599
+ 17 7588
+ 7074 7601
= 7602 7098
= 7601 1
+ 5 7582
+ 7051 7605
+ 17 7587
+ 7076 7607
= 7608 7105
+ 17 7112
+ 7079 25
= 7610 7611
spec 6665 7054 6666
spec 7612 7050 7613
refl 7606
law 7615
subst 7609 7605 7494 7614 7616
+ 17 7105
+ 7076 25
= 7618 7619
spec 6665 7051 6666
spec 7620 7582 7621
subst 7604 7606 7495 7617 7622
refl 7600
law 7624
subst 7603 7599 7495 7623 7625
+ 17 7098
+ 7074 25
= 7627 7628
spec 6665 7049 6666
spec 7629 7583 7630
subst 7598 7600 7496 7626 7631
refl 7594
law 7633
subst 7597 7593 7496 7632 7634
+ 17 7091
+ 7072 25
= 7636 7637
spec 6665 64 6666
spec 7638 7584 7639
subst 7592 7594 7497 7635 7640
+ 7050 7576
+ 5 7642
+ 7075 7579
+ 17 7644
= 7645 25
= 7644 1
+ 7050 7575
+ 64 7648
+ 7075 7578
+ 7072 7650
= 7651 7091
= 7650 1
+ 7050 7242
+ 7049 7654
+ 7075 7244
+ 7074 7656
= 7657 7098
= 7656 1
+ 7050 7054
+ 7051 7660
+ 7075 7079
+ 7076 7662
= 7663 7105
spec 7131 7054 7132
refl 7661
law 7666
subst 7664 7660 7582 7665 7667
+ 7075 7105
+ 7076 7129
= 7669 7670
+ 6234 8
+ 6234 1
+ 5 7673
= 7672 7674
all 7675
spec 34 7050 1136
spec 7676 7051 7677
spec 7671 7054 7678
subst 7659 7661 7583 7668 7679
refl 7655
law 7681
subst 7658 7654 7583 7680 7682
+ 7075 7098
+ 7074 7129
= 7684 7685
spec 7676 7049 7677
spec 7686 7242 7687
subst 7653 7655 7584 7683 7688
refl 7649
law 7690
subst 7652 7648 7584 7689 7691
+ 7075 7091
+ 7072 7129
= 7693 7694
spec 7676 64 7677
spec 7695 7575 7696
subst 7647 7649 7585 7692 7697
refl 7643
law 7699
subst 7646 7642 7585 7698 7700
+ 7499 1
+ 17 7129
= 7702 7703
spec 6312 7050 6313
spec 7704 7576 7705
subst 7581 7643 7586 7701 7706
subst 7581 7586 7497 7641 7707
* 51 7115
* 7567 7115
+ 7709 7710
* 51 7499
* 7571 7499
+ 7712 7713
= 7714 1
+ 7115 7710
+ 7499 7713
= 7717 7702
= 7713 1
+ 7049 7054
+ 7450 7720
+ 7074 7079
+ 7452 7722
= 7723 1
+ 7051 7720
+ 64 7725
+ 7076 7722
+ 7072 7727
= 7728 7091
+ 7076 7098
+ 7074 7105
= 7730 7731
+ 7172 1
+ 5 7733
= 7175 7734
all 7735
spec 34 7051 1136
spec 7736 7049 7737
spec 7732 7054 7738
refl 7726
law 7740
subst 7729 7725 7575 7739 7741
spec 7455 7720 7456
subst 7724 7726 7576 7742 7743
* 7566 7115
+ 7460 7745
* 5 7499
* 7570 7499
+ 7747 7748
= 7749 1
+ 7450 7745
+ 7452 7748
= 7752 7453
= 7748 1
* 7566 5
* 7566 7050
+ 7755 7756
* 7570 17
* 7570 7075
+ 7758 7759
= 7760 1
+ 7049 7756
+ 7074 7759
= 7763 7098
= 7759 1
* 112 7050
* 1 7766
* 127 7075
* 5 7768
= 7769 59
= 7768 1
* 348 112
* 7043 127
= 7773 6911
refl 7772
law 7775
subst 7774 348 7050 7471 7776
= 1 7773
* 7043 1
* 127 238
= 7779 7780
all 6933
spec 86 112 1136
spec 7782 17 7783
spec 7781 112 7784
subst 7778 7772 7766 7785 7776
subst 7771 7772 7298 7777 7786
subst 7771 7298 7053 7312 7787
refl 7767
law 7789
subst 7770 7766 7053 7788 7790
* 7570 1
* 5 6919
= 7792 7793
spec 85 112 6916
spec 7794 7050 7795
subst 7765 7767 7054 7791 7796
refl 7762
law 7798
subst 7764 7756 7054 7797 7799
+ 1 7759
= 7760 7801
= 7758 1
* 1 148
* 5 146
= 7805 59
spec 7469 5 7470
refl 7804
law 7808
subst 7806 148 7048 7807 7809
spec 7794 5 7795
subst 7803 7804 7049 7810 7811
refl 7757
law 7813
subst 7802 7755 7049 7812 7814
subst 7761 7762 7720 7800 7815
* 7570 25
+ 7758 7792
= 7817 7818
* 17 364
* 7820 8
* 7820 5
* 7820 1
+ 7822 7823
= 7821 7824
all 7825
spec 74 7566 1136
spec 7826 5 7827
spec 7819 7050 7828
subst 7754 7757 7720 7816 7829
refl 7751
law 7831
subst 7753 7745 7720 7830 7832
+ 1 7748
= 7749 7834
refl 7746
law 7836
subst 7835 7460 7450 7465 7837
subst 7750 7751 7721 7833 7838
* 7571 1
+ 59 7792
= 7840 7841
spec 79 7566 6486
spec 7842 7115 7843
subst 7719 7746 7721 7839 7844
subst 7719 7721 7576 7744 7845
refl 7716
law 7847
subst 7718 7710 7576 7846 7848
+ 1 7713
= 7714 7850
= 7712 1
* 51 7050
+ 717 7853
* 51 7075
+ 2130 7855
= 7856 1
+ 5 7853
+ 17 7855
= 7859 25
spec 56 7050 1136
refl 7858
law 7862
subst 7860 7853 7050 7861 7863
+ 1 7855
= 7856 7865
spec 56 5 1136
refl 7854
law 7868
subst 7866 717 5 7867 7869
subst 7857 7858 7115 7864 7870
* 51 25
+ 2130 55
= 7872 7873
* 51 8
+ 717 55
= 7875 7876
all 7877
spec 74 51 1136
spec 7878 5 7879
spec 7874 7050 7880
subst 7852 7854 7115 7871 7881
refl 7711
law 7883
subst 7851 7709 7115 7882 7884
subst 7715 7716 7577 7849 7885
* 7572 1
+ 55 7840
= 7887 7888
spec 6578 7567 6579
spec 7889 7115 7890
subst 7574 7711 7577 7886 7891
subst 7574 7577 7497 7708 7892
* 7568 445
* 7572 7044
= 7895 7887
refl 7894
law 7897
subst 7896 445 7115 7475 7898
* 1 7044
= 7045 7900
= 666 1
+ 7567 51
+ 7571 51
= 7904 1
+ 51 7566
+ 1 7906
+ 5 216
+ 51 8
= 7908 7909
spec 34 1 1136
spec 33 51 7911
spec 7910 7566 7912
+ 7566 51
+ 1 7914
+ 7570 51
+ 5 7916
= 7917 8
+ 7570 1
+ 1 7570
= 7919 7920
spec 15 7566 1136
spec 7921 51 7922
refl 7915
law 7924
subst 7918 7914 7906 7923 7925
+ 7571 1
+ 5 7919
= 7927 7928
spec 22 7566 6355
spec 7929 51 7930
subst 7905 7915 7907 7926 7931
subst 7905 7907 7568 7913 7932
s 7567
= 1 7904
+ 7567 0
s 7936
+ 7571 0
s 7938
= 7939 193
add0 7567
law 7941
refl 7937
law 7943
subst 7940 7936 7567 7942 7944
addS 7567 0
law 7946
subst 7905 7937 7934 7945 7947
refl 7903
law 7949
subst 7935 7903 7934 7948 7950
= 666 193
= 568 1
* 7217 1
* 6555 5
= 7955 1
+ 55 238
+ 717 7273
= 7958 1
+ 1 238
+ 5 7273
= 7961 8
spec 7469 1 7470
refl 7960
law 7964
subst 7962 238 7566 7963 7965
+ 1 7273
= 7958 7967
refl 7957
law 7969
subst 7968 55 1 6978 7970
subst 7959 7960 7567 7966 7971
* 6555 1
+ 55 6919
= 7973 7974
spec 6578 112 6579
spec 7975 1 7976
subst 7956 7957 7567 7972 7977
= 568 64
refl 288
law 7980
subst 7979 283 7217 7443 7981
subst 7953 7954 7567 7978 7982
refl 444
law 7984
subst 7952 288 7567 7983 7985
subst 7902 7934 7903 7951 7986
subst 7902 7903 7568 7933 7987
refl 446
law 7989
subst 7901 444 7568 7988 7990
subst 7565 7894 7569 7899 7991
subst 7565 7569 7497 7893 7992
refl 447
law 7994
subst 7564 446 7497 7993 7995
subst 7047 7498 7060 7563 7996
subst 7047 7060 451 7493 7997
gen 7998
gen 7999
gen 8000
gen 8001
mp 456 7042 8002
intro 8003
imp 423 5755
all 8005
imp 8006 89
all 8007
imp 8008 89
imp 204 8009
all 8010
spec 8010 1 1136
spec 92 1 1136
mp 92 8012 8013
intro 8014
imp 287 5755
all 8016
imp 8017 89
all 8018
imp 8019 89
imp 379 8020
imp 8010 8021
all 8022
= 7 0
imp 8024 89
all 8025
imp 8026 89
imp 8027 434
all 8028
imp 8029 89
all 8030
imp 8031 89
imp 97 8032
ind 8010
* 6 112
s 8035
* 8036 1
* 303 0
s 8038
= 8037 8039
imp 8040 89
all 8041
imp 8042 89
imp 8027 8043
all 8044
spec 8030 0 1136
spec 181 1 1136
imp 97 186
imp 4266 8048
= 665 17
imp 8050 89
all 8051
imp 8052 89
imp 108 4299
imp 8053 8054
all 8055
spec 125 193 1136
spec 8056 0 8057
spec 8049 1 8058
mp 8027 8059 1136
spec 97 1 1136
mp 97 8060 8061
mp 180 8047 8062
intro 8063
dne 8064
intro 8065
gen 8066
mp 8045 8046 8067
intro 8068
intro 8069
mp 8033 8034 8070
spec 4952 5 4953
mp 102 8072 4955
mp 379 8073 1136
mp 204 1136 8074
= 7 561
imp 8076 89
all 8077
imp 8078 89
* 2450 17
s 8080
= 5765 8081
imp 8082 89
all 8083
imp 8084 89
imp 8079 8085
all 8086
imp 8087 89
all 8088
imp 8089 89
* 384 5
= 8091 5976
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
= 169 112
imp 8098 89
all 8099
imp 8100 89
= 113 112
imp 8102 89
all 8103
imp 8104 89
* 514 5
= 8106 5987
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 886 8113
imp 5915 8114
imp 4401 8115
imp 4394 8116
imp 3895 4443
imp 229 8118
all 8119
* 685 5
s 6012
= 8121 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 379 8129
imp 4524 8130
imp 8120 8131
imp 4439 8132
all 8133
= 216 519
imp 8135 89
all 8136
imp 8137 89
= 59 690
imp 8139 89
all 8140
imp 8141 89
imp 363 8142
imp 229 8143
all 8144
* 2715 5
* 4597 1
s 8147
= 8146 8148
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 379 8155
imp 375 8156
imp 8145 8157
imp 8138 8158
all 8159
all 8160
spec 400 112 1136
spec 8161 17 8162
spec 8134 17 8163
spec 8117 5 8164
mp 359 8165 1136
mp 371 8166 1136
spec 92 17 1136
mp 8105 8167 8168
mp 8101 8169 1136
= 7 563
imp 8171 89
all 8172
imp 8173 89
* 6119 17
s 8175
= 6147 8176
imp 8177 89
all 8178
imp 8179 89
imp 8174 8180
all 8181
imp 8182 89
all 8183
imp 8184 89
= 7 810
imp 8186 89
all 8187
imp 8188 89
* 4698 1
* 4732 17
s 8191
= 8190 8192
imp 8193 89
all 8194
imp 8195 89
imp 8189 8196
all 8197
imp 8198 89
all 8199
imp 8200 89
* 127 8176
+ 8202 17
* 6119 8203
s 8204
= 6147 8205
imp 8206 89
all 8207
imp 8208 89
imp 8174 8209
all 8210
* 17 5976
+ 8212 1
spec 8199 8213 1136
* 2715 1
= 8215 5
imp 8216 89
all 8217
imp 8218 89
s 6224
* 5813 8220
* 112 8220
+ 8222 5
* 2450 8223
s 8224
= 1 8205
* 6119 1
s 8227
* 127 8228
+ 8229 1
* 6119 8230
s 8231
* 6121 8228
= 8232 8233
* 4732 1
s 8235
* 5 8236
+ 8237 1
* 4732 8238
s 8239
* 4732 5
s 8241
* 8242 8236
= 8240 8243
all 8244
spec 411 2450 1136
spec 8245 112 8246
spec 8234 5 8247
refl 8225
law 8249
subst 8226 8225 8221 8248 8250
= 1 127
imp 8252 89
* 6121 8176
= 6147 8254
imp 8255 89
all 8256
imp 8257 89
* 4732 364
s 8259
= 8215 8260
imp 8261 89
all 8262
imp 8263 89
* 8260 5
= 8215 8265
imp 8266 89
all 8267
imp 8268 89
imp 8264 8269
= 6071 17
imp 8271 89
all 8272
imp 8273 89
= 6071 69
imp 8275 89
all 8276
imp 8277 89
imp 8274 8278
all 8279
* 193 512
s 8281
spec 249 8282 1136
spec 8280 5813 8283
spec 8270 8220 8284
= 7 364
imp 8286 89
all 8287
imp 8288 89
= 8190 8260
imp 8290 89
all 8291
imp 8292 89
imp 750 8293
spec 8294 1 1136
spec 209 127 2855
spec 251 127 2857
mp 8174 8297 1136
mp 3716 8296 8298
mp 8253 8299 1136
mp 8289 8295 8300
mp 6151 8285 8301
mp 8258 1136 8302
intro 8303
* 4732 112
s 8305
* 8260 8306
= 8190 8307
imp 8308 89
all 8309
imp 8310 89
subst 2905 1 127 1136 2907
* 810 690
s 8313
* 8314 1
= 8315 5
imp 8316 89
all 8317
imp 8318 89
* 8220 5813
= 1 8254
* 6121 1
* 1 6121
= 8322 8323
spec 66 5813 1136
spec 8324 8220 8325
refl 8221
law 8327
subst 8321 8221 8320 8326 8328
* 563 519
s 8330
* 8331 1
= 8332 8176
imp 8333 89
all 8334
imp 8335 89
= 8315 8306
imp 8337 89
all 8338
imp 8339 89
* 8306 5
= 8315 8341
imp 8342 89
all 8343
imp 8344 89
imp 8340 8345
* 1156 903
s 8347
* 8348 1
= 8349 17
imp 8350 89
all 8351
imp 8352 89
= 8349 69
imp 8354 89
all 8355
imp 8356 89
imp 8353 8357
all 8358
* 561 512
s 8360
spec 249 8361 1136
spec 8359 8220 8362
spec 8346 5813 8363
* 8361 17
= 8365 8220
spec 8334 17 1136
mp 8366 8367 1136
intro 8368
mp 8336 8364 8369
subst 8319 8320 8221 8329 8370
subst 8311 127 1 8312 8371
mp 8258 1136 8372
intro 8373
mp 8253 8304 8374
intro 8375
dne 8376
subst 8219 8221 8225 8251 8377
intro 8378
gen 8379
mp 8211 8214 8380
intro 8381
mp 8201 1136 8382
intro 8383
gen 8384
mp 8094 1136 8385
intro 8386
dne 8387
mp 8185 1136 8388
intro 8389
gen 8390
mp 8097 8170 8391
intro 8392
dne 8393
mp 8090 1136 8394
intro 8395
gen 8396
mp 8008 8075 8397
intro 8398
dne 8399
intro 8400
intro 8401
gen 8402
mp 8023 8071 8403
mp 8011 8015 8404
intro 8405
intro 8406
gen 8407
gen 8408
mp 443 8004 8409
intro 8410
s 148
* 17 8412
+ 8413 5
* 112 8414
s 8415
= 8416 1
* 17 17
* 5 8418
* 1 8419
* 1 17
+ 8421 7072
+ 8420 8422
+ 51 8423
s 348
* 8425 8412
= 1 8426
= 8426 1
+ 51 7072
+ 51 8421
* 8429 8430
+ 51 7050
+ 51 7048
* 8432 8433
= 8434 1
+ 8420 7072
+ 8430 8436
* 5 7053
+ 8438 7050
+ 8433 8439
= 8440 1
+ 8421 8436
+ 51 8442
+ 7048 8439
+ 51 8444
= 8445 216
+ 8438 1
+ 7048 8447
+ 7048 1
+ 8438 8449
= 8448 8450
+ 7073 8
+ 7073 1
+ 5 8453
= 8452 8454
all 8455
spec 34 8421 1136
spec 8456 8420 8457
spec 8451 7072 8458
refl 8443
law 8460
subst 8446 8442 8423 8459 8461
+ 8433 1
+ 51 8449
= 8463 8464
+ 6574 1
= 8466 7909
all 8467
spec 23 51 1136
spec 8468 8421 8469
spec 8465 8436 8470
subst 8441 8443 8424 8462 8471
* 51 8430
* 7072 8430
+ 8473 8474
* 51 8433
* 7050 8433
+ 8476 8477
= 8478 1
+ 8430 8474
+ 8433 8477
= 8481 8463
= 8477 1
+ 7072 8420
+ 7050 1
+ 1 7050
= 8485 8486
spec 15 7072 1136
spec 8487 8420 8488
* 7072 8421
+ 7370 8490
* 7050 51
* 7050 7048
+ 8492 8493
= 8494 1
+ 7072 8490
+ 7050 8493
= 8497 8485
= 8493 1
* 1 8418
* 5 8500
* 5 7052
* 17 8502
= 8503 1
* 64 8418
spec 7379 8418 7380
* 59 8418
* 69 7052
* 1 7052
= 8508 8509
= 70 8421
spec 66 5 1136
spec 8511 1 8512
refl 8507
law 8514
subst 8510 59 64 8513 8515
= 1 8508
* 148 1
* 112 59
= 8518 8519
all 8520
spec 86 5 1136
spec 8521 1 8522
spec 84 8418 8523
subst 8517 8507 8501 8524 8515
subst 8504 8507 8505 8516 8525
subst 8504 8505 8420 8506 8526
* 17 8421
* 5 8528
* 112 7048
* 17 8530
= 8531 70
= 8530 1
* 8421 17
* 7048 1
* 5 238
= 8535 8536
spec 85 17 6916
spec 8537 17 8538
* 70 17
* 148 112
= 8541 7566
= 238 7566
spec 66 17 1136
spec 8543 1 8544
refl 8540
law 8546
subst 8542 70 8421 8545 8547
= 1 8541
spec 7309 1 7310
spec 8520 17 8550
subst 8549 8540 8528 8551 8547
subst 8533 8540 8534 8548 8552
subst 8533 8534 8500 8539 8553
refl 8529
law 8555
subst 8532 8528 8500 8554 8556
* 17 238
= 7397 8558
spec 8521 17 8522
spec 8559 8421 8560
subst 8499 8529 8501 8557 8561
subst 8499 8501 8420 8527 8562
refl 8496
law 8564
subst 8498 8490 8420 8563 8565
+ 1 8493
= 8494 8567
spec 53 7072 1136
refl 8491
law 8570
subst 8568 7370 7072 8569 8571
subst 8495 8496 8484 8566 8572
* 7050 216
+ 8492 7397
= 8574 8575
* 7075 8
* 7075 5
+ 8578 7303
= 8577 8579
all 8580
spec 74 7072 1136
spec 8581 51 8582
spec 8576 8421 8583
subst 8483 8491 8484 8573 8584
subst 8483 8484 8436 8489 8585
refl 8480
law 8587
subst 8482 8474 8436 8586 8588
+ 1 8477
= 8478 8590
= 8476 1
* 51 51
* 51 8421
+ 8593 8594
* 51 7048
+ 8593 8596
= 8597 1
+ 51 8594
+ 51 8596
= 8600 216
spec 56 8421 1136
refl 8599
law 8603
subst 8601 8594 8421 8602 8604
+ 1 8596
= 8597 8606
spec 56 51 1136
refl 8595
law 8609
subst 8607 8593 51 8608 8610
subst 8598 8599 8430 8605 8611
* 51 216
+ 8593 55
= 8613 8614
spec 7878 51 7879
spec 8615 8421 8616
subst 8592 8595 8430 8612 8617
refl 8475
law 8619
subst 8591 8473 8430 8618 8620
subst 8479 8480 8437 8589 8621
* 8432 1
+ 55 7397
= 8623 8624
spec 6578 7072 6579
spec 8625 8430 8626
subst 8435 8475 8437 8622 8627
subst 8435 8437 8424 8472 8628
* 8429 402
* 8432 8412
= 8631 8623
= 8412 1
+ 8421 51
+ 1 7048
= 8449 8635
spec 15 8421 1136
spec 8636 51 8637
s 8421
+ 7048 51
= 1 8640
= 8640 1
+ 8421 0
s 8643
+ 7048 0
s 8645
= 8646 193
add0 8421
law 8648
refl 8644
law 8650
subst 8647 8643 8421 8649 8651
addS 8421 0
law 8653
subst 8642 8644 8639 8652 8654
refl 8634
law 8656
subst 8641 8634 8639 8655 8657
= 8412 193
refl 402
law 8660
subst 8659 70 8421 8545 8661
subst 8633 8639 8634 8658 8662
subst 8633 8634 8430 8638 8663
refl 8630
law 8665
subst 8632 402 8430 8664 8666
* 1 8412
= 8426 8668
= 8425 1
+ 7072 51
spec 8487 51 8488
s 7072
+ 7050 51
= 1 8674
= 8674 1
+ 7072 0
s 8677
+ 7050 0
s 8679
= 8680 193
add0 7072
law 8682
refl 8678
law 8684
subst 8681 8677 7072 8683 8685
addS 7072 0
law 8687
subst 8676 8678 8673 8686 8688
refl 8671
law 8690
subst 8675 8671 8673 8689 8691
= 8425 193
spec 8543 5 8544
refl 407
law 8695
subst 8693 69 7072 8694 8696
subst 8670 8673 8671 8692 8697
subst 8670 8671 8429 8672 8698
refl 408
law 8700
subst 8669 407 8429 8699 8701
subst 8428 8630 8431 8667 8702
subst 8428 8431 8424 8629 8703
subst 8427 408 8424 8704 8701
+ 8423 51
+ 7048 7050
+ 8438 8707
+ 8708 51
= 8709 1
+ 51 8422
+ 8420 8711
+ 8438 216
+ 51 8447
= 8713 8714
* 17 7078
+ 8716 8
+ 8716 1
+ 5 8718
= 8717 8719
all 8720
spec 34 8420 1136
spec 8721 51 8722
spec 8715 8422 8723
+ 8422 51
+ 8420 8725
+ 8707 51
+ 8438 8727
= 8728 8447
= 8727 1
+ 8421 8429
+ 7048 216
= 8732 8464
spec 8456 51 8457
spec 8733 7072 8734
+ 8421 8671
+ 7048 8674
= 8737 8449
refl 8736
law 8739
subst 8738 8671 8429 8672 8740
+ 8707 1
+ 7048 8485
= 8742 8743
+ 7073 5
+ 8745 1
= 8746 8452
all 8747
spec 23 8421 1136
spec 8748 7072 8749
spec 8744 51 8750
subst 8730 8736 8731 8741 8751
subst 8730 8731 8711 8735 8752
refl 8726
law 8754
subst 8729 8725 8711 8753 8755
+ 8708 1
+ 8438 8742
= 8757 8758
+ 8716 5
+ 8760 1
= 8761 8717
all 8762
spec 23 8420 1136
spec 8763 8422 8764
spec 8759 51 8765
subst 8710 8726 8712 8756 8766
subst 8710 8712 8424 8724 8767
s 8423
= 1 8709
+ 8423 0
s 8771
+ 8708 0
s 8773
= 8774 193
add0 8423
law 8776
refl 8772
law 8778
subst 8775 8771 8423 8777 8779
addS 8423 0
law 8781
subst 8710 8772 8769 8780 8782
refl 8706
law 8784
subst 8770 8706 8769 8783 8785
= 8416 193
= 8415 1
* 1 7072
+ 8789 5
+ 1 8790
* 17 8791
* 5 7050
+ 8793 17
+ 5 8794
* 112 8795
= 8796 1
* 17 8790
+ 70 8798
* 112 8794
+ 148 8800
= 8801 1
+ 8421 8798
+ 7048 8800
= 8804 8449
= 8800 1
* 17 8789
+ 8807 69
* 112 8793
+ 8809 348
= 8810 1
+ 8420 69
+ 8438 348
= 8813 8447
refl 8812
law 8815
subst 8814 69 7072 8694 8816
+ 1 348
= 8810 8818
= 8809 1
* 17 7072
* 1 8821
* 5 7766
= 8823 59
= 7766 1
* 7072 17
spec 8559 17 8560
* 69 17
= 7772 7566
refl 8828
law 8830
subst 8829 69 7072 8694 8831
= 1 7772
* 348 1
* 112 70
= 8834 8835
spec 7309 5 7310
spec 8836 17 8837
subst 8833 8828 8821 8838 8831
subst 8825 8828 8826 8832 8839
subst 8825 8826 8419 8827 8840
refl 8822
law 8842
subst 8824 8821 8419 8841 8843
* 8421 7072
spec 8537 7072 8538
* 70 7072
* 148 7050
= 8848 7051
refl 8847
law 8850
subst 8849 70 8421 8545 8851
= 1 8848
spec 8520 7072 8550
subst 8853 8847 8807 8854 8851
subst 8820 8847 8845 8852 8855
subst 8820 8845 8822 8846 8856
subst 8820 8822 8420 8844 8857
refl 8808
law 8859
subst 8819 8807 8420 8858 8860
subst 8811 8812 8436 8817 8861
+ 8793 1
* 112 8863
+ 8809 238
= 8864 8865
spec 7276 8789 7277
spec 8866 5 8867
subst 8806 8808 8436 8862 8868
refl 8803
law 8870
subst 8805 8798 8436 8869 8871
+ 1 8800
= 8801 8873
refl 8799
law 8875
subst 8874 70 8421 8545 8876
subst 8802 8803 8442 8872 8877
spec 7276 1 7277
spec 6422 8790 8879
subst 8797 8799 8442 8878 8880
subst 8797 8442 8423 8459 8881
= 8415 238
= 8414 1
+ 8790 1
+ 8794 5
= 8886 1
+ 8789 13
+ 8793 8
+ 5 8863
= 8889 8890
* 17 7075
+ 8892 8
+ 8892 1
+ 5 8894
= 8893 8895
all 8896
spec 34 8789 1136
spec 8897 1 8898
spec 8891 5 8899
+ 8789 8
+ 8793 18
= 8902 8863
refl 8901
law 8904
subst 8903 8 13 6623 8905
+ 8794 1
+ 8793 25
= 8907 8908
+ 8892 5
+ 8910 1
= 8911 8893
all 8912
spec 23 8789 1136
spec 8913 5 8914
spec 8909 1 8915
subst 8887 8901 8888 8906 8916
subst 8887 8888 8791 8900 8917
= 8414 13
= 8413 1
* 5 8430
* 17 8433
= 8922 1
+ 5 8789
spec 5728 8789 5729
* 5 8421
+ 6406 8926
* 17 7048
+ 6409 8928
= 8929 1
+ 5 8926
+ 17 8928
= 8932 25
= 8928 1
* 64 17
spec 7379 17 7380
* 59 17
* 69 112
= 8938 7566
refl 8937
law 8940
subst 8939 59 64 8513 8941
= 1 8938
spec 84 17 8523
subst 8943 8937 8926 8944 8941
subst 8934 8937 8935 8942 8945
subst 8934 8935 8789 8936 8946
refl 8931
law 8948
subst 8933 8926 8789 8947 8949
+ 1 8928
= 8929 8951
refl 8927
law 8953
subst 8952 6406 5 6432 8954
subst 8930 8931 8924 8950 8955
spec 6439 8421 6440
subst 8923 8927 8924 8956 8957
subst 8923 8924 8790 8925 8958
= 8413 70
refl 403
law 8961
subst 8960 402 8430 8664 8962
subst 8920 8921 8790 8959 8963
refl 404
law 8965
subst 8919 403 8790 8964 8966
subst 8884 8885 8791 8918 8967
refl 405
law 8969
subst 8883 404 8791 8968 8970
subst 8788 8792 8423 8882 8971
refl 406
law 8973
subst 8787 405 8423 8972 8974
subst 8417 8769 8706 8786 8975
subst 8417 8706 8424 8768 8976
subst 8417 8424 408 8705 8977
gen 8978
gen 8979
gen 8980
mp 412 8411 8981
intro 8982
* 2161 5
* 8361 1
s 8985
= 8984 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
= 58 364
imp 8994 89
all 8995
spec 4400 193 1136
spec 220 1 1136
mp 220 8997 8998
= 113 127
imp 9000 89
all 9001
imp 9002 89
imp 635 186
imp 4228 9004
spec 8056 17 8057
spec 9005 112 9006
+ 193 5
= 9008 17
spec 421 5 1136
+ 6 17
= 9011 1
+ 51 13
+ 168 5
= 1 9014
= 9014 1
+ 51 17
+ 9017 5
= 9018 1
+ 51 18
= 9020 216
refl 7909
law 9022
subst 9021 8 13 6623 9023
+ 9017 1
+ 51 25
= 9025 9026
spec 8468 5 8469
spec 9027 1 9028
subst 9019 7909 9013 9024 9029
= 9014 13
= 168 1
+ 5 51
spec 5728 51 5729
+ 17 51
= 1 9035
= 9035 1
+ 5 0
s 9038
+ 17 0
s 9040
= 9041 193
add0 5
law 9043
refl 9039
law 9045
subst 9042 9038 5 9044 9046
addS 5 0
law 9048
subst 9037 9039 6 9047 9049
refl 9033
law 9051
subst 9036 9033 6 9050 9052
subst 9032 9033 6574 9034 9053
refl 7
law 9055
subst 9031 6 6574 9054 9056
subst 9016 8466 9013 9030 9057
subst 9015 7 9013 9058 9056
+ 216 5
spec 8468 1 8469
spec 8467 5 9061
= 9011 42
= 6 1
+ 1 51
spec 15 1 1136
spec 14 51 9066
= 1 9033
= 9033 1
+ 1 0
s 9070
= 9039 193
add0 1
law 9073
refl 9071
law 9075
subst 9072 9070 1 9074 9076
addS 1 0
law 9078
subst 9069 9071 193 9077 9079
refl 9065
law 9081
subst 9068 9065 193 9080 9082
subst 9064 9065 216 9067 9083
refl 9008
law 9085
subst 9063 193 216 9084 9086
subst 9012 9060 9013 9062 9087
subst 9012 9013 7 9059 9088
subst 9012 7 17 1136 9089
mp 9009 9010 9090
intro 9091
mp 423 9007 9092
mp 9003 9093 1136
mp 886 8999 9094
* 2682 5
s 8332
= 9096 9097
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
* 2161 1
* 2160 2160
* 2160 9106
s 9107
= 9105 9108
imp 9109 89
all 9110
= 216 2160
imp 9112 89
all 9113
imp 9114 89
spec 346 380 1136
= 216 568
imp 9117 89
all 9118
imp 9119 89
imp 229 9120
imp 5923 9121
spec 236 168 1136
spec 9122 364 9123
mp 5919 9124 5954
mp 4439 9125 1136
mp 9115 9116 9126
* 563 690
s 9128
* 9129 5
s 8315
= 9130 9131
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
* 561 17
* 561 2681
* 9139 9140
+ 9141 5
* 2682 9142
= 9143 9097
imp 9144 89
all 9145
imp 9146 89
* 283 5
* 283 2160
* 9148 9149
+ 9150 1
spec 9136 9151 1136
* 2161 9151
* 8361 9150
s 9154
= 9153 9155
spec 9145 9150 1136
= 9143 1
* 2161 9150
+ 9159 9105
* 2682 9141
+ 9161 9096
= 9162 1
+ 9159 9108
* 2681 2681
* 2681 9165
s 9166
+ 9161 9167
= 9168 1
* 513 9150
s 9170
+ 9159 9171
* 2205 9141
s 9173
+ 9161 9174
= 9175 1
+ 2161 513
* 9177 9150
s 9178
+ 2682 2205
* 9180 9141
s 9181
* 1 9141
s 9183
= 9182 9184
= 1 8331
= 8331 1
+ 283 168
* 9188 512
s 9189
+ 561 283
* 9191 519
s 9192
= 9193 1
+ 2160 513
s 9195
= 1 9180
+ 2682 1
+ 2681 1
s 9199
= 9198 9200
spec 11 2160 1136
spec 9201 513 9202
refl 9177
law 9204
subst 9197 9177 9196 9203 9205
= 9193 193
* 9191 1
+ 571 288
= 9208 9209
+ 563 5
* 9211 1
+ 5168 59
= 9212 9213
all 9214
spec 80 283 1136
spec 9215 168 9216
spec 9210 512 9217
refl 9190
law 9219
subst 9207 9189 9195 9218 9220
subst 9194 9196 9177 9206 9221
* 1 519
s 9223
= 8331 9224
+ 283 17
s 9226
= 1 9191
addS 283 17
law 9229
refl 9188
law 9231
subst 9228 9188 9227 9230 9232
= 563 193
+ 561 112
= 1 9235
refl 9226
law 9237
subst 9236 9226 127 1136 9238
refl 561
law 9240
subst 9234 127 9226 9239 9241
subst 6586 9227 9188 9233 9242
refl 8361
law 9244
subst 9225 561 9188 9243 9245
subst 9187 9190 9177 9222 9246
subst 9186 8361 9177 9247 9245
refl 9179
law 9249
subst 9185 9177 8361 9248 9250
+ 9159 9170
s 9252
+ 9161 9173
s 9254
= 9255 193
= 1 9181
* 9180 1
* 2682 1
* 2205 1
+ 9259 9260
= 9258 9261
+ 9129 5
* 9263 1
* 9129 1
+ 9265 59
= 9264 9266
all 9267
spec 80 2161 1136
spec 9268 513 9269
spec 9262 9150 9270
refl 9178
law 9272
subst 9257 9178 9252 9271 9273
refl 9253
law 9275
subst 9256 9252 9178 9274 9276
addS 9159 9170
law 9278
subst 9176 9253 9179 9277 9279
subst 9176 9179 9155 9251 9280
+ 9161 193
= 9168 9282
= 1 9173
= 9173 1
* 168 9148
* 512 9149
* 9286 9287
* 519 9140
* 1 9289
= 9290 9166
* 283 9139
= 1 9292
= 9292 1
* 283 787
* 283 17
* 561 9296
= 9297 571
refl 9295
law 9299
subst 9298 787 512 1136 9300
+ 8793 7048
+ 7072 9302
+ 5 9303
= 1 9297
= 9297 1
+ 5 7072
* 7217 9307
* 6555 7055
= 9309 1
+ 9307 9302
+ 7055 1
+ 17 8485
= 9312 9313
spec 6312 7072 6313
spec 9314 9302 9315
* 51 9307
* 112 9307
+ 9317 9318
* 51 7055
* 127 7055
+ 9320 9321
= 9322 1
+ 9307 9318
+ 7055 9321
= 9325 9312
= 9321 1
+ 7048 8793
+ 1 7073
= 8453 9329
spec 15 7048 1136
spec 9330 8793 9331
* 112 7072
+ 148 9333
* 127 7050
+ 146 9335
= 9336 1
+ 7048 9333
+ 7073 9335
= 9339 8453
= 9335 1
* 5 348
* 17 7043
= 9343 70
refl 9342
law 9345
subst 9344 348 7050 7471 9346
* 7048 17
* 7073 1
* 17 6919
= 9349 9350
spec 8521 112 8522
spec 9351 17 9352
* 148 17
* 146 112
= 9355 7566
refl 9354
law 9357
subst 9356 148 7048 7807 9358
= 1 9355
* 146 1
* 127 70
= 9361 9362
spec 7782 5 7783
spec 9363 17 9364
subst 9360 9354 9333 9365 9358
subst 9341 9354 9348 9359 9366
subst 9341 9348 9342 9353 9367
subst 9341 9342 8793 9347 9368
refl 9338
law 9370
subst 9340 9333 8793 9369 9371
+ 1 9335
= 9336 9373
refl 9334
law 9375
subst 9374 148 7048 7807 9376
subst 9337 9338 9328 9372 9377
* 127 25
+ 146 6919
= 9379 9380
* 364 8
+ 6921 6571
= 9382 9383
all 9384
spec 74 112 1136
spec 9385 5 9386
spec 9381 7072 9387
subst 9327 9334 9328 9378 9388
subst 9327 9328 9302 9332 9389
refl 9324
law 9391
subst 9326 9318 9302 9390 9392
+ 1 9321
= 9322 9394
= 9320 1
* 51 7072
+ 717 9397
+ 2130 7853
= 9399 1
+ 5 9397
+ 17 7853
= 9402 25
spec 56 7072 1136
refl 9401
law 9405
subst 9403 9397 7072 9404 9406
+ 1 7853
= 9399 9408
refl 9398
law 9410
subst 9409 717 5 7867 9411
subst 9400 9401 9307 9407 9412
spec 7874 7072 7880
subst 9396 9398 9307 9413 9414
refl 9319
law 9416
subst 9395 9317 9307 9415 9417
subst 9323 9324 9311 9393 9418
spec 7975 9307 7976
subst 9310 9319 9311 9419 9420
subst 9310 9311 9304 9316 9421
* 7217 787
* 6555 9296
= 9424 7973
= 9296 1
* 9017 5
* 7217 17
= 9428 1
+ 717 69
+ 2130 348
= 9431 1
+ 5 69
+ 17 348
= 9434 25
refl 9433
law 9436
subst 9435 69 7072 8694 9437
= 9431 8818
refl 9430
law 9440
subst 9439 717 5 7867 9441
subst 9432 9433 9307 9438 9442
= 7954 7957
spec 6578 17 6579
spec 9444 5 9445
subst 9429 9430 9307 9443 9446
= 9296 8421
= 283 1
spec 4012 51 4013
= 1 7425
= 7425 1
= 7430 193
add0 17
law 9454
refl 9041
law 9456
subst 9453 9040 17 9455 9457
addS 17 0
law 9459
subst 9452 9041 168 9458 9460
refl 9035
law 9462
subst 9451 9035 168 9461 9463
subst 9449 9035 9017 9450 9464
refl 787
law 9466
subst 9448 168 9017 9465 9467
subst 9426 9427 9307 9447 9468
refl 9423
law 9470
subst 9425 787 9307 9469 9471
* 1 9296
= 9297 9473
subst 9474 283 7217 7443 9300
subst 9306 9423 9308 9472 9475
subst 9306 9308 9304 9422 9476
subst 9305 9295 9304 9477 9300
+ 5 7048
* 9017 9479
+ 17 7073
* 7217 9481
= 9482 1
+ 7072 8793
+ 9479 9484
+ 7050 8892
+ 9481 9486
= 9487 1
+ 7048 9484
+ 5 9489
+ 7073 9486
+ 17 9491
= 9492 25
= 9491 1
+ 7072 9328
+ 7073 8892
+ 7050 9496
= 9497 8485
refl 9495
law 9499
subst 9498 9328 9302 9332 9500
+ 7073 8485
+ 7050 8453
= 9502 9503
+ 7188 8
+ 7188 1
+ 5 9506
= 9505 9507
all 9508
spec 34 7048 1136
spec 9509 7072 9510
spec 9504 8793 9511
subst 9494 9495 9303 9501 9512
refl 9490
law 9514
subst 9493 9489 9303 9513 9515
+ 9481 1
+ 17 8453
= 9517 9518
spec 6312 7048 6313
spec 9519 9484 9520
subst 9488 9490 9304 9516 9521
* 51 9479
* 17 9479
+ 9523 9524
* 51 9481
* 112 9481
+ 9526 9527
= 9528 1
+ 9479 9524
+ 9481 9527
= 9531 9517
= 9527 1
+ 69 8928
* 112 7073
+ 348 9535
= 9536 1
+ 7072 8928
+ 7050 9535
= 9539 8485
= 9535 1
* 7072 112
spec 8559 112 8560
* 348 127
= 9544 6911
refl 8938
law 9546
subst 9545 69 7072 8694 9547
= 1 9544
spec 8836 112 8837
subst 9549 8938 8928 9550 9547
subst 9541 8938 9542 9548 9551
subst 9541 9542 8793 9543 9552
refl 9538
law 9554
subst 9540 8928 8793 9553 9555
+ 1 9535
= 9536 9557
refl 9534
law 9559
subst 9558 69 7072 8694 9560
subst 9537 9538 9484 9556 9561
* 112 25
+ 348 238
= 9563 9564
spec 7276 5 7277
spec 9565 7048 9566
subst 9533 9534 9484 9562 9567
refl 9530
law 9569
subst 9532 9524 9484 9568 9570
+ 1 9527
= 9528 9572
= 9526 1
+ 717 8596
* 51 7073
+ 2130 9576
= 9577 1
+ 5 8596
+ 17 9576
= 9580 25
spec 56 7048 1136
refl 9579
law 9583
subst 9581 8596 7048 9582 9584
+ 1 9576
= 9577 9586
refl 9575
law 9588
subst 9587 717 5 7867 9589
subst 9578 9579 9479 9585 9590
spec 7874 7048 7880
subst 9574 9575 9479 9591 9592
refl 9525
law 9594
subst 9573 9523 9479 9593 9595
subst 9529 9530 9485 9571 9596
spec 9444 9479 9445
subst 9483 9525 9485 9597 9598
subst 9483 9485 9304 9522 9599
* 9017 9148
* 7217 9139
= 9602 7954
= 9139 1
* 7217 5
* 6555 17
= 9606 1
+ 717 148
+ 2130 146
= 9609 1
+ 5 148
+ 17 146
= 9612 25
refl 9611
law 9614
subst 9613 148 7048 7807 9615
+ 1 146
= 9609 9617
refl 9608
law 9619
subst 9618 717 5 7867 9620
subst 9610 9611 9479 9616 9621
spec 7975 5 7976
subst 9607 9608 9479 9622 9623
= 9139 8421
refl 9148
law 9626
subst 9625 283 7217 7443 9627
subst 9604 9605 9479 9624 9628
refl 9601
law 9630
subst 9603 9148 9479 9629 9631
* 1 9139
= 9292 9633
refl 9286
law 9635
subst 9634 168 9017 9465 9636
subst 9294 9601 9480 9632 9637
subst 9294 9480 9304 9600 9638
subst 9294 9304 9295 9478 9639
subst 9294 9295 2160 9301 9640
subst 9293 9286 2160 9641 9636
* 2681 1
= 9643 9166
= 1 9289
= 9289 1
* 512 283
* 9647 2160
* 519 561
* 9649 2681
* 1 2681
= 9650 9651
* 519 1
= 9653 9223
spec 66 512 1136
spec 9654 283 9655
refl 9648
law 9657
subst 9652 9647 2160 9656 9658
= 1 9650
* 9649 1
* 519 571
= 9661 9662
* 690 5
* 9664 1
* 690 59
= 9665 9666
all 9667
spec 86 512 1136
spec 9668 283 9669
spec 9663 2160 9670
subst 9660 9648 9287 9671 9658
subst 9646 9648 9106 9659 9672
refl 9287
law 9674
subst 9645 9287 9106 9673 9675
refl 9107
law 9677
subst 9644 9106 9287 9676 9678
subst 9291 2160 9286 9642 9679
* 9139 1
* 2205 9681
* 9292 9653
= 9682 9683
* 6028 59
* 690 1
* 568 9686
= 9685 9687
all 9688
* 5164 59
* 732 70
= 9690 9691
all 9692
all 9693
spec 354 168 1136
spec 9694 512 9695
spec 9689 9148 9696
spec 9684 9149 9697
subst 9285 9288 9107 9680 9698
refl 9170
law 9700
subst 9284 9170 9107 9699 9701
refl 9164
law 9703
subst 9283 9107 9170 9702 9704
subst 9169 9172 9155 9281 9705
+ 9161 1
= 9162 9707
refl 9160
law 9709
subst 9708 9105 9108 1136 9710
subst 9163 9164 9155 9706 9711
+ 9141 1
* 2682 9713
+ 9161 9259
= 9714 9715
* 9129 8
+ 9130 9265
= 9717 9718
all 9719
spec 74 2161 1136
spec 9720 9150 9721
spec 9716 1 9722
subst 9158 9160 9155 9712 9723
mp 9156 9157 9724
intro 9725
mp 9147 9152 9726
intro 9727
mp 9138 1136 9728
intro 9729
gen 9730
mp 9111 9127 9731
intro 9732
dne 9733
mp 9104 1136 9734
intro 9735
gen 9736
mp 8996 9095 9737
intro 9738
dne 9739
mp 8993 1136 9740
intro 9741
gen 9742
mp 378 1136 9743
intro 9744
dne 9745
intro 9746
intro 9747
intro 9748
intro 9749
gen 9750
gen 9751
gen 9752
gen 9753
mp 401 8983 9754
intro 9755
* 7043 69
= 9757 1
* 112 83
* 112 69
* 127 9760
= 9761 1
* 112 7378
* 146 148
= 1 9764
spec 9363 70 9364
refl 350
law 9767
subst 9765 350 9763 9766 9768
= 9761 6919
= 9760 1
* 17 148
= 1 9772
= 9772 1
= 9772 70
refl 7378
law 9776
subst 9775 70 8421 8545 9777
subst 9774 8926 8789 8947 9778
subst 9773 7378 8789 9779 9777
* 17 64
= 9333 1
* 1 69
= 9342 59
refl 9783
law 9785
subst 9784 69 7072 8694 9786
* 8421 5
spec 8537 5 8538
* 70 5
= 9354 8421
refl 9790
law 9792
subst 9791 70 8421 8545 9793
= 1 9354
spec 8520 5 8550
subst 9795 9790 9781 9796 9793
subst 9782 9790 9788 9794 9797
subst 9782 9788 9783 9789 9798
subst 9782 9783 8789 9787 9799
= 9760 238
refl 83
law 9802
subst 9801 59 64 8513 9803
subst 9771 9781 8789 9800 9804
subst 9771 8789 7378 9780 9805
refl 9759
law 9807
subst 9770 83 7378 9806 9808
subst 9762 9763 350 9769 9809
spec 7781 59 7784
subst 9758 9759 350 9810 9811
gen 9812
gen 9813
gen 9814
gen 9815
mp 355 9756 9816
intro 9817
spec 337 1 1136
mp 229 9819 1136
* 168 1
* 17 8418
s 9822
= 9821 9823
imp 9824 89
all 9825
imp 9826 89
s 59
* 6 9828
= 9829 341
spec 9825 9828 1136
s 64
* 193 9832
* 1 1
* 1 9834
s 9835
= 9833 9836
subst 4712 5 193 1136 4714
s 6
* 6 5
s 9840
* 9839 9841
= 9842 1
+ 9834 9835
+ 9834 9844
+ 9834 9845
+ 1 9846
+ 1 9847
+ 1 9848
+ 51 9849
+ 51 9850
* 193 193
* 193 9852
s 9853
* 6 6
* 6 9855
s 9856
= 1 9857
= 9857 1
+ 9850 51
+ 339 340
+ 339 9861
+ 339 9862
+ 5 9863
+ 5 9864
+ 5 9865
+ 51 9866
+ 9867 51
= 9868 1
+ 9849 51
+ 51 9870
+ 9866 51
+ 51 9872
= 9873 216
= 9872 1
+ 51 9848
+ 1 9876
spec 7910 9848 7912
+ 9848 51
+ 1 9879
+ 9865 51
+ 5 9881
= 9882 8
= 9881 1
+ 51 9847
+ 1 9885
spec 7910 9847 7912
+ 9847 51
+ 1 9888
+ 9864 51
+ 5 9890
= 9891 8
= 9890 1
+ 51 9846
+ 1 9894
spec 7910 9846 7912
+ 9846 51
+ 1 9897
+ 9863 51
+ 5 9899
= 9900 8
= 9899 1
+ 51 9845
+ 9834 9903
+ 339 216
+ 339 1
+ 51 9906
= 9905 9907
+ 8418 8
+ 8418 1
+ 5 9910
= 9909 9911
all 9912
spec 34 9834 1136
spec 9913 51 9914
spec 9908 9845 9915
+ 9845 51
+ 9834 9917
+ 9862 51
+ 339 9919
= 9920 9906
= 9919 1
+ 51 9844
+ 9834 9923
spec 9908 9844 9915
+ 9844 51
+ 9834 9926
+ 9861 51
+ 339 9928
= 9929 9906
= 9928 1
+ 51 9835
+ 9834 9932
spec 9908 9835 9915
+ 9835 51
+ 9834 9935
+ 340 51
+ 339 9937
= 9938 9906
+ 340 1
+ 1 340
= 9940 9941
spec 15 9835 1136
spec 9942 51 9943
refl 9936
law 9945
subst 9939 9935 9932 9944 9946
+ 9861 1
+ 339 9940
= 9948 9949
+ 8418 5
+ 9951 1
= 9952 9909
all 9953
spec 23 9834 1136
spec 9954 9835 9955
spec 9950 51 9956
subst 9931 9936 9933 9947 9957
subst 9931 9933 9923 9934 9958
refl 9927
law 9960
subst 9930 9926 9923 9959 9961
+ 9862 1
+ 339 9948
= 9963 9964
spec 9954 9844 9955
spec 9965 51 9966
subst 9922 9927 9924 9962 9967
subst 9922 9924 9903 9925 9968
refl 9918
law 9970
subst 9921 9917 9903 9969 9971
+ 9863 1
+ 339 9963
= 9973 9974
spec 9954 9845 9955
spec 9975 51 9976
subst 9902 9918 9904 9972 9977
subst 9902 9904 9894 9916 9978
refl 9898
law 9980
subst 9901 9897 9894 9979 9981
+ 9864 1
+ 5 9973
= 9983 9984
spec 22 9846 6355
spec 9985 51 9986
subst 9893 9898 9895 9982 9987
subst 9893 9895 9885 9896 9988
refl 9889
law 9990
subst 9892 9888 9885 9989 9991
+ 9865 1
+ 5 9983
= 9993 9994
spec 22 9847 6355
spec 9995 51 9996
subst 9884 9889 9886 9992 9997
subst 9884 9886 9876 9887 9998
refl 9880
law 10000
subst 9883 9879 9876 9999 10001
+ 9866 1
+ 5 9993
= 10003 10004
spec 22 9848 6355
spec 10005 51 10006
subst 9875 9880 9877 10002 10007
subst 9875 9877 9850 9878 10008
refl 9871
law 10010
subst 9874 9870 9850 10009 10011
+ 9867 1
+ 51 10003
= 10013 10014
spec 8468 9849 8469
spec 10015 51 10016
subst 9869 9871 9851 10012 10017
s 9850
= 1 9868
+ 9850 0
s 10021
+ 9867 0
s 10023
= 10024 193
add0 9850
law 10026
refl 10022
law 10028
subst 10025 10021 9850 10027 10029
addS 9850 0
law 10031
subst 9869 10022 10019 10030 10032
refl 9860
law 10034
subst 10020 9860 10019 10033 10035
= 9857 193
= 9856 1
+ 1 9834
+ 1 10039
+ 51 10040
* 216 10041
+ 5 339
+ 5 10043
+ 51 10044
* 6574 10045
= 10046 1
+ 1 9845
+ 10041 10048
+ 5 9862
+ 10045 10050
= 10051 1
+ 10040 10048
+ 51 10053
+ 10044 10050
+ 51 10055
= 10056 216
= 10055 1
+ 10039 10048
+ 1 10059
+ 10043 10050
+ 5 10061
= 10062 8
= 10061 1
+ 9834 10048
+ 1 10065
+ 339 10050
+ 5 10067
= 10068 8
+ 339 8
+ 5 9906
= 10070 10071
spec 9913 1 9914
spec 10072 9845 10073
refl 10066
law 10075
subst 10069 10065 9847 10074 10076
+ 10043 1
= 10078 10071
spec 22 9834 6355
spec 10079 10048 10080
subst 10064 10066 9848 10077 10081
refl 10060
law 10083
subst 10063 10059 9848 10082 10084
+ 10044 1
+ 5 10078
= 10086 10087
spec 22 10039 6355
spec 10088 10048 10089
subst 10058 10060 9849 10085 10090
refl 10054
law 10092
subst 10057 10053 9849 10091 10093
+ 10045 1
+ 51 10086
= 10095 10096
spec 8468 10040 8469
spec 10097 10048 10098
subst 10052 10054 9850 10094 10099
* 51 10041
* 1 10041
+ 10101 10102
* 51 10045
* 5 10045
+ 10104 10105
= 10106 1
+ 10041 10102
+ 10045 10105
= 10109 10095
= 10105 1
* 1 10040
+ 52 10112
* 5 10044
+ 6406 10114
= 10115 1
+ 1 10112
+ 5 10114
= 10118 8
= 10114 1
* 1 10039
+ 9834 10121
* 5 10043
+ 339 10123
= 10124 9906
* 5 8
+ 339 59
= 10126 10127
spec 73 1 6460
spec 10128 9834 10129
refl 10122
law 10131
subst 10125 10121 9844 10130 10132
spec 10128 10039 10129
subst 10120 10122 9845 10133 10134
refl 10117
law 10136
subst 10119 10112 9845 10135 10137
+ 1 10114
= 10115 10139
refl 10113
law 10141
subst 10140 52 1 6468 10142
subst 10116 10117 10048 10138 10143
spec 6475 10040 6476
subst 10111 10113 10048 10144 10145
refl 10108
law 10147
subst 10110 10102 10048 10146 10148
+ 1 10105
= 10106 10150
= 10104 1
* 51 10040
+ 8593 10153
* 51 10044
+ 8593 10155
= 10156 1
+ 51 10153
+ 51 10155
= 10159 216
= 10155 1
* 51 10039
+ 55 10162
* 51 10043
+ 717 10164
= 10165 1
+ 1 10162
+ 5 10164
= 10168 8
= 10164 1
* 51 9834
+ 55 10171
* 51 339
+ 717 10173
= 10174 1
+ 1 10171
+ 5 10173
= 10177 8
spec 56 9834 1136
refl 10176
law 10180
subst 10178 10171 9834 10179 10181
+ 1 10173
= 10174 10183
refl 10172
law 10185
subst 10184 55 1 6978 10186
subst 10175 10176 10039 10182 10187
spec 7878 1 7879
spec 7877 9834 10189
subst 10170 10172 10039 10188 10190
refl 10167
law 10192
subst 10169 10162 10039 10191 10193
+ 1 10164
= 10165 10195
refl 10163
law 10197
subst 10196 55 1 6978 10198
subst 10166 10167 10040 10194 10199
spec 7877 10039 10189
subst 10161 10163 10040 10200 10201
refl 10158
law 10203
subst 10160 10153 10040 10202 10204
+ 1 10155
= 10156 10206
refl 10154
law 10208
subst 10207 8593 51 8608 10209
subst 10157 10158 10041 10205 10210
spec 8615 10040 8616
subst 10152 10154 10041 10211 10212
refl 10103
law 10214
subst 10151 10101 10041 10213 10215
subst 10107 10108 10049 10149 10216
spec 6578 1 6579
spec 6577 10041 10218
subst 10047 10103 10049 10217 10219
subst 10047 10049 9850 10100 10220
* 216 9852
* 6574 9855
= 10223 6575
= 9855 1
* 216 216
* 6574 6574
= 10227 1
+ 216 10039
spec 8467 10039 9061
* 1 216
+ 8613 10231
* 51 6574
* 5 6574
+ 10233 10234
= 10235 1
+ 216 10231
+ 6574 10234
= 10238 8466
= 10234 1
+ 52 9834
+ 6406 339
+ 1 339
= 10242 10243
refl 10241
law 10245
subst 10244 52 1 6468 10246
spec 6475 1 6476
subst 10240 10241 10039 10247 10248
refl 10237
law 10250
subst 10239 10231 10039 10249 10251
+ 1 10234
= 10235 10253
= 10233 1
+ 8593 717
= 10256 1
+ 51 55
+ 51 717
= 10259 216
refl 10258
law 10261
subst 10260 55 1 6978 10262
+ 1 717
= 10256 10264
refl 8614
law 10266
subst 10265 8593 51 8608 10267
subst 10257 10258 216 10263 10268
spec 8615 1 8616
subst 10255 8614 216 10269 10270
refl 10232
law 10272
subst 10254 8613 216 10271 10273
subst 10236 10237 10229 10252 10274
spec 6577 216 10218
subst 10228 10232 10229 10275 10276
subst 10228 10229 10041 10230 10277
* 216 193
* 6574 6
= 10280 6575
refl 10279
law 10282
subst 10281 193 216 9084 10283
* 1 6
= 9855 10285
refl 9852
law 10287
subst 10286 193 216 9084 10288
subst 10225 10279 10226 10284 10289
subst 10225 10226 10041 10278 10290
refl 10222
law 10292
subst 10224 9852 10041 10291 10293
* 1 9855
= 9856 10295
refl 9853
law 10297
subst 10296 193 216 9084 10298
subst 10038 10222 10042 10294 10299
subst 10038 10042 9850 10221 10300
refl 9854
law 10302
subst 10037 9853 9850 10301 10303
subst 9859 10019 9860 10036 10304
subst 9859 9860 9851 10018 10305
subst 9858 9854 9851 10306 10303
+ 51 216
+ 51 10039
* 10308 10309
+ 51 6574
+ 51 10043
* 10311 10312
= 10313 1
+ 1 10048
+ 51 10315
+ 10309 10316
+ 5 10050
+ 51 10318
+ 10312 10319
= 10320 1
+ 10039 10316
+ 51 10322
+ 10043 10319
+ 51 10324
= 10325 216
= 10324 1
+ 9834 10316
+ 1 10328
+ 339 10319
+ 5 10330
= 10331 8
= 10330 1
+ 9834 10315
+ 51 10334
+ 339 10318
+ 51 10336
= 10337 216
= 10336 1
spec 10072 10048 10073
subst 10339 10066 9848 10077 10340
refl 10335
law 10342
subst 10338 10334 9848 10341 10343
spec 9908 10315 9915
subst 10333 10335 9876 10344 10345
refl 10329
law 10347
subst 10332 10328 9876 10346 10348
spec 10079 10316 10080
subst 10327 10329 9877 10349 10350
subst 10327 9877 9850 9878 10351
refl 10323
law 10353
subst 10326 10322 9850 10352 10354
+ 10312 1
+ 51 10078
= 10356 10357
spec 8468 10039 8469
spec 10358 10316 10359
subst 10321 10323 9851 10355 10360
* 51 10309
* 216 10309
+ 10362 10363
* 51 10312
* 6574 10312
+ 10365 10366
= 10367 1
+ 10309 10363
+ 10312 10366
= 10370 10356
= 10366 1
+ 1 9844
+ 10309 10373
+ 5 9861
+ 10312 10375
= 10376 1
+ 10039 10373
+ 51 10378
+ 10043 10375
+ 51 10380
= 10381 216
= 10380 1
+ 9834 10373
+ 1 10384
+ 339 10375
+ 5 10386
= 10387 8
spec 10072 9844 10073
refl 10385
law 10390
subst 10388 10384 10048 10389 10391
spec 10079 10373 10080
subst 10383 10385 10315 10392 10393
refl 10379
law 10395
subst 10382 10378 10315 10394 10396
spec 10358 10373 10359
subst 10377 10379 10316 10397 10398
* 1 10309
+ 10362 10400
* 5 10312
+ 10365 10402
= 10403 1
+ 10309 10400
+ 10312 10402
= 10406 10356
= 10402 1
+ 52 10121
+ 6406 10123
= 10410 1
+ 1 10121
+ 5 10123
= 10413 8
refl 10412
law 10415
subst 10414 10121 9844 10130 10416
+ 1 10123
= 10410 10418
refl 10409
law 10420
subst 10419 52 1 6468 10421
subst 10411 10412 10373 10417 10422
spec 6475 10039 6476
subst 10408 10409 10373 10423 10424
refl 10405
law 10426
subst 10407 10400 10373 10425 10427
+ 1 10402
= 10403 10429
= 10365 1
+ 8593 10162
+ 8593 10164
= 10433 1
+ 51 10162
+ 51 10164
= 10436 216
refl 10435
law 10438
subst 10437 10162 10039 10191 10439
= 10433 10195
refl 10432
law 10442
subst 10441 8593 51 8608 10443
subst 10434 10435 10309 10440 10444
spec 8615 10039 8616
subst 10431 10432 10309 10445 10446
refl 10401
law 10448
subst 10430 10362 10309 10447 10449
subst 10404 10405 10374 10428 10450
spec 6577 10309 10218
subst 10372 10401 10374 10451 10452
subst 10372 10374 10316 10399 10453
refl 10369
law 10455
subst 10371 10363 10316 10454 10456
+ 1 10366
= 10367 10458
refl 10364
law 10460
subst 10459 10362 10309 10447 10461
subst 10368 10369 10317 10457 10462
* 10311 1
+ 55 6575
= 10464 10465
spec 6578 216 6579
spec 10466 10309 10467
subst 10314 10364 10317 10463 10468
subst 10314 10317 9851 10361 10469
* 193 1
s 10471
* 10308 10472
* 10311 9841
= 10474 10464
= 9841 1
+ 10039 51
+ 10043 51
= 10478 1
+ 51 9834
+ 1 10480
spec 7910 9834 7912
+ 9834 51
+ 1 10483
+ 339 51
+ 5 10485
= 10486 8
= 9906 10243
spec 15 9834 1136
spec 10488 51 10489
refl 10484
law 10491
subst 10487 10483 10480 10490 10492
spec 10079 51 10080
subst 10479 10484 10481 10493 10494
subst 10479 10481 10309 10482 10495
s 10039
= 1 10478
+ 10039 0
s 10499
+ 10043 0
s 10501
= 10502 193
add0 10039
law 10504
refl 10500
law 10506
subst 10503 10499 10039 10505 10507
addS 10039 0
law 10509
subst 10479 10500 10497 10508 10510
refl 10477
law 10512
subst 10498 10477 10497 10511 10513
= 9841 193
= 9840 1
* 216 1
* 6574 5
= 10518 1
+ 55 9834
+ 717 339
= 10521 10243
refl 10520
law 10523
subst 10522 55 1 6978 10524
spec 6577 1 10218
subst 10519 10520 10039 10525 10526
= 9840 64
refl 10471
law 10529
subst 10528 193 216 9084 10530
subst 10516 10517 10039 10527 10531
refl 10472
law 10533
subst 10515 10471 10039 10532 10534
subst 10476 10497 10477 10514 10535
subst 10476 10477 10309 10496 10536
refl 10473
law 10538
subst 10475 10472 10309 10537 10539
* 1 9841
= 9842 10541
s 193
= 9839 1
+ 216 51
+ 6574 51
= 10546 1
+ 51 9065
+ 51 9033
= 10549 216
refl 10548
law 10551
subst 10550 9065 216 9067 10552
spec 8467 51 9061
subst 10547 10548 10308 10553 10554
s 216
= 1 10546
+ 216 0
s 10558
+ 6574 0
s 10560
= 10561 193
add0 216
law 10563
refl 10559
law 10565
subst 10562 10558 216 10564 10566
addS 216 0
law 10568
subst 10547 10559 10556 10567 10569
refl 10545
law 10571
subst 10557 10545 10556 10570 10572
= 9839 193
refl 10543
law 10575
subst 10574 193 216 9084 10576
subst 10544 10556 10545 10573 10577
subst 10544 10545 10308 10555 10578
* 10543 10472
refl 10580
law 10581
subst 10542 10543 10308 10579 10582
subst 9843 10473 10310 10540 10583
subst 9843 10310 9851 10470 10584
subst 9843 9851 9854 10307 10585
subst 9837 193 5 9838 10586
mp 9830 9831 10587
intro 10588
mp 9827 1136 10589
intro 10590
gen 10591
mp 196 9820 10592
intro 10593
dne 10594
intro 10595
gen 10596
mp 347 9818 10597
intro 10598
spec 198 1 1136
= 0 1
imp 10601 89
imp 229 10602
spec 189 0 1136
spec 10603 1 10604
mp 229 10605 1136
subst 2905 1 0 1136 2907
mp 10601 10606 10607
intro 10608
mp 192 10600 10609
intro 10610
gen 10611
mp 338 10599 10612
intro 10613
imp 316 89
all 10615
= 4973 17
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
imp 616 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
* 193 5
spec 300 10627 1136
spec 10626 17 10628
imp 624 89
all 10630
imp 10631 89
spec 10630 1 1136
imp 4980 624
* 381 1
+ 10635 5
= 10636 512
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 1557 10641
imp 10642 89
imp 10643 1566
all 10644
= 309 519
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
imp 307 10650
imp 10651 89
= 519 318
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
imp 307 10657
imp 10658 89
imp 10652 10659
all 10660
all 10661
spec 329 112 1136
spec 10662 17 10663
spec 10645 5 10664
spec 10634 1 10665
mp 316 10666 1136
mp 325 10633 10667
intro 10668
mp 10632 1136 10669
intro 10670
gen 10671
mp 10616 10629 10672
intro 10673
dne 10674
gen 10675
gen 10676
gen 10677
mp 336 10614 10678
intro 10679
mp 315 1136 5103
intro 10681
dne 10682
mp 307 1136 10683
mp 313 1136 1136
intro 10685
intro 10686
mp 315 1136 10687
intro 10688
dne 10689
spec 464 1 1136
= 364 1
= 1 5116
subst 10693 309 127 1136 5127
subst 10692 309 318 5128 10694
mp 319 10691 10695
intro 10696
mp 466 1136 10697
intro 10698
gen 10699
mp 312 10690 10700
intro 10701
dne 10702
mp 322 10684 10703
intro 10704
intro 10705
gen 10706
gen 10707
gen 10708
gen 10709
mp 330 10680 10710
intro 10711
= 289 168
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
imp 287 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 299 10722
all 10723
= 7 168
imp 10725 89
all 10726
imp 10727 89
+ 9821 5
= 10729 0
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
imp 10728 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
ind 299
+ 58 0
= 10741 0
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 220 10746
imp 10747 89
spec 10737 0 1136
mp 220 1136 8998
* 193 0
+ 10751 0
= 10752 0
spec 10743 0 1136
* 6 0
+ 10755 0
= 10756 1
mul0 193
law 10758
add0 10751
law 10760
subst 10757 10751 0 10759 10761
mp 10753 10754 10762
intro 10763
mp 10745 10750 10764
intro 10765
mp 10748 10749 10766
intro 10767
mp 10739 10740 10768
+ 571 5
= 10770 283
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 8079 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
mp 293 1136 1136
intro 10781
intro 10782
mp 295 1136 10783
intro 10784
dne 10785
+ 5168 5
= 10787 561
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
imp 8174 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
= 6 283
imp 10798 89
+ 790 1
= 10800 561
imp 10801 89
all 10802
imp 10803 89
+ 571 168
= 10805 283
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
imp 10804 10810
imp 10811 89
spec 10795 6 1136
imp 9032 89
= 2738 5
imp 10815 89
all 10816
imp 10817 89
imp 10814 10818
imp 4299 10819
spec 210 6 1136
spec 10820 283 10821
mp 4249 10822 1136
mp 10799 10823 1136
mp 10804 1136 10824
+ 288 6
= 10826 168
spec 10807 1 1136
+ 568 168
= 10829 1
s 289
s 5150
= 10832 193
refl 10831
law 10834
subst 10833 289 17 1136 10835
addS 288 5
law 10837
subst 10830 10831 168 10836 10838
mp 10827 10828 10839
intro 10840
mp 10809 10825 10841
intro 10842
mp 10812 10813 10843
intro 10844
mp 10797 1136 10845
intro 10846
+ 571 0
= 10848 283
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
imp 5923 10853
imp 10854 89
spec 10795 0 1136
spec 220 112 1136
mp 5923 1136 10857
* 283 193
+ 10859 0
= 10860 168
spec 10850 193 1136
+ 5598 0
= 10863 1
+ 288 283
= 5438 1
+ 64 1
+ 64 168
= 10867 10868
= 1 561
= 1 168
refl 6
law 10872
subst 10871 6 283 1136 10873
refl 283
law 10875
subst 10870 283 6 10874 10876
+ 58 6
refl 10878
law 10879
subst 10869 6 283 10877 10880
subst 10866 10826 168 10839 10881
mulS 283 1
law 10883
add0 10859
law 10885
subst 10864 10859 10865 10884 10886
subst 10864 10865 168 10882 10887
mp 10861 10862 10888
intro 10889
mp 10852 10858 10890
intro 10891
mp 10855 10856 10892
intro 10893
mp 10797 1136 10894
intro 10895
mp 10799 10847 10896
intro 10897
dne 10898
mp 10797 1136 10899
intro 10900
gen 10901
mp 292 10786 10902
intro 10903
dne 10904
intro 10905
mp 295 1136 5327
intro 10907
dne 10908
mp 287 10906 10909
mp 10780 1136 10910
intro 10911
gen 10912
mp 298 1136 10913
intro 10914
dne 10915
intro 10916
gen 10917
mp 10724 10769 10918
gen 10919
mp 301 10712 10920
intro 10921
= 8 283
imp 10923 89
all 10924
imp 10925 89
imp 10926 268
imp 229 10927
all 10928
imp 10929 272
imp 10930 89
imp 10931 89
imp 229 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 280 10937
all 10938
= 8 0
imp 10940 89
all 10941
imp 10942 89
imp 10943 268
imp 229 10944
all 10945
imp 10946 200
imp 10947 89
imp 10948 89
imp 229 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
ind 280
= 59 168
imp 10956 89
all 10957
imp 10958 89
imp 10943 10959
imp 229 10960
all 10961
imp 102 89
imp 10962 10963
imp 10964 89
imp 10965 89
imp 220 10966
imp 10967 89
spec 10952 193 1136
= 216 0
imp 10970 89
all 10971
imp 10972 89
spec 181 0 1136
imp 108 229
imp 225 10975
all 10976
spec 125 51 1136
spec 10977 1 10978
spec 10976 0 10979
mp 229 10980 1136
mp 10943 10981 1136
mp 10973 10974 10982
intro 10983
dne 10984
intro 10985
intro 10986
gen 10987
mp 10962 1136 10988
mp 102 10989 4955
intro 10990
mp 10965 10750 10991
intro 10992
mp 10968 10969 10993
intro 10994
mp 10954 10955 10995
= 8 561
imp 10997 89
all 10998
imp 10999 89
imp 11000 268
imp 229 11001
all 11002
imp 635 89
imp 11003 11004
imp 11005 89
imp 11006 89
imp 229 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
* 5 168
= 216 11013
imp 11014 89
all 11015
imp 11016 89
* 17 283
= 59 11018
imp 11019 89
all 11020
imp 11021 89
imp 10926 11022
imp 229 11023
all 11024
= 113 11013
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
imp 11025 11030
imp 11031 89
imp 11032 89
imp 11017 11033
imp 11034 89
spec 11010 10285 1136
= 216 168
imp 11037 89
all 11038
imp 11039 89
spec 236 1 1136
spec 235 6 11041
mp 229 11042 1136
spec 220 5 1136
mp 11040 11043 11044
mp 11017 1136 11045
imp 10871 89
= 70 112
imp 11048 89
all 11049
imp 11050 89
= 70 148
imp 11052 89
all 11053
imp 11054 89
imp 11051 11055
spec 249 1 1136
spec 248 5 11057
spec 11056 168 11058
imp 363 416
imp 229 11060
spec 11061 1 1136
mp 229 11062 1136
spec 251 17 2857
spec 209 168 2855
mp 10926 11065 1136
mp 11047 11066 1136
mp 287 11064 11067
mp 264 11063 11068
mp 268 11059 11069
mp 11022 1136 11070
intro 11071
= 64 11013
spec 11020 5 1136
= 8421 11018
subst 2905 1 168 1136 2907
* 1 283
= 288 11077
spec 66 168 1136
spec 11078 5 11079
subst 11075 168 1 11076 11080
mp 11073 11074 11081
intro 11082
mp 11022 1136 11083
intro 11084
mp 11047 11072 11085
intro 11086
dne 11087
intro 11088
intro 11089
gen 11090
mp 11025 1136 11091
= 8 11013
imp 11093 89
all 11094
imp 11095 89
spec 4004 1 4005
spec 5864 10285 11097
mp 121 11098 1136
spec 259 1 1136
spec 258 6 11100
mp 11040 11101 11044
mp 11096 11099 11102
mp 11029 11092 11103
intro 11104
mp 11032 11046 11105
intro 11106
mp 11035 11036 11107
intro 11108
intro 11109
mp 121 1136 1136
intro 11111
intro 11112
mp 273 1136 11113
intro 11114
dne 11115
mp 121 11110 11116
intro 11117
mp 271 1136 1136
intro 11119
intro 11120
mp 273 1136 11121
intro 11122
dne 11123
mp 271 11118 11124
intro 11125
mp 274 1136 1136
intro 11127
intro 11128
mp 276 1136 11129
intro 11130
dne 11131
mp 274 11126 11132
intro 11133
mp 276 1136 4206
intro 11135
dne 11136
mp 229 11134 11137
intro 11138
mp 277 11139 1136
mp 11012 1136 11140
intro 11141
gen 11142
mp 279 1136 11143
intro 11144
dne 11145
intro 11146
gen 11147
mp 10939 10996 11148
gen 11149
mp 282 10922 11150
intro 11151
+ 6409 1
= 11153 69
imp 11154 89
all 11155
imp 11156 89
= 25 6409
imp 11158 89
all 11159
imp 11160 89
= 113 7262
imp 11162 89
all 11163
imp 11164 89
+ 7262 1
= 11166 5
imp 11167 89
all 11168
imp 11169 89
imp 11170 121
imp 11165 11171
spec 5865 6406 5866
spec 11172 59 11173
= 5 6406
spec 5709 6406 5710
= 1 6409
refl 6406
law 11178
subst 11177 6406 5 6432 11179
mp 11175 11176 11180
mp 11161 11174 11181
= 11166 148
imp 11183 89
all 11184
imp 11185 89
imp 229 11186
imp 8105 11187
= 147 7273
imp 11189 89
all 11190
imp 11191 89
imp 108 11192
imp 5915 11193
all 11194
= 3708 112
imp 11196 89
all 11197
imp 11198 89
* 364 17
+ 11200 1
= 11201 148
imp 11202 89
all 11203
imp 11204 89
imp 108 11205
imp 11199 11206
all 11207
all 11208
spec 157 5 1136
spec 11209 5 11210
spec 11195 51 11211
spec 11188 1 11212
mp 4241 11213 4243
mp 229 11214 1136
mp 11157 11182 11215
intro 11216
gen 11217
gen 11218
mp 260 11152 11219
intro 11220
+ 9035 1
= 11222 9033
imp 11223 89
all 11224
imp 11225 89
= 7140 18
imp 11227 89
all 11228
imp 11229 89
imp 11230 5862
all 11231
spec 166 5 1136
spec 11232 1 11233
spec 164 51 11234
= 169 9033
imp 11236 89
all 11237
imp 11238 89
= 11222 168
imp 11240 89
all 11241
imp 11242 89
+ 7425 1
= 11244 283
imp 11245 89
all 11246
imp 11247 89
= 11244 5
imp 11249 89
all 11250
imp 11251 89
imp 4299 11252
imp 11248 11253
+ 6587 1
= 11255 17
imp 11256 89
all 11257
imp 11258 89
= 11255 5
imp 11260 89
all 11261
imp 11262 89
imp 108 11263
imp 11259 11264
all 11265
spec 125 9033 1136
spec 11266 6 11267
spec 11254 9065 11268
= 9033 6
imp 9037 11252
spec 110 9033 1136
spec 11271 6 11272
subst 10871 6 6574 9054 10873
subst 9037 6574 6 11274 9034
mp 11270 11273 11275
mp 11243 11269 11276
= 7 9033
imp 11278 89
all 11279
imp 11280 89
= 665 168
imp 11282 89
all 11283
imp 11284 89
imp 186 4299
imp 11285 11286
spec 4308 193 4309
spec 11287 9065 11288
mp 173 11289 1136
= 193 9065
imp 9064 186
spec 110 193 1136
spec 11292 9065 11293
subst 9068 9065 216 9067 9082
subst 9064 216 9065 11295 9084
mp 11291 11294 11296
mp 11281 11290 11297
mp 11239 11277 11298
mp 11226 11235 11299
intro 11300
gen 11301
gen 11302
mp 253 11221 11303
intro 11304
= 6919 348
imp 11306 89
all 11307
imp 11308 89
* 112 64
= 11310 69
spec 11307 64 1136
* 127 7072
= 11313 1
* 238 5
* 7273 17
= 11316 8421
refl 11315
law 11318
subst 11317 238 17 1136 11319
= 1 11316
spec 7782 1 7783
spec 7308 5 11322
subst 11321 11315 11310 11323 11319
subst 11314 11315 69 11320 11324
mp 11311 11312 11325
intro 11326
mp 11309 1136 11327
intro 11328
gen 11329
mp 241 1136 11330
intro 11331
dne 11332
intro 11333
gen 11334
gen 11335
gen 11336
mp 250 11305 11337
intro 11338
+ 8593 1
= 11340 69
imp 11341 89
all 11342
imp 11343 89
= 216 8593
imp 11345 89
all 11346
imp 11347 89
= 11340 5
imp 11349 89
all 11350
imp 11351 89
imp 11352 229
imp 11348 11353
spec 10977 8593 10978
spec 11354 59 11355
= 51 8593
= 51 1
imp 11358 229
spec 110 51 1136
spec 11359 8593 11360
= 1 8593
refl 8593
law 11363
subst 11362 8593 51 8608 11364
mp 11357 11361 11365
mp 11348 11356 11366
= 11340 148
imp 11368 89
all 11369
imp 11370 89
imp 229 11371
imp 493 11372
= 5934 7273
imp 11374 89
all 11375
imp 11376 89
imp 108 11377
imp 359 11378
all 11379
spec 5949 5 5950
spec 11380 51 11381
spec 11373 1 11382
mp 225 11383 1136
mp 229 11384 1136
mp 11344 11367 11385
intro 11386
intro 11387
gen 11388
gen 11389
mp 237 11339 11390
intro 11391
imp 97 220
spec 175 0 1136
spec 11393 1 11394
mp 97 11395 8061
gen 11396
mp 221 11392 11397
intro 11398
spec 4308 1 4309
spec 8055 5 11400
spec 4681 1 4682
mp 108 11402 1136
mp 187 11403 1136
mp 186 11401 11404
mp 204 11405 1136
mp 4290 4291 11406
intro 11407
dne 11408
intro 11409
intro 11410
gen 11411
gen 11412
mp 215 11399 11413
intro 11414
mp 192 10600 1136
= 562 112
imp 11417 89
all 11418
imp 11419 89
spec 11418 1 1136
+ 561 5
= 11422 1
= 1 133
refl 135
law 11425
subst 11424 135 17 1136 11426
subst 6223 17 135 11427 6230
= 11422 128
+ 51 4011
+ 112 193
+ 127 6
= 1 11432
= 11432 1
+ 112 216
+ 127 6574
= 11436 1
+ 51 113
+ 51 3813
= 11439 216
spec 6812 1 6813
refl 11438
law 11442
subst 11440 113 4011 11441 11443
+ 127 216
+ 51 128
= 11445 11446
spec 6824 51 6825
spec 11447 1 11448
subst 11437 11438 11430 11444 11449
= 11432 128
refl 11431
law 11452
subst 11451 193 216 9084 11453
subst 11434 11435 11430 11450 11454
subst 11433 11431 11430 11455 11453
+ 7217 1
+ 6555 5
= 11458 1
+ 6555 1
= 11460 11446
spec 8468 112 8469
spec 11461 1 11462
subst 11459 11438 11430 11444 11463
= 11422 13
refl 665
law 11466
subst 11465 283 7217 7443 11467
subst 11423 11457 11430 11464 11468
subst 11423 11430 11431 11456 11469
subst 11429 193 5 9838 11470
subst 11423 135 17 11428 11471
mp 8050 11421 11472
intro 11473
mp 11420 1136 11474
intro 11475
gen 11476
mp 196 11416 11477
intro 11478
dne 11479
mp 8053 1136 11480
intro 11481
= 112 1
= 112 113
= 1 7429
refl 9040
law 11486
subst 11485 9040 17 9455 11487
subst 11484 0 1 10607 11488
subst 11483 25 5 1136 11489
mp 37 1136 11490
intro 11491
dne 11492
mp 8053 1136 11493
intro 11494
mp 192 11482 11495
intro 11496
dne 11497
mp 8053 1136 11498
intro 11499
gen 11500
mp 107 1136 11501
intro 11502
dne 11503
intro 11504
intro 11505
gen 11506
gen 11507
mp 211 11415 11508
intro 11509
imp 186 89
= 8 168
imp 11512 89
all 11513
imp 11514 89
imp 11511 11515
all 11516
imp 206 11517
all 11518
imp 97 89
imp 11520 10943
all 11521
ind 206
mp 97 1136 8061
intro 11524
dne 11525
intro 11526
gen 11527
mp 11522 11523 11528
= 25 283
imp 11530 89
all 11531
imp 11532 89
spec 175 1 1136
spec 174 17 11534
imp 11004 363
spec 11536 1 1136
= 562 6
imp 11538 89
all 11539
imp 11540 89
imp 635 11541
spec 175 17 1136
spec 11542 1 11543
mp 121 11544 1136
subst 2786 193 5 9838 11545
mp 8053 1136 11546
intro 11547
mp 272 11537 11548
mp 264 11535 11549
subst 11000 193 5 9838 11550
mp 11533 1136 11551
intro 11552
gen 11553
mp 196 11416 11554
intro 11555
dne 11556
mp 11515 1136 11557
intro 11558
spec 97 6 1136
subst 10926 0 1 10607 11560
mp 11515 1136 11561
intro 11562
mp 192 11559 11563
intro 11564
dne 11565
intro 11566
gen 11567
intro 11568
gen 11569
mp 11519 11529 11570
mp 207 11510 11571
intro 11572
= 193 0
imp 11574 89
= 6 193
imp 11576 89
all 11577
imp 11578 89
imp 11575 11579
imp 198 11580
all 11581
= 0 0
imp 11583 89
= 0 193
imp 11585 89
all 11586
imp 11587 89
imp 11584 11588
ind 198
refl 0
law 11591
mp 11583 1136 11592
intro 11593
dne 11594
intro 11595
mp 11589 11590 11596
= 193 193
spec 11577 1 1136
refl 193
law 11600
mp 11598 11599 11601
intro 11602
intro 11603
intro 11604
gen 11605
mp 11582 11597 11606
mp 199 11573 11607
intro 11608
mp 186 11401 1136
spec 110 1 1136
spec 109 5 11611
subst 4712 5 1 1136 4714
mp 2905 11612 11613
mp 204 11610 11614
mp 4290 4291 11615
intro 11616
intro 11617
gen 11618
gen 11619
mp 190 11609 11620
intro 11621
nz 1
law 11623
+ 5 193
= 11625 9038
+ 1 6
= 11627 9070
= 6 0
imp 11628 11629
+ 1 168
= 11631 13
= 168 5
imp 11632 11633
all 11634
spec 46 193 1136
spec 11635 0 11636
spec 11630 5 11637
+ 17 6
= 11639 1
= 1 9040
refl 9038
law 11642
subst 11641 9038 5 9044 11643
subst 9016 5 9038 11644 1136
+ 17 6574
= 11646 1
+ 17 216
= 11648 9026
spec 6665 51 6666
spec 11649 1 11650
subst 11647 7909 9013 9024 11651
= 11639 25
refl 11625
law 11654
subst 11653 193 216 9084 11655
subst 11640 7908 9013 11652 11656
subst 11640 9013 7 9059 11657
subst 11640 7 9038 11645 11658
mp 11626 11638 11659
mp 11574 11624 11660
mp 89 1136 11661
intro 11662
gen 11663
mp 179 1136 11664
intro 11665
dne 11666
intro 11667
gen 11668
mp 182 11622 11669
intro 11670
spec 11283 1 1136
+ 283 5
= 11673 193
= 1 135
refl 25
law 11676
subst 11675 25 5 1136 11677
subst 4712 5 25 11678 4714
= 11673 1
+ 51 42
s 25
= 1 2648
= 2648 1
+ 42 51
+ 5 112
+ 11686 51
= 11687 1
+ 1 9017
spec 7910 17 7912
+ 1 9035
+ 5 7425
= 11692 8
refl 11691
law 11694
subst 11693 9035 9017 9450 11695
+ 11686 1
= 11697 6663
spec 22 17 6355
spec 11698 51 11699
subst 11688 11691 11689 11696 11700
subst 11688 11689 11681 11690 11701
s 42
= 1 11687
+ 42 0
s 11705
+ 11686 0
s 11707
= 11708 193
add0 42
law 11710
refl 11706
law 11712
subst 11709 11705 42 11711 11713
addS 42 0
law 11715
subst 11688 11706 11703 11714 11716
refl 11685
law 11718
subst 11704 11685 11703 11717 11719
= 2648 193
spec 4012 1 4013
refl 11682
law 11723
subst 11721 25 42 11722 11724
subst 11684 11703 11685 11720 11725
subst 11684 11685 11681 11702 11726
subst 11683 11682 11681 11727 11724
+ 7217 5
= 11729 1
+ 51 135
= 11731 216
refl 9026
law 11733
subst 11732 25 42 11722 11734
= 11457 11438
spec 8468 17 8469
spec 11736 1 11737
subst 11730 9026 11681 11735 11738
= 11673 13
refl 169
law 11741
subst 11740 168 9017 9465 11742
subst 11680 9025 11681 11739 11743
subst 11680 11681 11682 11728 11744
subst 11674 25 5 11679 11745
mp 170 11672 11746
intro 11747
mp 11285 1136 11748
intro 11749
gen 11750
mp 107 1136 11751
intro 11752
dne 11753
intro 11754
gen 11755
gen 11756
mp 176 11671 11757
intro 11758
spec 130 1 1136
+ 113 5
= 11761 18
= 7140 113
= 3813 112
imp 11763 11764
= 3655 8
= 3654 5
imp 11766 11767
all 11768
spec 40 113 1136
spec 11769 17 11770
spec 11765 5 11771
+ 3813 17
= 11773 1
+ 1 11686
+ 133 5
= 1 11776
= 11776 1
+ 17 127
+ 11779 5
= 11780 1
+ 5 4011
spec 32 112 6681
+ 17 3813
= 11784 25
refl 6663
law 11786
subst 11785 113 4011 11441 11787
+ 11779 1
+ 17 128
= 11789 11790
spec 6312 112 6313
spec 11791 1 11792
subst 11781 6663 11782 11788 11793
subst 11781 11782 11775 11783 11794
= 11776 13
spec 6812 5 6813
refl 159
law 11798
subst 11796 135 11686 11797 11799
subst 11778 11697 11775 11795 11800
subst 11777 159 11775 11801 11799
+ 4011 5
+ 5 127
+ 11804 17
= 11805 1
+ 1 135
+ 5 133
= 11808 8
refl 11807
law 11810
subst 11809 135 11686 11797 11811
+ 11804 1
= 11813 6833
spec 22 112 6355
spec 11814 5 11815
subst 11806 11807 11775 11812 11816
= 11773 42
refl 11761
law 11819
subst 11818 113 4011 11441 11820
subst 11774 11803 11775 11817 11821
subst 11774 11775 159 11802 11822
subst 11774 159 18 1136 11823
mp 11762 11772 11824
mp 114 11760 11825
intro 11826
mp 132 1136 11827
intro 11828
gen 11829
mp 162 1136 11830
intro 11831
dne 11832
intro 11833
gen 11834
gen 11835
gen 11836
mp 167 11759 11837
intro 11838
* 364 112
+ 11840 1
= 11841 146
imp 11842 89
all 11843
imp 11844 89
* 512 127
+ 11846 1
= 11847 11840
imp 11848 89
all 11849
imp 11850 89
+ 7048 6919
+ 11840 11852
= 11853 146
spec 11849 11852 1136
+ 7073 64
+ 11846 11856
= 11857 7566
= 1 6193
refl 475
law 11860
subst 11859 475 127 1136 11861
subst 5118 127 475 11862 5120
* 6193 5
+ 7073 11864
+ 11846 11865
* 6193 1
= 11866 11867
= 1 3813
refl 113
law 11870
subst 11869 113 17 1136 11871
subst 6223 17 113 11872 6230
= 11866 1
+ 7048 7188
+ 6236 11875
+ 64 11876
* 475 113
* 6193 3813
= 1 11879
= 11879 1
+ 5 364
* 11882 4011
+ 17 512
* 11884 11804
= 11885 1
+ 64 7048
+ 6236 7188
+ 11887 11888
+ 7072 7073
* 127 512
+ 6255 11891
+ 11890 11892
= 11893 1
+ 7048 11888
+ 64 11895
+ 7073 11892
+ 7072 11897
= 11898 7091
+ 7073 6282
+ 6255 8453
= 11900 11901
spec 9509 6236 9510
spec 11902 7188 11903
refl 11896
law 11905
subst 11899 11895 11876 11904 11906
+ 11890 1
+ 7072 8453
= 11908 11909
spec 7208 7048 7209
spec 11910 11888 11911
subst 11894 11896 11877 11907 11912
* 5 4011
* 364 4011
+ 11914 11915
* 17 11804
* 512 11804
+ 11917 11918
= 11919 1
+ 11887 11915
+ 11890 11918
= 11922 11908
= 11918 1
+ 6571 11840
+ 6892 11846
= 11926 1
+ 6236 11840
+ 6255 11846
= 11929 6282
spec 6899 112 6900
refl 11928
law 11932
subst 11930 11840 7188 11931 11933
+ 1 11846
= 11926 11935
refl 11925
law 11937
subst 11936 6571 6236 6901 11938
subst 11927 11928 11888 11934 11939
* 512 8
+ 6892 6898
= 11941 11942
* 519 8
* 519 5
+ 11945 9653
= 11944 11946
all 11947
spec 74 364 1136
spec 11948 1 11949
spec 11943 112 11950
subst 11924 11925 11888 11940 11951
refl 11921
law 11953
subst 11923 11915 11888 11952 11954
+ 1 11918
= 11919 11956
= 11917 1
+ 59 7048
+ 69 7073
= 11960 9329
refl 11959
law 11962
subst 11961 59 64 8513 11963
spec 6423 1 6424
spec 72 112 11965
subst 11958 11959 11887 11964 11966
refl 11916
law 11968
subst 11957 11914 11887 11967 11969
subst 11920 11921 11889 11955 11970
* 11884 1
+ 70 6898
= 11972 11973
* 135 1
+ 238 59
= 11975 11976
all 11977
spec 80 5 1136
spec 11978 364 11979
spec 11974 4011 11980
subst 11886 11916 11889 11971 11981
subst 11886 11889 11877 11913 11982
* 11882 113
* 11884 3813
= 11985 11972
refl 11984
law 11987
subst 11986 113 4011 11441 11988
* 1 3813
= 11879 11990
spec 6517 5 6518
refl 11878
law 11993
subst 11991 475 11882 11992 11994
subst 11881 11984 11883 11989 11995
subst 11881 11883 11877 11983 11996
subst 11880 11878 11877 11997 11994
+ 6236 7048
+ 64 11999
+ 7188 12000
+ 6255 7073
+ 7072 12002
+ 11891 12003
= 12004 1
+ 7188 11999
+ 64 12006
+ 11891 12002
+ 7072 12008
= 12009 7091
= 12008 1
+ 7188 7048
+ 6236 12012
+ 11891 7073
+ 6255 12014
= 12015 6282
+ 11891 1
+ 1 11891
= 12017 12018
spec 15 7188 1136
spec 12019 7048 12020
refl 12013
law 12022
subst 12016 12012 11875 12021 12023
+ 11891 6282
+ 6255 12017
= 12025 12026
* 364 519
+ 12028 8
+ 12028 1
+ 5 12030
= 12029 12031
all 12032
spec 34 7188 1136
spec 12033 6236 12034
spec 12027 7048 12035
subst 12011 12013 11876 12024 12036
refl 12007
law 12038
subst 12010 12006 11876 12037 12039
+ 11891 7091
+ 7072 12017
= 12041 12042
spec 12033 64 12034
spec 12043 11999 12044
subst 12005 12007 11877 12040 12045
* 475 1
+ 7048 12047
+ 7188 12048
+ 11891 11865
= 12050 12017
= 11865 1
+ 64 6236
+ 7048 12053
+ 7072 6255
+ 7073 12055
= 12056 1
+ 7048 6236
+ 64 12058
+ 7073 6255
+ 7072 12060
= 12061 7091
spec 9330 6236 9331
refl 12059
law 12064
subst 12062 12058 11999 12063 12065
+ 7073 7091
= 12067 11909
spec 9509 64 9510
spec 12068 6236 12069
subst 12057 12059 12000 12066 12070
= 11865 8453
= 11864 1
* 11882 1
* 11884 5
= 12075 1
+ 59 6571
+ 69 6892
= 12078 1
+ 64 6571
+ 7072 6892
= 12081 7091
refl 12080
law 12083
subst 12082 6571 6236 6901 12084
= 12078 6905
refl 12077
law 12087
subst 12086 59 64 8513 12088
subst 12079 12080 12053 12085 12089
spec 11974 1 11980
subst 12076 12077 12053 12090 12091
= 11864 64
refl 12047
law 12094
subst 12093 475 11882 11992 12095
subst 12073 12074 12053 12092 12096
refl 12048
law 12098
subst 12072 12047 12053 12097 12099
subst 12052 12054 12000 12071 12100
refl 12049
law 12102
subst 12051 12048 12000 12101 12103
+ 1 11865
= 11866 12105
+ 11840 12048
refl 12107
law 12108
subst 12106 11840 7188 11931 12109
subst 11874 12049 12001 12104 12110
subst 11874 12001 11877 12046 12111
subst 11874 11877 11878 11998 12112
subst 11868 113 17 11873 12113
subst 11858 475 127 11863 12114
mp 11854 11855 12115
intro 12116
mp 11851 1136 12117
intro 12118
gen 12119
mp 116 1136 12120
intro 12121
dne 12122
mp 11845 1136 12123
intro 12124
gen 12125
mp 131 1136 12126
intro 12127
dne 12128
intro 12129
intro 12130
gen 12131
gen 12132
gen 12133
gen 12134
mp 158 11839 12135
intro 12136
+ 364 112
+ 12138 1
= 12139 133
imp 12140 89
all 12141
imp 12142 89
+ 512 127
+ 12144 1
= 12145 12138
imp 12146 89
all 12147
imp 12148 89
+ 12138 8
= 12150 133
spec 12147 8 1136
+ 12144 18
= 12153 4011
+ 6193 1
= 12153 12155
= 12153 1
+ 112 364
+ 5 12158
+ 1 12159
+ 475 113
+ 6193 3813
= 1 12162
= 12162 1
+ 11882 4011
+ 11884 11804
= 12166 1
+ 1 12158
+ 5 12168
spec 32 12158 6681
+ 364 4011
+ 5 12171
+ 512 11804
+ 17 12173
= 12174 25
= 12173 1
+ 1 12138
+ 5 12144
= 12178 8
spec 6517 112 6518
refl 12177
law 12181
subst 12179 12138 12158 12180 12182
+ 512 8
+ 5 3720
= 12184 12185
+ 519 8
+ 5 3735
= 12187 12188
all 12189
spec 34 364 1136
spec 12190 1 12191
spec 12186 112 12192
subst 12176 12177 12168 12183 12193
refl 12172
law 12195
subst 12175 12171 12168 12194 12196
+ 11884 1
+ 17 3720
= 12198 12199
spec 6312 364 6313
spec 12200 4011 12201
subst 12167 12172 12169 12197 12202
subst 12167 12169 12160 12170 12203
+ 11882 113
+ 11884 3813
= 12206 12198
refl 12205
law 12208
subst 12207 113 4011 11441 12209
+ 1 3813
= 12162 12211
refl 12161
law 12213
subst 12212 475 11882 11992 12214
subst 12164 12205 12165 12210 12215
subst 12164 12165 12160 12204 12216
subst 12163 12161 12160 12217 12214
+ 12158 13
+ 127 512
+ 12220 6364
= 12221 1
+ 1 11882
+ 112 12223
+ 5 11884
+ 127 12225
= 12226 1
+ 112 11882
+ 1 12228
+ 127 11884
+ 5 12230
= 12231 8
+ 127 25
= 12233 11790
spec 6824 5 6825
spec 12234 364 12235
refl 12229
law 12237
subst 12232 12228 12159 12236 12238
spec 6834 11882 6835
subst 12227 12229 12160 12239 12240
+ 364 13
+ 112 12242
+ 512 6364
+ 127 12244
= 12245 128
= 12244 1
+ 1 475
+ 5 6193
= 12249 8
refl 12248
law 12251
subst 12250 475 11882 11992 12252
spec 12186 5 12192
subst 12247 12248 12223 12253 12254
refl 12243
law 12256
subst 12246 12242 12223 12255 12257
+ 12220 1
+ 127 3720
= 12259 12260
+ 475 1
= 12262 6821
all 12263
spec 23 112 1136
spec 12264 364 12265
spec 12261 13 12266
subst 12222 12243 12224 12258 12267
subst 12222 12224 12160 12241 12268
+ 12158 8
+ 12220 18
= 12271 12259
refl 12270
law 12273
subst 12272 8 13 6623 12274
+ 1 18
= 12153 12276
refl 12150
law 12278
subst 12277 12138 12158 12180 12279
subst 12157 12270 12219 12275 12280
subst 12157 12219 12160 12269 12281
subst 12157 12160 12161 12218 12282
subst 12156 113 17 11873 12283
subst 12154 475 127 11863 12284
mp 12151 12152 12285
intro 12286
mp 12149 1136 12287
intro 12288
gen 12289
mp 116 1136 12290
intro 12291
dne 12292
mp 12143 1136 12293
intro 12294
gen 12295
mp 131 1136 12296
intro 12297
dne 12298
intro 12299
intro 12300
gen 12301
gen 12302
gen 12303
gen 12304
mp 145 12137 12305
intro 12306
= 6832 17
spec 11197 8 1136
+ 364 18
= 12310 1
= 12310 13
= 1 3654
subst 12313 3813 112 1136 3820
refl 112
law 12315
subst 8252 112 3813 12314 12316
+ 1 11804
+ 3654 5
= 1 12319
= 12319 1
+ 4008 5
= 12322 1
+ 5 5152
spec 32 127 6681
+ 17 475
= 12326 25
spec 6588 1 6589
refl 6833
law 12329
subst 12327 128 5152 12328 12330
+ 4008 1
+ 17 3708
= 12332 12333
spec 6312 127 6313
spec 12334 1 12335
subst 12323 6833 12324 12331 12336
subst 12323 12324 12318 12325 12337
= 12319 13
spec 6588 5 6589
refl 7140
law 12341
subst 12339 3813 11804 12340 12342
subst 12321 11813 12318 12338 12343
subst 12320 7140 12318 12344 12342
+ 127 13
+ 364 6364
= 12347 1
+ 5 3654
= 12349 8
refl 12211
law 12351
subst 12350 3813 11804 12340 12352
all 12186
spec 34 127 1136
spec 12354 1 12355
spec 6823 5 12356
subst 12348 12211 12318 12353 12357
= 12310 3708
refl 6832
law 12360
subst 12359 8 13 6623 12361
subst 12311 12346 12318 12358 12362
subst 12311 12318 7140 12345 12363
subst 12312 3813 112 12317 12364
subst 12311 113 17 11873 12365
mp 12308 12309 12366
intro 12367
mp 11199 1136 12368
intro 12369
gen 12370
mp 116 1136 12371
intro 12372
dne 12373
mp 5862 1136 12374
intro 12375
gen 12376
mp 116 1136 12377
intro 12378
dne 12379
intro 12380
intro 12381
gen 12382
gen 12383
gen 12384
mp 126 12307 12385
intro 12386
= 9038 1
spec 106 0 1136
= 9040 1
subst 12390 5 1 1136 9044
mp 12388 12389 12391
intro 12392
intro 12393
gen 12394
gen 12395
mp 111 12387 12396
intro 12397
= 9065 193
spec 100 51 1136
= 1 6
subst 12401 193 216 9084 11601
subst 9069 216 193 12402 9067
mp 12399 12400 12403
intro 12404
gen 12405
mp 103 12398 12406
intro 12407
spec 95 1 1136
spec 3 1 1136
mp 3 12409 12410
intro 12411
gen 12412
mp 98 12408 12413
intro 12414
= 9070 1
spec 90 0 1136
mp 12416 12417 9074
intro 12418
gen 12419
mp 93 12415 12420
intro 12421
* 69 193
* 5 193
* 17 12424
= 12423 12425
imp 84 12426
all 12427
* 59 0
* 1 0
* 5 12430
= 12429 12431
ind 84
* 69 0
= 12434 1
* 5 0
* 17 0
= 12437 70
= 1 12436
mul0 1
law 12440
refl 12430
law 12442
subst 12439 12430 0 12441 12443
refl 12436
law 12445
subst 12438 0 12430 12444 12446
= 1 12437
mul0 5
law 12449
subst 12448 12436 0 12450 12446
subst 10601 12436 12431 12447 12451
mul0 59
law 12453
subst 12435 0 12431 12452 12454
mp 12432 12433 12455
* 348 6
= 12457 1
+ 82 69
* 348 5
+ 12460 348
= 12461 1
+ 83 69
+ 9760 348
= 12464 1
+ 59 5
* 17 12466
+ 69 17
* 112 12468
= 12469 238
* 17 6
= 1 12471
mulS 5 1
law 12473
refl 12424
law 12475
subst 12472 12424 12466 12474 12476
refl 12467
law 12478
subst 12470 12466 12424 12477 12479
= 1 12469
+ 69 1
* 112 12482
+ 9760 238
= 12483 12484
spec 7276 59 7277
spec 12485 5 12486
subst 12481 12467 12463 12487 12479
subst 12465 12467 12425 12480 12488
= 12461 8818
refl 12459
law 12491
subst 12490 82 83 1136 12492
subst 12462 12463 12425 12489 12493
mulS 69 1
law 12495
subst 12458 12459 12425 12494 12496
intro 12497
gen 12498
mp 12428 12456 12499
gen 12500
gen 12501
mp 87 12422 12502
intro 12503
* 1614 5
= 12505 1
* 1 18
* 5 1614
= 12508 1
+ 8421 64
+ 7048 7072
= 12511 1
+ 70 64
+ 148 7072
+ 148 1
= 12514 12515
spec 66 1 1136
spec 65 5 12517
refl 12513
law 12519
subst 12516 64 59 12518 12520
+ 1 7072
= 12511 12522
spec 65 17 12517
refl 12510
law 12525
subst 12523 8421 70 12524 12526
subst 12512 12513 77 12521 12527
* 5 113
+ 7048 59
= 12529 12530
spec 73 17 6460
spec 12531 5 12532
subst 12509 12510 77 12528 12533
* 1614 1
* 1 1614
= 12535 12536
spec 66 18 1136
spec 12537 1 12538
subst 12506 12507 77 12534 12539
gen 12540
gen 12541
gen 12542
mp 81 12504 12543
intro 12544
* 17 11625
* 17 193
+ 69 12547
= 12546 12548
imp 72 12549
all 12550
* 5 9070
+ 59 12436
= 12552 12553
ind 72
* 17 9038
= 12556 1
= 69 1
+ 59 0
+ 69 0
= 12560 12482
refl 12559
law 12562
subst 12561 0 12436 12451 12563
= 1 12560
add0 59
law 12566
subst 12565 12559 59 12567 12563
subst 12558 12559 12553 12564 12568
= 12556 70
refl 12552
law 12571
subst 12570 9070 1 9074 12572
subst 12557 59 12553 12569 12573
mp 12554 12555 12574
* 112 11639
= 12576 1
* 17 9
* 112 1093
= 12579 1
+ 68 17
* 112 18
+ 12582 112
= 12583 1
+ 71 17
+ 348 148
+ 12586 112
= 12587 1
+ 70 17
+ 69 12589
+ 148 112
+ 348 12591
= 12592 887
* 112 6
= 1 12594
mulS 17 1
law 12596
refl 12547
law 12598
subst 12595 12547 12589 12597 12599
refl 12590
law 12601
subst 12593 12589 12547 12600 12602
+ 12586 1
+ 348 12515
= 12604 12605
+ 7043 5
+ 12607 1
+ 7043 8
= 12608 12609
all 12610
spec 23 69 1136
spec 12611 70 12612
spec 12606 17 12613
subst 12588 12590 12548 12603 12614
= 12583 4011
refl 12581
law 12617
subst 12616 68 71 1136 12618
subst 12584 12585 12548 12615 12619
mulS 17 8
law 12621
subst 12580 12581 12548 12620 12622
= 12576 238
addS 5 1
law 12625
refl 12546
law 12627
subst 12624 11625 9 12626 12628
subst 12577 12578 12548 12623 12629
intro 12630
gen 12631
mp 12551 12575 12632
gen 12633
gen 12634
mp 75 12545 12635
intro 12636
= 12424 10627
imp 65 12638
all 12639
= 12430 48
ind 65
= 12436 1
* 0 5
= 1 12644
spec 49 1 1136
refl 48
law 12647
subst 12645 48 0 12646 12648
subst 12643 0 48 12649 12441
mp 12641 12642 12650
= 12471 1
= 12468 1
+ 64 5
* 6 17
= 1 12655
spec 62 1 1136
spec 61 5 12657
refl 10627
law 12659
subst 12656 10627 12654 12658 12660
= 12468 42
refl 12466
law 12663
subst 12662 59 64 1136 12664
subst 12653 12654 10627 12661 12665
subst 12652 12466 10627 12666 12474
intro 12667
gen 12668
mp 12640 12651 12669
gen 12670
mp 67 12637 12671
intro 12672
* 6 193
+ 12424 193
= 12674 12675
imp 61 12676
all 12677
+ 12430 0
= 10751 12679
ind 61
= 10755 1
+ 12436 0
= 1 12683
add0 12430
law 12685
refl 12679
law 12687
subst 12684 12679 12430 12686 12688
subst 10601 12430 12679 12689 12444
subst 12682 0 12679 12690 10759
mp 12680 12681 12691
* 168 6
= 12693 1
+ 787 168
= 12695 1
+ 60 6
+ 69 5
+ 12698 168
= 12699 1
+ 60 5
s 12701
+ 12698 17
s 12703
= 12704 1
+ 12466 1
s 12706
+ 12468 5
s 12708
= 12709 1
+ 12466 193
+ 12468 6
= 12712 11627
refl 12711
law 12714
subst 12713 12466 12424 12477 12715
= 1 12712
addS 12466 1
law 12718
subst 12717 12711 12707 12719 12715
subst 12710 12711 12675 12716 12720
= 12704 193
+ 12698 1
+ 12482 5
= 12723 12724
+ 445 1
+ 887 5
= 12726 12727
all 12728
spec 29 59 1136
spec 12729 1 12730
spec 12725 5 12731
refl 12702
law 12733
subst 12722 12701 12706 12732 12734
subst 12705 12707 12675 12721 12735
addS 60 5
law 12737
subst 12700 12702 12675 12736 12738
= 12695 11631
subst 12740 58 60 1136 10880
subst 12696 12697 12675 12739 12741
mulS 6 1
law 12743
subst 12694 10878 12675 12742 12744
intro 12745
gen 12746
mp 12678 12692 12747
gen 12748
mp 63 12673 12749
intro 12750
* 51 193
= 12752 193
imp 56 12753
all 12754
* 51 0
= 12756 0
ind 56
mul0 51
law 12759
mp 12757 12758 12760
* 51 6
= 12762 1
+ 55 51
+ 717 51
= 12765 1
+ 55 0
s 12767
+ 717 0
s 12769
= 12770 1
s 55
= 718 193
refl 12772
law 12774
subst 12773 55 1 1136 12775
= 12770 193
add0 55
law 12778
refl 12768
law 12780
subst 12777 12767 55 12779 12781
subst 12771 12772 193 12776 12782
addS 55 0
law 12784
subst 12766 12768 193 12783 12785
mulS 51 1
law 12787
subst 12763 12764 193 12786 12788
intro 12789
gen 12790
mp 12755 12761 12791
mp 57 12751 12792
intro 12793
= 6406 1
+ 12430 1
+ 12436 5
= 12797 1
= 12797 13
refl 12796
law 12800
subst 12799 12430 0 12441 12801
subst 12798 2 1 12410 12802
mulS 1 0
law 12804
subst 12795 12796 1 12803 12805
gen 12806
mp 54 12794 12807
intro 12808
* 0 193
= 12810 0
imp 49 12811
all 12812
* 0 0
= 12814 0
ind 49
mul0 0
law 12817
mp 12815 12816 12818
* 0 6
= 12820 1
+ 48 0
+ 12644 0
= 12823 1
add0 48
law 12825
subst 12824 48 0 1136 12826
mulS 0 1
law 12828
subst 12821 12822 0 12827 12829
intro 12830
gen 12831
mp 12813 12819 12832
mp 50 12809 12833
intro 12834
= 113 25
imp 12836 5149
= 128 8
= 127 5
imp 12838 12839
all 12840
spec 40 17 1136
spec 12841 5 12842
spec 12837 1 12843
= 135 1
= 11686 1
spec 14 5 9066
subst 12846 13 8 12847 1136
subst 12845 42 8 12848 11722
mp 36 12844 12849
intro 12850
gen 12851
gen 12852
gen 12853
mp 47 12835 12854
intro 12855
+ 17 193
= 12857 11625
imp 12858 37
imp 38 12859
all 12860
= 9038 9070
imp 12862 104
ind 38
subst 12390 9070 1 9074 1136
subst 4678 9038 1 12865 11644
intro 12866
mp 12863 12864 12867
= 11682 9
inj 25 8
law 12870
+ 112 6
= 12872 1
subst 12873 11625 9 12626 1136
= 1 12872
addS 17 1
law 12876
refl 12857
law 12878
subst 12875 12857 11682 12877 12879
subst 11684 12857 9 12874 12880
mp 12869 12871 12881
mp 36 1136 12882
intro 12883
intro 12884
gen 12885
mp 12861 12868 12886
gen 12887
gen 12888
mp 41 12856 12889
intro 12890
+ 112 18
= 12892 1
+ 1614 5
= 12894 1
+ 6364 1
+ 17 112
+ 12897 1
= 12898 7118
spec 6312 17 6313
spec 12899 1 12900
= 12894 13
spec 4012 5 4013
refl 19
law 12904
subst 12902 18 6364 12903 12905
subst 12895 12896 31 12901 12906
= 1 12894
+ 1614 1
= 12909 7117
spec 7142 5 7143
spec 12910 1 12911
subst 12908 19 20 12912 12905
subst 12893 19 31 12907 12913
gen 12914
gen 12915
gen 12916
mp 35 12891 12917
intro 12918
+ 17 13
+ 135 17
= 1 12921
spec 7142 1 7143
spec 6311 5 12923
refl 26
law 12925
subst 12922 26 12920 12924 12926
= 12892 113
refl 20
law 12929
subst 12928 8 13 6623 12930
subst 12893 12920 26 12927 12931
subst 12895 20 26 12932 12912
gen 12933
gen 12934
gen 12935
mp 30 12919 12936
intro 12937
+ 18 193
+ 17 11625
= 12939 12940
imp 21 12941
all 12942
+ 8 0
+ 5 9070
= 12944 12945
ind 21
+ 18 0
= 12948 1
= 18 25
= 1 9038
refl 9070
law 12952
subst 12951 9070 1 9074 12953
refl 8
law 12955
subst 12950 1 9070 12954 12956
add0 8
law 12958
subst 12949 8 12945 12957 12959
mp 12946 12947 12960
+ 1614 6
= 12962 1
s 19
s 12894
= 12965 1
s 20
s 12892
= 12968 1
+ 17 9
+ 112 1093
= 12971 113
= 1 11639
subst 12973 11625 9 12626 11655
refl 12970
law 12975
subst 12972 9 11625 12974 12976
= 1 12971
addS 17 8
law 12979
subst 12978 12970 12967 12980 12976
subst 12969 12970 12940 12977 12981
= 12965 193
refl 12964
law 12984
subst 12983 19 20 1136 12985
subst 12966 12967 12940 12982 12986
addS 18 1
law 12988
subst 12963 12964 12940 12987 12989
intro 12990
gen 12991
mp 12943 12961 12992
gen 12993
gen 12994
mp 24 12938 12995
intro 12996
= 11625 9008
imp 14 12998
all 12999
= 9070 2
ind 14
+ 0 5
= 1 13003
refl 2
law 13005
subst 13004 2 1 12410 13006
subst 12388 1 2 13007 9074
mp 13001 13002 13008
= 1093 1
s 13
= 1 9011
spec 11 1 1136
spec 10 5 13013
subst 13012 9008 13011 13014 9086
= 1093 193
refl 9
law 13017
subst 13016 8 13 1136 13018
subst 13010 13011 9008 13015 13019
subst 11640 9 9008 13020 12626
intro 13021
gen 13022
mp 13000 13009 13023
gen 13024
mp 16 12997 13025
intro 13026
+ 6 193
s 11625
= 13028 13029
imp 10 13030
all 13031
+ 193 0
= 13033 9071
ind 10
+ 6 0
= 13036 1
subst 11576 1 9070 12954 11601
add0 193
law 13039
subst 13037 193 9071 13038 13040
mp 13034 13035 13041
+ 168 6
= 13043 1
s 7
s 9014
= 13046 1
s 9
s 1093
= 13049 193
refl 13048
law 13051
subst 13050 9 11625 12974 13052
= 13046 193
refl 13045
law 13055
subst 13054 7 9 1136 13056
subst 13047 13048 13029 13053 13057
addS 6 1
law 13059
subst 13044 13045 13029 13058 13060
intro 13061
gen 13062
mp 13032 13042 13063
gen 13064
mp 12 13027 13065
intro 13066
+ 0 193
= 13068 193
imp 3 13069
all 13070
+ 0 0
= 13072 0
ind 3
add0 0
law 13075
mp 13073 13074 13076
+ 0 6
= 13078 1
s 2
s 13003
= 13081 193
refl 13080
law 13083
subst 13082 2 1 1136 13084
addS 0 1
law 13086
subst 13079 13080 193 13085 13087
intro 13088
gen 13089
mp 13071 13077 13090
mp 4 13067 13091"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n2) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n13) + n19) = (Nat.succ ((Nat.succ n2) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ n8)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n14 = 0) → (n15 = 0)) → ((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = n14) → False)) → False) → ((∀ n17 : Nat, (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = n14) → False)) → False) → ((((n14 * n15) + n17) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ n2)) + n17) = n8) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n8 + n17) = (Nat.succ n2)) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n8 + n17) = (Nat.succ n2)) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ n2)) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n8) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n8) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n8) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n12 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n12 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n3)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n9 = 0) → (n10 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n9) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n9) → False)) → False) → ((((n9 * n10) + n12) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n2)) + n12) = n3) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n3 + n12) = (Nat.succ n2)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n3 + n12) = (Nat.succ n2)) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ n2)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n3) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n3) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n3) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n7 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n5 = (n7 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (n4 + n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) + (n4 + n5))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n3)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n2) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n13) + n19) = (Nat.succ ((Nat.succ n2) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ n8)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n14 = 0) → (n15 = 0)) → ((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = n14) → False)) → False) → ((∀ n17 : Nat, (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = n14) → False)) → False) → ((((n14 * n15) + n17) = n13) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ n2)) + n17) = n8) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n8 + n17) = (Nat.succ n2)) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n8 + n17) = (Nat.succ n2)) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ n2)) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n8) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n8) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n8) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n12 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n12 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n2)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n13) + n19) = (Nat.succ ((Nat.succ n2) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n13)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ n8))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n18))) + n14)))))))) ∧ ((((n14 = 0) → (n15 = 0)) ∧ ((∃ n17 : Nat, (((Nat.succ 0) + n17) = n14)) → (∃ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n17) + n18) = n14)) ∧ (((n14 * n15) + n17) = n13))))) ∧ ((((∃ n17 : Nat, (((Nat.succ (Nat.succ n2)) + n17) = n8)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n8 + n17) = (Nat.succ n2))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n8 + n17) = (Nat.succ n2)) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ n2))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n8)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n8) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n8) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n12 = (n15 * n16)))))))))) ∧ (n10 = (n12 * n11)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n6)))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n8)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n3))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n13))) + n9)))))))) ∧ ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n9)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n9)) ∧ (((n9 * n10) + n12) = n8))))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ n2)) + n12) = n3)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n3 + n12) = (Nat.succ n2))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n3 + n12) = (Nat.succ n2)) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ n2))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n3)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n3) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n3) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n7 = (n10 * n11)))))))))) ∧ (n5 = (n7 * n6)))))) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (n4 + n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) + (n4 + n5))))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n3))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n2)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n13) + n19) = (Nat.succ ((Nat.succ n2) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n13)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ n8))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n18))) + n14)))))))) ∧ ((((n14 = 0) → (n15 = 0)) ∧ ((∃ n17 : Nat, (((Nat.succ 0) + n17) = n14)) → (∃ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n17) + n18) = n14)) ∧ (((n14 * n15) + n17) = n13))))) ∧ ((((∃ n17 : Nat, (((Nat.succ (Nat.succ n2)) + n17) = n8)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n8 + n17) = (Nat.succ n2))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n8 + n17) = (Nat.succ n2)) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ n2))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n8)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n8) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n8) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n12 = (n15 * n16)))))))))) ∧ (n10 = (n12 * n11)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))))))))))) :=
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
