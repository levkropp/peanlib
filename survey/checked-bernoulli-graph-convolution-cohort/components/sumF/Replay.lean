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
v n3
= 3 51
imp 52 6
all 53
imp 54 6
v n4
s 56
* 57 13
s 58
= 3 59
imp 60 6
all 61
imp 62 6
* 2 59
+ 64 0
= 20 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 63 70
imp 71 6
z
s 73
s 74
+ 75 2
* 74 10
s 77
= 76 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 74
= 0 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
v n14
= 3 92
imp 93 6
all 94
imp 95 6
* 1 51
s 97
= 12 98
imp 99 6
all 100
imp 101 6
* 2 98
+ 103 10
= 56 104
imp 105 6
all 106
imp 107 6
imp 108 6
imp 102 109
imp 110 6
* 1 10
s 112
+ 113 2
s 1
* 115 51
s 116
= 114 117
imp 118 6
all 119
imp 120 6
* 2 117
+ 122 112
= 56 123
imp 124 6
all 125
imp 126 6
imp 127 6
imp 121 128
imp 129 6
imp 111 130
imp 96 131
all 132
all 133
v n6
s 135
+ 136 2
v n12
s 138
* 139 10
s 140
= 137 141
imp 142 6
all 143
imp 144 6
* 2 141
+ 146 135
= 0 147
imp 148 6
all 149
imp 150 6
imp 151 6
imp 145 152
imp 153 6
imp 154 6
imp 134 155
imp 156 6
imp 157 6
imp 91 158
imp 159 6
imp 160 6
all 161
imp 162 6
imp 163 6
all 164
imp 165 6
= 3 139
imp 167 6
all 168
imp 169 6
imp 170 131
all 171
all 172
s 4
+ 174 2
s 20
s 176
* 177 10
s 178
= 175 179
imp 180 6
all 181
imp 182 6
* 2 179
+ 184 4
= 0 185
imp 186 6
all 187
imp 188 6
imp 189 6
imp 183 190
imp 191 6
imp 192 6
imp 173 193
imp 194 6
imp 195 6
imp 91 196
imp 197 6
imp 198 6
all 199
imp 200 6
imp 201 6
all 202
imp 203 6
= 0 73
= 10 73
imp 205 206
+ 74 2
= 208 51
imp 209 6
all 210
imp 211 6
= 12 56
imp 213 6
all 214
imp 215 6
* 51 0
+ 217 2
= 218 56
imp 219 6
imp 216 220
imp 221 6
imp 222 6
all 223
imp 224 6
imp 212 225
imp 226 6
imp 207 227
imp 228 6
+ 177 2
= 230 37
imp 231 6
all 232
imp 233 6
= 2 73
imp 234 235
+ 37 2
= 237 176
imp 238 6
all 239
imp 240 6
v n11
+ 242 51
v n13
s 244
= 243 245
v n18
s 247
= 3 248
imp 249 6
all 250
imp 251 6
imp 252 131
all 253
all 254
v n16
s 256
s 257
* 258 10
s 259
= 175 260
imp 261 6
all 262
imp 263 6
* 2 260
+ 265 4
= 0 266
imp 267 6
all 268
imp 269 6
imp 270 6
imp 264 271
imp 272 6
imp 273 6
imp 255 274
imp 275 6
imp 276 6
imp 91 277
imp 278 6
imp 279 6
all 280
imp 281 6
imp 282 6
all 283
imp 284 6
= 3 256
imp 286 6
all 287
imp 288 6
imp 289 131
all 290
all 291
+ 57 2
s 92
* 294 10
s 295
= 293 296
imp 297 6
all 298
imp 299 6
* 2 296
+ 301 56
= 0 302
imp 303 6
all 304
imp 305 6
imp 306 6
imp 300 307
imp 308 6
imp 309 6
imp 292 310
imp 311 6
imp 312 6
imp 91 313
imp 314 6
imp 315 6
all 316
imp 317 6
imp 318 6
all 319
imp 320 6
= 3 37
imp 322 6
all 323
imp 324 6
imp 325 131
all 326
all 327
s 51
+ 329 2
* 136 10
s 331
= 330 332
imp 333 6
all 334
imp 335 6
* 2 332
+ 337 51
= 0 338
imp 339 6
all 340
imp 341 6
imp 342 6
imp 336 343
imp 344 6
imp 345 6
imp 328 346
imp 347 6
imp 348 6
imp 91 349
imp 350 6
imp 351 6
all 352
imp 353 6
imp 354 6
all 355
imp 356 6
* 10 2
* 358 56
= 359 0
imp 360 6
imp 357 361
imp 362 6
imp 363 6
imp 321 364
imp 365 6
imp 366 6
imp 285 367
imp 368 6
imp 369 6
imp 246 370
imp 371 6
imp 372 6
all 373
imp 374 6
imp 375 6
all 376
imp 377 6
imp 378 6
all 379
imp 380 6
imp 381 6
all 382
imp 383 6
imp 241 384
imp 385 6
imp 236 386
imp 387 6
= 56 358
imp 389 6
imp 388 390
imp 391 6
imp 392 6
imp 229 393
imp 394 6
imp 395 6
imp 204 396
imp 397 6
imp 398 6
imp 166 399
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
imp 410 6
all 411
imp 412 6
* 2 10
= 0 414
imp 415 6
imp 413 416
imp 417 6
imp 418 6
imp 72 419
imp 420 6
imp 421 6
all 422
imp 423 6
imp 424 6
all 425
imp 426 6
* 57 30
s 428
= 3 429
imp 430 6
all 431
imp 432 6
* 2 429
+ 434 0
= 37 435
imp 436 6
all 437
imp 438 6
imp 439 6
imp 433 440
imp 441 6
imp 442 419
imp 443 6
imp 444 6
all 445
imp 446 6
imp 447 6
all 448
imp 449 6
imp 427 450
imp 55 451
imp 50 452
all 453
all 454
all 455
all 456
all 457
all 458
all 459
all 460
+ 0 2
= 462 51
imp 463 6
all 464
imp 465 6
= 208 78
imp 467 6
all 468
imp 469 6
+ 83 73
= 0 471
imp 472 6
all 473
imp 474 6
imp 475 6
imp 470 476
imp 477 6
* 57 10
s 479
= 330 480
imp 481 6
all 482
imp 483 6
* 2 480
+ 485 51
= 0 486
imp 487 6
all 488
imp 489 6
imp 490 6
imp 484 491
imp 492 6
= 12 4
imp 494 6
all 495
imp 496 6
* 329 56
s 498
= 3 499
imp 500 6
all 501
imp 502 6
* 2 499
+ 504 0
= 4 505
imp 506 6
all 507
imp 508 6
imp 509 6
imp 503 510
imp 511 6
* 174 92
s 513
= 3 514
imp 515 6
all 516
imp 517 6
v n15
* 2 514
+ 520 0
= 519 521
imp 522 6
all 523
imp 524 6
imp 525 6
imp 518 526
imp 527 6
v n19
= 3 529
imp 530 6
all 531
imp 532 6
imp 533 131
all 534
all 535
v n17
s 537
* 538 10
s 539
= 137 540
imp 541 6
all 542
imp 543 6
* 2 540
+ 545 135
= 0 546
imp 547 6
all 548
imp 549 6
imp 550 6
imp 544 551
imp 552 6
imp 553 6
imp 536 554
imp 555 6
imp 556 6
imp 91 557
imp 558 6
imp 559 6
all 560
imp 561 6
imp 562 6
all 563
imp 564 6
= 3 245
imp 566 6
all 567
imp 568 6
imp 569 131
all 570
all 571
s 242
s 573
* 574 10
s 575
= 175 576
imp 577 6
all 578
imp 579 6
* 2 576
+ 581 4
= 0 582
imp 583 6
all 584
imp 585 6
imp 586 6
imp 580 587
imp 588 6
imp 589 6
imp 572 590
imp 591 6
imp 592 6
imp 91 593
imp 594 6
imp 595 6
all 596
imp 597 6
imp 598 6
all 599
imp 600 6
s 519
s 602
+ 603 2
= 604 13
imp 605 6
all 606
imp 607 6
imp 608 235
+ 13 2
= 610 602
imp 611 6
all 612
imp 613 6
+ 138 51
= 615 248
v n23
s 617
= 3 618
imp 619 6
all 620
imp 621 6
imp 622 131
all 623
all 624
v n21
s 626
s 627
* 628 10
s 629
= 175 630
imp 631 6
all 632
imp 633 6
* 2 630
+ 635 4
= 0 636
imp 637 6
all 638
imp 639 6
imp 640 6
imp 634 641
imp 642 6
imp 643 6
imp 625 644
imp 645 6
imp 646 6
imp 91 647
imp 648 6
imp 649 6
all 650
imp 651 6
imp 652 6
all 653
imp 654 6
= 3 537
imp 656 6
all 657
imp 658 6
imp 659 131
all 660
all 661
* 602 10
s 663
= 293 664
imp 665 6
all 666
imp 667 6
* 2 664
+ 669 56
= 0 670
imp 671 6
all 672
imp 673 6
imp 674 6
imp 668 675
imp 676 6
imp 677 6
imp 662 678
imp 679 6
imp 680 6
imp 91 681
imp 682 6
imp 683 6
all 684
imp 685 6
imp 686 6
all 687
imp 688 6
imp 689 364
imp 690 6
imp 691 6
imp 655 692
imp 693 6
imp 694 6
imp 616 695
imp 696 6
imp 697 6
all 698
imp 699 6
imp 700 6
all 701
imp 702 6
imp 703 6
all 704
imp 705 6
imp 706 6
all 707
imp 708 6
imp 614 709
imp 710 6
imp 609 711
imp 712 6
imp 713 390
imp 714 6
imp 715 6
imp 229 716
imp 717 6
imp 718 6
imp 601 719
imp 720 6
imp 721 6
imp 565 722
imp 723 6
imp 724 6
all 725
imp 726 6
imp 727 6
all 728
imp 729 6
imp 730 6
all 731
imp 732 6
imp 733 6
all 734
imp 735 6
imp 736 416
imp 737 6
imp 738 6
imp 528 739
imp 740 6
imp 741 6
all 742
imp 743 6
imp 744 6
all 745
imp 746 6
+ 0 10
s 748
+ 749 2
s 329
* 751 56
s 752
= 750 753
imp 754 6
all 755
imp 756 6
* 2 753
+ 758 748
= 4 759
imp 760 6
all 761
imp 762 6
imp 763 6
imp 757 764
imp 765 6
imp 766 6
imp 747 767
imp 768 6
imp 769 6
imp 512 770
imp 771 6
imp 772 6
all 773
imp 774 6
imp 775 6
all 776
imp 777 6
imp 497 778
all 779
imp 780 6
imp 493 781
imp 782 6
imp 783 6
imp 478 784
imp 785 6
imp 786 6
all 787
imp 788 6
imp 789 6
all 790
imp 791 6
* 174 138
s 793
= 3 794
imp 795 6
all 796
imp 797 6
* 2 794
+ 799 0
= 244 800
imp 801 6
all 802
imp 803 6
imp 804 6
imp 798 805
imp 806 6
imp 807 739
imp 808 6
imp 809 6
all 810
imp 811 6
imp 812 6
all 813
imp 814 6
imp 815 767
imp 816 6
imp 817 6
imp 512 818
imp 819 6
imp 820 6
all 821
imp 822 6
imp 823 6
all 824
imp 825 6
imp 497 826
all 827
imp 828 6
imp 493 829
imp 830 6
imp 831 6
imp 478 832
imp 833 6
imp 834 6
all 835
imp 836 6
imp 837 6
all 838
imp 839 6
imp 792 840
imp 466 841
imp 50 842
all 843
all 844
all 845
all 846
all 847
all 848
all 849
all 850
imp 461 851"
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
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
v n3
+ 76 1
= 77 17
bot
imp 78 79
all 80
imp 81 79
= 25 5
imp 83 79
all 84
imp 85 79
= 77 5
imp 87 79
all 88
imp 89 79
imp 86 90
imp 82 91
all 92
all 93
all 94
s 17
+ 96 1
v n5
= 97 98
imp 99 79
all 100
imp 101 79
v n9
* 96 103
s 104
= 7 105
imp 106 79
all 107
imp 108 79
v n10
* 1 105
+ 111 5
= 110 112
imp 113 79
all 114
imp 115 79
imp 116 79
imp 109 117
imp 118 79
v n7
* 96 120
s 121
= 7 122
imp 123 79
all 124
imp 125 79
v n8
* 1 122
+ 128 5
= 127 129
imp 130 79
all 131
imp 132 79
imp 133 79
imp 126 134
imp 135 79
imp 119 136
imp 102 137
all 138
all 139
= 97 76
imp 141 79
all 142
imp 143 79
v n4
s 145
* 146 103
s 147
= 97 148
imp 149 79
all 150
imp 151 79
* 1 148
+ 153 17
= 110 154
imp 155 79
all 156
imp 157 79
imp 158 79
imp 152 159
imp 160 79
s 39
+ 162 1
* 39 5
s 164
= 163 165
imp 166 79
all 167
imp 168 79
* 1 165
+ 170 39
= 17 171
imp 172 79
all 173
imp 174 79
imp 175 79
imp 169 176
imp 177 79
v n14
= 97 179
imp 180 79
all 181
imp 182 79
* 96 76
s 184
= 7 185
imp 186 79
all 187
imp 188 79
* 1 185
+ 190 5
= 145 191
imp 192 79
all 193
imp 194 79
imp 195 79
imp 189 196
imp 197 79
* 96 5
s 199
+ 200 1
s 96
* 202 76
s 203
= 201 204
imp 205 79
all 206
imp 207 79
* 1 204
+ 209 199
= 145 210
imp 211 79
all 212
imp 213 79
imp 214 79
imp 208 215
imp 216 79
imp 198 217
imp 183 218
all 219
all 220
v n6
s 222
+ 223 1
v n12
s 225
* 226 5
s 227
= 224 228
imp 229 79
all 230
imp 231 79
* 1 228
+ 233 222
= 17 234
imp 235 79
all 236
imp 237 79
imp 238 79
imp 232 239
imp 240 79
imp 241 79
imp 221 242
imp 243 79
imp 244 79
imp 178 245
imp 246 79
imp 247 79
all 248
imp 249 79
imp 250 79
all 251
imp 252 79
= 97 226
imp 254 79
all 255
imp 256 79
imp 257 218
all 258
all 259
s 98
+ 261 1
s 110
s 263
* 264 5
s 265
= 262 266
imp 267 79
all 268
imp 269 79
* 1 266
+ 271 98
= 17 272
imp 273 79
all 274
imp 275 79
imp 276 79
imp 270 277
imp 278 79
imp 279 79
imp 260 280
imp 281 79
imp 282 79
imp 178 283
imp 284 79
imp 285 79
all 286
imp 287 79
imp 288 79
all 289
imp 290 79
= 17 0
= 5 0
imp 292 293
+ 39 1
= 295 76
imp 296 79
all 297
imp 298 79
= 7 145
imp 300 79
all 301
imp 302 79
* 76 17
+ 304 1
= 305 145
imp 306 79
imp 303 307
imp 308 79
imp 309 79
all 310
imp 311 79
imp 299 312
imp 313 79
imp 294 314
imp 315 79
+ 264 1
= 317 127
imp 318 79
all 319
imp 320 79
= 1 0
imp 321 322
+ 127 1
= 324 263
imp 325 79
all 326
imp 327 79
v n11
+ 329 76
v n13
s 331
= 330 332
v n18
s 334
= 97 335
imp 336 79
all 337
imp 338 79
imp 339 218
all 340
all 341
v n16
s 343
s 344
* 345 5
s 346
= 262 347
imp 348 79
all 349
imp 350 79
* 1 347
+ 352 98
= 17 353
imp 354 79
all 355
imp 356 79
imp 357 79
imp 351 358
imp 359 79
imp 360 79
imp 342 361
imp 362 79
imp 363 79
imp 178 364
imp 365 79
imp 366 79
all 367
imp 368 79
imp 369 79
all 370
imp 371 79
= 97 343
imp 373 79
all 374
imp 375 79
imp 376 218
all 377
all 378
+ 146 1
s 179
* 381 5
s 382
= 380 383
imp 384 79
all 385
imp 386 79
* 1 383
+ 388 145
= 17 389
imp 390 79
all 391
imp 392 79
imp 393 79
imp 387 394
imp 395 79
imp 396 79
imp 379 397
imp 398 79
imp 399 79
imp 178 400
imp 401 79
imp 402 79
all 403
imp 404 79
imp 405 79
all 406
imp 407 79
= 97 127
imp 409 79
all 410
imp 411 79
imp 412 218
all 413
all 414
s 76
+ 416 1
* 223 5
s 418
= 417 419
imp 420 79
all 421
imp 422 79
* 1 419
+ 424 76
= 17 425
imp 426 79
all 427
imp 428 79
imp 429 79
imp 423 430
imp 431 79
imp 432 79
imp 415 433
imp 434 79
imp 435 79
imp 178 436
imp 437 79
imp 438 79
all 439
imp 440 79
imp 441 79
all 442
imp 443 79
* 47 145
= 445 17
imp 446 79
imp 444 447
imp 448 79
imp 449 79
imp 408 450
imp 451 79
imp 452 79
imp 372 453
imp 454 79
imp 455 79
imp 333 456
imp 457 79
imp 458 79
all 459
imp 460 79
imp 461 79
all 462
imp 463 79
imp 464 79
all 465
imp 466 79
imp 467 79
all 468
imp 469 79
imp 328 470
imp 471 79
imp 323 472
imp 473 79
= 145 47
imp 475 79
imp 474 476
imp 477 79
imp 478 79
imp 316 479
imp 480 79
imp 481 79
imp 291 482
imp 483 79
imp 484 79
imp 253 485
imp 486 79
imp 487 79
all 488
imp 489 79
imp 490 79
all 491
imp 492 79
imp 493 79
all 494
imp 495 79
imp 496 79
all 497
imp 498 79
= 17 52
imp 500 79
imp 499 501
imp 502 79
imp 503 79
imp 161 504
imp 505 79
imp 506 79
all 507
imp 508 79
imp 509 79
all 510
imp 511 79
* 146 120
s 513
= 97 514
imp 515 79
all 516
imp 517 79
* 1 514
+ 519 17
= 127 520
imp 521 79
all 522
imp 523 79
imp 524 79
imp 518 525
imp 526 79
imp 527 504
imp 528 79
imp 529 79
all 530
imp 531 79
imp 532 79
all 533
imp 534 79
imp 512 535
imp 144 536
imp 140 537
all 538
all 539
all 540
all 541
all 542
all 543
all 544
all 545
imp 546 546
= 295 165
imp 548 79
all 549
imp 550 79
+ 170 0
= 17 552
imp 553 79
all 554
imp 555 79
imp 556 79
imp 551 557
imp 558 79
* 146 5
s 560
= 417 561
imp 562 79
all 563
imp 564 79
* 1 561
+ 566 76
= 17 567
imp 568 79
all 569
imp 570 79
imp 571 79
imp 565 572
imp 573 79
= 7 98
imp 575 79
all 576
imp 577 79
* 416 145
s 579
= 97 580
imp 581 79
all 582
imp 583 79
* 1 580
+ 585 17
= 98 586
imp 587 79
all 588
imp 589 79
imp 590 79
imp 584 591
imp 592 79
* 261 179
s 594
= 97 595
imp 596 79
all 597
imp 598 79
v n15
* 1 595
+ 601 17
= 600 602
imp 603 79
all 604
imp 605 79
imp 606 79
imp 599 607
imp 608 79
v n19
= 97 610
imp 611 79
all 612
imp 613 79
imp 614 218
all 615
all 616
v n17
s 618
* 619 5
s 620
= 224 621
imp 622 79
all 623
imp 624 79
* 1 621
+ 626 222
= 17 627
imp 628 79
all 629
imp 630 79
imp 631 79
imp 625 632
imp 633 79
imp 634 79
imp 617 635
imp 636 79
imp 637 79
imp 178 638
imp 639 79
imp 640 79
all 641
imp 642 79
imp 643 79
all 644
imp 645 79
= 97 332
imp 647 79
all 648
imp 649 79
imp 650 218
all 651
all 652
s 329
s 654
* 655 5
s 656
= 262 657
imp 658 79
all 659
imp 660 79
* 1 657
+ 662 98
= 17 663
imp 664 79
all 665
imp 666 79
imp 667 79
imp 661 668
imp 669 79
imp 670 79
imp 653 671
imp 672 79
imp 673 79
imp 178 674
imp 675 79
imp 676 79
all 677
imp 678 79
imp 679 79
all 680
imp 681 79
s 600
s 683
+ 684 1
= 685 103
imp 686 79
all 687
imp 688 79
imp 689 322
+ 103 1
= 691 683
imp 692 79
all 693
imp 694 79
+ 225 76
= 696 335
v n23
s 698
= 97 699
imp 700 79
all 701
imp 702 79
imp 703 218
all 704
all 705
v n21
s 707
s 708
* 709 5
s 710
= 262 711
imp 712 79
all 713
imp 714 79
* 1 711
+ 716 98
= 17 717
imp 718 79
all 719
imp 720 79
imp 721 79
imp 715 722
imp 723 79
imp 724 79
imp 706 725
imp 726 79
imp 727 79
imp 178 728
imp 729 79
imp 730 79
all 731
imp 732 79
imp 733 79
all 734
imp 735 79
= 97 618
imp 737 79
all 738
imp 739 79
imp 740 218
all 741
all 742
* 683 5
s 744
= 380 745
imp 746 79
all 747
imp 748 79
* 1 745
+ 750 145
= 17 751
imp 752 79
all 753
imp 754 79
imp 755 79
imp 749 756
imp 757 79
imp 758 79
imp 743 759
imp 760 79
imp 761 79
imp 178 762
imp 763 79
imp 764 79
all 765
imp 766 79
imp 767 79
all 768
imp 769 79
imp 770 450
imp 771 79
imp 772 79
imp 736 773
imp 774 79
imp 775 79
imp 697 776
imp 777 79
imp 778 79
all 779
imp 780 79
imp 781 79
all 782
imp 783 79
imp 784 79
all 785
imp 786 79
imp 787 79
all 788
imp 789 79
imp 695 790
imp 791 79
imp 690 792
imp 793 79
imp 794 476
imp 795 79
imp 796 79
imp 316 797
imp 798 79
imp 799 79
imp 682 800
imp 801 79
imp 802 79
imp 646 803
imp 804 79
imp 805 79
all 806
imp 807 79
imp 808 79
all 809
imp 810 79
imp 811 79
all 812
imp 813 79
imp 814 79
all 815
imp 816 79
imp 817 501
imp 818 79
imp 819 79
imp 609 820
imp 821 79
imp 822 79
all 823
imp 824 79
imp 825 79
all 826
imp 827 79
s 18
+ 829 1
s 416
* 831 145
s 832
= 830 833
imp 834 79
all 835
imp 836 79
* 1 833
+ 838 18
= 98 839
imp 840 79
all 841
imp 842 79
imp 843 79
imp 837 844
imp 845 79
imp 846 79
imp 828 847
imp 848 79
imp 849 79
imp 593 850
imp 851 79
imp 852 79
all 853
imp 854 79
imp 855 79
all 856
imp 857 79
imp 578 858
all 859
imp 860 79
imp 574 861
imp 862 79
imp 863 79
imp 559 864
imp 865 79
imp 866 79
all 867
imp 868 79
imp 869 79
all 870
hyp
* 261 5
s 873
= 380 874
imp 875 79
all 876
imp 877 79
* 1 874
+ 879 145
= 17 880
imp 881 79
all 882
imp 883 79
imp 884 79
imp 878 885
imp 886 79
= 7 222
imp 888 79
all 889
imp 890 79
* 261 331
s 892
= 97 893
imp 894 79
all 895
imp 896 79
* 1 893
+ 898 17
= 179 899
imp 900 79
all 901
imp 902 79
imp 903 79
imp 897 904
imp 905 79
v n20
= 97 907
imp 908 79
all 909
imp 910 79
imp 911 218
all 912
all 913
* 335 5
s 915
= 224 916
imp 917 79
all 918
imp 919 79
* 1 916
+ 921 222
= 17 922
imp 923 79
all 924
imp 925 79
imp 926 79
imp 920 927
imp 928 79
imp 929 79
imp 914 930
imp 931 79
imp 932 79
imp 178 933
imp 934 79
imp 935 79
all 936
imp 937 79
imp 938 79
all 939
imp 940 79
+ 345 1
= 942 103
imp 943 79
all 944
imp 945 79
imp 946 322
= 691 344
imp 948 79
all 949
imp 950 79
s 610
= 696 952
v n24
s 954
= 97 955
imp 956 79
all 957
imp 958 79
imp 959 218
all 960
all 961
v n22
s 963
s 964
* 965 5
s 966
= 262 967
imp 968 79
all 969
imp 970 79
* 1 967
+ 972 98
= 17 973
imp 974 79
all 975
imp 976 79
imp 977 79
imp 971 978
imp 979 79
imp 980 79
imp 962 981
imp 982 79
imp 983 79
imp 178 984
imp 985 79
imp 986 79
all 987
imp 988 79
imp 989 79
all 990
imp 991 79
imp 992 773
imp 993 79
imp 994 79
imp 953 995
imp 996 79
imp 997 79
all 998
imp 999 79
imp 1000 79
all 1001
imp 1002 79
imp 1003 79
all 1004
imp 1005 79
imp 1006 79
all 1007
imp 1008 79
imp 951 1009
imp 1010 79
imp 947 1011
imp 1012 79
imp 1013 476
imp 1014 79
imp 1015 79
imp 316 1016
imp 1017 79
imp 1018 79
imp 682 1019
imp 1020 79
imp 1021 79
imp 941 1022
imp 1023 79
imp 1024 79
all 1025
imp 1026 79
imp 1027 79
all 1028
imp 1029 79
imp 1030 79
all 1031
imp 1032 79
imp 1033 79
all 1034
imp 1035 79
imp 1036 501
imp 1037 79
imp 1038 79
imp 906 1039
imp 1040 79
imp 1041 79
all 1042
imp 1043 79
imp 1044 79
all 1045
imp 1046 79
imp 1047 847
imp 1048 79
imp 1049 79
imp 593 1050
imp 1051 79
imp 1052 79
all 1053
imp 1054 79
imp 1055 79
all 1056
imp 1057 79
imp 891 1058
all 1059
imp 1060 79
imp 887 1061
imp 1062 79
imp 1063 79
imp 559 1064
imp 1065 79
imp 1066 79
all 1067
imp 1068 79
imp 1069 79
all 1070
imp 1071 79
= 262 419
imp 1073 79
all 1074
imp 1075 79
+ 424 98
= 17 1077
imp 1078 79
all 1079
imp 1080 79
imp 1081 79
imp 1076 1082
imp 1083 79
= 7 120
imp 1085 79
all 1086
imp 1087 79
= 97 707
imp 1089 79
all 1090
imp 1091 79
imp 1092 218
all 1093
all 1094
* 952 5
s 1096
= 224 1097
imp 1098 79
all 1099
imp 1100 79
* 1 1097
+ 1102 222
= 17 1103
imp 1104 79
all 1105
imp 1106 79
imp 1107 79
imp 1101 1108
imp 1109 79
imp 1110 79
imp 1095 1111
imp 1112 79
imp 1113 79
imp 178 1114
imp 1115 79
imp 1116 79
all 1117
imp 1118 79
imp 1119 79
all 1120
imp 1121 79
s 619
+ 1123 1
= 1124 103
imp 1125 79
all 1126
imp 1127 79
imp 1128 322
= 691 619
imp 1130 79
all 1131
imp 1132 79
s 907
= 696 1134
v n25
s 1136
= 97 1137
imp 1138 79
all 1139
imp 1140 79
imp 1141 218
all 1142
all 1143
s 699
* 1145 5
s 1146
= 262 1147
imp 1148 79
all 1149
imp 1150 79
* 1 1147
+ 1152 98
= 17 1153
imp 1154 79
all 1155
imp 1156 79
imp 1157 79
imp 1151 1158
imp 1159 79
imp 1160 79
imp 1144 1161
imp 1162 79
imp 1163 79
imp 178 1164
imp 1165 79
imp 1166 79
all 1167
imp 1168 79
imp 1169 79
all 1170
imp 1171 79
imp 1172 773
imp 1173 79
imp 1174 79
imp 1135 1175
imp 1176 79
imp 1177 79
all 1178
imp 1179 79
imp 1180 79
all 1181
imp 1182 79
imp 1183 79
all 1184
imp 1185 79
imp 1186 79
all 1187
imp 1188 79
imp 1133 1189
imp 1190 79
imp 1129 1191
imp 1192 79
imp 1193 476
imp 1194 79
imp 1195 79
imp 316 1196
imp 1197 79
imp 1198 79
imp 682 1199
imp 1200 79
imp 1201 79
imp 1122 1202
imp 1203 79
imp 1204 79
all 1205
imp 1206 79
imp 1207 79
all 1208
imp 1209 79
imp 1210 79
all 1211
imp 1212 79
imp 1213 79
all 1214
imp 1215 79
imp 1216 501
imp 1217 79
imp 1218 79
imp 609 1219
imp 1220 79
imp 1221 79
all 1222
imp 1223 79
imp 1224 79
all 1225
imp 1226 79
imp 1227 847
imp 1228 79
imp 1229 79
imp 593 1230
imp 1231 79
imp 1232 79
all 1233
imp 1234 79
imp 1235 79
all 1236
imp 1237 79
imp 1088 1238
all 1239
imp 1240 79
imp 1084 1241
imp 1242 79
imp 1243 79
imp 559 1244
imp 1245 79
imp 1246 79
all 1247
imp 1248 79
imp 1249 79
all 1250
imp 1251 79
= 76 552
imp 1253 79
all 1254
imp 1255 79
imp 1256 79
imp 551 1257
imp 1258 79
= 76 880
imp 1260 79
all 1261
imp 1262 79
imp 1263 79
imp 878 1264
imp 1265 79
= 222 586
imp 1267 79
all 1268
imp 1269 79
imp 1270 79
imp 584 1271
imp 1272 79
= 222 839
imp 1274 79
all 1275
imp 1276 79
imp 1277 79
imp 837 1278
imp 1279 79
imp 1280 79
imp 1047 1281
imp 1282 79
imp 1283 79
imp 1273 1284
imp 1285 79
imp 1286 79
all 1287
imp 1288 79
imp 1289 79
all 1290
imp 1291 79
imp 891 1292
all 1293
imp 1294 79
imp 1266 1295
imp 1296 79
imp 1297 79
imp 1259 1298
imp 1299 79
imp 1300 79
all 1301
imp 1302 79
spec 1250 5 872
* 261 225
s 1305
= 97 1306
imp 1307 79
all 1308
imp 1309 79
* 1 1306
+ 1311 17
= 331 1312
imp 1313 79
all 1314
imp 1315 79
imp 1316 79
imp 1310 1317
imp 1318 79
imp 1319 820
imp 1320 79
imp 1321 79
all 1322
imp 1323 79
imp 1324 79
all 1325
imp 1326 79
imp 1327 847
imp 1328 79
imp 1329 79
imp 593 1330
imp 1331 79
imp 1332 79
all 1333
imp 1334 79
imp 1335 79
all 1336
imp 1337 79
imp 578 1338
all 1339
imp 1340 79
imp 574 1341
imp 1342 79
imp 1343 79
imp 559 1344
imp 1345 79
spec 1301 1 872
mp 559 872 872
mp 574 872 872
* 416 98
s 1350
= 97 1351
imp 1352 79
all 1353
imp 1354 79
* 1 1351
+ 1356 17
= 222 1357
imp 1358 79
all 1359
imp 1360 79
imp 1361 79
imp 1355 1362
imp 1363 79
* 261 600
s 1365
= 97 1366
imp 1367 79
all 1368
imp 1369 79
* 1 1366
+ 1371 17
= 343 1372
imp 1373 79
all 1374
imp 1375 79
imp 1376 79
imp 1370 1377
imp 1378 79
imp 1379 1039
imp 1380 79
imp 1381 79
all 1382
imp 1383 79
imp 1384 79
all 1385
imp 1386 79
* 831 98
s 1388
= 830 1389
imp 1390 79
all 1391
imp 1392 79
* 1 1389
+ 1394 18
= 222 1395
imp 1396 79
all 1397
imp 1398 79
imp 1399 79
imp 1393 1400
imp 1401 79
imp 1402 79
imp 1387 1403
imp 1404 79
imp 1405 79
imp 1364 1406
imp 1407 79
imp 1408 79
all 1409
imp 1410 79
imp 1411 79
all 1412
imp 1413 79
imp 891 1414
spec 1415 1 872
mp 578 1416 872
* 146 98
s 1418
= 97 1419
imp 1420 79
all 1421
imp 1422 79
* 1 1419
+ 1424 17
= 222 1425
imp 1426 79
all 1427
imp 1428 79
imp 1429 79
imp 1423 1430
imp 1431 79
* 223 331
s 1433
= 97 1434
imp 1435 79
all 1436
imp 1437 79
* 1 1434
+ 1439 17
= 179 1440
imp 1441 79
all 1442
imp 1443 79
imp 1444 79
imp 1438 1445
imp 1446 79
= 97 381
imp 1448 79
all 1449
imp 1450 79
imp 1451 218
all 1452
all 1453
s 226
* 1455 5
s 1456
= 262 1457
imp 1458 79
all 1459
imp 1460 79
* 1 1457
+ 1462 98
= 17 1463
imp 1464 79
all 1465
imp 1466 79
imp 1467 79
imp 1461 1468
imp 1469 79
imp 1470 79
imp 1454 1471
imp 1472 79
imp 1473 79
imp 178 1474
imp 1475 79
imp 1476 79
all 1477
imp 1478 79
imp 1479 79
all 1480
imp 1481 79
= 942 110
imp 1483 79
all 1484
imp 1485 79
imp 1486 322
+ 110 1
= 1488 344
imp 1489 79
all 1490
imp 1491 79
+ 331 76
= 1493 952
= 97 334
imp 1495 79
all 1496
imp 1497 79
imp 1498 218
all 1499
all 1500
* 344 5
s 1502
= 380 1503
imp 1504 79
all 1505
imp 1506 79
* 1 1503
+ 1508 145
= 17 1509
imp 1510 79
all 1511
imp 1512 79
imp 1513 79
imp 1507 1514
imp 1515 79
imp 1516 79
imp 1501 1517
imp 1518 79
imp 1519 79
imp 178 1520
imp 1521 79
imp 1522 79
all 1523
imp 1524 79
imp 1525 79
all 1526
imp 1527 79
imp 1528 450
imp 1529 79
imp 1530 79
imp 992 1531
imp 1532 79
imp 1533 79
imp 1494 1534
imp 1535 79
imp 1536 79
all 1537
imp 1538 79
imp 1539 79
all 1540
imp 1541 79
imp 1542 79
all 1543
imp 1544 79
imp 1545 79
all 1546
imp 1547 79
imp 1492 1548
imp 1549 79
imp 1487 1550
imp 1551 79
imp 1552 476
imp 1553 79
imp 1554 79
imp 316 1555
imp 1556 79
imp 1557 79
imp 1482 1558
imp 1559 79
imp 1560 79
imp 941 1561
imp 1562 79
imp 1563 79
all 1564
imp 1565 79
imp 1566 79
all 1567
imp 1568 79
imp 1569 79
all 1570
imp 1571 79
imp 1572 79
all 1573
imp 1574 79
imp 1575 501
imp 1576 79
imp 1577 79
imp 1447 1578
imp 1579 79
imp 1580 79
all 1581
imp 1582 79
imp 1583 79
all 1584
imp 1585 79
s 146
* 1587 98
s 1588
= 830 1589
imp 1590 79
all 1591
imp 1592 79
* 1 1589
+ 1594 18
= 222 1595
imp 1596 79
all 1597
imp 1598 79
imp 1599 79
imp 1593 1600
imp 1601 79
imp 1602 79
imp 1586 1603
imp 1604 79
imp 1605 79
imp 1432 1606
imp 1607 79
imp 1608 79
all 1609
imp 1610 79
imp 1611 79
all 1612
imp 1613 79
* 261 222
s 1615
= 97 1616
imp 1617 79
all 1618
imp 1619 79
* 1 1616
+ 1621 17
= 120 1622
imp 1623 79
all 1624
imp 1625 79
imp 1626 79
imp 1620 1627
imp 1628 79
s 120
* 1630 179
s 1631
= 97 1632
imp 1633 79
all 1634
imp 1635 79
* 1 1632
+ 1637 17
= 600 1638
imp 1639 79
all 1640
imp 1641 79
imp 1642 79
imp 1636 1643
imp 1644 79
= 97 683
imp 1646 79
all 1647
imp 1648 79
imp 1649 218
all 1650
all 1651
s 332
* 1653 5
s 1654
= 262 1655
imp 1656 79
all 1657
imp 1658 79
* 1 1655
+ 1660 98
= 17 1661
imp 1662 79
all 1663
imp 1664 79
imp 1665 79
imp 1659 1666
imp 1667 79
imp 1668 79
imp 1652 1669
imp 1670 79
imp 1671 79
imp 178 1672
imp 1673 79
imp 1674 79
all 1675
imp 1676 79
imp 1677 79
all 1678
imp 1679 79
= 1124 329
imp 1681 79
all 1682
imp 1683 79
imp 1684 322
+ 329 1
= 1686 619
imp 1687 79
all 1688
imp 1689 79
+ 179 76
= 1691 1134
= 380 621
imp 1693 79
all 1694
imp 1695 79
+ 626 145
= 17 1697
imp 1698 79
all 1699
imp 1700 79
imp 1701 79
imp 1696 1702
imp 1703 79
imp 1704 79
imp 617 1705
imp 1706 79
imp 1707 79
imp 178 1708
imp 1709 79
imp 1710 79
all 1711
imp 1712 79
imp 1713 79
all 1714
imp 1715 79
imp 1716 450
imp 1717 79
imp 1718 79
imp 1172 1719
imp 1720 79
imp 1721 79
imp 1692 1722
imp 1723 79
imp 1724 79
all 1725
imp 1726 79
imp 1727 79
all 1728
imp 1729 79
imp 1730 79
all 1731
imp 1732 79
imp 1733 79
all 1734
imp 1735 79
imp 1690 1736
imp 1737 79
imp 1685 1738
imp 1739 79
imp 1740 476
imp 1741 79
imp 1742 79
imp 316 1743
imp 1744 79
imp 1745 79
imp 1680 1746
imp 1747 79
imp 1748 79
imp 1122 1749
imp 1750 79
imp 1751 79
all 1752
imp 1753 79
imp 1754 79
all 1755
imp 1756 79
imp 1757 79
all 1758
imp 1759 79
imp 1760 79
all 1761
imp 1762 79
imp 1763 501
imp 1764 79
imp 1765 79
imp 1645 1766
imp 1767 79
imp 1768 79
all 1769
imp 1770 79
imp 1771 79
all 1772
imp 1773 79
s 261
* 1775 222
s 1776
= 830 1777
imp 1778 79
all 1779
imp 1780 79
* 1 1777
+ 1782 18
= 120 1783
imp 1784 79
all 1785
imp 1786 79
imp 1787 79
imp 1781 1788
imp 1789 79
imp 1790 79
imp 1774 1791
imp 1792 79
imp 1793 79
imp 1629 1794
imp 1795 79
imp 1796 79
all 1797
imp 1798 79
imp 1799 79
all 1800
imp 1801 79
= 417 1419
imp 1803 79
all 1804
imp 1805 79
+ 1424 76
= 222 1807
imp 1808 79
all 1809
imp 1810 79
imp 1811 79
imp 1806 1812
imp 1813 79
+ 76 5
s 1815
+ 1816 1
= 1817 1589
imp 1818 79
all 1819
imp 1820 79
+ 1594 1815
= 222 1822
imp 1823 79
all 1824
imp 1825 79
imp 1826 79
imp 1821 1827
imp 1828 79
imp 1829 79
imp 1586 1830
imp 1831 79
imp 1832 79
imp 1814 1833
imp 1834 79
imp 1835 79
all 1836
imp 1837 79
spec 1800 5 872
spec 1836 1 872
mp 593 872 872
= 417 127
imp 1842 79
all 1843
imp 1844 79
= 97 110
imp 1846 79
all 1847
imp 1848 79
* 96 179
s 1850
= 7 1851
imp 1852 79
all 1853
imp 1854 79
* 1 1851
+ 1856 5
= 600 1857
imp 1858 79
all 1859
imp 1860 79
imp 1861 79
imp 1855 1862
imp 1863 79
* 96 225
s 1865
= 7 1866
imp 1867 79
all 1868
imp 1869 79
* 1 1866
+ 1871 5
= 331 1872
imp 1873 79
all 1874
imp 1875 79
imp 1876 79
imp 1870 1877
imp 1878 79
imp 1864 1879
imp 1849 1880
all 1881
all 1882
= 97 329
imp 1884 79
all 1885
imp 1886 79
* 96 600
s 1888
= 7 1889
imp 1890 79
all 1891
imp 1892 79
* 1 1889
+ 1894 5
= 343 1895
imp 1896 79
all 1897
imp 1898 79
imp 1899 79
imp 1893 1900
imp 1901 79
* 96 331
s 1903
= 7 1904
imp 1905 79
all 1906
imp 1907 79
* 1 1904
+ 1909 5
= 179 1910
imp 1911 79
all 1912
imp 1913 79
imp 1914 79
imp 1908 1915
imp 1916 79
imp 1902 1917
imp 1887 1918
all 1919
all 1920
= 380 103
imp 1922 79
all 1923
imp 1924 79
* 223 600
s 1926
= 97 1927
imp 1928 79
all 1929
imp 1930 79
* 1 1927
+ 1932 17
= 343 1933
imp 1934 79
all 1935
imp 1936 79
imp 1937 79
imp 1931 1938
imp 1939 79
imp 1940 1578
imp 1941 79
imp 1942 79
all 1943
imp 1944 79
imp 1945 79
all 1946
imp 1947 79
imp 1948 1586
imp 1925 1949
imp 1921 1950
= 97 225
imp 1952 79
all 1953
imp 1954 79
* 96 343
s 1956
= 7 1957
imp 1958 79
all 1959
imp 1960 79
* 1 1957
+ 1962 5
= 618 1963
imp 1964 79
all 1965
imp 1966 79
imp 1967 79
imp 1961 1968
imp 1969 79
imp 1970 1864
imp 1955 1971
all 1972
all 1973
* 146 343
s 1975
= 97 1976
imp 1977 79
all 1978
imp 1979 79
* 1 1976
+ 1981 17
= 618 1982
imp 1983 79
all 1984
imp 1985 79
imp 1986 79
imp 1980 1987
imp 1988 79
= 1124 127
imp 1990 79
all 1991
imp 1992 79
imp 1993 322
= 324 619
imp 1995 79
all 1996
imp 1997 79
= 330 1134
imp 1172 453
imp 2000 79
imp 2001 79
imp 1999 2002
imp 2003 79
imp 2004 79
all 2005
imp 2006 79
imp 2007 79
all 2008
imp 2009 79
imp 2010 79
all 2011
imp 2012 79
imp 2013 79
all 2014
imp 2015 79
imp 1998 2016
imp 2017 79
imp 1994 2018
imp 2019 79
imp 2020 476
imp 2021 79
imp 2022 79
imp 316 2023
imp 2024 79
imp 2025 79
imp 291 2026
imp 2027 79
imp 2028 79
imp 1122 2029
imp 2030 79
imp 2031 79
all 2032
imp 2033 79
imp 2034 79
all 2035
imp 2036 79
imp 2037 79
all 2038
imp 2039 79
imp 2040 79
all 2041
imp 2042 79
imp 2043 501
imp 2044 79
imp 2045 79
imp 1989 2046
imp 2047 79
imp 2048 79
all 2049
imp 2050 79
imp 2051 79
all 2052
imp 2053 79
* 146 179
s 2055
= 97 2056
imp 2057 79
all 2058
imp 2059 79
* 1 2056
+ 2061 17
= 600 2062
imp 2063 79
all 2064
imp 2065 79
imp 2066 79
imp 2060 2067
imp 2068 79
imp 2069 2046
imp 2070 79
imp 2071 79
all 2072
imp 2073 79
imp 2074 79
all 2075
imp 2076 79
imp 2054 2077
imp 1849 2078
imp 1974 2079
all 2080
* 96 618
s 2082
= 7 2083
imp 2084 79
all 2085
imp 2086 79
* 1 2083
+ 2088 5
= 334 2089
imp 2090 79
all 2091
imp 2092 79
imp 2093 79
imp 2087 2094
imp 2095 79
imp 2096 1902
imp 102 2097
all 2098
all 2099
* 146 618
s 2101
= 97 2102
imp 2103 79
all 2104
imp 2105 79
* 1 2102
+ 2107 17
= 334 2108
imp 2109 79
all 2110
imp 2111 79
imp 2112 79
imp 2106 2113
imp 2114 79
= 97 963
imp 2116 79
all 2117
imp 2118 79
imp 2119 218
all 2120
all 2121
* 1134 5
s 2123
= 224 2124
imp 2125 79
all 2126
imp 2127 79
* 1 2124
+ 2129 222
= 17 2130
imp 2131 79
all 2132
imp 2133 79
imp 2134 79
imp 2128 2135
imp 2136 79
imp 2137 79
imp 2122 2138
imp 2139 79
imp 2140 79
imp 178 2141
imp 2142 79
imp 2143 79
all 2144
imp 2145 79
imp 2146 79
all 2147
imp 2148 79
s 335
+ 2150 1
= 2151 127
imp 2152 79
all 2153
imp 2154 79
imp 2155 322
= 324 335
imp 2157 79
all 2158
imp 2159 79
= 330 708
v n26
s 2162
= 97 2163
imp 2164 79
all 2165
imp 2166 79
imp 2167 218
all 2168
all 2169
s 955
* 2171 5
s 2172
= 262 2173
imp 2174 79
all 2175
imp 2176 79
* 1 2173
+ 2178 98
= 17 2179
imp 2180 79
all 2181
imp 2182 79
imp 2183 79
imp 2177 2184
imp 2185 79
imp 2186 79
imp 2170 2187
imp 2188 79
imp 2189 79
imp 178 2190
imp 2191 79
imp 2192 79
all 2193
imp 2194 79
imp 2195 79
all 2196
imp 2197 79
imp 2198 453
imp 2199 79
imp 2200 79
imp 2161 2201
imp 2202 79
imp 2203 79
all 2204
imp 2205 79
imp 2206 79
all 2207
imp 2208 79
imp 2209 79
all 2210
imp 2211 79
imp 2212 79
all 2213
imp 2214 79
imp 2160 2215
imp 2216 79
imp 2156 2217
imp 2218 79
imp 2219 476
imp 2220 79
imp 2221 79
imp 316 2222
imp 2223 79
imp 2224 79
imp 291 2225
imp 2226 79
imp 2227 79
imp 2149 2228
imp 2229 79
imp 2230 79
all 2231
imp 2232 79
imp 2233 79
all 2234
imp 2235 79
imp 2236 79
all 2237
imp 2238 79
imp 2239 79
all 2240
imp 2241 79
imp 2242 501
imp 2243 79
imp 2244 79
imp 2115 2245
imp 2246 79
imp 2247 79
all 2248
imp 2249 79
imp 2250 79
all 2251
imp 2252 79
* 146 600
s 2254
= 97 2255
imp 2256 79
all 2257
imp 2258 79
* 1 2255
+ 2260 17
= 343 2261
imp 2262 79
all 2263
imp 2264 79
imp 2265 79
imp 2259 2266
imp 2267 79
imp 2268 2245
imp 2269 79
imp 2270 79
all 2271
imp 2272 79
imp 2273 79
all 2274
imp 2275 79
imp 2253 2276
imp 144 2277
imp 2100 2278
all 2279
all 2280
* 96 334
s 2282
= 7 2283
imp 2284 79
all 2285
imp 2286 79
* 1 2283
+ 2288 5
= 610 2289
imp 2290 79
all 2291
imp 2292 79
imp 2293 79
imp 2287 2294
imp 2295 79
imp 2296 1970
imp 102 2297
all 2298
all 2299
* 146 334
s 2301
= 97 2302
imp 2303 79
all 2304
imp 2305 79
* 1 2302
+ 2307 17
= 610 2308
imp 2309 79
all 2310
imp 2311 79
imp 2312 79
imp 2306 2313
imp 2314 79
imp 2315 504
imp 2316 79
imp 2317 79
all 2318
imp 2319 79
imp 2320 79
all 2321
imp 2322 79
imp 1989 504
imp 2324 79
imp 2325 79
all 2326
imp 2327 79
imp 2328 79
all 2329
imp 2330 79
imp 2323 2331
imp 144 2332
imp 2300 2333
all 2334
all 2335
all 2336
* 96 610
s 2338
= 7 2339
imp 2340 79
all 2341
imp 2342 79
* 1 2339
+ 2344 5
= 907 2345
imp 2346 79
all 2347
imp 2348 79
imp 2349 79
imp 2343 2350
imp 2351 79
= 334 129
imp 2353 79
all 2354
imp 2355 79
imp 2356 79
imp 126 2357
imp 2358 79
imp 2352 2359
imp 102 2360
all 2361
all 2362
* 146 610
s 2364
= 97 2365
imp 2366 79
all 2367
imp 2368 79
* 1 2365
+ 2370 17
= 907 2371
imp 2372 79
all 2373
imp 2374 79
imp 2375 79
imp 2369 2376
imp 2377 79
imp 2378 504
imp 2379 79
imp 2380 79
all 2381
imp 2382 79
imp 2383 79
all 2384
imp 2385 79
= 334 520
imp 2387 79
all 2388
imp 2389 79
imp 2390 79
imp 518 2391
imp 2392 79
imp 2393 504
imp 2394 79
imp 2395 79
all 2396
imp 2397 79
imp 2398 79
all 2399
imp 2400 79
imp 2386 2401
imp 144 2402
imp 2363 2403
all 2404
all 2405
all 2406
all 2407
* 96 907
s 2409
= 7 2410
imp 2411 79
all 2412
imp 2413 79
* 1 2410
+ 2415 5
= 707 2416
imp 2417 79
all 2418
imp 2419 79
imp 2420 79
imp 2414 2421
imp 2422 79
imp 2423 136
imp 102 2424
all 2425
all 2426
* 146 907
s 2428
= 97 2429
imp 2430 79
all 2431
imp 2432 79
* 1 2429
+ 2434 17
= 707 2435
imp 2436 79
all 2437
imp 2438 79
imp 2439 79
imp 2433 2440
imp 2441 79
imp 2442 504
imp 2443 79
imp 2444 79
all 2445
imp 2446 79
imp 2447 79
all 2448
imp 2449 79
imp 2450 535
imp 144 2451
imp 2427 2452
all 2453
all 2454
all 2455
all 2456
all 2457
= 963 112
imp 2459 79
all 2460
imp 2461 79
imp 2462 79
imp 109 2463
imp 2464 79
imp 2465 136
imp 102 2466
all 2467
all 2468
= 963 154
imp 2470 79
all 2471
imp 2472 79
imp 2473 79
imp 152 2474
imp 2475 79
imp 2476 504
imp 2477 79
imp 2478 79
all 2479
imp 2480 79
imp 2481 79
all 2482
imp 2483 79
imp 2484 535
imp 144 2485
imp 2469 2486
all 2487
all 2488
all 2489
all 2490
all 2491
all 2492
mp 546 872 872
spec 545 225 2494
spec 2493 329 2495
spec 2458 110 2496
spec 2408 103 2497
spec 2337 127 2498
spec 2281 120 2499
spec 2081 17 2500
spec 1951 1 2501
mp 1883 2502 872
+ 120 1
= 2504 127
imp 2505 79
all 2506
imp 2507 79
= 417 120
imp 2509 79
all 2510
imp 2511 79
= 380 127
imp 2513 79
all 2514
imp 2515 79
= 324 5
imp 2517 79
all 2518
imp 2519 79
= 380 5
imp 2521 79
all 2522
imp 2523 79
imp 2520 2524
imp 2516 2525
= 262 17
imp 2527 79
all 2528
imp 2529 79
= 262 5
imp 2531 79
all 2532
imp 2533 79
imp 86 2534
imp 2530 2535
all 2536
spec 94 96 872
spec 2537 222 2538
spec 2526 120 2539
mp 2512 2540 872
mp 2508 2541 872
mp 1845 2503 2542
mp 828 2543 872
mp 1327 872 2544
mp 846 2545 872
intro 2546
mp 1329 1841 2547
intro 2548
mp 1332 1840 2549
intro 2550
mp 1838 1839 2551
intro 2552
intro 2553
mp 846 872 872
intro 2555
intro 2556
mp 848 872 2557
intro 2558
dne 2559
mp 846 2554 2560
intro 2561
mp 828 872 872
intro 2563
intro 2564
mp 848 872 2565
intro 2566
dne 2567
mp 828 2562 2568
intro 2569
mp 849 872 872
intro 2571
intro 2572
mp 851 872 2573
intro 2574
dne 2575
mp 849 2570 2576
intro 2577
intro 1841
intro 2579
mp 851 872 2580
intro 2581
dne 2582
mp 593 2578 2583
intro 2584
mp 852 2585 872
mp 1802 872 2586
intro 2587
gen 2588
mp 854 872 2589
intro 2590
dne 2591
mp 1614 872 2592
intro 2593
gen 2594
mp 857 1417 2595
intro 2596
dne 2597
intro 2598
gen 2599
mp 1340 1349 2600
intro 2601
mp 1343 1348 2602
intro 2603
mp 1346 1347 2604
intro 2605
mp 1303 1304 2606
intro 2607
intro 2608
mp 860 872 872
intro 2610
intro 2611
mp 862 872 2612
intro 2613
dne 2614
mp 860 2609 2615
intro 2616
intro 1349
intro 2618
mp 862 872 2619
intro 2620
dne 2621
mp 574 2617 2622
intro 2623
mp 863 872 872
intro 2625
intro 2626
mp 865 872 2627
intro 2628
dne 2629
mp 863 2624 2630
intro 2631
intro 1348
intro 2633
mp 865 872 2634
intro 2635
dne 2636
mp 559 2632 2637
intro 2638
mp 866 2639 872
mp 1252 872 2640
intro 2641
gen 2642
mp 868 872 2643
intro 2644
dne 2645
mp 1072 872 2646
intro 2647
gen 2648
mp 871 872 2649
intro 2650
dne 2651
intro 2652
intro 2653
intro 2654
gen 2655
gen 2656
gen 2657
gen 2658
gen 2659
gen 2660
gen 2661
gen 2662
intro 2663
intro 2664
intro 872
mp 547 2665 2666
intro 2667
+ 145 1
= 2669 17
imp 2670 79
all 2671
imp 2672 79
+ 98 1
= 2674 76
imp 2675 79
all 2676
imp 2677 79
+ 145 8
= 2679 17
spec 2676 8 872
+ 98 18
= 2682 1
= 1 76
+ 145 5
= 1 2685
refl 77
law 2687
subst 2686 77 17 872 2688
refl 17
law 2690
subst 2684 17 77 2689 2691
= 2682 13
= 1 145
+ 98 17
= 1 2695
refl 2685
law 2697
subst 2696 2685 76 872 2698
refl 76
law 2700
subst 2694 76 2685 2699 2701
+ 5 145
+ 1 2703
+ 2685 1
+ 2695 5
= 1 2706
= 2706 1
+ 2703 1
+ 17 98
+ 2710 5
= 2711 1
+ 1 145
+ 5 2713
+ 76 8
+ 5 77
= 2715 2716
all 2717
spec 34 5 872
spec 2718 1 2719
spec 32 145 2720
+ 5 2669
+ 98 5
+ 17 2723
= 2724 25
+ 1 98
= 2674 2726
spec 15 145 872
spec 2727 1 2728
refl 2722
law 2730
subst 2725 2669 2713 2729 2731
+ 2710 1
+ 17 2674
= 2733 2734
+ 1815 1
= 2736 2715
all 2737
spec 23 5 872
spec 2738 145 2739
spec 2735 1 2740
subst 2712 2722 2714 2732 2741
subst 2712 2714 2704 2721 2742
= 2706 13
spec 2727 5 2728
refl 2705
law 2746
subst 2744 2685 2703 2745 2747
subst 2708 2709 2704 2743 2748
subst 2707 2705 2704 2749 2747
+ 145 13
+ 5 17
+ 98 2752
= 2753 1
+ 1 2685
+ 5 2695
= 2756 8
refl 2755
law 2758
subst 2757 2685 2703 2745 2759
+ 98 8
+ 5 2674
= 2761 2762
+ 222 8
+ 222 1
+ 5 2765
= 2764 2766
all 2767
spec 34 145 872
spec 2768 1 2769
spec 2763 5 2770
subst 2754 2755 2704 2760 2771
= 2682 2674
+ 1 17
= 25 2774
spec 15 5 872
spec 2775 1 2776
refl 2679
law 2778
subst 2773 8 13 2777 2779
subst 2683 2751 2704 2772 2780
subst 2683 2704 2705 2750 2781
subst 2693 2685 76 2702 2782
subst 2683 77 17 2692 2783
mp 2680 2681 2784
intro 2785
mp 2678 872 2786
intro 2787
gen 2788
mp 81 872 2789
intro 2790
dne 2791
mp 2673 872 2792
intro 2793
gen 2794
mp 81 872 2795
intro 2796
dne 2797
intro 2798
intro 2799
gen 2800
gen 2801
gen 2802
mp 95 2668 2803
intro 2804
s 1
* 57 2806
* 5 2806
* 17 2808
= 2807 2809
imp 72 2810
all 2811
* 47 0
* 1 0
* 5 2814
= 2813 2815
ind 72
* 57 0
= 2818 1
= 0 1
* 5 0
* 17 0
= 2822 58
= 1 2821
mul0 1
law 2825
refl 2814
law 2827
subst 2824 2814 0 2826 2828
refl 2821
law 2830
subst 2823 0 2814 2829 2831
= 1 2822
mul0 5
law 2834
subst 2833 2821 0 2835 2831
subst 2820 2821 2815 2832 2836
mul0 47
law 2838
subst 2819 0 2815 2837 2839
mp 2816 2817 2840
* 304 6
= 2842 1
+ 70 57
* 304 5
+ 2845 304
= 2846 1
+ 71 57
* 76 57
+ 2849 304
= 2850 1
+ 47 5
* 17 2852
+ 57 17
* 76 2854
* 76 1
= 2855 2856
* 17 6
= 1 2858
mulS 5 1
law 2860
refl 2808
law 2862
subst 2859 2808 2852 2861 2863
refl 2853
law 2865
subst 2857 2852 2808 2864 2866
= 1 2855
+ 57 1
* 76 2869
+ 2849 2856
= 2870 2871
* 145 8
* 145 5
* 145 1
+ 2874 2875
= 2873 2876
all 2877
spec 62 17 872
spec 2878 47 2879
spec 2872 5 2880
subst 2868 2853 2848 2881 2866
subst 2851 2853 2809 2867 2882
+ 1 304
= 2846 2884
refl 2844
law 2886
subst 2885 70 71 872 2887
subst 2847 2848 2809 2883 2888
mulS 57 1
law 2890
subst 2843 2844 2809 2889 2891
intro 2892
gen 2893
mp 2812 2841 2894
gen 2895
gen 2896
mp 75 2805 2897
intro 2898
+ 76 17
* 2900 5
= 2901 1
* 1 18
* 5 2900
= 2904 1
* 1 17
+ 2906 52
* 5 76
* 5 17
+ 2908 2909
= 2910 1
+ 58 52
* 76 5
+ 2913 2909
+ 2913 1
= 2914 2915
spec 54 1 872
spec 53 5 2917
refl 2912
law 2919
subst 2916 52 47 2918 2920
+ 1 2909
= 2910 2922
spec 53 17 2917
refl 2907
law 2925
subst 2923 2906 58 2924 2926
subst 2911 2912 65 2921 2927
* 5 77
+ 2908 47
= 2929 2930
spec 62 1 872
spec 61 17 2932
spec 2931 5 2933
subst 2905 2907 65 2928 2934
* 2900 1
* 1 2900
= 2936 2937
spec 54 18 872
spec 2938 1 2939
subst 2902 2903 65 2935 2940
gen 2941
gen 2942
gen 2943
mp 69 2899 2944
intro 2945
+ 5 2806
* 17 2947
* 17 2806
+ 57 2949
= 2948 2950
imp 60 2951
all 2952
+ 1 0
* 5 2954
+ 47 2821
= 2955 2956
ind 60
+ 5 0
* 17 2959
= 2960 1
= 57 1
+ 47 0
+ 57 0
= 2964 2869
refl 2963
law 2966
subst 2965 0 2821 2836 2967
= 1 2964
add0 47
law 2970
subst 2969 2963 47 2971 2967
subst 2962 2963 2956 2968 2972
= 2960 58
add0 1
law 2975
refl 2955
law 2977
subst 2974 2954 1 2976 2978
subst 2961 47 2956 2973 2979
mp 2957 2958 2980
+ 17 6
* 76 2982
= 2983 1
* 17 9
* 76 829
= 2986 1
+ 56 17
* 76 18
+ 2989 76
= 2990 1
+ 59 17
+ 304 2913
+ 2993 76
= 2994 1
+ 58 17
+ 57 2996
+ 2913 76
+ 304 2998
= 2999 305
* 76 6
= 1 3001
mulS 17 1
law 3003
refl 2949
law 3005
subst 3002 2949 2996 3004 3006
refl 2997
law 3008
subst 3000 2996 2949 3007 3009
+ 2993 1
+ 304 2915
= 3011 3012
* 145 76
+ 3014 5
+ 3015 1
+ 3014 8
= 3016 3017
all 3018
spec 23 57 872
spec 3019 58 3020
spec 3013 17 3021
subst 2995 2997 2950 3010 3022
+ 1 76
= 2990 3024
refl 2988
law 3026
subst 3025 56 59 872 3027
subst 2991 2992 2950 3023 3028
mulS 17 8
law 3030
subst 2987 2988 2950 3029 3031
= 2983 2856
addS 5 1
law 3034
refl 2948
law 3036
subst 3033 2947 9 3035 3037
subst 2984 2985 2950 3032 3038
intro 3039
gen 3040
mp 2953 2981 3041
gen 3042
gen 3043
mp 63 2946 3044
intro 3045
* 2806 5
= 2808 3047
imp 53 3048
all 3049
= 2814 36
ind 53
= 2821 1
* 0 5
= 1 3054
spec 37 1 872
refl 36
law 3057
subst 3055 36 0 3056 3058
subst 3053 0 36 3059 2826
mp 3051 3052 3060
= 2858 1
= 2854 1
+ 52 5
* 6 17
= 1 3065
spec 50 1 872
spec 49 5 3067
refl 3047
law 3069
subst 3066 3047 3064 3068 3070
= 2854 2774
refl 2852
law 3073
subst 3072 47 52 872 3074
subst 3063 3064 3047 3071 3075
subst 3062 2852 3047 3076 2861
intro 3077
gen 3078
mp 3050 3061 3079
gen 3080
mp 55 3046 3081
intro 3082
* 6 2806
+ 2808 2806
= 3084 3085
imp 49 3086
all 3087
* 2806 0
+ 2814 0
= 3089 3090
ind 49
* 6 0
= 3093 1
+ 2821 0
= 1 3095
add0 2814
law 3097
refl 3090
law 3099
subst 3096 3090 2814 3098 3100
subst 2820 2814 3090 3101 2829
mul0 2806
law 3103
subst 3094 0 3090 3102 3104
mp 3091 3092 3105
* 96 6
= 3107 1
+ 46 6
+ 199 96
= 3110 1
+ 48 6
+ 57 5
+ 3113 96
= 3114 1
+ 48 5
s 3116
+ 3113 17
s 3118
= 3119 1
+ 2852 1
s 3121
+ 2854 5
s 3123
= 3124 1
+ 2852 2806
+ 2854 6
+ 1 6
= 3127 3128
refl 3126
law 3130
subst 3129 2852 2808 2864 3131
= 1 3127
addS 2852 1
law 3134
subst 3133 3126 3122 3135 3131
subst 3125 3126 3085 3132 3136
= 3119 2806
+ 3113 1
+ 2869 5
= 3139 3140
+ 304 5
+ 3142 1
+ 305 5
= 3143 3144
all 3145
spec 29 47 872
spec 3146 1 3147
spec 3141 5 3148
refl 3117
law 3150
subst 3138 3116 3121 3149 3151
subst 3120 3122 3085 3137 3152
addS 48 5
law 3154
subst 3115 3117 3085 3153 3155
+ 1 96
= 3110 3157
refl 3109
law 3159
subst 3158 46 48 872 3160
subst 3111 3112 3085 3156 3161
mulS 6 1
law 3163
subst 3108 3109 3085 3162 3164
intro 3165
gen 3166
mp 3088 3106 3167
gen 3168
mp 51 3083 3169
intro 3170
* 39 2806
= 3172 2806
imp 44 3173
all 3174
* 39 0
= 3176 0
ind 44
mul0 39
law 3179
mp 3177 3178 3180
* 39 6
= 3182 1
+ 43 39
+ 164 39
= 3185 1
+ 43 0
s 3187
+ 164 0
s 3189
= 3190 1
s 43
= 165 2806
refl 3192
law 3194
subst 3193 43 1 872 3195
= 3190 2806
add0 43
law 3198
refl 3188
law 3200
subst 3197 3187 43 3199 3201
subst 3191 3192 2806 3196 3202
addS 43 0
law 3204
subst 3186 3188 2806 3203 3205
mulS 39 1
law 3207
subst 3183 3184 2806 3206 3208
intro 3209
gen 3210
mp 3175 3181 3211
mp 45 3171 3212
intro 3213
* 5 39
= 3215 1
+ 2814 1
+ 2821 5
= 3218 1
spec 3 1 872
= 3218 13
refl 3217
law 3222
subst 3221 2814 0 2826 3223
subst 3219 2 1 3220 3224
mulS 1 0
law 3226
subst 3216 3217 1 3225 3227
gen 3228
mp 42 3214 3229
intro 3230
* 0 2806
= 3232 0
imp 37 3233
all 3234
* 0 0
= 3236 0
ind 37
mul0 0
law 3239
mp 3237 3238 3240
* 0 6
= 3242 1
+ 36 0
+ 3054 0
= 3245 1
add0 36
law 3247
subst 3246 36 0 872 3248
mulS 0 1
law 3250
subst 3243 3244 0 3249 3251
intro 3252
gen 3253
mp 3235 3241 3254
mp 38 3231 3255
intro 3256
+ 76 18
= 3258 1
+ 2900 5
= 3260 1
+ 2752 1
+ 17 76
+ 3263 1
+ 17 77
= 3264 3265
spec 2738 17 2739
spec 3266 1 3267
= 3260 13
= 77 3024
spec 15 17 872
spec 3270 5 3271
refl 19
law 3273
subst 3269 18 2752 3272 3274
subst 3261 3262 31 3268 3275
= 1 3260
+ 2900 1
+ 76 25
= 3278 3279
= 2705 2679
all 3281
spec 23 17 872
spec 3282 5 3283
spec 3280 1 3284
subst 3277 19 20 3285 3274
subst 3259 19 31 3276 3286
gen 3287
gen 3288
gen 3289
mp 35 3257 3290
intro 3291
+ 17 13
+ 1815 17
= 1 3294
spec 3282 1 3283
spec 2737 5 3296
refl 26
law 3298
subst 3295 26 3293 3297 3299
= 3258 77
refl 20
law 3302
subst 3301 8 13 2777 3303
subst 3259 3293 26 3300 3304
subst 3261 20 26 3305 3285
gen 3306
gen 3307
gen 3308
mp 30 3292 3309
intro 3310
+ 18 2806
+ 17 2947
= 3312 3313
imp 21 3314
all 3315
+ 8 0
+ 5 2954
= 3317 3318
ind 21
+ 18 0
= 3321 1
= 18 25
= 1 2959
refl 2954
law 3325
subst 3324 2954 1 2976 3326
refl 8
law 3328
subst 3323 1 2954 3327 3329
add0 8
law 3331
subst 3322 8 3318 3330 3332
mp 3319 3320 3333
+ 2900 6
= 3335 1
s 19
s 3260
= 3338 1
s 20
s 3258
= 3341 1
+ 17 9
+ 76 829
= 3344 77
= 1 2982
refl 2947
law 3347
subst 3346 2947 9 3035 3348
refl 3343
law 3350
subst 3345 9 2947 3349 3351
= 1 3344
addS 17 8
law 3354
subst 3353 3343 3340 3355 3351
subst 3342 3343 3313 3352 3356
= 3338 2806
refl 3337
law 3359
subst 3358 19 20 872 3360
subst 3339 3340 3313 3357 3361
addS 18 1
law 3363
subst 3336 3337 3313 3362 3364
intro 3365
gen 3366
mp 3316 3334 3367
gen 3368
gen 3369
mp 24 3311 3370
intro 3371
+ 2806 5
= 2947 3373
imp 14 3374
all 3375
= 2954 2
ind 14
= 2959 1
+ 0 5
= 1 3380
refl 2
law 3382
subst 3381 2 1 3220 3383
subst 3379 1 2 3384 2976
mp 3377 3378 3385
= 2982 1
= 829 1
s 13
+ 6 17
= 1 3390
spec 11 1 872
spec 10 5 3392
refl 3373
law 3394
subst 3391 3373 3389 3393 3395
= 829 2806
refl 9
law 3398
subst 3397 8 13 872 3399
subst 3388 3389 3373 3396 3400
subst 3387 9 3373 3401 3035
intro 3402
gen 3403
mp 3376 3386 3404
gen 3405
mp 16 3372 3406
intro 3407
+ 6 2806
s 2947
= 3409 3410
imp 10 3411
all 3412
+ 2806 0
s 2954
= 3414 3415
ind 10
+ 6 0
= 3418 1
= 6 2806
refl 2806
law 3421
subst 3420 1 2954 3327 3422
add0 2806
law 3424
subst 3419 2806 3415 3423 3425
mp 3416 3417 3426
+ 96 6
= 3428 1
s 7
+ 96 5
s 3431
= 3432 1
s 9
s 829
= 3435 2806
refl 3434
law 3437
subst 3436 9 2947 3349 3438
= 3432 2806
refl 3430
law 3441
subst 3440 7 9 872 3442
subst 3433 3434 3410 3439 3443
addS 6 1
law 3445
subst 3429 3430 3410 3444 3446
intro 3447
gen 3448
mp 3413 3427 3449
gen 3450
mp 12 3408 3451
intro 3452
+ 0 2806
= 3454 2806
imp 3 3455
all 3456
+ 0 0
= 3458 0
ind 3
add0 0
law 3461
mp 3459 3460 3462
+ 0 6
= 3464 1
s 2
s 3380
= 3467 2806
refl 3466
law 3469
subst 3468 2 1 872 3470
addS 0 1
law 3472
subst 3465 3466 2806 3471 3473
intro 3474
gen 3475
mp 3457 3463 3476
mp 4 3453 3477"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False))))) → (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n10) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ n6)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n11 = 0) → (n12 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n11) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n11) → False)) → False) → ((((n11 * n12) + n14) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ n4)) + n14) = n6) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n6 + n14) = (Nat.succ n4)) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n6 + n14) = (Nat.succ n4)) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ n4)) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n6) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n7 = (n9 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n10) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ n6)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n11 = 0) → (n12 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n11) → False)) → False) → ((∀ n14 : Nat, (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n11) → False)) → False) → ((((n11 * n12) + n14) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ n4)) + n14) = n6) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n6 + n14) = (Nat.succ n4)) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n6 + n14) = (Nat.succ n4)) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ n4)) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n6) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n7 = (n9 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False))))) → (((∀ n8 : Nat, (((n6 + n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n6) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n15) + n21) = (Nat.succ ((Nat.succ n4) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ n10)) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n16 = 0) → (n17 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n16) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n16) → False)) → False) → ((((n16 * n17) + n19) = n15) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ n4)) + n19) = n10) → False)) → False) → (n18 = 0)) → ((((∀ n19 : Nat, (((n10 + n19) = (Nat.succ n4)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n10 + n19) = (Nat.succ n4)) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ n4)) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n10) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n18) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n14 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n12 = (n14 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n6) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n15) + n21) = (Nat.succ ((Nat.succ n4) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ n10)) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n16 = 0) → (n17 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n16) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n16) → False)) → False) → ((((n16 * n17) + n19) = n15) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ n4)) + n19) = n10) → False)) → False) → (n18 = 0)) → ((((∀ n19 : Nat, (((n10 + n19) = (Nat.succ n4)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n10 + n19) = (Nat.succ n4)) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ n4)) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n10) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n18) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n14 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n12 = (n14 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))))))) → ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n5)) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n10) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n10)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ n6))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n15))) + n11)))))))) ∧ ((((n11 = 0) → (n12 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n11)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n11)) ∧ (((n11 * n12) + n14) = n10))))) ∧ ((((∃ n14 : Nat, (((Nat.succ (Nat.succ n4)) + n14) = n6)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n6 + n14) = (Nat.succ n4))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n6 + n14) = (Nat.succ n4)) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ n4))) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n6)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n9 = (n12 * n13)))))))))) ∧ (n7 = (n9 * n8)))))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n10) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n10)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ n6))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n15))) + n11)))))))) ∧ ((((n11 = 0) → (n12 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n11)) → (∃ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n11)) ∧ (((n11 * n12) + n14) = n10))))) ∧ ((((∃ n14 : Nat, (((Nat.succ (Nat.succ n4)) + n14) = n6)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n6 + n14) = (Nat.succ n4))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n6 + n14) = (Nat.succ n4)) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ n4))) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n6)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n9 = (n12 * n13)))))))))) ∧ (n7 = (n9 * n8))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))))))) → ((∃ n8 : Nat, ((n6 + n8) = n5)) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n6)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n15) + n21) = (Nat.succ ((Nat.succ n4) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n15)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ n10))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n20))) + n16)))))))) ∧ ((((n16 = 0) → (n17 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n16)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n16)) ∧ (((n16 * n17) + n19) = n15))))) ∧ ((((∃ n19 : Nat, (((Nat.succ (Nat.succ n4)) + n19) = n10)) → (n18 = 0)) ∧ ((∃ n19 : Nat, ((n10 + n19) = (Nat.succ n4))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n10 + n19) = (Nat.succ n4)) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ n4))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n10)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n18) = n20))))))))))) ∧ (n14 = (n17 * n18)))))))))) ∧ (n12 = (n14 * n13)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n6)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n15) + n21) = (Nat.succ ((Nat.succ n4) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n15)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ n10))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n20))) + n16)))))))) ∧ ((((n16 = 0) → (n17 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n16)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n16)) ∧ (((n16 * n17) + n19) = n15))))) ∧ ((((∃ n19 : Nat, (((Nat.succ (Nat.succ n4)) + n19) = n10)) → (n18 = 0)) ∧ ((∃ n19 : Nat, ((n10 + n19) = (Nat.succ n4))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n10 + n19) = (Nat.succ n4)) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ n4))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n10)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n18) = n20))))))))))) ∧ (n14 = (n17 * n18)))))))))) ∧ (n12 = (n14 * n13)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))))))))))))))) :=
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
