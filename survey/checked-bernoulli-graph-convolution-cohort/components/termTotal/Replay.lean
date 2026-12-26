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
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n11
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
v n6
s 72
+ 73 3
v n9
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
v n10
s 104
= 24 105
imp 106 9
all 107
imp 108 9
imp 109 68
all 110
all 111
v n5
s 113
+ 114 3
v n8
s 116
s 117
* 118 5
s 119
= 115 120
imp 121 9
all 122
imp 123 9
* 3 120
+ 125 113
= 13 126
imp 127 9
all 128
imp 129 9
imp 130 9
imp 124 131
imp 132 9
imp 133 9
imp 112 134
imp 135 9
imp 136 9
imp 22 137
imp 138 9
imp 139 9
all 140
imp 141 9
imp 142 9
all 143
imp 144 9
= 13 0
= 5 0
imp 146 147
+ 1 3
= 149 32
imp 150 9
all 151
imp 152 9
= 31 39
imp 154 9
all 155
imp 156 9
* 32 13
+ 158 3
= 159 39
imp 160 9
imp 157 161
imp 162 9
imp 163 9
all 164
imp 165 9
imp 153 166
imp 167 9
imp 148 168
imp 169 9
v n7
s 171
s 172
+ 173 3
= 174 72
imp 175 9
all 176
imp 177 9
= 3 0
imp 178 179
+ 72 3
= 181 172
imp 182 9
all 183
imp 184 9
+ 75 32
= 186 105
v n15
s 188
= 24 189
imp 190 9
all 191
imp 192 9
imp 193 68
all 194
all 195
v n13
s 197
s 198
* 199 5
s 200
= 115 201
imp 202 9
all 203
imp 204 9
* 3 201
+ 206 113
= 13 207
imp 208 9
all 209
imp 210 9
imp 211 9
imp 205 212
imp 213 9
imp 214 9
imp 196 215
imp 216 9
imp 217 9
imp 22 218
imp 219 9
imp 220 9
all 221
imp 222 9
imp 223 9
all 224
imp 225 9
v n14
= 24 227
imp 228 9
all 229
imp 230 9
imp 231 68
all 232
all 233
s 39
+ 235 3
v n12
s 237
* 238 5
s 239
= 236 240
imp 241 9
all 242
imp 243 9
* 3 240
+ 245 39
= 13 246
imp 247 9
all 248
imp 249 9
imp 250 9
imp 244 251
imp 252 9
imp 253 9
imp 234 254
imp 255 9
imp 256 9
imp 22 257
imp 258 9
imp 259 9
all 260
imp 261 9
imp 262 9
all 263
imp 264 9
= 24 116
imp 266 9
all 267
imp 268 9
imp 269 68
all 270
all 271
s 32
+ 273 3
* 73 5
s 275
= 274 276
imp 277 9
all 278
imp 279 9
* 3 276
+ 281 32
= 13 282
imp 283 9
all 284
imp 285 9
imp 286 9
imp 280 287
imp 288 9
imp 289 9
imp 272 290
imp 291 9
imp 292 9
imp 22 293
imp 294 9
imp 295 9
all 296
imp 297 9
imp 298 9
all 299
imp 300 9
* 5 3
* 302 39
= 303 13
imp 304 9
imp 301 305
imp 306 9
imp 307 9
imp 265 308
imp 309 9
imp 310 9
imp 226 311
imp 312 9
imp 313 9
imp 187 314
imp 315 9
imp 316 9
all 317
imp 318 9
imp 319 9
all 320
imp 321 9
imp 322 9
all 323
imp 324 9
imp 325 9
all 326
imp 327 9
imp 185 328
imp 329 9
imp 180 330
imp 331 9
= 39 302
imp 333 9
imp 332 334
imp 335 9
imp 336 9
imp 170 337
imp 338 9
imp 339 9
imp 145 340
imp 341 9
imp 342 9
imp 103 343
imp 344 9
imp 345 9
all 346
imp 347 9
imp 348 9
all 349
imp 350 9
imp 351 9
all 352
imp 353 9
imp 354 9
all 355
imp 356 9
imp 357 9
all 358
imp 359 9
all 360
all 361
* 235 72
s 363
= 24 364
imp 365 9
all 366
imp 367 9
* 3 364
+ 369 13
= 171 370
imp 371 9
all 372
imp 373 9
imp 374 9
imp 368 375
imp 376 9
= 24 197
imp 378 9
all 379
imp 380 9
imp 381 68
all 382
all 383
s 25
* 385 5
s 386
= 74 387
imp 388 9
all 389
imp 390 9
* 3 387
+ 392 72
= 13 393
imp 394 9
all 395
imp 396 9
imp 397 9
imp 391 398
imp 399 9
imp 400 9
imp 384 401
imp 402 9
imp 403 9
imp 22 404
imp 405 9
imp 406 9
all 407
imp 408 9
imp 409 9
all 410
imp 411 9
= 24 238
imp 413 9
all 414
imp 415 9
imp 416 68
all 417
all 418
s 105
* 420 5
s 421
= 115 422
imp 423 9
all 424
imp 425 9
* 3 422
+ 427 113
= 13 428
imp 429 9
all 430
imp 431 9
imp 432 9
imp 426 433
imp 434 9
imp 435 9
imp 419 436
imp 437 9
imp 438 9
imp 22 439
imp 440 9
imp 441 9
all 442
imp 443 9
imp 444 9
all 445
imp 446 9
s 76
+ 448 3
= 449 116
imp 450 9
all 451
imp 452 9
imp 453 179
+ 116 3
= 455 76
imp 456 9
all 457
imp 458 9
+ 25 32
= 460 238
v n17
s 462
= 24 463
imp 464 9
all 465
imp 466 9
imp 467 68
all 468
all 469
s 189
* 471 5
s 472
= 115 473
imp 474 9
all 475
imp 476 9
* 3 473
+ 478 113
= 13 479
imp 480 9
all 481
imp 482 9
imp 483 9
imp 477 484
imp 485 9
imp 486 9
imp 470 487
imp 488 9
imp 489 9
imp 22 490
imp 491 9
imp 492 9
all 493
imp 494 9
imp 495 9
all 496
imp 497 9
v n16
= 24 499
imp 500 9
all 501
imp 502 9
imp 503 68
all 504
all 505
s 227
* 507 5
s 508
= 236 509
imp 510 9
all 511
imp 512 9
* 3 509
+ 514 39
= 13 515
imp 516 9
all 517
imp 518 9
imp 519 9
imp 513 520
imp 521 9
imp 522 9
imp 506 523
imp 524 9
imp 525 9
imp 22 526
imp 527 9
imp 528 9
all 529
imp 530 9
imp 531 9
all 532
imp 533 9
imp 534 308
imp 535 9
imp 536 9
imp 498 537
imp 538 9
imp 539 9
imp 461 540
imp 541 9
imp 542 9
all 543
imp 544 9
imp 545 9
all 546
imp 547 9
imp 548 9
all 549
imp 550 9
imp 551 9
all 552
imp 553 9
imp 459 554
imp 555 9
imp 454 556
imp 557 9
imp 558 334
imp 559 9
imp 560 9
imp 170 561
imp 562 9
imp 563 9
imp 447 564
imp 565 9
imp 566 9
imp 412 567
imp 568 9
imp 569 9
all 570
imp 571 9
imp 572 9
all 573
imp 574 9
imp 575 9
all 576
imp 577 9
imp 578 9
all 579
imp 580 9
* 3 5
= 13 582
imp 583 9
imp 581 584
imp 585 9
imp 586 9
imp 377 587
imp 588 9
imp 589 9
all 590
imp 591 9
imp 592 9
all 593
imp 594 9
imp 595 9
all 596
imp 597 9
all 598
all 599
all 600
all 601
imp 362 602"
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
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 25 5
imp 82 77
all 83
imp 84 77
s 17
+ 86 1
= 87 6
imp 88 77
all 89
imp 90 77
imp 85 91
all 92
all 93
= 1 0
imp 95 77
s 1
= 5 97
imp 98 77
all 99
imp 100 77
imp 96 101
all 102
= 5 1
imp 104 77
= 87 5
imp 106 77
all 107
imp 108 77
imp 105 109
imp 85 110
all 111
all 112
+ 39 1
= 114 6
imp 115 77
all 116
imp 117 77
all 118
v n3
s 120
= 7 121
imp 122 77
all 123
imp 124 77
* 121 1
+ 126 5
= 127 17
imp 128 77
all 129
imp 130 77
imp 131 77
imp 125 132
imp 133 77
imp 134 77
all 135
imp 136 77
all 137
all 138
* 86 120
s 140
= 7 141
imp 142 77
all 143
imp 144 77
* 141 1
+ 146 5
v n4
= 147 148
imp 149 77
all 150
imp 151 77
imp 152 77
imp 145 153
imp 154 77
* 1 141
+ 156 5
= 148 157
imp 158 77
all 159
imp 160 77
imp 161 77
imp 145 162
imp 163 77
imp 155 164
all 165
all 166
all 167
all 168
imp 164 77
all 170
imp 171 77
all 172
all 173
all 174
s 39
+ 176 1
* 39 5
s 178
= 177 179
imp 180 77
all 181
imp 182 77
* 1 179
+ 184 39
= 17 185
imp 186 77
all 187
imp 188 77
imp 189 77
imp 183 190
imp 191 77
v n11
= 87 193
imp 194 77
all 195
imp 196 77
* 86 5
s 198
+ 199 1
s 86
* 201 120
s 202
= 200 203
imp 204 77
all 205
imp 206 77
* 1 203
+ 208 198
= 148 209
imp 210 77
all 211
imp 212 77
imp 213 77
imp 207 214
imp 215 77
imp 164 216
imp 197 217
all 218
all 219
v n6
s 221
+ 222 1
v n9
s 224
* 225 5
s 226
= 223 227
imp 228 77
all 229
imp 230 77
* 1 227
+ 232 221
= 17 233
imp 234 77
all 235
imp 236 77
imp 237 77
imp 231 238
imp 239 77
imp 240 77
imp 220 241
imp 242 77
imp 243 77
imp 192 244
imp 245 77
imp 246 77
all 247
imp 248 77
imp 249 77
all 250
imp 251 77
v n10
s 253
= 87 254
imp 255 77
all 256
imp 257 77
imp 258 217
all 259
all 260
v n5
s 262
+ 263 1
v n8
s 265
s 266
* 267 5
s 268
= 264 269
imp 270 77
all 271
imp 272 77
* 1 269
+ 274 262
= 17 275
imp 276 77
all 277
imp 278 77
imp 279 77
imp 273 280
imp 281 77
imp 282 77
imp 261 283
imp 284 77
imp 285 77
imp 192 286
imp 287 77
imp 288 77
all 289
imp 290 77
imp 291 77
all 292
imp 293 77
= 17 0
= 5 0
imp 295 296
= 114 120
imp 298 77
all 299
imp 300 77
= 7 148
imp 302 77
all 303
imp 304 77
* 120 17
+ 306 1
= 307 148
imp 308 77
imp 305 309
imp 310 77
imp 311 77
all 312
imp 313 77
imp 301 314
imp 315 77
imp 297 316
imp 317 77
v n7
s 319
s 320
+ 321 1
= 322 221
imp 323 77
all 324
imp 325 77
imp 326 95
+ 221 1
= 328 320
imp 329 77
all 330
imp 331 77
+ 224 120
= 333 254
v n15
s 335
= 87 336
imp 337 77
all 338
imp 339 77
imp 340 217
all 341
all 342
v n13
s 344
s 345
* 346 5
s 347
= 264 348
imp 349 77
all 350
imp 351 77
* 1 348
+ 353 262
= 17 354
imp 355 77
all 356
imp 357 77
imp 358 77
imp 352 359
imp 360 77
imp 361 77
imp 343 362
imp 363 77
imp 364 77
imp 192 365
imp 366 77
imp 367 77
all 368
imp 369 77
imp 370 77
all 371
imp 372 77
v n14
= 87 374
imp 375 77
all 376
imp 377 77
imp 378 217
all 379
all 380
s 148
+ 382 1
v n12
s 384
* 385 5
s 386
= 383 387
imp 388 77
all 389
imp 390 77
* 1 387
+ 392 148
= 17 393
imp 394 77
all 395
imp 396 77
imp 397 77
imp 391 398
imp 399 77
imp 400 77
imp 381 401
imp 402 77
imp 403 77
imp 192 404
imp 405 77
imp 406 77
all 407
imp 408 77
imp 409 77
all 410
imp 411 77
= 87 265
imp 413 77
all 414
imp 415 77
imp 416 217
all 417
all 418
+ 121 1
* 222 5
s 421
= 420 422
imp 423 77
all 424
imp 425 77
* 1 422
+ 427 120
= 17 428
imp 429 77
all 430
imp 431 77
imp 432 77
imp 426 433
imp 434 77
imp 435 77
imp 419 436
imp 437 77
imp 438 77
imp 192 439
imp 440 77
imp 441 77
all 442
imp 443 77
imp 444 77
all 445
imp 446 77
* 47 148
= 448 17
imp 449 77
imp 447 450
imp 451 77
imp 452 77
imp 412 453
imp 454 77
imp 455 77
imp 373 456
imp 457 77
imp 458 77
imp 334 459
imp 460 77
imp 461 77
all 462
imp 463 77
imp 464 77
all 465
imp 466 77
imp 467 77
all 468
imp 469 77
imp 470 77
all 471
imp 472 77
imp 332 473
imp 474 77
imp 327 475
imp 476 77
= 148 47
imp 478 77
imp 477 479
imp 480 77
imp 481 77
imp 318 482
imp 483 77
imp 484 77
imp 294 485
imp 486 77
imp 487 77
imp 252 488
imp 489 77
imp 490 77
all 491
imp 492 77
imp 493 77
all 494
imp 495 77
imp 496 77
all 497
imp 498 77
imp 499 77
all 500
imp 501 77
imp 502 77
all 503
imp 504 77
all 505
all 506
imp 507 507
* 86 148
s 509
= 7 510
imp 511 77
all 512
imp 513 77
* 1 510
+ 515 5
= 262 516
imp 517 77
all 518
imp 519 77
imp 520 77
imp 514 521
imp 522 77
imp 523 77
all 524
* 86 262
s 526
= 7 527
imp 528 77
all 529
imp 530 77
* 1 527
+ 532 5
= 221 533
imp 534 77
all 535
imp 536 77
imp 537 77
imp 531 538
imp 539 77
imp 540 77
all 541
imp 542 77
= 319 157
imp 544 77
all 545
imp 546 77
imp 547 77
imp 145 548
imp 549 77
imp 550 77
all 551
imp 552 77
all 553
hyp
spec 174 120 555
spec 554 17 556
spec 543 1 557
* 263 319
s 559
= 87 560
imp 561 77
all 562
imp 563 77
* 1 560
+ 565 17
= 265 566
imp 567 77
all 568
imp 569 77
imp 570 77
imp 564 571
imp 572 77
= 223 387
imp 574 77
all 575
imp 576 77
+ 392 221
= 17 578
imp 579 77
all 580
imp 581 77
imp 582 77
imp 577 583
imp 584 77
imp 585 77
imp 381 586
imp 587 77
imp 588 77
imp 192 589
imp 590 77
imp 591 77
all 592
imp 593 77
imp 594 77
all 595
imp 596 77
= 87 345
imp 598 77
all 599
imp 600 77
imp 601 217
all 602
all 603
s 193
s 605
* 606 5
s 607
= 264 608
imp 609 77
all 610
imp 611 77
* 1 608
+ 613 262
= 17 614
imp 615 77
all 616
imp 617 77
imp 618 77
imp 612 619
imp 620 77
imp 621 77
imp 604 622
imp 623 77
imp 624 77
imp 192 625
imp 626 77
imp 627 77
all 628
imp 629 77
imp 630 77
all 631
imp 632 77
s 254
+ 634 1
= 635 224
imp 636 77
all 637
imp 638 77
imp 639 95
+ 224 1
= 641 254
imp 642 77
all 643
imp 644 77
+ 384 120
= 646 345
v n18
s 648
= 87 649
imp 650 77
all 651
imp 652 77
imp 653 217
all 654
all 655
v n16
s 657
s 658
* 659 5
s 660
= 264 661
imp 662 77
all 663
imp 664 77
* 1 661
+ 666 262
= 17 667
imp 668 77
all 669
imp 670 77
imp 671 77
imp 665 672
imp 673 77
imp 674 77
imp 656 675
imp 676 77
imp 677 77
imp 192 678
imp 679 77
imp 680 77
all 681
imp 682 77
imp 683 77
all 684
imp 685 77
v n17
= 87 687
imp 688 77
all 689
imp 690 77
imp 691 217
all 692
all 693
* 336 5
s 695
= 383 696
imp 697 77
all 698
imp 699 77
* 1 696
+ 701 148
= 17 702
imp 703 77
all 704
imp 705 77
imp 706 77
imp 700 707
imp 708 77
imp 709 77
imp 694 710
imp 711 77
imp 712 77
imp 192 713
imp 714 77
imp 715 77
all 716
imp 717 77
imp 718 77
all 719
imp 720 77
imp 721 453
imp 722 77
imp 723 77
imp 686 724
imp 725 77
imp 726 77
imp 647 727
imp 728 77
imp 729 77
all 730
imp 731 77
imp 732 77
all 733
imp 734 77
imp 735 77
all 736
imp 737 77
imp 738 77
all 739
imp 740 77
imp 645 741
imp 742 77
imp 640 743
imp 744 77
imp 745 479
imp 746 77
imp 747 77
imp 318 748
imp 749 77
imp 750 77
imp 633 751
imp 752 77
imp 753 77
imp 597 754
imp 755 77
imp 756 77
all 757
imp 758 77
imp 759 77
all 760
imp 761 77
imp 762 77
all 763
imp 764 77
imp 765 77
all 766
imp 767 77
= 17 52
imp 769 77
imp 768 770
imp 771 77
imp 772 77
imp 573 773
imp 774 77
imp 775 77
all 776
imp 777 77
imp 778 77
all 779
imp 780 77
imp 781 77
all 782
imp 783 77
= 87 384
imp 785 77
all 786
imp 787 77
imp 788 217
all 789
all 790
* 254 5
s 792
= 223 793
imp 794 77
all 795
imp 796 77
* 1 793
+ 798 221
= 17 799
imp 800 77
all 801
imp 802 77
imp 803 77
imp 797 804
imp 805 77
imp 806 77
imp 791 807
imp 808 77
imp 809 77
imp 192 810
imp 811 77
imp 812 77
all 813
imp 814 77
imp 815 77
all 816
imp 817 77
= 87 605
imp 819 77
all 820
imp 821 77
imp 822 217
all 823
all 824
s 225
* 826 5
s 827
= 264 828
imp 829 77
all 830
imp 831 77
* 1 828
+ 833 262
= 17 834
imp 835 77
all 836
imp 837 77
imp 838 77
imp 832 839
imp 840 77
imp 841 77
imp 825 842
imp 843 77
imp 844 77
imp 192 845
imp 846 77
imp 847 77
all 848
imp 849 77
imp 850 77
all 851
imp 852 77
+ 267 1
= 854 319
imp 855 77
all 856
imp 857 77
imp 858 95
+ 319 1
= 860 266
imp 861 77
all 862
imp 863 77
+ 253 120
= 865 605
= 87 658
imp 867 77
all 868
imp 869 77
imp 870 217
all 871
all 872
s 374
s 874
* 875 5
s 876
= 264 877
imp 878 77
all 879
imp 880 77
* 1 877
+ 882 262
= 17 883
imp 884 77
all 885
imp 886 77
imp 887 77
imp 881 888
imp 889 77
imp 890 77
imp 873 891
imp 892 77
imp 893 77
imp 192 894
imp 895 77
imp 896 77
all 897
imp 898 77
imp 899 77
all 900
imp 901 77
= 87 335
imp 903 77
all 904
imp 905 77
imp 906 217
all 907
all 908
* 345 5
s 910
= 383 911
imp 912 77
all 913
imp 914 77
* 1 911
+ 916 148
= 17 917
imp 918 77
all 919
imp 920 77
imp 921 77
imp 915 922
imp 923 77
imp 924 77
imp 909 925
imp 926 77
imp 927 77
imp 192 928
imp 929 77
imp 930 77
all 931
imp 932 77
imp 933 77
all 934
imp 935 77
imp 936 453
imp 937 77
imp 938 77
imp 902 939
imp 940 77
imp 941 77
imp 866 942
imp 943 77
imp 944 77
all 945
imp 946 77
imp 947 77
all 948
imp 949 77
imp 950 77
all 951
imp 952 77
imp 953 77
all 954
imp 955 77
imp 864 956
imp 957 77
imp 859 958
imp 959 77
imp 960 479
imp 961 77
imp 962 77
imp 318 963
imp 964 77
imp 965 77
imp 853 966
imp 967 77
imp 968 77
imp 818 969
imp 970 77
imp 971 77
all 972
imp 973 77
imp 974 77
all 975
imp 976 77
imp 977 77
all 978
imp 979 77
imp 980 77
all 981
imp 982 77
imp 983 77
all 984
= 87 344
imp 986 77
all 987
imp 988 77
imp 989 217
all 990
all 991
* 605 5
s 993
= 223 994
imp 995 77
all 996
imp 997 77
* 1 994
+ 999 221
= 17 1000
imp 1001 77
all 1002
imp 1003 77
imp 1004 77
imp 998 1005
imp 1006 77
imp 1007 77
imp 992 1008
imp 1009 77
imp 1010 77
imp 192 1011
imp 1012 77
imp 1013 77
all 1014
imp 1015 77
imp 1016 77
all 1017
imp 1018 77
+ 826 1
= 1020 221
imp 1021 77
all 1022
imp 1023 77
imp 1024 95
= 328 225
imp 1026 77
all 1027
imp 1028 77
= 333 385
s 687
= 87 1031
imp 1032 77
all 1033
imp 1034 77
imp 1035 217
all 1036
all 1037
s 336
* 1039 5
s 1040
= 264 1041
imp 1042 77
all 1043
imp 1044 77
* 1 1041
+ 1046 262
= 17 1047
imp 1048 77
all 1049
imp 1050 77
imp 1051 77
imp 1045 1052
imp 1053 77
imp 1054 77
imp 1038 1055
imp 1056 77
imp 1057 77
imp 192 1058
imp 1059 77
imp 1060 77
all 1061
imp 1062 77
imp 1063 77
all 1064
imp 1065 77
imp 1066 456
imp 1067 77
imp 1068 77
imp 1030 1069
imp 1070 77
imp 1071 77
all 1072
imp 1073 77
imp 1074 77
all 1075
imp 1076 77
imp 1077 77
all 1078
imp 1079 77
imp 1080 77
all 1081
imp 1082 77
imp 1029 1083
imp 1084 77
imp 1025 1085
imp 1086 77
imp 1087 479
imp 1088 77
imp 1089 77
imp 318 1090
imp 1091 77
imp 1092 77
imp 294 1093
imp 1094 77
imp 1095 77
imp 1019 1096
imp 1097 77
imp 1098 77
all 1099
imp 1100 77
imp 1101 77
all 1102
imp 1103 77
imp 1104 77
all 1105
imp 1106 77
imp 1107 77
all 1108
imp 1109 77
imp 1110 77
all 1111
imp 1112 77
mp 507 555 555
spec 506 17 1114
spec 1113 5 1115
* 222 265
s 1117
= 87 1118
imp 1119 77
all 1120
imp 1121 77
* 1 1118
+ 1123 17
= 224 1124
imp 1125 77
all 1126
imp 1127 77
imp 1128 77
imp 1122 1129
imp 1130 77
= 223 911
imp 1132 77
all 1133
imp 1134 77
+ 916 221
= 17 1136
imp 1137 77
all 1138
imp 1139 77
imp 1140 77
imp 1135 1141
imp 1142 77
imp 1143 77
imp 909 1144
imp 1145 77
imp 1146 77
imp 192 1147
imp 1148 77
imp 1149 77
all 1150
imp 1151 77
imp 1152 77
all 1153
imp 1154 77
= 87 874
imp 1156 77
all 1157
imp 1158 77
imp 1159 217
all 1160
all 1161
s 385
* 1163 5
s 1164
= 264 1165
imp 1166 77
all 1167
imp 1168 77
* 1 1165
+ 1170 262
= 17 1171
imp 1172 77
all 1173
imp 1174 77
imp 1175 77
imp 1169 1176
imp 1177 77
imp 1178 77
imp 1162 1179
imp 1180 77
imp 1181 77
imp 192 1182
imp 1183 77
imp 1184 77
all 1185
imp 1186 77
imp 1187 77
all 1188
imp 1189 77
+ 606 1
= 1191 253
imp 1192 77
all 1193
imp 1194 77
imp 1195 95
+ 253 1
= 1197 605
imp 1198 77
all 1199
imp 1200 77
+ 344 120
= 1202 874
v n19
s 1204
= 87 1205
imp 1206 77
all 1207
imp 1208 77
imp 1209 217
all 1210
all 1211
s 1031
* 1213 5
s 1214
= 264 1215
imp 1216 77
all 1217
imp 1218 77
* 1 1215
+ 1220 262
= 17 1221
imp 1222 77
all 1223
imp 1224 77
imp 1225 77
imp 1219 1226
imp 1227 77
imp 1228 77
imp 1212 1229
imp 1230 77
imp 1231 77
imp 192 1232
imp 1233 77
imp 1234 77
all 1235
imp 1236 77
imp 1237 77
all 1238
imp 1239 77
= 87 648
imp 1241 77
all 1242
imp 1243 77
imp 1244 217
all 1245
all 1246
* 658 5
s 1248
= 383 1249
imp 1250 77
all 1251
imp 1252 77
* 1 1249
+ 1254 148
= 17 1255
imp 1256 77
all 1257
imp 1258 77
imp 1259 77
imp 1253 1260
imp 1261 77
imp 1262 77
imp 1247 1263
imp 1264 77
imp 1265 77
imp 192 1266
imp 1267 77
imp 1268 77
all 1269
imp 1270 77
imp 1271 77
all 1272
imp 1273 77
imp 1274 453
imp 1275 77
imp 1276 77
imp 1240 1277
imp 1278 77
imp 1279 77
imp 1203 1280
imp 1281 77
imp 1282 77
all 1283
imp 1284 77
imp 1285 77
all 1286
imp 1287 77
imp 1288 77
all 1289
imp 1290 77
imp 1291 77
all 1292
imp 1293 77
imp 1201 1294
imp 1295 77
imp 1196 1296
imp 1297 77
imp 1298 479
imp 1299 77
imp 1300 77
imp 318 1301
imp 1302 77
imp 1303 77
imp 1190 1304
imp 1305 77
imp 1306 77
imp 1155 1307
imp 1308 77
imp 1309 77
all 1310
imp 1311 77
imp 1312 77
all 1313
imp 1314 77
imp 1315 77
all 1316
imp 1317 77
imp 1318 77
all 1319
imp 1320 77
imp 1321 770
imp 1322 77
imp 1323 77
imp 1131 1324
imp 1325 77
imp 1326 77
all 1327
imp 1328 77
imp 1329 77
all 1330
imp 1331 77
imp 1332 77
all 1333
imp 1334 77
* 17 120
= 1336 52
imp 1337 77
imp 768 1338
imp 1339 77
imp 1340 77
imp 573 1341
imp 1342 77
imp 1343 77
all 1344
imp 1345 77
imp 1346 77
all 1347
imp 1348 77
spec 1333 52 555
* 382 221
s 1351
= 420 1352
imp 1353 77
all 1354
imp 1355 77
* 1 1352
+ 1357 120
= 319 1358
imp 1359 77
all 1360
imp 1361 77
imp 1362 77
imp 1356 1363
imp 1364 77
= 87 385
imp 1366 77
all 1367
imp 1368 77
imp 1369 217
all 1370
all 1371
* 634 5
s 1373
= 264 1374
imp 1375 77
all 1376
imp 1377 77
* 1 1374
+ 1379 262
= 17 1380
imp 1381 77
all 1382
imp 1383 77
imp 1384 77
imp 1378 1385
imp 1386 77
imp 1387 77
imp 1372 1388
imp 1389 77
imp 1390 77
imp 192 1391
imp 1392 77
imp 1393 77
all 1394
imp 1395 77
imp 1396 77
all 1397
imp 1398 77
= 1020 265
imp 1400 77
all 1401
imp 1402 77
imp 1403 95
+ 265 1
= 1405 225
imp 1406 77
all 1407
imp 1408 77
+ 193 120
= 1410 385
= 87 657
imp 1412 77
all 1413
imp 1414 77
imp 1415 217
all 1416
all 1417
* 874 5
s 1419
= 383 1420
imp 1421 77
all 1422
imp 1423 77
* 1 1420
+ 1425 148
= 17 1426
imp 1427 77
all 1428
imp 1429 77
imp 1430 77
imp 1424 1431
imp 1432 77
imp 1433 77
imp 1418 1434
imp 1435 77
imp 1436 77
imp 192 1437
imp 1438 77
imp 1439 77
all 1440
imp 1441 77
imp 1442 77
all 1443
imp 1444 77
imp 1445 453
imp 1446 77
imp 1447 77
imp 1066 1448
imp 1449 77
imp 1450 77
imp 1411 1451
imp 1452 77
imp 1453 77
all 1454
imp 1455 77
imp 1456 77
all 1457
imp 1458 77
imp 1459 77
all 1460
imp 1461 77
imp 1462 77
all 1463
imp 1464 77
imp 1409 1465
imp 1466 77
imp 1404 1467
imp 1468 77
imp 1469 479
imp 1470 77
imp 1471 77
imp 318 1472
imp 1473 77
imp 1474 77
imp 1399 1475
imp 1476 77
imp 1477 77
imp 1019 1478
imp 1479 77
imp 1480 77
all 1481
imp 1482 77
imp 1483 77
all 1484
imp 1485 77
imp 1486 77
all 1487
imp 1488 77
imp 1489 77
all 1490
imp 1491 77
* 5 17
* 1 17
= 1493 1494
imp 1495 77
imp 1492 1496
imp 1497 77
imp 1498 77
imp 1365 1499
imp 1500 77
imp 1501 77
all 1502
imp 1503 77
spec 1347 5 555
* 121 262
s 1506
= 87 1507
imp 1508 77
all 1509
imp 1510 77
* 1 1507
+ 1512 17
= 221 1513
imp 1514 77
all 1515
imp 1516 77
imp 1517 77
imp 1511 1518
imp 1519 77
= 52 52
imp 1521 77
imp 983 1522
imp 1523 77
imp 1524 77
imp 1520 1525
imp 1526 77
spec 1502 1 555
mp 1520 555 555
mp 983 555 555
refl 52
law 1531
mp 1521 1530 1532
intro 1533
mp 1524 1529 1534
intro 1535
mp 1527 1528 1536
intro 1537
mp 1504 1505 1538
intro 1539
mp 1349 1350 1540
intro 1541
mp 1335 555 1542
intro 1543
gen 1544
mp 985 1116 1545
intro 1546
dne 1547
mp 784 555 1548
intro 1549
gen 1550
mp 525 558 1551
intro 1552
dne 1553
gen 1554
gen 1555
gen 1556
gen 1557
intro 1558
intro 1559
intro 555
mp 508 1560 1561
intro 1562
imp 155 77
all 1564
* 121 148
s 1566
= 7 1567
imp 1568 77
all 1569
imp 1570 77
* 1567 1
+ 1572 5
= 1573 17
imp 1574 77
all 1575
imp 1576 77
imp 1577 77
imp 1571 1578
imp 1579 77
imp 1580 77
all 1581
imp 1582 77
* 97 5
spec 138 1584 555
spec 1583 17 1585
* 1 1567
+ 1587 5
= 262 1588
imp 1589 77
all 1590
imp 1591 77
imp 1592 77
imp 1571 1593
imp 1594 77
imp 1595 77
all 1596
imp 1597 77
spec 1596 1 555
= 1573 262
imp 1600 77
all 1601
imp 1602 77
imp 1603 77
imp 1571 1604
imp 1605 77
imp 1606 1595
* 527 1
+ 1608 5
= 1609 221
imp 1610 77
all 1611
imp 1612 77
imp 1613 77
imp 531 1614
imp 1615 77
imp 1616 540
all 1617
= 147 319
imp 1619 77
all 1620
imp 1621 77
imp 1622 77
imp 145 1623
imp 1624 77
imp 1625 550
all 1626
all 1627
spec 168 120 555
spec 1628 17 1629
spec 1618 5 1630
spec 1607 1 1631
mp 155 1632 555
mp 164 1599 1633
intro 1634
mp 1598 555 1635
intro 1636
gen 1637
mp 1565 1586 1638
intro 1639
dne 1640
gen 1641
gen 1642
gen 1643
mp 175 1563 1644
intro 1645
mp 145 555 555
intro 1647
intro 1648
mp 154 555 1649
intro 1650
dne 1651
mp 145 555 1652
mp 152 555 555
intro 1654
intro 1655
mp 154 555 1656
intro 1657
dne 1658
+ 1587 17
= 262 1660
imp 1661 77
all 1662
imp 1663 77
spec 1662 1 555
= 262 1
* 1567 5
+ 1667 17
+ 1 17
= 1668 1669
= 1572 1587
spec 54 141 555
spec 1671 1 1672
refl 147
law 1674
subst 1670 146 156 1673 1675
= 1 1668
subst 1677 147 148 555 1675
subst 1666 147 157 1676 1678
mp 158 1665 1679
intro 1680
mp 1664 555 1681
intro 1682
gen 1683
mp 151 1659 1684
intro 1685
dne 1686
mp 161 1653 1687
intro 1688
intro 1689
gen 1690
gen 1691
gen 1692
gen 1693
mp 169 1646 1694
intro 1695
= 127 86
imp 1697 77
all 1698
imp 1699 77
imp 1700 77
imp 125 1701
imp 1702 77
imp 1703 77
all 1704
imp 1705 77
imp 137 1706
all 1707
= 7 86
imp 1709 77
all 1710
imp 1711 77
* 86 1
+ 1713 5
= 1714 0
imp 1715 77
all 1716
imp 1717 77
imp 1718 77
imp 1712 1719
imp 1720 77
imp 1721 77
all 1722
imp 1723 77
ind 137
+ 46 0
= 1726 0
imp 1727 77
all 1728
imp 1729 77
imp 1730 77
imp 118 1731
imp 1732 77
spec 1722 0 555
spec 118 1 555
mp 118 555 1735
* 97 0
+ 1737 0
= 1738 0
spec 1728 0 555
* 6 0
+ 1741 0
= 1742 1
mul0 97
law 1744
add0 1737
law 1746
subst 1743 1737 0 1745 1747
mp 1739 1740 1748
intro 1749
mp 1730 1736 1750
intro 1751
mp 1733 1734 1752
intro 1753
mp 1724 1725 1754
= 7 382
imp 1756 77
all 1757
imp 1758 77
* 382 1
+ 1760 5
= 1761 121
imp 1762 77
all 1763
imp 1764 77
imp 1765 77
imp 1759 1766
imp 1767 77
imp 1768 77
all 1769
imp 1770 77
mp 131 555 555
intro 1772
intro 1773
mp 133 555 1774
intro 1775
dne 1776
= 7 263
imp 1778 77
all 1779
imp 1780 77
* 263 1
+ 1782 5
= 1783 382
imp 1784 77
all 1785
imp 1786 77
imp 1787 77
imp 1781 1788
imp 1789 77
imp 1790 77
all 1791
imp 1792 77
= 6 121
imp 1794 77
+ 201 1
= 1796 382
imp 1797 77
all 1798
imp 1799 77
+ 1760 86
= 1801 121
imp 1802 77
all 1803
imp 1804 77
imp 1805 77
imp 1800 1806
imp 1807 77
spec 1791 6 555
= 87 382
imp 1810 77
all 1811
imp 1812 77
= 420 5
imp 1814 77
all 1815
imp 1816 77
= 86 1
imp 1818 77
s 121
+ 1820 1
= 1821 5
imp 1822 77
all 1823
imp 1824 77
imp 1819 1825
imp 1817 1826
spec 112 6 555
spec 1827 121 1828
mp 1813 1829 555
mp 1795 1830 555
mp 1800 555 1831
+ 126 6
= 1833 86
spec 1803 1 555
* 382 5
+ 1836 86
= 1837 1
s 127
+ 1836 17
s 1840
= 1841 97
refl 1839
law 1843
subst 1842 127 17 555 1844
addS 126 5
law 1846
subst 1838 1839 86 1845 1847
mp 1834 1835 1848
intro 1849
mp 1805 1832 1850
intro 1851
mp 1808 1809 1852
intro 1853
mp 1793 555 1854
intro 1855
= 114 382
imp 1857 77
all 1858
imp 1859 77
+ 1760 0
= 1861 121
imp 1862 77
all 1863
imp 1864 77
imp 1865 77
imp 1860 1866
imp 1867 77
spec 1791 0 555
spec 118 120 555
mp 1860 555 1870
* 121 97
+ 1872 0
= 1873 86
spec 1863 97 555
* 382 6
+ 1876 0
= 1877 1
+ 126 121
+ 1836 382
= 1880 1
+ 52 1
+ 52 86
= 1882 1883
= 1 382
= 1 86
refl 6
law 1887
subst 1886 6 121 555 1888
refl 121
law 1890
subst 1885 121 6 1889 1891
+ 46 6
refl 1893
law 1894
subst 1884 6 121 1892 1895
subst 1881 1833 86 1848 1896
mulS 121 1
law 1898
add0 1872
law 1900
subst 1878 1872 1879 1899 1901
subst 1878 1879 86 1897 1902
mp 1874 1875 1903
intro 1904
mp 1865 1871 1905
intro 1906
mp 1868 1869 1907
intro 1908
mp 1793 555 1909
intro 1910
mp 1795 1856 1911
intro 1912
dne 1913
mp 1793 555 1914
intro 1915
gen 1916
mp 130 1777 1917
intro 1918
dne 1919
intro 1920
mp 125 555 555
intro 1922
intro 1923
mp 133 555 1924
intro 1925
dne 1926
mp 125 1921 1927
mp 1771 555 1928
intro 1929
gen 1930
mp 136 555 1931
intro 1932
dne 1933
intro 1934
gen 1935
mp 1708 1755 1936
gen 1937
mp 139 1696 1938
intro 1939
imp 80 118
spec 93 0 555
spec 1941 1 1942
spec 80 1 555
mp 80 1943 1944
gen 1945
mp 119 1940 1946
intro 1947
= 420 17
imp 1949 77
all 1950
imp 1951 77
spec 102 1 555
mp 96 1953 555
= 383 120
imp 1955 77
all 1956
imp 1957 77
spec 1956 1 555
+ 382 5
= 1960 1
+ 120 5
= 1 120
+ 148 17
= 1 1964
refl 1962
law 1966
subst 1965 1962 17 555 1967
refl 17
law 1969
subst 1963 17 1962 1968 1970
+ 148 1
= 1960 1972
= 1 17
refl 5
law 1975
subst 1974 5 97 555 1976
+ 1 120
+ 39 1978
+ 120 97
+ 148 6
= 1 1981
= 1981 1
+ 120 114
+ 39 5
+ 148 1985
= 1986 1
+ 120 1
+ 39 1988
+ 148 5
+ 39 1990
= 1991 114
+ 1 148
= 1972 1993
spec 15 120 555
spec 1994 1 1995
refl 1989
law 1997
subst 1992 1988 1978 1996 1998
+ 148 114
+ 39 1972
= 2000 2001
+ 262 8
+ 262 1
+ 5 2004
= 2003 2005
all 2006
spec 34 120 555
spec 2007 39 2008
spec 2002 1 2009
subst 1987 1989 1979 1999 2010
= 1981 1972
= 6 1
+ 1 39
spec 15 1 555
spec 14 39 2015
+ 5 39
= 1 2017
= 2017 1
+ 1 0
s 2020
+ 5 0
s 2022
= 2023 97
add0 1
law 2025
refl 2021
law 2027
subst 2024 2020 1 2026 2028
addS 1 0
law 2030
subst 2019 2021 97 2029 2031
refl 2014
law 2033
subst 2018 2014 97 2032 2034
subst 2013 2014 114 2016 2035
refl 1980
law 2037
subst 2012 97 114 2036 2038
subst 1983 1984 1979 2011 2039
subst 1982 1980 1979 2040 2038
+ 39 120
+ 2042 1
+ 39 148
+ 2044 5
= 2045 1
+ 2044 1
= 2047 2001
+ 1985 1
+ 39 8
= 2049 2050
all 2051
spec 23 39 555
spec 2052 120 2053
spec 2048 1 2054
subst 2046 1989 1979 1999 2055
= 1960 13
= 382 1
+ 120 39
spec 1994 39 1995
+ 148 39
= 1 2061
= 2061 1
+ 120 0
s 2064
+ 148 0
s 2066
= 2067 97
add0 120
law 2069
refl 2065
law 2071
subst 2068 2064 120 2070 2072
addS 120 0
law 2074
subst 2063 2065 121 2073 2075
refl 2059
law 2077
subst 2062 2059 121 2076 2078
subst 2058 2059 2042 2060 2079
refl 420
law 2081
subst 2057 121 2042 2080 2082
subst 1961 2043 1979 2056 2083
subst 1961 1979 1980 2041 2084
subst 1973 97 5 1977 2085
subst 1961 1962 17 1971 2086
mp 1949 1959 2087
intro 2088
mp 1958 555 2089
intro 2090
gen 2091
mp 100 1954 2092
intro 2093
dne 2094
mp 1952 555 2095
intro 2096
= 17 5
= 120 1
= 120 1988
= 1 5
refl 1
law 2102
subst 2101 1 0 555 2103
= 1 2064
+ 17 0
add0 17
law 2107
refl 2106
law 2109
subst 2105 2106 17 2108 2110
subst 2100 0 1 2104 2111
subst 2099 25 5 555 2112
mp 2098 555 2113
intro 2114
dne 2115
mp 1952 555 2116
intro 2117
mp 96 2097 2118
intro 2119
dne 2120
mp 1952 555 2121
intro 2122
gen 2123
mp 84 555 2124
intro 2125
dne 2126
intro 2127
intro 2128
gen 2129
gen 2130
mp 113 1948 2131
intro 2132
= 97 0
imp 2134 77
= 6 97
imp 2136 77
all 2137
imp 2138 77
imp 2135 2139
imp 102 2140
all 2141
= 0 0
imp 2143 77
= 0 97
imp 2145 77
all 2146
imp 2147 77
imp 2144 2148
ind 102
refl 0
law 2151
mp 2143 555 2152
intro 2153
dne 2154
intro 2155
mp 2149 2150 2156
= 97 97
spec 2137 1 555
refl 97
law 2160
mp 2158 2159 2161
intro 2162
intro 2163
intro 2164
gen 2165
mp 2142 2157 2166
mp 103 2133 2167
intro 2168
= 420 86
imp 2170 77
all 2171
imp 2172 77
spec 2171 1 555
+ 121 5
= 2175 97
= 1 1962
refl 25
law 2178
subst 2177 25 5 555 2179
subst 1974 5 25 2180 1976
= 2175 1
+ 39 1669
s 25
s 1962
= 1 2185
= 2185 1
+ 1669 39
+ 5 120
+ 2189 39
= 2190 1
+ 39 17
+ 1 2192
+ 5 114
= 2194 2050
spec 34 1 555
spec 33 39 2196
spec 2195 17 2197
+ 17 39
+ 1 2199
+ 5 2059
= 2201 8
= 1988 1978
spec 15 17 555
spec 2203 39 2204
refl 2200
law 2206
subst 2202 2199 2192 2205 2207
+ 2189 1
+ 5 1988
= 2209 2210
spec 23 1 555
spec 22 17 2212
spec 2211 39 2213
subst 2191 2200 2193 2208 2214
subst 2191 2193 2183 2198 2215
s 1669
= 1 2190
+ 1669 0
s 2219
+ 2189 0
s 2221
= 2222 97
add0 1669
law 2224
refl 2220
law 2226
subst 2223 2219 1669 2225 2227
addS 1669 0
law 2229
subst 2191 2220 2217 2228 2230
refl 2188
law 2232
subst 2218 2188 2217 2231 2233
= 2185 97
spec 2203 1 2204
refl 2184
law 2237
subst 2235 25 1669 2236 2238
subst 2187 2217 2188 2234 2239
subst 2187 2188 2183 2216 2240
subst 2186 2184 2183 2241 2238
+ 2192 1
+ 2042 5
= 2244 1
+ 39 25
+ 39 1962
= 2247 114
refl 2246
law 2249
subst 2248 25 1669 2236 2250
= 2043 1989
spec 2052 17 2053
spec 2252 1 2253
subst 2245 2246 2183 2251 2254
= 2175 13
= 121 1
= 1 2059
= 2059 1
s 2106
= 2065 97
refl 2260
law 2262
subst 2261 2106 17 2108 2263
addS 17 0
law 2265
subst 2259 2260 86 2264 2266
refl 2199
law 2268
subst 2258 2199 86 2267 2269
subst 2257 2199 2192 2205 2270
refl 87
law 2272
subst 2256 86 2192 2271 2273
subst 2182 2243 2183 2255 2274
subst 2182 2183 2184 2242 2275
subst 2176 25 5 2181 2276
mp 88 2174 2277
intro 2278
mp 2173 555 2279
intro 2280
gen 2281
mp 84 555 2282
intro 2283
dne 2284
intro 2285
gen 2286
gen 2287
mp 94 2169 2288
intro 2289
spec 78 1 555
spec 3 1 555
mp 3 2291 2292
intro 2293
gen 2294
mp 81 2290 2295
intro 2296
* 57 97
* 5 97
* 17 2299
= 2298 2300
imp 72 2301
all 2302
* 47 0
* 1 0
* 5 2305
= 2304 2306
ind 72
* 57 0
= 2309 1
= 0 1
* 5 0
* 17 0
= 2313 58
= 1 2312
mul0 1
law 2316
refl 2305
law 2318
subst 2315 2305 0 2317 2319
refl 2312
law 2321
subst 2314 0 2305 2320 2322
= 1 2313
mul0 5
law 2325
subst 2324 2312 0 2326 2322
subst 2311 2312 2306 2323 2327
mul0 47
law 2329
subst 2310 0 2306 2328 2330
mp 2307 2308 2331
* 306 6
= 2333 1
+ 70 57
* 306 5
+ 2336 306
= 2337 1
+ 71 57
* 120 57
+ 2340 306
= 2341 1
+ 47 5
* 17 2343
+ 57 17
* 120 2345
* 120 1
= 2346 2347
* 17 6
= 1 2349
mulS 5 1
law 2351
refl 2299
law 2353
subst 2350 2299 2343 2352 2354
refl 2344
law 2356
subst 2348 2343 2299 2355 2357
= 1 2346
+ 57 1
* 120 2360
+ 2340 2347
= 2361 2362
* 148 8
* 148 5
* 148 1
+ 2365 2366
= 2364 2367
all 2368
spec 62 17 555
spec 2369 47 2370
spec 2363 5 2371
subst 2359 2344 2339 2372 2357
subst 2342 2344 2300 2358 2373
+ 1 306
= 2337 2375
refl 2335
law 2377
subst 2376 70 71 555 2378
subst 2338 2339 2300 2374 2379
mulS 57 1
law 2381
subst 2334 2335 2300 2380 2382
intro 2383
gen 2384
mp 2303 2332 2385
gen 2386
gen 2387
mp 75 2297 2388
intro 2389
+ 120 17
* 2391 5
= 2392 1
* 1 18
* 5 2391
= 2395 1
+ 1494 52
* 5 120
+ 2398 1493
= 2399 1
+ 58 52
* 120 5
+ 2402 1493
+ 2402 1
= 2403 2404
spec 54 1 555
spec 53 5 2406
refl 2401
law 2408
subst 2405 52 47 2407 2409
+ 1 1493
= 2399 2411
spec 53 17 2406
refl 2397
law 2414
subst 2412 1494 58 2413 2415
subst 2400 2401 65 2410 2416
* 5 1988
+ 2398 47
= 2418 2419
spec 62 1 555
spec 61 17 2421
spec 2420 5 2422
subst 2396 2397 65 2417 2423
* 2391 1
* 1 2391
= 2425 2426
spec 54 18 555
spec 2427 1 2428
subst 2393 2394 65 2424 2429
gen 2430
gen 2431
gen 2432
mp 69 2390 2433
intro 2434
+ 5 97
* 17 2436
* 17 97
+ 57 2438
= 2437 2439
imp 60 2440
all 2441
* 5 2020
+ 47 2312
= 2443 2444
ind 60
* 17 2022
= 2447 1
= 57 1
+ 47 0
+ 57 0
= 2451 2360
refl 2450
law 2453
subst 2452 0 2312 2327 2454
= 1 2451
add0 47
law 2457
subst 2456 2450 47 2458 2454
subst 2449 2450 2444 2455 2459
= 2447 58
refl 2443
law 2462
subst 2461 2020 1 2026 2463
subst 2448 47 2444 2460 2464
mp 2445 2446 2465
+ 17 6
* 120 2467
= 2468 1
* 17 9
s 18
* 120 2471
= 2472 1
+ 56 17
* 120 18
+ 2475 120
= 2476 1
+ 59 17
+ 306 2402
+ 2479 120
= 2480 1
+ 58 17
+ 57 2482
+ 2402 120
+ 306 2484
= 2485 307
* 120 6
= 1 2487
mulS 17 1
law 2489
refl 2438
law 2491
subst 2488 2438 2482 2490 2492
refl 2483
law 2494
subst 2486 2482 2438 2493 2495
+ 2479 1
+ 306 2404
= 2497 2498
* 148 120
+ 2500 5
+ 2501 1
+ 2500 8
= 2502 2503
all 2504
spec 23 57 555
spec 2505 58 2506
spec 2499 17 2507
subst 2481 2483 2439 2496 2508
= 2476 1978
refl 2474
law 2511
subst 2510 56 59 555 2512
subst 2477 2478 2439 2509 2513
mulS 17 8
law 2515
subst 2473 2474 2439 2514 2516
= 2468 2347
addS 5 1
law 2519
refl 2437
law 2521
subst 2518 2436 9 2520 2522
subst 2469 2470 2439 2517 2523
intro 2524
gen 2525
mp 2442 2466 2526
gen 2527
gen 2528
mp 63 2435 2529
intro 2530
= 2299 1584
imp 53 2532
all 2533
= 2305 36
ind 53
= 2312 1
* 0 5
= 1 2538
spec 37 1 555
refl 36
law 2541
subst 2539 36 0 2540 2542
subst 2537 0 36 2543 2317
mp 2535 2536 2544
= 2349 1
= 2345 1
+ 52 5
* 6 17
= 1 2549
spec 50 1 555
spec 49 5 2551
refl 1584
law 2553
subst 2550 1584 2548 2552 2554
= 2345 1669
refl 2343
law 2557
subst 2556 47 52 555 2558
subst 2547 2548 1584 2555 2559
subst 2546 2343 1584 2560 2352
intro 2561
gen 2562
mp 2534 2545 2563
gen 2564
mp 55 2531 2565
intro 2566
* 6 97
+ 2299 97
= 2568 2569
imp 49 2570
all 2571
+ 2305 0
= 1737 2573
ind 49
= 1741 1
+ 2312 0
= 1 2577
add0 2305
law 2579
refl 2573
law 2581
subst 2578 2573 2305 2580 2582
subst 2311 2305 2573 2583 2320
subst 2576 0 2573 2584 1745
mp 2574 2575 2585
* 86 6
= 2587 1
+ 198 86
= 2589 1
+ 48 6
+ 57 5
+ 2592 86
= 2593 1
+ 48 5
s 2595
+ 2592 17
s 2597
= 2598 1
+ 2343 1
s 2600
+ 2345 5
s 2602
= 2603 1
+ 2343 97
+ 2345 6
+ 1 6
= 2606 2607
refl 2605
law 2609
subst 2608 2343 2299 2355 2610
= 1 2606
addS 2343 1
law 2613
subst 2612 2605 2601 2614 2610
subst 2604 2605 2569 2611 2615
= 2598 97
+ 2592 1
+ 2360 5
= 2618 2619
+ 306 5
+ 2621 1
+ 307 5
= 2622 2623
all 2624
spec 29 47 555
spec 2625 1 2626
spec 2620 5 2627
refl 2596
law 2629
subst 2617 2595 2600 2628 2630
subst 2599 2601 2569 2616 2631
addS 48 5
law 2633
subst 2594 2596 2569 2632 2634
+ 1 86
= 2589 2636
subst 2637 46 48 555 1895
subst 2590 2591 2569 2635 2638
mulS 6 1
law 2640
subst 2588 1893 2569 2639 2641
intro 2642
gen 2643
mp 2572 2586 2644
gen 2645
mp 51 2567 2646
intro 2647
* 39 97
= 2649 97
imp 44 2650
all 2651
* 39 0
= 2653 0
ind 44
mul0 39
law 2656
mp 2654 2655 2657
* 39 6
= 2659 1
+ 43 39
+ 178 39
= 2662 1
+ 43 0
s 2664
+ 178 0
s 2666
= 2667 1
s 43
= 179 97
refl 2669
law 2671
subst 2670 43 1 555 2672
= 2667 97
add0 43
law 2675
refl 2665
law 2677
subst 2674 2664 43 2676 2678
subst 2668 2669 97 2673 2679
addS 43 0
law 2681
subst 2663 2665 97 2680 2682
mulS 39 1
law 2684
subst 2660 2661 97 2683 2685
intro 2686
gen 2687
mp 2652 2658 2688
mp 45 2648 2689
intro 2690
* 5 39
= 2692 1
+ 2305 1
+ 2312 5
= 2695 1
= 2695 13
refl 2694
law 2698
subst 2697 2305 0 2317 2699
subst 2696 2 1 2292 2700
mulS 1 0
law 2702
subst 2693 2694 1 2701 2703
gen 2704
mp 42 2691 2705
intro 2706
* 0 97
= 2708 0
imp 37 2709
all 2710
* 0 0
= 2712 0
ind 37
mul0 0
law 2715
mp 2713 2714 2716
* 0 6
= 2718 1
+ 36 0
+ 2538 0
= 2721 1
add0 36
law 2723
subst 2722 36 0 555 2724
mulS 0 1
law 2726
subst 2719 2720 0 2725 2727
intro 2728
gen 2729
mp 2711 2717 2730
mp 38 2707 2731
intro 2732
+ 120 18
= 2734 1
+ 2391 5
= 2736 1
+ 5 17
+ 2738 1
+ 17 120
+ 2740 1
+ 17 1988
= 2741 2742
+ 1962 1
+ 120 8
= 2744 2745
all 2746
spec 23 5 555
spec 2747 17 2748
spec 2743 1 2749
= 2736 13
spec 2203 5 2204
refl 19
law 2753
subst 2751 18 2738 2752 2754
subst 2737 2739 31 2750 2755
= 1 2736
+ 2391 1
+ 120 25
= 2758 2759
+ 1990 1
+ 148 8
= 2761 2762
all 2763
spec 23 17 555
spec 2764 5 2765
spec 2760 1 2766
subst 2757 19 20 2767 2754
subst 2735 19 31 2756 2768
gen 2769
gen 2770
gen 2771
mp 35 2733 2772
intro 2773
+ 17 13
+ 1962 17
= 1 2776
spec 2764 1 2765
spec 2746 5 2778
refl 26
law 2780
subst 2777 26 2775 2779 2781
= 2734 1988
= 25 1669
spec 15 5 555
spec 2784 1 2785
refl 20
law 2787
subst 2783 8 13 2786 2788
subst 2735 2775 26 2782 2789
subst 2737 20 26 2790 2767
gen 2791
gen 2792
gen 2793
mp 30 2774 2794
intro 2795
+ 18 97
+ 17 2436
= 2797 2798
imp 21 2799
all 2800
+ 8 0
+ 5 2020
= 2802 2803
ind 21
+ 18 0
= 2806 1
= 18 25
= 1 2022
refl 2020
law 2810
subst 2809 2020 1 2026 2811
refl 8
law 2813
subst 2808 1 2020 2812 2814
add0 8
law 2816
subst 2807 8 2803 2815 2817
mp 2804 2805 2818
+ 2391 6
= 2820 1
s 19
s 2736
= 2823 1
s 20
s 2734
= 2826 1
+ 17 9
+ 120 2471
= 2829 1988
= 1 2467
refl 2436
law 2832
subst 2831 2436 9 2520 2833
refl 2828
law 2835
subst 2830 9 2436 2834 2836
= 1 2829
addS 17 8
law 2839
subst 2838 2828 2825 2840 2836
subst 2827 2828 2798 2837 2841
= 2823 97
refl 2822
law 2844
subst 2843 19 20 555 2845
subst 2824 2825 2798 2842 2846
addS 18 1
law 2848
subst 2821 2822 2798 2847 2849
intro 2850
gen 2851
mp 2801 2819 2852
gen 2853
gen 2854
mp 24 2796 2855
intro 2856
+ 97 5
= 2436 2858
imp 14 2859
all 2860
= 2020 2
ind 14
= 2022 1
+ 0 5
= 1 2865
refl 2
law 2867
subst 2866 2 1 2292 2868
subst 2864 1 2 2869 2026
mp 2862 2863 2870
= 2467 1
= 2471 1
s 13
+ 6 17
= 1 2875
spec 11 1 555
spec 10 5 2877
refl 2858
law 2879
subst 2876 2858 2874 2878 2880
= 2471 97
refl 9
law 2883
subst 2882 8 13 555 2884
subst 2873 2874 2858 2881 2885
subst 2872 9 2858 2886 2520
intro 2887
gen 2888
mp 2861 2871 2889
gen 2890
mp 16 2857 2891
intro 2892
+ 6 97
s 2436
= 2894 2895
imp 10 2896
all 2897
+ 97 0
= 2899 2021
ind 10
+ 6 0
= 2902 1
subst 2136 1 2020 2812 2161
add0 97
law 2905
subst 2903 97 2021 2904 2906
mp 2900 2901 2907
+ 86 6
= 2909 1
s 7
+ 86 5
s 2912
= 2913 1
s 9
s 2471
= 2916 97
refl 2915
law 2918
subst 2917 9 2436 2834 2919
= 2913 97
refl 2911
law 2922
subst 2921 7 9 555 2923
subst 2914 2915 2895 2920 2924
addS 6 1
law 2926
subst 2910 2911 2895 2925 2927
intro 2928
gen 2929
mp 2898 2908 2930
gen 2931
mp 12 2893 2932
intro 2933
+ 0 97
= 2935 97
imp 3 2936
all 2937
+ 0 0
= 2939 0
ind 3
add0 0
law 2942
mp 2940 2941 2943
+ 0 6
= 2945 1
s 2
s 2865
= 2948 97
refl 2947
law 2950
subst 2949 2 1 555 2951
addS 0 1
law 2953
subst 2946 2947 97 2952 2954
intro 2955
gen 2956
mp 2938 2944 2957
mp 4 2934 2958"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ n1)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n4 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((((n4 * n5) + n7) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n0)) + n7) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = (Nat.succ n0)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = (Nat.succ n0)) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ n0)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ n3)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n8 = 0) → (n9 = 0)) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n8) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n8) → False)) → False) → ((((n8 * n9) + n11) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n2)) + n11) = n3) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n3 + n11) = (Nat.succ n2)) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n3 + n11) = (Nat.succ n2)) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n2)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n3) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n3) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n3) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n6 = (n9 * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n6 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ n1))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n8))) + n4)))))))) ∧ ((((n4 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ (((n4 * n5) + n7) = n3))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ n0)) + n7) = n1)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = (Nat.succ n0))) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = (Nat.succ n0)) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ n0))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n2 = (n5 * n6))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n7)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ n3))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n12))) + n8)))))))) ∧ ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n8)) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n8)) ∧ (((n8 * n9) + n11) = n7))))) ∧ ((((∃ n11 : Nat, (((Nat.succ (Nat.succ n2)) + n11) = n3)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n3 + n11) = (Nat.succ n2))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n3 + n11) = (Nat.succ n2)) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n2))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n3)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n3) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n3) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ (n6 = (n9 * n10)))))))))) ∧ (n4 = (n6 * n5)))))))))))) :=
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
