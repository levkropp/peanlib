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
v n12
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
v n10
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
v n11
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
v n9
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
v n8
s 171
s 172
+ 173 3
v n7
= 174 175
imp 176 9
all 177
imp 178 9
= 3 0
imp 179 180
+ 175 3
= 182 172
imp 183 9
all 184
imp 185 9
+ 75 32
= 187 105
v n16
s 189
= 24 190
imp 191 9
all 192
imp 193 9
imp 194 68
all 195
all 196
v n14
s 198
s 199
* 200 5
s 201
= 115 202
imp 203 9
all 204
imp 205 9
* 3 202
+ 207 113
= 13 208
imp 209 9
all 210
imp 211 9
imp 212 9
imp 206 213
imp 214 9
imp 215 9
imp 197 216
imp 217 9
imp 218 9
imp 22 219
imp 220 9
imp 221 9
all 222
imp 223 9
imp 224 9
all 225
imp 226 9
v n15
= 24 228
imp 229 9
all 230
imp 231 9
imp 232 68
all 233
all 234
s 39
+ 236 3
v n13
s 238
* 239 5
s 240
= 237 241
imp 242 9
all 243
imp 244 9
* 3 241
+ 246 39
= 13 247
imp 248 9
all 249
imp 250 9
imp 251 9
imp 245 252
imp 253 9
imp 254 9
imp 235 255
imp 256 9
imp 257 9
imp 22 258
imp 259 9
imp 260 9
all 261
imp 262 9
imp 263 9
all 264
imp 265 9
= 24 171
imp 267 9
all 268
imp 269 9
imp 270 68
all 271
all 272
s 32
+ 274 3
* 73 5
s 276
= 275 277
imp 278 9
all 279
imp 280 9
* 3 277
+ 282 32
= 13 283
imp 284 9
all 285
imp 286 9
imp 287 9
imp 281 288
imp 289 9
imp 290 9
imp 273 291
imp 292 9
imp 293 9
imp 22 294
imp 295 9
imp 296 9
all 297
imp 298 9
imp 299 9
all 300
imp 301 9
* 5 3
* 303 39
= 304 13
imp 305 9
imp 302 306
imp 307 9
imp 308 9
imp 266 309
imp 310 9
imp 311 9
imp 227 312
imp 313 9
imp 314 9
imp 188 315
imp 316 9
imp 317 9
all 318
imp 319 9
imp 320 9
all 321
imp 322 9
imp 323 9
all 324
imp 325 9
imp 326 9
all 327
imp 328 9
imp 186 329
imp 330 9
imp 181 331
imp 332 9
= 113 303
imp 334 9
imp 333 335
imp 336 9
imp 337 9
imp 170 338
imp 339 9
imp 340 9
imp 145 341
imp 342 9
imp 343 9
imp 103 344
imp 345 9
imp 346 9
all 347
imp 348 9
imp 349 9
all 350
imp 351 9
imp 352 9
all 353
imp 354 9
imp 355 9
all 356
imp 357 9
= 39 303
imp 359 9
imp 333 360
imp 361 9
imp 362 9
imp 170 363
imp 364 9
imp 365 9
imp 145 366
imp 367 9
imp 368 9
imp 103 369
imp 370 9
imp 371 9
all 372
imp 373 9
imp 374 9
all 375
imp 376 9
imp 377 9
all 378
imp 379 9
imp 380 9
all 381
imp 382 9
= 5 3
imp 383 384
imp 358 385
all 386
all 387
all 388
all 389
* 114 175
s 391
= 24 392
imp 393 9
all 394
imp 395 9
* 3 392
+ 397 13
= 171 398
imp 399 9
all 400
imp 401 9
imp 402 9
imp 396 403
imp 404 9
= 24 198
imp 406 9
all 407
imp 408 9
imp 409 68
all 410
all 411
s 25
* 413 5
s 414
= 74 415
imp 416 9
all 417
imp 418 9
* 3 415
+ 420 72
= 13 421
imp 422 9
all 423
imp 424 9
imp 425 9
imp 419 426
imp 427 9
imp 428 9
imp 412 429
imp 430 9
imp 431 9
imp 22 432
imp 433 9
imp 434 9
all 435
imp 436 9
imp 437 9
all 438
imp 439 9
= 24 239
imp 441 9
all 442
imp 443 9
imp 444 68
all 445
all 446
s 105
* 448 5
s 449
= 115 450
imp 451 9
all 452
imp 453 9
* 3 450
+ 455 113
= 13 456
imp 457 9
all 458
imp 459 9
imp 460 9
imp 454 461
imp 462 9
imp 463 9
imp 447 464
imp 465 9
imp 466 9
imp 22 467
imp 468 9
imp 469 9
all 470
imp 471 9
imp 472 9
all 473
imp 474 9
s 76
+ 476 3
= 477 116
imp 478 9
all 479
imp 480 9
imp 481 180
+ 116 3
= 483 76
imp 484 9
all 485
imp 486 9
+ 25 32
= 488 239
v n18
s 490
= 24 491
imp 492 9
all 493
imp 494 9
imp 495 68
all 496
all 497
s 190
* 499 5
s 500
= 115 501
imp 502 9
all 503
imp 504 9
* 3 501
+ 506 113
= 13 507
imp 508 9
all 509
imp 510 9
imp 511 9
imp 505 512
imp 513 9
imp 514 9
imp 498 515
imp 516 9
imp 517 9
imp 22 518
imp 519 9
imp 520 9
all 521
imp 522 9
imp 523 9
all 524
imp 525 9
v n17
= 24 527
imp 528 9
all 529
imp 530 9
imp 531 68
all 532
all 533
s 228
* 535 5
s 536
= 237 537
imp 538 9
all 539
imp 540 9
* 3 537
+ 542 39
= 13 543
imp 544 9
all 545
imp 546 9
imp 547 9
imp 541 548
imp 549 9
imp 550 9
imp 534 551
imp 552 9
imp 553 9
imp 22 554
imp 555 9
imp 556 9
all 557
imp 558 9
imp 559 9
all 560
imp 561 9
imp 562 309
imp 563 9
imp 564 9
imp 526 565
imp 566 9
imp 567 9
imp 489 568
imp 569 9
imp 570 9
all 571
imp 572 9
imp 573 9
all 574
imp 575 9
imp 576 9
all 577
imp 578 9
imp 579 9
all 580
imp 581 9
imp 487 582
imp 583 9
imp 482 584
imp 585 9
imp 586 360
imp 587 9
imp 588 9
imp 170 589
imp 590 9
imp 591 9
imp 475 592
imp 593 9
imp 594 9
imp 440 595
imp 596 9
imp 597 9
all 598
imp 599 9
imp 600 9
all 601
imp 602 9
imp 603 9
all 604
imp 605 9
imp 606 9
all 607
imp 608 9
* 3 5
= 32 610
imp 611 9
imp 609 612
imp 613 9
imp 614 9
imp 405 615
imp 616 9
imp 617 9
all 618
imp 619 9
imp 620 9
all 621
imp 622 9
= 13 610
imp 624 9
imp 609 625
imp 626 9
imp 627 9
imp 405 628
imp 629 9
imp 630 9
all 631
imp 632 9
imp 633 9
all 634
imp 635 9
imp 636 384
imp 623 637
all 638
all 639
all 640
all 641
all 642
all 643
imp 390 644"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 1 0
imp 156 76
s 1
= 5 158
imp 159 76
all 160
imp 161 76
imp 157 162
all 163
imp 90 76
= 8 17
imp 166 76
all 167
imp 168 76
imp 165 169
all 170
all 171
imp 86 76
= 142 5
imp 174 76
all 175
imp 176 76
imp 173 177
imp 90 178
all 179
all 180
imp 169 86
imp 90 182
all 183
all 184
s 0
s 186
+ 187 1
* 186 5
s 189
= 188 190
imp 191 76
all 192
imp 193 76
* 1 190
+ 195 186
= 17 196
imp 197 76
all 198
imp 199 76
imp 200 76
imp 194 201
imp 202 76
v n12
= 142 204
imp 205 76
all 206
imp 207 76
* 141 94
s 209
= 7 210
imp 211 76
all 212
imp 213 76
* 1 210
+ 215 5
= 109 216
imp 217 76
all 218
imp 219 76
imp 220 76
imp 214 221
imp 222 76
* 141 5
s 224
+ 225 1
s 141
* 227 94
s 228
= 226 229
imp 230 76
all 231
imp 232 76
* 1 229
+ 234 224
= 109 235
imp 236 76
all 237
imp 238 76
imp 239 76
imp 233 240
imp 241 76
imp 223 242
imp 208 243
all 244
all 245
v n6
s 247
+ 248 1
v n10
s 250
* 251 5
s 252
= 249 253
imp 254 76
all 255
imp 256 76
* 1 253
+ 258 247
= 17 259
imp 260 76
all 261
imp 262 76
imp 263 76
imp 257 264
imp 265 76
imp 266 76
imp 246 267
imp 268 76
imp 269 76
imp 203 270
imp 271 76
imp 272 76
all 273
imp 274 76
imp 275 76
all 276
imp 277 76
v n11
s 279
= 142 280
imp 281 76
all 282
imp 283 76
imp 284 243
all 285
all 286
v n5
s 288
+ 289 1
v n9
s 291
s 292
* 293 5
s 294
= 290 295
imp 296 76
all 297
imp 298 76
* 1 295
+ 300 288
= 17 301
imp 302 76
all 303
imp 304 76
imp 305 76
imp 299 306
imp 307 76
imp 308 76
imp 287 309
imp 310 76
imp 311 76
imp 203 312
imp 313 76
imp 314 76
all 315
imp 316 76
imp 317 76
all 318
imp 319 76
= 17 0
= 5 0
imp 321 322
+ 186 1
= 324 94
imp 325 76
all 326
imp 327 76
= 7 109
imp 329 76
all 330
imp 331 76
* 94 17
+ 333 1
= 334 109
imp 335 76
imp 332 336
imp 337 76
imp 338 76
all 339
imp 340 76
imp 328 341
imp 342 76
imp 323 343
imp 344 76
v n8
s 346
s 347
+ 348 1
v n7
= 349 350
imp 351 76
all 352
imp 353 76
imp 354 156
+ 350 1
= 356 347
imp 357 76
all 358
imp 359 76
+ 250 94
= 361 280
v n16
s 363
= 142 364
imp 365 76
all 366
imp 367 76
imp 368 243
all 369
all 370
v n14
s 372
s 373
* 374 5
s 375
= 290 376
imp 377 76
all 378
imp 379 76
* 1 376
+ 381 288
= 17 382
imp 383 76
all 384
imp 385 76
imp 386 76
imp 380 387
imp 388 76
imp 389 76
imp 371 390
imp 391 76
imp 392 76
imp 203 393
imp 394 76
imp 395 76
all 396
imp 397 76
imp 398 76
all 399
imp 400 76
v n15
= 142 402
imp 403 76
all 404
imp 405 76
imp 406 243
all 407
all 408
s 109
+ 410 1
v n13
s 412
* 413 5
s 414
= 411 415
imp 416 76
all 417
imp 418 76
* 1 415
+ 420 109
= 17 421
imp 422 76
all 423
imp 424 76
imp 425 76
imp 419 426
imp 427 76
imp 428 76
imp 409 429
imp 430 76
imp 431 76
imp 203 432
imp 433 76
imp 434 76
all 435
imp 436 76
imp 437 76
all 438
imp 439 76
= 142 346
imp 441 76
all 442
imp 443 76
imp 444 243
all 445
all 446
s 94
+ 448 1
* 248 5
s 450
= 449 451
imp 452 76
all 453
imp 454 76
* 1 451
+ 456 94
= 17 457
imp 458 76
all 459
imp 460 76
imp 461 76
imp 455 462
imp 463 76
imp 464 76
imp 447 465
imp 466 76
imp 467 76
imp 203 468
imp 469 76
imp 470 76
all 471
imp 472 76
imp 473 76
all 474
imp 475 76
* 52 109
= 477 17
imp 478 76
imp 476 479
imp 480 76
imp 481 76
imp 440 482
imp 483 76
imp 484 76
imp 401 485
imp 486 76
imp 487 76
imp 362 488
imp 489 76
imp 490 76
all 491
imp 492 76
imp 493 76
all 494
imp 495 76
imp 496 76
all 497
imp 498 76
imp 499 76
all 500
imp 501 76
imp 360 502
imp 503 76
imp 355 504
imp 505 76
= 288 52
imp 507 76
imp 506 508
imp 509 76
imp 510 76
imp 345 511
imp 512 76
imp 513 76
imp 320 514
imp 515 76
imp 516 76
imp 278 517
imp 518 76
imp 519 76
all 520
imp 521 76
imp 522 76
all 523
imp 524 76
imp 525 76
all 526
imp 527 76
imp 528 76
all 529
imp 530 76
= 109 52
imp 532 76
imp 506 533
imp 534 76
imp 535 76
imp 345 536
imp 537 76
imp 538 76
imp 320 539
imp 540 76
imp 541 76
imp 278 542
imp 543 76
imp 544 76
all 545
imp 546 76
imp 547 76
all 548
imp 549 76
imp 550 76
all 551
imp 552 76
imp 553 76
all 554
imp 555 76
imp 556 86
imp 531 557
all 558
all 559
all 560
all 561
imp 562 562
= 7 17
imp 564 76
all 565
imp 566 76
imp 165 567
all 568
all 569
= 411 289
imp 571 76
all 572
imp 573 76
* 410 5
+ 575 94
= 576 288
* 410 1
+ 578 17
= 579 288
imp 580 169
imp 577 581
imp 574 582
all 583
all 584
all 585
all 586
all 587
all 588
= 142 448
imp 590 76
all 591
imp 592 76
* 448 1
+ 594 17
= 595 109
imp 596 76
all 597
imp 598 76
imp 599 76
imp 593 600
imp 601 76
= 7 448
imp 603 76
all 604
imp 605 76
+ 594 5
= 607 109
imp 608 76
all 609
imp 610 76
imp 611 76
imp 606 612
imp 613 76
imp 614 86
imp 602 615
all 616
all 617
all 618
all 619
* 210 1
+ 621 5
= 622 109
imp 623 76
all 624
imp 625 76
imp 626 76
imp 214 627
imp 628 76
imp 223 629
all 630
all 631
all 632
all 633
* 448 109
s 635
= 142 636
imp 637 76
all 638
imp 639 76
* 1 636
+ 641 17
= 288 642
imp 643 76
all 644
imp 645 76
imp 646 76
imp 640 647
imp 648 76
= 7 636
imp 650 76
all 651
imp 652 76
+ 641 5
= 288 654
imp 655 76
all 656
imp 657 76
imp 658 76
imp 653 659
imp 660 76
imp 661 86
imp 649 662
all 663
all 664
all 665
all 666
all 667
* 289 350
s 669
= 142 670
imp 671 76
all 672
imp 673 76
* 1 670
+ 675 17
= 346 676
imp 677 76
all 678
imp 679 76
imp 680 76
imp 674 681
imp 682 76
= 142 372
imp 684 76
all 685
imp 686 76
imp 687 243
all 688
all 689
s 204
* 691 5
s 692
= 249 693
imp 694 76
all 695
imp 696 76
* 1 693
+ 698 247
= 17 699
imp 700 76
all 701
imp 702 76
imp 703 76
imp 697 704
imp 705 76
imp 706 76
imp 690 707
imp 708 76
imp 709 76
imp 203 710
imp 711 76
imp 712 76
all 713
imp 714 76
imp 715 76
all 716
imp 717 76
= 142 413
imp 719 76
all 720
imp 721 76
imp 722 243
all 723
all 724
s 280
* 726 5
s 727
= 290 728
imp 729 76
all 730
imp 731 76
* 1 728
+ 733 288
= 17 734
imp 735 76
all 736
imp 737 76
imp 738 76
imp 732 739
imp 740 76
imp 741 76
imp 725 742
imp 743 76
imp 744 76
imp 203 745
imp 746 76
imp 747 76
all 748
imp 749 76
imp 750 76
all 751
imp 752 76
s 251
+ 754 1
= 755 291
imp 756 76
all 757
imp 758 76
imp 759 156
+ 291 1
= 761 251
imp 762 76
all 763
imp 764 76
+ 204 94
= 766 413
v n18
s 768
= 142 769
imp 770 76
all 771
imp 772 76
imp 773 243
all 774
all 775
s 364
* 777 5
s 778
= 290 779
imp 780 76
all 781
imp 782 76
* 1 779
+ 784 288
= 17 785
imp 786 76
all 787
imp 788 76
imp 789 76
imp 783 790
imp 791 76
imp 792 76
imp 776 793
imp 794 76
imp 795 76
imp 203 796
imp 797 76
imp 798 76
all 799
imp 800 76
imp 801 76
all 802
imp 803 76
v n17
= 142 805
imp 806 76
all 807
imp 808 76
imp 809 243
all 810
all 811
s 402
* 813 5
s 814
= 411 815
imp 816 76
all 817
imp 818 76
* 1 815
+ 820 109
= 17 821
imp 822 76
all 823
imp 824 76
imp 825 76
imp 819 826
imp 827 76
imp 828 76
imp 812 829
imp 830 76
imp 831 76
imp 203 832
imp 833 76
imp 834 76
all 835
imp 836 76
imp 837 76
all 838
imp 839 76
imp 840 482
imp 841 76
imp 842 76
imp 804 843
imp 844 76
imp 845 76
imp 767 846
imp 847 76
imp 848 76
all 849
imp 850 76
imp 851 76
all 852
imp 853 76
imp 854 76
all 855
imp 856 76
imp 857 76
all 858
imp 859 76
imp 765 860
imp 861 76
imp 760 862
imp 863 76
imp 864 533
imp 865 76
imp 866 76
imp 345 867
imp 868 76
imp 869 76
imp 753 870
imp 871 76
imp 872 76
imp 718 873
imp 874 76
imp 875 76
all 876
imp 877 76
imp 878 76
all 879
imp 880 76
imp 881 76
all 882
imp 883 76
imp 884 76
all 885
imp 886 76
= 94 57
imp 888 76
imp 887 889
imp 890 76
imp 891 76
imp 683 892
imp 893 76
imp 894 76
all 895
imp 896 76
imp 897 76
all 898
hyp
= 94 17
s 350
* 902 291
s 903
= 142 904
imp 905 76
all 906
imp 907 76
* 1 904
+ 909 17
= 250 910
imp 911 76
all 912
imp 913 76
imp 914 76
imp 908 915
imp 916 76
= 142 363
imp 918 76
all 919
imp 920 76
imp 921 243
all 922
all 923
* 373 5
s 925
= 249 926
imp 927 76
all 928
imp 929 76
* 1 926
+ 931 247
= 17 932
imp 933 76
all 934
imp 935 76
imp 936 76
imp 930 937
imp 938 76
imp 939 76
imp 924 940
imp 941 76
imp 942 76
imp 203 943
imp 944 76
imp 945 76
all 946
imp 947 76
imp 948 76
all 949
imp 950 76
= 142 813
imp 952 76
all 953
imp 954 76
imp 955 243
all 956
all 957
s 413
* 959 5
s 960
= 290 961
imp 962 76
all 963
imp 964 76
* 1 961
+ 966 288
= 17 967
imp 968 76
all 969
imp 970 76
imp 971 76
imp 965 972
imp 973 76
imp 974 76
imp 958 975
imp 976 76
imp 977 76
imp 203 978
imp 979 76
imp 980 76
all 981
imp 982 76
imp 983 76
all 984
imp 985 76
s 691
+ 987 1
= 988 279
imp 989 76
all 990
imp 991 76
imp 992 156
+ 279 1
= 994 691
imp 995 76
all 996
imp 997 76
+ 372 94
= 999 813
v n20
s 1001
= 142 1002
imp 1003 76
all 1004
imp 1005 76
imp 1006 243
all 1007
all 1008
s 769
* 1010 5
s 1011
= 290 1012
imp 1013 76
all 1014
imp 1015 76
* 1 1012
+ 1017 288
= 17 1018
imp 1019 76
all 1020
imp 1021 76
imp 1022 76
imp 1016 1023
imp 1024 76
imp 1025 76
imp 1009 1026
imp 1027 76
imp 1028 76
imp 203 1029
imp 1030 76
imp 1031 76
all 1032
imp 1033 76
imp 1034 76
all 1035
imp 1036 76
v n19
= 142 1038
imp 1039 76
all 1040
imp 1041 76
imp 1042 243
all 1043
all 1044
s 805
* 1046 5
s 1047
= 411 1048
imp 1049 76
all 1050
imp 1051 76
* 1 1048
+ 1053 109
= 17 1054
imp 1055 76
all 1056
imp 1057 76
imp 1058 76
imp 1052 1059
imp 1060 76
imp 1061 76
imp 1045 1062
imp 1063 76
imp 1064 76
imp 203 1065
imp 1066 76
imp 1067 76
all 1068
imp 1069 76
imp 1070 76
all 1071
imp 1072 76
imp 1073 482
imp 1074 76
imp 1075 76
imp 1037 1076
imp 1077 76
imp 1078 76
imp 1000 1079
imp 1080 76
imp 1081 76
all 1082
imp 1083 76
imp 1084 76
all 1085
imp 1086 76
imp 1087 76
all 1088
imp 1089 76
imp 1090 76
all 1091
imp 1092 76
imp 998 1093
imp 1094 76
imp 993 1095
imp 1096 76
imp 1097 533
imp 1098 76
imp 1099 76
imp 345 1100
imp 1101 76
imp 1102 76
imp 986 1103
imp 1104 76
imp 1105 76
imp 951 1106
imp 1107 76
imp 1108 76
all 1109
imp 1110 76
imp 1111 76
all 1112
imp 1113 76
imp 1114 76
all 1115
imp 1116 76
imp 1117 76
all 1118
imp 1119 76
= 109 57
imp 1121 76
imp 1120 1122
imp 1123 76
imp 1124 76
imp 917 1125
imp 1126 76
imp 1127 76
all 1128
imp 1129 76
imp 1130 76
all 1131
= 109 94
= 288 109
= 247 1
* 17 94
* 94 109
= 1137 1
= 1 288
refl 109
law 1140
subst 1139 109 57 900 1141
* 1 109
* 5 17
= 1143 1144
= 1 94
= 247 52
imp 1147 76
imp 1097 1148
imp 1149 76
imp 1150 76
imp 345 1151
imp 1152 76
imp 1153 76
imp 986 1154
imp 1155 76
imp 1156 76
imp 951 1157
imp 1158 76
imp 1159 76
all 1160
imp 1161 76
imp 1162 76
all 1163
imp 1164 76
imp 1165 76
all 1166
imp 1167 76
imp 1168 76
all 1169
imp 1170 76
= 249 815
imp 1172 76
all 1173
imp 1174 76
+ 820 247
= 17 1176
imp 1177 76
all 1178
imp 1179 76
imp 1180 76
imp 1175 1181
imp 1182 76
imp 1183 76
imp 812 1184
imp 1185 76
imp 1186 76
imp 203 1187
imp 1188 76
imp 1189 76
all 1190
imp 1191 76
imp 1192 76
all 1193
imp 1194 76
+ 959 1
= 1196 204
imp 1197 76
all 1198
imp 1199 76
imp 1200 156
+ 204 1
= 1202 413
imp 1203 76
all 1204
imp 1205 76
+ 402 94
= 1207 364
v n21
s 1209
= 142 1210
imp 1211 76
all 1212
imp 1213 76
imp 1214 243
all 1215
all 1216
s 1038
s 1218
* 1219 5
s 1220
= 290 1221
imp 1222 76
all 1223
imp 1224 76
* 1 1221
+ 1226 288
= 17 1227
imp 1228 76
all 1229
imp 1230 76
imp 1231 76
imp 1225 1232
imp 1233 76
imp 1234 76
imp 1217 1235
imp 1236 76
imp 1237 76
imp 203 1238
imp 1239 76
imp 1240 76
all 1241
imp 1242 76
imp 1243 76
all 1244
imp 1245 76
= 142 1001
imp 1247 76
all 1248
imp 1249 76
imp 1250 243
all 1251
all 1252
* 769 5
s 1254
= 411 1255
imp 1256 76
all 1257
imp 1258 76
* 1 1255
+ 1260 109
= 17 1261
imp 1262 76
all 1263
imp 1264 76
imp 1265 76
imp 1259 1266
imp 1267 76
imp 1268 76
imp 1253 1269
imp 1270 76
imp 1271 76
imp 203 1272
imp 1273 76
imp 1274 76
all 1275
imp 1276 76
imp 1277 76
all 1278
imp 1279 76
imp 1280 482
imp 1281 76
imp 1282 76
imp 1246 1283
imp 1284 76
imp 1285 76
imp 1208 1286
imp 1287 76
imp 1288 76
all 1289
imp 1290 76
imp 1291 76
all 1292
imp 1293 76
imp 1294 76
all 1295
imp 1296 76
imp 1297 76
all 1298
imp 1299 76
imp 1206 1300
imp 1301 76
imp 1201 1302
imp 1303 76
= 350 52
imp 1305 76
imp 1304 1306
imp 1307 76
imp 1308 76
imp 345 1309
imp 1310 76
imp 1311 76
imp 401 1312
imp 1313 76
imp 1314 76
imp 1195 1315
imp 1316 76
imp 1317 76
all 1318
imp 1319 76
imp 1320 76
all 1321
imp 1322 76
imp 1323 76
all 1324
imp 1325 76
imp 1326 76
all 1327
imp 1328 76
imp 1304 533
imp 1330 76
imp 1331 76
imp 345 1332
imp 1333 76
imp 1334 76
imp 401 1335
imp 1336 76
imp 1337 76
imp 1195 1338
imp 1339 76
imp 1340 76
all 1341
imp 1342 76
imp 1343 76
all 1344
imp 1345 76
imp 1346 76
all 1347
imp 1348 76
imp 1349 76
all 1350
imp 1351 76
= 94 1
imp 1352 1353
imp 1329 1354
= 142 768
imp 1356 76
all 1357
imp 1358 76
imp 1359 243
all 1360
all 1361
* 364 5
s 1363
= 249 1364
imp 1365 76
all 1366
imp 1367 76
* 1 1364
+ 1369 247
= 17 1370
imp 1371 76
all 1372
imp 1373 76
imp 1374 76
imp 1368 1375
imp 1376 76
imp 1377 76
imp 1362 1378
imp 1379 76
imp 1380 76
imp 203 1381
imp 1382 76
imp 1383 76
all 1384
imp 1385 76
imp 1386 76
all 1387
imp 1388 76
= 142 1046
imp 1390 76
all 1391
imp 1392 76
imp 1393 243
all 1394
all 1395
s 813
* 1397 5
s 1398
= 290 1399
imp 1400 76
all 1401
imp 1402 76
* 1 1399
+ 1404 288
= 17 1405
imp 1406 76
all 1407
imp 1408 76
imp 1409 76
imp 1403 1410
imp 1411 76
imp 1412 76
imp 1396 1413
imp 1414 76
imp 1415 76
imp 203 1416
imp 1417 76
imp 1418 76
all 1419
imp 1420 76
imp 1421 76
all 1422
imp 1423 76
+ 374 1
= 1425 412
imp 1426 76
all 1427
imp 1428 76
imp 1429 156
+ 412 1
= 1431 373
imp 1432 76
all 1433
imp 1434 76
+ 363 94
= 1436 1046
v n22
s 1438
= 142 1439
imp 1440 76
all 1441
imp 1442 76
imp 1443 243
all 1444
all 1445
s 1002
* 1447 5
s 1448
= 290 1449
imp 1450 76
all 1451
imp 1452 76
* 1 1449
+ 1454 288
= 17 1455
imp 1456 76
all 1457
imp 1458 76
imp 1459 76
imp 1453 1460
imp 1461 76
imp 1462 76
imp 1446 1463
imp 1464 76
imp 1465 76
imp 203 1466
imp 1467 76
imp 1468 76
all 1469
imp 1470 76
imp 1471 76
all 1472
imp 1473 76
= 142 1209
imp 1475 76
all 1476
imp 1477 76
imp 1478 243
all 1479
all 1480
* 1218 5
s 1482
= 411 1483
imp 1484 76
all 1485
imp 1486 76
* 1 1483
+ 1488 109
= 17 1489
imp 1490 76
all 1491
imp 1492 76
imp 1493 76
imp 1487 1494
imp 1495 76
imp 1496 76
imp 1481 1497
imp 1498 76
imp 1499 76
imp 203 1500
imp 1501 76
imp 1502 76
all 1503
imp 1504 76
imp 1505 76
all 1506
imp 1507 76
imp 1508 482
imp 1509 76
imp 1510 76
imp 1474 1511
imp 1512 76
imp 1513 76
imp 1437 1514
imp 1515 76
imp 1516 76
all 1517
imp 1518 76
imp 1519 76
all 1520
imp 1521 76
imp 1522 76
all 1523
imp 1524 76
imp 1525 76
all 1526
imp 1527 76
imp 1435 1528
imp 1529 76
imp 1430 1530
imp 1531 76
imp 1532 508
imp 1533 76
imp 1534 76
imp 345 1535
imp 1536 76
imp 1537 76
imp 1424 1538
imp 1539 76
imp 1540 76
imp 1389 1541
imp 1542 76
imp 1543 76
all 1544
imp 1545 76
imp 1546 76
all 1547
imp 1548 76
imp 1549 76
all 1550
imp 1551 76
imp 1552 76
all 1553
imp 1554 76
imp 1532 533
imp 1556 76
imp 1557 76
imp 345 1558
imp 1559 76
imp 1560 76
imp 1424 1561
imp 1562 76
imp 1563 76
imp 1389 1564
imp 1565 76
imp 1566 76
all 1567
imp 1568 76
imp 1569 76
all 1570
imp 1571 76
imp 1572 76
all 1573
imp 1574 76
imp 1575 76
all 1576
imp 1577 76
imp 1578 86
imp 1555 1579
all 1580
= 249 1048
imp 1582 76
all 1583
imp 1584 76
+ 1053 247
= 17 1586
imp 1587 76
all 1588
imp 1589 76
imp 1590 76
imp 1585 1591
imp 1592 76
imp 1593 76
imp 1045 1594
imp 1595 76
imp 1596 76
imp 203 1597
imp 1598 76
imp 1599 76
all 1600
imp 1601 76
imp 1602 76
all 1603
imp 1604 76
+ 1397 1
= 1606 350
imp 1607 76
all 1608
imp 1609 76
imp 1610 156
= 356 813
imp 1612 76
all 1613
imp 1614 76
= 361 769
v n23
s 1617
= 142 1618
imp 1619 76
all 1620
imp 1621 76
imp 1622 243
all 1623
all 1624
s 1210
* 1626 5
s 1627
= 290 1628
imp 1629 76
all 1630
imp 1631 76
* 1 1628
+ 1633 288
= 17 1634
imp 1635 76
all 1636
imp 1637 76
imp 1638 76
imp 1632 1639
imp 1640 76
imp 1641 76
imp 1625 1642
imp 1643 76
imp 1644 76
imp 203 1645
imp 1646 76
imp 1647 76
all 1648
imp 1649 76
imp 1650 76
all 1651
imp 1652 76
imp 1653 485
imp 1654 76
imp 1655 76
imp 1616 1656
imp 1657 76
imp 1658 76
all 1659
imp 1660 76
imp 1661 76
all 1662
imp 1663 76
imp 1664 76
all 1665
imp 1666 76
imp 1667 76
all 1668
imp 1669 76
imp 1615 1670
imp 1671 76
imp 1611 1672
imp 1673 76
imp 1674 508
imp 1675 76
imp 1676 76
imp 345 1677
imp 1678 76
imp 1679 76
imp 320 1680
imp 1681 76
imp 1682 76
imp 1605 1683
imp 1684 76
imp 1685 76
all 1686
imp 1687 76
imp 1688 76
all 1689
imp 1690 76
imp 1691 76
all 1692
imp 1693 76
imp 1694 76
all 1695
imp 1696 76
imp 1674 533
imp 1698 76
imp 1699 76
imp 345 1700
imp 1701 76
imp 1702 76
imp 320 1703
imp 1704 76
imp 1705 76
imp 1605 1706
imp 1707 76
imp 1708 76
all 1709
imp 1710 76
imp 1711 76
all 1712
imp 1713 76
imp 1714 76
all 1715
imp 1716 76
imp 1717 76
all 1718
imp 1719 76
imp 1720 86
imp 1697 1721
all 1722
all 1723
mp 562 900 900
spec 561 350 1725
spec 1724 247 1726
spec 1581 17 1727
spec 1355 1 1728
mp 1171 1729 900
mp 1120 1730 900
refl 17
law 1732
subst 1146 17 1 1731 1733
= 52 1144
= 1 109
= 411 904
imp 1737 76
all 1738
imp 1739 76
+ 909 109
= 250 1741
imp 1742 76
all 1743
imp 1744 76
imp 1745 76
imp 1740 1746
imp 1747 76
* 347 250
s 1749
= 290 1750
imp 1751 76
all 1752
imp 1753 76
* 1 1750
+ 1755 288
= 279 1756
imp 1757 76
all 1758
imp 1759 76
imp 1760 76
imp 1754 1761
imp 1762 76
= 7 1750
imp 1764 76
all 1765
imp 1766 76
+ 1755 5
= 279 1768
imp 1769 76
all 1770
imp 1771 76
imp 1772 76
imp 1767 1773
imp 1774 76
= 109 1
imp 1775 1776
imp 1763 1777
* 292 279
s 1779
= 142 1780
imp 1781 76
all 1782
imp 1783 76
* 1 1780
+ 1785 17
= 204 1786
imp 1787 76
all 1788
imp 1789 76
imp 1790 76
imp 1784 1791
imp 1792 76
= 7 1780
imp 1794 76
all 1795
imp 1796 76
+ 1785 5
= 204 1798
imp 1799 76
all 1800
imp 1801 76
imp 1802 76
imp 1797 1803
imp 1804 76
imp 1805 86
imp 1793 1806
all 1807
* 448 204
s 1809
= 142 1810
imp 1811 76
all 1812
imp 1813 76
* 1 1810
+ 1815 17
= 412 1816
imp 1817 76
all 1818
imp 1819 76
imp 1820 76
imp 1814 1821
imp 1822 76
= 7 1810
imp 1824 76
all 1825
imp 1826 76
+ 1815 5
= 412 1828
imp 1829 76
all 1830
imp 1831 76
imp 1832 76
imp 1827 1833
imp 1834 76
imp 1835 86
imp 1823 1836
all 1837
all 1838
= 372 642
imp 1840 76
all 1841
imp 1842 76
imp 1843 76
imp 640 1844
imp 1845 76
= 372 654
imp 1847 76
all 1848
imp 1849 76
imp 1850 76
imp 653 1851
imp 1852 76
imp 1853 86
imp 1846 1854
all 1855
all 1856
all 1857
spec 667 291 900
spec 1858 346 1859
spec 1839 247 1860
spec 1808 94 1861
spec 1778 5 1862
mp 1748 1863 900
mp 917 1864 900
refl 94
law 1866
subst 1736 94 5 1865 1867
refl 57
law 1869
subst 1735 5 94 1868 1870
subst 1145 1 17 1734 1871
subst 1138 57 109 1142 1872
subst 1135 1136 109 1873 900
intro 1874
mp 1121 900 900
intro 1876
intro 1877
mp 1123 900 1878
intro 1879
dne 1880
mp 1121 1875 1881
intro 1882
mp 1120 900 900
intro 1884
intro 1885
mp 1123 900 1886
intro 1887
dne 1888
mp 1120 1883 1889
intro 1890
mp 1124 900 900
intro 1892
intro 1893
mp 1126 900 1894
intro 1895
dne 1896
mp 1124 1891 1897
intro 1898
mp 917 900 900
intro 1900
intro 1901
mp 1126 900 1902
intro 1903
dne 1904
mp 917 1899 1905
intro 1906
mp 1127 1907 900
mp 1134 900 1908
intro 1909
gen 1910
mp 1129 900 1911
intro 1912
dne 1913
mp 1133 900 1914
intro 1915
gen 1916
mp 1132 900 1917
intro 1918
dne 1919
intro 1920
mp 888 900 900
intro 1922
intro 1923
mp 890 900 1924
intro 1925
dne 1926
mp 888 1921 1927
intro 1928
mp 887 900 900
intro 1930
intro 1931
mp 890 900 1932
intro 1933
dne 1934
mp 887 1929 1935
intro 1936
mp 891 900 900
intro 1938
intro 1939
mp 893 900 1940
intro 1941
dne 1942
mp 891 1937 1943
intro 1944
mp 683 900 900
intro 1946
intro 1947
mp 893 900 1948
intro 1949
dne 1950
mp 683 1945 1951
intro 1952
mp 894 1953 900
mp 901 900 1954
intro 1955
gen 1956
mp 896 900 1957
intro 1958
dne 1959
mp 37 900 1960
intro 1961
gen 1962
mp 899 900 1963
intro 1964
dne 1965
intro 1966
intro 1967
gen 1968
gen 1969
gen 1970
gen 1971
gen 1972
gen 1973
intro 1974
intro 1975
* 636 1
+ 1977 5
= 1978 288
imp 1979 76
all 1980
imp 1981 76
imp 1982 76
imp 653 1983
imp 1984 76
+ 1977 17
= 1986 288
imp 1987 76
all 1988
imp 1989 76
imp 1990 76
imp 640 1991
imp 1992 76
* 410 288
s 1994
= 449 1995
imp 1996 76
all 1997
imp 1998 76
* 1995 1
+ 2000 94
= 2001 247
imp 2002 76
all 2003
imp 2004 76
imp 2005 76
imp 1999 2006
imp 2007 76
= 7 1995
imp 2009 76
all 2010
imp 2011 76
+ 2000 5
= 2013 247
imp 2014 76
all 2015
imp 2016 76
imp 2017 76
imp 2012 2018
imp 2019 76
= 17 1
imp 2020 2021
imp 2008 2022
* 289 247
s 2024
= 142 2025
imp 2026 76
all 2027
imp 2028 76
* 2025 1
+ 2030 17
= 2031 350
imp 2032 76
all 2033
imp 2034 76
imp 2035 76
imp 2029 2036
imp 2037 76
= 7 2025
imp 2039 76
all 2040
imp 2041 76
+ 2030 5
= 2043 350
imp 2044 76
all 2045
imp 2046 76
imp 2047 76
imp 2042 2048
imp 2049 76
imp 2050 86
imp 2038 2051
all 2052
= 595 346
imp 2054 76
all 2055
imp 2056 76
imp 2057 76
imp 593 2058
imp 2059 76
= 607 346
imp 2061 76
all 2062
imp 2063 76
imp 2064 76
imp 606 2065
imp 2066 76
imp 2067 86
imp 2060 2068
all 2069
all 2070
spec 619 109 900
spec 2071 209 2072
spec 2053 5 2073
spec 2023 1 2074
* 1 1995
+ 2076 5
= 247 2077
imp 2078 76
all 2079
imp 2080 76
imp 2081 76
imp 2012 2082
imp 2083 76
imp 2084 2020
* 141 247
s 2086
= 7 2087
imp 2088 76
all 2089
imp 2090 76
* 1 2087
+ 2092 5
= 350 2093
imp 2094 76
all 2095
imp 2096 76
imp 2097 76
imp 2091 2098
imp 2099 76
* 2087 1
+ 2101 5
= 2102 350
imp 2103 76
all 2104
imp 2105 76
imp 2106 76
imp 2091 2107
imp 2108 76
imp 2100 2109
all 2110
= 346 216
imp 2112 76
all 2113
imp 2114 76
imp 2115 76
imp 214 2116
imp 2117 76
= 622 346
imp 2119 76
all 2120
imp 2121 76
imp 2122 76
imp 214 2123
imp 2124 76
imp 2118 2125
all 2126
all 2127
spec 633 109 900
spec 2128 94 2129
spec 2111 17 2130
spec 2085 5 2131
mp 649 2132 900
mp 1993 2075 2133
spec 2085 1 2131
mp 661 2135 900
mp 1985 2134 2136
intro 2137
intro 2138
gen 2139
gen 2140
gen 2141
gen 2142
gen 2143
mp 668 1976 2144
intro 2145
mp 214 900 900
intro 2147
intro 2148
mp 222 900 2149
intro 2150
dne 2151
mp 214 900 2152
mp 220 900 900
intro 2154
intro 2155
mp 222 900 2156
intro 2157
dne 2158
spec 1988 1 900
* 636 5
+ 2161 17
= 2162 1
subst 1139 109 216 900 1141
= 2162 42
= 1977 641
spec 59 210 900
spec 2166 1 2167
refl 622
law 2169
subst 2165 621 215 2168 2170
subst 2163 216 109 2164 2171
mp 623 2160 2172
intro 2173
mp 1990 900 2174
intro 2175
gen 2176
mp 219 2159 2177
intro 2178
dne 2179
mp 626 2153 2180
intro 2181
intro 2182
gen 2183
gen 2184
gen 2185
gen 2186
mp 634 2146 2187
intro 2188
imp 580 76
all 2190
+ 575 17
= 576 2192
+ 1 109
+ 1 94
= 2194 2195
imp 2196 1133
+ 1 288
= 2198 13
= 288 5
imp 2199 2200
all 2201
spec 46 94 900
spec 2202 17 2203
spec 2197 575 2204
* 289 17
+ 2206 109
= 2207 1
* 289 1
+ 2209 94
+ 2206 94
= 2210 2211
= 1 5
= 1 17
= 8 94
imp 2215 76
all 2216
imp 2217 76
imp 2218 2021
imp 103 2219
spec 184 5 900
spec 2220 1 2221
= 449 289
imp 2223 76
all 2224
imp 2225 76
= 411 248
imp 2227 76
all 2228
imp 2229 76
* 289 5
+ 2231 94
= 2232 247
+ 2209 109
= 2234 247
imp 2235 169
imp 2233 2236
imp 2230 2237
= 290 902
imp 2239 76
all 2240
imp 2241 76
+ 450 109
= 2243 350
* 248 1
+ 2245 288
= 2246 350
imp 2247 169
imp 2244 2248
imp 2242 2249
all 2250
= 249 347
imp 2252 76
all 2253
imp 2254 76
* 902 5
+ 2256 288
= 2257 346
* 902 1
+ 2259 17
= 2260 346
imp 2261 169
imp 2258 2262
imp 2255 2263
all 2264
all 2265
= 411 292
imp 2267 76
all 2268
imp 2269 76
* 347 5
+ 2271 94
= 2272 291
* 347 1
+ 2274 17
= 2275 291
imp 2276 169
imp 2273 2277
imp 2270 2278
all 2279
all 2280
all 2281
= 576 250
= 579 250
imp 2284 169
imp 2283 2285
imp 574 2286
all 2287
all 2288
all 2289
all 2290
spec 588 288 900
spec 2291 109 2292
spec 2282 17 2293
spec 2266 94 2294
spec 2251 1 2295
spec 2238 5 2296
mp 2226 2297 900
mp 580 2298 900
mp 577 2299 900
mp 90 2222 2300
= 290 248
imp 2302 76
all 2303
imp 2304 76
= 2207 247
= 2210 247
imp 2307 2218
imp 2306 2308
imp 2305 2309
= 249 902
imp 2311 76
all 2312
imp 2313 76
+ 450 288
= 2315 350
+ 2245 109
= 2317 350
imp 2318 169
imp 2316 2319
imp 2314 2320
all 2321
+ 902 1
= 2323 347
imp 2324 76
all 2325
imp 2326 76
+ 2256 247
= 2328 346
imp 2329 2262
imp 2327 2330
all 2331
all 2332
spec 2282 94 2293
spec 2333 17 2334
spec 2322 5 2335
spec 2310 1 2336
mp 574 2337 900
mp 577 2338 900
mp 580 2339 900
mp 169 2301 2340
refl 5
law 2342
subst 2214 5 1 2341 2343
refl 1
law 2345
subst 2213 1 5 2344 2346
refl 2192
law 2348
subst 2212 5 1 2347 2349
= 1 2232
refl 579
law 2352
subst 2351 579 288 900 2353
subst 1135 579 2192 2350 2354
subst 2208 288 2192 2355 900
mp 2193 2205 2356
mp 901 900 2357
intro 2358
gen 2359
mp 2191 900 2360
intro 2361
dne 2362
mp 37 900 2363
intro 2364
gen 2365
mp 598 900 2366
intro 2367
dne 2368
intro 2369
mp 611 900 900
intro 2371
intro 2372
mp 613 900 2373
intro 2374
dne 2375
mp 611 2370 2376
intro 2377
mp 606 900 900
intro 2379
intro 2380
mp 613 900 2381
intro 2382
dne 2383
mp 606 2378 2384
intro 2385
mp 614 2386 900
intro 2387
mp 599 900 900
intro 2389
intro 2390
mp 601 900 2391
intro 2392
dne 2393
mp 599 2388 2394
intro 2395
mp 593 900 900
intro 2397
intro 2398
mp 601 900 2399
intro 2400
dne 2401
mp 593 2396 2402
intro 2403
mp 602 2404 900
intro 2405
intro 2406
gen 2407
gen 2408
gen 2409
gen 2410
mp 620 2189 2411
intro 2412
s 2207
+ 2414 1
= 2415 2207
imp 2416 76
all 2417
imp 2418 76
spec 154 576 900
+ 2232 1
= 2421 2207
imp 2422 76
all 2423
imp 2424 76
= 2415 2232
imp 2426 76
all 2427
imp 2428 76
* 248 94
+ 2430 288
s 2431
+ 2432 1
* 248 17
+ 2434 109
= 2433 2435
imp 2436 76
all 2437
imp 2438 76
+ 2435 1
= 2440 5
imp 2441 76
all 2442
imp 2443 76
= 2433 5
imp 2445 76
all 2446
imp 2447 76
imp 2444 2448
imp 2439 2449
* 902 109
+ 2451 247
s 2452
+ 2453 1
= 2454 17
imp 2455 76
all 2456
imp 2457 76
= 2454 5
imp 2459 76
all 2460
imp 2461 76
imp 90 2462
imp 2458 2463
all 2464
s 576
spec 107 2466 900
spec 2465 579 2467
spec 2450 576 2468
+ 2206 289
+ 2470 1
= 2471 2232
imp 2472 76
all 2473
imp 2474 76
= 2415 2470
imp 2476 76
all 2477
imp 2478 76
+ 2430 248
= 2433 2480
imp 2481 76
all 2482
imp 2483 76
+ 2480 1
= 2485 5
imp 2486 76
all 2487
imp 2488 76
imp 2489 2448
imp 2484 2490
+ 575 410
spec 2465 2492 2467
spec 2491 579 2493
+ 2206 410
+ 2495 1
= 2496 2470
imp 2497 76
all 2498
imp 2499 76
= 2415 2495
imp 2501 76
all 2502
imp 2503 76
+ 2430 289
= 2433 2505
imp 2506 76
all 2507
imp 2508 76
+ 2505 1
= 2510 5
imp 2511 76
all 2512
imp 2513 76
imp 2514 2448
imp 2509 2515
+ 575 448
spec 2465 2517 2467
spec 2516 2492 2518
= 2466 2517
= 2414 1
imp 2521 2448
spec 92 2466 900
spec 2522 2517 2523
= 1 2495
addS 575 94
law 2526
refl 2517
law 2528
subst 2525 2517 2466 2527 2529
mp 2520 2524 2530
mp 2504 2519 2531
+ 2206 1
= 2533 2206
imp 2534 76
all 2535
imp 2536 76
+ 2430 1
= 2538 2430
imp 2539 76
all 2540
imp 2541 76
= 290 5
imp 2543 76
all 2544
imp 2545 76
+ 2430 5
= 2510 2547
imp 2548 76
all 2549
imp 2550 76
imp 2546 2551
imp 2542 2552
+ 2451 1
= 2554 2451
imp 2555 76
all 2556
imp 2557 76
+ 2451 17
+ 2559 1
+ 2451 5
= 2560 2561
imp 2562 76
all 2563
imp 2564 76
imp 90 2565
imp 2558 2566
all 2567
* 347 288
+ 2569 1
= 2570 94
imp 2571 76
all 2572
imp 2573 76
+ 2569 17
+ 2575 1
= 2576 117
imp 2577 76
all 2578
imp 2579 76
imp 90 2580
imp 2574 2581
all 2582
all 2583
spec 126 575 900
spec 2584 575 2585
spec 2568 448 2586
spec 2553 410 2587
spec 79 575 900
mp 2537 2588 2589
mp 574 2590 900
mp 2500 2532 2591
mp 2479 2494 2592
+ 2231 1
= 2594 2232
imp 2595 76
all 2596
imp 2597 76
= 2471 2231
imp 2599 76
all 2600
imp 2601 76
= 2485 2434
imp 2603 76
all 2604
imp 2605 76
+ 2434 1
= 2607 5
imp 2608 76
all 2609
imp 2610 76
imp 2611 2489
imp 2606 2612
+ 2451 902
+ 2614 1
= 2615 17
imp 2616 76
all 2617
imp 2618 76
= 2615 5
imp 2620 76
all 2621
imp 2622 76
imp 90 2623
imp 2619 2624
all 2625
spec 107 2492 900
spec 2626 578 2627
spec 2613 579 2628
* 289 141
+ 2630 1
= 2631 2231
imp 2632 76
all 2633
imp 2634 76
= 2471 2630
imp 2636 76
all 2637
imp 2638 76
* 248 448
= 2485 2640
imp 2641 76
all 2642
imp 2643 76
+ 2640 1
= 2645 5
imp 2646 76
all 2647
imp 2648 76
imp 2649 2489
imp 2644 2650
* 410 6
spec 2626 2652 2627
spec 2651 578 2653
= 2492 2652
= 2470 1
imp 2656 2489
spec 92 2492 900
spec 2657 2652 2658
= 1 2630
mulS 410 5
law 2661
refl 2652
law 2663
subst 2660 2652 2492 2662 2664
mp 2655 2659 2665
mp 2639 2654 2666
= 290 289
imp 2668 76
all 2669
imp 2670 76
= 249 248
imp 2672 76
all 2673
imp 2674 76
= 449 5
imp 2676 76
all 2677
imp 2678 76
= 2645 450
imp 2680 76
all 2681
imp 2682 76
imp 2679 2683
imp 2675 2684
= 2323 902
imp 2686 76
all 2687
imp 2688 76
* 902 17
+ 2690 1
= 2691 2256
imp 2692 76
all 2693
imp 2694 76
imp 90 2695
imp 2689 2696
all 2697
+ 347 1
= 2699 94
imp 2700 76
all 2701
imp 2702 76
* 347 17
+ 2704 1
= 2705 130
imp 2706 76
all 2707
imp 2708 76
imp 90 2709
imp 2703 2710
all 2711
all 2712
spec 139 410 900
spec 2713 410 2714
spec 2698 6 2715
spec 2685 1 2716
spec 79 410 900
mp 2671 2717 2718
mp 177 2719 900
mp 2635 2667 2720
mp 2602 2629 2721
= 579 579
spec 2596 17 900
mp 2723 2724 2353
intro 2725
mp 2598 2722 2726
mp 2475 2593 2727
mp 2429 2469 2728
= 579 576
= 2232 1
imp 2731 2444
spec 92 579 900
spec 2732 576 2733
= 1 2207
refl 576
law 2736
subst 2735 576 288 900 2737
subst 2731 288 576 2738 900
mp 2730 2734 2739
mp 2425 2729 2740
mp 2419 2420 2741
intro 2742
imp 169 76
spec 569 1 900
spec 568 5 2745
mp 2744 2746 900
mp 177 2743 2747
intro 2748
dne 2749
intro 2750
intro 2751
intro 2752
gen 2753
gen 2754
gen 2755
gen 2756
gen 2757
gen 2758
mp 589 2413 2759
intro 2760
imp 2213 76
spec 180 1 900
spec 179 5 2763
imp 103 76
imp 2765 2218
spec 171 5 900
spec 2766 1 2767
mp 165 2768 900
mp 169 2764 2769
imp 2021 103
spec 92 5 900
spec 2771 1 2772
subst 2213 1 5 900 2346
mp 86 2773 2774
mp 90 900 2775
intro 2776
mp 2762 2770 2777
intro 2778
gen 2779
gen 2780
mp 570 2761 2781
intro 2782
intro 900
mp 563 2783 2784
intro 2785
= 142 17
imp 2787 76
all 2788
imp 2789 76
spec 154 5 900
= 449 17
imp 2792 76
all 2793
imp 2794 76
imp 90 2679
imp 2795 2796
= 411 17
imp 2798 76
all 2799
imp 2800 76
= 411 5
imp 2802 76
all 2803
imp 2804 76
imp 90 2805
imp 2801 2806
all 2807
spec 107 6 900
spec 2808 1 2809
spec 2797 5 2810
imp 2021 76
imp 2812 2679
imp 103 2813
spec 180 5 900
spec 2814 1 2815
mp 90 2816 900
mp 173 2817 900
mp 177 2811 2818
mp 169 2819 900
mp 2790 2791 2820
intro 2821
dne 2822
intro 2823
intro 2824
gen 2825
gen 2826
mp 185 2786 2827
intro 2828
spec 163 1 900
mp 157 2830 900
= 411 94
imp 2832 76
all 2833
imp 2834 76
spec 2833 1 900
+ 410 5
= 2837 1
= 1 115
refl 117
law 2840
subst 2839 117 17 900 2841
subst 1146 17 117 2842 1733
= 2837 110
subst 2214 5 158 900 2343
+ 186 2195
+ 94 158
+ 109 6
= 1 2848
= 2848 1
+ 94 324
+ 186 5
+ 109 2852
= 2853 1
+ 186 95
+ 109 5
+ 186 2856
= 2857 324
= 110 2194
spec 15 94 900
spec 2859 1 2860
refl 2855
law 2862
subst 2858 95 2195 2861 2863
+ 109 324
+ 186 110
= 2865 2866
+ 288 8
+ 288 1
+ 5 2869
= 2868 2870
all 2871
spec 34 94 900
spec 2872 186 2873
spec 2867 1 2874
subst 2854 2855 2846 2864 2875
= 2848 110
= 6 1
+ 1 186
spec 15 1 900
spec 14 186 2880
+ 5 186
= 1 2882
= 2882 1
+ 1 0
s 2885
+ 5 0
s 2887
= 2888 158
add0 1
law 2890
refl 2886
law 2892
subst 2889 2885 1 2891 2893
addS 1 0
law 2895
subst 2884 2886 158 2894 2896
refl 2879
law 2898
subst 2883 2879 158 2897 2899
subst 2878 2879 324 2881 2900
refl 2847
law 2902
subst 2877 158 324 2901 2903
subst 2850 2851 2846 2876 2904
subst 2849 2847 2846 2905 2903
+ 186 94
+ 2907 1
+ 186 109
+ 2909 5
= 2910 1
+ 2909 1
= 2912 2866
+ 2852 1
+ 186 8
= 2914 2915
all 2916
spec 23 186 900
spec 2917 94 2918
spec 2913 1 2919
subst 2911 2855 2846 2864 2920
= 2837 13
= 410 1
+ 94 186
spec 2859 186 2860
+ 109 186
= 1 2926
= 2926 1
+ 94 0
s 2929
+ 109 0
s 2931
= 2932 158
add0 94
law 2934
refl 2930
law 2936
subst 2933 2929 94 2935 2937
addS 94 0
law 2939
subst 2928 2930 448 2938 2940
refl 2924
law 2942
subst 2927 2924 448 2941 2943
subst 2923 2924 2907 2925 2944
refl 449
law 2946
subst 2922 448 2907 2945 2947
subst 2838 2908 2846 2921 2948
subst 2838 2846 2847 2906 2949
subst 2844 158 5 2845 2950
subst 2838 117 17 2843 2951
mp 2792 2836 2952
intro 2953
mp 2835 900 2954
intro 2955
gen 2956
mp 161 2831 2957
intro 2958
dne 2959
mp 2795 900 2960
intro 2961
= 94 95
subst 2213 1 0 900 2346
= 1 2929
+ 17 0
add0 17
law 2967
refl 2966
law 2969
subst 2965 2966 17 2968 2970
subst 2963 0 1 2964 2971
subst 1353 25 5 900 2972
mp 37 900 2973
intro 2974
dne 2975
mp 2795 900 2976
intro 2977
mp 157 2962 2978
intro 2979
dne 2980
mp 2795 900 2981
intro 2982
gen 2983
mp 89 900 2984
intro 2985
dne 2986
intro 2987
intro 2988
gen 2989
gen 2990
mp 181 2829 2991
intro 2992
imp 177 76
= 8 141
imp 2995 76
all 2996
imp 2997 76
imp 2994 2998
all 2999
imp 171 3000
all 3001
imp 84 76
= 8 0
imp 3004 76
all 3005
imp 3006 76
imp 3003 3007
all 3008
ind 171
spec 84 1 900
mp 84 900 3011
intro 3012
dne 3013
intro 3014
gen 3015
mp 3009 3010 3016
= 25 448
imp 3018 76
all 3019
imp 3020 76
= 8 410
imp 3022 76
all 3023
imp 3024 76
spec 148 1 900
spec 147 17 3026
= 110 5
imp 3028 76
all 3029
imp 3030 76
imp 3031 76
= 8 109
imp 3033 76
all 3034
imp 3035 76
imp 3032 3036
spec 3037 1 900
= 411 6
imp 3039 76
all 3040
imp 3041 76
imp 3031 3042
spec 148 17 900
spec 3043 1 3044
mp 103 3045 900
subst 2805 158 5 2845 3046
mp 2795 900 3047
intro 3048
mp 2765 3038 3049
mp 2218 3027 3050
subst 3025 158 5 2845 3051
mp 3021 900 3052
intro 3053
gen 3054
mp 161 2831 3055
intro 3056
dne 3057
mp 2998 900 3058
intro 3059
= 8 448
imp 3061 76
all 3062
imp 3063 76
spec 84 6 900
subst 3064 0 1 2964 3065
mp 2998 900 3066
intro 3067
mp 157 3060 3068
intro 3069
dne 3070
intro 3071
gen 3072
intro 3073
gen 3074
mp 3002 3017 3075
mp 172 2993 3076
intro 3077
= 158 0
imp 3079 76
= 6 158
imp 3081 76
all 3082
imp 3083 76
imp 3080 3084
imp 163 3085
all 3086
= 0 0
imp 3088 76
= 0 158
imp 3090 76
all 3091
imp 3092 76
imp 3089 3093
ind 163
refl 0
law 3096
mp 3088 900 3097
intro 3098
dne 3099
intro 3100
mp 3094 3095 3101
= 158 158
spec 3082 1 900
refl 158
law 3105
mp 3103 3104 3106
intro 3107
intro 3108
intro 3109
gen 3110
mp 3087 3102 3111
mp 164 3078 3112
intro 3113
nz 1
law 3115
+ 5 158
= 3117 2887
+ 1 6
= 3119 2885
= 6 0
imp 3120 3121
+ 1 141
= 3123 13
= 141 5
imp 3124 3125
all 3126
spec 46 158 900
spec 3127 0 3128
spec 3122 5 3129
+ 17 6
= 3131 1
+ 141 5
= 3133 1
= 1 2966
add0 5
law 3136
refl 2887
law 3138
subst 3135 2887 5 3137 3139
subst 3134 5 2887 3140 900
+ 186 13
= 1 3133
+ 186 17
+ 3144 5
= 3145 1
+ 186 18
= 3147 324
= 25 42
spec 15 5 900
spec 3149 1 3150
refl 2915
law 3152
subst 3148 8 13 3151 3153
+ 3144 1
+ 186 25
= 3155 3156
spec 2917 5 2918
spec 3157 1 3158
subst 3146 2915 3142 3154 3159
= 3133 13
= 141 1
spec 3149 186 3150
+ 17 186
= 1 3164
= 3164 1
s 2966
= 3167 158
refl 2888
law 3169
subst 3168 2887 5 3137 3170
addS 5 0
law 3172
subst 3166 2888 6 3171 3173
refl 2882
law 3175
subst 3165 2882 6 3174 3176
subst 3162 2882 2852 3163 3177
refl 7
law 3179
subst 3161 6 2852 3178 3180
subst 3134 2914 3142 3160 3181
subst 3143 7 3142 3182 3180
+ 5 324
+ 17 2852
= 3185 1
+ 17 324
= 3187 3156
+ 94 8
+ 5 95
= 3189 3190
all 3191
spec 34 5 900
spec 3192 186 3193
spec 3188 1 3194
subst 3186 2915 3142 3154 3195
= 3131 25
refl 3117
law 3198
subst 3197 158 324 2901 3199
subst 3132 3184 3142 3196 3200
subst 3132 3142 7 3183 3201
subst 3132 7 2887 3141 3202
mp 3118 3130 3203
mp 3079 3116 3204
mp 76 900 3205
intro 3206
gen 3207
mp 152 900 3208
intro 3209
dne 3210
intro 3211
gen 3212
mp 155 3114 3213
intro 3214
= 449 141
imp 3216 76
all 3217
imp 3218 76
spec 3217 1 900
+ 448 5
= 3221 158
= 1 117
refl 25
law 3224
subst 3223 25 5 900 3225
subst 2214 5 25 3226 2343
= 3221 1
+ 186 42
s 25
s 117
= 1 3231
= 3231 1
+ 42 186
+ 5 94
+ 3235 186
= 3236 1
+ 1 3144
= 3184 2915
spec 34 1 900
spec 33 186 3240
spec 3239 17 3241
+ 1 3164
+ 5 2924
= 3244 8
= 95 2195
spec 15 17 900
spec 3246 186 3247
refl 3243
law 3249
subst 3245 3164 3144 3248 3250
+ 3235 1
= 3252 3190
spec 23 1 900
spec 22 17 3254
spec 3253 186 3255
subst 3237 3243 3238 3251 3256
subst 3237 3238 3229 3242 3257
s 42
= 1 3236
+ 42 0
s 3261
+ 3235 0
s 3263
= 3264 158
add0 42
law 3266
refl 3262
law 3268
subst 3265 3261 42 3267 3269
addS 42 0
law 3271
subst 3237 3262 3259 3270 3272
refl 3234
law 3274
subst 3260 3234 3259 3273 3275
= 3231 158
spec 3246 1 3247
refl 3230
law 3279
subst 3277 25 42 3278 3280
subst 3233 3259 3234 3276 3281
subst 3233 3234 3229 3258 3282
subst 3232 3230 3229 3283 3280
+ 2907 5
= 3285 1
+ 186 117
= 3287 324
refl 3156
law 3289
subst 3288 25 42 3278 3290
= 2908 2855
spec 2917 17 2918
spec 3292 1 3293
subst 3286 3156 3229 3291 3294
= 3221 13
= 448 1
= 1 2924
= 2924 1
= 2930 158
refl 3167
law 3301
subst 3300 2966 17 2968 3302
addS 17 0
law 3304
subst 3299 3167 141 3303 3305
refl 3164
law 3307
subst 3298 3164 141 3306 3308
subst 3297 3164 3144 3248 3309
refl 142
law 3311
subst 3296 141 3144 3310 3312
subst 3228 3155 3229 3295 3313
subst 3228 3229 3230 3284 3314
subst 3222 25 5 3227 3315
mp 143 3220 3316
intro 3317
mp 3219 900 3318
intro 3319
gen 3320
mp 89 900 3321
intro 3322
dne 3323
intro 3324
gen 3325
gen 3326
mp 149 3215 3327
intro 3328
* 288 94
+ 3330 1
= 3331 128
imp 3332 76
all 3333
imp 3334 76
* 247 109
+ 3336 1
= 3337 3330
imp 3338 76
all 3339
imp 3340 76
* 5 94
* 109 1
+ 3342 3343
+ 3330 3344
= 3345 128
spec 3339 3344 900
* 17 109
+ 3348 57
+ 3336 3349
* 1 94
= 3350 3351
+ 288 5
+ 247 17
= 1 3354
refl 3353
law 3356
subst 3355 3353 109 900 3357
subst 1139 109 3353 3358 1141
* 3354 5
+ 3348 3360
+ 3336 3361
* 3354 1
= 3362 3363
= 1 2856
refl 95
law 3366
subst 3365 95 17 900 3367
subst 1146 17 95 3368 1733
= 3362 1
* 1 288
* 94 288
+ 3342 3372
+ 3371 3373
+ 57 3374
* 3353 95
* 3354 2856
= 1 3377
= 3377 1
+ 5 288
* 3380 2195
+ 17 247
+ 5 109
* 3382 3383
= 3384 1
+ 57 3342
+ 3371 3372
+ 3386 3387
+ 1144 3348
* 5 247
* 109 247
+ 3390 3391
+ 3389 3392
= 3393 1
+ 3342 3387
+ 57 3395
+ 3348 3392
+ 1144 3397
+ 1144 1
= 3398 3399
+ 3390 1
+ 3348 3401
+ 3348 1
+ 3390 3403
= 3402 3404
+ 3372 8
+ 3372 1
+ 5 3407
= 3406 3408
all 3409
spec 34 3342 900
spec 3410 3371 3411
spec 3405 3372 3412
refl 3396
law 3414
subst 3400 3395 3374 3413 3415
+ 3389 1
+ 1144 3403
= 3417 3418
+ 1136 5
+ 3420 1
+ 1136 8
= 3421 3422
all 3423
spec 23 57 900
spec 3424 3342 3425
spec 3419 3387 3426
subst 3394 3396 3375 3416 3427
* 5 2195
* 288 2195
+ 3429 3430
* 17 3383
* 247 3383
+ 3432 3433
= 3434 1
+ 3386 3430
+ 3389 3433
= 3437 3417
= 3433 1
* 288 1
+ 3440 3330
* 247 5
+ 3442 3336
= 3443 1
+ 3371 3330
+ 3390 3336
= 3446 3401
* 247 1
* 1 247
= 3448 3449
spec 59 288 900
spec 3450 94 3451
refl 3445
law 3453
subst 3447 3330 3372 3452 3454
+ 1 3336
= 3443 3456
spec 3450 1 3451
refl 3441
law 3459
subst 3457 3440 3371 3458 3460
subst 3444 3445 3387 3455 3461
* 247 8
+ 3442 3448
= 3463 3464
* 350 8
* 350 5
* 350 1
+ 3467 3468
= 3466 3469
all 3470
spec 67 288 900
spec 3471 1 3472
spec 3465 94 3473
subst 3439 3441 3387 3462 3474
refl 3436
law 3476
subst 3438 3430 3387 3475 3477
+ 1 3433
= 3434 3479
= 3432 1
+ 52 3342
+ 62 3348
+ 1 3348
= 3483 3484
* 1 17
= 63 3486
spec 59 5 900
spec 3487 1 3488
refl 3482
law 3490
subst 3485 52 57 3489 3491
* 94 8
* 94 1
+ 130 3494
= 3493 3495
all 3496
spec 67 5 900
spec 3497 1 3498
spec 65 94 3499
subst 3481 3482 3386 3492 3500
refl 3431
law 3502
subst 3480 3429 3386 3501 3503
subst 3435 3436 3388 3478 3504
* 3382 1
+ 63 3448
= 3506 3507
* 117 1
+ 3494 52
= 3509 3510
all 3511
spec 73 5 900
spec 3512 288 3513
spec 3508 2195 3514
subst 3385 3431 3388 3505 3515
subst 3385 3388 3375 3428 3516
* 3380 95
* 3382 2856
= 3519 3506
refl 3518
law 3521
subst 3520 95 2195 2861 3522
* 1 2856
= 3377 3524
+ 247 1
+ 1 247
= 3526 3527
spec 15 288 900
spec 3528 5 3529
refl 3376
law 3531
subst 3525 3353 3380 3530 3532
subst 3379 3518 3381 3523 3533
subst 3379 3381 3375 3517 3534
subst 3378 3376 3375 3535 3532
+ 3371 3342
+ 57 3537
+ 3372 3538
+ 3390 3348
+ 1144 3540
+ 3391 3541
= 3542 1
+ 3372 3537
+ 57 3544
+ 3391 3540
+ 1144 3546
= 3547 3399
= 3546 1
+ 3372 3342
+ 3371 3550
+ 3391 3348
+ 3390 3552
= 3553 3401
+ 3391 1
+ 1 3391
= 3555 3556
spec 15 3372 900
spec 3557 3342 3558
refl 3551
law 3560
subst 3554 3550 3373 3559 3561
+ 3391 3401
+ 3390 3555
= 3563 3564
* 288 350
+ 3566 8
+ 3566 1
+ 5 3568
= 3567 3569
all 3570
spec 34 3372 900
spec 3571 3371 3572
spec 3565 3342 3573
subst 3549 3551 3374 3562 3574
refl 3545
law 3576
subst 3548 3544 3374 3575 3577
+ 3391 3399
+ 1144 3555
= 3579 3580
spec 3571 57 3572
spec 3581 3537 3582
subst 3543 3545 3375 3578 3583
* 3353 1
+ 3342 3585
+ 3372 3586
+ 3391 3361
= 3588 3555
= 3361 1
+ 57 3371
+ 3342 3591
+ 1144 3390
+ 3348 3593
= 3594 1
+ 3342 3371
+ 57 3596
+ 3348 3390
+ 1144 3598
= 3599 3399
= 3403 3484
spec 15 3342 900
spec 3601 3371 3602
refl 3597
law 3604
subst 3600 3596 3537 3603 3605
+ 3348 3399
= 3607 3418
spec 3410 57 3411
spec 3608 3371 3609
subst 3595 3597 3538 3606 3610
= 3361 3403
= 3360 1
* 3380 1
* 3382 5
= 3615 1
+ 52 3440
+ 62 3442
= 3618 1
+ 57 3440
+ 1144 3442
= 3621 3399
refl 3620
law 3623
subst 3622 3440 3371 3458 3624
+ 1 3442
= 3618 3626
refl 3617
law 3628
subst 3627 52 57 3489 3629
subst 3619 3620 3591 3625 3630
spec 3508 1 3514
subst 3616 3617 3591 3631 3632
= 3360 57
refl 3585
law 3635
subst 3634 3353 3380 3530 3636
subst 3613 3614 3591 3633 3637
refl 3586
law 3639
subst 3612 3585 3591 3638 3640
subst 3590 3592 3538 3611 3641
refl 3587
law 3643
subst 3589 3586 3538 3642 3644
+ 1 3361
= 3362 3646
+ 3330 3586
refl 3648
law 3649
subst 3647 3330 3372 3452 3650
subst 3370 3587 3539 3645 3651
subst 3370 3539 3375 3584 3652
subst 3370 3375 3376 3536 3653
subst 3364 95 17 3369 3654
subst 3352 3353 109 3359 3655
mp 3346 3347 3656
intro 3657
mp 3341 900 3658
intro 3659
gen 3660
mp 98 900 3661
intro 3662
dne 3663
mp 3335 900 3664
intro 3665
gen 3666
mp 113 900 3667
intro 3668
dne 3669
intro 3670
intro 3671
gen 3672
gen 3673
gen 3674
gen 3675
mp 140 3329 3676
intro 3677
+ 288 94
+ 3679 1
= 3680 115
imp 3681 76
all 3682
imp 3683 76
+ 247 109
+ 3685 1
= 3686 3679
imp 3687 76
all 3688
imp 3689 76
+ 3679 8
= 3691 115
spec 3688 8 900
+ 3685 18
= 3694 2195
+ 3354 1
= 3694 3696
= 3694 1
+ 94 288
+ 5 3699
+ 1 3700
+ 3353 95
+ 3354 2856
= 1 3703
= 3703 1
+ 3380 2195
+ 3382 3383
= 3707 1
+ 1 3699
+ 5 3709
spec 3192 1 3193
spec 32 3699 3711
+ 288 2195
+ 5 3713
+ 247 3383
+ 17 3715
= 3716 25
= 3715 1
+ 1 3679
+ 5 3685
= 3720 8
spec 3528 94 3529
refl 3719
law 3723
subst 3721 3679 3699 3722 3724
+ 247 8
+ 5 3526
= 3726 3727
+ 350 8
+ 5 356
= 3729 3730
all 3731
spec 34 288 900
spec 3732 1 3733
spec 3728 94 3734
subst 3718 3719 3709 3725 3735
refl 3714
law 3737
subst 3717 3713 3709 3736 3738
+ 3382 1
+ 17 3526
= 3740 3741
+ 117 1
= 3743 3189
all 3744
spec 23 5 900
spec 3745 288 3746
spec 3742 2195 3747
subst 3708 3714 3710 3739 3748
subst 3708 3710 3701 3712 3749
+ 3380 95
+ 3382 2856
= 3752 3740
refl 3751
law 3754
subst 3753 95 2195 2861 3755
+ 1 2856
= 3703 3757
refl 3702
law 3759
subst 3758 3353 3380 3530 3760
subst 3705 3751 3706 3756 3761
subst 3705 3706 3701 3750 3762
subst 3704 3702 3701 3763 3760
+ 3699 13
+ 109 247
+ 5 17
+ 3766 3767
= 3768 1
+ 1 3380
+ 94 3770
+ 5 3382
+ 109 3772
= 3773 1
+ 94 3380
+ 1 3775
+ 109 3382
+ 5 3777
= 3778 8
+ 109 25
+ 17 110
= 3780 3781
spec 2872 5 2873
spec 3782 288 3783
refl 3776
law 3785
subst 3779 3775 3700 3784 3786
+ 109 8
+ 5 110
= 3788 3789
spec 2872 1 2873
spec 3790 3380 3791
subst 3774 3776 3701 3787 3792
+ 288 13
+ 94 3794
+ 247 3767
+ 109 3796
= 3797 110
= 3796 1
+ 1 3353
+ 5 3354
= 3801 8
refl 3800
law 3803
subst 3802 3353 3380 3530 3804
spec 3728 5 3734
subst 3799 3800 3770 3805 3806
refl 3795
law 3808
subst 3798 3794 3770 3807 3809
+ 3766 1
+ 109 3526
= 3811 3812
+ 3353 1
= 3814 2868
all 3815
spec 23 94 900
spec 3816 288 3817
spec 3813 13 3818
subst 3769 3795 3771 3810 3819
subst 3769 3771 3701 3793 3820
+ 3699 8
+ 3766 18
= 3823 3811
refl 3822
law 3825
subst 3824 8 13 3151 3826
+ 1 18
= 3694 3828
refl 3691
law 3830
subst 3829 3679 3699 3722 3831
subst 3698 3822 3765 3827 3832
subst 3698 3765 3701 3821 3833
subst 3698 3701 3702 3764 3834
subst 3697 95 17 3369 3835
subst 3695 3353 109 3359 3836
mp 3692 3693 3837
intro 3838
mp 3690 900 3839
intro 3840
gen 3841
mp 98 900 3842
intro 3843
dne 3844
mp 3684 900 3845
intro 3846
gen 3847
mp 113 900 3848
intro 3849
dne 3850
intro 3851
intro 3852
gen 3853
gen 3854
gen 3855
gen 3856
mp 127 3678 3857
intro 3858
= 110 17
imp 3860 76
all 3861
imp 3862 76
= 2869 94
imp 3864 76
all 3865
imp 3866 76
= 3788 17
spec 3865 8 900
+ 288 18
= 3870 1
= 3870 13
+ 288 17
= 1 3873
refl 2856
law 3875
subst 3874 2856 94 900 3876
subst 1736 94 2856 3877 1867
+ 1 3383
+ 2856 1
+ 3873 5
= 1 3881
= 3881 1
+ 3383 1
+ 17 288
+ 3885 5
= 3886 1
+ 5 2194
spec 32 109 3711
+ 17 3353
= 3890 25
= 2869 2198
spec 15 109 900
spec 3892 1 3893
refl 3789
law 3895
subst 3891 110 2194 3894 3896
+ 3885 1
+ 17 2869
= 3898 3899
spec 3745 109 3746
spec 3900 1 3901
subst 3887 3789 3888 3897 3902
subst 3887 3888 3879 3889 3903
= 3881 13
spec 3892 5 3893
refl 3880
law 3907
subst 3905 2856 3383 3906 3908
subst 3883 3884 3879 3904 3909
subst 3882 3880 3879 3910 3908
+ 109 13
+ 288 3767
= 3913 1
+ 5 3873
= 3915 8
refl 3757
law 3917
subst 3916 2856 3383 3906 3918
all 3728
spec 34 109 900
spec 3920 1 3921
spec 2871 5 3922
subst 3914 3757 3879 3919 3923
= 3870 2869
refl 3788
law 3926
subst 3925 8 13 3151 3927
subst 3871 3912 3879 3924 3928
subst 3871 3879 3880 3911 3929
subst 3872 2856 94 3878 3930
subst 3871 95 17 3369 3931
mp 3868 3869 3932
intro 3933
mp 3867 900 3934
intro 3935
gen 3936
mp 98 900 3937
intro 3938
dne 3939
mp 3863 900 3940
intro 3941
gen 3942
mp 98 900 3943
intro 3944
dne 3945
intro 3946
intro 3947
gen 3948
gen 3949
gen 3950
mp 108 3859 3951
intro 3952
= 2887 1
spec 88 0 900
= 2966 1
subst 3956 5 1 900 3137
mp 3954 3955 3957
intro 3958
intro 3959
gen 3960
gen 3961
mp 93 3953 3962
intro 3963
spec 82 1 900
spec 3 1 900
mp 3 3965 3966
intro 3967
gen 3968
mp 85 3964 3969
intro 3970
= 2885 1
spec 77 0 900
mp 3972 3973 2891
intro 3974
gen 3975
mp 80 3971 3976
intro 3977
+ 94 17
* 3979 5
= 3980 1
* 1 18
* 5 3979
= 3983 1
+ 3486 57
+ 3342 1144
= 3986 1
+ 63 57
+ 130 1144
+ 130 1
= 3989 3990
spec 59 1 900
spec 58 5 3992
refl 3988
law 3994
subst 3991 57 52 3993 3995
+ 1 1144
= 3986 3997
spec 58 17 3992
refl 3985
law 4000
subst 3998 3486 63 3999 4001
subst 3987 3988 70 3996 4002
* 5 95
+ 3342 52
= 4004 4005
spec 67 1 900
spec 66 17 4007
spec 4006 5 4008
subst 3984 3985 70 4003 4009
* 3979 1
* 1 3979
= 4011 4012
spec 59 18 900
spec 4013 1 4014
subst 3981 3982 70 4010 4015
gen 4016
gen 4017
gen 4018
mp 74 3978 4019
intro 4020
* 17 3117
* 17 158
+ 62 4023
= 4022 4024
imp 65 4025
all 4026
* 5 2885
* 5 0
+ 52 4029
= 4028 4030
ind 65
* 17 2887
= 4033 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 4037 4038
* 17 0
= 1 4040
mul0 5
law 4042
refl 4029
law 4044
subst 4041 4029 0 4043 4045
refl 4036
law 4047
subst 4039 0 4029 4046 4048
= 1 4037
add0 52
law 4051
subst 4050 4036 52 4052 4048
subst 4035 4036 4030 4049 4053
= 4033 63
refl 4028
law 4056
subst 4055 2885 1 2891 4057
subst 4034 52 4030 4054 4058
mp 4031 4032 4059
* 94 3131
= 4061 1
* 17 9
s 18
* 94 4064
= 4065 1
+ 61 17
* 94 18
+ 4068 94
= 4069 1
+ 64 17
+ 333 130
+ 4072 94
= 4073 1
+ 63 17
+ 62 4075
+ 130 94
+ 333 4077
= 4078 334
* 94 6
= 1 4080
mulS 17 1
law 4082
refl 4023
law 4084
subst 4081 4023 4075 4083 4085
refl 4076
law 4087
subst 4079 4075 4023 4086 4088
+ 4072 1
+ 333 3990
= 4090 4091
* 109 94
+ 4093 5
+ 4094 1
+ 4093 8
= 4095 4096
all 4097
spec 23 62 900
spec 4098 63 4099
spec 4092 17 4100
subst 4074 4076 4024 4089 4101
= 4069 2195
refl 4067
law 4104
subst 4103 61 64 900 4105
subst 4070 4071 4024 4102 4106
mulS 17 8
law 4108
subst 4066 4067 4024 4107 4109
= 4061 3494
addS 5 1
law 4112
refl 4022
law 4114
subst 4111 3117 9 4113 4115
subst 4062 4063 4024 4110 4116
intro 4117
gen 4118
mp 4027 4060 4119
gen 4120
gen 4121
mp 68 4021 4122
intro 4123
* 5 158
* 158 5
= 4125 4126
imp 58 4127
all 4128
* 1 0
= 4130 48
ind 58
= 4029 1
* 0 5
= 1 4134
spec 49 1 900
refl 48
law 4137
subst 4135 48 0 4136 4138
mul0 1
law 4140
subst 4133 0 48 4139 4141
mp 4131 4132 4142
* 17 6
= 4144 1
+ 52 5
+ 62 17
= 4147 1
+ 57 5
* 6 17
= 1 4150
spec 55 1 900
spec 54 5 4152
refl 4126
law 4154
subst 4151 4126 4149 4153 4155
= 4147 42
refl 4146
law 4158
subst 4157 52 57 900 4159
subst 4148 4149 4126 4156 4160
mulS 5 1
law 4162
subst 4145 4146 4126 4161 4163
intro 4164
gen 4165
mp 4129 4143 4166
gen 4167
mp 60 4124 4168
intro 4169
* 6 158
+ 4125 158
= 4171 4172
imp 54 4173
all 4174
* 158 0
+ 4130 0
= 4176 4177
ind 54
* 6 0
= 4180 1
= 0 1
+ 4029 0
= 1 4183
add0 4130
law 4185
refl 4177
law 4187
subst 4184 4177 4130 4186 4188
= 1 4029
refl 4130
law 4191
subst 4190 4130 0 4141 4192
subst 4182 4130 4177 4189 4193
mul0 158
law 4195
subst 4181 0 4177 4194 4196
mp 4178 4179 4197
* 141 6
= 4199 1
+ 51 6
+ 224 141
= 4202 1
+ 53 6
+ 62 5
+ 4205 141
= 4206 1
+ 53 5
s 4208
+ 4205 17
s 4210
= 4211 1
+ 4146 1
s 4213
+ 4147 5
s 4215
= 4216 1
+ 4146 158
+ 4147 6
= 4219 3119
= 1 4144
refl 4125
law 4222
subst 4221 4125 4146 4163 4223
refl 4218
law 4225
subst 4220 4146 4125 4224 4226
= 1 4219
addS 4146 1
law 4229
subst 4228 4218 4214 4230 4226
subst 4217 4218 4172 4227 4231
= 4211 158
+ 4205 1
+ 4038 5
= 4234 4235
+ 333 5
+ 4237 1
+ 334 5
= 4238 4239
all 4240
spec 29 52 900
spec 4241 1 4242
spec 4236 5 4243
refl 4209
law 4245
subst 4233 4208 4213 4244 4246
subst 4212 4214 4172 4232 4247
addS 53 5
law 4249
subst 4207 4209 4172 4248 4250
= 4202 3123
refl 4201
law 4253
subst 4252 51 53 900 4254
subst 4203 4204 4172 4251 4255
mulS 6 1
law 4257
subst 4200 4201 4172 4256 4258
intro 4259
gen 4260
mp 4175 4198 4261
gen 4262
mp 56 4170 4263
intro 4264
* 0 158
= 4266 0
imp 49 4267
all 4268
* 0 0
= 4270 0
ind 49
mul0 0
law 4273
mp 4271 4272 4274
* 0 6
= 4276 1
+ 48 0
+ 4134 0
= 4279 1
add0 48
law 4281
subst 4280 48 0 900 4282
mulS 0 1
law 4284
subst 4277 4278 0 4283 4285
intro 4286
gen 4287
mp 4269 4275 4288
mp 50 4265 4289
intro 4290
= 95 25
imp 4292 901
= 110 8
= 109 5
imp 4294 4295
all 4296
spec 40 17 900
spec 4297 5 4298
spec 4293 1 4299
= 117 1
= 3235 1
spec 14 5 2880
subst 4302 13 8 4303 900
subst 4301 42 8 4304 3278
mp 36 4300 4305
intro 4306
gen 4307
gen 4308
gen 4309
mp 47 4291 4310
intro 4311
+ 17 158
= 4313 3117
imp 4314 37
imp 38 4315
all 4316
= 2887 2885
imp 4318 86
ind 38
subst 3956 2885 1 2891 900
subst 2021 2887 1 4321 3140
intro 4322
mp 4319 4320 4323
= 3230 9
inj 25 8
law 4326
+ 94 6
= 4328 1
subst 4329 3117 9 4113 900
= 1 4328
addS 17 1
law 4332
refl 4313
law 4334
subst 4331 4313 3230 4333 4335
subst 3233 4313 9 4330 4336
mp 4325 4327 4337
mp 36 900 4338
intro 4339
intro 4340
gen 4341
mp 4317 4324 4342
gen 4343
gen 4344
mp 41 4312 4345
intro 4346
+ 94 18
= 4348 1
+ 3979 5
= 4350 1
+ 3767 1
+ 17 94
+ 4353 1
+ 17 95
= 4354 4355
spec 3745 17 3746
spec 4356 1 4357
= 4350 13
spec 3246 5 3247
refl 19
law 4361
subst 4359 18 3767 4360 4362
subst 4351 4352 31 4358 4363
= 1 4350
+ 3979 1
+ 94 25
= 4366 4367
= 3880 3788
all 4369
spec 23 17 900
spec 4370 5 4371
spec 4368 1 4372
subst 4365 19 20 4373 4362
subst 4349 19 31 4364 4374
gen 4375
gen 4376
gen 4377
mp 35 4347 4378
intro 4379
+ 17 13
+ 117 17
= 1 4382
spec 4370 1 4371
spec 3744 5 4384
refl 26
law 4386
subst 4383 26 4381 4385 4387
= 4348 95
refl 20
law 4390
subst 4389 8 13 3151 4391
subst 4349 4381 26 4388 4392
subst 4351 20 26 4393 4373
gen 4394
gen 4395
gen 4396
mp 30 4380 4397
intro 4398
+ 18 158
+ 17 3117
= 4400 4401
imp 21 4402
all 4403
+ 8 0
+ 5 2885
= 4405 4406
ind 21
+ 18 0
= 4409 1
= 18 25
= 1 2887
refl 2885
law 4413
subst 4412 2885 1 2891 4414
refl 8
law 4416
subst 4411 1 2885 4415 4417
add0 8
law 4419
subst 4410 8 4406 4418 4420
mp 4407 4408 4421
+ 3979 6
= 4423 1
s 19
s 4350
= 4426 1
s 20
s 4348
= 4429 1
+ 17 9
+ 94 4064
= 4432 95
= 1 3131
subst 4434 3117 9 4113 3199
refl 4431
law 4436
subst 4433 9 3117 4435 4437
= 1 4432
addS 17 8
law 4440
subst 4439 4431 4428 4441 4437
subst 4430 4431 4401 4438 4442
= 4426 158
refl 4425
law 4445
subst 4444 19 20 900 4446
subst 4427 4428 4401 4443 4447
addS 18 1
law 4449
subst 4424 4425 4401 4448 4450
intro 4451
gen 4452
mp 4404 4422 4453
gen 4454
gen 4455
mp 24 4399 4456
intro 4457
+ 158 5
= 3117 4459
imp 14 4460
all 4461
= 2885 2
ind 14
+ 0 5
= 1 4465
refl 2
law 4467
subst 4466 2 1 3966 4468
subst 3954 1 2 4469 2891
mp 4463 4464 4470
= 4064 1
s 13
+ 6 17
= 1 4474
spec 11 1 900
spec 10 5 4476
refl 4459
law 4478
subst 4475 4459 4473 4477 4479
= 4064 158
refl 9
law 4482
subst 4481 8 13 900 4483
subst 4472 4473 4459 4480 4484
subst 3132 9 4459 4485 4113
intro 4486
gen 4487
mp 4462 4471 4488
gen 4489
mp 16 4458 4490
intro 4491
+ 6 158
s 3117
= 4493 4494
imp 10 4495
all 4496
+ 158 0
= 4498 2886
ind 10
+ 6 0
= 4501 1
subst 3081 1 2885 4415 3106
add0 158
law 4504
subst 4502 158 2886 4503 4505
mp 4499 4500 4506
+ 141 6
= 4508 1
s 7
s 3133
= 4511 1
s 9
s 4064
= 4514 158
refl 4513
law 4516
subst 4515 9 3117 4435 4517
= 4511 158
refl 4510
law 4520
subst 4519 7 9 900 4521
subst 4512 4513 4494 4518 4522
addS 6 1
law 4524
subst 4509 4510 4494 4523 4525
intro 4526
gen 4527
mp 4497 4507 4528
gen 4529
mp 12 4492 4530
intro 4531
+ 0 158
= 4533 158
imp 3 4534
all 4535
+ 0 0
= 4537 0
ind 3
add0 0
law 4540
mp 4538 4539 4541
+ 0 6
= 4543 1
s 2
s 4465
= 4546 158
refl 4545
law 4548
subst 4547 2 1 900 4549
addS 0 1
law 4551
subst 4544 4545 158 4550 4552
intro 4553
gen 4554
mp 4536 4542 4555
mp 4 4532 4556"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n5 = 0) → (n6 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n5) → False)) → False) → ((((n5 * n6) + n8) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n0)) + n8) = n1) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = (Nat.succ n0)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = (Nat.succ n0)) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n0)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n5 = 0) → (n6 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n5) → False)) → False) → ((((n5 * n6) + n8) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n0)) + n8) = n1) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = (Nat.succ n0)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = (Nat.succ n0)) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n0)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n3)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n9 = 0) → (n10 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n9) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n9) → False)) → False) → ((((n9 * n10) + n12) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n2)) + n12) = n3) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n3 + n12) = (Nat.succ n2)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n3 + n12) = (Nat.succ n2)) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ n2)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n3) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n3) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n3) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n7 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n7 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ n3)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n9 = 0) → (n10 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n9) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n9) → False)) → False) → ((((n9 * n10) + n12) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n2)) + n12) = n3) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n3 + n12) = (Nat.succ n2)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n3 + n12) = (Nat.succ n2)) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ n2)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n3) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n3) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n3) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n7 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n5 = (n7 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n4)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n5)))))))) ∧ ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n5)) ∧ (((n5 * n6) + n8) = n4))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ n0)) + n8) = n1)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = (Nat.succ n0))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = (Nat.succ n0)) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n0))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) ∧ (n2 = (n6 * n7)))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n4)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n5)))))))) ∧ ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n5)) ∧ (((n5 * n6) + n8) = n4))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ n0)) + n8) = n1)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = (Nat.succ n0))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = (Nat.succ n0)) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n0))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) ∧ (n3 = (n6 * n7)))))))))) → (n2 = n3))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n6)))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n8)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n3))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n13))) + n9)))))))) ∧ ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n9)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n9)) ∧ (((n9 * n10) + n12) = n8))))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ n2)) + n12) = n3)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n3 + n12) = (Nat.succ n2))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n3 + n12) = (Nat.succ n2)) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ n2))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n3)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n3) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n3) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n7 = (n10 * n11)))))))))) ∧ (n4 = (n7 * n6)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n6)))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n8)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ n3))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n13))) + n9)))))))) ∧ ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n9)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n9)) ∧ (((n9 * n10) + n12) = n8))))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ n2)) + n12) = n3)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n3 + n12) = (Nat.succ n2))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n3 + n12) = (Nat.succ n2)) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ n2))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n3)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n3) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n3) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n7 = (n10 * n11)))))))))) ∧ (n5 = (n7 * n6)))))) → (n4 = n5)))))))))) :=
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
