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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n8
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n4
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n5
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
s 71
= 12 72
imp 73 6
all 74
imp 75 6
* 11 0
s 77
= 32 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 30
= 33 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 33 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 76 111
all 112
all 113
s 40
+ 115 2
s 4
s 117
* 118 30
s 119
= 116 120
imp 121 6
all 122
imp 123 6
* 2 120
+ 125 40
= 10 126
imp 127 6
all 128
imp 129 6
imp 130 6
imp 124 131
imp 132 6
imp 133 6
imp 114 134
imp 135 6
imp 136 6
imp 70 137
imp 138 6
imp 139 6
all 140
imp 141 6
imp 142 6
all 143
imp 144 6
+ 53 2
= 146 57
imp 147 6
all 148
imp 149 6
+ 62 51
= 10 151
imp 152 6
all 153
imp 154 6
imp 155 6
imp 150 156
imp 157 6
s 33
+ 159 2
* 117 30
s 161
= 160 162
imp 163 6
all 164
imp 165 6
* 2 162
+ 167 33
= 10 168
imp 169 6
all 170
imp 171 6
imp 172 6
imp 166 173
imp 174 6
v n9
= 32 176
imp 177 6
all 178
imp 179 6
= 12 35
imp 181 6
all 182
imp 183 6
+ 41 10
= 40 185
imp 186 6
all 187
imp 188 6
imp 189 6
imp 184 190
imp 191 6
v n16
* 115 193
s 194
= 12 195
imp 196 6
all 197
imp 198 6
v n17
* 2 195
+ 201 10
= 200 202
imp 203 6
all 204
imp 205 6
imp 206 6
imp 199 207
imp 208 6
v n21
= 12 210
imp 211 6
all 212
imp 213 6
imp 214 111
all 215
all 216
s 13
+ 218 2
v n19
s 220
* 221 30
s 222
= 219 223
imp 224 6
all 225
imp 226 6
* 2 223
+ 228 13
= 10 229
imp 230 6
all 231
imp 232 6
imp 233 6
imp 227 234
imp 235 6
imp 236 6
imp 217 237
imp 238 6
imp 239 6
imp 70 240
imp 241 6
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
v n13
s 249
= 12 250
imp 251 6
all 252
imp 253 6
imp 254 111
all 255
all 256
v n11
s 258
s 259
* 260 30
s 261
= 116 262
imp 263 6
all 264
imp 265 6
* 2 262
+ 267 40
= 10 268
imp 269 6
all 270
imp 271 6
imp 272 6
imp 266 273
imp 274 6
imp 275 6
imp 257 276
imp 277 6
imp 278 6
imp 70 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
= 10 51
= 30 51
imp 288 289
= 146 0
imp 291 6
all 292
imp 293 6
= 32 33
imp 295 6
all 296
imp 297 6
* 0 10
+ 299 2
= 300 33
imp 301 6
imp 298 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 294 307
imp 308 6
imp 290 309
imp 310 6
s 200
s 312
+ 313 2
= 314 176
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 176 2
= 321 312
imp 322 6
all 323
imp 324 6
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 12 332
imp 333 6
all 334
imp 335 6
imp 336 111
all 337
all 338
v n23
s 340
s 341
* 342 30
s 343
= 116 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 40
= 10 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
imp 357 6
imp 339 358
imp 359 6
imp 360 6
imp 70 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 12 200
imp 370 6
all 371
imp 372 6
imp 373 111
all 374
all 375
v n15
s 377
* 378 30
s 379
= 160 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 33
= 10 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 70 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
= 12 4
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 218 30
s 413
= 3 414
imp 415 6
all 416
imp 417 6
* 2 414
+ 419 0
= 10 420
imp 421 6
all 422
imp 423 6
imp 424 6
imp 418 425
imp 426 6
imp 427 6
imp 412 428
imp 429 6
imp 430 6
imp 70 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
* 50 33
= 440 10
imp 441 6
imp 439 442
imp 443 6
imp 444 6
imp 405 445
imp 446 6
imp 447 6
imp 369 448
imp 449 6
imp 450 6
imp 330 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 325 465
imp 466 6
imp 320 467
imp 468 6
= 33 50
imp 470 6
imp 469 471
imp 472 6
imp 473 6
imp 311 474
imp 475 6
imp 476 6
imp 287 477
imp 478 6
imp 479 6
imp 248 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 2 30
= 10 495
imp 496 6
imp 494 497
imp 498 6
imp 499 6
imp 209 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
+ 10 30
s 509
+ 510 2
s 1
* 512 33
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 40 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 192 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 180 539
all 540
imp 541 6
imp 175 542
imp 543 6
imp 544 6
imp 158 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 162
imp 554 6
all 555
imp 556 6
+ 167 0
= 10 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 557 563
imp 564 6
v n14
* 115 566
s 567
= 12 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 10
= 377 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
imp 581 500
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 528
imp 590 6
imp 591 6
imp 192 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 180 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 158 606
imp 607 6
imp 608 6
all 609
imp 610 6
imp 611 6
all 612
imp 613 6
+ 33 30
+ 10 2
+ 0 616
= 615 617
imp 618 6
imp 614 619
imp 620 6
imp 621 6
imp 553 622
imp 623 6
imp 624 6
imp 145 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
imp 633 6
all 634
imp 635 6
imp 636 6
imp 52 637
imp 638 6
imp 49 639
imp 29 640
imp 9 641
all 642
all 643
all 644
imp 645 6
all 646
imp 647 6
imp 648 6
all 649
imp 650 6
imp 651 6
all 652
imp 653 6
imp 654 6
all 655
imp 656 6
all 657
= 3 72
imp 659 6
all 660
imp 661 6
imp 662 641
all 663
all 664
all 665
s 20
* 667 0
s 668
= 219 669
imp 670 6
all 671
imp 672 6
* 2 669
+ 674 13
= 33 675
imp 676 6
all 677
imp 678 6
imp 679 6
imp 673 680
imp 681 6
* 667 30
s 683
= 116 684
imp 685 6
all 686
imp 687 6
* 2 684
+ 689 40
= 10 690
imp 691 6
all 692
imp 693 6
imp 694 6
imp 688 695
imp 696 6
imp 697 6
imp 682 698
imp 699 6
imp 700 6
imp 666 701
imp 702 6
imp 703 6
all 704
imp 705 6
imp 706 6
all 707
imp 708 6
imp 709 6
all 710
imp 711 6
imp 712 6
all 713
imp 714 6
imp 715 6
all 716
imp 717 6
imp 718 6
all 719
imp 720 6
all 721
imp 658 722"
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
v n3
s 114
+ 115 1
v n8
= 116 117
imp 118 77
all 119
imp 120 77
v n6
* 115 122
s 123
= 87 124
imp 125 77
all 126
imp 127 77
v n7
* 1 124
+ 130 17
= 129 131
imp 132 77
all 133
imp 134 77
imp 135 77
imp 128 136
imp 137 77
v n4
* 115 139
s 140
= 7 141
imp 142 77
all 143
imp 144 77
v n5
* 1 141
+ 147 5
= 146 148
imp 149 77
all 150
imp 151 77
imp 152 77
imp 145 153
imp 154 77
= 47 0
s 39
+ 157 1
* 39 5
s 159
= 158 160
imp 161 77
all 162
imp 163 77
* 1 160
+ 165 39
= 17 166
imp 167 77
all 168
imp 169 77
imp 170 77
imp 164 171
imp 172 77
v n10
s 174
= 87 175
imp 176 77
all 177
imp 178 77
* 86 114
s 180
= 7 181
imp 182 77
all 183
imp 184 77
* 1 181
+ 186 5
= 139 187
imp 188 77
all 189
imp 190 77
imp 191 77
imp 185 192
imp 193 77
* 86 5
s 195
+ 196 1
s 86
* 198 114
s 199
= 197 200
imp 201 77
all 202
imp 203 77
* 1 200
+ 205 195
= 139 206
imp 207 77
all 208
imp 209 77
imp 210 77
imp 204 211
imp 212 77
imp 194 213
imp 179 214
all 215
all 216
s 146
+ 218 1
s 117
s 220
* 221 5
s 222
= 219 223
imp 224 77
all 225
imp 226 77
* 1 223
+ 228 146
= 17 229
imp 230 77
all 231
imp 232 77
imp 233 77
imp 227 234
imp 235 77
imp 236 77
imp 217 237
imp 238 77
imp 239 77
imp 173 240
imp 241 77
imp 242 77
all 243
imp 244 77
imp 245 77
all 246
imp 247 77
+ 39 1
= 249 160
imp 250 77
all 251
imp 252 77
+ 165 0
= 17 254
imp 255 77
all 256
imp 257 77
imp 258 77
imp 253 259
imp 260 77
s 139
+ 262 1
* 220 5
s 264
= 263 265
imp 266 77
all 267
imp 268 77
* 1 265
+ 270 139
= 17 271
imp 272 77
all 273
imp 274 77
imp 275 77
imp 269 276
imp 277 77
v n9
= 7 279
imp 280 77
all 281
imp 282 77
= 87 141
imp 284 77
all 285
imp 286 77
+ 147 17
= 146 288
imp 289 77
all 290
imp 291 77
imp 292 77
imp 287 293
imp 294 77
v n16
* 218 296
s 297
= 87 298
imp 299 77
all 300
imp 301 77
v n17
* 1 298
+ 304 17
= 303 305
imp 306 77
all 307
imp 308 77
imp 309 77
imp 302 310
imp 311 77
v n21
= 87 313
imp 314 77
all 315
imp 316 77
imp 317 214
all 318
all 319
s 122
+ 321 1
v n19
s 323
* 324 5
s 325
= 322 326
imp 327 77
all 328
imp 329 77
* 1 326
+ 331 122
= 17 332
imp 333 77
all 334
imp 335 77
imp 336 77
imp 330 337
imp 338 77
imp 339 77
imp 320 340
imp 341 77
imp 342 77
imp 173 343
imp 344 77
imp 345 77
all 346
imp 347 77
imp 348 77
all 349
imp 350 77
v n13
s 352
= 87 353
imp 354 77
all 355
imp 356 77
imp 357 214
all 358
all 359
v n11
s 361
s 362
* 363 5
s 364
= 219 365
imp 366 77
all 367
imp 368 77
* 1 365
+ 370 146
= 17 371
imp 372 77
all 373
imp 374 77
imp 375 77
imp 369 376
imp 377 77
imp 378 77
imp 360 379
imp 380 77
imp 381 77
imp 173 382
imp 383 77
imp 384 77
all 385
imp 386 77
imp 387 77
all 388
imp 389 77
= 17 0
= 5 0
imp 391 392
= 249 114
imp 394 77
all 395
imp 396 77
= 7 139
imp 398 77
all 399
imp 400 77
* 114 17
+ 402 1
= 403 139
imp 404 77
imp 401 405
imp 406 77
imp 407 77
all 408
imp 409 77
imp 397 410
imp 411 77
imp 393 412
imp 413 77
s 303
s 415
+ 416 1
= 417 279
imp 418 77
all 419
imp 420 77
imp 421 95
+ 279 1
= 423 415
imp 424 77
all 425
imp 426 77
v n12
+ 428 114
v n20
s 430
= 429 431
v n25
s 433
= 87 434
imp 435 77
all 436
imp 437 77
imp 438 214
all 439
all 440
v n23
s 442
s 443
* 444 5
s 445
= 219 446
imp 447 77
all 448
imp 449 77
* 1 446
+ 451 146
= 17 452
imp 453 77
all 454
imp 455 77
imp 456 77
imp 450 457
imp 458 77
imp 459 77
imp 441 460
imp 461 77
imp 462 77
imp 173 463
imp 464 77
imp 465 77
all 466
imp 467 77
imp 468 77
all 469
imp 470 77
= 87 303
imp 472 77
all 473
imp 474 77
imp 475 214
all 476
all 477
v n15
s 479
* 480 5
s 481
= 263 482
imp 483 77
all 484
imp 485 77
* 1 482
+ 487 139
= 17 488
imp 489 77
all 490
imp 491 77
imp 492 77
imp 486 493
imp 494 77
imp 495 77
imp 478 496
imp 497 77
imp 498 77
imp 173 499
imp 500 77
imp 501 77
all 502
imp 503 77
imp 504 77
all 505
imp 506 77
= 87 117
imp 508 77
all 509
imp 510 77
imp 511 214
all 512
all 513
* 321 5
s 515
= 116 516
imp 517 77
all 518
imp 519 77
* 1 516
+ 521 114
= 17 522
imp 523 77
all 524
imp 525 77
imp 526 77
imp 520 527
imp 528 77
imp 529 77
imp 514 530
imp 531 77
imp 532 77
imp 173 533
imp 534 77
imp 535 77
all 536
imp 537 77
imp 538 77
all 539
imp 540 77
* 47 139
= 542 17
imp 543 77
imp 541 544
imp 545 77
imp 546 77
imp 507 547
imp 548 77
imp 549 77
imp 471 550
imp 551 77
imp 552 77
imp 432 553
imp 554 77
imp 555 77
all 556
imp 557 77
imp 558 77
all 559
imp 560 77
imp 561 77
all 562
imp 563 77
imp 564 77
all 565
imp 566 77
imp 427 567
imp 568 77
imp 422 569
imp 570 77
= 139 47
imp 572 77
imp 571 573
imp 574 77
imp 575 77
imp 414 576
imp 577 77
imp 578 77
imp 390 579
imp 580 77
imp 581 77
imp 351 582
imp 583 77
imp 584 77
all 585
imp 586 77
imp 587 77
all 588
imp 589 77
imp 590 77
all 591
imp 592 77
imp 593 77
all 594
imp 595 77
= 17 52
imp 597 77
imp 596 598
imp 599 77
imp 600 77
imp 312 601
imp 602 77
imp 603 77
all 604
imp 605 77
imp 606 77
all 607
imp 608 77
s 18
+ 610 1
s 115
* 612 139
s 613
= 611 614
imp 615 77
all 616
imp 617 77
* 1 614
+ 619 18
= 146 620
imp 621 77
all 622
imp 623 77
imp 624 77
imp 618 625
imp 626 77
imp 627 77
imp 609 628
imp 629 77
imp 630 77
imp 295 631
imp 632 77
imp 633 77
all 634
imp 635 77
imp 636 77
all 637
imp 638 77
imp 283 639
all 640
imp 641 77
imp 278 642
imp 643 77
imp 644 77
imp 261 645
imp 646 77
imp 647 77
all 648
imp 649 77
imp 650 77
all 651
imp 652 77
= 116 265
imp 654 77
all 655
imp 656 77
+ 270 114
= 17 658
imp 659 77
all 660
imp 661 77
imp 662 77
imp 657 663
imp 664 77
v n14
* 218 666
s 667
= 87 668
imp 669 77
all 670
imp 671 77
* 1 668
+ 673 17
= 479 674
imp 675 77
all 676
imp 677 77
imp 678 77
imp 672 679
imp 680 77
imp 681 601
imp 682 77
imp 683 77
all 684
imp 685 77
imp 686 77
all 687
imp 688 77
imp 689 628
imp 690 77
imp 691 77
imp 295 692
imp 693 77
imp 694 77
all 695
imp 696 77
imp 697 77
all 698
imp 699 77
imp 283 700
all 701
imp 702 77
imp 665 703
imp 704 77
imp 705 77
imp 261 706
imp 707 77
imp 708 77
all 709
imp 710 77
imp 711 77
all 712
imp 713 77
+ 139 5
+ 114 25
= 715 716
imp 717 77
imp 714 718
imp 719 77
imp 720 77
imp 653 721
imp 722 77
imp 723 77
imp 248 724
imp 725 77
imp 726 77
all 727
imp 728 77
imp 729 77
all 730
imp 731 77
imp 732 77
all 733
imp 734 77
imp 735 77
imp 156 736
imp 737 77
imp 155 738
imp 138 739
imp 121 740
all 741
all 742
all 743
imp 744 77
all 745
imp 746 77
imp 747 77
all 748
imp 749 77
imp 750 77
all 751
imp 752 77
imp 753 77
all 754
imp 755 77
all 756
imp 757 757
= 249 6
imp 759 77
all 760
imp 761 77
all 762
= 7 115
imp 764 77
all 765
imp 766 77
* 115 1
+ 768 5
= 769 17
imp 770 77
all 771
imp 772 77
imp 773 77
imp 767 774
imp 775 77
imp 776 77
all 777
imp 778 77
all 779
all 780
* 181 1
+ 782 5
= 783 139
imp 784 77
all 785
imp 786 77
imp 787 77
imp 185 788
imp 789 77
imp 790 194
all 791
all 792
all 793
all 794
imp 194 77
all 796
imp 797 77
all 798
all 799
all 800
= 116 220
imp 802 77
all 803
imp 804 77
imp 805 740
all 806
all 807
all 808
imp 809 77
all 810
imp 811 77
imp 812 77
all 813
imp 814 77
imp 815 77
all 816
imp 817 77
imp 818 77
all 819
hyp
mp 757 821 821
spec 756 97 822
= 116 362
imp 824 77
all 825
imp 826 77
imp 827 740
all 828
all 829
all 830
* 220 114
s 832
= 322 833
imp 834 77
all 835
imp 836 77
* 1 833
+ 838 122
= 139 839
imp 840 77
all 841
imp 842 77
imp 843 77
imp 837 844
imp 845 77
= 219 265
imp 847 77
all 848
imp 849 77
+ 270 146
= 17 851
imp 852 77
all 853
imp 854 77
imp 855 77
imp 850 856
imp 857 77
imp 858 77
imp 846 859
imp 860 77
imp 861 77
imp 831 862
imp 863 77
imp 864 77
all 865
imp 866 77
imp 867 77
all 868
imp 869 77
imp 870 77
all 871
imp 872 77
imp 873 77
all 874
imp 875 77
imp 876 77
all 877
imp 878 77
imp 879 77
all 880
imp 881 77
s 428
= 116 883
imp 884 77
all 885
imp 886 77
imp 887 740
all 888
all 889
all 890
s 279
* 892 114
s 893
= 322 894
imp 895 77
all 896
imp 897 77
* 1 894
+ 899 122
= 139 900
imp 901 77
all 902
imp 903 77
imp 904 77
imp 898 905
imp 906 77
* 892 5
s 908
= 219 909
imp 910 77
all 911
imp 912 77
* 1 909
+ 914 146
= 17 915
imp 916 77
all 917
imp 918 77
imp 919 77
imp 913 920
imp 921 77
imp 922 77
imp 907 923
imp 924 77
imp 925 77
imp 891 926
imp 927 77
imp 928 77
all 929
imp 930 77
imp 931 77
all 932
imp 933 77
imp 934 77
all 935
imp 936 77
imp 937 77
all 938
imp 939 77
imp 940 77
all 941
imp 942 77
imp 943 77
all 944
imp 945 77
= 116 353
imp 947 77
all 948
imp 949 77
imp 950 740
all 951
all 952
all 953
* 175 114
s 955
= 322 956
imp 957 77
all 958
imp 959 77
* 1 956
+ 961 122
= 139 962
imp 963 77
all 964
imp 965 77
imp 966 77
imp 960 967
imp 968 77
* 175 5
s 970
= 219 971
imp 972 77
all 973
imp 974 77
* 1 971
+ 976 146
= 17 977
imp 978 77
all 979
imp 980 77
imp 981 77
imp 975 982
imp 983 77
imp 984 77
imp 969 985
imp 986 77
imp 987 77
imp 954 988
imp 989 77
imp 990 77
all 991
imp 992 77
imp 993 77
all 994
imp 995 77
imp 996 77
all 997
imp 998 77
imp 999 77
all 1000
imp 1001 77
imp 1002 77
all 1003
imp 1004 77
imp 1005 77
all 1006
imp 1007 77
s 666
= 116 1009
imp 1010 77
all 1011
imp 1012 77
imp 1013 740
all 1014
all 1015
all 1016
* 362 114
s 1018
= 322 1019
imp 1020 77
all 1021
imp 1022 77
* 1 1019
+ 1024 122
= 139 1025
imp 1026 77
all 1027
imp 1028 77
imp 1029 77
imp 1023 1030
imp 1031 77
* 362 5
s 1033
= 219 1034
imp 1035 77
all 1036
imp 1037 77
* 1 1034
+ 1039 146
= 17 1040
imp 1041 77
all 1042
imp 1043 77
imp 1044 77
imp 1038 1045
imp 1046 77
imp 1047 77
imp 1032 1048
imp 1049 77
imp 1050 77
imp 1017 1051
imp 1052 77
imp 1053 77
all 1054
imp 1055 77
imp 1056 77
all 1057
imp 1058 77
imp 1059 77
all 1060
imp 1061 77
imp 1062 77
all 1063
imp 1064 77
imp 1065 77
all 1066
imp 1067 77
imp 1068 77
all 1069
imp 1070 77
* 321 139
s 1072
= 7 1073
imp 1074 77
all 1075
imp 1076 77
* 1 1073
+ 1078 5
= 146 1079
imp 1080 77
all 1081
imp 1082 77
imp 1083 77
imp 1077 1084
imp 1085 77
imp 1086 77
all 1087
* 86 146
s 1089
= 7 1090
imp 1091 77
all 1092
imp 1093 77
* 1 1090
+ 1095 5
= 122 1096
imp 1097 77
all 1098
imp 1099 77
imp 1100 77
imp 1094 1101
imp 1102 77
imp 1103 77
all 1104
imp 1105 77
= 129 187
imp 1107 77
all 1108
imp 1109 77
imp 1110 77
imp 185 1111
imp 1112 77
imp 1113 77
all 1114
imp 1115 77
all 1116
spec 800 114 821
spec 1117 17 1118
spec 1106 139 1119
= 116 480
imp 1121 77
all 1122
imp 1123 77
imp 1124 740
all 1125
all 1126
all 1127
* 883 114
s 1129
= 322 1130
imp 1131 77
all 1132
imp 1133 77
* 1 1130
+ 1135 122
= 139 1136
imp 1137 77
all 1138
imp 1139 77
imp 1140 77
imp 1134 1141
imp 1142 77
* 883 5
s 1144
= 219 1145
imp 1146 77
all 1147
imp 1148 77
* 1 1145
+ 1150 146
= 17 1151
imp 1152 77
all 1153
imp 1154 77
imp 1155 77
imp 1149 1156
imp 1157 77
imp 1158 77
imp 1143 1159
imp 1160 77
imp 1161 77
imp 1128 1162
imp 1163 77
imp 1164 77
all 1165
imp 1166 77
imp 1167 77
all 1168
imp 1169 77
imp 1170 77
all 1171
imp 1172 77
imp 1173 77
all 1174
imp 1175 77
imp 1176 77
all 1177
imp 1178 77
imp 1179 77
all 1180
imp 1181 77
s 129
* 1183 114
s 1184
= 7 1185
imp 1186 77
all 1187
imp 1188 77
* 1 1185
+ 1190 5
= 139 1191
imp 1192 77
all 1193
imp 1194 77
imp 1195 77
imp 1189 1196
imp 1197 77
imp 1198 77
all 1199
* 86 139
s 1201
= 7 1202
imp 1203 77
all 1204
imp 1205 77
* 1 1202
+ 1207 5
= 146 1208
imp 1209 77
all 1210
imp 1211 77
imp 1212 77
imp 1206 1213
imp 1214 77
imp 1215 77
all 1216
imp 1217 77
= 122 187
imp 1219 77
all 1220
imp 1221 77
imp 1222 77
imp 185 1223
imp 1224 77
imp 1225 77
all 1226
imp 1227 77
all 1228
spec 800 17 821
spec 1229 5 1230
spec 1218 146 1231
s 296
= 116 1233
imp 1234 77
all 1235
imp 1236 77
imp 1237 740
all 1238
all 1239
all 1240
* 353 114
s 1242
= 322 1243
imp 1244 77
all 1245
imp 1246 77
* 1 1243
+ 1248 122
= 139 1249
imp 1250 77
all 1251
imp 1252 77
imp 1253 77
imp 1247 1254
imp 1255 77
* 353 5
s 1257
= 219 1258
imp 1259 77
all 1260
imp 1261 77
* 1 1258
+ 1263 146
= 17 1264
imp 1265 77
all 1266
imp 1267 77
imp 1268 77
imp 1262 1269
imp 1270 77
imp 1271 77
imp 1256 1272
imp 1273 77
imp 1274 77
imp 1241 1275
imp 1276 77
imp 1277 77
all 1278
imp 1279 77
imp 1280 77
all 1281
imp 1282 77
imp 1283 77
all 1284
imp 1285 77
imp 1286 77
all 1287
imp 1288 77
imp 1289 77
all 1290
imp 1291 77
imp 1292 77
all 1293
imp 1294 77
+ 1183 1
= 1296 1130
imp 1297 77
all 1298
imp 1299 77
+ 1135 129
= 139 1301
imp 1302 77
all 1303
imp 1304 77
imp 1305 77
imp 1300 1306
imp 1307 77
imp 1308 1159
imp 1309 77
imp 1310 77
imp 1128 1311
imp 1312 77
imp 1313 77
all 1314
imp 1315 77
imp 1316 77
all 1317
imp 1318 77
imp 1319 77
all 1320
imp 1321 77
imp 1322 77
all 1323
imp 1324 77
imp 1325 77
all 1326
imp 1327 77
spec 1293 5 821
spec 1326 1 821
= 428 131
imp 1331 77
all 1332
imp 1333 77
imp 1334 77
imp 128 1335
imp 1336 77
v n22
= 1338 305
imp 1339 77
all 1340
imp 1341 77
imp 1342 77
imp 302 1343
imp 1344 77
imp 1345 601
imp 1346 77
imp 1347 77
all 1348
imp 1349 77
imp 1350 77
all 1351
imp 1352 77
imp 1353 628
imp 1354 77
imp 1355 77
imp 295 1356
imp 1357 77
imp 1358 77
all 1359
imp 1360 77
imp 1361 77
all 1362
imp 1363 77
imp 283 1364
all 1365
imp 1366 77
imp 278 1367
imp 1368 77
imp 1369 77
imp 261 1370
imp 1371 77
imp 1372 77
all 1373
imp 1374 77
imp 1375 77
all 1376
imp 1377 77
imp 1378 721
imp 1379 77
imp 1380 77
imp 248 1381
imp 1382 77
imp 1383 77
all 1384
imp 1385 77
imp 1386 77
all 1387
imp 1388 77
imp 1389 77
all 1390
imp 1391 77
imp 1392 77
imp 156 1393
imp 1394 77
imp 155 1395
imp 1337 1396
imp 950 1397
all 1398
all 1399
all 1400
= 219 956
imp 1402 77
all 1403
imp 1404 77
+ 961 146
= 279 1406
imp 1407 77
all 1408
imp 1409 77
imp 1410 77
imp 1405 1411
imp 1412 77
= 263 971
imp 1414 77
all 1415
imp 1416 77
+ 976 139
= 17 1418
imp 1419 77
all 1420
imp 1421 77
imp 1422 77
imp 1417 1423
imp 1424 77
imp 1425 77
imp 1413 1426
imp 1427 77
imp 1428 77
imp 1401 1429
imp 1430 77
imp 1431 77
all 1432
imp 1433 77
imp 1434 77
all 1435
imp 1436 77
imp 1437 77
all 1438
imp 1439 77
spec 1063 146 821
* 115 174
s 1442
= 87 1443
imp 1444 77
all 1445
imp 1446 77
* 1 1443
+ 1448 17
= 361 1449
imp 1450 77
all 1451
imp 1452 77
imp 1453 77
imp 1447 1454
imp 1455 77
* 218 430
s 1457
= 87 1458
imp 1459 77
all 1460
imp 1461 77
* 1 1458
+ 1463 17
= 313 1464
imp 1465 77
all 1466
imp 1467 77
imp 1468 77
imp 1462 1469
imp 1470 77
imp 1471 601
imp 1472 77
imp 1473 77
all 1474
imp 1475 77
imp 1476 77
all 1477
imp 1478 77
imp 1479 628
imp 1480 77
imp 1481 77
imp 295 1482
imp 1483 77
imp 1484 77
all 1485
imp 1486 77
imp 1487 77
all 1488
imp 1489 77
imp 283 1490
all 1491
imp 1492 77
imp 278 1493
imp 1494 77
imp 1495 77
imp 261 1496
imp 1497 77
imp 1498 77
all 1499
imp 1500 77
imp 1501 77
all 1502
imp 1503 77
imp 1504 721
imp 1505 77
imp 1506 77
imp 248 1507
imp 1508 77
imp 1509 77
all 1510
imp 1511 77
imp 1512 77
all 1513
imp 1514 77
imp 1515 77
all 1516
imp 1517 77
imp 1518 77
imp 156 1519
imp 1520 77
imp 155 1521
imp 1456 1522
imp 887 1523
all 1524
all 1525
all 1526
* 892 129
s 1528
= 263 1529
imp 1530 77
all 1531
imp 1532 77
* 1 1529
+ 1534 139
= 117 1535
imp 1536 77
all 1537
imp 1538 77
imp 1539 77
imp 1533 1540
imp 1541 77
= 116 909
imp 1543 77
all 1544
imp 1545 77
+ 914 114
= 17 1547
imp 1548 77
all 1549
imp 1550 77
imp 1551 77
imp 1546 1552
imp 1553 77
imp 1554 77
imp 1542 1555
imp 1556 77
imp 1557 77
imp 1527 1558
imp 1559 77
imp 1560 77
all 1561
imp 1562 77
imp 1563 77
all 1564
imp 1565 77
spec 1438 139 821
* 115 279
s 1568
= 87 1569
imp 1570 77
all 1571
imp 1572 77
* 1 1569
+ 1574 17
= 174 1575
imp 1576 77
all 1577
imp 1578 77
imp 1579 77
imp 1573 1580
imp 1581 77
= 117 148
imp 1583 77
all 1584
imp 1585 77
imp 1586 77
imp 145 1587
imp 1588 77
* 218 323
s 1590
= 87 1591
imp 1592 77
all 1593
imp 1594 77
* 1 1591
+ 1596 17
= 430 1597
imp 1598 77
all 1599
imp 1600 77
imp 1601 77
imp 1595 1602
imp 1603 77
imp 1604 601
imp 1605 77
imp 1606 77
all 1607
imp 1608 77
imp 1609 77
all 1610
imp 1611 77
imp 1612 628
imp 1613 77
imp 1614 77
imp 295 1615
imp 1616 77
imp 1617 77
all 1618
imp 1619 77
imp 1620 77
all 1621
imp 1622 77
imp 283 1623
all 1624
imp 1625 77
imp 278 1626
imp 1627 77
imp 1628 77
imp 261 1629
imp 1630 77
imp 1631 77
all 1632
imp 1633 77
imp 1634 77
all 1635
imp 1636 77
v n18
= 1638 674
imp 1639 77
all 1640
imp 1641 77
imp 1642 77
imp 672 1643
imp 1644 77
imp 1645 601
imp 1646 77
imp 1647 77
all 1648
imp 1649 77
imp 1650 77
all 1651
imp 1652 77
imp 1653 628
imp 1654 77
imp 1655 77
imp 295 1656
imp 1657 77
imp 1658 77
all 1659
imp 1660 77
imp 1661 77
all 1662
imp 1663 77
imp 283 1664
all 1665
imp 1666 77
imp 665 1667
imp 1668 77
imp 1669 77
imp 261 1670
imp 1671 77
imp 1672 77
all 1673
imp 1674 77
imp 1675 77
all 1676
imp 1677 77
imp 1678 718
imp 1679 77
imp 1680 77
imp 1637 1681
imp 1682 77
imp 1683 77
imp 248 1684
imp 1685 77
imp 1686 77
all 1687
imp 1688 77
imp 1689 77
all 1690
imp 1691 77
imp 1692 77
all 1693
imp 1694 77
imp 1695 77
imp 156 1696
imp 1697 77
imp 1589 1698
imp 1582 1699
imp 827 1700
all 1701
all 1702
all 1703
* 220 122
s 1705
= 116 1706
imp 1707 77
all 1708
imp 1709 77
* 1 1706
+ 1711 114
= 129 1712
imp 1713 77
all 1714
imp 1715 77
imp 1716 77
imp 1710 1717
imp 1718 77
= 87 265
imp 1720 77
all 1721
imp 1722 77
+ 270 17
= 146 1724
imp 1725 77
all 1726
imp 1727 77
imp 1728 77
imp 1723 1729
imp 1730 77
imp 1731 77
imp 1719 1732
imp 1733 77
imp 1734 77
imp 1704 1735
imp 1736 77
imp 1737 77
all 1738
imp 1739 77
spec 1564 114 821
= 116 175
imp 1742 77
all 1743
imp 1744 77
* 115 117
s 1746
= 87 1747
imp 1748 77
all 1749
imp 1750 77
* 1 1747
+ 1752 17
= 279 1753
imp 1754 77
all 1755
imp 1756 77
imp 1757 77
imp 1751 1758
imp 1759 77
= 7 124
imp 1761 77
all 1762
imp 1763 77
+ 130 5
= 129 1765
imp 1766 77
all 1767
imp 1768 77
imp 1769 77
imp 1764 1770
imp 1771 77
* 218 1638
s 1773
= 87 1774
imp 1775 77
all 1776
imp 1777 77
* 1 1774
+ 1779 17
= 323 1780
imp 1781 77
all 1782
imp 1783 77
imp 1784 77
imp 1778 1785
imp 1786 77
imp 1787 601
imp 1788 77
imp 1789 77
all 1790
imp 1791 77
imp 1792 77
all 1793
imp 1794 77
imp 1795 628
imp 1796 77
imp 1797 77
imp 295 1798
imp 1799 77
imp 1800 77
all 1801
imp 1802 77
imp 1803 77
all 1804
imp 1805 77
imp 283 1806
all 1807
imp 1808 77
imp 278 1809
imp 1810 77
imp 1811 77
imp 261 1812
imp 1813 77
imp 1814 77
all 1815
imp 1816 77
imp 1817 77
all 1818
imp 1819 77
imp 665 642
imp 1821 77
imp 1822 77
imp 261 1823
imp 1824 77
imp 1825 77
all 1826
imp 1827 77
imp 1828 77
all 1829
imp 1830 77
imp 1831 718
imp 1832 77
imp 1833 77
imp 1820 1834
imp 1835 77
imp 1836 77
imp 248 1837
imp 1838 77
imp 1839 77
all 1840
imp 1841 77
imp 1842 77
all 1843
imp 1844 77
imp 1845 77
all 1846
imp 1847 77
imp 1848 77
imp 156 1849
imp 1850 77
imp 1772 1851
imp 1760 1852
imp 1745 1853
all 1854
all 1855
all 1856
* 1183 146
s 1858
= 87 1859
imp 1860 77
all 1861
imp 1862 77
* 1 1859
+ 1864 17
= 122 1865
imp 1866 77
all 1867
imp 1868 77
imp 1869 77
imp 1863 1870
imp 1871 77
imp 1872 1199
imp 1873 77
imp 1874 77
imp 1857 1875
imp 1876 77
spec 1738 17 821
mp 1857 821 821
mp 1872 821 821
mp 1198 1880 821
intro 1881
mp 1874 1879 1882
intro 1883
mp 1877 1878 1884
intro 1885
mp 1740 1741 1886
intro 1887
mp 1566 1567 1888
intro 1889
mp 1440 1441 1890
intro 1891
mp 1065 1330 1892
intro 1893
mp 1328 1329 1894
intro 1895
mp 1295 821 1896
intro 1897
gen 1898
mp 1200 1232 1899
intro 1900
dne 1901
mp 1182 821 1902
intro 1903
gen 1904
mp 1088 1120 1905
intro 1906
dne 1907
mp 1071 821 1908
intro 1909
gen 1910
mp 811 821 1911
intro 1912
dne 1913
mp 1008 821 1914
intro 1915
gen 1916
mp 814 821 1917
intro 1918
dne 1919
mp 946 821 1920
intro 1921
gen 1922
mp 817 821 1923
intro 1924
dne 1925
mp 882 821 1926
intro 1927
gen 1928
mp 820 823 1929
intro 1930
dne 1931
gen 1932
intro 1933
intro 1934
imp 790 77
all 1936
* 141 1
+ 1938 5
= 1939 17
imp 1940 77
all 1941
imp 1942 77
imp 1943 77
imp 145 1944
imp 1945 77
imp 1946 77
all 1947
imp 1948 77
* 97 5
spec 780 1950 821
spec 1949 17 1951
imp 155 77
all 1953
imp 1954 77
spec 1953 1 821
= 1939 146
imp 1957 77
all 1958
imp 1959 77
imp 1960 77
imp 145 1961
imp 1962 77
imp 1963 155
* 1090 1
+ 1965 5
= 1966 122
imp 1967 77
all 1968
imp 1969 77
imp 1970 77
imp 1094 1971
imp 1972 77
imp 1973 1103
all 1974
= 783 129
imp 1976 77
all 1977
imp 1978 77
imp 1979 77
imp 185 1980
imp 1981 77
imp 1982 1113
all 1983
all 1984
spec 794 114 821
spec 1985 17 1986
spec 1975 5 1987
spec 1964 1 1988
mp 790 1989 821
mp 194 1956 1990
intro 1991
mp 1955 821 1992
intro 1993
gen 1994
mp 1937 1952 1995
intro 1996
dne 1997
gen 1998
gen 1999
gen 2000
mp 801 1935 2001
intro 2002
mp 185 821 821
intro 2004
intro 2005
mp 789 821 2006
intro 2007
dne 2008
mp 185 821 2009
mp 787 821 821
intro 2011
intro 2012
mp 789 821 2013
intro 2014
dne 2015
spec 290 1 821
= 146 1
* 141 5
+ 2019 17
+ 1 17
= 2020 2021
= 1938 147
spec 54 181 821
spec 2023 1 2024
refl 783
law 2026
subst 2022 782 186 2025 2027
= 1 2020
subst 2029 783 139 821 2027
subst 2018 783 187 2028 2030
mp 188 2017 2031
intro 2032
mp 292 821 2033
intro 2034
gen 2035
mp 786 2016 2036
intro 2037
dne 2038
mp 191 2010 2039
intro 2040
intro 2041
gen 2042
gen 2043
gen 2044
gen 2045
mp 795 2003 2046
intro 2047
= 769 86
imp 2049 77
all 2050
imp 2051 77
imp 2052 77
imp 767 2053
imp 2054 77
imp 2055 77
all 2056
imp 2057 77
imp 779 2058
all 2059
= 7 86
imp 2061 77
all 2062
imp 2063 77
* 86 1
+ 2065 5
= 2066 0
imp 2067 77
all 2068
imp 2069 77
imp 2070 77
imp 2064 2071
imp 2072 77
imp 2073 77
all 2074
imp 2075 77
ind 779
+ 46 0
= 2078 0
imp 2079 77
all 2080
imp 2081 77
imp 2082 77
imp 762 2083
imp 2084 77
spec 2074 0 821
spec 762 1 821
mp 762 821 2087
* 97 0
+ 2089 0
= 2090 0
spec 2080 0 821
* 6 0
+ 2093 0
= 2094 1
mul0 97
law 2096
add0 2089
law 2098
subst 2095 2089 0 2097 2099
mp 2091 2092 2100
intro 2101
mp 2082 2088 2102
intro 2103
mp 2085 2086 2104
intro 2105
mp 2076 2077 2106
= 7 262
imp 2108 77
all 2109
imp 2110 77
* 262 1
+ 2112 5
= 2113 115
imp 2114 77
all 2115
imp 2116 77
imp 2117 77
imp 2111 2118
imp 2119 77
imp 2120 77
all 2121
imp 2122 77
mp 773 821 821
intro 2124
intro 2125
mp 775 821 2126
intro 2127
dne 2128
= 7 218
imp 2130 77
all 2131
imp 2132 77
* 218 1
+ 2134 5
= 2135 262
imp 2136 77
all 2137
imp 2138 77
imp 2139 77
imp 2133 2140
imp 2141 77
imp 2142 77
all 2143
imp 2144 77
= 6 115
imp 2146 77
+ 198 1
= 2148 262
imp 2149 77
all 2150
imp 2151 77
+ 2112 86
= 2153 115
imp 2154 77
all 2155
imp 2156 77
imp 2157 77
imp 2152 2158
imp 2159 77
spec 2143 6 821
= 87 262
imp 2162 77
all 2163
imp 2164 77
= 116 5
imp 2166 77
all 2167
imp 2168 77
= 86 1
imp 2170 77
+ 612 1
= 2172 5
imp 2173 77
all 2174
imp 2175 77
imp 2171 2176
imp 2169 2177
spec 112 6 821
spec 2178 115 2179
mp 2165 2180 821
mp 2147 2181 821
mp 2152 821 2182
+ 768 6
= 2184 86
spec 2155 1 821
* 262 5
+ 2187 86
= 2188 1
s 769
+ 2187 17
s 2191
= 2192 97
refl 2190
law 2194
subst 2193 769 17 821 2195
addS 768 5
law 2197
subst 2189 2190 86 2196 2198
mp 2185 2186 2199
intro 2200
mp 2157 2183 2201
intro 2202
mp 2160 2161 2203
intro 2204
mp 2145 821 2205
intro 2206
= 249 262
imp 2208 77
all 2209
imp 2210 77
+ 2112 0
= 2212 115
imp 2213 77
all 2214
imp 2215 77
imp 2216 77
imp 2211 2217
imp 2218 77
spec 2143 0 821
spec 762 114 821
mp 2211 821 2221
* 115 97
+ 2223 0
= 2224 86
spec 2214 97 821
* 262 6
+ 2227 0
= 2228 1
+ 768 115
+ 2187 262
= 2231 1
+ 52 1
+ 52 86
= 2233 2234
= 1 262
= 1 86
refl 6
law 2238
subst 2237 6 115 821 2239
refl 115
law 2241
subst 2236 115 6 2240 2242
+ 46 6
refl 2244
law 2245
subst 2235 6 115 2243 2246
subst 2232 2184 86 2199 2247
mulS 115 1
law 2249
add0 2223
law 2251
subst 2229 2223 2230 2250 2252
subst 2229 2230 86 2248 2253
mp 2225 2226 2254
intro 2255
mp 2216 2222 2256
intro 2257
mp 2219 2220 2258
intro 2259
mp 2145 821 2260
intro 2261
mp 2147 2207 2262
intro 2263
dne 2264
mp 2145 821 2265
intro 2266
gen 2267
mp 772 2129 2268
intro 2269
dne 2270
intro 2271
mp 767 821 821
intro 2273
intro 2274
mp 775 821 2275
intro 2276
dne 2277
mp 767 2272 2278
mp 2123 821 2279
intro 2280
gen 2281
mp 778 821 2282
intro 2283
dne 2284
intro 2285
gen 2286
mp 2060 2107 2287
gen 2288
mp 781 2048 2289
intro 2290
imp 80 762
spec 93 0 821
spec 2292 1 2293
spec 80 1 821
mp 80 2294 2295
gen 2296
mp 763 2291 2297
intro 2298
intro 821
mp 758 2299 2300
intro 2301
= 116 17
imp 2303 77
all 2304
imp 2305 77
spec 102 1 821
mp 96 2307 821
= 263 114
imp 2309 77
all 2310
imp 2311 77
spec 2310 1 821
+ 262 5
= 2314 1
+ 114 5
= 1 114
+ 139 17
= 1 2318
refl 2316
law 2320
subst 2319 2316 17 821 2321
refl 17
law 2323
subst 2317 17 2316 2322 2324
+ 139 1
= 2314 2326
= 1 17
refl 5
law 2329
subst 2328 5 97 821 2330
+ 1 114
+ 39 2332
+ 114 97
+ 139 6
= 1 2335
= 2335 1
+ 114 249
+ 39 5
+ 139 2339
= 2340 1
+ 114 1
+ 39 2342
+ 39 715
= 2344 249
+ 1 139
= 2326 2346
spec 15 114 821
spec 2347 1 2348
refl 2343
law 2350
subst 2345 2342 2332 2349 2351
+ 139 249
+ 39 2326
= 2353 2354
+ 146 8
+ 146 1
+ 5 2357
= 2356 2358
all 2359
spec 34 114 821
spec 2360 39 2361
spec 2355 1 2362
subst 2341 2343 2333 2352 2363
= 2335 2326
= 6 1
+ 1 39
spec 15 1 821
spec 14 39 2368
+ 5 39
= 1 2370
= 2370 1
+ 1 0
s 2373
+ 5 0
s 2375
= 2376 97
add0 1
law 2378
refl 2374
law 2380
subst 2377 2373 1 2379 2381
addS 1 0
law 2383
subst 2372 2374 97 2382 2384
refl 2367
law 2386
subst 2371 2367 97 2385 2387
subst 2366 2367 249 2369 2388
refl 2334
law 2390
subst 2365 97 249 2389 2391
subst 2337 2338 2333 2364 2392
subst 2336 2334 2333 2393 2391
+ 39 114
+ 2395 1
+ 39 139
+ 2397 5
= 2398 1
+ 2397 1
= 2400 2354
+ 2339 1
+ 39 8
= 2402 2403
all 2404
spec 23 39 821
spec 2405 114 2406
spec 2401 1 2407
subst 2399 2343 2333 2352 2408
= 2314 13
= 262 1
+ 114 39
spec 2347 39 2348
+ 139 39
= 1 2414
= 2414 1
+ 114 0
s 2417
+ 139 0
s 2419
= 2420 97
add0 114
law 2422
refl 2418
law 2424
subst 2421 2417 114 2423 2425
addS 114 0
law 2427
subst 2416 2418 115 2426 2428
refl 2412
law 2430
subst 2415 2412 115 2429 2431
subst 2411 2412 2395 2413 2432
refl 116
law 2434
subst 2410 115 2395 2433 2435
subst 2315 2396 2333 2409 2436
subst 2315 2333 2334 2394 2437
subst 2327 97 5 2331 2438
subst 2315 2316 17 2325 2439
mp 2303 2313 2440
intro 2441
mp 2312 821 2442
intro 2443
gen 2444
mp 100 2308 2445
intro 2446
dne 2447
mp 2306 821 2448
intro 2449
= 17 5
= 114 1
= 114 2342
= 1 5
refl 1
law 2455
subst 2454 1 0 821 2456
= 1 2417
+ 17 0
add0 17
law 2460
refl 2459
law 2462
subst 2458 2459 17 2461 2463
subst 2453 0 1 2457 2464
subst 2452 25 5 821 2465
mp 2451 821 2466
intro 2467
dne 2468
mp 2306 821 2469
intro 2470
mp 96 2450 2471
intro 2472
dne 2473
mp 2306 821 2474
intro 2475
gen 2476
mp 84 821 2477
intro 2478
dne 2479
intro 2480
intro 2481
gen 2482
gen 2483
mp 113 2302 2484
intro 2485
= 97 0
imp 2487 77
= 6 97
imp 2489 77
all 2490
imp 2491 77
imp 2488 2492
imp 102 2493
all 2494
= 0 0
imp 2496 77
= 0 97
imp 2498 77
all 2499
imp 2500 77
imp 2497 2501
ind 102
refl 0
law 2504
mp 2496 821 2505
intro 2506
dne 2507
intro 2508
mp 2502 2503 2509
= 97 97
spec 2490 1 821
refl 97
law 2513
mp 2511 2512 2514
intro 2515
intro 2516
intro 2517
gen 2518
mp 2495 2510 2519
mp 103 2486 2520
intro 2521
= 116 86
imp 2523 77
all 2524
imp 2525 77
spec 2524 1 821
+ 115 5
= 2528 97
= 1 2316
refl 25
law 2531
subst 2530 25 5 821 2532
subst 2328 5 25 2533 2330
= 2528 1
+ 39 2021
s 25
s 2316
= 1 2538
= 2538 1
+ 2021 39
+ 5 114
+ 2542 39
= 2543 1
+ 39 17
+ 1 2545
+ 5 249
= 2547 2403
spec 34 1 821
spec 33 39 2549
spec 2548 17 2550
+ 17 39
+ 1 2552
+ 5 2412
= 2554 8
= 2342 2332
spec 15 17 821
spec 2556 39 2557
refl 2553
law 2559
subst 2555 2552 2545 2558 2560
+ 2542 1
+ 5 2342
= 2562 2563
spec 23 1 821
spec 22 17 2565
spec 2564 39 2566
subst 2544 2553 2546 2561 2567
subst 2544 2546 2536 2551 2568
s 2021
= 1 2543
+ 2021 0
s 2572
+ 2542 0
s 2574
= 2575 97
add0 2021
law 2577
refl 2573
law 2579
subst 2576 2572 2021 2578 2580
addS 2021 0
law 2582
subst 2544 2573 2570 2581 2583
refl 2541
law 2585
subst 2571 2541 2570 2584 2586
= 2538 97
spec 2556 1 2557
refl 2537
law 2590
subst 2588 25 2021 2589 2591
subst 2540 2570 2541 2587 2592
subst 2540 2541 2536 2569 2593
subst 2539 2537 2536 2594 2591
+ 2545 1
+ 2395 5
= 2597 1
+ 39 25
+ 39 2316
= 2600 249
refl 2599
law 2602
subst 2601 25 2021 2589 2603
= 2396 2343
spec 2405 17 2406
spec 2605 1 2606
subst 2598 2599 2536 2604 2607
= 2528 13
= 115 1
= 1 2412
= 2412 1
s 2459
= 2418 97
refl 2613
law 2615
subst 2614 2459 17 2461 2616
addS 17 0
law 2618
subst 2612 2613 86 2617 2619
refl 2552
law 2621
subst 2611 2552 86 2620 2622
subst 2610 2552 2545 2558 2623
refl 87
law 2625
subst 2609 86 2545 2624 2626
subst 2535 2596 2536 2608 2627
subst 2535 2536 2537 2595 2628
subst 2529 25 5 2534 2629
mp 88 2527 2630
intro 2631
mp 2526 821 2632
intro 2633
gen 2634
mp 84 821 2635
intro 2636
dne 2637
intro 2638
gen 2639
gen 2640
mp 94 2522 2641
intro 2642
spec 78 1 821
spec 3 1 821
mp 3 2644 2645
intro 2646
gen 2647
mp 81 2643 2648
intro 2649
* 57 97
* 5 97
* 17 2652
= 2651 2653
imp 72 2654
all 2655
* 47 0
* 1 0
* 5 2658
= 2657 2659
ind 72
* 57 0
= 2662 1
= 0 1
* 5 0
* 17 0
= 2666 58
= 1 2665
mul0 1
law 2669
refl 2658
law 2671
subst 2668 2658 0 2670 2672
refl 2665
law 2674
subst 2667 0 2658 2673 2675
= 1 2666
mul0 5
law 2678
subst 2677 2665 0 2679 2675
subst 2664 2665 2659 2676 2680
mul0 47
law 2682
subst 2663 0 2659 2681 2683
mp 2660 2661 2684
* 402 6
= 2686 1
+ 70 57
* 402 5
+ 2689 402
= 2690 1
+ 71 57
* 114 57
+ 2693 402
= 2694 1
+ 47 5
* 17 2696
+ 57 17
* 114 2698
* 114 1
= 2699 2700
* 17 6
= 1 2702
mulS 5 1
law 2704
refl 2652
law 2706
subst 2703 2652 2696 2705 2707
refl 2697
law 2709
subst 2701 2696 2652 2708 2710
= 1 2699
+ 57 1
* 114 2713
+ 2693 2700
= 2714 2715
* 139 8
* 139 5
* 139 1
+ 2718 2719
= 2717 2720
all 2721
spec 62 17 821
spec 2722 47 2723
spec 2716 5 2724
subst 2712 2697 2692 2725 2710
subst 2695 2697 2653 2711 2726
+ 1 402
= 2690 2728
refl 2688
law 2730
subst 2729 70 71 821 2731
subst 2691 2692 2653 2727 2732
mulS 57 1
law 2734
subst 2687 2688 2653 2733 2735
intro 2736
gen 2737
mp 2656 2685 2738
gen 2739
gen 2740
mp 75 2650 2741
intro 2742
+ 114 17
* 2744 5
= 2745 1
* 1 18
* 5 2744
= 2748 1
* 1 17
+ 2750 52
* 5 114
* 5 17
+ 2752 2753
= 2754 1
+ 58 52
* 114 5
+ 2757 2753
+ 2757 1
= 2758 2759
spec 54 1 821
spec 53 5 2761
refl 2756
law 2763
subst 2760 52 47 2762 2764
+ 1 2753
= 2754 2766
spec 53 17 2761
refl 2751
law 2769
subst 2767 2750 58 2768 2770
subst 2755 2756 65 2765 2771
* 5 2342
+ 2752 47
= 2773 2774
spec 62 1 821
spec 61 17 2776
spec 2775 5 2777
subst 2749 2751 65 2772 2778
* 2744 1
* 1 2744
= 2780 2781
spec 54 18 821
spec 2782 1 2783
subst 2746 2747 65 2779 2784
gen 2785
gen 2786
gen 2787
mp 69 2743 2788
intro 2789
+ 5 97
* 17 2791
* 17 97
+ 57 2793
= 2792 2794
imp 60 2795
all 2796
* 5 2373
+ 47 2665
= 2798 2799
ind 60
* 17 2375
= 2802 1
= 57 1
+ 47 0
+ 57 0
= 2806 2713
refl 2805
law 2808
subst 2807 0 2665 2680 2809
= 1 2806
add0 47
law 2812
subst 2811 2805 47 2813 2809
subst 2804 2805 2799 2810 2814
= 2802 58
refl 2798
law 2817
subst 2816 2373 1 2379 2818
subst 2803 47 2799 2815 2819
mp 2800 2801 2820
+ 17 6
* 114 2822
= 2823 1
* 17 9
* 114 610
= 2826 1
+ 56 17
* 114 18
+ 2829 114
= 2830 1
+ 59 17
+ 402 2757
+ 2833 114
= 2834 1
+ 58 17
+ 57 2836
+ 2757 114
+ 402 2838
= 2839 403
* 114 6
= 1 2841
mulS 17 1
law 2843
refl 2793
law 2845
subst 2842 2793 2836 2844 2846
refl 2837
law 2848
subst 2840 2836 2793 2847 2849
+ 2833 1
+ 402 2759
= 2851 2852
* 139 114
+ 2854 5
+ 2855 1
+ 2854 8
= 2856 2857
all 2858
spec 23 57 821
spec 2859 58 2860
spec 2853 17 2861
subst 2835 2837 2794 2850 2862
= 2830 2332
refl 2828
law 2865
subst 2864 56 59 821 2866
subst 2831 2832 2794 2863 2867
mulS 17 8
law 2869
subst 2827 2828 2794 2868 2870
= 2823 2700
addS 5 1
law 2873
refl 2792
law 2875
subst 2872 2791 9 2874 2876
subst 2824 2825 2794 2871 2877
intro 2878
gen 2879
mp 2797 2821 2880
gen 2881
gen 2882
mp 63 2790 2883
intro 2884
= 2652 1950
imp 53 2886
all 2887
= 2658 36
ind 53
= 2665 1
* 0 5
= 1 2892
spec 37 1 821
refl 36
law 2895
subst 2893 36 0 2894 2896
subst 2891 0 36 2897 2670
mp 2889 2890 2898
= 2702 1
= 2698 1
+ 52 5
* 6 17
= 1 2903
spec 50 1 821
spec 49 5 2905
refl 1950
law 2907
subst 2904 1950 2902 2906 2908
= 2698 2021
refl 2696
law 2911
subst 2910 47 52 821 2912
subst 2901 2902 1950 2909 2913
subst 2900 2696 1950 2914 2705
intro 2915
gen 2916
mp 2888 2899 2917
gen 2918
mp 55 2885 2919
intro 2920
* 6 97
+ 2652 97
= 2922 2923
imp 49 2924
all 2925
+ 2658 0
= 2089 2927
ind 49
= 2093 1
+ 2665 0
= 1 2931
add0 2658
law 2933
refl 2927
law 2935
subst 2932 2927 2658 2934 2936
subst 2664 2658 2927 2937 2673
subst 2930 0 2927 2938 2097
mp 2928 2929 2939
* 86 6
= 2941 1
+ 195 86
= 2943 1
+ 48 6
+ 57 5
+ 2946 86
= 2947 1
+ 48 5
s 2949
+ 2946 17
s 2951
= 2952 1
+ 2696 1
s 2954
+ 2698 5
s 2956
= 2957 1
+ 2696 97
+ 2698 6
+ 1 6
= 2960 2961
refl 2959
law 2963
subst 2962 2696 2652 2708 2964
= 1 2960
addS 2696 1
law 2967
subst 2966 2959 2955 2968 2964
subst 2958 2959 2923 2965 2969
= 2952 97
+ 2946 1
+ 2713 5
= 2972 2973
+ 402 5
+ 2975 1
+ 403 5
= 2976 2977
all 2978
spec 29 47 821
spec 2979 1 2980
spec 2974 5 2981
refl 2950
law 2983
subst 2971 2949 2954 2982 2984
subst 2953 2955 2923 2970 2985
addS 48 5
law 2987
subst 2948 2950 2923 2986 2988
+ 1 86
= 2943 2990
subst 2991 46 48 821 2246
subst 2944 2945 2923 2989 2992
mulS 6 1
law 2994
subst 2942 2244 2923 2993 2995
intro 2996
gen 2997
mp 2926 2940 2998
gen 2999
mp 51 2921 3000
intro 3001
* 39 97
= 3003 97
imp 44 3004
all 3005
* 39 0
= 3007 0
ind 44
mul0 39
law 3010
mp 3008 3009 3011
* 39 6
= 3013 1
+ 43 39
+ 159 39
= 3016 1
+ 43 0
s 3018
+ 159 0
s 3020
= 3021 1
s 43
= 160 97
refl 3023
law 3025
subst 3024 43 1 821 3026
= 3021 97
add0 43
law 3029
refl 3019
law 3031
subst 3028 3018 43 3030 3032
subst 3022 3023 97 3027 3033
addS 43 0
law 3035
subst 3017 3019 97 3034 3036
mulS 39 1
law 3038
subst 3014 3015 97 3037 3039
intro 3040
gen 3041
mp 3006 3012 3042
mp 45 3002 3043
intro 3044
* 5 39
= 3046 1
+ 2658 1
+ 2665 5
= 3049 1
= 3049 13
refl 3048
law 3052
subst 3051 2658 0 2670 3053
subst 3050 2 1 2645 3054
mulS 1 0
law 3056
subst 3047 3048 1 3055 3057
gen 3058
mp 42 3045 3059
intro 3060
* 0 97
= 3062 0
imp 37 3063
all 3064
* 0 0
= 3066 0
ind 37
mul0 0
law 3069
mp 3067 3068 3070
* 0 6
= 3072 1
+ 36 0
+ 2892 0
= 3075 1
add0 36
law 3077
subst 3076 36 0 821 3078
mulS 0 1
law 3080
subst 3073 3074 0 3079 3081
intro 3082
gen 3083
mp 3065 3071 3084
mp 38 3061 3085
intro 3086
+ 114 18
= 3088 1
+ 2744 5
= 3090 1
+ 5 17
+ 3092 1
+ 17 114
+ 3094 1
+ 17 2342
= 3095 3096
+ 2316 1
+ 114 8
= 3098 3099
all 3100
spec 23 5 821
spec 3101 17 3102
spec 3097 1 3103
= 3090 13
spec 2556 5 2557
refl 19
law 3107
subst 3105 18 3092 3106 3108
subst 3091 3093 31 3104 3109
= 1 3090
+ 2744 1
= 3112 716
+ 715 1
+ 139 8
= 3114 3115
all 3116
spec 23 17 821
spec 3117 5 3118
spec 3113 1 3119
subst 3111 19 20 3120 3108
subst 3089 19 31 3110 3121
gen 3122
gen 3123
gen 3124
mp 35 3087 3125
intro 3126
+ 17 13
+ 2316 17
= 1 3129
spec 3117 1 3118
spec 3100 5 3131
refl 26
law 3133
subst 3130 26 3128 3132 3134
= 3088 2342
= 25 2021
spec 15 5 821
spec 3137 1 3138
refl 20
law 3140
subst 3136 8 13 3139 3141
subst 3089 3128 26 3135 3142
subst 3091 20 26 3143 3120
gen 3144
gen 3145
gen 3146
mp 30 3127 3147
intro 3148
+ 18 97
+ 17 2791
= 3150 3151
imp 21 3152
all 3153
+ 8 0
+ 5 2373
= 3155 3156
ind 21
+ 18 0
= 3159 1
= 18 25
= 1 2375
refl 2373
law 3163
subst 3162 2373 1 2379 3164
refl 8
law 3166
subst 3161 1 2373 3165 3167
add0 8
law 3169
subst 3160 8 3156 3168 3170
mp 3157 3158 3171
+ 2744 6
= 3173 1
s 19
s 3090
= 3176 1
s 20
s 3088
= 3179 1
+ 17 9
+ 114 610
= 3182 2342
= 1 2822
refl 2791
law 3185
subst 3184 2791 9 2874 3186
refl 3181
law 3188
subst 3183 9 2791 3187 3189
= 1 3182
addS 17 8
law 3192
subst 3191 3181 3178 3193 3189
subst 3180 3181 3151 3190 3194
= 3176 97
refl 3175
law 3197
subst 3196 19 20 821 3198
subst 3177 3178 3151 3195 3199
addS 18 1
law 3201
subst 3174 3175 3151 3200 3202
intro 3203
gen 3204
mp 3154 3172 3205
gen 3206
gen 3207
mp 24 3149 3208
intro 3209
+ 97 5
= 2791 3211
imp 14 3212
all 3213
= 2373 2
ind 14
= 2375 1
+ 0 5
= 1 3218
refl 2
law 3220
subst 3219 2 1 2645 3221
subst 3217 1 2 3222 2379
mp 3215 3216 3223
= 2822 1
= 610 1
s 13
+ 6 17
= 1 3228
spec 11 1 821
spec 10 5 3230
refl 3211
law 3232
subst 3229 3211 3227 3231 3233
= 610 97
refl 9
law 3236
subst 3235 8 13 821 3237
subst 3226 3227 3211 3234 3238
subst 3225 9 3211 3239 2874
intro 3240
gen 3241
mp 3214 3224 3242
gen 3243
mp 16 3210 3244
intro 3245
+ 6 97
s 2791
= 3247 3248
imp 10 3249
all 3250
+ 97 0
= 3252 2374
ind 10
+ 6 0
= 3255 1
subst 2489 1 2373 3165 2514
add0 97
law 3258
subst 3256 97 2374 3257 3259
mp 3253 3254 3260
+ 86 6
= 3262 1
s 7
+ 86 5
s 3265
= 3266 1
s 9
s 610
= 3269 97
refl 3268
law 3271
subst 3270 9 2791 3187 3272
= 3266 97
refl 3264
law 3275
subst 3274 7 9 821 3276
subst 3267 3268 3248 3273 3277
addS 6 1
law 3279
subst 3263 3264 3248 3278 3280
intro 3281
gen 3282
mp 3251 3261 3283
gen 3284
mp 12 3246 3285
intro 3286
+ 0 97
= 3288 97
imp 3 3289
all 3290
+ 0 0
= 3292 0
ind 3
add0 0
law 3295
mp 3293 3294 3296
+ 0 6
= 3298 1
s 2
s 3218
= 3301 97
refl 3300
law 3303
subst 3302 2 1 821 3304
addS 0 1
law 3306
subst 3299 3300 97 3305 3307
intro 3308
gen 3309
mp 3291 3297 3310
mp 4 3287 3311"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n2))) → False)) → False) → (((∀ n8 : Nat, ((n1 = ((n8 * (Nat.succ ((Nat.succ n5) * n2))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n7)) → False)) → False) → False)) → False) → ((((n6 * n7) = 0) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ n5)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n5) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n9)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n5) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n2))) → False)) → False) → (((∀ n18 : Nat, ((n1 = ((n18 * (Nat.succ ((Nat.succ n13) * n2))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n5) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n18) + n24) = (Nat.succ ((Nat.succ n5) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ n13)) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n19 = 0) → (n20 = 0)) → ((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = n19) → False)) → False) → ((∀ n22 : Nat, (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = n19) → False)) → False) → ((((n19 * n20) + n22) = n18) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ n5)) + n22) = n13) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n13 + n22) = (Nat.succ n5)) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n13 + n22) = (Nat.succ n5)) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ n5)) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n13) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n13) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n13) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n20 * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n15 = (n17 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n5) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n5) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n4))) → False)) → False) → (((∀ n18 : Nat, ((n3 = ((n18 * (Nat.succ ((Nat.succ n13) * n4))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n5) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n18) + n24) = (Nat.succ ((Nat.succ n5) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ n13)) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n19 = 0) → (n20 = 0)) → ((((∀ n22 : Nat, ((((Nat.succ 0) + n22) = n19) → False)) → False) → ((∀ n22 : Nat, (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = n19) → False)) → False) → ((((n19 * n20) + n22) = n18) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ n5)) + n22) = n13) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n13 + n22) = (Nat.succ n5)) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n13 + n22) = (Nat.succ n5)) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ n5)) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n13) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n13) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n13) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n20 * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n15 = (n17 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 + n9) = (n7 + (n8 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ n0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ n7) * n4))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → ((((n8 * n9) = 0) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ n7)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n7) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n7) * n14))) + n11)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n7) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n4))) → False)) → False) → (((∀ n20 : Nat, ((n3 = ((n20 * (Nat.succ ((Nat.succ n15) * n4))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n7) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n20) + n26) = (Nat.succ ((Nat.succ n7) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n7) * n25))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = (Nat.succ n15)) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n21 = 0) → (n22 = 0)) → ((((∀ n24 : Nat, ((((Nat.succ 0) + n24) = n21) → False)) → False) → ((∀ n24 : Nat, (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = n21) → False)) → False) → ((((n21 * n22) + n24) = n20) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ n7)) + n24) = n15) → False)) → False) → (n23 = 0)) → ((((∀ n24 : Nat, (((n15 + n24) = (Nat.succ n7)) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((((n15 + n24) = (Nat.succ n7)) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = (Nat.succ n7)) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n29))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n15) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n15) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n15) * n29))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n24) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n26 * n27) * n23) = n25) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n19 = (n22 * n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n17 = (n19 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n7) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n7) * n14))) + n12)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n7) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n6))) → False)) → False) → (((∀ n20 : Nat, ((n5 = ((n20 * (Nat.succ ((Nat.succ n15) * n6))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n7) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n20) + n26) = (Nat.succ ((Nat.succ n7) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n7) * n25))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = (Nat.succ n15)) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n21 = 0) → (n22 = 0)) → ((((∀ n24 : Nat, ((((Nat.succ 0) + n24) = n21) → False)) → False) → ((∀ n24 : Nat, (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = n21) → False)) → False) → ((((n21 * n22) + n24) = n20) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ n7)) + n24) = n15) → False)) → False) → (n23 = 0)) → ((((∀ n24 : Nat, (((n15 + n24) = (Nat.succ n7)) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((((n15 + n24) = (Nat.succ n7)) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = (Nat.succ n7)) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n29))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n15) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n15) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n15) * n29))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n24) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n26 * n27) * n23) = n25) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n19 = (n22 * n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n17 = (n19 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 + n11) = (n9 + (n10 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n2)))) ∧ (∃ n8 : Nat, (n1 = ((n8 * (Nat.succ ((Nat.succ n5) * n2))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n7)))) → (((n6 * n7) = 0) ∧ (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ n5))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n5) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n9)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n5)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n2)))) ∧ (∃ n18 : Nat, (n1 = ((n18 * (Nat.succ ((Nat.succ n13) * n2))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n5)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n18) + n24) = (Nat.succ ((Nat.succ n5) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n18)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ n13))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n23))) + n19)))))))) ∧ ((((n19 = 0) → (n20 = 0)) ∧ ((∃ n22 : Nat, (((Nat.succ 0) + n22) = n19)) → (∃ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n22) + n23) = n19)) ∧ (((n19 * n20) + n22) = n18))))) ∧ ((((∃ n22 : Nat, (((Nat.succ (Nat.succ n5)) + n22) = n13)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n13 + n22) = (Nat.succ n5))) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n13 + n22) = (Nat.succ n5)) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ n5))) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n13)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n13) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n13) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ (n17 = (n20 * n21)))))))))) ∧ (n15 = (n17 * n16)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n5) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n5)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n4)))) ∧ (∃ n18 : Nat, (n3 = ((n18 * (Nat.succ ((Nat.succ n13) * n4))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n5)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n18) + n24) = (Nat.succ ((Nat.succ n5) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n5) * n23))) + n18)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ n13))) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n23))) + n19)))))))) ∧ ((((n19 = 0) → (n20 = 0)) ∧ ((∃ n22 : Nat, (((Nat.succ 0) + n22) = n19)) → (∃ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n22) + n23) = n19)) ∧ (((n19 * n20) + n22) = n18))))) ∧ ((((∃ n22 : Nat, (((Nat.succ (Nat.succ n5)) + n22) = n13)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n13 + n22) = (Nat.succ n5))) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n13 + n22) = (Nat.succ n5)) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ n5))) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n13)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n13) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n13) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ (n17 = (n20 * n21)))))))))) ∧ (n15 = (n17 * n16)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) ∧ ((n6 + n9) = (n7 + (n8 + n10))))))))))))))))))))) → (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ n0))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ n7) * n4))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((n8 * n9) = 0) ∧ (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ n7))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n7) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n7) * n14))) + n11)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n7)) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n4)))) ∧ (∃ n20 : Nat, (n3 = ((n20 * (Nat.succ ((Nat.succ n15) * n4))) + n18)))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n7)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n20) + n26) = (Nat.succ ((Nat.succ n7) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n7) * n25))) + n20)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = (Nat.succ n15))) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n25))) + n21)))))))) ∧ ((((n21 = 0) → (n22 = 0)) ∧ ((∃ n24 : Nat, (((Nat.succ 0) + n24) = n21)) → (∃ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n24) + n25) = n21)) ∧ (((n21 * n22) + n24) = n20))))) ∧ ((((∃ n24 : Nat, (((Nat.succ (Nat.succ n7)) + n24) = n15)) → (n23 = 0)) ∧ ((∃ n24 : Nat, ((n15 + n24) = (Nat.succ n7))) → (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((n15 + n24) = (Nat.succ n7)) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = (Nat.succ n7))) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n29))) + n25)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n15)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n15) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n15) * n29))) + n26)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n24)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)))))))) ∧ (((n26 * n27) * n23) = n25))))))))))) ∧ (n19 = (n22 * n23)))))))))) ∧ (n17 = (n19 * n18)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n7) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n7) * n14))) + n12)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n7)) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n6)))) ∧ (∃ n20 : Nat, (n5 = ((n20 * (Nat.succ ((Nat.succ n15) * n6))) + n18)))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n7)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n20) + n26) = (Nat.succ ((Nat.succ n7) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n7) * n25))) + n20)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = (Nat.succ n15))) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n25))) + n21)))))))) ∧ ((((n21 = 0) → (n22 = 0)) ∧ ((∃ n24 : Nat, (((Nat.succ 0) + n24) = n21)) → (∃ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n24) + n25) = n21)) ∧ (((n21 * n22) + n24) = n20))))) ∧ ((((∃ n24 : Nat, (((Nat.succ (Nat.succ n7)) + n24) = n15)) → (n23 = 0)) ∧ ((∃ n24 : Nat, ((n15 + n24) = (Nat.succ n7))) → (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((n15 + n24) = (Nat.succ n7)) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = (Nat.succ n7))) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n29))) + n25)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n15)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n15) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n15) * n29))) + n26)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n24)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)))))))) ∧ (((n26 * n27) * n23) = n25))))))))))) ∧ (n19 = (n22 * n23)))))))))) ∧ (n17 = (n19 * n18)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) ∧ ((n8 + n11) = (n9 + (n10 + n12)))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))))))))) :=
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
