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
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n12
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n13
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
v n10
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n11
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
s 33
= 12 71
imp 72 6
all 73
imp 74 6
* 11 0
s 76
= 32 77
imp 78 6
all 79
imp 80 6
v n4
* 2 77
+ 83 30
= 82 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 81 89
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
= 82 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 75 111
all 112
all 113
s 4
+ 115 2
v n8
s 117
s 118
* 119 30
s 120
= 116 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 4
= 10 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 114 135
imp 136 6
imp 137 6
imp 70 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
+ 53 2
= 147 57
imp 148 6
all 149
imp 150 6
+ 62 51
= 10 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 151 157
imp 158 6
s 82
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 82
= 10 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
v n9
= 32 177
imp 178 6
all 179
imp 180 6
* 1 82
s 182
= 12 183
imp 184 6
all 185
imp 186 6
* 2 183
+ 188 10
= 4 189
imp 190 6
all 191
imp 192 6
imp 193 6
imp 187 194
imp 195 6
v n22
* 115 197
s 198
= 12 199
imp 200 6
all 201
imp 202 6
v n23
* 2 199
+ 205 10
= 204 206
imp 207 6
all 208
imp 209 6
imp 210 6
imp 203 211
imp 212 6
v n21
= 12 214
imp 215 6
all 216
imp 217 6
imp 218 111
all 219
all 220
v n6
s 222
+ 223 2
v n19
s 225
* 226 30
s 227
= 224 228
imp 229 6
all 230
imp 231 6
* 2 228
+ 233 222
= 10 234
imp 235 6
all 236
imp 237 6
imp 238 6
imp 232 239
imp 240 6
imp 241 6
imp 221 242
imp 243 6
imp 244 6
imp 70 245
imp 246 6
imp 247 6
all 248
imp 249 6
imp 250 6
all 251
imp 252 6
s 20
= 12 254
imp 255 6
all 256
imp 257 6
imp 258 111
all 259
all 260
s 40
s 262
* 263 30
s 264
= 116 265
imp 266 6
all 267
imp 268 6
* 2 265
+ 270 4
= 10 271
imp 272 6
all 273
imp 274 6
imp 275 6
imp 269 276
imp 277 6
imp 278 6
imp 261 279
imp 280 6
imp 281 6
imp 70 282
imp 283 6
imp 284 6
all 285
imp 286 6
imp 287 6
all 288
imp 289 6
= 10 51
= 30 51
imp 291 292
= 147 0
imp 294 6
all 295
imp 296 6
= 32 82
imp 298 6
all 299
imp 300 6
* 0 10
+ 302 2
= 303 82
imp 304 6
imp 301 305
imp 306 6
imp 307 6
all 308
imp 309 6
imp 297 310
imp 311 6
imp 293 312
imp 313 6
v n17
s 315
s 316
+ 317 2
= 318 177
imp 319 6
all 320
imp 321 6
= 2 51
imp 322 323
+ 177 2
= 325 316
imp 326 6
all 327
imp 328 6
+ 13 0
v n20
s 331
= 330 332
v n25
s 334
= 12 335
imp 336 6
all 337
imp 338 6
imp 339 111
all 340
all 341
s 204
s 343
* 344 30
s 345
= 116 346
imp 347 6
all 348
imp 349 6
* 2 346
+ 351 4
= 10 352
imp 353 6
all 354
imp 355 6
imp 356 6
imp 350 357
imp 358 6
imp 359 6
imp 342 360
imp 361 6
imp 362 6
imp 70 363
imp 364 6
imp 365 6
all 366
imp 367 6
imp 368 6
all 369
imp 370 6
= 12 315
imp 372 6
all 373
imp 374 6
imp 375 111
all 376
all 377
v n15
s 379
* 380 30
s 381
= 161 382
imp 383 6
all 384
imp 385 6
* 2 382
+ 387 82
= 10 388
imp 389 6
all 390
imp 391 6
imp 392 6
imp 386 393
imp 394 6
imp 395 6
imp 378 396
imp 397 6
imp 398 6
imp 70 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 404 6
all 405
imp 406 6
= 12 117
imp 408 6
all 409
imp 410 6
imp 411 111
all 412
all 413
* 223 30
s 415
= 3 416
imp 417 6
all 418
imp 419 6
* 2 416
+ 421 0
= 10 422
imp 423 6
all 424
imp 425 6
imp 426 6
imp 420 427
imp 428 6
imp 429 6
imp 414 430
imp 431 6
imp 432 6
imp 70 433
imp 434 6
imp 435 6
all 436
imp 437 6
imp 438 6
all 439
imp 440 6
* 50 82
= 442 10
imp 443 6
imp 441 444
imp 445 6
imp 446 6
imp 407 447
imp 448 6
imp 449 6
imp 371 450
imp 451 6
imp 452 6
imp 333 453
imp 454 6
imp 455 6
all 456
imp 457 6
imp 458 6
all 459
imp 460 6
imp 461 6
all 462
imp 463 6
imp 464 6
all 465
imp 466 6
imp 329 467
imp 468 6
imp 324 469
imp 470 6
= 82 50
imp 472 6
imp 471 473
imp 474 6
imp 475 6
imp 314 476
imp 477 6
imp 478 6
imp 290 479
imp 480 6
imp 481 6
imp 253 482
imp 483 6
imp 484 6
all 485
imp 486 6
imp 487 6
all 488
imp 489 6
imp 490 6
all 491
imp 492 6
imp 493 6
all 494
imp 495 6
* 2 30
= 10 497
imp 498 6
imp 496 499
imp 500 6
imp 501 6
imp 213 502
imp 503 6
imp 504 6
all 505
imp 506 6
imp 507 6
all 508
imp 509 6
+ 10 30
s 511
+ 512 2
s 1
* 514 82
s 515
= 513 516
imp 517 6
all 518
imp 519 6
* 2 516
+ 521 511
= 4 522
imp 523 6
all 524
imp 525 6
imp 526 6
imp 520 527
imp 528 6
imp 529 6
imp 510 530
imp 531 6
imp 532 6
imp 196 533
imp 534 6
imp 535 6
all 536
imp 537 6
imp 538 6
all 539
imp 540 6
imp 181 541
all 542
imp 543 6
imp 176 544
imp 545 6
imp 546 6
imp 159 547
imp 548 6
imp 549 6
all 550
imp 551 6
imp 552 6
all 553
imp 554 6
= 3 163
imp 556 6
all 557
imp 558 6
+ 168 0
= 10 560
imp 561 6
all 562
imp 563 6
imp 564 6
imp 559 565
imp 566 6
* 115 331
s 568
= 12 569
imp 570 6
all 571
imp 572 6
* 2 569
+ 574 10
= 214 575
imp 576 6
all 577
imp 578 6
imp 579 6
imp 573 580
imp 581 6
imp 582 502
imp 583 6
imp 584 6
all 585
imp 586 6
imp 587 6
all 588
imp 589 6
imp 590 530
imp 591 6
imp 592 6
imp 196 593
imp 594 6
imp 595 6
all 596
imp 597 6
imp 598 6
all 599
imp 600 6
imp 181 601
all 602
imp 603 6
imp 567 604
imp 605 6
imp 606 6
imp 159 607
imp 608 6
imp 609 6
all 610
imp 611 6
imp 612 6
all 613
imp 614 6
+ 82 30
+ 10 2
+ 0 617
= 616 618
imp 619 6
imp 615 620
imp 621 6
imp 622 6
imp 555 623
imp 624 6
imp 625 6
imp 146 626
imp 627 6
imp 628 6
all 629
imp 630 6
imp 631 6
all 632
imp 633 6
imp 634 6
all 635
imp 636 6
imp 637 6
imp 52 638
imp 639 6
imp 49 640
imp 29 641
imp 9 642
all 643
all 644
all 645
= 3 82
imp 647 6
all 648
imp 649 6
* 1 117
s 651
= 12 652
imp 653 6
all 654
imp 655 6
* 2 652
+ 657 10
= 177 658
imp 659 6
all 660
imp 661 6
imp 662 6
imp 656 663
imp 664 6
* 1 222
s 666
= 32 667
imp 668 6
all 669
imp 670 6
v n7
* 2 667
+ 673 30
= 672 674
imp 675 6
all 676
imp 677 6
imp 678 6
imp 671 679
imp 680 6
v n18
* 115 682
s 683
= 12 684
imp 685 6
all 686
imp 687 6
* 2 684
+ 689 10
= 225 690
imp 691 6
all 692
imp 693 6
imp 694 6
imp 688 695
imp 696 6
imp 697 502
imp 698 6
imp 699 6
all 700
imp 701 6
imp 702 6
all 703
imp 704 6
imp 705 530
imp 706 6
imp 707 6
imp 196 708
imp 709 6
imp 710 6
all 711
imp 712 6
imp 713 6
all 714
imp 715 6
imp 181 716
all 717
imp 718 6
imp 176 719
imp 720 6
imp 721 6
imp 159 722
imp 723 6
imp 724 6
all 725
imp 726 6
imp 727 6
all 728
imp 729 6
v n16
* 115 731
s 732
= 12 733
imp 734 6
all 735
imp 736 6
* 2 733
+ 738 10
= 315 739
imp 740 6
all 741
imp 742 6
imp 743 6
imp 737 744
imp 745 6
imp 746 502
imp 747 6
imp 748 6
all 749
imp 750 6
imp 751 6
all 752
imp 753 6
imp 754 530
imp 755 6
imp 756 6
imp 196 757
imp 758 6
imp 759 6
all 760
imp 761 6
imp 762 6
all 763
imp 764 6
imp 181 765
all 766
imp 767 6
imp 567 768
imp 769 6
imp 770 6
imp 159 771
imp 772 6
imp 773 6
all 774
imp 775 6
imp 776 6
all 777
imp 778 6
imp 779 620
imp 780 6
imp 781 6
imp 730 782
imp 783 6
imp 784 6
imp 146 785
imp 786 6
imp 787 6
all 788
imp 789 6
imp 790 6
all 791
imp 792 6
imp 793 6
all 794
imp 795 6
imp 796 6
imp 52 797
imp 798 6
imp 681 799
imp 665 800
imp 650 801
all 802
all 803
all 804
= 116 672
imp 806 6
all 807
imp 808 6
= 116 222
imp 810 6
all 811
imp 812 6
v n14
* 115 814
s 815
= 161 816
imp 817 6
all 818
imp 819 6
* 2 816
+ 821 82
= 379 822
imp 823 6
all 824
imp 825 6
imp 826 6
imp 820 827
imp 828 6
* 115 13
s 830
= 3 831
imp 832 6
all 833
imp 834 6
* 2 831
+ 836 0
= 20 837
imp 838 6
all 839
imp 840 6
imp 841 6
imp 835 842
imp 843 6
* 115 33
s 845
= 12 846
imp 847 6
all 848
imp 849 6
* 2 846
+ 851 10
= 40 852
imp 853 6
all 854
imp 855 6
imp 856 6
imp 850 857
imp 858 6
* 115 117
s 860
= 32 861
imp 862 6
all 863
imp 864 6
* 2 861
+ 866 30
= 177 867
imp 868 6
all 869
imp 870 6
imp 871 6
imp 865 872
imp 873 6
= 0 30
= 10 2
imp 876 6
imp 875 877
imp 878 6
imp 874 879
imp 859 880
imp 844 881
imp 829 882
imp 813 883
imp 809 884
all 885
all 886
all 887
all 888
all 889
imp 805 890
imp 646 891
all 892
all 893
all 894
all 895
all 896
all 897
all 898
all 899
all 900
all 901
s 13
= 3 903
imp 904 6
all 905
imp 906 6
= 12 667
imp 908 6
all 909
imp 910 6
+ 673 10
= 672 912
imp 913 6
all 914
imp 915 6
imp 916 6
imp 911 917
imp 918 6
= 32 183
imp 920 6
all 921
imp 922 6
+ 188 30
= 4 924
imp 925 6
all 926
imp 927 6
imp 928 6
imp 923 929
imp 930 6
imp 176 768
imp 932 6
imp 933 6
imp 159 934
imp 935 6
imp 936 6
all 937
imp 938 6
imp 939 6
all 940
imp 941 6
= 12 816
imp 943 6
all 944
imp 945 6
+ 821 10
= 379 947
imp 948 6
all 949
imp 950 6
imp 951 6
imp 946 952
imp 953 6
imp 954 502
imp 955 6
imp 956 6
all 957
imp 958 6
imp 959 6
all 960
imp 961 6
imp 962 530
imp 963 6
imp 964 6
imp 196 965
imp 966 6
imp 967 6
all 968
imp 969 6
imp 970 6
all 971
imp 972 6
imp 181 973
all 974
imp 975 6
imp 567 976
imp 977 6
imp 978 6
imp 159 979
imp 980 6
imp 981 6
all 982
imp 983 6
imp 984 6
all 985
imp 986 6
imp 987 620
imp 988 6
imp 989 6
imp 942 990
imp 991 6
imp 992 6
imp 146 993
imp 994 6
imp 995 6
all 996
imp 997 6
imp 998 6
all 999
imp 1000 6
imp 1001 6
all 1002
imp 1003 6
imp 1004 6
imp 52 1005
imp 1006 6
imp 931 1007
imp 919 1008
imp 907 1009
all 1010
all 1011
all 1012
+ 118 2
s 177
* 1015 0
s 1016
= 1014 1017
imp 1018 6
all 1019
imp 1020 6
* 2 1017
+ 1022 117
= 82 1023
imp 1024 6
all 1025
imp 1026 6
imp 1027 6
imp 1021 1028
imp 1029 6
s 672
+ 1031 2
* 1015 30
s 1033
= 1032 1034
imp 1035 6
all 1036
imp 1037 6
* 2 1034
+ 1039 672
= 10 1040
imp 1041 6
all 1042
imp 1043 6
imp 1044 6
imp 1038 1045
imp 1046 6
imp 1047 6
imp 1030 1048
imp 1049 6
imp 1050 6
imp 1013 1051
imp 1052 6
imp 1053 6
all 1054
imp 1055 6
imp 1056 6
all 1057
imp 1058 6
imp 1059 6
all 1060
imp 1061 6
imp 1062 6
all 1063
imp 1064 6
= 224 1017
imp 1066 6
all 1067
imp 1068 6
+ 1022 222
= 82 1070
imp 1071 6
all 1072
imp 1073 6
imp 1074 6
imp 1069 1075
imp 1076 6
= 116 1034
imp 1078 6
all 1079
imp 1080 6
+ 1039 4
= 10 1082
imp 1083 6
all 1084
imp 1085 6
imp 1086 6
imp 1081 1087
imp 1088 6
imp 1089 6
imp 1077 1090
imp 1091 6
imp 1092 6
imp 1013 1093
imp 1094 6
imp 1095 6
all 1096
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
imp 1107 879
imp 1065 1108
all 1109
all 1110
all 1111
all 1112
all 1113
imp 902 1114"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n1
v n0
+ 0 1
= 2 0
bot
imp 3 4
all 5
imp 6 4
all 7
v n3
s 9
+ 10 1
v n5
= 11 12
imp 13 4
all 14
imp 15 4
v n2
s 17
+ 18 1
v n12
* 10 20
s 21
= 19 22
imp 23 4
all 24
imp 25 4
v n13
* 1 22
+ 28 17
= 27 29
imp 30 4
all 31
imp 32 4
imp 33 4
imp 26 34
imp 35 4
s 0
+ 37 1
v n10
* 10 39
s 40
= 38 41
imp 42 4
all 43
imp 44 4
v n11
* 1 41
+ 47 0
= 46 48
imp 49 4
all 50
imp 51 4
imp 52 4
imp 45 53
imp 54 4
* 0 1
z
= 56 57
s 57
s 59
+ 60 1
* 59 0
s 62
= 61 63
imp 64 4
all 65
imp 66 4
* 1 63
+ 68 59
= 17 69
imp 70 4
all 71
imp 72 4
imp 73 4
imp 67 74
imp 75 4
s 39
= 19 77
imp 78 4
all 79
imp 80 4
* 18 9
s 82
= 38 83
imp 84 4
all 85
imp 86 4
v n4
* 1 83
+ 89 0
= 88 90
imp 91 4
all 92
imp 93 4
imp 94 4
imp 87 95
imp 96 4
* 18 0
s 98
+ 99 1
s 18
* 101 9
s 102
= 100 103
imp 104 4
all 105
imp 106 4
* 1 103
+ 108 98
= 88 109
imp 110 4
all 111
imp 112 4
imp 113 4
imp 107 114
imp 115 4
imp 97 116
imp 81 117
all 118
all 119
s 12
+ 121 1
v n8
s 123
s 124
* 125 0
s 126
= 122 127
imp 128 4
all 129
imp 130 4
* 1 127
+ 132 12
= 17 133
imp 134 4
all 135
imp 136 4
imp 137 4
imp 131 138
imp 139 4
imp 140 4
imp 120 141
imp 142 4
imp 143 4
imp 76 144
imp 145 4
imp 146 4
all 147
imp 148 4
imp 149 4
all 150
imp 151 4
+ 59 1
= 153 63
imp 154 4
all 155
imp 156 4
+ 68 57
= 17 158
imp 159 4
all 160
imp 161 4
imp 162 4
imp 157 163
imp 164 4
s 88
+ 166 1
* 124 0
s 168
= 167 169
imp 170 4
all 171
imp 172 4
* 1 169
+ 174 88
= 17 175
imp 176 4
all 177
imp 178 4
imp 179 4
imp 173 180
imp 181 4
v n9
= 38 183
imp 184 4
all 185
imp 186 4
* 10 88
s 188
= 19 189
imp 190 4
all 191
imp 192 4
* 1 189
+ 194 17
= 12 195
imp 196 4
all 197
imp 198 4
imp 199 4
imp 193 200
imp 201 4
v n22
* 121 203
s 204
= 19 205
imp 206 4
all 207
imp 208 4
v n23
* 1 205
+ 211 17
= 210 212
imp 213 4
all 214
imp 215 4
imp 216 4
imp 209 217
imp 218 4
v n21
= 19 220
imp 221 4
all 222
imp 223 4
imp 224 117
all 225
all 226
v n6
s 228
+ 229 1
v n19
s 231
* 232 0
s 233
= 230 234
imp 235 4
all 236
imp 237 4
* 1 234
+ 239 228
= 17 240
imp 241 4
all 242
imp 243 4
imp 244 4
imp 238 245
imp 246 4
imp 247 4
imp 227 248
imp 249 4
imp 250 4
imp 76 251
imp 252 4
imp 253 4
all 254
imp 255 4
imp 256 4
all 257
imp 258 4
s 27
= 19 260
imp 261 4
all 262
imp 263 4
imp 264 117
all 265
all 266
s 46
s 268
* 269 0
s 270
= 122 271
imp 272 4
all 273
imp 274 4
* 1 271
+ 276 12
= 17 277
imp 278 4
all 279
imp 280 4
imp 281 4
imp 275 282
imp 283 4
imp 284 4
imp 267 285
imp 286 4
imp 287 4
imp 76 288
imp 289 4
imp 290 4
all 291
imp 292 4
imp 293 4
all 294
imp 295 4
= 17 57
= 0 57
imp 297 298
= 153 9
imp 300 4
all 301
imp 302 4
= 38 88
imp 304 4
all 305
imp 306 4
* 9 17
+ 308 1
= 309 88
imp 310 4
imp 307 311
imp 312 4
imp 313 4
all 314
imp 315 4
imp 303 316
imp 317 4
imp 299 318
imp 319 4
v n17
s 321
s 322
+ 323 1
= 324 183
imp 325 4
all 326
imp 327 4
= 1 57
imp 328 329
+ 183 1
= 331 322
imp 332 4
all 333
imp 334 4
+ 20 9
v n20
s 337
= 336 338
v n25
s 340
= 19 341
imp 342 4
all 343
imp 344 4
imp 345 117
all 346
all 347
s 210
s 349
* 350 0
s 351
= 122 352
imp 353 4
all 354
imp 355 4
* 1 352
+ 357 12
= 17 358
imp 359 4
all 360
imp 361 4
imp 362 4
imp 356 363
imp 364 4
imp 365 4
imp 348 366
imp 367 4
imp 368 4
imp 76 369
imp 370 4
imp 371 4
all 372
imp 373 4
imp 374 4
all 375
imp 376 4
= 19 321
imp 378 4
all 379
imp 380 4
imp 381 117
all 382
all 383
v n15
s 385
* 386 0
s 387
= 167 388
imp 389 4
all 390
imp 391 4
* 1 388
+ 393 88
= 17 394
imp 395 4
all 396
imp 397 4
imp 398 4
imp 392 399
imp 400 4
imp 401 4
imp 384 402
imp 403 4
imp 404 4
imp 76 405
imp 406 4
imp 407 4
all 408
imp 409 4
imp 410 4
all 411
imp 412 4
= 19 123
imp 414 4
all 415
imp 416 4
imp 417 117
all 418
all 419
* 229 0
s 421
= 11 422
imp 423 4
all 424
imp 425 4
* 1 422
+ 427 9
= 17 428
imp 429 4
all 430
imp 431 4
imp 432 4
imp 426 433
imp 434 4
imp 435 4
imp 420 436
imp 437 4
imp 438 4
imp 76 439
imp 440 4
imp 441 4
all 442
imp 443 4
imp 444 4
all 445
imp 446 4
* 56 88
= 448 17
imp 449 4
imp 447 450
imp 451 4
imp 452 4
imp 413 453
imp 454 4
imp 455 4
imp 377 456
imp 457 4
imp 458 4
imp 339 459
imp 460 4
imp 461 4
all 462
imp 463 4
imp 464 4
all 465
imp 466 4
imp 467 4
all 468
imp 469 4
imp 470 4
all 471
imp 472 4
imp 335 473
imp 474 4
imp 330 475
imp 476 4
= 88 56
imp 478 4
imp 477 479
imp 480 4
imp 481 4
imp 320 482
imp 483 4
imp 484 4
imp 296 485
imp 486 4
imp 487 4
imp 259 488
imp 489 4
imp 490 4
all 491
imp 492 4
imp 493 4
all 494
imp 495 4
imp 496 4
all 497
imp 498 4
imp 499 4
all 500
imp 501 4
* 1 0
= 17 503
imp 504 4
imp 502 505
imp 506 4
imp 507 4
imp 219 508
imp 509 4
imp 510 4
all 511
imp 512 4
imp 513 4
all 514
imp 515 4
+ 17 0
s 517
+ 518 1
s 10
* 520 88
s 521
= 519 522
imp 523 4
all 524
imp 525 4
* 1 522
+ 527 517
= 12 528
imp 529 4
all 530
imp 531 4
imp 532 4
imp 526 533
imp 534 4
imp 535 4
imp 516 536
imp 537 4
imp 538 4
imp 202 539
imp 540 4
imp 541 4
all 542
imp 543 4
imp 544 4
all 545
imp 546 4
imp 187 547
all 548
imp 549 4
imp 182 550
imp 551 4
imp 552 4
imp 165 553
imp 554 4
imp 555 4
all 556
imp 557 4
imp 558 4
all 559
imp 560 4
= 11 169
imp 562 4
all 563
imp 564 4
+ 174 9
= 17 566
imp 567 4
all 568
imp 569 4
imp 570 4
imp 565 571
imp 572 4
* 121 337
s 574
= 19 575
imp 576 4
all 577
imp 578 4
* 1 575
+ 580 17
= 220 581
imp 582 4
all 583
imp 584 4
imp 585 4
imp 579 586
imp 587 4
imp 588 508
imp 589 4
imp 590 4
all 591
imp 592 4
imp 593 4
all 594
imp 595 4
imp 596 536
imp 597 4
imp 598 4
imp 202 599
imp 600 4
imp 601 4
all 602
imp 603 4
imp 604 4
all 605
imp 606 4
imp 187 607
all 608
imp 609 4
imp 573 610
imp 611 4
imp 612 4
imp 165 613
imp 614 4
imp 615 4
all 616
imp 617 4
imp 618 4
all 619
imp 620 4
+ 88 0
+ 17 1
+ 9 623
= 622 624
imp 625 4
imp 621 626
imp 627 4
imp 628 4
imp 561 629
imp 630 4
imp 631 4
imp 152 632
imp 633 4
imp 634 4
all 635
imp 636 4
imp 637 4
all 638
imp 639 4
imp 640 4
all 641
imp 642 4
imp 643 4
imp 58 644
imp 645 4
imp 55 646
imp 36 647
imp 16 648
all 649
all 650
all 651
= 11 88
imp 653 4
all 654
imp 655 4
* 10 123
s 657
= 19 658
imp 659 4
all 660
imp 661 4
* 1 658
+ 663 17
= 183 664
imp 665 4
all 666
imp 667 4
imp 668 4
imp 662 669
imp 670 4
* 10 228
s 672
= 38 673
imp 674 4
all 675
imp 676 4
v n7
* 1 673
+ 679 0
= 678 680
imp 681 4
all 682
imp 683 4
imp 684 4
imp 677 685
imp 686 4
v n18
* 121 688
s 689
= 19 690
imp 691 4
all 692
imp 693 4
* 1 690
+ 695 17
= 231 696
imp 697 4
all 698
imp 699 4
imp 700 4
imp 694 701
imp 702 4
imp 703 508
imp 704 4
imp 705 4
all 706
imp 707 4
imp 708 4
all 709
imp 710 4
imp 711 536
imp 712 4
imp 713 4
imp 202 714
imp 715 4
imp 716 4
all 717
imp 718 4
imp 719 4
all 720
imp 721 4
imp 187 722
all 723
imp 724 4
imp 182 725
imp 726 4
imp 727 4
imp 165 728
imp 729 4
imp 730 4
all 731
imp 732 4
imp 733 4
all 734
imp 735 4
v n16
* 121 737
s 738
= 19 739
imp 740 4
all 741
imp 742 4
* 1 739
+ 744 17
= 321 745
imp 746 4
all 747
imp 748 4
imp 749 4
imp 743 750
imp 751 4
imp 752 508
imp 753 4
imp 754 4
all 755
imp 756 4
imp 757 4
all 758
imp 759 4
imp 760 536
imp 761 4
imp 762 4
imp 202 763
imp 764 4
imp 765 4
all 766
imp 767 4
imp 768 4
all 769
imp 770 4
imp 187 771
all 772
imp 773 4
imp 573 774
imp 775 4
imp 776 4
imp 165 777
imp 778 4
imp 779 4
all 780
imp 781 4
imp 782 4
all 783
imp 784 4
imp 785 626
imp 786 4
imp 787 4
imp 736 788
imp 789 4
imp 790 4
imp 152 791
imp 792 4
imp 793 4
all 794
imp 795 4
imp 796 4
all 797
imp 798 4
imp 799 4
all 800
imp 801 4
imp 802 4
imp 58 803
imp 804 4
imp 687 805
imp 671 806
imp 656 807
all 808
all 809
all 810
= 122 678
imp 812 4
all 813
imp 814 4
= 122 228
imp 816 4
all 817
imp 818 4
v n14
* 121 820
s 821
= 167 822
imp 823 4
all 824
imp 825 4
* 1 822
+ 827 88
= 385 828
imp 829 4
all 830
imp 831 4
imp 832 4
imp 826 833
imp 834 4
* 121 20
s 836
= 11 837
imp 838 4
all 839
imp 840 4
* 1 837
+ 842 9
= 27 843
imp 844 4
all 845
imp 846 4
imp 847 4
imp 841 848
imp 849 4
* 121 39
s 851
= 19 852
imp 853 4
all 854
imp 855 4
* 1 852
+ 857 17
= 46 858
imp 859 4
all 860
imp 861 4
imp 862 4
imp 856 863
imp 864 4
* 121 123
s 866
= 38 867
imp 868 4
all 869
imp 870 4
* 1 867
+ 872 0
= 183 873
imp 874 4
all 875
imp 876 4
imp 877 4
imp 871 878
imp 879 4
= 9 0
= 17 1
imp 882 4
imp 881 883
imp 884 4
imp 880 885
imp 865 886
imp 850 887
imp 835 888
imp 819 889
imp 815 890
all 891
all 892
all 893
all 894
all 895
imp 811 896
imp 652 897
all 898
all 899
all 900
all 901
all 902
all 903
all 904
all 905
all 906
all 907
imp 908 908
s 20
= 11 910
imp 911 4
all 912
imp 913 4
= 19 673
imp 915 4
all 916
imp 917 4
+ 679 17
= 678 919
imp 920 4
all 921
imp 922 4
imp 923 4
imp 918 924
imp 925 4
= 38 189
imp 927 4
all 928
imp 929 4
+ 194 0
= 12 931
imp 932 4
all 933
imp 934 4
imp 935 4
imp 930 936
imp 937 4
imp 182 774
imp 939 4
imp 940 4
imp 165 941
imp 942 4
imp 943 4
all 944
imp 945 4
imp 946 4
all 947
imp 948 4
= 19 822
imp 950 4
all 951
imp 952 4
+ 827 17
= 385 954
imp 955 4
all 956
imp 957 4
imp 958 4
imp 953 959
imp 960 4
imp 961 508
imp 962 4
imp 963 4
all 964
imp 965 4
imp 966 4
all 967
imp 968 4
imp 969 536
imp 970 4
imp 971 4
imp 202 972
imp 973 4
imp 974 4
all 975
imp 976 4
imp 977 4
all 978
imp 979 4
imp 187 980
all 981
imp 982 4
imp 573 983
imp 984 4
imp 985 4
imp 165 986
imp 987 4
imp 988 4
all 989
imp 990 4
imp 991 4
all 992
imp 993 4
imp 994 626
imp 995 4
imp 996 4
imp 949 997
imp 998 4
imp 999 4
imp 152 1000
imp 1001 4
imp 1002 4
all 1003
imp 1004 4
imp 1005 4
all 1006
imp 1007 4
imp 1008 4
all 1009
imp 1010 4
imp 1011 4
imp 58 1012
imp 1013 4
imp 938 1014
imp 926 1015
imp 914 1016
all 1017
all 1018
all 1019
+ 124 1
s 183
* 1022 9
s 1023
= 1021 1024
imp 1025 4
all 1026
imp 1027 4
* 1 1024
+ 1029 123
= 88 1030
imp 1031 4
all 1032
imp 1033 4
imp 1034 4
imp 1028 1035
imp 1036 4
s 678
+ 1038 1
* 1022 0
s 1040
= 1039 1041
imp 1042 4
all 1043
imp 1044 4
* 1 1041
+ 1046 678
= 17 1047
imp 1048 4
all 1049
imp 1050 4
imp 1051 4
imp 1045 1052
imp 1053 4
imp 1054 4
imp 1037 1055
imp 1056 4
imp 1057 4
imp 1020 1058
imp 1059 4
imp 1060 4
all 1061
imp 1062 4
imp 1063 4
all 1064
imp 1065 4
imp 1066 4
all 1067
imp 1068 4
imp 1069 4
all 1070
hyp
= 88 17
imp 881 4
imp 1073 1074
imp 1075 4
= 12 9
imp 1073 4
imp 1077 1078
imp 1079 4
= 228 88
imp 1077 4
imp 1081 1082
imp 1083 4
= 678 12
imp 1081 4
imp 1085 1086
imp 1087 4
s 737
= 11 1089
imp 1090 4
all 1091
imp 1092 4
imp 1093 1016
all 1094
all 1095
all 1096
+ 77 1
* 260 9
s 1099
= 1098 1100
imp 1101 4
all 1102
imp 1103 4
* 1 1100
+ 1105 39
= 88 1106
imp 1107 4
all 1108
imp 1109 4
imp 1110 4
imp 1104 1111
imp 1112 4
+ 1022 1
* 260 0
s 1115
= 1114 1116
imp 1117 4
all 1118
imp 1119 4
* 1 1116
+ 1121 183
= 17 1122
imp 1123 4
all 1124
imp 1125 4
imp 1126 4
imp 1120 1127
imp 1128 4
imp 1129 4
imp 1113 1130
imp 1131 4
imp 1132 4
imp 1097 1133
imp 1134 4
imp 1135 4
all 1136
imp 1137 4
imp 1138 4
all 1139
imp 1140 4
imp 1141 4
all 1142
imp 1143 4
imp 1144 4
all 1145
= 123 228
imp 1085 4
imp 1147 1148
imp 1149 4
= 183 678
imp 1147 4
imp 1151 1152
imp 1153 4
= 39 123
imp 1151 4
imp 1155 1156
imp 1157 4
= 46 183
imp 1155 4
imp 1159 1160
imp 1161 4
+ 268 1
* 260 12
s 1164
= 1163 1165
imp 1166 4
all 1167
imp 1168 4
* 1 1165
+ 1170 46
= 228 1171
imp 1172 4
all 1173
imp 1174 4
imp 1175 4
imp 1169 1176
imp 1177 4
+ 910 1
* 260 678
s 1180
= 1179 1181
imp 1182 4
all 1183
imp 1184 4
* 1 1181
+ 1186 20
= 123 1187
imp 1188 4
all 1189
imp 1190 4
imp 1191 4
imp 1185 1192
imp 1193 4
+ 260 1
= 1195 260
imp 1196 4
all 1197
imp 1198 4
s 820
+ 1200 1
= 1201 1200
imp 1202 4
all 1203
imp 1204 4
* 1200 123
s 1206
= 1195 1207
imp 1208 4
all 1209
imp 1210 4
* 1 1207
+ 1212 27
= 183 1213
imp 1214 4
all 1215
imp 1216 4
imp 1217 4
imp 1211 1218
imp 1219 4
* 1200 228
s 1221
= 1179 1222
imp 1223 4
all 1224
imp 1225 4
* 1 1222
+ 1227 20
= 678 1228
imp 1229 4
all 1230
imp 1231 4
imp 1232 4
imp 1226 1233
imp 1234 4
* 1200 88
s 1236
= 1163 1237
imp 1238 4
all 1239
imp 1240 4
* 1 1237
+ 1242 46
= 12 1243
imp 1244 4
all 1245
imp 1246 4
imp 1247 4
imp 1241 1248
imp 1249 4
* 1200 17
s 1251
= 38 1252
imp 1253 4
all 1254
imp 1255 4
* 1 1252
+ 1257 0
= 9 1258
imp 1259 4
all 1260
imp 1261 4
imp 1262 4
imp 1256 1263
imp 1264 4
= 20 39
= 46 1
imp 1267 4
imp 1266 1268
imp 1269 4
imp 1265 1270
imp 1250 1271
imp 1235 1272
imp 1220 1273
imp 1205 1274
imp 1205 1275
+ 386 1
= 1277 386
imp 1278 4
all 1279
imp 1280 4
* 386 183
s 1282
= 1201 1283
imp 1284 4
all 1285
imp 1286 4
* 1 1283
+ 1288 820
= 39 1289
imp 1290 4
all 1291
imp 1292 4
imp 1293 4
imp 1287 1294
imp 1295 4
* 386 678
s 1297
= 1195 1298
imp 1299 4
all 1300
imp 1301 4
* 1 1298
+ 1303 27
= 123 1304
imp 1305 4
all 1306
imp 1307 4
imp 1308 4
imp 1302 1309
imp 1310 4
* 386 12
s 1312
= 19 1313
imp 1314 4
all 1315
imp 1316 4
* 1 1313
+ 1318 17
= 228 1319
imp 1320 4
all 1321
imp 1322 4
imp 1323 4
imp 1317 1324
imp 1325 4
* 386 9
s 1327
= 38 1328
imp 1329 4
all 1330
imp 1331 4
* 1 1328
+ 1333 0
= 88 1334
imp 1335 4
all 1336
imp 1337 4
imp 1338 4
imp 1332 1339
imp 1340 4
= 27 0
= 20 1
imp 1343 4
imp 1342 1344
imp 1345 4
imp 1341 1346
imp 1326 1347
imp 1311 1348
imp 1296 1349
imp 1281 1350
imp 1281 1351
all 1352
+ 1089 1
= 1354 1089
imp 1355 4
all 1356
imp 1357 4
* 1089 39
s 1359
= 1277 1360
imp 1361 4
all 1362
imp 1363 4
* 1 1360
+ 1365 385
= 46 1366
imp 1367 4
all 1368
imp 1369 4
imp 1370 4
imp 1364 1371
imp 1372 4
* 1089 123
s 1374
= 11 1375
imp 1376 4
all 1377
imp 1378 4
* 1 1375
+ 1380 9
= 183 1381
imp 1382 4
all 1383
imp 1384 4
imp 1385 4
imp 1379 1386
imp 1387 4
* 1089 228
s 1389
= 19 1390
imp 1391 4
all 1392
imp 1393 4
* 1 1390
+ 1395 17
= 678 1396
imp 1397 4
all 1398
imp 1399 4
imp 1400 4
imp 1394 1401
imp 1402 4
* 1089 88
s 1404
= 38 1405
imp 1406 4
all 1407
imp 1408 4
* 1 1405
+ 1410 0
= 12 1411
imp 1412 4
all 1413
imp 1414 4
imp 1415 4
imp 1409 1416
imp 1417 4
= 820 0
imp 1419 883
imp 1420 4
imp 1418 1421
imp 1403 1422
imp 1388 1423
imp 1373 1424
imp 1358 1425
imp 1358 1426
all 1427
all 1428
+ 322 1
= 1430 322
imp 1431 4
all 1432
imp 1433 4
* 322 46
s 1435
= 167 1436
imp 1437 4
all 1438
imp 1439 4
* 1 1436
+ 1441 88
= 20 1442
imp 1443 4
all 1444
imp 1445 4
imp 1446 4
imp 1440 1447
imp 1448 4
* 322 183
s 1450
= 11 1451
imp 1452 4
all 1453
imp 1454 4
* 1 1451
+ 1456 9
= 39 1457
imp 1458 4
all 1459
imp 1460 4
imp 1461 4
imp 1455 1462
imp 1463 4
* 322 678
s 1465
= 19 1466
imp 1467 4
all 1468
imp 1469 4
* 1 1466
+ 1471 17
= 123 1472
imp 1473 4
all 1474
imp 1475 4
imp 1476 4
imp 1470 1477
imp 1478 4
* 322 12
s 1480
= 38 1481
imp 1482 4
all 1483
imp 1484 4
* 1 1481
+ 1486 0
= 228 1487
imp 1488 4
all 1489
imp 1490 4
imp 1491 4
imp 1485 1492
imp 1493 4
imp 1494 885
imp 1479 1495
imp 1464 1496
imp 1449 1497
imp 1434 1498
imp 1434 1499
all 1500
all 1501
all 1502
s 688
= 122 1504
imp 1505 4
all 1506
imp 1507 4
= 167 837
imp 1509 4
all 1510
imp 1511 4
+ 842 88
= 27 1513
imp 1514 4
all 1515
imp 1516 4
imp 1517 4
imp 1512 1518
imp 1519 4
= 11 852
imp 1521 4
all 1522
imp 1523 4
+ 857 9
= 46 1525
imp 1526 4
all 1527
imp 1528 4
imp 1529 4
imp 1524 1530
imp 1531 4
= 19 867
imp 1533 4
all 1534
imp 1535 4
+ 872 17
= 183 1537
imp 1538 4
all 1539
imp 1540 4
imp 1541 4
imp 1536 1542
imp 1543 4
* 121 228
s 1545
= 38 1546
imp 1547 4
all 1548
imp 1549 4
* 1 1546
+ 1551 0
= 678 1552
imp 1553 4
all 1554
imp 1555 4
imp 1556 4
imp 1550 1557
imp 1558 4
imp 1559 885
imp 1544 1560
imp 1532 1561
imp 1520 1562
imp 1508 1563
imp 1508 1564
all 1565
all 1566
all 1567
all 1568
= 19 41
imp 1570 4
all 1571
imp 1572 4
+ 47 17
= 46 1574
imp 1575 4
all 1576
imp 1577 4
imp 1578 4
imp 1573 1579
imp 1580 4
= 38 658
imp 1582 4
all 1583
imp 1584 4
+ 663 0
= 183 1586
imp 1587 4
all 1588
imp 1589 4
imp 1590 4
imp 1585 1591
imp 1592 4
imp 182 610
imp 1594 4
imp 1595 4
imp 165 1596
imp 1597 4
imp 1598 4
all 1599
imp 1600 4
imp 1601 4
all 1602
imp 1603 4
imp 573 725
imp 1605 4
imp 1606 4
imp 165 1607
imp 1608 4
imp 1609 4
all 1610
imp 1611 4
imp 1612 4
all 1613
imp 1614 4
imp 1615 626
imp 1616 4
imp 1617 4
imp 1604 1618
imp 1619 4
imp 1620 4
imp 152 1621
imp 1622 4
imp 1623 4
all 1624
imp 1625 4
imp 1626 4
all 1627
imp 1628 4
imp 1629 4
all 1630
imp 1631 4
imp 1632 4
imp 58 1633
imp 1634 4
imp 1593 1635
imp 1581 1636
imp 1093 1637
all 1638
all 1639
all 1640
= 11 322
imp 1642 4
all 1643
imp 1644 4
* 10 46
s 1646
= 19 1647
imp 1648 4
all 1649
imp 1650 4
* 1 1647
+ 1652 17
= 20 1653
imp 1654 4
all 1655
imp 1656 4
imp 1657 4
imp 1651 1658
imp 1659 4
* 10 183
s 1661
= 38 1662
imp 1663 4
all 1664
imp 1665 4
* 1 1662
+ 1667 0
= 39 1668
imp 1669 4
all 1670
imp 1671 4
imp 1672 4
imp 1666 1673
imp 1674 4
* 121 220
s 1676
= 19 1677
imp 1678 4
all 1679
imp 1680 4
* 1 1677
+ 1682 17
= 203 1683
imp 1684 4
all 1685
imp 1686 4
imp 1687 4
imp 1681 1688
imp 1689 4
imp 1690 508
imp 1691 4
imp 1692 4
all 1693
imp 1694 4
imp 1695 4
all 1696
imp 1697 4
imp 1698 536
imp 1699 4
imp 1700 4
imp 202 1701
imp 1702 4
imp 1703 4
all 1704
imp 1705 4
imp 1706 4
all 1707
imp 1708 4
imp 187 1709
all 1710
imp 1711 4
imp 182 1712
imp 1713 4
imp 1714 4
imp 165 1715
imp 1716 4
imp 1717 4
all 1718
imp 1719 4
imp 1720 4
all 1721
imp 1722 4
* 121 231
s 1724
= 19 1725
imp 1726 4
all 1727
imp 1728 4
* 1 1725
+ 1730 17
= 337 1731
imp 1732 4
all 1733
imp 1734 4
imp 1735 4
imp 1729 1736
imp 1737 4
imp 1738 508
imp 1739 4
imp 1740 4
all 1741
imp 1742 4
imp 1743 4
all 1744
imp 1745 4
imp 1746 536
imp 1747 4
imp 1748 4
imp 202 1749
imp 1750 4
imp 1751 4
all 1752
imp 1753 4
imp 1754 4
all 1755
imp 1756 4
imp 187 1757
all 1758
imp 1759 4
imp 573 1760
imp 1761 4
imp 1762 4
imp 165 1763
imp 1764 4
imp 1765 4
all 1766
imp 1767 4
imp 1768 4
all 1769
imp 1770 4
imp 1771 626
imp 1772 4
imp 1773 4
imp 1723 1774
imp 1775 4
imp 1776 4
imp 152 1777
imp 1778 4
imp 1779 4
all 1780
imp 1781 4
imp 1782 4
all 1783
imp 1784 4
imp 1785 4
all 1786
imp 1787 4
imp 1788 4
imp 58 1789
imp 1790 4
imp 1675 1791
imp 1660 1792
imp 1645 1793
all 1794
all 1795
all 1796
* 10 678
s 1798
= 19 1799
imp 1800 4
all 1801
imp 1802 4
* 1 1799
+ 1804 17
= 123 1805
imp 1806 4
all 1807
imp 1808 4
imp 1809 4
imp 1803 1810
imp 1811 4
* 10 12
s 1813
= 38 1814
imp 1815 4
all 1816
imp 1817 4
* 1 1814
+ 1819 0
= 228 1820
imp 1821 4
all 1822
imp 1823 4
imp 1824 4
imp 1818 1825
imp 1826 4
* 121 321
s 1828
= 19 1829
imp 1830 4
all 1831
imp 1832 4
* 1 1829
+ 1834 17
= 688 1835
imp 1836 4
all 1837
imp 1838 4
imp 1839 4
imp 1833 1840
imp 1841 4
imp 1842 508
imp 1843 4
imp 1844 4
all 1845
imp 1846 4
imp 1847 4
all 1848
imp 1849 4
imp 1850 536
imp 1851 4
imp 1852 4
imp 202 1853
imp 1854 4
imp 1855 4
all 1856
imp 1857 4
imp 1858 4
all 1859
imp 1860 4
imp 187 1861
all 1862
imp 1863 4
imp 182 1864
imp 1865 4
imp 1866 4
imp 165 1867
imp 1868 4
imp 1869 4
all 1870
imp 1871 4
imp 1872 4
all 1873
imp 1874 4
* 121 385
s 1876
= 19 1877
imp 1878 4
all 1879
imp 1880 4
* 1 1877
+ 1882 17
= 737 1883
imp 1884 4
all 1885
imp 1886 4
imp 1887 4
imp 1881 1888
imp 1889 4
imp 1890 508
imp 1891 4
imp 1892 4
all 1893
imp 1894 4
imp 1895 4
all 1896
imp 1897 4
imp 1898 536
imp 1899 4
imp 1900 4
imp 202 1901
imp 1902 4
imp 1903 4
all 1904
imp 1905 4
imp 1906 4
all 1907
imp 1908 4
imp 187 1909
all 1910
imp 1911 4
imp 573 1912
imp 1913 4
imp 1914 4
imp 165 1915
imp 1916 4
imp 1917 4
all 1918
imp 1919 4
imp 1920 4
all 1921
imp 1922 4
imp 1923 626
imp 1924 4
imp 1925 4
imp 1875 1926
imp 1927 4
imp 1928 4
imp 152 1929
imp 1930 4
imp 1931 4
all 1932
imp 1933 4
imp 1934 4
all 1935
imp 1936 4
imp 1937 4
all 1938
imp 1939 4
imp 1940 4
imp 58 1941
imp 1942 4
imp 1827 1943
imp 1812 1944
imp 656 1945
all 1946
all 1947
all 1948
= 122 232
imp 1950 4
all 1951
imp 1952 4
* 121 27
s 1954
= 167 1955
imp 1956 4
all 1957
imp 1958 4
* 1 1955
+ 1960 88
= 820 1961
imp 1962 4
all 1963
imp 1964 4
imp 1965 4
imp 1959 1966
imp 1967 4
* 121 46
s 1969
= 11 1970
imp 1971 4
all 1972
imp 1973 4
* 1 1970
+ 1975 9
= 20 1976
imp 1977 4
all 1978
imp 1979 4
imp 1980 4
imp 1974 1981
imp 1982 4
* 121 183
s 1984
= 19 1985
imp 1986 4
all 1987
imp 1988 4
* 1 1985
+ 1990 17
= 39 1991
imp 1992 4
all 1993
imp 1994 4
imp 1995 4
imp 1989 1996
imp 1997 4
* 121 678
s 1999
= 38 2000
imp 2001 4
all 2002
imp 2003 4
* 1 2000
+ 2005 0
= 123 2006
imp 2007 4
all 2008
imp 2009 4
imp 2010 4
imp 2004 2011
imp 2012 4
imp 2013 885
imp 1998 2014
imp 1983 2015
imp 1968 2016
imp 819 2017
imp 1953 2018
all 2019
all 2020
all 2021
all 2022
all 2023
imp 1949 2024
imp 1797 2025
* 10 27
s 2027
= 19 2028
imp 2029 4
all 2030
imp 2031 4
* 1 2028
+ 2033 17
= 820 2034
imp 2035 4
all 2036
imp 2037 4
imp 2038 4
imp 2032 2039
imp 2040 4
= 38 1647
imp 2042 4
all 2043
imp 2044 4
+ 1652 0
= 20 2046
imp 2047 4
all 2048
imp 2049 4
imp 2050 4
imp 2045 2051
imp 2052 4
* 121 210
s 2054
= 19 2055
imp 2056 4
all 2057
imp 2058 4
v n24
* 1 2055
+ 2061 17
= 2060 2062
imp 2063 4
all 2064
imp 2065 4
imp 2066 4
imp 2059 2067
imp 2068 4
imp 2069 508
imp 2070 4
imp 2071 4
all 2072
imp 2073 4
imp 2074 4
all 2075
imp 2076 4
imp 2077 536
imp 2078 4
imp 2079 4
imp 202 2080
imp 2081 4
imp 2082 4
all 2083
imp 2084 4
imp 2085 4
all 2086
imp 2087 4
imp 187 2088
all 2089
imp 2090 4
imp 182 2091
imp 2092 4
imp 2093 4
imp 165 2094
imp 2095 4
imp 2096 4
all 2097
imp 2098 4
imp 2099 4
all 2100
imp 2101 4
imp 573 1712
imp 2103 4
imp 2104 4
imp 165 2105
imp 2106 4
imp 2107 4
all 2108
imp 2109 4
imp 2110 4
all 2111
imp 2112 4
imp 2113 626
imp 2114 4
imp 2115 4
imp 2102 2116
imp 2117 4
imp 2118 4
imp 152 2119
imp 2120 4
imp 2121 4
all 2122
imp 2123 4
imp 2124 4
all 2125
imp 2126 4
imp 2127 4
all 2128
imp 2129 4
imp 2130 4
imp 58 2131
imp 2132 4
imp 2053 2133
imp 2041 2134
imp 16 2135
all 2136
all 2137
all 2138
= 19 1662
imp 2140 4
all 2141
imp 2142 4
+ 1667 17
= 39 2144
imp 2145 4
all 2146
imp 2147 4
imp 2148 4
imp 2143 2149
imp 2150 4
= 123 680
imp 2152 4
all 2153
imp 2154 4
imp 2155 4
imp 677 2156
imp 2157 4
imp 182 1760
imp 2159 4
imp 2160 4
imp 165 2161
imp 2162 4
imp 2163 4
all 2164
imp 2165 4
imp 2166 4
all 2167
imp 2168 4
= 688 745
imp 2170 4
all 2171
imp 2172 4
imp 2173 4
imp 743 2174
imp 2175 4
imp 2176 508
imp 2177 4
imp 2178 4
all 2179
imp 2180 4
imp 2181 4
all 2182
imp 2183 4
imp 2184 536
imp 2185 4
imp 2186 4
imp 202 2187
imp 2188 4
imp 2189 4
all 2190
imp 2191 4
imp 2192 4
all 2193
imp 2194 4
imp 187 2195
all 2196
imp 2197 4
imp 573 2198
imp 2199 4
imp 2200 4
imp 165 2201
imp 2202 4
imp 2203 4
all 2204
imp 2205 4
imp 2206 4
all 2207
imp 2208 4
imp 2209 626
imp 2210 4
imp 2211 4
imp 2169 2212
imp 2213 4
imp 2214 4
imp 152 2215
imp 2216 4
imp 2217 4
all 2218
imp 2219 4
imp 2220 4
all 2221
imp 2222 4
imp 2223 4
all 2224
imp 2225 4
imp 2226 4
imp 58 2227
imp 2228 4
imp 2158 2229
imp 2151 2230
imp 656 2231
all 2232
all 2233
all 2234
= 167 1877
imp 2236 4
all 2237
imp 2238 4
+ 1882 88
= 737 2240
imp 2241 4
all 2242
imp 2243 4
imp 2244 4
imp 2239 2245
imp 2246 4
= 11 1955
imp 2248 4
all 2249
imp 2250 4
+ 1960 9
= 820 2252
imp 2253 4
all 2254
imp 2255 4
imp 2256 4
imp 2251 2257
imp 2258 4
= 19 1970
imp 2260 4
all 2261
imp 2262 4
+ 1975 17
= 20 2264
imp 2265 4
all 2266
imp 2267 4
imp 2268 4
imp 2263 2269
imp 2270 4
= 39 873
imp 2272 4
all 2273
imp 2274 4
imp 2275 4
imp 871 2276
imp 2277 4
imp 2278 885
imp 2271 2279
imp 2259 2280
imp 2247 2281
imp 819 2282
imp 815 2283
all 2284
all 2285
all 2286
all 2287
all 2288
imp 2235 2289
imp 2139 2290
all 2291
all 2292
* 10 820
s 2294
= 19 2295
imp 2296 4
all 2297
imp 2298 4
* 1 2295
+ 2300 17
= 385 2301
imp 2302 4
all 2303
imp 2304 4
imp 2305 4
imp 2299 2306
imp 2307 4
= 38 22
imp 2309 4
all 2310
imp 2311 4
+ 28 0
= 27 2313
imp 2314 4
all 2315
imp 2316 4
imp 2317 4
imp 2312 2318
imp 2319 4
* 121 2060
s 2321
= 19 2322
imp 2323 4
all 2324
imp 2325 4
* 1 2322
+ 2327 17
= 340 2328
imp 2329 4
all 2330
imp 2331 4
imp 2332 4
imp 2326 2333
imp 2334 4
imp 2335 508
imp 2336 4
imp 2337 4
all 2338
imp 2339 4
imp 2340 4
all 2341
imp 2342 4
imp 2343 536
imp 2344 4
imp 2345 4
imp 202 2346
imp 2347 4
imp 2348 4
all 2349
imp 2350 4
imp 2351 4
all 2352
imp 2353 4
imp 187 2354
all 2355
imp 2356 4
imp 182 2357
imp 2358 4
imp 2359 4
imp 165 2360
imp 2361 4
imp 2362 4
all 2363
imp 2364 4
imp 2365 4
all 2366
imp 2367 4
imp 573 550
imp 2369 4
imp 2370 4
imp 165 2371
imp 2372 4
imp 2373 4
all 2374
imp 2375 4
imp 2376 4
all 2377
imp 2378 4
imp 2379 626
imp 2380 4
imp 2381 4
imp 2368 2382
imp 2383 4
imp 2384 4
imp 152 2385
imp 2386 4
imp 2387 4
all 2388
imp 2389 4
imp 2390 4
all 2391
imp 2392 4
imp 2393 4
all 2394
imp 2395 4
imp 2396 4
imp 58 2397
imp 2398 4
imp 2320 2399
imp 2308 2400
imp 16 2401
all 2402
all 2403
all 2404
imp 1604 788
imp 2406 4
imp 2407 4
imp 152 2408
imp 2409 4
imp 2410 4
all 2411
imp 2412 4
imp 2413 4
all 2414
imp 2415 4
imp 2416 4
all 2417
imp 2418 4
imp 2419 4
imp 58 2420
imp 2421 4
imp 687 2422
imp 1581 2423
imp 656 2424
all 2425
all 2426
all 2427
= 167 739
imp 2429 4
all 2430
imp 2431 4
+ 744 88
= 321 2433
imp 2434 4
all 2435
imp 2436 4
imp 2437 4
imp 2432 2438
imp 2439 4
= 11 822
imp 2441 4
all 2442
imp 2443 4
+ 827 9
= 385 2445
imp 2446 4
all 2447
imp 2448 4
imp 2449 4
imp 2444 2450
imp 2451 4
= 19 837
imp 2453 4
all 2454
imp 2455 4
+ 842 17
= 27 2457
imp 2458 4
all 2459
imp 2460 4
imp 2461 4
imp 2456 2462
imp 2463 4
imp 2464 886
imp 2452 2465
imp 2440 2466
imp 819 2467
imp 815 2468
all 2469
all 2470
all 2471
all 2472
all 2473
imp 2428 2474
imp 2405 2475
all 2476
all 2477
all 2478
* 10 385
s 2480
= 19 2481
imp 2482 4
all 2483
imp 2484 4
* 1 2481
+ 2486 17
= 737 2487
imp 2488 4
all 2489
imp 2490 4
imp 2491 4
imp 2485 2492
imp 2493 4
= 38 2028
imp 2495 4
all 2496
imp 2497 4
+ 2033 0
= 820 2499
imp 2500 4
all 2501
imp 2502 4
imp 2503 4
imp 2498 2504
imp 2505 4
* 121 340
s 2507
= 19 2508
imp 2509 4
all 2510
imp 2511 4
v n26
* 1 2508
+ 2514 17
= 2513 2515
imp 2516 4
all 2517
imp 2518 4
imp 2519 4
imp 2512 2520
imp 2521 4
imp 2522 508
imp 2523 4
imp 2524 4
all 2525
imp 2526 4
imp 2527 4
all 2528
imp 2529 4
imp 2530 536
imp 2531 4
imp 2532 4
imp 202 2533
imp 2534 4
imp 2535 4
all 2536
imp 2537 4
imp 2538 4
all 2539
imp 2540 4
imp 187 2541
all 2542
imp 2543 4
imp 182 2544
imp 2545 4
imp 2546 4
imp 165 2547
imp 2548 4
imp 2549 4
all 2550
imp 2551 4
imp 2552 4
all 2553
imp 2554 4
imp 573 2091
imp 2556 4
imp 2557 4
imp 165 2558
imp 2559 4
imp 2560 4
all 2561
imp 2562 4
imp 2563 4
all 2564
imp 2565 4
imp 2566 626
imp 2567 4
imp 2568 4
imp 2555 2569
imp 2570 4
imp 2571 4
imp 152 2572
imp 2573 4
imp 2574 4
all 2575
imp 2576 4
imp 2577 4
all 2578
imp 2579 4
imp 2580 4
all 2581
imp 2582 4
imp 2583 4
imp 58 2584
imp 2585 4
imp 2506 2586
imp 2494 2587
imp 16 2588
all 2589
all 2590
all 2591
= 20 664
imp 2593 4
all 2594
imp 2595 4
imp 2596 4
imp 662 2597
imp 2598 4
= 203 696
imp 2600 4
all 2601
imp 2602 4
imp 2603 4
imp 694 2604
imp 2605 4
imp 2606 508
imp 2607 4
imp 2608 4
all 2609
imp 2610 4
imp 2611 4
all 2612
imp 2613 4
imp 2614 536
imp 2615 4
imp 2616 4
imp 202 2617
imp 2618 4
imp 2619 4
all 2620
imp 2621 4
imp 2622 4
all 2623
imp 2624 4
imp 187 2625
all 2626
imp 2627 4
imp 182 2628
imp 2629 4
imp 2630 4
imp 165 2631
imp 2632 4
imp 2633 4
all 2634
imp 2635 4
imp 2636 4
all 2637
imp 2638 4
imp 2639 788
imp 2640 4
imp 2641 4
imp 152 2642
imp 2643 4
imp 2644 4
all 2645
imp 2646 4
imp 2647 4
all 2648
imp 2649 4
imp 2650 4
all 2651
imp 2652 4
imp 2653 4
imp 58 2654
imp 2655 4
imp 687 2656
imp 2599 2657
imp 656 2658
all 2659
all 2660
all 2661
= 167 1829
imp 2663 4
all 2664
imp 2665 4
+ 1834 88
= 688 2667
imp 2668 4
all 2669
imp 2670 4
imp 2671 4
imp 2666 2672
imp 2673 4
= 11 1877
imp 2675 4
all 2676
imp 2677 4
+ 1882 9
= 737 2679
imp 2680 4
all 2681
imp 2682 4
imp 2683 4
imp 2678 2684
imp 2685 4
= 820 858
imp 2687 4
all 2688
imp 2689 4
imp 2690 4
imp 856 2691
imp 2692 4
imp 2693 886
imp 2686 2694
imp 2674 2695
imp 819 2696
imp 815 2697
all 2698
all 2699
all 2700
all 2701
all 2702
imp 2662 2703
imp 2592 2704
all 2705
all 2706
all 2707
all 2708
* 10 737
s 2710
= 19 2711
imp 2712 4
all 2713
imp 2714 4
* 1 2711
+ 2716 17
= 321 2717
imp 2718 4
all 2719
imp 2720 4
imp 2721 4
imp 2715 2722
imp 2723 4
= 38 2295
imp 2725 4
all 2726
imp 2727 4
+ 2300 0
= 385 2729
imp 2730 4
all 2731
imp 2732 4
imp 2733 4
imp 2728 2734
imp 2735 4
* 121 2513
s 2737
= 19 2738
imp 2739 4
all 2740
imp 2741 4
v n27
* 1 2738
+ 2744 17
= 2743 2745
imp 2746 4
all 2747
imp 2748 4
imp 2749 4
imp 2742 2750
imp 2751 4
imp 2752 508
imp 2753 4
imp 2754 4
all 2755
imp 2756 4
imp 2757 4
all 2758
imp 2759 4
imp 2760 536
imp 2761 4
imp 2762 4
imp 202 2763
imp 2764 4
imp 2765 4
all 2766
imp 2767 4
imp 2768 4
all 2769
imp 2770 4
imp 187 2771
all 2772
imp 2773 4
imp 182 2774
imp 2775 4
imp 2776 4
imp 165 2777
imp 2778 4
imp 2779 4
all 2780
imp 2781 4
imp 2782 4
all 2783
imp 2784 4
imp 573 2357
imp 2786 4
imp 2787 4
imp 165 2788
imp 2789 4
imp 2790 4
all 2791
imp 2792 4
imp 2793 4
all 2794
imp 2795 4
imp 2796 626
imp 2797 4
imp 2798 4
imp 2785 2799
imp 2800 4
imp 2801 4
imp 152 2802
imp 2803 4
imp 2804 4
all 2805
imp 2806 4
imp 2807 4
all 2808
imp 2809 4
imp 2810 4
all 2811
imp 2812 4
imp 2813 4
imp 58 2814
imp 2815 4
imp 2736 2816
imp 2724 2817
imp 16 2818
all 2819
all 2820
all 2821
= 167 690
imp 2823 4
all 2824
imp 2825 4
+ 695 88
= 231 2827
imp 2828 4
all 2829
imp 2830 4
imp 2831 4
imp 2826 2832
imp 2833 4
= 11 739
imp 2835 4
all 2836
imp 2837 4
+ 744 9
= 321 2839
imp 2840 4
all 2841
imp 2842 4
imp 2843 4
imp 2838 2844
imp 2845 4
imp 2846 887
imp 2834 2847
imp 819 2848
imp 815 2849
all 2850
all 2851
all 2852
all 2853
all 2854
imp 811 2855
imp 2822 2856
all 2857
all 2858
all 2859
all 2860
all 2861
* 10 321
s 2863
= 19 2864
imp 2865 4
all 2866
imp 2867 4
* 1 2864
+ 2869 17
= 688 2870
imp 2871 4
all 2872
imp 2873 4
imp 2874 4
imp 2868 2875
imp 2876 4
= 737 48
imp 2878 4
all 2879
imp 2880 4
imp 2881 4
imp 45 2882
imp 2883 4
* 121 2743
s 2885
= 19 2886
imp 2887 4
all 2888
imp 2889 4
v n28
* 1 2886
+ 2892 17
= 2891 2893
imp 2894 4
all 2895
imp 2896 4
imp 2897 4
imp 2890 2898
imp 2899 4
imp 2900 508
imp 2901 4
imp 2902 4
all 2903
imp 2904 4
imp 2905 4
all 2906
imp 2907 4
imp 2908 536
imp 2909 4
imp 2910 4
imp 202 2911
imp 2912 4
imp 2913 4
all 2914
imp 2915 4
imp 2916 4
all 2917
imp 2918 4
imp 187 2919
all 2920
imp 2921 4
imp 182 2922
imp 2923 4
imp 2924 4
imp 165 2925
imp 2926 4
imp 2927 4
all 2928
imp 2929 4
imp 2930 4
all 2931
imp 2932 4
= 2513 581
imp 2934 4
all 2935
imp 2936 4
imp 2937 4
imp 579 2938
imp 2939 4
imp 2940 508
imp 2941 4
imp 2942 4
all 2943
imp 2944 4
imp 2945 4
all 2946
imp 2947 4
imp 2948 536
imp 2949 4
imp 2950 4
imp 202 2951
imp 2952 4
imp 2953 4
all 2954
imp 2955 4
imp 2956 4
all 2957
imp 2958 4
imp 187 2959
all 2960
imp 2961 4
imp 573 2962
imp 2963 4
imp 2964 4
imp 165 2965
imp 2966 4
imp 2967 4
all 2968
imp 2969 4
imp 2970 4
all 2971
imp 2972 4
imp 2973 626
imp 2974 4
imp 2975 4
imp 2933 2976
imp 2977 4
imp 2978 4
imp 152 2979
imp 2980 4
imp 2981 4
all 2982
imp 2983 4
imp 2984 4
all 2985
imp 2986 4
imp 2987 4
all 2988
imp 2989 4
imp 2990 4
imp 58 2991
imp 2992 4
imp 2884 2993
imp 2877 2994
imp 16 2995
all 2996
all 2997
all 2998
= 167 1725
imp 3000 4
all 3001
imp 3002 4
+ 1730 88
= 337 3004
imp 3005 4
all 3006
imp 3007 4
imp 3008 4
imp 3003 3009
imp 3010 4
= 688 843
imp 3012 4
all 3013
imp 3014 4
imp 3015 4
imp 841 3016
imp 3017 4
imp 3018 887
imp 3011 3019
imp 819 3020
imp 815 3021
all 3022
all 3023
all 3024
all 3025
all 3026
imp 811 3027
imp 2999 3028
all 3029
all 3030
all 3031
all 3032
all 3033
all 3034
* 10 688
s 3036
= 19 3037
imp 3038 4
all 3039
imp 3040 4
* 1 3037
+ 3042 17
= 231 3043
imp 3044 4
all 3045
imp 3046 4
imp 3047 4
imp 3041 3048
imp 3049 4
* 121 2891
s 3051
= 19 3052
imp 3053 4
all 3054
imp 3055 4
v n29
* 1 3052
+ 3058 17
= 3057 3059
imp 3060 4
all 3061
imp 3062 4
imp 3063 4
imp 3056 3064
imp 3065 4
imp 3066 508
imp 3067 4
imp 3068 4
all 3069
imp 3070 4
imp 3071 4
all 3072
imp 3073 4
imp 3074 536
imp 3075 4
imp 3076 4
imp 202 3077
imp 3078 4
imp 3079 4
all 3080
imp 3081 4
imp 3082 4
all 3083
imp 3084 4
imp 187 3085
all 3086
imp 3087 4
imp 182 3088
imp 3089 4
imp 3090 4
imp 165 3091
imp 3092 4
imp 3093 4
all 3094
imp 3095 4
imp 3096 4
all 3097
imp 3098 4
imp 3099 629
imp 3100 4
imp 3101 4
imp 152 3102
imp 3103 4
imp 3104 4
all 3105
imp 3106 4
imp 3107 4
all 3108
imp 3109 4
imp 3110 4
all 3111
imp 3112 4
imp 3113 4
imp 58 3114
imp 3115 4
imp 55 3116
imp 3050 3117
imp 16 3118
all 3119
all 3120
all 3121
= 167 575
imp 3123 4
all 3124
imp 3125 4
+ 580 88
= 220 3127
imp 3128 4
all 3129
imp 3130 4
imp 3131 4
imp 3126 3132
imp 3133 4
imp 3134 888
imp 819 3135
imp 815 3136
all 3137
all 3138
all 3139
all 3140
all 3141
imp 811 3142
imp 3122 3143
all 3144
all 3145
all 3146
all 3147
all 3148
all 3149
all 3150
= 337 29
imp 3152 4
all 3153
imp 3154 4
imp 3155 4
imp 26 3156
imp 3157 4
v n30
= 3159 212
imp 3160 4
all 3161
imp 3162 4
imp 3163 4
imp 209 3164
imp 3165 4
imp 3166 508
imp 3167 4
imp 3168 4
all 3169
imp 3170 4
imp 3171 4
all 3172
imp 3173 4
imp 3174 536
imp 3175 4
imp 3176 4
imp 202 3177
imp 3178 4
imp 3179 4
all 3180
imp 3181 4
imp 3182 4
all 3183
imp 3184 4
imp 187 3185
all 3186
imp 3187 4
imp 182 3188
imp 3189 4
imp 3190 4
imp 165 3191
imp 3192 4
imp 3193 4
all 3194
imp 3195 4
imp 3196 4
all 3197
imp 3198 4
imp 3199 629
imp 3200 4
imp 3201 4
imp 152 3202
imp 3203 4
imp 3204 4
all 3205
imp 3206 4
imp 3207 4
all 3208
imp 3209 4
imp 3210 4
all 3211
imp 3212 4
imp 3213 4
imp 58 3214
imp 3215 4
imp 55 3216
imp 3158 3217
imp 16 3218
all 3219
all 3220
all 3221
= 203 828
imp 3223 4
all 3224
imp 3225 4
imp 3226 4
imp 826 3227
imp 3228 4
imp 3229 888
imp 819 3230
imp 815 3231
all 3232
all 3233
all 3234
all 3235
all 3236
imp 811 3237
imp 3222 3238
all 3239
all 3240
all 3241
all 3242
all 3243
all 3244
all 3245
all 3246
mp 908 1072 1072
spec 907 678 3248
spec 3247 228 3249
spec 3151 12 3250
spec 3035 88 3251
spec 2862 9 3252
spec 2709 17 3253
spec 2479 0 3254
spec 2293 1 3255
spec 899 910 3256
spec 2026 910 3257
mp 1641 3258 1072
mp 1097 3259 1072
spec 1569 20 3260
spec 1503 46 3261
spec 1429 39 3262
spec 1353 183 3263
spec 1276 123 3264
spec 7 910 1072
mp 1199 3265 3266
mp 1199 3267 3266
mp 1194 3268 1072
mp 1178 3269 1072
mp 1113 3270 1072
mp 1129 3271 1072
intro 3272
mp 1129 1072 1072
intro 3274
intro 3275
mp 1131 1072 3276
intro 3277
dne 3278
mp 1129 3273 3279
intro 3280
mp 1113 1072 1072
intro 3282
intro 3283
mp 1131 1072 3284
intro 3285
dne 3286
mp 1113 3281 3287
intro 3288
mp 1132 1072 1072
intro 3290
intro 3291
mp 1134 1072 3292
intro 3293
dne 3294
mp 1132 3289 3295
intro 3296
mp 1097 1072 1072
intro 3298
intro 3299
mp 1134 1072 3300
intro 3301
dne 3302
mp 1097 3297 3303
intro 3304
mp 1135 3305 1072
mp 1162 1072 3306
intro 3307
gen 3308
mp 1137 1072 3309
intro 3310
dne 3311
mp 1158 1072 3312
intro 3313
gen 3314
mp 1140 1072 3315
intro 3316
dne 3317
mp 1154 1072 3318
intro 3319
gen 3320
mp 1143 1072 3321
intro 3322
dne 3323
mp 1150 1072 3324
intro 3325
gen 3326
mp 1146 1072 3327
intro 3328
dne 3329
intro 3330
mp 1054 1072 1072
intro 3332
intro 3333
mp 1056 1072 3334
intro 3335
dne 3336
mp 1054 3331 3337
intro 3338
mp 1037 1072 1072
intro 3340
intro 3341
mp 1056 1072 3342
intro 3343
dne 3344
mp 1037 3339 3345
intro 3346
mp 1057 1072 1072
intro 3348
intro 3349
mp 1059 1072 3350
intro 3351
dne 3352
mp 1057 3347 3353
intro 3354
mp 1020 1072 1072
intro 3356
intro 3357
mp 1059 1072 3358
intro 3359
dne 3360
mp 1020 3355 3361
intro 3362
mp 1060 3363 1072
mp 1088 1072 3364
intro 3365
gen 3366
mp 1062 1072 3367
intro 3368
dne 3369
mp 1084 1072 3370
intro 3371
gen 3372
mp 1065 1072 3373
intro 3374
dne 3375
mp 1080 1072 3376
intro 3377
gen 3378
mp 1068 1072 3379
intro 3380
dne 3381
mp 1076 1072 3382
intro 3383
gen 3384
mp 1071 1072 3385
intro 3386
dne 3387
intro 3388
intro 3389
gen 3390
gen 3391
gen 3392
gen 3393
gen 3394
intro 3395
intro 3396
intro 1072
mp 909 3397 3398
intro 3399
+ 1 57
= 3401 1
spec 5 57 1072
add0 1
law 3404
mp 3402 3403 3405
intro 3406
gen 3407
mp 8 3400 3408"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
