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
= 24 6
imp 25 8
all 26
imp 27 8
+ 13 22
= 12 29
imp 30 8
all 31
imp 32 8
imp 33 8
imp 28 34
imp 35 8
s 4
+ 37 2
= 38 0
imp 39 8
all 40
imp 41 8
s 12
+ 43 2
v n4
* 23 45
s 46
= 44 47
imp 48 8
all 49
imp 50 8
v n5
* 2 47
+ 53 12
= 52 54
imp 55 8
all 56
imp 57 8
imp 58 8
imp 51 59
imp 60 8
s 52
v n10
* 62 63
s 64
= 44 65
imp 66 8
all 67
imp 68 8
v n11
* 2 65
+ 71 12
= 70 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 69 77
imp 78 8
s 1
+ 80 2
= 81 6
imp 82 8
all 83
imp 84 8
+ 13 1
= 12 86
imp 87 8
all 88
imp 89 8
imp 90 8
imp 85 91
imp 92 8
v n17
= 44 94
imp 95 8
all 96
imp 97 8
* 43 22
s 99
= 38 100
imp 101 8
all 102
imp 103 8
* 2 100
+ 105 4
= 45 106
imp 107 8
all 108
imp 109 8
imp 110 8
imp 104 111
imp 112 8
* 43 4
s 114
+ 115 2
s 43
* 117 22
s 118
= 116 119
imp 120 8
all 121
imp 122 8
* 2 119
+ 124 114
= 45 125
imp 126 8
all 127
imp 128 8
imp 129 8
imp 123 130
imp 131 8
imp 113 132
imp 98 133
all 134
all 135
v n6
s 137
+ 138 2
v n15
s 140
* 141 4
s 142
= 139 143
imp 144 8
all 145
imp 146 8
* 2 143
+ 148 137
= 12 149
imp 150 8
all 151
imp 152 8
imp 153 8
imp 147 154
imp 155 8
imp 156 8
imp 136 157
imp 158 8
imp 159 8
imp 93 160
imp 161 8
imp 162 8
all 163
imp 164 8
imp 165 8
all 166
imp 167 8
v n13
s 169
= 44 170
imp 171 8
all 172
imp 173 8
imp 174 133
all 175
all 176
+ 62 2
s 70
s 179
* 180 4
s 181
= 178 182
imp 183 8
all 184
imp 185 8
* 2 182
+ 187 52
= 12 188
imp 189 8
all 190
imp 191 8
imp 192 8
imp 186 193
imp 194 8
imp 195 8
imp 177 196
imp 197 8
imp 198 8
imp 93 199
imp 200 8
imp 201 8
all 202
imp 203 8
imp 204 8
all 205
imp 206 8
= 12 0
= 4 0
imp 208 209
= 3 22
imp 211 8
all 212
imp 213 8
= 38 45
imp 215 8
all 216
imp 217 8
* 22 12
+ 219 2
= 220 45
imp 221 8
imp 218 222
imp 223 8
imp 224 8
all 225
imp 226 8
imp 214 227
imp 228 8
imp 210 229
imp 230 8
s 170
+ 232 2
v n9
= 233 234
imp 235 8
all 236
imp 237 8
= 2 0
imp 238 239
+ 234 2
= 241 170
imp 242 8
all 243
imp 244 8
v n12
+ 246 22
v n16
s 248
= 247 249
v n21
s 251
= 44 252
imp 253 8
all 254
imp 255 8
imp 256 133
all 257
all 258
v n19
s 260
s 261
* 262 4
s 263
= 178 264
imp 265 8
all 266
imp 267 8
* 2 264
+ 269 52
= 12 270
imp 271 8
all 272
imp 273 8
imp 274 8
imp 268 275
imp 276 8
imp 277 8
imp 259 278
imp 279 8
imp 280 8
imp 93 281
imp 282 8
imp 283 8
all 284
imp 285 8
imp 286 8
all 287
imp 288 8
s 45
+ 290 2
= 291 143
imp 292 8
all 293
imp 294 8
+ 148 45
= 12 296
imp 297 8
all 298
imp 299 8
imp 300 8
imp 295 301
imp 302 8
imp 303 8
imp 136 304
imp 305 8
imp 306 8
imp 93 307
imp 308 8
imp 309 8
all 310
imp 311 8
imp 312 8
all 313
imp 314 8
v n8
= 44 316
imp 317 8
all 318
imp 319 8
imp 320 133
all 321
all 322
* 138 4
s 324
= 24 325
imp 326 8
all 327
imp 328 8
* 2 325
+ 330 22
= 12 331
imp 332 8
all 333
imp 334 8
imp 335 8
imp 329 336
imp 337 8
imp 338 8
imp 323 339
imp 340 8
imp 341 8
imp 93 342
imp 343 8
imp 344 8
all 345
imp 346 8
imp 347 8
all 348
imp 349 8
* 4 2
* 351 45
= 352 12
imp 353 8
imp 350 354
imp 355 8
imp 356 8
imp 315 357
imp 358 8
imp 359 8
imp 289 360
imp 361 8
imp 362 8
imp 250 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
imp 371 8
all 372
imp 373 8
imp 374 8
all 375
imp 376 8
imp 245 377
imp 378 8
imp 240 379
imp 380 8
= 45 351
imp 382 8
imp 381 383
imp 384 8
imp 385 8
imp 231 386
imp 387 8
imp 388 8
imp 207 389
imp 390 8
imp 391 8
imp 168 392
imp 393 8
imp 394 8
all 395
imp 396 8
imp 397 8
all 398
imp 399 8
imp 400 8
all 401
imp 402 8
imp 403 8
all 404
imp 405 8
* 2 4
= 12 407
imp 408 8
imp 406 409
imp 410 8
imp 411 8
imp 79 412
imp 413 8
imp 414 8
all 415
imp 416 8
imp 417 8
all 418
imp 419 8
+ 12 4
s 421
+ 422 2
s 23
* 424 45
s 425
= 423 426
imp 427 8
all 428
imp 429 8
* 2 426
+ 431 421
= 52 432
imp 433 8
all 434
imp 435 8
imp 436 8
imp 430 437
imp 438 8
imp 439 8
imp 420 440
imp 441 8
imp 442 8
imp 61 443
imp 444 8
imp 445 8
all 446
imp 447 8
imp 448 8
all 449
imp 450 8
imp 42 451
all 452
imp 453 8
imp 36 454
imp 455 8
imp 456 8
imp 21 457
imp 458 8
imp 459 8
all 460
imp 461 8
imp 462 8
all 463
imp 464 8
imp 465 239
all 466
all 467
all 468
all 469"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
+ 51 1
* 51 5
s 325
= 324 326
imp 327 89
all 328
imp 329 89
* 1 326
+ 331 0
= 17 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 330 337
imp 338 89
+ 229 1
= 340 326
imp 341 89
all 342
imp 343 89
+ 331 107
= 17 345
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
= 7 0
imp 353 89
all 354
imp 355 89
v n10
* 209 357
s 358
= 155 359
imp 360 89
all 361
imp 362 89
v n11
* 1 359
+ 365 17
= 364 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 363 371
imp 372 89
s 51
+ 374 1
= 375 326
imp 376 89
all 377
imp 378 89
+ 331 51
= 17 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 379 385
imp 386 89
v n17
= 155 388
imp 389 89
all 390
imp 391 89
* 154 5
s 393
+ 394 1
s 154
* 396 107
s 397
= 395 398
imp 399 89
all 400
imp 401 89
* 1 398
+ 403 393
= 122 404
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 275 411
imp 392 412
all 413
all 414
v n6
s 416
+ 417 1
v n15
s 419
* 420 5
s 421
= 418 422
imp 423 89
all 424
imp 425 89
* 1 422
+ 427 416
= 17 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 426 433
imp 434 89
imp 435 89
imp 415 436
imp 437 89
imp 438 89
imp 387 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
v n13
s 448
= 155 449
imp 450 89
all 451
imp 452 89
imp 453 412
all 454
all 455
+ 209 1
s 364
s 458
* 459 5
s 460
= 457 461
imp 462 89
all 463
imp 464 89
* 1 461
+ 466 208
= 17 467
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
imp 474 89
imp 456 475
imp 476 89
imp 477 89
imp 387 478
imp 479 89
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
= 17 0
= 5 0
imp 487 488
= 324 107
imp 490 89
all 491
imp 492 89
= 7 122
imp 494 89
all 495
imp 496 89
* 107 17
+ 498 1
= 499 122
imp 500 89
imp 497 501
imp 502 89
imp 503 89
all 504
imp 505 89
imp 493 506
imp 507 89
imp 489 508
imp 509 89
s 449
+ 511 1
v n9
= 512 513
imp 514 89
all 515
imp 516 89
imp 517 169
+ 513 1
= 519 449
imp 520 89
all 521
imp 522 89
v n12
+ 524 107
v n16
s 526
= 525 527
v n21
s 529
= 155 530
imp 531 89
all 532
imp 533 89
imp 534 412
all 535
all 536
v n19
s 538
s 539
* 540 5
s 541
= 457 542
imp 543 89
all 544
imp 545 89
* 1 542
+ 547 208
= 17 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
imp 555 89
imp 537 556
imp 557 89
imp 558 89
imp 387 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
= 207 422
imp 568 89
all 569
imp 570 89
+ 427 122
= 17 572
imp 573 89
all 574
imp 575 89
imp 576 89
imp 571 577
imp 578 89
imp 579 89
imp 415 580
imp 581 89
imp 582 89
imp 387 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 588 89
all 589
imp 590 89
v n8
= 155 592
imp 593 89
all 594
imp 595 89
imp 596 412
all 597
all 598
* 417 5
s 600
= 340 601
imp 602 89
all 603
imp 604 89
* 1 601
+ 606 107
= 17 607
imp 608 89
all 609
imp 610 89
imp 611 89
imp 605 612
imp 613 89
imp 614 89
imp 599 615
imp 616 89
imp 617 89
imp 387 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 623 89
all 624
imp 625 89
* 59 122
= 627 17
imp 628 89
imp 626 629
imp 630 89
imp 631 89
imp 591 632
imp 633 89
imp 634 89
imp 567 635
imp 636 89
imp 637 89
imp 528 638
imp 639 89
imp 640 89
all 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 649 89
all 650
imp 651 89
imp 523 652
imp 653 89
imp 518 654
imp 655 89
= 122 59
imp 657 89
imp 656 658
imp 659 89
imp 660 89
imp 510 661
imp 662 89
imp 663 89
imp 486 664
imp 665 89
imp 666 89
imp 447 667
imp 668 89
imp 669 89
all 670
imp 671 89
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
imp 678 89
all 679
imp 680 89
= 17 64
imp 682 89
imp 681 683
imp 684 89
imp 685 89
imp 373 686
imp 687 89
imp 688 89
all 689
imp 690 89
imp 691 89
all 692
imp 693 89
s 18
+ 695 1
s 229
* 697 122
s 698
= 696 699
imp 700 89
all 701
imp 702 89
* 1 699
+ 704 18
= 208 705
imp 706 89
all 707
imp 708 89
imp 709 89
imp 703 710
imp 711 89
imp 712 89
imp 694 713
imp 714 89
imp 715 89
imp 304 716
imp 717 89
imp 718 89
all 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 356 724
all 725
imp 726 89
imp 352 727
imp 728 89
imp 729 89
imp 339 730
imp 731 89
imp 732 89
all 733
imp 734 89
imp 735 89
all 736
hyp
* 51 17
s 739
= 207 740
imp 741 89
all 742
imp 743 89
* 1 740
+ 745 122
= 107 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 744 751
imp 752 89
= 7 740
imp 754 89
all 755
imp 756 89
+ 745 5
= 107 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 757 763
imp 764 89
= 107 1
imp 765 766
imp 753 767
* 51 107
s 769
= 155 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 17
= 122 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
= 7 770
imp 784 89
all 785
imp 786 89
+ 775 5
= 122 788
imp 789 89
all 790
imp 791 89
imp 792 89
imp 787 793
imp 794 89
imp 795 99
imp 783 796
all 797
= 416 297
imp 799 89
all 800
imp 801 89
imp 802 89
imp 295 803
imp 804 89
= 416 309
imp 806 89
all 807
imp 808 89
imp 809 89
imp 308 810
imp 811 89
imp 812 99
imp 805 813
all 814
all 815
all 816
spec 322 5 738
spec 817 1 818
spec 320 0 819
spec 798 17 820
spec 768 0 821
mp 352 822 738
mp 339 823 738
intro 824
mp 726 738 738
intro 826
intro 827
mp 728 738 828
intro 829
dne 830
mp 726 825 831
intro 832
mp 352 738 738
intro 834
intro 835
mp 728 738 836
intro 837
dne 838
mp 352 833 839
intro 840
mp 729 738 738
intro 842
intro 843
mp 731 738 844
intro 845
dne 846
mp 729 841 847
intro 848
mp 339 738 738
intro 850
intro 851
mp 731 738 852
intro 853
dne 854
mp 339 849 855
intro 856
mp 732 857 738
mp 487 738 858
intro 859
gen 860
mp 734 738 861
intro 862
dne 863
mp 488 738 864
intro 865
gen 866
mp 737 738 867
intro 868
dne 869
intro 870
gen 871
gen 872
gen 873
gen 874
intro 875
* 291 1
+ 877 5
= 878 208
imp 879 89
all 880
imp 881 89
imp 882 89
imp 308 883
imp 884 89
+ 877 17
= 886 208
imp 887 89
all 888
imp 889 89
imp 890 89
imp 295 891
imp 892 89
* 206 208
s 894
= 340 895
imp 896 89
all 897
imp 898 89
* 895 1
+ 900 107
= 901 416
imp 902 89
all 903
imp 904 89
imp 905 89
imp 899 906
imp 907 89
= 7 895
imp 909 89
all 910
imp 911 89
+ 900 5
= 913 416
imp 914 89
all 915
imp 916 89
imp 917 89
imp 912 918
imp 919 89
= 17 1
imp 920 921
imp 908 922
* 209 416
s 924
= 155 925
imp 926 89
all 927
imp 928 89
* 925 1
+ 930 17
v n7
= 931 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 929 937
imp 938 89
= 7 925
imp 940 89
all 941
imp 942 89
+ 930 5
= 944 932
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 951 99
imp 939 952
all 953
= 235 592
imp 955 89
all 956
imp 957 89
imp 958 89
imp 233 959
imp 960 89
= 247 592
imp 962 89
all 963
imp 964 89
imp 965 89
imp 246 966
imp 967 89
imp 968 99
imp 961 969
all 970
all 971
spec 259 122 738
spec 972 261 973
spec 954 5 974
spec 923 1 975
* 1 895
+ 977 5
= 416 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 912 983
imp 984 89
imp 985 920
* 154 416
s 987
= 7 988
imp 989 89
all 990
imp 991 89
* 1 988
+ 993 5
= 932 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 992 999
imp 1000 89
* 988 1
+ 1002 5
= 1003 932
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 992 1008
imp 1009 89
imp 1001 1010
all 1011
= 592 268
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 266 1017
imp 1018 89
= 277 592
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 266 1024
imp 1025 89
imp 1019 1026
all 1027
all 1028
spec 288 122 738
spec 1029 107 1030
spec 1012 17 1031
spec 986 5 1032
mp 304 1033 738
mp 893 976 1034
spec 986 1 1032
mp 316 1036 738
mp 885 1035 1037
intro 1038
intro 1039
gen 1040
gen 1041
gen 1042
gen 1043
gen 1044
mp 323 876 1045
intro 1046
mp 266 738 738
intro 1048
intro 1049
mp 274 738 1050
intro 1051
dne 1052
mp 266 738 1053
mp 272 738 738
intro 1055
intro 1056
mp 274 738 1057
intro 1058
dne 1059
spec 888 1 738
* 291 5
+ 1062 17
= 1063 1
= 1 208
refl 122
law 1066
subst 1065 122 268 738 1067
= 1063 42
= 877 296
spec 66 262 738
spec 1070 1 1071
refl 277
law 1073
subst 1069 276 267 1072 1074
subst 1064 268 122 1068 1075
mp 278 1061 1076
intro 1077
mp 890 738 1078
intro 1079
gen 1080
mp 271 1060 1081
intro 1082
dne 1083
mp 281 1054 1084
intro 1085
intro 1086
gen 1087
gen 1088
gen 1089
gen 1090
mp 289 1047 1091
intro 1092
imp 219 89
all 1094
= 107 17
+ 214 17
= 215 1097
+ 1 122
+ 1 107
= 1099 1100
= 122 107
imp 1101 1102
+ 1 208
= 1104 13
= 208 5
imp 1105 1106
all 1107
spec 46 107 738
spec 1108 17 1109
spec 1103 214 1110
* 209 17
+ 1112 122
= 1113 1
= 416 1
* 209 1
+ 1116 107
+ 1112 107
= 1117 1118
= 1 5
= 1 17
= 8 107
imp 1122 89
all 1123
imp 1124 89
imp 1125 921
imp 116 1126
spec 197 5 738
spec 1127 1 1128
= 340 209
imp 1130 89
all 1131
imp 1132 89
= 207 417
imp 1134 89
all 1135
imp 1136 89
* 209 5
+ 1138 107
= 1139 416
+ 1116 122
= 1141 416
imp 1142 182
imp 1140 1143
imp 1137 1144
s 932
= 457 1146
imp 1147 89
all 1148
imp 1149 89
+ 600 122
= 1151 932
* 417 1
+ 1153 208
= 1154 932
imp 1155 182
imp 1152 1156
imp 1150 1157
all 1158
s 592
= 418 1160
imp 1161 89
all 1162
imp 1163 89
* 1146 5
+ 1165 208
= 1166 592
* 1146 1
+ 1168 17
= 1169 592
imp 1170 182
imp 1167 1171
imp 1164 1172
all 1173
all 1174
s 513
= 207 1176
imp 1177 89
all 1178
imp 1179 89
* 1160 5
+ 1181 107
= 1182 513
* 1160 1
+ 1184 17
= 1185 513
imp 1186 182
imp 1183 1187
imp 1180 1188
all 1189
all 1190
all 1191
= 215 357
= 218 357
imp 1194 182
imp 1193 1195
imp 213 1196
all 1197
all 1198
all 1199
all 1200
spec 227 208 738
spec 1201 122 1202
spec 1192 17 1203
spec 1175 107 1204
spec 1159 1 1205
spec 1145 5 1206
mp 1133 1207 738
mp 219 1208 738
mp 216 1209 738
mp 103 1129 1210
= 457 417
imp 1212 89
all 1213
imp 1214 89
= 1113 416
= 1117 416
imp 1217 1125
imp 1216 1218
imp 1215 1219
= 418 1146
imp 1221 89
all 1222
imp 1223 89
+ 600 208
= 1225 932
+ 1153 122
= 1227 932
imp 1228 182
imp 1226 1229
imp 1224 1230
all 1231
+ 1146 1
= 1233 1160
imp 1234 89
all 1235
imp 1236 89
+ 1165 416
= 1238 592
imp 1239 1171
imp 1237 1240
all 1241
all 1242
spec 1192 107 1203
spec 1243 17 1244
spec 1232 5 1245
spec 1220 1 1246
mp 213 1247 738
mp 216 1248 738
mp 219 1249 738
mp 182 1211 1250
refl 5
law 1252
subst 1121 5 1 1251 1253
refl 1
law 1255
subst 1120 1 5 1254 1256
refl 1097
law 1258
subst 1119 5 1 1257 1259
= 1 1139
refl 218
law 1262
subst 1261 218 208 738 1263
subst 1115 218 1097 1260 1264
subst 1114 208 1097 1265 738
mp 1098 1111 1266
mp 1096 738 1267
intro 1268
gen 1269
mp 1095 738 1270
intro 1271
dne 1272
mp 37 738 1273
intro 1274
gen 1275
mp 238 738 1276
intro 1277
dne 1278
intro 1279
mp 251 738 738
intro 1281
intro 1282
mp 253 738 1283
intro 1284
dne 1285
mp 251 1280 1286
intro 1287
mp 246 738 738
intro 1289
intro 1290
mp 253 738 1291
intro 1292
dne 1293
mp 246 1288 1294
intro 1295
mp 254 1296 738
intro 1297
mp 239 738 738
intro 1299
intro 1300
mp 241 738 1301
intro 1302
dne 1303
mp 239 1298 1304
intro 1305
mp 233 738 738
intro 1307
intro 1308
mp 241 738 1309
intro 1310
dne 1311
mp 233 1306 1312
intro 1313
mp 242 1314 738
intro 1315
intro 1316
gen 1317
gen 1318
gen 1319
gen 1320
mp 260 1093 1321
intro 1322
s 1113
+ 1324 1
= 1325 1113
imp 1326 89
all 1327
imp 1328 89
spec 167 215 738
+ 1139 1
= 1331 1113
imp 1332 89
all 1333
imp 1334 89
= 1325 1139
imp 1336 89
all 1337
imp 1338 89
* 417 107
+ 1340 208
s 1341
+ 1342 1
* 417 17
+ 1344 122
= 1343 1345
imp 1346 89
all 1347
imp 1348 89
+ 1345 1
= 1350 5
imp 1351 89
all 1352
imp 1353 89
= 1343 5
imp 1355 89
all 1356
imp 1357 89
imp 1354 1358
imp 1349 1359
* 1146 122
+ 1361 416
s 1362
+ 1363 1
= 1364 17
imp 1365 89
all 1366
imp 1367 89
= 1364 5
imp 1369 89
all 1370
imp 1371 89
imp 103 1372
imp 1368 1373
all 1374
s 215
spec 120 1376 738
spec 1375 218 1377
spec 1360 215 1378
+ 1112 209
+ 1380 1
= 1381 1139
imp 1382 89
all 1383
imp 1384 89
= 1325 1380
imp 1386 89
all 1387
imp 1388 89
+ 1340 417
= 1343 1390
imp 1391 89
all 1392
imp 1393 89
+ 1390 1
= 1395 5
imp 1396 89
all 1397
imp 1398 89
imp 1399 1358
imp 1394 1400
+ 214 206
spec 1375 1402 1377
spec 1401 218 1403
+ 1112 206
+ 1405 1
= 1406 1380
imp 1407 89
all 1408
imp 1409 89
= 1325 1405
imp 1411 89
all 1412
imp 1413 89
+ 1340 209
= 1343 1415
imp 1416 89
all 1417
imp 1418 89
+ 1415 1
= 1420 5
imp 1421 89
all 1422
imp 1423 89
imp 1424 1358
imp 1419 1425
+ 214 229
spec 1375 1427 1377
spec 1426 1402 1428
= 1376 1427
= 1324 1
imp 1431 1358
spec 105 1376 738
spec 1432 1427 1433
= 1 1405
addS 214 107
law 1436
refl 1427
law 1438
subst 1435 1427 1376 1437 1439
mp 1430 1434 1440
mp 1414 1429 1441
+ 1112 1
= 1443 1112
imp 1444 89
all 1445
imp 1446 89
+ 1340 1
= 1448 1340
imp 1449 89
all 1450
imp 1451 89
= 457 5
imp 1453 89
all 1454
imp 1455 89
+ 1340 5
= 1420 1457
imp 1458 89
all 1459
imp 1460 89
imp 1456 1461
imp 1452 1462
+ 1361 1
= 1464 1361
imp 1465 89
all 1466
imp 1467 89
+ 1361 17
+ 1469 1
+ 1361 5
= 1470 1471
imp 1472 89
all 1473
imp 1474 89
imp 103 1475
imp 1468 1476
all 1477
* 1160 208
+ 1479 1
= 1480 107
imp 1481 89
all 1482
imp 1483 89
+ 1479 17
+ 1485 1
= 1486 130
imp 1487 89
all 1488
imp 1489 89
imp 103 1490
imp 1484 1491
all 1492
all 1493
spec 139 214 738
spec 1494 214 1495
spec 1478 229 1496
spec 1463 206 1497
spec 92 214 738
mp 1447 1498 1499
mp 213 1500 738
mp 1410 1442 1501
mp 1389 1404 1502
+ 1138 1
= 1504 1139
imp 1505 89
all 1506
imp 1507 89
= 1381 1138
imp 1509 89
all 1510
imp 1511 89
= 1395 1344
imp 1513 89
all 1514
imp 1515 89
+ 1344 1
= 1517 5
imp 1518 89
all 1519
imp 1520 89
imp 1521 1399
imp 1516 1522
+ 1361 1146
+ 1524 1
= 1525 17
imp 1526 89
all 1527
imp 1528 89
= 1525 5
imp 1530 89
all 1531
imp 1532 89
imp 103 1533
imp 1529 1534
all 1535
spec 120 1402 738
spec 1536 217 1537
spec 1523 218 1538
* 209 154
+ 1540 1
= 1541 1138
imp 1542 89
all 1543
imp 1544 89
= 1381 1540
imp 1546 89
all 1547
imp 1548 89
* 417 229
= 1395 1550
imp 1551 89
all 1552
imp 1553 89
+ 1550 1
= 1555 5
imp 1556 89
all 1557
imp 1558 89
imp 1559 1399
imp 1554 1560
* 206 6
spec 1536 1562 1537
spec 1561 217 1563
= 1402 1562
= 1380 1
imp 1566 1399
spec 105 1402 738
spec 1567 1562 1568
= 1 1540
mulS 206 5
law 1571
refl 1562
law 1573
subst 1570 1562 1402 1572 1574
mp 1565 1569 1575
mp 1549 1564 1576
= 457 209
imp 1578 89
all 1579
imp 1580 89
= 418 417
imp 1582 89
all 1583
imp 1584 89
= 340 5
imp 1586 89
all 1587
imp 1588 89
= 1555 600
imp 1590 89
all 1591
imp 1592 89
imp 1589 1593
imp 1585 1594
= 1233 1146
imp 1596 89
all 1597
imp 1598 89
* 1146 17
+ 1600 1
= 1601 1165
imp 1602 89
all 1603
imp 1604 89
imp 103 1605
imp 1599 1606
all 1607
+ 1160 1
= 1609 107
imp 1610 89
all 1611
imp 1612 89
* 1160 17
+ 1614 1
= 1615 143
imp 1616 89
all 1617
imp 1618 89
imp 103 1619
imp 1613 1620
all 1621
all 1622
spec 152 206 738
spec 1623 206 1624
spec 1608 6 1625
spec 1595 1 1626
spec 92 206 738
mp 1581 1627 1628
mp 190 1629 738
mp 1545 1577 1630
mp 1512 1539 1631
= 218 218
spec 1506 17 738
mp 1633 1634 1263
intro 1635
mp 1508 1632 1636
mp 1385 1503 1637
mp 1339 1379 1638
= 218 215
= 1139 1
imp 1641 1354
spec 105 218 738
spec 1642 215 1643
= 1 1113
refl 215
law 1646
subst 1645 215 208 738 1647
subst 1641 208 215 1648 738
mp 1640 1644 1649
mp 1335 1639 1650
mp 1329 1330 1651
intro 1652
imp 182 89
spec 204 1 738
spec 203 5 1655
mp 1654 1656 738
mp 190 1653 1657
intro 1658
dne 1659
intro 1660
intro 1661
intro 1662
gen 1663
gen 1664
gen 1665
gen 1666
gen 1667
gen 1668
mp 228 1323 1669
intro 1670
imp 1120 89
spec 193 1 738
spec 192 5 1673
imp 116 89
imp 1675 1125
spec 184 5 738
spec 1676 1 1677
mp 178 1678 738
mp 182 1674 1679
imp 921 116
spec 105 5 738
spec 1681 1 1682
subst 1120 1 5 738 1256
mp 99 1683 1684
mp 103 738 1685
intro 1686
mp 1672 1680 1687
intro 1688
gen 1689
gen 1690
mp 205 1671 1691
intro 1692
= 155 17
imp 1694 89
all 1695
imp 1696 89
spec 167 5 738
= 340 17
imp 1699 89
all 1700
imp 1701 89
imp 103 1589
imp 1702 1703
= 207 17
imp 1705 89
all 1706
imp 1707 89
= 207 5
imp 1709 89
all 1710
imp 1711 89
imp 103 1712
imp 1708 1713
all 1714
spec 120 6 738
spec 1715 1 1716
spec 1704 5 1717
imp 921 89
imp 1719 1589
imp 116 1720
spec 193 5 738
spec 1721 1 1722
mp 103 1723 738
mp 186 1724 738
mp 190 1718 1725
mp 182 1726 738
mp 1697 1698 1727
intro 1728
dne 1729
intro 1730
intro 1731
gen 1732
gen 1733
mp 198 1693 1734
intro 1735
spec 176 1 738
mp 170 1737 738
= 207 107
imp 1739 89
all 1740
imp 1741 89
spec 1740 1 738
+ 206 5
= 1744 1
= 1 107
= 1 128
refl 130
law 1748
subst 1747 130 17 738 1749
refl 17
law 1751
subst 1746 17 130 1750 1752
= 1744 123
subst 1121 5 171 738 1253
+ 51 1100
+ 107 171
+ 122 6
= 1 1758
= 1758 1
+ 107 324
+ 51 5
+ 122 1762
= 1763 1
+ 51 108
+ 122 5
+ 51 1766
= 1767 324
= 123 1099
spec 15 107 738
spec 1769 1 1770
refl 1765
law 1772
subst 1768 108 1100 1771 1773
+ 122 324
+ 51 123
= 1775 1776
+ 208 8
+ 208 1
+ 5 1779
= 1778 1780
all 1781
spec 34 107 738
spec 1782 51 1783
spec 1777 1 1784
subst 1764 1765 1756 1774 1785
= 1758 123
= 6 1
+ 1 51
spec 15 1 738
spec 14 51 1790
+ 5 51
= 1 1792
= 1792 1
+ 1 0
s 1795
+ 5 0
s 1797
= 1798 171
add0 1
law 1800
refl 1796
law 1802
subst 1799 1795 1 1801 1803
addS 1 0
law 1805
subst 1794 1796 171 1804 1806
refl 1789
law 1808
subst 1793 1789 171 1807 1809
subst 1788 1789 324 1791 1810
refl 1757
law 1812
subst 1787 171 324 1811 1813
subst 1760 1761 1756 1786 1814
subst 1759 1757 1756 1815 1813
+ 51 107
+ 1817 1
+ 51 122
+ 1819 5
= 1820 1
+ 1819 1
= 1822 1776
+ 1762 1
+ 51 8
= 1824 1825
all 1826
spec 23 51 738
spec 1827 107 1828
spec 1823 1 1829
subst 1821 1765 1756 1774 1830
= 1744 13
= 206 1
+ 107 51
spec 1769 51 1770
+ 122 51
= 1 1836
= 1836 1
+ 107 0
s 1839
+ 122 0
s 1841
= 1842 171
add0 107
law 1844
refl 1840
law 1846
subst 1843 1839 107 1845 1847
addS 107 0
law 1849
subst 1838 1840 229 1848 1850
refl 1834
law 1852
subst 1837 1834 229 1851 1853
subst 1833 1834 1817 1835 1854
refl 340
law 1856
subst 1832 229 1817 1855 1857
subst 1745 1818 1756 1831 1858
subst 1745 1756 1757 1816 1859
subst 1754 171 5 1755 1860
subst 1745 130 17 1753 1861
mp 1699 1743 1862
intro 1863
mp 1742 738 1864
intro 1865
gen 1866
mp 174 1738 1867
intro 1868
dne 1869
mp 1702 738 1870
intro 1871
= 107 108
subst 1120 1 0 738 1256
= 1 1839
+ 17 0
add0 17
law 1877
refl 1876
law 1879
subst 1875 1876 17 1878 1880
subst 1873 0 1 1874 1881
subst 766 25 5 738 1882
mp 37 738 1883
intro 1884
dne 1885
mp 1702 738 1886
intro 1887
mp 170 1872 1888
intro 1889
dne 1890
mp 1702 738 1891
intro 1892
gen 1893
mp 102 738 1894
intro 1895
dne 1896
intro 1897
intro 1898
gen 1899
gen 1900
mp 194 1736 1901
intro 1902
imp 190 89
= 8 154
imp 1905 89
all 1906
imp 1907 89
imp 1904 1908
all 1909
imp 184 1910
all 1911
imp 97 89
= 8 0
imp 1914 89
all 1915
imp 1916 89
imp 1913 1917
all 1918
ind 184
spec 97 1 738
mp 97 738 1921
intro 1922
dne 1923
intro 1924
gen 1925
mp 1919 1920 1926
= 25 229
imp 1928 89
all 1929
imp 1930 89
= 8 206
imp 1932 89
all 1933
imp 1934 89
spec 161 1 738
spec 160 17 1936
= 123 5
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
= 8 122
imp 1943 89
all 1944
imp 1945 89
imp 1942 1946
spec 1947 1 738
= 207 6
imp 1949 89
all 1950
imp 1951 89
imp 1941 1952
spec 161 17 738
spec 1953 1 1954
mp 116 1955 738
subst 1712 171 5 1755 1956
mp 1702 738 1957
intro 1958
mp 1675 1948 1959
mp 1125 1937 1960
subst 1935 171 5 1755 1961
mp 1931 738 1962
intro 1963
gen 1964
mp 174 1738 1965
intro 1966
dne 1967
mp 1908 738 1968
intro 1969
= 8 229
imp 1971 89
all 1972
imp 1973 89
spec 97 6 738
subst 1974 0 1 1874 1975
mp 1908 738 1976
intro 1977
mp 170 1970 1978
intro 1979
dne 1980
intro 1981
gen 1982
intro 1983
gen 1984
mp 1912 1927 1985
mp 185 1903 1986
intro 1987
= 171 0
imp 1989 89
= 6 171
imp 1991 89
all 1992
imp 1993 89
imp 1990 1994
imp 176 1995
all 1996
= 0 0
imp 1998 89
= 0 171
imp 2000 89
all 2001
imp 2002 89
imp 1999 2003
ind 176
refl 0
law 2006
mp 1998 738 2007
intro 2008
dne 2009
intro 2010
mp 2004 2005 2011
= 171 171
spec 1992 1 738
refl 171
law 2015
mp 2013 2014 2016
intro 2017
intro 2018
intro 2019
gen 2020
mp 1997 2012 2021
mp 177 1988 2022
intro 2023
nz 1
law 2025
+ 5 171
= 2027 1797
+ 1 6
= 2029 1795
= 6 0
imp 2030 2031
+ 1 154
= 2033 13
= 154 5
imp 2034 2035
all 2036
spec 46 171 738
spec 2037 0 2038
spec 2032 5 2039
+ 17 6
= 2041 1
+ 154 5
= 2043 1
= 1 1876
add0 5
law 2046
refl 1797
law 2048
subst 2045 1797 5 2047 2049
subst 2044 5 1797 2050 738
+ 51 13
= 1 2043
+ 51 17
+ 2054 5
= 2055 1
+ 51 18
= 2057 324
= 25 42
spec 15 5 738
spec 2059 1 2060
refl 1825
law 2062
subst 2058 8 13 2061 2063
+ 2054 1
+ 51 25
= 2065 2066
spec 1827 5 1828
spec 2067 1 2068
subst 2056 1825 2052 2064 2069
= 2043 13
= 154 1
spec 2059 51 2060
+ 17 51
= 1 2074
= 2074 1
s 1876
= 2077 171
refl 1798
law 2079
subst 2078 1797 5 2047 2080
addS 5 0
law 2082
subst 2076 1798 6 2081 2083
refl 1792
law 2085
subst 2075 1792 6 2084 2086
subst 2072 1792 1762 2073 2087
refl 7
law 2089
subst 2071 6 1762 2088 2090
subst 2044 1824 2052 2070 2091
subst 2053 7 2052 2092 2090
+ 5 324
+ 17 1762
= 2095 1
+ 17 324
= 2097 2066
+ 107 8
+ 5 108
= 2099 2100
all 2101
spec 34 5 738
spec 2102 51 2103
spec 2098 1 2104
subst 2096 1825 2052 2064 2105
= 2041 25
refl 2027
law 2108
subst 2107 171 324 1811 2109
subst 2042 2094 2052 2106 2110
subst 2042 2052 7 2093 2111
subst 2042 7 1797 2051 2112
mp 2028 2040 2113
mp 1989 2026 2114
mp 89 738 2115
intro 2116
gen 2117
mp 165 738 2118
intro 2119
dne 2120
intro 2121
gen 2122
mp 168 2024 2123
intro 2124
= 340 154
imp 2126 89
all 2127
imp 2128 89
spec 2127 1 738
+ 229 5
= 2131 171
= 1 130
refl 25
law 2134
subst 2133 25 5 738 2135
subst 1121 5 25 2136 1253
= 2131 1
+ 51 42
s 25
s 130
= 1 2141
= 2141 1
+ 42 51
+ 5 107
+ 2145 51
= 2146 1
+ 1 2054
= 2094 1825
spec 34 1 738
spec 33 51 2150
spec 2149 17 2151
+ 1 2074
+ 5 1834
= 2154 8
= 108 1100
spec 15 17 738
spec 2156 51 2157
refl 2153
law 2159
subst 2155 2074 2054 2158 2160
+ 2145 1
= 2162 2100
spec 23 1 738
spec 22 17 2164
spec 2163 51 2165
subst 2147 2153 2148 2161 2166
subst 2147 2148 2139 2152 2167
s 42
= 1 2146
+ 42 0
s 2171
+ 2145 0
s 2173
= 2174 171
add0 42
law 2176
refl 2172
law 2178
subst 2175 2171 42 2177 2179
addS 42 0
law 2181
subst 2147 2172 2169 2180 2182
refl 2144
law 2184
subst 2170 2144 2169 2183 2185
= 2141 171
spec 2156 1 2157
refl 2140
law 2189
subst 2187 25 42 2188 2190
subst 2143 2169 2144 2186 2191
subst 2143 2144 2139 2168 2192
subst 2142 2140 2139 2193 2190
+ 1817 5
= 2195 1
+ 51 130
= 2197 324
refl 2066
law 2199
subst 2198 25 42 2188 2200
= 1818 1765
spec 1827 17 1828
spec 2202 1 2203
subst 2196 2066 2139 2201 2204
= 2131 13
= 229 1
= 1 1834
= 1834 1
= 1840 171
refl 2077
law 2211
subst 2210 1876 17 1878 2212
addS 17 0
law 2214
subst 2209 2077 154 2213 2215
refl 2074
law 2217
subst 2208 2074 154 2216 2218
subst 2207 2074 2054 2158 2219
refl 155
law 2221
subst 2206 154 2054 2220 2222
subst 2138 2065 2139 2205 2223
subst 2138 2139 2140 2194 2224
subst 2132 25 5 2137 2225
mp 156 2130 2226
intro 2227
mp 2129 738 2228
intro 2229
gen 2230
mp 102 738 2231
intro 2232
dne 2233
intro 2234
gen 2235
gen 2236
mp 162 2125 2237
intro 2238
* 208 107
+ 2240 1
= 2241 141
imp 2242 89
all 2243
imp 2244 89
* 416 122
+ 2246 1
= 2247 2240
imp 2248 89
all 2249
imp 2250 89
* 5 107
* 122 1
+ 2252 2253
+ 2240 2254
= 2255 141
spec 2249 2254 738
* 17 122
+ 2258 64
+ 2246 2259
* 1 107
= 2260 2261
+ 208 5
+ 416 17
= 1 2264
refl 2263
law 2266
subst 2265 2263 122 738 2267
subst 1065 122 2263 2268 1067
* 2264 5
+ 2258 2270
+ 2246 2271
* 2264 1
= 2272 2273
= 1 1766
refl 108
law 2276
subst 2275 108 17 738 2277
subst 1746 17 108 2278 1752
= 2272 1
* 1 208
* 107 208
+ 2252 2282
+ 2281 2283
+ 64 2284
* 2263 108
* 2264 1766
= 1 2287
= 2287 1
+ 5 208
* 2290 1100
+ 17 416
+ 5 122
* 2292 2293
= 2294 1
+ 64 2252
+ 2281 2282
+ 2296 2297
* 5 17
+ 2299 2258
* 5 416
* 122 416
+ 2301 2302
+ 2300 2303
= 2304 1
+ 2252 2297
+ 64 2306
+ 2258 2303
+ 2299 2308
+ 2299 1
= 2309 2310
+ 2301 1
+ 2258 2312
+ 2258 1
+ 2301 2314
= 2313 2315
+ 2282 8
+ 2282 1
+ 5 2318
= 2317 2319
all 2320
spec 34 2252 738
spec 2321 2281 2322
spec 2316 2282 2323
refl 2307
law 2325
subst 2311 2306 2284 2324 2326
+ 2300 1
+ 2299 2314
= 2328 2329
* 17 107
+ 2331 5
+ 2332 1
+ 2331 8
= 2333 2334
all 2335
spec 23 64 738
spec 2336 2252 2337
spec 2330 2297 2338
subst 2305 2307 2285 2327 2339
* 5 1100
* 208 1100
+ 2341 2342
* 17 2293
* 416 2293
+ 2344 2345
= 2346 1
+ 2296 2342
+ 2300 2345
= 2349 2328
= 2345 1
* 208 1
+ 2352 2240
* 416 5
+ 2354 2246
= 2355 1
+ 2281 2240
+ 2301 2246
= 2358 2312
* 416 1
* 1 416
= 2360 2361
spec 66 208 738
spec 2362 107 2363
refl 2357
law 2365
subst 2359 2240 2282 2364 2366
+ 1 2246
= 2355 2368
spec 2362 1 2363
refl 2353
law 2371
subst 2369 2352 2281 2370 2372
subst 2356 2357 2297 2367 2373
* 416 8
+ 2354 2360
= 2375 2376
* 932 8
* 932 5
* 932 1
+ 2379 2380
= 2378 2381
all 2382
spec 74 208 738
spec 2383 1 2384
spec 2377 107 2385
subst 2351 2353 2297 2374 2386
refl 2348
law 2388
subst 2350 2342 2297 2387 2389
+ 1 2345
= 2346 2391
= 2344 1
+ 59 2252
+ 69 2258
+ 1 2258
= 2395 2396
* 1 17
= 70 2398
spec 66 5 738
spec 2399 1 2400
refl 2394
law 2402
subst 2397 59 64 2401 2403
* 107 8
* 107 1
+ 143 2406
= 2405 2407
all 2408
spec 74 5 738
spec 2409 1 2410
spec 72 107 2411
subst 2393 2394 2296 2404 2412
refl 2343
law 2414
subst 2392 2341 2296 2413 2415
subst 2347 2348 2298 2390 2416
* 2292 1
+ 70 2360
= 2418 2419
* 130 1
+ 2406 59
= 2421 2422
all 2423
spec 80 5 738
spec 2424 208 2425
spec 2420 1100 2426
subst 2295 2343 2298 2417 2427
subst 2295 2298 2285 2340 2428
* 2290 108
* 2292 1766
= 2431 2418
refl 2430
law 2433
subst 2432 108 1100 1771 2434
* 1 1766
= 2287 2436
+ 416 1
+ 1 416
= 2438 2439
spec 15 208 738
spec 2440 5 2441
refl 2286
law 2443
subst 2437 2263 2290 2442 2444
subst 2289 2430 2291 2435 2445
subst 2289 2291 2285 2429 2446
subst 2288 2286 2285 2447 2444
+ 2281 2252
+ 64 2449
+ 2282 2450
+ 2301 2258
+ 2299 2452
+ 2302 2453
= 2454 1
+ 2282 2449
+ 64 2456
+ 2302 2452
+ 2299 2458
= 2459 2310
= 2458 1
+ 2282 2252
+ 2281 2462
+ 2302 2258
+ 2301 2464
= 2465 2312
+ 2302 1
+ 1 2302
= 2467 2468
spec 15 2282 738
spec 2469 2252 2470
refl 2463
law 2472
subst 2466 2462 2283 2471 2473
+ 2302 2312
+ 2301 2467
= 2475 2476
* 208 932
+ 2478 8
+ 2478 1
+ 5 2480
= 2479 2481
all 2482
spec 34 2282 738
spec 2483 2281 2484
spec 2477 2252 2485
subst 2461 2463 2284 2474 2486
refl 2457
law 2488
subst 2460 2456 2284 2487 2489
+ 2302 2310
+ 2299 2467
= 2491 2492
spec 2483 64 2484
spec 2493 2449 2494
subst 2455 2457 2285 2490 2495
* 2263 1
+ 2252 2497
+ 2282 2498
+ 2302 2271
= 2500 2467
= 2271 1
+ 64 2281
+ 2252 2503
+ 2299 2301
+ 2258 2505
= 2506 1
+ 2252 2281
+ 64 2508
+ 2258 2301
+ 2299 2510
= 2511 2310
= 2314 2396
spec 15 2252 738
spec 2513 2281 2514
refl 2509
law 2516
subst 2512 2508 2449 2515 2517
+ 2258 2310
= 2519 2329
spec 2321 64 2322
spec 2520 2281 2521
subst 2507 2509 2450 2518 2522
= 2271 2314
= 2270 1
* 2290 1
* 2292 5
= 2527 1
+ 59 2352
+ 69 2354
= 2530 1
+ 64 2352
+ 2299 2354
= 2533 2310
refl 2532
law 2535
subst 2534 2352 2281 2370 2536
+ 1 2354
= 2530 2538
refl 2529
law 2540
subst 2539 59 64 2401 2541
subst 2531 2532 2503 2537 2542
spec 2420 1 2426
subst 2528 2529 2503 2543 2544
= 2270 64
refl 2497
law 2547
subst 2546 2263 2290 2442 2548
subst 2525 2526 2503 2545 2549
refl 2498
law 2551
subst 2524 2497 2503 2550 2552
subst 2502 2504 2450 2523 2553
refl 2499
law 2555
subst 2501 2498 2450 2554 2556
+ 1 2271
= 2272 2558
+ 2240 2498
refl 2560
law 2561
subst 2559 2240 2282 2364 2562
subst 2280 2499 2451 2557 2563
subst 2280 2451 2285 2496 2564
subst 2280 2285 2286 2448 2565
subst 2274 108 17 2279 2566
subst 2262 2263 122 2269 2567
mp 2256 2257 2568
intro 2569
mp 2251 738 2570
intro 2571
gen 2572
mp 111 738 2573
intro 2574
dne 2575
mp 2245 738 2576
intro 2577
gen 2578
mp 126 738 2579
intro 2580
dne 2581
intro 2582
intro 2583
gen 2584
gen 2585
gen 2586
gen 2587
mp 153 2239 2588
intro 2589
+ 208 107
+ 2591 1
= 2592 128
imp 2593 89
all 2594
imp 2595 89
+ 416 122
+ 2597 1
= 2598 2591
imp 2599 89
all 2600
imp 2601 89
+ 2591 8
= 2603 128
spec 2600 8 738
+ 2597 18
= 2606 1100
+ 2264 1
= 2606 2608
= 2606 1
+ 107 208
+ 5 2611
+ 1 2612
+ 2263 108
+ 2264 1766
= 1 2615
= 2615 1
+ 2290 1100
+ 2292 2293
= 2619 1
+ 1 2611
+ 5 2621
spec 2102 1 2103
spec 32 2611 2623
+ 208 1100
+ 5 2625
+ 416 2293
+ 17 2627
= 2628 25
= 2627 1
+ 1 2591
+ 5 2597
= 2632 8
spec 2440 107 2441
refl 2631
law 2635
subst 2633 2591 2611 2634 2636
+ 416 8
+ 5 2438
= 2638 2639
+ 932 8
+ 932 1
+ 5 2642
= 2641 2643
all 2644
spec 34 208 738
spec 2645 1 2646
spec 2640 107 2647
subst 2630 2631 2621 2637 2648
refl 2626
law 2650
subst 2629 2625 2621 2649 2651
+ 2292 1
+ 17 2438
= 2653 2654
+ 130 1
= 2656 2099
all 2657
spec 23 5 738
spec 2658 208 2659
spec 2655 1100 2660
subst 2620 2626 2622 2652 2661
subst 2620 2622 2613 2624 2662
+ 2290 108
+ 2292 1766
= 2665 2653
refl 2664
law 2667
subst 2666 108 1100 1771 2668
+ 1 1766
= 2615 2670
refl 2614
law 2672
subst 2671 2263 2290 2442 2673
subst 2617 2664 2618 2669 2674
subst 2617 2618 2613 2663 2675
subst 2616 2614 2613 2676 2673
+ 2611 13
+ 122 416
+ 5 17
+ 2679 2680
= 2681 1
+ 1 2290
+ 107 2683
+ 5 2292
+ 122 2685
= 2686 1
+ 107 2290
+ 1 2688
+ 122 2292
+ 5 2690
= 2691 8
+ 122 25
+ 17 123
= 2693 2694
spec 1782 5 1783
spec 2695 208 2696
refl 2689
law 2698
subst 2692 2688 2612 2697 2699
+ 122 8
+ 5 123
= 2701 2702
spec 1782 1 1783
spec 2703 2290 2704
subst 2687 2689 2613 2700 2705
+ 208 13
+ 107 2707
+ 416 2680
+ 122 2709
= 2710 123
= 2709 1
+ 1 2263
+ 5 2264
= 2714 8
refl 2713
law 2716
subst 2715 2263 2290 2442 2717
spec 2640 5 2647
subst 2712 2713 2683 2718 2719
refl 2708
law 2721
subst 2711 2707 2683 2720 2722
+ 2679 1
+ 122 2438
= 2724 2725
+ 2263 1
= 2727 1778
all 2728
spec 23 107 738
spec 2729 208 2730
spec 2726 13 2731
subst 2682 2708 2684 2723 2732
subst 2682 2684 2613 2706 2733
+ 2611 8
+ 2679 18
= 2736 2724
refl 2735
law 2738
subst 2737 8 13 2061 2739
+ 1 18
= 2606 2741
refl 2603
law 2743
subst 2742 2591 2611 2634 2744
subst 2610 2735 2678 2740 2745
subst 2610 2678 2613 2734 2746
subst 2610 2613 2614 2677 2747
subst 2609 108 17 2279 2748
subst 2607 2263 122 2269 2749
mp 2604 2605 2750
intro 2751
mp 2602 738 2752
intro 2753
gen 2754
mp 111 738 2755
intro 2756
dne 2757
mp 2596 738 2758
intro 2759
gen 2760
mp 126 738 2761
intro 2762
dne 2763
intro 2764
intro 2765
gen 2766
gen 2767
gen 2768
gen 2769
mp 140 2590 2770
intro 2771
= 123 17
imp 2773 89
all 2774
imp 2775 89
= 1779 107
imp 2777 89
all 2778
imp 2779 89
= 2701 17
spec 2778 8 738
+ 208 18
= 2783 1
= 2783 13
= 1 122
+ 208 17
= 1 2787
refl 1766
law 2789
subst 2788 1766 107 738 2790
refl 107
law 2792
subst 2786 107 1766 2791 2793
+ 1 2293
+ 1766 1
+ 2787 5
= 1 2797
= 2797 1
+ 2293 1
+ 17 208
+ 2801 5
= 2802 1
+ 5 1099
spec 32 122 2623
+ 17 2263
= 2806 25
= 1779 1104
spec 15 122 738
spec 2808 1 2809
refl 2702
law 2811
subst 2807 123 1099 2810 2812
+ 2801 1
+ 17 1779
= 2814 2815
spec 2658 122 2659
spec 2816 1 2817
subst 2803 2702 2804 2813 2818
subst 2803 2804 2795 2805 2819
= 2797 13
spec 2808 5 2809
refl 2796
law 2823
subst 2821 1766 2293 2822 2824
subst 2799 2800 2795 2820 2825
subst 2798 2796 2795 2826 2824
+ 122 13
+ 208 2680
= 2829 1
+ 5 2787
= 2831 8
refl 2670
law 2833
subst 2832 1766 2293 2822 2834
all 2640
spec 34 122 738
spec 2836 1 2837
spec 1781 5 2838
subst 2830 2670 2795 2835 2839
= 2783 1779
refl 2701
law 2842
subst 2841 8 13 2061 2843
subst 2784 2828 2795 2840 2844
subst 2784 2795 2796 2827 2845
subst 2785 1766 107 2794 2846
subst 2784 108 17 2279 2847
mp 2781 2782 2848
intro 2849
mp 2780 738 2850
intro 2851
gen 2852
mp 111 738 2853
intro 2854
dne 2855
mp 2776 738 2856
intro 2857
gen 2858
mp 111 738 2859
intro 2860
dne 2861
intro 2862
intro 2863
gen 2864
gen 2865
gen 2866
mp 121 2772 2867
intro 2868
= 1797 1
spec 101 0 738
= 1876 1
subst 2872 5 1 738 2047
mp 2870 2871 2873
intro 2874
intro 2875
gen 2876
gen 2877
mp 106 2869 2878
intro 2879
spec 95 1 738
spec 3 1 738
mp 3 2881 2882
intro 2883
gen 2884
mp 98 2880 2885
intro 2886
= 1795 1
spec 90 0 738
mp 2888 2889 1801
intro 2890
gen 2891
mp 93 2887 2892
intro 2893
* 69 171
* 5 171
* 17 2896
= 2895 2897
imp 84 2898
all 2899
* 59 0
* 1 0
* 5 2902
= 2901 2903
ind 84
* 69 0
= 2906 1
= 0 1
* 5 0
* 17 0
= 2910 70
= 1 2909
mul0 1
law 2913
refl 2902
law 2915
subst 2912 2902 0 2914 2916
refl 2909
law 2918
subst 2911 0 2902 2917 2919
= 1 2910
mul0 5
law 2922
subst 2921 2909 0 2923 2919
subst 2908 2909 2903 2920 2924
mul0 59
law 2926
subst 2907 0 2903 2925 2927
mp 2904 2905 2928
* 498 6
= 2930 1
+ 82 69
* 498 5
+ 2933 498
= 2934 1
+ 83 69
* 107 69
+ 2937 498
= 2938 1
+ 59 5
* 17 2940
+ 69 17
* 107 2942
= 2943 2406
* 17 6
= 1 2945
mulS 5 1
law 2947
refl 2896
law 2949
subst 2946 2896 2940 2948 2950
refl 2941
law 2952
subst 2944 2940 2896 2951 2953
= 1 2943
+ 69 1
* 107 2956
+ 2937 2406
= 2957 2958
* 122 8
* 122 5
+ 2961 2253
= 2960 2962
all 2963
spec 74 17 738
spec 2964 59 2965
spec 2959 5 2966
subst 2955 2941 2936 2967 2953
subst 2939 2941 2897 2954 2968
+ 1 498
= 2934 2970
refl 2932
law 2972
subst 2971 82 83 738 2973
subst 2935 2936 2897 2969 2974
mulS 69 1
law 2976
subst 2931 2932 2897 2975 2977
intro 2978
gen 2979
mp 2900 2929 2980
gen 2981
gen 2982
mp 87 2894 2983
intro 2984
+ 107 17
* 2986 5
= 2987 1
* 1 18
* 5 2986
= 2990 1
+ 2398 64
+ 2252 2299
= 2993 1
+ 70 64
+ 143 2299
+ 143 1
= 2996 2997
spec 66 1 738
spec 65 5 2999
refl 2995
law 3001
subst 2998 64 59 3000 3002
+ 1 2299
= 2993 3004
spec 65 17 2999
refl 2992
law 3007
subst 3005 2398 70 3006 3008
subst 2994 2995 77 3003 3009
* 5 108
+ 2252 59
= 3011 3012
spec 74 1 738
spec 73 17 3014
spec 3013 5 3015
subst 2991 2992 77 3010 3016
* 2986 1
* 1 2986
= 3018 3019
spec 66 18 738
spec 3020 1 3021
subst 2988 2989 77 3017 3022
gen 3023
gen 3024
gen 3025
mp 81 2985 3026
intro 3027
* 17 2027
* 17 171
+ 69 3030
= 3029 3031
imp 72 3032
all 3033
* 5 1795
+ 59 2909
= 3035 3036
ind 72
* 17 1797
= 3039 1
= 69 1
+ 59 0
+ 69 0
= 3043 2956
refl 3042
law 3045
subst 3044 0 2909 2924 3046
= 1 3043
add0 59
law 3049
subst 3048 3042 59 3050 3046
subst 3041 3042 3036 3047 3051
= 3039 70
refl 3035
law 3054
subst 3053 1795 1 1801 3055
subst 3040 59 3036 3052 3056
mp 3037 3038 3057
* 107 2041
= 3059 1
* 17 9
* 107 695
= 3062 1
+ 68 17
* 107 18
+ 3065 107
= 3066 1
+ 71 17
+ 498 143
+ 3069 107
= 3070 1
+ 70 17
+ 69 3072
+ 143 107
+ 498 3074
= 3075 499
* 107 6
= 1 3077
mulS 17 1
law 3079
refl 3030
law 3081
subst 3078 3030 3072 3080 3082
refl 3073
law 3084
subst 3076 3072 3030 3083 3085
+ 3069 1
+ 498 2997
= 3087 3088
* 122 107
+ 3090 5
+ 3091 1
+ 3090 8
= 3092 3093
all 3094
spec 23 69 738
spec 3095 70 3096
spec 3089 17 3097
subst 3071 3073 3031 3086 3098
= 3066 1100
refl 3064
law 3101
subst 3100 68 71 738 3102
subst 3067 3068 3031 3099 3103
mulS 17 8
law 3105
subst 3063 3064 3031 3104 3106
= 3059 2406
addS 5 1
law 3109
refl 3029
law 3111
subst 3108 2027 9 3110 3112
subst 3060 3061 3031 3107 3113
intro 3114
gen 3115
mp 3034 3058 3116
gen 3117
gen 3118
mp 75 3028 3119
intro 3120
* 171 5
= 2896 3122
imp 65 3123
all 3124
= 2902 48
ind 65
= 2909 1
* 0 5
= 1 3129
spec 49 1 738
refl 48
law 3132
subst 3130 48 0 3131 3133
subst 3128 0 48 3134 2914
mp 3126 3127 3135
= 2945 1
= 2942 1
+ 64 5
* 6 17
= 1 3140
spec 62 1 738
spec 61 5 3142
refl 3122
law 3144
subst 3141 3122 3139 3143 3145
= 2942 42
refl 2940
law 3148
subst 3147 59 64 738 3149
subst 3138 3139 3122 3146 3150
subst 3137 2940 3122 3151 2948
intro 3152
gen 3153
mp 3125 3136 3154
gen 3155
mp 67 3121 3156
intro 3157
* 6 171
+ 2896 171
= 3159 3160
imp 61 3161
all 3162
* 171 0
+ 2902 0
= 3164 3165
ind 61
* 6 0
= 3168 1
+ 2909 0
= 1 3170
add0 2902
law 3172
refl 3165
law 3174
subst 3171 3165 2902 3173 3175
subst 2908 2902 3165 3176 2917
mul0 171
law 3178
subst 3169 0 3165 3177 3179
mp 3166 3167 3180
* 154 6
= 3182 1
+ 58 6
+ 393 154
= 3185 1
+ 60 6
+ 69 5
+ 3188 154
= 3189 1
+ 60 5
s 3191
+ 3188 17
s 3193
= 3194 1
+ 2940 1
s 3196
+ 2942 5
s 3198
= 3199 1
+ 2940 171
+ 2942 6
= 3202 2029
refl 3201
law 3204
subst 3203 2940 2896 2951 3205
= 1 3202
addS 2940 1
law 3208
subst 3207 3201 3197 3209 3205
subst 3200 3201 3160 3206 3210
= 3194 171
+ 3188 1
+ 2956 5
= 3213 3214
+ 498 5
+ 3216 1
+ 499 5
= 3217 3218
all 3219
spec 29 59 738
spec 3220 1 3221
spec 3215 5 3222
refl 3192
law 3224
subst 3212 3191 3196 3223 3225
subst 3195 3197 3160 3211 3226
addS 60 5
law 3228
subst 3190 3192 3160 3227 3229
= 3185 2033
refl 3184
law 3232
subst 3231 58 60 738 3233
subst 3186 3187 3160 3230 3234
mulS 6 1
law 3236
subst 3183 3184 3160 3235 3237
intro 3238
gen 3239
mp 3163 3181 3240
gen 3241
mp 63 3158 3242
intro 3243
* 51 171
= 3245 171
imp 56 3246
all 3247
* 51 0
= 3249 0
ind 56
mul0 51
law 3252
mp 3250 3251 3253
* 51 6
= 3255 1
+ 55 51
+ 325 51
= 3258 1
+ 55 0
s 3260
+ 325 0
s 3262
= 3263 1
s 55
= 326 171
refl 3265
law 3267
subst 3266 55 1 738 3268
= 3263 171
add0 55
law 3271
refl 3261
law 3273
subst 3270 3260 55 3272 3274
subst 3264 3265 171 3269 3275
addS 55 0
law 3277
subst 3259 3261 171 3276 3278
mulS 51 1
law 3280
subst 3256 3257 171 3279 3281
intro 3282
gen 3283
mp 3248 3254 3284
mp 57 3244 3285
intro 3286
* 5 51
= 3288 1
+ 2902 1
+ 2909 5
= 3291 1
= 3291 13
refl 3290
law 3294
subst 3293 2902 0 2914 3295
subst 3292 2 1 2882 3296
mulS 1 0
law 3298
subst 3289 3290 1 3297 3299
gen 3300
mp 54 3287 3301
intro 3302
* 0 171
= 3304 0
imp 49 3305
all 3306
* 0 0
= 3308 0
ind 49
mul0 0
law 3311
mp 3309 3310 3312
* 0 6
= 3314 1
+ 48 0
+ 3129 0
= 3317 1
add0 48
law 3319
subst 3318 48 0 738 3320
mulS 0 1
law 3322
subst 3315 3316 0 3321 3323
intro 3324
gen 3325
mp 3307 3313 3326
mp 50 3303 3327
intro 3328
= 108 25
imp 3330 1096
= 123 8
= 122 5
imp 3332 3333
all 3334
spec 40 17 738
spec 3335 5 3336
spec 3331 1 3337
= 130 1
= 2145 1
spec 14 5 1790
subst 3340 13 8 3341 738
subst 3339 42 8 3342 2188
mp 36 3338 3343
intro 3344
gen 3345
gen 3346
gen 3347
mp 47 3329 3348
intro 3349
+ 17 171
= 3351 2027
imp 3352 37
imp 38 3353
all 3354
= 1797 1795
imp 3356 99
ind 38
subst 2872 1795 1 1801 738
subst 921 1797 1 3359 2050
intro 3360
mp 3357 3358 3361
= 2140 9
inj 25 8
law 3364
+ 107 6
= 3366 1
subst 3367 2027 9 3110 738
= 1 3366
addS 17 1
law 3370
refl 3351
law 3372
subst 3369 3351 2140 3371 3373
subst 2143 3351 9 3368 3374
mp 3363 3365 3375
mp 36 738 3376
intro 3377
intro 3378
gen 3379
mp 3355 3362 3380
gen 3381
gen 3382
mp 41 3350 3383
intro 3384
+ 107 18
= 3386 1
+ 2986 5
= 3388 1
+ 2680 1
+ 17 107
+ 3391 1
+ 17 108
= 3392 3393
spec 2658 17 2659
spec 3394 1 3395
= 3388 13
spec 2156 5 2157
refl 19
law 3399
subst 3397 18 2680 3398 3400
subst 3389 3390 31 3396 3401
= 1 3388
+ 2986 1
+ 107 25
= 3404 3405
= 2796 2701
all 3407
spec 23 17 738
spec 3408 5 3409
spec 3406 1 3410
subst 3403 19 20 3411 3400
subst 3387 19 31 3402 3412
gen 3413
gen 3414
gen 3415
mp 35 3385 3416
intro 3417
+ 17 13
+ 130 17
= 1 3420
spec 3408 1 3409
spec 2657 5 3422
refl 26
law 3424
subst 3421 26 3419 3423 3425
= 3386 108
refl 20
law 3428
subst 3427 8 13 2061 3429
subst 3387 3419 26 3426 3430
subst 3389 20 26 3431 3411
gen 3432
gen 3433
gen 3434
mp 30 3418 3435
intro 3436
+ 18 171
+ 17 2027
= 3438 3439
imp 21 3440
all 3441
+ 8 0
+ 5 1795
= 3443 3444
ind 21
+ 18 0
= 3447 1
= 18 25
= 1 1797
refl 1795
law 3451
subst 3450 1795 1 1801 3452
refl 8
law 3454
subst 3449 1 1795 3453 3455
add0 8
law 3457
subst 3448 8 3444 3456 3458
mp 3445 3446 3459
+ 2986 6
= 3461 1
s 19
s 3388
= 3464 1
s 20
s 3386
= 3467 1
+ 17 9
+ 107 695
= 3470 108
= 1 2041
subst 3472 2027 9 3110 2109
refl 3469
law 3474
subst 3471 9 2027 3473 3475
= 1 3470
addS 17 8
law 3478
subst 3477 3469 3466 3479 3475
subst 3468 3469 3439 3476 3480
= 3464 171
refl 3463
law 3483
subst 3482 19 20 738 3484
subst 3465 3466 3439 3481 3485
addS 18 1
law 3487
subst 3462 3463 3439 3486 3488
intro 3489
gen 3490
mp 3442 3460 3491
gen 3492
gen 3493
mp 24 3437 3494
intro 3495
+ 171 5
= 2027 3497
imp 14 3498
all 3499
= 1795 2
ind 14
+ 0 5
= 1 3503
refl 2
law 3505
subst 3504 2 1 2882 3506
subst 2870 1 2 3507 1801
mp 3501 3502 3508
= 695 1
s 13
+ 6 17
= 1 3512
spec 11 1 738
spec 10 5 3514
refl 3497
law 3516
subst 3513 3497 3511 3515 3517
= 695 171
refl 9
law 3520
subst 3519 8 13 738 3521
subst 3510 3511 3497 3518 3522
subst 2042 9 3497 3523 3110
intro 3524
gen 3525
mp 3500 3509 3526
gen 3527
mp 16 3496 3528
intro 3529
+ 6 171
s 2027
= 3531 3532
imp 10 3533
all 3534
+ 171 0
= 3536 1796
ind 10
+ 6 0
= 3539 1
subst 1991 1 1795 3453 2016
add0 171
law 3542
subst 3540 171 1796 3541 3543
mp 3537 3538 3544
+ 154 6
= 3546 1
s 7
s 2043
= 3549 1
s 9
s 695
= 3552 171
refl 3551
law 3554
subst 3553 9 2027 3473 3555
= 3549 171
refl 3548
law 3558
subst 3557 7 9 738 3559
subst 3550 3551 3532 3556 3560
addS 6 1
law 3562
subst 3547 3548 3532 3561 3563
intro 3564
gen 3565
mp 3535 3545 3566
gen 3567
mp 12 3530 3568
intro 3569
+ 0 171
= 3571 171
imp 3 3572
all 3573
+ 0 0
= 3575 0
ind 3
add0 0
law 3578
mp 3576 3577 3579
+ 0 6
= 3581 1
s 2
s 3503
= 3584 171
refl 3583
law 3586
subst 3585 2 1 738 3587
addS 0 1
law 3589
subst 3582 3583 171 3588 3590
intro 3591
gen 3592
mp 3574 3580 3593
mp 4 3570 3594"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = 0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n6)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n12 = 0) → (n13 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n12) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n12) → False)) → False) → ((((n12 * n13) + n15) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ n2)) + n15) = n6) → False)) → False) → (n14 = 0)) → ((((∀ n15 : Nat, (((n6 + n15) = (Nat.succ n2)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n6 + n15) = (Nat.succ n2)) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ n2)) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n6) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n6) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n6) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n14) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n13 * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n8 = (n10 * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = 0)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n11)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n6))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n16))) + n12)))))))) ∧ ((((n12 = 0) → (n13 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n12)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n12)) ∧ (((n12 * n13) + n15) = n11))))) ∧ ((((∃ n15 : Nat, (((Nat.succ (Nat.succ n2)) + n15) = n6)) → (n14 = 0)) ∧ ((∃ n15 : Nat, ((n6 + n15) = (Nat.succ n2))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n6 + n15) = (Nat.succ n2)) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ n2))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n6)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n6) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n6) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n14) = n16))))))))))) ∧ (n10 = (n13 * n14)))))))))) ∧ (n8 = (n10 * n9)))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))))))) → (n3 = 0)))))) :=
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
