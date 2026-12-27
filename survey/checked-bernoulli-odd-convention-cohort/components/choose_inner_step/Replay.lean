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
v n2
+ 1 2
v n4
= 3 4
v n5
s 6
v n0
+ 7 8
= 9 4
bot
imp 10 11
all 12
imp 13 11
v n1
z
= 15 16
imp 14 17
+ 4 8
= 19 6
imp 20 11
all 21
imp 22 11
v n7
+ 24 0
v n8
= 25 26
s 16
s 28
+ 29 8
* 28 15
s 31
= 30 32
imp 33 11
all 34
imp 35 11
* 8 32
+ 37 28
= 2 38
imp 39 11
all 40
imp 41 11
imp 42 11
imp 36 43
imp 44 11
s 2
+ 46 8
v n13
= 47 48
imp 49 11
all 50
imp 51 11
s 15
+ 53 8
* 46 0
s 55
= 54 56
imp 57 11
all 58
imp 59 11
* 8 56
+ 61 15
= 4 62
imp 63 11
all 64
imp 65 11
imp 66 11
imp 60 67
imp 68 11
* 46 15
s 70
+ 71 8
s 46
* 73 0
s 74
= 72 75
imp 76 11
all 77
imp 78 11
* 8 75
+ 80 70
= 4 81
imp 82 11
all 83
imp 84 11
imp 85 11
imp 79 86
imp 87 11
imp 69 88
imp 52 89
all 90
all 91
v n11
s 93
* 94 15
s 95
= 9 96
imp 97 11
all 98
imp 99 11
* 8 96
+ 101 6
= 2 102
imp 103 11
all 104
imp 105 11
imp 106 11
imp 100 107
imp 108 11
imp 109 11
imp 92 110
imp 111 11
imp 112 11
imp 45 113
imp 114 11
imp 115 11
all 116
imp 117 11
imp 118 11
all 119
imp 120 11
v n12
= 47 122
imp 123 11
all 124
imp 125 11
imp 126 89
all 127
all 128
s 4
+ 130 8
v n10
s 132
* 133 15
s 134
= 131 135
imp 136 11
all 137
imp 138 11
* 8 135
+ 140 4
= 2 141
imp 142 11
all 143
imp 144 11
imp 145 11
imp 139 146
imp 147 11
imp 148 11
imp 129 149
imp 150 11
imp 151 11
imp 45 152
imp 153 11
imp 154 11
all 155
imp 156 11
imp 157 11
all 158
imp 159 11
= 47 26
imp 161 11
all 162
imp 163 11
imp 164 89
all 165
all 166
+ 1 8
v n6
s 169
* 170 15
s 171
= 168 172
imp 173 11
all 174
imp 175 11
* 8 172
+ 177 0
= 2 178
imp 179 11
all 180
imp 181 11
imp 182 11
imp 176 183
imp 184 11
imp 185 11
imp 167 186
imp 187 11
imp 188 11
imp 45 189
imp 190 11
imp 191 11
all 192
imp 193 11
imp 194 11
all 195
imp 196 11
* 15 8
* 198 6
= 199 2
imp 200 11
imp 197 201
imp 202 11
imp 203 11
imp 160 204
imp 205 11
imp 206 11
imp 121 207
imp 208 11
imp 209 11
imp 27 210
imp 211 11
imp 212 11
all 213
imp 214 11
imp 215 11
all 216
imp 217 11
imp 218 11
all 219
imp 220 11
imp 221 11
all 222
imp 223 11
imp 23 224
imp 225 11
imp 18 226
imp 227 11
= 9 130
imp 229 11
all 230
imp 231 11
= 8 16
imp 232 233
= 131 6
imp 235 11
all 236
imp 237 11
s 24
+ 239 0
= 240 26
s 122
= 47 242
imp 243 11
all 244
imp 245 11
imp 246 89
all 247
all 248
s 133
* 250 15
s 251
= 131 252
imp 253 11
all 254
imp 255 11
* 8 252
+ 257 4
= 2 258
imp 259 11
all 260
imp 261 11
imp 262 11
imp 256 263
imp 264 11
imp 265 11
imp 249 266
imp 267 11
imp 268 11
imp 45 269
imp 270 11
imp 271 11
all 272
imp 273 11
imp 274 11
all 275
imp 276 11
* 198 4
= 278 2
imp 279 11
imp 197 280
imp 281 11
imp 282 11
imp 277 283
imp 284 11
imp 285 11
imp 121 286
imp 287 11
imp 288 11
imp 241 289
imp 290 11
imp 291 11
all 292
imp 293 11
imp 294 11
all 295
imp 296 11
imp 297 11
all 298
imp 299 11
imp 300 11
all 301
imp 302 11
imp 238 303
imp 304 11
imp 234 305
imp 306 11
s 7
+ 308 8
= 309 130
imp 310 11
all 311
imp 312 11
+ 15 8
= 314 16
imp 313 315
= 131 7
imp 317 11
all 318
imp 319 11
s 26
= 240 321
s 48
= 47 323
imp 324 11
all 325
imp 326 11
imp 327 89
all 328
all 329
s 94
* 331 15
s 332
= 9 333
imp 334 11
all 335
imp 336 11
* 8 333
+ 338 6
= 2 339
imp 340 11
all 341
imp 342 11
imp 343 11
imp 337 344
imp 345 11
imp 346 11
imp 330 347
imp 348 11
imp 349 11
imp 45 350
imp 351 11
imp 352 11
all 353
imp 354 11
imp 355 11
all 356
imp 357 11
+ 6 4
* 198 359
= 360 2
imp 361 11
imp 197 362
imp 363 11
imp 364 11
imp 277 365
imp 366 11
imp 367 11
imp 358 368
imp 369 11
imp 370 11
imp 322 371
imp 372 11
imp 373 11
all 374
imp 375 11
imp 376 11
all 377
imp 378 11
imp 379 11
all 380
imp 381 11
imp 382 11
all 383
imp 384 11
imp 320 385
imp 386 11
imp 316 387
imp 388 11
imp 307 389
imp 228 390
imp 5 391
all 392
all 393
all 394
all 395
all 396"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
* 168 5
s 252
+ 253 1
s 168
* 255 112
s 256
= 254 257
imp 258 89
all 259
imp 260 89
* 1 257
+ 262 252
= 127 263
imp 264 89
all 265
imp 266 89
imp 267 89
imp 261 268
imp 269 89
imp 251 270
imp 236 271
all 272
all 273
imp 232 89
imp 274 275
imp 276 89
imp 277 89
imp 232 278
imp 279 89
imp 280 89
all 281
imp 282 89
imp 283 89
all 284
imp 285 89
+ 51 1
= 287 6
imp 288 89
all 289
imp 290 89
all 291
= 287 17
imp 293 89
all 294
imp 295 89
= 287 5
imp 297 89
all 298
imp 299 89
= 287 69
imp 301 89
all 302
imp 303 89
imp 300 304
imp 296 305
all 306
all 307
* 112 1
= 309 17
imp 310 89
all 311
imp 312 89
= 309 69
imp 314 89
all 315
imp 316 89
imp 313 317
all 318
all 319
all 320
imp 173 108
all 322
all 323
= 25 69
imp 325 89
all 326
imp 327 89
imp 300 328
all 329
all 330
= 8 112
imp 332 89
all 333
imp 334 89
= 59 17
imp 336 89
all 337
imp 338 89
imp 335 339
imp 300 340
all 341
imp 121 89
imp 342 343
imp 344 89
imp 345 89
imp 300 346
imp 347 89
imp 348 89
all 349
imp 350 89
all 351
all 352
s 112
= 7 354
imp 355 89
all 356
imp 357 89
* 354 1
+ 359 5
= 360 17
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
* 238 1
+ 373 5
= 374 127
imp 375 89
all 376
imp 377 89
imp 378 89
imp 242 379
imp 380 89
imp 381 251
all 382
all 383
all 384
all 385
imp 251 89
all 387
imp 388 89
all 389
all 390
all 391
imp 300 197
all 393
* 5 5
* 5 395
s 396
= 58 397
imp 398 89
all 399
imp 400 89
imp 300 401
all 402
* 112 17
* 404 59
* 148 70
= 405 406
all 407
all 408
all 409
all 410
= 287 127
imp 412 89
all 413
imp 414 89
= 8 127
imp 416 89
all 417
imp 418 89
v n5
= 59 420
imp 421 89
all 422
imp 423 89
imp 419 424
imp 300 425
all 426
= 25 112
imp 428 89
all 429
imp 430 89
= 7 17
imp 432 89
all 433
imp 434 89
* 168 420
s 436
* 437 5
* 354 420
s 439
* 440 1
s 441
= 438 442
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 435 449
imp 431 450
imp 427 451
imp 415 452
all 453
all 454
all 455
all 456
s 70
* 5 458
+ 459 1
* 17 460
s 461
s 69
* 463 458
= 462 464
all 465
all 466
all 467
= 59 112
imp 469 89
all 470
imp 471 89
imp 204 472
imp 300 473
all 474
= 7 112
imp 476 89
all 477
imp 478 89
* 6 127
s 480
* 481 1
* 354 127
s 483
* 484 17
s 485
= 482 486
imp 487 89
all 488
imp 489 89
imp 479 490
all 491
imp 492 89
all 493
imp 494 89
imp 475 495
imp 296 496
all 497
all 498
s 359
+ 404 5
* 500 501
+ 17 502
* 1 501
+ 504 17
* 505 354
+ 506 5
= 503 507
all 508
all 509
all 510
all 511
= 169 484
imp 513 89
all 514
imp 515 89
* 1 484
+ 517 17
= 420 518
imp 519 89
all 520
imp 521 89
imp 522 89
imp 516 523
imp 524 89
* 484 1
= 526 5
imp 527 89
all 528
imp 529 89
+ 420 5
= 531 518
imp 532 89
all 533
imp 534 89
imp 535 89
imp 516 536
imp 537 89
imp 530 538
imp 525 539
all 540
all 541
all 542
all 543
all 544
= 287 112
imp 546 89
all 547
imp 548 89
= 59 127
imp 550 89
all 551
imp 552 89
imp 335 553
imp 300 554
all 555
= 5 518
imp 557 89
all 558
imp 559 89
imp 560 89
imp 516 561
imp 562 89
= 169 420
imp 564 89
all 565
imp 566 89
v n6
* 168 568
s 569
= 7 570
imp 571 89
all 572
imp 573 89
v n7
* 1 570
+ 576 5
= 575 577
imp 578 89
all 579
imp 580 89
imp 581 89
imp 574 582
imp 583 89
= 112 577
imp 585 89
all 586
imp 587 89
imp 588 89
imp 574 589
imp 590 89
imp 584 591
imp 567 592
all 593
all 594
imp 595 89
imp 563 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 335 601
imp 556 602
imp 549 603
all 604
all 605
all 606
all 607
imp 251 419
all 609
all 610
all 611
all 612
imp 200 435
all 614
all 615
s 127
+ 617 1
s 420
= 618 619
imp 620 89
all 621
imp 622 89
* 617 5
+ 624 112
= 625 420
* 617 1
+ 627 17
= 628 420
imp 629 204
imp 626 630
imp 623 631
all 632
all 633
all 634
all 635
all 636
all 637
= 169 354
imp 639 89
all 640
imp 641 89
+ 359 17
= 643 127
imp 644 89
all 645
imp 646 89
imp 647 89
imp 642 648
imp 649 89
= 360 127
imp 651 89
all 652
imp 653 89
imp 654 89
imp 358 655
imp 656 89
imp 657 104
imp 650 658
all 659
all 660
all 661
all 662
imp 251 381
all 664
all 665
all 666
all 667
= 7 484
imp 669 89
all 670
imp 671 89
+ 517 5
= 420 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
imp 680 104
imp 525 681
all 682
all 683
all 684
all 685
all 686
= 128 5
imp 688 89
all 689
imp 690 89
* 168 127
s 692
= 7 693
imp 694 89
all 695
imp 696 89
* 1 693
+ 698 5
= 112 699
imp 700 89
all 701
imp 702 89
imp 703 89
imp 697 704
imp 705 89
imp 584 706
imp 567 707
all 708
all 709
imp 710 89
all 711
imp 712 89
imp 691 713
imp 342 714
imp 300 715
all 716
all 717
all 718
all 719
+ 354 1
s 624
= 721 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 112
= 17 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
= 169 568
imp 736 89
all 737
imp 738 89
* 168 575
s 740
= 7 741
imp 742 89
all 743
imp 744 89
v n8
* 1 741
+ 747 5
= 746 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 745 753
imp 754 89
imp 755 251
imp 739 756
all 757
all 758
imp 759 89
imp 735 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
all 768
all 769
all 770
all 771
* 168 746
s 773
= 7 774
imp 775 89
all 776
imp 777 89
v n9
* 1 774
+ 780 5
= 779 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 778 786
imp 787 89
imp 788 584
imp 567 789
all 790
all 791
= 169 112
imp 793 89
all 794
imp 795 89
= 420 699
imp 797 89
all 798
imp 799 89
imp 800 89
imp 697 801
imp 802 89
imp 803 584
imp 796 804
imp 792 805
all 806
all 807
all 808
all 809
all 810
all 811
all 812
imp 739 271
all 814
all 815
imp 735 89
imp 816 817
imp 818 89
imp 819 89
imp 232 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
s 568
= 169 829
imp 830 89
all 831
imp 832 89
imp 833 271
all 834
all 835
* 617 112
s 837
+ 838 1
s 617
* 840 5
s 841
= 839 842
imp 843 89
all 844
imp 845 89
* 1 842
+ 847 837
= 17 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 846 853
imp 854 89
imp 855 89
imp 836 856
imp 857 89
imp 858 89
imp 232 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 828 867
all 868
all 869
imp 828 89
all 871
imp 872 89
all 873
+ 420 112
= 875 568
v n11
= 169 877
imp 878 89
all 879
imp 880 89
imp 881 271
all 882
all 883
+ 619 1
s 779
* 886 5
s 887
= 885 888
imp 889 89
all 890
imp 891 89
* 1 888
+ 893 420
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 892 899
imp 900 89
imp 901 89
imp 884 902
imp 903 89
imp 904 89
imp 232 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
v n10
= 169 914
imp 915 89
all 916
imp 917 89
imp 918 271
all 919
all 920
s 746
* 922 5
s 923
= 618 924
imp 925 89
all 926
imp 927 89
* 1 924
+ 929 127
= 17 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 928 935
imp 936 89
imp 937 89
imp 921 938
imp 939 89
imp 940 89
imp 232 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 946 89
all 947
imp 948 89
= 169 746
imp 950 89
all 951
imp 952 89
imp 953 271
all 954
all 955
* 829 5
s 957
= 721 958
imp 959 89
all 960
imp 961 89
* 1 958
+ 963 112
= 17 964
imp 965 89
all 966
imp 967 89
imp 968 89
imp 962 969
imp 970 89
imp 971 89
imp 956 972
imp 973 89
imp 974 89
imp 232 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 980 89
all 981
imp 982 89
* 59 127
= 984 17
s 575
+ 986 1
= 987 568
imp 988 89
all 989
imp 990 89
= 127 0
imp 991 992
+ 568 1
= 994 575
imp 995 89
all 996
imp 997 89
+ 779 112
= 999 914
v n15
= 169 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 271
all 1006
all 1007
v n13
s 1009
* 1010 5
s 1011
= 885 1012
imp 1013 89
all 1014
imp 1015 89
* 1 1012
+ 1017 420
= 17 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1016 1023
imp 1024 89
imp 1025 89
imp 1008 1026
imp 1027 89
imp 1028 89
imp 232 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
v n14
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 271
all 1043
all 1044
v n12
s 1046
* 1047 5
s 1048
= 618 1049
imp 1050 89
all 1051
imp 1052 89
* 1 1049
+ 1054 127
= 17 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1053 1060
imp 1061 89
imp 1062 89
imp 1045 1063
imp 1064 89
imp 1065 89
imp 232 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
* 59 746
= 1075 17
imp 1076 89
imp 983 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 1037 1083
imp 1084 89
imp 1085 89
imp 1000 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 998 1100
imp 1101 89
imp 993 1102
imp 1103 89
imp 985 1104
imp 983 1105
imp 949 1106
imp 913 1107
imp 876 1108
all 1109
all 1110
all 1111
all 1112
all 1113
all 1114
all 1115
= 721 219
imp 1117 89
all 1118
imp 1119 89
+ 224 112
= 17 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 1120 1126
imp 1127 89
imp 1128 89
imp 274 1129
imp 1130 89
imp 1131 89
imp 232 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
= 1 51
imp 1140 1141
all 1142
= 721 842
imp 1144 89
all 1145
imp 1146 89
+ 847 112
= 17 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1147 1153
imp 1154 89
imp 1155 89
imp 836 1156
imp 1157 89
imp 1158 89
imp 232 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
= 169 575
imp 1168 89
all 1169
imp 1170 89
imp 1171 271
all 1172
all 1173
* 619 5
s 1175
= 721 1176
imp 1177 89
all 1178
imp 1179 89
* 1 1176
+ 1181 112
= 17 1182
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1180 1187
imp 1188 89
imp 1189 89
imp 1174 1190
imp 1191 89
imp 1192 89
imp 232 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
* 168 1
= 5 1202
imp 1203 89
imp 1201 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1167 1209
all 1210
all 1211
= 618 1176
imp 1213 89
all 1214
imp 1215 89
+ 1181 127
= 17 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1216 1222
imp 1223 89
imp 1224 89
imp 1174 1225
imp 1226 89
imp 1227 89
imp 232 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 1201 104
imp 1236 1237
all 1238
all 1239
all 1240
imp 983 985
imp 949 1242
imp 913 1243
imp 876 1244
imp 1104 1245
all 1246
all 1247
all 1248
all 1249
all 1250
all 1251
all 1252
= 721 924
imp 1254 89
all 1255
imp 1256 89
+ 929 112
= 17 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1257 1263
imp 1264 89
imp 1265 89
imp 921 1266
imp 1267 89
imp 1268 89
imp 232 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
hyp
spec 873 127 1280
s 829
+ 1282 1
= 1283 619
imp 1284 89
all 1285
imp 1286 89
= 18 0
imp 1287 1288
= 885 829
imp 1290 89
all 1291
imp 1292 89
+ 922 112
= 1294 886
s 1038
= 169 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 271
all 1301
all 1302
s 1047
* 1304 5
s 1305
= 885 1306
imp 1307 89
all 1308
imp 1309 89
* 1 1306
+ 1311 420
= 17 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1310 1317
imp 1318 89
imp 1319 89
imp 1303 1320
imp 1321 89
imp 1322 89
imp 232 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
= 169 1010
imp 1332 89
all 1333
imp 1334 89
imp 1335 271
all 1336
all 1337
s 877
s 1339
* 1340 5
s 1341
= 618 1342
imp 1343 89
all 1344
imp 1345 89
* 1 1342
+ 1347 127
= 17 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1346 1353
imp 1354 89
imp 1355 89
imp 1338 1356
imp 1357 89
imp 1358 89
imp 232 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
+ 568 420
* 59 1368
= 1369 17
imp 1370 89
imp 983 1371
imp 1372 89
imp 1373 89
imp 1367 1374
imp 1375 89
imp 1376 89
imp 1331 1377
imp 1378 89
imp 1379 89
imp 1295 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1293 1394
imp 1395 89
imp 1289 1396
imp 1397 89
s 986
+ 1399 1
= 1400 829
imp 1401 89
all 1402
imp 1403 89
+ 112 17
= 1405 0
imp 1404 1406
+ 829 1
= 1408 986
imp 1409 89
all 1410
imp 1411 89
+ 886 112
s 914
= 1413 1414
s 1001
= 169 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 271
all 1421
all 1422
s 1010
* 1424 5
s 1425
= 885 1426
imp 1427 89
all 1428
imp 1429 89
* 1 1426
+ 1431 420
= 17 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1430 1437
imp 1438 89
imp 1439 89
imp 1423 1440
imp 1441 89
imp 1442 89
imp 232 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
= 618 1306
imp 1452 89
all 1453
imp 1454 89
+ 1311 127
= 17 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1455 1461
imp 1462 89
imp 1463 89
imp 1303 1464
imp 1465 89
imp 1466 89
imp 232 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
+ 575 568
* 59 1476
= 1477 17
imp 1478 89
imp 983 1479
imp 1480 89
imp 1481 89
imp 1475 1482
imp 1483 89
imp 1484 89
imp 1451 1485
imp 1486 89
imp 1487 89
imp 1415 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1412 1502
imp 1503 89
imp 1407 1504
imp 1505 89
s 922
+ 1507 1
= 1508 986
imp 1509 89
all 1510
imp 1511 89
+ 127 112
= 1513 0
imp 1512 1514
= 987 922
imp 1516 89
all 1517
imp 1518 89
+ 1414 112
= 1520 1339
v n16
s 1522
= 169 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 271
all 1528
all 1529
s 1296
* 1531 5
s 1532
= 885 1533
imp 1534 89
all 1535
imp 1536 89
* 1 1533
+ 1538 420
= 17 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1537 1544
imp 1545 89
imp 1546 89
imp 1530 1547
imp 1548 89
imp 1549 89
imp 232 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
= 618 1426
imp 1559 89
all 1560
imp 1561 89
+ 1431 127
= 17 1563
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1562 1568
imp 1569 89
imp 1570 89
imp 1423 1571
imp 1572 89
imp 1573 89
imp 232 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
+ 746 575
* 59 1583
= 1584 17
imp 1585 89
imp 983 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
imp 1591 89
imp 1558 1592
imp 1593 89
imp 1594 89
imp 1521 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1519 1609
imp 1610 89
imp 1515 1611
imp 1612 89
* 619 1
* 957 1614
* 1615 1513
* 986 17
= 1616 1617
= 169 1414
imp 1619 89
all 1620
imp 1621 89
imp 1622 271
all 1623
all 1624
* 922 112
s 1626
+ 1627 1
* 1507 5
s 1629
= 1628 1630
imp 1631 89
all 1632
imp 1633 89
* 1 1630
+ 1635 1626
= 17 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1634 1641
imp 1642 89
imp 1643 89
imp 1625 1644
imp 1645 89
imp 1646 89
imp 232 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
= 169 1339
imp 1656 89
all 1657
imp 1658 89
imp 1659 271
all 1660
all 1661
* 886 127
s 1663
+ 1664 1
s 886
* 1666 5
s 1667
= 1665 1668
imp 1669 89
all 1670
imp 1671 89
* 1 1668
+ 1673 1663
= 17 1674
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
imp 1672 1679
imp 1680 89
imp 1681 89
imp 1662 1682
imp 1683 89
imp 1684 89
imp 232 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
= 169 1047
imp 1694 89
all 1695
imp 1696 89
imp 1697 271
all 1698
all 1699
* 1414 420
s 1701
+ 1702 1
s 1414
* 1704 5
s 1705
= 1703 1706
imp 1707 89
all 1708
imp 1709 89
* 1 1706
+ 1711 1701
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1710 1717
imp 1718 89
imp 1719 89
imp 1700 1720
imp 1721 89
imp 1722 89
imp 232 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
+ 829 619
= 1732 986
+ 986 829
= 1734 922
* 1339 568
s 1736
+ 1737 1
= 1738 1342
imp 1739 89
all 1740
imp 1741 89
+ 1347 1736
= 17 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1742 1748
imp 1749 89
imp 1750 89
imp 1338 1751
imp 1752 89
imp 1753 89
imp 232 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
= 721 1668
imp 1763 89
all 1764
imp 1765 89
+ 1673 112
= 17 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1766 1772
imp 1773 89
imp 1774 89
imp 1662 1775
imp 1776 89
imp 1777 89
imp 232 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
* 1617 1
+ 420 127
* 1787 1788
= 1789 1626
+ 1666 1
= 1791 922
imp 1792 89
all 1793
imp 1794 89
= 1788 0
imp 1795 1796
+ 922 1
= 1798 886
imp 1799 89
all 1800
imp 1801 89
+ 1339 112
= 1803 1047
v n17
s 1805
= 169 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 271
all 1811
all 1812
s 1416
* 1814 5
s 1815
= 885 1816
imp 1817 89
all 1818
imp 1819 89
* 1 1816
+ 1821 420
= 17 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1820 1827
imp 1828 89
imp 1829 89
imp 1813 1830
imp 1831 89
imp 1832 89
imp 232 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
= 618 1533
imp 1842 89
all 1843
imp 1844 89
+ 1538 127
= 17 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1845 1851
imp 1852 89
imp 1853 89
imp 1530 1854
imp 1855 89
imp 1856 89
imp 232 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
+ 779 746
* 59 1866
= 1867 17
imp 1868 89
imp 983 1869
imp 1870 89
imp 1871 89
imp 1865 1872
imp 1873 89
imp 1874 89
imp 1841 1875
imp 1876 89
imp 1877 89
imp 1804 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1802 1892
imp 1893 89
imp 1797 1894
imp 1895 89
imp 1790 1896
imp 1786 1897
imp 1731 1898
imp 1762 1899
imp 1735 1900
+ 922 986
= 1902 886
* 1047 575
s 1904
+ 1905 1
= 1906 1306
imp 1907 89
all 1908
imp 1909 89
+ 1311 1904
= 17 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1910 1916
imp 1917 89
imp 1918 89
imp 1303 1919
imp 1920 89
imp 1921 89
imp 232 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
= 721 1706
imp 1931 89
all 1932
imp 1933 89
+ 1711 112
= 17 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1934 1940
imp 1941 89
imp 1942 89
imp 1700 1943
imp 1944 89
imp 1945 89
imp 232 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
= 1369 1663
+ 1704 1
= 1956 886
imp 1957 89
all 1958
imp 1959 89
= 1368 0
imp 1960 1961
+ 886 1
= 1963 1414
imp 1964 89
all 1965
imp 1966 89
+ 1047 112
= 1968 1010
v n18
s 1970
= 169 1971
imp 1972 89
all 1973
imp 1974 89
imp 1975 271
all 1976
all 1977
s 1523
* 1979 5
s 1980
= 885 1981
imp 1982 89
all 1983
imp 1984 89
* 1 1981
+ 1986 420
= 17 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 1985 1992
imp 1993 89
imp 1994 89
imp 1978 1995
imp 1996 89
imp 1997 89
imp 232 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
= 618 1816
imp 2007 89
all 2008
imp 2009 89
+ 1821 127
= 17 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2010 2016
imp 2017 89
imp 2018 89
imp 1813 2019
imp 2020 89
imp 2021 89
imp 232 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
+ 914 779
* 59 2031
= 2032 17
imp 2033 89
imp 983 2034
imp 2035 89
imp 2036 89
imp 2030 2037
imp 2038 89
imp 2039 89
imp 2006 2040
imp 2041 89
imp 2042 89
imp 1969 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 1967 2057
imp 2058 89
imp 1962 2059
imp 2060 89
imp 1955 2061
imp 1954 2062
imp 1367 2063
imp 1930 2064
imp 1903 2065
all 2066
+ 886 922
= 2068 1414
= 721 1342
imp 2070 89
all 2071
imp 2072 89
+ 1347 112
= 17 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2073 2079
imp 2080 89
imp 2081 89
imp 1338 2082
imp 2083 89
imp 2084 89
imp 232 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
+ 1340 1
= 2094 1414
imp 2095 89
all 2096
imp 2097 89
= 1476 0
imp 2098 2099
+ 1414 1
= 2101 1339
imp 2102 89
all 2103
imp 2104 89
+ 1010 112
= 2106 1296
v n19
s 2108
= 169 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 271
all 2114
all 2115
s 1806
* 2117 5
s 2118
= 885 2119
imp 2120 89
all 2121
imp 2122 89
* 1 2119
+ 2124 420
= 17 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2123 2130
imp 2131 89
imp 2132 89
imp 2116 2133
imp 2134 89
imp 2135 89
imp 232 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
= 618 1981
imp 2145 89
all 2146
imp 2147 89
+ 1986 127
= 17 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 2156 89
imp 1978 2157
imp 2158 89
imp 2159 89
imp 232 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
+ 877 914
* 59 2169
= 2170 17
imp 2171 89
imp 983 2172
imp 2173 89
imp 2174 89
imp 2168 2175
imp 2176 89
imp 2177 89
imp 2144 2178
imp 2179 89
imp 2180 89
imp 2107 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2105 2195
imp 2196 89
imp 2100 2197
imp 2198 89
imp 1478 2199
imp 2093 2200
imp 1475 2201
imp 1451 2202
imp 2069 2203
all 2204
all 2205
+ 1304 1
= 2207 1339
imp 2208 89
all 2209
imp 2210 89
= 1583 0
imp 2211 2212
+ 1339 1
= 2214 1047
imp 2215 89
all 2216
imp 2217 89
+ 1296 112
= 2219 1416
v n20
s 2221
= 169 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 271
all 2227
all 2228
s 1971
* 2230 5
s 2231
= 885 2232
imp 2233 89
all 2234
imp 2235 89
* 1 2232
+ 2237 420
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2236 2243
imp 2244 89
imp 2245 89
imp 2229 2246
imp 2247 89
imp 2248 89
imp 232 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
= 618 2119
imp 2258 89
all 2259
imp 2260 89
+ 2124 127
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
imp 2269 89
imp 2116 2270
imp 2271 89
imp 2272 89
imp 232 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
+ 1046 877
* 59 2282
= 2283 17
imp 2284 89
imp 983 2285
imp 2286 89
imp 2287 89
imp 2281 2288
imp 2289 89
imp 2290 89
imp 2257 2291
imp 2292 89
imp 2293 89
imp 2220 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2218 2308
imp 2309 89
imp 2213 2310
imp 2311 89
imp 1585 2312
imp 983 2313
imp 1582 2314
imp 1558 2315
imp 1521 2316
all 2317
all 2318
all 2319
+ 1424 1
= 2321 1047
imp 2322 89
all 2323
imp 2324 89
imp 2325 992
+ 1047 1
= 2327 1010
imp 2328 89
all 2329
imp 2330 89
+ 1416 112
= 2332 1523
v n21
s 2334
= 169 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 271
all 2340
all 2341
s 2109
* 2343 5
s 2344
= 885 2345
imp 2346 89
all 2347
imp 2348 89
* 1 2345
+ 2350 420
= 17 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2349 2356
imp 2357 89
imp 2358 89
imp 2342 2359
imp 2360 89
imp 2361 89
imp 232 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
= 618 2232
imp 2371 89
all 2372
imp 2373 89
+ 2237 127
= 17 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2374 2380
imp 2381 89
imp 2382 89
imp 2229 2383
imp 2384 89
imp 2385 89
imp 232 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 1080
imp 2395 89
imp 2396 89
imp 2370 2397
imp 2398 89
imp 2399 89
imp 2333 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2331 2414
imp 2415 89
imp 2326 2416
imp 2417 89
imp 985 2418
imp 983 2419
imp 1865 2420
imp 1841 2421
imp 1804 2422
all 2423
all 2424
all 2425
all 2426
= 875 1010
+ 1531 1
= 2429 568
imp 2430 89
all 2431
imp 2432 89
imp 2433 992
= 994 1296
imp 2435 89
all 2436
imp 2437 89
= 999 1806
v n22
s 2440
= 169 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 271
all 2446
all 2447
s 2222
* 2449 5
s 2450
= 885 2451
imp 2452 89
all 2453
imp 2454 89
* 1 2451
+ 2456 420
= 17 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2455 2462
imp 2463 89
imp 2464 89
imp 2448 2465
imp 2466 89
imp 2467 89
imp 232 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 1083
imp 2477 89
imp 2478 89
imp 2439 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2438 2493
imp 2494 89
imp 2434 2495
imp 2496 89
imp 985 2497
imp 983 2498
imp 949 2499
imp 2006 2500
imp 2428 2501
all 2502
all 2503
all 2504
all 2505
all 2506
spec 1115 986 1280
spec 2507 829 2508
spec 2427 1513 2509
spec 2320 619 2510
spec 2206 1617 2511
spec 2067 957 2512
spec 1901 1614 2513
= 1734 1
+ 829 420
s 2516
+ 986 568
s 2518
= 2519 193
refl 2517
law 2521
subst 2520 2516 575 1280 2522
+ 420 568
+ 51 2524
+ 51 2525
= 1 2519
= 2519 1
+ 2525 51
+ 568 575
+ 51 2530
+ 2531 51
= 2532 1
+ 2524 51
+ 51 2534
+ 2530 51
+ 51 2536
= 2537 287
= 2536 1
+ 51 568
+ 420 2540
+ 568 287
+ 51 994
= 2542 2543
+ 575 8
+ 575 1
+ 5 2546
= 2545 2547
all 2548
spec 34 420 1280
spec 2549 51 2550
spec 2544 568 2551
+ 568 51
+ 420 2553
+ 575 51
+ 568 2555
= 2556 994
+ 1 575
= 2546 2558
spec 15 568 1280
spec 2559 51 2560
refl 2554
law 2562
subst 2557 2553 2540 2561 2563
+ 2530 1
+ 568 2546
= 2565 2566
+ 575 5
+ 2568 1
= 2569 2545
all 2570
spec 23 420 1280
spec 2571 568 2572
spec 2567 51 2573
subst 2539 2554 2541 2564 2574
subst 2539 2541 2525 2552 2575
refl 2535
law 2577
subst 2538 2534 2525 2576 2578
+ 2531 1
+ 51 2565
= 2580 2581
+ 51 5
+ 2583 1
+ 51 8
= 2584 2585
all 2586
spec 23 51 1280
spec 2587 2524 2588
spec 2582 51 2589
subst 2533 2535 2526 2579 2590
s 2525
= 1 2532
+ 2525 0
s 2594
+ 2531 0
s 2596
= 2597 193
add0 2525
law 2599
refl 2595
law 2601
subst 2598 2594 2525 2600 2602
addS 2525 0
law 2604
subst 2533 2595 2592 2603 2605
refl 2529
law 2607
subst 2593 2529 2592 2606 2608
= 2518 1
+ 2540 420
+ 51 575
+ 2612 568
= 2613 1
+ 51 1368
+ 51 1476
= 2616 287
spec 2559 420 2560
refl 2615
law 2619
subst 2617 1368 2524 2618 2620
+ 2612 1
+ 51 2546
= 2622 2623
spec 2587 568 2588
spec 2624 420 2625
subst 2614 2615 2525 2621 2626
+ 1 568
= 2518 2628
= 986 1
= 1 2555
= 2555 1
+ 568 0
s 2633
+ 575 0
s 2635
= 2636 193
add0 568
law 2638
refl 2634
law 2640
subst 2637 2633 568 2639 2641
addS 568 0
law 2643
subst 2632 2634 829 2642 2644
refl 2553
law 2646
subst 2631 2553 829 2645 2647
subst 2630 2553 2540 2561 2648
refl 2516
law 2650
subst 2629 829 2540 2649 2651
subst 2610 2611 2525 2627 2652
subst 2520 2516 2525 2653 2522
subst 2528 2592 2529 2609 2654
subst 2528 2529 2526 2591 2655
subst 2527 2517 2526 2656 2522
+ 51 420
+ 2540 2658
+ 2612 2540
= 2660 1
+ 568 2658
+ 51 2662
+ 575 2540
+ 51 2664
= 2665 287
= 2664 1
+ 575 287
= 2668 2623
+ 746 8
+ 746 1
+ 5 2671
= 2670 2672
all 2673
spec 34 568 1280
spec 2674 51 2675
spec 2669 420 2676
subst 2667 2615 2525 2621 2677
refl 2663
law 2679
subst 2666 2662 2525 2678 2680
spec 2624 2658 2625
subst 2661 2663 2526 2681 2682
+ 2540 619
+ 2612 829
= 2685 2622
= 829 1
+ 420 51
= 994 2628
spec 15 420 1280
spec 2689 51 2690
= 1 2553
= 2553 1
+ 420 0
s 2694
= 2634 193
add0 420
law 2697
refl 2695
law 2699
subst 2696 2694 420 2698 2700
addS 420 0
law 2702
subst 2693 2695 619 2701 2703
refl 2688
law 2705
subst 2692 2688 619 2704 2706
subst 2687 2688 2658 2691 2707
refl 2684
law 2709
subst 2686 619 2658 2708 2710
+ 1 829
= 1734 2712
refl 1732
law 2714
subst 2713 829 2540 2649 2715
subst 2515 2684 2659 2711 2716
subst 2515 2659 2526 2683 2717
subst 2515 2526 2517 2657 2718
subst 2515 2517 986 2523 2719
mp 1733 2514 2720
= 169 1046
imp 2722 89
all 2723
imp 2724 89
imp 2725 271
all 2726
all 2727
* 1414 5
s 2729
= 885 2730
imp 2731 89
all 2732
imp 2733 89
* 1 2730
+ 2735 420
= 17 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2734 2741
imp 2742 89
imp 2743 89
imp 2728 2744
imp 2745 89
imp 2746 89
imp 232 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
= 169 1009
imp 2756 89
all 2757
imp 2758 89
imp 2759 271
all 2760
all 2761
* 1339 5
s 2763
= 721 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 112
= 17 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
imp 2777 89
imp 2762 2778
imp 2779 89
imp 2780 89
imp 232 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
* 1339 112
s 2790
+ 2791 1
= 2792 1342
imp 2793 89
all 2794
imp 2795 89
+ 1347 2790
= 17 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2796 2802
imp 2803 89
imp 2804 89
imp 1338 2805
imp 2806 89
imp 2807 89
imp 232 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2789 2816
spec 869 575 1280
spec 2817 17 2818
mp 2755 2819 1280
mp 1731 2721 2820
= 618 888
imp 2822 89
all 2823
imp 2824 89
+ 893 127
= 17 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2825 2831
imp 2832 89
imp 2833 89
imp 884 2834
imp 2835 89
imp 2836 89
imp 232 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
= 721 2730
imp 2846 89
all 2847
imp 2848 89
+ 2735 112
= 17 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2849 2855
imp 2856 89
imp 2857 89
imp 2728 2858
imp 2859 89
imp 2860 89
imp 232 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
* 1414 112
s 2870
+ 2871 1
= 2872 1706
imp 2873 89
all 2874
imp 2875 89
+ 1711 2870
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 89
imp 1700 2885
imp 2886 89
imp 2887 89
imp 232 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2869 2896
spec 869 568 1280
spec 2897 5 2898
mp 2845 2899 1280
mp 1693 2821 2900
= 721 888
imp 2902 89
all 2903
imp 2904 89
+ 893 112
= 17 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2905 2911
imp 2912 89
imp 2913 89
imp 884 2914
imp 2915 89
imp 2916 89
imp 232 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
* 886 112
s 2926
+ 2927 1
= 2928 1668
imp 2929 89
all 2930
imp 2931 89
+ 1673 2926
= 17 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 2932 2938
imp 2939 89
imp 2940 89
imp 1662 2941
imp 2942 89
imp 2943 89
imp 232 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2925 2952
spec 869 420 1280
spec 2953 1 2954
mp 1277 2955 1280
mp 1655 2901 2956
* 1617 957
* 2958 1788
= 2959 1
* 5 1614
* 2961 127
* 829 2962
* 957 1
* 2964 112
* 619 2965
+ 2963 2966
* 17 957
* 2968 420
* 986 2969
* 1617 5
* 2971 127
* 829 2972
+ 2970 2973
= 2974 1
* 829 17
* 619 17
+ 2976 2977
* 986 112
* 829 112
+ 2979 2980
* 193 112
= 2981 2982
= 1 746
= 1 2518
subst 2985 2516 575 1280 2651
refl 575
law 2987
subst 2984 575 2516 2986 2988
= 2981 1
* 17 420
* 17 568
+ 2991 2992
+ 17 2993
+ 17 2994
* 2517 17
* 2519 112
= 1 2997
= 2997 1
* 2526 17
+ 51 2531
* 3001 112
= 3002 1
* 51 17
* 2525 17
+ 3004 3005
* 51 112
* 2531 112
+ 3007 3008
= 3009 1
+ 17 3005
+ 112 3008
= 3012 113
= 3008 1
* 2524 17
+ 3004 3015
* 2530 112
+ 3007 3017
= 3018 1
+ 17 3015
+ 112 3017
= 3021 113
= 3017 1
* 420 17
* 568 17
+ 3024 3025
* 568 112
* 575 112
+ 3027 3028
= 3029 1
+ 2991 3025
* 112 568
+ 3032 3028
+ 3032 1
= 3033 3034
* 575 1
* 1 575
= 3036 3037
spec 66 568 1280
spec 3038 17 3039
refl 3031
law 3041
subst 3035 3025 2992 3040 3042
+ 1 3028
= 3029 3044
* 568 1
* 1 568
= 3046 3047
spec 66 420 1280
spec 3048 17 3049
refl 3026
law 3051
subst 3045 3024 2991 3050 3052
subst 3030 3031 2993 3043 3053
* 2530 1
+ 3046 3036
= 3055 3056
* 2568 1
+ 3036 59
= 3058 3059
all 3060
spec 80 420 1280
spec 3061 568 3062
spec 3057 17 3063
subst 3023 3026 2993 3054 3064
refl 3020
law 3066
subst 3022 3015 2993 3065 3067
+ 1 3017
= 3018 3069
spec 56 17 1280
refl 3016
law 3072
subst 3070 3004 17 3071 3073
subst 3019 3020 2994 3068 3074
* 2531 1
+ 55 3055
= 3076 3077
* 2583 1
+ 55 59
= 3079 3080
all 3081
spec 80 51 1280
spec 3082 2524 3083
spec 3078 17 3084
subst 3014 3016 2994 3075 3085
refl 3011
law 3087
subst 3013 3005 2994 3086 3088
+ 1 3008
= 3009 3090
refl 3006
law 3092
subst 3091 3004 17 3071 3093
subst 3010 3011 2995 3089 3094
* 3001 1
+ 55 3076
= 3096 3097
spec 3082 2525 3083
spec 3098 17 3099
subst 3003 3006 2995 3095 3100
* 1 112
= 2997 3102
refl 2996
law 3104
subst 3103 2517 2526 2656 3105
subst 2999 3000 2995 3101 3106
subst 2998 2996 2995 3107 3105
+ 17 2992
+ 17 2991
+ 3109 3110
* 112 575
+ 112 3112
+ 112 3032
+ 3113 3114
= 3115 1
+ 2992 3110
+ 17 3117
+ 3112 3114
+ 112 3119
= 3120 113
= 3119 1
+ 2992 2991
+ 17 3123
+ 3112 3032
+ 112 3125
= 3126 113
+ 3112 1
+ 1 3112
= 3128 3129
spec 15 2992 1280
spec 3130 2991 3131
refl 3124
law 3133
subst 3127 3123 2993 3132 3134
+ 3112 113
+ 112 3128
= 3136 3137
* 127 746
+ 3139 8
+ 3139 1
+ 5 3141
= 3140 3142
all 3143
spec 34 2992 1280
spec 3144 17 3145
spec 3138 2991 3146
subst 3122 3124 2994 3135 3147
refl 3118
law 3149
subst 3121 3117 2994 3148 3150
+ 3113 1
= 3152 3137
+ 127 5
+ 3154 1
+ 127 8
= 3155 3156
all 3157
spec 23 17 1280
spec 3158 2992 3159
spec 3153 3110 3160
subst 3116 3118 2995 3151 3161
+ 3109 2977
+ 3113 2980
= 3164 3152
= 2980 1
* 2658 17
* 2540 112
= 3168 1
+ 3004 3024
+ 3007 3027
= 3171 1
+ 17 3024
+ 112 3027
= 3174 113
refl 3173
law 3176
subst 3175 3024 2991 3050 3177
+ 1 3027
= 3171 3179
refl 3170
law 3181
subst 3180 3004 17 3071 3182
subst 3172 3173 3110 3178 3183
* 2540 1
+ 55 3046
= 3185 3186
spec 3082 420 3083
spec 3187 17 3188
subst 3169 3170 3110 3184 3189
= 2980 3102
refl 2977
law 3192
subst 3191 619 2658 2708 3193
subst 3166 3167 3110 3190 3194
refl 3163
law 3196
subst 3165 2977 3110 3195 3197
+ 1 2980
= 2981 3199
= 2979 1
* 2540 17
* 2612 112
= 3203 1
+ 3004 3025
+ 3007 3028
= 3206 1
+ 17 3025
+ 112 3028
= 3209 113
refl 3208
law 3211
subst 3210 3025 2992 3040 3212
= 3206 3044
refl 3205
law 3215
subst 3214 3004 17 3071 3216
subst 3207 3208 3109 3213 3217
* 2612 1
+ 55 3036
= 3219 3220
spec 3082 568 3083
spec 3221 17 3222
subst 3204 3205 3109 3218 3223
= 2979 3102
refl 2976
law 3226
subst 3225 829 2540 2649 3227
subst 3201 3202 3109 3224 3228
refl 2978
law 3230
subst 3200 2976 3109 3229 3231
subst 2990 3163 3111 3198 3232
subst 2990 3111 2995 3162 3233
subst 2990 2995 2996 3108 3234
subst 2983 2516 575 2989 3235
* 986 1
+ 3237 2973
= 3238 2981
= 1 2969
+ 568 619
= 3241 575
= 1798 575
imp 3243 89
all 3244
imp 3245 89
imp 3246 992
= 2546 746
imp 3248 89
all 3249
imp 3250 89
+ 914 112
= 3252 877
= 169 1522
imp 3254 89
all 3255
imp 3256 89
imp 3257 271
all 3258
all 3259
* 1296 5
s 3261
= 885 3262
imp 3263 89
all 3264
imp 3265 89
* 1 3262
+ 3267 420
= 17 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3266 3273
imp 3274 89
imp 3275 89
imp 3260 3276
imp 3277 89
imp 3278 89
imp 232 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
= 618 1012
imp 3288 89
all 3289
imp 3290 89
+ 1017 127
= 17 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3291 3297
imp 3298 89
imp 3299 89
imp 1008 3300
imp 3301 89
imp 3302 89
imp 232 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 1080
imp 3312 89
imp 3313 89
imp 3287 3314
imp 3315 89
imp 3316 89
imp 3253 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3251 3331
imp 3332 89
imp 3247 3333
imp 3334 89
= 1963 746
imp 3336 89
all 3337
imp 3338 89
= 420 0
imp 3339 3340
= 2671 779
imp 3342 89
all 3343
imp 3344 89
+ 877 112
= 3346 1046
= 169 1805
imp 3348 89
all 3349
imp 3350 89
imp 3351 271
all 3352
all 3353
* 1416 5
s 3355
= 885 3356
imp 3357 89
all 3358
imp 3359 89
* 1 3356
+ 3361 420
= 17 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3360 3367
imp 3368 89
imp 3369 89
imp 3354 3370
imp 3371 89
imp 3372 89
imp 232 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
= 618 3262
imp 3382 89
all 3383
imp 3384 89
+ 3267 127
= 17 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3385 3391
imp 3392 89
imp 3393 89
imp 3260 3394
imp 3395 89
imp 3396 89
imp 232 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
* 59 779
= 3406 17
imp 3407 89
imp 983 3408
imp 3409 89
imp 3410 89
imp 3405 3411
imp 3412 89
imp 3413 89
imp 3381 3414
imp 3415 89
imp 3416 89
imp 3347 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3345 3431
imp 3432 89
imp 3341 3433
imp 3434 89
+ 575 829
= 3436 746
= 1408 2764
imp 3438 89
all 3439
imp 3440 89
+ 2769 568
= 17 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3441 3447
imp 3448 89
imp 3449 89
imp 2762 3450
imp 3451 89
imp 3452 89
imp 232 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
* 70 420
= 3462 112
imp 1786 3463
imp 2755 3464
imp 3461 3465
imp 3437 3466
imp 3435 3467
= 2101 779
imp 3469 89
all 3470
imp 3471 89
= 568 0
imp 3472 3473
+ 779 1
= 3475 914
imp 3476 89
all 3477
imp 3478 89
+ 1046 112
= 3480 1009
= 169 1970
imp 3482 89
all 3483
imp 3484 89
imp 3485 271
all 3486
all 3487
* 1523 5
s 3489
= 885 3490
imp 3491 89
all 3492
imp 3493 89
* 1 3490
+ 3495 420
= 17 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3494 3501
imp 3502 89
imp 3503 89
imp 3488 3504
imp 3505 89
imp 3506 89
imp 232 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
= 618 3356
imp 3516 89
all 3517
imp 3518 89
+ 3361 127
= 17 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3519 3525
imp 3526 89
imp 3527 89
imp 3354 3528
imp 3529 89
imp 3530 89
imp 232 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
* 59 914
= 3540 17
imp 3541 89
imp 983 3542
imp 3543 89
imp 3544 89
imp 3539 3545
imp 3546 89
imp 3547 89
imp 3515 3548
imp 3549 89
imp 3550 89
imp 3481 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3479 3565
imp 3566 89
imp 3474 3567
imp 3568 89
+ 746 986
= 3570 779
= 987 1049
imp 3572 89
all 3573
imp 3574 89
+ 1054 575
= 17 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
imp 3575 3581
imp 3582 89
imp 3583 89
imp 1045 3584
imp 3585 89
imp 3586 89
imp 232 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
= 618 2764
imp 3596 89
all 3597
imp 3598 89
+ 2769 127
= 17 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3599 3605
imp 3606 89
imp 3607 89
imp 2762 3608
imp 3609 89
imp 3610 89
imp 232 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
* 59 568
= 3620 127
imp 1954 3621
imp 3619 3622
imp 3595 3623
imp 3571 3624
imp 3569 3625
all 3626
= 2214 914
imp 3628 89
all 3629
imp 3630 89
= 575 0
imp 3631 3632
+ 914 1
= 3634 877
imp 3635 89
all 3636
imp 3637 89
+ 1009 112
= 3639 1038
= 169 2108
imp 3641 89
all 3642
imp 3643 89
imp 3644 271
all 3645
all 3646
* 1806 5
s 3648
= 885 3649
imp 3650 89
all 3651
imp 3652 89
* 1 3649
+ 3654 420
= 17 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3653 3660
imp 3661 89
imp 3662 89
imp 3647 3663
imp 3664 89
imp 3665 89
imp 232 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
= 618 3490
imp 3675 89
all 3676
imp 3677 89
+ 3495 127
= 17 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3678 3684
imp 3685 89
imp 3686 89
imp 3488 3687
imp 3688 89
imp 3689 89
imp 232 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
* 59 877
= 3699 17
imp 3700 89
imp 983 3701
imp 3702 89
imp 3703 89
imp 3698 3704
imp 3705 89
imp 3706 89
imp 3674 3707
imp 3708 89
imp 3709 89
imp 3640 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3638 3724
imp 3725 89
imp 3633 3726
imp 3727 89
+ 779 922
= 3729 914
* 59 575
= 3731 17
imp 2093 3732
imp 1074 3733
imp 1037 3734
imp 3730 3735
imp 3728 3736
all 3737
all 3738
= 2327 877
imp 3740 89
all 3741
imp 3742 89
= 746 0
imp 3743 3744
+ 877 1
= 3746 1046
imp 3747 89
all 3748
imp 3749 89
+ 1038 112
= 3751 1001
= 169 2221
imp 3753 89
all 3754
imp 3755 89
imp 3756 271
all 3757
all 3758
* 1971 5
s 3760
= 885 3761
imp 3762 89
all 3763
imp 3764 89
* 1 3761
+ 3766 420
= 17 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3765 3772
imp 3773 89
imp 3774 89
imp 3759 3775
imp 3776 89
imp 3777 89
imp 232 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
= 618 3649
imp 3787 89
all 3788
imp 3789 89
+ 3654 127
= 17 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 3790 3796
imp 3797 89
imp 3798 89
imp 3647 3799
imp 3800 89
imp 3801 89
imp 232 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
* 59 1046
= 3811 17
imp 3812 89
imp 983 3813
imp 3814 89
imp 3815 89
imp 3810 3816
imp 3817 89
imp 3818 89
imp 3786 3819
imp 3820 89
imp 3821 89
imp 3752 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3750 3836
imp 3837 89
imp 3745 3838
imp 3839 89
imp 983 1076
imp 3311 3841
imp 3287 3842
imp 3253 3843
imp 3840 3844
all 3845
all 3846
all 3847
+ 1010 1
= 3849 1046
imp 3850 89
all 3851
imp 3852 89
imp 3853 992
+ 1046 1
= 3855 1009
imp 3856 89
all 3857
imp 3858 89
+ 1001 112
= 3860 1522
= 169 2334
imp 3862 89
all 3863
imp 3864 89
imp 3865 271
all 3866
all 3867
* 2109 5
s 3869
= 885 3870
imp 3871 89
all 3872
imp 3873 89
* 1 3870
+ 3875 420
= 17 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3874 3881
imp 3882 89
imp 3883 89
imp 3868 3884
imp 3885 89
imp 3886 89
imp 232 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
= 618 3761
imp 3896 89
all 3897
imp 3898 89
+ 3766 127
= 17 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3899 3905
imp 3906 89
imp 3907 89
imp 3759 3908
imp 3909 89
imp 3910 89
imp 232 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 1080
imp 3920 89
imp 3921 89
imp 3895 3922
imp 3923 89
imp 3924 89
imp 3861 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3859 3939
imp 3940 89
imp 3854 3941
imp 3942 89
imp 3405 1242
imp 3381 3944
imp 3347 3945
imp 3943 3946
all 3947
all 3948
all 3949
all 3950
+ 1296 1
= 3952 568
imp 3953 89
all 3954
imp 3955 89
imp 3956 992
= 994 1038
imp 3958 89
all 3959
imp 3960 89
= 999 1805
= 169 2440
imp 3963 89
all 3964
imp 3965 89
imp 3966 271
all 3967
all 3968
* 2222 5
s 3970
= 885 3971
imp 3972 89
all 3973
imp 3974 89
* 1 3971
+ 3976 420
= 17 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3975 3982
imp 3983 89
imp 3984 89
imp 3969 3985
imp 3986 89
imp 3987 89
imp 232 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 1083
imp 3997 89
imp 3998 89
imp 3962 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 3961 4013
imp 4014 89
imp 3957 4015
imp 4016 89
= 875 1009
imp 3515 1243
imp 4018 4019
imp 4017 4020
all 4021
all 4022
all 4023
all 4024
all 4025
spec 1252 575 1280
spec 4026 568 4027
spec 3951 127 4028
spec 3848 619 4029
spec 3739 17 4030
spec 3627 5 4031
spec 3468 1614 4032
mp 3335 4033 1280
= 3436 1
subst 2985 2516 2525 2653 2651
= 3436 2546
refl 3241
law 4038
subst 4037 619 2658 2708 4039
subst 4035 2662 2525 2678 4040
subst 4035 2525 2516 4036 4041
subst 4035 2516 575 1280 4042
mp 3242 4034 4043
mp 2755 4044 1280
mp 2845 4045 1280
mp 1655 4046 2956
refl 2962
law 4048
subst 3240 2962 17 4047 4049
* 829 1
+ 2979 4051
= 4052 2981
= 1 2972
= 2516 575
= 1798 986
imp 4056 89
all 4057
imp 4058 89
= 112 0
imp 4059 4060
= 987 746
imp 4062 89
all 4063
imp 4064 89
= 1520 877
imp 3732 89
imp 983 4067
imp 4068 89
imp 4069 89
imp 1582 4070
imp 4071 89
imp 4072 89
imp 3287 4073
imp 4074 89
imp 4075 89
imp 4066 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4065 4090
imp 4091 89
imp 4061 4092
imp 4093 89
= 1963 922
imp 4095 89
all 4096
imp 4097 89
imp 4098 992
= 1798 779
imp 4100 89
all 4101
imp 4102 89
= 1803 1046
imp 1865 1080
imp 4105 89
imp 4106 89
imp 3381 4107
imp 4108 89
imp 4109 89
imp 4104 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4103 4124
imp 4125 89
imp 4099 4126
imp 4127 89
= 2518 746
* 1787 127
= 4130 112
imp 2925 4131
imp 1731 4132
imp 3461 4133
imp 4129 4134
imp 4128 4135
= 2101 886
imp 4137 89
all 4138
imp 4139 89
imp 4140 3340
= 1963 914
imp 4142 89
all 4143
imp 4144 89
= 1968 1009
imp 2030 3411
imp 4147 89
imp 4148 89
imp 3515 4149
imp 4150 89
imp 4151 89
imp 4146 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4145 4166
imp 4167 89
imp 4141 4168
imp 4169 89
+ 922 575
= 4171 779
* 59 420
= 4173 127
imp 2869 4174
imp 1367 4175
imp 3595 4176
imp 4172 4177
imp 4170 4178
all 4179
= 2214 1414
imp 4181 89
all 4182
imp 4183 89
imp 4184 3473
= 2101 877
imp 4186 89
all 4187
imp 4188 89
= 2106 1038
imp 2168 3545
imp 4191 89
imp 4192 89
imp 3674 4193
imp 4194 89
imp 4195 89
imp 4190 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4189 4210
imp 4211 89
imp 4185 4212
imp 4213 89
+ 886 746
= 4215 914
= 3620 17
imp 2789 4217
imp 1475 4218
imp 1037 4219
imp 4216 4220
imp 4214 4221
all 4222
all 4223
= 2327 1339
imp 4225 89
all 4226
imp 4227 89
imp 4228 3632
= 2214 1046
imp 4230 89
all 4231
imp 4232 89
= 2219 1001
imp 2281 3704
imp 4235 89
imp 4236 89
imp 3786 4237
imp 4238 89
imp 4239 89
imp 4234 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4233 4254
imp 4255 89
imp 4229 4256
imp 4257 89
imp 983 3732
imp 1582 4259
imp 3287 4260
imp 4066 4261
imp 4258 4262
all 4263
all 4264
all 4265
= 3849 1047
imp 4267 89
all 4268
imp 4269 89
imp 4270 992
= 2327 1009
imp 4272 89
all 4273
imp 4274 89
= 2332 1522
imp 3895 2397
imp 4277 89
imp 4278 89
imp 4276 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4275 4293
imp 4294 89
imp 4271 4295
imp 4296 89
imp 1865 1242
imp 3381 4298
imp 4104 4299
imp 4297 4300
all 4301
all 4302
all 4303
all 4304
spec 4026 829 4027
spec 4305 112 4306
spec 4266 420 4307
spec 4224 17 4308
spec 4180 957 4309
spec 4136 1 4310
mp 4094 4311 1280
mp 4055 4312 1280
mp 2755 4313 1280
mp 1693 4314 2900
mp 1277 4315 1280
refl 2965
law 4317
subst 4054 2965 17 4316 4318
subst 4053 17 2965 4319 3231
subst 3239 17 2962 4050 4320
subst 2975 2978 1617 3236 4321
* 5 112
* 1 4323
* 112 420
* 5 4325
* 1 4326
* 420 568
* 112 4328
* 5 4329
* 1 4330
* 5 3032
* 1 4332
* 5 127
* 1 4334
* 127 420
* 5 4336
* 1 4337
* 127 4328
* 5 4339
* 1 4340
* 127 568
* 5 4342
* 1 4343
+ 4341 4344
+ 4338 4345
+ 4335 4346
+ 4333 4347
+ 4331 4348
+ 4327 4349
+ 4324 4350
= 1 2974
+ 4331 4333
+ 4327 4353
+ 4324 4354
+ 4347 4355
* 5 2991
* 17 4328
* 5 4358
* 568 575
* 420 4360
* 17 4361
* 5 4362
* 420 575
* 17 4364
* 5 4365
+ 4363 4366
+ 4359 4367
+ 4357 4368
* 17 127
* 5 4370
* 17 4342
* 5 4372
* 127 4360
* 17 4374
* 5 4375
* 127 575
* 17 4377
* 5 4378
+ 4376 4379
+ 4373 4380
+ 4371 4381
+ 4369 4382
= 4383 1
+ 4333 4346
+ 4331 4385
+ 4327 4386
+ 4324 4387
+ 4335 4388
+ 4379 4368
+ 4376 4390
+ 4373 4391
+ 4371 4392
+ 4357 4393
= 4394 1
+ 4335 4387
+ 4324 4396
+ 4357 4392
+ 4371 4398
+ 4371 1
= 4399 4400
= 4398 1
+ 4335 4386
+ 4327 4403
+ 4357 4391
+ 4373 4405
+ 4373 1
= 4406 4407
= 4405 1
+ 4335 4385
+ 4331 4410
+ 4357 4390
+ 4376 4412
+ 4376 1
= 4413 4414
+ 4379 1
+ 4357 4416
+ 4357 1
+ 4379 4418
= 4417 4419
* 17 3032
+ 4421 8
+ 4421 1
+ 5 4423
= 4422 4424
all 4425
spec 34 4335 1280
spec 4426 4333 4427
spec 4420 4346 4428
refl 4411
law 4430
subst 4415 4410 4348 4429 4431
+ 4357 4414
+ 4376 4418
= 4433 4434
spec 4426 4331 4427
spec 4435 4385 4436
subst 4409 4411 4349 4432 4437
refl 4404
law 4439
subst 4408 4403 4349 4438 4440
+ 4357 4407
+ 4373 4418
= 4442 4443
spec 4426 4327 4427
spec 4444 4386 4445
subst 4402 4404 4350 4441 4446
refl 4397
law 4448
subst 4401 4396 4350 4447 4449
+ 4357 4400
+ 4371 4418
= 4451 4452
spec 4426 4324 4427
spec 4453 4387 4454
subst 4395 4397 4351 4450 4455
+ 4346 4355
+ 4335 4457
+ 4368 4382
+ 4357 4459
= 4460 4418
= 4459 1
+ 4333 4345
+ 4331 4463
+ 4327 4464
+ 4324 4465
+ 4338 4466
+ 4379 4367
+ 4376 4468
+ 4373 4469
+ 4371 4470
+ 4359 4471
= 4472 1
+ 4338 4465
+ 4324 4474
+ 4359 4470
+ 4371 4476
= 4477 4400
= 4476 1
+ 4338 4464
+ 4327 4480
+ 4359 4469
+ 4373 4482
= 4483 4407
= 4482 1
+ 4338 4463
+ 4331 4486
+ 4359 4468
+ 4376 4488
= 4489 4414
+ 4359 4416
+ 4359 1
+ 4379 4492
= 4491 4493
* 112 4360
* 17 4495
+ 4496 8
+ 4496 1
+ 5 4498
= 4497 4499
all 4500
spec 34 4338 1280
spec 4501 4333 4502
spec 4494 4345 4503
refl 4487
law 4505
subst 4490 4486 4385 4504 4506
+ 4359 4414
+ 4376 4492
= 4508 4509
spec 4501 4331 4502
spec 4510 4463 4511
subst 4485 4487 4386 4507 4512
refl 4481
law 4514
subst 4484 4480 4386 4513 4515
+ 4359 4407
+ 4373 4492
= 4517 4518
spec 4501 4327 4502
spec 4519 4464 4520
subst 4479 4481 4387 4516 4521
refl 4475
law 4523
subst 4478 4474 4387 4522 4524
+ 4359 4400
+ 4371 4492
= 4526 4527
spec 4501 4324 4502
spec 4528 4465 4529
subst 4473 4475 4388 4525 4530
+ 4345 4355
+ 4338 4532
+ 4367 4382
+ 4359 4534
= 4535 4492
= 4534 1
+ 4333 4344
+ 4331 4538
+ 4327 4539
+ 4324 4540
+ 4341 4541
+ 4379 4366
+ 4376 4543
+ 4373 4544
+ 4371 4545
+ 4363 4546
= 4547 1
+ 4341 4540
+ 4324 4549
+ 4363 4545
+ 4371 4551
= 4552 4400
= 4551 1
+ 4341 4539
+ 4327 4555
+ 4363 4544
+ 4373 4557
= 4558 4407
= 4557 1
+ 4341 4538
+ 4331 4561
+ 4363 4543
+ 4376 4563
= 4564 4414
+ 4363 4416
+ 4363 1
+ 4379 4567
= 4566 4568
* 575 746
* 568 4570
* 112 4571
* 17 4572
+ 4573 8
+ 4573 1
+ 5 4575
= 4574 4576
all 4577
spec 34 4341 1280
spec 4578 4333 4579
spec 4569 4344 4580
refl 4562
law 4582
subst 4565 4561 4463 4581 4583
+ 4363 4414
+ 4376 4567
= 4585 4586
spec 4578 4331 4579
spec 4587 4538 4588
subst 4560 4562 4464 4584 4589
refl 4556
law 4591
subst 4559 4555 4464 4590 4592
+ 4363 4407
+ 4373 4567
= 4594 4595
spec 4578 4327 4579
spec 4596 4539 4597
subst 4554 4556 4465 4593 4598
refl 4550
law 4600
subst 4553 4549 4465 4599 4601
+ 4363 4400
+ 4371 4567
= 4603 4604
spec 4578 4324 4579
spec 4605 4540 4606
subst 4548 4550 4466 4602 4607
+ 4344 4355
+ 4341 4609
+ 4366 4382
+ 4363 4611
= 4612 4567
= 4611 1
+ 4344 4354
+ 4324 4615
+ 4366 4381
+ 4371 4617
= 4618 4400
= 4617 1
+ 4344 4353
+ 4327 4621
+ 4366 4380
+ 4373 4623
= 4624 4407
= 4623 1
+ 4344 4333
+ 4331 4627
+ 4366 4379
+ 4376 4629
= 4630 4414
+ 4366 1
+ 1 4366
= 4632 4633
spec 15 4344 1280
spec 4634 4333 4635
refl 4628
law 4637
subst 4631 4627 4538 4636 4638
+ 4366 4414
+ 4376 4632
= 4640 4641
* 568 746
* 112 4643
* 17 4644
+ 4645 8
+ 4645 1
+ 5 4647
= 4646 4648
all 4649
spec 34 4344 1280
spec 4650 4331 4651
spec 4642 4333 4652
subst 4626 4628 4539 4639 4653
refl 4622
law 4655
subst 4625 4621 4539 4654 4656
+ 4366 4407
+ 4373 4632
= 4658 4659
spec 4650 4327 4651
spec 4660 4353 4661
subst 4620 4622 4540 4657 4662
refl 4616
law 4664
subst 4619 4615 4540 4663 4665
+ 4366 4400
+ 4371 4632
= 4667 4668
spec 4650 4324 4651
spec 4669 4354 4670
subst 4614 4616 4541 4666 4671
refl 4610
law 4673
subst 4613 4609 4541 4672 4674
+ 4367 1
+ 4363 4632
= 4676 4677
+ 4573 5
+ 4679 1
= 4680 4574
all 4681
spec 23 4341 1280
spec 4682 4344 4683
spec 4678 4355 4684
subst 4537 4610 4542 4675 4685
subst 4537 4542 4466 4608 4686
refl 4533
law 4688
subst 4536 4532 4466 4687 4689
+ 4368 1
+ 4359 4676
= 4691 4692
+ 4496 5
+ 4694 1
= 4695 4497
all 4696
spec 23 4338 1280
spec 4697 4345 4698
spec 4693 4355 4699
subst 4462 4533 4467 4690 4700
subst 4462 4467 4388 4531 4701
refl 4458
law 4703
subst 4461 4457 4388 4702 4704
+ 4369 1
+ 4357 4691
= 4706 4707
+ 4421 5
+ 4709 1
= 4710 4422
all 4711
spec 23 4335 1280
spec 4712 4346 4713
spec 4708 4355 4714
subst 4384 4458 4389 4705 4715
subst 4384 4389 4351 4456 4716
+ 4347 2966
+ 4369 2973
= 4719 4706
= 2973 1
+ 4324 4333
* 2658 4722
+ 4371 4379
* 2540 4724
= 4725 1
+ 4327 4331
+ 4722 4727
+ 4373 4376
+ 4724 4729
= 4730 1
+ 4333 4727
+ 4324 4732
+ 4379 4729
+ 4371 4734
= 4735 4400
= 4734 1
+ 4333 4331
+ 4327 4738
+ 4379 4376
+ 4373 4740
= 4741 4407
+ 1 4379
= 4416 4743
spec 15 4333 1280
spec 4744 4331 4745
refl 4739
law 4747
subst 4742 4738 4353 4746 4748
+ 4379 4407
+ 4373 4416
= 4750 4751
* 420 746
* 112 4753
* 17 4754
+ 4755 8
+ 4755 1
+ 5 4757
= 4756 4758
all 4759
spec 34 4333 1280
spec 4760 4327 4761
spec 4752 4331 4762
subst 4737 4739 4354 4749 4763
refl 4733
law 4765
subst 4736 4732 4354 4764 4766
+ 4724 1
+ 4371 4416
= 4768 4769
* 17 4325
+ 4771 5
+ 4772 1
+ 4771 8
= 4773 4774
all 4775
spec 23 4324 1280
spec 4776 4333 4777
spec 4770 4727 4778
subst 4731 4733 4355 4767 4779
* 51 4722
* 420 4722
+ 4781 4782
* 51 4724
* 568 4724
+ 4784 4785
= 4786 1
+ 4722 4782
+ 4724 4785
= 4789 4768
= 4785 1
* 420 4324
* 420 4333
+ 4792 4793
* 568 4371
* 568 4379
+ 4795 4796
= 4797 1
+ 4327 4793
+ 4373 4796
= 4800 4407
= 4796 1
* 420 4332
* 1 4803
* 568 4378
* 5 4805
= 4806 59
= 4805 1
* 420 3032
* 5 4809
* 568 4377
* 17 4811
= 4812 70
= 4811 1
* 4325 568
* 4342 1
* 127 3046
= 4816 4817
* 420 5
* 4819 1
* 420 59
= 4820 4821
all 4822
spec 86 112 1280
spec 4823 420 4824
spec 4818 568 4825
* 420 112
* 4827 568
* 568 127
* 4829 575
= 4830 3037
spec 3048 112 3049
refl 4828
law 4833
subst 4831 4827 4325 4832 4834
= 1 4830
* 4829 1
* 127 1
* 568 4838
= 4837 4839
* 575 5
* 4841 1
* 575 59
= 4842 4843
all 4844
spec 86 420 1280
spec 4845 112 4846
spec 4840 568 4847
subst 4836 4828 4809 4848 4834
subst 4814 4828 4815 4835 4849
subst 4814 4815 4329 4826 4850
refl 4810
law 4852
subst 4813 4809 4329 4851 4853
* 5 420
* 4855 3032
* 2992 1
* 17 3046
= 4857 4858
* 148 1
* 112 59
= 4860 4861
all 4862
spec 86 5 1280
spec 4863 420 4864
spec 4859 3032 4865
* 4819 3032
* 3025 4377
* 1 4377
= 4868 4869
spec 3048 5 3049
refl 4867
law 4872
subst 4870 4819 4855 4871 4873
= 1 4868
* 3025 1
* 568 70
= 4876 4877
spec 4845 5 4846
spec 4878 3032 4879
subst 4875 4867 4803 4880 4873
subst 4808 4867 4856 4874 4881
subst 4808 4856 4810 4866 4882
subst 4808 4810 4330 4854 4883
refl 4804
law 4885
subst 4807 4803 4330 4884 4886
* 1 420
* 4888 4332
* 5 568
* 4890 1
* 5 3046
= 4891 4892
spec 86 1 1280
spec 85 420 4894
spec 4893 4332 4895
* 420 1
* 4897 4332
* 568 5
* 4899 4378
* 1 4378
= 4900 4901
spec 3048 1 3049
refl 4898
law 4904
subst 4902 4897 4888 4903 4905
= 1 4900
* 4899 1
* 568 59
= 4908 4909
spec 4845 1 4846
spec 4910 4332 4911
subst 4907 4898 4793 4912 4905
subst 4802 4898 4889 4906 4913
subst 4802 4889 4804 4896 4914
subst 4802 4804 4331 4887 4915
refl 4799
law 4917
subst 4801 4793 4331 4916 4918
+ 1 4796
= 4797 4920
= 4795 1
* 420 4323
* 1 4923
* 568 4370
* 5 4925
= 4926 59
= 4925 1
* 5 4827
* 17 4829
= 4930 70
refl 4929
law 4932
subst 4931 4827 4325 4832 4933
* 4855 112
spec 4859 112 4865
* 4819 112
* 3025 127
* 1 127
= 4938 4939
refl 4937
law 4941
subst 4940 4819 4855 4871 4942
= 1 4938
spec 4878 112 4879
subst 4944 4937 4923 4945 4942
subst 4928 4937 4935 4943 4946
subst 4928 4935 4929 4936 4947
subst 4928 4929 4326 4934 4948
refl 4924
law 4950
subst 4927 4923 4326 4949 4951
* 4888 4323
spec 4893 4323 4895
* 4897 4323
* 4899 4370
* 1 4370
= 4956 4957
refl 4955
law 4959
subst 4958 4897 4888 4903 4960
= 1 4956
spec 4910 4323 4911
subst 4962 4955 4792 4963 4960
subst 4922 4955 4953 4961 4964
subst 4922 4953 4924 4954 4965
subst 4922 4924 4327 4952 4966
refl 4794
law 4968
subst 4921 4792 4327 4967 4969
subst 4798 4799 4727 4919 4970
* 568 4400
+ 4795 3046
= 4972 4973
* 575 8
+ 4841 3036
= 4975 4976
all 4977
spec 74 420 1280
spec 4978 4324 4979
spec 4974 4333 4980
subst 4791 4794 4727 4971 4981
refl 4788
law 4983
subst 4790 4782 4727 4982 4984
+ 1 4785
= 4786 4986
= 4784 1
* 51 4324
* 51 4333
+ 4989 4990
* 51 4371
* 51 4379
+ 4992 4993
= 4994 1
+ 4324 4990
+ 4371 4993
= 4997 4400
spec 56 4333 1280
refl 4996
law 5000
subst 4998 4990 4333 4999 5001
+ 1 4993
= 4994 5003
spec 56 4324 1280
refl 4991
law 5006
subst 5004 4989 4324 5005 5007
subst 4995 4996 4722 5002 5008
* 51 4400
+ 4992 55
= 5010 5011
* 51 8
+ 218 55
= 5013 5014
all 5015
spec 74 51 1280
spec 5016 4324 5017
spec 5012 4333 5018
subst 4988 4991 4722 5009 5019
refl 4783
law 5021
subst 4987 4781 4722 5020 5022
subst 4787 4788 4728 4985 5023
spec 3187 4722 3188
subst 4726 4783 4728 5024 5025
subst 4726 4728 4355 4780 5026
* 2658 2965
* 2540 2972
= 5029 3185
= 2972 1
* 1 4890
+ 64 5032
* 5033 112
* 5 17
* 17 575
* 5 5036
+ 5035 5037
* 5038 127
= 5039 1
* 64 112
* 5032 112
+ 5041 5042
* 5035 127
* 5037 127
+ 5044 5045
= 5046 1
+ 4324 5042
+ 4371 5045
= 5049 4400
= 5045 1
* 4890 112
* 1 5052
* 5036 127
* 5 5054
= 5055 59
= 5054 1
* 5 3027
* 575 127
* 17 5059
= 5060 70
spec 3038 112 3039
refl 5058
law 5063
subst 5061 3027 3032 5062 5064
* 5036 1
* 17 3036
= 5066 5067
spec 4863 568 4864
spec 5068 112 5069
subst 5057 5058 4332 5065 5070
refl 5053
law 5072
subst 5056 5052 4332 5071 5073
* 5037 1
* 5 5066
= 5075 5076
spec 85 4890 4894
spec 5077 112 5078
subst 5051 5053 4333 5074 5079
refl 5048
law 5081
subst 5050 5042 4333 5080 5082
+ 1 5045
= 5046 5084
* 5035 1
* 5 70
= 5086 5087
spec 85 5 4894
spec 5088 112 5089
refl 5043
law 5091
subst 5085 5041 4324 5090 5092
subst 5047 5048 4722 5083 5093
* 5038 1
+ 5086 5075
= 5095 5096
* 17 112
+ 5098 5
* 5099 1
* 5098 1
+ 5101 59
= 5100 5102
all 5103
spec 80 64 1280
spec 5104 5032 5105
spec 5097 112 5106
subst 5040 5043 4722 5094 5107
= 2972 4939
= 2971 1
+ 5 4890
* 5111 1
+ 17 5036
* 5113 5
= 5114 1
+ 59 4891
* 5036 5
+ 69 5117
= 5118 1
+ 64 4891
+ 5035 5117
+ 5035 1
= 5121 5122
= 5117 1
* 5 3047
* 5 575
* 17 5126
= 5127 1
* 64 568
spec 5088 568 5089
* 69 575
= 5131 3037
* 1 17
= 70 5133
spec 66 5 1280
spec 5134 1 5135
refl 3620
law 5137
subst 5132 59 64 5136 5138
= 1 5131
spec 4863 1 4864
spec 84 568 5141
subst 5140 3620 5125 5142 5138
subst 5128 3620 5129 5139 5143
subst 5128 5129 5032 5130 5144
* 17 4841
= 5146 70
spec 3038 1 3039
refl 4892
law 5149
subst 5147 3046 3047 5148 5150
spec 5068 1 5069
subst 5124 4892 5125 5151 5152
subst 5124 5125 5032 5145 5153
refl 5120
law 5155
subst 5123 4891 5032 5154 5156
+ 1 5117
= 5118 5158
refl 5116
law 5160
subst 5159 59 64 5136 5161
subst 5119 5120 5033 5157 5162
* 5113 1
+ 70 5066
= 5164 5165
* 135 1
+ 309 59
= 5167 5168
all 5169
spec 80 5 1280
spec 5170 4890 5171
spec 5166 1 5172
subst 5115 5116 5033 5163 5173
= 2971 64
= 1617 1
* 2540 5
* 2612 17
= 5178 1
+ 218 4899
* 575 17
+ 3004 5181
= 5182 1
+ 5 4899
+ 17 5181
= 5185 25
spec 3038 5 3039
refl 5184
law 5188
subst 5186 4899 4890 5187 5189
+ 1 5181
= 5182 5191
spec 56 5 1280
refl 5180
law 5194
subst 5192 218 5 5193 5195
subst 5183 5184 5111 5190 5196
spec 3221 5 3222
subst 5179 5180 5111 5197 5198
= 1617 5133
refl 957
law 5201
subst 5200 829 2540 2649 5202
subst 5176 5177 5111 5199 5203
refl 2964
law 5205
subst 5175 957 5111 5204 5206
subst 5110 5112 5033 5174 5207
subst 5109 2964 5033 5208 4318
subst 5031 5034 4722 5108 5209
refl 5028
law 5211
subst 5030 2965 4722 5210 5212
* 1 2972
= 2973 5214
refl 2966
law 5216
subst 5215 619 2658 2708 5217
subst 4721 5028 4723 5213 5218
subst 4721 4723 4355 5027 5219
refl 4718
law 5221
subst 4720 2966 4355 5220 5222
+ 1 2973
= 2974 5224
= 2970 1
+ 4335 4338
* 2540 5227
+ 4357 4359
* 2612 5229
= 5230 1
+ 5227 4345
+ 5229 1
+ 4357 4492
= 5233 5234
spec 4712 4338 4713
spec 5235 4345 5236
* 51 5227
* 568 5227
+ 5238 5239
* 51 5229
* 575 5229
+ 5241 5242
= 5243 1
+ 5227 5239
+ 5229 5242
= 5246 5233
= 5242 1
+ 4344 4341
spec 4634 4341 4635
* 568 4335
* 568 4338
+ 5251 5252
* 575 4357
* 575 4359
+ 5254 5255
= 5256 1
+ 4344 5252
+ 4366 5255
= 5259 4632
= 5255 1
* 568 4337
* 1 5262
* 575 4358
* 5 5264
= 5265 59
= 5264 1
* 568 4336
* 5 5268
* 575 4328
* 17 5270
= 5271 70
= 5270 1
* 568 420
* 127 5274
* 575 568
* 420 5276
= 5277 4897
spec 3038 420 3039
refl 5275
law 5280
subst 5278 5274 4328 5279 5281
* 4342 420
* 4364 1
* 420 3036
= 5284 5285
all 4910
spec 86 127 1280
spec 5287 568 5288
spec 5286 420 5289
* 4829 420
* 575 420
* 5292 568
= 5293 3047
spec 3038 127 3039
refl 5291
law 5296
subst 5294 4829 4342 5295 5297
= 1 5293
* 5292 1
* 575 4897
= 5300 5301
* 746 5
* 5303 1
* 746 59
= 5304 5305
all 5306
spec 86 568 1280
spec 5307 127 5308
spec 5302 420 5309
subst 5299 5291 5268 5310 5297
subst 5273 5291 5283 5298 5311
subst 5273 5283 5275 5290 5312
subst 5273 5275 4339 5282 5313
refl 5269
law 5315
subst 5272 5268 4339 5314 5316
* 4890 4336
spec 5068 4336 5069
* 4899 4336
* 5181 4328
* 1 4328
= 5321 5322
refl 5320
law 5324
subst 5323 4899 4890 5187 5325
= 1 5321
* 5181 1
* 575 70
= 5328 5329
spec 5307 5 5308
spec 5330 4336 5331
subst 5327 5320 5262 5332 5325
subst 5267 5320 5318 5326 5333
subst 5267 5318 5269 5319 5334
subst 5267 5269 4340 5317 5335
refl 5263
law 5337
subst 5266 5262 4340 5336 5338
* 3047 4337
* 5126 1
* 5 3036
= 5341 5342
spec 85 568 4894
spec 5343 4337 5344
* 3046 4337
* 4841 4358
* 1 4358
= 5347 5348
refl 5346
law 5350
subst 5349 3046 3047 5148 5351
= 1 5347
spec 5307 1 5308
spec 4844 4337 5354
subst 5353 5346 5252 5355 5351
subst 5261 5346 5340 5352 5356
subst 5261 5340 5263 5345 5357
subst 5261 5263 4341 5339 5358
refl 5258
law 5360
subst 5260 5252 4341 5359 5361
+ 1 5255
= 5256 5363
= 5254 1
* 568 4334
* 1 5366
* 575 2991
* 5 5368
= 5369 59
= 5368 1
* 5 4829
* 17 5292
= 5373 70
refl 5372
law 5375
subst 5374 4829 4342 5295 5376
* 4890 127
spec 5068 127 5069
* 4899 127
* 5181 420
= 5381 4888
refl 5380
law 5383
subst 5382 4899 4890 5187 5384
= 1 5381
spec 5330 127 5331
subst 5386 5380 5366 5387 5384
subst 5371 5380 5378 5385 5388
subst 5371 5378 5372 5379 5389
subst 5371 5372 4343 5377 5390
refl 5367
law 5392
subst 5370 5366 4343 5391 5393
* 3047 4334
spec 5343 4334 5344
* 3046 4334
* 4841 2991
* 1 2991
= 5398 5399
refl 5397
law 5401
subst 5400 3046 3047 5148 5402
= 1 5398
spec 4844 4334 5354
subst 5404 5397 5251 5405 5402
subst 5365 5397 5395 5403 5406
subst 5365 5395 5367 5396 5407
subst 5365 5367 4344 5394 5408
refl 5253
law 5410
subst 5364 5251 4344 5409 5411
subst 5257 5258 5249 5362 5412
* 575 4418
+ 5254 3036
= 5414 5415
* 746 8
* 746 1
+ 5303 5418
= 5417 5419
all 5420
spec 74 568 1280
spec 5421 4335 5422
spec 5416 4338 5423
subst 5248 5253 5249 5413 5424
subst 5248 5249 4345 5250 5425
refl 5245
law 5427
subst 5247 5239 4345 5426 5428
+ 1 5242
= 5243 5430
= 5241 1
* 51 4335
* 51 4338
+ 5433 5434
* 51 4357
* 51 4359
+ 5436 5437
= 5438 1
+ 4335 5434
+ 4357 5437
= 5441 4418
spec 56 4338 1280
refl 5440
law 5444
subst 5442 5434 4338 5443 5445
+ 1 5437
= 5438 5447
spec 56 4335 1280
refl 5435
law 5450
subst 5448 5433 4335 5449 5451
subst 5439 5440 5227 5446 5452
* 51 4418
+ 5436 55
= 5454 5455
spec 5016 4335 5017
spec 5456 4338 5457
subst 5432 5435 5227 5453 5458
refl 5240
law 5460
subst 5431 5238 5227 5459 5461
subst 5244 5245 5232 5429 5462
spec 3221 5227 3222
subst 5231 5240 5232 5463 5464
subst 5231 5232 4347 5237 5465
* 2540 2962
* 2612 2969
= 5468 3219
= 2969 1
* 1 4855
+ 64 5471
* 5472 127
* 5 2992
+ 5035 5474
* 5475 420
= 5476 1
* 64 127
* 5471 127
+ 5478 5479
* 5035 420
* 5474 420
+ 5481 5482
= 5483 1
+ 4335 5479
+ 4357 5482
= 5486 4418
= 5482 1
* 4855 127
* 1 5489
* 2992 420
* 5 5491
= 5492 59
= 5491 1
* 420 127
* 5 5495
* 17 5274
= 5497 70
spec 3048 127 3049
refl 5496
law 5500
subst 5498 5495 4336 5499 5501
spec 4859 127 4865
subst 5494 5496 4337 5502 5503
refl 5490
law 5505
subst 5493 5489 4337 5504 5506
* 5474 1
* 5 4857
= 5508 5509
spec 85 4855 4894
spec 5510 127 5511
subst 5488 5490 4338 5507 5512
refl 5485
law 5514
subst 5487 5479 4338 5513 5515
+ 1 5482
= 5483 5517
spec 5088 127 5089
refl 5480
law 5520
subst 5518 5478 4335 5519 5521
subst 5484 5485 5227 5516 5522
* 5475 1
+ 5086 5508
= 5524 5525
spec 5104 5471 5105
spec 5526 127 5527
subst 5477 5480 5227 5523 5528
= 2969 4888
= 2968 1
+ 1 4888
* 5 5532
* 17 5111
= 5534 1
* 5 4888
+ 59 5536
* 17 4890
+ 69 5538
= 5539 1
+ 64 5536
+ 5035 5538
= 5542 5122
= 5538 1
* 64 420
spec 5088 420 5089
* 69 568
= 5547 3047
refl 4173
law 5549
subst 5548 59 64 5136 5550
= 1 5547
spec 84 420 5141
subst 5552 4173 5536 5553 5550
subst 5544 4173 5545 5551 5554
subst 5544 5545 5471 5546 5555
refl 5541
law 5557
subst 5543 5536 5471 5556 5558
+ 1 5538
= 5539 5560
refl 5537
law 5562
subst 5561 59 64 5136 5563
subst 5540 5541 5472 5559 5564
* 112 8
+ 148 309
= 5566 5567
all 5568
spec 74 5 1280
spec 5569 1 5570
spec 72 4888 5571
subst 5535 5537 5472 5565 5572
= 2968 70
= 957 1
* 2658 1
= 5177 1
+ 55 4897
= 5180 1
+ 1 4897
= 5184 8
refl 5580
law 5582
subst 5581 4897 4888 4903 5583
+ 1 4899
= 5180 5585
spec 56 1 1280
refl 5578
law 5588
subst 5586 55 1 5587 5589
subst 5579 5580 5532 5584 5590
spec 3187 1 3188
subst 5577 5578 5532 5591 5592
= 957 64
refl 1614
law 5595
subst 5594 619 2658 2708 5596
subst 5575 5576 5532 5593 5597
refl 2961
law 5599
subst 5574 1614 5532 5598 5600
subst 5531 5533 5472 5573 5601
subst 5530 2961 5472 5602 4049
subst 5470 5473 5227 5529 5603
refl 5467
law 5605
subst 5469 2962 5227 5604 5606
* 1 2969
= 2970 5608
refl 2963
law 5610
subst 5609 829 2540 2649 5611
subst 5226 5467 5228 5607 5612
subst 5226 5228 4347 5466 5613
refl 2967
law 5615
subst 5225 2963 4347 5614 5616
subst 2975 4718 4356 5223 5617
subst 2975 4356 4351 4717 5618
subst 4352 2967 4351 5619 5616
* 5 4328
* 1 5621
+ 5622 5032
+ 5471 5623
+ 64 5624
+ 112 127
* 5625 5626
* 17 4360
* 5 5628
+ 5629 5037
+ 5474 5630
+ 5035 5631
+ 127 420
* 5632 5633
= 5634 1
+ 4324 4335
+ 5636 4387
+ 4371 4357
+ 5638 4392
= 5639 1
+ 5638 1
= 5641 4452
spec 4776 4335 4777
spec 5642 4387 5643
subst 5640 4397 4351 4450 5644
* 64 5626
* 5624 5626
+ 5646 5647
* 5035 5633
* 5631 5633
+ 5649 5650
= 5651 1
+ 5636 5647
+ 5638 5650
= 5654 5641
= 5650 1
+ 4327 4338
+ 5657 4464
+ 4373 4359
+ 5659 4469
= 5660 1
+ 5659 1
= 5662 4518
* 112 4364
* 17 5664
+ 5665 5
+ 5666 1
+ 5665 8
= 5667 5668
all 5669
spec 23 4327 1280
spec 5670 4338 5671
spec 5663 4464 5672
subst 5661 4481 4387 4516 5673
* 5471 5626
* 5623 5626
+ 5675 5676
* 5474 5633
* 5630 5633
+ 5678 5679
= 5680 1
+ 5657 5676
+ 5659 5679
= 5683 5662
= 5679 1
+ 4331 4341
+ 5686 4538
+ 4376 4363
+ 5688 4543
= 5689 1
+ 5688 1
= 5691 4586
* 420 4570
* 112 5693
* 17 5694
+ 5695 5
+ 5696 1
+ 5695 8
= 5697 5698
all 5699
spec 23 4331 1280
spec 5700 4341 5701
spec 5692 4538 5702
subst 5690 4562 4464 4584 5703
* 5622 5626
* 5032 5626
+ 5705 5706
* 5629 5633
* 5037 5633
+ 5708 5709
= 5710 1
+ 5686 5706
+ 5688 5709
= 5713 5691
= 5709 1
* 5032 127
+ 5042 5716
* 5037 420
+ 5045 5718
= 5719 1
+ 4333 5716
+ 4379 5718
= 5722 4416
= 5718 1
* 1 5378
* 5036 420
* 5 5726
= 5727 59
= 5726 1
subst 5729 5372 4343 5377 5379
refl 5725
law 5731
subst 5728 5378 4343 5730 5732
spec 5077 127 5078
subst 5724 5725 4344 5733 5734
refl 5721
law 5736
subst 5723 5716 4344 5735 5737
+ 1 5718
= 5719 5739
refl 5717
law 5741
subst 5740 5042 4333 5080 5742
subst 5720 5721 4538 5738 5743
* 5037 128
+ 5045 5075
= 5745 5746
* 112 746
* 17 5748
* 5749 8
* 5749 5
* 5749 1
+ 5751 5752
= 5750 5753
all 5754
spec 74 5032 1280
spec 5755 112 5756
spec 5747 127 5757
subst 5715 5717 4538 5744 5758
refl 5712
law 5760
subst 5714 5706 4538 5759 5761
+ 1 5709
= 5710 5763
= 5708 1
* 5622 112
* 5622 127
+ 5766 5767
* 5629 127
* 5629 420
+ 5769 5770
= 5771 1
+ 4331 5767
+ 4376 5770
= 5774 4414
= 5770 1
* 5621 127
* 1 5777
* 5628 420
* 5 5779
= 5780 59
= 5779 1
* 4328 127
* 5 5783
* 4360 420
* 17 5785
= 5786 70
= 5785 1
* 420 4342
* 568 4364
= 5790 1
* 4336 568
* 4328 1
* 420 3046
= 5793 5794
spec 5287 420 5288
spec 5795 568 5796
* 5495 568
* 5274 575
= 5799 3037
refl 5798
law 5801
subst 5800 5495 4336 5499 5802
= 1 5799
* 5274 1
* 568 4897
= 5805 5806
spec 4845 127 4846
spec 5807 568 5808
subst 5804 5798 5789 5809 5802
subst 5791 5798 5792 5803 5810
subst 5791 5792 4339 5797 5811
* 420 4829
* 568 5292
= 5814 3046
refl 5813
law 5816
subst 5815 4829 4342 5295 5817
* 4360 1
* 568 3036
= 5819 5820
spec 4845 568 4846
spec 5821 127 5822
subst 5788 5813 5789 5818 5823
subst 5788 5789 4339 5812 5824
refl 5784
law 5826
subst 5787 5783 4339 5825 5827
* 5628 1
* 17 5819
= 5829 5830
spec 4863 4328 4864
spec 5831 127 5832
subst 5782 5784 4340 5828 5833
refl 5778
law 5835
subst 5781 5777 4340 5834 5836
* 5629 1
* 5 5829
= 5838 5839
spec 85 5621 4894
spec 5840 127 5841
subst 5776 5778 4341 5837 5842
refl 5773
law 5844
subst 5775 5767 4341 5843 5845
+ 1 5770
= 5771 5847
= 5769 1
* 5621 112
* 1 5850
* 5628 127
* 5 5852
= 5853 59
= 5852 1
* 4328 112
* 5 5856
* 4360 127
* 17 5858
= 5859 70
= 5858 1
* 420 3027
* 568 5059
= 5863 3046
refl 5862
law 5865
subst 5864 3027 3032 5062 5866
spec 5821 112 5822
subst 5861 5862 4809 5867 5868
subst 5861 4809 4329 4851 5869
refl 5857
law 5871
subst 5860 5856 4329 5870 5872
spec 5831 112 5832
subst 5855 5857 4330 5873 5874
refl 5851
law 5876
subst 5854 5850 4330 5875 5877
spec 5840 112 5841
subst 5849 5851 4331 5878 5879
refl 5768
law 5881
subst 5848 5766 4331 5880 5882
subst 5772 5773 5686 5846 5883
* 5629 128
+ 5769 5838
= 5885 5886
* 112 4570
* 17 5888
* 5889 8
* 5889 5
* 5889 1
+ 5891 5892
= 5890 5893
all 5894
spec 74 5622 1280
spec 5895 112 5896
spec 5887 127 5897
subst 5765 5768 5686 5884 5898
refl 5707
law 5900
subst 5764 5705 5686 5899 5901
subst 5711 5712 5687 5762 5902
* 5630 1
+ 5838 5075
= 5904 5905
+ 5889 5
* 5907 1
+ 5892 59
= 5908 5909
all 5910
spec 80 5622 1280
spec 5911 5032 5912
spec 5906 5626 5913
subst 5685 5707 5687 5903 5914
subst 5685 5687 4464 5704 5915
refl 5682
law 5917
subst 5684 5676 4464 5916 5918
+ 1 5679
= 5680 5920
= 5678 1
* 5471 112
+ 5923 5479
* 5474 127
+ 5925 5482
= 5926 1
+ 4327 5479
+ 4373 5482
= 5929 4407
refl 5928
law 5931
subst 5930 5479 4338 5513 5932
= 5926 5517
= 5925 1
* 1 4935
* 2992 127
* 5 5937
= 5938 59
= 5937 1
subst 5940 4929 4326 4934 4936
refl 5936
law 5942
subst 5939 4935 4326 5941 5943
spec 5510 112 5511
subst 5935 5936 4327 5944 5945
refl 5924
law 5947
subst 5934 5923 4327 5946 5948
subst 5927 5928 5657 5933 5949
* 5474 128
+ 5925 5508
= 5951 5952
* 17 3112
* 5954 8
* 5954 5
* 5954 1
+ 5956 5957
= 5955 5958
all 5959
spec 74 5471 1280
spec 5960 112 5961
spec 5953 127 5962
subst 5922 5924 5657 5950 5963
refl 5677
law 5965
subst 5921 5675 5657 5964 5966
subst 5681 5682 5658 5919 5967
* 5631 1
+ 5508 5904
= 5969 5970
+ 5954 5
* 5972 1
+ 5957 59
= 5973 5974
all 5975
spec 80 5471 1280
spec 5976 5623 5977
spec 5971 5626 5978
subst 5656 5677 5658 5968 5979
subst 5656 5658 4387 5674 5980
refl 5653
law 5982
subst 5655 5647 4387 5981 5983
+ 1 5650
= 5651 5985
= 5649 1
+ 5041 5478
+ 5044 5481
= 5989 1
+ 4324 5478
+ 4371 5481
= 5992 4400
refl 5991
law 5994
subst 5993 5478 4335 5519 5995
+ 1 5481
= 5989 5997
refl 5988
law 5999
subst 5998 5041 4324 5090 6000
subst 5990 5991 5636 5996 6001
* 5035 128
+ 5044 5086
= 6003 6004
* 5098 8
* 5098 5
+ 6007 5101
= 6006 6008
all 6009
spec 74 64 1280
spec 6010 112 6011
spec 6005 127 6012
subst 5987 5988 5636 6002 6013
refl 5648
law 6015
subst 5986 5646 5636 6014 6016
subst 5652 5653 5637 5984 6017
* 5632 1
+ 5086 5969
= 6019 6020
spec 5104 5624 5105
spec 6021 5626 6022
subst 5635 5648 5637 6018 6023
subst 5635 5637 4351 5645 6024
* 5625 1513
* 5632 1788
= 6027 6019
+ 420 1
+ 1 420
= 6029 6030
spec 15 127 1280
spec 6031 112 6032
refl 6026
law 6034
subst 6028 1513 5626 6033 6035
* 1 1788
= 2959 6037
= 2958 1
* 5111 5532
* 5113 5111
= 6041 1
+ 5472 5623
+ 5475 1
+ 5474 1
+ 5035 6045
= 6044 6046
+ 5099 1
+ 5098 8
= 6048 6049
all 6050
spec 23 64 1280
spec 6051 5471 6052
spec 6047 5623 6053
* 4890 5532
+ 5533 6055
* 5036 5111
+ 5534 6057
= 6058 1
+ 5472 6055
+ 5475 6057
= 6061 6044
= 6057 1
+ 5032 5622
+ 5037 1
+ 1 5037
= 6065 6066
spec 15 5032 1280
spec 6067 5622 6068
* 4890 4888
+ 4891 6070
* 5036 4890
+ 5117 6072
= 6073 1
+ 5032 6070
+ 5037 6072
= 6076 6065
= 6072 1
* 5 5322
* 5 4360
* 17 6080
= 6081 1
* 64 4328
spec 5088 4328 5089
* 59 4328
* 69 4360
* 1 4360
= 6086 6087
refl 6085
law 6089
subst 6088 59 64 5136 6090
= 1 6086
spec 84 4328 5141
subst 6092 6085 6079 6093 6090
subst 6082 6085 6083 6091 6094
subst 6082 6083 5622 6084 6095
* 568 4888
* 5 6097
* 575 4890
* 17 6099
= 6100 70
= 6099 1
* 1 5274
* 5 5276
= 6104 59
refl 6103
law 6106
subst 6105 5274 4328 5279 6107
* 3047 420
spec 5343 420 5344
* 3046 420
* 4841 568
= 6112 3047
refl 6111
law 6114
subst 6113 3046 3047 5148 6115
= 1 6112
spec 4844 420 5354
subst 6117 6111 6097 6118 6115
subst 6102 6111 6109 6116 6119
subst 6102 6109 6103 6110 6120
subst 6102 6103 5322 6108 6121
refl 6098
law 6123
subst 6101 6097 5322 6122 6124
spec 5068 4888 5069
subst 6078 6098 6079 6125 6126
subst 6078 6079 5622 6096 6127
refl 6075
law 6129
subst 6077 6070 5622 6128 6130
+ 1 6072
= 6073 6132
refl 6071
law 6134
subst 6133 4891 5032 5154 6135
subst 6074 6075 6064 6131 6136
* 5036 8
+ 5117 5066
= 6138 6139
* 5748 8
* 5748 5
* 5748 1
+ 6142 6143
= 6141 6144
all 6145
spec 74 4890 1280
spec 6146 1 6147
spec 6140 4888 6148
subst 6063 6071 6064 6137 6149
subst 6063 6064 5623 6069 6150
refl 6060
law 6152
subst 6062 6055 5623 6151 6153
+ 1 6057
= 6058 6155
refl 6056
law 6157
subst 6156 5533 5472 5573 6158
subst 6059 6060 6043 6154 6159
spec 5166 5532 5172
subst 6042 6056 6043 6160 6161
subst 6042 6043 5625 6054 6162
* 5111 1614
* 5113 957
= 6165 5164
refl 6164
law 6167
subst 6166 1614 5532 5598 6168
* 1 957
= 2958 6170
refl 1615
law 6172
subst 6171 957 5111 5204 6173
subst 6039 6164 6040 6169 6174
subst 6039 6040 5625 6163 6175
refl 1616
law 6177
subst 6038 1615 5625 6176 6178
subst 2960 6026 5627 6036 6179
subst 2960 5627 4351 6025 6180
subst 2960 4351 2967 5620 6181
subst 2960 2967 1617 4322 6182
mp 1618 2957 6183
mp 1613 1280 6184
intro 6185
gen 6186
mp 1279 1281 6187
intro 6188
dne 6189
mp 1506 1280 6190
intro 6191
gen 6192
mp 1279 1281 6193
intro 6194
dne 6195
mp 1398 1280 6196
intro 6197
gen 6198
mp 1279 1281 6199
intro 6200
dne 6201
intro 6202
intro 6203
intro 6204
gen 6205
gen 6206
gen 6207
gen 6208
gen 6209
intro 6210
mp 1101 1280 1280
intro 6212
intro 6213
mp 1103 1280 6214
intro 6215
dne 6216
spec 996 112 1280
mp 876 6218 1280
intro 6219
mp 998 6217 6220
* 69 420
= 6222 112
* 404 568
= 6224 127
* 127 112
* 6226 575
= 6227 420
* 5495 746
= 6229 568
* 5274 779
= 6231 1
= 1 575
= 1963 1012
imp 6234 89
all 6235
imp 6236 89
+ 1017 779
= 17 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 6237 6243
imp 6244 89
imp 6245 89
imp 1008 6246
imp 6247 89
imp 6248 89
imp 232 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
= 2101 3262
imp 6258 89
all 6259
imp 6260 89
+ 3267 914
= 17 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6261 6267
imp 6268 89
imp 6269 89
imp 3260 6270
imp 6271 89
imp 6272 89
imp 232 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
= 721 3262
imp 6282 89
all 6283
imp 6284 89
+ 3267 112
= 17 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 6285 6291
imp 6292 89
imp 6293 89
imp 3260 6294
imp 6295 89
imp 6296 89
imp 232 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
= 575 1
imp 6305 6306
imp 6281 6307
= 721 3356
imp 6309 89
all 6310
imp 6311 89
+ 3361 112
= 17 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6312 6318
imp 6319 89
imp 6320 89
imp 3354 6321
imp 6322 89
imp 6323 89
imp 232 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 104
imp 3539 6333
all 6334
spec 1240 914 1280
spec 6335 568 6336
spec 6308 17 6337
mp 6257 6338 1280
mp 1037 6339 1280
refl 568
law 6341
subst 6233 568 17 6340 6342
* 4888 779
= 6344 112
= 1 568
= 1798 1049
imp 6347 89
all 6348
imp 6349 89
+ 1054 746
= 17 6351
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 6350 6356
imp 6357 89
imp 6358 89
imp 1045 6359
imp 6360 89
imp 6361 89
imp 232 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
= 721 1012
imp 6371 89
all 6372
imp 6373 89
+ 1017 112
= 17 6375
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 6374 6380
imp 6381 89
imp 6382 89
imp 1008 6383
imp 6384 89
imp 6385 89
imp 232 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
= 568 1
imp 6394 6395
imp 6257 6396
imp 6305 104
imp 3405 6398
all 6399
spec 1240 779 1280
spec 6400 420 6401
spec 6397 5 6402
mp 6370 6403 1280
mp 1074 6404 1280
refl 420
law 6406
subst 6346 420 5 6405 6407
* 70 779
= 6409 112
= 1 420
= 987 2730
imp 6412 89
all 6413
imp 6414 89
+ 2735 575
= 17 6416
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
imp 6415 6421
imp 6422 89
imp 6423 89
imp 2728 6424
imp 6425 89
imp 6426 89
imp 232 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
= 1798 2764
imp 6436 89
all 6437
imp 6438 89
+ 2769 746
= 17 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6439 6445
imp 6446 89
imp 6447 89
imp 2762 6448
imp 6449 89
imp 6450 89
imp 232 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
= 420 1
imp 2789 6460
imp 6459 6461
= 721 1049
imp 6463 89
all 6464
imp 6465 89
+ 1054 112
= 17 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
imp 6466 6472
imp 6473 89
imp 6474 89
imp 1045 6475
imp 6476 89
imp 6477 89
imp 232 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 104
imp 1074 6487
all 6488
spec 1240 575 1280
spec 6489 127 6490
spec 6462 1 6491
mp 6435 6492 1280
imp 567 271
all 6494
all 6495
* 354 5
s 6497
= 618 6498
imp 6499 89
all 6500
imp 6501 89
* 1 6498
+ 6503 127
= 17 6504
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6502 6509
imp 6510 89
imp 6511 89
imp 6496 6512
imp 6513 89
imp 6514 89
imp 232 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
+ 779 575
= 999 6524
+ 1 127
+ 1 746
= 6526 6527
= 127 746
imp 6528 6529
= 6030 13
= 420 5
imp 6531 6532
all 6533
spec 46 112 1280
spec 6534 575 6535
spec 6530 779 6536
+ 914 127
= 6538 1
+ 914 746
= 1 6540
refl 6524
law 6542
subst 6541 6524 914 1280 6543
subst 6539 914 6524 6544 1280
mp 6525 6537 6545
subst 6523 112 575 6546 1280
mp 2869 6493 6547
refl 127
law 6549
subst 6411 127 1 6548 6550
subst 6410 1 127 6551 1280
subst 6345 5 420 6408 6552
subst 6232 17 568 6343 6553
intro 6554
mp 1076 1280 1280
intro 6556
intro 6557
mp 1078 1280 6558
intro 6559
dne 6560
mp 1076 6555 6561
intro 6562
mp 983 1280 1280
intro 6564
intro 6565
mp 1078 1280 6566
intro 6567
dne 6568
mp 983 6563 6569
intro 6570
mp 1079 1280 1280
intro 6572
intro 6573
mp 1081 1280 6574
intro 6575
dne 6576
mp 1079 6571 6577
intro 6578
mp 1074 1280 1280
intro 6580
intro 6581
mp 1081 1280 6582
intro 6583
dne 6584
mp 1074 6579 6585
intro 6586
mp 1082 1280 1280
intro 6588
intro 6589
mp 1084 1280 6590
intro 6591
dne 6592
mp 1082 6587 6593
intro 6594
mp 1037 1280 1280
intro 6596
intro 6597
mp 1084 1280 6598
intro 6599
dne 6600
mp 1037 6595 6601
intro 6602
mp 1085 1280 1280
intro 6604
intro 6605
mp 1087 1280 6606
intro 6607
dne 6608
mp 1085 6603 6609
intro 6610
mp 1000 1280 1280
intro 6612
intro 6613
mp 1087 1280 6614
intro 6615
dne 6616
mp 1000 6611 6617
intro 6618
mp 1088 6619 1280
mp 6230 1280 6620
intro 6621
gen 6622
mp 1090 1280 6623
intro 6624
dne 6625
mp 6228 1280 6626
intro 6627
gen 6628
mp 1093 1280 6629
intro 6630
dne 6631
mp 6225 1280 6632
intro 6633
gen 6634
mp 1096 1280 6635
intro 6636
dne 6637
mp 6223 1280 6638
intro 6639
gen 6640
mp 1099 6221 6641
intro 6642
dne 6643
intro 6644
intro 6645
intro 6646
intro 6647
intro 6648
gen 6649
gen 6650
gen 6651
gen 6652
gen 6653
gen 6654
gen 6655
mp 1253 6211 6656
intro 6657
= 169 986
imp 6659 89
all 6660
imp 6661 89
imp 6662 271
all 6663
all 6664
s 619
* 6666 5
s 6667
= 618 6668
imp 6669 89
all 6670
imp 6671 89
* 1 6668
+ 6673 127
= 17 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 6672 6679
imp 6680 89
imp 6681 89
imp 6665 6682
imp 6683 89
imp 6684 89
imp 232 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
= 721 6668
imp 6694 89
all 6695
imp 6696 89
+ 6673 112
= 17 6698
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 6697 6703
imp 6704 89
imp 6705 89
imp 6665 6706
imp 6707 89
imp 6708 89
imp 232 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 104
imp 6693 6718
all 6719
all 6720
imp 1240 6721
all 6722
= 618 219
imp 6724 89
all 6725
imp 6726 89
+ 224 127
= 17 6728
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
imp 6727 6733
imp 6734 89
imp 6735 89
imp 274 6736
imp 6737 89
imp 6738 89
imp 232 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 1140 104
imp 6747 6748
all 6749
all 6750
ind 1240
= 17 1
= 1 5
spec 1142 1 1280
mp 1140 6755 1280
refl 1
law 6757
subst 6754 1 51 6756 6758
spec 1142 5 1280
mp 6747 6760 1280
subst 6753 51 1 6759 6761
intro 6762
intro 6763
gen 6764
gen 6765
mp 6751 6752 6766
= 17 359
imp 6768 89
imp 983 6769
imp 6770 89
imp 6771 89
all 6772
= 169 922
imp 6774 89
all 6775
imp 6776 89
imp 6777 271
all 6778
all 6779
* 1282 5
s 6781
= 721 6782
imp 6783 89
all 6784
imp 6785 89
* 1 6782
+ 6787 112
= 17 6788
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 6786 6793
imp 6794 89
imp 6795 89
imp 6780 6796
imp 6797 89
imp 6798 89
imp 232 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
= 169 779
imp 6808 89
all 6809
imp 6810 89
imp 6811 271
all 6812
all 6813
* 986 5
s 6815
= 721 6816
imp 6817 89
all 6818
imp 6819 89
* 1 6816
+ 6821 112
= 17 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6820 6827
imp 6828 89
imp 6829 89
imp 6814 6830
imp 6831 89
imp 6832 89
imp 232 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
= 5 627
imp 6842 89
imp 6841 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6807 6848
spec 1211 17 1280
spec 6849 5 6850
mp 6693 6851 1280
= 17 627
imp 6853 89
imp 6841 6854
imp 6855 89
imp 6856 89
all 6857
= 618 6782
imp 6859 89
all 6860
imp 6861 89
+ 6787 127
= 17 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6862 6868
imp 6869 89
imp 6870 89
imp 6780 6871
imp 6872 89
imp 6873 89
imp 232 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
= 169 886
imp 6883 89
all 6884
imp 6885 89
imp 6886 271
all 6887
all 6888
* 1399 5
s 6890
= 721 6891
imp 6892 89
all 6893
imp 6894 89
* 1 6891
+ 6896 112
= 17 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6895 6902
imp 6903 89
imp 6904 89
imp 6889 6905
imp 6906 89
imp 6907 89
imp 232 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
= 5 1614
imp 6917 89
imp 1277 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6916 6923
spec 1211 112 1280
spec 6924 5 6925
mp 6882 6926 1280
= 112 17
= 127 1
= 2977 1
= 1 112
mp 6853 1280 1280
intro 6932
intro 6933
mp 6855 1280 6934
intro 6935
dne 6936
refl 17
law 6938
subst 6931 17 627 6937 6939
= 2977 1614
= 618 6816
imp 6942 89
all 6943
imp 6944 89
+ 6821 127
= 17 6946
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 6945 6951
imp 6952 89
imp 6953 89
imp 6814 6954
imp 6955 89
imp 6956 89
imp 232 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
= 885 924
imp 6966 89
all 6967
imp 6968 89
+ 929 420
= 17 6970
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 6969 6975
imp 6976 89
imp 6977 89
imp 921 6978
imp 6979 89
imp 6980 89
imp 232 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 1277 6753
imp 6989 6990
imp 2925 104
imp 2845 6992
all 6993
spec 6994 5 1280
spec 6991 1 6995
= 112 624
imp 6997 89
imp 6965 6998
mp 6965 1280 1280
intro 7000
intro 7001
mp 6999 1280 7002
intro 7003
dne 7004
mp 6965 6996 7005
mp 6841 1280 1280
intro 7007
intro 7008
mp 6855 1280 7009
intro 7010
dne 7011
mp 6841 7006 7012
refl 624
law 7014
subst 6941 5 1 7013 7015
subst 6930 627 17 6940 7016
mp 6997 1280 1280
intro 7018
intro 7019
mp 6999 1280 7020
intro 7021
dne 7022
subst 6929 624 17 7017 7023
mp 6928 1280 7024
intro 7025
gen 7026
mp 6858 6927 7027
intro 7028
dne 7029
mp 37 1280 7030
intro 7031
gen 7032
mp 6773 6852 7033
intro 7034
dne 7035
intro 7036
intro 7037
gen 7038
gen 7039
intro 7040
gen 7041
mp 6723 6767 7042
mp 1241 6658 7043
intro 7044
imp 6773 89
= 112 627
imp 7047 89
imp 6841 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
s 2977
= 7 7054
imp 7055 89
all 7056
imp 7057 89
* 1 7054
+ 7059 5
= 112 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 7058 7065
imp 7066 89
imp 7067 89
all 7068
= 420 244
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
imp 242 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
all 7079
spec 391 5 1280
spec 7080 1 7081
spec 389 112 7082
= 127 1614
imp 7084 89
imp 1277 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
spec 7088 1 1280
= 127 225
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 223 7096
imp 7097 89
= 568 244
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 242 7103
imp 7104 89
= 568 263
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 261 7110
imp 7111 89
imp 7105 7112
imp 953 7113
all 7114
all 7115
= 169 958
imp 7117 89
all 7118
imp 7119 89
+ 963 17
= 127 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 7120 7126
imp 7127 89
imp 7128 89
imp 7116 7129
imp 7130 89
imp 7131 89
imp 7098 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
spec 6839 17 1280
s 3004
= 217 7139
imp 7140 89
all 7141
imp 7142 89
* 1 7139
+ 7144 51
= 112 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 7143 7150
imp 7151 89
* 255 127
s 7153
= 254 7154
imp 7155 89
all 7156
imp 7157 89
* 1 7154
+ 7159 252
= 420 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7158 7165
imp 7166 89
imp 803 7167
imp 1171 7168
all 7169
all 7170
imp 7171 7068
imp 7172 89
imp 7173 89
imp 7152 7174
imp 7175 89
spec 7135 5 1280
mp 7152 1280 1280
= 721 922
imp 7179 89
all 7180
imp 7181 89
= 7 440
imp 7183 89
all 7184
imp 7185 89
* 1 440
+ 7187 5
= 568 7188
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 7186 7193
imp 7194 89
+ 6498 1
s 354
* 7197 420
s 7198
= 7196 7199
imp 7200 89
all 7201
imp 7202 89
* 1 7199
+ 7204 6497
= 568 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7203 7210
imp 7211 89
imp 7195 7212
imp 7182 7213
* 255 568
s 7215
= 254 7216
imp 7217 89
all 7218
imp 7219 89
* 1 7216
+ 7221 252
= 575 7222
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 7220 7227
imp 7228 89
imp 584 7229
imp 6886 7230
all 7231
spec 7232 5 1280
spec 7214 1 7233
= 2546 986
imp 7235 89
all 7236
imp 7237 89
= 721 746
imp 7239 89
all 7240
imp 7241 89
= 2671 5
imp 7243 89
all 7244
imp 7245 89
= 721 5
imp 7247 89
all 7248
imp 7249 89
imp 7246 7250
imp 7242 7251
= 618 17
imp 7253 89
all 7254
imp 7255 89
= 618 5
imp 7257 89
all 7258
imp 7259 89
imp 108 7260
imp 7256 7261
all 7262
spec 125 6 1280
spec 7263 568 7264
spec 7252 829 7265
mp 1171 7266 1280
spec 102 568 1280
mp 7238 7267 7268
mp 6662 7234 7269
mp 803 7270 1280
intro 7271
intro 7272
gen 7273
gen 7274
mp 7171 1280 7275
mp 7067 7276 1280
intro 7277
mp 7173 7178 7278
intro 7279
mp 7176 7177 7280
intro 7281
mp 7137 7138 7282
intro 7283
mp 6841 1280 7284
+ 1176 1
* 6666 17
s 7287
= 7286 7288
imp 7289 89
all 7290
imp 7291 89
* 1 7288
+ 7293 1175
= 112 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7292 7299
imp 7300 89
= 618 7288
imp 7302 89
all 7303
imp 7304 89
+ 7293 127
= 112 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7305 7311
imp 7312 89
* 1282 112
s 7314
= 885 7315
imp 7316 89
all 7317
imp 7318 89
* 1 7315
+ 7320 420
= 127 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7319 7326
imp 7327 89
= 7 7315
imp 7329 89
all 7330
imp 7331 89
+ 7320 5
= 127 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7332 7338
imp 7339 89
imp 7340 6929
imp 7328 7341
* 1399 127
s 7343
= 169 7344
imp 7345 89
all 7346
imp 7347 89
* 1 7344
+ 7349 17
= 420 7350
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 7348 7355
imp 7356 89
= 7 7344
imp 7358 89
all 7359
imp 7360 89
+ 7349 5
= 420 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7361 7367
imp 7368 89
imp 7369 104
imp 7357 7370
all 7371
= 169 440
imp 7373 89
all 7374
imp 7375 89
+ 7187 17
= 568 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 7376 7382
imp 7383 89
imp 7195 104
imp 7384 7385
all 7386
all 7387
= 575 518
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 516 7393
imp 7394 89
= 575 673
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
imp 672 7400
imp 7401 89
imp 7402 104
imp 7395 7403
all 7404
all 7405
all 7406
spec 686 17 1280
spec 7407 5 7408
spec 7388 617 7409
spec 7372 112 7410
spec 7342 627 7411
mp 7313 7412 1280
= 885 619
imp 7414 89
all 7415
imp 7416 89
= 1408 829
imp 7418 89
all 7419
imp 7420 89
s 2980
= 7 7422
imp 7423 89
all 7424
imp 7425 89
* 1 7422
+ 7427 5
= 127 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7426 7433
imp 7434 89
+ 958 1
= 7436 7315
imp 7437 89
all 7438
imp 7439 89
+ 7320 957
= 127 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 7440 7446
imp 7447 89
imp 7435 7448
imp 7421 7449
imp 6662 7168
all 7451
spec 7452 127 1280
spec 7450 1 7453
spec 92 617 1280
mp 7417 7454 7455
mp 7067 7456 1280
mp 7301 7413 7457
mp 7047 7285 7458
intro 7459
mp 7050 7091 7460
intro 7461
mp 7090 1280 7462
intro 7463
gen 7464
mp 7069 7083 7465
intro 7466
dne 7467
intro 7468
mp 1155 1280 1280
intro 7470
intro 7471
mp 1157 1280 7472
intro 7473
dne 7474
mp 1155 7469 7475
intro 7476
mp 836 1280 1280
intro 7478
intro 7479
mp 1157 1280 7480
intro 7481
dne 7482
mp 836 7477 7483
intro 7484
mp 1158 1280 1280
intro 7486
intro 7487
mp 1160 1280 7488
intro 7489
dne 7490
mp 1158 7485 7491
intro 7492
mp 232 1280 1280
intro 7494
intro 7495
mp 1160 1280 7496
intro 7497
dne 7498
mp 232 7493 7499
intro 7500
mp 1161 7501 1280
mp 7053 1280 7502
intro 7503
gen 7504
mp 1163 1280 7505
intro 7506
dne 7507
mp 7046 1280 7508
intro 7509
gen 7510
mp 1166 1280 7511
intro 7512
dne 7513
intro 7514
gen 7515
gen 7516
mp 1212 7045 7517
intro 7518
= 5 51
= 17 51
= 618 7139
imp 7522 89
all 7523
imp 7524 89
+ 7144 127
= 112 7526
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
imp 7525 7531
imp 7532 89
= 7 7139
imp 7534 89
all 7535
imp 7536 89
+ 7144 5
= 112 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
imp 7537 7543
imp 7544 89
= 112 1
imp 7545 7546
imp 7533 7547
s 3007
= 169 7549
imp 7550 89
all 7551
imp 7552 89
* 1 7549
+ 7554 17
= 127 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7553 7560
imp 7561 89
= 7 7549
imp 7563 89
all 7564
imp 7565 89
+ 7554 5
= 127 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7566 7572
imp 7573 89
imp 7574 104
imp 7562 7575
all 7576
= 568 518
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 516 7582
imp 7583 89
= 568 673
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 672 7589
imp 7590 89
imp 7591 104
imp 7584 7592
all 7593
all 7594
all 7595
spec 686 5 1280
spec 7596 1 7597
spec 684 0 7598
spec 7577 17 7599
spec 7548 51 7600
mp 1128 7601 1280
mp 232 7602 1280
intro 7603
mp 1128 1280 1280
intro 7605
intro 7606
mp 1130 1280 7607
intro 7608
dne 7609
mp 1128 7604 7610
intro 7611
mp 274 1280 1280
intro 7613
intro 7614
mp 1130 1280 7615
intro 7616
dne 7617
mp 274 7612 7618
intro 7619
mp 1131 1280 1280
intro 7621
intro 7622
mp 1133 1280 7623
intro 7624
dne 7625
mp 1131 7620 7626
intro 7627
mp 1133 1280 7496
intro 7629
dne 7630
mp 232 7628 7631
intro 7632
mp 1134 7633 1280
mp 7521 1280 7634
intro 7635
gen 7636
mp 1136 1280 7637
intro 7638
dne 7639
mp 7520 1280 7640
intro 7641
gen 7642
mp 1139 1280 7643
intro 7644
dne 7645
intro 7646
gen 7647
mp 1143 7519 7648
intro 7649
= 987 575
imp 7651 89
all 7652
imp 7653 89
spec 181 568 1280
= 2546 5
imp 7656 89
all 7657
imp 7658 89
= 1798 5
imp 7660 89
all 7661
imp 7662 89
imp 7659 7663
imp 3246 7664
= 1963 17
imp 7666 89
all 7667
imp 7668 89
= 1963 5
imp 7670 89
all 7671
imp 7672 89
imp 108 7673
imp 7669 7674
all 7675
spec 125 829 1280
spec 7676 420 7677
spec 7665 568 7678
mp 991 7679 1280
mp 998 7680 6220
mp 7654 7655 7681
intro 7682
dne 7683
intro 7684
mp 993 1280 7685
+ 746 568
= 7687 779
= 885 1049
imp 7689 89
all 7690
imp 7691 89
+ 1054 420
= 17 7693
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
imp 7692 7698
imp 7699 89
imp 7700 89
imp 1045 7701
imp 7702 89
imp 7703 89
imp 232 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 2925 4067
imp 7713 89
imp 7714 89
imp 3619 7715
imp 7716 89
imp 7717 89
imp 7712 7718
imp 7719 89
imp 7720 89
imp 7688 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
spec 1098 112 1280
+ 575 420
= 7734 746
= 987 2764
imp 7736 89
all 7737
imp 7738 89
+ 2769 575
= 17 7740
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 7739 7745
imp 7746 89
imp 7747 89
imp 2762 7748
imp 7749 89
imp 7750 89
imp 232 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
= 618 2730
imp 7760 89
all 7761
imp 7762 89
+ 2735 127
= 17 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7763 7769
imp 7770 89
imp 7771 89
imp 2728 7772
imp 7773 89
imp 7774 89
imp 232 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 3621 89
imp 1277 7784
imp 7785 89
imp 7786 89
imp 7783 7787
imp 7788 89
imp 7789 89
imp 7759 7790
imp 7791 89
imp 7792 89
imp 7735 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
spec 7730 17 1280
+ 568 127
= 7803 575
= 1408 2730
imp 7805 89
all 7806
imp 7807 89
+ 2735 568
= 17 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 7808 7814
imp 7815 89
imp 7816 89
imp 2728 7817
imp 7818 89
imp 7819 89
imp 232 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 3463 89
imp 6841 7829
imp 7830 89
imp 7831 89
imp 913 7832
imp 7833 89
imp 7834 89
imp 7828 7835
imp 7836 89
imp 7837 89
imp 7804 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
spec 7799 5 1280
imp 985 89
imp 983 7845
imp 7846 89
imp 7847 89
imp 949 7848
imp 7849 89
imp 7850 89
imp 913 7851
imp 7852 89
imp 7853 89
imp 876 7854
imp 7855 89
spec 7841 1 1280
mp 876 1280 1280
mp 913 1280 1280
mp 949 1280 1280
mp 985 6564 1280
intro 7861
mp 7847 7860 7862
intro 7863
mp 7850 7859 7864
intro 7865
mp 7853 7858 7866
intro 7867
mp 7856 7857 7868
intro 7869
mp 7843 7844 7870
intro 7871
mp 7801 7802 7872
intro 7873
mp 7732 7733 7874
intro 7875
intro 7876
mp 1101 7686 7877
intro 7878
intro 7879
intro 7880
intro 7881
intro 7882
intro 7883
gen 7884
gen 7885
gen 7886
gen 7887
gen 7888
gen 7889
gen 7890
mp 1116 7650 7891
intro 7892
imp 1167 89
all 7894
imp 7895 89
imp 873 7896
all 7897
imp 1140 89
all 7899
imp 7900 89
ind 873
spec 7899 51 1280
mp 286 7903 1280
intro 7904
mp 7901 7902 7905
imp 6717 89
all 7907
imp 7908 89
spec 7907 58 1280
* 619 112
s 7911
+ 7912 1
= 7913 6668
imp 7914 89
all 7915
imp 7916 89
+ 6673 7911
= 17 7918
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
imp 7917 7923
imp 7924 89
imp 7925 89
imp 6665 7926
imp 7927 89
imp 7928 89
imp 232 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 1201 7937
spec 869 5 1280
spec 7938 1 7939
mp 828 7940 1280
mp 867 7910 7941
intro 7942
mp 7909 1280 7943
intro 7944
gen 7945
mp 872 1280 7946
intro 7947
dne 7948
intro 7949
gen 7950
mp 7898 7906 7951
mp 874 7893 7952
intro 7953
* 619 127
s 7955
+ 7956 1
= 7957 6668
imp 7958 89
all 7959
imp 7960 89
+ 6673 7955
= 17 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7961 7967
imp 7968 89
imp 7969 89
imp 6665 7970
imp 7971 89
imp 7972 89
imp 232 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
* 829 420
s 7982
+ 7983 1
= 7984 6782
imp 7985 89
all 7986
imp 7987 89
+ 6787 7982
= 17 7989
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 7988 7994
imp 7995 89
imp 7996 89
imp 6780 7997
imp 7998 89
imp 7999 89
imp 232 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
= 7 437
imp 8009 89
all 8010
imp 8011 89
* 1 437
+ 8013 5
= 568 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8012 8019
imp 8020 89
imp 8021 251
imp 6777 8022
all 8023
all 8024
imp 8025 89
imp 7996 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 584 251
imp 6886 8034
all 8035
all 8036
imp 8037 89
imp 6904 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
* 354 17
= 779 748
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 745 8052
imp 8053 89
imp 8054 251
imp 739 8055
all 8056
all 8057
imp 8058 89
imp 735 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
all 8067
all 8068
spec 771 5 1280
spec 8069 1 8070
spec 769 354 8071
spec 8046 8047 8072
* 986 568
s 8074
+ 8075 1
= 8076 6891
imp 8077 89
all 8078
imp 8079 89
+ 6896 8074
= 17 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8080 8086
imp 8087 89
imp 8088 89
imp 6889 8089
imp 8090 89
imp 8091 89
imp 232 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
* 922 575
s 8101
+ 8102 1
= 8103 1630
imp 8104 89
all 8105
imp 8106 89
+ 1635 8101
= 17 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 8107 8113
imp 8114 89
imp 8115 89
imp 1625 8116
imp 8117 89
imp 8118 89
imp 232 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
= 112 225
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 223 8132
imp 8133 89
= 420 263
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
imp 261 8139
imp 8140 89
imp 7076 8141
imp 6886 8142
all 8143
all 8144
= 112 8081
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 8080 8150
imp 8151 89
imp 8152 89
imp 8145 8153
imp 8154 89
imp 8155 89
imp 8134 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
spec 8125 5 1280
spec 8159 1 1280
= 217 7549
imp 8164 89
all 8165
imp 8166 89
+ 7554 51
= 127 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8167 8173
imp 8174 89
= 287 829
imp 8176 89
all 8177
imp 8178 89
= 287 986
imp 8180 89
all 8181
imp 8182 89
* 51 127
s 8184
= 7 8185
imp 8186 89
all 8187
imp 8188 89
* 1 8185
+ 8190 5
= 420 8191
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8189 8196
imp 8197 89
imp 8198 7545
imp 8183 8199
spec 8024 0 1280
spec 8200 51 8201
spec 291 420 1280
mp 8179 8202 8203
mp 8175 8204 1280
mp 232 1280 8205
= 5 575
imp 8207 89
* 255 420
s 8209
= 254 8210
imp 8211 89
all 8212
imp 8213 89
* 1 8210
+ 8215 252
= 568 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 8214 8221
imp 8222 89
+ 255 1
= 8224 922
imp 8225 89
all 8226
imp 8227 89
+ 7197 1
= 8229 886
imp 8230 89
all 8231
imp 8232 89
* 7197 568
s 8234
= 7 8235
imp 8236 89
all 8237
imp 8238 89
* 1 8235
+ 8240 5
= 575 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8239 8246
imp 8247 89
* 7197 127
s 8249
= 7 8250
imp 8251 89
all 8252
imp 8253 89
* 1 8250
+ 8255 5
= 420 8256
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 8254 8261
imp 8262 89
imp 8248 8263
imp 8233 8264
imp 755 8021
imp 1622 8266
all 8267
spec 8268 6 1280
spec 8265 58 8269
= 8229 6
imp 8271 89
all 8272
imp 8273 89
imp 7250 8274
spec 175 6 1280
spec 8275 575 8276
mp 953 8277 1280
mp 8228 8270 8278
= 721 779
imp 8280 89
all 8281
imp 8282 89
* 354 568
s 8284
= 7 8285
imp 8286 89
all 8287
imp 8288 89
* 1 8285
+ 8290 5
= 575 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 8289 8296
imp 8297 89
= 7196 8235
imp 8299 89
all 8300
imp 8301 89
+ 8240 6497
= 575 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8302 8308
imp 8309 89
imp 8298 8310
imp 8283 8311
* 255 575
s 8313
= 254 8314
imp 8315 89
all 8316
imp 8317 89
* 1 8314
+ 8319 252
= 746 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8318 8325
imp 8326 89
imp 755 8327
imp 918 8328
all 8329
spec 8330 5 1280
spec 8312 1 8331
mp 953 8332 1280
all 8268
imp 1659 789
all 8335
all 8336
= 721 886
imp 8338 89
all 8339
imp 8340 89
imp 680 8298
imp 8341 8342
imp 8337 8343
* 168 779
s 8345
= 7 8346
imp 8347 89
all 8348
imp 8349 89
* 1 8346
+ 8351 5
= 914 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8350 8357
imp 8358 89
imp 8359 755
imp 1697 8360
all 8361
all 8362
imp 8021 755
imp 1622 8364
imp 8363 8365
all 8366
* 168 914
s 8368
= 7 8369
imp 8370 89
all 8371
imp 8372 89
* 1 8369
+ 8374 5
= 877 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 8373 8380
imp 8381 89
imp 8382 788
imp 567 8383
all 8384
all 8385
imp 584 788
imp 796 8387
imp 8386 8388
all 8389
all 8390
* 168 877
s 8392
= 7 8393
imp 8394 89
all 8395
imp 8396 89
* 1 8393
+ 8398 5
= 1046 8399
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
imp 8397 8404
imp 8405 89
= 914 577
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 574 8411
imp 8412 89
imp 8406 8413
imp 567 8414
all 8415
all 8416
= 746 699
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 697 8422
imp 8423 89
imp 8424 8359
imp 796 8425
imp 8417 8426
all 8427
all 8428
all 8429
* 168 1046
s 8431
= 7 8432
imp 8433 89
all 8434
imp 8435 89
* 1 8432
+ 8437 5
= 1009 8438
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 8436 8443
imp 8444 89
imp 8445 584
imp 567 8446
all 8447
all 8448
imp 803 8382
imp 796 8450
imp 8449 8451
all 8452
all 8453
all 8454
all 8455
= 1038 781
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 778 8461
imp 8462 89
imp 8463 584
imp 567 8464
all 8465
all 8466
= 1046 577
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 574 8472
imp 8473 89
imp 803 8474
imp 796 8475
imp 8467 8476
all 8477
all 8478
all 8479
all 8480
all 8481
spec 812 420 1280
spec 8482 127 8483
spec 8456 112 8484
spec 8430 17 8485
spec 8391 986 8486
spec 8367 5 8487
spec 8344 1 8488
mp 8334 8489 1280
mp 6777 8490 1280
mp 251 8491 1280
mp 8021 8333 8492
mp 8223 8279 8493
intro 8494
= 25 746
imp 8496 89
all 8497
imp 8498 89
imp 6753 89
imp 8500 7250
imp 121 8501
spec 210 5 1280
spec 8502 575 8503
= 721 6
imp 8505 89
all 8506
imp 8507 89
imp 8508 121
spec 323 5 1280
spec 8509 575 8510
mp 6777 8511 1280
mp 8499 8504 8512
mp 8208 8513 1280
mp 953 8495 8514
mp 270 1280 8515
intro 8516
* 6 17
s 8518
+ 8519 1
s 6
* 8521 127
s 8522
= 8520 8523
imp 8524 89
all 8525
imp 8526 89
* 1 8523
+ 8528 8518
= 420 8529
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
imp 8527 8534
imp 8535 89
= 1 17
refl 5
law 8538
subst 8537 5 575 1280 8539
+ 888 1
* 1666 127
s 8542
= 8541 8543
imp 8544 89
all 8545
imp 8546 89
* 1 8543
+ 8548 887
= 420 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8547 8554
imp 8555 89
= 7 1627
imp 8557 89
all 8558
imp 8559 89
* 1 1627
+ 8561 5
= 127 8562
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 8560 8567
imp 8568 89
= 987 1627
imp 8570 89
all 8571
imp 8572 89
+ 8561 575
= 127 8574
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 8573 8579
imp 8580 89
= 1798 1664
imp 8582 89
all 8583
imp 8584 89
* 1 1664
+ 8586 746
= 420 8587
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 8585 8592
imp 8593 89
= 7 1664
imp 8595 89
all 8596
imp 8597 89
+ 8586 5
= 420 8599
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
imp 8598 8604
imp 8605 89
imp 8606 6306
imp 8594 8607
= 169 1702
imp 8609 89
all 8610
imp 8611 89
* 1 1702
+ 8613 17
= 568 8614
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 8612 8619
imp 8620 89
= 7 1702
imp 8622 89
all 8623
imp 8624 89
+ 8613 5
= 568 8626
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
imp 8625 8631
imp 8632 89
imp 8633 104
imp 8621 8634
all 8635
= 169 8285
imp 8637 89
all 8638
imp 8639 89
+ 8290 17
= 575 8641
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
imp 8640 8646
imp 8647 89
imp 8298 104
imp 8648 8649
all 8650
all 8651
= 746 518
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 516 8657
imp 8658 89
= 746 673
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
imp 672 8664
imp 8665 89
imp 8666 104
imp 8659 8667
all 8668
all 8669
all 8670
spec 686 112 1280
spec 8671 17 8672
spec 8652 575 8673
spec 8636 568 8674
spec 8608 1 8675
* 922 420
s 8677
= 987 8678
imp 8679 89
all 8680
imp 8681 89
* 1 8678
+ 8683 575
= 568 8684
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
imp 8682 8689
imp 8690 89
= 1798 922
imp 8692 89
all 8693
imp 8694 89
= 1963 886
imp 8696 89
all 8697
imp 8698 89
* 886 568
s 8700
= 7 8701
imp 8702 89
all 8703
imp 8704 89
* 1 8701
+ 8706 5
= 575 8707
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 8705 8712
imp 8713 89
imp 8714 8606
imp 8699 8715
spec 8268 575 1280
spec 8716 568 8717
spec 92 986 1280
mp 8695 8718 8719
mp 8691 8720 1280
mp 8581 8676 8721
= 169 481
imp 8723 89
all 8724
imp 8725 89
* 1 481
+ 8727 17
= 420 8728
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
imp 8726 8733
imp 8734 89
subst 8735 5 575 1280 1280
mp 8569 8722 8736
subst 8556 568 1 8737 1280
subst 8536 575 5 8540 8738
mp 270 1280 8739
intro 8740
mp 8208 8517 8741
intro 8742
dne 8743
intro 8744
intro 8745
gen 8746
gen 8747
mp 6780 1280 8748
mp 7996 8749 1280
intro 8750
mp 7999 8206 8751
intro 8752
mp 8002 8163 8753
intro 8754
mp 8161 8162 8755
intro 8756
intro 8757
mp 8025 1280 1280
intro 8759
intro 8760
mp 8027 1280 8761
intro 8762
dne 8763
mp 8025 8758 8764
intro 8765
mp 7996 1280 1280
intro 8767
intro 8768
mp 8027 1280 8769
intro 8770
dne 8771
mp 7996 8766 8772
intro 8773
mp 8028 8774 1280
mp 8127 1280 8775
intro 8776
gen 8777
mp 8030 1280 8778
intro 8779
dne 8780
mp 8100 1280 8781
intro 8782
gen 8783
mp 8033 8073 8784
intro 8785
dne 8786
intro 8787
mp 735 1280 1280
intro 8789
intro 8790
mp 818 1280 8791
intro 8792
dne 8793
mp 735 8788 8794
intro 8795
mp 816 1280 1280
intro 8797
intro 8798
mp 818 1280 8799
intro 8800
dne 8801
mp 816 8796 8802
intro 8803
mp 819 1280 1280
intro 8805
intro 8806
mp 821 1280 8807
intro 8808
dne 8809
mp 819 8804 8810
intro 8811
mp 821 1280 7496
intro 8813
dne 8814
mp 232 8812 8815
intro 8816
mp 822 8817 1280
mp 8008 1280 8818
intro 8819
gen 8820
mp 824 1280 8821
intro 8822
dne 8823
mp 7981 1280 8824
intro 8825
gen 8826
mp 827 1280 8827
intro 8828
dne 8829
intro 8830
gen 8831
gen 8832
mp 870 7954 8833
intro 8834
* 354 575
s 8836
= 7 8837
imp 8838 89
all 8839
imp 8840 89
* 1 8837
+ 8842 5
= 746 8843
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 8841 8848
imp 8849 89
imp 8850 89
all 8851
imp 788 89
all 8853
imp 8854 89
= 914 244
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
imp 242 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
all 8865
spec 391 568 1280
spec 8866 420 8867
spec 8855 5 8868
= 169 8837
imp 8870 89
all 8871
imp 8872 89
+ 8842 17
= 746 8874
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
imp 8873 8879
imp 8880 89
* 617 746
s 8882
= 7 8883
imp 8884 89
all 8885
imp 8886 89
* 1 8883
+ 8888 5
= 779 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 8887 8894
imp 8895 89
* 617 568
s 8897
= 169 8898
imp 8899 89
all 8900
imp 8901 89
* 1 8898
+ 8903 17
= 575 8904
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 8902 8909
imp 8910 89
= 7 8898
imp 8912 89
all 8913
imp 8914 89
+ 8903 5
= 575 8916
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
imp 8915 8921
imp 8922 89
imp 8923 104
imp 8911 8924
* 619 575
s 8926
= 169 8927
imp 8928 89
all 8929
imp 8930 89
* 1 8927
+ 8932 17
= 746 8933
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 8931 8938
imp 8939 89
= 7 8927
imp 8941 89
all 8942
imp 8943 89
+ 8932 5
= 746 8945
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 8944 8950
imp 8951 89
imp 8952 104
imp 8940 8953
all 8954
* 354 746
s 8956
= 169 8957
imp 8958 89
all 8959
imp 8960 89
* 1 8957
+ 8962 17
= 779 8963
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
imp 8961 8968
imp 8969 89
= 7 8957
imp 8971 89
all 8972
imp 8973 89
+ 8962 5
= 779 8975
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
imp 8974 8980
imp 8981 89
imp 8982 104
imp 8970 8983
all 8984
all 8985
= 914 518
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 516 8991
imp 8992 89
= 914 673
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
imp 672 8998
imp 8999 89
imp 9000 104
imp 8993 9001
all 9002
all 9003
all 9004
spec 686 420 1280
spec 9005 127 9006
spec 8986 17 9007
spec 8955 1 9008
spec 8925 5 9009
= 721 127
imp 9011 89
all 9012
imp 9013 89
= 618 420
imp 9015 89
all 9016
imp 9017 89
imp 8896 8923
imp 9018 9019
imp 739 8360
all 9021
spec 9022 17 1280
spec 9020 1 9023
mp 9014 9024 1280
mp 8850 9025 1280
mp 7195 9010 9026
mp 7384 9027 1280
subst 8896 1 5 9028 1280
mp 8881 1280 9029
intro 9030
gen 9031
mp 8852 8869 9032
intro 9033
dne 9034
intro 9035
intro 9036
intro 9037
gen 9038
gen 9039
gen 9040
gen 9041
gen 9042
gen 9043
gen 9044
mp 813 8835 9045
intro 9046
imp 419 339
imp 300 9048
all 9049
+ 420 17
+ 9051 1
= 9052 5
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 9050 9057
imp 9058 89
imp 9059 89
imp 300 9060
imp 9061 89
imp 9062 89
all 9063
+ 568 112
+ 9065 1
= 9066 5
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 342 9071
imp 9072 89
imp 9073 89
imp 300 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
spec 352 113 1280
spec 9079 5 9080
imp 788 251
imp 1171 9082
all 9083
all 9084
imp 9085 89
imp 1224 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 755 706
imp 739 9095
all 9096
all 9097
imp 9098 89
all 9099
= 6029 5
imp 9101 89
all 9102
imp 9103 89
= 8 420
imp 9105 89
all 9106
imp 9107 89
imp 9108 339
imp 300 9109
all 9110
= 994 5
imp 9112 89
all 9113
imp 9114 89
imp 788 706
imp 1171 9116
all 9117
all 9118
imp 9119 89
all 9120
imp 9121 89
imp 9115 9122
imp 9111 9123
imp 300 9124
imp 8359 706
imp 567 9126
all 9127
all 9128
imp 9129 89
all 9130
imp 9131 89
imp 7659 9132
imp 342 9133
imp 300 9134
all 9135
= 877 577
imp 9137 89
all 9138
imp 9139 89
imp 9140 89
imp 574 9141
imp 9142 89
imp 9143 706
imp 567 9144
all 9145
all 9146
imp 9147 89
all 9148
imp 9149 89
imp 7246 9150
imp 342 9151
imp 300 9152
all 9153
all 9154
spec 719 127 1280
spec 9155 112 9156
spec 9136 17 9157
spec 9125 1 9158
mp 300 9159 1280
mp 9050 9160 1280
= 6029 9051
imp 9162 89
all 9163
imp 9164 89
= 994 9065
imp 9166 89
all 9167
imp 9168 89
imp 9070 9115
imp 9169 9170
= 2546 17
imp 9172 89
all 9173
imp 9174 89
imp 108 7659
imp 9175 9176
all 9177
spec 125 127 1280
spec 9178 3154 9179
spec 9171 1 9180
= 3154 3154
spec 9163 5 1280
refl 3154
law 9184
mp 9182 9183 9185
intro 9186
mp 9165 9181 9187
mp 9056 9188 1280
mp 9104 9161 9189
= 885 958
imp 9191 89
all 9192
imp 9193 89
+ 963 420
= 17 9195
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
imp 9194 9200
imp 9201 89
imp 8359 251
imp 953 9203
all 9204
all 9205
imp 9206 89
imp 9202 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
= 618 7912
imp 9216 89
all 9217
imp 9218 89
* 1 7912
+ 9220 127
= 5 9221
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 9219 9226
imp 9227 89
= 127 8014
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 8012 9233
imp 9234 89
= 112 8014
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 8012 9240
imp 9241 89
imp 9235 9242
imp 1171 9243
all 9244
all 9245
imp 9246 89
imp 9228 9247
imp 9248 89
imp 9249 89
all 9250
imp 9108 472
imp 300 9252
all 9253
= 8 568
imp 9255 89
all 9256
imp 9257 89
imp 9258 553
imp 300 9259
all 9260
* 829 127
s 9262
= 169 9263
imp 9264 89
all 9265
imp 9266 89
* 1 9263
+ 9268 17
= 5 9269
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
imp 9267 9274
imp 9275 89
= 420 577
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
imp 574 9281
imp 9282 89
imp 9283 591
imp 953 9284
all 9285
all 9286
imp 9287 89
imp 9276 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 335 9293
imp 9261 9294
imp 549 9295
imp 335 424
imp 300 9297
all 9298
= 5 7377
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 7376 9304
imp 9305 89
= 568 748
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 745 9311
imp 9312 89
= 112 748
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
imp 745 9318
imp 9319 89
imp 9313 9320
imp 567 9321
all 9322
all 9323
imp 9324 89
imp 9306 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 419 9330
imp 9299 9331
imp 415 9332
all 9333
spec 607 1 1280
spec 606 5 9335
spec 9334 112 9336
spec 9296 17 9337
mp 296 9338 1280
mp 9254 9339 1280
= 9066 17
imp 9341 89
all 9342
imp 9343 89
= 113 9065
imp 9345 89
all 9346
imp 9347 89
+ 575 127
= 128 9349
imp 9350 89
all 9351
imp 9352 89
+ 9349 1
= 9354 5
imp 9355 89
all 9356
imp 9357 89
imp 9358 691
imp 9353 9359
= 6029 17
imp 9361 89
all 9362
imp 9363 89
imp 108 9104
imp 9364 9365
all 9366
spec 125 17 1280
spec 9367 9051 9368
spec 9360 5 9369
+ 17 420
= 9371 9051
spec 9346 420 1280
+ 1 112
= 113 9374
spec 15 17 1280
spec 9375 420 9376
mp 9372 9373 9377
intro 9378
mp 9348 9370 9379
mp 9344 9380 1280
mp 117 9340 9381
= 1408 6816
imp 9383 89
all 9384
imp 9385 89
+ 6821 568
= 17 9387
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 9386 9392
imp 9393 89
imp 8382 251
imp 6811 9395
all 9396
all 9397
imp 9398 89
imp 9394 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
spec 9405 1 1280
imp 788 9242
imp 1171 9409
all 9410
all 9411
imp 9412 89
imp 9228 9413
imp 9414 89
spec 9210 17 1280
mp 9228 1280 1280
= 420 8291
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 8289 9422
imp 9423 89
= 127 8291
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 8289 9429
imp 9430 89
imp 9424 9431
imp 7242 9432
= 420 748
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 745 9438
imp 9439 89
imp 9313 9440
imp 6811 9441
all 9442
spec 9443 5 1280
spec 9433 1 9444
mp 1171 9445 1280
* 354 779
s 9447
= 7 9448
imp 9449 89
all 9450
imp 9451 89
* 1 9448
+ 9453 5
= 914 9454
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
imp 9452 9459
imp 9460 89
imp 9461 9424
imp 7242 9462
imp 8382 9313
imp 6811 9464
all 9465
spec 9466 5 1280
spec 9463 1 9467
mp 1171 9468 1280
mp 788 9469 1280
mp 9235 9446 9470
intro 9471
intro 9472
gen 9473
gen 9474
mp 9412 9417 9475
intro 9476
mp 9415 9416 9477
intro 9478
mp 9212 9408 9479
intro 9480
intro 9481
mp 9246 1280 1280
intro 9483
intro 9484
mp 9248 1280 9485
intro 9486
dne 9487
mp 9246 9482 9488
intro 9489
intro 9417
intro 9491
mp 9248 1280 9492
intro 9493
dne 9494
mp 9228 9490 9495
intro 9496
mp 9249 9497 1280
mp 9407 1280 9498
intro 9499
gen 9500
mp 9251 9382 9501
intro 9502
dne 9503
mp 9215 1280 9504
intro 9505
gen 9506
mp 9100 9190 9507
intro 9508
dne 9509
intro 9510
mp 9056 1280 1280
intro 9512
intro 9513
mp 9058 1280 9514
intro 9515
dne 9516
mp 9056 9511 9517
intro 9518
mp 9050 1280 1280
intro 9520
intro 9521
mp 9058 1280 9522
intro 9523
dne 9524
mp 9050 9519 9525
intro 9526
mp 9059 1280 1280
intro 9528
intro 9529
mp 9061 1280 9530
intro 9531
dne 9532
mp 9059 9527 9533
intro 9534
mp 300 1280 1280
intro 9536
intro 9537
mp 9061 1280 9538
intro 9539
dne 9540
mp 300 9535 9541
intro 9542
mp 9062 9543 1280
mp 9094 1280 9544
intro 9545
gen 9546
mp 9064 9081 9547
intro 9548
dne 9549
gen 9550
gen 9551
gen 9552
gen 9553
mp 772 9047 9554
intro 9555
= 169 127
imp 9557 89
all 9558
imp 9559 89
imp 755 9242
imp 9560 9561
all 9562
all 9563
imp 9564 89
all 9565
imp 9566 89
imp 335 9567
all 9568
= 25 17
imp 9570 89
all 9571
imp 9572 89
spec 9568 5 1280
spec 92 5 1280
mp 9573 9574 9575
intro 9576
= 169 617
imp 9578 89
all 9579
imp 9580 89
imp 9581 9561
all 9582
all 9583
imp 9584 89
all 9585
imp 9586 89
imp 479 9587
imp 9568 9588
all 9589
= 2 17
imp 9591 89
all 9592
imp 9593 89
imp 236 707
all 9595
all 9596
imp 9597 89
all 9598
imp 9599 89
imp 9594 9600
ind 9568
= 0 244
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 242 9607
imp 9608 89
imp 8021 9609
imp 236 9610
all 9611
all 9612
spec 9598 0 1280
= 169 17
imp 9615 89
all 9616
imp 9617 89
spec 181 5 1280
= 721 0
imp 9620 89
all 9621
imp 9622 89
imp 97 7250
imp 9623 9624
spec 7263 0 7264
spec 9625 5 9626
mp 236 9627 1280
spec 97 5 1280
mp 9594 9628 9629
mp 9618 9619 9630
intro 9631
dne 9632
intro 9633
intro 9634
gen 9635
gen 9636
mp 9613 9614 9637
intro 9638
intro 9639
mp 9601 9602 9640
mp 335 1280 1280
= 169 619
imp 9643 89
all 9644
imp 9645 89
imp 788 591
imp 9646 9647
all 9648
all 9649
imp 9650 89
all 9651
imp 9652 89
imp 8298 89
all 9654
imp 755 89
all 9656
imp 9657 89
= 779 244
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
imp 242 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
all 9668
spec 391 420 1280
spec 9669 127 9670
spec 9658 5 9671
imp 8359 9320
imp 833 9673
all 9674
all 9675
imp 9676 89
all 9677
imp 9678 89
* 617 420
s 9680
= 169 9681
imp 9682 89
all 9683
imp 9684 89
* 1 9681
+ 9686 17
= 5 9687
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
imp 9685 9692
imp 9693 89
imp 9440 9320
imp 739 9695
all 9696
all 9697
imp 9698 89
imp 9694 9699
imp 9700 89
imp 9701 89
all 9702
= 287 420
imp 9704 89
all 9705
imp 9706 89
= 59 568
imp 9708 89
all 9709
imp 9710 89
imp 9108 9711
imp 300 9712
all 9713
* 619 568
s 9715
= 169 9716
imp 9717 89
all 9718
imp 9719 89
* 1 9716
+ 9721 17
= 5 9722
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 9720 9727
imp 9728 89
= 568 781
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 778 9734
imp 9735 89
= 112 781
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
imp 778 9741
imp 9742 89
imp 9736 9743
imp 1171 9744
all 9745
all 9746
imp 9747 89
imp 9729 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9108 9753
imp 9714 9754
imp 9707 9755
= 287 568
imp 9757 89
all 9758
imp 9759 89
= 59 575
imp 9761 89
all 9762
imp 9763 89
imp 335 9764
imp 300 9765
all 9766
= 5 8874
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 8873 9772
imp 9773 89
= 575 8352
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 8350 9779
imp 9780 89
= 112 8352
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 8350 9786
imp 9787 89
imp 9781 9788
imp 567 9789
all 9790
all 9791
imp 9792 89
imp 9774 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9258 9798
imp 9767 9799
imp 9760 9800
all 9801
= 746 577
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
imp 574 9807
imp 9808 89
imp 9809 591
imp 567 9810
all 9811
all 9812
imp 9813 89
imp 563 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 335 9819
imp 556 9820
imp 549 9821
all 9822
all 9823
spec 607 5 1280
spec 9824 112 9825
spec 9802 17 9826
spec 9756 1 9827
mp 415 9828 1280
= 8 575
imp 9830 89
all 9831
imp 9832 89
imp 9833 9711
imp 300 9834
spec 9835 1 1280
mp 300 9836 1280
= 128 568
imp 9838 89
all 9839
imp 9840 89
= 25 420
imp 9842 89
all 9843
imp 9844 89
imp 9104 108
imp 9845 9846
spec 125 1 1280
spec 124 112 9848
spec 9847 420 9849
mp 419 9850 1280
mp 9841 9851 1280
mp 9258 9837 9852
intro 9853
intro 9854
gen 9855
mp 427 9829 9856
= 2546 127
imp 9858 89
all 9859
imp 9860 89
imp 7246 108
imp 8499 9862
spec 124 568 9848
spec 9863 112 9864
* 617 575
s 9866
= 7 9867
imp 9868 89
all 9869
imp 9870 89
* 1 9867
+ 9872 5
= 746 9873
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 9871 9878
imp 9879 89
= 8 746
imp 9881 89
all 9882
imp 9883 89
imp 9880 9884
= 8 779
imp 9886 89
all 9887
imp 9888 89
imp 788 9889
all 9890
= 8 914
imp 9892 89
all 9893
imp 9894 89
imp 8862 9895
all 9896
all 9897
spec 612 568 1280
spec 9898 420 9899
spec 9891 17 9900
spec 9885 1 9901
mp 8298 9902 1280
mp 9833 9865 9903
mp 9861 9904 1280
mp 419 9857 9905
imp 8382 9743
imp 6662 9907
all 9908
all 9909
imp 9910 89
all 9911
imp 9912 89
spec 9911 1 1280
= 5 420
imp 9915 89
= 721 575
imp 9917 89
all 9918
imp 9919 89
= 568 8975
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
imp 8974 9925
imp 9926 89
= 127 8975
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
imp 8974 9932
imp 9933 89
imp 9927 9934
imp 9920 9935
= 420 8352
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
imp 8350 9941
imp 9942 89
imp 9781 9943
imp 953 9944
all 9945
spec 9946 5 1280
spec 9936 1 9947
mp 739 9948 1280
* 354 914
s 9950
= 7 9951
imp 9952 89
all 9953
imp 9954 89
* 1 9951
+ 9956 5
= 877 9957
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 9955 9962
imp 9963 89
imp 9964 9927
imp 9920 9965
imp 8406 9781
imp 953 9967
all 9968
spec 9969 5 1280
spec 9966 1 9970
mp 739 9971 1280
mp 8359 9972 1280
mp 9440 9949 9973
intro 9974
= 25 568
imp 9976 89
all 9977
imp 9978 89
spec 8502 420 8503
spec 8509 420 8510
mp 833 9981 1280
mp 9979 9980 9982
mp 9916 9983 1280
mp 739 9975 9984
mp 9320 1280 9985
intro 9986
* 6 746
s 9988
= 169 9989
imp 9990 89
all 9991
imp 9992 89
* 1 9989
+ 9994 17
= 127 9995
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 9993 10000
imp 10001 89
subst 8537 5 420 1280 8539
* 829 779
s 10004
= 7 10005
imp 10006 89
all 10007
imp 10008 89
* 1 10005
+ 10010 5
= 914 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10009 10016
imp 10017 89
* 986 746
s 10019
= 7 10020
imp 10021 89
all 10022
imp 10023 89
* 1 10020
+ 10025 5
= 127 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 10024 10031
imp 10032 89
= 618 10005
imp 10034 89
all 10035
imp 10036 89
+ 10010 127
= 914 10038
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
imp 10037 10043
imp 10044 89
* 986 914
s 10046
= 885 10047
imp 10048 89
all 10049
imp 10050 89
* 1 10047
+ 10052 420
= 877 10053
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
imp 10051 10058
imp 10059 89
= 7 10047
imp 10061 89
all 10062
imp 10063 89
+ 10052 5
= 877 10065
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
imp 10064 10070
imp 10071 89
imp 10072 6929
imp 10060 10073
* 922 877
s 10075
= 169 10076
imp 10077 89
all 10078
imp 10079 89
* 1 10076
+ 10081 17
= 1046 10082
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 10080 10087
imp 10088 89
= 7 10076
imp 10090 89
all 10091
imp 10092 89
+ 10081 5
= 1046 10094
imp 10095 89
all 10096
imp 10097 89
imp 10098 89
imp 10093 10099
imp 10100 89
imp 10101 104
imp 10089 10102
all 10103
* 354 1046
s 10105
= 169 10106
imp 10107 89
all 10108
imp 10109 89
* 1 10106
+ 10111 17
= 1009 10112
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
imp 10110 10117
imp 10118 89
= 7 10106
imp 10120 89
all 10121
imp 10122 89
+ 10111 5
= 1009 10124
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
imp 10123 10129
imp 10130 89
imp 10131 104
imp 10119 10132
all 10133
all 10134
= 1038 518
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
imp 516 10140
imp 10141 89
= 1038 673
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
imp 672 10147
imp 10148 89
imp 10149 104
imp 10142 10150
all 10151
all 10152
all 10153
spec 686 779 1280
spec 10154 746 10155
spec 10135 420 10156
spec 10104 112 10157
spec 10074 1 10158
mp 10045 10159 1280
mp 10018 10160 1280
subst 10033 112 1 10161 1280
intro 10162
* 6 914
s 10164
= 169 10165
imp 10166 89
all 10167
imp 10168 89
* 1 10165
+ 10170 17
= 877 10171
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
imp 10169 10176
imp 10177 89
subst 6346 420 5 10003 6407
subst 10178 5 420 10179 1280
mp 10018 10163 10180
subst 10002 420 5 10003 10181
mp 9320 1280 10182
intro 10183
mp 9916 9987 10184
intro 10185
dne 10186
intro 10187
intro 10188
gen 10189
gen 10190
mp 9676 9914 10191
intro 10192
intro 10193
mp 9698 1280 1280
intro 10195
intro 10196
mp 9700 1280 10197
intro 10198
dne 10199
mp 9698 10194 10200
intro 10201
mp 9694 1280 1280
intro 10203
intro 10204
mp 9700 1280 10205
intro 10206
dne 10207
mp 9694 10202 10208
intro 10209
mp 9701 10210 1280
mp 9913 1280 10211
intro 10212
gen 10213
mp 9703 9906 10214
intro 10215
dne 10216
mp 9679 1280 10217
intro 10218
gen 10219
mp 9655 9672 10220
intro 10221
dne 10222
mp 9653 1280 10223
intro 10224
gen 10225
mp 9566 9642 10226
intro 10227
dne 10228
intro 10229
= 25 168
imp 10231 89
all 10232
imp 10233 89
imp 186 108
imp 10234 10235
spec 124 193 9848
spec 10236 17 10237
spec 102 1 1280
mp 102 10238 10239
mp 479 10240 1280
mp 335 10230 10241
intro 10242
intro 10243
gen 10244
mp 9590 9641 10245
mp 9569 9577 10246
intro 10247
intro 10248
intro 10249
gen 10250
gen 10251
gen 10252
gen 10253
mp 720 9556 10254
intro 10255
+ 526 5
= 10257 420
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 672 10262
imp 10263 89
+ 526 17
= 10265 420
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 516 10270
imp 10271 89
= 721 9681
imp 10273 89
all 10274
imp 10275 89
* 9681 1
+ 10277 112
= 10278 568
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 10276 10283
imp 10284 89
= 7 9681
imp 10286 89
all 10287
imp 10288 89
+ 10277 5
= 10290 568
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
imp 10289 10295
imp 10296 89
imp 10297 6753
imp 10285 10298
* 9716 1
+ 10300 17
= 10301 575
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 9720 10306
imp 10307 89
= 7 9716
imp 10309 89
all 10310
imp 10311 89
+ 10300 5
= 10313 575
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
imp 10312 10318
imp 10319 89
imp 10320 104
imp 10308 10321
all 10322
= 643 746
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
imp 642 10328
imp 10329 89
= 360 746
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
imp 358 10335
imp 10336 89
imp 10337 104
imp 10330 10338
all 10339
all 10340
spec 662 127 1280
spec 10341 237 10342
spec 10323 5 10343
spec 10299 1 10344
+ 9686 5
= 568 10346
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
imp 10289 10351
imp 10352 89
imp 10353 10297
* 570 1
+ 10355 5
= 10356 575
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
imp 574 10361
imp 10362 89
imp 584 10363
all 10364
= 746 244
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
imp 242 10370
imp 10371 89
= 374 746
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
imp 242 10377
imp 10378 89
imp 10372 10379
all 10380
all 10381
spec 667 127 1280
spec 10382 112 10383
spec 10365 17 10384
spec 10354 5 10385
mp 525 10386 1280
mp 10272 10345 10387
spec 10354 1 10385
mp 680 10389 1280
mp 10264 10388 10390
intro 10391
intro 10392
gen 10393
gen 10394
gen 10395
gen 10396
gen 10397
mp 687 10256 10398
intro 10399
mp 242 1280 1280
intro 10401
intro 10402
mp 250 1280 10403
intro 10404
dne 10405
mp 242 1280 10406
mp 248 1280 1280
intro 10408
intro 10409
mp 250 1280 10410
intro 10411
dne 10412
spec 10267 1 1280
* 484 5
+ 10415 17
= 10416 1
subst 6411 127 244 1280 6550
= 10416 42
= 526 517
spec 66 238 1280
spec 10420 1 10421
refl 374
law 10423
subst 10419 373 243 10422 10424
subst 10417 244 127 10418 10425
mp 375 10414 10426
intro 10427
mp 10269 1280 10428
intro 10429
gen 10430
mp 247 10413 10431
intro 10432
dne 10433
mp 378 10407 10434
intro 10435
intro 10436
gen 10437
gen 10438
gen 10439
gen 10440
mp 668 10400 10441
intro 10442
imp 629 89
all 10444
+ 624 17
= 625 10446
= 6526 9374
= 127 112
imp 10448 10449
spec 6534 17 6535
spec 10450 624 10451
+ 2977 127
= 10453 1
+ 1614 112
+ 2977 112
= 10455 10456
imp 335 6753
imp 121 10458
spec 214 5 1280
spec 10459 1 10460
= 721 619
imp 10462 89
all 10463
imp 10464 89
= 618 829
imp 10466 89
all 10467
imp 10468 89
+ 1175 112
= 10470 568
+ 1614 127
= 10472 568
imp 10473 204
imp 10471 10474
imp 10469 10475
= 885 986
imp 10477 89
all 10478
imp 10479 89
+ 957 127
= 10481 575
+ 4051 420
= 10483 575
imp 10484 204
imp 10482 10485
imp 10480 10486
all 10487
= 1408 922
imp 10489 89
all 10490
imp 10491 89
+ 6815 420
= 10493 746
+ 3237 17
= 10495 746
imp 10496 204
imp 10494 10497
imp 10492 10498
all 10499
all 10500
= 618 886
imp 10502 89
all 10503
imp 10504 89
+ 923 112
= 10506 779
* 922 1
+ 10508 17
= 10509 779
imp 10510 204
imp 10507 10511
imp 10505 10512
all 10513
all 10514
all 10515
= 625 914
= 628 914
imp 10518 204
imp 10517 10519
imp 623 10520
all 10521
all 10522
all 10523
all 10524
spec 637 420 1280
spec 10525 127 10526
spec 10516 17 10527
spec 10501 112 10528
spec 10488 1 10529
spec 10476 5 10530
mp 10465 10531 1280
mp 629 10532 1280
mp 626 10533 1280
mp 108 10461 10534
= 10453 568
= 10455 568
imp 10537 335
imp 10536 10538
imp 1293 10539
+ 957 420
= 10541 575
+ 4051 127
= 10543 575
imp 10544 204
imp 10542 10545
imp 1412 10546
all 10547
+ 6815 568
= 10549 746
imp 10550 10497
imp 1519 10551
all 10552
all 10553
spec 10516 112 10527
spec 10554 17 10555
spec 10548 5 10556
spec 10540 1 10557
mp 623 10558 1280
mp 626 10559 1280
mp 629 10560 1280
mp 204 10535 10561
subst 8537 5 1 10562 8539
subst 6754 1 5 10563 6758
refl 10446
law 10565
subst 10457 5 1 10564 10566
= 1 10470
refl 628
law 10569
subst 10568 628 420 1280 10570
subst 6395 628 10446 10567 10571
subst 10454 420 10446 10572 1280
mp 10447 10452 10573
mp 6928 1280 10574
intro 10575
gen 10576
mp 10445 1280 10577
intro 10578
dne 10579
mp 37 1280 10580
intro 10581
gen 10582
mp 646 1280 10583
intro 10584
dne 10585
intro 10586
mp 654 1280 1280
intro 10588
intro 10589
mp 656 1280 10590
intro 10591
dne 10592
mp 654 10587 10593
intro 10594
mp 358 1280 1280
intro 10596
intro 10597
mp 656 1280 10598
intro 10599
dne 10600
mp 358 10595 10601
intro 10602
mp 657 10603 1280
intro 10604
mp 647 1280 1280
intro 10606
intro 10607
mp 649 1280 10608
intro 10609
dne 10610
mp 647 10605 10611
intro 10612
mp 642 1280 1280
intro 10614
intro 10615
mp 649 1280 10616
intro 10617
dne 10618
mp 642 10613 10619
intro 10620
mp 650 10621 1280
intro 10622
intro 10623
gen 10624
gen 10625
gen 10626
gen 10627
mp 663 10443 10628
intro 10629
s 10453
+ 10631 1
= 10632 10453
imp 10633 89
all 10634
imp 10635 89
spec 181 625 1280
+ 10470 1
= 10638 10453
imp 10639 89
all 10640
imp 10641 89
= 10632 10470
imp 10643 89
all 10644
imp 10645 89
+ 2980 420
s 10647
+ 10648 1
+ 2976 127
= 10649 10650
imp 10651 89
all 10652
imp 10653 89
+ 10650 1
= 10655 5
imp 10656 89
all 10657
imp 10658 89
= 10649 5
imp 10660 89
all 10661
imp 10662 89
imp 10659 10663
imp 10654 10664
* 986 127
+ 10666 568
s 10667
+ 10668 1
= 10669 17
imp 10670 89
all 10671
imp 10672 89
= 10669 5
imp 10674 89
all 10675
imp 10676 89
imp 108 10677
imp 10673 10678
all 10679
s 625
spec 125 10681 1280
spec 10680 628 10682
spec 10665 625 10683
+ 2977 619
+ 10685 1
= 10686 10470
imp 10687 89
all 10688
imp 10689 89
= 10632 10685
imp 10691 89
all 10692
imp 10693 89
+ 2980 829
= 10649 10695
imp 10696 89
all 10697
imp 10698 89
+ 10695 1
= 10700 5
imp 10701 89
all 10702
imp 10703 89
imp 10704 10663
imp 10699 10705
+ 624 617
spec 10680 10707 10682
spec 10706 628 10708
+ 2977 617
+ 10710 1
= 10711 10685
imp 10712 89
all 10713
imp 10714 89
= 10632 10710
imp 10716 89
all 10717
imp 10718 89
+ 2980 619
= 10649 10720
imp 10721 89
all 10722
imp 10723 89
+ 10720 1
= 10725 5
imp 10726 89
all 10727
imp 10728 89
imp 10729 10663
imp 10724 10730
+ 624 354
spec 10680 10732 10682
spec 10731 10707 10733
= 10681 10732
= 10631 1
imp 10736 10663
spec 110 10681 1280
spec 10737 10732 10738
= 1 10710
addS 624 112
law 10741
refl 10732
law 10743
subst 10740 10732 10681 10742 10744
mp 10735 10739 10745
mp 10719 10734 10746
+ 2977 1
= 10748 2977
imp 10749 89
all 10750
imp 10751 89
+ 2980 1
= 10753 2980
imp 10754 89
all 10755
imp 10756 89
= 885 5
imp 10758 89
all 10759
imp 10760 89
+ 2980 5
= 10725 10762
imp 10763 89
all 10764
imp 10765 89
imp 10761 10766
imp 10757 10767
+ 10666 1
= 10769 10666
imp 10770 89
all 10771
imp 10772 89
+ 10666 17
+ 10774 1
+ 10666 5
= 10775 10776
imp 10777 89
all 10778
imp 10779 89
imp 108 10780
imp 10773 10781
all 10782
+ 8677 1
= 10784 112
imp 10785 89
all 10786
imp 10787 89
+ 8677 17
+ 10789 1
= 10790 135
imp 10791 89
all 10792
imp 10793 89
imp 108 10794
imp 10788 10795
all 10796
all 10797
spec 144 624 1280
spec 10798 624 10799
spec 10783 354 10800
spec 10768 617 10801
spec 92 624 1280
mp 10752 10802 10803
mp 623 10804 1280
mp 10715 10747 10805
mp 10694 10709 10806
+ 1175 1
= 10808 10470
imp 10809 89
all 10810
imp 10811 89
= 10686 1175
imp 10813 89
all 10814
imp 10815 89
= 10700 2976
imp 10817 89
all 10818
imp 10819 89
+ 2976 1
= 10821 5
imp 10822 89
all 10823
imp 10824 89
imp 10825 10704
imp 10820 10826
+ 10666 986
+ 10828 1
= 10829 17
imp 10830 89
all 10831
imp 10832 89
= 10829 5
imp 10834 89
all 10835
imp 10836 89
imp 108 10837
imp 10833 10838
all 10839
spec 125 10707 1280
spec 10840 627 10841
spec 10827 628 10842
* 619 168
+ 10844 1
= 10845 1175
imp 10846 89
all 10847
imp 10848 89
= 10686 10844
imp 10850 89
all 10851
imp 10852 89
* 829 354
= 10700 10854
imp 10855 89
all 10856
imp 10857 89
+ 10854 1
= 10859 5
imp 10860 89
all 10861
imp 10862 89
imp 10863 10704
imp 10858 10864
* 617 6
spec 10840 10866 10841
spec 10865 627 10867
= 10707 10866
= 10685 1
imp 10870 10704
spec 110 10707 1280
spec 10871 10866 10872
= 1 10844
mulS 617 5
law 10875
refl 10866
law 10877
subst 10874 10866 10707 10876 10878
mp 10869 10873 10879
mp 10853 10868 10880
= 10859 957
imp 10882 89
all 10883
imp 10884 89
imp 7250 10885
imp 7421 10886
= 987 986
imp 10888 89
all 10889
imp 10890 89
+ 1617 1
= 10892 6815
imp 10893 89
all 10894
imp 10895 89
imp 108 10896
imp 10891 10897
all 10898
= 1798 112
imp 10900 89
all 10901
imp 10902 89
* 922 17
+ 10904 1
= 10905 148
imp 10906 89
all 10907
imp 10908 89
imp 108 10909
imp 10903 10910
all 10911
all 10912
spec 157 617 1280
spec 10913 617 10914
spec 10899 6 10915
spec 10887 1 10916
mp 7417 10917 7455
mp 186 10918 1280
mp 10849 10881 10919
mp 10816 10843 10920
= 628 628
spec 10810 17 1280
mp 10922 10923 10570
intro 10924
mp 10812 10921 10925
mp 10690 10807 10926
mp 10646 10684 10927
= 628 625
= 10470 1
imp 10930 10659
spec 110 628 1280
spec 10931 625 10932
= 1 10453
refl 625
law 10935
subst 10934 625 420 1280 10936
subst 10930 420 625 10937 1280
mp 10929 10933 10938
mp 10642 10928 10939
mp 10636 10637 10940
intro 10941
imp 204 89
spec 615 1 1280
spec 614 5 10944
mp 10943 10945 1280
mp 186 10942 10946
intro 10947
dne 10948
intro 10949
intro 10950
intro 10951
gen 10952
gen 10953
gen 10954
gen 10955
gen 10956
gen 10957
mp 638 10630 10958
intro 10959
imp 6754 89
spec 210 1 1280
spec 209 5 10962
imp 343 335
spec 206 5 1280
spec 10964 1 10965
mp 200 10966 1280
mp 204 10963 10967
imp 6753 121
spec 110 5 1280
spec 10969 1 10970
subst 6754 1 5 1280 6758
mp 104 10971 10972
mp 108 1280 10973
intro 10974
mp 10961 10968 10975
intro 10976
gen 10977
gen 10978
mp 616 10960 10979
intro 10980
+ 5 243
= 10982 127
spec 9843 243 1280
* 5 484
+ 17 10985
= 10986 1
= 25 42
spec 15 5 1280
spec 10988 243 10989
subst 10987 244 127 10418 10990
mp 10983 10984 10991
intro 10992
mp 9845 1280 10993
intro 10994
gen 10995
mp 247 10413 10996
intro 10997
dne 10998
intro 10999
gen 11000
gen 11001
gen 11002
gen 11003
mp 613 10981 11004
intro 11005
= 7 127
imp 11007 89
all 11008
imp 11009 89
* 6 420
s 11011
* 11012 1
* 9681 17
s 11014
= 11013 11015
imp 11016 89
all 11017
imp 11018 89
imp 11010 11019
all 11020
imp 11021 89
all 11022
imp 204 424
imp 300 11024
all 11025
* 6 568
s 11027
* 11028 1
* 8285 17
s 11030
= 11029 11031
imp 11032 89
all 11033
imp 11034 89
imp 479 11035
all 11036
imp 11037 89
all 11038
imp 11039 89
imp 11026 11040
imp 415 11041
spec 498 17 1280
spec 11042 5 11043
mp 549 11044 1280
mp 556 11045 1280
+ 9686 112
= 5 11047
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
imp 10276 11052
imp 11053 89
imp 755 9320
imp 739 11055
all 11056
all 11057
imp 11058 89
imp 11054 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
s 10415
* 483 420
+ 11066 17
* 11065 11067
+ 420 11068
= 11069 518
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
imp 516 11074
imp 11075 89
* 9716 112
s 11077
* 9715 575
+ 11079 127
* 11078 11080
+ 575 11081
= 11082 577
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 574 11087
imp 11088 89
imp 584 11089
imp 567 11090
all 11091
all 11092
imp 11093 89
imp 11076 11094
imp 11095 89
s 373
* 237 127
+ 11098 5
* 11097 11099
+ 127 11100
spec 11062 11101 1280
= 25 483
imp 11103 89
all 11104
imp 11105 89
imp 121 8508
spec 175 5 1280
spec 11107 237 11108
= 128 483
imp 11110 89
all 11111
imp 11112 89
= 25 127
imp 11114 89
all 11115
imp 11116 89
= 113 420
imp 11118 89
all 11119
imp 11120 89
imp 9104 121
imp 11121 11122
= 128 17
imp 11124 89
all 11125
imp 11126 89
imp 108 691
imp 11127 11128
all 11129
spec 125 5 1280
spec 11130 112 11131
spec 11123 237 11132
mp 11117 11133 1280
+ 8184 1
= 11135 483
imp 11136 89
all 11137
imp 11138 89
= 128 8184
imp 11140 89
all 11141
imp 11142 89
* 51 420
= 6029 11144
imp 11145 89
all 11146
imp 11147 89
+ 11144 1
= 11149 5
imp 11150 89
all 11151
imp 11152 89
imp 11153 9104
imp 11148 11154
= 994 17
imp 11156 89
all 11157
imp 11158 89
imp 108 9115
imp 11159 11160
all 11161
spec 125 112 1280
spec 11162 3007 11163
spec 11155 237 11164
= 112 3007
imp 6929 9104
spec 110 112 1280
spec 11167 3007 11168
= 1 8184
spec 56 112 1280
refl 3007
law 11172
subst 11170 3007 112 11171 11173
mp 11166 11169 11174
mp 11143 11165 11175
= 128 127
imp 11177 89
all 11178
imp 11179 89
= 287 354
imp 11181 89
all 11182
imp 11183 89
= 287 617
imp 11185 89
all 11186
imp 11187 89
= 11149 624
imp 11189 89
all 11190
imp 11191 89
imp 9104 11192
imp 11188 11193
= 287 619
imp 11195 89
all 11196
imp 11197 89
+ 3004 1
= 11199 1175
imp 11200 89
all 11201
imp 11202 89
imp 108 11203
imp 11198 11204
all 11205
= 11199 148
imp 11207 89
all 11208
imp 11209 89
imp 108 11210
imp 549 11211
all 11212
all 11213
spec 157 51 1280
spec 11214 168 11215
spec 11206 112 11216
spec 11194 112 11217
spec 291 17 1280
mp 11184 11218 11219
spec 92 112 1280
mp 11180 11220 11221
mp 11139 11176 11222
mp 11113 11134 11223
mp 11106 11109 11224
mp 516 1280 11225
* 1 11099
+ 11227 127
* 11228 238
+ 11229 5
= 11101 11230
spec 11071 11228 1280
s 526
* 11233 11067
+ 420 11234
* 1 11067
+ 11236 420
* 11237 484
+ 11238 17
= 11235 11239
s 10277
* 9680 568
+ 11242 5
* 11241 11243
+ 568 11244
* 1 11243
+ 11246 568
* 11247 9681
+ 11248 5
= 11245 11249
all 11250
s 10300
* 9715 17
+ 11253 5
* 11252 11254
+ 17 11255
* 1 11254
+ 11257 17
* 11258 9716
+ 11259 5
= 11256 11260
all 11261
all 11262
spec 511 237 1280
spec 11263 127 11264
spec 11251 5 11265
spec 11240 1 11266
mp 11231 11232 11267
intro 11268
mp 11073 11226 11269
intro 11270
mp 11076 1280 11271
= 10355 11081
imp 11273 89
all 11274
imp 11275 89
* 8837 1
= 11277 5
imp 11278 89
all 11279
imp 11280 89
+ 746 5
= 11282 8874
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
imp 8873 11287
imp 11288 89
imp 11281 11289
imp 8881 11290
+ 11242 112
* 11015 11292
= 169 8883
imp 11294 89
all 11295
imp 11296 89
+ 8888 17
= 779 11298
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
imp 11297 11303
imp 11304 89
* 8883 1
= 11306 5
imp 11307 89
all 11308
imp 11309 89
+ 779 5
= 11311 11298
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
imp 11297 11316
imp 11317 89
imp 11310 11318
imp 11305 11319
all 11320
= 169 9448
imp 11322 89
all 11323
imp 11324 89
+ 9453 17
= 914 11326
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
imp 11325 11331
imp 11332 89
* 9448 1
= 11334 5
imp 11335 89
all 11336
imp 11337 89
+ 914 5
= 11339 11326
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
imp 11325 11344
imp 11345 89
imp 11338 11346
imp 11333 11347
all 11348
all 11349
= 877 518
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
imp 516 11355
imp 11356 89
+ 877 5
= 11358 518
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
imp 516 11363
imp 11364 89
imp 530 11365
imp 11357 11366
all 11367
all 11368
all 11369
spec 544 568 1280
spec 11370 420 11371
spec 11350 5 11372
spec 11321 1 11373
spec 11291 11293 11374
mp 584 11375 1280
= 10355 11078
imp 11377 89
all 11378
imp 11379 89
* 829 575
s 11381
* 11382 127
s 11383
= 11277 11384
imp 11385 89
all 11386
imp 11387 89
* 11384 5
= 11277 11389
imp 11390 89
all 11391
imp 11392 89
imp 11388 11393
= 11306 17
imp 11395 89
all 11396
imp 11397 89
= 11306 69
imp 11399 89
all 11400
imp 11401 89
imp 11398 11402
all 11403
spec 320 11012 1280
spec 11404 11015 11405
spec 11394 11292 11406
= 7 568
imp 11408 89
all 11409
imp 11410 89
* 6 575
s 11412
* 11413 1
= 11414 11384
imp 11415 89
all 11416
imp 11417 89
imp 11411 11418
spec 11419 5 1280
mp 567 11420 1280
mp 11380 11407 11421
mp 11276 11376 11422
intro 11423
intro 11424
gen 11425
gen 11426
mp 11093 11272 11427
intro 11428
mp 11096 11102 11429
intro 11430
mp 11064 1280 11431
intro 11432
gen 11433
mp 11023 11046 11434
intro 11435
dne 11436
intro 11437
intro 11438
intro 11439
gen 11440
gen 11441
gen 11442
gen 11443
mp 608 11006 11444
intro 11445
mp 516 1280 1280
intro 11447
intro 11448
mp 524 1280 11449
intro 11450
dne 11451
mp 516 1280 11452
mp 522 1280 1280
intro 11454
intro 11455
mp 524 1280 11456
intro 11457
dne 11458
+ 568 17
= 11460 11047
imp 11461 89
all 11462
imp 11463 89
= 10277 17
imp 11465 89
all 11466
+ 575 112
+ 9721 127
= 11468 11469
imp 11470 89
all 11471
imp 11472 89
* 8 9681
+ 11474 112
= 11460 11475
spec 11471 8 1280
* 18 9716
+ 11478 127
= 9374 11479
* 5 9681
+ 11481 112
subst 6233 568 11482 1280 6342
* 17 9716
+ 11484 127
+ 11485 1
= 11486 11479
* 9716 5
= 1 11488
refl 10277
law 11490
subst 11489 10277 17 1280 11491
subst 6931 17 10277 11492 6939
+ 11485 11488
= 11494 1
* 1 4336
+ 4855 112
+ 4337 11497
+ 5 11498
+ 4888 11499
+ 11496 11500
+ 1 11501
= 1 11479
= 11479 1
+ 4337 4855
+ 5 11505
+ 4888 11506
+ 11496 11507
+ 1 11508
+ 11509 112
+ 4358 2992
+ 17 11511
+ 4890 11512
+ 5621 11513
+ 5 11514
+ 11515 127
= 11516 1
+ 11508 112
+ 1 11518
+ 11514 127
+ 5 11520
= 11521 8
= 11520 1
+ 11507 112
+ 11496 11524
+ 11513 127
+ 5621 11526
+ 5621 1
= 11527 11528
= 11526 1
+ 11506 112
+ 4888 11531
+ 11512 127
+ 4890 11533
+ 4890 1
= 11534 11535
= 11533 1
+ 11505 112
+ 5 11538
+ 11511 127
+ 17 11540
= 11541 25
+ 11511 1
+ 2992 1
+ 4358 11544
= 11543 11545
+ 4495 5
+ 11547 1
+ 4495 8
= 11548 11549
all 11550
spec 23 4337 1280
spec 11551 4855 11552
spec 11546 112 11553
refl 11539
law 11555
subst 11542 11538 11498 11554 11556
+ 11512 1
+ 17 11543
= 11558 11559
+ 112 8
= 159 11561
all 11562
spec 23 5 1280
spec 11563 11505 11564
spec 11560 112 11565
subst 11537 11539 11499 11557 11566
refl 11532
law 11568
subst 11536 11531 11499 11567 11569
+ 11513 1
+ 4890 11558
= 11571 11572
+ 5036 5
+ 11574 1
+ 5036 8
= 11575 11576
all 11577
spec 23 4888 1280
spec 11578 11506 11579
spec 11573 112 11580
subst 11530 11532 11500 11570 11581
refl 11525
law 11583
subst 11529 11524 11500 11582 11584
+ 11514 1
+ 5621 11571
= 11586 11587
+ 5628 5
+ 11589 1
+ 5628 8
= 11590 11591
all 11592
spec 23 11496 1280
spec 11593 11507 11594
spec 11588 112 11595
subst 11523 11525 11501 11585 11596
refl 11519
law 11598
subst 11522 11518 11501 11597 11599
+ 11515 1
+ 5 11586
= 11601 11602
spec 23 1 1280
spec 22 11508 11604
spec 11603 112 11605
subst 11517 11519 11502 11600 11606
= 11479 6526
= 11478 1
+ 4336 420
+ 51 11610
* 13 11611
+ 5 17
+ 4328 568
+ 51 11614
* 11613 11615
= 11616 1
+ 11496 4888
+ 1 11618
+ 11619 11506
+ 5621 4890
+ 5 11621
+ 11622 11512
= 11623 1
+ 11618 11506
+ 1 11625
+ 11621 11512
+ 5 11627
= 11628 8
+ 11621 1
+ 5621 11535
= 11630 11631
spec 11593 4888 11594
spec 11632 11506 11633
refl 11626
law 11635
subst 11629 11625 11508 11634 11636
+ 11622 1
+ 5 11630
= 11638 11639
spec 22 11618 11604
spec 11640 11506 11641
subst 11624 11626 11509 11637 11642
* 1 11611
* 5 11611
+ 11644 11645
* 5 11615
* 17 11615
+ 11647 11648
= 11649 1
+ 11619 11645
+ 11622 11648
= 11652 11638
= 11648 1
* 5 51
* 5 11610
+ 11655 11656
* 17 51
* 17 11614
+ 11658 11659
= 11660 1
+ 5 11656
+ 17 11659
= 11663 25
+ 4328 1
* 17 11665
+ 4358 70
= 11666 11667
spec 5569 4336 5570
spec 11668 420 11669
refl 11662
law 11671
subst 11664 11656 11505 11670 11672
+ 1 11659
= 11660 11674
spec 53 5 1280
refl 11657
law 11677
subst 11675 11655 5 11676 11678
subst 11661 11662 11506 11673 11679
* 17 287
+ 11658 70
= 11681 11682
spec 5569 51 5570
spec 11683 11610 11684
subst 11654 11657 11506 11680 11685
refl 11651
law 11687
subst 11653 11645 11506 11686 11688
+ 1 11648
= 11649 11690
= 11647 1
* 1 11610
+ 52 11693
* 5 11614
+ 11655 11695
= 11696 1
+ 1 11693
+ 5 11695
= 11699 8
* 5 11665
+ 5621 59
= 11701 11702
spec 74 1 1280
spec 73 4336 11704
spec 11703 420 11705
refl 11698
law 11707
subst 11700 11693 11618 11706 11708
+ 1 11695
= 11696 11710
spec 53 1 1280
refl 11694
law 11713
subst 11711 52 1 11712 11714
subst 11697 11698 11619 11709 11715
* 5 287
+ 11655 59
= 11717 11718
spec 73 51 11704
spec 11719 11610 11720
subst 11692 11694 11619 11716 11721
refl 11646
law 11723
subst 11691 11644 11619 11722 11724
subst 11650 11651 11620 11689 11725
* 11613 1
+ 59 70
= 11727 11728
spec 80 1 1280
spec 79 5 11730
spec 11729 11611 11731
subst 11617 11646 11620 11726 11732
subst 11617 11620 11509 11643 11733
* 13 9681
* 11613 9716
= 11736 11727
= 9716 1
+ 11610 51
+ 11614 51
= 11740 1
+ 4336 2658
+ 4328 287
+ 51 11665
= 11743 11744
+ 4360 8
+ 4360 1
+ 5 11747
= 11746 11748
all 11749
spec 34 4336 1280
spec 11750 51 11751
spec 11745 420 11752
+ 4336 2688
+ 4328 2553
= 11755 11665
refl 11754
law 11757
subst 11756 2688 2658 2691 11758
+ 11614 1
+ 4328 994
= 11760 11761
+ 4360 5
+ 11763 1
= 11764 11746
all 11765
spec 23 4336 1280
spec 11766 420 11767
spec 11762 51 11768
subst 11741 11754 11742 11759 11769
subst 11741 11742 11611 11753 11770
s 11610
= 1 11740
+ 11610 0
s 11774
+ 11614 0
s 11776
= 11777 193
add0 11610
law 11779
refl 11775
law 11781
subst 11778 11774 11610 11780 11782
addS 11610 0
law 11784
subst 11741 11775 11772 11783 11785
refl 11739
law 11787
subst 11773 11739 11772 11786 11788
= 9716 193
= 9715 1
+ 51 127
* 11792 420
* 2658 568
= 11794 1
+ 420 4336
spec 2689 4336 2690
+ 11144 4336
* 51 568
+ 11799 4328
+ 1 4328
= 11800 11801
spec 56 420 1280
refl 11798
law 11804
subst 11802 11144 420 11803 11805
= 5576 5578
spec 3082 127 3083
spec 11807 420 11808
subst 11795 11798 11796 11806 11809
subst 11795 11796 11610 11797 11810
= 9715 3047
= 619 1
+ 127 51
spec 6031 51 6032
= 1 2688
= 2688 1
+ 127 0
s 11818
= 2695 193
add0 127
law 11821
refl 11819
law 11823
subst 11820 11818 127 11822 11824
addS 127 0
law 11826
subst 11817 11819 617 11825 11827
refl 11814
law 11829
subst 11816 11814 617 11828 11830
subst 11813 11814 11792 11815 11831
refl 9680
law 11833
subst 11812 617 11792 11832 11834
subst 11791 11793 11610 11811 11835
refl 9681
law 11837
subst 11790 9680 11610 11836 11838
subst 11738 11772 11739 11789 11839
subst 11738 11739 11611 11771 11840
refl 11735
law 11842
subst 11737 9681 11611 11841 11843
= 11478 9721
spec 10988 1 10989
refl 11474
law 11847
subst 11845 8 13 11846 11848
subst 11609 11735 11612 11844 11849
subst 11609 11612 11509 11734 11850
refl 11475
law 11852
subst 11608 11474 11509 11851 11853
subst 11504 11510 11502 11607 11854
subst 11503 11475 11502 11855 11853
+ 11499 11619
+ 2992 127
+ 4358 11858
+ 17 11859
+ 11860 11622
= 11861 1
+ 4888 11498
+ 11496 11863
+ 1 11864
+ 5 11865
+ 4890 11859
+ 5621 11867
+ 5 11868
+ 17 11869
= 11870 1
+ 5 11864
+ 1 11872
+ 17 11868
+ 5 11874
= 11875 8
= 11874 1
+ 5 11863
+ 11496 11878
+ 17 11867
+ 5621 11880
= 11881 11528
+ 17 11535
+ 4890 25
= 11883 11884
+ 5 113
= 11561 11886
all 11887
spec 34 5 1280
spec 11888 4888 11889
spec 11885 11498 11890
refl 11879
law 11892
subst 11882 11878 11500 11891 11893
+ 17 11528
+ 5621 25
= 11895 11896
spec 11888 11496 11889
spec 11897 11863 11898
subst 11877 11879 11501 11894 11899
refl 11873
law 11901
subst 11876 11872 11501 11900 11902
spec 11888 1 11889
spec 32 11864 11904
subst 11871 11873 11502 11903 11905
+ 11498 11619
+ 5 11907
+ 11859 11622
+ 17 11909
= 11910 25
= 11909 1
+ 4888 11497
+ 11496 11913
+ 1 11914
+ 4337 11915
+ 4890 11858
+ 5621 11917
+ 5 11918
+ 4358 11919
= 11920 1
+ 4337 11914
+ 1 11922
+ 4358 11918
+ 5 11924
= 11925 8
= 11924 1
+ 4337 11913
+ 11496 11928
+ 4358 11917
+ 5621 11930
= 11931 11528
+ 4358 11535
+ 4358 1
+ 4890 11934
= 11933 11935
+ 4495 1
+ 5 11937
= 11549 11938
all 11939
spec 34 4337 1280
spec 11940 4888 11941
spec 11936 11497 11942
refl 11929
law 11944
subst 11932 11928 11863 11943 11945
+ 4358 11528
+ 5621 11934
= 11947 11948
spec 11940 11496 11941
spec 11949 11913 11950
subst 11927 11929 11864 11946 11951
refl 11923
law 11953
subst 11926 11922 11864 11952 11954
+ 4358 8
+ 5 11934
= 11956 11957
spec 11940 1 11941
spec 11958 11914 11959
subst 11921 11923 11865 11955 11960
+ 11497 11619
+ 4337 11962
+ 11858 11622
+ 4358 11964
= 11965 11934
= 11964 1
+ 4888 112
+ 11496 11968
+ 1 11969
+ 4855 11970
+ 4890 127
+ 5621 11972
+ 5 11973
+ 2992 11974
= 11975 1
+ 4855 11969
+ 1 11977
+ 2992 11973
+ 5 11979
= 11980 8
= 11979 1
+ 4855 11968
+ 11496 11983
+ 2992 11972
+ 5621 11985
= 11986 11528
+ 2992 11535
+ 4890 11544
= 11988 11989
+ 3112 8
+ 5 3128
= 11991 11992
all 11993
spec 34 4855 1280
spec 11994 4888 11995
spec 11990 112 11996
refl 11984
law 11998
subst 11987 11983 11913 11997 11999
+ 2992 11528
+ 5621 11544
= 12001 12002
spec 11994 11496 11995
spec 12003 11968 12004
subst 11982 11984 11914 12000 12005
refl 11978
law 12007
subst 11981 11977 11914 12006 12008
+ 2992 8
+ 5 11544
= 12010 12011
spec 11994 1 11995
spec 12012 11969 12013
subst 11976 11978 11915 12009 12014
+ 112 11619
+ 4855 12016
+ 127 11622
+ 2992 12018
= 12019 11544
= 12018 1
+ 112 11618
+ 1 12022
+ 127 11621
+ 5 12024
= 12025 8
= 12024 1
+ 112 4888
+ 11496 12028
+ 127 4890
+ 5621 12030
= 12031 11528
= 128 6526
spec 15 112 1280
spec 12033 4888 12034
refl 12029
law 12036
subst 12032 12028 11968 12035 12037
+ 127 11528
+ 5621 128
= 12039 12040
+ 420 8
+ 5 6029
= 12042 12043
all 12044
spec 34 112 1280
spec 12045 11496 12046
spec 12041 4888 12047
subst 12027 12029 11969 12038 12048
refl 12023
law 12050
subst 12026 12022 11969 12049 12051
+ 5 128
= 3156 12053
spec 12045 1 12046
spec 12054 11618 12055
subst 12021 12023 11970 12052 12056
refl 12017
law 12058
subst 12020 12016 11970 12057 12059
+ 11858 1
+ 2992 128
= 12061 12062
+ 3112 5
+ 12064 1
= 12065 11991
all 12066
spec 23 4855 1280
spec 12067 112 12068
spec 12063 11619 12069
subst 11967 12017 11971 12060 12070
subst 11967 11971 11915 12015 12071
refl 11963
law 12073
subst 11966 11962 11915 12072 12074
+ 11859 1
+ 4358 12061
= 12076 12077
spec 11551 11497 11552
spec 12078 11619 12079
subst 11912 11963 11916 12075 12080
subst 11912 11916 11865 11961 12081
refl 11908
law 12083
subst 11911 11907 11865 12082 12084
+ 11860 1
+ 17 12076
= 12086 12087
spec 11563 11498 11564
spec 12088 11619 12089
subst 11862 11908 11866 12085 12090
subst 11862 11866 11502 11906 12091
+ 11499 10277
+ 11860 11488
= 12094 12086
= 11488 1
* 11611 1
* 11615 5
= 12098 1
* 11610 1
+ 55 12100
* 11614 5
+ 218 12102
= 12103 1
+ 1 12100
+ 5 12102
= 12106 8
= 12102 1
* 4336 1
+ 12109 4897
* 4328 5
+ 12111 4899
= 12112 1
+ 11496 4897
+ 5621 4899
= 12115 11528
refl 12114
law 12117
subst 12116 4897 4888 4903 12118
= 12112 5585
= 12111 1
* 127 4888
* 420 4890
= 12123 1
* 4939 420
* 4855 1
* 5 4897
= 12126 12127
spec 85 127 4894
spec 12128 420 12129
* 4838 420
* 4819 568
= 12132 3047
= 4897 4888
spec 66 127 1280
spec 12134 1 12135
refl 12131
law 12137
subst 12133 4838 4939 12136 12138
= 1 12132
spec 5287 1 5288
spec 4822 420 12141
subst 12140 12131 12122 12142 12138
subst 12124 12131 12125 12139 12143
subst 12124 12125 11496 12130 12144
* 127 4897
* 420 4899
= 12147 4897
refl 12146
law 12149
subst 12148 4897 4888 4903 12150
spec 5795 1 5796
subst 12121 12146 12122 12151 12152
subst 12121 12122 11496 12145 12153
refl 12110
law 12155
subst 12120 12109 11496 12154 12156
subst 12113 12114 11618 12119 12157
* 11614 1
+ 5793 3046
= 12159 12160
* 11763 1
+ 5819 59
= 12162 12163
all 12164
spec 80 4336 1280
spec 12165 420 12166
spec 12161 1 12167
subst 12108 12110 11618 12158 12168
refl 12105
law 12170
subst 12107 12100 11618 12169 12171
+ 1 12102
= 12103 12173
refl 12101
law 12175
subst 12174 55 1 5587 12176
subst 12104 12105 11619 12172 12177
* 11615 1
+ 55 12159
= 12179 12180
spec 3082 11610 3083
spec 12181 1 12182
subst 12099 12101 11619 12178 12183
= 11488 64
subst 12185 9681 11611 11841 11491
subst 12096 12097 11619 12184 12186
refl 12093
law 12188
subst 12095 10277 11619 12187 12189
+ 1 11488
= 11494 12191
= 11485 1
= 11485 6526
= 11484 1
= 11484 70
refl 11481
law 12197
subst 12196 9681 11611 11841 12198
subst 12195 11645 11506 11686 12199
refl 11482
law 12201
subst 12194 11481 11506 12200 12202
subst 12193 11531 11499 11567 12203
+ 11482 10277
refl 12205
law 12206
subst 12192 11482 11499 12204 12207
subst 11495 12093 11857 12190 12208
subst 11495 11857 11502 12092 12209
subst 11495 11502 11475 11856 12210
subst 11487 10277 17 11493 12211
subst 11480 11482 568 11483 12212
mp 11476 11477 12213
intro 12214
mp 11473 1280 12215
intro 12216
gen 12217
mp 11467 1280 12218
intro 12219
dne 12220
mp 11464 1280 12221
intro 12222
gen 12223
mp 521 11459 12224
intro 12225
dne 12226
mp 535 11453 12227
intro 12228
intro 12229
intro 12230
gen 12231
gen 12232
gen 12233
gen 12234
gen 12235
mp 545 11446 12236
intro 12237
+ 6226 17
* 722 12239
+ 112 12240
= 12241 1
* 1 5098
* 112 112
* 17 12244
* 1 12245
+ 17 5098
+ 5 12247
+ 12246 12248
+ 12243 12249
+ 4324 12250
+ 64 12251
* 5 12239
+ 12253 112
* 12254 617
+ 12255 17
= 1 12256
= 12256 1
+ 12246 12247
+ 12243 12259
+ 4324 12260
+ 64 12261
+ 12262 5
* 112 127
* 5 12264
* 127 127
* 112 12266
* 5 12267
+ 112 12264
+ 12268 12269
+ 12265 12270
+ 4371 12271
+ 5035 12272
+ 12273 17
= 12274 1
+ 12261 5
+ 64 12276
+ 12272 17
+ 5035 12278
= 12279 5122
= 12278 1
+ 12260 5
+ 4324 12282
+ 12271 17
+ 4371 12284
= 12285 4400
= 12284 1
+ 12259 5
+ 12243 12288
+ 12270 17
+ 12265 12290
+ 12265 1
= 12291 12292
= 12290 1
+ 12247 5
+ 12246 12295
+ 12269 17
+ 12268 12297
+ 12268 1
= 12298 12299
= 12297 1
+ 5 5098
+ 17 12302
+ 112 25
+ 17 113
= 12304 12305
all 12054
spec 34 17 1280
spec 12307 5 12308
spec 12306 5098 12309
+ 17 5099
+ 12264 17
+ 112 12312
= 12313 113
+ 12264 1
+ 1 12264
= 12315 12316
spec 15 5098 1280
spec 12317 5 12318
refl 12311
law 12320
subst 12314 5099 12302 12319 12321
+ 12269 1
+ 112 12315
= 12323 12324
spec 3158 5098 3159
spec 12325 5 12326
subst 12301 12311 12303 12322 12327
subst 12301 12303 12248 12310 12328
refl 12296
law 12330
subst 12300 12295 12248 12329 12331
+ 12270 1
+ 12268 12323
= 12333 12334
* 420 420
* 127 12336
* 17 12337
+ 12338 5
+ 12339 1
+ 12338 8
= 12340 12341
all 12342
spec 23 12246 1280
spec 12343 12247 12344
spec 12335 5 12345
subst 12294 12296 12249 12332 12346
refl 12289
law 12348
subst 12293 12288 12249 12347 12349
+ 12271 1
+ 12265 12333
= 12351 12352
* 17 4336
+ 12354 5
+ 12355 1
+ 12354 8
= 12356 12357
all 12358
spec 23 12243 1280
spec 12359 12259 12360
spec 12353 5 12361
subst 12287 12289 12250 12350 12362
refl 12283
law 12364
subst 12286 12282 12250 12363 12365
+ 12272 1
+ 4371 12351
= 12367 12368
spec 4776 12260 4777
spec 12369 5 12370
subst 12281 12283 12251 12366 12371
refl 12277
law 12373
subst 12280 12276 12251 12372 12374
+ 12273 1
+ 5035 12367
= 12376 12377
spec 6051 12261 6052
spec 12378 5 12379
subst 12275 12277 12252 12375 12380
= 12256 42
= 12255 1
+ 12243 17
+ 64 12384
+ 51 112
* 12385 12386
+ 12265 112
+ 5035 12388
* 12389 11792
= 12390 1
+ 64 4324
+ 12392 12260
+ 5035 4371
+ 12394 1
+ 5035 4400
= 12395 12396
spec 6051 4324 6052
spec 12397 12260 12398
* 64 12386
* 12384 12386
+ 12400 12401
* 5035 11792
* 12388 11792
+ 12403 12404
= 12405 1
+ 12392 12401
+ 12394 12404
= 12408 12395
= 12404 1
+ 12243 12246
+ 12411 12247
+ 12265 12268
+ 12413 1
+ 12265 12299
= 12414 12415
spec 12359 12246 12360
spec 12416 12247 12417
* 12243 12386
* 17 12386
+ 12419 12420
* 12265 11792
* 112 11792
+ 12422 12423
= 12424 1
+ 12411 12420
+ 12413 12423
= 12427 12414
= 12423 1
+ 11658 5098
* 112 51
+ 12431 12264
= 12432 12316
spec 53 17 1280
refl 12430
law 12435
subst 12433 11658 17 12434 12436
* 112 287
+ 12431 309
= 12438 12439
* 127 8
* 127 5
+ 12442 4838
= 12441 12443
all 12444
spec 74 17 1280
spec 12445 51 12446
spec 12440 112 12447
subst 12429 12430 12247 12437 12448
refl 12426
law 12450
subst 12428 12420 12247 12449 12451
+ 1 12423
= 12424 12453
= 12422 1
* 12243 51
* 12243 112
+ 12456 12457
* 12265 51
* 12265 127
+ 12459 12460
= 12461 1
+ 12243 12457
+ 12265 12460
= 12464 12292
= 12460 1
* 5098 112
* 1 12467
* 12264 127
* 5 12469
= 12470 59
* 12264 1
* 112 4838
= 12472 12473
* 12442 1
* 127 59
= 12475 12476
all 12477
spec 86 17 1280
spec 12478 112 12479
spec 12474 112 12480
refl 12468
law 12482
subst 12471 12467 12245 12481 12483
* 12265 1
* 5 12472
= 12485 12486
spec 85 5098 4894
spec 12487 112 12488
subst 12466 12468 12246 12484 12489
refl 12463
law 12491
subst 12465 12457 12246 12490 12492
+ 1 12460
= 12461 12494
spec 53 12243 1280
refl 12458
law 12497
subst 12495 12456 12243 12496 12498
subst 12462 12463 12411 12493 12499
* 12265 287
+ 12459 12485
= 12501 12502
* 12354 8
* 12354 5
* 12354 1
+ 12505 12506
= 12504 12507
all 12508
spec 74 12243 1280
spec 12509 51 12510
spec 12503 112 12511
subst 12455 12458 12411 12500 12512
refl 12421
law 12514
subst 12454 12419 12411 12513 12515
subst 12425 12426 12412 12452 12516
* 12388 1
+ 12485 309
= 12518 12519
* 12355 1
+ 12506 59
= 12521 12522
all 12523
spec 80 12243 1280
spec 12524 17 12525
spec 12520 12386 12526
subst 12410 12421 12412 12517 12527
subst 12410 12412 12260 12418 12528
refl 12407
law 12530
subst 12409 12401 12260 12529 12531
+ 1 12404
= 12405 12533
= 12403 1
* 64 51
+ 12536 5041
* 5035 51
+ 12538 5044
= 12539 1
+ 64 5041
+ 5035 5044
= 12542 5122
refl 12541
law 12544
subst 12543 5041 4324 5090 12545
+ 1 5044
= 12539 12547
spec 53 64 1280
refl 12537
law 12550
subst 12548 12536 64 12549 12551
subst 12540 12541 12392 12546 12552
* 5035 287
+ 12538 5086
= 12554 12555
spec 6010 51 6011
spec 12556 112 12557
subst 12535 12537 12392 12553 12558
refl 12402
law 12560
subst 12534 12400 12392 12559 12561
subst 12406 12407 12393 12532 12562
* 12389 1
+ 5086 12518
= 12564 12565
spec 5104 12384 5105
spec 12566 12386 12567
subst 12391 12402 12393 12563 12568
subst 12391 12393 12262 12399 12569
* 12385 354
* 12389 617
= 12572 12564
= 617 1
+ 112 51
spec 12033 51 12034
= 1 11814
= 11814 1
+ 112 0
s 12579
= 11819 193
add0 112
law 12582
refl 12580
law 12584
subst 12581 12579 112 12583 12585
addS 112 0
law 12587
subst 12578 12580 354 12586 12588
refl 12575
law 12590
subst 12577 12575 354 12589 12591
subst 12574 12575 12386 12576 12592
refl 12571
law 12594
subst 12573 354 12386 12593 12595
* 1 617
= 12255 12597
= 12254 1
+ 64 12243
+ 12600 17
+ 5035 12265
+ 12602 1
+ 5035 12292
= 12603 12604
spec 6051 12243 6052
spec 12605 17 12606
= 12254 9374
= 12253 1
* 1 12302
* 5 25
+ 5035 59
= 12611 12612
spec 73 5 11704
spec 12613 5098 12614
= 12253 59
= 12239 1
= 12239 42
= 4838 4939
spec 66 112 1280
spec 12619 17 12620
refl 501
law 12622
subst 12618 404 5098 12621 12623
subst 12617 5099 12302 12319 12624
refl 504
law 12626
subst 12616 501 12302 12625 12627
subst 12609 12610 12600 12615 12628
refl 505
law 12630
subst 12608 504 12600 12629 12631
subst 12599 12601 12385 12607 12632
refl 506
law 12634
subst 12598 505 12385 12633 12635
subst 12383 12571 12387 12596 12636
subst 12383 12387 12262 12570 12637
refl 507
law 12639
subst 12382 506 12262 12638 12640
subst 12258 12263 12252 12381 12641
subst 12257 507 12252 12642 12640
+ 12246 12302
+ 12243 12644
+ 4324 12645
+ 64 12646
+ 17 12647
+ 17 12264
+ 12268 12649
+ 12265 12650
+ 4371 12651
+ 5035 12652
+ 112 12653
= 12654 1
+ 17 12646
+ 64 12656
+ 112 12652
+ 5035 12658
= 12659 5122
= 12658 1
+ 17 12645
+ 4324 12662
+ 112 12651
+ 4371 12664
= 12665 4400
= 12664 1
+ 17 12644
+ 12243 12668
+ 112 12650
+ 12265 12670
= 12671 12292
= 12670 1
+ 12246 12303
+ 112 12649
+ 12268 12675
= 12676 12299
refl 12674
law 12678
subst 12677 12303 12248 12310 12679
+ 112 12299
+ 12268 113
= 12681 12682
spec 12307 12246 12308
spec 12683 12302 12684
subst 12673 12674 12249 12680 12685
refl 12669
law 12687
subst 12672 12668 12249 12686 12688
+ 112 12292
+ 12265 113
= 12690 12691
spec 12307 12243 12308
spec 12692 12644 12693
subst 12667 12669 12250 12689 12694
refl 12663
law 12696
subst 12666 12662 12250 12695 12697
+ 112 4400
+ 4371 113
= 12699 12700
spec 12307 4324 12308
spec 12701 12645 12702
subst 12661 12663 12251 12698 12703
refl 12657
law 12705
subst 12660 12656 12251 12704 12706
+ 112 5122
+ 5035 113
= 12708 12709
spec 12307 64 12308
spec 12710 12646 12711
subst 12655 12657 12252 12707 12712
= 12241 113
= 12240 1
+ 1 3102
+ 51 12716
* 12717 12302
+ 5 4334
+ 51 12719
* 12720 12649
= 12721 1
+ 4324 12411
+ 64 12723
+ 12302 12724
+ 4371 12413
+ 5035 12726
+ 12649 12727
= 12728 1
+ 12246 5098
+ 12243 12730
+ 4324 12731
+ 64 12732
+ 5 12733
+ 12268 12264
+ 12265 12735
+ 4371 12736
+ 5035 12737
+ 17 12738
= 12739 1
+ 5 12732
+ 64 12741
+ 17 12737
+ 5035 12743
= 12744 5122
= 12743 1
+ 5 12731
+ 4324 12747
+ 17 12736
+ 4371 12749
= 12750 4400
= 12749 1
+ 5 12730
+ 12243 12753
+ 17 12735
+ 12265 12755
= 12756 12292
+ 17 12299
+ 12268 25
= 12758 12759
spec 11888 12246 11889
spec 12760 5098 12761
refl 12754
law 12763
subst 12757 12753 12644 12762 12764
+ 17 12292
+ 12265 25
= 12766 12767
spec 11888 12243 11889
spec 12768 12730 12769
subst 12752 12754 12645 12765 12770
refl 12748
law 12772
subst 12751 12747 12645 12771 12773
+ 17 4400
+ 4371 25
= 12775 12776
spec 11888 4324 11889
spec 12777 12731 12778
subst 12746 12748 12646 12774 12779
refl 12742
law 12781
subst 12745 12741 12646 12780 12782
+ 17 5122
+ 5035 25
= 12784 12785
spec 11888 64 11889
spec 12786 12732 12787
subst 12740 12742 12647 12783 12788
+ 5098 12724
+ 5 12790
+ 12264 12727
+ 17 12792
= 12793 25
= 12792 1
+ 5098 12723
+ 64 12796
+ 12264 12726
+ 5035 12798
= 12799 5122
= 12798 1
+ 5098 12411
+ 4324 12802
+ 12264 12413
+ 4371 12804
= 12805 4400
= 12804 1
+ 5098 12246
+ 12243 12808
+ 12264 12268
+ 12265 12810
= 12811 12292
spec 12317 12246 12318
refl 12809
law 12814
subst 12812 12808 12730 12813 12815
+ 12264 12292
+ 12265 12315
= 12817 12818
+ 4336 8
+ 4336 1
+ 5 12821
= 12820 12822
all 12823
spec 34 5098 1280
spec 12824 12243 12825
spec 12819 12246 12826
subst 12807 12809 12731 12816 12827
refl 12803
law 12829
subst 12806 12802 12731 12828 12830
+ 12264 4400
+ 4371 12315
= 12832 12833
spec 12824 4324 12825
spec 12834 12411 12835
subst 12801 12803 12732 12831 12836
refl 12797
law 12838
subst 12800 12796 12732 12837 12839
+ 12264 5122
+ 5035 12315
= 12841 12842
spec 12824 64 12825
spec 12843 12723 12844
subst 12795 12797 12733 12840 12845
refl 12791
law 12847
subst 12794 12790 12733 12846 12848
+ 12649 1
+ 17 12315
= 12850 12851
spec 11563 5098 11564
spec 12852 12724 12853
subst 12729 12791 12734 12849 12854
subst 12729 12734 12647 12789 12855
* 51 12302
* 12716 12302
+ 12857 12858
* 51 12649
* 12719 12649
+ 12860 12861
= 12862 1
+ 12302 12858
+ 12649 12861
= 12865 12850
= 12861 1
+ 4324 12246
+ 12600 12868
+ 4371 12268
+ 12602 12870
= 12871 1
+ 12243 12868
+ 64 12873
+ 12265 12870
+ 5035 12875
= 12876 5122
+ 12265 4400
+ 4371 12292
= 12878 12879
+ 12354 1
+ 5 12881
= 12357 12882
all 12883
spec 34 12243 1280
spec 12884 4324 12885
spec 12880 12246 12886
refl 12874
law 12888
subst 12877 12873 12723 12887 12889
spec 12605 12868 12606
subst 12872 12874 12724 12890 12891
* 3102 12302
+ 12610 12893
* 5 12649
* 4334 12649
+ 12895 12896
= 12897 1
+ 12600 12893
+ 12602 12896
= 12900 12603
= 12896 1
* 3102 5
* 3102 5098
+ 12903 12904
* 4334 17
* 4334 12264
+ 12906 12907
= 12908 1
+ 4324 12904
+ 4371 12907
= 12911 4400
= 12907 1
* 112 5098
* 1 12914
* 127 12264
* 5 12916
= 12917 59
= 12916 1
* 404 112
* 6226 127
= 12921 4939
refl 12920
law 12923
subst 12922 404 5098 12621 12924
= 1 12921
* 6226 1
* 127 309
= 12927 12928
spec 4823 17 4824
spec 12929 112 12930
subst 12926 12920 12914 12931 12924
subst 12919 12920 12467 12925 12932
subst 12919 12467 12245 12481 12933
refl 12915
law 12935
subst 12918 12914 12245 12934 12936
* 4334 1
* 5 4838
= 12938 12939
spec 85 112 4894
spec 12940 5098 12941
subst 12913 12915 12246 12937 12942
refl 12910
law 12944
subst 12912 12904 12246 12943 12945
+ 1 12907
= 12908 12947
= 12906 1
* 1 148
* 5 146
= 12951 59
spec 12619 5 12620
refl 12950
law 12954
subst 12952 148 4323 12953 12955
spec 12940 5 12941
subst 12949 12950 4324 12956 12957
refl 12905
law 12959
subst 12948 12903 4324 12958 12960
subst 12909 12910 12868 12946 12961
* 4334 25
+ 12906 12938
= 12963 12964
* 2991 8
* 2991 5
* 2991 1
+ 12967 12968
= 12966 12969
all 12970
spec 74 3102 1280
spec 12971 5 12972
spec 12965 5098 12973
subst 12902 12905 12868 12962 12974
refl 12899
law 12976
subst 12901 12893 12868 12975 12977
+ 1 12896
= 12897 12979
refl 12894
law 12981
subst 12980 12610 12600 12615 12982
subst 12898 12899 12869 12978 12983
* 12719 1
+ 59 12938
= 12985 12986
spec 79 3102 11730
spec 12987 12302 12988
subst 12867 12894 12869 12984 12989
subst 12867 12869 12724 12892 12990
refl 12864
law 12992
subst 12866 12858 12724 12991 12993
+ 1 12861
= 12862 12995
= 12860 1
* 51 5098
+ 218 12998
* 51 12264
+ 3004 13000
= 13001 1
+ 5 12998
+ 17 13000
= 13004 25
spec 56 5098 1280
refl 13003
law 13007
subst 13005 12998 5098 13006 13008
+ 1 13000
= 13001 13010
refl 12999
law 13012
subst 13011 218 5 5193 13013
subst 13002 13003 12302 13009 13014
* 51 25
+ 3004 55
= 13016 13017
spec 5016 5 5017
spec 13018 5098 13019
subst 12997 12999 12302 13015 13020
refl 12859
law 13022
subst 12996 12857 12302 13021 13023
subst 12863 12864 12725 12994 13024
* 12720 1
+ 55 12985
= 13026 13027
spec 3082 12716 3083
spec 13028 12302 13029
subst 12722 12859 12725 13025 13030
subst 12722 12725 12647 12856 13031
* 12717 501
* 12720 12239
= 13034 13026
refl 13033
law 13036
subst 13035 501 12302 12625 13037
* 1 12239
= 12240 13039
= 722 1
+ 12716 51
+ 12719 51
= 13043 1
+ 51 3102
+ 1 13045
+ 5 287
= 13047 2585
spec 34 1 1280
spec 33 51 13049
spec 13048 3102 13050
+ 3102 51
+ 1 13052
+ 4334 51
+ 5 13054
= 13055 8
+ 4334 1
+ 1 4334
= 13057 13058
spec 15 3102 1280
spec 13059 51 13060
refl 13053
law 13062
subst 13056 13052 13045 13061 13063
+ 12719 1
+ 5 13057
= 13065 13066
spec 22 3102 11604
spec 13067 51 13068
subst 13044 13053 13046 13064 13069
subst 13044 13046 12717 13051 13070
s 12716
= 1 13043
+ 12716 0
s 13074
+ 12719 0
s 13076
= 13077 193
add0 12716
law 13079
refl 13075
law 13081
subst 13078 13074 12716 13080 13082
addS 12716 0
law 13084
subst 13044 13075 13072 13083 13085
refl 13042
law 13087
subst 13073 13042 13072 13086 13088
= 722 193
= 624 1
* 12386 1
* 11792 5
= 13093 1
+ 55 309
+ 218 12442
= 13096 1
+ 1 309
+ 5 12442
= 13099 8
spec 12619 1 12620
refl 13098
law 13102
subst 13100 309 3102 13101 13103
+ 1 12442
= 13096 13105
refl 13095
law 13107
subst 13106 55 1 5587 13108
subst 13097 13098 12716 13104 13109
* 11792 1
+ 55 4838
= 13111 13112
spec 3082 112 3083
spec 13113 1 13114
subst 13094 13095 12716 13110 13115
= 624 64
refl 359
law 13118
subst 13117 354 12386 12593 13119
subst 13091 13092 12716 13116 13120
refl 500
law 13122
subst 13090 359 12716 13121 13123
subst 13041 13072 13042 13089 13124
subst 13041 13042 12717 13071 13125
refl 502
law 13127
subst 13040 500 12717 13126 13128
subst 12715 13033 12718 13038 13129
subst 12715 12718 12647 13032 13130
refl 503
law 13132
subst 12714 502 12647 13131 13133
subst 12242 12648 12252 12713 13134
subst 12242 12252 507 12643 13135
gen 13136
gen 13137
gen 13138
gen 13139
mp 512 12238 13140
intro 13141
imp 479 11019
all 13143
imp 13144 89
all 13145
imp 13146 89
imp 204 13147
all 13148
spec 13148 1 1280
spec 92 1 1280
mp 92 13150 13151
intro 13152
imp 358 11019
all 13154
imp 13155 89
all 13156
imp 13157 89
imp 435 13158
imp 13148 13159
all 13160
= 7 0
imp 13162 89
all 13163
imp 13164 89
imp 13165 490
all 13166
imp 13167 89
all 13168
imp 13169 89
imp 97 13170
ind 13148
* 6 112
s 13173
* 13174 1
* 238 0
s 13176
= 13175 13177
imp 13178 89
all 13179
imp 13180 89
imp 13165 13181
all 13182
spec 13168 0 1280
spec 181 1 1280
imp 97 186
imp 236 13186
= 721 17
imp 13188 89
all 13189
imp 13190 89
imp 108 7250
imp 13191 13192
all 13193
spec 125 193 1280
spec 13194 0 13195
spec 13187 1 13196
mp 13165 13197 1280
spec 97 1 1280
mp 97 13198 13199
mp 180 13185 13200
intro 13201
dne 13202
intro 13203
gen 13204
mp 13183 13184 13205
intro 13206
intro 13207
mp 13171 13172 13208
spec 10236 5 10237
mp 102 13210 10239
mp 435 13211 1280
mp 204 1280 13212
= 7 617
imp 13214 89
all 13215
imp 13216 89
* 9716 17
s 13218
= 11029 13219
imp 13220 89
all 13221
imp 13222 89
imp 13217 13223
all 13224
imp 13225 89
all 13226
imp 13227 89
* 440 5
= 13229 11241
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
all 13234
= 113 112
imp 13236 89
all 13237
imp 13238 89
* 570 5
= 13240 11252
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
imp 11010 13247
imp 11180 13248
imp 9714 13249
imp 9707 13250
imp 9258 9764
imp 300 13252
all 13253
* 741 5
s 11277
= 13255 13256
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
all 13261
imp 13262 89
imp 435 13263
imp 9845 13264
imp 13254 13265
imp 9760 13266
all 13267
= 287 575
imp 13269 89
all 13270
imp 13271 89
= 59 746
imp 13273 89
all 13274
imp 13275 89
imp 419 13276
imp 300 13277
all 13278
* 774 5
* 8957 1
s 13281
= 13280 13282
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 435 13289
imp 431 13290
imp 13279 13291
imp 13272 13292
all 13293
all 13294
spec 456 112 1280
spec 13295 17 13296
spec 13268 17 13297
spec 13251 5 13298
mp 415 13299 1280
mp 427 13300 1280
spec 92 17 1280
mp 13239 13301 13302
mp 796 13303 1280
= 7 619
imp 13305 89
all 13306
imp 13307 89
* 11382 17
s 13309
= 11414 13310
imp 13311 89
all 13312
imp 13313 89
imp 13308 13314
all 13315
imp 13316 89
all 13317
imp 13318 89
= 7 829
imp 13320 89
all 13321
imp 13322 89
* 9989 1
* 10020 17
s 13325
= 13324 13326
imp 13327 89
all 13328
imp 13329 89
imp 13323 13330
all 13331
imp 13332 89
all 13333
imp 13334 89
* 127 13310
+ 13336 17
* 11382 13337
s 13338
= 11414 13339
imp 13340 89
all 13341
imp 13342 89
imp 13308 13343
all 13344
* 17 11241
+ 13346 1
spec 13333 13347 1280
* 774 1
= 13349 5
imp 13350 89
all 13351
imp 13352 89
s 11488
* 11078 13354
* 112 13354
+ 13356 5
* 9716 13357
s 13358
= 1 13339
* 11382 1
s 13361
* 127 13362
+ 13363 1
* 11382 13364
s 13365
* 11384 13362
= 13366 13367
* 10020 1
s 13369
* 5 13370
+ 13371 1
* 10020 13372
s 13373
* 10020 5
s 13375
* 13376 13370
= 13374 13377
all 13378
spec 467 9716 1280
spec 13379 112 13380
spec 13368 5 13381
refl 13359
law 13383
subst 13360 13359 13355 13382 13384
= 1 127
imp 13386 89
* 11384 13310
= 11414 13388
imp 13389 89
all 13390
imp 13391 89
* 10020 420
s 13393
= 13349 13394
imp 13395 89
all 13396
imp 13397 89
* 13394 5
= 13349 13399
imp 13400 89
all 13401
imp 13402 89
imp 13398 13403
= 11334 17
imp 13405 89
all 13406
imp 13407 89
= 11334 69
imp 13409 89
all 13410
imp 13411 89
imp 13408 13412
all 13413
* 193 568
s 13415
spec 320 13416 1280
spec 13414 11078 13417
spec 13404 13354 13418
= 7 420
imp 13420 89
all 13421
imp 13422 89
= 13324 13394
imp 13424 89
all 13425
imp 13426 89
imp 11411 13427
spec 13428 1 1280
spec 209 127 10962
spec 323 1 1280
spec 322 127 13431
mp 13308 13432 1280
mp 9108 13430 13433
mp 13387 13434 1280
mp 13423 13429 13435
mp 11418 13419 13436
mp 13392 1280 13437
intro 13438
* 10020 112
s 13440
* 13394 13441
= 13324 13442
imp 13443 89
all 13444
imp 13445 89
subst 6754 1 127 1280 6758
* 829 746
s 13448
* 13449 1
= 13450 5
imp 13451 89
all 13452
imp 13453 89
* 13354 11078
= 1 13388
* 11384 1
* 1 11384
= 13457 13458
spec 66 11078 1280
spec 13459 13354 13460
refl 13355
law 13462
subst 13456 13355 13455 13461 13463
* 8927 1
= 13465 13310
imp 13466 89
all 13467
imp 13468 89
= 13450 13441
imp 13470 89
all 13471
imp 13472 89
* 13441 5
= 13450 13474
imp 13475 89
all 13476
imp 13477 89
imp 13473 13478
* 986 779
s 13480
* 13481 1
= 13482 17
imp 13483 89
all 13484
imp 13485 89
= 13482 69
imp 13487 89
all 13488
imp 13489 89
imp 13486 13490
all 13491
spec 320 8898 1280
spec 13492 13354 13493
spec 13479 11078 13494
* 8898 17
= 13496 13354
spec 13467 17 1280
mp 13497 13498 1280
intro 13499
mp 13469 13495 13500
subst 13454 13455 13355 13464 13501
subst 13446 127 1 13447 13502
mp 13392 1280 13503
intro 13504
mp 13387 13439 13505
intro 13506
dne 13507
subst 13353 13355 13359 13385 13508
intro 13509
gen 13510
mp 13345 13348 13511
intro 13512
mp 13335 1280 13513
intro 13514
gen 13515
mp 13232 1280 13516
intro 13517
dne 13518
mp 13319 1280 13519
intro 13520
gen 13521
mp 13235 13304 13522
intro 13523
dne 13524
mp 13228 1280 13525
intro 13526
gen 13527
mp 13146 13213 13528
intro 13529
dne 13530
intro 13531
intro 13532
gen 13533
mp 13161 13209 13534
mp 13149 13153 13535
intro 13536
intro 13537
gen 13538
gen 13539
mp 499 13142 13540
intro 13541
s 148
* 17 13543
+ 13544 5
* 112 13545
s 13546
= 13547 1
* 17 17
* 5 13549
* 1 13550
+ 5133 5035
+ 13551 13552
+ 51 13553
s 404
* 13555 13543
= 1 13556
= 13556 1
+ 51 5035
+ 51 5133
* 13559 13560
+ 51 5098
+ 51 4323
* 13562 13563
= 13564 1
+ 13551 5035
+ 13560 13566
* 5 12245
+ 13568 5098
+ 13563 13569
= 13570 1
+ 5133 13566
+ 51 13572
+ 4323 13569
+ 51 13574
= 13575 287
+ 13568 1
+ 4323 13577
+ 4323 1
+ 13568 13579
= 13578 13580
+ 4370 8
+ 4370 1
+ 5 13583
= 13582 13584
all 13585
spec 34 5133 1280
spec 13586 13551 13587
spec 13581 5035 13588
refl 13573
law 13590
subst 13576 13572 13553 13589 13591
+ 13563 1
+ 51 13579
= 13593 13594
spec 2587 5133 2588
spec 13595 13566 13596
subst 13571 13573 13554 13592 13597
* 51 13560
* 5035 13560
+ 13599 13600
* 51 13563
* 5098 13563
+ 13602 13603
= 13604 1
+ 13560 13600
+ 13563 13603
= 13607 13593
= 13603 1
+ 5035 13551
+ 5098 1
+ 1 5098
= 13611 13612
spec 15 5035 1280
spec 13613 13551 13614
* 5035 5133
+ 12538 13616
* 5098 51
* 5098 4323
+ 13618 13619
= 13620 1
+ 5035 13616
+ 5098 13619
= 13623 13611
= 13619 1
* 1 13549
* 5 13626
* 5 12244
* 17 13628
= 13629 1
* 64 13549
spec 5088 13549 5089
* 59 13549
* 69 12244
* 1 12244
= 13634 13635
refl 13633
law 13637
subst 13636 59 64 5136 13638
= 1 13634
spec 84 13549 5141
subst 13640 13633 13627 13641 13638
subst 13630 13633 13631 13639 13642
subst 13630 13631 13551 13632 13643
* 17 5133
* 5 13645
* 112 4323
* 17 13647
= 13648 70
= 13647 1
* 5133 17
* 4323 1
* 5 309
= 13652 13653
spec 85 17 4894
spec 13654 17 13655
* 70 17
* 148 112
= 13658 3102
= 309 3102
spec 66 17 1280
spec 13660 1 13661
refl 13657
law 13663
subst 13659 70 5133 13662 13664
= 1 13658
spec 12478 1 12479
spec 4862 17 13667
subst 13666 13657 13645 13668 13664
subst 13650 13657 13651 13665 13669
subst 13650 13651 13626 13656 13670
refl 13646
law 13672
subst 13649 13645 13626 13671 13673
* 17 309
= 5101 13675
spec 4863 17 4864
spec 13676 5133 13677
subst 13625 13646 13627 13674 13678
subst 13625 13627 13551 13644 13679
refl 13622
law 13681
subst 13624 13616 13551 13680 13682
+ 1 13619
= 13620 13684
spec 53 5035 1280
refl 13617
law 13687
subst 13685 12538 5035 13686 13688
subst 13621 13622 13610 13683 13689
* 5098 287
+ 13618 5101
= 13691 13692
* 12264 8
* 12264 5
+ 13695 12472
= 13694 13696
all 13697
spec 74 5035 1280
spec 13698 51 13699
spec 13693 5133 13700
subst 13609 13617 13610 13690 13701
subst 13609 13610 13566 13615 13702
refl 13606
law 13704
subst 13608 13600 13566 13703 13705
+ 1 13603
= 13604 13707
= 13602 1
* 51 51
* 51 5133
+ 13710 13711
* 51 4323
+ 13710 13713
= 13714 1
+ 51 13711
+ 51 13713
= 13717 287
spec 56 5133 1280
refl 13716
law 13720
subst 13718 13711 5133 13719 13721
+ 1 13713
= 13714 13723
spec 56 51 1280
refl 13712
law 13726
subst 13724 13710 51 13725 13727
subst 13715 13716 13560 13722 13728
* 51 287
+ 13710 55
= 13730 13731
spec 5016 51 5017
spec 13732 5133 13733
subst 13709 13712 13560 13729 13734
refl 13601
law 13736
subst 13708 13599 13560 13735 13737
subst 13605 13606 13567 13706 13738
* 13562 1
+ 55 5101
= 13740 13741
spec 3082 5035 3083
spec 13742 13560 13743
subst 13565 13601 13567 13739 13744
subst 13565 13567 13554 13598 13745
* 13559 458
* 13562 13543
= 13748 13740
= 13543 1
+ 5133 51
+ 1 4323
= 13579 13752
spec 15 5133 1280
spec 13753 51 13754
s 5133
+ 4323 51
= 1 13757
= 13757 1
+ 5133 0
s 13760
+ 4323 0
s 13762
= 13763 193
add0 5133
law 13765
refl 13761
law 13767
subst 13764 13760 5133 13766 13768
addS 5133 0
law 13770
subst 13759 13761 13756 13769 13771
refl 13751
law 13773
subst 13758 13751 13756 13772 13774
= 13543 193
refl 458
law 13777
subst 13776 70 5133 13662 13778
subst 13750 13756 13751 13775 13779
subst 13750 13751 13560 13755 13780
refl 13747
law 13782
subst 13749 458 13560 13781 13783
* 1 13543
= 13556 13785
= 13555 1
+ 5035 51
spec 13613 51 13614
s 5035
+ 5098 51
= 1 13791
= 13791 1
+ 5035 0
s 13794
+ 5098 0
s 13796
= 13797 193
add0 5035
law 13799
refl 13795
law 13801
subst 13798 13794 5035 13800 13802
addS 5035 0
law 13804
subst 13793 13795 13790 13803 13805
refl 13788
law 13807
subst 13792 13788 13790 13806 13808
= 13555 193
spec 13660 5 13661
refl 463
law 13812
subst 13810 69 5035 13811 13813
subst 13787 13790 13788 13809 13814
subst 13787 13788 13559 13789 13815
refl 464
law 13817
subst 13786 463 13559 13816 13818
subst 13558 13747 13561 13784 13819
subst 13558 13561 13554 13746 13820
subst 13557 464 13554 13821 13818
+ 13553 51
+ 4323 5098
+ 13568 13824
+ 13825 51
= 13826 1
+ 51 13552
+ 13551 13828
+ 13568 287
+ 51 13577
= 13830 13831
* 17 12267
+ 13833 8
+ 13833 1
+ 5 13835
= 13834 13836
all 13837
spec 34 13551 1280
spec 13838 51 13839
spec 13832 13552 13840
+ 13552 51
+ 13551 13842
+ 13824 51
+ 13568 13844
= 13845 13577
= 13844 1
+ 5133 13559
+ 4323 287
= 13849 13594
spec 13586 51 13587
spec 13850 5035 13851
+ 5133 13788
+ 4323 13791
= 13854 13579
refl 13853
law 13856
subst 13855 13788 13559 13789 13857
+ 13824 1
+ 4323 13611
= 13859 13860
+ 4370 5
+ 13862 1
= 13863 13582
all 13864
spec 23 5133 1280
spec 13865 5035 13866
spec 13861 51 13867
subst 13847 13853 13848 13858 13868
subst 13847 13848 13828 13852 13869
refl 13843
law 13871
subst 13846 13842 13828 13870 13872
+ 13825 1
+ 13568 13859
= 13874 13875
+ 13833 5
+ 13877 1
= 13878 13834
all 13879
spec 23 13551 1280
spec 13880 13552 13881
spec 13876 51 13882
subst 13827 13843 13829 13873 13883
subst 13827 13829 13554 13841 13884
s 13553
= 1 13826
+ 13553 0
s 13888
+ 13825 0
s 13890
= 13891 193
add0 13553
law 13893
refl 13889
law 13895
subst 13892 13888 13553 13894 13896
addS 13553 0
law 13898
subst 13827 13889 13886 13897 13899
refl 13823
law 13901
subst 13887 13823 13886 13900 13902
= 13547 193
= 13546 1
* 1 5035
+ 13906 5
+ 1 13907
* 17 13908
* 5 5098
+ 13910 17
+ 5 13911
* 112 13912
= 13913 1
* 17 13907
+ 70 13915
* 112 13911
+ 148 13917
= 13918 1
+ 5133 13915
+ 4323 13917
= 13921 13579
= 13917 1
* 17 13906
+ 13924 69
* 112 13910
+ 13926 404
= 13927 1
+ 13551 69
+ 13568 404
= 13930 13577
refl 13929
law 13932
subst 13931 69 5035 13811 13933
+ 1 404
= 13927 13935
= 13926 1
* 17 5035
* 1 13938
* 5 12914
= 13940 59
= 12914 1
* 5035 17
spec 13676 17 13677
* 69 17
= 12920 3102
refl 13945
law 13947
subst 13946 69 5035 13811 13948
= 1 12920
* 404 1
* 112 70
= 13951 13952
spec 12478 5 12479
spec 13953 17 13954
subst 13950 13945 13938 13955 13948
subst 13942 13945 13943 13949 13956
subst 13942 13943 13550 13944 13957
refl 13939
law 13959
subst 13941 13938 13550 13958 13960
* 5133 5035
spec 13654 5035 13655
* 70 5035
* 148 5098
= 13965 12243
refl 13964
law 13967
subst 13966 70 5133 13662 13968
= 1 13965
spec 4862 5035 13667
subst 13970 13964 13924 13971 13968
subst 13937 13964 13962 13969 13972
subst 13937 13962 13939 13963 13973
subst 13937 13939 13551 13961 13974
refl 13925
law 13976
subst 13936 13924 13551 13975 13977
subst 13928 13929 13566 13934 13978
+ 13910 1
* 112 13980
+ 13926 309
= 13981 13982
spec 12445 13906 12446
spec 13983 5 13984
subst 13923 13925 13566 13979 13985
refl 13920
law 13987
subst 13922 13915 13566 13986 13988
+ 1 13917
= 13918 13990
refl 13916
law 13992
subst 13991 70 5133 13662 13993
subst 13919 13920 13572 13989 13994
spec 12445 1 12446
spec 5568 13907 13996
subst 13914 13916 13572 13995 13997
subst 13914 13572 13553 13589 13998
= 13546 309
= 13545 1
+ 13907 1
+ 13911 5
= 14003 1
+ 13906 13
+ 13910 8
+ 5 13980
= 14006 14007
* 17 12264
+ 14009 8
+ 14009 1
+ 5 14011
= 14010 14012
all 14013
spec 34 13906 1280
spec 14014 1 14015
spec 14008 5 14016
+ 13906 8
+ 13910 18
= 14019 13980
refl 14018
law 14021
subst 14020 8 13 11846 14022
+ 13911 1
+ 13910 25
= 14024 14025
+ 14009 5
+ 14027 1
= 14028 14010
all 14029
spec 23 13906 1280
spec 14030 5 14031
spec 14026 1 14032
subst 14004 14018 14005 14023 14033
subst 14004 14005 13908 14017 14034
= 13545 13
= 13544 1
* 5 13560
* 17 13563
= 14039 1
+ 5 13906
spec 10988 13906 10989
* 5 5133
+ 11655 14043
* 17 4323
+ 11658 14045
= 14046 1
+ 5 14043
+ 17 14045
= 14049 25
= 14045 1
* 64 17
spec 5088 17 5089
* 59 17
* 69 112
= 14055 3102
refl 14054
law 14057
subst 14056 59 64 5136 14058
= 1 14055
spec 84 17 5141
subst 14060 14054 14043 14061 14058
subst 14051 14054 14052 14059 14062
subst 14051 14052 13906 14053 14063
refl 14048
law 14065
subst 14050 14043 13906 14064 14066
+ 1 14045
= 14046 14068
refl 14044
law 14070
subst 14069 11655 5 11676 14071
subst 14047 14048 14041 14067 14072
spec 11683 5133 11684
subst 14040 14044 14041 14073 14074
subst 14040 14041 13907 14042 14075
= 13544 70
refl 459
law 14078
subst 14077 458 13560 13781 14079
subst 14037 14038 13907 14076 14080
refl 460
law 14082
subst 14036 459 13907 14081 14083
subst 14001 14002 13908 14035 14084
refl 461
law 14086
subst 14000 460 13908 14085 14087
subst 13905 13909 13553 13999 14088
refl 462
law 14090
subst 13904 461 13553 14089 14091
subst 13548 13886 13823 13903 14092
subst 13548 13823 13554 13885 14093
subst 13548 13554 464 13822 14094
gen 14095
gen 14096
gen 14097
mp 468 13542 14098
intro 14099
* 8285 5
* 8898 1
s 14102
= 14101 14103
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
= 58 420
imp 14111 89
all 14112
spec 9713 193 1280
spec 291 1 1280
mp 291 14114 14115
= 113 127
imp 14117 89
all 14118
imp 14119 89
imp 691 186
imp 9560 14121
spec 13194 17 13195
spec 14122 112 14123
+ 193 5
= 14125 17
spec 477 5 1280
+ 6 17
= 14128 1
+ 51 13
+ 168 5
= 1 14131
= 14131 1
+ 51 17
+ 14134 5
= 14135 1
+ 51 18
= 14137 287
refl 2585
law 14139
subst 14138 8 13 11846 14140
+ 14134 1
+ 51 25
= 14142 14143
spec 2587 5 2588
spec 14144 1 14145
subst 14136 2585 14130 14141 14146
= 14131 13
= 168 1
+ 5 51
spec 10988 51 10989
+ 17 51
= 1 14152
= 14152 1
+ 5 0
s 14155
+ 17 0
s 14157
= 14158 193
add0 5
law 14160
refl 14156
law 14162
subst 14159 14155 5 14161 14163
addS 5 0
law 14165
subst 14154 14156 6 14164 14166
refl 14150
law 14168
subst 14153 14150 6 14167 14169
subst 14149 14150 2583 14151 14170
refl 7
law 14172
subst 14148 6 2583 14171 14173
subst 14133 2584 14130 14147 14174
subst 14132 7 14130 14175 14173
+ 287 5
spec 2587 1 2588
spec 2586 5 14178
= 14128 42
= 6 1
+ 1 51
spec 15 1 1280
spec 14 51 14183
= 1 14150
= 14150 1
+ 1 0
s 14187
= 14156 193
add0 1
law 14190
refl 14188
law 14192
subst 14189 14187 1 14191 14193
addS 1 0
law 14195
subst 14186 14188 193 14194 14196
refl 14182
law 14198
subst 14185 14182 193 14197 14199
subst 14181 14182 287 14184 14200
refl 14125
law 14202
subst 14180 193 287 14201 14203
subst 14129 14177 14130 14179 14204
subst 14129 14130 7 14176 14205
subst 14129 7 17 1280 14206
mp 14126 14127 14207
intro 14208
mp 479 14124 14209
mp 14120 14210 1280
mp 11010 14116 14211
* 9867 5
s 13465
= 14213 14214
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
* 8285 1
* 8284 8284
* 8284 14223
s 14224
= 14222 14225
imp 14226 89
all 14227
= 287 8284
imp 14229 89
all 14230
imp 14231 89
spec 402 436 1280
= 287 624
imp 14234 89
all 14235
imp 14236 89
imp 300 14237
imp 11188 14238
spec 307 168 1280
spec 14239 420 14240
mp 11184 14241 11219
mp 9760 14242 1280
mp 14232 14233 14243
* 619 746
s 14245
* 14246 5
s 13450
= 14247 14248
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
* 617 17
* 617 9866
* 14256 14257
+ 14258 5
* 9867 14259
= 14260 14214
imp 14261 89
all 14262
imp 14263 89
* 354 8284
* 6497 14265
+ 14266 1
spec 14253 14267 1280
* 8285 14267
* 8898 14266
s 14270
= 14269 14271
spec 14262 14266 1280
= 14260 1
* 8285 14266
+ 14275 14222
* 9867 14258
+ 14277 14213
= 14278 1
+ 14275 14225
* 9866 9866
* 9866 14281
s 14282
+ 14277 14283
= 14284 1
* 569 14266
s 14286
+ 14275 14287
* 8836 14258
s 14289
+ 14277 14290
= 14291 1
+ 8285 569
* 14293 14266
s 14294
+ 9867 8836
* 14296 14258
s 14297
* 1 14258
s 14299
= 14298 14300
= 1 8927
= 8927 1
+ 354 168
* 14304 568
s 14305
+ 617 354
* 14307 575
s 14308
= 14309 1
+ 8284 569
s 14311
= 1 14296
+ 9867 1
+ 9866 1
s 14315
= 14314 14316
spec 11 8284 1280
spec 14317 569 14318
refl 14293
law 14320
subst 14313 14293 14312 14319 14321
= 14309 193
* 14307 1
+ 627 359
= 14324 14325
+ 619 5
* 14327 1
+ 1614 59
= 14328 14329
all 14330
spec 80 354 1280
spec 14331 168 14332
spec 14326 568 14333
refl 14306
law 14335
subst 14323 14305 14311 14334 14336
subst 14310 14312 14293 14322 14337
s 3037
= 8927 14339
+ 354 17
s 14341
= 1 14307
addS 354 17
law 14344
refl 14304
law 14346
subst 14343 14304 14342 14345 14347
= 619 193
+ 617 112
= 1 14350
refl 14341
law 14352
subst 14351 14341 127 1280 14353
refl 617
law 14355
subst 14349 127 14341 14354 14356
subst 11813 14342 14304 14348 14357
refl 8898
law 14359
subst 14340 617 14304 14358 14360
subst 14303 14306 14293 14338 14361
subst 14302 8898 14293 14362 14360
refl 14295
law 14364
subst 14301 14293 8898 14363 14365
+ 14275 14286
s 14367
+ 14277 14289
s 14369
= 14370 193
= 1 14297
* 14296 1
* 9867 1
* 8836 1
+ 14374 14375
= 14373 14376
+ 14246 5
* 14378 1
* 14246 1
+ 14380 59
= 14379 14381
all 14382
spec 80 8285 1280
spec 14383 569 14384
spec 14377 14266 14385
refl 14294
law 14387
subst 14372 14294 14367 14386 14388
refl 14368
law 14390
subst 14371 14367 14294 14389 14391
addS 14275 14286
law 14393
subst 14292 14368 14295 14392 14394
subst 14292 14295 14271 14366 14395
+ 14277 193
= 14284 14397
= 1 14289
= 14289 1
* 168 6497
* 568 14265
* 14401 14402
* 575 14257
* 1 14404
= 14405 14282
* 354 14256
= 1 14407
= 14407 1
* 354 252
* 617 8047
= 14411 627
refl 14410
law 14413
subst 14412 252 568 1280 14414
+ 13910 4323
+ 5035 14416
+ 5 14417
= 1 14411
= 14411 1
+ 5 5035
* 12386 14421
* 11792 12247
= 14423 1
+ 14421 14416
+ 12247 1
+ 17 13611
= 14426 14427
spec 11563 5035 11564
spec 14428 14416 14429
* 51 14421
* 112 14421
+ 14431 14432
* 51 12247
* 127 12247
+ 14434 14435
= 14436 1
+ 14421 14432
+ 12247 14435
= 14439 14426
= 14435 1
+ 4323 13910
+ 1 4370
= 13583 14443
spec 15 4323 1280
spec 14444 13910 14445
* 112 5035
+ 148 14447
* 127 5098
+ 146 14449
= 14450 1
+ 4323 14447
+ 4370 14449
= 14453 13583
= 14449 1
* 5 404
* 17 6226
= 14457 70
refl 14456
law 14459
subst 14458 404 5098 12621 14460
* 4323 17
* 4370 1
* 17 4838
= 14463 14464
spec 4863 112 4864
spec 14465 17 14466
* 148 17
* 146 112
= 14469 3102
refl 14468
law 14471
subst 14470 148 4323 12953 14472
= 1 14469
* 146 1
* 127 70
= 14475 14476
spec 4823 5 4824
spec 14477 17 14478
subst 14474 14468 14447 14479 14472
subst 14455 14468 14462 14473 14480
subst 14455 14462 14456 14467 14481
subst 14455 14456 13910 14461 14482
refl 14452
law 14484
subst 14454 14447 13910 14483 14485
+ 1 14449
= 14450 14487
refl 14448
law 14489
subst 14488 148 4323 12953 14490
subst 14451 14452 14442 14486 14491
* 127 25
+ 146 4838
= 14493 14494
* 420 8
+ 4819 4897
= 14496 14497
all 14498
spec 74 112 1280
spec 14499 5 14500
spec 14495 5035 14501
subst 14441 14448 14442 14492 14502
subst 14441 14442 14416 14446 14503
refl 14438
law 14505
subst 14440 14432 14416 14504 14506
+ 1 14435
= 14436 14508
= 14434 1
* 51 5035
+ 218 14511
+ 3004 12998
= 14513 1
+ 5 14511
+ 17 12998
= 14516 25
spec 56 5035 1280
refl 14515
law 14519
subst 14517 14511 5035 14518 14520
+ 1 12998
= 14513 14522
refl 14512
law 14524
subst 14523 218 5 5193 14525
subst 14514 14515 14421 14521 14526
spec 13018 5035 13019
subst 14510 14512 14421 14527 14528
refl 14433
law 14530
subst 14509 14431 14421 14529 14531
subst 14437 14438 14425 14507 14532
spec 13113 14421 13114
subst 14424 14433 14425 14533 14534
subst 14424 14425 14418 14430 14535
* 12386 252
* 11792 8047
= 14538 13111
= 8047 1
* 14134 5
* 12386 17
= 14542 1
+ 218 69
+ 3004 404
= 14545 1
+ 5 69
+ 17 404
= 14548 25
refl 14547
law 14550
subst 14549 69 5035 13811 14551
= 14545 13935
refl 14544
law 14554
subst 14553 218 5 5193 14555
subst 14546 14547 14421 14552 14556
= 13092 13095
spec 3082 17 3083
spec 14558 5 14559
subst 14543 14544 14421 14557 14560
= 8047 5133
= 354 1
spec 9375 51 9376
= 1 12575
= 12575 1
= 12580 193
add0 17
law 14568
refl 14158
law 14570
subst 14567 14157 17 14569 14571
addS 17 0
law 14573
subst 14566 14158 168 14572 14574
refl 14152
law 14576
subst 14565 14152 168 14575 14577
subst 14563 14152 14134 14564 14578
refl 252
law 14580
subst 14562 168 14134 14579 14581
subst 14540 14541 14421 14561 14582
refl 14537
law 14584
subst 14539 252 14421 14583 14585
* 1 8047
= 14411 14587
subst 14588 354 12386 12593 14414
subst 14420 14537 14422 14586 14589
subst 14420 14422 14418 14536 14590
subst 14419 14410 14418 14591 14414
+ 5 4323
* 14134 14593
+ 17 4370
* 12386 14595
= 14596 1
+ 5035 13910
+ 14593 14598
+ 5098 14009
+ 14595 14600
= 14601 1
+ 4323 14598
+ 5 14603
+ 4370 14600
+ 17 14605
= 14606 25
= 14605 1
+ 5035 14442
+ 4370 14009
+ 5098 14610
= 14611 13611
refl 14609
law 14613
subst 14612 14442 14416 14446 14614
+ 4370 13611
+ 5098 13583
= 14616 14617
+ 4325 8
+ 4325 1
+ 5 14620
= 14619 14621
all 14622
spec 34 4323 1280
spec 14623 5035 14624
spec 14618 13910 14625
subst 14608 14609 14417 14615 14626
refl 14604
law 14628
subst 14607 14603 14417 14627 14629
+ 14595 1
+ 17 13583
= 14631 14632
spec 11563 4323 11564
spec 14633 14598 14634
subst 14602 14604 14418 14630 14635
* 51 14593
* 17 14593
+ 14637 14638
* 51 14595
* 112 14595
+ 14640 14641
= 14642 1
+ 14593 14638
+ 14595 14641
= 14645 14631
= 14641 1
+ 69 14045
* 112 4370
+ 404 14649
= 14650 1
+ 5035 14045
+ 5098 14649
= 14653 13611
= 14649 1
* 5035 112
spec 13676 112 13677
* 404 127
= 14658 4939
refl 14055
law 14660
subst 14659 69 5035 13811 14661
= 1 14658
spec 13953 112 13954
subst 14663 14055 14045 14664 14661
subst 14655 14055 14656 14662 14665
subst 14655 14656 13910 14657 14666
refl 14652
law 14668
subst 14654 14045 13910 14667 14669
+ 1 14649
= 14650 14671
refl 14648
law 14673
subst 14672 69 5035 13811 14674
subst 14651 14652 14598 14670 14675
* 112 25
+ 404 309
= 14677 14678
spec 12445 5 12446
spec 14679 4323 14680
subst 14647 14648 14598 14676 14681
refl 14644
law 14683
subst 14646 14638 14598 14682 14684
+ 1 14641
= 14642 14686
= 14640 1
+ 218 13713
* 51 4370
+ 3004 14690
= 14691 1
+ 5 13713
+ 17 14690
= 14694 25
spec 56 4323 1280
refl 14693
law 14697
subst 14695 13713 4323 14696 14698
+ 1 14690
= 14691 14700
refl 14689
law 14702
subst 14701 218 5 5193 14703
subst 14692 14693 14593 14699 14704
spec 13018 4323 13019
subst 14688 14689 14593 14705 14706
refl 14639
law 14708
subst 14687 14637 14593 14707 14709
subst 14643 14644 14599 14685 14710
spec 14558 14593 14559
subst 14597 14639 14599 14711 14712
subst 14597 14599 14418 14636 14713
* 14134 6497
* 12386 14256
= 14716 13092
= 14256 1
* 12386 5
* 11792 17
= 14720 1
+ 218 148
+ 3004 146
= 14723 1
+ 5 148
+ 17 146
= 14726 25
refl 14725
law 14728
subst 14727 148 4323 12953 14729
+ 1 146
= 14723 14731
refl 14722
law 14733
subst 14732 218 5 5193 14734
subst 14724 14725 14593 14730 14735
spec 13113 5 13114
subst 14721 14722 14593 14736 14737
= 14256 5133
refl 6497
law 14740
subst 14739 354 12386 12593 14741
subst 14718 14719 14593 14738 14742
refl 14715
law 14744
subst 14717 6497 14593 14743 14745
* 1 14256
= 14407 14747
refl 14401
law 14749
subst 14748 168 14134 14579 14750
subst 14409 14715 14594 14746 14751
subst 14409 14594 14418 14714 14752
subst 14409 14418 14410 14592 14753
subst 14409 14410 8284 14415 14754
subst 14408 14401 8284 14755 14750
* 9866 1
= 14757 14282
= 1 14404
= 14404 1
* 568 354
* 14761 8284
* 575 617
* 14763 9866
* 1 9866
= 14764 14765
spec 3038 354 3039
refl 14762
law 14768
subst 14766 14761 8284 14767 14769
= 1 14764
* 14763 1
* 575 627
= 14772 14773
spec 5307 354 5308
spec 14774 8284 14775
subst 14771 14762 14402 14776 14769
subst 14760 14762 14223 14770 14777
refl 14402
law 14779
subst 14759 14402 14223 14778 14780
refl 14224
law 14782
subst 14758 14223 14402 14781 14783
subst 14406 8284 14401 14756 14784
* 14256 1
* 8836 14786
* 14407 3036
= 14787 14788
* 8882 59
* 624 5418
= 14790 14791
all 14792
* 2977 59
* 1175 70
= 14794 14795
all 14796
all 14797
spec 410 168 1280
spec 14798 568 14799
spec 14793 6497 14800
spec 14789 14265 14801
subst 14400 14403 14224 14785 14802
refl 14286
law 14804
subst 14399 14286 14224 14803 14805
refl 14280
law 14807
subst 14398 14224 14286 14806 14808
subst 14285 14288 14271 14396 14809
+ 14277 1
= 14278 14811
refl 14276
law 14813
subst 14812 14222 14225 1280 14814
subst 14279 14280 14271 14810 14815
+ 14258 1
* 9867 14817
+ 14277 14374
= 14818 14819
* 14246 8
+ 14247 14380
= 14821 14822
all 14823
spec 74 8285 1280
spec 14824 14266 14825
spec 14820 1 14826
subst 14274 14276 14271 14816 14827
mp 14272 14273 14828
intro 14829
mp 14264 14268 14830
intro 14831
mp 14255 1280 14832
intro 14833
gen 14834
mp 14228 14244 14835
intro 14836
dne 14837
mp 14221 1280 14838
intro 14839
gen 14840
mp 14113 14212 14841
intro 14842
dne 14843
mp 14110 1280 14844
intro 14845
gen 14846
mp 434 1280 14847
intro 14848
dne 14849
intro 14850
intro 14851
intro 14852
intro 14853
gen 14854
gen 14855
gen 14856
gen 14857
mp 457 14100 14858
intro 14859
* 6226 69
= 14861 1
* 112 83
* 112 69
* 127 14864
= 14865 1
* 112 5087
* 146 148
= 1 14868
spec 14477 70 14478
refl 406
law 14871
subst 14869 406 14867 14870 14872
= 14865 4838
= 14864 1
* 17 148
= 1 14876
= 14876 1
= 14876 70
refl 5087
law 14880
subst 14879 70 5133 13662 14881
subst 14878 14043 13906 14064 14882
subst 14877 5087 13906 14883 14881
* 17 64
= 14447 1
* 1 69
= 14456 59
refl 14887
law 14889
subst 14888 69 5035 13811 14890
* 5133 5
spec 13654 5 13655
* 70 5
= 14468 5133
refl 14894
law 14896
subst 14895 70 5133 13662 14897
= 1 14468
spec 4862 5 13667
subst 14899 14894 14885 14900 14897
subst 14886 14894 14892 14898 14901
subst 14886 14892 14887 14893 14902
subst 14886 14887 13906 14891 14903
= 14864 309
refl 83
law 14906
subst 14905 59 64 5136 14907
subst 14875 14885 13906 14904 14908
subst 14875 13906 5087 14884 14909
refl 14863
law 14911
subst 14874 83 5087 14910 14912
subst 14866 14867 406 14873 14913
spec 12929 59 12930
subst 14862 14863 406 14914 14915
gen 14916
gen 14917
gen 14918
gen 14919
mp 411 14860 14920
intro 14921
spec 393 1 1280
mp 300 14923 1280
* 17 13549
s 14925
= 1202 14926
imp 14927 89
all 14928
imp 14929 89
s 59
* 6 14931
= 14932 397
spec 14928 14931 1280
s 64
* 193 14935
* 1 1
* 1 14937
s 14938
= 14936 14939
subst 8537 5 193 1280 8539
* 6 5
s 14942
* 8521 14943
= 14944 1
+ 14937 14938
+ 14937 14946
+ 14937 14947
+ 1 14948
+ 1 14949
+ 1 14950
+ 51 14951
+ 51 14952
* 193 193
* 193 14954
s 14955
* 6 6
* 6 14957
s 14958
= 1 14959
= 14959 1
+ 14952 51
+ 395 396
+ 395 14963
+ 395 14964
+ 5 14965
+ 5 14966
+ 5 14967
+ 51 14968
+ 14969 51
= 14970 1
+ 14951 51
+ 51 14972
+ 14968 51
+ 51 14974
= 14975 287
= 14974 1
+ 51 14950
+ 1 14978
spec 13048 14950 13050
+ 14950 51
+ 1 14981
+ 14967 51
+ 5 14983
= 14984 8
= 14983 1
+ 51 14949
+ 1 14987
spec 13048 14949 13050
+ 14949 51
+ 1 14990
+ 14966 51
+ 5 14992
= 14993 8
= 14992 1
+ 51 14948
+ 1 14996
spec 13048 14948 13050
+ 14948 51
+ 1 14999
+ 14965 51
+ 5 15001
= 15002 8
= 15001 1
+ 51 14947
+ 14937 15005
+ 395 287
+ 395 1
+ 51 15008
= 15007 15009
+ 13549 8
+ 13549 1
+ 5 15012
= 15011 15013
all 15014
spec 34 14937 1280
spec 15015 51 15016
spec 15010 14947 15017
+ 14947 51
+ 14937 15019
+ 14964 51
+ 395 15021
= 15022 15008
= 15021 1
+ 51 14946
+ 14937 15025
spec 15010 14946 15017
+ 14946 51
+ 14937 15028
+ 14963 51
+ 395 15030
= 15031 15008
= 15030 1
+ 51 14938
+ 14937 15034
spec 15010 14938 15017
+ 14938 51
+ 14937 15037
+ 396 51
+ 395 15039
= 15040 15008
+ 396 1
+ 1 396
= 15042 15043
spec 15 14938 1280
spec 15044 51 15045
refl 15038
law 15047
subst 15041 15037 15034 15046 15048
+ 14963 1
+ 395 15042
= 15050 15051
+ 13549 5
+ 15053 1
= 15054 15011
all 15055
spec 23 14937 1280
spec 15056 14938 15057
spec 15052 51 15058
subst 15033 15038 15035 15049 15059
subst 15033 15035 15025 15036 15060
refl 15029
law 15062
subst 15032 15028 15025 15061 15063
+ 14964 1
+ 395 15050
= 15065 15066
spec 15056 14946 15057
spec 15067 51 15068
subst 15024 15029 15026 15064 15069
subst 15024 15026 15005 15027 15070
refl 15020
law 15072
subst 15023 15019 15005 15071 15073
+ 14965 1
+ 395 15065
= 15075 15076
spec 15056 14947 15057
spec 15077 51 15078
subst 15004 15020 15006 15074 15079
subst 15004 15006 14996 15018 15080
refl 15000
law 15082
subst 15003 14999 14996 15081 15083
+ 14966 1
+ 5 15075
= 15085 15086
spec 22 14948 11604
spec 15087 51 15088
subst 14995 15000 14997 15084 15089
subst 14995 14997 14987 14998 15090
refl 14991
law 15092
subst 14994 14990 14987 15091 15093
+ 14967 1
+ 5 15085
= 15095 15096
spec 22 14949 11604
spec 15097 51 15098
subst 14986 14991 14988 15094 15099
subst 14986 14988 14978 14989 15100
refl 14982
law 15102
subst 14985 14981 14978 15101 15103
+ 14968 1
+ 5 15095
= 15105 15106
spec 22 14950 11604
spec 15107 51 15108
subst 14977 14982 14979 15104 15109
subst 14977 14979 14952 14980 15110
refl 14973
law 15112
subst 14976 14972 14952 15111 15113
+ 14969 1
+ 51 15105
= 15115 15116
spec 2587 14951 2588
spec 15117 51 15118
subst 14971 14973 14953 15114 15119
s 14952
= 1 14970
+ 14952 0
s 15123
+ 14969 0
s 15125
= 15126 193
add0 14952
law 15128
refl 15124
law 15130
subst 15127 15123 14952 15129 15131
addS 14952 0
law 15133
subst 14971 15124 15121 15132 15134
refl 14962
law 15136
subst 15122 14962 15121 15135 15137
= 14959 193
= 14958 1
+ 1 14937
+ 1 15141
+ 51 15142
* 287 15143
+ 5 395
+ 5 15145
+ 51 15146
* 2583 15147
= 15148 1
+ 1 14947
+ 15143 15150
+ 5 14964
+ 15147 15152
= 15153 1
+ 15142 15150
+ 51 15155
+ 15146 15152
+ 51 15157
= 15158 287
= 15157 1
+ 15141 15150
+ 1 15161
+ 15145 15152
+ 5 15163
= 15164 8
= 15163 1
+ 14937 15150
+ 1 15167
+ 395 15152
+ 5 15169
= 15170 8
+ 395 8
+ 5 15008
= 15172 15173
spec 15015 1 15016
spec 15174 14947 15175
refl 15168
law 15177
subst 15171 15167 14949 15176 15178
+ 15145 1
= 15180 15173
spec 22 14937 11604
spec 15181 15150 15182
subst 15166 15168 14950 15179 15183
refl 15162
law 15185
subst 15165 15161 14950 15184 15186
+ 15146 1
+ 5 15180
= 15188 15189
spec 22 15141 11604
spec 15190 15150 15191
subst 15160 15162 14951 15187 15192
refl 15156
law 15194
subst 15159 15155 14951 15193 15195
+ 15147 1
+ 51 15188
= 15197 15198
spec 2587 15142 2588
spec 15199 15150 15200
subst 15154 15156 14952 15196 15201
* 51 15143
* 1 15143
+ 15203 15204
* 51 15147
* 5 15147
+ 15206 15207
= 15208 1
+ 15143 15204
+ 15147 15207
= 15211 15197
= 15207 1
* 1 15142
+ 52 15214
* 5 15146
+ 11655 15216
= 15217 1
+ 1 15214
+ 5 15216
= 15220 8
= 15216 1
* 1 15141
+ 14937 15223
* 5 15145
+ 395 15225
= 15226 15008
* 5 8
+ 395 59
= 15228 15229
spec 73 1 11704
spec 15230 14937 15231
refl 15224
law 15233
subst 15227 15223 14946 15232 15234
spec 15230 15141 15231
subst 15222 15224 14947 15235 15236
refl 15219
law 15238
subst 15221 15214 14947 15237 15239
+ 1 15216
= 15217 15241
refl 15215
law 15243
subst 15242 52 1 11712 15244
subst 15218 15219 15150 15240 15245
spec 11719 15142 11720
subst 15213 15215 15150 15246 15247
refl 15210
law 15249
subst 15212 15204 15150 15248 15250
+ 1 15207
= 15208 15252
= 15206 1
* 51 15142
+ 13710 15255
* 51 15146
+ 13710 15257
= 15258 1
+ 51 15255
+ 51 15257
= 15261 287
= 15257 1
* 51 15141
+ 55 15264
* 51 15145
+ 218 15266
= 15267 1
+ 1 15264
+ 5 15266
= 15270 8
= 15266 1
* 51 14937
+ 55 15273
* 51 395
+ 218 15275
= 15276 1
+ 1 15273
+ 5 15275
= 15279 8
spec 56 14937 1280
refl 15278
law 15282
subst 15280 15273 14937 15281 15283
+ 1 15275
= 15276 15285
refl 15274
law 15287
subst 15286 55 1 5587 15288
subst 15277 15278 15141 15284 15289
spec 5016 1 5017
spec 5015 14937 15291
subst 15272 15274 15141 15290 15292
refl 15269
law 15294
subst 15271 15264 15141 15293 15295
+ 1 15266
= 15267 15297
refl 15265
law 15299
subst 15298 55 1 5587 15300
subst 15268 15269 15142 15296 15301
spec 5015 15141 15291
subst 15263 15265 15142 15302 15303
refl 15260
law 15305
subst 15262 15255 15142 15304 15306
+ 1 15257
= 15258 15308
refl 15256
law 15310
subst 15309 13710 51 13725 15311
subst 15259 15260 15143 15307 15312
spec 13732 15142 13733
subst 15254 15256 15143 15313 15314
refl 15205
law 15316
subst 15253 15203 15143 15315 15317
subst 15209 15210 15151 15251 15318
spec 3082 1 3083
spec 3081 15143 15320
subst 15149 15205 15151 15319 15321
subst 15149 15151 14952 15202 15322
* 287 14954
* 2583 14957
= 15325 3079
= 14957 1
* 287 287
* 2583 2583
= 15329 1
+ 287 15141
spec 2586 15141 14178
* 1 287
+ 13730 15333
* 51 2583
* 5 2583
+ 15335 15336
= 15337 1
+ 287 15333
+ 2583 15336
= 15340 2584
= 15336 1
+ 52 14937
+ 11655 395
+ 1 395
= 15344 15345
refl 15343
law 15347
subst 15346 52 1 11712 15348
spec 11719 1 11720
subst 15342 15343 15141 15349 15350
refl 15339
law 15352
subst 15341 15333 15141 15351 15353
+ 1 15336
= 15337 15355
= 15335 1
+ 13710 218
= 15358 1
+ 51 55
+ 51 218
= 15361 287
refl 15360
law 15363
subst 15362 55 1 5587 15364
+ 1 218
= 15358 15366
refl 13731
law 15368
subst 15367 13710 51 13725 15369
subst 15359 15360 287 15365 15370
spec 13732 1 13733
subst 15357 13731 287 15371 15372
refl 15334
law 15374
subst 15356 13730 287 15373 15375
subst 15338 15339 15331 15354 15376
spec 3081 287 15320
subst 15330 15334 15331 15377 15378
subst 15330 15331 15143 15332 15379
* 287 193
* 2583 6
= 15382 3079
refl 15381
law 15384
subst 15383 193 287 14201 15385
* 1 6
= 14957 15387
refl 14954
law 15389
subst 15388 193 287 14201 15390
subst 15327 15381 15328 15386 15391
subst 15327 15328 15143 15380 15392
refl 15324
law 15394
subst 15326 14954 15143 15393 15395
* 1 14957
= 14958 15397
refl 14955
law 15399
subst 15398 193 287 14201 15400
subst 15140 15324 15144 15396 15401
subst 15140 15144 14952 15323 15402
refl 14956
law 15404
subst 15139 14955 14952 15403 15405
subst 14961 15121 14962 15138 15406
subst 14961 14962 14953 15120 15407
subst 14960 14956 14953 15408 15405
+ 51 287
+ 51 15141
* 15410 15411
+ 51 2583
+ 51 15145
* 15413 15414
= 15415 1
+ 1 15150
+ 51 15417
+ 15411 15418
+ 5 15152
+ 51 15420
+ 15414 15421
= 15422 1
+ 15141 15418
+ 51 15424
+ 15145 15421
+ 51 15426
= 15427 287
= 15426 1
+ 14937 15418
+ 1 15430
+ 395 15421
+ 5 15432
= 15433 8
= 15432 1
+ 14937 15417
+ 51 15436
+ 395 15420
+ 51 15438
= 15439 287
= 15438 1
spec 15174 15150 15175
subst 15441 15168 14950 15179 15442
refl 15437
law 15444
subst 15440 15436 14950 15443 15445
spec 15010 15417 15017
subst 15435 15437 14978 15446 15447
refl 15431
law 15449
subst 15434 15430 14978 15448 15450
spec 15181 15418 15182
subst 15429 15431 14979 15451 15452
subst 15429 14979 14952 14980 15453
refl 15425
law 15455
subst 15428 15424 14952 15454 15456
+ 15414 1
+ 51 15180
= 15458 15459
spec 2587 15141 2588
spec 15460 15418 15461
subst 15423 15425 14953 15457 15462
* 51 15411
* 287 15411
+ 15464 15465
* 51 15414
* 2583 15414
+ 15467 15468
= 15469 1
+ 15411 15465
+ 15414 15468
= 15472 15458
= 15468 1
+ 1 14946
+ 15411 15475
+ 5 14963
+ 15414 15477
= 15478 1
+ 15141 15475
+ 51 15480
+ 15145 15477
+ 51 15482
= 15483 287
= 15482 1
+ 14937 15475
+ 1 15486
+ 395 15477
+ 5 15488
= 15489 8
spec 15174 14946 15175
refl 15487
law 15492
subst 15490 15486 15150 15491 15493
spec 15181 15475 15182
subst 15485 15487 15417 15494 15495
refl 15481
law 15497
subst 15484 15480 15417 15496 15498
spec 15460 15475 15461
subst 15479 15481 15418 15499 15500
* 1 15411
+ 15464 15502
* 5 15414
+ 15467 15504
= 15505 1
+ 15411 15502
+ 15414 15504
= 15508 15458
= 15504 1
+ 52 15223
+ 11655 15225
= 15512 1
+ 1 15223
+ 5 15225
= 15515 8
refl 15514
law 15517
subst 15516 15223 14946 15232 15518
+ 1 15225
= 15512 15520
refl 15511
law 15522
subst 15521 52 1 11712 15523
subst 15513 15514 15475 15519 15524
spec 11719 15141 11720
subst 15510 15511 15475 15525 15526
refl 15507
law 15528
subst 15509 15502 15475 15527 15529
+ 1 15504
= 15505 15531
= 15467 1
+ 13710 15264
+ 13710 15266
= 15535 1
+ 51 15264
+ 51 15266
= 15538 287
refl 15537
law 15540
subst 15539 15264 15141 15293 15541
= 15535 15297
refl 15534
law 15544
subst 15543 13710 51 13725 15545
subst 15536 15537 15411 15542 15546
spec 13732 15141 13733
subst 15533 15534 15411 15547 15548
refl 15503
law 15550
subst 15532 15464 15411 15549 15551
subst 15506 15507 15476 15530 15552
spec 3081 15411 15320
subst 15474 15503 15476 15553 15554
subst 15474 15476 15418 15501 15555
refl 15471
law 15557
subst 15473 15465 15418 15556 15558
+ 1 15468
= 15469 15560
refl 15466
law 15562
subst 15561 15464 15411 15549 15563
subst 15470 15471 15419 15559 15564
* 15413 1
+ 55 3079
= 15566 15567
spec 3082 287 3083
spec 15568 15411 15569
subst 15416 15466 15419 15565 15570
subst 15416 15419 14953 15463 15571
* 193 1
s 15573
* 15410 15574
* 15413 14943
= 15576 15566
= 14943 1
+ 15141 51
+ 15145 51
= 15580 1
+ 51 14937
+ 1 15582
spec 13048 14937 13050
+ 14937 51
+ 1 15585
+ 395 51
+ 5 15587
= 15588 8
= 15008 15345
spec 15 14937 1280
spec 15590 51 15591
refl 15586
law 15593
subst 15589 15585 15582 15592 15594
spec 15181 51 15182
subst 15581 15586 15583 15595 15596
subst 15581 15583 15411 15584 15597
s 15141
= 1 15580
+ 15141 0
s 15601
+ 15145 0
s 15603
= 15604 193
add0 15141
law 15606
refl 15602
law 15608
subst 15605 15601 15141 15607 15609
addS 15141 0
law 15611
subst 15581 15602 15599 15610 15612
refl 15579
law 15614
subst 15600 15579 15599 15613 15615
= 14943 193
= 14942 1
* 287 1
* 2583 5
= 15620 1
+ 55 14937
+ 218 395
= 15623 15345
refl 15622
law 15625
subst 15624 55 1 5587 15626
spec 3081 1 15320
subst 15621 15622 15141 15627 15628
= 14942 64
refl 15573
law 15631
subst 15630 193 287 14201 15632
subst 15618 15619 15141 15629 15633
refl 15574
law 15635
subst 15617 15573 15141 15634 15636
subst 15578 15599 15579 15616 15637
subst 15578 15579 15411 15598 15638
refl 15575
law 15640
subst 15577 15574 15411 15639 15641
* 1 14943
= 14944 15643
s 193
= 8521 1
+ 287 51
+ 2583 51
= 15648 1
+ 51 14182
+ 51 14150
= 15651 287
refl 15650
law 15653
subst 15652 14182 287 14184 15654
spec 2586 51 14178
subst 15649 15650 15410 15655 15656
s 287
= 1 15648
+ 287 0
s 15660
+ 2583 0
s 15662
= 15663 193
add0 287
law 15665
refl 15661
law 15667
subst 15664 15660 287 15666 15668
addS 287 0
law 15670
subst 15649 15661 15658 15669 15671
refl 15647
law 15673
subst 15659 15647 15658 15672 15674
= 8521 193
refl 15645
law 15677
subst 15676 193 287 14201 15678
subst 15646 15658 15647 15675 15679
subst 15646 15647 15410 15657 15680
* 15645 15574
refl 15682
law 15683
subst 15644 15645 15410 15681 15684
subst 14945 15575 15412 15642 15685
subst 14945 15412 14953 15572 15686
subst 14945 14953 14956 15409 15687
subst 14940 193 5 14941 15688
mp 14933 14934 15689
intro 15690
mp 14930 1280 15691
intro 15692
gen 15693
mp 196 14924 15694
intro 15695
dne 15696
intro 15697
gen 15698
mp 403 14922 15699
intro 15700
spec 198 1 1280
= 0 1
imp 15703 89
imp 300 15704
spec 189 0 1280
spec 15705 1 15706
mp 300 15707 1280
subst 6754 1 0 1280 6758
mp 15703 15708 15709
intro 15710
mp 192 15702 15711
intro 15712
gen 15713
mp 394 15701 15714
intro 15715
imp 381 89
all 15717
= 10257 17
imp 15719 89
all 15720
imp 15721 89
imp 15722 89
imp 672 15723
imp 15724 89
imp 15725 89
all 15726
imp 15727 89
* 193 5
spec 371 15729 1280
spec 15728 17 15730
imp 680 89
all 15732
imp 15733 89
spec 15732 1 1280
imp 10264 680
* 437 1
+ 15737 5
= 15738 568
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
imp 8012 15743
imp 15744 89
imp 15745 8021
all 15746
= 374 575
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
imp 242 15752
imp 15753 89
= 575 244
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 242 15759
imp 15760 89
imp 15754 15761
all 15762
all 15763
spec 385 112 1280
spec 15764 17 15765
spec 15747 5 15766
spec 15736 1 15767
mp 381 15768 1280
mp 251 15735 15769
intro 15770
mp 15734 1280 15771
intro 15772
gen 15773
mp 15718 15731 15774
intro 15775
dne 15776
gen 15777
gen 15778
gen 15779
mp 392 15716 15780
intro 15781
mp 380 1280 10403
intro 15783
dne 15784
mp 242 1280 15785
mp 378 1280 1280
intro 15787
intro 15788
mp 380 1280 15789
intro 15790
dne 15791
spec 520 1 1280
= 1 10416
subst 15794 374 127 1280 10424
subst 6460 374 244 10425 15795
mp 245 15793 15796
intro 15797
mp 522 1280 15798
intro 15799
gen 15800
mp 377 15792 15801
intro 15802
dne 15803
mp 248 15786 15804
intro 15805
intro 15806
gen 15807
gen 15808
gen 15809
gen 15810
mp 386 15782 15811
intro 15812
= 360 168
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
imp 358 15818
imp 15819 89
imp 15820 89
all 15821
imp 15822 89
imp 370 15823
all 15824
= 7 168
imp 15826 89
all 15827
imp 15828 89
+ 1202 5
= 15830 0
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
imp 15829 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
ind 370
+ 58 0
= 15842 0
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
imp 291 15847
imp 15848 89
spec 15838 0 1280
mp 291 1280 14115
* 193 0
+ 15852 0
= 15853 0
spec 15844 0 1280
* 6 0
+ 15856 0
= 15857 1
mul0 193
law 15859
add0 15852
law 15861
subst 15858 15852 0 15860 15862
mp 15854 15855 15863
intro 15864
mp 15846 15851 15865
intro 15866
mp 15849 15850 15867
intro 15868
mp 15840 15841 15869
+ 627 5
= 15871 354
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
imp 13217 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
mp 364 1280 1280
intro 15882
intro 15883
mp 366 1280 15884
intro 15885
dne 15886
+ 1614 5
= 15888 617
imp 15889 89
all 15890
imp 15891 89
imp 15892 89
imp 13308 15893
imp 15894 89
imp 15895 89
all 15896
imp 15897 89
= 6 354
imp 15899 89
= 8224 617
imp 15901 89
all 15902
imp 15903 89
+ 627 168
= 15905 354
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
imp 15904 15910
imp 15911 89
spec 15896 6 1280
imp 14149 89
= 8229 5
imp 15915 89
all 15916
imp 15917 89
imp 15914 15918
imp 7250 15919
spec 210 6 1280
spec 15920 354 15921
mp 9581 15922 1280
mp 15900 15923 1280
mp 15904 1280 15924
+ 359 6
= 15926 168
spec 15907 1 1280
+ 624 168
= 15929 1
s 360
s 10446
= 15932 193
refl 15931
law 15934
subst 15933 360 17 1280 15935
addS 359 5
law 15937
subst 15930 15931 168 15936 15938
mp 15927 15928 15939
intro 15940
mp 15909 15925 15941
intro 15942
mp 15912 15913 15943
intro 15944
mp 15898 1280 15945
intro 15946
+ 627 0
= 15948 354
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
imp 11188 15953
imp 15954 89
spec 15896 0 1280
spec 291 112 1280
mp 11188 1280 15957
* 354 193
+ 15959 0
= 15960 168
spec 15950 193 1280
+ 10866 0
= 15963 1
+ 359 354
= 10707 1
+ 64 1
+ 64 168
= 15967 15968
= 1 617
= 1 168
refl 6
law 15972
subst 15971 6 354 1280 15973
refl 354
law 15975
subst 15970 354 6 15974 15976
+ 58 6
refl 15978
law 15979
subst 15969 6 354 15977 15980
subst 15966 15926 168 15939 15981
mulS 354 1
law 15983
add0 15959
law 15985
subst 15964 15959 15965 15984 15986
subst 15964 15965 168 15982 15987
mp 15961 15962 15988
intro 15989
mp 15952 15958 15990
intro 15991
mp 15955 15956 15992
intro 15993
mp 15898 1280 15994
intro 15995
mp 15900 15947 15996
intro 15997
dne 15998
mp 15898 1280 15999
intro 16000
gen 16001
mp 363 15887 16002
intro 16003
dne 16004
intro 16005
mp 366 1280 10598
intro 16007
dne 16008
mp 358 16006 16009
mp 15881 1280 16010
intro 16011
gen 16012
mp 369 1280 16013
intro 16014
dne 16015
intro 16016
gen 16017
mp 15825 15870 16018
gen 16019
mp 372 15813 16020
intro 16021
= 8 354
imp 16023 89
all 16024
imp 16025 89
imp 16026 339
imp 300 16027
all 16028
imp 16029 343
imp 16030 89
imp 16031 89
imp 300 16032
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
imp 351 16037
all 16038
= 8 0
imp 16040 89
all 16041
imp 16042 89
imp 16043 339
imp 300 16044
all 16045
imp 16046 200
imp 16047 89
imp 16048 89
imp 300 16049
imp 16050 89
imp 16051 89
all 16052
imp 16053 89
ind 351
= 59 168
imp 16056 89
all 16057
imp 16058 89
imp 16043 16059
imp 300 16060
all 16061
imp 102 89
imp 16062 16063
imp 16064 89
imp 16065 89
imp 291 16066
imp 16067 89
spec 16052 193 1280
= 287 0
imp 16070 89
all 16071
imp 16072 89
spec 181 0 1280
imp 108 300
imp 296 16075
all 16076
spec 125 51 1280
spec 16077 1 16078
spec 16076 0 16079
mp 300 16080 1280
mp 16043 16081 1280
mp 16073 16074 16082
intro 16083
dne 16084
intro 16085
intro 16086
gen 16087
mp 16062 1280 16088
mp 102 16089 10239
intro 16090
mp 16065 15851 16091
intro 16092
mp 16068 16069 16093
intro 16094
mp 16054 16055 16095
= 8 617
imp 16097 89
all 16098
imp 16099 89
imp 16100 339
imp 300 16101
all 16102
imp 691 89
imp 16103 16104
imp 16105 89
imp 16106 89
imp 300 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
* 5 168
= 287 16113
imp 16114 89
all 16115
imp 16116 89
* 17 354
= 59 16118
imp 16119 89
all 16120
imp 16121 89
imp 16026 16122
imp 300 16123
all 16124
= 113 16113
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
imp 16125 16130
imp 16131 89
imp 16132 89
imp 16117 16133
imp 16134 89
spec 16110 15387 1280
= 287 168
imp 16137 89
all 16138
imp 16139 89
spec 307 1 1280
spec 306 6 16141
mp 300 16142 1280
spec 291 5 1280
mp 16140 16143 16144
mp 16117 1280 16145
imp 15971 89
= 70 112
imp 16148 89
all 16149
imp 16150 89
= 70 148
imp 16152 89
all 16153
imp 16154 89
imp 16151 16155
spec 320 1 1280
spec 319 5 16157
spec 16156 168 16158
imp 419 472
imp 300 16160
spec 16161 1 1280
mp 300 16162 1280
spec 322 17 13431
spec 209 168 10962
mp 16026 16165 1280
mp 16147 16166 1280
mp 358 16164 16167
mp 335 16163 16168
mp 339 16159 16169
mp 16122 1280 16170
intro 16171
= 64 16113
spec 16120 5 1280
= 5133 16118
subst 6754 1 168 1280 6758
* 1 354
= 359 16177
spec 66 168 1280
spec 16178 5 16179
subst 16175 168 1 16176 16180
mp 16173 16174 16181
intro 16182
mp 16122 1280 16183
intro 16184
mp 16147 16172 16185
intro 16186
dne 16187
intro 16188
intro 16189
gen 16190
mp 16125 1280 16191
= 8 16113
imp 16193 89
all 16194
imp 16195 89
spec 9367 1 9368
spec 11129 15387 16197
mp 121 16198 1280
spec 330 1 1280
spec 329 6 16200
mp 16140 16201 16144
mp 16196 16199 16202
mp 16129 16192 16203
intro 16204
mp 16132 16146 16205
intro 16206
mp 16135 16136 16207
intro 16208
intro 16209
mp 121 1280 1280
intro 16211
intro 16212
mp 344 1280 16213
intro 16214
dne 16215
mp 121 16210 16216
intro 16217
mp 342 1280 1280
intro 16219
intro 16220
mp 344 1280 16221
intro 16222
dne 16223
mp 342 16218 16224
intro 16225
mp 345 1280 1280
intro 16227
intro 16228
mp 347 1280 16229
intro 16230
dne 16231
mp 345 16226 16232
intro 16233
mp 347 1280 9538
intro 16235
dne 16236
mp 300 16234 16237
intro 16238
mp 348 16239 1280
mp 16112 1280 16240
intro 16241
gen 16242
mp 350 1280 16243
intro 16244
dne 16245
intro 16246
gen 16247
mp 16039 16096 16248
gen 16249
mp 353 16022 16250
intro 16251
+ 11658 1
= 16253 69
imp 16254 89
all 16255
imp 16256 89
= 25 11658
imp 16258 89
all 16259
imp 16260 89
= 113 12431
imp 16262 89
all 16263
imp 16264 89
+ 12431 1
= 16266 5
imp 16267 89
all 16268
imp 16269 89
imp 16270 121
imp 16265 16271
spec 11130 11655 11131
spec 16272 59 16273
= 5 11655
spec 10969 11655 10970
= 1 11658
refl 11655
law 16278
subst 16277 11655 5 11676 16279
mp 16275 16276 16280
mp 16261 16274 16281
= 16266 148
imp 16283 89
all 16284
imp 16285 89
imp 300 16286
imp 13239 16287
= 147 12442
imp 16289 89
all 16290
imp 16291 89
imp 108 16292
imp 11180 16293
all 16294
= 6029 112
imp 16296 89
all 16297
imp 16298 89
+ 3024 1
= 16300 148
imp 16301 89
all 16302
imp 16303 89
imp 108 16304
imp 16299 16305
all 16306
all 16307
spec 157 5 1280
spec 16308 5 16309
spec 16295 51 16310
spec 16288 1 16311
mp 9573 16312 9575
mp 300 16313 1280
mp 16257 16282 16314
intro 16315
gen 16316
gen 16317
mp 331 16252 16318
intro 16319
+ 14152 1
= 16321 14150
imp 16322 89
all 16323
imp 16324 89
= 3155 18
imp 16326 89
all 16327
imp 16328 89
imp 16329 11127
all 16330
spec 166 5 1280
spec 16331 1 16332
spec 164 51 16333
= 169 14150
imp 16335 89
all 16336
imp 16337 89
= 16321 168
imp 16339 89
all 16340
imp 16341 89
+ 12575 1
= 16343 354
imp 16344 89
all 16345
imp 16346 89
= 16343 5
imp 16348 89
all 16349
imp 16350 89
imp 7250 16351
imp 16347 16352
+ 11814 1
= 16354 17
imp 16355 89
all 16356
imp 16357 89
= 16354 5
imp 16359 89
all 16360
imp 16361 89
imp 108 16362
imp 16358 16363
all 16364
spec 125 14150 1280
spec 16365 6 16366
spec 16353 14182 16367
= 14150 6
imp 14154 16351
spec 110 14150 1280
spec 16370 6 16371
subst 15971 6 2583 14171 15973
subst 14154 2583 6 16373 14151
mp 16369 16372 16374
mp 16342 16368 16375
= 7 14150
imp 16377 89
all 16378
imp 16379 89
= 721 168
imp 16381 89
all 16382
imp 16383 89
imp 186 7250
imp 16384 16385
spec 7263 193 7264
spec 16386 14182 16387
mp 173 16388 1280
= 193 14182
imp 14181 186
spec 110 193 1280
spec 16391 14182 16392
subst 14185 14182 287 14184 14199
subst 14181 287 14182 16394 14201
mp 16390 16393 16395
mp 16380 16389 16396
mp 16338 16376 16397
mp 16325 16334 16398
intro 16399
gen 16400
gen 16401
mp 324 16320 16402
intro 16403
= 4838 404
imp 16405 89
all 16406
imp 16407 89
* 112 64
= 16409 69
spec 16406 64 1280
* 127 5035
= 16412 1
* 309 5
* 12442 17
= 16415 5133
refl 16414
law 16417
subst 16416 309 17 1280 16418
= 1 16415
spec 4823 1 4824
spec 12477 5 16421
subst 16420 16414 16409 16422 16418
subst 16413 16414 69 16419 16423
mp 16410 16411 16424
intro 16425
mp 16408 1280 16426
intro 16427
gen 16428
mp 312 1280 16429
intro 16430
dne 16431
intro 16432
gen 16433
gen 16434
gen 16435
mp 321 16404 16436
intro 16437
+ 13710 1
= 16439 69
imp 16440 89
all 16441
imp 16442 89
= 287 13710
imp 16444 89
all 16445
imp 16446 89
= 16439 5
imp 16448 89
all 16449
imp 16450 89
imp 16451 300
imp 16447 16452
spec 16077 13710 16078
spec 16453 59 16454
= 51 13710
= 51 1
imp 16457 300
spec 110 51 1280
spec 16458 13710 16459
= 1 13710
refl 13710
law 16462
subst 16461 13710 51 13725 16463
mp 16456 16460 16464
mp 16447 16455 16465
= 16439 148
imp 16467 89
all 16468
imp 16469 89
imp 300 16470
imp 549 16471
= 11199 12442
imp 16473 89
all 16474
imp 16475 89
imp 108 16476
imp 415 16477
all 16478
spec 11214 5 11215
spec 16479 51 16480
spec 16472 1 16481
mp 296 16482 1280
mp 300 16483 1280
mp 16443 16466 16484
intro 16485
intro 16486
gen 16487
gen 16488
mp 308 16438 16489
intro 16490
imp 97 291
spec 175 0 1280
spec 16492 1 16493
mp 97 16494 13199
gen 16495
mp 292 16491 16496
intro 16497
= 51 225
imp 16499 89
all 16500
imp 16501 89
imp 16502 89
imp 223 16503
imp 16504 89
= 51 244
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
imp 242 16510
imp 16511 89
= 51 263
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
imp 261 16517
imp 16518 89
imp 16512 16519
imp 236 16520
all 16521
all 16522
imp 16505 89
imp 16523 16524
imp 16525 89
imp 16526 89
imp 16505 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
spec 284 51 1280
s 13710
= 217 16534
imp 16535 89
all 16536
imp 16537 89
* 1 16534
+ 16539 51
= 51 16540
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
imp 16538 16545
imp 16546 89
* 168 51
s 16548
= 7 16549
imp 16550 89
all 16551
imp 16552 89
* 1 16549
+ 16554 5
= 51 16555
imp 16556 89
all 16557
imp 16558 89
imp 16559 89
imp 16553 16560
imp 16561 89
* 255 51
s 16563
= 254 16564
imp 16565 89
all 16566
imp 16567 89
* 1 16564
+ 16569 252
= 51 16570
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
imp 16568 16575
imp 16576 89
imp 16562 16577
imp 236 16578
all 16579
all 16580
imp 16547 89
imp 16581 16582
imp 16583 89
imp 16584 89
imp 16547 16585
imp 16586 89
spec 16530 51 1280
+ 216 0
= 16589 16534
spec 16536 0 1280
= 16589 1
+ 51 51
= 1 16534
= 16534 1
= 1 16593
= 16593 1
+ 51 0
s 16598
= 16599 193
add0 51
law 16601
refl 16599
law 16603
subst 16600 16598 51 16602 16604
addS 51 0
law 16606
subst 16597 16599 216 16605 16607
refl 16593
law 16609
subst 16596 16593 216 16608 16610
= 16534 193
refl 16534
law 16613
subst 16612 13710 51 13725 16614
subst 16595 216 16593 16611 16615
subst 16594 16534 16593 16616 16614
+ 16593 0
add0 16593
law 16619
= 16589 14187
refl 16589
law 16622
subst 16621 216 16593 16611 16623
subst 16592 16618 16593 16620 16624
subst 16592 16593 16534 16617 16625
mp 16590 16591 16626
intro 16627
mp 16538 1280 16628
* 0 16534
+ 16630 51
= 51 16631
spec 16542 0 1280
= 1 16631
= 16631 1
+ 0 51
spec 3 51 1280
= 16631 14182
= 16630 1
* 0 16593
spec 49 16593 1280
= 16630 48
refl 16630
law 16643
subst 16642 16534 16593 16616 16644
subst 16639 16640 0 16641 16645
refl 16631
law 16647
subst 16638 16630 0 16646 16648
subst 16635 16636 51 16637 16649
subst 16634 16631 51 16650 16648
mp 16632 16633 16651
intro 16652
mp 16544 16629 16653
intro 16654
mp 16547 1280 16655
mp 16581 1280 9637
mp 16547 16657 16655
intro 16658
mp 16584 16656 16659
intro 16660
mp 16587 16588 16661
intro 16662
mp 16532 16533 16663
intro 16664
mp 286 16498 16665
intro 16666
spec 7263 1 7264
spec 13193 5 16668
spec 8502 1 8503
mp 108 16670 1280
mp 187 16671 1280
mp 186 16669 16672
mp 204 16673 1280
mp 9618 9619 16674
intro 16675
dne 16676
intro 16677
intro 16678
gen 16679
gen 16680
mp 215 16667 16681
intro 16682
mp 192 15702 1280
= 618 112
imp 16685 89
all 16686
imp 16687 89
spec 16686 1 1280
+ 617 5
= 16690 1
= 1 133
refl 135
law 16693
subst 16692 135 17 1280 16694
subst 6931 17 135 16695 6939
= 16690 128
+ 51 9374
+ 112 193
+ 127 6
= 1 16700
= 16700 1
+ 112 287
+ 127 2583
= 16704 1
+ 51 113
+ 51 3154
= 16707 287
spec 12033 1 12034
refl 16706
law 16710
subst 16708 113 9374 16709 16711
+ 127 287
+ 51 128
= 16713 16714
spec 12045 51 12046
spec 16715 1 16716
subst 16705 16706 16698 16712 16717
= 16700 128
refl 16699
law 16720
subst 16719 193 287 14201 16721
subst 16702 16703 16698 16718 16722
subst 16701 16699 16698 16723 16721
+ 12386 1
+ 11792 5
= 16726 1
+ 11792 1
= 16728 16714
spec 2587 112 2588
spec 16729 1 16730
subst 16727 16706 16698 16712 16731
= 16690 13
refl 721
law 16734
subst 16733 354 12386 12593 16735
subst 16691 16725 16698 16732 16736
subst 16691 16698 16699 16724 16737
subst 16697 193 5 14941 16738
subst 16691 135 17 16696 16739
mp 13188 16689 16740
intro 16741
mp 16688 1280 16742
intro 16743
gen 16744
mp 196 16684 16745
intro 16746
dne 16747
mp 13191 1280 16748
intro 16749
= 112 113
= 1 12579
refl 14157
law 16753
subst 16752 14157 17 14569 16754
subst 16751 0 1 15709 16755
subst 7546 25 5 1280 16756
mp 37 1280 16757
intro 16758
dne 16759
mp 13191 1280 16760
intro 16761
mp 192 16750 16762
intro 16763
dne 16764
mp 13191 1280 16765
intro 16766
gen 16767
mp 107 1280 16768
intro 16769
dne 16770
intro 16771
intro 16772
gen 16773
gen 16774
mp 211 16683 16775
intro 16776
imp 186 89
= 8 168
imp 16779 89
all 16780
imp 16781 89
imp 16778 16782
all 16783
imp 206 16784
all 16785
imp 97 89
imp 16787 16043
all 16788
ind 206
mp 97 1280 13199
intro 16791
dne 16792
intro 16793
gen 16794
mp 16789 16790 16795
= 25 354
imp 16797 89
all 16798
imp 16799 89
spec 175 1 1280
spec 174 17 16801
imp 16104 419
spec 16803 1 1280
= 618 6
imp 16805 89
all 16806
imp 16807 89
imp 691 16808
spec 175 17 1280
spec 16809 1 16810
mp 121 16811 1280
subst 7260 193 5 14941 16812
mp 13191 1280 16813
intro 16814
mp 343 16804 16815
mp 335 16802 16816
subst 16100 193 5 14941 16817
mp 16800 1280 16818
intro 16819
gen 16820
mp 196 16684 16821
intro 16822
dne 16823
mp 16782 1280 16824
intro 16825
spec 97 6 1280
subst 16026 0 1 15709 16827
mp 16782 1280 16828
intro 16829
mp 192 16826 16830
intro 16831
dne 16832
intro 16833
gen 16834
intro 16835
gen 16836
mp 16786 16796 16837
mp 207 16777 16838
intro 16839
= 193 0
imp 16841 89
= 6 193
imp 16843 89
all 16844
imp 16845 89
imp 16842 16846
imp 198 16847
all 16848
= 0 0
imp 16850 89
= 0 193
imp 16852 89
all 16853
imp 16854 89
imp 16851 16855
ind 198
refl 0
law 16858
mp 16850 1280 16859
intro 16860
dne 16861
intro 16862
mp 16856 16857 16863
= 193 193
spec 16844 1 1280
refl 193
law 16867
mp 16865 16866 16868
intro 16869
intro 16870
intro 16871
gen 16872
mp 16849 16864 16873
mp 199 16840 16874
intro 16875
mp 186 16669 1280
spec 110 1 1280
spec 109 5 16878
subst 8537 5 1 1280 8539
mp 6754 16879 16880
mp 204 16877 16881
mp 9618 9619 16882
intro 16883
intro 16884
gen 16885
gen 16886
mp 190 16876 16887
intro 16888
nz 1
law 16890
+ 5 193
= 16892 14155
+ 1 6
= 16894 14187
= 6 0
imp 16895 16896
+ 1 168
= 16898 13
= 168 5
imp 16899 16900
all 16901
spec 46 193 1280
spec 16902 0 16903
spec 16897 5 16904
+ 17 6
= 16906 1
= 1 14157
refl 14155
law 16909
subst 16908 14155 5 14161 16910
subst 14133 5 14155 16911 1280
+ 17 2583
= 16913 1
+ 17 287
= 16915 14143
spec 11888 51 11889
spec 16916 1 16917
subst 16914 2585 14130 14141 16918
= 16906 25
refl 16892
law 16921
subst 16920 193 287 14201 16922
subst 16907 13047 14130 16919 16923
subst 16907 14130 7 14176 16924
subst 16907 7 14155 16912 16925
mp 16893 16905 16926
mp 16841 16891 16927
mp 89 1280 16928
intro 16929
gen 16930
mp 179 1280 16931
intro 16932
dne 16933
intro 16934
gen 16935
mp 182 16889 16936
intro 16937
spec 16382 1 1280
+ 354 5
= 16940 193
= 1 135
refl 25
law 16943
subst 16942 25 5 1280 16944
subst 8537 5 25 16945 8539
= 16940 1
+ 51 42
s 25
s 135
= 1 16950
= 16950 1
+ 42 51
+ 5 112
+ 16954 51
= 16955 1
+ 1 14134
spec 13048 17 13050
+ 1 14152
+ 5 12575
= 16960 8
refl 16959
law 16962
subst 16961 14152 14134 14564 16963
+ 16954 1
= 16965 11886
spec 22 17 11604
spec 16966 51 16967
subst 16956 16959 16957 16964 16968
subst 16956 16957 16948 16958 16969
s 42
= 1 16955
+ 42 0
s 16973
+ 16954 0
s 16975
= 16976 193
add0 42
law 16978
refl 16974
law 16980
subst 16977 16973 42 16979 16981
addS 42 0
law 16983
subst 16956 16974 16971 16982 16984
refl 16953
law 16986
subst 16972 16953 16971 16985 16987
= 16950 193
spec 9375 1 9376
refl 16949
law 16991
subst 16989 25 42 16990 16992
subst 16952 16971 16953 16988 16993
subst 16952 16953 16948 16970 16994
subst 16951 16949 16948 16995 16992
+ 12386 5
= 16997 1
+ 51 135
= 16999 287
refl 14143
law 17001
subst 17000 25 42 16990 17002
= 16725 16706
spec 2587 17 2588
spec 17004 1 17005
subst 16998 14143 16948 17003 17006
= 16940 13
refl 169
law 17009
subst 17008 168 14134 14579 17010
subst 16947 14142 16948 17007 17011
subst 16947 16948 16949 16996 17012
subst 16941 25 5 16946 17013
mp 170 16939 17014
intro 17015
mp 16384 1280 17016
intro 17017
gen 17018
mp 107 1280 17019
intro 17020
dne 17021
intro 17022
gen 17023
gen 17024
mp 176 16938 17025
intro 17026
spec 130 1 1280
+ 113 5
= 17029 18
= 3155 113
= 3154 112
imp 17031 17032
= 9052 8
= 9051 5
imp 17034 17035
all 17036
spec 40 113 1280
spec 17037 17 17038
spec 17033 5 17039
+ 3154 17
= 17041 1
+ 1 16954
+ 133 5
= 1 17044
= 17044 1
+ 17 127
+ 17047 5
= 17048 1
+ 5 9374
spec 32 112 11904
+ 17 3154
= 17052 25
refl 11886
law 17054
subst 17053 113 9374 16709 17055
+ 17047 1
+ 17 128
= 17057 17058
spec 11563 112 11564
spec 17059 1 17060
subst 17049 11886 17050 17056 17061
subst 17049 17050 17043 17051 17062
= 17044 13
spec 12033 5 12034
refl 159
law 17066
subst 17064 135 16954 17065 17067
subst 17046 16965 17043 17063 17068
subst 17045 159 17043 17069 17067
+ 9374 5
+ 5 127
+ 17072 17
= 17073 1
+ 1 135
+ 5 133
= 17076 8
refl 17075
law 17078
subst 17077 135 16954 17065 17079
+ 17072 1
= 17081 12053
spec 22 112 11604
spec 17082 5 17083
subst 17074 17075 17043 17080 17084
= 17041 42
refl 17029
law 17087
subst 17086 113 9374 16709 17088
subst 17042 17071 17043 17085 17089
subst 17042 17043 159 17070 17090
subst 17042 159 18 1280 17091
mp 17030 17040 17092
mp 114 17028 17093
intro 17094
mp 132 1280 17095
intro 17096
gen 17097
mp 162 1280 17098
intro 17099
dne 17100
intro 17101
gen 17102
gen 17103
gen 17104
mp 167 17027 17105
intro 17106
+ 4827 1
= 17108 146
imp 17109 89
all 17110
imp 17111 89
+ 4829 1
= 17113 4827
imp 17114 89
all 17115
imp 17116 89
+ 4323 4838
+ 4827 17118
= 17119 146
spec 17115 17118 1280
+ 4370 64
+ 4829 17122
= 17123 3102
= 1 11460
refl 531
law 17126
subst 17125 531 127 1280 17127
subst 6411 127 531 17128 6550
* 11460 5
+ 4370 17130
+ 4829 17131
* 11460 1
= 17132 17133
= 1 3154
refl 113
law 17136
subst 17135 113 17 1280 17137
subst 6931 17 113 17138 6939
= 17132 1
+ 4323 4325
+ 4888 17141
+ 64 17142
* 531 113
* 11460 3154
= 1 17145
= 17145 1
+ 5 420
* 17148 9374
+ 17 568
* 17150 17072
= 17151 1
+ 64 4323
+ 4888 4325
+ 17153 17154
+ 5035 4370
+ 4890 4342
+ 17156 17157
= 17158 1
+ 4323 17154
+ 64 17160
+ 4370 17157
+ 5035 17162
= 17163 5122
+ 4370 11535
+ 4890 13583
= 17165 17166
spec 14623 4888 14624
spec 17167 4325 17168
refl 17161
law 17170
subst 17164 17160 17142 17169 17171
+ 17156 1
+ 5035 13583
= 17173 17174
spec 6051 4323 6052
spec 17175 17154 17176
subst 17159 17161 17143 17172 17177
* 5 9374
* 420 9374
+ 17179 17180
* 17 17072
* 568 17072
+ 17182 17183
= 17184 1
+ 17153 17180
+ 17156 17183
= 17187 17173
= 17183 1
+ 4897 4827
+ 4899 4829
= 17191 1
+ 4888 4827
+ 4890 4829
= 17194 11535
refl 17193
law 17196
subst 17195 4827 4325 4832 17197
+ 1 4829
= 17191 17199
refl 17190
law 17201
subst 17200 4897 4888 4903 17202
subst 17192 17193 17154 17198 17203
* 568 8
+ 4899 3046
= 17205 17206
spec 4978 1 4979
spec 17207 112 17208
subst 17189 17190 17154 17204 17209
refl 17186
law 17211
subst 17188 17180 17154 17210 17212
+ 1 17183
= 17184 17214
= 17182 1
+ 59 4323
+ 69 4370
= 17218 14443
refl 17217
law 17220
subst 17219 59 64 5136 17221
spec 72 112 5571
subst 17216 17217 17153 17222 17223
refl 17181
law 17225
subst 17215 17179 17153 17224 17226
subst 17185 17186 17155 17213 17227
* 17150 1
+ 70 3046
= 17229 17230
spec 5170 420 5171
spec 17231 9374 17232
subst 17152 17181 17155 17228 17233
subst 17152 17155 17143 17178 17234
* 17148 113
* 17150 3154
= 17237 17229
refl 17236
law 17239
subst 17238 113 9374 16709 17240
* 1 3154
= 17145 17242
spec 2689 5 2690
refl 17144
law 17245
subst 17243 531 17148 17244 17246
subst 17147 17236 17149 17241 17247
subst 17147 17149 17143 17235 17248
subst 17146 17144 17143 17249 17246
+ 4888 4323
+ 64 17251
+ 4325 17252
+ 4890 4370
+ 5035 17254
+ 4342 17255
= 17256 1
+ 4325 17251
+ 64 17258
+ 4342 17254
+ 5035 17260
= 17261 5122
= 17260 1
+ 4325 4323
+ 4888 17264
+ 4342 4370
+ 4890 17266
= 17267 11535
+ 4342 1
+ 1 4342
= 17269 17270
spec 15 4325 1280
spec 17271 4323 17272
refl 17265
law 17274
subst 17268 17264 17141 17273 17275
+ 4342 11535
+ 4890 17269
= 17277 17278
+ 4364 8
+ 4364 1
+ 5 17281
= 17280 17282
all 17283
spec 34 4325 1280
spec 17284 4888 17285
spec 17279 4323 17286
subst 17263 17265 17142 17276 17287
refl 17259
law 17289
subst 17262 17258 17142 17288 17290
+ 4342 5122
+ 5035 17269
= 17292 17293
spec 17284 64 17285
spec 17294 17251 17295
subst 17257 17259 17143 17291 17296
* 531 1
+ 4323 17298
+ 4325 17299
+ 4342 17131
= 17301 17269
= 17131 1
+ 64 4888
+ 4323 17304
+ 5035 4890
+ 4370 17306
= 17307 1
+ 4323 4888
+ 64 17309
+ 4370 4890
+ 5035 17311
= 17312 5122
spec 14444 4888 14445
refl 17310
law 17315
subst 17313 17309 17251 17314 17316
+ 4370 5122
= 17318 17174
spec 14623 64 14624
spec 17319 4888 17320
subst 17308 17310 17252 17317 17321
= 17131 13583
= 17130 1
* 17148 1
* 17150 5
= 17326 1
+ 59 4897
+ 69 4899
= 17329 1
+ 64 4897
+ 5035 4899
= 17332 5122
refl 17331
law 17334
subst 17333 4897 4888 4903 17335
= 17329 5585
refl 17328
law 17338
subst 17337 59 64 5136 17339
subst 17330 17331 17304 17336 17340
spec 17231 1 17232
subst 17327 17328 17304 17341 17342
= 17130 64
refl 17298
law 17345
subst 17344 531 17148 17244 17346
subst 17324 17325 17304 17343 17347
refl 17299
law 17349
subst 17323 17298 17304 17348 17350
subst 17303 17305 17252 17322 17351
refl 17300
law 17353
subst 17302 17299 17252 17352 17354
+ 1 17131
= 17132 17356
+ 4827 17299
refl 17358
law 17359
subst 17357 4827 4325 4832 17360
subst 17140 17300 17253 17355 17361
subst 17140 17253 17143 17297 17362
subst 17140 17143 17144 17250 17363
subst 17134 113 17 17139 17364
subst 17124 531 127 17129 17365
mp 17120 17121 17366
intro 17367
mp 17117 1280 17368
intro 17369
gen 17370
mp 116 1280 17371
intro 17372
dne 17373
mp 17112 1280 17374
intro 17375
gen 17376
mp 131 1280 17377
intro 17378
dne 17379
intro 17380
intro 17381
gen 17382
gen 17383
gen 17384
gen 17385
mp 158 17107 17386
intro 17387
+ 875 1
= 17389 133
imp 17390 89
all 17391
imp 17392 89
+ 7803 1
= 17394 875
imp 17395 89
all 17396
imp 17397 89
+ 875 8
= 17399 133
spec 17396 8 1280
+ 7803 18
= 17402 9374
+ 11460 1
= 17402 17404
= 17402 1
+ 112 420
+ 5 17407
+ 1 17408
+ 531 113
+ 11460 3154
= 1 17411
= 17411 1
+ 17148 9374
+ 17150 17072
= 17415 1
+ 1 17407
+ 5 17417
spec 32 17407 11904
+ 420 9374
+ 5 17420
+ 568 17072
+ 17 17422
= 17423 25
= 17422 1
+ 1 875
+ 5 7803
= 17427 8
spec 2689 112 2690
refl 17426
law 17430
subst 17428 875 17407 17429 17431
+ 568 8
+ 5 994
= 17433 17434
spec 2549 1 2550
spec 17435 112 17436
subst 17425 17426 17417 17432 17437
refl 17421
law 17439
subst 17424 17420 17417 17438 17440
+ 17150 1
+ 17 994
= 17442 17443
spec 11563 420 11564
spec 17444 9374 17445
subst 17416 17421 17418 17441 17446
subst 17416 17418 17409 17419 17447
+ 17148 113
+ 17150 3154
= 17450 17442
refl 17449
law 17452
subst 17451 113 9374 16709 17453
+ 1 3154
= 17411 17455
refl 17410
law 17457
subst 17456 531 17148 17244 17458
subst 17413 17449 17414 17454 17459
subst 17413 17414 17409 17448 17460
subst 17412 17410 17409 17461 17458
+ 17407 13
+ 127 568
+ 17464 11613
= 17465 1
+ 1 17148
+ 112 17467
+ 5 17150
+ 127 17469
= 17470 1
+ 112 17148
+ 1 17472
+ 127 17150
+ 5 17474
= 17475 8
+ 127 25
= 17477 17058
spec 12045 5 12046
spec 17478 420 17479
refl 17473
law 17481
subst 17476 17472 17408 17480 17482
spec 12054 17148 12055
subst 17471 17473 17409 17483 17484
+ 420 13
+ 112 17486
+ 568 11613
+ 127 17488
= 17489 128
= 17488 1
+ 1 531
+ 5 11460
= 17493 8
refl 17492
law 17495
subst 17494 531 17148 17244 17496
spec 17435 5 17436
subst 17491 17492 17467 17497 17498
refl 17487
law 17500
subst 17490 17486 17467 17499 17501
+ 17464 1
+ 127 994
= 17503 17504
+ 531 1
= 17506 12042
all 17507
spec 23 112 1280
spec 17508 420 17509
spec 17505 13 17510
subst 17466 17487 17468 17502 17511
subst 17466 17468 17409 17485 17512
+ 17407 8
+ 17464 18
= 17515 17503
refl 17514
law 17517
subst 17516 8 13 11846 17518
+ 1 18
= 17402 17520
refl 17399
law 17522
subst 17521 875 17407 17429 17523
subst 17406 17514 17463 17519 17524
subst 17406 17463 17409 17513 17525
subst 17406 17409 17410 17462 17526
subst 17405 113 17 17139 17527
subst 17403 531 127 17129 17528
mp 17400 17401 17529
intro 17530
mp 17398 1280 17531
intro 17532
gen 17533
mp 116 1280 17534
intro 17535
dne 17536
mp 17393 1280 17537
intro 17538
gen 17539
mp 131 1280 17540
intro 17541
dne 17542
intro 17543
intro 17544
gen 17545
gen 17546
gen 17547
gen 17548
mp 145 17388 17549
intro 17550
= 3156 17
spec 16297 8 1280
+ 420 18
= 17554 1
= 17554 13
= 1 9051
subst 17557 3154 112 1280 9185
refl 112
law 17559
subst 13386 112 3154 17558 17560
+ 1 17072
+ 9051 5
= 1 17563
= 17563 1
+ 9371 5
= 17566 1
+ 5 6526
spec 32 127 11904
+ 17 531
= 17570 25
spec 6031 1 6032
refl 12053
law 17573
subst 17571 128 6526 17572 17574
+ 9371 1
+ 17 6029
= 17576 17577
spec 11563 127 11564
spec 17578 1 17579
subst 17567 12053 17568 17575 17580
subst 17567 17568 17562 17569 17581
= 17563 13
spec 6031 5 6032
refl 3155
law 17585
subst 17583 3154 17072 17584 17586
subst 17565 17081 17562 17582 17587
subst 17564 3155 17562 17588 17586
+ 127 13
+ 420 11613
= 17591 1
+ 5 9051
= 17593 8
refl 17455
law 17595
subst 17594 3154 17072 17584 17596
all 17435
spec 34 127 1280
spec 17598 1 17599
spec 12044 5 17600
subst 17592 17455 17562 17597 17601
= 17554 6029
refl 3156
law 17604
subst 17603 8 13 11846 17605
subst 17555 17590 17562 17602 17606
subst 17555 17562 3155 17589 17607
subst 17556 3154 112 17561 17608
subst 17555 113 17 17139 17609
mp 17552 17553 17610
intro 17611
mp 16299 1280 17612
intro 17613
gen 17614
mp 116 1280 17615
intro 17616
dne 17617
mp 11127 1280 17618
intro 17619
gen 17620
mp 116 1280 17621
intro 17622
dne 17623
intro 17624
intro 17625
gen 17626
gen 17627
gen 17628
mp 126 17551 17629
intro 17630
= 14155 1
spec 106 0 1280
= 14157 1
subst 17634 5 1 1280 14161
mp 17632 17633 17635
intro 17636
intro 17637
gen 17638
gen 17639
mp 111 17631 17640
intro 17641
= 14182 193
spec 100 51 1280
= 1 6
subst 17645 193 287 14201 16868
subst 14186 287 193 17646 14184
mp 17643 17644 17647
intro 17648
gen 17649
mp 103 17642 17650
intro 17651
spec 95 1 1280
spec 3 1 1280
mp 3 17653 17654
intro 17655
gen 17656
mp 98 17652 17657
intro 17658
= 14187 1
spec 90 0 1280
mp 17660 17661 14191
intro 17662
gen 17663
mp 93 17659 17664
intro 17665
* 69 193
* 5 193
* 17 17668
= 17667 17669
imp 84 17670
all 17671
* 59 0
* 1 0
* 5 17674
= 17673 17675
ind 84
* 69 0
= 17678 1
* 5 0
* 17 0
= 17681 70
= 1 17680
mul0 1
law 17684
refl 17674
law 17686
subst 17683 17674 0 17685 17687
refl 17680
law 17689
subst 17682 0 17674 17688 17690
= 1 17681
mul0 5
law 17693
subst 17692 17680 0 17694 17690
subst 15703 17680 17675 17691 17695
mul0 59
law 17697
subst 17679 0 17675 17696 17698
mp 17676 17677 17699
* 404 6
= 17701 1
+ 82 69
* 404 5
+ 17704 404
= 17705 1
+ 83 69
+ 14864 404
= 17708 1
+ 59 5
* 17 17710
+ 69 17
* 112 17712
= 17713 309
* 17 6
= 1 17715
mulS 5 1
law 17717
refl 17668
law 17719
subst 17716 17668 17710 17718 17720
refl 17711
law 17722
subst 17714 17710 17668 17721 17723
= 1 17713
+ 69 1
* 112 17726
+ 14864 309
= 17727 17728
spec 12445 59 12446
spec 17729 5 17730
subst 17725 17711 17707 17731 17723
subst 17709 17711 17669 17724 17732
= 17705 13935
refl 17703
law 17735
subst 17734 82 83 1280 17736
subst 17706 17707 17669 17733 17737
mulS 69 1
law 17739
subst 17702 17703 17669 17738 17740
intro 17741
gen 17742
mp 17672 17700 17743
gen 17744
gen 17745
mp 87 17666 17746
intro 17747
* 1405 5
= 17749 1
* 1 18
* 5 1405
= 17752 1
+ 5133 64
+ 4323 5035
= 17755 1
+ 70 64
+ 148 5035
+ 148 1
= 17758 17759
spec 66 1 1280
spec 65 5 17761
refl 17757
law 17763
subst 17760 64 59 17762 17764
+ 1 5035
= 17755 17766
spec 65 17 17761
refl 17754
law 17769
subst 17767 5133 70 17768 17770
subst 17756 17757 77 17765 17771
* 5 113
+ 4323 59
= 17773 17774
spec 73 17 11704
spec 17775 5 17776
subst 17753 17754 77 17772 17777
* 1405 1
* 1 1405
= 17779 17780
spec 66 18 1280
spec 17781 1 17782
subst 17750 17751 77 17778 17783
gen 17784
gen 17785
gen 17786
mp 81 17748 17787
intro 17788
* 17 16892
* 17 193
+ 69 17791
= 17790 17792
imp 72 17793
all 17794
* 5 14187
+ 59 17680
= 17796 17797
ind 72
* 17 14155
= 17800 1
= 69 1
+ 59 0
+ 69 0
= 17804 17726
refl 17803
law 17806
subst 17805 0 17680 17695 17807
= 1 17804
add0 59
law 17810
subst 17809 17803 59 17811 17807
subst 17802 17803 17797 17808 17812
= 17800 70
refl 17796
law 17815
subst 17814 14187 1 14191 17816
subst 17801 59 17797 17813 17817
mp 17798 17799 17818
* 112 16906
= 17820 1
* 17 9
s 18
* 112 17823
= 17824 1
+ 68 17
* 112 18
+ 17827 112
= 17828 1
+ 71 17
+ 404 148
+ 17831 112
= 17832 1
+ 70 17
+ 69 17834
+ 148 112
+ 404 17836
+ 404 1
= 17837 17838
* 112 6
= 1 17840
mulS 17 1
law 17842
refl 17791
law 17844
subst 17841 17791 17834 17843 17845
refl 17835
law 17847
subst 17839 17834 17791 17846 17848
+ 17831 1
+ 404 17759
= 17850 17851
+ 6226 5
+ 17853 1
+ 6226 8
= 17854 17855
all 17856
spec 23 69 1280
spec 17857 70 17858
spec 17852 17 17859
subst 17833 17835 17792 17849 17860
= 17828 9374
refl 17826
law 17863
subst 17862 68 71 1280 17864
subst 17829 17830 17792 17861 17865
mulS 17 8
law 17867
subst 17825 17826 17792 17866 17868
= 17820 309
addS 5 1
law 17871
refl 17790
law 17873
subst 17870 16892 9 17872 17874
subst 17821 17822 17792 17869 17875
intro 17876
gen 17877
mp 17795 17819 17878
gen 17879
gen 17880
mp 75 17789 17881
intro 17882
= 17668 15729
imp 65 17884
all 17885
= 17674 48
ind 65
= 17680 1
* 0 5
= 1 17890
spec 49 1 1280
refl 48
law 17893
subst 17891 48 0 17892 17894
subst 17889 0 48 17895 17685
mp 17887 17888 17896
= 17715 1
= 17712 1
+ 64 5
= 1 8518
spec 62 1 1280
spec 61 5 17902
refl 15729
law 17904
subst 17901 15729 17900 17903 17905
= 17712 42
refl 17710
law 17908
subst 17907 59 64 1280 17909
subst 17899 17900 15729 17906 17910
subst 17898 17710 15729 17911 17718
intro 17912
gen 17913
mp 17886 17897 17914
gen 17915
mp 67 17883 17916
intro 17917
* 6 193
+ 17668 193
= 17919 17920
imp 61 17921
all 17922
+ 17674 0
= 15852 17924
ind 61
= 15856 1
+ 17680 0
= 1 17928
add0 17674
law 17930
refl 17924
law 17932
subst 17929 17924 17674 17931 17933
subst 15703 17674 17924 17934 17688
subst 17927 0 17924 17935 15860
mp 17925 17926 17936
* 168 6
= 17938 1
+ 252 168
= 17940 1
+ 60 6
+ 69 5
+ 17943 168
= 17944 1
+ 60 5
s 17946
+ 17943 17
s 17948
= 17949 1
+ 17710 1
s 17951
+ 17712 5
s 17953
= 17954 1
+ 17710 193
+ 17712 6
= 17957 16894
refl 17956
law 17959
subst 17958 17710 17668 17721 17960
= 1 17957
addS 17710 1
law 17963
subst 17962 17956 17952 17964 17960
subst 17955 17956 17920 17961 17965
= 17949 193
+ 17943 1
+ 17726 5
= 17968 17969
+ 501 1
+ 17838 5
= 17971 17972
all 17973
spec 29 59 1280
spec 17974 1 17975
spec 17970 5 17976
refl 17947
law 17978
subst 17967 17946 17951 17977 17979
subst 17950 17952 17920 17966 17980
addS 60 5
law 17982
subst 17945 17947 17920 17981 17983
= 17940 16898
subst 17985 58 60 1280 15980
subst 17941 17942 17920 17984 17986
mulS 6 1
law 17988
subst 17939 15978 17920 17987 17989
intro 17990
gen 17991
mp 17923 17937 17992
gen 17993
mp 63 17918 17994
intro 17995
* 51 193
= 17997 193
imp 56 17998
all 17999
* 51 0
= 18001 0
ind 56
mul0 51
law 18004
mp 18002 18003 18005
* 51 6
= 18007 1
+ 55 51
+ 218 51
= 18010 1
+ 55 0
s 18012
+ 218 0
s 18014
= 18015 1
s 55
= 219 193
refl 18017
law 18019
subst 18018 55 1 1280 18020
= 18015 193
add0 55
law 18023
refl 18013
law 18025
subst 18022 18012 55 18024 18026
subst 18016 18017 193 18021 18027
addS 55 0
law 18029
subst 18011 18013 193 18028 18030
mulS 51 1
law 18032
subst 18008 18009 193 18031 18033
intro 18034
gen 18035
mp 18000 18006 18036
mp 57 17996 18037
intro 18038
= 11655 1
+ 17674 1
+ 17680 5
= 18042 1
= 18042 13
refl 18041
law 18045
subst 18044 17674 0 17685 18046
subst 18043 2 1 17654 18047
mulS 1 0
law 18049
subst 18040 18041 1 18048 18050
gen 18051
mp 54 18039 18052
intro 18053
* 0 193
= 18055 0
imp 49 18056
all 18057
* 0 0
= 18059 0
ind 49
mul0 0
law 18062
mp 18060 18061 18063
* 0 6
= 18065 1
+ 48 0
+ 17890 0
= 18068 1
add0 48
law 18070
subst 18069 48 0 1280 18071
mulS 0 1
law 18073
subst 18066 18067 0 18072 18074
intro 18075
gen 18076
mp 18058 18064 18077
mp 50 18054 18078
intro 18079
= 113 25
imp 18081 6928
= 128 8
= 127 5
imp 18083 18084
all 18085
spec 40 17 1280
spec 18086 5 18087
spec 18082 1 18088
= 135 1
= 16954 1
spec 14 5 14183
subst 18091 13 8 18092 1280
subst 18090 42 8 18093 16990
mp 36 18089 18094
intro 18095
gen 18096
gen 18097
gen 18098
mp 47 18080 18099
intro 18100
+ 17 193
= 18102 16892
imp 18103 37
imp 38 18104
all 18105
= 14155 14187
imp 18107 104
ind 38
subst 17634 14187 1 14191 1280
subst 6753 14155 1 18110 16911
intro 18111
mp 18108 18109 18112
= 16949 9
inj 25 8
law 18115
+ 112 6
= 18117 1
subst 18118 16892 9 17872 1280
= 1 18117
addS 17 1
law 18121
refl 18102
law 18123
subst 18120 18102 16949 18122 18124
subst 16952 18102 9 18119 18125
mp 18114 18116 18126
mp 36 1280 18127
intro 18128
intro 18129
gen 18130
mp 18106 18113 18131
gen 18132
gen 18133
mp 41 18101 18134
intro 18135
+ 112 18
= 18137 1
+ 1405 5
= 18139 1
+ 11613 1
+ 17 112
+ 18142 1
= 18143 12305
spec 11563 17 11564
spec 18144 1 18145
= 18139 13
spec 9375 5 9376
refl 19
law 18149
subst 18147 18 11613 18148 18150
subst 18140 18141 31 18146 18151
= 1 18139
+ 1405 1
= 18154 12304
spec 3158 5 3159
spec 18155 1 18156
subst 18153 19 20 18157 18150
subst 18138 19 31 18152 18158
gen 18159
gen 18160
gen 18161
mp 35 18136 18162
intro 18163
+ 17 13
+ 135 17
= 1 18166
spec 3158 1 3159
spec 11562 5 18168
refl 26
law 18170
subst 18167 26 18165 18169 18171
= 18137 113
refl 20
law 18174
subst 18173 8 13 11846 18175
subst 18138 18165 26 18172 18176
subst 18140 20 26 18177 18157
gen 18178
gen 18179
gen 18180
mp 30 18164 18181
intro 18182
+ 18 193
+ 17 16892
= 18184 18185
imp 21 18186
all 18187
+ 8 0
+ 5 14187
= 18189 18190
ind 21
+ 18 0
= 18193 1
= 18 25
= 1 14155
refl 14187
law 18197
subst 18196 14187 1 14191 18198
refl 8
law 18200
subst 18195 1 14187 18199 18201
add0 8
law 18203
subst 18194 8 18190 18202 18204
mp 18191 18192 18205
+ 1405 6
= 18207 1
s 19
s 18139
= 18210 1
s 20
s 18137
= 18213 1
+ 17 9
+ 112 17823
= 18216 113
= 1 16906
subst 18218 16892 9 17872 16922
refl 18215
law 18220
subst 18217 9 16892 18219 18221
= 1 18216
addS 17 8
law 18224
subst 18223 18215 18212 18225 18221
subst 18214 18215 18185 18222 18226
= 18210 193
refl 18209
law 18229
subst 18228 19 20 1280 18230
subst 18211 18212 18185 18227 18231
addS 18 1
law 18233
subst 18208 18209 18185 18232 18234
intro 18235
gen 18236
mp 18188 18206 18237
gen 18238
gen 18239
mp 24 18183 18240
intro 18241
= 16892 14125
imp 14 18243
all 18244
= 14187 2
ind 14
+ 0 5
= 1 18248
refl 2
law 18250
subst 18249 2 1 17654 18251
subst 17632 1 2 18252 14191
mp 18246 18247 18253
= 17823 1
s 13
= 1 14128
spec 11 1 1280
spec 10 5 18258
subst 18257 14125 18256 18259 14203
= 17823 193
refl 9
law 18262
subst 18261 8 13 1280 18263
subst 18255 18256 14125 18260 18264
subst 16907 9 14125 18265 17872
intro 18266
gen 18267
mp 18245 18254 18268
gen 18269
mp 16 18242 18270
intro 18271
+ 6 193
s 16892
= 18273 18274
imp 10 18275
all 18276
+ 193 0
= 18278 14188
ind 10
+ 6 0
= 18281 1
subst 16843 1 14187 18199 16868
add0 193
law 18284
subst 18282 193 14188 18283 18285
mp 18279 18280 18286
+ 168 6
= 18288 1
s 7
s 14131
= 18291 1
s 9
s 17823
= 18294 193
refl 18293
law 18296
subst 18295 9 16892 18219 18297
= 18291 193
refl 18290
law 18300
subst 18299 7 9 1280 18301
subst 18292 18293 18274 18298 18302
addS 6 1
law 18304
subst 18289 18290 18274 18303 18305
intro 18306
gen 18307
mp 18277 18287 18308
gen 18309
mp 12 18272 18310
intro 18311
+ 0 193
= 18313 193
imp 3 18314
all 18315
+ 0 0
= 18317 0
ind 3
add0 0
law 18320
mp 18318 18319 18321
+ 0 6
= 18323 1
s 2
s 18248
= 18326 193
refl 18325
law 18328
subst 18327 2 1 1280 18329
addS 0 1
law 18331
subst 18324 18325 193 18330 18332
intro 18333
gen 18334
mp 18316 18322 18335
mp 4 18312 18336"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((Nat.succ n1) + n2) = n0) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ n1)) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((Nat.succ n1) + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n1)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ n1)) → False)) → False) → ((n3 + n4) = 0)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ n0)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((Nat.succ n1) + n5) = (Nat.succ n0)) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n1)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * (n3 + n4)) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((Nat.succ n1) + n2) = n0) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ n1))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((Nat.succ n1) + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n1))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ n1))) → ((n3 + n4) = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ n0))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ n0)) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n0))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n1))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * (n3 + n4)) = n6))))))))))))))))))) :=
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
