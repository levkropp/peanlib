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
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
s 3
+ 9 1
= 10 0
imp 11 5
all 12
imp 13 5
z
= 1 15
imp 14 16
v n5
+ 18 3
v n6
= 19 20
s 15
s 22
+ 23 1
v n1
* 22 25
s 26
= 24 27
imp 28 5
all 29
imp 30 5
* 1 27
+ 32 22
= 0 33
imp 34 5
all 35
imp 36 5
imp 37 5
imp 31 38
imp 39 5
s 0
+ 41 1
v n11
= 42 43
imp 44 5
all 45
imp 46 5
s 25
+ 48 1
* 41 3
s 50
= 49 51
imp 52 5
all 53
imp 54 5
v n4
* 1 51
+ 57 25
= 56 58
imp 59 5
all 60
imp 61 5
imp 62 5
imp 55 63
imp 64 5
* 41 25
s 66
+ 67 1
s 41
* 69 3
s 70
= 68 71
imp 72 5
all 73
imp 74 5
* 1 71
+ 76 66
= 56 77
imp 78 5
all 79
imp 80 5
imp 81 5
imp 75 82
imp 83 5
imp 65 84
imp 47 85
all 86
all 87
s 18
+ 89 1
v n9
s 91
* 92 25
s 93
= 90 94
imp 95 5
all 96
imp 97 5
* 1 94
+ 99 18
= 0 100
imp 101 5
all 102
imp 103 5
imp 104 5
imp 98 105
imp 106 5
imp 107 5
imp 88 108
imp 109 5
imp 110 5
imp 40 111
imp 112 5
imp 113 5
all 114
imp 115 5
imp 116 5
all 117
imp 118 5
v n10
= 42 120
imp 121 5
all 122
imp 123 5
imp 124 85
all 125
all 126
s 56
+ 128 1
v n8
s 130
* 131 25
s 132
= 129 133
imp 134 5
all 135
imp 136 5
* 1 133
+ 138 56
= 0 139
imp 140 5
all 141
imp 142 5
imp 143 5
imp 137 144
imp 145 5
imp 146 5
imp 127 147
imp 148 5
imp 149 5
imp 40 150
imp 151 5
imp 152 5
all 153
imp 154 5
imp 155 5
all 156
imp 157 5
= 42 130
imp 159 5
all 160
imp 161 5
imp 162 85
all 163
all 164
s 20
* 166 25
s 167
= 10 168
imp 169 5
all 170
imp 171 5
* 1 168
+ 173 3
= 0 174
imp 175 5
all 176
imp 177 5
imp 178 5
imp 172 179
imp 180 5
imp 181 5
imp 165 182
imp 183 5
imp 184 5
imp 40 185
imp 186 5
imp 187 5
all 188
imp 189 5
imp 190 5
all 191
imp 192 5
* 25 1
* 194 56
= 195 0
imp 196 5
imp 193 197
imp 198 5
imp 199 5
imp 158 200
imp 201 5
imp 202 5
imp 119 203
imp 204 5
imp 205 5
imp 21 206
imp 207 5
imp 208 5
all 209
imp 210 5
imp 211 5
all 212
imp 213 5
imp 214 5
all 215
imp 216 5
imp 217 5
all 218
imp 219 5
imp 8 220
imp 221 5
imp 17 222
imp 223 5
+ 22 1
= 225 25
imp 226 5
all 227
imp 228 5
imp 224 229
imp 8 230
all 231
all 232
all 233"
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
= 721 219
imp 875 89
all 876
imp 877 89
+ 224 112
= 17 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 878 884
imp 885 89
imp 886 89
imp 274 887
imp 888 89
imp 889 89
imp 232 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
= 1 51
imp 898 899
all 900
= 721 842
imp 902 89
all 903
imp 904 89
+ 847 112
= 17 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 905 911
imp 912 89
imp 913 89
imp 836 914
imp 915 89
imp 916 89
imp 232 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 922 89
all 923
imp 924 89
= 169 575
imp 926 89
all 927
imp 928 89
imp 929 271
all 930
all 931
* 619 5
s 933
= 721 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 112
= 17 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 89
imp 932 948
imp 949 89
imp 950 89
imp 232 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
* 168 1
= 5 960
imp 961 89
imp 959 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 925 967
all 968
all 969
imp 828 300
all 971
all 972
= 618 934
imp 974 89
all 975
imp 976 89
+ 939 127
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 932 986
imp 987 89
imp 988 89
imp 232 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 959 104
imp 997 998
all 999
all 1000
all 1001
s 575
+ 1003 1
= 1004 568
imp 1005 89
all 1006
imp 1007 89
= 127 0
imp 1008 1009
+ 568 1
= 1011 575
imp 1012 89
all 1013
imp 1014 89
+ 779 112
v n10
= 1016 1017
v n15
= 169 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 271
all 1024
all 1025
+ 619 1
v n13
s 1028
* 1029 5
s 1030
= 1027 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 420
= 17 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
imp 1044 89
imp 1026 1045
imp 1046 89
imp 1047 89
imp 232 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
v n14
= 169 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 271
all 1062
all 1063
v n12
s 1065
* 1066 5
s 1067
= 618 1068
imp 1069 89
all 1070
imp 1071 89
* 1 1068
+ 1073 127
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1072 1079
imp 1080 89
imp 1081 89
imp 1064 1082
imp 1083 89
imp 1084 89
imp 232 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
= 169 746
imp 1094 89
all 1095
imp 1096 89
imp 1097 271
all 1098
all 1099
* 829 5
s 1101
= 721 1102
imp 1103 89
all 1104
imp 1105 89
* 1 1102
+ 1107 112
= 17 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1106 1113
imp 1114 89
imp 1115 89
imp 1100 1116
imp 1117 89
imp 1118 89
imp 232 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
* 59 746
= 1128 17
imp 1129 89
imp 1127 1130
imp 1131 89
imp 1132 89
imp 1093 1133
imp 1134 89
imp 1135 89
imp 1056 1136
imp 1137 89
imp 1138 89
imp 1018 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1015 1153
imp 1154 89
imp 1010 1155
imp 1156 89
+ 420 112
= 1158 568
v n11
= 169 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 271
all 1165
all 1166
s 779
* 1168 5
s 1169
= 1027 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 420
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1167 1184
imp 1185 89
imp 1186 89
imp 232 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
= 169 1017
imp 1196 89
all 1197
imp 1198 89
imp 1199 271
all 1200
all 1201
s 746
* 1203 5
s 1204
= 618 1205
imp 1206 89
all 1207
imp 1208 89
* 1 1205
+ 1210 127
= 17 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1209 1216
imp 1217 89
imp 1218 89
imp 1202 1219
imp 1220 89
imp 1221 89
imp 232 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
* 59 127
= 1231 17
imp 1127 1232
imp 1230 1233
imp 1195 1234
imp 1159 1235
imp 1157 1236
all 1237
all 1238
all 1239
all 1240
all 1241
all 1242
all 1243
hyp
= 169 779
imp 1246 89
all 1247
imp 1248 89
imp 1249 271
all 1250
all 1251
* 1003 5
s 1253
= 721 1254
imp 1255 89
all 1256
imp 1257 89
* 1 1254
+ 1259 112
= 17 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1258 1265
imp 1266 89
imp 1267 89
imp 1252 1268
imp 1269 89
imp 1270 89
imp 232 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
spec 873 112 1245
imp 1127 89
all 1283
spec 873 17 1245
= 287 420
imp 1286 89
all 1287
imp 1288 89
= 0 127
imp 1290 89
= 2 420
imp 1292 89
all 1293
imp 1294 89
= 0 1
imp 1296 89
imp 1297 300
imp 97 1298
spec 210 0 1245
spec 1299 127 1300
spec 97 127 1245
mp 1295 1301 1302
= 17 0
= 0 17
imp 300 1297
spec 189 0 1245
spec 1306 17 1307
= 169 1065
imp 1309 89
all 1310
imp 1311 89
imp 1312 271
all 1313
all 1314
s 1017
* 1316 5
s 1317
= 721 1318
imp 1319 89
all 1320
imp 1321 89
* 1 1318
+ 1323 112
= 17 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1322 1329
imp 1330 89
imp 1331 89
imp 1315 1332
imp 1333 89
imp 1334 89
imp 232 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 300
spec 972 568 1245
spec 1344 17 1345
mp 1195 1346 1245
mp 549 1308 1347
= 1 112
refl 17
law 1350
subst 1349 17 0 1245 1351
mp 1305 1348 1352
intro 1353
= 112 1
= 82 0
= 1 420
refl 127
law 1358
subst 1357 127 0 1245 1359
* 69 0
= 1361 1
* 64 0
mul0 64
law 1364
* 1 0
= 1361 1366
* 1 17
= 70 1368
spec 66 5 1245
spec 1369 1 1370
* 59 0
refl 1372
law 1373
subst 1367 59 64 1371 1374
subst 1362 1363 0 1365 1375
subst 1356 0 127 1360 1376
* 69 420
= 1 1378
+ 1203 1
= 1380 575
imp 1381 89
all 1382
imp 1383 89
= 420 0
imp 1384 1385
+ 575 1
= 1387 746
imp 1388 89
all 1389
imp 1390 89
+ 1017 112
= 1392 1160
v n16
= 169 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 271
all 1399
all 1400
s 1057
* 1402 5
s 1403
= 1027 1404
imp 1405 89
all 1406
imp 1407 89
* 1 1404
+ 1409 420
= 17 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1408 1415
imp 1416 89
imp 1417 89
imp 1401 1418
imp 1419 89
imp 1420 89
imp 232 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
= 618 1031
imp 1430 89
all 1431
imp 1432 89
+ 1036 127
= 17 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1433 1439
imp 1440 89
imp 1441 89
imp 1026 1442
imp 1443 89
imp 1444 89
imp 232 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
* 59 779
= 1454 17
imp 1455 89
imp 1127 1456
imp 1457 89
imp 1458 89
imp 1453 1459
imp 1460 89
imp 1461 89
imp 1429 1462
imp 1463 89
imp 1464 89
imp 1393 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1391 1479
imp 1480 89
imp 1386 1481
imp 1482 89
+ 568 127
= 1484 575
+ 829 1
= 1486 1318
imp 1487 89
all 1488
imp 1489 89
+ 1323 568
= 17 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1490 1496
imp 1497 89
imp 1498 89
imp 1315 1499
imp 1500 89
imp 1501 89
imp 232 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
* 70 420
= 1511 112
imp 1279 1512
imp 1195 1513
imp 1510 1514
imp 1485 1515
imp 1483 1516
+ 1168 1
= 1518 746
imp 1519 89
all 1520
imp 1521 89
= 568 0
imp 1522 1523
+ 746 1
= 1525 779
imp 1526 89
all 1527
imp 1528 89
+ 1160 112
= 1530 1065
v n17
= 169 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 271
all 1537
all 1538
s 1019
* 1540 5
s 1541
= 1027 1542
imp 1543 89
all 1544
imp 1545 89
* 1 1542
+ 1547 420
= 17 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1546 1553
imp 1554 89
imp 1555 89
imp 1539 1556
imp 1557 89
imp 1558 89
imp 232 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
= 618 1404
imp 1568 89
all 1569
imp 1570 89
+ 1409 127
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1571 1577
imp 1578 89
imp 1579 89
imp 1401 1580
imp 1581 89
imp 1582 89
imp 232 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
* 59 1017
= 1592 17
imp 1593 89
imp 1127 1594
imp 1595 89
imp 1596 89
imp 1591 1597
imp 1598 89
imp 1599 89
imp 1567 1600
imp 1601 89
imp 1602 89
imp 1531 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1529 1617
imp 1618 89
imp 1524 1619
imp 1620 89
+ 575 420
= 1622 746
= 169 1028
imp 1624 89
all 1625
imp 1626 89
imp 1627 271
all 1628
all 1629
s 1160
* 1631 5
s 1632
= 1004 1633
imp 1634 89
all 1635
imp 1636 89
* 1 1633
+ 1638 575
= 17 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1637 1644
imp 1645 89
imp 1646 89
imp 1630 1647
imp 1648 89
imp 1649 89
imp 232 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
= 618 1318
imp 1659 89
all 1660
imp 1661 89
+ 1323 127
= 17 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1662 1668
imp 1669 89
imp 1670 89
imp 1315 1671
imp 1672 89
imp 1673 89
imp 232 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
= 721 1205
imp 1683 89
all 1684
imp 1685 89
+ 1210 112
= 17 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1686 1692
imp 1693 89
imp 1694 89
imp 1202 1695
imp 1696 89
imp 1697 89
imp 232 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
* 59 568
= 1707 127
imp 1706 1708
imp 1682 1709
imp 1658 1710
imp 1623 1711
imp 1621 1712
all 1713
+ 1316 1
= 1715 779
imp 1716 89
all 1717
imp 1718 89
= 575 0
imp 1719 1720
+ 779 1
= 1722 1017
imp 1723 89
all 1724
imp 1725 89
+ 1065 112
= 1727 1028
v n18
= 169 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 271
all 1734
all 1735
s 1394
* 1737 5
s 1738
= 1027 1739
imp 1740 89
all 1741
imp 1742 89
* 1 1739
+ 1744 420
= 17 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1743 1750
imp 1751 89
imp 1752 89
imp 1736 1753
imp 1754 89
imp 1755 89
imp 232 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
= 618 1542
imp 1765 89
all 1766
imp 1767 89
+ 1547 127
= 17 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 1768 1774
imp 1775 89
imp 1776 89
imp 1539 1777
imp 1778 89
imp 1779 89
imp 232 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
* 59 1160
= 1789 17
imp 1790 89
imp 1127 1791
imp 1792 89
imp 1793 89
imp 1788 1794
imp 1795 89
imp 1796 89
imp 1764 1797
imp 1798 89
imp 1799 89
imp 1728 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1726 1814
imp 1815 89
imp 1721 1816
imp 1817 89
+ 746 568
= 1819 779
= 1027 1068
imp 1821 89
all 1822
imp 1823 89
+ 1073 420
= 17 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1824 1830
imp 1831 89
imp 1832 89
imp 1064 1833
imp 1834 89
imp 1835 89
imp 232 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
= 618 1633
imp 1845 89
all 1846
imp 1847 89
+ 1638 127
= 17 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1848 1854
imp 1855 89
imp 1856 89
imp 1630 1857
imp 1858 89
imp 1859 89
imp 232 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
= 721 1170
imp 1869 89
all 1870
imp 1871 89
+ 1175 112
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1872 1878
imp 1879 89
imp 1880 89
imp 1167 1881
imp 1882 89
imp 1883 89
imp 232 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
* 59 575
= 1893 17
imp 1892 1894
imp 1868 1895
imp 1844 1896
imp 1820 1897
imp 1818 1898
all 1899
all 1900
+ 1631 1
= 1902 1017
imp 1903 89
all 1904
imp 1905 89
= 746 0
imp 1906 1907
+ 1017 1
= 1909 1160
imp 1910 89
all 1911
imp 1912 89
+ 1028 112
= 1914 1057
v n19
= 169 1916
imp 1917 89
all 1918
imp 1919 89
imp 1920 271
all 1921
all 1922
s 1532
* 1924 5
s 1925
= 1027 1926
imp 1927 89
all 1928
imp 1929 89
* 1 1926
+ 1931 420
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1930 1937
imp 1938 89
imp 1939 89
imp 1923 1940
imp 1941 89
imp 1942 89
imp 232 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
= 618 1739
imp 1952 89
all 1953
imp 1954 89
+ 1744 127
= 17 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 1955 1961
imp 1962 89
imp 1963 89
imp 1736 1964
imp 1965 89
imp 1966 89
imp 232 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
* 59 1065
= 1976 17
imp 1977 89
imp 1127 1978
imp 1979 89
imp 1980 89
imp 1975 1981
imp 1982 89
imp 1983 89
imp 1951 1984
imp 1985 89
imp 1986 89
imp 1915 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 1913 2001
imp 2002 89
imp 1908 2003
imp 2004 89
imp 1127 1129
imp 1093 2006
imp 1056 2007
imp 1018 2008
imp 2005 2009
all 2010
all 2011
all 2012
+ 1066 1
= 2014 1160
imp 2015 89
all 2016
imp 2017 89
imp 2018 1009
+ 1160 1
= 2020 1065
imp 2021 89
all 2022
imp 2023 89
+ 1057 112
= 2025 1019
v n20
= 169 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 271
all 2032
all 2033
s 1729
* 2035 5
s 2036
= 1027 2037
imp 2038 89
all 2039
imp 2040 89
* 1 2037
+ 2042 420
= 17 2043
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 2041 2048
imp 2049 89
imp 2050 89
imp 2034 2051
imp 2052 89
imp 2053 89
imp 232 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
= 618 1926
imp 2063 89
all 2064
imp 2065 89
+ 1931 127
= 17 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2066 2072
imp 2073 89
imp 2074 89
imp 1923 2075
imp 2076 89
imp 2077 89
imp 232 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 1133
imp 2087 89
imp 2088 89
imp 2062 2089
imp 2090 89
imp 2091 89
imp 2026 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2024 2106
imp 2107 89
imp 2019 2108
imp 2109 89
imp 1453 1233
imp 1429 2111
imp 1393 2112
imp 2110 2113
all 2114
all 2115
all 2116
all 2117
+ 1029 1
= 2119 568
imp 2120 89
all 2121
imp 2122 89
imp 2123 1009
= 1011 1028
imp 2125 89
all 2126
imp 2127 89
= 1016 1394
v n21
= 169 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 271
all 2135
all 2136
s 1916
* 2138 5
s 2139
= 1027 2140
imp 2141 89
all 2142
imp 2143 89
* 1 2140
+ 2145 420
= 17 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2144 2151
imp 2152 89
imp 2153 89
imp 2137 2154
imp 2155 89
imp 2156 89
imp 232 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 1136
imp 2166 89
imp 2167 89
imp 2129 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2128 2182
imp 2183 89
imp 2124 2184
imp 2185 89
= 1158 1065
imp 1567 1234
imp 2187 2188
imp 2186 2189
all 2190
all 2191
all 2192
all 2193
all 2194
spec 1243 568 1245
spec 2195 420 2196
spec 2118 127 2197
spec 2013 112 2198
spec 1901 17 2199
spec 1714 5 2200
spec 1517 1 2201
mp 1157 2202 1245
mp 1159 2203 1245
mp 1195 2204 1245
mp 1230 2205 1245
mp 1127 2206 1245
refl 1231
law 2208
subst 1379 1231 17 2207 2209
subst 1355 1231 0 1377 2210
mp 1304 1354 2211
intro 2212
refl 0
law 2214
subst 191 0 127 1245 2215
mp 1009 2213 2216
intro 2217
mp 1291 1303 2218
mp 1289 1245 2219
intro 2220
gen 2221
mp 1284 1285 2222
intro 2223
dne 2224
mp 415 1245 2225
intro 2226
gen 2227
mp 1281 1282 2228
intro 2229
dne 2230
mp 549 1245 2231
intro 2232
gen 2233
mp 1281 1282 2234
intro 2235
dne 2236
mp 296 1245 2237
intro 2238
gen 2239
mp 430 1245 2240
intro 2241
dne 2242
intro 2243
intro 2244
gen 2245
gen 2246
gen 2247
intro 2248
mp 1154 1245 1245
intro 2250
intro 2251
mp 1156 1245 2252
intro 2253
dne 2254
spec 1013 112 1245
mp 1159 2256 1245
intro 2257
mp 1015 2255 2258
= 1378 112
* 404 568
= 2261 127
* 127 112
* 2263 575
= 2264 420
* 420 127
* 2266 746
= 2267 568
* 568 420
* 2269 779
= 2270 1
= 1 575
= 1518 1031
imp 2273 89
all 2274
imp 2275 89
+ 1036 779
= 17 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2276 2282
imp 2283 89
imp 2284 89
imp 1026 2285
imp 2286 89
imp 2287 89
imp 232 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
= 1715 1404
imp 2297 89
all 2298
imp 2299 89
+ 1409 1017
= 17 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2300 2306
imp 2307 89
imp 2308 89
imp 1401 2309
imp 2310 89
imp 2311 89
imp 232 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
= 721 1404
imp 2321 89
all 2322
imp 2323 89
+ 1409 112
= 17 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2324 2330
imp 2331 89
imp 2332 89
imp 1401 2333
imp 2334 89
imp 2335 89
imp 232 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
= 575 1
imp 2344 2345
imp 2320 2346
= 721 1542
imp 2348 89
all 2349
imp 2350 89
+ 1547 112
= 17 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2351 2357
imp 2358 89
imp 2359 89
imp 1539 2360
imp 2361 89
imp 2362 89
imp 232 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 104
imp 1788 2372
all 2373
spec 1001 1017 1245
spec 2374 568 2375
spec 2347 17 2376
mp 2296 2377 1245
mp 1056 2378 1245
refl 568
law 2380
subst 2272 568 17 2379 2381
* 1 420
* 2383 779
= 2384 112
= 1 568
= 1380 1068
imp 2387 89
all 2388
imp 2389 89
+ 1073 746
= 17 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2390 2396
imp 2397 89
imp 2398 89
imp 1064 2399
imp 2400 89
imp 2401 89
imp 232 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
= 721 1031
imp 2411 89
all 2412
imp 2413 89
+ 1036 112
= 17 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2414 2420
imp 2421 89
imp 2422 89
imp 1026 2423
imp 2424 89
imp 2425 89
imp 232 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
= 568 1
imp 2434 2435
imp 2296 2436
imp 2344 104
imp 1591 2438
all 2439
spec 1001 779 1245
spec 2440 420 2441
spec 2437 5 2442
mp 2410 2443 1245
mp 1093 2444 1245
refl 420
law 2446
subst 2386 420 5 2445 2447
* 70 779
= 2449 112
= 1004 1318
imp 2451 89
all 2452
imp 2453 89
+ 1323 575
= 17 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2454 2460
imp 2461 89
imp 2462 89
imp 1315 2463
imp 2464 89
imp 2465 89
imp 232 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
= 1380 1633
imp 2475 89
all 2476
imp 2477 89
+ 1638 746
= 17 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2478 2484
imp 2485 89
imp 2486 89
imp 1630 2487
imp 2488 89
imp 2489 89
imp 232 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
= 721 1633
imp 2499 89
all 2500
imp 2501 89
+ 1638 112
= 17 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2502 2508
imp 2509 89
imp 2510 89
imp 1630 2511
imp 2512 89
imp 2513 89
imp 232 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
= 420 1
imp 2522 2523
imp 2498 2524
= 721 1068
imp 2526 89
all 2527
imp 2528 89
+ 1073 112
= 17 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2529 2535
imp 2536 89
imp 2537 89
imp 1064 2538
imp 2539 89
imp 2540 89
imp 232 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 104
imp 1093 2550
all 2551
spec 1001 575 1245
spec 2552 127 2553
spec 2525 1 2554
mp 2474 2555 1245
imp 567 271
all 2557
all 2558
* 354 5
s 2560
= 618 2561
imp 2562 89
all 2563
imp 2564 89
* 1 2561
+ 2566 127
= 17 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2565 2572
imp 2573 89
imp 2574 89
imp 2559 2575
imp 2576 89
imp 2577 89
imp 232 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
+ 779 575
= 1016 2587
+ 1 127
+ 1 746
= 2589 2590
= 127 746
imp 2591 2592
+ 1 420
= 2594 13
= 420 5
imp 2595 2596
all 2597
spec 46 112 1245
spec 2598 575 2599
spec 2593 779 2600
+ 1017 127
= 2602 1
+ 1017 746
= 1 2604
refl 2587
law 2606
subst 2605 2587 1017 1245 2607
subst 2603 1017 2587 2608 1245
mp 2588 2601 2609
subst 2586 112 575 2610 1245
mp 1343 2556 2611
subst 1357 127 1 2612 1359
subst 2450 1 127 2613 1245
subst 2385 5 420 2448 2614
subst 2271 17 568 2382 2615
intro 2616
mp 1129 1245 1245
intro 2618
intro 2619
mp 1131 1245 2620
intro 2621
dne 2622
mp 1129 2617 2623
intro 2624
mp 1127 1245 1245
intro 2626
intro 2627
mp 1131 1245 2628
intro 2629
dne 2630
mp 1127 2625 2631
intro 2632
mp 1132 1245 1245
intro 2634
intro 2635
mp 1134 1245 2636
intro 2637
dne 2638
mp 1132 2633 2639
intro 2640
mp 1093 1245 1245
intro 2642
intro 2643
mp 1134 1245 2644
intro 2645
dne 2646
mp 1093 2641 2647
intro 2648
mp 1135 1245 1245
intro 2650
intro 2651
mp 1137 1245 2652
intro 2653
dne 2654
mp 1135 2649 2655
intro 2656
mp 1056 1245 1245
intro 2658
intro 2659
mp 1137 1245 2660
intro 2661
dne 2662
mp 1056 2657 2663
intro 2664
mp 1138 1245 1245
intro 2666
intro 2667
mp 1140 1245 2668
intro 2669
dne 2670
mp 1138 2665 2671
intro 2672
mp 1018 1245 1245
intro 2674
intro 2675
mp 1140 1245 2676
intro 2677
dne 2678
mp 1018 2673 2679
intro 2680
mp 1141 2681 1245
mp 2268 1245 2682
intro 2683
gen 2684
mp 1143 1245 2685
intro 2686
dne 2687
mp 2265 1245 2688
intro 2689
gen 2690
mp 1146 1245 2691
intro 2692
dne 2693
mp 2262 1245 2694
intro 2695
gen 2696
mp 1149 1245 2697
intro 2698
dne 2699
mp 2260 1245 2700
intro 2701
gen 2702
mp 1152 2259 2703
intro 2704
dne 2705
intro 2706
intro 2707
intro 2708
intro 2709
intro 2710
gen 2711
gen 2712
gen 2713
gen 2714
gen 2715
gen 2716
gen 2717
mp 1244 2249 2718
intro 2719
= 169 1003
imp 2721 89
all 2722
imp 2723 89
imp 2724 271
all 2725
all 2726
s 619
* 2728 5
s 2729
= 618 2730
imp 2731 89
all 2732
imp 2733 89
* 1 2730
+ 2735 127
= 17 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2734 2741
imp 2742 89
imp 2743 89
imp 2727 2744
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
= 721 2730
imp 2756 89
all 2757
imp 2758 89
+ 2735 112
= 17 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2759 2765
imp 2766 89
imp 2767 89
imp 2727 2768
imp 2769 89
imp 2770 89
imp 232 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 104
imp 2755 2780
all 2781
all 2782
imp 1001 2783
all 2784
= 618 219
imp 2786 89
all 2787
imp 2788 89
+ 224 127
= 17 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2789 2795
imp 2796 89
imp 2797 89
imp 274 2798
imp 2799 89
imp 2800 89
imp 232 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 898 104
imp 2809 2810
all 2811
all 2812
ind 1001
= 17 1
= 1 5
spec 900 1 1245
mp 898 2817 1245
refl 1
law 2819
subst 2816 1 51 2818 2820
spec 900 5 1245
mp 2809 2822 1245
subst 2815 51 1 2821 2823
intro 2824
intro 2825
gen 2826
gen 2827
mp 2813 2814 2828
= 17 359
imp 2830 89
imp 1127 2831
imp 2832 89
imp 2833 89
all 2834
= 169 1203
imp 2836 89
all 2837
imp 2838 89
imp 2839 271
all 2840
all 2841
s 829
* 2843 5
s 2844
= 721 2845
imp 2846 89
all 2847
imp 2848 89
* 1 2845
+ 2850 112
= 17 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2849 2856
imp 2857 89
imp 2858 89
imp 2842 2859
imp 2860 89
imp 2861 89
imp 232 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
= 5 627
imp 2871 89
imp 1279 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2870 2877
spec 969 17 1245
spec 2878 5 2879
mp 2755 2880 1245
= 17 627
imp 2882 89
imp 1279 2883
imp 2884 89
imp 2885 89
all 2886
= 618 2845
imp 2888 89
all 2889
imp 2890 89
+ 2850 127
= 17 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2891 2897
imp 2898 89
imp 2899 89
imp 2842 2900
imp 2901 89
imp 2902 89
imp 232 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
= 169 1168
imp 2912 89
all 2913
imp 2914 89
imp 2915 271
all 2916
all 2917
s 1003
* 2919 5
s 2920
= 721 2921
imp 2922 89
all 2923
imp 2924 89
* 1 2921
+ 2926 112
= 17 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2925 2932
imp 2933 89
imp 2934 89
imp 2918 2935
imp 2936 89
imp 2937 89
imp 232 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
* 619 1
= 5 2947
imp 2948 89
imp 1706 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2946 2954
spec 969 112 1245
spec 2955 5 2956
mp 2911 2957 1245
= 112 17
= 127 1
* 619 17
= 2961 1
mp 2882 1245 1245
intro 2963
intro 2964
mp 2884 1245 2965
intro 2966
dne 2967
subst 1349 17 627 2968 1351
= 2961 2947
= 618 1254
imp 2971 89
all 2972
imp 2973 89
+ 1259 127
= 17 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2974 2980
imp 2981 89
imp 2982 89
imp 1252 2983
imp 2984 89
imp 2985 89
imp 232 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
= 1027 1205
imp 2995 89
all 2996
imp 2997 89
+ 1210 420
= 17 2999
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 2998 3004
imp 3005 89
imp 3006 89
imp 1202 3007
imp 3008 89
imp 3009 89
imp 232 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 1706 2815
imp 3018 3019
= 618 1170
imp 3021 89
all 3022
imp 3023 89
+ 1175 127
= 17 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3024 3030
imp 3031 89
imp 3032 89
imp 1167 3033
imp 3034 89
imp 3035 89
imp 232 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 1892 104
imp 3044 3045
all 3046
spec 3047 5 1245
spec 3020 1 3048
= 112 624
imp 3050 89
imp 2994 3051
mp 2994 1245 1245
intro 3053
intro 3054
mp 3052 1245 3055
intro 3056
dne 3057
mp 2994 3049 3058
mp 1279 1245 1245
intro 3060
intro 3061
mp 2884 1245 3062
intro 3063
dne 3064
mp 1279 3059 3065
refl 624
law 3067
subst 2970 5 1 3066 3068
subst 2962 627 17 2969 3069
mp 3050 1245 1245
intro 3071
intro 3072
mp 3052 1245 3073
intro 3074
dne 3075
subst 2960 624 17 3070 3076
mp 2959 1245 3077
intro 3078
gen 3079
mp 2887 2958 3080
intro 3081
dne 3082
mp 37 1245 3083
intro 3084
gen 3085
mp 2835 2881 3086
intro 3087
dne 3088
intro 3089
intro 3090
gen 3091
gen 3092
intro 3093
gen 3094
mp 2785 2829 3095
mp 1002 2720 3096
intro 3097
imp 925 300
all 3099
imp 972 3100
all 3101
imp 898 300
all 3103
ind 972
spec 291 0 1245
subst 300 51 1 2821 3106
intro 3107
gen 3108
mp 3104 3105 3109
= 5 359
imp 3111 89
imp 1127 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 2779 3117
spec 969 5 1245
spec 3118 1 3119
mp 925 3120 1245
= 1 17
refl 5
law 3123
subst 3122 5 960 1245 3124
= 287 354
imp 3126 89
all 3127
imp 3128 89
= 287 617
imp 3130 89
all 3131
imp 3132 89
= 287 624
imp 3134 89
all 3135
imp 3136 89
imp 300 3137
imp 3133 3138
spec 307 168 1245
spec 3139 1 3140
spec 291 17 1245
mp 3129 3141 3142
imp 1127 300
spec 3144 1 1245
mp 959 3145 1245
mp 300 3143 3146
subst 300 960 5 3125 3147
intro 3148
mp 961 1245 1245
intro 3150
intro 3151
mp 963 1245 3152
intro 3153
dne 3154
mp 961 3149 3155
intro 3156
mp 959 1245 1245
intro 3158
intro 3159
mp 963 1245 3160
intro 3161
dne 3162
mp 959 3157 3163
intro 3164
mp 964 3165 1245
mp 296 1245 3166
intro 3167
gen 3168
mp 966 3121 3169
intro 3170
dne 3171
intro 3172
gen 3173
intro 3174
gen 3175
mp 3102 3110 3176
mp 973 3098 3177
intro 3178
imp 2835 89
= 112 627
imp 3181 89
imp 1279 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
s 2961
= 7 3188
imp 3189 89
all 3190
imp 3191 89
* 1 3188
+ 3193 5
= 112 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3192 3199
imp 3200 89
imp 3201 89
all 3202
= 420 244
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 242 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
all 3213
spec 391 5 1245
spec 3214 1 3215
spec 389 112 3216
= 127 2947
imp 3218 89
imp 1706 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
spec 3222 1 1245
= 127 225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 223 3230
imp 3231 89
= 568 244
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 242 3237
imp 3238 89
= 568 263
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 261 3244
imp 3245 89
imp 3239 3246
imp 1097 3247
all 3248
all 3249
= 169 1102
imp 3251 89
all 3252
imp 3253 89
+ 1107 17
= 127 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3254 3260
imp 3261 89
imp 3262 89
imp 3250 3263
imp 3264 89
imp 3265 89
imp 3232 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
spec 1277 17 1245
* 51 17
s 3273
= 217 3274
imp 3275 89
all 3276
imp 3277 89
* 1 3274
+ 3279 51
= 112 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3278 3285
imp 3286 89
* 255 127
s 3288
= 254 3289
imp 3290 89
all 3291
imp 3292 89
* 1 3289
+ 3294 252
= 420 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3293 3300
imp 3301 89
imp 803 3302
imp 929 3303
all 3304
all 3305
imp 3306 3202
imp 3307 89
imp 3308 89
imp 3287 3309
imp 3310 89
spec 3269 5 1245
mp 3287 1245 1245
= 721 1203
imp 3314 89
all 3315
imp 3316 89
= 7 440
imp 3318 89
all 3319
imp 3320 89
* 1 440
+ 3322 5
= 568 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3321 3328
imp 3329 89
+ 2561 1
s 354
* 3332 420
s 3333
= 3331 3334
imp 3335 89
all 3336
imp 3337 89
* 1 3334
+ 3339 2560
= 568 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3338 3345
imp 3346 89
imp 3330 3347
imp 3317 3348
* 255 568
s 3350
= 254 3351
imp 3352 89
all 3353
imp 3354 89
* 1 3351
+ 3356 252
= 575 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 3355 3362
imp 3363 89
imp 584 3364
imp 2915 3365
all 3366
spec 3367 5 1245
spec 3349 1 3368
= 1387 1003
imp 3370 89
all 3371
imp 3372 89
= 721 746
imp 3374 89
all 3375
imp 3376 89
= 1525 5
imp 3378 89
all 3379
imp 3380 89
= 721 5
imp 3382 89
all 3383
imp 3384 89
imp 3381 3385
imp 3377 3386
= 618 17
imp 3388 89
all 3389
imp 3390 89
= 618 5
imp 3392 89
all 3393
imp 3394 89
imp 108 3395
imp 3391 3396
all 3397
spec 125 6 1245
spec 3398 568 3399
spec 3387 829 3400
mp 929 3401 1245
spec 102 568 1245
mp 3373 3402 3403
mp 2724 3369 3404
mp 803 3405 1245
intro 3406
intro 3407
gen 3408
gen 3409
mp 3306 1245 3410
mp 3201 3411 1245
intro 3412
mp 3308 3313 3413
intro 3414
mp 3311 3312 3415
intro 3416
mp 3271 3272 3417
intro 3418
mp 1279 1245 3419
+ 934 1
* 2728 17
s 3422
= 3421 3423
imp 3424 89
all 3425
imp 3426 89
* 1 3423
+ 3428 933
= 112 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3427 3434
imp 3435 89
= 618 3423
imp 3437 89
all 3438
imp 3439 89
+ 3428 127
= 112 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3440 3446
imp 3447 89
* 2843 112
s 3449
= 1027 3450
imp 3451 89
all 3452
imp 3453 89
* 1 3450
+ 3455 420
= 127 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3454 3461
imp 3462 89
= 7 3450
imp 3464 89
all 3465
imp 3466 89
+ 3455 5
= 127 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3467 3473
imp 3474 89
imp 3475 2960
imp 3463 3476
* 2919 127
s 3478
= 169 3479
imp 3480 89
all 3481
imp 3482 89
* 1 3479
+ 3484 17
= 420 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 3483 3490
imp 3491 89
= 7 3479
imp 3493 89
all 3494
imp 3495 89
+ 3484 5
= 420 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3496 3502
imp 3503 89
imp 3504 104
imp 3492 3505
all 3506
= 169 440
imp 3508 89
all 3509
imp 3510 89
+ 3322 17
= 568 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 3511 3517
imp 3518 89
imp 3330 104
imp 3519 3520
all 3521
all 3522
= 575 518
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 516 3528
imp 3529 89
= 575 673
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 672 3535
imp 3536 89
imp 3537 104
imp 3530 3538
all 3539
all 3540
all 3541
spec 686 17 1245
spec 3542 5 3543
spec 3523 617 3544
spec 3507 112 3545
spec 3477 627 3546
mp 3448 3547 1245
= 1027 619
imp 3549 89
all 3550
imp 3551 89
= 1486 829
imp 3553 89
all 3554
imp 3555 89
* 829 112
s 3557
= 7 3558
imp 3559 89
all 3560
imp 3561 89
* 1 3558
+ 3563 5
= 127 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3562 3569
imp 3570 89
+ 1102 1
= 3572 3450
imp 3573 89
all 3574
imp 3575 89
+ 3455 1101
= 127 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3576 3582
imp 3583 89
imp 3571 3584
imp 3556 3585
imp 2724 3303
all 3587
spec 3588 127 1245
spec 3586 1 3589
spec 92 617 1245
mp 3552 3590 3591
mp 3201 3592 1245
mp 3436 3548 3593
mp 3181 3420 3594
intro 3595
mp 3184 3225 3596
intro 3597
mp 3224 1245 3598
intro 3599
gen 3600
mp 3203 3217 3601
intro 3602
dne 3603
intro 3604
mp 913 1245 1245
intro 3606
intro 3607
mp 915 1245 3608
intro 3609
dne 3610
mp 913 3605 3611
intro 3612
mp 836 1245 1245
intro 3614
intro 3615
mp 915 1245 3616
intro 3617
dne 3618
mp 836 3613 3619
intro 3620
mp 916 1245 1245
intro 3622
intro 3623
mp 918 1245 3624
intro 3625
dne 3626
mp 916 3621 3627
intro 3628
mp 232 1245 1245
intro 3630
intro 3631
mp 918 1245 3632
intro 3633
dne 3634
mp 232 3629 3635
intro 3636
mp 919 3637 1245
mp 3187 1245 3638
intro 3639
gen 3640
mp 921 1245 3641
intro 3642
dne 3643
mp 3180 1245 3644
intro 3645
gen 3646
mp 924 1245 3647
intro 3648
dne 3649
intro 3650
gen 3651
gen 3652
mp 970 3179 3653
intro 3654
= 5 51
= 17 51
= 618 3274
imp 3658 89
all 3659
imp 3660 89
+ 3279 127
= 112 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3661 3667
imp 3668 89
= 7 3274
imp 3670 89
all 3671
imp 3672 89
+ 3279 5
= 112 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3673 3679
imp 3680 89
imp 3681 1355
imp 3669 3682
* 51 112
s 3684
= 169 3685
imp 3686 89
all 3687
imp 3688 89
* 1 3685
+ 3690 17
= 127 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3689 3696
imp 3697 89
= 7 3685
imp 3699 89
all 3700
imp 3701 89
+ 3690 5
= 127 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3702 3708
imp 3709 89
imp 3710 104
imp 3698 3711
all 3712
= 568 518
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 516 3718
imp 3719 89
= 568 673
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 672 3725
imp 3726 89
imp 3727 104
imp 3720 3728
all 3729
all 3730
all 3731
spec 686 5 1245
spec 3732 1 3733
spec 684 0 3734
spec 3713 17 3735
spec 3683 51 3736
mp 886 3737 1245
mp 232 3738 1245
intro 3739
mp 886 1245 1245
intro 3741
intro 3742
mp 888 1245 3743
intro 3744
dne 3745
mp 886 3740 3746
intro 3747
mp 274 1245 1245
intro 3749
intro 3750
mp 888 1245 3751
intro 3752
dne 3753
mp 274 3748 3754
intro 3755
mp 889 1245 1245
intro 3757
intro 3758
mp 891 1245 3759
intro 3760
dne 3761
mp 889 3756 3762
intro 3763
mp 891 1245 3632
intro 3765
dne 3766
mp 232 3764 3767
intro 3768
mp 892 3769 1245
mp 3657 1245 3770
intro 3771
gen 3772
mp 894 1245 3773
intro 3774
dne 3775
mp 3656 1245 3776
intro 3777
gen 3778
mp 897 1245 3779
intro 3780
dne 3781
intro 3782
gen 3783
mp 901 3655 3784
intro 3785
imp 925 89
all 3787
imp 3788 89
imp 873 3789
all 3790
imp 898 89
all 3792
imp 3793 89
ind 873
spec 3792 51 1245
mp 286 3796 1245
intro 3797
mp 3794 3795 3798
imp 2779 89
all 3800
imp 3801 89
spec 3800 58 1245
* 619 112
s 3804
+ 3805 1
= 3806 2730
imp 3807 89
all 3808
imp 3809 89
+ 2735 3804
= 17 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3810 3816
imp 3817 89
imp 3818 89
imp 2727 3819
imp 3820 89
imp 3821 89
imp 232 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 959 3830
spec 869 5 1245
spec 3831 1 3832
mp 828 3833 1245
mp 867 3803 3834
intro 3835
mp 3802 1245 3836
intro 3837
gen 3838
mp 872 1245 3839
intro 3840
dne 3841
intro 3842
gen 3843
mp 3791 3799 3844
mp 874 3786 3845
intro 3846
* 619 127
s 3848
+ 3849 1
= 3850 2730
imp 3851 89
all 3852
imp 3853 89
+ 2735 3848
= 17 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3854 3860
imp 3861 89
imp 3862 89
imp 2727 3863
imp 3864 89
imp 3865 89
imp 232 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
* 829 420
s 3875
+ 3876 1
= 3877 2845
imp 3878 89
all 3879
imp 3880 89
+ 2850 3875
= 17 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3881 3887
imp 3888 89
imp 3889 89
imp 2842 3890
imp 3891 89
imp 3892 89
imp 232 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
= 7 437
imp 3902 89
all 3903
imp 3904 89
* 1 437
+ 3906 5
= 568 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3905 3912
imp 3913 89
imp 3914 251
imp 2839 3915
all 3916
all 3917
imp 3918 89
imp 3889 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 584 251
imp 2915 3927
all 3928
all 3929
imp 3930 89
imp 2934 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
* 354 17
= 779 748
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
imp 745 3945
imp 3946 89
imp 3947 251
imp 739 3948
all 3949
all 3950
imp 3951 89
imp 735 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
all 3960
all 3961
spec 771 5 1245
spec 3962 1 3963
spec 769 354 3964
spec 3939 3940 3965
* 1003 568
s 3967
+ 3968 1
= 3969 2921
imp 3970 89
all 3971
imp 3972 89
+ 2926 3967
= 17 3974
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
imp 3973 3979
imp 3980 89
imp 3981 89
imp 2918 3982
imp 3983 89
imp 3984 89
imp 232 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
= 169 1316
imp 3994 89
all 3995
imp 3996 89
imp 3997 271
all 3998
all 3999
* 1203 575
s 4001
+ 4002 1
s 1203
* 4004 5
s 4005
= 4003 4006
imp 4007 89
all 4008
imp 4009 89
* 1 4006
+ 4011 4001
= 17 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4010 4017
imp 4018 89
imp 4019 89
imp 4000 4020
imp 4021 89
imp 4022 89
imp 232 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
= 112 225
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 223 4036
imp 4037 89
= 420 263
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 261 4043
imp 4044 89
imp 3210 4045
imp 2915 4046
all 4047
all 4048
= 112 3974
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 3973 4054
imp 4055 89
imp 4056 89
imp 4049 4057
imp 4058 89
imp 4059 89
imp 4038 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
spec 4029 5 1245
spec 4063 1 1245
= 217 3685
imp 4068 89
all 4069
imp 4070 89
+ 3690 51
= 127 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4071 4077
imp 4078 89
= 287 829
imp 4080 89
all 4081
imp 4082 89
= 287 1003
imp 4084 89
all 4085
imp 4086 89
* 51 127
s 4088
= 7 4089
imp 4090 89
all 4091
imp 4092 89
* 1 4089
+ 4094 5
= 420 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4093 4100
imp 4101 89
imp 4102 3681
imp 4087 4103
spec 3917 0 1245
spec 4104 51 4105
spec 291 420 1245
mp 4083 4106 4107
mp 4079 4108 1245
mp 232 1245 4109
= 5 575
imp 4111 89
* 255 420
s 4113
= 254 4114
imp 4115 89
all 4116
imp 4117 89
* 1 4114
+ 4119 252
= 568 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4118 4125
imp 4126 89
+ 255 1
= 4128 1203
imp 4129 89
all 4130
imp 4131 89
+ 3332 1
= 4133 1168
imp 4134 89
all 4135
imp 4136 89
* 3332 568
s 4138
= 7 4139
imp 4140 89
all 4141
imp 4142 89
* 1 4139
+ 4144 5
= 575 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4143 4150
imp 4151 89
* 3332 127
s 4153
= 7 4154
imp 4155 89
all 4156
imp 4157 89
* 1 4154
+ 4159 5
= 420 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4158 4165
imp 4166 89
imp 4152 4167
imp 4137 4168
imp 755 3914
imp 3997 4170
all 4171
spec 4172 6 1245
spec 4169 58 4173
= 4133 6
imp 4175 89
all 4176
imp 4177 89
imp 3385 4178
spec 175 6 1245
spec 4179 575 4180
mp 1097 4181 1245
mp 4132 4174 4182
= 721 779
imp 4184 89
all 4185
imp 4186 89
* 354 568
s 4188
= 7 4189
imp 4190 89
all 4191
imp 4192 89
* 1 4189
+ 4194 5
= 575 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4193 4200
imp 4201 89
= 3331 4139
imp 4203 89
all 4204
imp 4205 89
+ 4144 2560
= 575 4207
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 4206 4212
imp 4213 89
imp 4202 4214
imp 4187 4215
* 255 575
s 4217
= 254 4218
imp 4219 89
all 4220
imp 4221 89
* 1 4218
+ 4223 252
= 746 4224
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 4222 4229
imp 4230 89
imp 755 4231
imp 1199 4232
all 4233
spec 4234 5 1245
spec 4216 1 4235
mp 1097 4236 1245
all 4172
= 169 1631
imp 4239 89
all 4240
imp 4241 89
imp 4242 789
all 4243
all 4244
= 721 1168
imp 4246 89
all 4247
imp 4248 89
imp 680 4202
imp 4249 4250
imp 4245 4251
= 169 1066
imp 4253 89
all 4254
imp 4255 89
* 168 779
s 4257
= 7 4258
imp 4259 89
all 4260
imp 4261 89
* 1 4258
+ 4263 5
= 1017 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 4262 4269
imp 4270 89
imp 4271 755
imp 4256 4272
all 4273
all 4274
imp 3914 755
imp 3997 4276
imp 4275 4277
all 4278
* 168 1017
s 4280
= 7 4281
imp 4282 89
all 4283
imp 4284 89
* 1 4281
+ 4286 5
= 1160 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 4285 4292
imp 4293 89
imp 4294 788
imp 567 4295
all 4296
all 4297
imp 584 788
imp 796 4299
imp 4298 4300
all 4301
all 4302
* 168 1160
s 4304
= 7 4305
imp 4306 89
all 4307
imp 4308 89
* 1 4305
+ 4310 5
= 1065 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 4309 4316
imp 4317 89
= 1017 577
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 574 4323
imp 4324 89
imp 4318 4325
imp 567 4326
all 4327
all 4328
= 746 699
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 697 4334
imp 4335 89
imp 4336 4271
imp 796 4337
imp 4329 4338
all 4339
all 4340
all 4341
* 168 1065
s 4343
= 7 4344
imp 4345 89
all 4346
imp 4347 89
* 1 4344
+ 4349 5
= 1028 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4348 4355
imp 4356 89
imp 4357 584
imp 567 4358
all 4359
all 4360
imp 803 4294
imp 796 4362
imp 4361 4363
all 4364
all 4365
all 4366
all 4367
= 1057 781
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 778 4373
imp 4374 89
imp 4375 584
imp 567 4376
all 4377
all 4378
= 1065 577
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 574 4384
imp 4385 89
imp 803 4386
imp 796 4387
imp 4379 4388
all 4389
all 4390
all 4391
all 4392
all 4393
spec 812 420 1245
spec 4394 127 4395
spec 4368 112 4396
spec 4342 17 4397
spec 4303 1003 4398
spec 4279 5 4399
spec 4252 1 4400
mp 4238 4401 1245
mp 2839 4402 1245
mp 251 4403 1245
mp 3914 4237 4404
mp 4127 4183 4405
intro 4406
= 25 746
imp 4408 89
all 4409
imp 4410 89
imp 2815 89
imp 4412 3385
imp 121 4413
spec 210 5 1245
spec 4414 575 4415
= 721 6
imp 4417 89
all 4418
imp 4419 89
imp 4420 121
spec 323 5 1245
spec 4421 575 4422
mp 2839 4423 1245
mp 4411 4416 4424
mp 4112 4425 1245
mp 1097 4407 4426
mp 270 1245 4427
intro 4428
* 6 17
s 4430
+ 4431 1
s 6
* 4433 127
s 4434
= 4432 4435
imp 4436 89
all 4437
imp 4438 89
* 1 4435
+ 4440 4430
= 420 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4439 4446
imp 4447 89
subst 3122 5 575 1245 3124
+ 1170 1
s 1168
* 4451 127
s 4452
= 4450 4453
imp 4454 89
all 4455
imp 4456 89
* 1 4453
+ 4458 1169
= 420 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4457 4464
imp 4465 89
* 1203 112
s 4467
= 7 4468
imp 4469 89
all 4470
imp 4471 89
* 1 4468
+ 4473 5
= 127 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4472 4479
imp 4480 89
= 1004 4468
imp 4482 89
all 4483
imp 4484 89
+ 4473 575
= 127 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4485 4491
imp 4492 89
* 1168 127
s 4494
= 1380 4495
imp 4496 89
all 4497
imp 4498 89
* 1 4495
+ 4500 746
= 420 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4499 4506
imp 4507 89
= 7 4495
imp 4509 89
all 4510
imp 4511 89
+ 4500 5
= 420 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4512 4518
imp 4519 89
imp 4520 2345
imp 4508 4521
* 1316 420
s 4523
= 169 4524
imp 4525 89
all 4526
imp 4527 89
* 1 4524
+ 4529 17
= 568 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4528 4535
imp 4536 89
= 7 4524
imp 4538 89
all 4539
imp 4540 89
+ 4529 5
= 568 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4541 4547
imp 4548 89
imp 4549 104
imp 4537 4550
all 4551
= 169 4189
imp 4553 89
all 4554
imp 4555 89
+ 4194 17
= 575 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4556 4562
imp 4563 89
imp 4202 104
imp 4564 4565
all 4566
all 4567
= 746 518
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 516 4573
imp 4574 89
= 746 673
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 672 4580
imp 4581 89
imp 4582 104
imp 4575 4583
all 4584
all 4585
all 4586
spec 686 112 1245
spec 4587 17 4588
spec 4568 575 4589
spec 4552 568 4590
spec 4522 1 4591
* 1203 420
s 4593
= 1004 4594
imp 4595 89
all 4596
imp 4597 89
* 1 4594
+ 4599 575
= 568 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4598 4605
imp 4606 89
= 1380 1203
imp 4608 89
all 4609
imp 4610 89
= 1518 1168
imp 4612 89
all 4613
imp 4614 89
* 1168 568
s 4616
= 7 4617
imp 4618 89
all 4619
imp 4620 89
* 1 4617
+ 4622 5
= 575 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 4621 4628
imp 4629 89
imp 4630 4520
imp 4615 4631
spec 4172 575 1245
spec 4632 568 4633
spec 92 1003 1245
mp 4611 4634 4635
mp 4607 4636 1245
mp 4493 4592 4637
= 169 481
imp 4639 89
all 4640
imp 4641 89
* 1 481
+ 4643 17
= 420 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
subst 4651 5 575 1245 1245
mp 4481 4638 4652
subst 4466 568 1 4653 1245
subst 4448 575 5 4449 4654
mp 270 1245 4655
intro 4656
mp 4112 4429 4657
intro 4658
dne 4659
intro 4660
intro 4661
gen 4662
gen 4663
mp 2842 1245 4664
mp 3889 4665 1245
intro 4666
mp 3892 4110 4667
intro 4668
mp 3895 4067 4669
intro 4670
mp 4065 4066 4671
intro 4672
intro 4673
mp 3918 1245 1245
intro 4675
intro 4676
mp 3920 1245 4677
intro 4678
dne 4679
mp 3918 4674 4680
intro 4681
mp 3889 1245 1245
intro 4683
intro 4684
mp 3920 1245 4685
intro 4686
dne 4687
mp 3889 4682 4688
intro 4689
mp 3921 4690 1245
mp 4031 1245 4691
intro 4692
gen 4693
mp 3923 1245 4694
intro 4695
dne 4696
mp 3993 1245 4697
intro 4698
gen 4699
mp 3926 3966 4700
intro 4701
dne 4702
intro 4703
mp 735 1245 1245
intro 4705
intro 4706
mp 818 1245 4707
intro 4708
dne 4709
mp 735 4704 4710
intro 4711
mp 816 1245 1245
intro 4713
intro 4714
mp 818 1245 4715
intro 4716
dne 4717
mp 816 4712 4718
intro 4719
mp 819 1245 1245
intro 4721
intro 4722
mp 821 1245 4723
intro 4724
dne 4725
mp 819 4720 4726
intro 4727
mp 821 1245 3632
intro 4729
dne 4730
mp 232 4728 4731
intro 4732
mp 822 4733 1245
mp 3901 1245 4734
intro 4735
gen 4736
mp 824 1245 4737
intro 4738
dne 4739
mp 3874 1245 4740
intro 4741
gen 4742
mp 827 1245 4743
intro 4744
dne 4745
intro 4746
gen 4747
gen 4748
mp 870 3847 4749
intro 4750
* 354 575
s 4752
= 7 4753
imp 4754 89
all 4755
imp 4756 89
* 1 4753
+ 4758 5
= 746 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4757 4764
imp 4765 89
imp 4766 89
all 4767
imp 788 89
all 4769
imp 4770 89
= 1017 244
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 242 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
all 4781
spec 391 568 1245
spec 4782 420 4783
spec 4771 5 4784
= 169 4753
imp 4786 89
all 4787
imp 4788 89
+ 4758 17
= 746 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4789 4795
imp 4796 89
* 617 746
s 4798
= 7 4799
imp 4800 89
all 4801
imp 4802 89
* 1 4799
+ 4804 5
= 779 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4803 4810
imp 4811 89
* 617 568
s 4813
= 169 4814
imp 4815 89
all 4816
imp 4817 89
* 1 4814
+ 4819 17
= 575 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4818 4825
imp 4826 89
= 7 4814
imp 4828 89
all 4829
imp 4830 89
+ 4819 5
= 575 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4831 4837
imp 4838 89
imp 4839 104
imp 4827 4840
* 619 575
s 4842
= 169 4843
imp 4844 89
all 4845
imp 4846 89
* 1 4843
+ 4848 17
= 746 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4847 4854
imp 4855 89
= 7 4843
imp 4857 89
all 4858
imp 4859 89
+ 4848 5
= 746 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4860 4866
imp 4867 89
imp 4868 104
imp 4856 4869
all 4870
* 354 746
s 4872
= 169 4873
imp 4874 89
all 4875
imp 4876 89
* 1 4873
+ 4878 17
= 779 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 4877 4884
imp 4885 89
= 7 4873
imp 4887 89
all 4888
imp 4889 89
+ 4878 5
= 779 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
imp 4890 4896
imp 4897 89
imp 4898 104
imp 4886 4899
all 4900
all 4901
= 1017 518
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 516 4907
imp 4908 89
= 1017 673
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 672 4914
imp 4915 89
imp 4916 104
imp 4909 4917
all 4918
all 4919
all 4920
spec 686 420 1245
spec 4921 127 4922
spec 4902 17 4923
spec 4871 1 4924
spec 4841 5 4925
= 721 127
imp 4927 89
all 4928
imp 4929 89
= 618 420
imp 4931 89
all 4932
imp 4933 89
imp 4812 4839
imp 4934 4935
imp 739 4272
all 4937
spec 4938 17 1245
spec 4936 1 4939
mp 4930 4940 1245
mp 4766 4941 1245
mp 3330 4926 4942
mp 3519 4943 1245
subst 4812 1 5 4944 1245
mp 4797 1245 4945
intro 4946
gen 4947
mp 4768 4785 4948
intro 4949
dne 4950
intro 4951
intro 4952
intro 4953
gen 4954
gen 4955
gen 4956
gen 4957
gen 4958
gen 4959
gen 4960
mp 813 4751 4961
intro 4962
imp 419 339
imp 300 4964
all 4965
+ 420 17
+ 4967 1
= 4968 5
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4966 4973
imp 4974 89
imp 4975 89
imp 300 4976
imp 4977 89
imp 4978 89
all 4979
+ 568 112
+ 4981 1
= 4982 5
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 342 4987
imp 4988 89
imp 4989 89
imp 300 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
spec 352 113 1245
spec 4995 5 4996
imp 788 251
imp 929 4998
all 4999
all 5000
imp 5001 89
imp 985 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 755 706
imp 739 5011
all 5012
all 5013
imp 5014 89
all 5015
+ 420 1
= 5017 5
imp 5018 89
all 5019
imp 5020 89
= 8 420
imp 5022 89
all 5023
imp 5024 89
imp 5025 339
imp 300 5026
all 5027
= 1011 5
imp 5029 89
all 5030
imp 5031 89
imp 788 706
imp 929 5033
all 5034
all 5035
imp 5036 89
all 5037
imp 5038 89
imp 5032 5039
imp 5028 5040
imp 300 5041
= 1387 5
imp 5043 89
all 5044
imp 5045 89
imp 4271 706
imp 567 5047
all 5048
all 5049
imp 5050 89
all 5051
imp 5052 89
imp 5046 5053
imp 342 5054
imp 300 5055
all 5056
= 1160 577
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
imp 574 5062
imp 5063 89
imp 5064 706
imp 567 5065
all 5066
all 5067
imp 5068 89
all 5069
imp 5070 89
imp 3381 5071
imp 342 5072
imp 300 5073
all 5074
all 5075
spec 719 127 1245
spec 5076 112 5077
spec 5057 17 5078
spec 5042 1 5079
mp 300 5080 1245
mp 4966 5081 1245
= 5017 4967
imp 5083 89
all 5084
imp 5085 89
= 1011 4981
imp 5087 89
all 5088
imp 5089 89
imp 4986 5032
imp 5090 5091
= 1387 17
imp 5093 89
all 5094
imp 5095 89
imp 108 5046
imp 5096 5097
all 5098
+ 127 5
spec 125 127 1245
spec 5099 5100 5101
spec 5092 1 5102
= 5100 5100
spec 5084 5 1245
refl 5100
law 5106
mp 5104 5105 5107
intro 5108
mp 5086 5103 5109
mp 4972 5110 1245
mp 5021 5082 5111
= 1027 1102
imp 5113 89
all 5114
imp 5115 89
+ 1107 420
= 17 5117
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
imp 5116 5122
imp 5123 89
imp 4271 251
imp 1097 5125
all 5126
all 5127
imp 5128 89
imp 5124 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
= 618 3805
imp 5138 89
all 5139
imp 5140 89
* 1 3805
+ 5142 127
= 5 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5141 5148
imp 5149 89
= 127 3907
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 3905 5155
imp 5156 89
= 112 3907
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 3905 5162
imp 5163 89
imp 5157 5164
imp 929 5165
all 5166
all 5167
imp 5168 89
imp 5150 5169
imp 5170 89
imp 5171 89
all 5172
imp 5025 472
imp 300 5174
all 5175
= 8 568
imp 5177 89
all 5178
imp 5179 89
imp 5180 553
imp 300 5181
all 5182
* 829 127
s 5184
= 169 5185
imp 5186 89
all 5187
imp 5188 89
* 1 5185
+ 5190 17
= 5 5191
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
imp 5189 5196
imp 5197 89
= 420 577
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 574 5203
imp 5204 89
imp 5205 591
imp 1097 5206
all 5207
all 5208
imp 5209 89
imp 5198 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 335 5215
imp 5183 5216
imp 549 5217
imp 335 424
imp 300 5219
all 5220
= 5 3512
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 3511 5226
imp 5227 89
= 568 748
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
imp 745 5233
imp 5234 89
= 112 748
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
imp 745 5240
imp 5241 89
imp 5235 5242
imp 567 5243
all 5244
all 5245
imp 5246 89
imp 5228 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 419 5252
imp 5221 5253
imp 415 5254
all 5255
spec 607 1 1245
spec 606 5 5257
spec 5256 112 5258
spec 5218 17 5259
mp 296 5260 1245
mp 5176 5261 1245
= 4982 17
imp 5263 89
all 5264
imp 5265 89
= 113 4981
imp 5267 89
all 5268
imp 5269 89
+ 575 127
= 128 5271
imp 5272 89
all 5273
imp 5274 89
+ 5271 1
= 5276 5
imp 5277 89
all 5278
imp 5279 89
imp 5280 691
imp 5275 5281
= 5017 17
imp 5283 89
all 5284
imp 5285 89
imp 108 5021
imp 5286 5287
all 5288
spec 125 17 1245
spec 5289 4967 5290
spec 5282 5 5291
+ 17 420
= 5293 4967
spec 5268 420 1245
+ 1 112
= 113 5296
spec 15 17 1245
spec 5297 420 5298
mp 5294 5295 5299
intro 5300
mp 5270 5292 5301
mp 5266 5302 1245
mp 117 5262 5303
= 1486 1254
imp 5305 89
all 5306
imp 5307 89
+ 1259 568
= 17 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5308 5314
imp 5315 89
imp 4294 251
imp 1249 5317
all 5318
all 5319
imp 5320 89
imp 5316 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
spec 5327 1 1245
imp 788 5164
imp 929 5331
all 5332
all 5333
imp 5334 89
imp 5150 5335
imp 5336 89
spec 5132 17 1245
mp 5150 1245 1245
= 420 4195
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
imp 4193 5344
imp 5345 89
= 127 4195
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 4193 5351
imp 5352 89
imp 5346 5353
imp 3377 5354
= 420 748
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
imp 745 5360
imp 5361 89
imp 5235 5362
imp 1249 5363
all 5364
spec 5365 5 1245
spec 5355 1 5366
mp 929 5367 1245
* 354 779
s 5369
= 7 5370
imp 5371 89
all 5372
imp 5373 89
* 1 5370
+ 5375 5
= 1017 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 5374 5381
imp 5382 89
imp 5383 5346
imp 3377 5384
imp 4294 5235
imp 1249 5386
all 5387
spec 5388 5 1245
spec 5385 1 5389
mp 929 5390 1245
mp 788 5391 1245
mp 5157 5368 5392
intro 5393
intro 5394
gen 5395
gen 5396
mp 5334 5339 5397
intro 5398
mp 5337 5338 5399
intro 5400
mp 5134 5330 5401
intro 5402
intro 5403
mp 5168 1245 1245
intro 5405
intro 5406
mp 5170 1245 5407
intro 5408
dne 5409
mp 5168 5404 5410
intro 5411
intro 5339
intro 5413
mp 5170 1245 5414
intro 5415
dne 5416
mp 5150 5412 5417
intro 5418
mp 5171 5419 1245
mp 5329 1245 5420
intro 5421
gen 5422
mp 5173 5304 5423
intro 5424
dne 5425
mp 5137 1245 5426
intro 5427
gen 5428
mp 5016 5112 5429
intro 5430
dne 5431
intro 5432
mp 4972 1245 1245
intro 5434
intro 5435
mp 4974 1245 5436
intro 5437
dne 5438
mp 4972 5433 5439
intro 5440
mp 4966 1245 1245
intro 5442
intro 5443
mp 4974 1245 5444
intro 5445
dne 5446
mp 4966 5441 5447
intro 5448
mp 4975 1245 1245
intro 5450
intro 5451
mp 4977 1245 5452
intro 5453
dne 5454
mp 4975 5449 5455
intro 5456
mp 300 1245 1245
intro 5458
intro 5459
mp 4977 1245 5460
intro 5461
dne 5462
mp 300 5457 5463
intro 5464
mp 4978 5465 1245
mp 5010 1245 5466
intro 5467
gen 5468
mp 4980 4997 5469
intro 5470
dne 5471
gen 5472
gen 5473
gen 5474
gen 5475
mp 772 4963 5476
intro 5477
= 169 127
imp 5479 89
all 5480
imp 5481 89
imp 755 5164
imp 5482 5483
all 5484
all 5485
imp 5486 89
all 5487
imp 5488 89
imp 335 5489
all 5490
= 25 17
imp 5492 89
all 5493
imp 5494 89
spec 5490 5 1245
spec 92 5 1245
mp 5495 5496 5497
intro 5498
= 169 617
imp 5500 89
all 5501
imp 5502 89
imp 5503 5483
all 5504
all 5505
imp 5506 89
all 5507
imp 5508 89
imp 479 5509
imp 5490 5510
all 5511
= 2 17
imp 5513 89
all 5514
imp 5515 89
imp 236 707
all 5517
all 5518
imp 5519 89
all 5520
imp 5521 89
imp 5516 5522
ind 5490
= 0 244
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 242 5529
imp 5530 89
imp 3914 5531
imp 236 5532
all 5533
all 5534
spec 5520 0 1245
= 169 17
imp 5537 89
all 5538
imp 5539 89
spec 181 5 1245
= 721 0
imp 5542 89
all 5543
imp 5544 89
imp 97 3385
imp 5545 5546
spec 3398 0 3399
spec 5547 5 5548
mp 236 5549 1245
spec 97 5 1245
mp 5516 5550 5551
mp 5540 5541 5552
intro 5553
dne 5554
intro 5555
intro 5556
gen 5557
gen 5558
mp 5535 5536 5559
intro 5560
intro 5561
mp 5523 5524 5562
mp 335 1245 1245
= 169 619
imp 5565 89
all 5566
imp 5567 89
imp 788 591
imp 5568 5569
all 5570
all 5571
imp 5572 89
all 5573
imp 5574 89
imp 4202 89
all 5576
imp 755 89
all 5578
imp 5579 89
= 779 244
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 242 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
all 5590
spec 391 420 1245
spec 5591 127 5592
spec 5580 5 5593
imp 4271 5242
imp 833 5595
all 5596
all 5597
imp 5598 89
all 5599
imp 5600 89
* 617 420
s 5602
= 169 5603
imp 5604 89
all 5605
imp 5606 89
* 1 5603
+ 5608 17
= 5 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5607 5614
imp 5615 89
imp 5362 5242
imp 739 5617
all 5618
all 5619
imp 5620 89
imp 5616 5621
imp 5622 89
imp 5623 89
all 5624
= 59 568
imp 5626 89
all 5627
imp 5628 89
imp 5025 5629
imp 300 5630
all 5631
* 619 568
s 5633
= 169 5634
imp 5635 89
all 5636
imp 5637 89
* 1 5634
+ 5639 17
= 5 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 5638 5645
imp 5646 89
= 568 781
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 778 5652
imp 5653 89
= 112 781
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 778 5659
imp 5660 89
imp 5654 5661
imp 929 5662
all 5663
all 5664
imp 5665 89
imp 5647 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5025 5671
imp 5632 5672
imp 1289 5673
= 287 568
imp 5675 89
all 5676
imp 5677 89
= 59 575
imp 5679 89
all 5680
imp 5681 89
imp 335 5682
imp 300 5683
all 5684
= 5 4790
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 4789 5690
imp 5691 89
= 575 4264
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 4262 5697
imp 5698 89
= 112 4264
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 4262 5704
imp 5705 89
imp 5699 5706
imp 567 5707
all 5708
all 5709
imp 5710 89
imp 5692 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5180 5716
imp 5685 5717
imp 5678 5718
all 5719
= 746 577
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 574 5725
imp 5726 89
imp 5727 591
imp 567 5728
all 5729
all 5730
imp 5731 89
imp 563 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 335 5737
imp 556 5738
imp 549 5739
all 5740
all 5741
spec 607 5 1245
spec 5742 112 5743
spec 5720 17 5744
spec 5674 1 5745
mp 415 5746 1245
= 8 575
imp 5748 89
all 5749
imp 5750 89
imp 5751 5629
imp 300 5752
spec 5753 1 1245
mp 300 5754 1245
= 128 568
imp 5756 89
all 5757
imp 5758 89
= 25 420
imp 5760 89
all 5761
imp 5762 89
imp 5021 108
imp 5763 5764
spec 125 1 1245
spec 124 112 5766
spec 5765 420 5767
mp 419 5768 1245
mp 5759 5769 1245
mp 5180 5755 5770
intro 5771
intro 5772
gen 5773
mp 427 5747 5774
= 1387 127
imp 5776 89
all 5777
imp 5778 89
imp 3381 108
imp 4411 5780
spec 124 568 5766
spec 5781 112 5782
* 617 575
s 5784
= 7 5785
imp 5786 89
all 5787
imp 5788 89
* 1 5785
+ 5790 5
= 746 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5789 5796
imp 5797 89
= 8 746
imp 5799 89
all 5800
imp 5801 89
imp 5798 5802
= 8 779
imp 5804 89
all 5805
imp 5806 89
imp 788 5807
all 5808
= 8 1017
imp 5810 89
all 5811
imp 5812 89
imp 4778 5813
all 5814
all 5815
spec 612 568 1245
spec 5816 420 5817
spec 5809 17 5818
spec 5803 1 5819
mp 4202 5820 1245
mp 5751 5783 5821
mp 5779 5822 1245
mp 419 5775 5823
imp 4294 5661
imp 2724 5825
all 5826
all 5827
imp 5828 89
all 5829
imp 5830 89
spec 5829 1 1245
= 5 420
imp 5833 89
= 721 575
imp 5835 89
all 5836
imp 5837 89
= 568 4891
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 4890 5843
imp 5844 89
= 127 4891
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 4890 5850
imp 5851 89
imp 5845 5852
imp 5838 5853
= 420 4264
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 4262 5859
imp 5860 89
imp 5699 5861
imp 1097 5862
all 5863
spec 5864 5 1245
spec 5854 1 5865
mp 739 5866 1245
* 354 1017
s 5868
= 7 5869
imp 5870 89
all 5871
imp 5872 89
* 1 5869
+ 5874 5
= 1160 5875
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
imp 5873 5880
imp 5881 89
imp 5882 5845
imp 5838 5883
imp 4318 5699
imp 1097 5885
all 5886
spec 5887 5 1245
spec 5884 1 5888
mp 739 5889 1245
mp 4271 5890 1245
mp 5362 5867 5891
intro 5892
= 25 568
imp 5894 89
all 5895
imp 5896 89
spec 4414 420 4415
spec 4421 420 4422
mp 833 5899 1245
mp 5897 5898 5900
mp 5834 5901 1245
mp 739 5893 5902
mp 5242 1245 5903
intro 5904
* 6 746
s 5906
= 169 5907
imp 5908 89
all 5909
imp 5910 89
* 1 5907
+ 5912 17
= 127 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 5911 5918
imp 5919 89
subst 3122 5 420 1245 3124
* 829 779
s 5922
= 7 5923
imp 5924 89
all 5925
imp 5926 89
* 1 5923
+ 5928 5
= 1017 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5927 5934
imp 5935 89
* 1003 746
s 5937
= 7 5938
imp 5939 89
all 5940
imp 5941 89
* 1 5938
+ 5943 5
= 127 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5942 5949
imp 5950 89
= 618 5923
imp 5952 89
all 5953
imp 5954 89
+ 5928 127
= 1017 5956
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
imp 5955 5961
imp 5962 89
* 1003 1017
s 5964
= 1027 5965
imp 5966 89
all 5967
imp 5968 89
* 1 5965
+ 5970 420
= 1160 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5969 5976
imp 5977 89
= 7 5965
imp 5979 89
all 5980
imp 5981 89
+ 5970 5
= 1160 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5982 5988
imp 5989 89
imp 5990 2960
imp 5978 5991
* 1203 1160
s 5993
= 169 5994
imp 5995 89
all 5996
imp 5997 89
* 1 5994
+ 5999 17
= 1065 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5998 6005
imp 6006 89
= 7 5994
imp 6008 89
all 6009
imp 6010 89
+ 5999 5
= 1065 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 6011 6017
imp 6018 89
imp 6019 104
imp 6007 6020
all 6021
* 354 1065
s 6023
= 169 6024
imp 6025 89
all 6026
imp 6027 89
* 1 6024
+ 6029 17
= 1028 6030
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 6028 6035
imp 6036 89
= 7 6024
imp 6038 89
all 6039
imp 6040 89
+ 6029 5
= 1028 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 6041 6047
imp 6048 89
imp 6049 104
imp 6037 6050
all 6051
all 6052
= 1057 518
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 516 6058
imp 6059 89
= 1057 673
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 672 6065
imp 6066 89
imp 6067 104
imp 6060 6068
all 6069
all 6070
all 6071
spec 686 779 1245
spec 6072 746 6073
spec 6053 420 6074
spec 6022 112 6075
spec 5992 1 6076
mp 5963 6077 1245
mp 5936 6078 1245
subst 5951 112 1 6079 1245
intro 6080
* 6 1017
s 6082
= 169 6083
imp 6084 89
all 6085
imp 6086 89
* 1 6083
+ 6088 17
= 1160 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6087 6094
imp 6095 89
subst 2386 420 5 5921 2447
subst 6096 5 420 6097 1245
mp 5936 6081 6098
subst 5920 420 5 5921 6099
mp 5242 1245 6100
intro 6101
mp 5834 5905 6102
intro 6103
dne 6104
intro 6105
intro 6106
gen 6107
gen 6108
mp 5598 5832 6109
intro 6110
intro 6111
mp 5620 1245 1245
intro 6113
intro 6114
mp 5622 1245 6115
intro 6116
dne 6117
mp 5620 6112 6118
intro 6119
mp 5616 1245 1245
intro 6121
intro 6122
mp 5622 1245 6123
intro 6124
dne 6125
mp 5616 6120 6126
intro 6127
mp 5623 6128 1245
mp 5831 1245 6129
intro 6130
gen 6131
mp 5625 5824 6132
intro 6133
dne 6134
mp 5601 1245 6135
intro 6136
gen 6137
mp 5577 5594 6138
intro 6139
dne 6140
mp 5575 1245 6141
intro 6142
gen 6143
mp 5488 5564 6144
intro 6145
dne 6146
intro 6147
= 25 168
imp 6149 89
all 6150
imp 6151 89
imp 186 108
imp 6152 6153
spec 124 193 5766
spec 6154 17 6155
spec 102 1 1245
mp 102 6156 6157
mp 479 6158 1245
mp 335 6148 6159
intro 6160
intro 6161
gen 6162
mp 5512 5563 6163
mp 5491 5499 6164
intro 6165
intro 6166
intro 6167
gen 6168
gen 6169
gen 6170
gen 6171
mp 720 5478 6172
intro 6173
+ 526 5
= 6175 420
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 672 6180
imp 6181 89
+ 526 17
= 6183 420
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 516 6188
imp 6189 89
= 721 5603
imp 6191 89
all 6192
imp 6193 89
* 5603 1
+ 6195 112
= 6196 568
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6194 6201
imp 6202 89
= 7 5603
imp 6204 89
all 6205
imp 6206 89
+ 6195 5
= 6208 568
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 6207 6213
imp 6214 89
imp 6215 2815
imp 6203 6216
* 5634 1
+ 6218 17
= 6219 575
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 5638 6224
imp 6225 89
= 7 5634
imp 6227 89
all 6228
imp 6229 89
+ 6218 5
= 6231 575
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6230 6236
imp 6237 89
imp 6238 104
imp 6226 6239
all 6240
= 643 746
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
imp 642 6246
imp 6247 89
= 360 746
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 358 6253
imp 6254 89
imp 6255 104
imp 6248 6256
all 6257
all 6258
spec 662 127 1245
spec 6259 237 6260
spec 6241 5 6261
spec 6217 1 6262
+ 5608 5
= 568 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6207 6269
imp 6270 89
imp 6271 6215
* 570 1
+ 6273 5
= 6274 575
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 574 6279
imp 6280 89
imp 584 6281
all 6282
= 746 244
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 242 6288
imp 6289 89
= 374 746
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 242 6295
imp 6296 89
imp 6290 6297
all 6298
all 6299
spec 667 127 1245
spec 6300 112 6301
spec 6283 17 6302
spec 6272 5 6303
mp 525 6304 1245
mp 6190 6263 6305
spec 6272 1 6303
mp 680 6307 1245
mp 6182 6306 6308
intro 6309
intro 6310
gen 6311
gen 6312
gen 6313
gen 6314
gen 6315
mp 687 6174 6316
intro 6317
mp 242 1245 1245
intro 6319
intro 6320
mp 250 1245 6321
intro 6322
dne 6323
mp 242 1245 6324
mp 248 1245 1245
intro 6326
intro 6327
mp 250 1245 6328
intro 6329
dne 6330
spec 6185 1 1245
* 484 5
+ 6333 17
= 6334 1
subst 1357 127 244 1245 1359
= 6334 42
= 526 517
spec 66 238 1245
spec 6338 1 6339
refl 374
law 6341
subst 6337 373 243 6340 6342
subst 6335 244 127 6336 6343
mp 375 6332 6344
intro 6345
mp 6187 1245 6346
intro 6347
gen 6348
mp 247 6331 6349
intro 6350
dne 6351
mp 378 6325 6352
intro 6353
intro 6354
gen 6355
gen 6356
gen 6357
gen 6358
mp 668 6318 6359
intro 6360
imp 629 89
all 6362
+ 624 17
= 625 6364
= 2589 5296
= 127 112
imp 6366 6367
spec 2598 17 2599
spec 6368 624 6369
+ 2961 127
= 6371 1
+ 2947 112
+ 2961 112
= 6373 6374
imp 335 2815
imp 121 6376
spec 214 5 1245
spec 6377 1 6378
= 721 619
imp 6380 89
all 6381
imp 6382 89
= 618 829
imp 6384 89
all 6385
imp 6386 89
+ 933 112
= 6388 568
+ 2947 127
= 6390 568
imp 6391 204
imp 6389 6392
imp 6387 6393
= 1027 1003
imp 6395 89
all 6396
imp 6397 89
+ 1101 127
= 6399 575
* 829 1
+ 6401 420
= 6402 575
imp 6403 204
imp 6400 6404
imp 6398 6405
all 6406
= 1486 1203
imp 6408 89
all 6409
imp 6410 89
+ 1253 420
= 6412 746
* 1003 1
+ 6414 17
= 6415 746
imp 6416 204
imp 6413 6417
imp 6411 6418
all 6419
all 6420
= 618 1168
imp 6422 89
all 6423
imp 6424 89
+ 1204 112
= 6426 779
* 1203 1
+ 6428 17
= 6429 779
imp 6430 204
imp 6427 6431
imp 6425 6432
all 6433
all 6434
all 6435
= 625 1017
= 628 1017
imp 6438 204
imp 6437 6439
imp 623 6440
all 6441
all 6442
all 6443
all 6444
spec 637 420 1245
spec 6445 127 6446
spec 6436 17 6447
spec 6421 112 6448
spec 6407 1 6449
spec 6394 5 6450
mp 6383 6451 1245
mp 629 6452 1245
mp 626 6453 1245
mp 108 6379 6454
= 1027 829
imp 6456 89
all 6457
imp 6458 89
= 6371 568
= 6373 568
imp 6461 335
imp 6460 6462
imp 6459 6463
= 1486 1003
imp 6465 89
all 6466
imp 6467 89
+ 1101 420
= 6469 575
+ 6401 127
= 6471 575
imp 6472 204
imp 6470 6473
imp 6468 6474
all 6475
= 1004 1203
imp 6477 89
all 6478
imp 6479 89
+ 1253 568
= 6481 746
imp 6482 6417
imp 6480 6483
all 6484
all 6485
spec 6436 112 6447
spec 6486 17 6487
spec 6476 5 6488
spec 6464 1 6489
mp 623 6490 1245
mp 626 6491 1245
mp 629 6492 1245
mp 204 6455 6493
subst 3122 5 1 6494 3124
subst 2816 1 5 6495 2820
refl 6364
law 6497
subst 6375 5 1 6496 6498
= 1 6388
refl 628
law 6501
subst 6500 628 420 1245 6502
subst 2435 628 6364 6499 6503
subst 6372 420 6364 6504 1245
mp 6365 6370 6505
mp 2959 1245 6506
intro 6507
gen 6508
mp 6363 1245 6509
intro 6510
dne 6511
mp 37 1245 6512
intro 6513
gen 6514
mp 646 1245 6515
intro 6516
dne 6517
intro 6518
mp 654 1245 1245
intro 6520
intro 6521
mp 656 1245 6522
intro 6523
dne 6524
mp 654 6519 6525
intro 6526
mp 358 1245 1245
intro 6528
intro 6529
mp 656 1245 6530
intro 6531
dne 6532
mp 358 6527 6533
intro 6534
mp 657 6535 1245
intro 6536
mp 647 1245 1245
intro 6538
intro 6539
mp 649 1245 6540
intro 6541
dne 6542
mp 647 6537 6543
intro 6544
mp 642 1245 1245
intro 6546
intro 6547
mp 649 1245 6548
intro 6549
dne 6550
mp 642 6545 6551
intro 6552
mp 650 6553 1245
intro 6554
intro 6555
gen 6556
gen 6557
gen 6558
gen 6559
mp 663 6361 6560
intro 6561
s 6371
+ 6563 1
= 6564 6371
imp 6565 89
all 6566
imp 6567 89
spec 181 625 1245
+ 6388 1
= 6570 6371
imp 6571 89
all 6572
imp 6573 89
= 6564 6388
imp 6575 89
all 6576
imp 6577 89
+ 3557 420
s 6579
+ 6580 1
* 829 17
+ 6582 127
= 6581 6583
imp 6584 89
all 6585
imp 6586 89
+ 6583 1
= 6588 5
imp 6589 89
all 6590
imp 6591 89
= 6581 5
imp 6593 89
all 6594
imp 6595 89
imp 6592 6596
imp 6587 6597
* 1003 127
+ 6599 568
s 6600
+ 6601 1
= 6602 17
imp 6603 89
all 6604
imp 6605 89
= 6602 5
imp 6607 89
all 6608
imp 6609 89
imp 108 6610
imp 6606 6611
all 6612
s 625
spec 125 6614 1245
spec 6613 628 6615
spec 6598 625 6616
+ 2961 619
+ 6618 1
= 6619 6388
imp 6620 89
all 6621
imp 6622 89
= 6564 6618
imp 6624 89
all 6625
imp 6626 89
+ 3557 829
= 6581 6628
imp 6629 89
all 6630
imp 6631 89
+ 6628 1
= 6633 5
imp 6634 89
all 6635
imp 6636 89
imp 6637 6596
imp 6632 6638
+ 624 617
spec 6613 6640 6615
spec 6639 628 6641
+ 2961 617
+ 6643 1
= 6644 6618
imp 6645 89
all 6646
imp 6647 89
= 6564 6643
imp 6649 89
all 6650
imp 6651 89
+ 3557 619
= 6581 6653
imp 6654 89
all 6655
imp 6656 89
+ 6653 1
= 6658 5
imp 6659 89
all 6660
imp 6661 89
imp 6662 6596
imp 6657 6663
+ 624 354
spec 6613 6665 6615
spec 6664 6640 6666
= 6614 6665
= 6563 1
imp 6669 6596
spec 110 6614 1245
spec 6670 6665 6671
= 1 6643
addS 624 112
law 6674
refl 6665
law 6676
subst 6673 6665 6614 6675 6677
mp 6668 6672 6678
mp 6652 6667 6679
+ 2961 1
= 6681 2961
imp 6682 89
all 6683
imp 6684 89
+ 3557 1
= 6686 3557
imp 6687 89
all 6688
imp 6689 89
= 1027 5
imp 6691 89
all 6692
imp 6693 89
+ 3557 5
= 6658 6695
imp 6696 89
all 6697
imp 6698 89
imp 6694 6699
imp 6690 6700
+ 6599 1
= 6702 6599
imp 6703 89
all 6704
imp 6705 89
+ 6599 17
+ 6707 1
+ 6599 5
= 6708 6709
imp 6710 89
all 6711
imp 6712 89
imp 108 6713
imp 6706 6714
all 6715
+ 4593 1
= 6717 112
imp 6718 89
all 6719
imp 6720 89
+ 4593 17
+ 6722 1
= 6723 135
imp 6724 89
all 6725
imp 6726 89
imp 108 6727
imp 6721 6728
all 6729
all 6730
spec 144 624 1245
spec 6731 624 6732
spec 6716 354 6733
spec 6701 617 6734
spec 92 624 1245
mp 6685 6735 6736
mp 623 6737 1245
mp 6648 6680 6738
mp 6627 6642 6739
+ 933 1
= 6741 6388
imp 6742 89
all 6743
imp 6744 89
= 6619 933
imp 6746 89
all 6747
imp 6748 89
= 6633 6582
imp 6750 89
all 6751
imp 6752 89
+ 6582 1
= 6754 5
imp 6755 89
all 6756
imp 6757 89
imp 6758 6637
imp 6753 6759
+ 6599 1003
+ 6761 1
= 6762 17
imp 6763 89
all 6764
imp 6765 89
= 6762 5
imp 6767 89
all 6768
imp 6769 89
imp 108 6770
imp 6766 6771
all 6772
spec 125 6640 1245
spec 6773 627 6774
spec 6760 628 6775
* 619 168
+ 6777 1
= 6778 933
imp 6779 89
all 6780
imp 6781 89
= 6619 6777
imp 6783 89
all 6784
imp 6785 89
* 829 354
= 6633 6787
imp 6788 89
all 6789
imp 6790 89
+ 6787 1
= 6792 5
imp 6793 89
all 6794
imp 6795 89
imp 6796 6637
imp 6791 6797
* 617 6
spec 6773 6799 6774
spec 6798 627 6800
= 6640 6799
= 6618 1
imp 6803 6637
spec 110 6640 1245
spec 6804 6799 6805
= 1 6777
mulS 617 5
law 6808
refl 6799
law 6810
subst 6807 6799 6640 6809 6811
mp 6802 6806 6812
mp 6786 6801 6813
= 6792 1101
imp 6815 89
all 6816
imp 6817 89
imp 3385 6818
imp 3556 6819
= 1004 1003
imp 6821 89
all 6822
imp 6823 89
* 1003 17
+ 6825 1
= 6826 1253
imp 6827 89
all 6828
imp 6829 89
imp 108 6830
imp 6824 6831
all 6832
= 1380 112
imp 6834 89
all 6835
imp 6836 89
* 1203 17
+ 6838 1
= 6839 148
imp 6840 89
all 6841
imp 6842 89
imp 108 6843
imp 6837 6844
all 6845
all 6846
spec 157 617 1245
spec 6847 617 6848
spec 6833 6 6849
spec 6820 1 6850
mp 3552 6851 3591
mp 186 6852 1245
mp 6782 6814 6853
mp 6749 6776 6854
= 628 628
spec 6743 17 1245
mp 6856 6857 6502
intro 6858
mp 6745 6855 6859
mp 6623 6740 6860
mp 6578 6617 6861
= 628 625
= 6388 1
imp 6864 6592
spec 110 628 1245
spec 6865 625 6866
= 1 6371
refl 625
law 6869
subst 6868 625 420 1245 6870
subst 6864 420 625 6871 1245
mp 6863 6867 6872
mp 6574 6862 6873
mp 6568 6569 6874
intro 6875
imp 204 89
spec 615 1 1245
spec 614 5 6878
mp 6877 6879 1245
mp 186 6876 6880
intro 6881
dne 6882
intro 6883
intro 6884
intro 6885
gen 6886
gen 6887
gen 6888
gen 6889
gen 6890
gen 6891
mp 638 6562 6892
intro 6893
imp 2816 89
spec 210 1 1245
spec 209 5 6896
imp 343 335
spec 206 5 1245
spec 6898 1 6899
mp 200 6900 1245
mp 204 6897 6901
imp 2815 121
spec 110 5 1245
spec 6903 1 6904
subst 2816 1 5 1245 2820
mp 104 6905 6906
mp 108 1245 6907
intro 6908
mp 6895 6902 6909
intro 6910
gen 6911
gen 6912
mp 616 6894 6913
intro 6914
+ 5 243
= 6916 127
spec 5761 243 1245
* 5 484
+ 17 6919
= 6920 1
= 25 42
spec 15 5 1245
spec 6922 243 6923
subst 6921 244 127 6336 6924
mp 6917 6918 6925
intro 6926
mp 5763 1245 6927
intro 6928
gen 6929
mp 247 6331 6930
intro 6931
dne 6932
intro 6933
gen 6934
gen 6935
gen 6936
gen 6937
mp 613 6915 6938
intro 6939
= 7 127
imp 6941 89
all 6942
imp 6943 89
* 6 420
s 6945
* 6946 1
* 5603 17
s 6948
= 6947 6949
imp 6950 89
all 6951
imp 6952 89
imp 6944 6953
all 6954
imp 6955 89
all 6956
imp 204 424
imp 300 6958
all 6959
* 6 568
s 6961
* 6962 1
* 4189 17
s 6964
= 6963 6965
imp 6966 89
all 6967
imp 6968 89
imp 479 6969
all 6970
imp 6971 89
all 6972
imp 6973 89
imp 6960 6974
imp 415 6975
spec 498 17 1245
spec 6976 5 6977
mp 549 6978 1245
mp 556 6979 1245
+ 5608 112
= 5 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 6194 6986
imp 6987 89
imp 755 5242
imp 739 6989
all 6990
all 6991
imp 6992 89
imp 6988 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
s 6333
* 483 420
+ 7000 17
* 6999 7001
+ 420 7002
= 7003 518
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 516 7008
imp 7009 89
* 5634 112
s 7011
* 5633 575
+ 7013 127
* 7012 7014
+ 575 7015
= 7016 577
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 574 7021
imp 7022 89
imp 584 7023
imp 567 7024
all 7025
all 7026
imp 7027 89
imp 7010 7028
imp 7029 89
s 373
* 237 127
+ 7032 5
* 7031 7033
+ 127 7034
spec 6996 7035 1245
= 25 483
imp 7037 89
all 7038
imp 7039 89
imp 121 4420
spec 175 5 1245
spec 7041 237 7042
= 128 483
imp 7044 89
all 7045
imp 7046 89
= 25 127
imp 7048 89
all 7049
imp 7050 89
= 113 420
imp 7052 89
all 7053
imp 7054 89
imp 5021 121
imp 7055 7056
= 128 17
imp 7058 89
all 7059
imp 7060 89
imp 108 691
imp 7061 7062
all 7063
spec 125 5 1245
spec 7064 112 7065
spec 7057 237 7066
mp 7051 7067 1245
+ 4088 1
= 7069 483
imp 7070 89
all 7071
imp 7072 89
= 128 4088
imp 7074 89
all 7075
imp 7076 89
* 51 420
= 5017 7078
imp 7079 89
all 7080
imp 7081 89
+ 7078 1
= 7083 5
imp 7084 89
all 7085
imp 7086 89
imp 7087 5021
imp 7082 7088
= 1011 17
imp 7090 89
all 7091
imp 7092 89
imp 108 5032
imp 7093 7094
all 7095
spec 125 112 1245
spec 7096 3684 7097
spec 7089 237 7098
= 112 3684
imp 2960 5021
spec 110 112 1245
spec 7101 3684 7102
= 1 4088
spec 56 112 1245
refl 3684
law 7106
subst 7104 3684 112 7105 7107
mp 7100 7103 7108
mp 7077 7099 7109
= 128 127
imp 7111 89
all 7112
imp 7113 89
= 7083 624
imp 7115 89
all 7116
imp 7117 89
imp 5021 7118
imp 3133 7119
= 287 619
imp 7121 89
all 7122
imp 7123 89
+ 3273 1
= 7125 933
imp 7126 89
all 7127
imp 7128 89
imp 108 7129
imp 7124 7130
all 7131
= 7125 148
imp 7133 89
all 7134
imp 7135 89
imp 108 7136
imp 549 7137
all 7138
all 7139
spec 157 51 1245
spec 7140 168 7141
spec 7132 112 7142
spec 7120 112 7143
mp 3129 7144 3142
spec 92 112 1245
mp 7114 7145 7146
mp 7073 7110 7147
mp 7047 7068 7148
mp 7040 7043 7149
mp 516 1245 7150
* 1 7033
+ 7152 127
* 7153 238
+ 7154 5
= 7035 7155
spec 7005 7153 1245
s 526
* 7158 7001
+ 420 7159
* 1 7001
+ 7161 420
* 7162 484
+ 7163 17
= 7160 7164
s 6195
* 5602 568
+ 7167 5
* 7166 7168
+ 568 7169
* 1 7168
+ 7171 568
* 7172 5603
+ 7173 5
= 7170 7174
all 7175
s 6218
* 5633 17
+ 7178 5
* 7177 7179
+ 17 7180
* 1 7179
+ 7182 17
* 7183 5634
+ 7184 5
= 7181 7185
all 7186
all 7187
spec 511 237 1245
spec 7188 127 7189
spec 7176 5 7190
spec 7165 1 7191
mp 7156 7157 7192
intro 7193
mp 7007 7151 7194
intro 7195
mp 7010 1245 7196
= 6273 7015
imp 7198 89
all 7199
imp 7200 89
* 4753 1
= 7202 5
imp 7203 89
all 7204
imp 7205 89
+ 746 5
= 7207 4790
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 4789 7212
imp 7213 89
imp 7206 7214
imp 4797 7215
+ 7167 112
* 6949 7217
= 169 4799
imp 7219 89
all 7220
imp 7221 89
+ 4804 17
= 779 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7222 7228
imp 7229 89
* 4799 1
= 7231 5
imp 7232 89
all 7233
imp 7234 89
+ 779 5
= 7236 7223
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7222 7241
imp 7242 89
imp 7235 7243
imp 7230 7244
all 7245
= 169 5370
imp 7247 89
all 7248
imp 7249 89
+ 5375 17
= 1017 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7250 7256
imp 7257 89
* 5370 1
= 7259 5
imp 7260 89
all 7261
imp 7262 89
+ 1017 5
= 7264 7251
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7250 7269
imp 7270 89
imp 7263 7271
imp 7258 7272
all 7273
all 7274
= 1160 518
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 516 7280
imp 7281 89
+ 1160 5
= 7283 518
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 516 7288
imp 7289 89
imp 530 7290
imp 7282 7291
all 7292
all 7293
all 7294
spec 544 568 1245
spec 7295 420 7296
spec 7275 5 7297
spec 7246 1 7298
spec 7216 7218 7299
mp 584 7300 1245
= 6273 7012
imp 7302 89
all 7303
imp 7304 89
* 829 575
s 7306
* 7307 127
s 7308
= 7202 7309
imp 7310 89
all 7311
imp 7312 89
* 7309 5
= 7202 7314
imp 7315 89
all 7316
imp 7317 89
imp 7313 7318
= 7231 17
imp 7320 89
all 7321
imp 7322 89
= 7231 69
imp 7324 89
all 7325
imp 7326 89
imp 7323 7327
all 7328
spec 320 6946 1245
spec 7329 6949 7330
spec 7319 7217 7331
= 7 568
imp 7333 89
all 7334
imp 7335 89
* 6 575
s 7337
* 7338 1
= 7339 7309
imp 7340 89
all 7341
imp 7342 89
imp 7336 7343
spec 7344 5 1245
mp 567 7345 1245
mp 7305 7332 7346
mp 7201 7301 7347
intro 7348
intro 7349
gen 7350
gen 7351
mp 7027 7197 7352
intro 7353
mp 7030 7036 7354
intro 7355
mp 6998 1245 7356
intro 7357
gen 7358
mp 6957 6980 7359
intro 7360
dne 7361
intro 7362
intro 7363
intro 7364
gen 7365
gen 7366
gen 7367
gen 7368
mp 608 6940 7369
intro 7370
mp 516 1245 1245
intro 7372
intro 7373
mp 524 1245 7374
intro 7375
dne 7376
mp 516 1245 7377
mp 522 1245 1245
intro 7379
intro 7380
mp 524 1245 7381
intro 7382
dne 7383
+ 568 17
= 7385 6981
imp 7386 89
all 7387
imp 7388 89
= 6195 17
imp 7390 89
all 7391
+ 575 112
+ 5639 127
= 7393 7394
imp 7395 89
all 7396
imp 7397 89
* 8 5603
+ 7399 112
= 7385 7400
spec 7396 8 1245
* 18 5634
+ 7403 127
= 5296 7404
* 5 5603
+ 7406 112
subst 2272 568 7407 1245 2381
* 17 5634
+ 7409 127
+ 7410 1
= 7411 7404
* 5634 5
= 1 7413
refl 6195
law 7415
subst 7414 6195 17 1245 7416
subst 1349 17 6195 7417 1351
+ 7410 7413
= 7419 1
* 127 420
* 1 7421
* 5 7421
* 5 420
+ 7424 112
+ 7423 7425
+ 5 7426
+ 2383 7427
+ 7422 7428
+ 1 7429
= 1 7404
= 7404 1
+ 7423 7424
+ 5 7433
+ 2383 7434
+ 7422 7435
+ 1 7436
+ 7437 112
* 420 568
* 5 7439
* 5 568
* 17 7439
* 17 568
+ 7442 7443
+ 17 7444
+ 7441 7445
+ 7440 7446
+ 5 7447
+ 7448 127
= 7449 1
+ 7436 112
+ 1 7451
+ 7447 127
+ 5 7453
= 7454 8
= 7453 1
+ 7435 112
+ 7422 7457
+ 7446 127
+ 7440 7459
+ 7440 1
= 7460 7461
= 7459 1
+ 7434 112
+ 2383 7464
+ 7445 127
+ 7441 7466
+ 7441 1
= 7467 7468
= 7466 1
+ 7433 112
+ 5 7471
+ 7444 127
+ 17 7473
= 7474 25
+ 7444 1
+ 7443 1
+ 7442 7477
= 7476 7478
* 568 575
* 112 7480
+ 7481 5
+ 7482 1
+ 7481 8
= 7483 7484
all 7485
spec 23 7423 1245
spec 7486 7424 7487
spec 7479 112 7488
refl 7472
law 7490
subst 7475 7471 7426 7489 7491
+ 7445 1
+ 17 7476
= 7493 7494
+ 112 8
= 159 7496
all 7497
spec 23 5 1245
spec 7498 7433 7499
spec 7495 112 7500
subst 7470 7472 7427 7492 7501
refl 7465
law 7503
subst 7469 7464 7427 7502 7504
+ 7446 1
+ 7441 7493
= 7506 7507
* 17 575
+ 7509 5
+ 7510 1
+ 7509 8
= 7511 7512
all 7513
spec 23 2383 1245
spec 7514 7434 7515
spec 7508 112 7516
subst 7463 7465 7428 7505 7517
refl 7458
law 7519
subst 7462 7457 7428 7518 7520
+ 7447 1
+ 7440 7506
= 7522 7523
* 17 7480
+ 7525 5
+ 7526 1
+ 7525 8
= 7527 7528
all 7529
spec 23 7422 1245
spec 7530 7435 7531
spec 7524 112 7532
subst 7456 7458 7429 7521 7533
refl 7452
law 7535
subst 7455 7451 7429 7534 7536
+ 7448 1
+ 5 7522
= 7538 7539
spec 23 1 1245
spec 22 7436 7541
spec 7540 112 7542
subst 7450 7452 7430 7537 7543
= 7404 2589
= 7403 1
+ 7421 420
+ 51 7547
* 13 7548
+ 5 17
+ 7439 568
+ 51 7551
* 7550 7552
= 7553 1
+ 7422 2383
+ 1 7555
+ 7556 7434
+ 7440 7441
+ 5 7558
+ 7559 7445
= 7560 1
+ 7555 7434
+ 1 7562
+ 7558 7445
+ 5 7564
= 7565 8
+ 7558 1
+ 7440 7468
= 7567 7568
spec 7530 2383 7531
spec 7569 7434 7570
refl 7563
law 7572
subst 7566 7562 7436 7571 7573
+ 7559 1
+ 5 7567
= 7575 7576
spec 22 7555 7541
spec 7577 7434 7578
subst 7561 7563 7437 7574 7579
* 1 7548
* 5 7548
+ 7581 7582
* 5 7552
* 17 7552
+ 7584 7585
= 7586 1
+ 7556 7582
+ 7559 7585
= 7589 7575
= 7585 1
* 5 51
* 5 7547
+ 7592 7593
* 17 51
* 17 7551
+ 7595 7596
= 7597 1
+ 5 7593
+ 17 7596
= 7600 25
+ 7439 1
* 17 7602
+ 7442 70
= 7603 7604
* 112 8
+ 148 309
= 7606 7607
all 7608
spec 74 5 1245
spec 7609 7421 7610
spec 7605 420 7611
refl 7599
law 7613
subst 7601 7593 7433 7612 7614
+ 1 7596
= 7597 7616
spec 53 5 1245
refl 7594
law 7619
subst 7617 7592 5 7618 7620
subst 7598 7599 7434 7615 7621
* 17 287
+ 7595 70
= 7623 7624
spec 7609 51 7610
spec 7625 7547 7626
subst 7591 7594 7434 7622 7627
refl 7588
law 7629
subst 7590 7582 7434 7628 7630
+ 1 7585
= 7586 7632
= 7584 1
* 1 7547
+ 52 7635
* 5 7551
+ 7592 7637
= 7638 1
+ 1 7635
+ 5 7637
= 7641 8
* 5 7602
+ 7440 59
= 7643 7644
spec 74 1 1245
spec 73 7421 7646
spec 7645 420 7647
refl 7640
law 7649
subst 7642 7635 7555 7648 7650
+ 1 7637
= 7638 7652
spec 53 1 1245
refl 7636
law 7655
subst 7653 52 1 7654 7656
subst 7639 7640 7556 7651 7657
* 5 287
+ 7592 59
= 7659 7660
spec 73 51 7646
spec 7661 7547 7662
subst 7634 7636 7556 7658 7663
refl 7583
law 7665
subst 7633 7581 7556 7664 7666
subst 7587 7588 7557 7631 7667
* 7550 1
+ 59 70
= 7669 7670
spec 80 1 1245
spec 79 5 7672
spec 7671 7548 7673
subst 7554 7583 7557 7668 7674
subst 7554 7557 7437 7580 7675
* 13 5603
* 7550 5634
= 7678 7669
= 5634 1
+ 7547 51
+ 7551 51
= 7682 1
+ 51 420
+ 7421 7684
+ 7439 287
+ 51 7602
= 7686 7687
+ 7480 8
+ 7480 1
+ 5 7690
= 7689 7691
all 7692
spec 34 7421 1245
spec 7693 51 7694
spec 7688 420 7695
+ 420 51
+ 7421 7697
+ 568 51
+ 7439 7699
= 7700 7602
+ 1 568
= 1011 7702
spec 15 420 1245
spec 7703 51 7704
refl 7698
law 7706
subst 7701 7697 7684 7705 7707
+ 7551 1
+ 7439 1011
= 7709 7710
+ 7480 5
+ 7712 1
= 7713 7689
all 7714
spec 23 7421 1245
spec 7715 420 7716
spec 7711 51 7717
subst 7683 7698 7685 7708 7718
subst 7683 7685 7548 7696 7719
s 7547
= 1 7682
+ 7547 0
s 7723
+ 7551 0
s 7725
= 7726 193
add0 7547
law 7728
refl 7724
law 7730
subst 7727 7723 7547 7729 7731
addS 7547 0
law 7733
subst 7683 7724 7721 7732 7734
refl 7681
law 7736
subst 7722 7681 7721 7735 7737
= 5634 193
= 5633 1
+ 51 127
* 7741 420
* 7684 568
= 7743 1
+ 420 7421
spec 7703 7421 7704
+ 7078 7421
* 51 568
+ 7748 7439
+ 1 7439
= 7749 7750
spec 56 420 1245
refl 7747
law 7753
subst 7751 7078 420 7752 7754
* 7684 1
* 420 1
+ 55 7757
= 7756 7758
+ 51 5
* 7760 1
+ 55 59
= 7761 7762
all 7763
spec 80 51 1245
spec 7764 127 7765
spec 7759 420 7766
subst 7744 7747 7745 7755 7767
subst 7744 7745 7547 7746 7768
* 1 568
= 5633 7770
= 619 1
+ 127 51
= 5017 2594
spec 15 127 1245
spec 7774 51 7775
= 1 7697
= 7697 1
+ 127 0
s 7779
+ 420 0
s 7781
= 7782 193
add0 127
law 7784
refl 7780
law 7786
subst 7783 7779 127 7785 7787
addS 127 0
law 7789
subst 7778 7780 617 7788 7790
refl 7773
law 7792
subst 7777 7773 617 7791 7793
subst 7772 7773 7741 7776 7794
refl 5602
law 7796
subst 7771 617 7741 7795 7797
subst 7740 7742 7547 7769 7798
refl 5603
law 7800
subst 7739 5602 7547 7799 7801
subst 7680 7721 7681 7738 7802
subst 7680 7681 7548 7720 7803
refl 7677
law 7805
subst 7679 5603 7548 7804 7806
= 7403 5639
spec 6922 1 6923
refl 7399
law 7810
subst 7808 8 13 7809 7811
subst 7546 7677 7549 7807 7812
subst 7546 7549 7437 7676 7813
refl 7400
law 7815
subst 7545 7399 7437 7814 7816
subst 7432 7438 7430 7544 7817
subst 7431 7400 7430 7818 7816
+ 7427 7556
+ 7443 127
+ 7442 7821
+ 17 7822
+ 7823 7559
= 7824 1
+ 2383 7426
+ 7422 7826
+ 1 7827
+ 5 7828
+ 7441 7822
+ 7440 7830
+ 5 7831
+ 17 7832
= 7833 1
+ 5 7827
+ 1 7835
+ 17 7831
+ 5 7837
= 7838 8
= 7837 1
+ 5 7826
+ 7422 7841
+ 17 7830
+ 7440 7843
= 7844 7461
+ 17 7468
+ 7441 25
= 7846 7847
+ 5 113
= 7496 7849
all 7850
spec 34 5 1245
spec 7851 2383 7852
spec 7848 7426 7853
refl 7842
law 7855
subst 7845 7841 7428 7854 7856
+ 17 7461
+ 7440 25
= 7858 7859
spec 7851 7422 7852
spec 7860 7826 7861
subst 7840 7842 7429 7857 7862
refl 7836
law 7864
subst 7839 7835 7429 7863 7865
spec 7851 1 7852
spec 32 7827 7867
subst 7834 7836 7430 7866 7868
+ 7426 7556
+ 5 7870
+ 7822 7559
+ 17 7872
= 7873 25
= 7872 1
+ 2383 7425
+ 7422 7876
+ 1 7877
+ 7423 7878
+ 7441 7821
+ 7440 7880
+ 5 7881
+ 7442 7882
= 7883 1
+ 7423 7877
+ 1 7885
+ 7442 7881
+ 5 7887
= 7888 8
= 7887 1
+ 7423 7876
+ 7422 7891
+ 7442 7880
+ 7440 7893
= 7894 7461
+ 7442 7468
+ 7442 1
+ 7441 7897
= 7896 7898
+ 7481 1
+ 5 7900
= 7484 7901
all 7902
spec 34 7423 1245
spec 7903 2383 7904
spec 7899 7425 7905
refl 7892
law 7907
subst 7895 7891 7826 7906 7908
+ 7442 7461
+ 7440 7897
= 7910 7911
spec 7903 7422 7904
spec 7912 7876 7913
subst 7890 7892 7827 7909 7914
refl 7886
law 7916
subst 7889 7885 7827 7915 7917
+ 7442 8
+ 5 7897
= 7919 7920
spec 7903 1 7904
spec 7921 7877 7922
subst 7884 7886 7828 7918 7923
+ 7425 7556
+ 7423 7925
+ 7821 7559
+ 7442 7927
= 7928 7897
= 7927 1
+ 2383 112
+ 7422 7931
+ 1 7932
+ 7424 7933
+ 7441 127
+ 7440 7935
+ 5 7936
+ 7443 7937
= 7938 1
+ 7424 7932
+ 1 7940
+ 7443 7936
+ 5 7942
= 7943 8
= 7942 1
+ 7424 7931
+ 7422 7946
+ 7443 7935
+ 7440 7948
= 7949 7461
+ 7443 7468
+ 7441 7477
= 7951 7952
* 112 575
+ 7954 8
+ 7954 1
+ 5 7956
= 7955 7957
all 7958
spec 34 7424 1245
spec 7959 2383 7960
spec 7953 112 7961
refl 7947
law 7963
subst 7950 7946 7876 7962 7964
+ 7443 7461
+ 7440 7477
= 7966 7967
spec 7959 7422 7960
spec 7968 7931 7969
subst 7945 7947 7877 7965 7970
refl 7941
law 7972
subst 7944 7940 7877 7971 7973
+ 7443 8
+ 5 7477
= 7975 7976
spec 7959 1 7960
spec 7977 7932 7978
subst 7939 7941 7878 7974 7979
+ 112 7556
+ 7424 7981
+ 127 7559
+ 7443 7983
= 7984 7477
= 7983 1
+ 112 7555
+ 1 7987
+ 127 7558
+ 5 7989
= 7990 8
= 7989 1
+ 112 2383
+ 7422 7993
+ 127 7441
+ 7440 7995
= 7996 7461
= 128 2589
spec 15 112 1245
spec 7998 2383 7999
refl 7994
law 8001
subst 7997 7993 7931 8000 8002
+ 127 7461
+ 7440 128
= 8004 8005
+ 420 8
+ 5 5017
= 8007 8008
all 8009
spec 34 112 1245
spec 8010 7422 8011
spec 8006 2383 8012
subst 7992 7994 7932 8003 8013
refl 7988
law 8015
subst 7991 7987 7932 8014 8016
+ 127 8
+ 5 128
= 8018 8019
spec 8010 1 8011
spec 8020 7555 8021
subst 7986 7988 7933 8017 8022
refl 7982
law 8024
subst 7985 7981 7933 8023 8025
+ 7821 1
+ 7443 128
= 8027 8028
+ 7954 5
+ 8030 1
= 8031 7955
all 8032
spec 23 7424 1245
spec 8033 112 8034
spec 8029 7556 8035
subst 7930 7982 7934 8026 8036
subst 7930 7934 7878 7980 8037
refl 7926
law 8039
subst 7929 7925 7878 8038 8040
+ 7822 1
+ 7442 8027
= 8042 8043
spec 7486 7425 7487
spec 8044 7556 8045
subst 7875 7926 7879 8041 8046
subst 7875 7879 7828 7924 8047
refl 7871
law 8049
subst 7874 7870 7828 8048 8050
+ 7823 1
+ 17 8042
= 8052 8053
spec 7498 7426 7499
spec 8054 7556 8055
subst 7825 7871 7829 8051 8056
subst 7825 7829 7430 7869 8057
+ 7427 6195
+ 7823 7413
= 8060 8052
= 7413 1
* 7548 1
* 7552 5
= 8064 1
* 7547 1
+ 55 8066
* 7551 5
+ 218 8068
= 8069 1
+ 1 8066
+ 5 8068
= 8072 8
= 8068 1
* 7421 1
+ 8075 7757
* 7439 5
* 568 5
+ 8077 8078
= 8079 1
+ 7422 7757
+ 7440 8078
= 8082 7461
* 568 1
= 8084 7770
spec 66 420 1245
spec 8085 1 8086
refl 8081
law 8088
subst 8083 7757 2383 8087 8089
+ 1 8078
= 8079 8091
= 8077 1
* 127 2383
* 420 7441
= 8095 1
* 1 127
* 8097 420
* 7424 1
* 5 7757
= 8099 8100
spec 86 1 1245
spec 85 127 8102
spec 8101 420 8103
* 127 1
* 8105 420
* 420 5
* 8107 568
= 8108 7770
= 7757 2383
spec 66 127 1245
spec 8110 1 8111
refl 8106
law 8113
subst 8109 8105 8097 8112 8114
= 1 8108
* 8107 1
* 420 59
= 8117 8118
* 8078 1
* 568 59
= 8120 8121
all 8122
spec 86 127 1245
spec 8123 1 8124
spec 8119 420 8125
subst 8116 8106 8094 8126 8114
subst 8096 8106 8098 8115 8127
subst 8096 8098 7422 8104 8128
* 127 7757
* 420 8078
= 8131 7757
refl 8130
law 8133
subst 8132 7757 2383 8087 8134
* 7439 1
* 420 8084
= 8136 8137
spec 8123 420 8124
spec 8138 1 8139
subst 8093 8130 8094 8135 8140
subst 8093 8094 7422 8129 8141
refl 8076
law 8143
subst 8092 8075 7422 8142 8144
subst 8080 8081 7555 8090 8145
* 7551 1
+ 8136 8084
= 8147 8148
* 7712 1
* 7480 1
+ 8151 59
= 8150 8152
all 8153
spec 80 7421 1245
spec 8154 420 8155
spec 8149 1 8156
subst 8074 8076 7555 8146 8157
refl 8071
law 8159
subst 8073 8066 7555 8158 8160
+ 1 8068
= 8069 8162
spec 56 1 1245
refl 8067
law 8165
subst 8163 55 1 8164 8166
subst 8070 8071 7556 8161 8167
* 7552 1
+ 55 8147
= 8169 8170
spec 7764 7547 7765
spec 8171 1 8172
subst 8065 8067 7556 8168 8173
= 7413 64
subst 8175 5603 7548 7804 7416
subst 8062 8063 7556 8174 8176
refl 8059
law 8178
subst 8061 6195 7556 8177 8179
+ 1 7413
= 7419 8181
= 7410 1
= 7410 2589
= 7409 1
= 7409 70
refl 7406
law 8187
subst 8186 5603 7548 7804 8188
subst 8185 7582 7434 7628 8189
refl 7407
law 8191
subst 8184 7406 7434 8190 8192
subst 8183 7464 7427 7502 8193
+ 7407 6195
refl 8195
law 8196
subst 8182 7407 7427 8194 8197
subst 7420 8059 7820 8180 8198
subst 7420 7820 7430 8058 8199
subst 7420 7430 7400 7819 8200
subst 7412 6195 17 7418 8201
subst 7405 7407 568 7408 8202
mp 7401 7402 8203
intro 8204
mp 7398 1245 8205
intro 8206
gen 8207
mp 7392 1245 8208
intro 8209
dne 8210
mp 7389 1245 8211
intro 8212
gen 8213
mp 521 7384 8214
intro 8215
dne 8216
mp 535 7378 8217
intro 8218
intro 8219
intro 8220
gen 8221
gen 8222
gen 8223
gen 8224
gen 8225
mp 545 7371 8226
intro 8227
+ 2263 17
* 722 8229
+ 112 8230
= 8231 1
* 5 112
* 1 8233
* 17 112
* 1 8235
* 112 112
* 17 8237
* 1 8238
+ 17 8235
+ 5 8240
+ 8239 8241
+ 8236 8242
+ 8234 8243
+ 64 8244
* 5 8229
+ 8246 112
* 8247 617
+ 8248 17
= 1 8249
= 8249 1
+ 8239 8240
+ 8236 8252
+ 8234 8253
+ 64 8254
+ 8255 5
* 5 17
* 17 127
* 5 8258
* 112 127
* 5 8260
* 127 127
* 112 8262
* 5 8263
+ 112 8260
+ 8264 8265
+ 8261 8266
+ 8259 8267
+ 8257 8268
+ 8269 17
= 8270 1
+ 8254 5
+ 64 8272
+ 8268 17
+ 8257 8274
+ 8257 1
= 8275 8276
= 8274 1
+ 8253 5
+ 8234 8279
+ 8267 17
+ 8259 8281
+ 8259 1
= 8282 8283
= 8281 1
+ 8252 5
+ 8236 8286
+ 8266 17
+ 8261 8288
+ 8261 1
= 8289 8290
= 8288 1
+ 8240 5
+ 8239 8293
+ 8265 17
+ 8264 8295
+ 8264 1
= 8296 8297
= 8295 1
+ 5 8235
+ 17 8300
+ 112 25
+ 17 113
= 8302 8303
all 8020
spec 34 17 1245
spec 8305 5 8306
spec 8304 8235 8307
+ 8235 5
+ 17 8309
+ 8260 17
+ 112 8311
= 8312 113
+ 8260 1
+ 1 8260
= 8314 8315
spec 15 8235 1245
spec 8316 5 8317
refl 8310
law 8319
subst 8313 8309 8300 8318 8320
+ 8265 1
+ 112 8314
= 8322 8323
+ 5100 1
= 8325 8018
all 8326
spec 23 17 1245
spec 8327 8235 8328
spec 8324 5 8329
subst 8299 8310 8301 8321 8330
subst 8299 8301 8241 8308 8331
refl 8294
law 8333
subst 8298 8293 8241 8332 8334
+ 8266 1
+ 8264 8322
= 8336 8337
* 420 420
* 127 8339
* 17 8340
+ 8341 5
+ 8342 1
+ 8341 8
= 8343 8344
all 8345
spec 23 8239 1245
spec 8346 8240 8347
spec 8338 5 8348
subst 8292 8294 8242 8335 8349
refl 8287
law 8351
subst 8291 8286 8242 8350 8352
+ 8267 1
+ 8261 8336
= 8354 8355
* 17 7421
+ 8357 5
+ 8358 1
+ 8357 8
= 8359 8360
all 8361
spec 23 8236 1245
spec 8362 8252 8363
spec 8356 5 8364
subst 8285 8287 8243 8353 8365
refl 8280
law 8367
subst 8284 8279 8243 8366 8368
+ 8268 1
+ 8259 8354
= 8370 8371
* 112 420
* 17 8373
+ 8374 5
+ 8375 1
+ 8374 8
= 8376 8377
all 8378
spec 23 8234 1245
spec 8379 8253 8380
spec 8372 5 8381
subst 8278 8280 8244 8369 8382
refl 8273
law 8384
subst 8277 8272 8244 8383 8385
+ 8269 1
+ 8257 8370
= 8387 8388
+ 8309 1
+ 8235 8
= 8390 8391
all 8392
spec 23 64 1245
spec 8393 8254 8394
spec 8389 5 8395
subst 8271 8273 8245 8386 8396
= 8249 42
= 8248 1
+ 8236 17
+ 64 8400
+ 51 112
* 8401 8402
+ 8261 112
+ 8257 8404
* 8405 7741
= 8406 1
+ 64 8234
+ 8408 8253
+ 8257 8259
+ 8410 1
+ 8257 8283
= 8411 8412
spec 8393 8234 8394
spec 8413 8253 8414
* 64 8402
* 8400 8402
+ 8416 8417
* 8257 7741
* 8404 7741
+ 8419 8420
= 8421 1
+ 8408 8417
+ 8410 8420
= 8424 8411
= 8420 1
+ 8236 8239
+ 8427 8240
+ 8261 8264
+ 8429 1
+ 8261 8297
= 8430 8431
spec 8362 8239 8363
spec 8432 8240 8433
* 8236 8402
* 17 8402
+ 8435 8436
* 8261 7741
* 112 7741
+ 8438 8439
= 8440 1
+ 8427 8436
+ 8429 8439
= 8443 8430
= 8439 1
+ 7595 8235
* 112 51
+ 8447 8260
= 8448 8315
spec 53 17 1245
refl 8446
law 8451
subst 8449 7595 17 8450 8452
* 112 287
+ 8447 309
= 8454 8455
* 127 8
* 127 5
+ 8458 8105
= 8457 8459
all 8460
spec 74 17 1245
spec 8461 51 8462
spec 8456 112 8463
subst 8445 8446 8240 8453 8464
refl 8442
law 8466
subst 8444 8436 8240 8465 8467
+ 1 8439
= 8440 8469
= 8438 1
* 8236 51
* 8236 112
+ 8472 8473
* 8261 51
* 8261 127
+ 8475 8476
= 8477 1
+ 8236 8473
+ 8261 8476
= 8480 8290
= 8476 1
* 8235 112
* 1 8483
* 8260 127
* 5 8485
= 8486 59
* 8260 1
* 112 8105
= 8488 8489
* 8458 1
* 127 59
= 8491 8492
all 8493
spec 86 17 1245
spec 8494 112 8495
spec 8490 112 8496
refl 8484
law 8498
subst 8487 8483 8238 8497 8499
* 8261 1
* 5 8488
= 8501 8502
spec 85 8235 8102
spec 8503 112 8504
subst 8482 8484 8239 8500 8505
refl 8479
law 8507
subst 8481 8473 8239 8506 8508
+ 1 8476
= 8477 8510
spec 53 8236 1245
refl 8474
law 8513
subst 8511 8472 8236 8512 8514
subst 8478 8479 8427 8509 8515
* 8261 287
+ 8475 8501
= 8517 8518
* 8357 8
* 8357 5
* 8357 1
+ 8521 8522
= 8520 8523
all 8524
spec 74 8236 1245
spec 8525 51 8526
spec 8519 112 8527
subst 8471 8474 8427 8516 8528
refl 8437
law 8530
subst 8470 8435 8427 8529 8531
subst 8441 8442 8428 8468 8532
* 8404 1
+ 8501 309
= 8534 8535
* 8358 1
+ 8522 59
= 8537 8538
all 8539
spec 80 8236 1245
spec 8540 17 8541
spec 8536 8402 8542
subst 8426 8437 8428 8533 8543
subst 8426 8428 8253 8434 8544
refl 8423
law 8546
subst 8425 8417 8253 8545 8547
+ 1 8420
= 8421 8549
= 8419 1
* 64 51
* 64 112
+ 8552 8553
* 8257 51
* 8257 127
+ 8555 8556
= 8557 1
+ 64 8553
+ 8257 8556
= 8560 8276
* 8257 1
* 5 70
= 8562 8563
spec 85 5 8102
spec 8564 112 8565
refl 8559
law 8567
subst 8561 8553 8234 8566 8568
+ 1 8556
= 8557 8570
spec 53 64 1245
refl 8554
law 8573
subst 8571 8552 64 8572 8574
subst 8558 8559 8408 8569 8575
* 8257 287
+ 8555 8562
= 8577 8578
* 8235 8
* 8235 5
* 8235 1
+ 8581 8582
= 8580 8583
all 8584
spec 74 64 1245
spec 8585 51 8586
spec 8579 112 8587
subst 8551 8554 8408 8576 8588
refl 8418
law 8590
subst 8550 8416 8408 8589 8591
subst 8422 8423 8409 8548 8592
* 8405 1
+ 8562 8534
= 8594 8595
* 8309 1
+ 8582 59
= 8597 8598
all 8599
spec 80 64 1245
spec 8600 8400 8601
spec 8596 8402 8602
subst 8407 8418 8409 8593 8603
subst 8407 8409 8255 8415 8604
* 8401 354
* 8405 617
= 8607 8594
= 617 1
+ 112 51
spec 7998 51 7999
= 1 7773
= 7773 1
+ 112 0
s 8614
= 7780 193
add0 112
law 8617
refl 8615
law 8619
subst 8616 8614 112 8618 8620
addS 112 0
law 8622
subst 8613 8615 354 8621 8623
refl 8610
law 8625
subst 8612 8610 354 8624 8626
subst 8609 8610 8402 8611 8627
refl 8606
law 8629
subst 8608 354 8402 8628 8630
* 1 617
= 8248 8632
= 8247 1
+ 64 8236
+ 8635 17
+ 8257 8261
+ 8637 1
+ 8257 8290
= 8638 8639
spec 8393 8236 8394
spec 8640 17 8641
= 8247 5296
= 8246 1
* 1 8300
* 5 25
+ 8257 59
= 8646 8647
spec 73 5 7646
spec 8648 8235 8649
= 8246 59
= 8229 1
= 8229 42
= 8105 8097
spec 66 112 1245
spec 8654 17 8655
refl 501
law 8657
subst 8653 404 8235 8656 8658
subst 8652 8309 8300 8318 8659
refl 504
law 8661
subst 8651 501 8300 8660 8662
subst 8644 8645 8635 8650 8663
refl 505
law 8665
subst 8643 504 8635 8664 8666
subst 8634 8636 8401 8642 8667
refl 506
law 8669
subst 8633 505 8401 8668 8670
subst 8399 8606 8403 8631 8671
subst 8399 8403 8255 8605 8672
refl 507
law 8674
subst 8398 506 8255 8673 8675
subst 8251 8256 8245 8397 8676
subst 8250 507 8245 8677 8675
+ 8239 8300
+ 8236 8679
+ 8234 8680
+ 64 8681
+ 17 8682
+ 17 8260
+ 8264 8684
+ 8261 8685
+ 8259 8686
+ 8257 8687
+ 112 8688
= 8689 1
+ 17 8681
+ 64 8691
+ 112 8687
+ 8257 8693
= 8694 8276
= 8693 1
+ 17 8680
+ 8234 8697
+ 112 8686
+ 8259 8699
= 8700 8283
= 8699 1
+ 17 8679
+ 8236 8703
+ 112 8685
+ 8261 8705
= 8706 8290
= 8705 1
+ 8239 8301
+ 112 8684
+ 8264 8710
= 8711 8297
refl 8709
law 8713
subst 8712 8301 8241 8308 8714
+ 112 8297
+ 8264 113
= 8716 8717
spec 8305 8239 8306
spec 8718 8300 8719
subst 8708 8709 8242 8715 8720
refl 8704
law 8722
subst 8707 8703 8242 8721 8723
+ 112 8290
+ 8261 113
= 8725 8726
spec 8305 8236 8306
spec 8727 8679 8728
subst 8702 8704 8243 8724 8729
refl 8698
law 8731
subst 8701 8697 8243 8730 8732
+ 112 8283
+ 8259 113
= 8734 8735
spec 8305 8234 8306
spec 8736 8680 8737
subst 8696 8698 8244 8733 8738
refl 8692
law 8740
subst 8695 8691 8244 8739 8741
+ 112 8276
+ 8257 113
= 8743 8744
spec 8305 64 8306
spec 8745 8681 8746
subst 8690 8692 8245 8742 8747
= 8231 113
= 8230 1
* 1 112
+ 1 8751
+ 51 8752
* 8753 8300
* 5 127
+ 5 8755
+ 51 8756
* 8757 8684
= 8758 1
+ 8234 8427
+ 64 8760
+ 8300 8761
+ 8259 8429
+ 8257 8763
+ 8684 8764
= 8765 1
+ 8239 8235
+ 8236 8767
+ 8234 8768
+ 64 8769
+ 5 8770
+ 8264 8260
+ 8261 8772
+ 8259 8773
+ 8257 8774
+ 17 8775
= 8776 1
+ 5 8769
+ 64 8778
+ 17 8774
+ 8257 8780
= 8781 8276
= 8780 1
+ 5 8768
+ 8234 8784
+ 17 8773
+ 8259 8786
= 8787 8283
= 8786 1
+ 5 8767
+ 8236 8790
+ 17 8772
+ 8261 8792
= 8793 8290
+ 17 8297
+ 8264 25
= 8795 8796
spec 7851 8239 7852
spec 8797 8235 8798
refl 8791
law 8800
subst 8794 8790 8679 8799 8801
+ 17 8290
+ 8261 25
= 8803 8804
spec 7851 8236 7852
spec 8805 8767 8806
subst 8789 8791 8680 8802 8807
refl 8785
law 8809
subst 8788 8784 8680 8808 8810
+ 17 8283
+ 8259 25
= 8812 8813
spec 7851 8234 7852
spec 8814 8768 8815
subst 8783 8785 8681 8811 8816
refl 8779
law 8818
subst 8782 8778 8681 8817 8819
+ 17 8276
+ 8257 25
= 8821 8822
spec 7851 64 7852
spec 8823 8769 8824
subst 8777 8779 8682 8820 8825
+ 8235 8761
+ 5 8827
+ 8260 8764
+ 17 8829
= 8830 25
= 8829 1
+ 8235 8760
+ 64 8833
+ 8260 8763
+ 8257 8835
= 8836 8276
= 8835 1
+ 8235 8427
+ 8234 8839
+ 8260 8429
+ 8259 8841
= 8842 8283
= 8841 1
+ 8235 8239
+ 8236 8845
+ 8260 8264
+ 8261 8847
= 8848 8290
spec 8316 8239 8317
refl 8846
law 8851
subst 8849 8845 8767 8850 8852
+ 8260 8290
+ 8261 8314
= 8854 8855
+ 7421 8
+ 7421 1
+ 5 8858
= 8857 8859
all 8860
spec 34 8235 1245
spec 8861 8236 8862
spec 8856 8239 8863
subst 8844 8846 8768 8853 8864
refl 8840
law 8866
subst 8843 8839 8768 8865 8867
+ 8260 8283
+ 8259 8314
= 8869 8870
spec 8861 8234 8862
spec 8871 8427 8872
subst 8838 8840 8769 8868 8873
refl 8834
law 8875
subst 8837 8833 8769 8874 8876
+ 8260 8276
+ 8257 8314
= 8878 8879
spec 8861 64 8862
spec 8880 8760 8881
subst 8832 8834 8770 8877 8882
refl 8828
law 8884
subst 8831 8827 8770 8883 8885
+ 8684 1
+ 17 8314
= 8887 8888
spec 7498 8235 7499
spec 8889 8761 8890
subst 8766 8828 8771 8886 8891
subst 8766 8771 8682 8826 8892
* 51 8300
* 8752 8300
+ 8894 8895
* 51 8684
* 8756 8684
+ 8897 8898
= 8899 1
+ 8300 8895
+ 8684 8898
= 8902 8887
= 8898 1
+ 8234 8239
+ 8635 8905
+ 8259 8264
+ 8637 8907
= 8908 1
+ 8236 8905
+ 64 8910
+ 8261 8907
+ 8257 8912
= 8913 8276
+ 8261 8283
+ 8259 8290
= 8915 8916
+ 8357 1
+ 5 8918
= 8360 8919
all 8920
spec 34 8236 1245
spec 8921 8234 8922
spec 8917 8239 8923
refl 8911
law 8925
subst 8914 8910 8760 8924 8926
spec 8640 8905 8641
subst 8909 8911 8761 8927 8928
* 8751 8300
+ 8645 8930
* 5 8684
* 8755 8684
+ 8932 8933
= 8934 1
+ 8635 8930
+ 8637 8933
= 8937 8638
= 8933 1
* 8751 5
* 8751 8235
+ 8940 8941
* 8755 17
* 8755 8260
+ 8943 8944
= 8945 1
+ 8234 8941
+ 8259 8944
= 8948 8283
= 8944 1
* 112 8235
* 1 8951
* 127 8260
* 5 8953
= 8954 59
= 8953 1
* 404 112
* 2263 127
= 8958 8097
refl 8957
law 8960
subst 8959 404 8235 8656 8961
= 1 8958
* 2263 1
* 127 309
= 8964 8965
all 8119
spec 86 112 1245
spec 8967 17 8968
spec 8966 112 8969
subst 8963 8957 8951 8970 8961
subst 8956 8957 8483 8962 8971
subst 8956 8483 8238 8497 8972
refl 8952
law 8974
subst 8955 8951 8238 8973 8975
* 8755 1
* 5 8105
= 8977 8978
spec 85 112 8102
spec 8979 8235 8980
subst 8950 8952 8239 8976 8981
refl 8947
law 8983
subst 8949 8941 8239 8982 8984
+ 1 8944
= 8945 8986
= 8943 1
* 1 148
* 5 146
= 8990 59
spec 8654 5 8655
refl 8989
law 8993
subst 8991 148 8233 8992 8994
spec 8979 5 8980
subst 8988 8989 8234 8995 8996
refl 8942
law 8998
subst 8987 8940 8234 8997 8999
subst 8946 8947 8905 8985 9000
* 8755 25
+ 8943 8977
= 9002 9003
* 17 420
* 9005 8
* 9005 5
* 9005 1
+ 9007 9008
= 9006 9009
all 9010
spec 74 8751 1245
spec 9011 5 9012
spec 9004 8235 9013
subst 8939 8942 8905 9001 9014
refl 8936
law 9016
subst 8938 8930 8905 9015 9017
+ 1 8933
= 8934 9019
refl 8931
law 9021
subst 9020 8645 8635 8650 9022
subst 8935 8936 8906 9018 9023
* 8756 1
+ 59 8977
= 9025 9026
spec 79 8751 7672
spec 9027 8300 9028
subst 8904 8931 8906 9024 9029
subst 8904 8906 8761 8929 9030
refl 8901
law 9032
subst 8903 8895 8761 9031 9033
+ 1 8898
= 8899 9035
= 8897 1
* 51 8235
+ 218 9038
* 51 8260
+ 3273 9040
= 9041 1
+ 5 9038
+ 17 9040
= 9044 25
spec 56 8235 1245
refl 9043
law 9047
subst 9045 9038 8235 9046 9048
+ 1 9040
= 9041 9050
spec 56 5 1245
refl 9039
law 9053
subst 9051 218 5 9052 9054
subst 9042 9043 8300 9049 9055
* 51 25
+ 3273 55
= 9057 9058
* 51 8
+ 218 55
= 9060 9061
all 9062
spec 74 51 1245
spec 9063 5 9064
spec 9059 8235 9065
subst 9037 9039 8300 9056 9066
refl 8896
law 9068
subst 9036 8894 8300 9067 9069
subst 8900 8901 8762 9034 9070
* 8757 1
+ 55 9025
= 9072 9073
spec 7764 8752 7765
spec 9074 8300 9075
subst 8759 8896 8762 9071 9076
subst 8759 8762 8682 8893 9077
* 8753 501
* 8757 8229
= 9080 9072
refl 9079
law 9082
subst 9081 501 8300 8660 9083
* 1 8229
= 8230 9085
= 722 1
+ 8752 51
+ 8756 51
= 9089 1
+ 51 8751
+ 1 9091
+ 5 287
+ 51 8
= 9093 9094
spec 34 1 1245
spec 33 51 9096
spec 9095 8751 9097
+ 8751 51
+ 1 9099
+ 8755 51
+ 5 9101
= 9102 8
+ 8755 1
+ 1 8755
= 9104 9105
spec 15 8751 1245
spec 9106 51 9107
refl 9100
law 9109
subst 9103 9099 9091 9108 9110
+ 8756 1
+ 5 9104
= 9112 9113
spec 22 8751 7541
spec 9114 51 9115
subst 9090 9100 9092 9111 9116
subst 9090 9092 8753 9098 9117
s 8752
= 1 9089
+ 8752 0
s 9121
+ 8756 0
s 9123
= 9124 193
add0 8752
law 9126
refl 9122
law 9128
subst 9125 9121 8752 9127 9129
addS 8752 0
law 9131
subst 9090 9122 9119 9130 9132
refl 9088
law 9134
subst 9120 9088 9119 9133 9135
= 722 193
= 624 1
* 8402 1
* 7741 5
= 9140 1
+ 55 309
+ 218 8458
= 9143 1
+ 1 309
+ 5 8458
= 9146 8
spec 8654 1 8655
refl 9145
law 9149
subst 9147 309 8751 9148 9150
+ 1 8458
= 9143 9152
refl 9142
law 9154
subst 9153 55 1 8164 9155
subst 9144 9145 8752 9151 9156
* 7741 1
+ 55 8105
= 9158 9159
spec 7764 112 7765
spec 9160 1 9161
subst 9141 9142 8752 9157 9162
= 624 64
refl 359
law 9165
subst 9164 354 8402 8628 9166
subst 9138 9139 8752 9163 9167
refl 500
law 9169
subst 9137 359 8752 9168 9170
subst 9087 9119 9088 9136 9171
subst 9087 9088 8753 9118 9172
refl 502
law 9174
subst 9086 500 8753 9173 9175
subst 8750 9079 8754 9084 9176
subst 8750 8754 8682 9078 9177
refl 503
law 9179
subst 8749 502 8682 9178 9180
subst 8232 8683 8245 8748 9181
subst 8232 8245 507 8678 9182
gen 9183
gen 9184
gen 9185
gen 9186
mp 512 8228 9187
intro 9188
imp 479 6953
all 9190
imp 9191 89
all 9192
imp 9193 89
imp 204 9194
all 9195
spec 9195 1 1245
spec 92 1 1245
mp 92 9197 9198
intro 9199
imp 358 6953
all 9201
imp 9202 89
all 9203
imp 9204 89
imp 435 9205
imp 9195 9206
all 9207
= 7 0
imp 9209 89
all 9210
imp 9211 89
imp 9212 490
all 9213
imp 9214 89
all 9215
imp 9216 89
imp 97 9217
ind 9195
* 6 112
s 9220
* 9221 1
* 238 0
s 9223
= 9222 9224
imp 9225 89
all 9226
imp 9227 89
imp 9212 9228
all 9229
spec 9215 0 1245
spec 181 1 1245
imp 97 186
imp 236 9233
= 721 17
imp 9235 89
all 9236
imp 9237 89
imp 108 3385
imp 9238 9239
all 9240
spec 125 193 1245
spec 9241 0 9242
spec 9234 1 9243
mp 9212 9244 1245
spec 97 1 1245
mp 97 9245 9246
mp 180 9232 9247
intro 9248
dne 9249
intro 9250
gen 9251
mp 9230 9231 9252
intro 9253
intro 9254
mp 9218 9219 9255
spec 6154 5 6155
mp 102 9257 6157
mp 435 9258 1245
mp 204 1245 9259
= 7 617
imp 9261 89
all 9262
imp 9263 89
* 5634 17
s 9265
= 6963 9266
imp 9267 89
all 9268
imp 9269 89
imp 9264 9270
all 9271
imp 9272 89
all 9273
imp 9274 89
* 440 5
= 9276 7166
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
all 9281
= 113 112
imp 9283 89
all 9284
imp 9285 89
* 570 5
= 9287 7177
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 6944 9294
imp 7114 9295
imp 5632 9296
imp 1289 9297
imp 5180 5682
imp 300 9299
all 9300
* 741 5
s 7202
= 9302 9303
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 435 9310
imp 5763 9311
imp 9301 9312
imp 5678 9313
all 9314
= 287 575
imp 9316 89
all 9317
imp 9318 89
= 59 746
imp 9320 89
all 9321
imp 9322 89
imp 419 9323
imp 300 9324
all 9325
* 774 5
* 4873 1
s 9328
= 9327 9329
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 435 9336
imp 431 9337
imp 9326 9338
imp 9319 9339
all 9340
all 9341
spec 456 112 1245
spec 9342 17 9343
spec 9315 17 9344
spec 9298 5 9345
mp 415 9346 1245
mp 427 9347 1245
spec 92 17 1245
mp 9286 9348 9349
mp 796 9350 1245
= 7 619
imp 9352 89
all 9353
imp 9354 89
* 7307 17
s 9356
= 7339 9357
imp 9358 89
all 9359
imp 9360 89
imp 9355 9361
all 9362
imp 9363 89
all 9364
imp 9365 89
= 7 829
imp 9367 89
all 9368
imp 9369 89
* 5907 1
* 5938 17
s 9372
= 9371 9373
imp 9374 89
all 9375
imp 9376 89
imp 9370 9377
all 9378
imp 9379 89
all 9380
imp 9381 89
* 127 9357
+ 9383 17
* 7307 9384
s 9385
= 7339 9386
imp 9387 89
all 9388
imp 9389 89
imp 9355 9390
all 9391
* 17 7166
+ 9393 1
spec 9380 9394 1245
* 774 1
= 9396 5
imp 9397 89
all 9398
imp 9399 89
s 7413
* 7012 9401
* 112 9401
+ 9403 5
* 5634 9404
s 9405
= 1 9386
* 7307 1
s 9408
* 127 9409
+ 9410 1
* 7307 9411
s 9412
* 7309 9409
= 9413 9414
* 5938 1
s 9416
* 5 9417
+ 9418 1
* 5938 9419
s 9420
* 5938 5
s 9422
* 9423 9417
= 9421 9424
all 9425
spec 467 5634 1245
spec 9426 112 9427
spec 9415 5 9428
refl 9406
law 9430
subst 9407 9406 9402 9429 9431
= 1 127
imp 9433 89
* 7309 9357
= 7339 9435
imp 9436 89
all 9437
imp 9438 89
* 5938 420
s 9440
= 9396 9441
imp 9442 89
all 9443
imp 9444 89
* 9441 5
= 9396 9446
imp 9447 89
all 9448
imp 9449 89
imp 9445 9450
= 7259 17
imp 9452 89
all 9453
imp 9454 89
= 7259 69
imp 9456 89
all 9457
imp 9458 89
imp 9455 9459
all 9460
* 193 568
s 9462
spec 320 9463 1245
spec 9461 7012 9464
spec 9451 9401 9465
= 7 420
imp 9467 89
all 9468
imp 9469 89
= 9371 9441
imp 9471 89
all 9472
imp 9473 89
imp 7336 9474
spec 9475 1 1245
spec 209 127 6896
spec 323 1 1245
spec 322 127 9478
mp 9355 9479 1245
mp 5025 9477 9480
mp 9434 9481 1245
mp 9470 9476 9482
mp 7343 9466 9483
mp 9439 1245 9484
intro 9485
* 5938 112
s 9487
* 9441 9488
= 9371 9489
imp 9490 89
all 9491
imp 9492 89
subst 2816 1 127 1245 2820
* 829 746
s 9495
* 9496 1
= 9497 5
imp 9498 89
all 9499
imp 9500 89
* 9401 7012
= 1 9435
* 7309 1
* 1 7309
= 9504 9505
spec 66 7012 1245
spec 9506 9401 9507
refl 9402
law 9509
subst 9503 9402 9502 9508 9510
* 4843 1
= 9512 9357
imp 9513 89
all 9514
imp 9515 89
= 9497 9488
imp 9517 89
all 9518
imp 9519 89
* 9488 5
= 9497 9521
imp 9522 89
all 9523
imp 9524 89
imp 9520 9525
* 1003 779
s 9527
* 9528 1
= 9529 17
imp 9530 89
all 9531
imp 9532 89
= 9529 69
imp 9534 89
all 9535
imp 9536 89
imp 9533 9537
all 9538
spec 320 4814 1245
spec 9539 9401 9540
spec 9526 7012 9541
* 4814 17
= 9543 9401
spec 9514 17 1245
mp 9544 9545 1245
intro 9546
mp 9516 9542 9547
subst 9501 9502 9402 9511 9548
subst 9493 127 1 9494 9549
mp 9439 1245 9550
intro 9551
mp 9434 9486 9552
intro 9553
dne 9554
subst 9400 9402 9406 9432 9555
intro 9556
gen 9557
mp 9392 9395 9558
intro 9559
mp 9382 1245 9560
intro 9561
gen 9562
mp 9279 1245 9563
intro 9564
dne 9565
mp 9366 1245 9566
intro 9567
gen 9568
mp 9282 9351 9569
intro 9570
dne 9571
mp 9275 1245 9572
intro 9573
gen 9574
mp 9193 9260 9575
intro 9576
dne 9577
intro 9578
intro 9579
gen 9580
mp 9208 9256 9581
mp 9196 9200 9582
intro 9583
intro 9584
gen 9585
gen 9586
mp 499 9189 9587
intro 9588
s 148
* 17 9590
+ 9591 5
* 112 9592
s 9593
= 9594 1
* 17 17
* 5 9596
* 1 9597
+ 1368 8257
+ 9598 9599
+ 51 9600
s 404
* 9602 9590
= 1 9603
= 9603 1
+ 51 8257
+ 51 1368
* 9606 9607
+ 51 8235
+ 51 8233
* 9609 9610
= 9611 1
+ 9598 8257
+ 9607 9613
* 5 8238
+ 9615 8235
+ 9610 9616
= 9617 1
+ 1368 9613
+ 51 9619
+ 8233 9616
+ 51 9621
= 9622 287
+ 9615 1
+ 8233 9624
+ 8233 1
+ 9615 9626
= 9625 9627
+ 8258 8
+ 8258 1
+ 5 9630
= 9629 9631
all 9632
spec 34 1368 1245
spec 9633 9598 9634
spec 9628 8257 9635
refl 9620
law 9637
subst 9623 9619 9600 9636 9638
+ 9610 1
+ 51 9626
= 9640 9641
+ 7760 1
= 9643 9094
all 9644
spec 23 51 1245
spec 9645 1368 9646
spec 9642 9613 9647
subst 9618 9620 9601 9639 9648
* 51 9607
* 8257 9607
+ 9650 9651
* 51 9610
* 8235 9610
+ 9653 9654
= 9655 1
+ 9607 9651
+ 9610 9654
= 9658 9640
= 9654 1
+ 8257 9598
+ 8235 1
+ 1 8235
= 9662 9663
spec 15 8257 1245
spec 9664 9598 9665
* 8257 1368
+ 8555 9667
* 8235 51
* 8235 8233
+ 9669 9670
= 9671 1
+ 8257 9667
+ 8235 9670
= 9674 9662
= 9670 1
* 1 9596
* 5 9677
* 5 8237
* 17 9679
= 9680 1
* 64 9596
spec 8564 9596 8565
* 59 9596
* 69 8237
* 1 8237
= 9685 9686
refl 9684
law 9688
subst 9687 59 64 1371 9689
= 1 9685
* 148 1
* 112 59
= 9692 9693
all 9694
spec 86 5 1245
spec 9695 1 9696
spec 84 9596 9697
subst 9691 9684 9678 9698 9689
subst 9681 9684 9682 9690 9699
subst 9681 9682 9598 9683 9700
* 17 1368
* 5 9702
* 112 8233
* 17 9704
= 9705 70
= 9704 1
* 1368 17
* 8233 1
* 5 309
= 9709 9710
spec 85 17 8102
spec 9711 17 9712
* 70 17
* 148 112
= 9715 8751
= 309 8751
spec 66 17 1245
spec 9717 1 9718
refl 9714
law 9720
subst 9716 70 1368 9719 9721
= 1 9715
spec 8494 1 8495
spec 9694 17 9724
subst 9723 9714 9702 9725 9721
subst 9707 9714 9708 9722 9726
subst 9707 9708 9677 9713 9727
refl 9703
law 9729
subst 9706 9702 9677 9728 9730
* 17 309
= 8582 9732
spec 9695 17 9696
spec 9733 1368 9734
subst 9676 9703 9678 9731 9735
subst 9676 9678 9598 9701 9736
refl 9673
law 9738
subst 9675 9667 9598 9737 9739
+ 1 9670
= 9671 9741
spec 53 8257 1245
refl 9668
law 9744
subst 9742 8555 8257 9743 9745
subst 9672 9673 9661 9740 9746
* 8235 287
+ 9669 8582
= 9748 9749
* 8260 8
* 8260 5
+ 9752 8488
= 9751 9753
all 9754
spec 74 8257 1245
spec 9755 51 9756
spec 9750 1368 9757
subst 9660 9668 9661 9747 9758
subst 9660 9661 9613 9666 9759
refl 9657
law 9761
subst 9659 9651 9613 9760 9762
+ 1 9654
= 9655 9764
= 9653 1
* 51 51
* 51 1368
+ 9767 9768
* 51 8233
+ 9767 9770
= 9771 1
+ 51 9768
+ 51 9770
= 9774 287
spec 56 1368 1245
refl 9773
law 9777
subst 9775 9768 1368 9776 9778
+ 1 9770
= 9771 9780
spec 56 51 1245
refl 9769
law 9783
subst 9781 9767 51 9782 9784
subst 9772 9773 9607 9779 9785
* 51 287
+ 9767 55
= 9787 9788
spec 9063 51 9064
spec 9789 1368 9790
subst 9766 9769 9607 9786 9791
refl 9652
law 9793
subst 9765 9650 9607 9792 9794
subst 9656 9657 9614 9763 9795
* 9609 1
+ 55 8582
= 9797 9798
spec 7764 8257 7765
spec 9799 9607 9800
subst 9612 9652 9614 9796 9801
subst 9612 9614 9601 9649 9802
* 9606 458
* 9609 9590
= 9805 9797
= 9590 1
+ 1368 51
+ 1 8233
= 9626 9809
spec 15 1368 1245
spec 9810 51 9811
s 1368
+ 8233 51
= 1 9814
= 9814 1
+ 1368 0
s 9817
+ 8233 0
s 9819
= 9820 193
add0 1368
law 9822
refl 9818
law 9824
subst 9821 9817 1368 9823 9825
addS 1368 0
law 9827
subst 9816 9818 9813 9826 9828
refl 9808
law 9830
subst 9815 9808 9813 9829 9831
= 9590 193
refl 458
law 9834
subst 9833 70 1368 9719 9835
subst 9807 9813 9808 9832 9836
subst 9807 9808 9607 9812 9837
refl 9804
law 9839
subst 9806 458 9607 9838 9840
* 1 9590
= 9603 9842
= 9602 1
+ 8257 51
spec 9664 51 9665
s 8257
+ 8235 51
= 1 9848
= 9848 1
+ 8257 0
s 9851
+ 8235 0
s 9853
= 9854 193
add0 8257
law 9856
refl 9852
law 9858
subst 9855 9851 8257 9857 9859
addS 8257 0
law 9861
subst 9850 9852 9847 9860 9862
refl 9845
law 9864
subst 9849 9845 9847 9863 9865
= 9602 193
spec 9717 5 9718
refl 463
law 9869
subst 9867 69 8257 9868 9870
subst 9844 9847 9845 9866 9871
subst 9844 9845 9606 9846 9872
refl 464
law 9874
subst 9843 463 9606 9873 9875
subst 9605 9804 9608 9841 9876
subst 9605 9608 9601 9803 9877
subst 9604 464 9601 9878 9875
+ 9600 51
+ 8233 8235
+ 9615 9881
+ 9882 51
= 9883 1
+ 51 9599
+ 9598 9885
+ 9615 287
+ 51 9624
= 9887 9888
* 17 8263
+ 9890 8
+ 9890 1
+ 5 9892
= 9891 9893
all 9894
spec 34 9598 1245
spec 9895 51 9896
spec 9889 9599 9897
+ 9599 51
+ 9598 9899
+ 9881 51
+ 9615 9901
= 9902 9624
= 9901 1
+ 1368 9606
+ 8233 287
= 9906 9641
spec 9633 51 9634
spec 9907 8257 9908
+ 1368 9845
+ 8233 9848
= 9911 9626
refl 9910
law 9913
subst 9912 9845 9606 9846 9914
+ 9881 1
+ 8233 9662
= 9916 9917
+ 8258 5
+ 9919 1
= 9920 9629
all 9921
spec 23 1368 1245
spec 9922 8257 9923
spec 9918 51 9924
subst 9904 9910 9905 9915 9925
subst 9904 9905 9885 9909 9926
refl 9900
law 9928
subst 9903 9899 9885 9927 9929
+ 9882 1
+ 9615 9916
= 9931 9932
+ 9890 5
+ 9934 1
= 9935 9891
all 9936
spec 23 9598 1245
spec 9937 9599 9938
spec 9933 51 9939
subst 9884 9900 9886 9930 9940
subst 9884 9886 9601 9898 9941
s 9600
= 1 9883
+ 9600 0
s 9945
+ 9882 0
s 9947
= 9948 193
add0 9600
law 9950
refl 9946
law 9952
subst 9949 9945 9600 9951 9953
addS 9600 0
law 9955
subst 9884 9946 9943 9954 9956
refl 9880
law 9958
subst 9944 9880 9943 9957 9959
= 9594 193
= 9593 1
* 1 8257
+ 9963 5
+ 1 9964
* 17 9965
* 5 8235
+ 9967 17
+ 5 9968
* 112 9969
= 9970 1
* 17 9964
+ 70 9972
* 112 9968
+ 148 9974
= 9975 1
+ 1368 9972
+ 8233 9974
= 9978 9626
= 9974 1
* 17 9963
+ 9981 69
* 112 9967
+ 9983 404
= 9984 1
+ 9598 69
+ 9615 404
= 9987 9624
refl 9986
law 9989
subst 9988 69 8257 9868 9990
+ 1 404
= 9984 9992
= 9983 1
* 17 8257
* 1 9995
* 5 8951
= 9997 59
= 8951 1
* 8257 17
spec 9733 17 9734
* 69 17
= 8957 8751
refl 10002
law 10004
subst 10003 69 8257 9868 10005
= 1 8957
* 404 1
* 112 70
= 10008 10009
spec 8494 5 8495
spec 10010 17 10011
subst 10007 10002 9995 10012 10005
subst 9999 10002 10000 10006 10013
subst 9999 10000 9597 10001 10014
refl 9996
law 10016
subst 9998 9995 9597 10015 10017
* 1368 8257
spec 9711 8257 9712
* 70 8257
* 148 8235
= 10022 8236
refl 10021
law 10024
subst 10023 70 1368 9719 10025
= 1 10022
spec 9694 8257 9724
subst 10027 10021 9981 10028 10025
subst 9994 10021 10019 10026 10029
subst 9994 10019 9996 10020 10030
subst 9994 9996 9598 10018 10031
refl 9982
law 10033
subst 9993 9981 9598 10032 10034
subst 9985 9986 9613 9991 10035
+ 9967 1
* 112 10037
+ 9983 309
= 10038 10039
spec 8461 9963 8462
spec 10040 5 10041
subst 9980 9982 9613 10036 10042
refl 9977
law 10044
subst 9979 9972 9613 10043 10045
+ 1 9974
= 9975 10047
refl 9973
law 10049
subst 10048 70 1368 9719 10050
subst 9976 9977 9619 10046 10051
spec 8461 1 8462
spec 7608 9964 10053
subst 9971 9973 9619 10052 10054
subst 9971 9619 9600 9636 10055
= 9593 309
= 9592 1
+ 9964 1
+ 9968 5
= 10060 1
+ 9963 13
+ 9967 8
+ 5 10037
= 10063 10064
* 17 8260
+ 10066 8
+ 10066 1
+ 5 10068
= 10067 10069
all 10070
spec 34 9963 1245
spec 10071 1 10072
spec 10065 5 10073
+ 9963 8
+ 9967 18
= 10076 10037
refl 10075
law 10078
subst 10077 8 13 7809 10079
+ 9968 1
+ 9967 25
= 10081 10082
+ 10066 5
+ 10084 1
= 10085 10067
all 10086
spec 23 9963 1245
spec 10087 5 10088
spec 10083 1 10089
subst 10061 10075 10062 10080 10090
subst 10061 10062 9965 10074 10091
= 9592 13
= 9591 1
* 5 9607
* 17 9610
= 10096 1
+ 5 9963
spec 6922 9963 6923
* 5 1368
+ 7592 10100
* 17 8233
+ 7595 10102
= 10103 1
+ 5 10100
+ 17 10102
= 10106 25
= 10102 1
* 64 17
spec 8564 17 8565
* 59 17
* 69 112
= 10112 8751
refl 10111
law 10114
subst 10113 59 64 1371 10115
= 1 10112
spec 84 17 9697
subst 10117 10111 10100 10118 10115
subst 10108 10111 10109 10116 10119
subst 10108 10109 9963 10110 10120
refl 10105
law 10122
subst 10107 10100 9963 10121 10123
+ 1 10102
= 10103 10125
refl 10101
law 10127
subst 10126 7592 5 7618 10128
subst 10104 10105 10098 10124 10129
spec 7625 1368 7626
subst 10097 10101 10098 10130 10131
subst 10097 10098 9964 10099 10132
= 9591 70
refl 459
law 10135
subst 10134 458 9607 9838 10136
subst 10094 10095 9964 10133 10137
refl 460
law 10139
subst 10093 459 9964 10138 10140
subst 10058 10059 9965 10092 10141
refl 461
law 10143
subst 10057 460 9965 10142 10144
subst 9962 9966 9600 10056 10145
refl 462
law 10147
subst 9961 461 9600 10146 10148
subst 9595 9943 9880 9960 10149
subst 9595 9880 9601 9942 10150
subst 9595 9601 464 9879 10151
gen 10152
gen 10153
gen 10154
mp 468 9589 10155
intro 10156
* 4189 5
* 4814 1
s 10159
= 10158 10160
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
= 58 420
imp 10168 89
all 10169
spec 5631 193 1245
spec 291 1 1245
mp 291 10171 10172
= 113 127
imp 10174 89
all 10175
imp 10176 89
imp 691 186
imp 5482 10178
spec 9241 17 9242
spec 10179 112 10180
+ 193 5
= 10182 17
spec 477 5 1245
+ 6 17
= 10185 1
+ 51 13
+ 168 5
= 1 10188
= 10188 1
+ 51 17
+ 10191 5
= 10192 1
+ 51 18
= 10194 287
refl 9094
law 10196
subst 10195 8 13 7809 10197
+ 10191 1
+ 51 25
= 10199 10200
spec 9645 5 9646
spec 10201 1 10202
subst 10193 9094 10187 10198 10203
= 10188 13
= 168 1
+ 5 51
spec 6922 51 6923
+ 17 51
= 1 10209
= 10209 1
+ 5 0
s 10212
+ 17 0
s 10214
= 10215 193
add0 5
law 10217
refl 10213
law 10219
subst 10216 10212 5 10218 10220
addS 5 0
law 10222
subst 10211 10213 6 10221 10223
refl 10207
law 10225
subst 10210 10207 6 10224 10226
subst 10206 10207 7760 10208 10227
refl 7
law 10229
subst 10205 6 7760 10228 10230
subst 10190 9643 10187 10204 10231
subst 10189 7 10187 10232 10230
+ 287 5
spec 9645 1 9646
spec 9644 5 10235
= 10185 42
= 6 1
+ 1 51
spec 15 1 1245
spec 14 51 10240
= 1 10207
= 10207 1
+ 1 0
s 10244
= 10213 193
add0 1
law 10247
refl 10245
law 10249
subst 10246 10244 1 10248 10250
addS 1 0
law 10252
subst 10243 10245 193 10251 10253
refl 10239
law 10255
subst 10242 10239 193 10254 10256
subst 10238 10239 287 10241 10257
refl 10182
law 10259
subst 10237 193 287 10258 10260
subst 10186 10234 10187 10236 10261
subst 10186 10187 7 10233 10262
subst 10186 7 17 1245 10263
mp 10183 10184 10264
intro 10265
mp 479 10181 10266
mp 10177 10267 1245
mp 6944 10173 10268
* 5785 5
s 9512
= 10270 10271
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
* 4189 1
* 4188 4188
* 4188 10280
s 10281
= 10279 10282
imp 10283 89
all 10284
= 287 4188
imp 10286 89
all 10287
imp 10288 89
spec 402 436 1245
spec 3139 420 3140
mp 3129 10291 3142
mp 5678 10292 1245
mp 10289 10290 10293
* 619 746
s 10295
* 10296 5
s 9497
= 10297 10298
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
* 617 17
* 617 5784
* 10306 10307
+ 10308 5
* 5785 10309
= 10310 10271
imp 10311 89
all 10312
imp 10313 89
* 354 4188
* 2560 10315
+ 10316 1
spec 10303 10317 1245
* 4189 10317
* 4814 10316
s 10320
= 10319 10321
spec 10312 10316 1245
= 10310 1
* 4189 10316
+ 10325 10279
* 5785 10308
+ 10327 10270
= 10328 1
+ 10325 10282
* 5784 5784
* 5784 10331
s 10332
+ 10327 10333
= 10334 1
* 569 10316
s 10336
+ 10325 10337
* 4752 10308
s 10339
+ 10327 10340
= 10341 1
+ 4189 569
* 10343 10316
s 10344
+ 5785 4752
* 10346 10308
s 10347
* 1 10308
s 10349
= 10348 10350
= 1 4843
= 4843 1
+ 354 168
* 10354 568
s 10355
+ 617 354
* 10357 575
s 10358
= 10359 1
+ 4188 569
s 10361
= 1 10346
+ 5785 1
+ 5784 1
s 10365
= 10364 10366
spec 11 4188 1245
spec 10367 569 10368
refl 10343
law 10370
subst 10363 10343 10362 10369 10371
= 10359 193
* 10357 1
+ 627 359
= 10374 10375
+ 619 5
* 10377 1
+ 2947 59
= 10378 10379
all 10380
spec 80 354 1245
spec 10381 168 10382
spec 10376 568 10383
refl 10356
law 10385
subst 10373 10355 10361 10384 10386
subst 10360 10362 10343 10372 10387
* 1 575
s 10389
= 4843 10390
+ 354 17
s 10392
= 1 10357
addS 354 17
law 10395
refl 10354
law 10397
subst 10394 10354 10393 10396 10398
= 619 193
+ 617 112
= 1 10401
refl 10392
law 10403
subst 10402 10392 127 1245 10404
refl 617
law 10406
subst 10400 127 10392 10405 10407
subst 7772 10393 10354 10399 10408
refl 4814
law 10410
subst 10391 617 10354 10409 10411
subst 10353 10356 10343 10388 10412
subst 10352 4814 10343 10413 10411
refl 10345
law 10415
subst 10351 10343 4814 10414 10416
+ 10325 10336
s 10418
+ 10327 10339
s 10420
= 10421 193
= 1 10347
* 10346 1
* 5785 1
* 4752 1
+ 10425 10426
= 10424 10427
+ 10296 5
* 10429 1
* 10296 1
+ 10431 59
= 10430 10432
all 10433
spec 80 4189 1245
spec 10434 569 10435
spec 10428 10316 10436
refl 10344
law 10438
subst 10423 10344 10418 10437 10439
refl 10419
law 10441
subst 10422 10418 10344 10440 10442
addS 10325 10336
law 10444
subst 10342 10419 10345 10443 10445
subst 10342 10345 10321 10417 10446
+ 10327 193
= 10334 10448
= 1 10339
= 10339 1
* 168 2560
* 568 10315
* 10452 10453
* 575 10307
* 1 10455
= 10456 10332
* 354 10306
= 1 10458
= 10458 1
* 354 252
* 617 3940
= 10462 627
refl 10461
law 10464
subst 10463 252 568 1245 10465
+ 9967 8233
+ 8257 10467
+ 5 10468
= 1 10462
= 10462 1
+ 5 8257
* 8402 10472
* 7741 8240
= 10474 1
+ 10472 10467
+ 8240 1
+ 17 9662
= 10477 10478
spec 7498 8257 7499
spec 10479 10467 10480
* 51 10472
* 112 10472
+ 10482 10483
* 51 8240
* 127 8240
+ 10485 10486
= 10487 1
+ 10472 10483
+ 8240 10486
= 10490 10477
= 10486 1
+ 8233 9967
+ 1 8258
= 9630 10494
spec 15 8233 1245
spec 10495 9967 10496
* 112 8257
+ 148 10498
* 127 8235
+ 146 10500
= 10501 1
+ 8233 10498
+ 8258 10500
= 10504 9630
= 10500 1
* 5 404
* 17 2263
= 10508 70
refl 10507
law 10510
subst 10509 404 8235 8656 10511
* 8233 17
* 8258 1
* 17 8105
= 10514 10515
spec 9695 112 9696
spec 10516 17 10517
* 148 17
* 146 112
= 10520 8751
refl 10519
law 10522
subst 10521 148 8233 8992 10523
= 1 10520
* 146 1
* 127 70
= 10526 10527
spec 8967 5 8968
spec 10528 17 10529
subst 10525 10519 10498 10530 10523
subst 10506 10519 10513 10524 10531
subst 10506 10513 10507 10518 10532
subst 10506 10507 9967 10512 10533
refl 10503
law 10535
subst 10505 10498 9967 10534 10536
+ 1 10500
= 10501 10538
refl 10499
law 10540
subst 10539 148 8233 8992 10541
subst 10502 10503 10493 10537 10542
* 127 25
+ 146 8105
= 10544 10545
* 420 8
+ 8107 7757
= 10547 10548
all 10549
spec 74 112 1245
spec 10550 5 10551
spec 10546 8257 10552
subst 10492 10499 10493 10543 10553
subst 10492 10493 10467 10497 10554
refl 10489
law 10556
subst 10491 10483 10467 10555 10557
+ 1 10486
= 10487 10559
= 10485 1
* 51 8257
+ 218 10562
+ 3273 9038
= 10564 1
+ 5 10562
+ 17 9038
= 10567 25
spec 56 8257 1245
refl 10566
law 10570
subst 10568 10562 8257 10569 10571
+ 1 9038
= 10564 10573
refl 10563
law 10575
subst 10574 218 5 9052 10576
subst 10565 10566 10472 10572 10577
spec 9059 8257 9065
subst 10561 10563 10472 10578 10579
refl 10484
law 10581
subst 10560 10482 10472 10580 10582
subst 10488 10489 10476 10558 10583
spec 9160 10472 9161
subst 10475 10484 10476 10584 10585
subst 10475 10476 10469 10481 10586
* 8402 252
* 7741 3940
= 10589 9158
= 3940 1
* 10191 5
* 8402 17
= 10593 1
+ 218 69
+ 3273 404
= 10596 1
+ 5 69
+ 17 404
= 10599 25
refl 10598
law 10601
subst 10600 69 8257 9868 10602
= 10596 9992
refl 10595
law 10605
subst 10604 218 5 9052 10606
subst 10597 10598 10472 10603 10607
= 9139 9142
spec 7764 17 7765
spec 10609 5 10610
subst 10594 10595 10472 10608 10611
= 3940 1368
= 354 1
spec 5297 51 5298
= 1 8610
= 8610 1
= 8615 193
add0 17
law 10619
refl 10215
law 10621
subst 10618 10214 17 10620 10622
addS 17 0
law 10624
subst 10617 10215 168 10623 10625
refl 10209
law 10627
subst 10616 10209 168 10626 10628
subst 10614 10209 10191 10615 10629
refl 252
law 10631
subst 10613 168 10191 10630 10632
subst 10591 10592 10472 10612 10633
refl 10588
law 10635
subst 10590 252 10472 10634 10636
* 1 3940
= 10462 10638
subst 10639 354 8402 8628 10465
subst 10471 10588 10473 10637 10640
subst 10471 10473 10469 10587 10641
subst 10470 10461 10469 10642 10465
+ 5 8233
* 10191 10644
+ 17 8258
* 8402 10646
= 10647 1
+ 8257 9967
+ 10644 10649
+ 8235 10066
+ 10646 10651
= 10652 1
+ 8233 10649
+ 5 10654
+ 8258 10651
+ 17 10656
= 10657 25
= 10656 1
+ 8257 10493
+ 8258 10066
+ 8235 10661
= 10662 9662
refl 10660
law 10664
subst 10663 10493 10467 10497 10665
+ 8258 9662
+ 8235 9630
= 10667 10668
+ 8373 8
+ 8373 1
+ 5 10671
= 10670 10672
all 10673
spec 34 8233 1245
spec 10674 8257 10675
spec 10669 9967 10676
subst 10659 10660 10468 10666 10677
refl 10655
law 10679
subst 10658 10654 10468 10678 10680
+ 10646 1
+ 17 9630
= 10682 10683
spec 7498 8233 7499
spec 10684 10649 10685
subst 10653 10655 10469 10681 10686
* 51 10644
* 17 10644
+ 10688 10689
* 51 10646
* 112 10646
+ 10691 10692
= 10693 1
+ 10644 10689
+ 10646 10692
= 10696 10682
= 10692 1
+ 69 10102
* 112 8258
+ 404 10700
= 10701 1
+ 8257 10102
+ 8235 10700
= 10704 9662
= 10700 1
* 8257 112
spec 9733 112 9734
* 404 127
= 10709 8097
refl 10112
law 10711
subst 10710 69 8257 9868 10712
= 1 10709
spec 10010 112 10011
subst 10714 10112 10102 10715 10712
subst 10706 10112 10707 10713 10716
subst 10706 10707 9967 10708 10717
refl 10703
law 10719
subst 10705 10102 9967 10718 10720
+ 1 10700
= 10701 10722
refl 10699
law 10724
subst 10723 69 8257 9868 10725
subst 10702 10703 10649 10721 10726
* 112 25
+ 404 309
= 10728 10729
spec 8461 5 8462
spec 10730 8233 10731
subst 10698 10699 10649 10727 10732
refl 10695
law 10734
subst 10697 10689 10649 10733 10735
+ 1 10692
= 10693 10737
= 10691 1
+ 218 9770
* 51 8258
+ 3273 10741
= 10742 1
+ 5 9770
+ 17 10741
= 10745 25
spec 56 8233 1245
refl 10744
law 10748
subst 10746 9770 8233 10747 10749
+ 1 10741
= 10742 10751
refl 10740
law 10753
subst 10752 218 5 9052 10754
subst 10743 10744 10644 10750 10755
spec 9059 8233 9065
subst 10739 10740 10644 10756 10757
refl 10690
law 10759
subst 10738 10688 10644 10758 10760
subst 10694 10695 10650 10736 10761
spec 10609 10644 10610
subst 10648 10690 10650 10762 10763
subst 10648 10650 10469 10687 10764
* 10191 2560
* 8402 10306
= 10767 9139
= 10306 1
* 8402 5
* 7741 17
= 10771 1
+ 218 148
+ 3273 146
= 10774 1
+ 5 148
+ 17 146
= 10777 25
refl 10776
law 10779
subst 10778 148 8233 8992 10780
+ 1 146
= 10774 10782
refl 10773
law 10784
subst 10783 218 5 9052 10785
subst 10775 10776 10644 10781 10786
spec 9160 5 9161
subst 10772 10773 10644 10787 10788
= 10306 1368
refl 2560
law 10791
subst 10790 354 8402 8628 10792
subst 10769 10770 10644 10789 10793
refl 10766
law 10795
subst 10768 2560 10644 10794 10796
* 1 10306
= 10458 10798
refl 10452
law 10800
subst 10799 168 10191 10630 10801
subst 10460 10766 10645 10797 10802
subst 10460 10645 10469 10765 10803
subst 10460 10469 10461 10643 10804
subst 10460 10461 4188 10466 10805
subst 10459 10452 4188 10806 10801
* 5784 1
= 10808 10332
= 1 10455
= 10455 1
* 568 354
* 10812 4188
* 575 617
* 10814 5784
* 1 5784
= 10815 10816
* 575 1
= 10818 10389
spec 66 568 1245
spec 10819 354 10820
refl 10813
law 10822
subst 10817 10812 4188 10821 10823
= 1 10815
* 10814 1
* 575 627
= 10826 10827
* 746 5
* 10829 1
* 746 59
= 10830 10831
all 10832
spec 86 568 1245
spec 10833 354 10834
spec 10828 4188 10835
subst 10825 10813 10453 10836 10823
subst 10811 10813 10280 10824 10837
refl 10453
law 10839
subst 10810 10453 10280 10838 10840
refl 10281
law 10842
subst 10809 10280 10453 10841 10843
subst 10457 4188 10452 10807 10844
* 10306 1
* 4752 10846
* 10458 10818
= 10847 10848
* 4798 59
* 746 1
* 624 10851
= 10850 10852
all 10853
* 2961 59
* 933 70
= 10855 10856
all 10857
all 10858
spec 410 168 1245
spec 10859 568 10860
spec 10854 2560 10861
spec 10849 10315 10862
subst 10451 10454 10281 10845 10863
refl 10336
law 10865
subst 10450 10336 10281 10864 10866
refl 10330
law 10868
subst 10449 10281 10336 10867 10869
subst 10335 10338 10321 10447 10870
+ 10327 1
= 10328 10872
refl 10326
law 10874
subst 10873 10279 10282 1245 10875
subst 10329 10330 10321 10871 10876
+ 10308 1
* 5785 10878
+ 10327 10425
= 10879 10880
* 10296 8
+ 10297 10431
= 10882 10883
all 10884
spec 74 4189 1245
spec 10885 10316 10886
spec 10881 1 10887
subst 10324 10326 10321 10877 10888
mp 10322 10323 10889
intro 10890
mp 10314 10318 10891
intro 10892
mp 10305 1245 10893
intro 10894
gen 10895
mp 10285 10294 10896
intro 10897
dne 10898
mp 10278 1245 10899
intro 10900
gen 10901
mp 10170 10269 10902
intro 10903
dne 10904
mp 10167 1245 10905
intro 10906
gen 10907
mp 434 1245 10908
intro 10909
dne 10910
intro 10911
intro 10912
intro 10913
intro 10914
gen 10915
gen 10916
gen 10917
gen 10918
mp 457 10157 10919
intro 10920
* 2263 69
= 10922 1
* 112 83
* 112 69
* 127 10925
= 10926 1
* 112 8563
* 146 148
= 1 10929
spec 10528 70 10529
refl 406
law 10932
subst 10930 406 10928 10931 10933
= 10926 8105
= 10925 1
* 17 148
= 1 10937
= 10937 1
= 10937 70
refl 8563
law 10941
subst 10940 70 1368 9719 10942
subst 10939 10100 9963 10121 10943
subst 10938 8563 9963 10944 10942
* 17 64
= 10498 1
* 1 69
= 10507 59
refl 10948
law 10950
subst 10949 69 8257 9868 10951
* 1368 5
spec 9711 5 9712
* 70 5
= 10519 1368
refl 10955
law 10957
subst 10956 70 1368 9719 10958
= 1 10519
spec 9694 5 9724
subst 10960 10955 10946 10961 10958
subst 10947 10955 10953 10959 10962
subst 10947 10953 10948 10954 10963
subst 10947 10948 9963 10952 10964
= 10925 309
refl 83
law 10967
subst 10966 59 64 1371 10968
subst 10936 10946 9963 10965 10969
subst 10936 9963 8563 10945 10970
refl 10924
law 10972
subst 10935 83 8563 10971 10973
subst 10927 10928 406 10934 10974
spec 8966 59 8969
subst 10923 10924 406 10975 10976
gen 10977
gen 10978
gen 10979
gen 10980
mp 411 10921 10981
intro 10982
spec 393 1 1245
mp 300 10984 1245
* 17 9596
s 10986
= 960 10987
imp 10988 89
all 10989
imp 10990 89
s 59
* 6 10992
= 10993 397
spec 10989 10992 1245
s 64
* 193 10996
* 1 1
* 1 10998
s 10999
= 10997 11000
subst 3122 5 193 1245 3124
* 6 5
s 11003
* 4433 11004
= 11005 1
+ 10998 10999
+ 10998 11007
+ 10998 11008
+ 1 11009
+ 1 11010
+ 1 11011
+ 51 11012
+ 51 11013
* 193 193
* 193 11015
s 11016
* 6 6
* 6 11018
s 11019
= 1 11020
= 11020 1
+ 11013 51
+ 395 396
+ 395 11024
+ 395 11025
+ 5 11026
+ 5 11027
+ 5 11028
+ 51 11029
+ 11030 51
= 11031 1
+ 11012 51
+ 51 11033
+ 11029 51
+ 51 11035
= 11036 287
= 11035 1
+ 51 11011
+ 1 11039
spec 9095 11011 9097
+ 11011 51
+ 1 11042
+ 11028 51
+ 5 11044
= 11045 8
= 11044 1
+ 51 11010
+ 1 11048
spec 9095 11010 9097
+ 11010 51
+ 1 11051
+ 11027 51
+ 5 11053
= 11054 8
= 11053 1
+ 51 11009
+ 1 11057
spec 9095 11009 9097
+ 11009 51
+ 1 11060
+ 11026 51
+ 5 11062
= 11063 8
= 11062 1
+ 51 11008
+ 10998 11066
+ 395 287
+ 395 1
+ 51 11069
= 11068 11070
+ 9596 8
+ 9596 1
+ 5 11073
= 11072 11074
all 11075
spec 34 10998 1245
spec 11076 51 11077
spec 11071 11008 11078
+ 11008 51
+ 10998 11080
+ 11025 51
+ 395 11082
= 11083 11069
= 11082 1
+ 51 11007
+ 10998 11086
spec 11071 11007 11078
+ 11007 51
+ 10998 11089
+ 11024 51
+ 395 11091
= 11092 11069
= 11091 1
+ 51 10999
+ 10998 11095
spec 11071 10999 11078
+ 10999 51
+ 10998 11098
+ 396 51
+ 395 11100
= 11101 11069
+ 396 1
+ 1 396
= 11103 11104
spec 15 10999 1245
spec 11105 51 11106
refl 11099
law 11108
subst 11102 11098 11095 11107 11109
+ 11024 1
+ 395 11103
= 11111 11112
+ 9596 5
+ 11114 1
= 11115 11072
all 11116
spec 23 10998 1245
spec 11117 10999 11118
spec 11113 51 11119
subst 11094 11099 11096 11110 11120
subst 11094 11096 11086 11097 11121
refl 11090
law 11123
subst 11093 11089 11086 11122 11124
+ 11025 1
+ 395 11111
= 11126 11127
spec 11117 11007 11118
spec 11128 51 11129
subst 11085 11090 11087 11125 11130
subst 11085 11087 11066 11088 11131
refl 11081
law 11133
subst 11084 11080 11066 11132 11134
+ 11026 1
+ 395 11126
= 11136 11137
spec 11117 11008 11118
spec 11138 51 11139
subst 11065 11081 11067 11135 11140
subst 11065 11067 11057 11079 11141
refl 11061
law 11143
subst 11064 11060 11057 11142 11144
+ 11027 1
+ 5 11136
= 11146 11147
spec 22 11009 7541
spec 11148 51 11149
subst 11056 11061 11058 11145 11150
subst 11056 11058 11048 11059 11151
refl 11052
law 11153
subst 11055 11051 11048 11152 11154
+ 11028 1
+ 5 11146
= 11156 11157
spec 22 11010 7541
spec 11158 51 11159
subst 11047 11052 11049 11155 11160
subst 11047 11049 11039 11050 11161
refl 11043
law 11163
subst 11046 11042 11039 11162 11164
+ 11029 1
+ 5 11156
= 11166 11167
spec 22 11011 7541
spec 11168 51 11169
subst 11038 11043 11040 11165 11170
subst 11038 11040 11013 11041 11171
refl 11034
law 11173
subst 11037 11033 11013 11172 11174
+ 11030 1
+ 51 11166
= 11176 11177
spec 9645 11012 9646
spec 11178 51 11179
subst 11032 11034 11014 11175 11180
s 11013
= 1 11031
+ 11013 0
s 11184
+ 11030 0
s 11186
= 11187 193
add0 11013
law 11189
refl 11185
law 11191
subst 11188 11184 11013 11190 11192
addS 11013 0
law 11194
subst 11032 11185 11182 11193 11195
refl 11023
law 11197
subst 11183 11023 11182 11196 11198
= 11020 193
= 11019 1
+ 1 10998
+ 1 11202
+ 51 11203
* 287 11204
+ 5 395
+ 5 11206
+ 51 11207
* 7760 11208
= 11209 1
+ 1 11008
+ 11204 11211
+ 5 11025
+ 11208 11213
= 11214 1
+ 11203 11211
+ 51 11216
+ 11207 11213
+ 51 11218
= 11219 287
= 11218 1
+ 11202 11211
+ 1 11222
+ 11206 11213
+ 5 11224
= 11225 8
= 11224 1
+ 10998 11211
+ 1 11228
+ 395 11213
+ 5 11230
= 11231 8
+ 395 8
+ 5 11069
= 11233 11234
spec 11076 1 11077
spec 11235 11008 11236
refl 11229
law 11238
subst 11232 11228 11010 11237 11239
+ 11206 1
= 11241 11234
spec 22 10998 7541
spec 11242 11211 11243
subst 11227 11229 11011 11240 11244
refl 11223
law 11246
subst 11226 11222 11011 11245 11247
+ 11207 1
+ 5 11241
= 11249 11250
spec 22 11202 7541
spec 11251 11211 11252
subst 11221 11223 11012 11248 11253
refl 11217
law 11255
subst 11220 11216 11012 11254 11256
+ 11208 1
+ 51 11249
= 11258 11259
spec 9645 11203 9646
spec 11260 11211 11261
subst 11215 11217 11013 11257 11262
* 51 11204
* 1 11204
+ 11264 11265
* 51 11208
* 5 11208
+ 11267 11268
= 11269 1
+ 11204 11265
+ 11208 11268
= 11272 11258
= 11268 1
* 1 11203
+ 52 11275
* 5 11207
+ 7592 11277
= 11278 1
+ 1 11275
+ 5 11277
= 11281 8
= 11277 1
* 1 11202
+ 10998 11284
* 5 11206
+ 395 11286
= 11287 11069
* 5 8
+ 395 59
= 11289 11290
spec 73 1 7646
spec 11291 10998 11292
refl 11285
law 11294
subst 11288 11284 11007 11293 11295
spec 11291 11202 11292
subst 11283 11285 11008 11296 11297
refl 11280
law 11299
subst 11282 11275 11008 11298 11300
+ 1 11277
= 11278 11302
refl 11276
law 11304
subst 11303 52 1 7654 11305
subst 11279 11280 11211 11301 11306
spec 7661 11203 7662
subst 11274 11276 11211 11307 11308
refl 11271
law 11310
subst 11273 11265 11211 11309 11311
+ 1 11268
= 11269 11313
= 11267 1
* 51 11203
+ 9767 11316
* 51 11207
+ 9767 11318
= 11319 1
+ 51 11316
+ 51 11318
= 11322 287
= 11318 1
* 51 11202
+ 55 11325
* 51 11206
+ 218 11327
= 11328 1
+ 1 11325
+ 5 11327
= 11331 8
= 11327 1
* 51 10998
+ 55 11334
* 51 395
+ 218 11336
= 11337 1
+ 1 11334
+ 5 11336
= 11340 8
spec 56 10998 1245
refl 11339
law 11343
subst 11341 11334 10998 11342 11344
+ 1 11336
= 11337 11346
refl 11335
law 11348
subst 11347 55 1 8164 11349
subst 11338 11339 11202 11345 11350
spec 9063 1 9064
spec 9062 10998 11352
subst 11333 11335 11202 11351 11353
refl 11330
law 11355
subst 11332 11325 11202 11354 11356
+ 1 11327
= 11328 11358
refl 11326
law 11360
subst 11359 55 1 8164 11361
subst 11329 11330 11203 11357 11362
spec 9062 11202 11352
subst 11324 11326 11203 11363 11364
refl 11321
law 11366
subst 11323 11316 11203 11365 11367
+ 1 11318
= 11319 11369
refl 11317
law 11371
subst 11370 9767 51 9782 11372
subst 11320 11321 11204 11368 11373
spec 9789 11203 9790
subst 11315 11317 11204 11374 11375
refl 11266
law 11377
subst 11314 11264 11204 11376 11378
subst 11270 11271 11212 11312 11379
spec 7764 1 7765
spec 7763 11204 11381
subst 11210 11266 11212 11380 11382
subst 11210 11212 11013 11263 11383
* 287 11015
* 7760 11018
= 11386 7761
= 11018 1
* 287 287
* 7760 7760
= 11390 1
+ 287 11202
spec 9644 11202 10235
* 1 287
+ 9787 11394
* 51 7760
* 5 7760
+ 11396 11397
= 11398 1
+ 287 11394
+ 7760 11397
= 11401 9643
= 11397 1
+ 52 10998
+ 7592 395
+ 1 395
= 11405 11406
refl 11404
law 11408
subst 11407 52 1 7654 11409
spec 7661 1 7662
subst 11403 11404 11202 11410 11411
refl 11400
law 11413
subst 11402 11394 11202 11412 11414
+ 1 11397
= 11398 11416
= 11396 1
+ 9767 218
= 11419 1
+ 51 55
+ 51 218
= 11422 287
refl 11421
law 11424
subst 11423 55 1 8164 11425
+ 1 218
= 11419 11427
refl 9788
law 11429
subst 11428 9767 51 9782 11430
subst 11420 11421 287 11426 11431
spec 9789 1 9790
subst 11418 9788 287 11432 11433
refl 11395
law 11435
subst 11417 9787 287 11434 11436
subst 11399 11400 11392 11415 11437
spec 7763 287 11381
subst 11391 11395 11392 11438 11439
subst 11391 11392 11204 11393 11440
* 287 193
* 7760 6
= 11443 7761
refl 11442
law 11445
subst 11444 193 287 10258 11446
* 1 6
= 11018 11448
refl 11015
law 11450
subst 11449 193 287 10258 11451
subst 11388 11442 11389 11447 11452
subst 11388 11389 11204 11441 11453
refl 11385
law 11455
subst 11387 11015 11204 11454 11456
* 1 11018
= 11019 11458
refl 11016
law 11460
subst 11459 193 287 10258 11461
subst 11201 11385 11205 11457 11462
subst 11201 11205 11013 11384 11463
refl 11017
law 11465
subst 11200 11016 11013 11464 11466
subst 11022 11182 11023 11199 11467
subst 11022 11023 11014 11181 11468
subst 11021 11017 11014 11469 11466
+ 51 287
+ 51 11202
* 11471 11472
+ 51 7760
+ 51 11206
* 11474 11475
= 11476 1
+ 1 11211
+ 51 11478
+ 11472 11479
+ 5 11213
+ 51 11481
+ 11475 11482
= 11483 1
+ 11202 11479
+ 51 11485
+ 11206 11482
+ 51 11487
= 11488 287
= 11487 1
+ 10998 11479
+ 1 11491
+ 395 11482
+ 5 11493
= 11494 8
= 11493 1
+ 10998 11478
+ 51 11497
+ 395 11481
+ 51 11499
= 11500 287
= 11499 1
spec 11235 11211 11236
subst 11502 11229 11011 11240 11503
refl 11498
law 11505
subst 11501 11497 11011 11504 11506
spec 11071 11478 11078
subst 11496 11498 11039 11507 11508
refl 11492
law 11510
subst 11495 11491 11039 11509 11511
spec 11242 11479 11243
subst 11490 11492 11040 11512 11513
subst 11490 11040 11013 11041 11514
refl 11486
law 11516
subst 11489 11485 11013 11515 11517
+ 11475 1
+ 51 11241
= 11519 11520
spec 9645 11202 9646
spec 11521 11479 11522
subst 11484 11486 11014 11518 11523
* 51 11472
* 287 11472
+ 11525 11526
* 51 11475
* 7760 11475
+ 11528 11529
= 11530 1
+ 11472 11526
+ 11475 11529
= 11533 11519
= 11529 1
+ 1 11007
+ 11472 11536
+ 5 11024
+ 11475 11538
= 11539 1
+ 11202 11536
+ 51 11541
+ 11206 11538
+ 51 11543
= 11544 287
= 11543 1
+ 10998 11536
+ 1 11547
+ 395 11538
+ 5 11549
= 11550 8
spec 11235 11007 11236
refl 11548
law 11553
subst 11551 11547 11211 11552 11554
spec 11242 11536 11243
subst 11546 11548 11478 11555 11556
refl 11542
law 11558
subst 11545 11541 11478 11557 11559
spec 11521 11536 11522
subst 11540 11542 11479 11560 11561
* 1 11472
+ 11525 11563
* 5 11475
+ 11528 11565
= 11566 1
+ 11472 11563
+ 11475 11565
= 11569 11519
= 11565 1
+ 52 11284
+ 7592 11286
= 11573 1
+ 1 11284
+ 5 11286
= 11576 8
refl 11575
law 11578
subst 11577 11284 11007 11293 11579
+ 1 11286
= 11573 11581
refl 11572
law 11583
subst 11582 52 1 7654 11584
subst 11574 11575 11536 11580 11585
spec 7661 11202 7662
subst 11571 11572 11536 11586 11587
refl 11568
law 11589
subst 11570 11563 11536 11588 11590
+ 1 11565
= 11566 11592
= 11528 1
+ 9767 11325
+ 9767 11327
= 11596 1
+ 51 11325
+ 51 11327
= 11599 287
refl 11598
law 11601
subst 11600 11325 11202 11354 11602
= 11596 11358
refl 11595
law 11605
subst 11604 9767 51 9782 11606
subst 11597 11598 11472 11603 11607
spec 9789 11202 9790
subst 11594 11595 11472 11608 11609
refl 11564
law 11611
subst 11593 11525 11472 11610 11612
subst 11567 11568 11537 11591 11613
spec 7763 11472 11381
subst 11535 11564 11537 11614 11615
subst 11535 11537 11479 11562 11616
refl 11532
law 11618
subst 11534 11526 11479 11617 11619
+ 1 11529
= 11530 11621
refl 11527
law 11623
subst 11622 11525 11472 11610 11624
subst 11531 11532 11480 11620 11625
* 11474 1
+ 55 7761
= 11627 11628
spec 7764 287 7765
spec 11629 11472 11630
subst 11477 11527 11480 11626 11631
subst 11477 11480 11014 11524 11632
* 193 1
s 11634
* 11471 11635
* 11474 11004
= 11637 11627
= 11004 1
+ 11202 51
+ 11206 51
= 11641 1
+ 51 10998
+ 1 11643
spec 9095 10998 9097
+ 10998 51
+ 1 11646
+ 395 51
+ 5 11648
= 11649 8
= 11069 11406
spec 15 10998 1245
spec 11651 51 11652
refl 11647
law 11654
subst 11650 11646 11643 11653 11655
spec 11242 51 11243
subst 11642 11647 11644 11656 11657
subst 11642 11644 11472 11645 11658
s 11202
= 1 11641
+ 11202 0
s 11662
+ 11206 0
s 11664
= 11665 193
add0 11202
law 11667
refl 11663
law 11669
subst 11666 11662 11202 11668 11670
addS 11202 0
law 11672
subst 11642 11663 11660 11671 11673
refl 11640
law 11675
subst 11661 11640 11660 11674 11676
= 11004 193
= 11003 1
* 287 1
* 7760 5
= 11681 1
+ 55 10998
+ 218 395
= 11684 11406
refl 11683
law 11686
subst 11685 55 1 8164 11687
spec 7763 1 11381
subst 11682 11683 11202 11688 11689
= 11003 64
refl 11634
law 11692
subst 11691 193 287 10258 11693
subst 11679 11680 11202 11690 11694
refl 11635
law 11696
subst 11678 11634 11202 11695 11697
subst 11639 11660 11640 11677 11698
subst 11639 11640 11472 11659 11699
refl 11636
law 11701
subst 11638 11635 11472 11700 11702
* 1 11004
= 11005 11704
s 193
= 4433 1
+ 287 51
+ 7760 51
= 11709 1
+ 51 10239
+ 51 10207
= 11712 287
refl 11711
law 11714
subst 11713 10239 287 10241 11715
spec 9644 51 10235
subst 11710 11711 11471 11716 11717
s 287
= 1 11709
+ 287 0
s 11721
+ 7760 0
s 11723
= 11724 193
add0 287
law 11726
refl 11722
law 11728
subst 11725 11721 287 11727 11729
addS 287 0
law 11731
subst 11710 11722 11719 11730 11732
refl 11708
law 11734
subst 11720 11708 11719 11733 11735
= 4433 193
refl 11706
law 11738
subst 11737 193 287 10258 11739
subst 11707 11719 11708 11736 11740
subst 11707 11708 11471 11718 11741
* 11706 11635
refl 11743
law 11744
subst 11705 11706 11471 11742 11745
subst 11006 11636 11473 11703 11746
subst 11006 11473 11014 11633 11747
subst 11006 11014 11017 11470 11748
subst 11001 193 5 11002 11749
mp 10994 10995 11750
intro 11751
mp 10991 1245 11752
intro 11753
gen 11754
mp 196 10985 11755
intro 11756
dne 11757
intro 11758
gen 11759
mp 403 10983 11760
intro 11761
spec 198 1 1245
spec 1306 1 1307
mp 300 11764 1245
subst 2816 1 0 1245 2820
mp 1296 11765 11766
intro 11767
mp 192 11763 11768
intro 11769
gen 11770
mp 394 11762 11771
intro 11772
imp 381 89
all 11774
= 6175 17
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
imp 672 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
* 193 5
spec 371 11786 1245
spec 11785 17 11787
imp 680 89
all 11789
imp 11790 89
spec 11789 1 1245
imp 6182 680
* 437 1
+ 11794 5
= 11795 568
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
imp 3905 11800
imp 11801 89
imp 11802 3914
all 11803
= 374 575
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
imp 242 11809
imp 11810 89
= 575 244
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
imp 242 11816
imp 11817 89
imp 11811 11818
all 11819
all 11820
spec 385 112 1245
spec 11821 17 11822
spec 11804 5 11823
spec 11793 1 11824
mp 381 11825 1245
mp 251 11792 11826
intro 11827
mp 11791 1245 11828
intro 11829
gen 11830
mp 11775 11788 11831
intro 11832
dne 11833
gen 11834
gen 11835
gen 11836
mp 392 11773 11837
intro 11838
mp 380 1245 6321
intro 11840
dne 11841
mp 242 1245 11842
mp 378 1245 1245
intro 11844
intro 11845
mp 380 1245 11846
intro 11847
dne 11848
spec 520 1 1245
= 1 6334
subst 11851 374 127 1245 6342
subst 2523 374 244 6343 11852
mp 245 11850 11853
intro 11854
mp 522 1245 11855
intro 11856
gen 11857
mp 377 11849 11858
intro 11859
dne 11860
mp 248 11843 11861
intro 11862
intro 11863
gen 11864
gen 11865
gen 11866
gen 11867
mp 386 11839 11868
intro 11869
= 360 168
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 358 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 370 11880
all 11881
= 7 168
imp 11883 89
all 11884
imp 11885 89
+ 960 5
= 11887 0
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
imp 11886 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
ind 370
+ 58 0
= 11899 0
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
imp 291 11904
imp 11905 89
spec 11895 0 1245
mp 291 1245 10172
* 193 0
+ 11909 0
= 11910 0
spec 11901 0 1245
* 6 0
+ 11913 0
= 11914 1
mul0 193
law 11916
add0 11909
law 11918
subst 11915 11909 0 11917 11919
mp 11911 11912 11920
intro 11921
mp 11903 11908 11922
intro 11923
mp 11906 11907 11924
intro 11925
mp 11897 11898 11926
+ 627 5
= 11928 354
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
imp 9264 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
mp 364 1245 1245
intro 11939
intro 11940
mp 366 1245 11941
intro 11942
dne 11943
+ 2947 5
= 11945 617
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
imp 9355 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
= 6 354
imp 11956 89
= 4128 617
imp 11958 89
all 11959
imp 11960 89
+ 627 168
= 11962 354
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
imp 11961 11967
imp 11968 89
spec 11953 6 1245
imp 10206 89
= 4133 5
imp 11972 89
all 11973
imp 11974 89
imp 11971 11975
imp 3385 11976
spec 210 6 1245
spec 11977 354 11978
mp 5503 11979 1245
mp 11957 11980 1245
mp 11961 1245 11981
+ 359 6
= 11983 168
spec 11964 1 1245
+ 624 168
= 11986 1
s 360
s 6364
= 11989 193
refl 11988
law 11991
subst 11990 360 17 1245 11992
addS 359 5
law 11994
subst 11987 11988 168 11993 11995
mp 11984 11985 11996
intro 11997
mp 11966 11982 11998
intro 11999
mp 11969 11970 12000
intro 12001
mp 11955 1245 12002
intro 12003
+ 627 0
= 12005 354
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
imp 3133 12010
imp 12011 89
spec 11953 0 1245
spec 291 112 1245
mp 3133 1245 12014
* 354 193
+ 12016 0
= 12017 168
spec 12007 193 1245
+ 6799 0
= 12020 1
+ 359 354
= 6640 1
+ 64 1
+ 64 168
= 12024 12025
= 1 617
= 1 168
refl 6
law 12029
subst 12028 6 354 1245 12030
refl 354
law 12032
subst 12027 354 6 12031 12033
+ 58 6
refl 12035
law 12036
subst 12026 6 354 12034 12037
subst 12023 11983 168 11996 12038
mulS 354 1
law 12040
add0 12016
law 12042
subst 12021 12016 12022 12041 12043
subst 12021 12022 168 12039 12044
mp 12018 12019 12045
intro 12046
mp 12009 12015 12047
intro 12048
mp 12012 12013 12049
intro 12050
mp 11955 1245 12051
intro 12052
mp 11957 12004 12053
intro 12054
dne 12055
mp 11955 1245 12056
intro 12057
gen 12058
mp 363 11944 12059
intro 12060
dne 12061
intro 12062
mp 366 1245 6530
intro 12064
dne 12065
mp 358 12063 12066
mp 11938 1245 12067
intro 12068
gen 12069
mp 369 1245 12070
intro 12071
dne 12072
intro 12073
gen 12074
mp 11882 11927 12075
gen 12076
mp 372 11870 12077
intro 12078
= 8 354
imp 12080 89
all 12081
imp 12082 89
imp 12083 339
imp 300 12084
all 12085
imp 12086 343
imp 12087 89
imp 12088 89
imp 300 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 351 12094
all 12095
= 8 0
imp 12097 89
all 12098
imp 12099 89
imp 12100 339
imp 300 12101
all 12102
imp 12103 200
imp 12104 89
imp 12105 89
imp 300 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
ind 351
= 59 168
imp 12113 89
all 12114
imp 12115 89
imp 12100 12116
imp 300 12117
all 12118
imp 102 89
imp 12119 12120
imp 12121 89
imp 12122 89
imp 291 12123
imp 12124 89
spec 12109 193 1245
= 287 0
imp 12127 89
all 12128
imp 12129 89
spec 181 0 1245
imp 108 300
imp 296 12132
all 12133
spec 125 51 1245
spec 12134 1 12135
spec 12133 0 12136
mp 300 12137 1245
mp 12100 12138 1245
mp 12130 12131 12139
intro 12140
dne 12141
intro 12142
intro 12143
gen 12144
mp 12119 1245 12145
mp 102 12146 6157
intro 12147
mp 12122 11908 12148
intro 12149
mp 12125 12126 12150
intro 12151
mp 12111 12112 12152
= 8 617
imp 12154 89
all 12155
imp 12156 89
imp 12157 339
imp 300 12158
all 12159
imp 691 89
imp 12160 12161
imp 12162 89
imp 12163 89
imp 300 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
* 5 168
= 287 12170
imp 12171 89
all 12172
imp 12173 89
* 17 354
= 59 12175
imp 12176 89
all 12177
imp 12178 89
imp 12083 12179
imp 300 12180
all 12181
= 113 12170
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
imp 12182 12187
imp 12188 89
imp 12189 89
imp 12174 12190
imp 12191 89
spec 12167 11448 1245
= 287 168
imp 12194 89
all 12195
imp 12196 89
spec 307 1 1245
spec 306 6 12198
mp 300 12199 1245
spec 291 5 1245
mp 12197 12200 12201
mp 12174 1245 12202
imp 12028 89
= 70 112
imp 12205 89
all 12206
imp 12207 89
= 70 148
imp 12209 89
all 12210
imp 12211 89
imp 12208 12212
spec 320 1 1245
spec 319 5 12214
spec 12213 168 12215
imp 419 472
imp 300 12217
spec 12218 1 1245
mp 300 12219 1245
spec 322 17 9478
spec 209 168 6896
mp 12083 12222 1245
mp 12204 12223 1245
mp 358 12221 12224
mp 335 12220 12225
mp 339 12216 12226
mp 12179 1245 12227
intro 12228
= 64 12170
spec 12177 5 1245
= 1368 12175
subst 2816 1 168 1245 2820
* 1 354
= 359 12234
spec 66 168 1245
spec 12235 5 12236
subst 12232 168 1 12233 12237
mp 12230 12231 12238
intro 12239
mp 12179 1245 12240
intro 12241
mp 12204 12229 12242
intro 12243
dne 12244
intro 12245
intro 12246
gen 12247
mp 12182 1245 12248
= 8 12170
imp 12250 89
all 12251
imp 12252 89
spec 5289 1 5290
spec 7063 11448 12254
mp 121 12255 1245
spec 330 1 1245
spec 329 6 12257
mp 12197 12258 12201
mp 12253 12256 12259
mp 12186 12249 12260
intro 12261
mp 12189 12203 12262
intro 12263
mp 12192 12193 12264
intro 12265
intro 12266
mp 121 1245 1245
intro 12268
intro 12269
mp 344 1245 12270
intro 12271
dne 12272
mp 121 12267 12273
intro 12274
mp 342 1245 1245
intro 12276
intro 12277
mp 344 1245 12278
intro 12279
dne 12280
mp 342 12275 12281
intro 12282
mp 345 1245 1245
intro 12284
intro 12285
mp 347 1245 12286
intro 12287
dne 12288
mp 345 12283 12289
intro 12290
mp 347 1245 5460
intro 12292
dne 12293
mp 300 12291 12294
intro 12295
mp 348 12296 1245
mp 12169 1245 12297
intro 12298
gen 12299
mp 350 1245 12300
intro 12301
dne 12302
intro 12303
gen 12304
mp 12096 12153 12305
gen 12306
mp 353 12079 12307
intro 12308
+ 7595 1
= 12310 69
imp 12311 89
all 12312
imp 12313 89
= 25 7595
imp 12315 89
all 12316
imp 12317 89
= 113 8447
imp 12319 89
all 12320
imp 12321 89
+ 8447 1
= 12323 5
imp 12324 89
all 12325
imp 12326 89
imp 12327 121
imp 12322 12328
spec 7064 7592 7065
spec 12329 59 12330
= 5 7592
spec 6903 7592 6904
= 1 7595
refl 7592
law 12335
subst 12334 7592 5 7618 12336
mp 12332 12333 12337
mp 12318 12331 12338
= 12323 148
imp 12340 89
all 12341
imp 12342 89
imp 300 12343
imp 9286 12344
= 147 8458
imp 12346 89
all 12347
imp 12348 89
imp 108 12349
imp 7114 12350
all 12351
= 5017 112
imp 12353 89
all 12354
imp 12355 89
* 420 17
+ 12357 1
= 12358 148
imp 12359 89
all 12360
imp 12361 89
imp 108 12362
imp 12356 12363
all 12364
all 12365
spec 157 5 1245
spec 12366 5 12367
spec 12352 51 12368
spec 12345 1 12369
mp 5495 12370 5497
mp 300 12371 1245
mp 12314 12339 12372
intro 12373
gen 12374
gen 12375
mp 331 12309 12376
intro 12377
+ 10209 1
= 12379 10207
imp 12380 89
all 12381
imp 12382 89
= 8325 18
imp 12384 89
all 12385
imp 12386 89
imp 12387 7061
all 12388
spec 166 5 1245
spec 12389 1 12390
spec 164 51 12391
= 169 10207
imp 12393 89
all 12394
imp 12395 89
= 12379 168
imp 12397 89
all 12398
imp 12399 89
+ 8610 1
= 12401 354
imp 12402 89
all 12403
imp 12404 89
= 12401 5
imp 12406 89
all 12407
imp 12408 89
imp 3385 12409
imp 12405 12410
+ 7773 1
= 12412 17
imp 12413 89
all 12414
imp 12415 89
= 12412 5
imp 12417 89
all 12418
imp 12419 89
imp 108 12420
imp 12416 12421
all 12422
spec 125 10207 1245
spec 12423 6 12424
spec 12411 10239 12425
= 10207 6
imp 10211 12409
spec 110 10207 1245
spec 12428 6 12429
subst 12028 6 7760 10228 12030
subst 10211 7760 6 12431 10208
mp 12427 12430 12432
mp 12400 12426 12433
= 7 10207
imp 12435 89
all 12436
imp 12437 89
= 721 168
imp 12439 89
all 12440
imp 12441 89
imp 186 3385
imp 12442 12443
spec 3398 193 3399
spec 12444 10239 12445
mp 173 12446 1245
= 193 10239
imp 10238 186
spec 110 193 1245
spec 12449 10239 12450
subst 10242 10239 287 10241 10256
subst 10238 287 10239 12452 10258
mp 12448 12451 12453
mp 12438 12447 12454
mp 12396 12434 12455
mp 12383 12392 12456
intro 12457
gen 12458
gen 12459
mp 324 12378 12460
intro 12461
= 8105 404
imp 12463 89
all 12464
imp 12465 89
* 112 64
= 12467 69
spec 12464 64 1245
* 127 8257
= 12470 1
* 309 5
* 8458 17
= 12473 1368
refl 12472
law 12475
subst 12474 309 17 1245 12476
= 1 12473
spec 8967 1 8968
spec 8493 5 12479
subst 12478 12472 12467 12480 12476
subst 12471 12472 69 12477 12481
mp 12468 12469 12482
intro 12483
mp 12466 1245 12484
intro 12485
gen 12486
mp 312 1245 12487
intro 12488
dne 12489
intro 12490
gen 12491
gen 12492
gen 12493
mp 321 12462 12494
intro 12495
+ 9767 1
= 12497 69
imp 12498 89
all 12499
imp 12500 89
= 287 9767
imp 12502 89
all 12503
imp 12504 89
= 12497 5
imp 12506 89
all 12507
imp 12508 89
imp 12509 300
imp 12505 12510
spec 12134 9767 12135
spec 12511 59 12512
= 51 9767
= 51 1
imp 12515 300
spec 110 51 1245
spec 12516 9767 12517
= 1 9767
refl 9767
law 12520
subst 12519 9767 51 9782 12521
mp 12514 12518 12522
mp 12505 12513 12523
= 12497 148
imp 12525 89
all 12526
imp 12527 89
imp 300 12528
imp 549 12529
= 7125 8458
imp 12531 89
all 12532
imp 12533 89
imp 108 12534
imp 415 12535
all 12536
spec 7140 5 7141
spec 12537 51 12538
spec 12530 1 12539
mp 296 12540 1245
mp 300 12541 1245
mp 12501 12524 12542
intro 12543
intro 12544
gen 12545
gen 12546
mp 308 12496 12547
intro 12548
imp 97 291
spec 175 0 1245
spec 12550 1 12551
mp 97 12552 9246
gen 12553
mp 292 12549 12554
intro 12555
= 51 225
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 223 12561
imp 12562 89
= 51 244
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 242 12568
imp 12569 89
= 51 263
imp 12571 89
all 12572
imp 12573 89
imp 12574 89
imp 261 12575
imp 12576 89
imp 12570 12577
imp 236 12578
all 12579
all 12580
imp 12563 89
imp 12581 12582
imp 12583 89
imp 12584 89
imp 12563 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
spec 284 51 1245
s 9767
= 217 12592
imp 12593 89
all 12594
imp 12595 89
* 1 12592
+ 12597 51
= 51 12598
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
imp 12596 12603
imp 12604 89
* 168 51
s 12606
= 7 12607
imp 12608 89
all 12609
imp 12610 89
* 1 12607
+ 12612 5
= 51 12613
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 12611 12618
imp 12619 89
* 255 51
s 12621
= 254 12622
imp 12623 89
all 12624
imp 12625 89
* 1 12622
+ 12627 252
= 51 12628
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
imp 12626 12633
imp 12634 89
imp 12620 12635
imp 236 12636
all 12637
all 12638
imp 12605 89
imp 12639 12640
imp 12641 89
imp 12642 89
imp 12605 12643
imp 12644 89
spec 12588 51 1245
+ 216 0
= 12647 12592
spec 12594 0 1245
= 12647 1
+ 51 51
= 1 12592
= 12592 1
= 1 12651
= 12651 1
+ 51 0
s 12656
= 12657 193
add0 51
law 12659
refl 12657
law 12661
subst 12658 12656 51 12660 12662
addS 51 0
law 12664
subst 12655 12657 216 12663 12665
refl 12651
law 12667
subst 12654 12651 216 12666 12668
= 12592 193
refl 12592
law 12671
subst 12670 9767 51 9782 12672
subst 12653 216 12651 12669 12673
subst 12652 12592 12651 12674 12672
+ 12651 0
add0 12651
law 12677
= 12647 10244
refl 12647
law 12680
subst 12679 216 12651 12669 12681
subst 12650 12676 12651 12678 12682
subst 12650 12651 12592 12675 12683
mp 12648 12649 12684
intro 12685
mp 12596 1245 12686
* 0 12592
+ 12688 51
= 51 12689
spec 12600 0 1245
= 1 12689
= 12689 1
+ 0 51
spec 3 51 1245
= 12689 10239
= 12688 1
* 0 12651
spec 49 12651 1245
= 12688 48
refl 12688
law 12701
subst 12700 12592 12651 12674 12702
subst 12697 12698 0 12699 12703
refl 12689
law 12705
subst 12696 12688 0 12704 12706
subst 12693 12694 51 12695 12707
subst 12692 12689 51 12708 12706
mp 12690 12691 12709
intro 12710
mp 12602 12687 12711
intro 12712
mp 12605 1245 12713
mp 12639 1245 5559
mp 12605 12715 12713
intro 12716
mp 12642 12714 12717
intro 12718
mp 12645 12646 12719
intro 12720
mp 12590 12591 12721
intro 12722
mp 286 12556 12723
intro 12724
spec 3398 1 3399
spec 9240 5 12726
spec 4414 1 4415
mp 108 12728 1245
mp 187 12729 1245
mp 186 12727 12730
mp 204 12731 1245
mp 5540 5541 12732
intro 12733
dne 12734
intro 12735
intro 12736
gen 12737
gen 12738
mp 215 12725 12739
intro 12740
mp 192 11763 1245
= 618 112
imp 12743 89
all 12744
imp 12745 89
spec 12744 1 1245
+ 617 5
= 12748 1
= 1 133
refl 135
law 12751
subst 12750 135 17 1245 12752
subst 1349 17 135 12753 1351
= 12748 128
+ 51 5296
+ 112 193
+ 127 6
= 1 12758
= 12758 1
+ 112 287
+ 127 7760
= 12762 1
+ 51 113
+ 51 5100
= 12765 287
spec 7998 1 7999
refl 12764
law 12768
subst 12766 113 5296 12767 12769
+ 127 287
+ 51 128
= 12771 12772
spec 8010 51 8011
spec 12773 1 12774
subst 12763 12764 12756 12770 12775
= 12758 128
refl 12757
law 12778
subst 12777 193 287 10258 12779
subst 12760 12761 12756 12776 12780
subst 12759 12757 12756 12781 12779
+ 8402 1
+ 7741 5
= 12784 1
+ 7741 1
= 12786 12772
spec 9645 112 9646
spec 12787 1 12788
subst 12785 12764 12756 12770 12789
= 12748 13
refl 721
law 12792
subst 12791 354 8402 8628 12793
subst 12749 12783 12756 12790 12794
subst 12749 12756 12757 12782 12795
subst 12755 193 5 11002 12796
subst 12749 135 17 12754 12797
mp 9235 12747 12798
intro 12799
mp 12746 1245 12800
intro 12801
gen 12802
mp 196 12742 12803
intro 12804
dne 12805
mp 9238 1245 12806
intro 12807
= 112 113
= 1 8614
refl 10214
law 12811
subst 12810 10214 17 10620 12812
subst 12809 0 1 11766 12813
subst 1355 25 5 1245 12814
mp 37 1245 12815
intro 12816
dne 12817
mp 9238 1245 12818
intro 12819
mp 192 12808 12820
intro 12821
dne 12822
mp 9238 1245 12823
intro 12824
gen 12825
mp 107 1245 12826
intro 12827
dne 12828
intro 12829
intro 12830
gen 12831
gen 12832
mp 211 12741 12833
intro 12834
imp 186 89
= 8 168
imp 12837 89
all 12838
imp 12839 89
imp 12836 12840
all 12841
imp 206 12842
all 12843
imp 97 89
imp 12845 12100
all 12846
ind 206
mp 97 1245 9246
intro 12849
dne 12850
intro 12851
gen 12852
mp 12847 12848 12853
= 25 354
imp 12855 89
all 12856
imp 12857 89
spec 175 1 1245
spec 174 17 12859
imp 12161 419
spec 12861 1 1245
= 618 6
imp 12863 89
all 12864
imp 12865 89
imp 691 12866
spec 175 17 1245
spec 12867 1 12868
mp 121 12869 1245
subst 3395 193 5 11002 12870
mp 9238 1245 12871
intro 12872
mp 343 12862 12873
mp 335 12860 12874
subst 12157 193 5 11002 12875
mp 12858 1245 12876
intro 12877
gen 12878
mp 196 12742 12879
intro 12880
dne 12881
mp 12840 1245 12882
intro 12883
spec 97 6 1245
subst 12083 0 1 11766 12885
mp 12840 1245 12886
intro 12887
mp 192 12884 12888
intro 12889
dne 12890
intro 12891
gen 12892
intro 12893
gen 12894
mp 12844 12854 12895
mp 207 12835 12896
intro 12897
= 193 0
imp 12899 89
= 6 193
imp 12901 89
all 12902
imp 12903 89
imp 12900 12904
imp 198 12905
all 12906
= 0 0
imp 12908 89
= 0 193
imp 12910 89
all 12911
imp 12912 89
imp 12909 12913
ind 198
mp 12908 1245 2215
intro 12916
dne 12917
intro 12918
mp 12914 12915 12919
= 193 193
spec 12902 1 1245
refl 193
law 12923
mp 12921 12922 12924
intro 12925
intro 12926
intro 12927
gen 12928
mp 12907 12920 12929
mp 199 12898 12930
intro 12931
mp 186 12727 1245
spec 110 1 1245
spec 109 5 12934
subst 3122 5 1 1245 3124
mp 2816 12935 12936
mp 204 12933 12937
mp 5540 5541 12938
intro 12939
intro 12940
gen 12941
gen 12942
mp 190 12932 12943
intro 12944
nz 1
law 12946
+ 5 193
= 12948 10212
+ 1 6
= 12950 10244
= 6 0
imp 12951 12952
+ 1 168
= 12954 13
= 168 5
imp 12955 12956
all 12957
spec 46 193 1245
spec 12958 0 12959
spec 12953 5 12960
+ 17 6
= 12962 1
= 1 10214
refl 10212
law 12965
subst 12964 10212 5 10218 12966
subst 10190 5 10212 12967 1245
+ 17 7760
= 12969 1
+ 17 287
= 12971 10200
spec 7851 51 7852
spec 12972 1 12973
subst 12970 9094 10187 10198 12974
= 12962 25
refl 12948
law 12977
subst 12976 193 287 10258 12978
subst 12963 9093 10187 12975 12979
subst 12963 10187 7 10233 12980
subst 12963 7 10212 12968 12981
mp 12949 12961 12982
mp 12899 12947 12983
mp 89 1245 12984
intro 12985
gen 12986
mp 179 1245 12987
intro 12988
dne 12989
intro 12990
gen 12991
mp 182 12945 12992
intro 12993
spec 12440 1 1245
+ 354 5
= 12996 193
= 1 135
refl 25
law 12999
subst 12998 25 5 1245 13000
subst 3122 5 25 13001 3124
= 12996 1
+ 51 42
s 25
s 135
= 1 13006
= 13006 1
+ 42 51
+ 5 112
+ 13010 51
= 13011 1
+ 1 10191
spec 9095 17 9097
+ 1 10209
+ 5 8610
= 13016 8
refl 13015
law 13018
subst 13017 10209 10191 10615 13019
+ 13010 1
= 13021 7849
spec 22 17 7541
spec 13022 51 13023
subst 13012 13015 13013 13020 13024
subst 13012 13013 13004 13014 13025
s 42
= 1 13011
+ 42 0
s 13029
+ 13010 0
s 13031
= 13032 193
add0 42
law 13034
refl 13030
law 13036
subst 13033 13029 42 13035 13037
addS 42 0
law 13039
subst 13012 13030 13027 13038 13040
refl 13009
law 13042
subst 13028 13009 13027 13041 13043
= 13006 193
spec 5297 1 5298
refl 13005
law 13047
subst 13045 25 42 13046 13048
subst 13008 13027 13009 13044 13049
subst 13008 13009 13004 13026 13050
subst 13007 13005 13004 13051 13048
+ 8402 5
= 13053 1
+ 51 135
= 13055 287
refl 10200
law 13057
subst 13056 25 42 13046 13058
= 12783 12764
spec 9645 17 9646
spec 13060 1 13061
subst 13054 10200 13004 13059 13062
= 12996 13
refl 169
law 13065
subst 13064 168 10191 10630 13066
subst 13003 10199 13004 13063 13067
subst 13003 13004 13005 13052 13068
subst 12997 25 5 13002 13069
mp 170 12995 13070
intro 13071
mp 12442 1245 13072
intro 13073
gen 13074
mp 107 1245 13075
intro 13076
dne 13077
intro 13078
gen 13079
gen 13080
mp 176 12994 13081
intro 13082
spec 130 1 1245
+ 113 5
= 13085 18
= 8325 113
= 5100 112
imp 13087 13088
= 4968 8
= 4967 5
imp 13090 13091
all 13092
spec 40 113 1245
spec 13093 17 13094
spec 13089 5 13095
+ 5100 17
= 13097 1
+ 1 13010
+ 133 5
= 1 13100
= 13100 1
+ 17 127
+ 13103 5
= 13104 1
+ 5 5296
spec 32 112 7867
+ 17 5100
= 13108 25
refl 7849
law 13110
subst 13109 113 5296 12767 13111
+ 13103 1
+ 17 128
= 13113 13114
spec 7498 112 7499
spec 13115 1 13116
subst 13105 7849 13106 13112 13117
subst 13105 13106 13099 13107 13118
= 13100 13
spec 7998 5 7999
refl 159
law 13122
subst 13120 135 13010 13121 13123
subst 13102 13021 13099 13119 13124
subst 13101 159 13099 13125 13123
+ 5296 5
+ 5 127
+ 13128 17
= 13129 1
+ 1 135
+ 5 133
= 13132 8
refl 13131
law 13134
subst 13133 135 13010 13121 13135
+ 13128 1
= 13137 8019
spec 22 112 7541
spec 13138 5 13139
subst 13130 13131 13099 13136 13140
= 13097 42
refl 13085
law 13143
subst 13142 113 5296 12767 13144
subst 13098 13127 13099 13141 13145
subst 13098 13099 159 13126 13146
subst 13098 159 18 1245 13147
mp 13086 13096 13148
mp 114 13084 13149
intro 13150
mp 132 1245 13151
intro 13152
gen 13153
mp 162 1245 13154
intro 13155
dne 13156
intro 13157
gen 13158
gen 13159
gen 13160
mp 167 13083 13161
intro 13162
* 420 112
+ 13164 1
= 13165 146
imp 13166 89
all 13167
imp 13168 89
* 568 127
+ 13170 1
= 13171 13164
imp 13172 89
all 13173
imp 13174 89
+ 8233 8105
+ 13164 13176
= 13177 146
spec 13173 13176 1245
+ 8258 64
+ 13170 13180
= 13181 8751
= 1 7385
refl 531
law 13184
subst 13183 531 127 1245 13185
subst 1357 127 531 13186 1359
* 7385 5
+ 8258 13188
+ 13170 13189
* 7385 1
= 13190 13191
= 1 5100
refl 113
law 13194
subst 13193 113 17 1245 13195
subst 1349 17 113 13196 1351
= 13190 1
+ 8233 8373
+ 2383 13199
+ 64 13200
* 531 113
* 7385 5100
= 1 13203
= 13203 1
+ 5 420
* 13206 5296
+ 17 568
* 13208 13128
= 13209 1
+ 64 8233
+ 2383 8373
+ 13211 13212
+ 8257 8258
* 127 568
+ 7441 13215
+ 13214 13216
= 13217 1
+ 8233 13212
+ 64 13219
+ 8258 13216
+ 8257 13221
= 13222 8276
+ 8258 7468
+ 7441 9630
= 13224 13225
spec 10674 2383 10675
spec 13226 8373 13227
refl 13220
law 13229
subst 13223 13219 13200 13228 13230
+ 13214 1
+ 8257 9630
= 13232 13233
spec 8393 8233 8394
spec 13234 13212 13235
subst 13218 13220 13201 13231 13236
* 5 5296
* 420 5296
+ 13238 13239
* 17 13128
* 568 13128
+ 13241 13242
= 13243 1
+ 13211 13239
+ 13214 13242
= 13246 13232
= 13242 1
+ 7757 13164
+ 8078 13170
= 13250 1
+ 2383 13164
+ 7441 13170
= 13253 7468
spec 8085 112 8086
refl 13252
law 13256
subst 13254 13164 8373 13255 13257
+ 1 13170
= 13250 13259
refl 13249
law 13261
subst 13260 7757 2383 8087 13262
subst 13251 13252 13212 13258 13263
* 568 8
+ 8078 8084
= 13265 13266
* 575 8
* 575 5
+ 13269 10818
= 13268 13270
all 13271
spec 74 420 1245
spec 13272 1 13273
spec 13267 112 13274
subst 13248 13249 13212 13264 13275
refl 13245
law 13277
subst 13247 13239 13212 13276 13278
+ 1 13242
= 13243 13280
= 13241 1
+ 59 8233
+ 69 8258
= 13284 10494
refl 13283
law 13286
subst 13285 59 64 1371 13287
spec 7609 1 7610
spec 72 112 13289
subst 13282 13283 13211 13288 13290
refl 13240
law 13292
subst 13281 13238 13211 13291 13293
subst 13244 13245 13213 13279 13294
* 13208 1
+ 70 8084
= 13296 13297
* 135 1
+ 309 59
= 13299 13300
all 13301
spec 80 5 1245
spec 13302 420 13303
spec 13298 5296 13304
subst 13210 13240 13213 13295 13305
subst 13210 13213 13201 13237 13306
* 13206 113
* 13208 5100
= 13309 13296
refl 13308
law 13311
subst 13310 113 5296 12767 13312
* 1 5100
= 13203 13314
spec 7703 5 7704
refl 13202
law 13317
subst 13315 531 13206 13316 13318
subst 13205 13308 13207 13313 13319
subst 13205 13207 13201 13307 13320
subst 13204 13202 13201 13321 13318
+ 2383 8233
+ 64 13323
+ 8373 13324
+ 7441 8258
+ 8257 13326
+ 13215 13327
= 13328 1
+ 8373 13323
+ 64 13330
+ 13215 13326
+ 8257 13332
= 13333 8276
= 13332 1
+ 8373 8233
+ 2383 13336
+ 13215 8258
+ 7441 13338
= 13339 7468
+ 13215 1
+ 1 13215
= 13341 13342
spec 15 8373 1245
spec 13343 8233 13344
refl 13337
law 13346
subst 13340 13336 13199 13345 13347
+ 13215 7468
+ 7441 13341
= 13349 13350
* 420 575
+ 13352 8
+ 13352 1
+ 5 13354
= 13353 13355
all 13356
spec 34 8373 1245
spec 13357 2383 13358
spec 13351 8233 13359
subst 13335 13337 13200 13348 13360
refl 13331
law 13362
subst 13334 13330 13200 13361 13363
+ 13215 8276
+ 8257 13341
= 13365 13366
spec 13357 64 13358
spec 13367 13323 13368
subst 13329 13331 13201 13364 13369
* 531 1
+ 8233 13371
+ 8373 13372
+ 13215 13189
= 13374 13341
= 13189 1
+ 64 2383
+ 8233 13377
+ 8257 7441
+ 8258 13379
= 13380 1
+ 8233 2383
+ 64 13382
+ 8258 7441
+ 8257 13384
= 13385 8276
spec 10495 2383 10496
refl 13383
law 13388
subst 13386 13382 13323 13387 13389
+ 8258 8276
= 13391 13233
spec 10674 64 10675
spec 13392 2383 13393
subst 13381 13383 13324 13390 13394
= 13189 9630
= 13188 1
* 13206 1
* 13208 5
= 13399 1
+ 59 7757
+ 69 8078
= 13402 1
+ 64 7757
+ 8257 8078
= 13405 8276
refl 13404
law 13407
subst 13406 7757 2383 8087 13408
= 13402 8091
refl 13401
law 13411
subst 13410 59 64 1371 13412
subst 13403 13404 13377 13409 13413
spec 13298 1 13304
subst 13400 13401 13377 13414 13415
= 13188 64
refl 13371
law 13418
subst 13417 531 13206 13316 13419
subst 13397 13398 13377 13416 13420
refl 13372
law 13422
subst 13396 13371 13377 13421 13423
subst 13376 13378 13324 13395 13424
refl 13373
law 13426
subst 13375 13372 13324 13425 13427
+ 1 13189
= 13190 13429
+ 13164 13372
refl 13431
law 13432
subst 13430 13164 8373 13255 13433
subst 13198 13373 13325 13428 13434
subst 13198 13325 13201 13370 13435
subst 13198 13201 13202 13322 13436
subst 13192 113 17 13197 13437
subst 13182 531 127 13187 13438
mp 13178 13179 13439
intro 13440
mp 13175 1245 13441
intro 13442
gen 13443
mp 116 1245 13444
intro 13445
dne 13446
mp 13169 1245 13447
intro 13448
gen 13449
mp 131 1245 13450
intro 13451
dne 13452
intro 13453
intro 13454
gen 13455
gen 13456
gen 13457
gen 13458
mp 158 13163 13459
intro 13460
+ 1158 1
= 13462 133
imp 13463 89
all 13464
imp 13465 89
+ 1484 1
= 13467 1158
imp 13468 89
all 13469
imp 13470 89
+ 1158 8
= 13472 133
spec 13469 8 1245
+ 1484 18
= 13475 5296
+ 7385 1
= 13475 13477
= 13475 1
+ 112 420
+ 5 13480
+ 1 13481
+ 531 113
+ 7385 5100
= 1 13484
= 13484 1
+ 13206 5296
+ 13208 13128
= 13488 1
+ 1 13480
+ 5 13490
spec 32 13480 7867
+ 420 5296
+ 5 13493
+ 568 13128
+ 17 13495
= 13496 25
= 13495 1
+ 1 1158
+ 5 1484
= 13500 8
spec 7703 112 7704
refl 13499
law 13503
subst 13501 1158 13480 13502 13504
+ 568 8
+ 5 1011
= 13506 13507
+ 575 8
+ 5 1387
= 13509 13510
all 13511
spec 34 420 1245
spec 13512 1 13513
spec 13508 112 13514
subst 13498 13499 13490 13505 13515
refl 13494
law 13517
subst 13497 13493 13490 13516 13518
+ 13208 1
+ 17 1011
= 13520 13521
spec 7498 420 7499
spec 13522 5296 13523
subst 13489 13494 13491 13519 13524
subst 13489 13491 13482 13492 13525
+ 13206 113
+ 13208 5100
= 13528 13520
refl 13527
law 13530
subst 13529 113 5296 12767 13531
+ 1 5100
= 13484 13533
refl 13483
law 13535
subst 13534 531 13206 13316 13536
subst 13486 13527 13487 13532 13537
subst 13486 13487 13482 13526 13538
subst 13485 13483 13482 13539 13536
+ 13480 13
+ 127 568
+ 13542 7550
= 13543 1
+ 1 13206
+ 112 13545
+ 5 13208
+ 127 13547
= 13548 1
+ 112 13206
+ 1 13550
+ 127 13208
+ 5 13552
= 13553 8
+ 127 25
= 13555 13114
spec 8010 5 8011
spec 13556 420 13557
refl 13551
law 13559
subst 13554 13550 13481 13558 13560
spec 8020 13206 8021
subst 13549 13551 13482 13561 13562
+ 420 13
+ 112 13564
+ 568 7550
+ 127 13566
= 13567 128
= 13566 1
+ 1 531
+ 5 7385
= 13571 8
refl 13570
law 13573
subst 13572 531 13206 13316 13574
spec 13508 5 13514
subst 13569 13570 13545 13575 13576
refl 13565
law 13578
subst 13568 13564 13545 13577 13579
+ 13542 1
+ 127 1011
= 13581 13582
+ 531 1
= 13584 8007
all 13585
spec 23 112 1245
spec 13586 420 13587
spec 13583 13 13588
subst 13544 13565 13546 13580 13589
subst 13544 13546 13482 13563 13590
+ 13480 8
+ 13542 18
= 13593 13581
refl 13592
law 13595
subst 13594 8 13 7809 13596
+ 1 18
= 13475 13598
refl 13472
law 13600
subst 13599 1158 13480 13502 13601
subst 13479 13592 13541 13597 13602
subst 13479 13541 13482 13591 13603
subst 13479 13482 13483 13540 13604
subst 13478 113 17 13197 13605
subst 13476 531 127 13187 13606
mp 13473 13474 13607
intro 13608
mp 13471 1245 13609
intro 13610
gen 13611
mp 116 1245 13612
intro 13613
dne 13614
mp 13466 1245 13615
intro 13616
gen 13617
mp 131 1245 13618
intro 13619
dne 13620
intro 13621
intro 13622
gen 13623
gen 13624
gen 13625
gen 13626
mp 145 13461 13627
intro 13628
= 8018 17
spec 12354 8 1245
+ 420 18
= 13632 1
= 13632 13
= 1 4967
subst 13635 5100 112 1245 5107
refl 112
law 13637
subst 9433 112 5100 13636 13638
+ 1 13128
+ 4967 5
= 1 13641
= 13641 1
+ 5293 5
= 13644 1
+ 5 2589
spec 32 127 7867
+ 17 531
= 13648 25
spec 7774 1 7775
refl 8019
law 13651
subst 13649 128 2589 13650 13652
+ 5293 1
+ 17 5017
= 13654 13655
spec 7498 127 7499
spec 13656 1 13657
subst 13645 8019 13646 13653 13658
subst 13645 13646 13640 13647 13659
= 13641 13
spec 7774 5 7775
refl 8325
law 13663
subst 13661 5100 13128 13662 13664
subst 13643 13137 13640 13660 13665
subst 13642 8325 13640 13666 13664
+ 127 13
+ 420 7550
= 13669 1
+ 5 4967
= 13671 8
refl 13533
law 13673
subst 13672 5100 13128 13662 13674
all 13508
spec 34 127 1245
spec 13676 1 13677
spec 8009 5 13678
subst 13670 13533 13640 13675 13679
= 13632 5017
refl 8018
law 13682
subst 13681 8 13 7809 13683
subst 13633 13668 13640 13680 13684
subst 13633 13640 8325 13667 13685
subst 13634 5100 112 13639 13686
subst 13633 113 17 13197 13687
mp 13630 13631 13688
intro 13689
mp 12356 1245 13690
intro 13691
gen 13692
mp 116 1245 13693
intro 13694
dne 13695
mp 7061 1245 13696
intro 13697
gen 13698
mp 116 1245 13699
intro 13700
dne 13701
intro 13702
intro 13703
gen 13704
gen 13705
gen 13706
mp 126 13629 13707
intro 13708
= 10212 1
spec 106 0 1245
= 10214 1
subst 13712 5 1 1245 10218
mp 13710 13711 13713
intro 13714
intro 13715
gen 13716
gen 13717
mp 111 13709 13718
intro 13719
= 10239 193
spec 100 51 1245
= 1 6
subst 13723 193 287 10258 12924
subst 10243 287 193 13724 10241
mp 13721 13722 13725
intro 13726
gen 13727
mp 103 13720 13728
intro 13729
spec 95 1 1245
spec 3 1 1245
mp 3 13731 13732
intro 13733
gen 13734
mp 98 13730 13735
intro 13736
= 10244 1
spec 90 0 1245
mp 13738 13739 10248
intro 13740
gen 13741
mp 93 13737 13742
intro 13743
* 69 193
* 5 193
* 17 13746
= 13745 13747
imp 84 13748
all 13749
* 5 1366
= 1372 13751
ind 84
* 5 0
* 17 0
= 13755 70
= 1 13754
mul0 1
law 13758
refl 1366
law 13760
subst 13757 1366 0 13759 13761
refl 13754
law 13763
subst 13756 0 1366 13762 13764
= 1 13755
mul0 5
law 13767
subst 13766 13754 0 13768 13764
subst 1296 13754 13751 13765 13769
mul0 59
law 13771
subst 1362 0 13751 13770 13772
mp 13752 13753 13773
* 404 6
= 13775 1
+ 82 69
* 404 5
+ 13778 404
= 13779 1
+ 83 69
+ 10925 404
= 13782 1
+ 59 5
* 17 13784
+ 69 17
* 112 13786
= 13787 309
* 17 6
= 1 13789
mulS 5 1
law 13791
refl 13746
law 13793
subst 13790 13746 13784 13792 13794
refl 13785
law 13796
subst 13788 13784 13746 13795 13797
= 1 13787
+ 69 1
* 112 13800
+ 10925 309
= 13801 13802
spec 8461 59 8462
spec 13803 5 13804
subst 13799 13785 13781 13805 13797
subst 13783 13785 13747 13798 13806
= 13779 9992
refl 13777
law 13809
subst 13808 82 83 1245 13810
subst 13780 13781 13747 13807 13811
mulS 69 1
law 13813
subst 13776 13777 13747 13812 13814
intro 13815
gen 13816
mp 13750 13774 13817
gen 13818
gen 13819
mp 87 13744 13820
intro 13821
+ 112 17
* 13823 5
= 13824 1
* 1 18
* 5 13823
= 13827 1
+ 1368 64
+ 8233 8257
= 13830 1
+ 70 64
+ 148 8257
+ 148 1
= 13833 13834
spec 66 1 1245
spec 65 5 13836
refl 13832
law 13838
subst 13835 64 59 13837 13839
+ 1 8257
= 13830 13841
spec 65 17 13836
refl 13829
law 13844
subst 13842 1368 70 13843 13845
subst 13831 13832 77 13840 13846
* 5 113
+ 8233 59
= 13848 13849
spec 73 17 7646
spec 13850 5 13851
subst 13828 13829 77 13847 13852
* 13823 1
* 1 13823
= 13854 13855
spec 66 18 1245
spec 13856 1 13857
subst 13825 13826 77 13853 13858
gen 13859
gen 13860
gen 13861
mp 81 13822 13862
intro 13863
* 17 12948
* 17 193
+ 69 13866
= 13865 13867
imp 72 13868
all 13869
* 5 10244
+ 59 13754
= 13871 13872
ind 72
* 17 10212
= 13875 1
= 69 1
+ 59 0
+ 69 0
= 13879 13800
refl 13878
law 13881
subst 13880 0 13754 13769 13882
= 1 13879
add0 59
law 13885
subst 13884 13878 59 13886 13882
subst 13877 13878 13872 13883 13887
= 13875 70
refl 13871
law 13890
subst 13889 10244 1 10248 13891
subst 13876 59 13872 13888 13892
mp 13873 13874 13893
* 112 12962
= 13895 1
* 17 9
s 18
* 112 13898
= 13899 1
+ 68 17
* 112 18
+ 13902 112
= 13903 1
+ 71 17
+ 404 148
+ 13906 112
= 13907 1
+ 70 17
+ 69 13909
+ 148 112
+ 404 13911
+ 404 1
= 13912 13913
* 112 6
= 1 13915
mulS 17 1
law 13917
refl 13866
law 13919
subst 13916 13866 13909 13918 13920
refl 13910
law 13922
subst 13914 13909 13866 13921 13923
+ 13906 1
+ 404 13834
= 13925 13926
+ 2263 5
+ 13928 1
+ 2263 8
= 13929 13930
all 13931
spec 23 69 1245
spec 13932 70 13933
spec 13927 17 13934
subst 13908 13910 13867 13924 13935
= 13903 5296
refl 13901
law 13938
subst 13937 68 71 1245 13939
subst 13904 13905 13867 13936 13940
mulS 17 8
law 13942
subst 13900 13901 13867 13941 13943
= 13895 309
addS 5 1
law 13946
refl 13865
law 13948
subst 13945 12948 9 13947 13949
subst 13896 13897 13867 13944 13950
intro 13951
gen 13952
mp 13870 13894 13953
gen 13954
gen 13955
mp 75 13864 13956
intro 13957
= 13746 11786
imp 65 13959
all 13960
= 1366 48
ind 65
= 13754 1
* 0 5
= 1 13965
spec 49 1 1245
refl 48
law 13968
subst 13966 48 0 13967 13969
subst 13964 0 48 13970 13759
mp 13962 13963 13971
= 13789 1
= 13786 1
+ 64 5
= 1 4430
spec 62 1 1245
spec 61 5 13977
refl 11786
law 13979
subst 13976 11786 13975 13978 13980
= 13786 42
refl 13784
law 13983
subst 13982 59 64 1245 13984
subst 13974 13975 11786 13981 13985
subst 13973 13784 11786 13986 13792
intro 13987
gen 13988
mp 13961 13972 13989
gen 13990
mp 67 13958 13991
intro 13992
* 6 193
+ 13746 193
= 13994 13995
imp 61 13996
all 13997
+ 1366 0
= 11909 13999
ind 61
= 11913 1
+ 13754 0
= 1 14003
add0 1366
law 14005
refl 13999
law 14007
subst 14004 13999 1366 14006 14008
subst 1296 1366 13999 14009 13762
subst 14002 0 13999 14010 11917
mp 14000 14001 14011
* 168 6
= 14013 1
+ 252 168
= 14015 1
+ 60 6
+ 69 5
+ 14018 168
= 14019 1
+ 60 5
s 14021
+ 14018 17
s 14023
= 14024 1
+ 13784 1
s 14026
+ 13786 5
s 14028
= 14029 1
+ 13784 193
+ 13786 6
= 14032 12950
refl 14031
law 14034
subst 14033 13784 13746 13795 14035
= 1 14032
addS 13784 1
law 14038
subst 14037 14031 14027 14039 14035
subst 14030 14031 13995 14036 14040
= 14024 193
+ 14018 1
+ 13800 5
= 14043 14044
+ 501 1
+ 13913 5
= 14046 14047
all 14048
spec 29 59 1245
spec 14049 1 14050
spec 14045 5 14051
refl 14022
law 14053
subst 14042 14021 14026 14052 14054
subst 14025 14027 13995 14041 14055
addS 60 5
law 14057
subst 14020 14022 13995 14056 14058
= 14015 12954
subst 14060 58 60 1245 12037
subst 14016 14017 13995 14059 14061
mulS 6 1
law 14063
subst 14014 12035 13995 14062 14064
intro 14065
gen 14066
mp 13998 14012 14067
gen 14068
mp 63 13993 14069
intro 14070
* 51 193
= 14072 193
imp 56 14073
all 14074
* 51 0
= 14076 0
ind 56
mul0 51
law 14079
mp 14077 14078 14080
* 51 6
= 14082 1
+ 55 51
+ 218 51
= 14085 1
+ 55 0
s 14087
+ 218 0
s 14089
= 14090 1
s 55
= 219 193
refl 14092
law 14094
subst 14093 55 1 1245 14095
= 14090 193
add0 55
law 14098
refl 14088
law 14100
subst 14097 14087 55 14099 14101
subst 14091 14092 193 14096 14102
addS 55 0
law 14104
subst 14086 14088 193 14103 14105
mulS 51 1
law 14107
subst 14083 14084 193 14106 14108
intro 14109
gen 14110
mp 14075 14081 14111
mp 57 14071 14112
intro 14113
= 7592 1
+ 1366 1
+ 13754 5
= 14117 1
= 14117 13
refl 14116
law 14120
subst 14119 1366 0 13759 14121
subst 14118 2 1 13732 14122
mulS 1 0
law 14124
subst 14115 14116 1 14123 14125
gen 14126
mp 54 14114 14127
intro 14128
* 0 193
= 14130 0
imp 49 14131
all 14132
* 0 0
= 14134 0
ind 49
mul0 0
law 14137
mp 14135 14136 14138
* 0 6
= 14140 1
+ 48 0
+ 13965 0
= 14143 1
add0 48
law 14145
subst 14144 48 0 1245 14146
mulS 0 1
law 14148
subst 14141 14142 0 14147 14149
intro 14150
gen 14151
mp 14133 14139 14152
mp 50 14129 14153
intro 14154
= 113 25
imp 14156 2959
= 128 8
= 127 5
imp 14158 14159
all 14160
spec 40 17 1245
spec 14161 5 14162
spec 14157 1 14163
= 135 1
= 13010 1
spec 14 5 10240
subst 14166 13 8 14167 1245
subst 14165 42 8 14168 13046
mp 36 14164 14169
intro 14170
gen 14171
gen 14172
gen 14173
mp 47 14155 14174
intro 14175
+ 17 193
= 14177 12948
imp 14178 37
imp 38 14179
all 14180
= 10212 10244
imp 14182 104
ind 38
subst 13712 10244 1 10248 1245
subst 2815 10212 1 14185 12967
intro 14186
mp 14183 14184 14187
= 13005 9
inj 25 8
law 14190
+ 112 6
= 14192 1
subst 14193 12948 9 13947 1245
= 1 14192
addS 17 1
law 14196
refl 14177
law 14198
subst 14195 14177 13005 14197 14199
subst 13008 14177 9 14194 14200
mp 14189 14191 14201
mp 36 1245 14202
intro 14203
intro 14204
gen 14205
mp 14181 14188 14206
gen 14207
gen 14208
mp 41 14176 14209
intro 14210
+ 112 18
= 14212 1
+ 13823 5
= 14214 1
+ 7550 1
+ 17 112
+ 14217 1
= 14218 8303
spec 7498 17 7499
spec 14219 1 14220
= 14214 13
spec 5297 5 5298
refl 19
law 14224
subst 14222 18 7550 14223 14225
subst 14215 14216 31 14221 14226
= 1 14214
+ 13823 1
= 14229 8302
spec 8327 5 8328
spec 14230 1 14231
subst 14228 19 20 14232 14225
subst 14213 19 31 14227 14233
gen 14234
gen 14235
gen 14236
mp 35 14211 14237
intro 14238
+ 17 13
+ 135 17
= 1 14241
spec 8327 1 8328
spec 7497 5 14243
refl 26
law 14245
subst 14242 26 14240 14244 14246
= 14212 113
refl 20
law 14249
subst 14248 8 13 7809 14250
subst 14213 14240 26 14247 14251
subst 14215 20 26 14252 14232
gen 14253
gen 14254
gen 14255
mp 30 14239 14256
intro 14257
+ 18 193
+ 17 12948
= 14259 14260
imp 21 14261
all 14262
+ 8 0
+ 5 10244
= 14264 14265
ind 21
+ 18 0
= 14268 1
= 18 25
= 1 10212
refl 10244
law 14272
subst 14271 10244 1 10248 14273
refl 8
law 14275
subst 14270 1 10244 14274 14276
add0 8
law 14278
subst 14269 8 14265 14277 14279
mp 14266 14267 14280
+ 13823 6
= 14282 1
s 19
s 14214
= 14285 1
s 20
s 14212
= 14288 1
+ 17 9
+ 112 13898
= 14291 113
= 1 12962
subst 14293 12948 9 13947 12978
refl 14290
law 14295
subst 14292 9 12948 14294 14296
= 1 14291
addS 17 8
law 14299
subst 14298 14290 14287 14300 14296
subst 14289 14290 14260 14297 14301
= 14285 193
refl 14284
law 14304
subst 14303 19 20 1245 14305
subst 14286 14287 14260 14302 14306
addS 18 1
law 14308
subst 14283 14284 14260 14307 14309
intro 14310
gen 14311
mp 14263 14281 14312
gen 14313
gen 14314
mp 24 14258 14315
intro 14316
= 12948 10182
imp 14 14318
all 14319
= 10244 2
ind 14
+ 0 5
= 1 14323
refl 2
law 14325
subst 14324 2 1 13732 14326
subst 13710 1 2 14327 10248
mp 14321 14322 14328
= 13898 1
s 13
= 1 10185
spec 11 1 1245
spec 10 5 14333
subst 14332 10182 14331 14334 10260
= 13898 193
refl 9
law 14337
subst 14336 8 13 1245 14338
subst 14330 14331 10182 14335 14339
subst 12963 9 10182 14340 13947
intro 14341
gen 14342
mp 14320 14329 14343
gen 14344
mp 16 14317 14345
intro 14346
+ 6 193
s 12948
= 14348 14349
imp 10 14350
all 14351
+ 193 0
= 14353 10245
ind 10
+ 6 0
= 14356 1
subst 12901 1 10244 14274 12924
add0 193
law 14359
subst 14357 193 10245 14358 14360
mp 14354 14355 14361
+ 168 6
= 14363 1
s 7
s 10188
= 14366 1
s 9
s 13898
= 14369 193
refl 14368
law 14371
subst 14370 9 12948 14294 14372
= 14366 193
refl 14365
law 14375
subst 14374 7 9 1245 14376
subst 14367 14368 14349 14373 14377
addS 6 1
law 14379
subst 14364 14365 14349 14378 14380
intro 14381
gen 14382
mp 14352 14362 14383
gen 14384
mp 12 14347 14385
intro 14386
+ 0 193
= 14388 193
imp 3 14389
all 14390
+ 0 0
= 14392 0
ind 3
add0 0
law 14395
mp 14393 14394 14396
+ 0 6
= 14398 1
s 2
s 14323
= 14401 193
refl 14400
law 14403
subst 14402 2 1 1245 14404
addS 0 1
law 14406
subst 14399 14400 193 14405 14407
intro 14408
gen 14409
mp 14391 14397 14410
mp 4 14387 14411"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n0)) → ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) :=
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
