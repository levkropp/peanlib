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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n6
+ 19 4
v n7
= 20 21
s 11
s 23
+ 24 2
* 23 10
s 26
= 25 27
imp 28 6
all 29
imp 30 6
v n2
* 2 27
+ 33 23
= 32 34
imp 35 6
all 36
imp 37 6
imp 38 6
imp 31 39
imp 40 6
s 32
+ 42 2
v n12
= 43 44
imp 45 6
all 46
imp 47 6
s 10
+ 49 2
* 42 4
s 51
= 50 52
imp 53 6
all 54
imp 55 6
* 2 52
+ 57 10
= 0 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 56 63
imp 64 6
* 42 10
s 66
+ 67 2
s 42
* 69 4
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 0 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 48 85
all 86
all 87
v n5
s 89
+ 90 2
v n10
s 92
* 93 10
s 94
= 91 95
imp 96 6
all 97
imp 98 6
* 2 95
+ 100 89
= 32 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 108 6
imp 88 109
imp 110 6
imp 111 6
imp 41 112
imp 113 6
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
v n11
= 43 121
imp 122 6
all 123
imp 124 6
imp 125 85
all 126
all 127
v n9
s 129
* 130 10
s 131
= 3 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 0
= 32 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 128 146
imp 147 6
imp 148 6
imp 41 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
v n8
= 43 158
imp 159 6
all 160
imp 161 6
imp 162 85
all 163
all 164
s 4
+ 166 2
s 19
* 168 10
s 169
= 167 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 4
= 32 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 183 6
imp 165 184
imp 185 6
imp 186 6
imp 41 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
* 10 2
* 196 89
= 197 32
imp 198 6
imp 195 199
imp 200 6
imp 201 6
imp 157 202
imp 203 6
imp 204 6
imp 120 205
imp 206 6
imp 207 6
imp 22 208
imp 209 6
imp 210 6
all 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
imp 219 6
all 220
imp 221 6
imp 18 222
imp 223 6
imp 13 224
imp 225 6
= 3 166
imp 227 6
all 228
imp 229 6
= 2 11
imp 230 231
= 167 0
imp 233 6
all 234
imp 235 6
+ 168 4
= 237 21
s 121
= 43 239
imp 240 6
all 241
imp 242 6
imp 243 85
all 244
all 245
s 130
* 247 10
s 248
= 3 249
imp 250 6
all 251
imp 252 6
* 2 249
+ 254 0
= 32 255
imp 256 6
all 257
imp 258 6
imp 259 6
imp 253 260
imp 261 6
imp 262 6
imp 246 263
imp 264 6
imp 265 6
imp 41 266
imp 267 6
imp 268 6
all 269
imp 270 6
imp 271 6
all 272
imp 273 6
* 196 0
= 275 32
imp 276 6
imp 195 277
imp 278 6
imp 279 6
imp 274 280
imp 281 6
imp 282 6
imp 120 283
imp 284 6
imp 285 6
imp 238 286
imp 287 6
imp 288 6
all 289
imp 290 6
imp 291 6
all 292
imp 293 6
imp 294 6
all 295
imp 296 6
imp 297 6
all 298
imp 299 6
imp 236 300
imp 301 6
imp 232 302
imp 303 6
s 1
+ 305 2
= 306 166
imp 307 6
all 308
imp 309 6
+ 10 2
= 311 11
imp 310 312
= 167 1
imp 314 6
all 315
imp 316 6
s 21
= 237 318
s 44
= 43 320
imp 321 6
all 322
imp 323 6
imp 324 85
all 325
all 326
s 93
* 328 10
s 329
= 91 330
imp 331 6
all 332
imp 333 6
* 2 330
+ 335 89
= 32 336
imp 337 6
all 338
imp 339 6
imp 340 6
imp 334 341
imp 342 6
imp 343 6
imp 327 344
imp 345 6
imp 346 6
imp 41 347
imp 348 6
imp 349 6
all 350
imp 351 6
imp 352 6
all 353
imp 354 6
+ 89 0
* 196 356
= 357 32
imp 358 6
imp 195 359
imp 360 6
imp 361 6
imp 274 362
imp 363 6
imp 364 6
imp 355 365
imp 366 6
imp 367 6
imp 319 368
imp 369 6
imp 370 6
all 371
imp 372 6
imp 373 6
all 374
imp 375 6
imp 376 6
all 377
imp 378 6
imp 379 6
all 380
imp 381 6
imp 317 382
imp 383 6
imp 313 384
imp 385 6
imp 304 386
imp 226 387
all 388
all 389
all 390
all 391
= 50 23
imp 393 6
all 394
imp 395 6
imp 396 231
+ 23 2
= 398 10
imp 399 6
all 400
imp 401 6
+ 23 4
= 403 0
= 43 129
imp 405 6
all 406
imp 407 6
imp 408 85
all 409
all 410
* 318 10
s 412
= 91 413
imp 414 6
all 415
imp 416 6
* 2 413
+ 418 89
= 32 419
imp 420 6
all 421
imp 422 6
imp 423 6
imp 417 424
imp 425 6
imp 426 6
imp 411 427
imp 428 6
imp 429 6
imp 41 430
imp 431 6
imp 432 6
all 433
imp 434 6
imp 435 6
all 436
imp 437 6
= 43 23
imp 439 6
all 440
imp 441 6
imp 442 85
all 443
all 444
* 24 10
s 446
= 3 447
imp 448 6
all 449
imp 450 6
* 2 447
+ 452 0
= 32 453
imp 454 6
all 455
imp 456 6
imp 457 6
imp 451 458
imp 459 6
imp 460 6
imp 445 461
imp 462 6
imp 463 6
imp 41 464
imp 465 6
imp 466 6
all 467
imp 468 6
imp 469 6
all 470
imp 471 6
imp 472 280
imp 473 6
imp 474 6
imp 438 475
imp 476 6
imp 477 6
imp 404 478
imp 479 6
imp 480 6
all 481
imp 482 6
imp 483 6
all 484
imp 485 6
imp 486 6
all 487
imp 488 6
imp 489 6
all 490
imp 491 6
imp 402 492
imp 493 6
imp 397 494
imp 495 6
all 496
imp 392 497"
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
= 0 0
imp 186 216
+ 127 112
v n5
= 218 219
s 51
+ 221 1
* 51 5
s 223
= 222 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 51
= 17 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
v n10
= 169 238
imp 239 89
all 240
imp 241 89
* 168 112
s 243
= 7 244
imp 245 89
all 246
imp 247 89
* 1 244
+ 249 5
= 127 250
imp 251 89
all 252
imp 253 89
imp 254 89
imp 248 255
imp 256 89
* 168 5
s 258
+ 259 1
s 168
* 261 112
s 262
= 260 263
imp 264 89
all 265
imp 266 89
* 1 263
+ 268 258
= 127 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 267 274
imp 275 89
imp 257 276
imp 242 277
all 278
all 279
s 219
+ 281 1
v n8
s 283
* 284 5
s 285
= 282 286
imp 287 89
all 288
imp 289 89
* 1 286
+ 291 219
= 17 292
imp 293 89
all 294
imp 295 89
imp 296 89
imp 290 297
imp 298 89
imp 299 89
imp 280 300
imp 301 89
imp 302 89
imp 237 303
imp 304 89
imp 305 89
all 306
imp 307 89
imp 308 89
all 309
imp 310 89
v n9
= 169 312
imp 313 89
all 314
imp 315 89
imp 316 277
all 317
all 318
s 127
+ 320 1
v n7
s 322
* 323 5
s 324
= 321 325
imp 326 89
all 327
imp 328 89
* 1 325
+ 330 127
= 17 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 329 336
imp 337 89
imp 338 89
imp 319 339
imp 340 89
imp 341 89
imp 237 342
imp 343 89
imp 344 89
all 345
imp 346 89
imp 347 89
all 348
imp 349 89
= 169 283
imp 351 89
all 352
imp 353 89
imp 354 277
all 355
all 356
s 112
+ 358 1
v n6
s 360
* 361 5
s 362
= 359 363
imp 364 89
all 365
imp 366 89
* 1 363
+ 368 112
= 17 369
imp 370 89
all 371
imp 372 89
imp 373 89
imp 367 374
imp 375 89
imp 376 89
imp 357 377
imp 378 89
imp 379 89
imp 237 380
imp 381 89
imp 382 89
all 383
imp 384 89
imp 385 89
all 386
imp 387 89
* 59 0
= 389 17
imp 390 89
imp 388 391
imp 392 89
imp 393 89
imp 350 394
imp 395 89
imp 396 89
imp 311 397
imp 398 89
imp 399 89
imp 220 400
imp 401 89
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 408 89
all 409
imp 410 89
imp 411 89
all 412
imp 413 89
imp 204 414
imp 415 89
imp 217 416
imp 417 89
imp 186 418
all 419
all 420
= 321 112
imp 422 89
all 423
imp 424 89
= 5 0
imp 425 426
= 113 127
imp 428 89
all 429
imp 430 89
+ 360 112
= 432 322
v n12
= 169 434
imp 435 89
all 436
imp 437 89
imp 438 277
all 439
all 440
s 238
* 442 5
s 443
= 282 444
imp 445 89
all 446
imp 447 89
* 1 444
+ 449 219
= 17 450
imp 451 89
all 452
imp 453 89
imp 454 89
imp 448 455
imp 456 89
imp 457 89
imp 441 458
imp 459 89
imp 460 89
imp 237 461
imp 462 89
imp 463 89
all 464
imp 465 89
imp 466 89
all 467
imp 468 89
v n11
= 169 470
imp 471 89
all 472
imp 473 89
imp 474 277
all 475
all 476
s 312
* 478 5
s 479
= 321 480
imp 481 89
all 482
imp 483 89
* 1 480
+ 485 127
= 17 486
imp 487 89
all 488
imp 489 89
imp 490 89
imp 484 491
imp 492 89
imp 493 89
imp 477 494
imp 495 89
imp 496 89
imp 237 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 502 89
all 503
imp 504 89
* 59 219
= 506 17
imp 507 89
imp 388 508
imp 509 89
imp 510 89
imp 505 511
imp 512 89
imp 513 89
imp 469 514
imp 515 89
imp 516 89
imp 433 517
imp 518 89
imp 519 89
all 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 525 89
all 526
imp 527 89
imp 528 89
all 529
imp 530 89
imp 431 531
imp 532 89
imp 427 533
imp 534 89
= 321 358
imp 536 89
all 537
imp 538 89
imp 539 191
= 359 127
imp 541 89
all 542
imp 543 89
+ 361 112
= 545 322
s 470
= 169 547
imp 548 89
all 549
imp 550 89
imp 551 277
all 552
all 553
s 478
* 555 5
s 556
= 321 557
imp 558 89
all 559
imp 560 89
* 1 557
+ 562 127
= 17 563
imp 564 89
all 565
imp 566 89
imp 567 89
imp 561 568
imp 569 89
imp 570 89
imp 554 571
imp 572 89
imp 573 89
imp 237 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 579 89
all 580
imp 581 89
* 59 127
= 583 17
imp 584 89
imp 388 585
imp 586 89
imp 587 89
imp 582 588
imp 589 89
imp 590 89
imp 469 591
imp 592 89
imp 593 89
imp 546 594
imp 595 89
imp 596 89
all 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 544 608
imp 609 89
imp 540 610
imp 611 89
s 320
+ 613 1
= 614 358
imp 615 89
all 616
imp 617 89
= 8 0
imp 618 619
= 359 320
imp 621 89
all 622
imp 623 89
= 545 323
s 434
= 169 626
imp 627 89
all 628
imp 629 89
imp 630 277
all 631
all 632
s 442
* 634 5
s 635
= 282 636
imp 637 89
all 638
imp 639 89
* 1 636
+ 641 219
= 17 642
imp 643 89
all 644
imp 645 89
imp 646 89
imp 640 647
imp 648 89
imp 649 89
imp 633 650
imp 651 89
imp 652 89
imp 237 653
imp 654 89
imp 655 89
all 656
imp 657 89
imp 658 89
all 659
imp 660 89
+ 219 127
* 59 662
= 663 17
imp 664 89
imp 388 665
imp 666 89
imp 667 89
imp 582 668
imp 669 89
imp 670 89
imp 661 671
imp 672 89
imp 673 89
imp 625 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 679 89
all 680
imp 681 89
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 624 688
imp 689 89
imp 620 690
imp 691 89
imp 612 692
imp 535 693
all 694
all 695
all 696
all 697
imp 698 698
= 169 0
imp 700 89
all 701
imp 702 89
imp 703 277
all 704
all 705
imp 237 89
imp 706 707
imp 708 89
imp 709 89
imp 237 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 715 89
all 716
imp 717 89
+ 51 1
= 719 6
imp 720 89
all 721
imp 722 89
all 723
= 719 17
imp 725 89
all 726
imp 727 89
= 719 5
imp 729 89
all 730
imp 731 89
= 719 69
imp 733 89
all 734
imp 735 89
imp 732 736
imp 728 737
all 738
all 739
* 112 1
= 741 17
imp 742 89
all 743
imp 744 89
= 741 69
imp 746 89
all 747
imp 748 89
imp 745 749
all 750
all 751
all 752
imp 173 108
all 754
all 755
= 25 69
imp 757 89
all 758
imp 759 89
imp 732 760
all 761
all 762
= 8 112
imp 764 89
all 765
imp 766 89
= 59 17
imp 768 89
all 769
imp 770 89
imp 767 771
imp 732 772
all 773
imp 121 89
imp 774 775
imp 776 89
imp 777 89
imp 732 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
= 7 358
imp 786 89
all 787
imp 788 89
* 358 1
+ 790 5
= 791 17
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
imp 798 89
all 799
imp 800 89
all 801
all 802
* 244 1
+ 804 5
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 248 810
imp 811 89
imp 812 257
all 813
all 814
all 815
all 816
imp 257 89
all 818
imp 819 89
all 820
all 821
all 822
imp 732 197
all 824
* 5 5
* 5 826
s 827
= 58 828
imp 829 89
all 830
imp 831 89
imp 732 832
all 833
* 112 17
* 835 59
* 148 70
= 836 837
all 838
all 839
all 840
all 841
= 719 127
imp 843 89
all 844
imp 845 89
= 8 127
imp 847 89
all 848
imp 849 89
= 59 219
imp 851 89
all 852
imp 853 89
imp 850 854
imp 732 855
all 856
= 25 112
imp 858 89
all 859
imp 860 89
= 7 17
imp 862 89
all 863
imp 864 89
* 168 219
s 866
* 867 5
* 358 219
s 869
* 870 1
s 871
= 868 872
imp 873 89
all 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 865 879
imp 861 880
imp 857 881
imp 846 882
all 883
all 884
all 885
all 886
s 70
* 5 888
+ 889 1
* 17 890
s 891
s 69
* 893 888
= 892 894
all 895
all 896
all 897
= 59 112
imp 899 89
all 900
imp 901 89
imp 204 902
imp 732 903
all 904
= 7 112
imp 906 89
all 907
imp 908 89
* 6 127
s 910
* 911 1
* 358 127
s 913
* 914 17
s 915
= 912 916
imp 917 89
all 918
imp 919 89
imp 909 920
all 921
imp 922 89
all 923
imp 924 89
imp 905 925
imp 728 926
all 927
all 928
s 790
+ 835 5
* 930 931
+ 17 932
* 1 931
+ 934 17
* 935 358
+ 936 5
= 933 937
all 938
all 939
all 940
all 941
= 169 914
imp 943 89
all 944
imp 945 89
* 1 914
+ 947 17
= 219 948
imp 949 89
all 950
imp 951 89
imp 952 89
imp 946 953
imp 954 89
* 914 1
= 956 5
imp 957 89
all 958
imp 959 89
+ 219 5
= 961 948
imp 962 89
all 963
imp 964 89
imp 965 89
imp 946 966
imp 967 89
imp 960 968
imp 955 969
all 970
all 971
all 972
all 973
all 974
= 719 112
imp 976 89
all 977
imp 978 89
= 59 127
imp 980 89
all 981
imp 982 89
imp 767 983
imp 732 984
all 985
= 5 948
imp 987 89
all 988
imp 989 89
imp 990 89
imp 946 991
imp 992 89
= 169 219
imp 994 89
all 995
imp 996 89
* 168 360
s 998
= 7 999
imp 1000 89
all 1001
imp 1002 89
* 1 999
+ 1004 5
= 322 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1003 1010
imp 1011 89
= 112 1005
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 1003 1017
imp 1018 89
imp 1012 1019
imp 997 1020
all 1021
all 1022
imp 1023 89
imp 993 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 767 1029
imp 986 1030
imp 979 1031
all 1032
all 1033
all 1034
all 1035
imp 257 850
all 1037
all 1038
all 1039
all 1040
imp 200 865
all 1042
all 1043
= 321 281
imp 1045 89
all 1046
imp 1047 89
* 320 5
+ 1049 112
= 1050 219
* 320 1
+ 1052 17
= 1053 219
imp 1054 204
imp 1051 1055
imp 1048 1056
all 1057
all 1058
all 1059
all 1060
all 1061
all 1062
= 169 358
imp 1064 89
all 1065
imp 1066 89
+ 790 17
= 1068 127
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1067 1073
imp 1074 89
= 791 127
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 789 1080
imp 1081 89
imp 1082 104
imp 1075 1083
all 1084
all 1085
all 1086
all 1087
imp 257 812
all 1089
all 1090
all 1091
all 1092
= 7 914
imp 1094 89
all 1095
imp 1096 89
+ 947 5
= 219 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1097 1103
imp 1104 89
imp 1105 104
imp 955 1106
all 1107
all 1108
all 1109
all 1110
all 1111
= 128 5
imp 1113 89
all 1114
imp 1115 89
* 168 127
s 1117
= 7 1118
imp 1119 89
all 1120
imp 1121 89
* 1 1118
+ 1123 5
= 112 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1122 1129
imp 1130 89
imp 1012 1131
imp 997 1132
all 1133
all 1134
imp 1135 89
all 1136
imp 1137 89
imp 1116 1138
imp 774 1139
imp 732 1140
all 1141
all 1142
all 1143
all 1144
s 1049
= 359 1146
imp 1147 89
all 1148
imp 1149 89
* 1 1146
+ 1151 112
= 17 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1150 1157
imp 1158 89
= 169 360
imp 1160 89
all 1161
imp 1162 89
* 168 322
s 1164
= 7 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 5
= 283 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
imp 1178 257
imp 1163 1179
all 1180
all 1181
imp 1182 89
imp 1159 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
all 1191
all 1192
all 1193
all 1194
* 168 283
s 1196
= 7 1197
imp 1198 89
all 1199
imp 1200 89
* 1 1197
+ 1202 5
= 312 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1201 1208
imp 1209 89
imp 1210 1012
imp 997 1211
all 1212
all 1213
= 169 112
imp 1215 89
all 1216
imp 1217 89
= 219 1124
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1122 1223
imp 1224 89
imp 1225 1012
imp 1218 1226
imp 1214 1227
all 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
imp 1163 277
all 1236
all 1237
imp 1159 89
imp 1238 1239
imp 1240 89
imp 1241 89
imp 237 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
= 169 361
imp 1251 89
all 1252
imp 1253 89
imp 1254 277
all 1255
all 1256
* 320 112
s 1258
+ 1259 1
* 613 5
s 1261
= 1260 1262
imp 1263 89
all 1264
imp 1265 89
* 1 1262
+ 1267 1258
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1266 1273
imp 1274 89
imp 1275 89
imp 1257 1276
imp 1277 89
imp 1278 89
imp 237 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1250 1287
all 1288
all 1289
imp 1250 89
all 1291
imp 1292 89
all 1293
+ 219 112
= 1295 360
= 282 480
imp 1297 89
all 1298
imp 1299 89
+ 485 219
= 17 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1300 1306
imp 1307 89
imp 1308 89
imp 477 1309
imp 1310 89
imp 1311 89
imp 237 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
= 321 286
imp 1321 89
all 1322
imp 1323 89
+ 291 127
= 17 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1324 1330
imp 1331 89
imp 1332 89
imp 280 1333
imp 1334 89
imp 1335 89
imp 237 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
+ 323 1
= 1345 360
imp 1346 89
all 1347
imp 1348 89
= 127 0
imp 1349 1350
+ 360 1
= 1352 322
imp 1353 89
all 1354
imp 1355 89
+ 312 112
= 1357 238
v n15
= 169 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 277
all 1364
all 1365
v n13
s 1367
* 1368 5
s 1369
= 282 1370
imp 1371 89
all 1372
imp 1373 89
* 1 1370
+ 1375 219
= 17 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1374 1381
imp 1382 89
imp 1383 89
imp 1366 1384
imp 1385 89
imp 1386 89
imp 237 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
v n14
= 169 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 277
all 1401
all 1402
* 626 5
s 1404
= 321 1405
imp 1406 89
all 1407
imp 1408 89
* 1 1405
+ 1410 127
= 17 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1409 1416
imp 1417 89
imp 1418 89
imp 1403 1419
imp 1420 89
imp 1421 89
imp 237 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
* 59 283
= 1431 17
imp 1432 89
imp 388 1433
imp 1434 89
imp 1435 89
imp 1430 1436
imp 1437 89
imp 1438 89
imp 1395 1439
imp 1440 89
imp 1441 89
imp 1358 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1356 1456
imp 1457 89
imp 1351 1458
imp 1459 89
imp 584 1460
imp 388 1461
imp 1344 1462
imp 1320 1463
imp 1296 1464
all 1465
all 1466
all 1467
all 1468
all 1469
all 1470
all 1471
= 7 0
imp 1473 89
all 1474
imp 1475 89
= 51 0
imp 1476 1477
+ 0 112
= 1479 127
= 282 325
imp 1481 89
all 1482
imp 1483 89
+ 330 219
= 17 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1484 1490
imp 1491 89
imp 1492 89
imp 319 1493
imp 1494 89
imp 1495 89
imp 237 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
= 321 224
imp 1505 89
all 1506
imp 1507 89
+ 229 127
= 17 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 1516 89
imp 706 1517
imp 1518 89
imp 1519 89
imp 237 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
* 59 51
= 1529 17
imp 1530 89
imp 388 1531
imp 1532 89
imp 1533 89
imp 1528 1534
imp 1535 89
imp 1536 89
imp 1504 1537
imp 1538 89
imp 1539 89
imp 1480 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 97 1554
imp 1555 89
imp 1478 1556
imp 1557 89
all 1558
= 7 51
imp 1560 89
all 1561
imp 1562 89
imp 1563 191
+ 51 112
= 1565 127
= 169 51
imp 1567 89
all 1568
imp 1569 89
imp 1570 277
all 1571
all 1572
* 221 5
s 1574
= 321 1575
imp 1576 89
all 1577
imp 1578 89
* 1 1575
+ 1580 127
= 17 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1579 1586
imp 1587 89
imp 1588 89
imp 1573 1589
imp 1590 89
imp 1591 89
imp 237 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 588
imp 1601 89
imp 1602 89
imp 1504 1603
imp 1604 89
imp 1605 89
imp 1566 1606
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
imp 1617 89
all 1618
imp 1619 89
imp 732 1620
imp 1621 89
imp 1564 1622
imp 1623 89
s 6
+ 1625 1
= 1626 51
imp 1627 89
all 1628
imp 1629 89
= 193 0
imp 1630 1631
= 1565 320
= 169 478
imp 1634 89
all 1635
imp 1636 89
imp 1637 277
all 1638
all 1639
s 323
* 1641 5
s 1642
= 282 1643
imp 1644 89
all 1645
imp 1646 89
* 1 1643
+ 1648 219
= 17 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1647 1654
imp 1655 89
imp 1656 89
imp 1640 1657
imp 1658 89
imp 1659 89
imp 237 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
* 59 320
= 1669 17
imp 1670 89
imp 388 1671
imp 1672 89
imp 1673 89
imp 1600 1674
imp 1675 89
imp 1676 89
imp 1668 1677
imp 1678 89
imp 1679 89
imp 1633 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 723 1694
imp 1695 89
imp 1632 1696
imp 1697 89
imp 1624 1698
all 1699
= 719 51
imp 1701 89
all 1702
imp 1703 89
imp 1704 216
= 719 0
imp 1706 89
all 1707
imp 1708 89
= 1565 0
= 282 224
imp 1711 89
all 1712
imp 1713 89
+ 229 219
= 17 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1714 1720
imp 1721 89
imp 1722 89
imp 706 1723
imp 1724 89
imp 1725 89
imp 237 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1600 394
imp 1735 89
imp 1736 89
imp 1734 1737
imp 1738 89
imp 1739 89
imp 1710 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1709 1754
imp 1755 89
imp 1705 1756
imp 1757 89
ind 1624
imp 732 216
imp 619 89
all 1761
imp 1762 89
= 218 0
imp 1734 397
imp 1765 89
imp 1766 89
imp 1764 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1763 1781
imp 1782 89
imp 1760 1783
imp 1784 89
imp 732 1785
hyp
spec 420 0 1787
spec 1786 51 1788
spec 92 51 1787
mp 1704 1789 1790
mp 1758 1759 1791
+ 261 1
= 1793 51
imp 1794 89
all 1795
imp 1796 89
imp 1797 191
= 719 168
imp 1799 89
all 1800
imp 1801 89
= 1565 281
= 169 442
imp 1804 89
all 1805
imp 1806 89
imp 1807 277
all 1808
all 1809
s 284
* 1811 5
s 1812
= 282 1813
imp 1814 89
all 1815
imp 1816 89
* 1 1813
+ 1818 219
= 17 1819
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
imp 1826 89
imp 1810 1827
imp 1828 89
imp 1829 89
imp 237 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 1603
imp 1839 89
imp 1840 89
imp 1803 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1802 1855
imp 1856 89
imp 1798 1857
imp 1858 89
= 1 6
= 6 1
+ 1 51
spec 15 1 1787
spec 14 51 1863
+ 5 51
= 1 1865
= 1865 1
+ 1 0
s 1868
+ 5 0
s 1870
= 1871 193
add0 1
law 1873
refl 1869
law 1875
subst 1872 1868 1 1874 1876
addS 1 0
law 1878
subst 1867 1869 193 1877 1879
refl 1862
law 1881
subst 1866 1862 193 1880 1882
subst 1861 1862 719 1864 1883
refl 193
law 1885
subst 1860 193 719 1884 1886
imp 703 1477
= 2 17
imp 1889 89
all 1890
imp 1891 89
= 1479 219
imp 311 1537
imp 1894 89
imp 1895 89
imp 1893 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1892 1910
imp 1911 89
imp 1888 1912
imp 1913 89
imp 1570 191
= 1565 219
imp 311 1603
imp 1917 89
imp 1918 89
imp 1916 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 728 1933
imp 1934 89
imp 1915 1935
imp 1936 89
imp 1797 1706
+ 51 127
* 59 1939
= 1940 17
imp 1941 89
imp 388 1942
imp 1943 89
imp 1944 89
imp 1600 1945
imp 1946 89
imp 1947 89
imp 1838 1948
imp 1949 89
imp 1950 89
imp 1803 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1802 1965
imp 1966 89
imp 1938 1967
imp 1968 89
imp 1937 1969
imp 1914 1970
= 359 0
imp 1972 89
all 1973
imp 1974 89
imp 1975 426
= 2 112
imp 1977 89
all 1978
imp 1979 89
= 1479 360
imp 1528 511
imp 1982 89
imp 1983 89
imp 1320 1984
imp 1985 89
imp 1986 89
imp 1981 1987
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
imp 1980 2001
imp 2002 89
imp 1976 2003
imp 2004 89
= 359 51
imp 2006 89
all 2007
imp 2008 89
imp 2009 191
= 1565 360
imp 1320 1603
imp 2012 89
imp 2013 89
imp 2011 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 979 2028
imp 2029 89
imp 2010 2030
imp 2031 89
s 358
+ 2033 1
= 2034 51
imp 2035 89
all 2036
imp 2037 89
imp 2038 619
= 719 358
imp 2040 89
all 2041
imp 2042 89
= 1565 361
= 282 557
imp 2045 89
all 2046
imp 2047 89
+ 562 219
= 17 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2048 2054
imp 2055 89
imp 2056 89
imp 554 2057
imp 2058 89
imp 2059 89
imp 237 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 1600 668
imp 2069 89
imp 2070 89
imp 2068 2071
imp 2072 89
imp 2073 89
imp 2044 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2043 2088
imp 2089 89
imp 2039 2090
imp 2091 89
imp 2032 2092
imp 2005 2093
all 2094
mp 698 1787 1787
spec 697 1 2096
spec 696 0 2097
spec 2095 51 2098
spec 1971 1 2099
spec 1558 1 1787
mp 1558 2100 2101
mp 1624 2102 1787
subst 1859 719 193 1887 2103
intro 2104
gen 2105
mp 1700 1792 2106
intro 2107
intro 2108
spec 1293 1 1787
* 55 51
= 2111 1
+ 0 5
= 2113 5
+ 0 17
= 2115 17
= 169 322
imp 2117 89
all 2118
imp 2119 89
imp 2120 277
all 2121
all 2122
* 281 5
s 2124
= 321 2125
imp 2126 89
all 2127
imp 2128 89
* 1 2125
+ 2130 127
= 17 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2129 2136
imp 2137 89
imp 2138 89
imp 2123 2139
imp 2140 89
imp 2141 89
imp 237 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
= 359 2125
imp 2151 89
all 2152
imp 2153 89
+ 2130 112
= 17 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
imp 2162 89
imp 2123 2163
imp 2164 89
imp 2165 89
imp 237 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
= 2111 5
imp 1975 1477
imp 1320 1537
imp 2177 89
imp 2178 89
imp 1981 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 1980 2193
imp 2194 89
imp 2176 2195
imp 2196 89
imp 2175 2197
imp 2174 2198
imp 718 2199
imp 2150 2200
imp 2116 2201
= 1479 112
= 282 363
imp 2204 89
all 2205
imp 2206 89
+ 368 219
= 17 2208
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
imp 2207 2213
imp 2214 89
imp 2215 89
imp 357 2216
imp 2217 89
imp 2218 89
imp 237 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
= 321 0
imp 2228 89
all 2229
imp 2230 89
imp 2231 1477
= 2 127
imp 2233 89
all 2234
imp 2235 89
= 1479 322
imp 469 1537
imp 2238 89
imp 2239 89
imp 2237 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2236 2254
imp 2255 89
imp 2232 2256
imp 2257 89
imp 1530 2258
imp 388 2259
imp 1528 2260
imp 2227 2261
imp 2203 2262
all 2263
+ 0 127
= 2265 127
= 359 325
imp 2267 89
all 2268
imp 2269 89
+ 330 112
= 17 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2270 2276
imp 2277 89
imp 2278 89
imp 319 2279
imp 2280 89
imp 2281 89
imp 237 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
= 282 0
imp 2291 89
all 2292
imp 2293 89
imp 2294 1477
= 2 219
imp 2296 89
all 2297
imp 2298 89
= 1479 283
= 169 1367
imp 2301 89
all 2302
imp 2303 89
imp 2304 277
all 2305
all 2306
* 547 5
s 2308
= 282 2309
imp 2310 89
all 2311
imp 2312 89
* 1 2309
+ 2314 219
= 17 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2313 2320
imp 2321 89
imp 2322 89
imp 2307 2323
imp 2324 89
imp 2325 89
imp 237 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 1537
imp 2335 89
imp 2336 89
imp 2300 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2299 2351
imp 2352 89
imp 2295 2353
imp 2354 89
imp 1530 2355
imp 2290 2356
imp 1528 2357
imp 1504 2358
imp 2266 2359
all 2360
all 2361
+ 361 1
= 2363 0
imp 2364 89
all 2365
imp 2366 89
imp 2367 1477
= 2 360
imp 2369 89
all 2370
imp 2371 89
= 1479 312
= 282 1405
imp 2374 89
all 2375
imp 2376 89
+ 1410 219
= 17 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 2385 89
imp 1403 2386
imp 2387 89
imp 2388 89
imp 237 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 1537
imp 2398 89
imp 2399 89
imp 2373 2400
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
imp 2372 2414
imp 2415 89
imp 2368 2416
imp 2417 89
imp 1530 2418
imp 388 2419
imp 1528 2420
imp 311 2421
imp 1893 2422
all 2423
all 2424
all 2425
= 1345 0
imp 2427 89
all 2428
imp 2429 89
imp 2430 1350
= 2 322
imp 2432 89
all 2433
imp 2434 89
= 1479 238
imp 1528 1436
imp 2437 89
imp 2438 89
imp 1395 2439
imp 2440 89
imp 2441 89
imp 2436 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2435 2456
imp 2457 89
imp 2431 2458
imp 2459 89
imp 584 2460
imp 388 2461
imp 1528 2462
imp 1320 2463
imp 1981 2464
all 2465
all 2466
all 2467
all 2468
= 1295 322
+ 284 1
= 2471 360
imp 2472 89
all 2473
imp 2474 89
imp 2475 1350
= 1352 283
imp 2477 89
all 2478
imp 2479 89
= 1357 470
v n16
= 169 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 277
all 2487
all 2488
s 1396
* 2490 5
s 2491
= 282 2492
imp 2493 89
all 2494
imp 2495 89
* 1 2492
+ 2497 219
= 17 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2496 2503
imp 2504 89
imp 2505 89
imp 2489 2506
imp 2507 89
imp 2508 89
imp 237 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 1439
imp 2518 89
imp 2519 89
imp 2481 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2480 2534
imp 2535 89
imp 2476 2536
imp 2537 89
imp 584 2538
imp 388 2539
imp 1344 2540
imp 469 2541
imp 2470 2542
all 2543
all 2544
all 2545
all 2546
all 2547
spec 1471 5 1787
spec 2548 0 2549
spec 2469 51 2550
spec 2426 5 2551
spec 2362 1 2552
spec 2264 51 2553
spec 2202 1 2554
spec 3 5 1787
mp 2114 2555 2556
mp 1250 2557 1787
mp 718 2558 1787
mp 1250 2559 1787
* 223 51
= 2561 1
spec 53 1 1787
= 2561 52
spec 56 1 1787
refl 2111
law 2566
subst 2564 55 1 2565 2567
subst 2562 52 1 2563 2568
mp 2112 2560 2569
mp 1914 1787 2570
intro 2571
gen 2572
mp 1292 2110 2573
intro 2574
dne 2575
gen 2576
mp 1559 2109 2577
intro 2578
= 1345 322
imp 2580 89
all 2581
imp 2582 89
spec 181 360 1787
= 2471 322
imp 2585 89
all 2586
imp 2587 89
+ 322 1
= 2589 5
imp 2590 89
all 2591
imp 2592 89
= 2471 5
imp 2594 89
all 2595
imp 2596 89
imp 2593 2597
imp 2588 2598
+ 478 1
= 2600 17
imp 2601 89
all 2602
imp 2603 89
= 2600 5
imp 2605 89
all 2606
imp 2607 89
imp 108 2608
imp 2604 2609
all 2610
spec 125 361 1787
spec 2611 219 2612
spec 2599 360 2613
mp 1349 2614 1787
spec 1354 112 1787
mp 1296 2616 1787
intro 2617
mp 1356 2615 2618
mp 2583 2584 2619
intro 2620
dne 2621
intro 2622
mp 1351 1787 2623
+ 283 360
= 2625 312
= 321 2309
imp 2627 89
all 2628
imp 2629 89
+ 2314 127
= 17 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2630 2636
imp 2637 89
imp 2638 89
imp 2307 2639
imp 2640 89
imp 2641 89
imp 237 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
= 359 480
imp 2651 89
all 2652
imp 2653 89
+ 485 112
= 17 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2654 2660
imp 2661 89
imp 2662 89
imp 477 2663
imp 2664 89
imp 2665 89
imp 237 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
* 59 322
= 2675 17
imp 2676 89
imp 2674 2677
imp 2678 89
imp 2679 89
imp 2650 2680
imp 2681 89
imp 2682 89
imp 2397 2683
imp 2684 89
imp 2685 89
imp 2626 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
spec 1454 112 1787
+ 322 219
= 2699 283
= 1345 2309
imp 2701 89
all 2702
imp 2703 89
+ 2314 322
= 17 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2704 2710
imp 2711 89
imp 2712 89
imp 2307 2713
imp 2714 89
imp 2715 89
imp 237 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
= 321 444
imp 2725 89
all 2726
imp 2727 89
+ 449 127
= 17 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2728 2734
imp 2735 89
imp 2736 89
imp 441 2737
imp 2738 89
imp 2739 89
imp 237 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
= 359 286
imp 2749 89
all 2750
imp 2751 89
+ 291 112
= 17 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2752 2758
imp 2759 89
imp 2760 89
imp 280 2761
imp 2762 89
imp 2763 89
imp 237 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
* 59 360
= 2773 127
imp 2774 89
imp 2772 2775
imp 2776 89
imp 2777 89
imp 2748 2778
imp 2779 89
imp 2780 89
imp 2724 2781
imp 2782 89
imp 2783 89
imp 2700 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
spec 2695 17 1787
+ 360 127
= 2794 322
= 2363 444
imp 2796 89
all 2797
imp 2798 89
+ 449 360
= 17 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2799 2805
imp 2806 89
imp 2807 89
imp 441 2808
imp 2809 89
imp 2810 89
imp 237 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
* 70 219
= 2820 112
imp 2821 89
imp 2290 2822
imp 2823 89
imp 2824 89
imp 1320 2825
imp 2826 89
imp 2827 89
imp 2819 2828
imp 2829 89
imp 2830 89
imp 2795 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
spec 2790 5 1787
imp 1344 588
imp 2838 89
imp 2839 89
imp 1320 2840
imp 2841 89
imp 2842 89
imp 1296 2843
imp 2844 89
spec 2834 1 1787
mp 1296 1787 1787
mp 1320 1787 1787
mp 1344 1787 1787
mp 388 1787 1787
mp 584 2850 1787
intro 2851
mp 587 2849 2852
intro 2853
mp 2839 2848 2854
intro 2855
mp 2842 2847 2856
intro 2857
mp 2845 2846 2858
intro 2859
mp 2836 2837 2860
intro 2861
mp 2792 2793 2862
intro 2863
mp 2697 2698 2864
intro 2865
intro 2866
mp 1457 2624 2867
intro 2868
intro 2869
intro 2870
intro 2871
intro 2872
intro 2873
gen 2874
gen 2875
gen 2876
gen 2877
gen 2878
gen 2879
gen 2880
mp 1472 2579 2881
intro 2882
= 359 1262
imp 2884 89
all 2885
imp 2886 89
+ 1267 112
= 17 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2887 2893
imp 2894 89
imp 2895 89
imp 1257 2896
imp 2897 89
imp 2898 89
imp 237 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 1293 2910
all 2911
= 359 224
imp 2913 89
all 2914
imp 2915 89
+ 229 112
= 17 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2916 2922
imp 2923 89
imp 2924 89
imp 706 2925
imp 2926 89
imp 2927 89
imp 237 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
ind 1293
spec 2937 51 1787
mp 718 2941 1787
intro 2942
mp 2939 2940 2943
= 169 323
imp 2945 89
all 2946
imp 2947 89
imp 2948 277
all 2949
all 2950
s 281
* 2952 5
s 2953
= 359 2954
imp 2955 89
all 2956
imp 2957 89
* 1 2954
+ 2959 112
= 17 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2958 2965
imp 2966 89
imp 2967 89
imp 2951 2968
imp 2969 89
imp 2970 89
imp 237 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
spec 2980 58 1787
* 281 112
s 2984
+ 2985 1
= 2986 2954
imp 2987 89
all 2988
imp 2989 89
+ 2959 2984
= 17 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2990 2996
imp 2997 89
imp 2998 89
imp 2951 2999
imp 3000 89
imp 3001 89
imp 237 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 2174 3010
spec 1289 5 1787
spec 3011 1 3012
mp 1250 3013 1787
mp 1287 2983 3014
intro 3015
mp 2982 1787 3016
intro 3017
gen 3018
mp 1292 1787 3019
intro 3020
dne 3021
intro 3022
gen 3023
mp 2912 2944 3024
mp 1294 2883 3025
intro 3026
* 281 127
s 3028
+ 3029 1
= 3030 2954
imp 3031 89
all 3032
imp 3033 89
+ 2959 3028
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 3042 89
imp 2951 3043
imp 3044 89
imp 3045 89
imp 237 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
= 169 284
imp 3055 89
all 3056
imp 3057 89
imp 3058 277
all 3059
all 3060
* 361 219
s 3062
+ 3063 1
s 361
* 3065 5
s 3066
= 3064 3067
imp 3068 89
all 3069
imp 3070 89
* 1 3067
+ 3072 3062
= 17 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3071 3078
imp 3079 89
imp 3080 89
imp 3061 3081
imp 3082 89
imp 3083 89
imp 237 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
= 7 867
imp 3093 89
all 3094
imp 3095 89
* 1 867
+ 3097 5
= 360 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 3096 3103
imp 3104 89
imp 3105 257
imp 3058 3106
all 3107
all 3108
imp 3109 89
imp 3080 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
= 359 1643
imp 3118 89
all 3119
imp 3120 89
+ 1648 112
= 17 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 3121 3127
imp 3128 89
imp 1012 257
imp 1637 3130
all 3131
all 3132
imp 3133 89
imp 3129 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
* 358 17
= 312 1171
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 1169 3148
imp 3149 89
imp 3150 257
imp 1163 3151
all 3152
all 3153
imp 3154 89
imp 1159 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
all 3163
all 3164
spec 1194 5 1787
spec 3165 1 3166
spec 1192 358 3167
spec 3142 3143 3168
* 323 360
s 3170
+ 3171 1
= 3172 1643
imp 3173 89
all 3174
imp 3175 89
+ 1648 3170
= 17 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3176 3182
imp 3183 89
imp 3184 89
imp 1640 3185
imp 3186 89
imp 3187 89
imp 237 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
* 284 322
s 3197
+ 3198 1
= 3199 1813
imp 3200 89
all 3201
imp 3202 89
+ 1818 3197
= 17 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3203 3209
imp 3210 89
imp 3211 89
imp 1810 3212
imp 3213 89
imp 3214 89
imp 237 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
= 112 230
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 228 3228
imp 3229 89
= 219 250
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 248 3235
imp 3236 89
= 219 269
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 267 3242
imp 3243 89
imp 3237 3244
imp 1637 3245
all 3246
all 3247
= 112 3177
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3176 3253
imp 3254 89
imp 3255 89
imp 3248 3256
imp 3257 89
imp 3258 89
imp 3230 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
spec 3221 5 1787
spec 3262 1 1787
* 51 112
s 3267
= 222 3268
imp 3269 89
all 3270
imp 3271 89
* 1 3268
+ 3273 51
= 127 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 3272 3279
imp 3280 89
= 719 361
imp 3282 89
all 3283
imp 3284 89
= 719 323
imp 3286 89
all 3287
imp 3288 89
* 51 127
s 3290
= 7 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 5
= 219 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
* 51 17
s 3305
= 7 3306
imp 3307 89
all 3308
imp 3309 89
* 1 3306
+ 3311 5
= 112 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3310 3317
imp 3318 89
imp 3304 3319
imp 3289 3320
spec 3108 0 1787
spec 3321 51 3322
spec 723 219 1787
mp 3285 3323 3324
mp 3281 3325 1787
mp 237 1787 3326
= 5 322
imp 3328 89
* 261 219
s 3330
= 260 3331
imp 3332 89
all 3333
imp 3334 89
* 1 3331
+ 3336 258
= 360 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3335 3342
imp 3343 89
= 1793 284
imp 3345 89
all 3346
imp 3347 89
= 2034 478
imp 3349 89
all 3350
imp 3351 89
* 2033 360
s 3353
= 7 3354
imp 3355 89
all 3356
imp 3357 89
* 1 3354
+ 3359 5
= 322 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3358 3365
imp 3366 89
* 2033 127
s 3368
= 7 3369
imp 3370 89
all 3371
imp 3372 89
* 1 3369
+ 3374 5
= 219 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3373 3380
imp 3381 89
imp 3367 3382
imp 3352 3383
imp 1178 3105
imp 1807 3385
all 3386
spec 3387 6 1787
spec 3384 58 3388
= 359 5
imp 3390 89
all 3391
imp 3392 89
= 2034 6
imp 3394 89
all 3395
imp 3396 89
imp 3393 3397
spec 175 6 1787
spec 3398 322 3399
mp 354 3400 1787
mp 3348 3389 3401
= 359 312
imp 3403 89
all 3404
imp 3405 89
* 358 360
s 3407
= 7 3408
imp 3409 89
all 3410
imp 3411 89
* 1 3408
+ 3413 5
= 322 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3412 3419
imp 3420 89
* 358 5
s 3422
+ 3423 1
= 3424 3354
imp 3425 89
all 3426
imp 3427 89
+ 3359 3422
= 322 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3428 3434
imp 3435 89
imp 3421 3436
imp 3406 3437
* 261 322
s 3439
= 260 3440
imp 3441 89
all 3442
imp 3443 89
* 1 3440
+ 3445 258
= 283 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3444 3451
imp 3452 89
imp 1178 3453
imp 242 3454
all 3455
spec 3456 5 1787
spec 3438 1 3457
mp 354 3458 1787
all 3387
imp 551 1211
all 3461
all 3462
= 359 478
imp 3464 89
all 3465
imp 3466 89
imp 1105 3421
imp 3467 3468
imp 3463 3469
* 168 312
s 3471
= 7 3472
imp 3473 89
all 3474
imp 3475 89
* 1 3472
+ 3477 5
= 238 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 3476 3483
imp 3484 89
imp 3485 1178
imp 630 3486
all 3487
all 3488
imp 3105 1178
imp 1807 3490
imp 3489 3491
all 3492
* 168 238
s 3494
= 7 3495
imp 3496 89
all 3497
imp 3498 89
* 1 3495
+ 3500 5
= 470 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3499 3506
imp 3507 89
imp 3508 1210
imp 997 3509
all 3510
all 3511
imp 1012 1210
imp 1218 3513
imp 3512 3514
all 3515
all 3516
* 168 470
s 3518
= 7 3519
imp 3520 89
all 3521
imp 3522 89
* 1 3519
+ 3524 5
= 434 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3523 3530
imp 3531 89
= 238 1005
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 1003 3537
imp 3538 89
imp 3532 3539
imp 997 3540
all 3541
all 3542
= 283 1124
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 1122 3548
imp 3549 89
imp 3550 3485
imp 1218 3551
imp 3543 3552
all 3553
all 3554
all 3555
* 168 434
s 3557
= 7 3558
imp 3559 89
all 3560
imp 3561 89
* 1 3558
+ 3563 5
= 1367 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3562 3569
imp 3570 89
imp 3571 1012
imp 997 3572
all 3573
all 3574
imp 1225 3508
imp 1218 3576
imp 3575 3577
all 3578
all 3579
all 3580
all 3581
= 1396 1203
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 1201 3587
imp 3588 89
imp 3589 1012
imp 997 3590
all 3591
all 3592
= 434 1005
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 1003 3598
imp 3599 89
imp 1225 3600
imp 1218 3601
imp 3593 3602
all 3603
all 3604
all 3605
all 3606
all 3607
spec 1234 219 1787
spec 3608 127 3609
spec 3582 112 3610
spec 3556 17 3611
spec 3517 323 3612
spec 3493 5 3613
spec 3470 1 3614
mp 3460 3615 1787
mp 3058 3616 1787
mp 257 3617 1787
mp 3105 3459 3618
mp 3344 3402 3619
intro 3620
= 25 283
imp 3622 89
all 3623
imp 3624 89
= 17 1
imp 3626 89
imp 3627 3393
imp 121 3628
spec 210 5 1787
spec 3629 322 3630
= 359 6
imp 3632 89
all 3633
imp 3634 89
imp 3635 121
spec 755 5 1787
spec 3636 322 3637
mp 3058 3638 1787
mp 3625 3631 3639
mp 3329 3640 1787
mp 354 3621 3641
mp 276 1787 3642
intro 3643
* 6 17
s 3645
+ 3646 1
* 1625 127
s 3648
= 3647 3649
imp 3650 89
all 3651
imp 3652 89
* 1 3649
+ 3654 3645
= 219 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3653 3660
imp 3661 89
= 1 17
refl 5
law 3664
subst 3663 5 322 1787 3665
+ 480 1
* 555 127
s 3668
= 3667 3669
imp 3670 89
all 3671
imp 3672 89
* 1 3669
+ 3674 479
= 219 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 3673 3680
imp 3681 89
* 284 112
s 3683
= 7 3684
imp 3685 89
all 3686
imp 3687 89
* 1 3684
+ 3689 5
= 127 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3688 3695
imp 3696 89
= 1345 3684
imp 3698 89
all 3699
imp 3700 89
+ 3689 322
= 127 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3701 3707
imp 3708 89
* 478 127
s 3710
= 2471 3711
imp 3712 89
all 3713
imp 3714 89
* 1 3711
+ 3716 283
= 219 3717
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 3715 3722
imp 3723 89
= 7 3711
imp 3725 89
all 3726
imp 3727 89
+ 3716 5
= 219 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3728 3734
imp 3735 89
= 322 1
imp 3736 3737
imp 3724 3738
* 442 219
s 3740
= 169 3741
imp 3742 89
all 3743
imp 3744 89
* 1 3741
+ 3746 17
= 360 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3745 3752
imp 3753 89
= 7 3741
imp 3755 89
all 3756
imp 3757 89
+ 3746 5
= 360 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3758 3764
imp 3765 89
imp 3766 104
imp 3754 3767
all 3768
= 169 3408
imp 3770 89
all 3771
imp 3772 89
+ 3413 17
= 322 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 3773 3779
imp 3780 89
imp 3421 104
imp 3781 3782
all 3783
all 3784
= 283 948
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 946 3790
imp 3791 89
= 283 1098
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 1097 3797
imp 3798 89
imp 3799 104
imp 3792 3800
all 3801
all 3802
all 3803
spec 1111 112 1787
spec 3804 17 3805
spec 3785 322 3806
spec 3769 360 3807
spec 3739 1 3808
* 284 219
s 3810
= 1345 3811
imp 3812 89
all 3813
imp 3814 89
* 1 3811
+ 3816 322
= 360 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3815 3822
imp 3823 89
= 2471 284
imp 3825 89
all 3826
imp 3827 89
= 2600 478
imp 3829 89
all 3830
imp 3831 89
* 478 360
s 3833
= 7 3834
imp 3835 89
all 3836
imp 3837 89
* 1 3834
+ 3839 5
= 322 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3838 3845
imp 3846 89
imp 3847 3736
imp 3832 3848
spec 3387 322 1787
spec 3849 360 3850
spec 92 323 1787
mp 3828 3851 3852
mp 3824 3853 1787
mp 3709 3809 3854
= 169 911
imp 3856 89
all 3857
imp 3858 89
* 1 911
+ 3860 17
= 219 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3859 3866
imp 3867 89
subst 3868 5 322 1787 1787
mp 3697 3855 3869
subst 3682 360 1 3870 1787
subst 3662 322 5 3666 3871
mp 276 1787 3872
intro 3873
mp 3329 3644 3874
intro 3875
dne 3876
intro 3877
intro 3878
gen 3879
gen 3880
mp 3061 1787 3881
mp 3080 3882 1787
intro 3883
mp 3083 3327 3884
intro 3885
mp 3086 3266 3886
intro 3887
mp 3264 3265 3888
intro 3889
intro 3890
mp 3109 1787 1787
intro 3892
intro 3893
mp 3111 1787 3894
intro 3895
dne 3896
mp 3109 3891 3897
intro 3898
mp 3080 1787 1787
intro 3900
intro 3901
mp 3111 1787 3902
intro 3903
dne 3904
mp 3080 3899 3905
intro 3906
mp 3112 3907 1787
mp 3223 1787 3908
intro 3909
gen 3910
mp 3114 1787 3911
intro 3912
dne 3913
mp 3196 1787 3914
intro 3915
gen 3916
mp 3117 3169 3917
intro 3918
dne 3919
intro 3920
mp 1159 1787 1787
intro 3922
intro 3923
mp 1240 1787 3924
intro 3925
dne 3926
mp 1159 3921 3927
intro 3928
mp 1238 1787 1787
intro 3930
intro 3931
mp 1240 1787 3932
intro 3933
dne 3934
mp 1238 3929 3935
intro 3936
mp 1241 1787 1787
intro 3938
intro 3939
mp 1243 1787 3940
intro 3941
dne 3942
mp 1241 3937 3943
intro 3944
mp 237 1787 1787
intro 3946
intro 3947
mp 1243 1787 3948
intro 3949
dne 3950
mp 237 3945 3951
intro 3952
mp 1244 3953 1787
mp 3092 1787 3954
intro 3955
gen 3956
mp 1246 1787 3957
intro 3958
dne 3959
mp 3054 1787 3960
intro 3961
gen 3962
mp 1249 1787 3963
intro 3964
dne 3965
intro 3966
gen 3967
gen 3968
mp 1290 3027 3969
intro 3970
* 358 322
s 3972
= 7 3973
imp 3974 89
all 3975
imp 3976 89
* 1 3973
+ 3978 5
= 283 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
imp 3977 3984
imp 3985 89
imp 3986 89
all 3987
imp 1210 89
all 3989
imp 3990 89
= 238 250
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 248 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
all 4001
spec 822 360 1787
spec 4002 219 4003
spec 3991 5 4004
= 169 3973
imp 4006 89
all 4007
imp 4008 89
+ 3978 17
= 283 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 4009 4015
imp 4016 89
* 320 283
s 4018
= 7 4019
imp 4020 89
all 4021
imp 4022 89
* 1 4019
+ 4024 5
= 312 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4023 4030
imp 4031 89
= 169 870
imp 4033 89
all 4034
imp 4035 89
* 1 870
+ 4037 17
= 360 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 4036 4043
imp 4044 89
= 7 870
imp 4046 89
all 4047
imp 4048 89
+ 4037 5
= 360 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4049 4055
imp 4056 89
* 320 360
s 4058
= 169 4059
imp 4060 89
all 4061
imp 4062 89
* 1 4059
+ 4064 17
= 322 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4063 4070
imp 4071 89
= 7 4059
imp 4073 89
all 4074
imp 4075 89
+ 4064 5
= 322 4077
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 4076 4082
imp 4083 89
imp 4084 104
imp 4072 4085
* 281 322
s 4087
= 169 4088
imp 4089 89
all 4090
imp 4091 89
* 1 4088
+ 4093 17
= 283 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4092 4099
imp 4100 89
= 7 4088
imp 4102 89
all 4103
imp 4104 89
+ 4093 5
= 283 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4105 4111
imp 4112 89
imp 4113 104
imp 4101 4114
all 4115
* 358 283
s 4117
= 169 4118
imp 4119 89
all 4120
imp 4121 89
* 1 4118
+ 4123 17
= 312 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 4122 4129
imp 4130 89
= 7 4118
imp 4132 89
all 4133
imp 4134 89
+ 4123 5
= 312 4136
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 4135 4141
imp 4142 89
imp 4143 104
imp 4131 4144
all 4145
all 4146
= 238 948
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 946 4152
imp 4153 89
= 238 1098
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 1097 4159
imp 4160 89
imp 4161 104
imp 4154 4162
all 4163
all 4164
all 4165
spec 1111 219 1787
spec 4166 127 4167
spec 4147 17 4168
spec 4116 1 4169
spec 4086 5 4170
= 321 219
imp 4172 89
all 4173
imp 4174 89
imp 4032 4084
imp 4175 4176
imp 1163 3486
all 4178
spec 4179 17 1787
spec 4177 1 4180
mp 544 4181 1787
mp 3986 4182 1787
mp 4057 4171 4183
mp 4045 4184 1787
subst 4032 1 5 4185 1787
mp 4017 1787 4186
intro 4187
gen 4188
mp 3988 4005 4189
intro 4190
dne 4191
intro 4192
intro 4193
intro 4194
gen 4195
gen 4196
gen 4197
gen 4198
gen 4199
gen 4200
gen 4201
mp 1235 3971 4202
intro 4203
imp 850 771
imp 732 4205
all 4206
+ 219 17
+ 4208 1
= 4209 5
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4207 4214
imp 4215 89
imp 4216 89
imp 732 4217
imp 4218 89
imp 4219 89
all 4220
+ 432 1
= 4222 5
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 774 4227
imp 4228 89
imp 4229 89
imp 732 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
spec 784 113 1787
spec 4235 5 4236
imp 1210 257
imp 2120 4238
all 4239
all 4240
imp 4241 89
imp 2138 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 1178 1131
imp 1163 4251
all 4252
all 4253
imp 4254 89
all 4255
+ 219 1
= 4257 5
imp 4258 89
all 4259
imp 4260 89
= 8 219
imp 4262 89
all 4263
imp 4264 89
imp 4265 771
imp 732 4266
all 4267
= 1352 5
imp 4269 89
all 4270
imp 4271 89
imp 1210 1131
imp 2120 4273
all 4274
all 4275
imp 4276 89
all 4277
imp 4278 89
imp 4272 4279
imp 4268 4280
imp 732 4281
imp 3485 1131
imp 997 4283
all 4284
all 4285
imp 4286 89
all 4287
imp 4288 89
imp 2593 4289
imp 774 4290
imp 732 4291
all 4292
+ 283 1
= 4294 5
imp 4295 89
all 4296
imp 4297 89
= 470 1005
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 1003 4303
imp 4304 89
imp 4305 1131
imp 997 4306
all 4307
all 4308
imp 4309 89
all 4310
imp 4311 89
imp 4298 4312
imp 774 4313
imp 732 4314
all 4315
all 4316
spec 1144 127 1787
spec 4317 112 4318
spec 4293 17 4319
spec 4282 1 4320
mp 732 4321 1787
mp 4207 4322 1787
= 4257 4208
imp 4324 89
all 4325
imp 4326 89
= 1352 432
imp 4328 89
all 4329
imp 4330 89
imp 4226 4272
imp 4331 4332
= 2589 17
imp 4334 89
all 4335
imp 4336 89
imp 108 2593
imp 4337 4338
all 4339
+ 127 5
spec 125 127 1787
spec 4340 4341 4342
spec 4333 1 4343
= 4341 4341
spec 4325 5 1787
refl 4341
law 4347
mp 4345 4346 4348
intro 4349
mp 4327 4344 4350
mp 4213 4351 1787
mp 4261 4323 4352
imp 3485 257
imp 354 4354
all 4355
all 4356
imp 4357 89
imp 2215 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
= 321 2985
imp 4367 89
all 4368
imp 4369 89
* 1 2985
+ 4371 127
= 5 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 4370 4377
imp 4378 89
= 127 3098
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 3096 4384
imp 4385 89
= 112 3098
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 3096 4391
imp 4392 89
imp 4386 4393
imp 2120 4394
all 4395
all 4396
imp 4397 89
imp 4379 4398
imp 4399 89
imp 4400 89
all 4401
imp 4265 902
imp 732 4403
all 4404
= 8 360
imp 4406 89
all 4407
imp 4408 89
imp 4409 983
imp 732 4410
all 4411
* 361 127
s 4413
= 169 4414
imp 4415 89
all 4416
imp 4417 89
* 1 4414
+ 4419 17
= 5 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4418 4425
imp 4426 89
= 219 1005
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 1003 4432
imp 4433 89
imp 4434 1019
imp 354 4435
all 4436
all 4437
imp 4438 89
imp 4427 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 767 4444
imp 4412 4445
imp 979 4446
imp 767 854
imp 732 4448
all 4449
= 5 4038
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 4036 4455
imp 4456 89
= 360 1171
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 1169 4462
imp 4463 89
= 112 1171
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 1169 4469
imp 4470 89
imp 4464 4471
imp 997 4472
all 4473
all 4474
imp 4475 89
imp 4457 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 850 4481
imp 4450 4482
imp 846 4483
all 4484
spec 1035 1 1787
spec 1034 5 4486
spec 4485 112 4487
spec 4447 17 4488
mp 728 4489 1787
mp 4405 4490 1787
= 4222 17
imp 4492 89
all 4493
imp 4494 89
= 113 432
imp 4496 89
all 4497
imp 4498 89
+ 322 127
= 128 4500
imp 4501 89
all 4502
imp 4503 89
+ 4500 1
= 4505 5
imp 4506 89
all 4507
imp 4508 89
imp 4509 1116
imp 4504 4510
= 4257 17
imp 4512 89
all 4513
imp 4514 89
imp 108 4261
imp 4515 4516
all 4517
spec 125 17 1787
spec 4518 4208 4519
spec 4511 5 4520
+ 17 219
= 4522 4208
spec 4497 219 1787
+ 1 112
= 113 4525
spec 15 17 1787
spec 4526 219 4527
mp 4523 4524 4528
intro 4529
mp 4499 4521 4530
mp 4495 4531 1787
mp 117 4491 4532
= 2363 325
imp 4534 89
all 4535
imp 4536 89
+ 330 360
= 17 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4537 4543
imp 4544 89
imp 3508 257
imp 316 4546
all 4547
all 4548
imp 4549 89
imp 4545 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
spec 4556 1 1787
imp 1210 4393
imp 2120 4560
all 4561
all 4562
imp 4563 89
imp 4379 4564
imp 4565 89
spec 4361 17 1787
mp 4379 1787 1787
= 359 283
imp 4569 89
all 4570
imp 4571 89
= 219 3414
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 3412 4577
imp 4578 89
= 127 3414
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 3412 4584
imp 4585 89
imp 4579 4586
imp 4572 4587
= 219 1171
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 1169 4593
imp 4594 89
imp 4464 4595
imp 316 4596
all 4597
spec 4598 5 1787
spec 4588 1 4599
mp 2120 4600 1787
* 358 312
s 4602
= 7 4603
imp 4604 89
all 4605
imp 4606 89
* 1 4603
+ 4608 5
= 238 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4607 4614
imp 4615 89
imp 4616 4579
imp 4572 4617
imp 3508 4464
imp 316 4619
all 4620
spec 4621 5 1787
spec 4618 1 4622
mp 2120 4623 1787
mp 1210 4624 1787
mp 4386 4601 4625
intro 4626
intro 4627
gen 4628
gen 4629
mp 4563 4568 4630
intro 4631
mp 4566 4567 4632
intro 4633
mp 4363 4559 4634
intro 4635
intro 4636
mp 4397 1787 1787
intro 4638
intro 4639
mp 4399 1787 4640
intro 4641
dne 4642
mp 4397 4637 4643
intro 4644
intro 4568
intro 4646
mp 4399 1787 4647
intro 4648
dne 4649
mp 4379 4645 4650
intro 4651
mp 4400 4652 1787
mp 4558 1787 4653
intro 4654
gen 4655
mp 4402 4533 4656
intro 4657
dne 4658
mp 4366 1787 4659
intro 4660
gen 4661
mp 4256 4353 4662
intro 4663
dne 4664
intro 4665
mp 4213 1787 1787
intro 4667
intro 4668
mp 4215 1787 4669
intro 4670
dne 4671
mp 4213 4666 4672
intro 4673
mp 4207 1787 1787
intro 4675
intro 4676
mp 4215 1787 4677
intro 4678
dne 4679
mp 4207 4674 4680
intro 4681
mp 4216 1787 1787
intro 4683
intro 4684
mp 4218 1787 4685
intro 4686
dne 4687
mp 4216 4682 4688
intro 4689
mp 732 1787 1787
intro 4691
intro 4692
mp 4218 1787 4693
intro 4694
dne 4695
mp 732 4690 4696
intro 4697
mp 4219 4698 1787
mp 4250 1787 4699
intro 4700
gen 4701
mp 4221 4237 4702
intro 4703
dne 4704
gen 4705
gen 4706
gen 4707
gen 4708
mp 1195 4204 4709
intro 4710
= 169 127
imp 4712 89
all 4713
imp 4714 89
imp 1178 4393
imp 4715 4716
all 4717
all 4718
imp 4719 89
all 4720
imp 4721 89
imp 767 4722
all 4723
= 25 17
imp 4725 89
all 4726
imp 4727 89
spec 4723 5 1787
spec 92 5 1787
mp 4728 4729 4730
intro 4731
= 169 320
imp 4733 89
all 4734
imp 4735 89
imp 4736 4716
all 4737
all 4738
imp 4739 89
all 4740
imp 4741 89
imp 909 4742
imp 4723 4743
all 4744
imp 703 1132
all 4746
all 4747
imp 4748 89
all 4749
imp 4750 89
imp 1892 4751
ind 4723
= 0 250
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 248 4758
imp 4759 89
imp 3105 4760
imp 703 4761
all 4762
all 4763
spec 4749 0 1787
= 169 17
imp 4766 89
all 4767
imp 4768 89
spec 181 5 1787
imp 97 3393
imp 1975 4771
= 321 17
imp 4773 89
all 4774
imp 4775 89
= 321 5
imp 4777 89
all 4778
imp 4779 89
imp 108 4780
imp 4776 4781
all 4782
spec 125 6 1787
spec 4783 0 4784
spec 4772 5 4785
mp 703 4786 1787
spec 97 5 1787
mp 1892 4787 4788
mp 4769 4770 4789
intro 4790
dne 4791
intro 4792
intro 4793
gen 4794
gen 4795
mp 4764 4765 4796
intro 4797
intro 4798
mp 4752 4753 4799
mp 767 1787 1787
= 169 281
imp 4802 89
all 4803
imp 4804 89
imp 1210 1019
imp 4805 4806
all 4807
all 4808
imp 4809 89
all 4810
imp 4811 89
imp 3421 89
all 4813
imp 1178 89
all 4815
imp 4816 89
= 312 250
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 248 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
all 4827
spec 822 219 1787
spec 4828 127 4829
spec 4817 5 4830
imp 3485 4471
imp 1254 4832
all 4833
all 4834
imp 4835 89
all 4836
imp 4837 89
* 320 219
s 4839
= 169 4840
imp 4841 89
all 4842
imp 4843 89
* 1 4840
+ 4845 17
= 5 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 4844 4851
imp 4852 89
imp 4595 4471
imp 1163 4854
all 4855
all 4856
imp 4857 89
imp 4853 4858
imp 4859 89
imp 4860 89
all 4861
= 719 219
imp 4863 89
all 4864
imp 4865 89
= 59 360
imp 4867 89
all 4868
imp 4869 89
imp 4265 4870
imp 732 4871
all 4872
* 281 360
s 4874
= 169 4875
imp 4876 89
all 4877
imp 4878 89
* 1 4875
+ 4880 17
= 5 4881
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 4879 4886
imp 4887 89
= 360 1203
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 1201 4893
imp 4894 89
= 112 1203
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 1201 4900
imp 4901 89
imp 4895 4902
imp 2120 4903
all 4904
all 4905
imp 4906 89
imp 4888 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4265 4912
imp 4873 4913
imp 4866 4914
= 719 360
imp 4916 89
all 4917
imp 4918 89
= 59 322
imp 4920 89
all 4921
imp 4922 89
imp 767 4923
imp 732 4924
all 4925
= 5 4010
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4009 4931
imp 4932 89
= 322 3478
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 3476 4938
imp 4939 89
= 112 3478
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 3476 4945
imp 4946 89
imp 4940 4947
imp 997 4948
all 4949
all 4950
imp 4951 89
imp 4933 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4409 4957
imp 4926 4958
imp 4919 4959
all 4960
= 283 1005
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 1003 4966
imp 4967 89
imp 4968 1019
imp 997 4969
all 4970
all 4971
imp 4972 89
imp 993 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 767 4978
imp 986 4979
imp 979 4980
all 4981
all 4982
spec 1035 5 1787
spec 4983 112 4984
spec 4961 17 4985
spec 4915 1 4986
mp 846 4987 1787
= 8 322
imp 4989 89
all 4990
imp 4991 89
imp 4992 4870
imp 732 4993
spec 4994 1 1787
mp 732 4995 1787
= 128 360
imp 4997 89
all 4998
imp 4999 89
= 25 219
imp 5001 89
all 5002
imp 5003 89
imp 4261 108
imp 5004 5005
spec 125 1 1787
spec 124 112 5007
spec 5006 219 5008
mp 850 5009 1787
mp 5000 5010 1787
mp 4409 4996 5011
intro 5012
intro 5013
gen 5014
mp 857 4988 5015
= 2589 127
imp 5017 89
all 5018
imp 5019 89
imp 4298 108
imp 3625 5021
spec 124 360 5007
spec 5022 112 5023
* 320 322
s 5025
= 7 5026
imp 5027 89
all 5028
imp 5029 89
* 1 5026
+ 5031 5
= 283 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5030 5037
imp 5038 89
= 8 283
imp 5040 89
all 5041
imp 5042 89
imp 5039 5043
= 8 312
imp 5045 89
all 5046
imp 5047 89
imp 1210 5048
all 5049
= 8 238
imp 5051 89
all 5052
imp 5053 89
imp 3998 5054
all 5055
all 5056
spec 1040 360 1787
spec 5057 219 5058
spec 5050 17 5059
spec 5044 1 5060
mp 3421 5061 1787
mp 4992 5024 5062
mp 5020 5063 1787
mp 850 5016 5064
imp 3508 4902
imp 2948 5066
all 5067
all 5068
imp 5069 89
all 5070
imp 5071 89
spec 5070 1 1787
= 5 219
imp 5074 89
= 359 322
imp 5076 89
all 5077
imp 5078 89
= 360 4136
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 4135 5084
imp 5085 89
= 127 4136
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 4135 5091
imp 5092 89
imp 5086 5093
imp 5079 5094
= 219 3478
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
imp 3476 5100
imp 5101 89
imp 4940 5102
imp 354 5103
all 5104
spec 5105 5 1787
spec 5095 1 5106
mp 1163 5107 1787
* 358 238
s 5109
= 7 5110
imp 5111 89
all 5112
imp 5113 89
* 1 5110
+ 5115 5
= 470 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 5114 5121
imp 5122 89
imp 5123 5086
imp 5079 5124
imp 3532 4940
imp 354 5126
all 5127
spec 5128 5 1787
spec 5125 1 5129
mp 1163 5130 1787
mp 3485 5131 1787
mp 4595 5108 5132
intro 5133
= 25 360
imp 5135 89
all 5136
imp 5137 89
spec 3629 219 3630
spec 3636 219 3637
mp 1254 5140 1787
mp 5138 5139 5141
mp 5075 5142 1787
mp 1163 5134 5143
mp 4471 1787 5144
intro 5145
* 6 283
s 5147
= 169 5148
imp 5149 89
all 5150
imp 5151 89
* 1 5148
+ 5153 17
= 127 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5152 5159
imp 5160 89
subst 3663 5 219 1787 3665
* 361 312
s 5163
= 7 5164
imp 5165 89
all 5166
imp 5167 89
* 1 5164
+ 5169 5
= 238 5170
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 5168 5175
imp 5176 89
* 323 283
s 5178
= 7 5179
imp 5180 89
all 5181
imp 5182 89
* 1 5179
+ 5184 5
= 127 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5183 5190
imp 5191 89
= 321 5164
imp 5193 89
all 5194
imp 5195 89
+ 5169 127
= 238 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
imp 5196 5202
imp 5203 89
* 323 238
s 5205
= 282 5206
imp 5207 89
all 5208
imp 5209 89
* 1 5206
+ 5211 219
= 470 5212
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
imp 5210 5217
imp 5218 89
= 7 5206
imp 5220 89
all 5221
imp 5222 89
+ 5211 5
= 470 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5223 5229
imp 5230 89
= 127 1
imp 5231 5232
imp 5219 5233
* 284 470
s 5235
= 169 5236
imp 5237 89
all 5238
imp 5239 89
* 1 5236
+ 5241 17
= 434 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5240 5247
imp 5248 89
= 7 5236
imp 5250 89
all 5251
imp 5252 89
+ 5241 5
= 434 5254
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 5253 5259
imp 5260 89
imp 5261 104
imp 5249 5262
all 5263
* 358 434
s 5265
= 169 5266
imp 5267 89
all 5268
imp 5269 89
* 1 5266
+ 5271 17
= 1367 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5270 5277
imp 5278 89
= 7 5266
imp 5280 89
all 5281
imp 5282 89
+ 5271 5
= 1367 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5283 5289
imp 5290 89
imp 5291 104
imp 5279 5292
all 5293
all 5294
= 1396 948
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 946 5300
imp 5301 89
= 1396 1098
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 1097 5307
imp 5308 89
imp 5309 104
imp 5302 5310
all 5311
all 5312
all 5313
spec 1111 312 1787
spec 5314 283 5315
spec 5295 219 5316
spec 5264 112 5317
spec 5234 1 5318
mp 5204 5319 1787
mp 5177 5320 1787
subst 5192 112 1 5321 1787
intro 5322
* 6 238
s 5324
= 169 5325
imp 5326 89
all 5327
imp 5328 89
* 1 5325
+ 5330 17
= 470 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5329 5336
imp 5337 89
= 1 360
refl 219
law 5340
subst 5339 219 5 5162 5341
subst 5338 5 219 5342 1787
mp 5177 5323 5343
subst 5161 219 5 5162 5344
mp 4471 1787 5345
intro 5346
mp 5075 5146 5347
intro 5348
dne 5349
intro 5350
intro 5351
gen 5352
gen 5353
mp 4835 5073 5354
intro 5355
intro 5356
mp 4857 1787 1787
intro 5358
intro 5359
mp 4859 1787 5360
intro 5361
dne 5362
mp 4857 5357 5363
intro 5364
mp 4853 1787 1787
intro 5366
intro 5367
mp 4859 1787 5368
intro 5369
dne 5370
mp 4853 5365 5371
intro 5372
mp 4860 5373 1787
mp 5072 1787 5374
intro 5375
gen 5376
mp 4862 5065 5377
intro 5378
dne 5379
mp 4838 1787 5380
intro 5381
gen 5382
mp 4814 4831 5383
intro 5384
dne 5385
mp 4812 1787 5386
intro 5387
gen 5388
mp 4721 4801 5389
intro 5390
dne 5391
intro 5392
= 25 168
imp 5394 89
all 5395
imp 5396 89
imp 186 108
imp 5397 5398
spec 124 193 5007
spec 5399 17 5400
spec 102 1 1787
mp 102 5401 5402
mp 909 5403 1787
mp 767 5393 5404
intro 5405
intro 5406
gen 5407
mp 4745 4800 5408
mp 4724 4732 5409
intro 5410
intro 5411
intro 5412
gen 5413
gen 5414
gen 5415
gen 5416
mp 1145 4711 5417
intro 5418
+ 956 5
= 5420 219
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 1097 5425
imp 5426 89
+ 956 17
= 5428 219
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 946 5433
imp 5434 89
= 359 4840
imp 5436 89
all 5437
imp 5438 89
* 4840 1
+ 5440 112
= 5441 360
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 5439 5446
imp 5447 89
= 7 4840
imp 5449 89
all 5450
imp 5451 89
+ 5440 5
= 5453 360
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5452 5458
imp 5459 89
imp 5460 3626
imp 5448 5461
* 4875 1
+ 5463 17
= 5464 322
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 4879 5469
imp 5470 89
= 7 4875
imp 5472 89
all 5473
imp 5474 89
+ 5463 5
= 5476 322
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5475 5481
imp 5482 89
imp 5483 104
imp 5471 5484
all 5485
= 1068 283
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 1067 5491
imp 5492 89
= 791 283
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
imp 789 5498
imp 5499 89
imp 5500 104
imp 5493 5501
all 5502
all 5503
spec 1087 127 1787
spec 5504 243 5505
spec 5486 5 5506
spec 5462 1 5507
+ 4845 5
= 360 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5452 5514
imp 5515 89
imp 5516 5460
* 999 1
+ 5518 5
= 5519 322
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 1003 5524
imp 5525 89
imp 1012 5526
all 5527
= 283 250
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 248 5533
imp 5534 89
= 805 283
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 248 5540
imp 5541 89
imp 5535 5542
all 5543
all 5544
spec 1092 127 1787
spec 5545 112 5546
spec 5528 17 5547
spec 5517 5 5548
mp 955 5549 1787
mp 5435 5508 5550
spec 5517 1 5548
mp 1105 5552 1787
mp 5427 5551 5553
intro 5554
intro 5555
gen 5556
gen 5557
gen 5558
gen 5559
gen 5560
mp 1112 5419 5561
intro 5562
mp 248 1787 1787
intro 5564
intro 5565
mp 256 1787 5566
intro 5567
dne 5568
mp 248 1787 5569
mp 254 1787 1787
intro 5571
intro 5572
mp 256 1787 5573
intro 5574
dne 5575
spec 5430 1 1787
* 914 5
+ 5578 17
= 5579 1
= 1 219
refl 127
law 5582
subst 5581 127 250 1787 5583
= 5579 42
= 956 947
spec 66 244 1787
spec 5586 1 5587
refl 805
law 5589
subst 5585 804 249 5588 5590
subst 5580 250 127 5584 5591
mp 806 5577 5592
intro 5593
mp 5432 1787 5594
intro 5595
gen 5596
mp 253 5576 5597
intro 5598
dne 5599
mp 809 5570 5600
intro 5601
intro 5602
gen 5603
gen 5604
gen 5605
gen 5606
mp 1093 5563 5607
intro 5608
imp 1054 89
all 5610
= 112 17
+ 1049 17
= 1050 5613
+ 1 127
= 5615 4525
= 127 112
imp 5616 5617
+ 1 219
= 5619 13
= 219 5
imp 5620 5621
all 5622
spec 46 112 1787
spec 5623 17 5624
spec 5618 1049 5625
* 281 17
+ 5627 127
= 5628 1
= 360 1
* 281 1
+ 5631 112
+ 5627 112
= 5632 5633
= 1 5
imp 767 3626
imp 121 5636
spec 214 5 1787
spec 5637 1 5638
= 359 281
imp 5640 89
all 5641
imp 5642 89
= 321 361
imp 5644 89
all 5645
imp 5646 89
+ 2124 112
= 5648 360
+ 5631 127
= 5650 360
imp 5651 204
imp 5649 5652
imp 5647 5653
= 282 323
imp 5655 89
all 5656
imp 5657 89
+ 362 127
= 5659 322
* 361 1
+ 5661 219
= 5662 322
imp 5663 204
imp 5660 5664
imp 5658 5665
all 5666
= 2363 284
imp 5668 89
all 5669
imp 5670 89
+ 324 219
= 5672 283
* 323 1
+ 5674 17
= 5675 283
imp 5676 204
imp 5673 5677
imp 5671 5678
all 5679
all 5680
= 321 478
imp 5682 89
all 5683
imp 5684 89
+ 285 112
= 5686 312
* 284 1
+ 5688 17
= 5689 312
imp 5690 204
imp 5687 5691
imp 5685 5692
all 5693
all 5694
all 5695
= 1050 238
= 1053 238
imp 5698 204
imp 5697 5699
imp 1048 5700
all 5701
all 5702
all 5703
all 5704
spec 1062 219 1787
spec 5705 127 5706
spec 5696 17 5707
spec 5681 112 5708
spec 5667 1 5709
spec 5654 5 5710
mp 5643 5711 1787
mp 1054 5712 1787
mp 1051 5713 1787
mp 108 5639 5714
= 282 361
imp 5716 89
all 5717
imp 5718 89
= 5628 360
= 5632 360
imp 5721 767
imp 5720 5722
imp 5719 5723
= 2363 323
imp 5725 89
all 5726
imp 5727 89
+ 362 219
= 5729 322
+ 5661 127
= 5731 322
imp 5732 204
imp 5730 5733
imp 5728 5734
all 5735
= 1345 284
imp 5737 89
all 5738
imp 5739 89
+ 324 360
= 5741 283
imp 5742 5677
imp 5740 5743
all 5744
all 5745
spec 5696 112 5707
spec 5746 17 5747
spec 5736 5 5748
spec 5724 1 5749
mp 1048 5750 1787
mp 1051 5751 1787
mp 1054 5752 1787
mp 204 5715 5753
subst 3663 5 1 5754 3665
refl 1
law 5756
subst 5635 1 5 5755 5757
refl 5613
law 5759
subst 5634 5 1 5758 5760
= 1 5648
refl 1053
law 5763
subst 5762 1053 219 1787 5764
subst 5630 1053 5613 5761 5765
subst 5629 219 5613 5766 1787
mp 5614 5626 5767
mp 5612 1787 5768
intro 5769
gen 5770
mp 5611 1787 5771
intro 5772
dne 5773
mp 37 1787 5774
intro 5775
gen 5776
mp 1071 1787 5777
intro 5778
dne 5779
intro 5780
mp 1079 1787 1787
intro 5782
intro 5783
mp 1081 1787 5784
intro 5785
dne 5786
mp 1079 5781 5787
intro 5788
mp 789 1787 1787
intro 5790
intro 5791
mp 1081 1787 5792
intro 5793
dne 5794
mp 789 5789 5795
intro 5796
mp 1082 5797 1787
intro 5798
mp 1072 1787 1787
intro 5800
intro 5801
mp 1074 1787 5802
intro 5803
dne 5804
mp 1072 5799 5805
intro 5806
mp 1067 1787 1787
intro 5808
intro 5809
mp 1074 1787 5810
intro 5811
dne 5812
mp 1067 5807 5813
intro 5814
mp 1075 5815 1787
intro 5816
intro 5817
gen 5818
gen 5819
gen 5820
gen 5821
mp 1088 5609 5822
intro 5823
s 5628
+ 5825 1
= 5826 5628
imp 5827 89
all 5828
imp 5829 89
spec 181 1050 1787
+ 5648 1
= 5832 5628
imp 5833 89
all 5834
imp 5835 89
= 5826 5648
imp 5837 89
all 5838
imp 5839 89
* 361 112
+ 5841 219
s 5842
+ 5843 1
* 361 17
+ 5845 127
= 5844 5846
imp 5847 89
all 5848
imp 5849 89
+ 5846 1
= 5851 5
imp 5852 89
all 5853
imp 5854 89
= 5844 5
imp 5856 89
all 5857
imp 5858 89
imp 5855 5859
imp 5850 5860
* 323 127
+ 5862 360
s 5863
+ 5864 1
= 5865 17
imp 5866 89
all 5867
imp 5868 89
= 5865 5
imp 5870 89
all 5871
imp 5872 89
imp 108 5873
imp 5869 5874
all 5875
s 1050
spec 125 5877 1787
spec 5876 1053 5878
spec 5861 1050 5879
+ 5627 281
+ 5881 1
= 5882 5648
imp 5883 89
all 5884
imp 5885 89
= 5826 5881
imp 5887 89
all 5888
imp 5889 89
+ 5841 361
= 5844 5891
imp 5892 89
all 5893
imp 5894 89
+ 5891 1
= 5896 5
imp 5897 89
all 5898
imp 5899 89
imp 5900 5859
imp 5895 5901
+ 1049 320
spec 5876 5903 5878
spec 5902 1053 5904
+ 5627 320
+ 5906 1
= 5907 5881
imp 5908 89
all 5909
imp 5910 89
= 5826 5906
imp 5912 89
all 5913
imp 5914 89
+ 5841 281
= 5844 5916
imp 5917 89
all 5918
imp 5919 89
+ 5916 1
= 5921 5
imp 5922 89
all 5923
imp 5924 89
imp 5925 5859
imp 5920 5926
+ 1049 358
spec 5876 5928 5878
spec 5927 5903 5929
= 5877 5928
= 5825 1
imp 5932 5859
spec 110 5877 1787
spec 5933 5928 5934
= 1 5906
addS 1049 112
law 5937
refl 5928
law 5939
subst 5936 5928 5877 5938 5940
mp 5931 5935 5941
mp 5915 5930 5942
+ 5627 1
= 5944 5627
imp 5945 89
all 5946
imp 5947 89
+ 5841 1
= 5949 5841
imp 5950 89
all 5951
imp 5952 89
= 282 5
imp 5954 89
all 5955
imp 5956 89
+ 5841 5
= 5921 5958
imp 5959 89
all 5960
imp 5961 89
imp 5957 5962
imp 5953 5963
+ 5862 1
= 5965 5862
imp 5966 89
all 5967
imp 5968 89
+ 5862 17
+ 5970 1
+ 5862 5
= 5971 5972
imp 5973 89
all 5974
imp 5975 89
imp 108 5976
imp 5969 5977
all 5978
+ 3810 1
= 5980 112
imp 5981 89
all 5982
imp 5983 89
+ 3810 17
+ 5985 1
= 5986 135
imp 5987 89
all 5988
imp 5989 89
imp 108 5990
imp 5984 5991
all 5992
all 5993
spec 144 1049 1787
spec 5994 1049 5995
spec 5979 358 5996
spec 5964 320 5997
spec 92 1049 1787
mp 5948 5998 5999
mp 1048 6000 1787
mp 5911 5943 6001
mp 5890 5905 6002
+ 2124 1
= 6004 5648
imp 6005 89
all 6006
imp 6007 89
= 5882 2124
imp 6009 89
all 6010
imp 6011 89
= 5896 5845
imp 6013 89
all 6014
imp 6015 89
+ 5845 1
= 6017 5
imp 6018 89
all 6019
imp 6020 89
imp 6021 5900
imp 6016 6022
+ 5862 323
+ 6024 1
= 6025 17
imp 6026 89
all 6027
imp 6028 89
= 6025 5
imp 6030 89
all 6031
imp 6032 89
imp 108 6033
imp 6029 6034
all 6035
spec 125 5903 1787
spec 6036 1052 6037
spec 6023 1053 6038
* 281 168
+ 6040 1
= 6041 2124
imp 6042 89
all 6043
imp 6044 89
= 5882 6040
imp 6046 89
all 6047
imp 6048 89
* 361 358
= 5896 6050
imp 6051 89
all 6052
imp 6053 89
+ 6050 1
= 6055 5
imp 6056 89
all 6057
imp 6058 89
imp 6059 5900
imp 6054 6060
* 320 6
spec 6036 6062 6037
spec 6061 1052 6063
= 5903 6062
= 5881 1
imp 6066 5900
spec 110 5903 1787
spec 6067 6062 6068
= 1 6040
mulS 320 5
law 6071
refl 6062
law 6073
subst 6070 6062 5903 6072 6074
mp 6065 6069 6075
mp 6049 6064 6076
= 282 281
imp 6078 89
all 6079
imp 6080 89
= 2363 361
imp 6082 89
all 6083
imp 6084 89
= 6055 362
imp 6086 89
all 6087
imp 6088 89
imp 3393 6089
imp 6085 6090
= 1345 323
imp 6092 89
all 6093
imp 6094 89
* 323 17
+ 6096 1
= 6097 324
imp 6098 89
all 6099
imp 6100 89
imp 108 6101
imp 6095 6102
all 6103
= 2471 112
imp 6105 89
all 6106
imp 6107 89
* 284 17
+ 6109 1
= 6110 148
imp 6111 89
all 6112
imp 6113 89
imp 108 6114
imp 6108 6115
all 6116
all 6117
spec 157 320 1787
spec 6118 320 6119
spec 6104 6 6120
spec 6091 1 6121
spec 92 320 1787
mp 6081 6122 6123
mp 186 6124 1787
mp 6045 6077 6125
mp 6012 6039 6126
= 1053 1053
spec 6006 17 1787
mp 6128 6129 5764
intro 6130
mp 6008 6127 6131
mp 5886 6003 6132
mp 5840 5880 6133
= 1053 1050
= 5648 1
imp 6136 5855
spec 110 1053 1787
spec 6137 1050 6138
= 1 5628
refl 1050
law 6141
subst 6140 1050 219 1787 6142
subst 6136 219 1050 6143 1787
mp 6135 6139 6144
mp 5836 6134 6145
mp 5830 5831 6146
intro 6147
imp 204 89
spec 1043 1 1787
spec 1042 5 6150
mp 6149 6151 1787
mp 186 6148 6152
intro 6153
dne 6154
intro 6155
intro 6156
intro 6157
gen 6158
gen 6159
gen 6160
gen 6161
gen 6162
gen 6163
mp 1063 5824 6164
intro 6165
imp 5635 89
spec 210 1 1787
spec 209 5 6168
imp 775 767
spec 206 5 1787
spec 6170 1 6171
mp 200 6172 1787
mp 204 6169 6173
imp 3626 121
spec 110 5 1787
spec 6175 1 6176
subst 5635 1 5 1787 5757
mp 104 6177 6178
mp 108 1787 6179
intro 6180
mp 6167 6174 6181
intro 6182
gen 6183
gen 6184
mp 1044 6166 6185
intro 6186
+ 5 249
= 6188 127
spec 5002 249 1787
* 5 914
+ 17 6191
= 6192 1
= 25 42
spec 15 5 1787
spec 6194 249 6195
subst 6193 250 127 5584 6196
mp 6189 6190 6197
intro 6198
mp 5004 1787 6199
intro 6200
gen 6201
mp 253 5576 6202
intro 6203
dne 6204
intro 6205
gen 6206
gen 6207
gen 6208
gen 6209
mp 1041 6187 6210
intro 6211
= 7 127
imp 6213 89
all 6214
imp 6215 89
* 6 219
s 6217
* 6218 1
* 4840 17
s 6220
= 6219 6221
imp 6222 89
all 6223
imp 6224 89
imp 6216 6225
all 6226
imp 6227 89
all 6228
imp 204 854
imp 732 6230
all 6231
* 6 360
s 6233
* 6234 1
* 3408 17
s 6236
= 6235 6237
imp 6238 89
all 6239
imp 6240 89
imp 909 6241
all 6242
imp 6243 89
all 6244
imp 6245 89
imp 6232 6246
imp 846 6247
spec 928 17 1787
spec 6248 5 6249
mp 979 6250 1787
mp 986 6251 1787
+ 4845 112
= 5 6253
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 5439 6258
imp 6259 89
imp 1178 4471
imp 1163 6261
all 6262
all 6263
imp 6264 89
imp 6260 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
s 5578
* 913 219
+ 6272 17
* 6271 6273
+ 219 6274
= 6275 948
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 946 6280
imp 6281 89
* 4875 112
s 6283
* 4874 322
+ 6285 127
* 6284 6286
+ 322 6287
= 6288 1005
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 1003 6293
imp 6294 89
imp 1012 6295
imp 997 6296
all 6297
all 6298
imp 6299 89
imp 6282 6300
imp 6301 89
s 804
* 243 127
+ 6304 5
* 6303 6305
+ 127 6306
spec 6268 6307 1787
= 25 913
imp 6309 89
all 6310
imp 6311 89
imp 121 3635
spec 175 5 1787
spec 6313 243 6314
= 128 913
imp 6316 89
all 6317
imp 6318 89
= 25 127
imp 6320 89
all 6321
imp 6322 89
= 113 219
imp 6324 89
all 6325
imp 6326 89
imp 4261 121
imp 6327 6328
= 128 17
imp 6330 89
all 6331
imp 6332 89
imp 108 1116
imp 6333 6334
all 6335
spec 125 5 1787
spec 6336 112 6337
spec 6329 243 6338
mp 6323 6339 1787
+ 3290 1
= 6341 913
imp 6342 89
all 6343
imp 6344 89
= 128 3290
imp 6346 89
all 6347
imp 6348 89
* 51 219
= 4257 6350
imp 6351 89
all 6352
imp 6353 89
+ 6350 1
= 6355 5
imp 6356 89
all 6357
imp 6358 89
imp 6359 4261
imp 6354 6360
= 1352 17
imp 6362 89
all 6363
imp 6364 89
imp 108 4272
imp 6365 6366
all 6367
spec 125 112 1787
spec 6368 3267 6369
spec 6361 243 6370
= 112 3267
imp 5232 4261
spec 110 112 1787
spec 6373 3267 6374
= 1 3290
spec 56 112 1787
refl 3267
law 6378
subst 6376 3267 112 6377 6379
mp 6372 6375 6380
mp 6349 6371 6381
= 128 127
imp 6383 89
all 6384
imp 6385 89
= 719 320
imp 6387 89
all 6388
imp 6389 89
= 6355 1049
imp 6391 89
all 6392
imp 6393 89
imp 4261 6394
imp 6390 6395
= 719 281
imp 6397 89
all 6398
imp 6399 89
+ 3305 1
= 6401 2124
imp 6402 89
all 6403
imp 6404 89
imp 108 6405
imp 6400 6406
all 6407
= 6401 148
imp 6409 89
all 6410
imp 6411 89
imp 108 6412
imp 979 6413
all 6414
all 6415
spec 157 51 1787
spec 6416 168 6417
spec 6408 112 6418
spec 6396 112 6419
spec 723 17 1787
mp 2043 6420 6421
spec 92 112 1787
mp 6386 6422 6423
mp 6345 6382 6424
mp 6319 6340 6425
mp 6312 6315 6426
mp 946 1787 6427
* 1 6305
+ 6429 127
* 6430 244
+ 6431 5
= 6307 6432
spec 6277 6430 1787
s 956
* 6435 6273
+ 219 6436
* 1 6273
+ 6438 219
* 6439 914
+ 6440 17
= 6437 6441
s 5440
* 4839 360
+ 6444 5
* 6443 6445
+ 360 6446
* 1 6445
+ 6448 360
* 6449 4840
+ 6450 5
= 6447 6451
all 6452
s 5463
* 4874 17
+ 6455 5
* 6454 6456
+ 17 6457
* 1 6456
+ 6459 17
* 6460 4875
+ 6461 5
= 6458 6462
all 6463
all 6464
spec 941 243 1787
spec 6465 127 6466
spec 6453 5 6467
spec 6442 1 6468
mp 6433 6434 6469
intro 6470
mp 6279 6428 6471
intro 6472
mp 6282 1787 6473
= 5518 6287
imp 6475 89
all 6476
imp 6477 89
* 3973 1
= 6479 5
imp 6480 89
all 6481
imp 6482 89
+ 283 5
= 6484 4010
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 4009 6489
imp 6490 89
imp 6483 6491
imp 4017 6492
+ 6444 112
* 6221 6494
= 169 4019
imp 6496 89
all 6497
imp 6498 89
+ 4024 17
= 312 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 6499 6505
imp 6506 89
* 4019 1
= 6508 5
imp 6509 89
all 6510
imp 6511 89
+ 312 5
= 6513 6500
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 6499 6518
imp 6519 89
imp 6512 6520
imp 6507 6521
all 6522
= 169 4603
imp 6524 89
all 6525
imp 6526 89
+ 4608 17
= 238 6528
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 6527 6533
imp 6534 89
* 4603 1
= 6536 5
imp 6537 89
all 6538
imp 6539 89
+ 238 5
= 6541 6528
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6527 6546
imp 6547 89
imp 6540 6548
imp 6535 6549
all 6550
all 6551
= 470 948
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 946 6557
imp 6558 89
+ 470 5
= 6560 948
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 946 6565
imp 6566 89
imp 960 6567
imp 6559 6568
all 6569
all 6570
all 6571
spec 974 360 1787
spec 6572 219 6573
spec 6552 5 6574
spec 6523 1 6575
spec 6493 6495 6576
mp 1012 6577 1787
= 5518 6284
imp 6579 89
all 6580
imp 6581 89
* 361 322
s 6583
* 6584 127
s 6585
= 6479 6586
imp 6587 89
all 6588
imp 6589 89
* 6586 5
= 6479 6591
imp 6592 89
all 6593
imp 6594 89
imp 6590 6595
= 6508 17
imp 6597 89
all 6598
imp 6599 89
= 6508 69
imp 6601 89
all 6602
imp 6603 89
imp 6600 6604
all 6605
spec 752 6218 1787
spec 6606 6221 6607
spec 6596 6494 6608
= 7 360
imp 6610 89
all 6611
imp 6612 89
* 6 322
s 6614
* 6615 1
= 6616 6586
imp 6617 89
all 6618
imp 6619 89
imp 6613 6620
spec 6621 5 1787
mp 997 6622 1787
mp 6582 6609 6623
mp 6478 6578 6624
intro 6625
intro 6626
gen 6627
gen 6628
mp 6299 6474 6629
intro 6630
mp 6302 6308 6631
intro 6632
mp 6270 1787 6633
intro 6634
gen 6635
mp 6229 6252 6636
intro 6637
dne 6638
intro 6639
intro 6640
intro 6641
gen 6642
gen 6643
gen 6644
gen 6645
mp 1036 6212 6646
intro 6647
mp 946 1787 1787
intro 6649
intro 6650
mp 954 1787 6651
intro 6652
dne 6653
mp 946 1787 6654
mp 952 1787 1787
intro 6656
intro 6657
mp 954 1787 6658
intro 6659
dne 6660
+ 360 17
= 6662 6253
imp 6663 89
all 6664
imp 6665 89
= 5440 17
imp 6667 89
all 6668
+ 322 112
+ 4880 127
= 6670 6671
imp 6672 89
all 6673
imp 6674 89
* 8 4840
+ 6676 112
= 6662 6677
spec 6673 8 1787
* 18 4875
+ 6680 127
= 4525 6681
* 5 4840
+ 6683 112
= 1 322
refl 360
law 6686
subst 6685 360 6684 1787 6687
* 17 4875
+ 6689 127
+ 6690 1
= 6691 6681
= 1 112
* 4875 5
= 1 6694
refl 5440
law 6696
subst 6695 5440 17 1787 6697
refl 17
law 6699
subst 6693 17 5440 6698 6700
+ 6690 6694
= 6702 1
* 127 219
* 1 6704
* 1 219
* 5 6704
* 5 219
+ 6708 112
+ 6707 6709
+ 5 6710
+ 6706 6711
+ 6705 6712
+ 1 6713
= 1 6681
= 6681 1
+ 6707 6708
+ 5 6717
+ 6706 6718
+ 6705 6719
+ 1 6720
+ 6721 112
* 219 360
* 5 6723
* 5 360
* 17 6723
* 17 360
+ 6726 6727
+ 17 6728
+ 6725 6729
+ 6724 6730
+ 5 6731
+ 6732 127
= 6733 1
+ 6720 112
+ 1 6735
+ 6731 127
+ 5 6737
= 6738 8
= 6737 1
+ 6719 112
+ 6705 6741
+ 6730 127
+ 6724 6743
+ 6724 1
= 6744 6745
= 6743 1
+ 6718 112
+ 6706 6748
+ 6729 127
+ 6725 6750
+ 6725 1
= 6751 6752
= 6750 1
+ 6717 112
+ 5 6755
+ 6728 127
+ 17 6757
= 6758 25
+ 6728 1
+ 6727 1
+ 6726 6761
= 6760 6762
* 360 322
* 112 6764
+ 6765 5
+ 6766 1
+ 6765 8
= 6767 6768
all 6769
spec 23 6707 1787
spec 6770 6708 6771
spec 6763 112 6772
refl 6756
law 6774
subst 6759 6755 6710 6773 6775
+ 6729 1
+ 17 6760
= 6777 6778
+ 112 8
= 159 6780
all 6781
spec 23 5 1787
spec 6782 6717 6783
spec 6779 112 6784
subst 6754 6756 6711 6776 6785
refl 6749
law 6787
subst 6753 6748 6711 6786 6788
+ 6730 1
+ 6725 6777
= 6790 6791
* 17 322
+ 6793 5
+ 6794 1
+ 6793 8
= 6795 6796
all 6797
spec 23 6706 1787
spec 6798 6718 6799
spec 6792 112 6800
subst 6747 6749 6712 6789 6801
refl 6742
law 6803
subst 6746 6741 6712 6802 6804
+ 6731 1
+ 6724 6790
= 6806 6807
* 17 6764
+ 6809 5
+ 6810 1
+ 6809 8
= 6811 6812
all 6813
spec 23 6705 1787
spec 6814 6719 6815
spec 6808 112 6816
subst 6740 6742 6713 6805 6817
refl 6736
law 6819
subst 6739 6735 6713 6818 6820
+ 6732 1
+ 5 6806
= 6822 6823
spec 23 1 1787
spec 22 6720 6825
spec 6824 112 6826
subst 6734 6736 6714 6821 6827
= 6681 5615
= 6680 1
+ 6704 219
+ 51 6831
* 13 6832
+ 5 17
+ 6723 360
+ 51 6835
* 6834 6836
= 6837 1
+ 6705 6706
+ 1 6839
+ 6840 6718
+ 6724 6725
+ 5 6842
+ 6843 6729
= 6844 1
+ 6839 6718
+ 1 6846
+ 6842 6729
+ 5 6848
= 6849 8
+ 6842 1
+ 6724 6752
= 6851 6852
spec 6814 6706 6815
spec 6853 6718 6854
refl 6847
law 6856
subst 6850 6846 6720 6855 6857
+ 6843 1
+ 5 6851
= 6859 6860
spec 22 6839 6825
spec 6861 6718 6862
subst 6845 6847 6721 6858 6863
* 1 6832
* 5 6832
+ 6865 6866
* 5 6836
* 17 6836
+ 6868 6869
= 6870 1
+ 6840 6866
+ 6843 6869
= 6873 6859
= 6869 1
* 5 51
* 5 6831
+ 6876 6877
* 17 51
* 17 6835
+ 6879 6880
= 6881 1
+ 5 6877
+ 17 6880
= 6884 25
+ 6723 1
* 17 6886
+ 6726 70
= 6887 6888
* 112 8
+ 148 741
= 6890 6891
all 6892
spec 74 5 1787
spec 6893 6704 6894
spec 6889 219 6895
refl 6883
law 6897
subst 6885 6877 6717 6896 6898
+ 1 6880
= 6881 6900
spec 53 5 1787
refl 6878
law 6903
subst 6901 6876 5 6902 6904
subst 6882 6883 6718 6899 6905
* 17 719
+ 6879 70
= 6907 6908
spec 6893 51 6894
spec 6909 6831 6910
subst 6875 6878 6718 6906 6911
refl 6872
law 6913
subst 6874 6866 6718 6912 6914
+ 1 6869
= 6870 6916
= 6868 1
* 1 6831
+ 52 6919
* 5 6835
+ 6876 6921
= 6922 1
+ 1 6919
+ 5 6921
= 6925 8
* 5 6886
+ 6724 59
= 6927 6928
spec 74 1 1787
spec 73 6704 6930
spec 6929 219 6931
refl 6924
law 6933
subst 6926 6919 6839 6932 6934
+ 1 6921
= 6922 6936
refl 6920
law 6938
subst 6937 52 1 2563 6939
subst 6923 6924 6840 6935 6940
* 5 719
+ 6876 59
= 6942 6943
spec 73 51 6930
spec 6944 6831 6945
subst 6918 6920 6840 6941 6946
refl 6867
law 6948
subst 6917 6865 6840 6947 6949
subst 6871 6872 6841 6915 6950
* 6834 1
+ 59 70
= 6952 6953
spec 80 1 1787
spec 79 5 6955
spec 6954 6832 6956
subst 6838 6867 6841 6951 6957
subst 6838 6841 6721 6864 6958
* 13 4840
* 6834 4875
= 6961 6952
= 4875 1
+ 6831 51
+ 6835 51
= 6965 1
+ 51 219
+ 6704 6967
+ 6723 719
+ 51 6886
= 6969 6970
+ 6764 8
+ 6764 1
+ 5 6973
= 6972 6974
all 6975
spec 34 6704 1787
spec 6976 51 6977
spec 6971 219 6978
+ 219 51
+ 6704 6980
+ 360 51
+ 6723 6982
= 6983 6886
+ 1 360
= 1352 6985
spec 15 219 1787
spec 6986 51 6987
refl 6981
law 6989
subst 6984 6980 6967 6988 6990
+ 6835 1
+ 6723 1352
= 6992 6993
+ 6764 5
+ 6995 1
= 6996 6972
all 6997
spec 23 6704 1787
spec 6998 219 6999
spec 6994 51 7000
subst 6966 6981 6968 6991 7001
subst 6966 6968 6832 6979 7002
s 6831
= 1 6965
+ 6831 0
s 7006
+ 6835 0
s 7008
= 7009 193
add0 6831
law 7011
refl 7007
law 7013
subst 7010 7006 6831 7012 7014
addS 6831 0
law 7016
subst 6966 7007 7004 7015 7017
refl 6964
law 7019
subst 7005 6964 7004 7018 7020
= 4875 193
= 4874 1
* 1939 219
* 6967 360
= 7025 1
+ 219 6704
spec 6986 6704 6987
+ 6350 6704
* 51 360
+ 7030 6723
+ 1 6723
= 7031 7032
spec 56 219 1787
refl 7029
law 7035
subst 7033 6350 219 7034 7036
* 6967 1
* 219 1
+ 55 7039
= 7038 7040
+ 51 5
* 7042 1
+ 55 59
= 7043 7044
all 7045
spec 80 51 1787
spec 7046 127 7047
spec 7041 219 7048
subst 7026 7029 7027 7037 7049
subst 7026 7027 6831 7028 7050
* 1 360
= 4874 7052
= 281 1
+ 127 51
= 4257 5619
spec 15 127 1787
spec 7056 51 7057
= 1 6980
= 6980 1
+ 127 0
s 7061
+ 219 0
s 7063
= 7064 193
add0 127
law 7066
refl 7062
law 7068
subst 7065 7061 127 7067 7069
addS 127 0
law 7071
subst 7060 7062 320 7070 7072
refl 7055
law 7074
subst 7059 7055 320 7073 7075
subst 7054 7055 1939 7058 7076
refl 4839
law 7078
subst 7053 320 1939 7077 7079
subst 7023 7024 6831 7051 7080
refl 4840
law 7082
subst 7022 4839 6831 7081 7083
subst 6963 7004 6964 7021 7084
subst 6963 6964 6832 7003 7085
refl 6960
law 7087
subst 6962 4840 6832 7086 7088
= 6680 4880
spec 6194 1 6195
refl 6676
law 7092
subst 7090 8 13 7091 7093
subst 6830 6960 6833 7089 7094
subst 6830 6833 6721 6959 7095
refl 6677
law 7097
subst 6829 6676 6721 7096 7098
subst 6716 6722 6714 6828 7099
subst 6715 6677 6714 7100 7098
+ 6711 6840
+ 6727 127
+ 6726 7103
+ 17 7104
+ 7105 6843
= 7106 1
+ 6706 6710
+ 6705 7108
+ 1 7109
+ 5 7110
+ 6725 7104
+ 6724 7112
+ 5 7113
+ 17 7114
= 7115 1
+ 5 7109
+ 1 7117
+ 17 7113
+ 5 7119
= 7120 8
= 7119 1
+ 5 7108
+ 6705 7123
+ 17 7112
+ 6724 7125
= 7126 6745
+ 17 6752
+ 6725 25
= 7128 7129
+ 5 113
= 6780 7131
all 7132
spec 34 5 1787
spec 7133 6706 7134
spec 7130 6710 7135
refl 7124
law 7137
subst 7127 7123 6712 7136 7138
+ 17 6745
+ 6724 25
= 7140 7141
spec 7133 6705 7134
spec 7142 7108 7143
subst 7122 7124 6713 7139 7144
refl 7118
law 7146
subst 7121 7117 6713 7145 7147
spec 7133 1 7134
spec 32 7109 7149
subst 7116 7118 6714 7148 7150
+ 6710 6840
+ 5 7152
+ 7104 6843
+ 17 7154
= 7155 25
= 7154 1
+ 6706 6709
+ 6705 7158
+ 1 7159
+ 6707 7160
+ 6725 7103
+ 6724 7162
+ 5 7163
+ 6726 7164
= 7165 1
+ 6707 7159
+ 1 7167
+ 6726 7163
+ 5 7169
= 7170 8
= 7169 1
+ 6707 7158
+ 6705 7173
+ 6726 7162
+ 6724 7175
= 7176 6745
+ 6726 6752
+ 6726 1
+ 6725 7179
= 7178 7180
+ 6765 1
+ 5 7182
= 6768 7183
all 7184
spec 34 6707 1787
spec 7185 6706 7186
spec 7181 6709 7187
refl 7174
law 7189
subst 7177 7173 7108 7188 7190
+ 6726 6745
+ 6724 7179
= 7192 7193
spec 7185 6705 7186
spec 7194 7158 7195
subst 7172 7174 7109 7191 7196
refl 7168
law 7198
subst 7171 7167 7109 7197 7199
+ 6726 8
+ 5 7179
= 7201 7202
spec 7185 1 7186
spec 7203 7159 7204
subst 7166 7168 7110 7200 7205
+ 6709 6840
+ 6707 7207
+ 7103 6843
+ 6726 7209
= 7210 7179
= 7209 1
+ 6706 112
+ 6705 7213
+ 1 7214
+ 6708 7215
+ 6725 127
+ 6724 7217
+ 5 7218
+ 6727 7219
= 7220 1
+ 6708 7214
+ 1 7222
+ 6727 7218
+ 5 7224
= 7225 8
= 7224 1
+ 6708 7213
+ 6705 7228
+ 6727 7217
+ 6724 7230
= 7231 6745
+ 6727 6752
+ 6725 6761
= 7233 7234
* 112 322
+ 7236 8
+ 7236 1
+ 5 7238
= 7237 7239
all 7240
spec 34 6708 1787
spec 7241 6706 7242
spec 7235 112 7243
refl 7229
law 7245
subst 7232 7228 7158 7244 7246
+ 6727 6745
+ 6724 6761
= 7248 7249
spec 7241 6705 7242
spec 7250 7213 7251
subst 7227 7229 7159 7247 7252
refl 7223
law 7254
subst 7226 7222 7159 7253 7255
+ 6727 8
+ 5 6761
= 7257 7258
spec 7241 1 7242
spec 7259 7214 7260
subst 7221 7223 7160 7256 7261
+ 112 6840
+ 6708 7263
+ 127 6843
+ 6727 7265
= 7266 6761
= 7265 1
+ 112 6839
+ 1 7269
+ 127 6842
+ 5 7271
= 7272 8
= 7271 1
+ 112 6706
+ 6705 7275
+ 127 6725
+ 6724 7277
= 7278 6745
= 128 5615
spec 15 112 1787
spec 7280 6706 7281
refl 7276
law 7283
subst 7279 7275 7213 7282 7284
+ 127 6745
+ 6724 128
= 7286 7287
+ 219 8
+ 5 4257
= 7289 7290
all 7291
spec 34 112 1787
spec 7292 6705 7293
spec 7288 6706 7294
subst 7274 7276 7214 7285 7295
refl 7270
law 7297
subst 7273 7269 7214 7296 7298
+ 127 8
+ 5 128
= 7300 7301
spec 7292 1 7293
spec 7302 6839 7303
subst 7268 7270 7215 7299 7304
refl 7264
law 7306
subst 7267 7263 7215 7305 7307
+ 7103 1
+ 6727 128
= 7309 7310
+ 7236 5
+ 7312 1
= 7313 7237
all 7314
spec 23 6708 1787
spec 7315 112 7316
spec 7311 6840 7317
subst 7212 7264 7216 7308 7318
subst 7212 7216 7160 7262 7319
refl 7208
law 7321
subst 7211 7207 7160 7320 7322
+ 7104 1
+ 6726 7309
= 7324 7325
spec 6770 6709 6771
spec 7326 6840 7327
subst 7157 7208 7161 7323 7328
subst 7157 7161 7110 7206 7329
refl 7153
law 7331
subst 7156 7152 7110 7330 7332
+ 7105 1
+ 17 7324
= 7334 7335
spec 6782 6710 6783
spec 7336 6840 7337
subst 7107 7153 7111 7333 7338
subst 7107 7111 6714 7151 7339
+ 6711 5440
+ 7105 6694
= 7342 7334
= 6694 1
* 6832 1
* 6836 5
= 7346 1
* 6831 1
+ 55 7348
* 6835 5
+ 223 7350
= 7351 1
+ 1 7348
+ 5 7350
= 7354 8
= 7350 1
* 6704 1
+ 7357 7039
* 6723 5
* 360 5
+ 7359 7360
= 7361 1
+ 6705 7039
+ 6724 7360
= 7364 6745
* 360 1
= 7366 7052
spec 66 219 1787
spec 7367 1 7368
refl 7363
law 7370
subst 7365 7039 6706 7369 7371
+ 1 7360
= 7361 7373
= 7359 1
* 127 6706
* 219 6725
= 7377 1
* 1 127
* 7379 219
* 6708 1
* 5 7039
= 7381 7382
spec 86 1 1787
spec 85 127 7384
spec 7383 219 7385
* 127 1
* 7387 219
* 219 5
* 7389 360
= 7390 7052
= 7039 6706
spec 66 127 1787
spec 7392 1 7393
refl 7388
law 7395
subst 7391 7387 7379 7394 7396
= 1 7390
* 7389 1
* 219 59
= 7399 7400
* 7360 1
* 360 59
= 7402 7403
all 7404
spec 86 127 1787
spec 7405 1 7406
spec 7401 219 7407
subst 7398 7388 7376 7408 7396
subst 7378 7388 7380 7397 7409
subst 7378 7380 6705 7386 7410
* 127 7039
* 219 7360
= 7413 7039
refl 7412
law 7415
subst 7414 7039 6706 7369 7416
* 6723 1
* 219 7366
= 7418 7419
spec 7405 219 7406
spec 7420 1 7421
subst 7375 7412 7376 7417 7422
subst 7375 7376 6705 7411 7423
refl 7358
law 7425
subst 7374 7357 6705 7424 7426
subst 7362 7363 6839 7372 7427
* 6835 1
+ 7418 7366
= 7429 7430
* 6995 1
* 6764 1
+ 7433 59
= 7432 7434
all 7435
spec 80 6704 1787
spec 7436 219 7437
spec 7431 1 7438
subst 7356 7358 6839 7428 7439
refl 7353
law 7441
subst 7355 7348 6839 7440 7442
+ 1 7350
= 7351 7444
refl 7349
law 7446
subst 7445 55 1 2565 7447
subst 7352 7353 6840 7443 7448
* 6836 1
+ 55 7429
= 7450 7451
spec 7046 6831 7047
spec 7452 1 7453
subst 7347 7349 6840 7449 7454
= 6694 64
subst 7456 4840 6832 7086 6697
subst 7344 7345 6840 7455 7457
refl 7341
law 7459
subst 7343 5440 6840 7458 7460
+ 1 6694
= 6702 7462
= 6690 1
= 6690 5615
= 6689 1
= 6689 70
refl 6683
law 7468
subst 7467 4840 6832 7086 7469
subst 7466 6866 6718 6912 7470
refl 6684
law 7472
subst 7465 6683 6718 7471 7473
subst 7464 6748 6711 6786 7474
+ 6684 5440
refl 7476
law 7477
subst 7463 6684 6711 7475 7478
subst 6703 7341 7102 7461 7479
subst 6703 7102 6714 7340 7480
subst 6703 6714 6677 7101 7481
subst 6692 5440 17 6701 7482
subst 6682 6684 360 6688 7483
mp 6678 6679 7484
intro 7485
mp 6675 1787 7486
intro 7487
gen 7488
mp 6669 1787 7489
intro 7490
dne 7491
mp 6666 1787 7492
intro 7493
gen 7494
mp 951 6661 7495
intro 7496
dne 7497
mp 965 6655 7498
intro 7499
intro 7500
intro 7501
gen 7502
gen 7503
gen 7504
gen 7505
gen 7506
mp 975 6648 7507
intro 7508
* 127 112
+ 7510 17
* 1146 7511
+ 112 7512
= 7513 1
* 5 112
* 1 7515
* 17 112
* 1 7517
* 112 112
* 17 7519
* 1 7520
+ 17 7517
+ 5 7522
+ 7521 7523
+ 7518 7524
+ 7516 7525
+ 64 7526
* 5 7511
+ 7528 112
* 7529 320
+ 7530 17
= 1 7531
= 7531 1
+ 7521 7522
+ 7518 7534
+ 7516 7535
+ 64 7536
+ 7537 5
* 5 17
* 17 127
* 5 7540
* 112 127
* 5 7542
* 127 127
* 112 7544
* 5 7545
+ 112 7542
+ 7546 7547
+ 7543 7548
+ 7541 7549
+ 7539 7550
+ 7551 17
= 7552 1
+ 7536 5
+ 64 7554
+ 7550 17
+ 7539 7556
+ 7539 1
= 7557 7558
= 7556 1
+ 7535 5
+ 7516 7561
+ 7549 17
+ 7541 7563
+ 7541 1
= 7564 7565
= 7563 1
+ 7534 5
+ 7518 7568
+ 7548 17
+ 7543 7570
+ 7543 1
= 7571 7572
= 7570 1
+ 7522 5
+ 7521 7575
+ 7547 17
+ 7546 7577
+ 7546 1
= 7578 7579
= 7577 1
+ 5 7517
+ 17 7582
+ 112 25
+ 17 113
= 7584 7585
all 7302
spec 34 17 1787
spec 7587 5 7588
spec 7586 7517 7589
+ 7517 5
+ 17 7591
+ 7542 17
+ 112 7593
= 7594 113
+ 7542 1
+ 1 7542
= 7596 7597
spec 15 7517 1787
spec 7598 5 7599
refl 7592
law 7601
subst 7595 7591 7582 7600 7602
+ 7547 1
+ 112 7596
= 7604 7605
+ 4341 1
= 7607 7300
all 7608
spec 23 17 1787
spec 7609 7517 7610
spec 7606 5 7611
subst 7581 7592 7583 7603 7612
subst 7581 7583 7523 7590 7613
refl 7576
law 7615
subst 7580 7575 7523 7614 7616
+ 7548 1
+ 7546 7604
= 7618 7619
* 219 219
* 127 7621
* 17 7622
+ 7623 5
+ 7624 1
+ 7623 8
= 7625 7626
all 7627
spec 23 7521 1787
spec 7628 7522 7629
spec 7620 5 7630
subst 7574 7576 7524 7617 7631
refl 7569
law 7633
subst 7573 7568 7524 7632 7634
+ 7549 1
+ 7543 7618
= 7636 7637
* 17 6704
+ 7639 5
+ 7640 1
+ 7639 8
= 7641 7642
all 7643
spec 23 7518 1787
spec 7644 7534 7645
spec 7638 5 7646
subst 7567 7569 7525 7635 7647
refl 7562
law 7649
subst 7566 7561 7525 7648 7650
+ 7550 1
+ 7541 7636
= 7652 7653
* 112 219
* 17 7655
+ 7656 5
+ 7657 1
+ 7656 8
= 7658 7659
all 7660
spec 23 7516 1787
spec 7661 7535 7662
spec 7654 5 7663
subst 7560 7562 7526 7651 7664
refl 7555
law 7666
subst 7559 7554 7526 7665 7667
+ 7551 1
+ 7539 7652
= 7669 7670
+ 7591 1
+ 7517 8
= 7672 7673
all 7674
spec 23 64 1787
spec 7675 7536 7676
spec 7671 5 7677
subst 7553 7555 7527 7668 7678
= 7531 42
= 7530 1
+ 7518 17
+ 64 7682
* 7683 1565
+ 7543 112
+ 7539 7685
* 7686 1939
= 7687 1
+ 64 7516
+ 7689 7535
+ 7539 7541
+ 7691 1
+ 7539 7565
= 7692 7693
spec 7675 7516 7676
spec 7694 7535 7695
* 64 1565
* 7682 1565
+ 7697 7698
* 7539 1939
* 7685 1939
+ 7700 7701
= 7702 1
+ 7689 7698
+ 7691 7701
= 7705 7692
= 7701 1
+ 7518 7521
+ 7708 7522
+ 7543 7546
+ 7710 1
+ 7543 7579
= 7711 7712
spec 7644 7521 7645
spec 7713 7522 7714
* 7518 1565
* 17 1565
+ 7716 7717
* 7543 1939
* 112 1939
+ 7719 7720
= 7721 1
+ 7708 7717
+ 7710 7720
= 7724 7711
= 7720 1
+ 6879 7517
* 112 51
+ 7728 7542
= 7729 7597
spec 53 17 1787
refl 7727
law 7732
subst 7730 6879 17 7731 7733
* 112 719
+ 7728 741
= 7735 7736
* 127 8
* 127 5
+ 7739 7387
= 7738 7740
all 7741
spec 74 17 1787
spec 7742 51 7743
spec 7737 112 7744
subst 7726 7727 7522 7734 7745
refl 7723
law 7747
subst 7725 7717 7522 7746 7748
+ 1 7720
= 7721 7750
= 7719 1
* 7518 51
* 7518 112
+ 7753 7754
* 7543 51
* 7543 127
+ 7756 7757
= 7758 1
+ 7518 7754
+ 7543 7757
= 7761 7572
= 7757 1
* 7517 112
* 1 7764
* 7542 127
* 5 7766
= 7767 59
* 7542 1
* 112 7387
= 7769 7770
* 7739 1
* 127 59
= 7772 7773
all 7774
spec 86 17 1787
spec 7775 112 7776
spec 7771 112 7777
refl 7765
law 7779
subst 7768 7764 7520 7778 7780
* 7543 1
* 5 7769
= 7782 7783
spec 85 7517 7384
spec 7784 112 7785
subst 7763 7765 7521 7781 7786
refl 7760
law 7788
subst 7762 7754 7521 7787 7789
+ 1 7757
= 7758 7791
spec 53 7518 1787
refl 7755
law 7794
subst 7792 7753 7518 7793 7795
subst 7759 7760 7708 7790 7796
* 7543 719
+ 7756 7782
= 7798 7799
* 7639 8
* 7639 5
* 7639 1
+ 7802 7803
= 7801 7804
all 7805
spec 74 7518 1787
spec 7806 51 7807
spec 7800 112 7808
subst 7752 7755 7708 7797 7809
refl 7718
law 7811
subst 7751 7716 7708 7810 7812
subst 7722 7723 7709 7749 7813
* 7685 1
+ 7782 741
= 7815 7816
* 7640 1
+ 7803 59
= 7818 7819
all 7820
spec 80 7518 1787
spec 7821 17 7822
spec 7817 1565 7823
subst 7707 7718 7709 7814 7824
subst 7707 7709 7535 7715 7825
refl 7704
law 7827
subst 7706 7698 7535 7826 7828
+ 1 7701
= 7702 7830
= 7700 1
* 64 51
* 64 112
+ 7833 7834
* 7539 51
* 7539 127
+ 7836 7837
= 7838 1
+ 64 7834
+ 7539 7837
= 7841 7558
* 7539 1
* 5 70
= 7843 7844
spec 85 5 7384
spec 7845 112 7846
refl 7840
law 7848
subst 7842 7834 7516 7847 7849
+ 1 7837
= 7838 7851
spec 53 64 1787
refl 7835
law 7854
subst 7852 7833 64 7853 7855
subst 7839 7840 7689 7850 7856
* 7539 719
+ 7836 7843
= 7858 7859
* 7517 8
* 7517 5
* 7517 1
+ 7862 7863
= 7861 7864
all 7865
spec 74 64 1787
spec 7866 51 7867
spec 7860 112 7868
subst 7832 7835 7689 7857 7869
refl 7699
law 7871
subst 7831 7697 7689 7870 7872
subst 7703 7704 7690 7829 7873
* 7686 1
+ 7843 7815
= 7875 7876
* 7591 1
+ 7863 59
= 7878 7879
all 7880
spec 80 64 1787
spec 7881 7682 7882
spec 7877 1565 7883
subst 7688 7699 7690 7874 7884
subst 7688 7690 7537 7696 7885
* 7683 358
* 7686 320
= 7888 7875
= 320 1
+ 112 51
spec 7280 51 7281
= 1 7055
= 7055 1
+ 112 0
s 7895
= 7062 193
add0 112
law 7898
refl 7896
law 7900
subst 7897 7895 112 7899 7901
addS 112 0
law 7903
subst 7894 7896 358 7902 7904
refl 7891
law 7906
subst 7893 7891 358 7905 7907
subst 7890 7891 1565 7892 7908
refl 7887
law 7910
subst 7889 358 1565 7909 7911
* 1 320
= 7530 7913
= 7529 1
+ 64 7518
+ 7916 17
+ 7539 7543
+ 7918 1
+ 7539 7572
= 7919 7920
spec 7675 7518 7676
spec 7921 17 7922
= 7529 4525
= 7528 1
* 1 7582
* 5 25
+ 7539 59
= 7927 7928
spec 73 5 6930
spec 7929 7517 7930
= 7528 59
= 7511 1
= 7511 42
= 7387 7379
spec 66 112 1787
spec 7935 17 7936
refl 931
law 7938
subst 7934 835 7517 7937 7939
subst 7933 7591 7582 7600 7940
refl 934
law 7942
subst 7932 931 7582 7941 7943
subst 7925 7926 7916 7931 7944
refl 935
law 7946
subst 7924 934 7916 7945 7947
subst 7915 7917 7683 7923 7948
refl 936
law 7950
subst 7914 935 7683 7949 7951
subst 7681 7887 7684 7912 7952
subst 7681 7684 7537 7886 7953
refl 937
law 7955
subst 7680 936 7537 7954 7956
subst 7533 7538 7527 7679 7957
subst 7532 937 7527 7958 7956
+ 7521 7582
+ 7518 7960
+ 7516 7961
+ 64 7962
+ 17 7963
+ 17 7542
+ 7546 7965
+ 7543 7966
+ 7541 7967
+ 7539 7968
+ 112 7969
= 7970 1
+ 17 7962
+ 64 7972
+ 112 7968
+ 7539 7974
= 7975 7558
= 7974 1
+ 17 7961
+ 7516 7978
+ 112 7967
+ 7541 7980
= 7981 7565
= 7980 1
+ 17 7960
+ 7518 7984
+ 112 7966
+ 7543 7986
= 7987 7572
= 7986 1
+ 7521 7583
+ 112 7965
+ 7546 7991
= 7992 7579
refl 7990
law 7994
subst 7993 7583 7523 7590 7995
+ 112 7579
+ 7546 113
= 7997 7998
spec 7587 7521 7588
spec 7999 7582 8000
subst 7989 7990 7524 7996 8001
refl 7985
law 8003
subst 7988 7984 7524 8002 8004
+ 112 7572
+ 7543 113
= 8006 8007
spec 7587 7518 7588
spec 8008 7960 8009
subst 7983 7985 7525 8005 8010
refl 7979
law 8012
subst 7982 7978 7525 8011 8013
+ 112 7565
+ 7541 113
= 8015 8016
spec 7587 7516 7588
spec 8017 7961 8018
subst 7977 7979 7526 8014 8019
refl 7973
law 8021
subst 7976 7972 7526 8020 8022
+ 112 7558
+ 7539 113
= 8024 8025
spec 7587 64 7588
spec 8026 7962 8027
subst 7971 7973 7527 8023 8028
= 7513 113
= 7512 1
* 1 112
+ 1 8032
+ 51 8033
* 8034 7582
* 5 127
+ 5 8036
+ 51 8037
* 8038 7965
= 8039 1
+ 7516 7708
+ 64 8041
+ 7582 8042
+ 7541 7710
+ 7539 8044
+ 7965 8045
= 8046 1
+ 7521 7517
+ 7518 8048
+ 7516 8049
+ 64 8050
+ 5 8051
+ 7546 7542
+ 7543 8053
+ 7541 8054
+ 7539 8055
+ 17 8056
= 8057 1
+ 5 8050
+ 64 8059
+ 17 8055
+ 7539 8061
= 8062 7558
= 8061 1
+ 5 8049
+ 7516 8065
+ 17 8054
+ 7541 8067
= 8068 7565
= 8067 1
+ 5 8048
+ 7518 8071
+ 17 8053
+ 7543 8073
= 8074 7572
+ 17 7579
+ 7546 25
= 8076 8077
spec 7133 7521 7134
spec 8078 7517 8079
refl 8072
law 8081
subst 8075 8071 7960 8080 8082
+ 17 7572
+ 7543 25
= 8084 8085
spec 7133 7518 7134
spec 8086 8048 8087
subst 8070 8072 7961 8083 8088
refl 8066
law 8090
subst 8069 8065 7961 8089 8091
+ 17 7565
+ 7541 25
= 8093 8094
spec 7133 7516 7134
spec 8095 8049 8096
subst 8064 8066 7962 8092 8097
refl 8060
law 8099
subst 8063 8059 7962 8098 8100
+ 17 7558
+ 7539 25
= 8102 8103
spec 7133 64 7134
spec 8104 8050 8105
subst 8058 8060 7963 8101 8106
+ 7517 8042
+ 5 8108
+ 7542 8045
+ 17 8110
= 8111 25
= 8110 1
+ 7517 8041
+ 64 8114
+ 7542 8044
+ 7539 8116
= 8117 7558
= 8116 1
+ 7517 7708
+ 7516 8120
+ 7542 7710
+ 7541 8122
= 8123 7565
= 8122 1
+ 7517 7521
+ 7518 8126
+ 7542 7546
+ 7543 8128
= 8129 7572
spec 7598 7521 7599
refl 8127
law 8132
subst 8130 8126 8048 8131 8133
+ 7542 7572
+ 7543 7596
= 8135 8136
+ 6704 8
+ 6704 1
+ 5 8139
= 8138 8140
all 8141
spec 34 7517 1787
spec 8142 7518 8143
spec 8137 7521 8144
subst 8125 8127 8049 8134 8145
refl 8121
law 8147
subst 8124 8120 8049 8146 8148
+ 7542 7565
+ 7541 7596
= 8150 8151
spec 8142 7516 8143
spec 8152 7708 8153
subst 8119 8121 8050 8149 8154
refl 8115
law 8156
subst 8118 8114 8050 8155 8157
+ 7542 7558
+ 7539 7596
= 8159 8160
spec 8142 64 8143
spec 8161 8041 8162
subst 8113 8115 8051 8158 8163
refl 8109
law 8165
subst 8112 8108 8051 8164 8166
+ 7965 1
+ 17 7596
= 8168 8169
spec 6782 7517 6783
spec 8170 8042 8171
subst 8047 8109 8052 8167 8172
subst 8047 8052 7963 8107 8173
* 51 7582
* 8033 7582
+ 8175 8176
* 51 7965
* 8037 7965
+ 8178 8179
= 8180 1
+ 7582 8176
+ 7965 8179
= 8183 8168
= 8179 1
+ 7516 7521
+ 7916 8186
+ 7541 7546
+ 7918 8188
= 8189 1
+ 7518 8186
+ 64 8191
+ 7543 8188
+ 7539 8193
= 8194 7558
+ 7543 7565
+ 7541 7572
= 8196 8197
+ 7639 1
+ 5 8199
= 7642 8200
all 8201
spec 34 7518 1787
spec 8202 7516 8203
spec 8198 7521 8204
refl 8192
law 8206
subst 8195 8191 8041 8205 8207
spec 7921 8186 7922
subst 8190 8192 8042 8208 8209
* 8032 7582
+ 7926 8211
* 5 7965
* 8036 7965
+ 8213 8214
= 8215 1
+ 7916 8211
+ 7918 8214
= 8218 7919
= 8214 1
* 8032 5
* 8032 7517
+ 8221 8222
* 8036 17
* 8036 7542
+ 8224 8225
= 8226 1
+ 7516 8222
+ 7541 8225
= 8229 7565
= 8225 1
* 112 7517
* 1 8232
* 127 7542
* 5 8234
= 8235 59
= 8234 1
* 835 112
* 7510 127
= 8239 7379
refl 8238
law 8241
subst 8240 835 7517 7937 8242
= 1 8239
* 7510 1
* 127 741
= 8245 8246
all 7401
spec 86 112 1787
spec 8248 17 8249
spec 8247 112 8250
subst 8244 8238 8232 8251 8242
subst 8237 8238 7764 8243 8252
subst 8237 7764 7520 7778 8253
refl 8233
law 8255
subst 8236 8232 7520 8254 8256
* 8036 1
* 5 7387
= 8258 8259
spec 85 112 7384
spec 8260 7517 8261
subst 8231 8233 7521 8257 8262
refl 8228
law 8264
subst 8230 8222 7521 8263 8265
+ 1 8225
= 8226 8267
= 8224 1
* 1 148
* 5 146
= 8271 59
spec 7935 5 7936
refl 8270
law 8274
subst 8272 148 7515 8273 8275
spec 8260 5 8261
subst 8269 8270 7516 8276 8277
refl 8223
law 8279
subst 8268 8221 7516 8278 8280
subst 8227 8228 8186 8266 8281
* 8036 25
+ 8224 8258
= 8283 8284
* 17 219
* 8286 8
* 8286 5
* 8286 1
+ 8288 8289
= 8287 8290
all 8291
spec 74 8032 1787
spec 8292 5 8293
spec 8285 7517 8294
subst 8220 8223 8186 8282 8295
refl 8217
law 8297
subst 8219 8211 8186 8296 8298
+ 1 8214
= 8215 8300
refl 8212
law 8302
subst 8301 7926 7916 7931 8303
subst 8216 8217 8187 8299 8304
* 8037 1
+ 59 8258
= 8306 8307
spec 79 8032 6955
spec 8308 7582 8309
subst 8185 8212 8187 8305 8310
subst 8185 8187 8042 8210 8311
refl 8182
law 8313
subst 8184 8176 8042 8312 8314
+ 1 8179
= 8180 8316
= 8178 1
* 51 7517
+ 223 8319
* 51 7542
+ 3305 8321
= 8322 1
+ 5 8319
+ 17 8321
= 8325 25
spec 56 7517 1787
refl 8324
law 8328
subst 8326 8319 7517 8327 8329
+ 1 8321
= 8322 8331
spec 56 5 1787
refl 8320
law 8334
subst 8332 223 5 8333 8335
subst 8323 8324 7582 8330 8336
* 51 25
+ 3305 55
= 8338 8339
* 51 8
+ 223 55
= 8341 8342
all 8343
spec 74 51 1787
spec 8344 5 8345
spec 8340 7517 8346
subst 8318 8320 7582 8337 8347
refl 8177
law 8349
subst 8317 8175 7582 8348 8350
subst 8181 8182 8043 8315 8351
* 8038 1
+ 55 8306
= 8353 8354
spec 7046 8033 7047
spec 8355 7582 8356
subst 8040 8177 8043 8352 8357
subst 8040 8043 7963 8174 8358
* 8034 931
* 8038 7511
= 8361 8353
refl 8360
law 8363
subst 8362 931 7582 7941 8364
* 1 7511
= 7512 8366
= 1146 1
+ 8033 51
+ 8037 51
= 8370 1
+ 51 8032
+ 1 8372
+ 5 719
+ 51 8
= 8374 8375
spec 34 1 1787
spec 33 51 8377
spec 8376 8032 8378
+ 8032 51
+ 1 8380
+ 8036 51
+ 5 8382
= 8383 8
+ 8036 1
+ 1 8036
= 8385 8386
spec 15 8032 1787
spec 8387 51 8388
refl 8381
law 8390
subst 8384 8380 8372 8389 8391
+ 8037 1
+ 5 8385
= 8393 8394
spec 22 8032 6825
spec 8395 51 8396
subst 8371 8381 8373 8392 8397
subst 8371 8373 8034 8379 8398
s 8033
= 1 8370
+ 8033 0
s 8402
+ 8037 0
s 8404
= 8405 193
add0 8033
law 8407
refl 8403
law 8409
subst 8406 8402 8033 8408 8410
addS 8033 0
law 8412
subst 8371 8403 8400 8411 8413
refl 8369
law 8415
subst 8401 8369 8400 8414 8416
= 1146 193
= 1049 1
* 1565 1
* 1939 5
= 8421 1
+ 55 741
+ 223 7739
= 8424 1
+ 1 741
+ 5 7739
= 8427 8
spec 7935 1 7936
refl 8426
law 8430
subst 8428 741 8032 8429 8431
+ 1 7739
= 8424 8433
refl 8423
law 8435
subst 8434 55 1 2565 8436
subst 8425 8426 8033 8432 8437
* 1939 1
+ 55 7387
= 8439 8440
spec 7046 112 7047
spec 8441 1 8442
subst 8422 8423 8033 8438 8443
= 1049 64
refl 790
law 8446
subst 8445 358 1565 7909 8447
subst 8419 8420 8033 8444 8448
refl 930
law 8450
subst 8418 790 8033 8449 8451
subst 8368 8400 8369 8417 8452
subst 8368 8369 8034 8399 8453
refl 932
law 8455
subst 8367 930 8034 8454 8456
subst 8031 8360 8035 8365 8457
subst 8031 8035 7963 8359 8458
refl 933
law 8460
subst 8030 932 7963 8459 8461
subst 7514 7964 7527 8029 8462
subst 7514 7527 937 7959 8463
gen 8464
gen 8465
gen 8466
gen 8467
mp 942 7509 8468
intro 8469
imp 909 6225
all 8471
imp 8472 89
all 8473
imp 8474 89
imp 204 8475
all 8476
spec 8476 1 1787
spec 92 1 1787
mp 92 8478 8479
intro 8480
imp 789 6225
all 8482
imp 8483 89
all 8484
imp 8485 89
imp 865 8486
imp 8476 8487
all 8488
imp 1476 920
all 8490
imp 8491 89
all 8492
imp 8493 89
imp 97 8494
ind 8476
* 6 112
s 8497
* 8498 1
* 244 0
s 8500
= 8499 8501
imp 8502 89
all 8503
imp 8504 89
imp 1476 8505
all 8506
spec 8492 0 1787
spec 181 1 1787
imp 97 186
imp 703 8510
= 359 17
imp 8512 89
all 8513
imp 8514 89
imp 108 3393
imp 8515 8516
all 8517
spec 125 193 1787
spec 8518 0 8519
spec 8511 1 8520
mp 1476 8521 1787
spec 97 1 1787
mp 97 8522 8523
mp 180 8509 8524
intro 8525
dne 8526
intro 8527
gen 8528
mp 8507 8508 8529
intro 8530
intro 8531
mp 8495 8496 8532
spec 5399 5 5400
mp 102 8534 5402
mp 865 8535 1787
mp 204 1787 8536
= 7 320
imp 8538 89
all 8539
imp 8540 89
* 4875 17
s 8542
= 6235 8543
imp 8544 89
all 8545
imp 8546 89
imp 8541 8547
all 8548
imp 8549 89
all 8550
imp 8551 89
* 870 5
= 8553 6443
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
= 113 112
imp 8560 89
all 8561
imp 8562 89
* 999 5
= 8564 6454
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 6216 8571
imp 6386 8572
imp 4873 8573
imp 4866 8574
imp 4409 4923
imp 732 8576
all 8577
* 1165 5
s 6479
= 8579 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 865 8587
imp 5004 8588
imp 8578 8589
imp 4919 8590
all 8591
= 719 322
imp 8593 89
all 8594
imp 8595 89
= 59 283
imp 8597 89
all 8598
imp 8599 89
imp 850 8600
imp 732 8601
all 8602
* 1197 5
* 4118 1
s 8605
= 8604 8606
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 865 8613
imp 861 8614
imp 8603 8615
imp 8596 8616
all 8617
all 8618
spec 886 112 1787
spec 8619 17 8620
spec 8592 17 8621
spec 8575 5 8622
mp 846 8623 1787
mp 857 8624 1787
spec 92 17 1787
mp 8563 8625 8626
mp 1218 8627 1787
= 7 281
imp 8629 89
all 8630
imp 8631 89
* 6584 17
s 8633
= 6616 8634
imp 8635 89
all 8636
imp 8637 89
imp 8632 8638
all 8639
imp 8640 89
all 8641
imp 8642 89
= 7 361
imp 8644 89
all 8645
imp 8646 89
* 5148 1
* 5179 17
s 8649
= 8648 8650
imp 8651 89
all 8652
imp 8653 89
imp 8647 8654
all 8655
imp 8656 89
all 8657
imp 8658 89
* 127 8634
+ 8660 17
* 6584 8661
s 8662
= 6616 8663
imp 8664 89
all 8665
imp 8666 89
imp 8632 8667
all 8668
* 17 6443
+ 8670 1
spec 8657 8671 1787
* 1197 1
= 8673 5
imp 8674 89
all 8675
imp 8676 89
s 6694
* 6284 8678
* 112 8678
+ 8680 5
* 4875 8681
s 8682
= 1 8663
* 6584 1
s 8685
* 127 8686
+ 8687 1
* 6584 8688
s 8689
* 6586 8686
= 8690 8691
* 5179 1
s 8693
* 5 8694
+ 8695 1
* 5179 8696
s 8697
* 5179 5
s 8699
* 8700 8694
= 8698 8701
all 8702
spec 897 4875 1787
spec 8703 112 8704
spec 8692 5 8705
refl 8683
law 8707
subst 8684 8683 8679 8706 8708
= 1 127
imp 8710 89
* 6586 8634
= 6616 8712
imp 8713 89
all 8714
imp 8715 89
* 5179 219
s 8717
= 8673 8718
imp 8719 89
all 8720
imp 8721 89
* 8718 5
= 8673 8723
imp 8724 89
all 8725
imp 8726 89
imp 8722 8727
= 6536 17
imp 8729 89
all 8730
imp 8731 89
= 6536 69
imp 8733 89
all 8734
imp 8735 89
imp 8732 8736
all 8737
* 193 360
s 8739
spec 752 8740 1787
spec 8738 6284 8741
spec 8728 8678 8742
= 7 219
imp 8744 89
all 8745
imp 8746 89
= 8648 8718
imp 8748 89
all 8749
imp 8750 89
imp 6613 8751
spec 8752 1 1787
spec 209 127 6168
spec 755 1 1787
spec 754 127 8755
mp 8632 8756 1787
mp 4265 8754 8757
mp 8711 8758 1787
mp 8747 8753 8759
mp 6620 8743 8760
mp 8716 1787 8761
intro 8762
* 5179 112
s 8764
* 8718 8765
= 8648 8766
imp 8767 89
all 8768
imp 8769 89
subst 5635 1 127 1787 5757
* 361 283
s 8772
* 8773 1
= 8774 5
imp 8775 89
all 8776
imp 8777 89
* 8678 6284
= 1 8712
* 6586 1
* 1 6586
= 8781 8782
spec 66 6284 1787
spec 8783 8678 8784
refl 8679
law 8786
subst 8780 8679 8779 8785 8787
* 4088 1
= 8789 8634
imp 8790 89
all 8791
imp 8792 89
= 8774 8765
imp 8794 89
all 8795
imp 8796 89
* 8765 5
= 8774 8798
imp 8799 89
all 8800
imp 8801 89
imp 8797 8802
* 323 312
s 8804
* 8805 1
= 8806 17
imp 8807 89
all 8808
imp 8809 89
= 8806 69
imp 8811 89
all 8812
imp 8813 89
imp 8810 8814
all 8815
spec 752 4059 1787
spec 8816 8678 8817
spec 8803 6284 8818
* 4059 17
= 8820 8678
spec 8791 17 1787
mp 8821 8822 1787
intro 8823
mp 8793 8819 8824
subst 8778 8779 8679 8788 8825
subst 8770 127 1 8771 8826
mp 8716 1787 8827
intro 8828
mp 8711 8763 8829
intro 8830
dne 8831
subst 8677 8679 8683 8709 8832
intro 8833
gen 8834
mp 8669 8672 8835
intro 8836
mp 8659 1787 8837
intro 8838
gen 8839
mp 8556 1787 8840
intro 8841
dne 8842
mp 8643 1787 8843
intro 8844
gen 8845
mp 8559 8628 8846
intro 8847
dne 8848
mp 8552 1787 8849
intro 8850
gen 8851
mp 8474 8537 8852
intro 8853
dne 8854
intro 8855
intro 8856
gen 8857
mp 8489 8533 8858
mp 8477 8481 8859
intro 8860
intro 8861
gen 8862
gen 8863
mp 929 8470 8864
intro 8865
s 148
* 17 8867
+ 8868 5
* 112 8869
s 8870
= 8871 1
* 17 17
* 5 8873
* 1 8874
* 1 17
+ 8876 7539
+ 8875 8877
+ 51 8878
s 835
* 8880 8867
= 1 8881
= 8881 1
+ 51 7539
+ 51 8876
* 8884 8885
+ 51 7517
+ 51 7515
* 8887 8888
= 8889 1
+ 8875 7539
+ 8885 8891
* 5 7520
+ 8893 7517
+ 8888 8894
= 8895 1
+ 8876 8891
+ 51 8897
+ 7515 8894
+ 51 8899
= 8900 719
+ 8893 1
+ 7515 8902
+ 7515 1
+ 8893 8904
= 8903 8905
+ 7540 8
+ 7540 1
+ 5 8908
= 8907 8909
all 8910
spec 34 8876 1787
spec 8911 8875 8912
spec 8906 7539 8913
refl 8898
law 8915
subst 8901 8897 8878 8914 8916
+ 8888 1
+ 51 8904
= 8918 8919
+ 7042 1
= 8921 8375
all 8922
spec 23 51 1787
spec 8923 8876 8924
spec 8920 8891 8925
subst 8896 8898 8879 8917 8926
* 51 8885
* 7539 8885
+ 8928 8929
* 51 8888
* 7517 8888
+ 8931 8932
= 8933 1
+ 8885 8929
+ 8888 8932
= 8936 8918
= 8932 1
+ 7539 8875
+ 7517 1
+ 1 7517
= 8940 8941
spec 15 7539 1787
spec 8942 8875 8943
* 7539 8876
+ 7836 8945
* 7517 51
* 7517 7515
+ 8947 8948
= 8949 1
+ 7539 8945
+ 7517 8948
= 8952 8940
= 8948 1
* 1 8873
* 5 8955
* 5 7519
* 17 8957
= 8958 1
* 64 8873
spec 7845 8873 7846
* 59 8873
* 69 7519
* 1 7519
= 8963 8964
= 70 8876
spec 66 5 1787
spec 8966 1 8967
refl 8962
law 8969
subst 8965 59 64 8968 8970
= 1 8963
* 148 1
* 112 59
= 8973 8974
all 8975
spec 86 5 1787
spec 8976 1 8977
spec 84 8873 8978
subst 8972 8962 8956 8979 8970
subst 8959 8962 8960 8971 8980
subst 8959 8960 8875 8961 8981
* 17 8876
* 5 8983
* 112 7515
* 17 8985
= 8986 70
= 8985 1
* 8876 17
* 7515 1
* 5 741
= 8990 8991
spec 85 17 7384
spec 8992 17 8993
* 70 17
* 148 112
= 8996 8032
= 741 8032
spec 66 17 1787
spec 8998 1 8999
refl 8995
law 9001
subst 8997 70 8876 9000 9002
= 1 8996
spec 7775 1 7776
spec 8975 17 9005
subst 9004 8995 8983 9006 9002
subst 8988 8995 8989 9003 9007
subst 8988 8989 8955 8994 9008
refl 8984
law 9010
subst 8987 8983 8955 9009 9011
* 17 741
= 7863 9013
spec 8976 17 8977
spec 9014 8876 9015
subst 8954 8984 8956 9012 9016
subst 8954 8956 8875 8982 9017
refl 8951
law 9019
subst 8953 8945 8875 9018 9020
+ 1 8948
= 8949 9022
spec 53 7539 1787
refl 8946
law 9025
subst 9023 7836 7539 9024 9026
subst 8950 8951 8939 9021 9027
* 7517 719
+ 8947 7863
= 9029 9030
* 7542 8
* 7542 5
+ 9033 7769
= 9032 9034
all 9035
spec 74 7539 1787
spec 9036 51 9037
spec 9031 8876 9038
subst 8938 8946 8939 9028 9039
subst 8938 8939 8891 8944 9040
refl 8935
law 9042
subst 8937 8929 8891 9041 9043
+ 1 8932
= 8933 9045
= 8931 1
* 51 51
* 51 8876
+ 9048 9049
* 51 7515
+ 9048 9051
= 9052 1
+ 51 9049
+ 51 9051
= 9055 719
spec 56 8876 1787
refl 9054
law 9058
subst 9056 9049 8876 9057 9059
+ 1 9051
= 9052 9061
spec 56 51 1787
refl 9050
law 9064
subst 9062 9048 51 9063 9065
subst 9053 9054 8885 9060 9066
* 51 719
+ 9048 55
= 9068 9069
spec 8344 51 8345
spec 9070 8876 9071
subst 9047 9050 8885 9067 9072
refl 8930
law 9074
subst 9046 8928 8885 9073 9075
subst 8934 8935 8892 9044 9076
* 8887 1
+ 55 7863
= 9078 9079
spec 7046 7539 7047
spec 9080 8885 9081
subst 8890 8930 8892 9077 9082
subst 8890 8892 8879 8927 9083
* 8884 888
* 8887 8867
= 9086 9078
= 8867 1
+ 8876 51
+ 1 7515
= 8904 9090
spec 15 8876 1787
spec 9091 51 9092
s 8876
+ 7515 51
= 1 9095
= 9095 1
+ 8876 0
s 9098
+ 7515 0
s 9100
= 9101 193
add0 8876
law 9103
refl 9099
law 9105
subst 9102 9098 8876 9104 9106
addS 8876 0
law 9108
subst 9097 9099 9094 9107 9109
refl 9089
law 9111
subst 9096 9089 9094 9110 9112
= 8867 193
refl 888
law 9115
subst 9114 70 8876 9000 9116
subst 9088 9094 9089 9113 9117
subst 9088 9089 8885 9093 9118
refl 9085
law 9120
subst 9087 888 8885 9119 9121
* 1 8867
= 8881 9123
= 8880 1
+ 7539 51
spec 8942 51 8943
s 7539
+ 7517 51
= 1 9129
= 9129 1
+ 7539 0
s 9132
+ 7517 0
s 9134
= 9135 193
add0 7539
law 9137
refl 9133
law 9139
subst 9136 9132 7539 9138 9140
addS 7539 0
law 9142
subst 9131 9133 9128 9141 9143
refl 9126
law 9145
subst 9130 9126 9128 9144 9146
= 8880 193
spec 8998 5 8999
refl 893
law 9150
subst 9148 69 7539 9149 9151
subst 9125 9128 9126 9147 9152
subst 9125 9126 8884 9127 9153
refl 894
law 9155
subst 9124 893 8884 9154 9156
subst 8883 9085 8886 9122 9157
subst 8883 8886 8879 9084 9158
subst 8882 894 8879 9159 9156
+ 8878 51
+ 7515 7517
+ 8893 9162
+ 9163 51
= 9164 1
+ 51 8877
+ 8875 9166
+ 8893 719
+ 51 8902
= 9168 9169
* 17 7545
+ 9171 8
+ 9171 1
+ 5 9173
= 9172 9174
all 9175
spec 34 8875 1787
spec 9176 51 9177
spec 9170 8877 9178
+ 8877 51
+ 8875 9180
+ 9162 51
+ 8893 9182
= 9183 8902
= 9182 1
+ 8876 8884
+ 7515 719
= 9187 8919
spec 8911 51 8912
spec 9188 7539 9189
+ 8876 9126
+ 7515 9129
= 9192 8904
refl 9191
law 9194
subst 9193 9126 8884 9127 9195
+ 9162 1
+ 7515 8940
= 9197 9198
+ 7540 5
+ 9200 1
= 9201 8907
all 9202
spec 23 8876 1787
spec 9203 7539 9204
spec 9199 51 9205
subst 9185 9191 9186 9196 9206
subst 9185 9186 9166 9190 9207
refl 9181
law 9209
subst 9184 9180 9166 9208 9210
+ 9163 1
+ 8893 9197
= 9212 9213
+ 9171 5
+ 9215 1
= 9216 9172
all 9217
spec 23 8875 1787
spec 9218 8877 9219
spec 9214 51 9220
subst 9165 9181 9167 9211 9221
subst 9165 9167 8879 9179 9222
s 8878
= 1 9164
+ 8878 0
s 9226
+ 9163 0
s 9228
= 9229 193
add0 8878
law 9231
refl 9227
law 9233
subst 9230 9226 8878 9232 9234
addS 8878 0
law 9236
subst 9165 9227 9224 9235 9237
refl 9161
law 9239
subst 9225 9161 9224 9238 9240
= 8871 193
= 8870 1
* 1 7539
+ 9244 5
+ 1 9245
* 17 9246
* 5 7517
+ 9248 17
+ 5 9249
* 112 9250
= 9251 1
* 17 9245
+ 70 9253
* 112 9249
+ 148 9255
= 9256 1
+ 8876 9253
+ 7515 9255
= 9259 8904
= 9255 1
* 17 9244
+ 9262 69
* 112 9248
+ 9264 835
= 9265 1
+ 8875 69
+ 8893 835
= 9268 8902
refl 9267
law 9270
subst 9269 69 7539 9149 9271
+ 1 835
= 9265 9273
= 9264 1
* 17 7539
* 1 9276
* 5 8232
= 9278 59
= 8232 1
* 7539 17
spec 9014 17 9015
* 69 17
= 8238 8032
refl 9283
law 9285
subst 9284 69 7539 9149 9286
= 1 8238
* 835 1
* 112 70
= 9289 9290
spec 7775 5 7776
spec 9291 17 9292
subst 9288 9283 9276 9293 9286
subst 9280 9283 9281 9287 9294
subst 9280 9281 8874 9282 9295
refl 9277
law 9297
subst 9279 9276 8874 9296 9298
* 8876 7539
spec 8992 7539 8993
* 70 7539
* 148 7517
= 9303 7518
refl 9302
law 9305
subst 9304 70 8876 9000 9306
= 1 9303
spec 8975 7539 9005
subst 9308 9302 9262 9309 9306
subst 9275 9302 9300 9307 9310
subst 9275 9300 9277 9301 9311
subst 9275 9277 8875 9299 9312
refl 9263
law 9314
subst 9274 9262 8875 9313 9315
subst 9266 9267 8891 9272 9316
+ 9248 1
* 112 9318
+ 9264 741
= 9319 9320
spec 7742 9244 7743
spec 9321 5 9322
subst 9261 9263 8891 9317 9323
refl 9258
law 9325
subst 9260 9253 8891 9324 9326
+ 1 9255
= 9256 9328
refl 9254
law 9330
subst 9329 70 8876 9000 9331
subst 9257 9258 8897 9327 9332
spec 7742 1 7743
spec 6892 9245 9334
subst 9252 9254 8897 9333 9335
subst 9252 8897 8878 8914 9336
= 8870 741
= 8869 1
+ 9245 1
+ 9249 5
= 9341 1
+ 9244 13
+ 9248 8
+ 5 9318
= 9344 9345
* 17 7542
+ 9347 8
+ 9347 1
+ 5 9349
= 9348 9350
all 9351
spec 34 9244 1787
spec 9352 1 9353
spec 9346 5 9354
+ 9244 8
+ 9248 18
= 9357 9318
refl 9356
law 9359
subst 9358 8 13 7091 9360
+ 9249 1
+ 9248 25
= 9362 9363
+ 9347 5
+ 9365 1
= 9366 9348
all 9367
spec 23 9244 1787
spec 9368 5 9369
spec 9364 1 9370
subst 9342 9356 9343 9361 9371
subst 9342 9343 9246 9355 9372
= 8869 13
= 8868 1
* 5 8885
* 17 8888
= 9377 1
+ 5 9244
spec 6194 9244 6195
* 5 8876
+ 6876 9381
* 17 7515
+ 6879 9383
= 9384 1
+ 5 9381
+ 17 9383
= 9387 25
= 9383 1
* 64 17
spec 7845 17 7846
* 59 17
* 69 112
= 9393 8032
refl 9392
law 9395
subst 9394 59 64 8968 9396
= 1 9393
spec 84 17 8978
subst 9398 9392 9381 9399 9396
subst 9389 9392 9390 9397 9400
subst 9389 9390 9244 9391 9401
refl 9386
law 9403
subst 9388 9381 9244 9402 9404
+ 1 9383
= 9384 9406
refl 9382
law 9408
subst 9407 6876 5 6902 9409
subst 9385 9386 9379 9405 9410
spec 6909 8876 6910
subst 9378 9382 9379 9411 9412
subst 9378 9379 9245 9380 9413
= 8868 70
refl 889
law 9416
subst 9415 888 8885 9119 9417
subst 9375 9376 9245 9414 9418
refl 890
law 9420
subst 9374 889 9245 9419 9421
subst 9339 9340 9246 9373 9422
refl 891
law 9424
subst 9338 890 9246 9423 9425
subst 9243 9247 8878 9337 9426
refl 892
law 9428
subst 9242 891 8878 9427 9429
subst 8872 9224 9161 9241 9430
subst 8872 9161 8879 9223 9431
subst 8872 8879 894 9160 9432
gen 9433
gen 9434
gen 9435
mp 898 8866 9436
intro 9437
* 3408 5
* 4059 1
s 9440
= 9439 9441
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
= 58 219
imp 9449 89
all 9450
spec 4872 193 1787
spec 723 1 1787
mp 723 9452 9453
imp 1116 186
imp 4715 9455
spec 8518 17 8519
spec 9456 112 9457
+ 193 5
= 9459 17
spec 907 5 1787
+ 6 17
= 9462 1
+ 51 13
+ 168 5
= 1 9465
= 9465 1
+ 51 17
+ 9468 5
= 9469 1
+ 51 18
= 9471 719
refl 8375
law 9473
subst 9472 8 13 7091 9474
+ 9468 1
+ 51 25
= 9476 9477
spec 8923 5 8924
spec 9478 1 9479
subst 9470 8375 9464 9475 9480
= 9465 13
= 168 1
spec 6194 51 6195
+ 17 51
= 1 9485
= 9485 1
+ 17 0
s 9488
= 9489 193
add0 5
law 9491
refl 1871
law 9493
subst 9490 1870 5 9492 9494
addS 5 0
law 9496
subst 9487 1871 6 9495 9497
refl 1865
law 9499
subst 9486 1865 6 9498 9500
subst 9483 1865 7042 9484 9501
refl 7
law 9503
subst 9482 6 7042 9502 9504
subst 9467 8921 9464 9481 9505
subst 9466 7 9464 9506 9504
+ 719 5
spec 8923 1 8924
spec 8922 5 9509
= 9462 42
refl 9459
law 9512
subst 9511 193 719 1884 9513
subst 9463 9508 9464 9510 9514
subst 9463 9464 7 9507 9515
subst 9463 7 17 1787 9516
mp 9460 9461 9517
intro 9518
mp 909 9458 9519
mp 431 9520 1787
mp 6216 9454 9521
* 5026 5
s 8789
= 9523 9524
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
* 3408 1
* 3407 3407
* 3407 9533
s 9534
= 9532 9535
imp 9536 89
all 9537
= 719 3407
imp 9539 89
all 9540
imp 9541 89
spec 833 866 1787
= 719 1049
imp 9544 89
all 9545
imp 9546 89
imp 732 9547
imp 6390 9548
spec 739 168 1787
spec 9549 219 9550
mp 2043 9551 6421
mp 4919 9552 1787
mp 9542 9543 9553
* 281 283
s 9555
* 9556 5
s 8774
= 9557 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
* 320 17
* 320 5025
* 9566 9567
+ 9568 5
* 5026 9569
= 9570 9524
imp 9571 89
all 9572
imp 9573 89
* 358 3407
* 3422 9575
+ 9576 1
spec 9563 9577 1787
* 3408 9577
* 4059 9576
s 9580
= 9579 9581
spec 9572 9576 1787
= 9570 1
* 3408 9576
+ 9585 9532
* 5026 9568
+ 9587 9523
= 9588 1
+ 9585 9535
* 5025 5025
* 5025 9591
s 9592
+ 9587 9593
= 9594 1
* 998 9576
s 9596
+ 9585 9597
* 3972 9568
s 9599
+ 9587 9600
= 9601 1
+ 3408 998
* 9603 9576
s 9604
+ 5026 3972
* 9606 9568
s 9607
* 1 9568
s 9609
= 9608 9610
= 1 4088
= 4088 1
+ 358 168
* 9614 360
s 9615
+ 320 358
* 9617 322
s 9618
= 9619 1
+ 3407 998
s 9621
= 1 9606
+ 5026 1
+ 5025 1
s 9625
= 9624 9626
spec 11 3407 1787
spec 9627 998 9628
refl 9603
law 9630
subst 9623 9603 9622 9629 9631
= 9619 193
* 9617 1
+ 1052 790
= 9634 9635
+ 281 5
* 9637 1
+ 5631 59
= 9638 9639
all 9640
spec 80 358 1787
spec 9641 168 9642
spec 9636 360 9643
refl 9616
law 9645
subst 9633 9615 9621 9644 9646
subst 9620 9622 9603 9632 9647
* 1 322
s 9649
= 4088 9650
+ 358 17
s 9652
= 1 9617
addS 358 17
law 9655
refl 9614
law 9657
subst 9654 9614 9653 9656 9658
= 281 193
+ 320 112
= 1 9661
refl 9652
law 9663
subst 9662 9652 127 1787 9664
refl 320
law 9666
subst 9660 127 9652 9665 9667
subst 7054 9653 9614 9659 9668
refl 4059
law 9670
subst 9651 320 9614 9669 9671
subst 9613 9616 9603 9648 9672
subst 9612 4059 9603 9673 9671
refl 9605
law 9675
subst 9611 9603 4059 9674 9676
+ 9585 9596
s 9678
+ 9587 9599
s 9680
= 9681 193
= 1 9607
* 9606 1
* 5026 1
* 3972 1
+ 9685 9686
= 9684 9687
+ 9556 5
* 9689 1
* 9556 1
+ 9691 59
= 9690 9692
all 9693
spec 80 3408 1787
spec 9694 998 9695
spec 9688 9576 9696
refl 9604
law 9698
subst 9683 9604 9678 9697 9699
refl 9679
law 9701
subst 9682 9678 9604 9700 9702
addS 9585 9596
law 9704
subst 9602 9679 9605 9703 9705
subst 9602 9605 9581 9677 9706
+ 9587 193
= 9594 9708
= 1 9599
= 9599 1
* 168 3422
* 360 9575
* 9712 9713
* 322 9567
* 1 9715
= 9716 9592
* 358 9566
= 1 9718
= 9718 1
* 358 258
* 320 3143
= 9722 1052
refl 9721
law 9724
subst 9723 258 360 1787 9725
+ 9248 7515
+ 7539 9727
+ 5 9728
= 1 9722
= 9722 1
+ 5 7539
* 1565 9732
* 1939 7522
= 9734 1
+ 9732 9727
+ 7522 1
+ 17 8940
= 9737 9738
spec 6782 7539 6783
spec 9739 9727 9740
* 51 9732
* 112 9732
+ 9742 9743
* 51 7522
* 127 7522
+ 9745 9746
= 9747 1
+ 9732 9743
+ 7522 9746
= 9750 9737
= 9746 1
+ 7515 9248
+ 1 7540
= 8908 9754
spec 15 7515 1787
spec 9755 9248 9756
* 112 7539
+ 148 9758
* 127 7517
+ 146 9760
= 9761 1
+ 7515 9758
+ 7540 9760
= 9764 8908
= 9760 1
* 5 835
* 17 7510
= 9768 70
refl 9767
law 9770
subst 9769 835 7517 7937 9771
* 7515 17
* 7540 1
* 17 7387
= 9774 9775
spec 8976 112 8977
spec 9776 17 9777
* 148 17
* 146 112
= 9780 8032
refl 9779
law 9782
subst 9781 148 7515 8273 9783
= 1 9780
* 146 1
* 127 70
= 9786 9787
spec 8248 5 8249
spec 9788 17 9789
subst 9785 9779 9758 9790 9783
subst 9766 9779 9773 9784 9791
subst 9766 9773 9767 9778 9792
subst 9766 9767 9248 9772 9793
refl 9763
law 9795
subst 9765 9758 9248 9794 9796
+ 1 9760
= 9761 9798
refl 9759
law 9800
subst 9799 148 7515 8273 9801
subst 9762 9763 9753 9797 9802
* 127 25
+ 146 7387
= 9804 9805
* 219 8
+ 7389 7039
= 9807 9808
all 9809
spec 74 112 1787
spec 9810 5 9811
spec 9806 7539 9812
subst 9752 9759 9753 9803 9813
subst 9752 9753 9727 9757 9814
refl 9749
law 9816
subst 9751 9743 9727 9815 9817
+ 1 9746
= 9747 9819
= 9745 1
* 51 7539
+ 223 9822
+ 3305 8319
= 9824 1
+ 5 9822
+ 17 8319
= 9827 25
spec 56 7539 1787
refl 9826
law 9830
subst 9828 9822 7539 9829 9831
+ 1 8319
= 9824 9833
refl 9823
law 9835
subst 9834 223 5 8333 9836
subst 9825 9826 9732 9832 9837
spec 8340 7539 8346
subst 9821 9823 9732 9838 9839
refl 9744
law 9841
subst 9820 9742 9732 9840 9842
subst 9748 9749 9736 9818 9843
spec 8441 9732 8442
subst 9735 9744 9736 9844 9845
subst 9735 9736 9729 9741 9846
* 1565 258
* 1939 3143
= 9849 8439
= 3143 1
* 9468 5
* 1565 17
= 9853 1
+ 223 69
+ 3305 835
= 9856 1
+ 5 69
+ 17 835
= 9859 25
refl 9858
law 9861
subst 9860 69 7539 9149 9862
= 9856 9273
refl 9855
law 9865
subst 9864 223 5 8333 9866
subst 9857 9858 9732 9863 9867
= 8420 8423
spec 7046 17 7047
spec 9869 5 9870
subst 9854 9855 9732 9868 9871
= 3143 8876
= 358 1
spec 4526 51 4527
= 1 7891
= 7891 1
= 7896 193
add0 17
law 9879
refl 9489
law 9881
subst 9878 9488 17 9880 9882
addS 17 0
law 9884
subst 9877 9489 168 9883 9885
refl 9485
law 9887
subst 9876 9485 168 9886 9888
subst 9874 9485 9468 9875 9889
refl 258
law 9891
subst 9873 168 9468 9890 9892
subst 9851 9852 9732 9872 9893
refl 9848
law 9895
subst 9850 258 9732 9894 9896
* 1 3143
= 9722 9898
subst 9899 358 1565 7909 9725
subst 9731 9848 9733 9897 9900
subst 9731 9733 9729 9847 9901
subst 9730 9721 9729 9902 9725
+ 5 7515
* 9468 9904
+ 17 7540
* 1565 9906
= 9907 1
+ 7539 9248
+ 9904 9909
+ 7517 9347
+ 9906 9911
= 9912 1
+ 7515 9909
+ 5 9914
+ 7540 9911
+ 17 9916
= 9917 25
= 9916 1
+ 7539 9753
+ 7540 9347
+ 7517 9921
= 9922 8940
refl 9920
law 9924
subst 9923 9753 9727 9757 9925
+ 7540 8940
+ 7517 8908
= 9927 9928
+ 7655 8
+ 7655 1
+ 5 9931
= 9930 9932
all 9933
spec 34 7515 1787
spec 9934 7539 9935
spec 9929 9248 9936
subst 9919 9920 9728 9926 9937
refl 9915
law 9939
subst 9918 9914 9728 9938 9940
+ 9906 1
+ 17 8908
= 9942 9943
spec 6782 7515 6783
spec 9944 9909 9945
subst 9913 9915 9729 9941 9946
* 51 9904
* 17 9904
+ 9948 9949
* 51 9906
* 112 9906
+ 9951 9952
= 9953 1
+ 9904 9949
+ 9906 9952
= 9956 9942
= 9952 1
+ 69 9383
* 112 7540
+ 835 9960
= 9961 1
+ 7539 9383
+ 7517 9960
= 9964 8940
= 9960 1
* 7539 112
spec 9014 112 9015
* 835 127
= 9969 7379
refl 9393
law 9971
subst 9970 69 7539 9149 9972
= 1 9969
spec 9291 112 9292
subst 9974 9393 9383 9975 9972
subst 9966 9393 9967 9973 9976
subst 9966 9967 9248 9968 9977
refl 9963
law 9979
subst 9965 9383 9248 9978 9980
+ 1 9960
= 9961 9982
refl 9959
law 9984
subst 9983 69 7539 9149 9985
subst 9962 9963 9909 9981 9986
* 112 25
+ 835 741
= 9988 9989
spec 7742 5 7743
spec 9990 7515 9991
subst 9958 9959 9909 9987 9992
refl 9955
law 9994
subst 9957 9949 9909 9993 9995
+ 1 9952
= 9953 9997
= 9951 1
+ 223 9051
* 51 7540
+ 3305 10001
= 10002 1
+ 5 9051
+ 17 10001
= 10005 25
spec 56 7515 1787
refl 10004
law 10008
subst 10006 9051 7515 10007 10009
+ 1 10001
= 10002 10011
refl 10000
law 10013
subst 10012 223 5 8333 10014
subst 10003 10004 9904 10010 10015
spec 8340 7515 8346
subst 9999 10000 9904 10016 10017
refl 9950
law 10019
subst 9998 9948 9904 10018 10020
subst 9954 9955 9910 9996 10021
spec 9869 9904 9870
subst 9908 9950 9910 10022 10023
subst 9908 9910 9729 9947 10024
* 9468 3422
* 1565 9566
= 10027 8420
= 9566 1
* 1565 5
* 1939 17
= 10031 1
+ 223 148
+ 3305 146
= 10034 1
+ 5 148
+ 17 146
= 10037 25
refl 10036
law 10039
subst 10038 148 7515 8273 10040
+ 1 146
= 10034 10042
refl 10033
law 10044
subst 10043 223 5 8333 10045
subst 10035 10036 9904 10041 10046
spec 8441 5 8442
subst 10032 10033 9904 10047 10048
= 9566 8876
refl 3422
law 10051
subst 10050 358 1565 7909 10052
subst 10029 10030 9904 10049 10053
refl 10026
law 10055
subst 10028 3422 9904 10054 10056
* 1 9566
= 9718 10058
refl 9712
law 10060
subst 10059 168 9468 9890 10061
subst 9720 10026 9905 10057 10062
subst 9720 9905 9729 10025 10063
subst 9720 9729 9721 9903 10064
subst 9720 9721 3407 9726 10065
subst 9719 9712 3407 10066 10061
* 5025 1
= 10068 9592
= 1 9715
= 9715 1
* 360 358
* 10072 3407
* 322 320
* 10074 5025
* 1 5025
= 10075 10076
* 322 1
= 10078 9649
spec 66 360 1787
spec 10079 358 10080
refl 10073
law 10082
subst 10077 10072 3407 10081 10083
= 1 10075
* 10074 1
* 322 1052
= 10086 10087
* 283 5
* 10089 1
* 283 59
= 10090 10091
all 10092
spec 86 360 1787
spec 10093 358 10094
spec 10088 3407 10095
subst 10085 10073 9713 10096 10083
subst 10071 10073 9533 10084 10097
refl 9713
law 10099
subst 10070 9713 9533 10098 10100
refl 9534
law 10102
subst 10069 9533 9713 10101 10103
subst 9717 3407 9712 10067 10104
* 9566 1
* 3972 10106
* 9718 10078
= 10107 10108
* 4018 59
* 283 1
* 1049 10111
= 10110 10112
all 10113
* 5627 59
* 2124 70
= 10115 10116
all 10117
all 10118
spec 841 168 1787
spec 10119 360 10120
spec 10114 3422 10121
spec 10109 9575 10122
subst 9711 9714 9534 10105 10123
refl 9596
law 10125
subst 9710 9596 9534 10124 10126
refl 9590
law 10128
subst 9709 9534 9596 10127 10129
subst 9595 9598 9581 9707 10130
+ 9587 1
= 9588 10132
refl 9586
law 10134
subst 10133 9532 9535 1787 10135
subst 9589 9590 9581 10131 10136
+ 9568 1
* 5026 10138
+ 9587 9685
= 10139 10140
* 9556 8
+ 9557 9691
= 10142 10143
all 10144
spec 74 3408 1787
spec 10145 9576 10146
spec 10141 1 10147
subst 9584 9586 9581 10137 10148
mp 9582 9583 10149
intro 10150
mp 9574 9578 10151
intro 10152
mp 9565 1787 10153
intro 10154
gen 10155
mp 9538 9554 10156
intro 10157
dne 10158
mp 9531 1787 10159
intro 10160
gen 10161
mp 9451 9522 10162
intro 10163
dne 10164
mp 9448 1787 10165
intro 10166
gen 10167
mp 864 1787 10168
intro 10169
dne 10170
intro 10171
intro 10172
intro 10173
intro 10174
gen 10175
gen 10176
gen 10177
gen 10178
mp 887 9438 10179
intro 10180
* 7510 69
= 10182 1
* 112 83
* 112 69
* 127 10185
= 10186 1
* 112 7844
* 146 148
= 1 10189
spec 9788 70 9789
refl 837
law 10192
subst 10190 837 10188 10191 10193
= 10186 7387
= 10185 1
* 17 148
= 1 10197
= 10197 1
= 10197 70
refl 7844
law 10201
subst 10200 70 8876 9000 10202
subst 10199 9381 9244 9402 10203
subst 10198 7844 9244 10204 10202
* 17 64
= 9758 1
* 1 69
= 9767 59
refl 10208
law 10210
subst 10209 69 7539 9149 10211
* 8876 5
spec 8992 5 8993
* 70 5
= 9779 8876
refl 10215
law 10217
subst 10216 70 8876 9000 10218
= 1 9779
spec 8975 5 9005
subst 10220 10215 10206 10221 10218
subst 10207 10215 10213 10219 10222
subst 10207 10213 10208 10214 10223
subst 10207 10208 9244 10212 10224
= 10185 741
refl 83
law 10227
subst 10226 59 64 8968 10228
subst 10196 10206 9244 10225 10229
subst 10196 9244 7844 10205 10230
refl 10184
law 10232
subst 10195 83 7844 10231 10233
subst 10187 10188 837 10194 10234
spec 8247 59 8250
subst 10183 10184 837 10235 10236
gen 10237
gen 10238
gen 10239
gen 10240
mp 842 10181 10241
intro 10242
spec 824 1 1787
mp 732 10244 1787
* 168 1
* 17 8873
s 10247
= 10246 10248
imp 10249 89
all 10250
imp 10251 89
s 59
* 6 10253
= 10254 828
spec 10250 10253 1787
s 64
* 193 10257
* 1 1
* 1 10259
s 10260
= 10258 10261
subst 3663 5 193 1787 3665
* 6 5
s 10264
* 1625 10265
= 10266 1
+ 10259 10260
+ 10259 10268
+ 10259 10269
+ 1 10270
+ 1 10271
+ 1 10272
+ 51 10273
+ 51 10274
* 193 193
* 193 10276
s 10277
* 6 6
* 6 10279
s 10280
= 1 10281
= 10281 1
+ 10274 51
+ 826 827
+ 826 10285
+ 826 10286
+ 5 10287
+ 5 10288
+ 5 10289
+ 51 10290
+ 10291 51
= 10292 1
+ 10273 51
+ 51 10294
+ 10290 51
+ 51 10296
= 10297 719
= 10296 1
+ 51 10272
+ 1 10300
spec 8376 10272 8378
+ 10272 51
+ 1 10303
+ 10289 51
+ 5 10305
= 10306 8
= 10305 1
+ 51 10271
+ 1 10309
spec 8376 10271 8378
+ 10271 51
+ 1 10312
+ 10288 51
+ 5 10314
= 10315 8
= 10314 1
+ 51 10270
+ 1 10318
spec 8376 10270 8378
+ 10270 51
+ 1 10321
+ 10287 51
+ 5 10323
= 10324 8
= 10323 1
+ 51 10269
+ 10259 10327
+ 826 719
+ 826 1
+ 51 10330
= 10329 10331
+ 8873 8
+ 8873 1
+ 5 10334
= 10333 10335
all 10336
spec 34 10259 1787
spec 10337 51 10338
spec 10332 10269 10339
+ 10269 51
+ 10259 10341
+ 10286 51
+ 826 10343
= 10344 10330
= 10343 1
+ 51 10268
+ 10259 10347
spec 10332 10268 10339
+ 10268 51
+ 10259 10350
+ 10285 51
+ 826 10352
= 10353 10330
= 10352 1
+ 51 10260
+ 10259 10356
spec 10332 10260 10339
+ 10260 51
+ 10259 10359
+ 827 51
+ 826 10361
= 10362 10330
+ 827 1
+ 1 827
= 10364 10365
spec 15 10260 1787
spec 10366 51 10367
refl 10360
law 10369
subst 10363 10359 10356 10368 10370
+ 10285 1
+ 826 10364
= 10372 10373
+ 8873 5
+ 10375 1
= 10376 10333
all 10377
spec 23 10259 1787
spec 10378 10260 10379
spec 10374 51 10380
subst 10355 10360 10357 10371 10381
subst 10355 10357 10347 10358 10382
refl 10351
law 10384
subst 10354 10350 10347 10383 10385
+ 10286 1
+ 826 10372
= 10387 10388
spec 10378 10268 10379
spec 10389 51 10390
subst 10346 10351 10348 10386 10391
subst 10346 10348 10327 10349 10392
refl 10342
law 10394
subst 10345 10341 10327 10393 10395
+ 10287 1
+ 826 10387
= 10397 10398
spec 10378 10269 10379
spec 10399 51 10400
subst 10326 10342 10328 10396 10401
subst 10326 10328 10318 10340 10402
refl 10322
law 10404
subst 10325 10321 10318 10403 10405
+ 10288 1
+ 5 10397
= 10407 10408
spec 22 10270 6825
spec 10409 51 10410
subst 10317 10322 10319 10406 10411
subst 10317 10319 10309 10320 10412
refl 10313
law 10414
subst 10316 10312 10309 10413 10415
+ 10289 1
+ 5 10407
= 10417 10418
spec 22 10271 6825
spec 10419 51 10420
subst 10308 10313 10310 10416 10421
subst 10308 10310 10300 10311 10422
refl 10304
law 10424
subst 10307 10303 10300 10423 10425
+ 10290 1
+ 5 10417
= 10427 10428
spec 22 10272 6825
spec 10429 51 10430
subst 10299 10304 10301 10426 10431
subst 10299 10301 10274 10302 10432
refl 10295
law 10434
subst 10298 10294 10274 10433 10435
+ 10291 1
+ 51 10427
= 10437 10438
spec 8923 10273 8924
spec 10439 51 10440
subst 10293 10295 10275 10436 10441
s 10274
= 1 10292
+ 10274 0
s 10445
+ 10291 0
s 10447
= 10448 193
add0 10274
law 10450
refl 10446
law 10452
subst 10449 10445 10274 10451 10453
addS 10274 0
law 10455
subst 10293 10446 10443 10454 10456
refl 10284
law 10458
subst 10444 10284 10443 10457 10459
= 10281 193
= 10280 1
+ 1 10259
+ 1 10463
+ 51 10464
* 719 10465
+ 5 826
+ 5 10467
+ 51 10468
* 7042 10469
= 10470 1
+ 1 10269
+ 10465 10472
+ 5 10286
+ 10469 10474
= 10475 1
+ 10464 10472
+ 51 10477
+ 10468 10474
+ 51 10479
= 10480 719
= 10479 1
+ 10463 10472
+ 1 10483
+ 10467 10474
+ 5 10485
= 10486 8
= 10485 1
+ 10259 10472
+ 1 10489
+ 826 10474
+ 5 10491
= 10492 8
+ 826 8
+ 5 10330
= 10494 10495
spec 10337 1 10338
spec 10496 10269 10497
refl 10490
law 10499
subst 10493 10489 10271 10498 10500
+ 10467 1
= 10502 10495
spec 22 10259 6825
spec 10503 10472 10504
subst 10488 10490 10272 10501 10505
refl 10484
law 10507
subst 10487 10483 10272 10506 10508
+ 10468 1
+ 5 10502
= 10510 10511
spec 22 10463 6825
spec 10512 10472 10513
subst 10482 10484 10273 10509 10514
refl 10478
law 10516
subst 10481 10477 10273 10515 10517
+ 10469 1
+ 51 10510
= 10519 10520
spec 8923 10464 8924
spec 10521 10472 10522
subst 10476 10478 10274 10518 10523
* 51 10465
* 1 10465
+ 10525 10526
* 51 10469
* 5 10469
+ 10528 10529
= 10530 1
+ 10465 10526
+ 10469 10529
= 10533 10519
= 10529 1
* 1 10464
+ 52 10536
* 5 10468
+ 6876 10538
= 10539 1
+ 1 10536
+ 5 10538
= 10542 8
= 10538 1
* 1 10463
+ 10259 10545
* 5 10467
+ 826 10547
= 10548 10330
* 5 8
+ 826 59
= 10550 10551
spec 73 1 6930
spec 10552 10259 10553
refl 10546
law 10555
subst 10549 10545 10268 10554 10556
spec 10552 10463 10553
subst 10544 10546 10269 10557 10558
refl 10541
law 10560
subst 10543 10536 10269 10559 10561
+ 1 10538
= 10539 10563
refl 10537
law 10565
subst 10564 52 1 2563 10566
subst 10540 10541 10472 10562 10567
spec 6944 10464 6945
subst 10535 10537 10472 10568 10569
refl 10532
law 10571
subst 10534 10526 10472 10570 10572
+ 1 10529
= 10530 10574
= 10528 1
* 51 10464
+ 9048 10577
* 51 10468
+ 9048 10579
= 10580 1
+ 51 10577
+ 51 10579
= 10583 719
= 10579 1
* 51 10463
+ 55 10586
* 51 10467
+ 223 10588
= 10589 1
+ 1 10586
+ 5 10588
= 10592 8
= 10588 1
* 51 10259
+ 55 10595
* 51 826
+ 223 10597
= 10598 1
+ 1 10595
+ 5 10597
= 10601 8
spec 56 10259 1787
refl 10600
law 10604
subst 10602 10595 10259 10603 10605
+ 1 10597
= 10598 10607
refl 10596
law 10609
subst 10608 55 1 2565 10610
subst 10599 10600 10463 10606 10611
spec 8344 1 8345
spec 8343 10259 10613
subst 10594 10596 10463 10612 10614
refl 10591
law 10616
subst 10593 10586 10463 10615 10617
+ 1 10588
= 10589 10619
refl 10587
law 10621
subst 10620 55 1 2565 10622
subst 10590 10591 10464 10618 10623
spec 8343 10463 10613
subst 10585 10587 10464 10624 10625
refl 10582
law 10627
subst 10584 10577 10464 10626 10628
+ 1 10579
= 10580 10630
refl 10578
law 10632
subst 10631 9048 51 9063 10633
subst 10581 10582 10465 10629 10634
spec 9070 10464 9071
subst 10576 10578 10465 10635 10636
refl 10527
law 10638
subst 10575 10525 10465 10637 10639
subst 10531 10532 10473 10573 10640
spec 7046 1 7047
spec 7045 10465 10642
subst 10471 10527 10473 10641 10643
subst 10471 10473 10274 10524 10644
* 719 10276
* 7042 10279
= 10647 7043
= 10279 1
* 719 719
* 7042 7042
= 10651 1
+ 719 10463
spec 8922 10463 9509
* 1 719
+ 9068 10655
* 51 7042
* 5 7042
+ 10657 10658
= 10659 1
+ 719 10655
+ 7042 10658
= 10662 8921
= 10658 1
+ 52 10259
+ 6876 826
+ 1 826
= 10666 10667
refl 10665
law 10669
subst 10668 52 1 2563 10670
spec 6944 1 6945
subst 10664 10665 10463 10671 10672
refl 10661
law 10674
subst 10663 10655 10463 10673 10675
+ 1 10658
= 10659 10677
= 10657 1
+ 9048 223
= 10680 1
+ 51 55
+ 51 223
= 10683 719
refl 10682
law 10685
subst 10684 55 1 2565 10686
+ 1 223
= 10680 10688
refl 9069
law 10690
subst 10689 9048 51 9063 10691
subst 10681 10682 719 10687 10692
spec 9070 1 9071
subst 10679 9069 719 10693 10694
refl 10656
law 10696
subst 10678 9068 719 10695 10697
subst 10660 10661 10653 10676 10698
spec 7045 719 10642
subst 10652 10656 10653 10699 10700
subst 10652 10653 10465 10654 10701
* 719 193
* 7042 6
= 10704 7043
refl 10703
law 10706
subst 10705 193 719 1884 10707
* 1 6
= 10279 10709
refl 10276
law 10711
subst 10710 193 719 1884 10712
subst 10649 10703 10650 10708 10713
subst 10649 10650 10465 10702 10714
refl 10646
law 10716
subst 10648 10276 10465 10715 10717
* 1 10279
= 10280 10719
refl 10277
law 10721
subst 10720 193 719 1884 10722
subst 10462 10646 10466 10718 10723
subst 10462 10466 10274 10645 10724
refl 10278
law 10726
subst 10461 10277 10274 10725 10727
subst 10283 10443 10284 10460 10728
subst 10283 10284 10275 10442 10729
subst 10282 10278 10275 10730 10727
+ 51 719
+ 51 10463
* 10732 10733
+ 51 7042
+ 51 10467
* 10735 10736
= 10737 1
+ 1 10472
+ 51 10739
+ 10733 10740
+ 5 10474
+ 51 10742
+ 10736 10743
= 10744 1
+ 10463 10740
+ 51 10746
+ 10467 10743
+ 51 10748
= 10749 719
= 10748 1
+ 10259 10740
+ 1 10752
+ 826 10743
+ 5 10754
= 10755 8
= 10754 1
+ 10259 10739
+ 51 10758
+ 826 10742
+ 51 10760
= 10761 719
= 10760 1
spec 10496 10472 10497
subst 10763 10490 10272 10501 10764
refl 10759
law 10766
subst 10762 10758 10272 10765 10767
spec 10332 10739 10339
subst 10757 10759 10300 10768 10769
refl 10753
law 10771
subst 10756 10752 10300 10770 10772
spec 10503 10740 10504
subst 10751 10753 10301 10773 10774
subst 10751 10301 10274 10302 10775
refl 10747
law 10777
subst 10750 10746 10274 10776 10778
+ 10736 1
+ 51 10502
= 10780 10781
spec 8923 10463 8924
spec 10782 10740 10783
subst 10745 10747 10275 10779 10784
* 51 10733
* 719 10733
+ 10786 10787
* 51 10736
* 7042 10736
+ 10789 10790
= 10791 1
+ 10733 10787
+ 10736 10790
= 10794 10780
= 10790 1
+ 1 10268
+ 10733 10797
+ 5 10285
+ 10736 10799
= 10800 1
+ 10463 10797
+ 51 10802
+ 10467 10799
+ 51 10804
= 10805 719
= 10804 1
+ 10259 10797
+ 1 10808
+ 826 10799
+ 5 10810
= 10811 8
spec 10496 10268 10497
refl 10809
law 10814
subst 10812 10808 10472 10813 10815
spec 10503 10797 10504
subst 10807 10809 10739 10816 10817
refl 10803
law 10819
subst 10806 10802 10739 10818 10820
spec 10782 10797 10783
subst 10801 10803 10740 10821 10822
* 1 10733
+ 10786 10824
* 5 10736
+ 10789 10826
= 10827 1
+ 10733 10824
+ 10736 10826
= 10830 10780
= 10826 1
+ 52 10545
+ 6876 10547
= 10834 1
+ 1 10545
+ 5 10547
= 10837 8
refl 10836
law 10839
subst 10838 10545 10268 10554 10840
+ 1 10547
= 10834 10842
refl 10833
law 10844
subst 10843 52 1 2563 10845
subst 10835 10836 10797 10841 10846
spec 6944 10463 6945
subst 10832 10833 10797 10847 10848
refl 10829
law 10850
subst 10831 10824 10797 10849 10851
+ 1 10826
= 10827 10853
= 10789 1
+ 9048 10586
+ 9048 10588
= 10857 1
+ 51 10586
+ 51 10588
= 10860 719
refl 10859
law 10862
subst 10861 10586 10463 10615 10863
= 10857 10619
refl 10856
law 10866
subst 10865 9048 51 9063 10867
subst 10858 10859 10733 10864 10868
spec 9070 10463 9071
subst 10855 10856 10733 10869 10870
refl 10825
law 10872
subst 10854 10786 10733 10871 10873
subst 10828 10829 10798 10852 10874
spec 7045 10733 10642
subst 10796 10825 10798 10875 10876
subst 10796 10798 10740 10823 10877
refl 10793
law 10879
subst 10795 10787 10740 10878 10880
+ 1 10790
= 10791 10882
refl 10788
law 10884
subst 10883 10786 10733 10871 10885
subst 10792 10793 10741 10881 10886
* 10735 1
+ 55 7043
= 10888 10889
spec 7046 719 7047
spec 10890 10733 10891
subst 10738 10788 10741 10887 10892
subst 10738 10741 10275 10785 10893
* 193 1
s 10895
* 10732 10896
* 10735 10265
= 10898 10888
= 10265 1
+ 10463 51
+ 10467 51
= 10902 1
+ 51 10259
+ 1 10904
spec 8376 10259 8378
+ 10259 51
+ 1 10907
+ 826 51
+ 5 10909
= 10910 8
= 10330 10667
spec 15 10259 1787
spec 10912 51 10913
refl 10908
law 10915
subst 10911 10907 10904 10914 10916
spec 10503 51 10504
subst 10903 10908 10905 10917 10918
subst 10903 10905 10733 10906 10919
s 10463
= 1 10902
+ 10463 0
s 10923
+ 10467 0
s 10925
= 10926 193
add0 10463
law 10928
refl 10924
law 10930
subst 10927 10923 10463 10929 10931
addS 10463 0
law 10933
subst 10903 10924 10921 10932 10934
refl 10901
law 10936
subst 10922 10901 10921 10935 10937
= 10265 193
= 10264 1
* 719 1
* 7042 5
= 10942 1
+ 55 10259
+ 223 826
= 10945 10667
refl 10944
law 10947
subst 10946 55 1 2565 10948
spec 7045 1 10642
subst 10943 10944 10463 10949 10950
= 10264 64
refl 10895
law 10953
subst 10952 193 719 1884 10954
subst 10940 10941 10463 10951 10955
refl 10896
law 10957
subst 10939 10895 10463 10956 10958
subst 10900 10921 10901 10938 10959
subst 10900 10901 10733 10920 10960
refl 10897
law 10962
subst 10899 10896 10733 10961 10963
* 1 10265
= 10266 10965
s 193
= 1625 1
+ 719 51
+ 7042 51
= 10970 1
+ 51 1862
+ 51 1865
= 10973 719
refl 10972
law 10975
subst 10974 1862 719 1864 10976
spec 8922 51 9509
subst 10971 10972 10732 10977 10978
s 719
= 1 10970
+ 719 0
s 10982
+ 7042 0
s 10984
= 10985 193
add0 719
law 10987
refl 10983
law 10989
subst 10986 10982 719 10988 10990
addS 719 0
law 10992
subst 10971 10983 10980 10991 10993
refl 10969
law 10995
subst 10981 10969 10980 10994 10996
= 1625 193
refl 10967
law 10999
subst 10998 193 719 1884 11000
subst 10968 10980 10969 10997 11001
subst 10968 10969 10732 10979 11002
* 10967 10896
refl 11004
law 11005
subst 10966 10967 10732 11003 11006
subst 10267 10897 10734 10964 11007
subst 10267 10734 10275 10894 11008
subst 10267 10275 10278 10731 11009
subst 10262 193 5 10263 11010
mp 10255 10256 11011
intro 11012
mp 10252 1787 11013
intro 11014
gen 11015
mp 196 10245 11016
intro 11017
dne 11018
intro 11019
gen 11020
mp 834 10243 11021
intro 11022
spec 198 1 1787
= 0 1
imp 11025 89
imp 732 11026
spec 189 0 1787
spec 11027 1 11028
mp 732 11029 1787
subst 5635 1 0 1787 5757
mp 11025 11030 11031
intro 11032
mp 192 11024 11033
intro 11034
gen 11035
mp 825 11023 11036
intro 11037
imp 812 89
all 11039
= 5420 17
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
imp 1097 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
* 193 5
spec 802 11051 1787
spec 11050 17 11052
imp 1105 89
all 11054
imp 11055 89
spec 11054 1 1787
imp 5427 1105
* 867 1
+ 11059 5
= 11060 360
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 3096 11065
imp 11066 89
imp 11067 3105
all 11068
= 805 322
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
imp 248 11074
imp 11075 89
= 322 250
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
imp 248 11081
imp 11082 89
imp 11076 11083
all 11084
all 11085
spec 816 112 1787
spec 11086 17 11087
spec 11069 5 11088
spec 11058 1 11089
mp 812 11090 1787
mp 257 11057 11091
intro 11092
mp 11056 1787 11093
intro 11094
gen 11095
mp 11040 11053 11096
intro 11097
dne 11098
gen 11099
gen 11100
gen 11101
mp 823 11038 11102
intro 11103
mp 811 1787 5566
intro 11105
dne 11106
mp 248 1787 11107
mp 809 1787 1787
intro 11109
intro 11110
mp 811 1787 11111
intro 11112
dne 11113
spec 950 1 1787
= 219 1
= 1 5579
subst 11117 805 127 1787 5590
subst 11116 805 250 5591 11118
mp 251 11115 11119
intro 11120
mp 952 1787 11121
intro 11122
gen 11123
mp 808 11114 11124
intro 11125
dne 11126
mp 254 11108 11127
intro 11128
intro 11129
gen 11130
gen 11131
gen 11132
gen 11133
mp 817 11104 11134
intro 11135
= 791 168
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
imp 789 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 801 11146
all 11147
= 7 168
imp 11149 89
all 11150
imp 11151 89
+ 10246 5
= 11153 0
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
imp 11152 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
ind 801
+ 58 0
= 11165 0
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
imp 723 11170
imp 11171 89
spec 11161 0 1787
mp 723 1787 9453
* 193 0
+ 11175 0
= 11176 0
spec 11167 0 1787
* 6 0
+ 11179 0
= 11180 1
mul0 193
law 11182
add0 11175
law 11184
subst 11181 11175 0 11183 11185
mp 11177 11178 11186
intro 11187
mp 11169 11174 11188
intro 11189
mp 11172 11173 11190
intro 11191
mp 11163 11164 11192
+ 1052 5
= 11194 358
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
imp 8541 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
mp 795 1787 1787
intro 11205
intro 11206
mp 797 1787 11207
intro 11208
dne 11209
+ 5631 5
= 11211 320
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
imp 8632 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
= 6 358
imp 11222 89
= 1793 320
imp 11224 89
all 11225
imp 11226 89
+ 1052 168
= 11228 358
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
imp 11227 11233
imp 11234 89
spec 11219 6 1787
imp 9483 89
= 2034 5
imp 11238 89
all 11239
imp 11240 89
imp 11237 11241
imp 3393 11242
spec 210 6 1787
spec 11243 358 11244
mp 4736 11245 1787
mp 11223 11246 1787
mp 11227 1787 11247
+ 790 6
= 11249 168
spec 11230 1 1787
+ 1049 168
= 11252 1
s 791
s 5613
= 11255 193
refl 11254
law 11257
subst 11256 791 17 1787 11258
addS 790 5
law 11260
subst 11253 11254 168 11259 11261
mp 11250 11251 11262
intro 11263
mp 11232 11248 11264
intro 11265
mp 11235 11236 11266
intro 11267
mp 11221 1787 11268
intro 11269
+ 1052 0
= 11271 358
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
imp 6390 11276
imp 11277 89
spec 11219 0 1787
spec 723 112 1787
mp 6390 1787 11280
* 358 193
+ 11282 0
= 11283 168
spec 11273 193 1787
+ 6062 0
= 11286 1
+ 790 358
= 5903 1
+ 64 1
+ 64 168
= 11290 11291
= 1 320
= 1 168
refl 6
law 11295
subst 11294 6 358 1787 11296
refl 358
law 11298
subst 11293 358 6 11297 11299
+ 58 6
refl 11301
law 11302
subst 11292 6 358 11300 11303
subst 11289 11249 168 11262 11304
mulS 358 1
law 11306
add0 11282
law 11308
subst 11287 11282 11288 11307 11309
subst 11287 11288 168 11305 11310
mp 11284 11285 11311
intro 11312
mp 11275 11281 11313
intro 11314
mp 11278 11279 11315
intro 11316
mp 11221 1787 11317
intro 11318
mp 11223 11270 11319
intro 11320
dne 11321
mp 11221 1787 11322
intro 11323
gen 11324
mp 794 11210 11325
intro 11326
dne 11327
intro 11328
mp 797 1787 5792
intro 11330
dne 11331
mp 789 11329 11332
mp 11204 1787 11333
intro 11334
gen 11335
mp 800 1787 11336
intro 11337
dne 11338
intro 11339
gen 11340
mp 11148 11193 11341
gen 11342
mp 803 11136 11343
intro 11344
= 8 358
imp 11346 89
all 11347
imp 11348 89
imp 11349 771
imp 732 11350
all 11351
imp 11352 775
imp 11353 89
imp 11354 89
imp 732 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 783 11360
all 11361
imp 1763 771
imp 732 11363
all 11364
imp 11365 200
imp 11366 89
imp 11367 89
imp 732 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
ind 783
= 59 168
imp 11375 89
all 11376
imp 11377 89
imp 1763 11378
imp 732 11379
all 11380
imp 102 89
imp 11381 11382
imp 11383 89
imp 11384 89
imp 723 11385
imp 11386 89
spec 11371 193 1787
spec 181 0 1787
imp 108 732
imp 728 11390
all 11391
spec 125 51 1787
spec 11392 1 11393
spec 11391 0 11394
mp 732 11395 1787
mp 1763 11396 1787
mp 1709 11389 11397
intro 11398
dne 11399
intro 11400
intro 11401
gen 11402
mp 11381 1787 11403
mp 102 11404 5402
intro 11405
mp 11384 11174 11406
intro 11407
mp 11387 11388 11408
intro 11409
mp 11373 11374 11410
= 8 320
imp 11412 89
all 11413
imp 11414 89
imp 11415 771
imp 732 11416
all 11417
imp 1116 89
imp 11418 11419
imp 11420 89
imp 11421 89
imp 732 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
* 5 168
= 719 11428
imp 11429 89
all 11430
imp 11431 89
* 17 358
= 59 11433
imp 11434 89
all 11435
imp 11436 89
imp 11349 11437
imp 732 11438
all 11439
= 113 11428
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
imp 11440 11445
imp 11446 89
imp 11447 89
imp 11432 11448
imp 11449 89
spec 11425 10709 1787
spec 739 1 1787
spec 738 6 11452
mp 732 11453 1787
spec 723 5 1787
mp 1802 11454 11455
mp 11432 1787 11456
imp 11294 89
= 70 112
imp 11459 89
all 11460
imp 11461 89
= 70 148
imp 11463 89
all 11464
imp 11465 89
imp 11462 11466
spec 752 1 1787
spec 751 5 11468
spec 11467 168 11469
imp 850 902
imp 732 11471
spec 11472 1 1787
mp 732 11473 1787
spec 754 17 8755
spec 209 168 6168
mp 11349 11476 1787
mp 11458 11477 1787
mp 789 11475 11478
mp 767 11474 11479
mp 771 11470 11480
mp 11437 1787 11481
intro 11482
= 64 11428
spec 11435 5 1787
= 8876 11433
subst 5635 1 168 1787 5757
* 1 358
= 790 11488
spec 66 168 1787
spec 11489 5 11490
subst 11486 168 1 11487 11491
mp 11484 11485 11492
intro 11493
mp 11437 1787 11494
intro 11495
mp 11458 11483 11496
intro 11497
dne 11498
intro 11499
intro 11500
gen 11501
mp 11440 1787 11502
= 8 11428
imp 11504 89
all 11505
imp 11506 89
spec 4518 1 4519
spec 6335 10709 11508
mp 121 11509 1787
spec 762 1 1787
spec 761 6 11511
mp 1802 11512 11455
mp 11507 11510 11513
mp 11444 11503 11514
intro 11515
mp 11447 11457 11516
intro 11517
mp 11450 11451 11518
intro 11519
intro 11520
mp 121 1787 1787
intro 11522
intro 11523
mp 776 1787 11524
intro 11525
dne 11526
mp 121 11521 11527
intro 11528
mp 774 1787 1787
intro 11530
intro 11531
mp 776 1787 11532
intro 11533
dne 11534
mp 774 11529 11535
intro 11536
mp 777 1787 1787
intro 11538
intro 11539
mp 779 1787 11540
intro 11541
dne 11542
mp 777 11537 11543
intro 11544
mp 779 1787 4693
intro 11546
dne 11547
mp 732 11545 11548
intro 11549
mp 780 11550 1787
mp 11427 1787 11551
intro 11552
gen 11553
mp 782 1787 11554
intro 11555
dne 11556
intro 11557
gen 11558
mp 11362 11411 11559
gen 11560
mp 785 11345 11561
intro 11562
+ 6879 1
= 11564 69
imp 11565 89
all 11566
imp 11567 89
= 25 6879
imp 11569 89
all 11570
imp 11571 89
= 113 7728
imp 11573 89
all 11574
imp 11575 89
+ 7728 1
= 11577 5
imp 11578 89
all 11579
imp 11580 89
imp 11581 121
imp 11576 11582
spec 6336 6876 6337
spec 11583 59 11584
= 5 6876
spec 6175 6876 6176
= 1 6879
refl 6876
law 11589
subst 11588 6876 5 6902 11590
mp 11586 11587 11591
mp 11572 11585 11592
= 11577 148
imp 11594 89
all 11595
imp 11596 89
imp 732 11597
imp 8563 11598
= 147 7739
imp 11600 89
all 11601
imp 11602 89
imp 108 11603
imp 6386 11604
all 11605
= 4257 112
imp 11607 89
all 11608
imp 11609 89
* 219 17
+ 11611 1
= 11612 148
imp 11613 89
all 11614
imp 11615 89
imp 108 11616
imp 11610 11617
all 11618
all 11619
spec 157 5 1787
spec 11620 5 11621
spec 11606 51 11622
spec 11599 1 11623
mp 4728 11624 4730
mp 732 11625 1787
mp 11568 11593 11626
intro 11627
gen 11628
gen 11629
mp 763 11563 11630
intro 11631
+ 9485 1
= 11633 1865
imp 11634 89
all 11635
imp 11636 89
= 7607 18
imp 11638 89
all 11639
imp 11640 89
imp 11641 6333
all 11642
spec 166 5 1787
spec 11643 1 11644
spec 164 51 11645
= 169 1865
imp 11647 89
all 11648
imp 11649 89
= 11633 168
imp 11651 89
all 11652
imp 11653 89
+ 7891 1
= 11655 358
imp 11656 89
all 11657
imp 11658 89
= 11655 5
imp 11660 89
all 11661
imp 11662 89
imp 3393 11663
imp 11659 11664
+ 7055 1
= 11666 17
imp 11667 89
all 11668
imp 11669 89
= 11666 5
imp 11671 89
all 11672
imp 11673 89
imp 108 11674
imp 11670 11675
all 11676
spec 125 1865 1787
spec 11677 6 11678
spec 11665 1862 11679
= 1865 6
imp 9487 11663
spec 110 1865 1787
spec 11682 6 11683
subst 11294 6 7042 9502 11296
subst 9487 7042 6 11685 9484
mp 11681 11684 11686
mp 11654 11680 11687
= 7 1865
imp 11689 89
all 11690
imp 11691 89
= 359 168
imp 11693 89
all 11694
imp 11695 89
imp 186 3393
imp 11696 11697
spec 4783 193 4784
spec 11698 1862 11699
mp 173 11700 1787
= 193 1862
imp 1861 186
spec 110 193 1787
spec 11703 1862 11704
subst 1866 1862 719 1864 1882
subst 1861 719 1862 11706 1884
mp 11702 11705 11707
mp 11692 11701 11708
mp 11650 11688 11709
mp 11637 11646 11710
intro 11711
gen 11712
gen 11713
mp 756 11632 11714
intro 11715
= 7387 835
imp 11717 89
all 11718
imp 11719 89
* 112 64
= 11721 69
spec 11718 64 1787
* 127 7539
= 11724 1
* 741 5
* 7739 17
= 11727 8876
refl 11726
law 11729
subst 11728 741 17 1787 11730
= 1 11727
spec 8248 1 8249
spec 7774 5 11733
subst 11732 11726 11721 11734 11730
subst 11725 11726 69 11731 11735
mp 11722 11723 11736
intro 11737
mp 11720 1787 11738
intro 11739
gen 11740
mp 744 1787 11741
intro 11742
dne 11743
intro 11744
gen 11745
gen 11746
gen 11747
mp 753 11716 11748
intro 11749
+ 9048 1
= 11751 69
imp 11752 89
all 11753
imp 11754 89
= 719 9048
imp 11756 89
all 11757
imp 11758 89
= 11751 5
imp 11760 89
all 11761
imp 11762 89
imp 11763 732
imp 11759 11764
spec 11392 9048 11393
spec 11765 59 11766
= 51 9048
= 51 1
imp 11769 732
spec 110 51 1787
spec 11770 9048 11771
= 1 9048
refl 9048
law 11774
subst 11773 9048 51 9063 11775
mp 11768 11772 11776
mp 11759 11767 11777
= 11751 148
imp 11779 89
all 11780
imp 11781 89
imp 732 11782
imp 979 11783
= 6401 7739
imp 11785 89
all 11786
imp 11787 89
imp 108 11788
imp 846 11789
all 11790
spec 6416 5 6417
spec 11791 51 11792
spec 11784 1 11793
mp 728 11794 1787
mp 732 11795 1787
mp 11755 11778 11796
intro 11797
intro 11798
gen 11799
gen 11800
mp 740 11750 11801
intro 11802
imp 97 723
spec 175 0 1787
spec 11804 1 11805
mp 97 11806 8523
gen 11807
mp 724 11803 11808
intro 11809
= 51 230
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
imp 228 11815
imp 11816 89
= 51 250
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
imp 248 11822
imp 11823 89
= 51 269
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
imp 267 11829
imp 11830 89
imp 11824 11831
imp 703 11832
all 11833
all 11834
imp 11817 89
imp 11835 11836
imp 11837 89
imp 11838 89
imp 11817 11839
imp 11840 89
imp 11841 89
all 11842
imp 11843 89
spec 716 51 1787
s 9048
= 222 11846
imp 11847 89
all 11848
imp 11849 89
* 1 11846
+ 11851 51
= 51 11852
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 11850 11857
imp 11858 89
* 168 51
s 11860
= 7 11861
imp 11862 89
all 11863
imp 11864 89
* 1 11861
+ 11866 5
= 51 11867
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 11865 11872
imp 11873 89
* 261 51
s 11875
= 260 11876
imp 11877 89
all 11878
imp 11879 89
* 1 11876
+ 11881 258
= 51 11882
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
imp 11880 11887
imp 11888 89
imp 11874 11889
imp 703 11890
all 11891
all 11892
imp 11859 89
imp 11893 11894
imp 11895 89
imp 11896 89
imp 11859 11897
imp 11898 89
spec 11842 51 1787
+ 221 0
= 11901 11846
spec 11848 0 1787
= 11901 1
+ 51 51
= 1 11846
= 11846 1
= 1 11905
= 11905 1
+ 51 0
s 11910
= 11911 193
add0 51
law 11913
refl 11911
law 11915
subst 11912 11910 51 11914 11916
addS 51 0
law 11918
subst 11909 11911 221 11917 11919
refl 11905
law 11921
subst 11908 11905 221 11920 11922
= 11846 193
refl 11846
law 11925
subst 11924 9048 51 9063 11926
subst 11907 221 11905 11923 11927
subst 11906 11846 11905 11928 11926
+ 11905 0
add0 11905
law 11931
= 11901 1868
refl 11901
law 11934
subst 11933 221 11905 11923 11935
subst 11904 11930 11905 11932 11936
subst 11904 11905 11846 11929 11937
mp 11902 11903 11938
intro 11939
mp 11850 1787 11940
* 0 11846
+ 11942 51
= 51 11943
spec 11854 0 1787
= 1 11943
= 11943 1
+ 0 51
spec 3 51 1787
= 11943 1862
= 11942 1
* 0 11905
spec 49 11905 1787
= 11942 48
refl 11942
law 11955
subst 11954 11846 11905 11928 11956
subst 11951 11952 0 11953 11957
refl 11943
law 11959
subst 11950 11942 0 11958 11960
subst 11947 11948 51 11949 11961
subst 11946 11943 51 11962 11960
mp 11944 11945 11963
intro 11964
mp 11856 11941 11965
intro 11966
mp 11859 1787 11967
mp 11893 1787 4796
mp 11859 11969 11967
intro 11970
mp 11896 11968 11971
intro 11972
mp 11899 11900 11973
intro 11974
mp 11844 11845 11975
intro 11976
mp 718 11810 11977
intro 11978
intro 1787
mp 699 11979 11980
intro 11981
refl 0
law 11983
intro 11984
mp 217 1787 11985
spec 4783 1 4784
spec 8517 5 11987
mp 186 11988 1787
mp 204 11989 1787
mp 4769 4770 11990
intro 11991
dne 11992
intro 11993
mp 415 11986 11994
intro 11995
intro 11996
gen 11997
gen 11998
mp 421 11982 11999
intro 12000
spec 3629 1 3630
mp 108 12002 1787
mp 187 12003 1787
mp 186 11988 12004
mp 204 12005 1787
mp 4769 4770 12006
intro 12007
dne 12008
intro 12009
intro 12010
gen 12011
gen 12012
mp 215 12001 12013
intro 12014
mp 192 11024 1787
spec 423 1 1787
+ 320 5
= 12018 1
= 1 133
refl 135
law 12021
subst 12020 135 17 1787 12022
subst 6693 17 135 12023 6700
= 12018 128
+ 51 4525
+ 112 193
+ 127 6
= 1 12028
= 12028 1
+ 112 719
+ 127 7042
= 12032 1
+ 51 113
+ 51 4341
= 12035 719
spec 7280 1 7281
refl 12034
law 12038
subst 12036 113 4525 12037 12039
+ 127 719
+ 51 128
= 12041 12042
spec 7292 51 7293
spec 12043 1 12044
subst 12033 12034 12026 12040 12045
= 12028 128
refl 12027
law 12048
subst 12047 193 719 1884 12049
subst 12030 12031 12026 12046 12050
subst 12029 12027 12026 12051 12049
+ 1565 1
+ 1939 5
= 12054 1
+ 1939 1
= 12056 12042
spec 8923 112 8924
spec 12057 1 12058
subst 12055 12034 12026 12040 12059
= 12018 13
refl 359
law 12062
subst 12061 358 1565 7909 12063
subst 12019 12053 12026 12060 12064
subst 12019 12026 12027 12052 12065
subst 12025 193 5 10263 12066
subst 12019 135 17 12024 12067
mp 8512 12017 12068
intro 12069
mp 425 1787 12070
intro 12071
gen 12072
mp 196 12016 12073
intro 12074
dne 12075
mp 8515 1787 12076
intro 12077
= 112 1
= 112 113
= 1 7895
refl 9488
law 12082
subst 12081 9488 17 9880 12083
subst 12080 0 1 11031 12084
subst 12079 25 5 1787 12085
mp 37 1787 12086
intro 12087
dne 12088
mp 8515 1787 12089
intro 12090
mp 192 12078 12091
intro 12092
dne 12093
mp 8515 1787 12094
intro 12095
gen 12096
mp 107 1787 12097
intro 12098
dne 12099
intro 12100
intro 12101
gen 12102
gen 12103
mp 211 12015 12104
intro 12105
imp 186 89
= 8 168
imp 12108 89
all 12109
imp 12110 89
imp 12107 12111
all 12112
imp 206 12113
all 12114
imp 97 89
imp 12116 1763
all 12117
ind 206
mp 97 1787 8523
intro 12120
dne 12121
intro 12122
gen 12123
mp 12118 12119 12124
= 25 358
imp 12126 89
all 12127
imp 12128 89
spec 175 1 1787
spec 174 17 12130
imp 11419 850
spec 12132 1 1787
= 321 6
imp 12134 89
all 12135
imp 12136 89
imp 1116 12137
spec 175 17 1787
spec 12138 1 12139
mp 121 12140 1787
subst 4780 193 5 10263 12141
mp 8515 1787 12142
intro 12143
mp 775 12133 12144
mp 767 12131 12145
subst 11415 193 5 10263 12146
mp 12129 1787 12147
intro 12148
gen 12149
mp 196 12016 12150
intro 12151
dne 12152
mp 12111 1787 12153
intro 12154
spec 97 6 1787
subst 11349 0 1 11031 12156
mp 12111 1787 12157
intro 12158
mp 192 12155 12159
intro 12160
dne 12161
intro 12162
gen 12163
intro 12164
gen 12165
mp 12115 12125 12166
mp 207 12106 12167
intro 12168
imp 1631 89
= 6 193
imp 12171 89
all 12172
imp 12173 89
imp 12170 12174
imp 198 12175
all 12176
imp 216 89
= 0 193
imp 12179 89
all 12180
imp 12181 89
imp 12178 12182
ind 198
mp 216 1787 11984
intro 12185
dne 12186
intro 12187
mp 12183 12184 12188
= 193 193
spec 12172 1 1787
mp 12190 12191 1886
intro 12192
intro 12193
intro 12194
gen 12195
mp 12177 12189 12196
mp 199 12169 12197
intro 12198
spec 110 1 1787
spec 109 5 12200
subst 3663 5 1 1787 3665
mp 5635 12201 12202
mp 204 11989 12203
mp 4769 4770 12204
intro 12205
intro 12206
gen 12207
gen 12208
mp 190 12199 12209
intro 12210
nz 1
law 12212
+ 5 193
= 12214 1870
+ 1 6
= 12216 1868
= 6 0
imp 12217 12218
+ 1 168
= 12220 13
= 168 5
imp 12221 12222
all 12223
spec 46 193 1787
spec 12224 0 12225
spec 12219 5 12226
+ 17 6
= 12228 1
= 1 9488
refl 1870
law 12231
subst 12230 1870 5 9492 12232
subst 9467 5 1870 12233 1787
+ 17 7042
= 12235 1
+ 17 719
= 12237 9477
spec 7133 51 7134
spec 12238 1 12239
subst 12236 8375 9464 9475 12240
= 12228 25
refl 12214
law 12243
subst 12242 193 719 1884 12244
subst 12229 8374 9464 12241 12245
subst 12229 9464 7 9507 12246
subst 12229 7 1870 12234 12247
mp 12215 12227 12248
mp 1631 12213 12249
mp 89 1787 12250
intro 12251
gen 12252
mp 179 1787 12253
intro 12254
dne 12255
intro 12256
gen 12257
mp 182 12211 12258
intro 12259
spec 11694 1 1787
+ 358 5
= 12262 193
= 1 135
refl 25
law 12265
subst 12264 25 5 1787 12266
subst 3663 5 25 12267 3665
= 12262 1
+ 51 42
s 25
s 135
= 1 12272
= 12272 1
+ 42 51
+ 5 112
+ 12276 51
= 12277 1
+ 1 9468
spec 8376 17 8378
+ 1 9485
+ 5 7891
= 12282 8
refl 12281
law 12284
subst 12283 9485 9468 9875 12285
+ 12276 1
= 12287 7131
spec 22 17 6825
spec 12288 51 12289
subst 12278 12281 12279 12286 12290
subst 12278 12279 12270 12280 12291
s 42
= 1 12277
+ 42 0
s 12295
+ 12276 0
s 12297
= 12298 193
add0 42
law 12300
refl 12296
law 12302
subst 12299 12295 42 12301 12303
addS 42 0
law 12305
subst 12278 12296 12293 12304 12306
refl 12275
law 12308
subst 12294 12275 12293 12307 12309
= 12272 193
spec 4526 1 4527
refl 12271
law 12313
subst 12311 25 42 12312 12314
subst 12274 12293 12275 12310 12315
subst 12274 12275 12270 12292 12316
subst 12273 12271 12270 12317 12314
+ 1565 5
= 12319 1
+ 51 135
= 12321 719
refl 9477
law 12323
subst 12322 25 42 12312 12324
= 12053 12034
spec 8923 17 8924
spec 12326 1 12327
subst 12320 9477 12270 12325 12328
= 12262 13
refl 169
law 12331
subst 12330 168 9468 9890 12332
subst 12269 9476 12270 12329 12333
subst 12269 12270 12271 12318 12334
subst 12263 25 5 12268 12335
mp 170 12261 12336
intro 12337
mp 11696 1787 12338
intro 12339
gen 12340
mp 107 1787 12341
intro 12342
dne 12343
intro 12344
gen 12345
gen 12346
mp 176 12260 12347
intro 12348
spec 130 1 1787
+ 113 5
= 12351 18
= 7607 113
= 4341 112
imp 12353 12354
= 4209 8
= 4208 5
imp 12356 12357
all 12358
spec 40 113 1787
spec 12359 17 12360
spec 12355 5 12361
+ 4341 17
= 12363 1
+ 1 12276
+ 133 5
= 1 12366
= 12366 1
+ 17 127
+ 12369 5
= 12370 1
+ 5 4525
spec 32 112 7149
+ 17 4341
= 12374 25
refl 7131
law 12376
subst 12375 113 4525 12037 12377
+ 12369 1
+ 17 128
= 12379 12380
spec 6782 112 6783
spec 12381 1 12382
subst 12371 7131 12372 12378 12383
subst 12371 12372 12365 12373 12384
= 12366 13
spec 7280 5 7281
refl 159
law 12388
subst 12386 135 12276 12387 12389
subst 12368 12287 12365 12385 12390
subst 12367 159 12365 12391 12389
+ 4525 5
+ 5 127
+ 12394 17
= 12395 1
+ 1 135
+ 5 133
= 12398 8
refl 12397
law 12400
subst 12399 135 12276 12387 12401
+ 12394 1
= 12403 7301
spec 22 112 6825
spec 12404 5 12405
subst 12396 12397 12365 12402 12406
= 12363 42
refl 12351
law 12409
subst 12408 113 4525 12037 12410
subst 12364 12393 12365 12407 12411
subst 12364 12365 159 12392 12412
subst 12364 159 18 1787 12413
mp 12352 12362 12414
mp 114 12350 12415
intro 12416
mp 132 1787 12417
intro 12418
gen 12419
mp 162 1787 12420
intro 12421
dne 12422
intro 12423
gen 12424
gen 12425
gen 12426
mp 167 12349 12427
intro 12428
* 219 112
+ 12430 1
= 12431 146
imp 12432 89
all 12433
imp 12434 89
* 360 127
+ 12436 1
= 12437 12430
imp 12438 89
all 12439
imp 12440 89
+ 7515 7387
+ 12430 12442
= 12443 146
spec 12439 12442 1787
+ 7540 64
+ 12436 12446
= 12447 8032
= 1 6662
refl 961
law 12450
subst 12449 961 127 1787 12451
subst 5581 127 961 12452 5583
* 6662 5
+ 7540 12454
+ 12436 12455
* 6662 1
= 12456 12457
= 1 4341
refl 113
law 12460
subst 12459 113 17 1787 12461
subst 6693 17 113 12462 6700
= 12456 1
+ 7515 7655
+ 6706 12465
+ 64 12466
* 961 113
* 6662 4341
= 1 12469
= 12469 1
+ 5 219
* 12472 4525
+ 17 360
* 12474 12394
= 12475 1
+ 64 7515
+ 6706 7655
+ 12477 12478
+ 7539 7540
* 127 360
+ 6725 12481
+ 12480 12482
= 12483 1
+ 7515 12478
+ 64 12485
+ 7540 12482
+ 7539 12487
= 12488 7558
+ 7540 6752
+ 6725 8908
= 12490 12491
spec 9934 6706 9935
spec 12492 7655 12493
refl 12486
law 12495
subst 12489 12485 12466 12494 12496
+ 12480 1
+ 7539 8908
= 12498 12499
spec 7675 7515 7676
spec 12500 12478 12501
subst 12484 12486 12467 12497 12502
* 5 4525
* 219 4525
+ 12504 12505
* 17 12394
* 360 12394
+ 12507 12508
= 12509 1
+ 12477 12505
+ 12480 12508
= 12512 12498
= 12508 1
+ 7039 12430
+ 7360 12436
= 12516 1
+ 6706 12430
+ 6725 12436
= 12519 6752
spec 7367 112 7368
refl 12518
law 12522
subst 12520 12430 7655 12521 12523
+ 1 12436
= 12516 12525
refl 12515
law 12527
subst 12526 7039 6706 7369 12528
subst 12517 12518 12478 12524 12529
* 360 8
+ 7360 7366
= 12531 12532
* 322 8
* 322 5
+ 12535 10078
= 12534 12536
all 12537
spec 74 219 1787
spec 12538 1 12539
spec 12533 112 12540
subst 12514 12515 12478 12530 12541
refl 12511
law 12543
subst 12513 12505 12478 12542 12544
+ 1 12508
= 12509 12546
= 12507 1
+ 59 7515
+ 69 7540
= 12550 9754
refl 12549
law 12552
subst 12551 59 64 8968 12553
spec 6893 1 6894
spec 72 112 12555
subst 12548 12549 12477 12554 12556
refl 12506
law 12558
subst 12547 12504 12477 12557 12559
subst 12510 12511 12479 12545 12560
* 12474 1
+ 70 7366
= 12562 12563
* 135 1
+ 741 59
= 12565 12566
all 12567
spec 80 5 1787
spec 12568 219 12569
spec 12564 4525 12570
subst 12476 12506 12479 12561 12571
subst 12476 12479 12467 12503 12572
* 12472 113
* 12474 4341
= 12575 12562
refl 12574
law 12577
subst 12576 113 4525 12037 12578
* 1 4341
= 12469 12580
spec 6986 5 6987
refl 12468
law 12583
subst 12581 961 12472 12582 12584
subst 12471 12574 12473 12579 12585
subst 12471 12473 12467 12573 12586
subst 12470 12468 12467 12587 12584
+ 6706 7515
+ 64 12589
+ 7655 12590
+ 6725 7540
+ 7539 12592
+ 12481 12593
= 12594 1
+ 7655 12589
+ 64 12596
+ 12481 12592
+ 7539 12598
= 12599 7558
= 12598 1
+ 7655 7515
+ 6706 12602
+ 12481 7540
+ 6725 12604
= 12605 6752
+ 12481 1
+ 1 12481
= 12607 12608
spec 15 7655 1787
spec 12609 7515 12610
refl 12603
law 12612
subst 12606 12602 12465 12611 12613
+ 12481 6752
+ 6725 12607
= 12615 12616
* 219 322
+ 12618 8
+ 12618 1
+ 5 12620
= 12619 12621
all 12622
spec 34 7655 1787
spec 12623 6706 12624
spec 12617 7515 12625
subst 12601 12603 12466 12614 12626
refl 12597
law 12628
subst 12600 12596 12466 12627 12629
+ 12481 7558
+ 7539 12607
= 12631 12632
spec 12623 64 12624
spec 12633 12589 12634
subst 12595 12597 12467 12630 12635
* 961 1
+ 7515 12637
+ 7655 12638
+ 12481 12455
= 12640 12607
= 12455 1
+ 64 6706
+ 7515 12643
+ 7539 6725
+ 7540 12645
= 12646 1
+ 7515 6706
+ 64 12648
+ 7540 6725
+ 7539 12650
= 12651 7558
spec 9755 6706 9756
refl 12649
law 12654
subst 12652 12648 12589 12653 12655
+ 7540 7558
= 12657 12499
spec 9934 64 9935
spec 12658 6706 12659
subst 12647 12649 12590 12656 12660
= 12455 8908
= 12454 1
* 12472 1
* 12474 5
= 12665 1
+ 59 7039
+ 69 7360
= 12668 1
+ 64 7039
+ 7539 7360
= 12671 7558
refl 12670
law 12673
subst 12672 7039 6706 7369 12674
= 12668 7373
refl 12667
law 12677
subst 12676 59 64 8968 12678
subst 12669 12670 12643 12675 12679
spec 12564 1 12570
subst 12666 12667 12643 12680 12681
= 12454 64
refl 12637
law 12684
subst 12683 961 12472 12582 12685
subst 12663 12664 12643 12682 12686
refl 12638
law 12688
subst 12662 12637 12643 12687 12689
subst 12642 12644 12590 12661 12690
refl 12639
law 12692
subst 12641 12638 12590 12691 12693
+ 1 12455
= 12456 12695
+ 12430 12638
refl 12697
law 12698
subst 12696 12430 7655 12521 12699
subst 12464 12639 12591 12694 12700
subst 12464 12591 12467 12636 12701
subst 12464 12467 12468 12588 12702
subst 12458 113 17 12463 12703
subst 12448 961 127 12453 12704
mp 12444 12445 12705
intro 12706
mp 12441 1787 12707
intro 12708
gen 12709
mp 116 1787 12710
intro 12711
dne 12712
mp 12435 1787 12713
intro 12714
gen 12715
mp 131 1787 12716
intro 12717
dne 12718
intro 12719
intro 12720
gen 12721
gen 12722
gen 12723
gen 12724
mp 158 12429 12725
intro 12726
+ 1295 1
= 12728 133
imp 12729 89
all 12730
imp 12731 89
+ 2794 1
= 12733 1295
imp 12734 89
all 12735
imp 12736 89
+ 1295 8
= 12738 133
spec 12735 8 1787
+ 2794 18
= 12741 4525
+ 6662 1
= 12741 12743
= 12741 1
+ 112 219
+ 5 12746
+ 1 12747
+ 961 113
+ 6662 4341
= 1 12750
= 12750 1
+ 12472 4525
+ 12474 12394
= 12754 1
+ 1 12746
+ 5 12756
spec 32 12746 7149
+ 219 4525
+ 5 12759
+ 360 12394
+ 17 12761
= 12762 25
= 12761 1
+ 1 1295
+ 5 2794
= 12766 8
spec 6986 112 6987
refl 12765
law 12769
subst 12767 1295 12746 12768 12770
+ 360 8
+ 5 1352
= 12772 12773
+ 322 8
+ 5 2589
= 12775 12776
all 12777
spec 34 219 1787
spec 12778 1 12779
spec 12774 112 12780
subst 12764 12765 12756 12771 12781
refl 12760
law 12783
subst 12763 12759 12756 12782 12784
+ 12474 1
+ 17 1352
= 12786 12787
spec 6782 219 6783
spec 12788 4525 12789
subst 12755 12760 12757 12785 12790
subst 12755 12757 12748 12758 12791
+ 12472 113
+ 12474 4341
= 12794 12786
refl 12793
law 12796
subst 12795 113 4525 12037 12797
+ 1 4341
= 12750 12799
refl 12749
law 12801
subst 12800 961 12472 12582 12802
subst 12752 12793 12753 12798 12803
subst 12752 12753 12748 12792 12804
subst 12751 12749 12748 12805 12802
+ 12746 13
+ 127 360
+ 12808 6834
= 12809 1
+ 1 12472
+ 112 12811
+ 5 12474
+ 127 12813
= 12814 1
+ 112 12472
+ 1 12816
+ 127 12474
+ 5 12818
= 12819 8
+ 127 25
= 12821 12380
spec 7292 5 7293
spec 12822 219 12823
refl 12817
law 12825
subst 12820 12816 12747 12824 12826
spec 7302 12472 7303
subst 12815 12817 12748 12827 12828
+ 219 13
+ 112 12830
+ 360 6834
+ 127 12832
= 12833 128
= 12832 1
+ 1 961
+ 5 6662
= 12837 8
refl 12836
law 12839
subst 12838 961 12472 12582 12840
spec 12774 5 12780
subst 12835 12836 12811 12841 12842
refl 12831
law 12844
subst 12834 12830 12811 12843 12845
+ 12808 1
+ 127 1352
= 12847 12848
+ 961 1
= 12850 7289
all 12851
spec 23 112 1787
spec 12852 219 12853
spec 12849 13 12854
subst 12810 12831 12812 12846 12855
subst 12810 12812 12748 12829 12856
+ 12746 8
+ 12808 18
= 12859 12847
refl 12858
law 12861
subst 12860 8 13 7091 12862
+ 1 18
= 12741 12864
refl 12738
law 12866
subst 12865 1295 12746 12768 12867
subst 12745 12858 12807 12863 12868
subst 12745 12807 12748 12857 12869
subst 12745 12748 12749 12806 12870
subst 12744 113 17 12463 12871
subst 12742 961 127 12453 12872
mp 12739 12740 12873
intro 12874
mp 12737 1787 12875
intro 12876
gen 12877
mp 116 1787 12878
intro 12879
dne 12880
mp 12732 1787 12881
intro 12882
gen 12883
mp 131 1787 12884
intro 12885
dne 12886
intro 12887
intro 12888
gen 12889
gen 12890
gen 12891
gen 12892
mp 145 12727 12893
intro 12894
= 7300 17
spec 11608 8 1787
+ 219 18
= 12898 1
= 12898 13
= 1 4208
subst 12901 4341 112 1787 4348
refl 112
law 12903
subst 8710 112 4341 12902 12904
+ 1 12394
+ 4208 5
= 1 12907
= 12907 1
+ 4522 5
= 12910 1
+ 5 5615
spec 32 127 7149
+ 17 961
= 12914 25
spec 7056 1 7057
refl 7301
law 12917
subst 12915 128 5615 12916 12918
+ 4522 1
+ 17 4257
= 12920 12921
spec 6782 127 6783
spec 12922 1 12923
subst 12911 7301 12912 12919 12924
subst 12911 12912 12906 12913 12925
= 12907 13
spec 7056 5 7057
refl 7607
law 12929
subst 12927 4341 12394 12928 12930
subst 12909 12403 12906 12926 12931
subst 12908 7607 12906 12932 12930
+ 127 13
+ 219 6834
= 12935 1
+ 5 4208
= 12937 8
refl 12799
law 12939
subst 12938 4341 12394 12928 12940
all 12774
spec 34 127 1787
spec 12942 1 12943
spec 7291 5 12944
subst 12936 12799 12906 12941 12945
= 12898 4257
refl 7300
law 12948
subst 12947 8 13 7091 12949
subst 12899 12934 12906 12946 12950
subst 12899 12906 7607 12933 12951
subst 12900 4341 112 12905 12952
subst 12899 113 17 12463 12953
mp 12896 12897 12954
intro 12955
mp 11610 1787 12956
intro 12957
gen 12958
mp 116 1787 12959
intro 12960
dne 12961
mp 6333 1787 12962
intro 12963
gen 12964
mp 116 1787 12965
intro 12966
dne 12967
intro 12968
intro 12969
gen 12970
gen 12971
gen 12972
mp 126 12895 12973
intro 12974
= 1870 1
spec 106 0 1787
= 9488 1
subst 12978 5 1 1787 9492
mp 12976 12977 12979
intro 12980
intro 12981
gen 12982
gen 12983
mp 111 12975 12984
intro 12985
= 1862 193
spec 100 51 1787
subst 1867 719 193 1887 1864
mp 12987 12988 12989
intro 12990
gen 12991
mp 103 12986 12992
intro 12993
spec 95 1 1787
spec 3 1 1787
mp 3 12995 12996
intro 12997
gen 12998
mp 98 12994 12999
intro 13000
= 1868 1
spec 90 0 1787
mp 13002 13003 1874
intro 13004
gen 13005
mp 93 13001 13006
intro 13007
* 69 193
* 5 193
* 17 13010
= 13009 13011
imp 84 13012
all 13013
* 1 0
* 5 13015
= 389 13016
ind 84
* 69 0
= 13019 1
* 5 0
* 17 0
= 13022 70
= 1 13021
mul0 1
law 13025
refl 13015
law 13027
subst 13024 13015 0 13026 13028
refl 13021
law 13030
subst 13023 0 13015 13029 13031
= 1 13022
mul0 5
law 13034
subst 13033 13021 0 13035 13031
subst 11025 13021 13016 13032 13036
mul0 59
law 13038
subst 13020 0 13016 13037 13039
mp 13017 13018 13040
* 835 6
= 13042 1
+ 82 69
* 835 5
+ 13045 835
= 13046 1
+ 83 69
+ 10185 835
= 13049 1
+ 59 5
* 17 13051
+ 69 17
* 112 13053
= 13054 741
* 17 6
= 1 13056
mulS 5 1
law 13058
refl 13010
law 13060
subst 13057 13010 13051 13059 13061
refl 13052
law 13063
subst 13055 13051 13010 13062 13064
= 1 13054
+ 69 1
* 112 13067
+ 10185 741
= 13068 13069
spec 7742 59 7743
spec 13070 5 13071
subst 13066 13052 13048 13072 13064
subst 13050 13052 13011 13065 13073
= 13046 9273
refl 13044
law 13076
subst 13075 82 83 1787 13077
subst 13047 13048 13011 13074 13078
mulS 69 1
law 13080
subst 13043 13044 13011 13079 13081
intro 13082
gen 13083
mp 13014 13041 13084
gen 13085
gen 13086
mp 87 13008 13087
intro 13088
+ 112 17
* 13090 5
= 13091 1
* 1 18
* 5 13090
= 13094 1
+ 8876 64
+ 7515 7539
= 13097 1
+ 70 64
+ 148 7539
+ 148 1
= 13100 13101
spec 66 1 1787
spec 65 5 13103
refl 13099
law 13105
subst 13102 64 59 13104 13106
+ 1 7539
= 13097 13108
spec 65 17 13103
refl 13096
law 13111
subst 13109 8876 70 13110 13112
subst 13098 13099 77 13107 13113
* 5 113
+ 7515 59
= 13115 13116
spec 73 17 6930
spec 13117 5 13118
subst 13095 13096 77 13114 13119
* 13090 1
* 1 13090
= 13121 13122
spec 66 18 1787
spec 13123 1 13124
subst 13092 13093 77 13120 13125
gen 13126
gen 13127
gen 13128
mp 81 13089 13129
intro 13130
* 17 12214
* 17 193
+ 69 13133
= 13132 13134
imp 72 13135
all 13136
* 5 1868
+ 59 13021
= 13138 13139
ind 72
* 17 1870
= 13142 1
= 69 1
+ 59 0
+ 69 0
= 13146 13067
refl 13145
law 13148
subst 13147 0 13021 13036 13149
= 1 13146
add0 59
law 13152
subst 13151 13145 59 13153 13149
subst 13144 13145 13139 13150 13154
= 13142 70
refl 13138
law 13157
subst 13156 1868 1 1874 13158
subst 13143 59 13139 13155 13159
mp 13140 13141 13160
* 112 12228
= 13162 1
* 17 9
s 18
* 112 13165
= 13166 1
+ 68 17
* 112 18
+ 13169 112
= 13170 1
+ 71 17
+ 835 148
+ 13173 112
= 13174 1
+ 70 17
+ 69 13176
+ 148 112
+ 835 13178
+ 835 1
= 13179 13180
* 112 6
= 1 13182
mulS 17 1
law 13184
refl 13133
law 13186
subst 13183 13133 13176 13185 13187
refl 13177
law 13189
subst 13181 13176 13133 13188 13190
+ 13173 1
+ 835 13101
= 13192 13193
+ 7510 5
+ 13195 1
+ 7510 8
= 13196 13197
all 13198
spec 23 69 1787
spec 13199 70 13200
spec 13194 17 13201
subst 13175 13177 13134 13191 13202
= 13170 4525
refl 13168
law 13205
subst 13204 68 71 1787 13206
subst 13171 13172 13134 13203 13207
mulS 17 8
law 13209
subst 13167 13168 13134 13208 13210
= 13162 741
addS 5 1
law 13213
refl 13132
law 13215
subst 13212 12214 9 13214 13216
subst 13163 13164 13134 13211 13217
intro 13218
gen 13219
mp 13137 13161 13220
gen 13221
gen 13222
mp 75 13131 13223
intro 13224
= 13010 11051
imp 65 13226
all 13227
= 13015 48
ind 65
= 13021 1
* 0 5
= 1 13232
spec 49 1 1787
refl 48
law 13235
subst 13233 48 0 13234 13236
subst 13231 0 48 13237 13026
mp 13229 13230 13238
= 13056 1
= 13053 1
+ 64 5
= 1 3645
spec 62 1 1787
spec 61 5 13244
refl 11051
law 13246
subst 13243 11051 13242 13245 13247
= 13053 42
refl 13051
law 13250
subst 13249 59 64 1787 13251
subst 13241 13242 11051 13248 13252
subst 13240 13051 11051 13253 13059
intro 13254
gen 13255
mp 13228 13239 13256
gen 13257
mp 67 13225 13258
intro 13259
* 6 193
+ 13010 193
= 13261 13262
imp 61 13263
all 13264
+ 13015 0
= 11175 13266
ind 61
= 11179 1
+ 13021 0
= 1 13270
add0 13015
law 13272
refl 13266
law 13274
subst 13271 13266 13015 13273 13275
subst 11025 13015 13266 13276 13029
subst 13269 0 13266 13277 11183
mp 13267 13268 13278
* 168 6
= 13280 1
+ 258 168
= 13282 1
+ 60 6
+ 69 5
+ 13285 168
= 13286 1
+ 60 5
s 13288
+ 13285 17
s 13290
= 13291 1
+ 13051 1
s 13293
+ 13053 5
s 13295
= 13296 1
+ 13051 193
+ 13053 6
= 13299 12216
refl 13298
law 13301
subst 13300 13051 13010 13062 13302
= 1 13299
addS 13051 1
law 13305
subst 13304 13298 13294 13306 13302
subst 13297 13298 13262 13303 13307
= 13291 193
+ 13285 1
+ 13067 5
= 13310 13311
+ 931 1
+ 13180 5
= 13313 13314
all 13315
spec 29 59 1787
spec 13316 1 13317
spec 13312 5 13318
refl 13289
law 13320
subst 13309 13288 13293 13319 13321
subst 13292 13294 13262 13308 13322
addS 60 5
law 13324
subst 13287 13289 13262 13323 13325
= 13282 12220
subst 13327 58 60 1787 11303
subst 13283 13284 13262 13326 13328
mulS 6 1
law 13330
subst 13281 11301 13262 13329 13331
intro 13332
gen 13333
mp 13265 13279 13334
gen 13335
mp 63 13260 13336
intro 13337
* 51 193
= 13339 193
imp 56 13340
all 13341
* 51 0
= 13343 0
ind 56
mul0 51
law 13346
mp 13344 13345 13347
* 51 6
= 13349 1
+ 55 51
+ 223 51
= 13352 1
+ 55 0
s 13354
+ 223 0
s 13356
= 13357 1
s 55
= 224 193
refl 13359
law 13361
subst 13360 55 1 1787 13362
= 13357 193
add0 55
law 13365
refl 13355
law 13367
subst 13364 13354 55 13366 13368
subst 13358 13359 193 13363 13369
addS 55 0
law 13371
subst 13353 13355 193 13370 13372
mulS 51 1
law 13374
subst 13350 13351 193 13373 13375
intro 13376
gen 13377
mp 13342 13348 13378
mp 57 13338 13379
intro 13380
= 6876 1
+ 13015 1
+ 13021 5
= 13384 1
= 13384 13
refl 13383
law 13387
subst 13386 13015 0 13026 13388
subst 13385 2 1 12996 13389
mulS 1 0
law 13391
subst 13382 13383 1 13390 13392
gen 13393
mp 54 13381 13394
intro 13395
* 0 193
= 13397 0
imp 49 13398
all 13399
* 0 0
= 13401 0
ind 49
mul0 0
law 13404
mp 13402 13403 13405
* 0 6
= 13407 1
+ 48 0
+ 13232 0
= 13410 1
add0 48
law 13412
subst 13411 48 0 1787 13413
mulS 0 1
law 13415
subst 13408 13409 0 13414 13416
intro 13417
gen 13418
mp 13400 13406 13419
mp 50 13396 13420
intro 13421
= 113 25
imp 13423 5612
= 128 8
= 127 5
imp 13425 13426
all 13427
spec 40 17 1787
spec 13428 5 13429
spec 13424 1 13430
= 135 1
= 12276 1
spec 14 5 1863
subst 13433 13 8 13434 1787
subst 13432 42 8 13435 12312
mp 36 13431 13436
intro 13437
gen 13438
gen 13439
gen 13440
mp 47 13422 13441
intro 13442
+ 17 193
= 13444 12214
imp 13445 37
imp 38 13446
all 13447
= 1870 1868
imp 13449 104
ind 38
subst 12978 1868 1 1874 1787
subst 3626 1870 1 13452 12233
intro 13453
mp 13450 13451 13454
= 12271 9
inj 25 8
law 13457
+ 112 6
= 13459 1
subst 13460 12214 9 13214 1787
= 1 13459
addS 17 1
law 13463
refl 13444
law 13465
subst 13462 13444 12271 13464 13466
subst 12274 13444 9 13461 13467
mp 13456 13458 13468
mp 36 1787 13469
intro 13470
intro 13471
gen 13472
mp 13448 13455 13473
gen 13474
gen 13475
mp 41 13443 13476
intro 13477
+ 112 18
= 13479 1
+ 13090 5
= 13481 1
+ 6834 1
+ 17 112
+ 13484 1
= 13485 7585
spec 6782 17 6783
spec 13486 1 13487
= 13481 13
spec 4526 5 4527
refl 19
law 13491
subst 13489 18 6834 13490 13492
subst 13482 13483 31 13488 13493
= 1 13481
+ 13090 1
= 13496 7584
spec 7609 5 7610
spec 13497 1 13498
subst 13495 19 20 13499 13492
subst 13480 19 31 13494 13500
gen 13501
gen 13502
gen 13503
mp 35 13478 13504
intro 13505
+ 17 13
+ 135 17
= 1 13508
spec 7609 1 7610
spec 6781 5 13510
refl 26
law 13512
subst 13509 26 13507 13511 13513
= 13479 113
refl 20
law 13516
subst 13515 8 13 7091 13517
subst 13480 13507 26 13514 13518
subst 13482 20 26 13519 13499
gen 13520
gen 13521
gen 13522
mp 30 13506 13523
intro 13524
+ 18 193
+ 17 12214
= 13526 13527
imp 21 13528
all 13529
+ 8 0
+ 5 1868
= 13531 13532
ind 21
+ 18 0
= 13535 1
= 18 25
= 1 1870
refl 1868
law 13539
subst 13538 1868 1 1874 13540
refl 8
law 13542
subst 13537 1 1868 13541 13543
add0 8
law 13545
subst 13536 8 13532 13544 13546
mp 13533 13534 13547
+ 13090 6
= 13549 1
s 19
s 13481
= 13552 1
s 20
s 13479
= 13555 1
+ 17 9
+ 112 13165
= 13558 113
= 1 12228
subst 13560 12214 9 13214 12244
refl 13557
law 13562
subst 13559 9 12214 13561 13563
= 1 13558
addS 17 8
law 13566
subst 13565 13557 13554 13567 13563
subst 13556 13557 13527 13564 13568
= 13552 193
refl 13551
law 13571
subst 13570 19 20 1787 13572
subst 13553 13554 13527 13569 13573
addS 18 1
law 13575
subst 13550 13551 13527 13574 13576
intro 13577
gen 13578
mp 13530 13548 13579
gen 13580
gen 13581
mp 24 13525 13582
intro 13583
= 12214 9459
imp 14 13585
all 13586
= 1868 2
ind 14
= 1 2113
refl 2
law 13591
subst 13590 2 1 12996 13592
subst 12976 1 2 13593 1874
mp 13588 13589 13594
= 13165 1
s 13
= 1 9462
spec 11 1 1787
spec 10 5 13599
subst 13598 9459 13597 13600 9513
= 13165 193
refl 9
law 13603
subst 13602 8 13 1787 13604
subst 13596 13597 9459 13601 13605
subst 12229 9 9459 13606 13214
intro 13607
gen 13608
mp 13587 13595 13609
gen 13610
mp 16 13584 13611
intro 13612
+ 6 193
s 12214
= 13614 13615
imp 10 13616
all 13617
+ 193 0
= 13619 1869
ind 10
+ 6 0
= 13622 1
subst 12171 1 1868 13541 1886
add0 193
law 13625
subst 13623 193 1869 13624 13626
mp 13620 13621 13627
+ 168 6
= 13629 1
s 7
s 9465
= 13632 1
s 9
s 13165
= 13635 193
refl 13634
law 13637
subst 13636 9 12214 13561 13638
= 13632 193
refl 13631
law 13641
subst 13640 7 9 1787 13642
subst 13633 13634 13615 13639 13643
addS 6 1
law 13645
subst 13630 13631 13615 13644 13646
intro 13647
gen 13648
mp 13618 13628 13649
gen 13650
mp 12 13613 13651
intro 13652
+ 0 193
= 13654 193
imp 3 13655
all 13656
+ 0 0
= 13658 0
ind 3
add0 0
law 13661
mp 13659 13660 13662
+ 0 6
= 13664 1
s 2
s 2113
= 13667 193
refl 13666
law 13669
subst 13668 2 1 1787 13670
addS 0 1
law 13672
subst 13665 13666 193 13671 13673
intro 13674
gen 13675
mp 13657 13663 13676
mp 4 13653 13677"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ n1)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1)) → False)) → False) → ((n2 + n3) = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = (Nat.succ n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * (n2 + n3)) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ 0)) → False)) → False) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((((Nat.succ 0) + n1) = n0) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ 0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n3 * n4) * n0) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ n1))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1))) → ((n2 + n3) = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * (n2 + n3)) = n5))))))))))))))))) → (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ 0))) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((((Nat.succ 0) + n1) = n0) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ 0))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + n3)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (((n3 * n4) * n0) = n2))))))))))))) :=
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
