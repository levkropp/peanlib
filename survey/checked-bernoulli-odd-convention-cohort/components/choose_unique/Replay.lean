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
= 2 11
imp 9 227
* 196 0
= 229 32
imp 230 6
imp 195 231
imp 232 6
imp 233 6
imp 157 234
imp 235 6
imp 236 6
imp 120 237
imp 238 6
imp 239 6
imp 22 240
imp 241 6
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
imp 248 6
all 249
imp 250 6
imp 251 6
all 252
imp 253 6
imp 18 254
imp 255 6
imp 228 256
imp 257 6
= 10 2
imp 258 259
imp 226 260
all 261
all 262
all 263
all 264"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
imp 186 89
imp 238 204
all 239
all 240
s 51
+ 242 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
= 169 0
imp 259 89
all 260
imp 261 89
* 168 112
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 127 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 168 5
s 278
+ 279 1
s 168
* 281 112
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
imp 258 89
imp 300 301
imp 302 89
imp 303 89
imp 258 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 6
imp 314 89
all 315
imp 316 89
all 317
= 313 17
imp 319 89
all 320
imp 321 89
= 313 5
imp 323 89
all 324
imp 325 89
= 313 69
imp 327 89
all 328
imp 329 89
imp 326 330
imp 322 331
all 332
all 333
* 112 1
= 335 17
imp 336 89
all 337
imp 338 89
= 335 69
imp 340 89
all 341
imp 342 89
imp 339 343
all 344
all 345
all 346
imp 173 108
all 348
all 349
= 25 69
imp 351 89
all 352
imp 353 89
imp 326 354
all 355
all 356
= 8 112
imp 358 89
all 359
imp 360 89
= 59 17
imp 362 89
all 363
imp 364 89
imp 361 365
imp 326 366
all 367
imp 121 89
imp 368 369
imp 370 89
imp 371 89
imp 326 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
s 112
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 17
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
* 264 1
+ 399 5
= 400 127
imp 401 89
all 402
imp 403 89
imp 404 89
imp 268 405
imp 406 89
imp 407 277
all 408
all 409
all 410
all 411
imp 277 89
all 413
imp 414 89
all 415
all 416
all 417
imp 326 197
all 419
* 5 5
* 5 421
s 422
= 58 423
imp 424 89
all 425
imp 426 89
imp 326 427
all 428
* 112 17
* 430 59
* 148 70
= 431 432
all 433
all 434
all 435
all 436
= 313 127
imp 438 89
all 439
imp 440 89
= 8 127
imp 442 89
all 443
imp 444 89
v n5
= 59 446
imp 447 89
all 448
imp 449 89
imp 445 450
imp 326 451
all 452
= 25 112
imp 454 89
all 455
imp 456 89
* 168 446
s 458
* 459 5
* 380 446
s 461
* 462 1
s 463
= 460 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 234 471
imp 457 472
imp 453 473
imp 441 474
all 475
all 476
all 477
all 478
s 70
* 5 480
+ 481 1
* 17 482
s 483
s 69
* 485 480
= 484 486
all 487
all 488
all 489
= 59 112
imp 491 89
all 492
imp 493 89
imp 204 494
imp 326 495
all 496
= 7 112
imp 498 89
all 499
imp 500 89
* 6 127
s 502
* 503 1
* 380 127
s 505
* 506 17
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 501 512
all 513
imp 514 89
all 515
imp 516 89
imp 497 517
imp 322 518
all 519
all 520
s 385
+ 430 5
* 522 523
+ 17 524
* 1 523
+ 526 17
* 527 380
+ 528 5
= 525 529
all 530
all 531
all 532
all 533
= 169 506
imp 535 89
all 536
imp 537 89
* 1 506
+ 539 17
= 446 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 506 1
= 548 5
imp 549 89
all 550
imp 551 89
+ 446 5
= 553 540
imp 554 89
all 555
imp 556 89
imp 557 89
imp 538 558
imp 559 89
imp 552 560
imp 547 561
all 562
all 563
all 564
all 565
all 566
= 313 112
imp 568 89
all 569
imp 570 89
= 59 127
imp 572 89
all 573
imp 574 89
imp 361 575
imp 326 576
all 577
= 5 540
imp 579 89
all 580
imp 581 89
imp 582 89
imp 538 583
imp 584 89
= 169 446
imp 586 89
all 587
imp 588 89
v n6
* 168 590
s 591
= 7 592
imp 593 89
all 594
imp 595 89
v n7
* 1 592
+ 598 5
= 597 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 596 604
imp 605 89
= 112 599
imp 607 89
all 608
imp 609 89
imp 610 89
imp 596 611
imp 612 89
imp 606 613
imp 589 614
all 615
all 616
imp 617 89
imp 585 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 361 623
imp 578 624
imp 571 625
all 626
all 627
all 628
all 629
imp 277 445
all 631
all 632
all 633
all 634
s 127
+ 636 1
s 446
= 637 638
imp 639 89
all 640
imp 641 89
* 636 5
+ 643 112
= 644 446
* 636 1
+ 646 17
= 647 446
imp 648 204
imp 645 649
imp 642 650
all 651
all 652
all 653
all 654
all 655
all 656
= 169 380
imp 658 89
all 659
imp 660 89
+ 385 17
= 662 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
= 386 127
imp 670 89
all 671
imp 672 89
imp 673 89
imp 384 674
imp 675 89
imp 676 104
imp 669 677
all 678
all 679
all 680
all 681
imp 277 407
all 683
all 684
all 685
all 686
= 7 506
imp 688 89
all 689
imp 690 89
+ 539 5
= 446 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 699 104
imp 547 700
all 701
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 606 725
imp 589 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 368 733
imp 326 734
all 735
all 736
all 737
all 738
+ 380 1
s 643
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 590
imp 755 89
all 756
imp 757 89
* 168 597
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 277
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 606
imp 589 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 446 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 606
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 297
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 258 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 590
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 297
all 853
all 854
* 636 112
s 856
+ 857 1
s 636
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 258 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 740 245
imp 894 89
all 895
imp 896 89
+ 250 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 300 906
imp 907 89
imp 908 89
imp 258 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 740 861
imp 921 89
all 922
imp 923 89
+ 866 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 855 933
imp 934 89
imp 935 89
imp 258 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 597
imp 945 89
all 946
imp 947 89
imp 948 297
all 949
all 950
* 638 5
s 952
= 740 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 847 326
all 990
all 991
= 637 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 258 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 597
+ 1022 1
= 1023 590
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 590 1
= 1030 597
imp 1031 89
all 1032
imp 1033 89
+ 798 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 297
all 1043
all 1044
+ 638 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 446
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 258 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 297
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 637 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 258 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 765
imp 1113 89
all 1114
imp 1115 89
imp 1116 297
all 1117
all 1118
* 848 5
s 1120
= 740 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 258 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 765
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 446 112
= 1177 590
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 297
all 1184
all 1185
s 798
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 446
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 258 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 297
all 1219
all 1220
s 765
* 1222 5
s 1223
= 637 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 258 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 740 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 457 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 637 112
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
hyp
= 113 127
imp 1308 89
all 1309
= 1046 5
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
= 8 446
imp 1316 89
all 1317
imp 1318 89
imp 1315 1319
spec 240 112 1307
spec 1320 17 1321
mp 1306 1322 1307
= 740 1224
imp 1324 89
all 1325
imp 1326 89
+ 1229 112
= 17 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1327 1333
imp 1334 89
imp 1335 89
imp 1221 1336
imp 1337 89
imp 1338 89
imp 258 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
spec 892 127 1307
= 112 17
= 127 112
imp 1146 89
all 1353
spec 892 17 1307
= 446 127
= 69 193
imp 1357 89
all 1358
= 59 0
imp 1360 89
spec 198 59 1307
= 0 59
= 0 1
imp 1364 89
imp 326 1365
spec 189 0 1307
spec 1366 59 1367
= 313 148
imp 1369 89
all 1370
imp 1371 89
imp 326 1372
imp 571 1373
spec 333 5 1307
spec 1374 1 1375
= 637 1189
imp 1377 89
all 1378
imp 1379 89
+ 1194 127
= 17 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1380 1386
imp 1387 89
imp 1388 89
imp 1186 1389
imp 1390 89
imp 1391 89
imp 258 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
= 169 1084
imp 1401 89
all 1402
imp 1403 89
imp 1404 297
all 1405
all 1406
s 1036
* 1408 5
s 1409
= 740 1410
imp 1411 89
all 1412
imp 1413 89
* 1 1410
+ 1415 112
= 17 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1414 1421
imp 1422 89
imp 1423 89
imp 1407 1424
imp 1425 89
imp 1426 89
imp 258 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 326
spec 991 590 1307
spec 1436 5 1437
mp 1400 1438 1307
mp 322 1376 1439
= 169 798
imp 1441 89
all 1442
imp 1443 89
imp 1444 297
all 1445
all 1446
* 1022 5
s 1448
= 740 1449
imp 1450 89
all 1451
imp 1452 89
* 1 1449
+ 1454 112
= 17 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 1453 1460
imp 1461 89
imp 1462 89
imp 1447 1463
imp 1464 89
imp 1465 89
imp 258 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 326
spec 991 112 1307
spec 1475 1 1476
mp 1146 1477 1307
mp 326 1440 1478
mp 330 1368 1479
= 1 69
refl 59
law 1482
subst 1481 59 0 1307 1483
mp 1363 1480 1484
intro 1485
mp 1361 1362 1486
= 590 446
* 590 193
* 446 193
= 1489 1490
* 597 193
= 1492 1489
= 597 590
imp 1493 1494
* 765 193
= 1496 221
= 765 5
imp 1497 1498
all 1499
spec 229 590 1307
spec 1500 446 1501
spec 1495 1 1502
* 597 1
* 590 1
= 1504 1505
* 597 430
= 1507 1
* 69 590
* 446 69
* 430 597
= 1511 1
= 127 1
* 69 446
* 430 590
= 1515 1
* 17 446
* 5 1517
* 590 430
= 1 1519
= 1519 1
* 5 17
* 446 1522
* 17 112
* 590 1524
= 1525 1
* 446 17
* 5 1527
* 590 112
* 17 1529
= 1530 70
* 1 590
= 1505 1532
spec 66 446 1307
spec 1533 17 1534
refl 1528
law 1536
subst 1531 1527 1517 1535 1537
* 5 446
* 1539 17
* 17 590
* 1541 1
* 17 1505
= 1542 1543
* 148 1
* 112 59
= 1545 1546
all 1547
spec 86 5 1307
spec 1548 446 1549
spec 1544 17 1550
* 446 5
* 1552 17
* 590 17
* 1554 112
* 1 112
= 1555 1556
spec 1533 5 1534
refl 1553
law 1559
subst 1557 1552 1539 1558 1560
= 1 1555
* 1554 1
* 590 70
= 1563 1564
* 597 5
* 1566 1
* 597 59
= 1567 1568
all 1569
spec 86 446 1307
spec 1570 5 1571
spec 1565 17 1572
subst 1562 1553 1523 1573 1560
subst 1526 1553 1540 1561 1574
subst 1526 1540 1528 1551 1575
subst 1526 1528 1518 1538 1576
= 1519 1505
= 335 1556
spec 66 17 1307
spec 1579 5 1580
refl 1510
law 1582
subst 1578 69 1522 1581 1583
subst 1521 1523 1518 1577 1584
subst 1520 1510 1518 1585 1583
* 1522 446
* 1524 1
* 17 335
= 1588 1589
spec 1548 17 1549
spec 1590 446 1591
= 1515 1532
refl 1514
law 1594
subst 1593 69 1522 1581 1595
subst 1516 1587 1518 1592 1596
subst 1516 1518 1510 1586 1597
= 1 1515
= 637 1449
imp 1600 89
all 1601
imp 1602 89
+ 1454 127
= 17 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1603 1609
imp 1610 89
imp 1611 89
imp 1447 1612
imp 1613 89
imp 1614 89
imp 258 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
= 1046 1410
imp 1624 89
all 1625
imp 1626 89
+ 1415 446
= 17 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1627 1633
imp 1634 89
imp 1635 89
imp 1407 1636
imp 1637 89
imp 1638 89
imp 258 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
= 169 1047
imp 1648 89
all 1649
imp 1650 89
imp 1651 297
all 1652
all 1653
+ 848 1
s 1179
* 1656 5
s 1657
= 1655 1658
imp 1659 89
all 1660
imp 1661 89
* 1 1658
+ 1663 590
= 17 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1662 1669
imp 1670 89
imp 1671 89
imp 1654 1672
imp 1673 89
imp 1674 89
imp 258 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
+ 597 127
= 1684 765
+ 1187 1
= 1686 765
imp 1687 89
all 1688
imp 1689 89
= 446 0
imp 1690 1691
+ 765 1
= 1693 798
imp 1694 89
all 1695
imp 1696 89
+ 1179 112
= 1698 1084
v n17
= 169 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 297
all 1705
all 1706
s 1038
* 1708 5
s 1709
= 1046 1710
imp 1711 89
all 1712
imp 1713 89
* 1 1710
+ 1715 446
= 17 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1714 1721
imp 1722 89
imp 1723 89
imp 1707 1724
imp 1725 89
imp 1726 89
imp 258 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
v n16
= 169 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 297
all 1741
all 1742
s 1076
* 1744 5
s 1745
= 637 1746
imp 1747 89
all 1748
imp 1749 89
* 1 1746
+ 1751 127
= 17 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1750 1757
imp 1758 89
imp 1759 89
imp 1743 1760
imp 1761 89
imp 1762 89
imp 258 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
* 59 798
= 1772 17
imp 1773 89
imp 1146 1774
imp 1775 89
imp 1776 89
imp 1771 1777
imp 1778 89
imp 1779 89
imp 1735 1780
imp 1781 89
imp 1782 89
imp 1699 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1697 1797
imp 1798 89
imp 1692 1799
imp 1800 89
+ 1408 1
= 1802 798
imp 1803 89
all 1804
imp 1805 89
= 590 0
imp 1806 1807
+ 798 1
= 1809 1036
imp 1810 89
all 1811
imp 1812 89
+ 1084 112
= 1814 1047
v n18
= 169 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 297
all 1821
all 1822
s 1736
* 1824 5
s 1825
= 1046 1826
imp 1827 89
all 1828
imp 1829 89
* 1 1826
+ 1831 446
= 17 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1830 1837
imp 1838 89
imp 1839 89
imp 1823 1840
imp 1841 89
imp 1842 89
imp 258 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
= 637 1710
imp 1852 89
all 1853
imp 1854 89
+ 1715 127
= 17 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1855 1861
imp 1862 89
imp 1863 89
imp 1707 1864
imp 1865 89
imp 1866 89
imp 258 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
* 59 1036
= 1876 17
imp 1877 89
imp 1146 1878
imp 1879 89
imp 1880 89
imp 1875 1881
imp 1882 89
imp 1883 89
imp 1851 1884
imp 1885 89
imp 1886 89
imp 1815 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1813 1901
imp 1902 89
imp 1808 1903
imp 1904 89
+ 765 446
= 1906 798
= 1023 1087
imp 1908 89
all 1909
imp 1910 89
+ 1092 597
= 17 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1911 1917
imp 1918 89
imp 1919 89
imp 1083 1920
imp 1921 89
imp 1922 89
imp 258 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
* 335 590
= 1932 127
imp 1347 1933
imp 1683 1934
imp 1931 1935
imp 1907 1936
imp 1905 1937
+ 1656 1
= 1939 1036
imp 1940 89
all 1941
imp 1942 89
= 597 0
imp 1943 1944
+ 1036 1
= 1946 1179
imp 1947 89
all 1948
imp 1949 89
+ 1047 112
= 1951 1076
v n19
= 169 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 297
all 1958
all 1959
s 1700
* 1961 5
s 1962
= 1046 1963
imp 1964 89
all 1965
imp 1966 89
* 1 1963
+ 1968 446
= 17 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1967 1974
imp 1975 89
imp 1976 89
imp 1960 1977
imp 1978 89
imp 1979 89
imp 258 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
= 637 1826
imp 1989 89
all 1990
imp 1991 89
+ 1831 127
= 17 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1992 1998
imp 1999 89
imp 2000 89
imp 1823 2001
imp 2002 89
imp 2003 89
imp 258 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
* 59 1179
= 2013 17
imp 2014 89
imp 1146 2015
imp 2016 89
imp 2017 89
imp 2012 2018
imp 2019 89
imp 2020 89
imp 1988 2021
imp 2022 89
imp 2023 89
imp 1952 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 1950 2038
imp 2039 89
imp 1945 2040
imp 2041 89
+ 798 590
= 2043 1036
+ 1222 1
= 2045 1050
imp 2046 89
all 2047
imp 2048 89
+ 1055 765
= 17 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2049 2055
imp 2056 89
imp 2057 89
imp 1045 2058
imp 2059 89
imp 2060 89
imp 258 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
= 740 1189
imp 2070 89
all 2071
imp 2072 89
+ 1194 112
= 17 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2073 2079
imp 2080 89
imp 2081 89
imp 1186 2082
imp 2083 89
imp 2084 89
imp 258 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
* 59 597
= 2094 446
imp 2093 2095
imp 1112 2096
imp 2069 2097
imp 2044 2098
imp 2042 2099
all 2100
+ 1085 1
= 2102 1179
imp 2103 89
all 2104
imp 2105 89
= 765 0
imp 2106 2107
+ 1179 1
= 2109 1084
imp 2110 89
all 2111
imp 2112 89
+ 1076 112
= 2114 1038
v n20
= 169 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 297
all 2121
all 2122
s 1816
* 2124 5
s 2125
= 1046 2126
imp 2127 89
all 2128
imp 2129 89
* 1 2126
+ 2131 446
= 17 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2130 2137
imp 2138 89
imp 2139 89
imp 2123 2140
imp 2141 89
imp 2142 89
imp 258 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
= 637 1963
imp 2152 89
all 2153
imp 2154 89
+ 1968 127
= 17 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
imp 2163 89
imp 1960 2164
imp 2165 89
imp 2166 89
imp 258 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
* 59 1084
= 2176 17
imp 2177 89
imp 1146 2178
imp 2179 89
imp 2180 89
imp 2175 2181
imp 2182 89
imp 2183 89
imp 2151 2184
imp 2185 89
imp 2186 89
imp 2115 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2113 2201
imp 2202 89
imp 2108 2203
imp 2204 89
+ 1036 597
= 2206 1179
= 1046 1746
imp 2208 89
all 2209
imp 2210 89
+ 1751 446
= 17 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2211 2217
imp 2218 89
imp 2219 89
imp 1743 2220
imp 2221 89
imp 2222 89
imp 258 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
= 637 1050
imp 2232 89
all 2233
imp 2234 89
+ 1055 127
= 17 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2235 2241
imp 2242 89
imp 2243 89
imp 1045 2244
imp 2245 89
imp 2246 89
imp 258 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 1435 1148
imp 2255 2256
imp 2231 2257
imp 2207 2258
imp 2205 2259
all 2260
all 2261
+ 1048 1
= 2263 1084
imp 2264 89
all 2265
imp 2266 89
= 798 0
imp 2267 2268
+ 1084 1
= 2270 1047
imp 2271 89
all 2272
imp 2273 89
+ 1038 112
= 2275 1736
v n21
= 169 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 297
all 2282
all 2283
s 1953
* 2285 5
s 2286
= 1046 2287
imp 2288 89
all 2289
imp 2290 89
* 1 2287
+ 2292 446
= 17 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2291 2298
imp 2299 89
imp 2300 89
imp 2284 2301
imp 2302 89
imp 2303 89
imp 258 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
= 637 2126
imp 2313 89
all 2314
imp 2315 89
+ 2131 127
= 17 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2316 2322
imp 2323 89
imp 2324 89
imp 2123 2325
imp 2326 89
imp 2327 89
imp 258 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
* 59 1047
= 2337 17
imp 2338 89
imp 1146 2339
imp 2340 89
imp 2341 89
imp 2336 2342
imp 2343 89
imp 2344 89
imp 2312 2345
imp 2346 89
imp 2347 89
imp 2276 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2274 2362
imp 2363 89
imp 2269 2364
imp 2365 89
imp 1146 1773
imp 1771 2367
imp 1735 2368
imp 1699 2369
imp 2366 2370
all 2371
all 2372
all 2373
+ 1744 1
= 2375 1047
imp 2376 89
all 2377
imp 2378 89
imp 2379 1028
+ 1047 1
= 2381 1076
imp 2382 89
all 2383
imp 2384 89
+ 1736 112
= 2386 1700
v n22
= 169 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 297
all 2393
all 2394
s 2116
* 2396 5
s 2397
= 1046 2398
imp 2399 89
all 2400
imp 2401 89
* 1 2398
+ 2403 446
= 17 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2402 2409
imp 2410 89
imp 2411 89
imp 2395 2412
imp 2413 89
imp 2414 89
imp 258 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
= 637 2287
imp 2424 89
all 2425
imp 2426 89
+ 2292 127
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2427 2433
imp 2434 89
imp 2435 89
imp 2284 2436
imp 2437 89
imp 2438 89
imp 258 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 1152
imp 2448 89
imp 2449 89
imp 2423 2450
imp 2451 89
imp 2452 89
imp 2387 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2385 2467
imp 2468 89
imp 2380 2469
imp 2470 89
imp 1875 1252
imp 1851 2472
imp 1815 2473
imp 2471 2474
all 2475
all 2476
all 2477
all 2478
+ 1708 1
= 2480 590
imp 2481 89
all 2482
imp 2483 89
imp 2484 1028
= 1030 1038
imp 2486 89
all 2487
imp 2488 89
= 1035 1816
v n23
= 169 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 297
all 2496
all 2497
s 2277
* 2499 5
s 2500
= 1046 2501
imp 2502 89
all 2503
imp 2504 89
* 1 2501
+ 2506 446
= 17 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2505 2512
imp 2513 89
imp 2514 89
imp 2498 2515
imp 2516 89
imp 2517 89
imp 258 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 1155
imp 2527 89
imp 2528 89
imp 2490 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2489 2543
imp 2544 89
imp 2485 2545
imp 2546 89
= 1177 1076
imp 1988 1253
imp 2548 2549
imp 2547 2550
all 2551
all 2552
all 2553
all 2554
all 2555
spec 1262 765 1307
spec 2556 597 2557
spec 2479 446 2558
spec 2374 127 2559
spec 2262 112 2560
spec 2101 17 2561
spec 1938 5 2562
mp 1801 2563 1307
mp 1685 2564 1307
mp 1683 2565 1307
mp 1647 2566 1307
mp 1623 2567 1307
subst 1599 1514 112 2568 1595
subst 1513 1514 1510 1598 2569
imp 1690 1807
imp 1771 1881
imp 2572 89
imp 2573 89
imp 1735 2574
imp 2575 89
imp 2576 89
imp 1699 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 1697 2591
imp 2592 89
imp 2571 2593
imp 2594 89
imp 1806 1944
imp 1875 2018
imp 2597 89
imp 2598 89
imp 1851 2599
imp 2600 89
imp 2601 89
imp 1815 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 1813 2616
imp 2617 89
imp 2596 2618
imp 2619 89
* 335 597
= 2621 127
imp 1347 2622
imp 1683 2623
imp 1931 2624
imp 1907 2625
imp 2620 2626
imp 1943 2107
imp 2012 2181
imp 2629 89
imp 2630 89
imp 1988 2631
imp 2632 89
imp 2633 89
imp 1952 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 1950 2648
imp 2649 89
imp 2628 2650
imp 2651 89
= 1147 446
imp 2093 2653
imp 1112 2654
imp 2069 2655
imp 2044 2656
imp 2652 2657
all 2658
imp 2106 2268
imp 2175 2342
imp 2661 89
imp 2662 89
imp 2151 2663
imp 2664 89
imp 2665 89
imp 2115 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2113 2680
imp 2681 89
imp 2660 2682
imp 2683 89
imp 1435 1773
imp 2255 2685
imp 2231 2686
imp 2207 2687
imp 2684 2688
all 2689
all 2690
= 1036 0
imp 2267 2692
* 59 1076
= 2694 17
imp 2695 89
imp 1146 2696
imp 2697 89
imp 2698 89
imp 2336 2699
imp 2700 89
imp 2701 89
imp 2312 2702
imp 2703 89
imp 2704 89
imp 2276 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2274 2719
imp 2720 89
imp 2693 2721
imp 2722 89
imp 1146 1877
imp 1771 2724
imp 1735 2725
imp 1699 2726
imp 2723 2727
all 2728
all 2729
all 2730
spec 2479 590 2558
spec 2731 127 2732
spec 2691 112 2733
spec 2659 17 2734
spec 2627 5 2735
mp 2595 2736 1307
mp 1685 2737 1307
mp 1683 2738 1307
mp 1647 2739 1307
mp 1623 2740 1307
subst 1512 112 1510 2570 2741
* 5 1541
= 1 1511
* 1522 590
spec 1590 590 1591
* 1 597
= 1511 2747
refl 1509
law 2749
subst 2748 69 1522 1581 2750
subst 1512 2745 2743 2746 2751
subst 2744 1509 2743 2752 2750
* 590 1522
* 597 1524
= 2755 1
* 5 1554
* 597 112
* 17 2758
= 2759 70
= 1504 2747
spec 66 590 1307
spec 2761 17 2762
refl 2757
law 2764
subst 2760 1554 1541 2763 2765
* 5 590
* 2767 17
* 17 597
* 2769 1
* 17 1504
= 2770 2771
spec 1548 590 1549
spec 2772 17 2773
* 590 5
* 2775 17
* 597 17
* 2777 112
= 2778 1556
spec 2761 5 2762
refl 2776
law 2781
subst 2779 2775 2767 2780 2782
= 1 2778
* 2777 1
* 597 70
= 2785 2786
* 765 5
* 2788 1
* 765 59
= 2789 2790
all 2791
spec 86 590 1307
spec 2792 5 2793
spec 2787 17 2794
subst 2784 2776 2754 2795 2782
subst 2756 2776 2768 2783 2796
subst 2756 2768 2757 2774 2797
subst 2756 2757 2743 2766 2798
= 1507 1504
* 590 69
refl 2801
law 2802
subst 2800 69 1522 1581 2803
subst 1508 2754 2743 2799 2804
subst 1508 2743 1509 2753 2805
subst 1508 1509 1510 2742 2806
subst 1506 69 193 1307 2807
mp 1491 1503 2808
mp 1488 1307 2809
intro 2810
gen 2811
mp 1359 1487 2812
intro 2813
dne 2814
mp 1356 1307 2815
intro 2816
gen 2817
mp 1354 1355 2818
intro 2819
dne 2820
mp 1352 1307 2821
intro 2822
gen 2823
mp 1349 1350 2824
intro 2825
dne 2826
mp 1351 1307 2827
intro 2828
gen 2829
mp 1349 1350 2830
intro 2831
dne 2832
mp 37 1307 2833
intro 2834
gen 2835
mp 1310 1323 2836
intro 2837
dne 2838
mp 104 1307 2839
intro 2840
= 17 1
= 1 5
imp 1305 191
imp 1310 89
+ 590 112
= 2846 597
imp 1400 1272
imp 2848 89
imp 2849 89
imp 1647 2850
imp 2851 89
imp 2852 89
imp 2847 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2845 2867
imp 2868 89
imp 2844 2869
imp 2870 89
= 1046 127
imp 2872 89
all 2873
imp 2874 89
imp 2875 191
= 128 446
imp 2877 89
all 2878
imp 2879 89
+ 597 112
= 2881 765
= 1046 1658
imp 2883 89
all 2884
imp 2885 89
+ 1663 446
= 17 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2886 2892
imp 2893 89
imp 2894 89
imp 1654 2895
imp 2896 89
imp 2897 89
imp 258 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
= 637 1410
imp 2907 89
all 2908
imp 2909 89
+ 1415 127
= 17 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2910 2916
imp 2917 89
imp 2918 89
imp 1407 2919
imp 2920 89
imp 2921 89
imp 258 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 1272
imp 2931 89
imp 2932 89
imp 2906 2933
imp 2934 89
imp 2935 89
imp 2882 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2880 2950
imp 2951 89
imp 2876 2952
imp 2953 89
imp 2954 191
imp 2875 2955
= 1655 17
imp 2957 89
all 2958
imp 2959 89
imp 2960 191
= 25 590
imp 2962 89
all 2963
imp 2964 89
= 1177 798
= 1046 1087
imp 2967 89
all 2968
imp 2969 89
+ 1092 446
= 17 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2970 2976
imp 2977 89
imp 2978 89
imp 1083 2979
imp 2980 89
imp 2981 89
imp 258 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 1275
imp 2991 89
imp 2992 89
imp 2966 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 2965 3007
imp 3008 89
imp 2961 3009
imp 3010 89
imp 3011 191
imp 2960 3012
all 3013
spec 1300 112 1307
spec 3014 17 3015
spec 2956 1 3016
mp 1305 3017 1307
mp 2871 3018 1307
refl 1
law 3020
subst 2843 1 0 3019 3021
= 5 0
imp 1305 3023
* 59 446
= 3025 17
imp 3026 89
imp 1146 3027
imp 3028 89
imp 3029 89
imp 1400 3030
imp 3031 89
imp 3032 89
imp 1647 3033
imp 3034 89
imp 3035 89
imp 2847 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 2845 3050
imp 3051 89
imp 3024 3052
imp 3053 89
spec 2956 5 3016
mp 1305 3055 1307
mp 3054 3056 1307
subst 2842 0 1 3022 3057
mp 104 1307 3058
intro 3059
mp 1306 2841 3060
intro 3061
dne 3062
intro 3063
intro 3064
gen 3065
gen 3066
gen 3067
gen 3068
intro 3069
mp 1268 1307 1307
intro 3071
intro 3072
mp 1295 1307 3073
intro 3074
dne 3075
mp 1267 3076 1307
intro 3077
intro 3078
gen 3079
gen 3080
gen 3081
mp 1301 3070 3082
intro 3083
mp 1173 1307 1307
intro 3085
intro 3086
mp 1175 1307 3087
intro 3088
dne 3089
spec 1032 112 1307
mp 1178 3091 1307
intro 3092
mp 1034 3090 3093
= 1514 112
= 1515 127
* 127 112
* 3097 597
= 3098 446
* 446 127
* 3100 765
= 3101 590
* 590 446
* 3103 798
= 3104 1
= 1 597
= 1686 1050
imp 3107 89
all 3108
imp 3109 89
+ 1055 798
= 17 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3110 3116
imp 3117 89
imp 3118 89
imp 1045 3119
imp 3120 89
imp 3121 89
imp 258 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
= 1802 1746
imp 3131 89
all 3132
imp 3133 89
+ 1751 1036
= 17 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3134 3140
imp 3141 89
imp 3142 89
imp 1743 3143
imp 3144 89
imp 3145 89
imp 258 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
= 740 1746
imp 3155 89
all 3156
imp 3157 89
+ 1751 112
= 17 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3158 3164
imp 3165 89
imp 3166 89
imp 1743 3167
imp 3168 89
imp 3169 89
imp 258 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
= 597 1
imp 3178 3179
imp 3154 3180
= 740 1710
imp 3182 89
all 3183
imp 3184 89
+ 1715 112
= 17 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3185 3191
imp 3192 89
imp 3193 89
imp 1707 3194
imp 3195 89
imp 3196 89
imp 258 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 104
imp 1875 3206
all 3207
spec 1020 1036 1307
spec 3208 590 3209
spec 3181 17 3210
mp 3130 3211 1307
mp 1075 3212 1307
refl 590
law 3214
subst 3106 590 17 3213 3215
* 1 446
* 3217 798
= 3218 112
= 1 590
= 2045 1087
imp 3221 89
all 3222
imp 3223 89
+ 1092 765
= 17 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3224 3230
imp 3231 89
imp 3232 89
imp 1083 3233
imp 3234 89
imp 3235 89
imp 258 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
= 740 1050
imp 3245 89
all 3246
imp 3247 89
+ 1055 112
= 17 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3248 3254
imp 3255 89
imp 3256 89
imp 1045 3257
imp 3258 89
imp 3259 89
imp 258 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
= 590 1
imp 3268 3269
imp 3130 3270
imp 3178 104
imp 1771 3272
all 3273
spec 1020 798 1307
spec 3274 446 3275
spec 3271 5 3276
mp 3244 3277 1307
mp 1112 3278 1307
refl 446
law 3280
subst 3220 446 5 3279 3281
* 70 798
= 3283 112
= 1 446
= 1023 1410
imp 3286 89
all 3287
imp 3288 89
+ 1415 597
= 17 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3289 3295
imp 3296 89
imp 3297 89
imp 1407 3298
imp 3299 89
imp 3300 89
imp 258 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
= 2045 1658
imp 3310 89
all 3311
imp 3312 89
+ 1663 765
= 17 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3313 3319
imp 3320 89
imp 3321 89
imp 1654 3322
imp 3323 89
imp 3324 89
imp 258 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
= 740 1658
imp 3334 89
all 3335
imp 3336 89
+ 1663 112
= 17 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3337 3343
imp 3344 89
imp 3345 89
imp 1654 3346
imp 3347 89
imp 3348 89
imp 258 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
= 446 1
imp 3357 3358
imp 3333 3359
= 740 1087
imp 3361 89
all 3362
imp 3363 89
+ 1092 112
= 17 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3364 3370
imp 3371 89
imp 3372 89
imp 1083 3373
imp 3374 89
imp 3375 89
imp 258 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 104
imp 1112 3385
all 3386
spec 1020 597 1307
spec 3387 127 3388
spec 3360 1 3389
mp 3309 3390 1307
imp 589 297
all 3392
all 3393
* 380 5
s 3395
= 637 3396
imp 3397 89
all 3398
imp 3399 89
* 1 3396
+ 3401 127
= 17 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 3400 3407
imp 3408 89
imp 3409 89
imp 3394 3410
imp 3411 89
imp 3412 89
imp 258 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
+ 798 597
= 1035 3422
+ 1 127
+ 1 765
= 3424 3425
= 127 765
imp 3426 3427
+ 1 446
= 3429 13
= 446 5
imp 3430 3431
all 3432
spec 46 112 1307
spec 3433 597 3434
spec 3428 798 3435
+ 1036 127
= 3437 1
+ 1036 765
= 1 3439
refl 3422
law 3441
subst 3440 3422 1036 1307 3442
subst 3438 1036 3422 3443 1307
mp 3423 3436 3444
subst 3421 112 597 3445 1307
mp 1435 3391 3446
refl 127
law 3448
subst 3285 127 1 3447 3449
subst 3284 1 127 3450 1307
subst 3219 5 446 3282 3451
subst 3105 17 590 3216 3452
intro 3453
mp 1148 1307 1307
intro 3455
intro 3456
mp 1150 1307 3457
intro 3458
dne 3459
mp 1148 3454 3460
intro 3461
mp 1146 1307 1307
intro 3463
intro 3464
mp 1150 1307 3465
intro 3466
dne 3467
mp 1146 3462 3468
intro 3469
mp 1151 1307 1307
intro 3471
intro 3472
mp 1153 1307 3473
intro 3474
dne 3475
mp 1151 3470 3476
intro 3477
mp 1112 1307 1307
intro 3479
intro 3480
mp 1153 1307 3481
intro 3482
dne 3483
mp 1112 3478 3484
intro 3485
mp 1154 1307 1307
intro 3487
intro 3488
mp 1156 1307 3489
intro 3490
dne 3491
mp 1154 3486 3492
intro 3493
mp 1075 1307 1307
intro 3495
intro 3496
mp 1156 1307 3497
intro 3498
dne 3499
mp 1075 3494 3500
intro 3501
mp 1157 1307 1307
intro 3503
intro 3504
mp 1159 1307 3505
intro 3506
dne 3507
mp 1157 3502 3508
intro 3509
mp 1037 1307 1307
intro 3511
intro 3512
mp 1159 1307 3513
intro 3514
dne 3515
mp 1037 3510 3516
intro 3517
mp 1160 3518 1307
mp 3102 1307 3519
intro 3520
gen 3521
mp 1162 1307 3522
intro 3523
dne 3524
mp 3099 1307 3525
intro 3526
gen 3527
mp 1165 1307 3528
intro 3529
dne 3530
mp 3096 1307 3531
intro 3532
gen 3533
mp 1168 1307 3534
intro 3535
dne 3536
mp 3095 1307 3537
intro 3538
gen 3539
mp 1171 3094 3540
intro 3541
dne 3542
intro 3543
intro 3544
intro 3545
intro 3546
intro 3547
gen 3548
gen 3549
gen 3550
gen 3551
gen 3552
gen 3553
gen 3554
mp 1263 3084 3555
intro 3556
= 169 1022
imp 3558 89
all 3559
imp 3560 89
imp 3561 297
all 3562
all 3563
s 638
* 3565 5
s 3566
= 637 3567
imp 3568 89
all 3569
imp 3570 89
* 1 3567
+ 3572 127
= 17 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3571 3578
imp 3579 89
imp 3580 89
imp 3564 3581
imp 3582 89
imp 3583 89
imp 258 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
= 740 3567
imp 3593 89
all 3594
imp 3595 89
+ 3572 112
= 17 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3596 3602
imp 3603 89
imp 3604 89
imp 3564 3605
imp 3606 89
imp 3607 89
imp 258 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 104
imp 3592 3617
all 3618
all 3619
imp 1020 3620
all 3621
= 637 245
imp 3623 89
all 3624
imp 3625 89
+ 250 127
= 17 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3626 3632
imp 3633 89
imp 3634 89
imp 300 3635
imp 3636 89
imp 3637 89
imp 258 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 917 104
imp 3646 3647
all 3648
all 3649
ind 1020
spec 919 1 1307
mp 917 3652 1307
subst 2843 1 51 3653 3021
spec 919 5 1307
mp 3646 3655 1307
subst 2842 51 1 3654 3656
intro 3657
intro 3658
gen 3659
gen 3660
mp 3650 3651 3661
= 17 385
imp 3663 89
imp 1146 3664
imp 3665 89
imp 3666 89
all 3667
= 169 1222
imp 3669 89
all 3670
imp 3671 89
imp 3672 297
all 3673
all 3674
s 848
* 3676 5
s 3677
= 740 3678
imp 3679 89
all 3680
imp 3681 89
* 1 3678
+ 3683 112
= 17 3684
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
imp 3682 3689
imp 3690 89
imp 3691 89
imp 3675 3692
imp 3693 89
imp 3694 89
imp 258 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
= 5 646
imp 3704 89
imp 1474 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3703 3710
spec 988 17 1307
spec 3711 5 3712
mp 3592 3713 1307
= 17 646
imp 3715 89
imp 1474 3716
imp 3717 89
imp 3718 89
all 3719
= 637 3678
imp 3721 89
all 3722
imp 3723 89
+ 3683 127
= 17 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3724 3730
imp 3731 89
imp 3732 89
imp 3675 3733
imp 3734 89
imp 3735 89
imp 258 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
= 169 1187
imp 3745 89
all 3746
imp 3747 89
imp 3748 297
all 3749
all 3750
s 1022
* 3752 5
s 3753
= 740 3754
imp 3755 89
all 3756
imp 3757 89
* 1 3754
+ 3759 112
= 17 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3758 3765
imp 3766 89
imp 3767 89
imp 3751 3768
imp 3769 89
imp 3770 89
imp 258 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
* 638 1
= 5 3780
imp 3781 89
imp 1347 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3779 3787
spec 988 112 1307
spec 3788 5 3789
mp 3744 3790 1307
* 638 17
= 3792 1
= 1 112
mp 3715 1307 1307
intro 3795
intro 3796
mp 3717 1307 3797
intro 3798
dne 3799
refl 17
law 3801
subst 3794 17 646 3800 3802
= 3792 3780
= 1046 1224
imp 3805 89
all 3806
imp 3807 89
+ 1229 446
= 17 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 3808 3814
imp 3815 89
imp 3816 89
imp 1221 3817
imp 3818 89
imp 3819 89
imp 258 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 1347 2842
imp 3828 3829
imp 2093 104
imp 1400 3831
all 3832
spec 3833 5 1307
spec 3830 1 3834
= 112 643
imp 3836 89
imp 1623 3837
mp 1623 1307 1307
intro 3839
intro 3840
mp 3838 1307 3841
intro 3842
dne 3843
mp 1623 3835 3844
mp 1474 1307 1307
intro 3846
intro 3847
mp 3717 1307 3848
intro 3849
dne 3850
mp 1474 3845 3851
refl 643
law 3853
subst 3804 5 1 3852 3854
subst 3793 646 17 3803 3855
mp 3836 1307 1307
intro 3857
intro 3858
mp 3838 1307 3859
intro 3860
dne 3861
subst 1513 643 17 3856 3862
mp 1351 1307 3863
intro 3864
gen 3865
mp 3720 3791 3866
intro 3867
dne 3868
mp 37 1307 3869
intro 3870
gen 3871
mp 3668 3714 3872
intro 3873
dne 3874
intro 3875
intro 3876
gen 3877
gen 3878
intro 3879
gen 3880
mp 3622 3662 3881
mp 1021 3557 3882
intro 3883
imp 944 326
all 3885
imp 991 3886
all 3887
imp 917 326
all 3889
ind 991
spec 317 0 1307
subst 326 51 1 3654 3892
intro 3893
gen 3894
mp 3890 3891 3895
= 5 385
imp 3897 89
imp 1146 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3616 3903
spec 988 5 1307
spec 3904 1 3905
mp 944 3906 1307
= 1 17
refl 5
law 3909
subst 3908 5 979 1307 3910
= 313 380
imp 3912 89
all 3913
imp 3914 89
= 313 636
imp 3916 89
all 3917
imp 3918 89
= 313 643
imp 3920 89
all 3921
imp 3922 89
imp 326 3923
imp 3919 3924
spec 333 168 1307
spec 3925 1 3926
spec 317 17 1307
mp 3915 3927 3928
imp 1146 326
spec 3930 1 1307
mp 978 3931 1307
mp 326 3929 3932
subst 326 979 5 3911 3933
intro 3934
mp 980 1307 1307
intro 3936
intro 3937
mp 982 1307 3938
intro 3939
dne 3940
mp 980 3935 3941
intro 3942
mp 978 1307 1307
intro 3944
intro 3945
mp 982 1307 3946
intro 3947
dne 3948
mp 978 3943 3949
intro 3950
mp 983 3951 1307
mp 322 1307 3952
intro 3953
gen 3954
mp 985 3907 3955
intro 3956
dne 3957
intro 3958
gen 3959
intro 3960
gen 3961
mp 3888 3896 3962
mp 992 3884 3963
intro 3964
imp 3668 89
= 112 646
imp 3967 89
imp 1474 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
s 3792
= 7 3974
imp 3975 89
all 3976
imp 3977 89
* 1 3974
+ 3979 5
= 112 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3978 3985
imp 3986 89
imp 3987 89
all 3988
= 446 270
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 268 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
all 3999
spec 417 5 1307
spec 4000 1 4001
spec 415 112 4002
= 127 3780
imp 4004 89
imp 1347 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
spec 4008 1 1307
= 127 251
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 249 4016
imp 4017 89
= 590 270
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
imp 268 4023
imp 4024 89
= 590 289
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 287 4030
imp 4031 89
imp 4025 4032
imp 1116 4033
all 4034
all 4035
= 169 1121
imp 4037 89
all 4038
imp 4039 89
+ 1126 17
= 127 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4040 4046
imp 4047 89
imp 4048 89
imp 4036 4049
imp 4050 89
imp 4051 89
imp 4018 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
spec 1472 17 1307
* 51 17
s 4059
= 243 4060
imp 4061 89
all 4062
imp 4063 89
* 1 4060
+ 4065 51
= 112 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4064 4071
imp 4072 89
* 281 127
s 4074
= 280 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 278
= 446 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
imp 822 4088
imp 948 4089
all 4090
all 4091
imp 4092 3988
imp 4093 89
imp 4094 89
imp 4073 4095
imp 4096 89
spec 4055 5 1307
mp 4073 1307 1307
= 740 1222
imp 4100 89
all 4101
imp 4102 89
= 7 462
imp 4104 89
all 4105
imp 4106 89
* 1 462
+ 4108 5
= 590 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4107 4114
imp 4115 89
+ 3396 1
s 380
* 4118 446
s 4119
= 4117 4120
imp 4121 89
all 4122
imp 4123 89
* 1 4120
+ 4125 3395
= 590 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 4124 4131
imp 4132 89
imp 4116 4133
imp 4103 4134
* 281 590
s 4136
= 280 4137
imp 4138 89
all 4139
imp 4140 89
* 1 4137
+ 4142 278
= 597 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4141 4148
imp 4149 89
imp 606 4150
imp 3748 4151
all 4152
spec 4153 5 1307
spec 4135 1 4154
+ 597 1
= 4156 1022
imp 4157 89
all 4158
imp 4159 89
= 740 765
imp 4161 89
all 4162
imp 4163 89
= 1693 5
imp 4165 89
all 4166
imp 4167 89
= 740 5
imp 4169 89
all 4170
imp 4171 89
imp 4168 4172
imp 4164 4173
= 637 17
imp 4175 89
all 4176
imp 4177 89
= 637 5
imp 4179 89
all 4180
imp 4181 89
imp 108 4182
imp 4178 4183
all 4184
spec 125 6 1307
spec 4185 590 4186
spec 4174 848 4187
mp 948 4188 1307
spec 102 590 1307
mp 4160 4189 4190
mp 3561 4155 4191
mp 822 4192 1307
intro 4193
intro 4194
gen 4195
gen 4196
mp 4092 1307 4197
mp 3987 4198 1307
intro 4199
mp 4094 4099 4200
intro 4201
mp 4097 4098 4202
intro 4203
mp 4057 4058 4204
intro 4205
mp 1474 1307 4206
+ 953 1
* 3565 17
s 4209
= 4208 4210
imp 4211 89
all 4212
imp 4213 89
* 1 4210
+ 4215 952
= 112 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4214 4221
imp 4222 89
= 637 4210
imp 4224 89
all 4225
imp 4226 89
+ 4215 127
= 112 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 4227 4233
imp 4234 89
* 3676 112
s 4236
= 1046 4237
imp 4238 89
all 4239
imp 4240 89
* 1 4237
+ 4242 446
= 127 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4241 4248
imp 4249 89
= 7 4237
imp 4251 89
all 4252
imp 4253 89
+ 4242 5
= 127 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4254 4260
imp 4261 89
imp 4262 1513
imp 4250 4263
* 3752 127
s 4265
= 169 4266
imp 4267 89
all 4268
imp 4269 89
* 1 4266
+ 4271 17
= 446 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4270 4277
imp 4278 89
= 7 4266
imp 4280 89
all 4281
imp 4282 89
+ 4271 5
= 446 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4283 4289
imp 4290 89
imp 4291 104
imp 4279 4292
all 4293
= 169 462
imp 4295 89
all 4296
imp 4297 89
+ 4108 17
= 590 4299
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
imp 4298 4304
imp 4305 89
imp 4116 104
imp 4306 4307
all 4308
all 4309
= 597 540
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 538 4315
imp 4316 89
= 597 692
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 691 4322
imp 4323 89
imp 4324 104
imp 4317 4325
all 4326
all 4327
all 4328
spec 705 17 1307
spec 4329 5 4330
spec 4310 636 4331
spec 4294 112 4332
spec 4264 646 4333
mp 4235 4334 1307
= 1046 638
imp 4336 89
all 4337
imp 4338 89
= 1655 848
imp 4340 89
all 4341
imp 4342 89
* 848 112
s 4344
= 7 4345
imp 4346 89
all 4347
imp 4348 89
* 1 4345
+ 4350 5
= 127 4351
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 4349 4356
imp 4357 89
+ 1121 1
= 4359 4237
imp 4360 89
all 4361
imp 4362 89
+ 4242 1120
= 127 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4363 4369
imp 4370 89
imp 4358 4371
imp 4343 4372
imp 3561 4089
all 4374
spec 4375 127 1307
spec 4373 1 4376
spec 92 636 1307
mp 4339 4377 4378
mp 3987 4379 1307
mp 4223 4335 4380
mp 3967 4207 4381
intro 4382
mp 3970 4011 4383
intro 4384
mp 4010 1307 4385
intro 4386
gen 4387
mp 3989 4003 4388
intro 4389
dne 4390
intro 4391
mp 932 1307 1307
intro 4393
intro 4394
mp 934 1307 4395
intro 4396
dne 4397
mp 932 4392 4398
intro 4399
mp 855 1307 1307
intro 4401
intro 4402
mp 934 1307 4403
intro 4404
dne 4405
mp 855 4400 4406
intro 4407
mp 935 1307 1307
intro 4409
intro 4410
mp 937 1307 4411
intro 4412
dne 4413
mp 935 4408 4414
intro 4415
mp 258 1307 1307
intro 4417
intro 4418
mp 937 1307 4419
intro 4420
dne 4421
mp 258 4416 4422
intro 4423
mp 938 4424 1307
mp 3973 1307 4425
intro 4426
gen 4427
mp 940 1307 4428
intro 4429
dne 4430
mp 3966 1307 4431
intro 4432
gen 4433
mp 943 1307 4434
intro 4435
dne 4436
intro 4437
gen 4438
gen 4439
mp 989 3965 4440
intro 4441
= 5 51
= 17 51
= 637 4060
imp 4445 89
all 4446
imp 4447 89
+ 4065 127
= 112 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4448 4454
imp 4455 89
= 7 4060
imp 4457 89
all 4458
imp 4459 89
+ 4065 5
= 112 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4460 4466
imp 4467 89
= 112 1
imp 4468 4469
imp 4456 4470
* 51 112
s 4472
= 169 4473
imp 4474 89
all 4475
imp 4476 89
* 1 4473
+ 4478 17
= 127 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4477 4484
imp 4485 89
= 7 4473
imp 4487 89
all 4488
imp 4489 89
+ 4478 5
= 127 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4490 4496
imp 4497 89
imp 4498 104
imp 4486 4499
all 4500
= 590 540
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 538 4506
imp 4507 89
= 590 692
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 691 4513
imp 4514 89
imp 4515 104
imp 4508 4516
all 4517
all 4518
all 4519
spec 705 5 1307
spec 4520 1 4521
spec 703 0 4522
spec 4501 17 4523
spec 4471 51 4524
mp 905 4525 1307
mp 258 4526 1307
intro 4527
mp 905 1307 1307
intro 4529
intro 4530
mp 907 1307 4531
intro 4532
dne 4533
mp 905 4528 4534
intro 4535
mp 300 1307 1307
intro 4537
intro 4538
mp 907 1307 4539
intro 4540
dne 4541
mp 300 4536 4542
intro 4543
mp 908 1307 1307
intro 4545
intro 4546
mp 910 1307 4547
intro 4548
dne 4549
mp 908 4544 4550
intro 4551
mp 910 1307 4419
intro 4553
dne 4554
mp 258 4552 4555
intro 4556
mp 911 4557 1307
mp 4444 1307 4558
intro 4559
gen 4560
mp 913 1307 4561
intro 4562
dne 4563
mp 4443 1307 4564
intro 4565
gen 4566
mp 916 1307 4567
intro 4568
dne 4569
intro 4570
gen 4571
mp 920 4442 4572
intro 4573
imp 944 89
all 4575
imp 4576 89
imp 892 4577
all 4578
imp 917 89
all 4580
imp 4581 89
ind 892
spec 4580 51 1307
mp 312 4584 1307
intro 4585
mp 4582 4583 4586
imp 3616 89
all 4588
imp 4589 89
spec 4588 58 1307
* 638 112
s 4592
+ 4593 1
= 4594 3567
imp 4595 89
all 4596
imp 4597 89
+ 3572 4592
= 17 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 4598 4604
imp 4605 89
imp 4606 89
imp 3564 4607
imp 4608 89
imp 4609 89
imp 258 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 978 4618
spec 888 5 1307
spec 4619 1 4620
mp 847 4621 1307
mp 886 4591 4622
intro 4623
mp 4590 1307 4624
intro 4625
gen 4626
mp 891 1307 4627
intro 4628
dne 4629
intro 4630
gen 4631
mp 4579 4587 4632
mp 893 4574 4633
intro 4634
* 638 127
s 4636
+ 4637 1
= 4638 3567
imp 4639 89
all 4640
imp 4641 89
+ 3572 4636
= 17 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4642 4648
imp 4649 89
imp 4650 89
imp 3564 4651
imp 4652 89
imp 4653 89
imp 258 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
* 848 446
s 4663
+ 4664 1
= 4665 3678
imp 4666 89
all 4667
imp 4668 89
+ 3683 4663
= 17 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4669 4675
imp 4676 89
imp 4677 89
imp 3675 4678
imp 4679 89
imp 4680 89
imp 258 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
= 7 459
imp 4690 89
all 4691
imp 4692 89
* 1 459
+ 4694 5
= 590 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4693 4700
imp 4701 89
imp 4702 277
imp 3672 4703
all 4704
all 4705
imp 4706 89
imp 4677 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 606 277
imp 3748 4715
all 4716
all 4717
imp 4718 89
imp 3767 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
* 380 17
= 798 767
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 764 4733
imp 4734 89
imp 4735 277
imp 758 4736
all 4737
all 4738
imp 4739 89
imp 754 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
all 4748
all 4749
spec 790 5 1307
spec 4750 1 4751
spec 788 380 4752
spec 4727 4728 4753
* 1022 590
s 4755
+ 4756 1
= 4757 3754
imp 4758 89
all 4759
imp 4760 89
+ 3759 4755
= 17 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4761 4767
imp 4768 89
imp 4769 89
imp 3751 4770
imp 4771 89
imp 4772 89
imp 258 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
= 169 1408
imp 4782 89
all 4783
imp 4784 89
imp 4785 297
all 4786
all 4787
* 1222 597
s 4789
+ 4790 1
s 1222
* 4792 5
s 4793
= 4791 4794
imp 4795 89
all 4796
imp 4797 89
* 1 4794
+ 4799 4789
= 17 4800
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 4798 4805
imp 4806 89
imp 4807 89
imp 4788 4808
imp 4809 89
imp 4810 89
imp 258 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
= 112 251
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 249 4824
imp 4825 89
= 446 289
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 287 4831
imp 4832 89
imp 3996 4833
imp 3748 4834
all 4835
all 4836
= 112 4762
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4761 4842
imp 4843 89
imp 4844 89
imp 4837 4845
imp 4846 89
imp 4847 89
imp 4826 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
spec 4817 5 1307
spec 4851 1 1307
= 243 4473
imp 4856 89
all 4857
imp 4858 89
+ 4478 51
= 127 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4859 4865
imp 4866 89
= 313 848
imp 4868 89
all 4869
imp 4870 89
= 313 1022
imp 4872 89
all 4873
imp 4874 89
* 51 127
s 4876
= 7 4877
imp 4878 89
all 4879
imp 4880 89
* 1 4877
+ 4882 5
= 446 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4881 4888
imp 4889 89
imp 4890 4468
imp 4875 4891
spec 4705 0 1307
spec 4892 51 4893
spec 317 446 1307
mp 4871 4894 4895
mp 4867 4896 1307
mp 258 1307 4897
= 5 597
imp 4899 89
* 281 446
s 4901
= 280 4902
imp 4903 89
all 4904
imp 4905 89
* 1 4902
+ 4907 278
= 590 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4906 4913
imp 4914 89
+ 281 1
= 4916 1222
imp 4917 89
all 4918
imp 4919 89
+ 4118 1
= 4921 1187
imp 4922 89
all 4923
imp 4924 89
* 4118 590
s 4926
= 7 4927
imp 4928 89
all 4929
imp 4930 89
* 1 4927
+ 4932 5
= 597 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 4931 4938
imp 4939 89
* 4118 127
s 4941
= 7 4942
imp 4943 89
all 4944
imp 4945 89
* 1 4942
+ 4947 5
= 446 4948
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 4946 4953
imp 4954 89
imp 4940 4955
imp 4925 4956
imp 774 4702
imp 4785 4958
all 4959
spec 4960 6 1307
spec 4957 58 4961
= 4921 6
imp 4963 89
all 4964
imp 4965 89
imp 4172 4966
spec 175 6 1307
spec 4967 597 4968
mp 1116 4969 1307
mp 4920 4962 4970
= 740 798
imp 4972 89
all 4973
imp 4974 89
* 380 590
s 4976
= 7 4977
imp 4978 89
all 4979
imp 4980 89
* 1 4977
+ 4982 5
= 597 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4981 4988
imp 4989 89
= 4117 4927
imp 4991 89
all 4992
imp 4993 89
+ 4932 3395
= 597 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4994 5000
imp 5001 89
imp 4990 5002
imp 4975 5003
* 281 597
s 5005
= 280 5006
imp 5007 89
all 5008
imp 5009 89
* 1 5006
+ 5011 278
= 765 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5010 5017
imp 5018 89
imp 774 5019
imp 1218 5020
all 5021
spec 5022 5 1307
spec 5004 1 5023
mp 1116 5024 1307
all 4960
= 169 1656
imp 5027 89
all 5028
imp 5029 89
imp 5030 808
all 5031
all 5032
= 740 1187
imp 5034 89
all 5035
imp 5036 89
imp 699 4990
imp 5037 5038
imp 5033 5039
= 169 1085
imp 5041 89
all 5042
imp 5043 89
* 168 798
s 5045
= 7 5046
imp 5047 89
all 5048
imp 5049 89
* 1 5046
+ 5051 5
= 1036 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 5050 5057
imp 5058 89
imp 5059 774
imp 5044 5060
all 5061
all 5062
imp 4702 774
imp 4785 5064
imp 5063 5065
all 5066
* 168 1036
s 5068
= 7 5069
imp 5070 89
all 5071
imp 5072 89
* 1 5069
+ 5074 5
= 1179 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5073 5080
imp 5081 89
imp 5082 807
imp 589 5083
all 5084
all 5085
imp 606 807
imp 815 5087
imp 5086 5088
all 5089
all 5090
* 168 1179
s 5092
= 7 5093
imp 5094 89
all 5095
imp 5096 89
* 1 5093
+ 5098 5
= 1084 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5097 5104
imp 5105 89
= 1036 599
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 596 5111
imp 5112 89
imp 5106 5113
imp 589 5114
all 5115
all 5116
= 765 718
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
imp 716 5122
imp 5123 89
imp 5124 5059
imp 815 5125
imp 5117 5126
all 5127
all 5128
all 5129
* 168 1084
s 5131
= 7 5132
imp 5133 89
all 5134
imp 5135 89
* 1 5132
+ 5137 5
= 1047 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
imp 5145 606
imp 589 5146
all 5147
all 5148
imp 822 5082
imp 815 5150
imp 5149 5151
all 5152
all 5153
all 5154
all 5155
= 1076 800
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 797 5161
imp 5162 89
imp 5163 606
imp 589 5164
all 5165
all 5166
= 1084 599
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 596 5172
imp 5173 89
imp 822 5174
imp 815 5175
imp 5167 5176
all 5177
all 5178
all 5179
all 5180
all 5181
spec 831 446 1307
spec 5182 127 5183
spec 5156 112 5184
spec 5130 17 5185
spec 5091 1022 5186
spec 5067 5 5187
spec 5040 1 5188
mp 5026 5189 1307
mp 3672 5190 1307
mp 277 5191 1307
mp 4702 5025 5192
mp 4915 4971 5193
intro 5194
= 25 765
imp 5196 89
all 5197
imp 5198 89
imp 2842 89
imp 5200 4172
imp 121 5201
spec 210 5 1307
spec 5202 597 5203
= 740 6
imp 5205 89
all 5206
imp 5207 89
imp 5208 121
spec 349 5 1307
spec 5209 597 5210
mp 3672 5211 1307
mp 5199 5204 5212
mp 4900 5213 1307
mp 1116 5195 5214
mp 296 1307 5215
intro 5216
* 6 17
s 5218
+ 5219 1
s 6
* 5221 127
s 5222
= 5220 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 5218
= 446 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
subst 3908 5 597 1307 3910
+ 1189 1
s 1187
* 5239 127
s 5240
= 5238 5241
imp 5242 89
all 5243
imp 5244 89
* 1 5241
+ 5246 1188
= 446 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 5245 5252
imp 5253 89
* 1222 112
s 5255
= 7 5256
imp 5257 89
all 5258
imp 5259 89
* 1 5256
+ 5261 5
= 127 5262
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
imp 5260 5267
imp 5268 89
= 1023 5256
imp 5270 89
all 5271
imp 5272 89
+ 5261 597
= 127 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5273 5279
imp 5280 89
* 1187 127
s 5282
= 2045 5283
imp 5284 89
all 5285
imp 5286 89
* 1 5283
+ 5288 765
= 446 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 5287 5294
imp 5295 89
= 7 5283
imp 5297 89
all 5298
imp 5299 89
+ 5288 5
= 446 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5300 5306
imp 5307 89
imp 5308 3179
imp 5296 5309
* 1408 446
s 5311
= 169 5312
imp 5313 89
all 5314
imp 5315 89
* 1 5312
+ 5317 17
= 590 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5316 5323
imp 5324 89
= 7 5312
imp 5326 89
all 5327
imp 5328 89
+ 5317 5
= 590 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5329 5335
imp 5336 89
imp 5337 104
imp 5325 5338
all 5339
= 169 4977
imp 5341 89
all 5342
imp 5343 89
+ 4982 17
= 597 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5344 5350
imp 5351 89
imp 4990 104
imp 5352 5353
all 5354
all 5355
= 765 540
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 538 5361
imp 5362 89
= 765 692
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 691 5368
imp 5369 89
imp 5370 104
imp 5363 5371
all 5372
all 5373
all 5374
spec 705 112 1307
spec 5375 17 5376
spec 5356 597 5377
spec 5340 590 5378
spec 5310 1 5379
* 1222 446
s 5381
= 1023 5382
imp 5383 89
all 5384
imp 5385 89
* 1 5382
+ 5387 597
= 590 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
imp 5386 5393
imp 5394 89
= 2045 1222
imp 5396 89
all 5397
imp 5398 89
= 1686 1187
imp 5400 89
all 5401
imp 5402 89
* 1187 590
s 5404
= 7 5405
imp 5406 89
all 5407
imp 5408 89
* 1 5405
+ 5410 5
= 597 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5409 5416
imp 5417 89
imp 5418 5308
imp 5403 5419
spec 4960 597 1307
spec 5420 590 5421
spec 92 1022 1307
mp 5399 5422 5423
mp 5395 5424 1307
mp 5281 5380 5425
= 169 503
imp 5427 89
all 5428
imp 5429 89
* 1 503
+ 5431 17
= 446 5432
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
imp 5430 5437
imp 5438 89
subst 5439 5 597 1307 1307
mp 5269 5426 5440
subst 5254 590 1 5441 1307
subst 5236 597 5 5237 5442
mp 296 1307 5443
intro 5444
mp 4900 5217 5445
intro 5446
dne 5447
intro 5448
intro 5449
gen 5450
gen 5451
mp 3675 1307 5452
mp 4677 5453 1307
intro 5454
mp 4680 4898 5455
intro 5456
mp 4683 4855 5457
intro 5458
mp 4853 4854 5459
intro 5460
intro 5461
mp 4706 1307 1307
intro 5463
intro 5464
mp 4708 1307 5465
intro 5466
dne 5467
mp 4706 5462 5468
intro 5469
mp 4677 1307 1307
intro 5471
intro 5472
mp 4708 1307 5473
intro 5474
dne 5475
mp 4677 5470 5476
intro 5477
mp 4709 5478 1307
mp 4819 1307 5479
intro 5480
gen 5481
mp 4711 1307 5482
intro 5483
dne 5484
mp 4781 1307 5485
intro 5486
gen 5487
mp 4714 4754 5488
intro 5489
dne 5490
intro 5491
mp 754 1307 1307
intro 5493
intro 5494
mp 837 1307 5495
intro 5496
dne 5497
mp 754 5492 5498
intro 5499
mp 835 1307 1307
intro 5501
intro 5502
mp 837 1307 5503
intro 5504
dne 5505
mp 835 5500 5506
intro 5507
mp 838 1307 1307
intro 5509
intro 5510
mp 840 1307 5511
intro 5512
dne 5513
mp 838 5508 5514
intro 5515
mp 840 1307 4419
intro 5517
dne 5518
mp 258 5516 5519
intro 5520
mp 841 5521 1307
mp 4689 1307 5522
intro 5523
gen 5524
mp 843 1307 5525
intro 5526
dne 5527
mp 4662 1307 5528
intro 5529
gen 5530
mp 846 1307 5531
intro 5532
dne 5533
intro 5534
gen 5535
gen 5536
mp 889 4635 5537
intro 5538
* 380 597
s 5540
= 7 5541
imp 5542 89
all 5543
imp 5544 89
* 1 5541
+ 5546 5
= 765 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5545 5552
imp 5553 89
imp 5554 89
all 5555
imp 807 89
all 5557
imp 5558 89
= 1036 270
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 268 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
all 5569
spec 417 590 1307
spec 5570 446 5571
spec 5559 5 5572
= 169 5541
imp 5574 89
all 5575
imp 5576 89
+ 5546 17
= 765 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5577 5583
imp 5584 89
* 636 765
s 5586
= 7 5587
imp 5588 89
all 5589
imp 5590 89
* 1 5587
+ 5592 5
= 798 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5591 5598
imp 5599 89
* 636 590
s 5601
= 169 5602
imp 5603 89
all 5604
imp 5605 89
* 1 5602
+ 5607 17
= 597 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5606 5613
imp 5614 89
= 7 5602
imp 5616 89
all 5617
imp 5618 89
+ 5607 5
= 597 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5619 5625
imp 5626 89
imp 5627 104
imp 5615 5628
* 638 597
s 5630
= 169 5631
imp 5632 89
all 5633
imp 5634 89
* 1 5631
+ 5636 17
= 765 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5635 5642
imp 5643 89
= 7 5631
imp 5645 89
all 5646
imp 5647 89
+ 5636 5
= 765 5649
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 5648 5654
imp 5655 89
imp 5656 104
imp 5644 5657
all 5658
* 380 765
s 5660
= 169 5661
imp 5662 89
all 5663
imp 5664 89
* 1 5661
+ 5666 17
= 798 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5665 5672
imp 5673 89
= 7 5661
imp 5675 89
all 5676
imp 5677 89
+ 5666 5
= 798 5679
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 5678 5684
imp 5685 89
imp 5686 104
imp 5674 5687
all 5688
all 5689
= 1036 540
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 538 5695
imp 5696 89
= 1036 692
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 691 5702
imp 5703 89
imp 5704 104
imp 5697 5705
all 5706
all 5707
all 5708
spec 705 446 1307
spec 5709 127 5710
spec 5690 17 5711
spec 5659 1 5712
spec 5629 5 5713
= 740 127
imp 5715 89
all 5716
imp 5717 89
= 637 446
imp 5719 89
all 5720
imp 5721 89
imp 5600 5627
imp 5722 5723
imp 758 5060
all 5725
spec 5726 17 1307
spec 5724 1 5727
mp 5718 5728 1307
mp 5554 5729 1307
mp 4116 5714 5730
mp 4306 5731 1307
subst 5600 1 5 5732 1307
mp 5585 1307 5733
intro 5734
gen 5735
mp 5556 5573 5736
intro 5737
dne 5738
intro 5739
intro 5740
intro 5741
gen 5742
gen 5743
gen 5744
gen 5745
gen 5746
gen 5747
gen 5748
mp 832 5539 5749
intro 5750
imp 445 365
imp 326 5752
all 5753
+ 446 17
+ 5755 1
= 5756 5
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 5754 5761
imp 5762 89
imp 5763 89
imp 326 5764
imp 5765 89
imp 5766 89
all 5767
+ 2846 1
= 5769 5
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 368 5774
imp 5775 89
imp 5776 89
imp 326 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
spec 378 113 1307
spec 5782 5 5783
imp 807 277
imp 948 5785
all 5786
all 5787
imp 5788 89
imp 1004 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 774 725
imp 758 5798
all 5799
all 5800
imp 5801 89
all 5802
+ 446 1
= 5804 5
imp 5805 89
all 5806
imp 5807 89
imp 1319 365
imp 326 5809
all 5810
= 1030 5
imp 5812 89
all 5813
imp 5814 89
imp 807 725
imp 948 5816
all 5817
all 5818
imp 5819 89
all 5820
imp 5821 89
imp 5815 5822
imp 5811 5823
imp 326 5824
= 4156 5
imp 5826 89
all 5827
imp 5828 89
imp 5059 725
imp 589 5830
all 5831
all 5832
imp 5833 89
all 5834
imp 5835 89
imp 5829 5836
imp 368 5837
imp 326 5838
all 5839
= 1179 599
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 596 5845
imp 5846 89
imp 5847 725
imp 589 5848
all 5849
all 5850
imp 5851 89
all 5852
imp 5853 89
imp 4168 5854
imp 368 5855
imp 326 5856
all 5857
all 5858
spec 738 127 1307
spec 5859 112 5860
spec 5840 17 5861
spec 5825 1 5862
mp 326 5863 1307
mp 5754 5864 1307
= 5804 5755
imp 5866 89
all 5867
imp 5868 89
= 1030 2846
imp 5870 89
all 5871
imp 5872 89
imp 5773 5815
imp 5873 5874
= 4156 17
imp 5876 89
all 5877
imp 5878 89
imp 108 5829
imp 5879 5880
all 5881
+ 127 5
spec 125 127 1307
spec 5882 5883 5884
spec 5875 1 5885
= 5883 5883
spec 5867 5 1307
refl 5883
law 5889
mp 5887 5888 5890
intro 5891
mp 5869 5886 5892
mp 5760 5893 1307
mp 5808 5865 5894
= 1046 1121
imp 5896 89
all 5897
imp 5898 89
+ 1126 446
= 17 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5899 5905
imp 5906 89
imp 5059 277
imp 1116 5908
all 5909
all 5910
imp 5911 89
imp 5907 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
= 637 4593
imp 5921 89
all 5922
imp 5923 89
* 1 4593
+ 5925 127
= 5 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5924 5931
imp 5932 89
= 127 4695
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 4693 5938
imp 5939 89
= 112 4695
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 4693 5945
imp 5946 89
imp 5940 5947
imp 948 5948
all 5949
all 5950
imp 5951 89
imp 5933 5952
imp 5953 89
imp 5954 89
all 5955
imp 1319 494
imp 326 5957
all 5958
= 8 590
imp 5960 89
all 5961
imp 5962 89
imp 5963 575
imp 326 5964
all 5965
* 848 127
s 5967
= 169 5968
imp 5969 89
all 5970
imp 5971 89
* 1 5968
+ 5973 17
= 5 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
imp 5972 5979
imp 5980 89
= 446 599
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 596 5986
imp 5987 89
imp 5988 613
imp 1116 5989
all 5990
all 5991
imp 5992 89
imp 5981 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 361 5998
imp 5966 5999
imp 571 6000
imp 361 450
imp 326 6002
all 6003
= 5 4299
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 4298 6009
imp 6010 89
= 590 767
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 764 6016
imp 6017 89
= 112 767
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 764 6023
imp 6024 89
imp 6018 6025
imp 589 6026
all 6027
all 6028
imp 6029 89
imp 6011 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 445 6035
imp 6004 6036
imp 441 6037
all 6038
spec 629 1 1307
spec 628 5 6040
spec 6039 112 6041
spec 6001 17 6042
mp 322 6043 1307
mp 5959 6044 1307
= 5769 17
imp 6046 89
all 6047
imp 6048 89
= 113 2846
imp 6050 89
all 6051
imp 6052 89
= 128 1684
imp 6054 89
all 6055
imp 6056 89
+ 1684 1
= 6058 5
imp 6059 89
all 6060
imp 6061 89
imp 6062 710
imp 6057 6063
= 5804 17
imp 6065 89
all 6066
imp 6067 89
imp 108 5808
imp 6068 6069
all 6070
spec 125 17 1307
spec 6071 5755 6072
spec 6064 5 6073
+ 17 446
= 6075 5755
spec 6051 446 1307
+ 1 112
= 113 6078
spec 15 17 1307
spec 6079 446 6080
mp 6076 6077 6081
intro 6082
mp 6053 6074 6083
mp 6049 6084 1307
mp 117 6045 6085
= 1655 1449
imp 6087 89
all 6088
imp 6089 89
+ 1454 590
= 17 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6090 6096
imp 6097 89
imp 5082 277
imp 1444 6099
all 6100
all 6101
imp 6102 89
imp 6098 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
spec 6109 1 1307
imp 807 5947
imp 948 6113
all 6114
all 6115
imp 6116 89
imp 5933 6117
imp 6118 89
spec 5915 17 1307
mp 5933 1307 1307
= 446 4983
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 4981 6126
imp 6127 89
= 127 4983
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 4981 6133
imp 6134 89
imp 6128 6135
imp 4164 6136
= 446 767
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 764 6142
imp 6143 89
imp 6018 6144
imp 1444 6145
all 6146
spec 6147 5 1307
spec 6137 1 6148
mp 948 6149 1307
* 380 798
s 6151
= 7 6152
imp 6153 89
all 6154
imp 6155 89
* 1 6152
+ 6157 5
= 1036 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6156 6163
imp 6164 89
imp 6165 6128
imp 4164 6166
imp 5082 6018
imp 1444 6168
all 6169
spec 6170 5 1307
spec 6167 1 6171
mp 948 6172 1307
mp 807 6173 1307
mp 5940 6150 6174
intro 6175
intro 6176
gen 6177
gen 6178
mp 6116 6121 6179
intro 6180
mp 6119 6120 6181
intro 6182
mp 5917 6112 6183
intro 6184
intro 6185
mp 5951 1307 1307
intro 6187
intro 6188
mp 5953 1307 6189
intro 6190
dne 6191
mp 5951 6186 6192
intro 6193
intro 6121
intro 6195
mp 5953 1307 6196
intro 6197
dne 6198
mp 5933 6194 6199
intro 6200
mp 5954 6201 1307
mp 6111 1307 6202
intro 6203
gen 6204
mp 5956 6086 6205
intro 6206
dne 6207
mp 5920 1307 6208
intro 6209
gen 6210
mp 5803 5895 6211
intro 6212
dne 6213
intro 6214
mp 5760 1307 1307
intro 6216
intro 6217
mp 5762 1307 6218
intro 6219
dne 6220
mp 5760 6215 6221
intro 6222
mp 5754 1307 1307
intro 6224
intro 6225
mp 5762 1307 6226
intro 6227
dne 6228
mp 5754 6223 6229
intro 6230
mp 5763 1307 1307
intro 6232
intro 6233
mp 5765 1307 6234
intro 6235
dne 6236
mp 5763 6231 6237
intro 6238
mp 326 1307 1307
intro 6240
intro 6241
mp 5765 1307 6242
intro 6243
dne 6244
mp 326 6239 6245
intro 6246
mp 5766 6247 1307
mp 5797 1307 6248
intro 6249
gen 6250
mp 5768 5784 6251
intro 6252
dne 6253
gen 6254
gen 6255
gen 6256
gen 6257
mp 791 5751 6258
intro 6259
= 169 127
imp 6261 89
all 6262
imp 6263 89
imp 774 5947
imp 6264 6265
all 6266
all 6267
imp 6268 89
all 6269
imp 6270 89
imp 361 6271
all 6272
= 25 17
imp 6274 89
all 6275
imp 6276 89
spec 6272 5 1307
spec 92 5 1307
mp 6277 6278 6279
intro 6280
= 169 636
imp 6282 89
all 6283
imp 6284 89
imp 6285 6265
all 6286
all 6287
imp 6288 89
all 6289
imp 6290 89
imp 501 6291
imp 6272 6292
all 6293
= 2 17
imp 6295 89
all 6296
imp 6297 89
imp 262 726
all 6299
all 6300
imp 6301 89
all 6302
imp 6303 89
imp 6298 6304
ind 6272
= 0 270
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 268 6311
imp 6312 89
imp 4702 6313
imp 262 6314
all 6315
all 6316
spec 6302 0 1307
= 169 17
imp 6319 89
all 6320
imp 6321 89
spec 181 5 1307
= 740 0
imp 6324 89
all 6325
imp 6326 89
imp 97 4172
imp 6327 6328
spec 4185 0 4186
spec 6329 5 6330
mp 262 6331 1307
spec 97 5 1307
mp 6298 6332 6333
mp 6322 6323 6334
intro 6335
dne 6336
intro 6337
intro 6338
gen 6339
gen 6340
mp 6317 6318 6341
intro 6342
intro 6343
mp 6305 6306 6344
mp 361 1307 1307
= 169 638
imp 6347 89
all 6348
imp 6349 89
imp 807 613
imp 6350 6351
all 6352
all 6353
imp 6354 89
all 6355
imp 6356 89
imp 4990 89
all 6358
imp 774 89
all 6360
imp 6361 89
= 798 270
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 268 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
all 6372
spec 417 446 1307
spec 6373 127 6374
spec 6362 5 6375
imp 5059 6025
imp 852 6377
all 6378
all 6379
imp 6380 89
all 6381
imp 6382 89
* 636 446
s 6384
= 169 6385
imp 6386 89
all 6387
imp 6388 89
* 1 6385
+ 6390 17
= 5 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6389 6396
imp 6397 89
imp 6144 6025
imp 758 6399
all 6400
all 6401
imp 6402 89
imp 6398 6403
imp 6404 89
imp 6405 89
all 6406
= 313 446
imp 6408 89
all 6409
imp 6410 89
= 59 590
imp 6412 89
all 6413
imp 6414 89
imp 1319 6415
imp 326 6416
all 6417
* 638 590
s 6419
= 169 6420
imp 6421 89
all 6422
imp 6423 89
* 1 6420
+ 6425 17
= 5 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 6424 6431
imp 6432 89
= 590 800
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 797 6438
imp 6439 89
= 112 800
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 797 6445
imp 6446 89
imp 6440 6447
imp 948 6448
all 6449
all 6450
imp 6451 89
imp 6433 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 1319 6457
imp 6418 6458
imp 6411 6459
= 313 590
imp 6461 89
all 6462
imp 6463 89
= 59 597
imp 6465 89
all 6466
imp 6467 89
imp 361 6468
imp 326 6469
all 6470
= 5 5578
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 5577 6476
imp 6477 89
= 597 5052
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 5050 6483
imp 6484 89
= 112 5052
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 5050 6490
imp 6491 89
imp 6485 6492
imp 589 6493
all 6494
all 6495
imp 6496 89
imp 6478 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 5963 6502
imp 6471 6503
imp 6464 6504
all 6505
= 765 599
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 596 6511
imp 6512 89
imp 6513 613
imp 589 6514
all 6515
all 6516
imp 6517 89
imp 585 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 361 6523
imp 578 6524
imp 571 6525
all 6526
all 6527
spec 629 5 1307
spec 6528 112 6529
spec 6506 17 6530
spec 6460 1 6531
mp 441 6532 1307
= 8 597
imp 6534 89
all 6535
imp 6536 89
imp 6537 6415
imp 326 6538
spec 6539 1 1307
mp 326 6540 1307
= 128 590
imp 6542 89
all 6543
imp 6544 89
= 25 446
imp 6546 89
all 6547
imp 6548 89
imp 5808 108
imp 6549 6550
spec 125 1 1307
spec 124 112 6552
spec 6551 446 6553
mp 445 6554 1307
mp 6545 6555 1307
mp 5963 6541 6556
intro 6557
intro 6558
gen 6559
mp 453 6533 6560
= 4156 127
imp 6562 89
all 6563
imp 6564 89
imp 4168 108
imp 5199 6566
spec 124 590 6552
spec 6567 112 6568
* 636 597
s 6570
= 7 6571
imp 6572 89
all 6573
imp 6574 89
* 1 6571
+ 6576 5
= 765 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6575 6582
imp 6583 89
= 8 765
imp 6585 89
all 6586
imp 6587 89
imp 6584 6588
= 8 798
imp 6590 89
all 6591
imp 6592 89
imp 807 6593
all 6594
= 8 1036
imp 6596 89
all 6597
imp 6598 89
imp 5566 6599
all 6600
all 6601
spec 634 590 1307
spec 6602 446 6603
spec 6595 17 6604
spec 6589 1 6605
mp 4990 6606 1307
mp 6537 6569 6607
mp 6565 6608 1307
mp 445 6561 6609
imp 5082 6447
imp 3561 6611
all 6612
all 6613
imp 6614 89
all 6615
imp 6616 89
spec 6615 1 1307
= 5 446
imp 6619 89
= 740 597
imp 6621 89
all 6622
imp 6623 89
= 590 5679
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 5678 6629
imp 6630 89
= 127 5679
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 5678 6636
imp 6637 89
imp 6631 6638
imp 6624 6639
= 446 5052
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 5050 6645
imp 6646 89
imp 6485 6647
imp 1116 6648
all 6649
spec 6650 5 1307
spec 6640 1 6651
mp 758 6652 1307
* 380 1036
s 6654
= 7 6655
imp 6656 89
all 6657
imp 6658 89
* 1 6655
+ 6660 5
= 1179 6661
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 6659 6666
imp 6667 89
imp 6668 6631
imp 6624 6669
imp 5106 6485
imp 1116 6671
all 6672
spec 6673 5 1307
spec 6670 1 6674
mp 758 6675 1307
mp 5059 6676 1307
mp 6144 6653 6677
intro 6678
spec 5202 446 5203
spec 5209 446 5210
mp 852 6681 1307
mp 2965 6680 6682
mp 6620 6683 1307
mp 758 6679 6684
mp 6025 1307 6685
intro 6686
* 6 765
s 6688
= 169 6689
imp 6690 89
all 6691
imp 6692 89
* 1 6689
+ 6694 17
= 127 6695
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 6693 6700
imp 6701 89
subst 3908 5 446 1307 3910
* 848 798
s 6704
= 7 6705
imp 6706 89
all 6707
imp 6708 89
* 1 6705
+ 6710 5
= 1036 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6709 6716
imp 6717 89
* 1022 765
s 6719
= 7 6720
imp 6721 89
all 6722
imp 6723 89
* 1 6720
+ 6725 5
= 127 6726
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 6724 6731
imp 6732 89
= 637 6705
imp 6734 89
all 6735
imp 6736 89
+ 6710 127
= 1036 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6737 6743
imp 6744 89
* 1022 1036
s 6746
= 1046 6747
imp 6748 89
all 6749
imp 6750 89
* 1 6747
+ 6752 446
= 1179 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 6751 6758
imp 6759 89
= 7 6747
imp 6761 89
all 6762
imp 6763 89
+ 6752 5
= 1179 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6764 6770
imp 6771 89
imp 6772 1513
imp 6760 6773
* 1222 1179
s 6775
= 169 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 17
= 1084 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
= 7 6776
imp 6790 89
all 6791
imp 6792 89
+ 6781 5
= 1084 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6793 6799
imp 6800 89
imp 6801 104
imp 6789 6802
all 6803
* 380 1084
s 6805
= 169 6806
imp 6807 89
all 6808
imp 6809 89
* 1 6806
+ 6811 17
= 1047 6812
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 6810 6817
imp 6818 89
= 7 6806
imp 6820 89
all 6821
imp 6822 89
+ 6811 5
= 1047 6824
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 6823 6829
imp 6830 89
imp 6831 104
imp 6819 6832
all 6833
all 6834
= 1076 540
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 538 6840
imp 6841 89
= 1076 692
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 691 6847
imp 6848 89
imp 6849 104
imp 6842 6850
all 6851
all 6852
all 6853
spec 705 798 1307
spec 6854 765 6855
spec 6835 446 6856
spec 6804 112 6857
spec 6774 1 6858
mp 6745 6859 1307
mp 6718 6860 1307
subst 6733 112 1 6861 1307
intro 6862
* 6 1036
s 6864
= 169 6865
imp 6866 89
all 6867
imp 6868 89
* 1 6865
+ 6870 17
= 1179 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6869 6876
imp 6877 89
subst 3220 446 5 6703 3281
subst 6878 5 446 6879 1307
mp 6718 6863 6880
subst 6702 446 5 6703 6881
mp 6025 1307 6882
intro 6883
mp 6620 6687 6884
intro 6885
dne 6886
intro 6887
intro 6888
gen 6889
gen 6890
mp 6380 6618 6891
intro 6892
intro 6893
mp 6402 1307 1307
intro 6895
intro 6896
mp 6404 1307 6897
intro 6898
dne 6899
mp 6402 6894 6900
intro 6901
mp 6398 1307 1307
intro 6903
intro 6904
mp 6404 1307 6905
intro 6906
dne 6907
mp 6398 6902 6908
intro 6909
mp 6405 6910 1307
mp 6617 1307 6911
intro 6912
gen 6913
mp 6407 6610 6914
intro 6915
dne 6916
mp 6383 1307 6917
intro 6918
gen 6919
mp 6359 6376 6920
intro 6921
dne 6922
mp 6357 1307 6923
intro 6924
gen 6925
mp 6270 6346 6926
intro 6927
dne 6928
intro 6929
= 25 168
imp 6931 89
all 6932
imp 6933 89
imp 186 108
imp 6934 6935
spec 124 193 6552
spec 6936 17 6937
spec 102 1 1307
mp 102 6938 6939
mp 501 6940 1307
mp 361 6930 6941
intro 6942
intro 6943
gen 6944
mp 6294 6345 6945
mp 6273 6281 6946
intro 6947
intro 6948
intro 6949
gen 6950
gen 6951
gen 6952
gen 6953
mp 739 6260 6954
intro 6955
+ 548 5
= 6957 446
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 691 6962
imp 6963 89
+ 548 17
= 6965 446
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 538 6970
imp 6971 89
= 740 6385
imp 6973 89
all 6974
imp 6975 89
* 6385 1
+ 6977 112
= 6978 590
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
imp 6976 6983
imp 6984 89
= 7 6385
imp 6986 89
all 6987
imp 6988 89
+ 6977 5
= 6990 590
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 6989 6995
imp 6996 89
imp 6997 2842
imp 6985 6998
* 6420 1
+ 7000 17
= 7001 597
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6424 7006
imp 7007 89
= 7 6420
imp 7009 89
all 7010
imp 7011 89
+ 7000 5
= 7013 597
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 7012 7018
imp 7019 89
imp 7020 104
imp 7008 7021
all 7022
= 662 765
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 661 7028
imp 7029 89
= 386 765
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
imp 384 7035
imp 7036 89
imp 7037 104
imp 7030 7038
all 7039
all 7040
spec 681 127 1307
spec 7041 263 7042
spec 7023 5 7043
spec 6999 1 7044
+ 6390 5
= 590 7046
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
imp 6989 7051
imp 7052 89
imp 7053 6997
* 592 1
+ 7055 5
= 7056 597
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 596 7061
imp 7062 89
imp 606 7063
all 7064
= 765 270
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 268 7070
imp 7071 89
= 400 765
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
imp 268 7077
imp 7078 89
imp 7072 7079
all 7080
all 7081
spec 686 127 1307
spec 7082 112 7083
spec 7065 17 7084
spec 7054 5 7085
mp 547 7086 1307
mp 6972 7045 7087
spec 7054 1 7085
mp 699 7089 1307
mp 6964 7088 7090
intro 7091
intro 7092
gen 7093
gen 7094
gen 7095
gen 7096
gen 7097
mp 706 6956 7098
intro 7099
mp 268 1307 1307
intro 7101
intro 7102
mp 276 1307 7103
intro 7104
dne 7105
mp 268 1307 7106
mp 274 1307 1307
intro 7108
intro 7109
mp 276 1307 7110
intro 7111
dne 7112
spec 6967 1 1307
* 506 5
+ 7115 17
= 7116 1
subst 3285 127 270 1307 3449
= 7116 42
= 548 539
spec 66 264 1307
spec 7120 1 7121
refl 400
law 7123
subst 7119 399 269 7122 7124
subst 7117 270 127 7118 7125
mp 401 7114 7126
intro 7127
mp 6969 1307 7128
intro 7129
gen 7130
mp 273 7113 7131
intro 7132
dne 7133
mp 404 7107 7134
intro 7135
intro 7136
gen 7137
gen 7138
gen 7139
gen 7140
mp 687 7100 7141
intro 7142
imp 648 89
all 7144
+ 643 17
= 644 7146
= 3424 6078
imp 7148 1352
spec 3433 17 3434
spec 7149 643 7150
+ 3792 127
= 7152 1
+ 3780 112
+ 3792 112
= 7154 7155
imp 361 2842
imp 121 7157
spec 214 5 1307
spec 7158 1 7159
= 740 638
imp 7161 89
all 7162
imp 7163 89
= 637 848
imp 7165 89
all 7166
imp 7167 89
+ 952 112
= 7169 590
+ 3780 127
= 7171 590
imp 7172 204
imp 7170 7173
imp 7168 7174
= 1046 1022
imp 7176 89
all 7177
imp 7178 89
+ 1120 127
= 7180 597
* 848 1
+ 7182 446
= 7183 597
imp 7184 204
imp 7181 7185
imp 7179 7186
all 7187
= 1655 1222
imp 7189 89
all 7190
imp 7191 89
+ 1448 446
= 7193 765
* 1022 1
+ 7195 17
= 7196 765
imp 7197 204
imp 7194 7198
imp 7192 7199
all 7200
all 7201
= 637 1187
imp 7203 89
all 7204
imp 7205 89
+ 1223 112
= 7207 798
* 1222 1
+ 7209 17
= 7210 798
imp 7211 204
imp 7208 7212
imp 7206 7213
all 7214
all 7215
all 7216
= 644 1036
= 647 1036
imp 7219 204
imp 7218 7220
imp 642 7221
all 7222
all 7223
all 7224
all 7225
spec 656 446 1307
spec 7226 127 7227
spec 7217 17 7228
spec 7202 112 7229
spec 7188 1 7230
spec 7175 5 7231
mp 7164 7232 1307
mp 648 7233 1307
mp 645 7234 1307
mp 108 7160 7235
= 1046 848
imp 7237 89
all 7238
imp 7239 89
= 7152 590
= 7154 590
imp 7242 361
imp 7241 7243
imp 7240 7244
= 1655 1022
imp 7246 89
all 7247
imp 7248 89
+ 1120 446
= 7250 597
+ 7182 127
= 7252 597
imp 7253 204
imp 7251 7254
imp 7249 7255
all 7256
= 1023 1222
imp 7258 89
all 7259
imp 7260 89
+ 1448 590
= 7262 765
imp 7263 7198
imp 7261 7264
all 7265
all 7266
spec 7217 112 7228
spec 7267 17 7268
spec 7257 5 7269
spec 7245 1 7270
mp 642 7271 1307
mp 645 7272 1307
mp 648 7273 1307
mp 204 7236 7274
subst 3908 5 1 7275 3910
subst 2843 1 5 7276 3021
refl 7146
law 7278
subst 7156 5 1 7277 7279
= 1 7169
refl 647
law 7282
subst 7281 647 446 1307 7283
subst 3269 647 7146 7280 7284
subst 7153 446 7146 7285 1307
mp 7147 7151 7286
mp 1351 1307 7287
intro 7288
gen 7289
mp 7145 1307 7290
intro 7291
dne 7292
mp 37 1307 7293
intro 7294
gen 7295
mp 665 1307 7296
intro 7297
dne 7298
intro 7299
mp 673 1307 1307
intro 7301
intro 7302
mp 675 1307 7303
intro 7304
dne 7305
mp 673 7300 7306
intro 7307
mp 384 1307 1307
intro 7309
intro 7310
mp 675 1307 7311
intro 7312
dne 7313
mp 384 7308 7314
intro 7315
mp 676 7316 1307
intro 7317
mp 666 1307 1307
intro 7319
intro 7320
mp 668 1307 7321
intro 7322
dne 7323
mp 666 7318 7324
intro 7325
mp 661 1307 1307
intro 7327
intro 7328
mp 668 1307 7329
intro 7330
dne 7331
mp 661 7326 7332
intro 7333
mp 669 7334 1307
intro 7335
intro 7336
gen 7337
gen 7338
gen 7339
gen 7340
mp 682 7143 7341
intro 7342
s 7152
+ 7344 1
= 7345 7152
imp 7346 89
all 7347
imp 7348 89
spec 181 644 1307
+ 7169 1
= 7351 7152
imp 7352 89
all 7353
imp 7354 89
= 7345 7169
imp 7356 89
all 7357
imp 7358 89
+ 4344 446
s 7360
+ 7361 1
* 848 17
+ 7363 127
= 7362 7364
imp 7365 89
all 7366
imp 7367 89
+ 7364 1
= 7369 5
imp 7370 89
all 7371
imp 7372 89
= 7362 5
imp 7374 89
all 7375
imp 7376 89
imp 7373 7377
imp 7368 7378
* 1022 127
+ 7380 590
s 7381
+ 7382 1
= 7383 17
imp 7384 89
all 7385
imp 7386 89
= 7383 5
imp 7388 89
all 7389
imp 7390 89
imp 108 7391
imp 7387 7392
all 7393
s 644
spec 125 7395 1307
spec 7394 647 7396
spec 7379 644 7397
+ 3792 638
+ 7399 1
= 7400 7169
imp 7401 89
all 7402
imp 7403 89
= 7345 7399
imp 7405 89
all 7406
imp 7407 89
+ 4344 848
= 7362 7409
imp 7410 89
all 7411
imp 7412 89
+ 7409 1
= 7414 5
imp 7415 89
all 7416
imp 7417 89
imp 7418 7377
imp 7413 7419
+ 643 636
spec 7394 7421 7396
spec 7420 647 7422
+ 3792 636
+ 7424 1
= 7425 7399
imp 7426 89
all 7427
imp 7428 89
= 7345 7424
imp 7430 89
all 7431
imp 7432 89
+ 4344 638
= 7362 7434
imp 7435 89
all 7436
imp 7437 89
+ 7434 1
= 7439 5
imp 7440 89
all 7441
imp 7442 89
imp 7443 7377
imp 7438 7444
+ 643 380
spec 7394 7446 7396
spec 7445 7421 7447
= 7395 7446
= 7344 1
imp 7450 7377
spec 110 7395 1307
spec 7451 7446 7452
= 1 7424
addS 643 112
law 7455
refl 7446
law 7457
subst 7454 7446 7395 7456 7458
mp 7449 7453 7459
mp 7433 7448 7460
+ 3792 1
= 7462 3792
imp 7463 89
all 7464
imp 7465 89
+ 4344 1
= 7467 4344
imp 7468 89
all 7469
imp 7470 89
+ 4344 5
= 7439 7472
imp 7473 89
all 7474
imp 7475 89
imp 1314 7476
imp 7471 7477
+ 7380 1
= 7479 7380
imp 7480 89
all 7481
imp 7482 89
+ 7380 17
+ 7484 1
+ 7380 5
= 7485 7486
imp 7487 89
all 7488
imp 7489 89
imp 108 7490
imp 7483 7491
all 7492
+ 5381 1
= 7494 112
imp 7495 89
all 7496
imp 7497 89
+ 5381 17
+ 7499 1
= 7500 135
imp 7501 89
all 7502
imp 7503 89
imp 108 7504
imp 7498 7505
all 7506
all 7507
spec 144 643 1307
spec 7508 643 7509
spec 7493 380 7510
spec 7478 636 7511
spec 92 643 1307
mp 7466 7512 7513
mp 642 7514 1307
mp 7429 7461 7515
mp 7408 7423 7516
+ 952 1
= 7518 7169
imp 7519 89
all 7520
imp 7521 89
= 7400 952
imp 7523 89
all 7524
imp 7525 89
= 7414 7363
imp 7527 89
all 7528
imp 7529 89
+ 7363 1
= 7531 5
imp 7532 89
all 7533
imp 7534 89
imp 7535 7418
imp 7530 7536
+ 7380 1022
+ 7538 1
= 7539 17
imp 7540 89
all 7541
imp 7542 89
= 7539 5
imp 7544 89
all 7545
imp 7546 89
imp 108 7547
imp 7543 7548
all 7549
spec 125 7421 1307
spec 7550 646 7551
spec 7537 647 7552
* 638 168
+ 7554 1
= 7555 952
imp 7556 89
all 7557
imp 7558 89
= 7400 7554
imp 7560 89
all 7561
imp 7562 89
* 848 380
= 7414 7564
imp 7565 89
all 7566
imp 7567 89
+ 7564 1
= 7569 5
imp 7570 89
all 7571
imp 7572 89
imp 7573 7418
imp 7568 7574
* 636 6
spec 7550 7576 7551
spec 7575 646 7577
= 7421 7576
= 7399 1
imp 7580 7418
spec 110 7421 1307
spec 7581 7576 7582
= 1 7554
mulS 636 5
law 7585
refl 7576
law 7587
subst 7584 7576 7421 7586 7588
mp 7579 7583 7589
mp 7563 7578 7590
= 7569 1120
imp 7592 89
all 7593
imp 7594 89
imp 4172 7595
imp 4343 7596
= 1023 1022
imp 7598 89
all 7599
imp 7600 89
* 1022 17
+ 7602 1
= 7603 1448
imp 7604 89
all 7605
imp 7606 89
imp 108 7607
imp 7601 7608
all 7609
= 2045 112
imp 7611 89
all 7612
imp 7613 89
* 1222 17
+ 7615 1
= 7616 148
imp 7617 89
all 7618
imp 7619 89
imp 108 7620
imp 7614 7621
all 7622
all 7623
spec 157 636 1307
spec 7624 636 7625
spec 7610 6 7626
spec 7597 1 7627
mp 4339 7628 4378
mp 186 7629 1307
mp 7559 7591 7630
mp 7526 7553 7631
= 647 647
spec 7520 17 1307
mp 7633 7634 7283
intro 7635
mp 7522 7632 7636
mp 7404 7517 7637
mp 7359 7398 7638
= 647 644
= 7169 1
imp 7641 7373
spec 110 647 1307
spec 7642 644 7643
= 1 7152
refl 644
law 7646
subst 7645 644 446 1307 7647
subst 7641 446 644 7648 1307
mp 7640 7644 7649
mp 7355 7639 7650
mp 7349 7350 7651
intro 7652
imp 204 89
spec 236 1 1307
spec 235 5 7655
mp 7654 7656 1307
mp 186 7653 7657
intro 7658
dne 7659
intro 7660
intro 7661
intro 7662
gen 7663
gen 7664
gen 7665
gen 7666
gen 7667
gen 7668
mp 657 7343 7669
intro 7670
+ 5 269
= 7672 127
spec 6547 269 1307
* 5 506
+ 17 7675
= 7676 1
= 25 42
spec 15 5 1307
spec 7678 269 7679
subst 7677 270 127 7118 7680
mp 7673 7674 7681
intro 7682
mp 6549 1307 7683
intro 7684
gen 7685
mp 273 7113 7686
intro 7687
dne 7688
intro 7689
gen 7690
gen 7691
gen 7692
gen 7693
mp 635 7671 7694
intro 7695
= 7 127
imp 7697 89
all 7698
imp 7699 89
* 6 446
s 7701
* 7702 1
* 6385 17
s 7704
= 7703 7705
imp 7706 89
all 7707
imp 7708 89
imp 7700 7709
all 7710
imp 7711 89
all 7712
imp 204 450
imp 326 7714
all 7715
* 6 590
s 7717
* 7718 1
* 4977 17
s 7720
= 7719 7721
imp 7722 89
all 7723
imp 7724 89
imp 501 7725
all 7726
imp 7727 89
all 7728
imp 7729 89
imp 7716 7730
imp 441 7731
spec 520 17 1307
spec 7732 5 7733
mp 571 7734 1307
mp 578 7735 1307
+ 6390 112
= 5 7737
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 6976 7742
imp 7743 89
imp 774 6025
imp 758 7745
all 7746
all 7747
imp 7748 89
imp 7744 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
s 7115
* 505 446
+ 7756 17
* 7755 7757
+ 446 7758
= 7759 540
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 538 7764
imp 7765 89
* 6420 112
s 7767
* 6419 597
+ 7769 127
* 7768 7770
+ 597 7771
= 7772 599
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 596 7777
imp 7778 89
imp 606 7779
imp 589 7780
all 7781
all 7782
imp 7783 89
imp 7766 7784
imp 7785 89
s 399
* 263 127
+ 7788 5
* 7787 7789
+ 127 7790
spec 7752 7791 1307
= 25 505
imp 7793 89
all 7794
imp 7795 89
imp 121 5208
spec 175 5 1307
spec 7797 263 7798
= 128 505
imp 7800 89
all 7801
imp 7802 89
= 25 127
imp 7804 89
all 7805
imp 7806 89
= 113 446
imp 7808 89
all 7809
imp 7810 89
imp 5808 121
imp 7811 7812
= 128 17
imp 7814 89
all 7815
imp 7816 89
imp 108 710
imp 7817 7818
all 7819
spec 125 5 1307
spec 7820 112 7821
spec 7813 263 7822
mp 7807 7823 1307
+ 4876 1
= 7825 505
imp 7826 89
all 7827
imp 7828 89
= 128 4876
imp 7830 89
all 7831
imp 7832 89
* 51 446
= 5804 7834
imp 7835 89
all 7836
imp 7837 89
+ 7834 1
= 7839 5
imp 7840 89
all 7841
imp 7842 89
imp 7843 5808
imp 7838 7844
= 1030 17
imp 7846 89
all 7847
imp 7848 89
imp 108 5815
imp 7849 7850
all 7851
spec 125 112 1307
spec 7852 4472 7853
spec 7845 263 7854
= 112 4472
imp 1513 5808
spec 110 112 1307
spec 7857 4472 7858
= 1 4876
spec 56 112 1307
refl 4472
law 7862
subst 7860 4472 112 7861 7863
mp 7856 7859 7864
mp 7833 7855 7865
= 128 127
imp 7867 89
all 7868
imp 7869 89
= 7839 643
imp 7871 89
all 7872
imp 7873 89
imp 5808 7874
imp 3919 7875
= 313 638
imp 7877 89
all 7878
imp 7879 89
+ 4059 1
= 7881 952
imp 7882 89
all 7883
imp 7884 89
imp 108 7885
imp 7880 7886
all 7887
= 7881 148
imp 7889 89
all 7890
imp 7891 89
imp 108 7892
imp 571 7893
all 7894
all 7895
spec 157 51 1307
spec 7896 168 7897
spec 7888 112 7898
spec 7876 112 7899
mp 3915 7900 3928
spec 92 112 1307
mp 7870 7901 7902
mp 7829 7866 7903
mp 7803 7824 7904
mp 7796 7799 7905
mp 538 1307 7906
* 1 7789
+ 7908 127
* 7909 264
+ 7910 5
= 7791 7911
spec 7761 7909 1307
s 548
* 7914 7757
+ 446 7915
* 1 7757
+ 7917 446
* 7918 506
+ 7919 17
= 7916 7920
s 6977
* 6384 590
+ 7923 5
* 7922 7924
+ 590 7925
* 1 7924
+ 7927 590
* 7928 6385
+ 7929 5
= 7926 7930
all 7931
s 7000
* 6419 17
+ 7934 5
* 7933 7935
+ 17 7936
* 1 7935
+ 7938 17
* 7939 6420
+ 7940 5
= 7937 7941
all 7942
all 7943
spec 533 263 1307
spec 7944 127 7945
spec 7932 5 7946
spec 7921 1 7947
mp 7912 7913 7948
intro 7949
mp 7763 7907 7950
intro 7951
mp 7766 1307 7952
= 7055 7771
imp 7954 89
all 7955
imp 7956 89
* 5541 1
= 7958 5
imp 7959 89
all 7960
imp 7961 89
+ 765 5
= 7963 5578
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 5577 7968
imp 7969 89
imp 7962 7970
imp 5585 7971
+ 7923 112
* 7705 7973
= 169 5587
imp 7975 89
all 7976
imp 7977 89
+ 5592 17
= 798 7979
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 7978 7984
imp 7985 89
* 5587 1
= 7987 5
imp 7988 89
all 7989
imp 7990 89
+ 798 5
= 7992 7979
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
imp 7978 7997
imp 7998 89
imp 7991 7999
imp 7986 8000
all 8001
= 169 6152
imp 8003 89
all 8004
imp 8005 89
+ 6157 17
= 1036 8007
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 8006 8012
imp 8013 89
* 6152 1
= 8015 5
imp 8016 89
all 8017
imp 8018 89
+ 1036 5
= 8020 8007
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8006 8025
imp 8026 89
imp 8019 8027
imp 8014 8028
all 8029
all 8030
= 1179 540
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 538 8036
imp 8037 89
+ 1179 5
= 8039 540
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
imp 538 8044
imp 8045 89
imp 552 8046
imp 8038 8047
all 8048
all 8049
all 8050
spec 566 590 1307
spec 8051 446 8052
spec 8031 5 8053
spec 8002 1 8054
spec 7972 7974 8055
mp 606 8056 1307
= 7055 7768
imp 8058 89
all 8059
imp 8060 89
* 848 597
s 8062
* 8063 127
s 8064
= 7958 8065
imp 8066 89
all 8067
imp 8068 89
* 8065 5
= 7958 8070
imp 8071 89
all 8072
imp 8073 89
imp 8069 8074
= 7987 17
imp 8076 89
all 8077
imp 8078 89
= 7987 69
imp 8080 89
all 8081
imp 8082 89
imp 8079 8083
all 8084
spec 346 7702 1307
spec 8085 7705 8086
spec 8075 7973 8087
= 7 590
imp 8089 89
all 8090
imp 8091 89
* 6 597
s 8093
* 8094 1
= 8095 8065
imp 8096 89
all 8097
imp 8098 89
imp 8092 8099
spec 8100 5 1307
mp 589 8101 1307
mp 8061 8088 8102
mp 7957 8057 8103
intro 8104
intro 8105
gen 8106
gen 8107
mp 7783 7953 8108
intro 8109
mp 7786 7792 8110
intro 8111
mp 7754 1307 8112
intro 8113
gen 8114
mp 7713 7736 8115
intro 8116
dne 8117
intro 8118
intro 8119
intro 8120
gen 8121
gen 8122
gen 8123
gen 8124
mp 630 7696 8125
intro 8126
mp 538 1307 1307
intro 8128
intro 8129
mp 546 1307 8130
intro 8131
dne 8132
mp 538 1307 8133
mp 544 1307 1307
intro 8135
intro 8136
mp 546 1307 8137
intro 8138
dne 8139
+ 590 17
= 8141 7737
imp 8142 89
all 8143
imp 8144 89
= 6977 17
imp 8146 89
all 8147
+ 6425 127
= 2881 8149
imp 8150 89
all 8151
imp 8152 89
* 8 6385
+ 8154 112
= 8141 8155
spec 8151 8 1307
* 18 6420
+ 8158 127
= 6078 8159
* 5 6385
+ 8161 112
subst 3106 590 8162 1307 3215
* 17 6420
+ 8164 127
+ 8165 1
= 8166 8159
* 6420 5
= 1 8168
refl 6977
law 8170
subst 8169 6977 17 1307 8171
subst 3794 17 6977 8172 3802
+ 8165 8168
= 8174 1
* 127 446
* 1 8176
* 5 8176
+ 1539 112
+ 8178 8179
+ 5 8180
+ 3217 8181
+ 8177 8182
+ 1 8183
= 1 8159
= 8159 1
+ 8178 1539
+ 5 8187
+ 3217 8188
+ 8177 8189
+ 1 8190
+ 8191 112
* 446 590
* 5 8193
* 17 8193
+ 8195 1541
+ 17 8196
+ 2767 8197
+ 8194 8198
+ 5 8199
+ 8200 127
= 8201 1
+ 8190 112
+ 1 8203
+ 8199 127
+ 5 8205
= 8206 8
= 8205 1
+ 8189 112
+ 8177 8209
+ 8198 127
+ 8194 8211
+ 8194 1
= 8212 8213
= 8211 1
+ 8188 112
+ 3217 8216
+ 8197 127
+ 2767 8218
+ 2767 1
= 8219 8220
= 8218 1
+ 8187 112
+ 5 8223
+ 8196 127
+ 17 8225
= 8226 25
+ 8196 1
+ 1541 1
+ 8195 8229
= 8228 8230
* 590 597
* 112 8232
+ 8233 5
+ 8234 1
+ 8233 8
= 8235 8236
all 8237
spec 23 8178 1307
spec 8238 1539 8239
spec 8231 112 8240
refl 8224
law 8242
subst 8227 8223 8180 8241 8243
+ 8197 1
+ 17 8228
= 8245 8246
+ 112 8
= 159 8248
all 8249
spec 23 5 1307
spec 8250 8187 8251
spec 8247 112 8252
subst 8222 8224 8181 8244 8253
refl 8217
law 8255
subst 8221 8216 8181 8254 8256
+ 8198 1
+ 2767 8245
= 8258 8259
+ 2769 5
+ 8261 1
+ 2769 8
= 8262 8263
all 8264
spec 23 3217 1307
spec 8265 8188 8266
spec 8260 112 8267
subst 8215 8217 8182 8257 8268
refl 8210
law 8270
subst 8214 8209 8182 8269 8271
+ 8199 1
+ 8194 8258
= 8273 8274
* 17 8232
+ 8276 5
+ 8277 1
+ 8276 8
= 8278 8279
all 8280
spec 23 8177 1307
spec 8281 8189 8282
spec 8275 112 8283
subst 8208 8210 8183 8272 8284
refl 8204
law 8286
subst 8207 8203 8183 8285 8287
+ 8200 1
+ 5 8273
= 8289 8290
spec 23 1 1307
spec 22 8190 8292
spec 8291 112 8293
subst 8202 8204 8184 8288 8294
= 8159 3424
= 8158 1
+ 8176 446
+ 51 8298
* 13 8299
+ 5 17
+ 8193 590
+ 51 8302
* 8301 8303
= 8304 1
+ 8177 3217
+ 1 8306
+ 8307 8188
+ 8194 2767
+ 5 8309
+ 8310 8197
= 8311 1
+ 8306 8188
+ 1 8313
+ 8309 8197
+ 5 8315
= 8316 8
+ 8309 1
+ 8194 8220
= 8318 8319
spec 8281 3217 8282
spec 8320 8188 8321
refl 8314
law 8323
subst 8317 8313 8190 8322 8324
+ 8310 1
+ 5 8318
= 8326 8327
spec 22 8306 8292
spec 8328 8188 8329
subst 8312 8314 8191 8325 8330
* 1 8299
* 5 8299
+ 8332 8333
* 5 8303
* 17 8303
+ 8335 8336
= 8337 1
+ 8307 8333
+ 8310 8336
= 8340 8326
= 8336 1
* 5 51
* 5 8298
+ 8343 8344
* 17 51
* 17 8302
+ 8346 8347
= 8348 1
+ 5 8344
+ 17 8347
= 8351 25
+ 8193 1
* 17 8353
+ 8195 70
= 8354 8355
* 112 8
+ 148 335
= 8357 8358
all 8359
spec 74 5 1307
spec 8360 8176 8361
spec 8356 446 8362
refl 8350
law 8364
subst 8352 8344 8187 8363 8365
+ 1 8347
= 8348 8367
spec 53 5 1307
refl 8345
law 8370
subst 8368 8343 5 8369 8371
subst 8349 8350 8188 8366 8372
* 17 313
+ 8346 70
= 8374 8375
spec 8360 51 8361
spec 8376 8298 8377
subst 8342 8345 8188 8373 8378
refl 8339
law 8380
subst 8341 8333 8188 8379 8381
+ 1 8336
= 8337 8383
= 8335 1
* 1 8298
+ 52 8386
* 5 8302
+ 8343 8388
= 8389 1
+ 1 8386
+ 5 8388
= 8392 8
* 5 8353
+ 8194 59
= 8394 8395
spec 74 1 1307
spec 73 8176 8397
spec 8396 446 8398
refl 8391
law 8400
subst 8393 8386 8306 8399 8401
+ 1 8388
= 8389 8403
spec 53 1 1307
refl 8387
law 8406
subst 8404 52 1 8405 8407
subst 8390 8391 8307 8402 8408
* 5 313
+ 8343 59
= 8410 8411
spec 73 51 8397
spec 8412 8298 8413
subst 8385 8387 8307 8409 8414
refl 8334
law 8416
subst 8384 8332 8307 8415 8417
subst 8338 8339 8308 8382 8418
* 8301 1
+ 59 70
= 8420 8421
spec 80 1 1307
spec 79 5 8423
spec 8422 8299 8424
subst 8305 8334 8308 8419 8425
subst 8305 8308 8191 8331 8426
* 13 6385
* 8301 6420
= 8429 8420
= 6420 1
+ 8298 51
+ 8302 51
= 8433 1
+ 51 446
+ 8176 8435
+ 8193 313
+ 51 8353
= 8437 8438
+ 8232 8
+ 8232 1
+ 5 8441
= 8440 8442
all 8443
spec 34 8176 1307
spec 8444 51 8445
spec 8439 446 8446
+ 446 51
+ 8176 8448
+ 590 51
+ 8193 8450
= 8451 8353
+ 1 590
= 1030 8453
spec 15 446 1307
spec 8454 51 8455
refl 8449
law 8457
subst 8452 8448 8435 8456 8458
+ 8302 1
+ 8193 1030
= 8460 8461
+ 8232 5
+ 8463 1
= 8464 8440
all 8465
spec 23 8176 1307
spec 8466 446 8467
spec 8462 51 8468
subst 8434 8449 8436 8459 8469
subst 8434 8436 8299 8447 8470
s 8298
= 1 8433
+ 8298 0
s 8474
+ 8302 0
s 8476
= 8477 193
add0 8298
law 8479
refl 8475
law 8481
subst 8478 8474 8298 8480 8482
addS 8298 0
law 8484
subst 8434 8475 8472 8483 8485
refl 8432
law 8487
subst 8473 8432 8472 8486 8488
= 6420 193
= 6419 1
+ 51 127
* 8492 446
* 8435 590
= 8494 1
+ 446 8176
spec 8454 8176 8455
+ 7834 8176
* 51 590
+ 8499 8193
+ 1 8193
= 8500 8501
spec 56 446 1307
refl 8498
law 8504
subst 8502 7834 446 8503 8505
* 8435 1
* 446 1
+ 55 8508
= 8507 8509
+ 51 5
* 8511 1
+ 55 59
= 8512 8513
all 8514
spec 80 51 1307
spec 8515 127 8516
spec 8510 446 8517
subst 8495 8498 8496 8506 8518
subst 8495 8496 8298 8497 8519
= 6419 1532
= 638 1
+ 127 51
= 5804 3429
spec 15 127 1307
spec 8524 51 8525
= 1 8448
= 8448 1
+ 127 0
s 8529
+ 446 0
s 8531
= 8532 193
add0 127
law 8534
refl 8530
law 8536
subst 8533 8529 127 8535 8537
addS 127 0
law 8539
subst 8528 8530 636 8538 8540
refl 8523
law 8542
subst 8527 8523 636 8541 8543
subst 8522 8523 8492 8526 8544
refl 6384
law 8546
subst 8521 636 8492 8545 8547
subst 8491 8493 8298 8520 8548
refl 6385
law 8550
subst 8490 6384 8298 8549 8551
subst 8431 8472 8432 8489 8552
subst 8431 8432 8299 8471 8553
refl 8428
law 8555
subst 8430 6385 8299 8554 8556
= 8158 6425
spec 7678 1 7679
refl 8154
law 8560
subst 8558 8 13 8559 8561
subst 8297 8428 8300 8557 8562
subst 8297 8300 8191 8427 8563
refl 8155
law 8565
subst 8296 8154 8191 8564 8566
subst 8186 8192 8184 8295 8567
subst 8185 8155 8184 8568 8566
+ 8181 8307
+ 1541 127
+ 8195 8571
+ 17 8572
+ 8573 8310
= 8574 1
+ 3217 8180
+ 8177 8576
+ 1 8577
+ 5 8578
+ 2767 8572
+ 8194 8580
+ 5 8581
+ 17 8582
= 8583 1
+ 5 8577
+ 1 8585
+ 17 8581
+ 5 8587
= 8588 8
= 8587 1
+ 5 8576
+ 8177 8591
+ 17 8580
+ 8194 8593
= 8594 8213
+ 17 8220
+ 2767 25
= 8596 8597
+ 5 113
= 8248 8599
all 8600
spec 34 5 1307
spec 8601 3217 8602
spec 8598 8180 8603
refl 8592
law 8605
subst 8595 8591 8182 8604 8606
+ 17 8213
+ 8194 25
= 8608 8609
spec 8601 8177 8602
spec 8610 8576 8611
subst 8590 8592 8183 8607 8612
refl 8586
law 8614
subst 8589 8585 8183 8613 8615
spec 8601 1 8602
spec 32 8577 8617
subst 8584 8586 8184 8616 8618
+ 8180 8307
+ 5 8620
+ 8572 8310
+ 17 8622
= 8623 25
= 8622 1
+ 3217 8179
+ 8177 8626
+ 1 8627
+ 8178 8628
+ 2767 8571
+ 8194 8630
+ 5 8631
+ 8195 8632
= 8633 1
+ 8178 8627
+ 1 8635
+ 8195 8631
+ 5 8637
= 8638 8
= 8637 1
+ 8178 8626
+ 8177 8641
+ 8195 8630
+ 8194 8643
= 8644 8213
+ 8195 8220
+ 8195 1
+ 2767 8647
= 8646 8648
+ 8233 1
+ 5 8650
= 8236 8651
all 8652
spec 34 8178 1307
spec 8653 3217 8654
spec 8649 8179 8655
refl 8642
law 8657
subst 8645 8641 8576 8656 8658
+ 8195 8213
+ 8194 8647
= 8660 8661
spec 8653 8177 8654
spec 8662 8626 8663
subst 8640 8642 8577 8659 8664
refl 8636
law 8666
subst 8639 8635 8577 8665 8667
+ 8195 8
+ 5 8647
= 8669 8670
spec 8653 1 8654
spec 8671 8627 8672
subst 8634 8636 8578 8668 8673
+ 8179 8307
+ 8178 8675
+ 8571 8310
+ 8195 8677
= 8678 8647
= 8677 1
+ 3217 112
+ 8177 8681
+ 1 8682
+ 1539 8683
+ 2767 127
+ 8194 8685
+ 5 8686
+ 1541 8687
= 8688 1
+ 1539 8682
+ 1 8690
+ 1541 8686
+ 5 8692
= 8693 8
= 8692 1
+ 1539 8681
+ 8177 8696
+ 1541 8685
+ 8194 8698
= 8699 8213
+ 1541 8220
+ 2767 8229
= 8701 8702
* 112 597
+ 8704 8
+ 8704 1
+ 5 8706
= 8705 8707
all 8708
spec 34 1539 1307
spec 8709 3217 8710
spec 8703 112 8711
refl 8697
law 8713
subst 8700 8696 8626 8712 8714
+ 1541 8213
+ 8194 8229
= 8716 8717
spec 8709 8177 8710
spec 8718 8681 8719
subst 8695 8697 8627 8715 8720
refl 8691
law 8722
subst 8694 8690 8627 8721 8723
+ 1541 8
+ 5 8229
= 8725 8726
spec 8709 1 8710
spec 8727 8682 8728
subst 8689 8691 8628 8724 8729
+ 112 8307
+ 1539 8731
+ 127 8310
+ 1541 8733
= 8734 8229
= 8733 1
+ 112 8306
+ 1 8737
+ 127 8309
+ 5 8739
= 8740 8
= 8739 1
+ 112 3217
+ 8177 8743
+ 127 2767
+ 8194 8745
= 8746 8213
= 128 3424
spec 15 112 1307
spec 8748 3217 8749
refl 8744
law 8751
subst 8747 8743 8681 8750 8752
+ 127 8213
+ 8194 128
= 8754 8755
+ 446 8
+ 5 5804
= 8757 8758
all 8759
spec 34 112 1307
spec 8760 8177 8761
spec 8756 3217 8762
subst 8742 8744 8682 8753 8763
refl 8738
law 8765
subst 8741 8737 8682 8764 8766
+ 127 8
+ 5 128
= 8768 8769
spec 8760 1 8761
spec 8770 8306 8771
subst 8736 8738 8683 8767 8772
refl 8732
law 8774
subst 8735 8731 8683 8773 8775
+ 8571 1
+ 1541 128
= 8777 8778
+ 8704 5
+ 8780 1
= 8781 8705
all 8782
spec 23 1539 1307
spec 8783 112 8784
spec 8779 8307 8785
subst 8680 8732 8684 8776 8786
subst 8680 8684 8628 8730 8787
refl 8676
law 8789
subst 8679 8675 8628 8788 8790
+ 8572 1
+ 8195 8777
= 8792 8793
spec 8238 8179 8239
spec 8794 8307 8795
subst 8625 8676 8629 8791 8796
subst 8625 8629 8578 8674 8797
refl 8621
law 8799
subst 8624 8620 8578 8798 8800
+ 8573 1
+ 17 8792
= 8802 8803
spec 8250 8180 8251
spec 8804 8307 8805
subst 8575 8621 8579 8801 8806
subst 8575 8579 8184 8619 8807
+ 8181 6977
+ 8573 8168
= 8810 8802
= 8168 1
* 8299 1
* 8303 5
= 8814 1
* 8298 1
+ 55 8816
* 8302 5
+ 244 8818
= 8819 1
+ 1 8816
+ 5 8818
= 8822 8
= 8818 1
* 8176 1
+ 8825 8508
* 8193 5
+ 8827 2775
= 8828 1
+ 8177 8508
+ 8194 2775
= 8831 8213
spec 1533 1 1534
refl 8830
law 8834
subst 8832 8508 3217 8833 8835
+ 1 2775
= 8828 8837
= 8827 1
* 127 3217
* 446 2767
= 8841 1
* 1 127
* 8843 446
* 1539 1
* 5 8508
= 8845 8846
spec 86 1 1307
spec 85 127 8848
spec 8847 446 8849
* 127 1
* 8851 446
* 1552 590
= 8853 1532
= 8508 3217
spec 66 127 1307
spec 8855 1 8856
refl 8852
law 8858
subst 8854 8851 8843 8857 8859
= 1 8853
* 1552 1
* 446 59
= 8862 8863
* 2775 1
* 590 59
= 8865 8866
all 8867
spec 86 127 1307
spec 8868 1 8869
spec 8864 446 8870
subst 8861 8852 8840 8871 8859
subst 8842 8852 8844 8860 8872
subst 8842 8844 8177 8850 8873
* 127 8508
* 446 2775
= 8876 8508
refl 8875
law 8878
subst 8877 8508 3217 8833 8879
* 8193 1
* 446 1505
= 8881 8882
spec 8868 446 8869
spec 8883 1 8884
subst 8839 8875 8840 8880 8885
subst 8839 8840 8177 8874 8886
refl 8826
law 8888
subst 8838 8825 8177 8887 8889
subst 8829 8830 8306 8836 8890
* 8302 1
+ 8881 1505
= 8892 8893
* 8463 1
* 8232 1
+ 8896 59
= 8895 8897
all 8898
spec 80 8176 1307
spec 8899 446 8900
spec 8894 1 8901
subst 8824 8826 8306 8891 8902
refl 8821
law 8904
subst 8823 8816 8306 8903 8905
+ 1 8818
= 8819 8907
spec 56 1 1307
refl 8817
law 8910
subst 8908 55 1 8909 8911
subst 8820 8821 8307 8906 8912
* 8303 1
+ 55 8892
= 8914 8915
spec 8515 8298 8516
spec 8916 1 8917
subst 8815 8817 8307 8913 8918
= 8168 64
subst 8920 6385 8299 8554 8171
subst 8812 8813 8307 8919 8921
refl 8809
law 8923
subst 8811 6977 8307 8922 8924
+ 1 8168
= 8174 8926
= 8165 1
= 8165 3424
= 8164 1
= 8164 70
refl 8161
law 8932
subst 8931 6385 8299 8554 8933
subst 8930 8333 8188 8379 8934
refl 8162
law 8936
subst 8929 8161 8188 8935 8937
subst 8928 8216 8181 8254 8938
+ 8162 6977
refl 8940
law 8941
subst 8927 8162 8181 8939 8942
subst 8175 8809 8570 8925 8943
subst 8175 8570 8184 8808 8944
subst 8175 8184 8155 8569 8945
subst 8167 6977 17 8173 8946
subst 8160 8162 590 8163 8947
mp 8156 8157 8948
intro 8949
mp 8153 1307 8950
intro 8951
gen 8952
mp 8148 1307 8953
intro 8954
dne 8955
mp 8145 1307 8956
intro 8957
gen 8958
mp 543 8140 8959
intro 8960
dne 8961
mp 557 8134 8962
intro 8963
intro 8964
intro 8965
gen 8966
gen 8967
gen 8968
gen 8969
gen 8970
mp 567 8127 8971
intro 8972
+ 3097 17
* 741 8974
+ 112 8975
= 8976 1
* 5 112
* 1 8978
* 1 1524
* 112 112
* 17 8981
* 1 8982
+ 17 1524
+ 5 8984
+ 8983 8985
+ 8980 8986
+ 8979 8987
+ 64 8988
* 5 8974
+ 8990 112
* 8991 636
+ 8992 17
= 1 8993
= 8993 1
+ 8983 8984
+ 8980 8996
+ 8979 8997
+ 64 8998
+ 8999 5
* 17 127
* 5 9001
* 112 127
* 5 9003
* 127 127
* 112 9005
* 5 9006
+ 112 9003
+ 9007 9008
+ 9004 9009
+ 9002 9010
+ 1522 9011
+ 9012 17
= 9013 1
+ 8998 5
+ 64 9015
+ 9011 17
+ 1522 9017
+ 1522 1
= 9018 9019
= 9017 1
+ 8997 5
+ 8979 9022
+ 9010 17
+ 9002 9024
+ 9002 1
= 9025 9026
= 9024 1
+ 8996 5
+ 8980 9029
+ 9009 17
+ 9004 9031
+ 9004 1
= 9032 9033
= 9031 1
+ 8984 5
+ 8983 9036
+ 9008 17
+ 9007 9038
+ 9007 1
= 9039 9040
= 9038 1
+ 5 1524
+ 17 9043
+ 112 25
+ 17 113
= 9045 9046
all 8770
spec 34 17 1307
spec 9048 5 9049
spec 9047 1524 9050
+ 1524 5
+ 17 9052
+ 9003 17
+ 112 9054
= 9055 113
+ 9003 1
+ 1 9003
= 9057 9058
spec 15 1524 1307
spec 9059 5 9060
refl 9053
law 9062
subst 9056 9052 9043 9061 9063
+ 9008 1
+ 112 9057
= 9065 9066
+ 5883 1
= 9068 8768
all 9069
spec 23 17 1307
spec 9070 1524 9071
spec 9067 5 9072
subst 9042 9053 9044 9064 9073
subst 9042 9044 8985 9051 9074
refl 9037
law 9076
subst 9041 9036 8985 9075 9077
+ 9009 1
+ 9007 9065
= 9079 9080
* 446 446
* 127 9082
* 17 9083
+ 9084 5
+ 9085 1
+ 9084 8
= 9086 9087
all 9088
spec 23 8983 1307
spec 9089 8984 9090
spec 9081 5 9091
subst 9035 9037 8986 9078 9092
refl 9030
law 9094
subst 9034 9029 8986 9093 9095
+ 9010 1
+ 9004 9079
= 9097 9098
* 17 8176
+ 9100 5
+ 9101 1
+ 9100 8
= 9102 9103
all 9104
spec 23 8980 1307
spec 9105 8996 9106
spec 9099 5 9107
subst 9028 9030 8987 9096 9108
refl 9023
law 9110
subst 9027 9022 8987 9109 9111
+ 9011 1
+ 9002 9097
= 9113 9114
* 112 446
* 17 9116
+ 9117 5
+ 9118 1
+ 9117 8
= 9119 9120
all 9121
spec 23 8979 1307
spec 9122 8997 9123
spec 9115 5 9124
subst 9021 9023 8988 9112 9125
refl 9016
law 9127
subst 9020 9015 8988 9126 9128
+ 9012 1
+ 1522 9113
= 9130 9131
+ 9052 1
+ 1524 8
= 9133 9134
all 9135
spec 23 64 1307
spec 9136 8998 9137
spec 9132 5 9138
subst 9014 9016 8989 9129 9139
= 8993 42
= 8992 1
+ 8980 17
+ 64 9143
+ 51 112
* 9144 9145
+ 9004 112
+ 1522 9147
* 9148 8492
= 9149 1
+ 64 8979
+ 9151 8997
+ 1522 9002
+ 9153 1
+ 1522 9026
= 9154 9155
spec 9136 8979 9137
spec 9156 8997 9157
* 64 9145
* 9143 9145
+ 9159 9160
* 1522 8492
* 9147 8492
+ 9162 9163
= 9164 1
+ 9151 9160
+ 9153 9163
= 9167 9154
= 9163 1
+ 8980 8983
+ 9170 8984
+ 9004 9007
+ 9172 1
+ 9004 9040
= 9173 9174
spec 9105 8983 9106
spec 9175 8984 9176
* 8980 9145
* 17 9145
+ 9178 9179
* 9004 8492
* 112 8492
+ 9181 9182
= 9183 1
+ 9170 9179
+ 9172 9182
= 9186 9173
= 9182 1
+ 8346 1524
* 112 51
+ 9190 9003
= 9191 9058
spec 53 17 1307
refl 9189
law 9194
subst 9192 8346 17 9193 9195
* 112 313
+ 9190 335
= 9197 9198
* 127 8
* 127 5
+ 9201 8851
= 9200 9202
all 9203
spec 74 17 1307
spec 9204 51 9205
spec 9199 112 9206
subst 9188 9189 8984 9196 9207
refl 9185
law 9209
subst 9187 9179 8984 9208 9210
+ 1 9182
= 9183 9212
= 9181 1
* 8980 51
* 8980 112
+ 9215 9216
* 9004 51
* 9004 127
+ 9218 9219
= 9220 1
+ 8980 9216
+ 9004 9219
= 9223 9033
= 9219 1
* 1524 112
* 1 9226
* 9003 127
* 5 9228
= 9229 59
* 9003 1
* 112 8851
= 9231 9232
* 9201 1
* 127 59
= 9234 9235
all 9236
spec 86 17 1307
spec 9237 112 9238
spec 9233 112 9239
refl 9227
law 9241
subst 9230 9226 8982 9240 9242
* 9004 1
* 5 9231
= 9244 9245
spec 85 1524 8848
spec 9246 112 9247
subst 9225 9227 8983 9243 9248
refl 9222
law 9250
subst 9224 9216 8983 9249 9251
+ 1 9219
= 9220 9253
spec 53 8980 1307
refl 9217
law 9256
subst 9254 9215 8980 9255 9257
subst 9221 9222 9170 9252 9258
* 9004 313
+ 9218 9244
= 9260 9261
* 9100 8
* 9100 5
* 9100 1
+ 9264 9265
= 9263 9266
all 9267
spec 74 8980 1307
spec 9268 51 9269
spec 9262 112 9270
subst 9214 9217 9170 9259 9271
refl 9180
law 9273
subst 9213 9178 9170 9272 9274
subst 9184 9185 9171 9211 9275
* 9147 1
+ 9244 335
= 9277 9278
* 9101 1
+ 9265 59
= 9280 9281
all 9282
spec 80 8980 1307
spec 9283 17 9284
spec 9279 9145 9285
subst 9169 9180 9171 9276 9286
subst 9169 9171 8997 9177 9287
refl 9166
law 9289
subst 9168 9160 8997 9288 9290
+ 1 9163
= 9164 9292
= 9162 1
* 64 51
* 64 112
+ 9295 9296
* 1522 51
* 1522 127
+ 9298 9299
= 9300 1
+ 64 9296
+ 1522 9299
= 9303 9019
* 1522 1
* 5 70
= 9305 9306
spec 85 5 8848
spec 9307 112 9308
refl 9302
law 9310
subst 9304 9296 8979 9309 9311
+ 1 9299
= 9300 9313
spec 53 64 1307
refl 9297
law 9316
subst 9314 9295 64 9315 9317
subst 9301 9302 9151 9312 9318
* 1522 313
+ 9298 9305
= 9320 9321
* 1524 8
* 1524 5
+ 9324 1588
= 9323 9325
all 9326
spec 74 64 1307
spec 9327 51 9328
spec 9322 112 9329
subst 9294 9297 9151 9319 9330
refl 9161
law 9332
subst 9293 9159 9151 9331 9333
subst 9165 9166 9152 9291 9334
* 9148 1
+ 9305 9277
= 9336 9337
* 9052 1
+ 1588 59
= 9339 9340
all 9341
spec 80 64 1307
spec 9342 9143 9343
spec 9338 9145 9344
subst 9150 9161 9152 9335 9345
subst 9150 9152 8999 9158 9346
* 9144 380
* 9148 636
= 9349 9336
= 636 1
+ 112 51
spec 8748 51 8749
= 1 8523
= 8523 1
+ 112 0
s 9356
= 8530 193
add0 112
law 9359
refl 9357
law 9361
subst 9358 9356 112 9360 9362
addS 112 0
law 9364
subst 9355 9357 380 9363 9365
refl 9352
law 9367
subst 9354 9352 380 9366 9368
subst 9351 9352 9145 9353 9369
refl 9348
law 9371
subst 9350 380 9145 9370 9372
* 1 636
= 8992 9374
= 8991 1
+ 64 8980
+ 9377 17
+ 1522 9004
+ 9379 1
+ 1522 9033
= 9380 9381
spec 9136 8980 9137
spec 9382 17 9383
= 8991 6078
= 8990 1
* 1 9043
* 5 25
+ 1522 59
= 9388 9389
spec 73 5 8397
spec 9390 1524 9391
= 8990 59
= 8974 1
= 8974 42
= 8851 8843
spec 66 112 1307
spec 9396 17 9397
refl 523
law 9399
subst 9395 430 1524 9398 9400
subst 9394 9052 9043 9061 9401
refl 526
law 9403
subst 9393 523 9043 9402 9404
subst 9386 9387 9377 9392 9405
refl 527
law 9407
subst 9385 526 9377 9406 9408
subst 9376 9378 9144 9384 9409
refl 528
law 9411
subst 9375 527 9144 9410 9412
subst 9142 9348 9146 9373 9413
subst 9142 9146 8999 9347 9414
refl 529
law 9416
subst 9141 528 8999 9415 9417
subst 8995 9000 8989 9140 9418
subst 8994 529 8989 9419 9417
+ 8983 9043
+ 8980 9421
+ 8979 9422
+ 64 9423
+ 17 9424
+ 17 9003
+ 9007 9426
+ 9004 9427
+ 9002 9428
+ 1522 9429
+ 112 9430
= 9431 1
+ 17 9423
+ 64 9433
+ 112 9429
+ 1522 9435
= 9436 9019
= 9435 1
+ 17 9422
+ 8979 9439
+ 112 9428
+ 9002 9441
= 9442 9026
= 9441 1
+ 17 9421
+ 8980 9445
+ 112 9427
+ 9004 9447
= 9448 9033
= 9447 1
+ 8983 9044
+ 112 9426
+ 9007 9452
= 9453 9040
refl 9451
law 9455
subst 9454 9044 8985 9051 9456
+ 112 9040
+ 9007 113
= 9458 9459
spec 9048 8983 9049
spec 9460 9043 9461
subst 9450 9451 8986 9457 9462
refl 9446
law 9464
subst 9449 9445 8986 9463 9465
+ 112 9033
+ 9004 113
= 9467 9468
spec 9048 8980 9049
spec 9469 9421 9470
subst 9444 9446 8987 9466 9471
refl 9440
law 9473
subst 9443 9439 8987 9472 9474
+ 112 9026
+ 9002 113
= 9476 9477
spec 9048 8979 9049
spec 9478 9422 9479
subst 9438 9440 8988 9475 9480
refl 9434
law 9482
subst 9437 9433 8988 9481 9483
+ 112 9019
+ 1522 113
= 9485 9486
spec 9048 64 9049
spec 9487 9423 9488
subst 9432 9434 8989 9484 9489
= 8976 113
= 8975 1
+ 1 1556
+ 51 9493
* 9494 9043
* 5 127
+ 5 9496
+ 51 9497
* 9498 9426
= 9499 1
+ 8979 9170
+ 64 9501
+ 9043 9502
+ 9002 9172
+ 1522 9504
+ 9426 9505
= 9506 1
+ 8983 1524
+ 8980 9508
+ 8979 9509
+ 64 9510
+ 5 9511
+ 9007 9003
+ 9004 9513
+ 9002 9514
+ 1522 9515
+ 17 9516
= 9517 1
+ 5 9510
+ 64 9519
+ 17 9515
+ 1522 9521
= 9522 9019
= 9521 1
+ 5 9509
+ 8979 9525
+ 17 9514
+ 9002 9527
= 9528 9026
= 9527 1
+ 5 9508
+ 8980 9531
+ 17 9513
+ 9004 9533
= 9534 9033
+ 17 9040
+ 9007 25
= 9536 9537
spec 8601 8983 8602
spec 9538 1524 9539
refl 9532
law 9541
subst 9535 9531 9421 9540 9542
+ 17 9033
+ 9004 25
= 9544 9545
spec 8601 8980 8602
spec 9546 9508 9547
subst 9530 9532 9422 9543 9548
refl 9526
law 9550
subst 9529 9525 9422 9549 9551
+ 17 9026
+ 9002 25
= 9553 9554
spec 8601 8979 8602
spec 9555 9509 9556
subst 9524 9526 9423 9552 9557
refl 9520
law 9559
subst 9523 9519 9423 9558 9560
+ 17 9019
+ 1522 25
= 9562 9563
spec 8601 64 8602
spec 9564 9510 9565
subst 9518 9520 9424 9561 9566
+ 1524 9502
+ 5 9568
+ 9003 9505
+ 17 9570
= 9571 25
= 9570 1
+ 1524 9501
+ 64 9574
+ 9003 9504
+ 1522 9576
= 9577 9019
= 9576 1
+ 1524 9170
+ 8979 9580
+ 9003 9172
+ 9002 9582
= 9583 9026
= 9582 1
+ 1524 8983
+ 8980 9586
+ 9003 9007
+ 9004 9588
= 9589 9033
spec 9059 8983 9060
refl 9587
law 9592
subst 9590 9586 9508 9591 9593
+ 9003 9033
+ 9004 9057
= 9595 9596
+ 8176 8
+ 8176 1
+ 5 9599
= 9598 9600
all 9601
spec 34 1524 1307
spec 9602 8980 9603
spec 9597 8983 9604
subst 9585 9587 9509 9594 9605
refl 9581
law 9607
subst 9584 9580 9509 9606 9608
+ 9003 9026
+ 9002 9057
= 9610 9611
spec 9602 8979 9603
spec 9612 9170 9613
subst 9579 9581 9510 9609 9614
refl 9575
law 9616
subst 9578 9574 9510 9615 9617
+ 9003 9019
+ 1522 9057
= 9619 9620
spec 9602 64 9603
spec 9621 9501 9622
subst 9573 9575 9511 9618 9623
refl 9569
law 9625
subst 9572 9568 9511 9624 9626
+ 9426 1
+ 17 9057
= 9628 9629
spec 8250 1524 8251
spec 9630 9502 9631
subst 9507 9569 9512 9627 9632
subst 9507 9512 9424 9567 9633
* 51 9043
* 9493 9043
+ 9635 9636
* 51 9426
* 9497 9426
+ 9638 9639
= 9640 1
+ 9043 9636
+ 9426 9639
= 9643 9628
= 9639 1
+ 8979 8983
+ 9377 9646
+ 9002 9007
+ 9379 9648
= 9649 1
+ 8980 9646
+ 64 9651
+ 9004 9648
+ 1522 9653
= 9654 9019
+ 9004 9026
+ 9002 9033
= 9656 9657
+ 9100 1
+ 5 9659
= 9103 9660
all 9661
spec 34 8980 1307
spec 9662 8979 9663
spec 9658 8983 9664
refl 9652
law 9666
subst 9655 9651 9501 9665 9667
spec 9382 9646 9383
subst 9650 9652 9502 9668 9669
* 1556 9043
+ 9387 9671
* 5 9426
* 9496 9426
+ 9673 9674
= 9675 1
+ 9377 9671
+ 9379 9674
= 9678 9380
= 9674 1
* 1556 5
* 1556 1524
+ 9681 9682
* 9496 17
* 9496 9003
+ 9684 9685
= 9686 1
+ 8979 9682
+ 9002 9685
= 9689 9026
= 9685 1
* 112 1524
* 1 9692
* 127 9003
* 5 9694
= 9695 59
= 9694 1
* 430 112
* 3097 127
= 9699 8843
refl 9698
law 9701
subst 9700 430 1524 9398 9702
= 1 9699
* 3097 1
* 127 335
= 9705 9706
all 8864
spec 86 112 1307
spec 9708 17 9709
spec 9707 112 9710
subst 9704 9698 9692 9711 9702
subst 9697 9698 9226 9703 9712
subst 9697 9226 8982 9240 9713
refl 9693
law 9715
subst 9696 9692 8982 9714 9716
* 9496 1
* 5 8851
= 9718 9719
spec 85 112 8848
spec 9720 1524 9721
subst 9691 9693 8983 9717 9722
refl 9688
law 9724
subst 9690 9682 8983 9723 9725
+ 1 9685
= 9686 9727
= 9684 1
* 1 148
* 5 146
= 9731 59
spec 9396 5 9397
refl 9730
law 9734
subst 9732 148 8978 9733 9735
spec 9720 5 9721
subst 9729 9730 8979 9736 9737
refl 9683
law 9739
subst 9728 9681 8979 9738 9740
subst 9687 9688 9646 9726 9741
* 9496 25
+ 9684 9718
= 9743 9744
* 1517 8
* 1517 5
* 1517 1
+ 9747 9748
= 9746 9749
all 9750
spec 74 1556 1307
spec 9751 5 9752
spec 9745 1524 9753
subst 9680 9683 9646 9742 9754
refl 9677
law 9756
subst 9679 9671 9646 9755 9757
+ 1 9674
= 9675 9759
refl 9672
law 9761
subst 9760 9387 9377 9392 9762
subst 9676 9677 9647 9758 9763
* 9497 1
+ 59 9718
= 9765 9766
spec 79 1556 8423
spec 9767 9043 9768
subst 9645 9672 9647 9764 9769
subst 9645 9647 9502 9670 9770
refl 9642
law 9772
subst 9644 9636 9502 9771 9773
+ 1 9639
= 9640 9775
= 9638 1
* 51 1524
+ 244 9778
* 51 9003
+ 4059 9780
= 9781 1
+ 5 9778
+ 17 9780
= 9784 25
spec 56 1524 1307
refl 9783
law 9787
subst 9785 9778 1524 9786 9788
+ 1 9780
= 9781 9790
spec 56 5 1307
refl 9779
law 9793
subst 9791 244 5 9792 9794
subst 9782 9783 9043 9789 9795
* 51 25
+ 4059 55
= 9797 9798
* 51 8
+ 244 55
= 9800 9801
all 9802
spec 74 51 1307
spec 9803 5 9804
spec 9799 1524 9805
subst 9777 9779 9043 9796 9806
refl 9637
law 9808
subst 9776 9635 9043 9807 9809
subst 9641 9642 9503 9774 9810
* 9498 1
+ 55 9765
= 9812 9813
spec 8515 9493 8516
spec 9814 9043 9815
subst 9500 9637 9503 9811 9816
subst 9500 9503 9424 9634 9817
* 9494 523
* 9498 8974
= 9820 9812
refl 9819
law 9822
subst 9821 523 9043 9402 9823
* 1 8974
= 8975 9825
= 741 1
+ 9493 51
+ 9497 51
= 9829 1
+ 51 1556
+ 1 9831
+ 5 313
+ 51 8
= 9833 9834
spec 34 1 1307
spec 33 51 9836
spec 9835 1556 9837
+ 1556 51
+ 1 9839
+ 9496 51
+ 5 9841
= 9842 8
+ 9496 1
+ 1 9496
= 9844 9845
spec 15 1556 1307
spec 9846 51 9847
refl 9840
law 9849
subst 9843 9839 9831 9848 9850
+ 9497 1
+ 5 9844
= 9852 9853
spec 22 1556 8292
spec 9854 51 9855
subst 9830 9840 9832 9851 9856
subst 9830 9832 9494 9838 9857
s 9493
= 1 9829
+ 9493 0
s 9861
+ 9497 0
s 9863
= 9864 193
add0 9493
law 9866
refl 9862
law 9868
subst 9865 9861 9493 9867 9869
addS 9493 0
law 9871
subst 9830 9862 9859 9870 9872
refl 9828
law 9874
subst 9860 9828 9859 9873 9875
= 741 193
= 643 1
* 9145 1
* 8492 5
= 9880 1
+ 55 335
+ 244 9201
= 9883 1
+ 1 335
+ 5 9201
= 9886 8
spec 9396 1 9397
refl 9885
law 9889
subst 9887 335 1556 9888 9890
+ 1 9201
= 9883 9892
refl 9882
law 9894
subst 9893 55 1 8909 9895
subst 9884 9885 9493 9891 9896
* 8492 1
+ 55 8851
= 9898 9899
spec 8515 112 8516
spec 9900 1 9901
subst 9881 9882 9493 9897 9902
= 643 64
refl 385
law 9905
subst 9904 380 9145 9370 9906
subst 9878 9879 9493 9903 9907
refl 522
law 9909
subst 9877 385 9493 9908 9910
subst 9827 9859 9828 9876 9911
subst 9827 9828 9494 9858 9912
refl 524
law 9914
subst 9826 522 9494 9913 9915
subst 9492 9819 9495 9824 9916
subst 9492 9495 9424 9818 9917
refl 525
law 9919
subst 9491 524 9424 9918 9920
subst 8977 9425 8989 9490 9921
subst 8977 8989 529 9420 9922
gen 9923
gen 9924
gen 9925
gen 9926
mp 534 8973 9927
intro 9928
imp 501 7709
all 9930
imp 9931 89
all 9932
imp 9933 89
imp 204 9934
all 9935
spec 9935 1 1307
spec 92 1 1307
mp 92 9937 9938
intro 9939
imp 384 7709
all 9941
imp 9942 89
all 9943
imp 9944 89
imp 234 9945
imp 9935 9946
all 9947
= 7 0
imp 9949 89
all 9950
imp 9951 89
imp 9952 512
all 9953
imp 9954 89
all 9955
imp 9956 89
imp 97 9957
ind 9935
* 6 112
s 9960
* 9961 1
* 264 0
s 9963
= 9962 9964
imp 9965 89
all 9966
imp 9967 89
imp 9952 9968
all 9969
spec 9955 0 1307
spec 181 1 1307
imp 97 186
imp 262 9973
imp 108 4172
imp 1267 9975
all 9976
spec 125 193 1307
spec 9977 0 9978
spec 9974 1 9979
mp 9952 9980 1307
spec 97 1 1307
mp 97 9981 9982
mp 180 9972 9983
intro 9984
dne 9985
intro 9986
gen 9987
mp 9970 9971 9988
intro 9989
intro 9990
mp 9958 9959 9991
spec 6936 5 6937
mp 102 9993 6939
mp 234 9994 1307
mp 204 1307 9995
= 7 636
imp 9997 89
all 9998
imp 9999 89
* 6420 17
s 10001
= 7719 10002
imp 10003 89
all 10004
imp 10005 89
imp 10000 10006
all 10007
imp 10008 89
all 10009
imp 10010 89
* 462 5
= 10012 7922
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
all 10017
= 113 112
imp 10019 89
all 10020
imp 10021 89
* 592 5
= 10023 7933
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 7700 10030
imp 7870 10031
imp 6418 10032
imp 6411 10033
imp 5963 6468
imp 326 10035
all 10036
* 760 5
s 7958
= 10038 10039
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 234 10046
imp 6549 10047
imp 10037 10048
imp 6464 10049
all 10050
= 313 597
imp 10052 89
all 10053
imp 10054 89
= 59 765
imp 10056 89
all 10057
imp 10058 89
imp 445 10059
imp 326 10060
all 10061
* 793 5
* 5661 1
s 10064
= 10063 10065
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 234 10072
imp 457 10073
imp 10062 10074
imp 10055 10075
all 10076
all 10077
spec 478 112 1307
spec 10078 17 10079
spec 10051 17 10080
spec 10034 5 10081
mp 441 10082 1307
mp 453 10083 1307
spec 92 17 1307
mp 10022 10084 10085
mp 815 10086 1307
= 7 638
imp 10088 89
all 10089
imp 10090 89
* 8063 17
s 10092
= 8095 10093
imp 10094 89
all 10095
imp 10096 89
imp 10091 10097
all 10098
imp 10099 89
all 10100
imp 10101 89
= 7 848
imp 10103 89
all 10104
imp 10105 89
* 6689 1
* 6720 17
s 10108
= 10107 10109
imp 10110 89
all 10111
imp 10112 89
imp 10106 10113
all 10114
imp 10115 89
all 10116
imp 10117 89
* 127 10093
+ 10119 17
* 8063 10120
s 10121
= 8095 10122
imp 10123 89
all 10124
imp 10125 89
imp 10091 10126
all 10127
* 17 7922
+ 10129 1
spec 10116 10130 1307
* 793 1
= 10132 5
imp 10133 89
all 10134
imp 10135 89
s 8168
* 7768 10137
* 112 10137
+ 10139 5
* 6420 10140
s 10141
= 1 10122
* 8063 1
s 10144
* 127 10145
+ 10146 1
* 8063 10147
s 10148
* 8065 10145
= 10149 10150
* 6720 1
s 10152
* 5 10153
+ 10154 1
* 6720 10155
s 10156
* 6720 5
s 10158
* 10159 10153
= 10157 10160
all 10161
spec 489 6420 1307
spec 10162 112 10163
spec 10151 5 10164
refl 10142
law 10166
subst 10143 10142 10138 10165 10167
= 1 127
imp 10169 89
* 8065 10093
= 8095 10171
imp 10172 89
all 10173
imp 10174 89
* 6720 446
s 10176
= 10132 10177
imp 10178 89
all 10179
imp 10180 89
* 10177 5
= 10132 10182
imp 10183 89
all 10184
imp 10185 89
imp 10181 10186
= 8015 17
imp 10188 89
all 10189
imp 10190 89
= 8015 69
imp 10192 89
all 10193
imp 10194 89
imp 10191 10195
all 10196
* 193 590
s 10198
spec 346 10199 1307
spec 10197 7768 10200
spec 10187 10137 10201
= 7 446
imp 10203 89
all 10204
imp 10205 89
= 10107 10177
imp 10207 89
all 10208
imp 10209 89
imp 8092 10210
spec 10211 1 1307
spec 210 1 1307
spec 209 127 10213
spec 349 1 1307
spec 348 127 10215
mp 10091 10216 1307
mp 1319 10214 10217
mp 10170 10218 1307
mp 10206 10212 10219
mp 8099 10202 10220
mp 10175 1307 10221
intro 10222
* 6720 112
s 10224
* 10177 10225
= 10107 10226
imp 10227 89
all 10228
imp 10229 89
subst 2843 1 127 1307 3021
* 848 765
s 10232
* 10233 1
= 10234 5
imp 10235 89
all 10236
imp 10237 89
* 10137 7768
= 1 10171
* 8065 1
* 1 8065
= 10241 10242
spec 66 7768 1307
spec 10243 10137 10244
refl 10138
law 10246
subst 10240 10138 10239 10245 10247
* 5631 1
= 10249 10093
imp 10250 89
all 10251
imp 10252 89
= 10234 10225
imp 10254 89
all 10255
imp 10256 89
* 10225 5
= 10234 10258
imp 10259 89
all 10260
imp 10261 89
imp 10257 10262
* 1022 798
s 10264
* 10265 1
= 10266 17
imp 10267 89
all 10268
imp 10269 89
= 10266 69
imp 10271 89
all 10272
imp 10273 89
imp 10270 10274
all 10275
spec 346 5602 1307
spec 10276 10137 10277
spec 10263 7768 10278
* 5602 17
= 10280 10137
spec 10251 17 1307
mp 10281 10282 1307
intro 10283
mp 10253 10279 10284
subst 10238 10239 10138 10248 10285
subst 10230 127 1 10231 10286
mp 10175 1307 10287
intro 10288
mp 10170 10223 10289
intro 10290
dne 10291
subst 10136 10138 10142 10168 10292
intro 10293
gen 10294
mp 10128 10131 10295
intro 10296
mp 10118 1307 10297
intro 10298
gen 10299
mp 10015 1307 10300
intro 10301
dne 10302
mp 10102 1307 10303
intro 10304
gen 10305
mp 10018 10087 10306
intro 10307
dne 10308
mp 10011 1307 10309
intro 10310
gen 10311
mp 9933 9996 10312
intro 10313
dne 10314
intro 10315
intro 10316
gen 10317
mp 9948 9992 10318
mp 9936 9940 10319
intro 10320
intro 10321
gen 10322
gen 10323
mp 521 9929 10324
intro 10325
s 148
* 17 10327
+ 10328 5
* 112 10329
s 10330
= 10331 1
* 17 17
* 5 10333
* 1 10334
* 1 17
+ 10336 1522
+ 10335 10337
+ 51 10338
s 430
* 10340 10327
= 1 10341
= 10341 1
+ 51 1522
+ 51 10336
* 10344 10345
+ 51 1524
+ 51 8978
* 10347 10348
= 10349 1
+ 10335 1522
+ 10345 10351
* 5 8982
+ 10353 1524
+ 10348 10354
= 10355 1
+ 10336 10351
+ 51 10357
+ 8978 10354
+ 51 10359
= 10360 313
+ 10353 1
+ 8978 10362
+ 8978 1
+ 10353 10364
= 10363 10365
+ 9001 8
+ 9001 1
+ 5 10368
= 10367 10369
all 10370
spec 34 10336 1307
spec 10371 10335 10372
spec 10366 1522 10373
refl 10358
law 10375
subst 10361 10357 10338 10374 10376
+ 10348 1
+ 51 10364
= 10378 10379
+ 8511 1
= 10381 9834
all 10382
spec 23 51 1307
spec 10383 10336 10384
spec 10380 10351 10385
subst 10356 10358 10339 10377 10386
* 51 10345
* 1522 10345
+ 10388 10389
* 51 10348
* 1524 10348
+ 10391 10392
= 10393 1
+ 10345 10389
+ 10348 10392
= 10396 10378
= 10392 1
+ 1522 10335
+ 1524 1
+ 1 1524
= 10400 10401
spec 15 1522 1307
spec 10402 10335 10403
* 1522 10336
+ 9298 10405
* 1524 51
* 1524 8978
+ 10407 10408
= 10409 1
+ 1522 10405
+ 1524 10408
= 10412 10400
= 10408 1
* 1 10333
* 5 10415
* 5 8981
* 17 10417
= 10418 1
* 64 10333
spec 9307 10333 9308
* 59 10333
* 69 8981
* 1 8981
= 10423 10424
= 70 10336
spec 66 5 1307
spec 10426 1 10427
refl 10422
law 10429
subst 10425 59 64 10428 10430
= 1 10423
spec 1548 1 1549
spec 84 10333 10433
subst 10432 10422 10416 10434 10430
subst 10419 10422 10420 10431 10435
subst 10419 10420 10335 10421 10436
* 17 10336
* 5 10438
* 112 8978
* 17 10440
= 10441 70
= 10440 1
* 10336 17
* 8978 1
* 5 335
= 10445 10446
spec 85 17 8848
spec 10447 17 10448
* 70 17
* 148 112
= 10451 1556
spec 1579 1 1580
refl 10450
law 10454
subst 10452 70 10336 10453 10455
= 1 10451
spec 9237 1 9238
spec 1547 17 10458
subst 10457 10450 10438 10459 10455
subst 10443 10450 10444 10456 10460
subst 10443 10444 10415 10449 10461
refl 10439
law 10463
subst 10442 10438 10415 10462 10464
spec 1590 10336 1591
subst 10414 10439 10416 10465 10466
subst 10414 10416 10335 10437 10467
refl 10411
law 10469
subst 10413 10405 10335 10468 10470
+ 1 10408
= 10409 10472
spec 53 1522 1307
refl 10406
law 10475
subst 10473 9298 1522 10474 10476
subst 10410 10411 10399 10471 10477
* 1524 313
+ 10407 1588
= 10479 10480
* 9003 8
* 9003 5
+ 10483 9231
= 10482 10484
all 10485
spec 74 1522 1307
spec 10486 51 10487
spec 10481 10336 10488
subst 10398 10406 10399 10478 10489
subst 10398 10399 10351 10404 10490
refl 10395
law 10492
subst 10397 10389 10351 10491 10493
+ 1 10392
= 10393 10495
= 10391 1
* 51 51
* 51 10336
+ 10498 10499
* 51 8978
+ 10498 10501
= 10502 1
+ 51 10499
+ 51 10501
= 10505 313
spec 56 10336 1307
refl 10504
law 10508
subst 10506 10499 10336 10507 10509
+ 1 10501
= 10502 10511
spec 56 51 1307
refl 10500
law 10514
subst 10512 10498 51 10513 10515
subst 10503 10504 10345 10510 10516
* 51 313
+ 10498 55
= 10518 10519
spec 9803 51 9804
spec 10520 10336 10521
subst 10497 10500 10345 10517 10522
refl 10390
law 10524
subst 10496 10388 10345 10523 10525
subst 10394 10395 10352 10494 10526
* 10347 1
+ 55 1588
= 10528 10529
spec 8515 1522 8516
spec 10530 10345 10531
subst 10350 10390 10352 10527 10532
subst 10350 10352 10339 10387 10533
* 10344 480
* 10347 10327
= 10536 10528
= 10327 1
+ 10336 51
+ 1 8978
= 10364 10540
spec 15 10336 1307
spec 10541 51 10542
s 10336
+ 8978 51
= 1 10545
= 10545 1
+ 10336 0
s 10548
+ 8978 0
s 10550
= 10551 193
add0 10336
law 10553
refl 10549
law 10555
subst 10552 10548 10336 10554 10556
addS 10336 0
law 10558
subst 10547 10549 10544 10557 10559
refl 10539
law 10561
subst 10546 10539 10544 10560 10562
= 10327 193
refl 480
law 10565
subst 10564 70 10336 10453 10566
subst 10538 10544 10539 10563 10567
subst 10538 10539 10345 10543 10568
refl 10535
law 10570
subst 10537 480 10345 10569 10571
* 1 10327
= 10341 10573
= 10340 1
+ 1522 51
spec 10402 51 10403
s 1522
+ 1524 51
= 1 10579
= 10579 1
+ 1522 0
s 10582
+ 1524 0
s 10584
= 10585 193
add0 1522
law 10587
refl 10583
law 10589
subst 10586 10582 1522 10588 10590
addS 1522 0
law 10592
subst 10581 10583 10578 10591 10593
refl 10576
law 10595
subst 10580 10576 10578 10594 10596
= 10340 193
refl 485
law 10599
subst 10598 69 1522 1581 10600
subst 10575 10578 10576 10597 10601
subst 10575 10576 10344 10577 10602
refl 486
law 10604
subst 10574 485 10344 10603 10605
subst 10343 10535 10346 10572 10606
subst 10343 10346 10339 10534 10607
subst 10342 486 10339 10608 10605
+ 10338 51
+ 8978 1524
+ 10353 10611
+ 10612 51
= 10613 1
+ 51 10337
+ 10335 10615
+ 10353 313
+ 51 10362
= 10617 10618
* 17 9006
+ 10620 8
+ 10620 1
+ 5 10622
= 10621 10623
all 10624
spec 34 10335 1307
spec 10625 51 10626
spec 10619 10337 10627
+ 10337 51
+ 10335 10629
+ 10611 51
+ 10353 10631
= 10632 10362
= 10631 1
+ 10336 10344
+ 8978 313
= 10636 10379
spec 10371 51 10372
spec 10637 1522 10638
+ 10336 10576
+ 8978 10579
= 10641 10364
refl 10640
law 10643
subst 10642 10576 10344 10577 10644
+ 10611 1
+ 8978 10400
= 10646 10647
+ 9001 5
+ 10649 1
= 10650 10367
all 10651
spec 23 10336 1307
spec 10652 1522 10653
spec 10648 51 10654
subst 10634 10640 10635 10645 10655
subst 10634 10635 10615 10639 10656
refl 10630
law 10658
subst 10633 10629 10615 10657 10659
+ 10612 1
+ 10353 10646
= 10661 10662
+ 10620 5
+ 10664 1
= 10665 10621
all 10666
spec 23 10335 1307
spec 10667 10337 10668
spec 10663 51 10669
subst 10614 10630 10616 10660 10670
subst 10614 10616 10339 10628 10671
s 10338
= 1 10613
+ 10338 0
s 10675
+ 10612 0
s 10677
= 10678 193
add0 10338
law 10680
refl 10676
law 10682
subst 10679 10675 10338 10681 10683
addS 10338 0
law 10685
subst 10614 10676 10673 10684 10686
refl 10610
law 10688
subst 10674 10610 10673 10687 10689
= 10331 193
= 10330 1
* 1 1522
+ 10693 5
+ 1 10694
* 17 10695
* 5 1524
+ 10697 17
+ 5 10698
* 112 10699
= 10700 1
* 17 10694
+ 70 10702
* 112 10698
+ 148 10704
= 10705 1
+ 10336 10702
+ 8978 10704
= 10708 10364
= 10704 1
* 17 10693
+ 10711 69
* 112 10697
+ 10713 430
= 10714 1
+ 10335 69
+ 10353 430
= 10717 10362
refl 10716
law 10719
subst 10718 69 1522 1581 10720
+ 1 430
= 10714 10722
= 10713 1
* 17 1522
* 1 10725
* 5 9692
= 10727 59
= 9692 1
* 1522 17
spec 1590 17 1591
* 69 17
= 9698 1556
refl 10732
law 10734
subst 10733 69 1522 1581 10735
= 1 9698
* 430 1
* 112 70
= 10738 10739
spec 9237 5 9238
spec 10740 17 10741
subst 10737 10732 10725 10742 10735
subst 10729 10732 10730 10736 10743
subst 10729 10730 10334 10731 10744
refl 10726
law 10746
subst 10728 10725 10334 10745 10747
* 10336 1522
spec 10447 1522 10448
* 70 1522
* 148 1524
= 10752 8980
refl 10751
law 10754
subst 10753 70 10336 10453 10755
= 1 10752
spec 1547 1522 10458
subst 10757 10751 10711 10758 10755
subst 10724 10751 10749 10756 10759
subst 10724 10749 10726 10750 10760
subst 10724 10726 10335 10748 10761
refl 10712
law 10763
subst 10723 10711 10335 10762 10764
subst 10715 10716 10351 10721 10765
+ 10697 1
* 112 10767
+ 10713 335
= 10768 10769
spec 9204 10693 9205
spec 10770 5 10771
subst 10710 10712 10351 10766 10772
refl 10707
law 10774
subst 10709 10702 10351 10773 10775
+ 1 10704
= 10705 10777
refl 10703
law 10779
subst 10778 70 10336 10453 10780
subst 10706 10707 10357 10776 10781
spec 9204 1 9205
spec 8359 10694 10783
subst 10701 10703 10357 10782 10784
subst 10701 10357 10338 10374 10785
= 10330 335
= 10329 1
+ 10694 1
+ 10698 5
= 10790 1
+ 10693 13
+ 10697 8
+ 5 10767
= 10793 10794
* 17 9003
+ 10796 8
+ 10796 1
+ 5 10798
= 10797 10799
all 10800
spec 34 10693 1307
spec 10801 1 10802
spec 10795 5 10803
+ 10693 8
+ 10697 18
= 10806 10767
refl 10805
law 10808
subst 10807 8 13 8559 10809
+ 10698 1
+ 10697 25
= 10811 10812
+ 10796 5
+ 10814 1
= 10815 10797
all 10816
spec 23 10693 1307
spec 10817 5 10818
spec 10813 1 10819
subst 10791 10805 10792 10810 10820
subst 10791 10792 10695 10804 10821
= 10329 13
= 10328 1
* 5 10345
* 17 10348
= 10826 1
+ 5 10693
spec 7678 10693 7679
* 5 10336
+ 8343 10830
* 17 8978
+ 8346 10832
= 10833 1
+ 5 10830
+ 17 10832
= 10836 25
= 10832 1
* 64 17
spec 9307 17 9308
* 59 17
* 69 112
= 10842 1556
refl 10841
law 10844
subst 10843 59 64 10428 10845
= 1 10842
spec 84 17 10433
subst 10847 10841 10830 10848 10845
subst 10838 10841 10839 10846 10849
subst 10838 10839 10693 10840 10850
refl 10835
law 10852
subst 10837 10830 10693 10851 10853
+ 1 10832
= 10833 10855
refl 10831
law 10857
subst 10856 8343 5 8369 10858
subst 10834 10835 10828 10854 10859
spec 8376 10336 8377
subst 10827 10831 10828 10860 10861
subst 10827 10828 10694 10829 10862
= 10328 70
refl 481
law 10865
subst 10864 480 10345 10569 10866
subst 10824 10825 10694 10863 10867
refl 482
law 10869
subst 10823 481 10694 10868 10870
subst 10788 10789 10695 10822 10871
refl 483
law 10873
subst 10787 482 10695 10872 10874
subst 10692 10696 10338 10786 10875
refl 484
law 10877
subst 10691 483 10338 10876 10878
subst 10332 10673 10610 10690 10879
subst 10332 10610 10339 10672 10880
subst 10332 10339 486 10609 10881
gen 10882
gen 10883
gen 10884
mp 490 10326 10885
intro 10886
* 4977 5
* 5602 1
s 10889
= 10888 10890
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
= 58 446
imp 10898 89
all 10899
spec 6417 193 1307
spec 317 1 1307
mp 317 10901 10902
imp 710 186
imp 6264 10904
spec 9977 17 9978
spec 10905 112 10906
+ 193 5
= 10908 17
spec 499 5 1307
+ 6 17
= 10911 1
+ 51 13
+ 168 5
= 1 10914
= 10914 1
+ 51 17
+ 10917 5
= 10918 1
+ 51 18
= 10920 313
refl 9834
law 10922
subst 10921 8 13 8559 10923
+ 10917 1
+ 51 25
= 10925 10926
spec 10383 5 10384
spec 10927 1 10928
subst 10919 9834 10913 10924 10929
= 10914 13
= 168 1
+ 5 51
spec 7678 51 7679
+ 17 51
= 1 10935
= 10935 1
+ 5 0
s 10938
+ 17 0
s 10940
= 10941 193
add0 5
law 10943
refl 10939
law 10945
subst 10942 10938 5 10944 10946
addS 5 0
law 10948
subst 10937 10939 6 10947 10949
refl 10933
law 10951
subst 10936 10933 6 10950 10952
subst 10932 10933 8511 10934 10953
refl 7
law 10955
subst 10931 6 8511 10954 10956
subst 10916 10381 10913 10930 10957
subst 10915 7 10913 10958 10956
+ 313 5
spec 10383 1 10384
spec 10382 5 10961
= 10911 42
= 6 1
+ 1 51
spec 15 1 1307
spec 14 51 10966
= 1 10933
= 10933 1
+ 1 0
s 10970
= 10939 193
add0 1
law 10973
refl 10971
law 10975
subst 10972 10970 1 10974 10976
addS 1 0
law 10978
subst 10969 10971 193 10977 10979
refl 10965
law 10981
subst 10968 10965 193 10980 10982
subst 10964 10965 313 10967 10983
refl 10908
law 10985
subst 10963 193 313 10984 10986
subst 10912 10960 10913 10962 10987
subst 10912 10913 7 10959 10988
subst 10912 7 17 1307 10989
mp 10909 10910 10990
intro 10991
mp 501 10907 10992
mp 2845 10993 1307
mp 7700 10903 10994
* 6571 5
s 10249
= 10996 10997
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
* 4977 1
* 4976 4976
* 4976 11006
s 11007
= 11005 11008
imp 11009 89
all 11010
= 313 4976
imp 11012 89
all 11013
imp 11014 89
spec 428 458 1307
spec 3925 446 3926
mp 3915 11017 3928
mp 6464 11018 1307
mp 11015 11016 11019
* 638 765
s 11021
* 11022 5
s 10234
= 11023 11024
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
* 636 17
* 636 6570
* 11032 11033
+ 11034 5
* 6571 11035
= 11036 10997
imp 11037 89
all 11038
imp 11039 89
* 380 4976
* 3395 11041
+ 11042 1
spec 11029 11043 1307
* 4977 11043
* 5602 11042
s 11046
= 11045 11047
spec 11038 11042 1307
= 11036 1
* 4977 11042
+ 11051 11005
* 6571 11034
+ 11053 10996
= 11054 1
+ 11051 11008
* 6570 6570
* 6570 11057
s 11058
+ 11053 11059
= 11060 1
* 591 11042
s 11062
+ 11051 11063
* 5540 11034
s 11065
+ 11053 11066
= 11067 1
+ 4977 591
* 11069 11042
s 11070
+ 6571 5540
* 11072 11034
s 11073
* 1 11034
s 11075
= 11074 11076
= 1 5631
= 5631 1
+ 380 168
* 11080 590
s 11081
+ 636 380
* 11083 597
s 11084
= 11085 1
+ 4976 591
s 11087
= 1 11072
+ 6571 1
+ 6570 1
s 11091
= 11090 11092
spec 11 4976 1307
spec 11093 591 11094
refl 11069
law 11096
subst 11089 11069 11088 11095 11097
= 11085 193
* 11083 1
+ 646 385
= 11100 11101
+ 638 5
* 11103 1
+ 3780 59
= 11104 11105
all 11106
spec 80 380 1307
spec 11107 168 11108
spec 11102 590 11109
refl 11082
law 11111
subst 11099 11081 11087 11110 11112
subst 11086 11088 11069 11098 11113
s 2747
= 5631 11115
+ 380 17
s 11117
= 1 11083
addS 380 17
law 11120
refl 11080
law 11122
subst 11119 11080 11118 11121 11123
= 638 193
+ 636 112
= 1 11126
refl 11117
law 11128
subst 11127 11117 127 1307 11129
refl 636
law 11131
subst 11125 127 11117 11130 11132
subst 8522 11118 11080 11124 11133
refl 5602
law 11135
subst 11116 636 11080 11134 11136
subst 11079 11082 11069 11114 11137
subst 11078 5602 11069 11138 11136
refl 11071
law 11140
subst 11077 11069 5602 11139 11141
+ 11051 11062
s 11143
+ 11053 11065
s 11145
= 11146 193
= 1 11073
* 11072 1
* 6571 1
* 5540 1
+ 11150 11151
= 11149 11152
+ 11022 5
* 11154 1
* 11022 1
+ 11156 59
= 11155 11157
all 11158
spec 80 4977 1307
spec 11159 591 11160
spec 11153 11042 11161
refl 11070
law 11163
subst 11148 11070 11143 11162 11164
refl 11144
law 11166
subst 11147 11143 11070 11165 11167
addS 11051 11062
law 11169
subst 11068 11144 11071 11168 11170
subst 11068 11071 11047 11142 11171
+ 11053 193
= 11060 11173
= 1 11065
= 11065 1
* 168 3395
* 590 11041
* 11177 11178
* 597 11033
* 1 11180
= 11181 11058
* 380 11032
= 1 11183
= 11183 1
* 380 278
* 636 4728
= 11187 646
refl 11186
law 11189
subst 11188 278 590 1307 11190
+ 10697 8978
+ 1522 11192
+ 5 11193
= 1 11187
= 11187 1
+ 5 1522
* 9145 11197
* 8492 8984
= 11199 1
+ 11197 11192
+ 8984 1
+ 17 10400
= 11202 11203
spec 8250 1522 8251
spec 11204 11192 11205
* 51 11197
* 112 11197
+ 11207 11208
* 51 8984
* 127 8984
+ 11210 11211
= 11212 1
+ 11197 11208
+ 8984 11211
= 11215 11202
= 11211 1
+ 8978 10697
+ 1 9001
= 10368 11219
spec 15 8978 1307
spec 11220 10697 11221
* 112 1522
+ 148 11223
* 127 1524
+ 146 11225
= 11226 1
+ 8978 11223
+ 9001 11225
= 11229 10368
= 11225 1
* 5 430
* 17 3097
= 11233 70
refl 11232
law 11235
subst 11234 430 1524 9398 11236
* 8978 17
* 9001 1
* 17 8851
= 11239 11240
spec 1548 112 1549
spec 11241 17 11242
* 148 17
* 146 112
= 11245 1556
refl 11244
law 11247
subst 11246 148 8978 9733 11248
= 1 11245
* 146 1
* 127 70
= 11251 11252
spec 9708 5 9709
spec 11253 17 11254
subst 11250 11244 11223 11255 11248
subst 11231 11244 11238 11249 11256
subst 11231 11238 11232 11243 11257
subst 11231 11232 10697 11237 11258
refl 11228
law 11260
subst 11230 11223 10697 11259 11261
+ 1 11225
= 11226 11263
refl 11224
law 11265
subst 11264 148 8978 9733 11266
subst 11227 11228 11218 11262 11267
* 127 25
+ 146 8851
= 11269 11270
* 446 8
+ 1552 8508
= 11272 11273
all 11274
spec 74 112 1307
spec 11275 5 11276
spec 11271 1522 11277
subst 11217 11224 11218 11268 11278
subst 11217 11218 11192 11222 11279
refl 11214
law 11281
subst 11216 11208 11192 11280 11282
+ 1 11211
= 11212 11284
= 11210 1
* 51 1522
+ 244 11287
+ 4059 9778
= 11289 1
+ 5 11287
+ 17 9778
= 11292 25
spec 56 1522 1307
refl 11291
law 11295
subst 11293 11287 1522 11294 11296
+ 1 9778
= 11289 11298
refl 11288
law 11300
subst 11299 244 5 9792 11301
subst 11290 11291 11197 11297 11302
spec 9799 1522 9805
subst 11286 11288 11197 11303 11304
refl 11209
law 11306
subst 11285 11207 11197 11305 11307
subst 11213 11214 11201 11283 11308
spec 9900 11197 9901
subst 11200 11209 11201 11309 11310
subst 11200 11201 11194 11206 11311
* 9145 278
* 8492 4728
= 11314 9898
= 4728 1
* 10917 5
* 9145 17
= 11318 1
+ 244 69
+ 4059 430
= 11321 1
+ 5 69
+ 17 430
= 11324 25
refl 11323
law 11326
subst 11325 69 1522 1581 11327
= 11321 10722
refl 11320
law 11330
subst 11329 244 5 9792 11331
subst 11322 11323 11197 11328 11332
= 9879 9882
spec 8515 17 8516
spec 11334 5 11335
subst 11319 11320 11197 11333 11336
= 4728 10336
= 380 1
spec 6079 51 6080
= 1 9352
= 9352 1
= 9357 193
add0 17
law 11344
refl 10941
law 11346
subst 11343 10940 17 11345 11347
addS 17 0
law 11349
subst 11342 10941 168 11348 11350
refl 10935
law 11352
subst 11341 10935 168 11351 11353
subst 11339 10935 10917 11340 11354
refl 278
law 11356
subst 11338 168 10917 11355 11357
subst 11316 11317 11197 11337 11358
refl 11313
law 11360
subst 11315 278 11197 11359 11361
* 1 4728
= 11187 11363
subst 11364 380 9145 9370 11190
subst 11196 11313 11198 11362 11365
subst 11196 11198 11194 11312 11366
subst 11195 11186 11194 11367 11190
+ 5 8978
* 10917 11369
+ 17 9001
* 9145 11371
= 11372 1
+ 1522 10697
+ 11369 11374
+ 1524 10796
+ 11371 11376
= 11377 1
+ 8978 11374
+ 5 11379
+ 9001 11376
+ 17 11381
= 11382 25
= 11381 1
+ 1522 11218
+ 9001 10796
+ 1524 11386
= 11387 10400
refl 11385
law 11389
subst 11388 11218 11192 11222 11390
+ 9001 10400
+ 1524 10368
= 11392 11393
+ 9116 8
+ 9116 1
+ 5 11396
= 11395 11397
all 11398
spec 34 8978 1307
spec 11399 1522 11400
spec 11394 10697 11401
subst 11384 11385 11193 11391 11402
refl 11380
law 11404
subst 11383 11379 11193 11403 11405
+ 11371 1
+ 17 10368
= 11407 11408
spec 8250 8978 8251
spec 11409 11374 11410
subst 11378 11380 11194 11406 11411
* 51 11369
* 17 11369
+ 11413 11414
* 51 11371
* 112 11371
+ 11416 11417
= 11418 1
+ 11369 11414
+ 11371 11417
= 11421 11407
= 11417 1
+ 69 10832
* 112 9001
+ 430 11425
= 11426 1
+ 1522 10832
+ 1524 11425
= 11429 10400
= 11425 1
* 1522 112
spec 1590 112 1591
* 430 127
= 11434 8843
refl 10842
law 11436
subst 11435 69 1522 1581 11437
= 1 11434
spec 10740 112 10741
subst 11439 10842 10832 11440 11437
subst 11431 10842 11432 11438 11441
subst 11431 11432 10697 11433 11442
refl 11428
law 11444
subst 11430 10832 10697 11443 11445
+ 1 11425
= 11426 11447
refl 11424
law 11449
subst 11448 69 1522 1581 11450
subst 11427 11428 11374 11446 11451
* 112 25
+ 430 335
= 11453 11454
spec 9204 5 9205
spec 11455 8978 11456
subst 11423 11424 11374 11452 11457
refl 11420
law 11459
subst 11422 11414 11374 11458 11460
+ 1 11417
= 11418 11462
= 11416 1
+ 244 10501
* 51 9001
+ 4059 11466
= 11467 1
+ 5 10501
+ 17 11466
= 11470 25
spec 56 8978 1307
refl 11469
law 11473
subst 11471 10501 8978 11472 11474
+ 1 11466
= 11467 11476
refl 11465
law 11478
subst 11477 244 5 9792 11479
subst 11468 11469 11369 11475 11480
spec 9799 8978 9805
subst 11464 11465 11369 11481 11482
refl 11415
law 11484
subst 11463 11413 11369 11483 11485
subst 11419 11420 11375 11461 11486
spec 11334 11369 11335
subst 11373 11415 11375 11487 11488
subst 11373 11375 11194 11412 11489
* 10917 3395
* 9145 11032
= 11492 9879
= 11032 1
* 9145 5
* 8492 17
= 11496 1
+ 244 148
+ 4059 146
= 11499 1
+ 5 148
+ 17 146
= 11502 25
refl 11501
law 11504
subst 11503 148 8978 9733 11505
+ 1 146
= 11499 11507
refl 11498
law 11509
subst 11508 244 5 9792 11510
subst 11500 11501 11369 11506 11511
spec 9900 5 9901
subst 11497 11498 11369 11512 11513
= 11032 10336
refl 3395
law 11516
subst 11515 380 9145 9370 11517
subst 11494 11495 11369 11514 11518
refl 11491
law 11520
subst 11493 3395 11369 11519 11521
* 1 11032
= 11183 11523
refl 11177
law 11525
subst 11524 168 10917 11355 11526
subst 11185 11491 11370 11522 11527
subst 11185 11370 11194 11490 11528
subst 11185 11194 11186 11368 11529
subst 11185 11186 4976 11191 11530
subst 11184 11177 4976 11531 11526
* 6570 1
= 11533 11058
= 1 11180
= 11180 1
* 590 380
* 11537 4976
* 597 636
* 11539 6570
* 1 6570
= 11540 11541
spec 2761 380 2762
refl 11538
law 11544
subst 11542 11537 4976 11543 11545
= 1 11540
* 11539 1
* 597 646
= 11548 11549
spec 2792 380 2793
spec 11550 4976 11551
subst 11547 11538 11178 11552 11545
subst 11536 11538 11006 11546 11553
refl 11178
law 11555
subst 11535 11178 11006 11554 11556
refl 11007
law 11558
subst 11534 11006 11178 11557 11559
subst 11182 4976 11177 11532 11560
* 11032 1
* 5540 11562
* 11183 1504
= 11563 11564
* 5586 59
* 765 1
* 643 11567
= 11566 11568
all 11569
* 3792 59
* 952 70
= 11571 11572
all 11573
all 11574
spec 436 168 1307
spec 11575 590 11576
spec 11570 3395 11577
spec 11565 11041 11578
subst 11176 11179 11007 11561 11579
refl 11062
law 11581
subst 11175 11062 11007 11580 11582
refl 11056
law 11584
subst 11174 11007 11062 11583 11585
subst 11061 11064 11047 11172 11586
+ 11053 1
= 11054 11588
refl 11052
law 11590
subst 11589 11005 11008 1307 11591
subst 11055 11056 11047 11587 11592
+ 11034 1
* 6571 11594
+ 11053 11150
= 11595 11596
* 11022 8
+ 11023 11156
= 11598 11599
all 11600
spec 74 4977 1307
spec 11601 11042 11602
spec 11597 1 11603
subst 11050 11052 11047 11593 11604
mp 11048 11049 11605
intro 11606
mp 11040 11044 11607
intro 11608
mp 11031 1307 11609
intro 11610
gen 11611
mp 11011 11020 11612
intro 11613
dne 11614
mp 11004 1307 11615
intro 11616
gen 11617
mp 10900 10995 11618
intro 11619
dne 11620
mp 10897 1307 11621
intro 11622
gen 11623
mp 233 1307 11624
intro 11625
dne 11626
intro 11627
intro 11628
intro 11629
intro 11630
gen 11631
gen 11632
gen 11633
gen 11634
mp 479 10887 11635
intro 11636
* 3097 69
= 11638 1
* 112 83
* 112 69
* 127 11641
= 11642 1
* 112 9306
* 146 148
= 1 11645
spec 11253 70 11254
refl 432
law 11648
subst 11646 432 11644 11647 11649
= 11642 8851
= 11641 1
* 17 148
= 1 11653
= 11653 1
= 11653 70
refl 9306
law 11657
subst 11656 70 10336 10453 11658
subst 11655 10830 10693 10851 11659
subst 11654 9306 10693 11660 11658
* 17 64
= 11223 1
* 1 69
= 11232 59
refl 11664
law 11666
subst 11665 69 1522 1581 11667
* 10336 5
spec 10447 5 10448
* 70 5
= 11244 10336
refl 11671
law 11673
subst 11672 70 10336 10453 11674
= 1 11244
spec 1547 5 10458
subst 11676 11671 11662 11677 11674
subst 11663 11671 11669 11675 11678
subst 11663 11669 11664 11670 11679
subst 11663 11664 10693 11668 11680
= 11641 335
refl 83
law 11683
subst 11682 59 64 10428 11684
subst 11652 11662 10693 11681 11685
subst 11652 10693 9306 11661 11686
refl 11640
law 11688
subst 11651 83 9306 11687 11689
subst 11643 11644 432 11650 11690
spec 9707 59 9710
subst 11639 11640 432 11691 11692
gen 11693
gen 11694
gen 11695
gen 11696
mp 437 11637 11697
intro 11698
spec 419 1 1307
mp 326 11700 1307
* 17 10333
s 11702
= 979 11703
imp 11704 89
all 11705
imp 11706 89
s 59
* 6 11708
= 11709 423
spec 11705 11708 1307
s 64
* 193 11712
* 1 1
* 1 11714
s 11715
= 11713 11716
subst 3908 5 193 1307 3910
* 6 5
s 11719
* 5221 11720
= 11721 1
+ 11714 11715
+ 11714 11723
+ 11714 11724
+ 1 11725
+ 1 11726
+ 1 11727
+ 51 11728
+ 51 11729
* 193 193
* 193 11731
s 11732
* 6 6
* 6 11734
s 11735
= 1 11736
= 11736 1
+ 11729 51
+ 421 422
+ 421 11740
+ 421 11741
+ 5 11742
+ 5 11743
+ 5 11744
+ 51 11745
+ 11746 51
= 11747 1
+ 11728 51
+ 51 11749
+ 11745 51
+ 51 11751
= 11752 313
= 11751 1
+ 51 11727
+ 1 11755
spec 9835 11727 9837
+ 11727 51
+ 1 11758
+ 11744 51
+ 5 11760
= 11761 8
= 11760 1
+ 51 11726
+ 1 11764
spec 9835 11726 9837
+ 11726 51
+ 1 11767
+ 11743 51
+ 5 11769
= 11770 8
= 11769 1
+ 51 11725
+ 1 11773
spec 9835 11725 9837
+ 11725 51
+ 1 11776
+ 11742 51
+ 5 11778
= 11779 8
= 11778 1
+ 51 11724
+ 11714 11782
+ 421 313
+ 421 1
+ 51 11785
= 11784 11786
+ 10333 8
+ 10333 1
+ 5 11789
= 11788 11790
all 11791
spec 34 11714 1307
spec 11792 51 11793
spec 11787 11724 11794
+ 11724 51
+ 11714 11796
+ 11741 51
+ 421 11798
= 11799 11785
= 11798 1
+ 51 11723
+ 11714 11802
spec 11787 11723 11794
+ 11723 51
+ 11714 11805
+ 11740 51
+ 421 11807
= 11808 11785
= 11807 1
+ 51 11715
+ 11714 11811
spec 11787 11715 11794
+ 11715 51
+ 11714 11814
+ 422 51
+ 421 11816
= 11817 11785
+ 422 1
+ 1 422
= 11819 11820
spec 15 11715 1307
spec 11821 51 11822
refl 11815
law 11824
subst 11818 11814 11811 11823 11825
+ 11740 1
+ 421 11819
= 11827 11828
+ 10333 5
+ 11830 1
= 11831 11788
all 11832
spec 23 11714 1307
spec 11833 11715 11834
spec 11829 51 11835
subst 11810 11815 11812 11826 11836
subst 11810 11812 11802 11813 11837
refl 11806
law 11839
subst 11809 11805 11802 11838 11840
+ 11741 1
+ 421 11827
= 11842 11843
spec 11833 11723 11834
spec 11844 51 11845
subst 11801 11806 11803 11841 11846
subst 11801 11803 11782 11804 11847
refl 11797
law 11849
subst 11800 11796 11782 11848 11850
+ 11742 1
+ 421 11842
= 11852 11853
spec 11833 11724 11834
spec 11854 51 11855
subst 11781 11797 11783 11851 11856
subst 11781 11783 11773 11795 11857
refl 11777
law 11859
subst 11780 11776 11773 11858 11860
+ 11743 1
+ 5 11852
= 11862 11863
spec 22 11725 8292
spec 11864 51 11865
subst 11772 11777 11774 11861 11866
subst 11772 11774 11764 11775 11867
refl 11768
law 11869
subst 11771 11767 11764 11868 11870
+ 11744 1
+ 5 11862
= 11872 11873
spec 22 11726 8292
spec 11874 51 11875
subst 11763 11768 11765 11871 11876
subst 11763 11765 11755 11766 11877
refl 11759
law 11879
subst 11762 11758 11755 11878 11880
+ 11745 1
+ 5 11872
= 11882 11883
spec 22 11727 8292
spec 11884 51 11885
subst 11754 11759 11756 11881 11886
subst 11754 11756 11729 11757 11887
refl 11750
law 11889
subst 11753 11749 11729 11888 11890
+ 11746 1
+ 51 11882
= 11892 11893
spec 10383 11728 10384
spec 11894 51 11895
subst 11748 11750 11730 11891 11896
s 11729
= 1 11747
+ 11729 0
s 11900
+ 11746 0
s 11902
= 11903 193
add0 11729
law 11905
refl 11901
law 11907
subst 11904 11900 11729 11906 11908
addS 11729 0
law 11910
subst 11748 11901 11898 11909 11911
refl 11739
law 11913
subst 11899 11739 11898 11912 11914
= 11736 193
= 11735 1
+ 1 11714
+ 1 11918
+ 51 11919
* 313 11920
+ 5 421
+ 5 11922
+ 51 11923
* 8511 11924
= 11925 1
+ 1 11724
+ 11920 11927
+ 5 11741
+ 11924 11929
= 11930 1
+ 11919 11927
+ 51 11932
+ 11923 11929
+ 51 11934
= 11935 313
= 11934 1
+ 11918 11927
+ 1 11938
+ 11922 11929
+ 5 11940
= 11941 8
= 11940 1
+ 11714 11927
+ 1 11944
+ 421 11929
+ 5 11946
= 11947 8
+ 421 8
+ 5 11785
= 11949 11950
spec 11792 1 11793
spec 11951 11724 11952
refl 11945
law 11954
subst 11948 11944 11726 11953 11955
+ 11922 1
= 11957 11950
spec 22 11714 8292
spec 11958 11927 11959
subst 11943 11945 11727 11956 11960
refl 11939
law 11962
subst 11942 11938 11727 11961 11963
+ 11923 1
+ 5 11957
= 11965 11966
spec 22 11918 8292
spec 11967 11927 11968
subst 11937 11939 11728 11964 11969
refl 11933
law 11971
subst 11936 11932 11728 11970 11972
+ 11924 1
+ 51 11965
= 11974 11975
spec 10383 11919 10384
spec 11976 11927 11977
subst 11931 11933 11729 11973 11978
* 51 11920
* 1 11920
+ 11980 11981
* 51 11924
* 5 11924
+ 11983 11984
= 11985 1
+ 11920 11981
+ 11924 11984
= 11988 11974
= 11984 1
* 1 11919
+ 52 11991
* 5 11923
+ 8343 11993
= 11994 1
+ 1 11991
+ 5 11993
= 11997 8
= 11993 1
* 1 11918
+ 11714 12000
* 5 11922
+ 421 12002
= 12003 11785
* 5 8
+ 421 59
= 12005 12006
spec 73 1 8397
spec 12007 11714 12008
refl 12001
law 12010
subst 12004 12000 11723 12009 12011
spec 12007 11918 12008
subst 11999 12001 11724 12012 12013
refl 11996
law 12015
subst 11998 11991 11724 12014 12016
+ 1 11993
= 11994 12018
refl 11992
law 12020
subst 12019 52 1 8405 12021
subst 11995 11996 11927 12017 12022
spec 8412 11919 8413
subst 11990 11992 11927 12023 12024
refl 11987
law 12026
subst 11989 11981 11927 12025 12027
+ 1 11984
= 11985 12029
= 11983 1
* 51 11919
+ 10498 12032
* 51 11923
+ 10498 12034
= 12035 1
+ 51 12032
+ 51 12034
= 12038 313
= 12034 1
* 51 11918
+ 55 12041
* 51 11922
+ 244 12043
= 12044 1
+ 1 12041
+ 5 12043
= 12047 8
= 12043 1
* 51 11714
+ 55 12050
* 51 421
+ 244 12052
= 12053 1
+ 1 12050
+ 5 12052
= 12056 8
spec 56 11714 1307
refl 12055
law 12059
subst 12057 12050 11714 12058 12060
+ 1 12052
= 12053 12062
refl 12051
law 12064
subst 12063 55 1 8909 12065
subst 12054 12055 11918 12061 12066
spec 9803 1 9804
spec 9802 11714 12068
subst 12049 12051 11918 12067 12069
refl 12046
law 12071
subst 12048 12041 11918 12070 12072
+ 1 12043
= 12044 12074
refl 12042
law 12076
subst 12075 55 1 8909 12077
subst 12045 12046 11919 12073 12078
spec 9802 11918 12068
subst 12040 12042 11919 12079 12080
refl 12037
law 12082
subst 12039 12032 11919 12081 12083
+ 1 12034
= 12035 12085
refl 12033
law 12087
subst 12086 10498 51 10513 12088
subst 12036 12037 11920 12084 12089
spec 10520 11919 10521
subst 12031 12033 11920 12090 12091
refl 11982
law 12093
subst 12030 11980 11920 12092 12094
subst 11986 11987 11928 12028 12095
spec 8515 1 8516
spec 8514 11920 12097
subst 11926 11982 11928 12096 12098
subst 11926 11928 11729 11979 12099
* 313 11731
* 8511 11734
= 12102 8512
= 11734 1
* 313 313
* 8511 8511
= 12106 1
+ 313 11918
spec 10382 11918 10961
* 1 313
+ 10518 12110
* 51 8511
* 5 8511
+ 12112 12113
= 12114 1
+ 313 12110
+ 8511 12113
= 12117 10381
= 12113 1
+ 52 11714
+ 8343 421
+ 1 421
= 12121 12122
refl 12120
law 12124
subst 12123 52 1 8405 12125
spec 8412 1 8413
subst 12119 12120 11918 12126 12127
refl 12116
law 12129
subst 12118 12110 11918 12128 12130
+ 1 12113
= 12114 12132
= 12112 1
+ 10498 244
= 12135 1
+ 51 55
+ 51 244
= 12138 313
refl 12137
law 12140
subst 12139 55 1 8909 12141
+ 1 244
= 12135 12143
refl 10519
law 12145
subst 12144 10498 51 10513 12146
subst 12136 12137 313 12142 12147
spec 10520 1 10521
subst 12134 10519 313 12148 12149
refl 12111
law 12151
subst 12133 10518 313 12150 12152
subst 12115 12116 12108 12131 12153
spec 8514 313 12097
subst 12107 12111 12108 12154 12155
subst 12107 12108 11920 12109 12156
* 313 193
* 8511 6
= 12159 8512
refl 12158
law 12161
subst 12160 193 313 10984 12162
* 1 6
= 11734 12164
refl 11731
law 12166
subst 12165 193 313 10984 12167
subst 12104 12158 12105 12163 12168
subst 12104 12105 11920 12157 12169
refl 12101
law 12171
subst 12103 11731 11920 12170 12172
* 1 11734
= 11735 12174
refl 11732
law 12176
subst 12175 193 313 10984 12177
subst 11917 12101 11921 12173 12178
subst 11917 11921 11729 12100 12179
refl 11733
law 12181
subst 11916 11732 11729 12180 12182
subst 11738 11898 11739 11915 12183
subst 11738 11739 11730 11897 12184
subst 11737 11733 11730 12185 12182
+ 51 313
+ 51 11918
* 12187 12188
+ 51 8511
+ 51 11922
* 12190 12191
= 12192 1
+ 1 11927
+ 51 12194
+ 12188 12195
+ 5 11929
+ 51 12197
+ 12191 12198
= 12199 1
+ 11918 12195
+ 51 12201
+ 11922 12198
+ 51 12203
= 12204 313
= 12203 1
+ 11714 12195
+ 1 12207
+ 421 12198
+ 5 12209
= 12210 8
= 12209 1
+ 11714 12194
+ 51 12213
+ 421 12197
+ 51 12215
= 12216 313
= 12215 1
spec 11951 11927 11952
subst 12218 11945 11727 11956 12219
refl 12214
law 12221
subst 12217 12213 11727 12220 12222
spec 11787 12194 11794
subst 12212 12214 11755 12223 12224
refl 12208
law 12226
subst 12211 12207 11755 12225 12227
spec 11958 12195 11959
subst 12206 12208 11756 12228 12229
subst 12206 11756 11729 11757 12230
refl 12202
law 12232
subst 12205 12201 11729 12231 12233
+ 12191 1
+ 51 11957
= 12235 12236
spec 10383 11918 10384
spec 12237 12195 12238
subst 12200 12202 11730 12234 12239
* 51 12188
* 313 12188
+ 12241 12242
* 51 12191
* 8511 12191
+ 12244 12245
= 12246 1
+ 12188 12242
+ 12191 12245
= 12249 12235
= 12245 1
+ 1 11723
+ 12188 12252
+ 5 11740
+ 12191 12254
= 12255 1
+ 11918 12252
+ 51 12257
+ 11922 12254
+ 51 12259
= 12260 313
= 12259 1
+ 11714 12252
+ 1 12263
+ 421 12254
+ 5 12265
= 12266 8
spec 11951 11723 11952
refl 12264
law 12269
subst 12267 12263 11927 12268 12270
spec 11958 12252 11959
subst 12262 12264 12194 12271 12272
refl 12258
law 12274
subst 12261 12257 12194 12273 12275
spec 12237 12252 12238
subst 12256 12258 12195 12276 12277
* 1 12188
+ 12241 12279
* 5 12191
+ 12244 12281
= 12282 1
+ 12188 12279
+ 12191 12281
= 12285 12235
= 12281 1
+ 52 12000
+ 8343 12002
= 12289 1
+ 1 12000
+ 5 12002
= 12292 8
refl 12291
law 12294
subst 12293 12000 11723 12009 12295
+ 1 12002
= 12289 12297
refl 12288
law 12299
subst 12298 52 1 8405 12300
subst 12290 12291 12252 12296 12301
spec 8412 11918 8413
subst 12287 12288 12252 12302 12303
refl 12284
law 12305
subst 12286 12279 12252 12304 12306
+ 1 12281
= 12282 12308
= 12244 1
+ 10498 12041
+ 10498 12043
= 12312 1
+ 51 12041
+ 51 12043
= 12315 313
refl 12314
law 12317
subst 12316 12041 11918 12070 12318
= 12312 12074
refl 12311
law 12321
subst 12320 10498 51 10513 12322
subst 12313 12314 12188 12319 12323
spec 10520 11918 10521
subst 12310 12311 12188 12324 12325
refl 12280
law 12327
subst 12309 12241 12188 12326 12328
subst 12283 12284 12253 12307 12329
spec 8514 12188 12097
subst 12251 12280 12253 12330 12331
subst 12251 12253 12195 12278 12332
refl 12248
law 12334
subst 12250 12242 12195 12333 12335
+ 1 12245
= 12246 12337
refl 12243
law 12339
subst 12338 12241 12188 12326 12340
subst 12247 12248 12196 12336 12341
* 12190 1
+ 55 8512
= 12343 12344
spec 8515 313 8516
spec 12345 12188 12346
subst 12193 12243 12196 12342 12347
subst 12193 12196 11730 12240 12348
* 193 1
s 12350
* 12187 12351
* 12190 11720
= 12353 12343
= 11720 1
+ 11918 51
+ 11922 51
= 12357 1
+ 51 11714
+ 1 12359
spec 9835 11714 9837
+ 11714 51
+ 1 12362
+ 421 51
+ 5 12364
= 12365 8
= 11785 12122
spec 15 11714 1307
spec 12367 51 12368
refl 12363
law 12370
subst 12366 12362 12359 12369 12371
spec 11958 51 11959
subst 12358 12363 12360 12372 12373
subst 12358 12360 12188 12361 12374
s 11918
= 1 12357
+ 11918 0
s 12378
+ 11922 0
s 12380
= 12381 193
add0 11918
law 12383
refl 12379
law 12385
subst 12382 12378 11918 12384 12386
addS 11918 0
law 12388
subst 12358 12379 12376 12387 12389
refl 12356
law 12391
subst 12377 12356 12376 12390 12392
= 11720 193
= 11719 1
* 313 1
* 8511 5
= 12397 1
+ 55 11714
+ 244 421
= 12400 12122
refl 12399
law 12402
subst 12401 55 1 8909 12403
spec 8514 1 12097
subst 12398 12399 11918 12404 12405
= 11719 64
refl 12350
law 12408
subst 12407 193 313 10984 12409
subst 12395 12396 11918 12406 12410
refl 12351
law 12412
subst 12394 12350 11918 12411 12413
subst 12355 12376 12356 12393 12414
subst 12355 12356 12188 12375 12415
refl 12352
law 12417
subst 12354 12351 12188 12416 12418
* 1 11720
= 11721 12420
s 193
= 5221 1
+ 313 51
+ 8511 51
= 12425 1
+ 51 10965
+ 51 10933
= 12428 313
refl 12427
law 12430
subst 12429 10965 313 10967 12431
spec 10382 51 10961
subst 12426 12427 12187 12432 12433
s 313
= 1 12425
+ 313 0
s 12437
+ 8511 0
s 12439
= 12440 193
add0 313
law 12442
refl 12438
law 12444
subst 12441 12437 313 12443 12445
addS 313 0
law 12447
subst 12426 12438 12435 12446 12448
refl 12424
law 12450
subst 12436 12424 12435 12449 12451
= 5221 193
refl 12422
law 12454
subst 12453 193 313 10984 12455
subst 12423 12435 12424 12452 12456
subst 12423 12424 12187 12434 12457
* 12422 12351
refl 12459
law 12460
subst 12421 12422 12187 12458 12461
subst 11722 12352 12189 12419 12462
subst 11722 12189 11730 12349 12463
subst 11722 11730 11733 12186 12464
subst 11717 193 5 11718 12465
mp 11710 11711 12466
intro 12467
mp 11707 1307 12468
intro 12469
gen 12470
mp 196 11701 12471
intro 12472
dne 12473
intro 12474
gen 12475
mp 429 11699 12476
intro 12477
spec 198 1 1307
spec 1366 1 1367
mp 326 12480 1307
subst 2843 1 0 1307 3021
mp 1364 12481 12482
intro 12483
mp 192 12479 12484
intro 12485
gen 12486
mp 420 12478 12487
intro 12488
imp 407 89
all 12490
= 6957 17
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
imp 691 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
* 193 5
spec 397 12502 1307
spec 12501 17 12503
imp 699 89
all 12505
imp 12506 89
spec 12505 1 1307
imp 6964 699
* 459 1
+ 12510 5
= 12511 590
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
imp 4693 12516
imp 12517 89
imp 12518 4702
all 12519
= 400 597
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
imp 268 12525
imp 12526 89
= 597 270
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
imp 268 12532
imp 12533 89
imp 12527 12534
all 12535
all 12536
spec 411 112 1307
spec 12537 17 12538
spec 12520 5 12539
spec 12509 1 12540
mp 407 12541 1307
mp 277 12508 12542
intro 12543
mp 12507 1307 12544
intro 12545
gen 12546
mp 12491 12504 12547
intro 12548
dne 12549
gen 12550
gen 12551
gen 12552
mp 418 12489 12553
intro 12554
mp 406 1307 7103
intro 12556
dne 12557
mp 268 1307 12558
mp 404 1307 1307
intro 12560
intro 12561
mp 406 1307 12562
intro 12563
dne 12564
spec 542 1 1307
= 1 7116
subst 12567 400 127 1307 7124
subst 3358 400 270 7125 12568
mp 271 12566 12569
intro 12570
mp 544 1307 12571
intro 12572
gen 12573
mp 403 12565 12574
intro 12575
dne 12576
mp 274 12559 12577
intro 12578
intro 12579
gen 12580
gen 12581
gen 12582
gen 12583
mp 412 12555 12584
intro 12585
= 386 168
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 384 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 396 12596
all 12597
= 7 168
imp 12599 89
all 12600
imp 12601 89
+ 979 5
= 12603 0
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
imp 12602 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
ind 396
+ 58 0
= 12615 0
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 317 12620
imp 12621 89
spec 12611 0 1307
mp 317 1307 10902
* 193 0
+ 12625 0
= 12626 0
spec 12617 0 1307
* 6 0
+ 12629 0
= 12630 1
mul0 193
law 12632
add0 12625
law 12634
subst 12631 12625 0 12633 12635
mp 12627 12628 12636
intro 12637
mp 12619 12624 12638
intro 12639
mp 12622 12623 12640
intro 12641
mp 12613 12614 12642
+ 646 5
= 12644 380
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
imp 10000 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
mp 390 1307 1307
intro 12655
intro 12656
mp 392 1307 12657
intro 12658
dne 12659
+ 3780 5
= 12661 636
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
imp 10091 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
= 6 380
imp 12672 89
= 4916 636
imp 12674 89
all 12675
imp 12676 89
+ 646 168
= 12678 380
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12677 12683
imp 12684 89
spec 12669 6 1307
imp 10932 89
= 4921 5
imp 12688 89
all 12689
imp 12690 89
imp 12687 12691
imp 4172 12692
spec 210 6 1307
spec 12693 380 12694
mp 6285 12695 1307
mp 12673 12696 1307
mp 12677 1307 12697
+ 385 6
= 12699 168
spec 12680 1 1307
+ 643 168
= 12702 1
s 386
s 7146
= 12705 193
refl 12704
law 12707
subst 12706 386 17 1307 12708
addS 385 5
law 12710
subst 12703 12704 168 12709 12711
mp 12700 12701 12712
intro 12713
mp 12682 12698 12714
intro 12715
mp 12685 12686 12716
intro 12717
mp 12671 1307 12718
intro 12719
+ 646 0
= 12721 380
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
imp 3919 12726
imp 12727 89
spec 12669 0 1307
spec 317 112 1307
mp 3919 1307 12730
* 380 193
+ 12732 0
= 12733 168
spec 12723 193 1307
+ 7576 0
= 12736 1
+ 385 380
= 7421 1
+ 64 1
+ 64 168
= 12740 12741
= 1 636
= 1 168
refl 6
law 12745
subst 12744 6 380 1307 12746
refl 380
law 12748
subst 12743 380 6 12747 12749
+ 58 6
refl 12751
law 12752
subst 12742 6 380 12750 12753
subst 12739 12699 168 12712 12754
mulS 380 1
law 12756
add0 12732
law 12758
subst 12737 12732 12738 12757 12759
subst 12737 12738 168 12755 12760
mp 12734 12735 12761
intro 12762
mp 12725 12731 12763
intro 12764
mp 12728 12729 12765
intro 12766
mp 12671 1307 12767
intro 12768
mp 12673 12720 12769
intro 12770
dne 12771
mp 12671 1307 12772
intro 12773
gen 12774
mp 389 12660 12775
intro 12776
dne 12777
intro 12778
mp 392 1307 7311
intro 12780
dne 12781
mp 384 12779 12782
mp 12654 1307 12783
intro 12784
gen 12785
mp 395 1307 12786
intro 12787
dne 12788
intro 12789
gen 12790
mp 12598 12643 12791
gen 12792
mp 398 12586 12793
intro 12794
= 8 380
imp 12796 89
all 12797
imp 12798 89
imp 12799 365
imp 326 12800
all 12801
imp 12802 369
imp 12803 89
imp 12804 89
imp 326 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 377 12810
all 12811
imp 216 89
all 12813
imp 12814 89
imp 12815 365
imp 326 12816
all 12817
imp 12818 200
imp 12819 89
imp 12820 89
imp 326 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
ind 377
= 59 168
imp 12828 89
all 12829
imp 12830 89
imp 12815 12831
imp 326 12832
all 12833
imp 102 89
imp 12834 12835
imp 12836 89
imp 12837 89
imp 317 12838
imp 12839 89
spec 12824 193 1307
= 313 0
imp 12842 89
all 12843
imp 12844 89
spec 181 0 1307
imp 108 326
imp 322 12847
all 12848
spec 125 51 1307
spec 12849 1 12850
spec 12848 0 12851
mp 326 12852 1307
mp 12815 12853 1307
mp 12845 12846 12854
intro 12855
dne 12856
intro 12857
intro 12858
gen 12859
mp 12834 1307 12860
mp 102 12861 6939
intro 12862
mp 12837 12624 12863
intro 12864
mp 12840 12841 12865
intro 12866
mp 12826 12827 12867
= 8 636
imp 12869 89
all 12870
imp 12871 89
imp 12872 365
imp 326 12873
all 12874
imp 710 89
imp 12875 12876
imp 12877 89
imp 12878 89
imp 326 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
* 5 168
= 313 12885
imp 12886 89
all 12887
imp 12888 89
* 17 380
= 59 12890
imp 12891 89
all 12892
imp 12893 89
imp 12799 12894
imp 326 12895
all 12896
= 113 12885
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
imp 12897 12902
imp 12903 89
imp 12904 89
imp 12889 12905
imp 12906 89
spec 12882 12164 1307
= 313 168
imp 12909 89
all 12910
imp 12911 89
spec 333 1 1307
spec 332 6 12913
mp 326 12914 1307
spec 317 5 1307
mp 12912 12915 12916
mp 12889 1307 12917
imp 12744 89
= 70 112
imp 12920 89
all 12921
imp 12922 89
= 70 148
imp 12924 89
all 12925
imp 12926 89
imp 12923 12927
spec 346 1 1307
spec 345 5 12929
spec 12928 168 12930
imp 445 494
imp 326 12932
spec 12933 1 1307
mp 326 12934 1307
spec 348 17 10215
spec 209 168 10213
mp 12799 12937 1307
mp 12919 12938 1307
mp 384 12936 12939
mp 361 12935 12940
mp 365 12931 12941
mp 12894 1307 12942
intro 12943
= 64 12885
spec 12892 5 1307
= 10336 12890
subst 2843 1 168 1307 3021
* 1 380
= 385 12949
spec 66 168 1307
spec 12950 5 12951
subst 12947 168 1 12948 12952
mp 12945 12946 12953
intro 12954
mp 12894 1307 12955
intro 12956
mp 12919 12944 12957
intro 12958
dne 12959
intro 12960
intro 12961
gen 12962
mp 12897 1307 12963
= 8 12885
imp 12965 89
all 12966
imp 12967 89
spec 6071 1 6072
spec 7819 12164 12969
mp 121 12970 1307
spec 356 1 1307
spec 355 6 12972
mp 12912 12973 12916
mp 12968 12971 12974
mp 12901 12964 12975
intro 12976
mp 12904 12918 12977
intro 12978
mp 12907 12908 12979
intro 12980
intro 12981
mp 121 1307 1307
intro 12983
intro 12984
mp 370 1307 12985
intro 12986
dne 12987
mp 121 12982 12988
intro 12989
mp 368 1307 1307
intro 12991
intro 12992
mp 370 1307 12993
intro 12994
dne 12995
mp 368 12990 12996
intro 12997
mp 371 1307 1307
intro 12999
intro 13000
mp 373 1307 13001
intro 13002
dne 13003
mp 371 12998 13004
intro 13005
mp 373 1307 6242
intro 13007
dne 13008
mp 326 13006 13009
intro 13010
mp 374 13011 1307
mp 12884 1307 13012
intro 13013
gen 13014
mp 376 1307 13015
intro 13016
dne 13017
intro 13018
gen 13019
mp 12812 12868 13020
gen 13021
mp 379 12795 13022
intro 13023
+ 8346 1
= 13025 69
imp 13026 89
all 13027
imp 13028 89
= 25 8346
imp 13030 89
all 13031
imp 13032 89
= 113 9190
imp 13034 89
all 13035
imp 13036 89
+ 9190 1
= 13038 5
imp 13039 89
all 13040
imp 13041 89
imp 13042 121
imp 13037 13043
spec 7820 8343 7821
spec 13044 59 13045
= 5 8343
imp 2842 121
spec 110 5 1307
spec 13048 8343 13049
= 1 8346
refl 8343
law 13052
subst 13051 8343 5 8369 13053
mp 13047 13050 13054
mp 13033 13046 13055
= 13038 148
imp 13057 89
all 13058
imp 13059 89
imp 326 13060
imp 10022 13061
= 147 9201
imp 13063 89
all 13064
imp 13065 89
imp 108 13066
imp 7870 13067
all 13068
= 5804 112
imp 13070 89
all 13071
imp 13072 89
+ 1527 1
= 13074 148
imp 13075 89
all 13076
imp 13077 89
imp 108 13078
imp 13073 13079
all 13080
all 13081
spec 157 5 1307
spec 13082 5 13083
spec 13069 51 13084
spec 13062 1 13085
mp 6277 13086 6279
mp 326 13087 1307
mp 13029 13056 13088
intro 13089
gen 13090
gen 13091
mp 357 13024 13092
intro 13093
+ 10935 1
= 13095 10933
imp 13096 89
all 13097
imp 13098 89
= 9068 18
imp 13100 89
all 13101
imp 13102 89
imp 13103 7817
all 13104
spec 166 5 1307
spec 13105 1 13106
spec 164 51 13107
= 169 10933
imp 13109 89
all 13110
imp 13111 89
= 13095 168
imp 13113 89
all 13114
imp 13115 89
+ 9352 1
= 13117 380
imp 13118 89
all 13119
imp 13120 89
= 13117 5
imp 13122 89
all 13123
imp 13124 89
imp 4172 13125
imp 13121 13126
+ 8523 1
= 13128 17
imp 13129 89
all 13130
imp 13131 89
= 13128 5
imp 13133 89
all 13134
imp 13135 89
imp 108 13136
imp 13132 13137
all 13138
spec 125 10933 1307
spec 13139 6 13140
spec 13127 10965 13141
= 10933 6
imp 10937 13125
spec 110 10933 1307
spec 13144 6 13145
subst 12744 6 8511 10954 12746
subst 10937 8511 6 13147 10934
mp 13143 13146 13148
mp 13116 13142 13149
= 7 10933
imp 13151 89
all 13152
imp 13153 89
= 740 168
imp 13155 89
all 13156
imp 13157 89
imp 186 4172
imp 13158 13159
spec 4185 193 4186
spec 13160 10965 13161
mp 173 13162 1307
= 193 10965
imp 10964 186
spec 110 193 1307
spec 13165 10965 13166
subst 10968 10965 313 10967 10982
subst 10964 313 10965 13168 10984
mp 13164 13167 13169
mp 13154 13163 13170
mp 13112 13150 13171
mp 13099 13108 13172
intro 13173
gen 13174
gen 13175
mp 350 13094 13176
intro 13177
= 8851 430
imp 13179 89
all 13180
imp 13181 89
* 112 64
= 13183 69
spec 13180 64 1307
* 127 1522
= 13186 1
* 335 5
* 9201 17
= 13189 10336
refl 13188
law 13191
subst 13190 335 17 1307 13192
= 1 13189
spec 9708 1 9709
spec 9236 5 13195
subst 13194 13188 13183 13196 13192
subst 13187 13188 69 13193 13197
mp 13184 13185 13198
intro 13199
mp 13182 1307 13200
intro 13201
gen 13202
mp 338 1307 13203
intro 13204
dne 13205
intro 13206
gen 13207
gen 13208
gen 13209
mp 347 13178 13210
intro 13211
+ 10498 1
= 13213 69
imp 13214 89
all 13215
imp 13216 89
= 313 10498
imp 13218 89
all 13219
imp 13220 89
= 13213 5
imp 13222 89
all 13223
imp 13224 89
imp 13225 326
imp 13221 13226
spec 12849 10498 12850
spec 13227 59 13228
= 51 10498
= 51 1
imp 13231 326
spec 110 51 1307
spec 13232 10498 13233
= 1 10498
refl 10498
law 13236
subst 13235 10498 51 10513 13237
mp 13230 13234 13238
mp 13221 13229 13239
= 13213 148
imp 13241 89
all 13242
imp 13243 89
imp 326 13244
imp 571 13245
= 7881 9201
imp 13247 89
all 13248
imp 13249 89
imp 108 13250
imp 441 13251
all 13252
spec 7896 5 7897
spec 13253 51 13254
spec 13246 1 13255
mp 322 13256 1307
mp 326 13257 1307
mp 13217 13240 13258
intro 13259
intro 13260
gen 13261
gen 13262
mp 334 13212 13263
intro 13264
imp 97 317
spec 175 0 1307
spec 13266 1 13267
mp 97 13268 9982
gen 13269
mp 318 13265 13270
intro 13271
= 51 251
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
imp 249 13277
imp 13278 89
= 51 270
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 268 13284
imp 13285 89
= 51 289
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
imp 287 13291
imp 13292 89
imp 13286 13293
imp 262 13294
all 13295
all 13296
imp 13279 89
imp 13297 13298
imp 13299 89
imp 13300 89
imp 13279 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
spec 310 51 1307
s 10498
= 243 13308
imp 13309 89
all 13310
imp 13311 89
* 1 13308
+ 13313 51
= 51 13314
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 13312 13319
imp 13320 89
* 168 51
s 13322
= 7 13323
imp 13324 89
all 13325
imp 13326 89
* 1 13323
+ 13328 5
= 51 13329
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
imp 13327 13334
imp 13335 89
* 281 51
s 13337
= 280 13338
imp 13339 89
all 13340
imp 13341 89
* 1 13338
+ 13343 278
= 51 13344
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 13342 13349
imp 13350 89
imp 13336 13351
imp 262 13352
all 13353
all 13354
imp 13321 89
imp 13355 13356
imp 13357 89
imp 13358 89
imp 13321 13359
imp 13360 89
spec 13304 51 1307
+ 242 0
= 13363 13308
spec 13310 0 1307
= 13363 1
+ 51 51
= 1 13308
= 13308 1
= 1 13367
= 13367 1
+ 51 0
s 13372
= 13373 193
add0 51
law 13375
refl 13373
law 13377
subst 13374 13372 51 13376 13378
addS 51 0
law 13380
subst 13371 13373 242 13379 13381
refl 13367
law 13383
subst 13370 13367 242 13382 13384
= 13308 193
refl 13308
law 13387
subst 13386 10498 51 10513 13388
subst 13369 242 13367 13385 13389
subst 13368 13308 13367 13390 13388
+ 13367 0
add0 13367
law 13393
= 13363 10970
refl 13363
law 13396
subst 13395 242 13367 13385 13397
subst 13366 13392 13367 13394 13398
subst 13366 13367 13308 13391 13399
mp 13364 13365 13400
intro 13401
mp 13312 1307 13402
* 0 13308
+ 13404 51
= 51 13405
spec 13316 0 1307
= 1 13405
= 13405 1
+ 0 51
spec 3 51 1307
= 13405 10965
= 13404 1
* 0 13367
spec 49 13367 1307
= 13404 48
refl 13404
law 13417
subst 13416 13308 13367 13390 13418
subst 13413 13414 0 13415 13419
refl 13405
law 13421
subst 13412 13404 0 13420 13422
subst 13409 13410 51 13411 13423
subst 13408 13405 51 13424 13422
mp 13406 13407 13425
intro 13426
mp 13318 13403 13427
intro 13428
mp 13321 1307 13429
mp 13355 1307 6341
mp 13321 13431 13429
intro 13432
mp 13358 13430 13433
intro 13434
mp 13361 13362 13435
intro 13436
mp 13306 13307 13437
intro 13438
mp 312 13272 13439
intro 13440
mp 186 1307 7657
intro 13442
dne 13443
intro 13444
gen 13445
gen 13446
mp 241 13441 13447
intro 13448
imp 2843 89
spec 209 5 10213
imp 369 361
spec 206 5 1307
spec 13452 1 13453
mp 200 13454 1307
mp 204 13451 13455
spec 13048 1 13049
subst 2843 1 5 1307 3021
mp 104 13457 13458
mp 108 1307 13459
intro 13460
mp 13450 13456 13461
intro 13462
gen 13463
gen 13464
mp 237 13449 13465
intro 13466
imp 117 89
= 221 220
* 112 193
= 220 13470
= 17 112
imp 13471 13472
imp 2845 13473
= 13470 221
= 112 5
imp 13475 13476
imp 7817 13477
all 13478
spec 226 5 1307
spec 13479 17 13480
spec 13474 1 13481
imp 12876 445
spec 206 17 1307
spec 13483 5 13484
mp 13468 13485 1307
mp 457 13482 13486
* 112 6
= 1 13488
refl 220
law 13490
subst 13489 220 221 1307 13491
mp 13469 13487 13492
subst 3908 5 17 13493 3910
mp 37 1307 13494
intro 13495
= 13470 220
imp 13497 1351
imp 132 13498
* 127 193
= 13500 221
= 127 5
imp 13501 13502
imp 6068 13503
all 13504
spec 226 17 1307
spec 13505 5 13506
spec 13499 1 13507
mp 117 13508 1307
mp 222 13509 1307
mp 37 1307 13510
intro 13511
mp 13468 13496 13512
intro 13513
dne 13514
intro 13515
gen 13516
gen 13517
gen 13518
mp 230 13467 13519
intro 13520
= 12164 0
= 127 128
= 1 8529
refl 9356
law 13525
subst 13524 9356 112 9360 13526
subst 13523 0 1 12482 13527
subst 1513 113 17 1307 13528
intro 13529
= 12740 0
= 9019 0
imp 13532 191
spec 218 64 1307
spec 13533 1 13534
+ 1522 5
= 13536 1
= 1 12885
mulS 1 5
law 13539
refl 12164
law 13541
subst 13538 12164 12740 13540 13542
subst 13537 12164 0 1307 13543
mp 13531 13535 13544
mp 191 13530 13545
intro 13546
+ 13488 12164
+ 13488 0
= 13548 13549
+ 1 12885
= 13551 10970
= 12885 0
imp 13552 13553
+ 1 12890
= 13555 13
= 12890 5
imp 13556 13557
all 13558
spec 46 12164 1307
spec 13559 0 13560
spec 13554 13488 13561
* 127 168
+ 13563 12885
= 13564 1
* 113 6
* 5883 168
= 13567 1
* 17 6
* 112 168
= 13570 1
+ 13563 0
= 1 13572
add0 13488
law 13574
refl 13549
law 13576
subst 13573 13549 13488 13575 13577
= 1 13563
refl 13488
law 13580
subst 13579 13488 13569 1307 13581
subst 13571 13488 13549 13578 13582
* 1 168
= 13567 13584
refl 13566
law 13586
subst 13585 113 17 1307 13587
subst 13568 13569 13549 13583 13588
+ 8978 112
+ 64 13590
+ 1 13591
= 1 13567
* 6078 8511
+ 5 127
* 13595 10917
= 13596 1
+ 1 64
+ 13598 13590
+ 11197 1
+ 5 9019
= 13600 13601
spec 22 64 8292
spec 13602 13590 13603
* 1 8511
* 112 8511
+ 13605 13606
* 5 10917
* 127 10917
+ 13608 13609
= 13610 1
+ 13598 13606
+ 11197 13609
= 13613 13600
= 13609 1
+ 112 8978
spec 8748 8978 8749
+ 9190 148
* 127 51
+ 13619 146
= 13620 1
+ 112 148
+ 127 146
= 13623 128
refl 13622
law 13625
subst 13624 148 8978 9733 13626
= 13620 11507
spec 53 112 1307
refl 13618
law 13630
subst 13628 9190 112 13629 13631
subst 13621 13622 13616 13627 13632
* 127 313
+ 13619 8851
= 13634 13635
spec 11275 51 11276
spec 13636 5 13637
subst 13615 13618 13616 13633 13638
subst 13615 13616 13590 13617 13639
refl 13612
law 13641
subst 13614 13606 13590 13640 13642
+ 1 13609
= 13610 13644
= 13608 1
+ 52 64
+ 8343 1522
+ 1 1522
= 13648 13649
refl 13647
law 13651
subst 13650 52 1 8405 13652
spec 8412 5 8413
subst 13646 13647 13598 13653 13654
refl 13607
law 13656
subst 13645 13605 13598 13655 13657
subst 13611 13612 13599 13643 13658
* 13595 1
+ 59 8851
= 13660 13661
spec 79 112 8423
spec 13662 8511 13663
subst 13597 13607 13599 13659 13664
subst 13597 13599 13592 13604 13665
* 6078 6
* 13595 168
= 13668 13660
refl 13667
law 13670
subst 13669 6 8511 10954 13671
spec 8748 1 8749
subst 13585 113 6078 13673 13587
subst 13568 13667 13594 13672 13674
subst 13568 13594 13592 13666 13675
subst 13593 13566 13592 13676 13587
+ 13590 13598
+ 9001 127
+ 13679 11197
= 13680 1
+ 64 112
+ 1 13682
+ 8978 13683
+ 1522 127
+ 5 13685
+ 9001 13686
= 13687 1
+ 8978 13682
+ 1 13689
+ 9001 13685
+ 5 13691
= 13692 8
+ 9001 9019
+ 1522 10368
= 13694 13695
spec 11399 64 11400
spec 13696 112 13697
refl 13690
law 13699
subst 13693 13689 13591 13698 13700
spec 11399 1 11400
spec 10370 13682 13702
subst 13688 13690 13592 13701 13703
+ 112 13598
+ 8978 13705
+ 127 11197
+ 9001 13707
= 13708 10368
= 13707 1
+ 112 64
+ 1 13711
+ 127 1522
+ 5 13713
= 13714 8
spec 8748 64 8749
refl 13712
law 13717
subst 13715 13711 13682 13716 13718
spec 8770 64 8771
subst 13710 13712 13683 13719 13720
refl 13706
law 13722
subst 13709 13705 13683 13721 13723
+ 13679 1
+ 9001 128
= 13725 13726
+ 9116 5
+ 13728 1
= 13729 11395
all 13730
spec 23 8978 1307
spec 13731 112 13732
spec 13727 13598 13733
subst 13681 13706 13684 13724 13734
subst 13681 13684 13592 13704 13735
+ 13590 12164
+ 13679 12885
= 13738 13725
= 12885 1
= 12885 59
subst 13741 6 8511 10954 13542
subst 13740 13605 13598 13655 13742
refl 13737
law 13744
subst 13739 12164 13598 13743 13745
= 13564 13551
= 13563 1
= 13563 8851
subst 13749 6 8511 10954 13581
subst 13748 13606 13590 13640 13750
refl 13548
law 13752
subst 13747 13488 13590 13751 13753
subst 13565 13737 13678 13746 13754
subst 13565 13678 13592 13736 13755
subst 13565 13592 13566 13677 13756
subst 13565 13566 13549 13589 13757
mp 13550 13562 13758
mp 13522 13547 13759
mp 1351 1307 13760
intro 13761
gen 13762
mp 116 1307 13763
intro 13764
dne 13765
intro 13766
intro 13767
gen 13768
gen 13769
gen 13770
mp 227 13521 13771
intro 13772
+ 5 193
= 13774 0
= 193 0
imp 13775 13776
imp 217 13777
all 13778
= 10970 0
= 0 0
imp 13780 13781
ind 217
refl 0
law 13784
intro 13785
mp 13782 13783 13786
= 9 0
nz 8
law 13789
s 18
= 13791 1
+ 17 6
= 1 13793
addS 5 1
law 13795
refl 13774
law 13797
subst 13794 13774 9 13796 13798
subst 13792 13774 0 1307 13799
mp 13788 13790 13800
intro 13801
dne 13802
intro 13803
intro 13804
gen 13805
mp 13779 13787 13806
gen 13807
mp 219 13773 13808
intro 13809
spec 4185 1 4186
spec 9976 5 13811
spec 5202 1 5203
mp 108 13813 1307
mp 187 13814 1307
mp 186 13812 13815
mp 204 13816 1307
mp 6322 6323 13817
intro 13818
dne 13819
intro 13820
intro 13821
gen 13822
gen 13823
mp 215 13810 13824
intro 13825
mp 192 12479 1307
spec 1303 1 1307
+ 636 5
= 13829 1
= 1 133
refl 135
law 13832
subst 13831 135 17 1307 13833
subst 3794 17 135 13834 3802
= 13829 128
+ 51 6078
+ 112 193
+ 127 6
= 1 13839
= 13839 1
+ 112 313
+ 127 8511
= 13843 1
+ 51 113
+ 51 5883
= 13846 313
refl 13845
law 13848
subst 13847 113 6078 13673 13849
+ 127 313
+ 51 128
= 13851 13852
spec 8760 51 8761
spec 13853 1 13854
subst 13844 13845 13837 13850 13855
= 13839 128
refl 13838
law 13858
subst 13857 193 313 10984 13859
subst 13841 13842 13837 13856 13860
subst 13840 13838 13837 13861 13859
+ 9145 1
+ 8492 5
= 13864 1
+ 8492 1
= 13866 13852
spec 10383 112 10384
spec 13867 1 13868
subst 13865 13845 13837 13850 13869
= 13829 13
refl 740
law 13872
subst 13871 380 9145 9370 13873
subst 13830 13863 13837 13870 13874
subst 13830 13837 13838 13862 13875
subst 13836 193 5 11718 13876
subst 13830 135 17 13835 13877
mp 1264 13828 13878
intro 13879
mp 1305 1307 13880
intro 13881
gen 13882
mp 196 13827 13883
intro 13884
dne 13885
mp 1267 1307 13886
intro 13887
= 112 113
= 1 9356
refl 10940
law 13891
subst 13890 10940 17 11345 13892
subst 13889 0 1 12482 13893
subst 4469 25 5 1307 13894
mp 37 1307 13895
intro 13896
dne 13897
mp 1267 1307 13898
intro 13899
mp 192 13888 13900
intro 13901
dne 13902
mp 1267 1307 13903
intro 13904
gen 13905
mp 107 1307 13906
intro 13907
dne 13908
intro 13909
intro 13910
gen 13911
gen 13912
mp 211 13826 13913
intro 13914
= 8 168
imp 13916 89
all 13917
imp 13918 89
imp 238 13919
all 13920
imp 206 13921
all 13922
imp 97 89
imp 13924 12815
all 13925
ind 206
mp 97 1307 9982
intro 13928
dne 13929
intro 13930
gen 13931
mp 13926 13927 13932
= 25 380
imp 13934 89
all 13935
imp 13936 89
spec 175 1 1307
spec 174 17 13938
spec 13483 1 1307
= 637 6
imp 13941 89
all 13942
imp 13943 89
imp 710 13944
spec 175 17 1307
spec 13945 1 13946
mp 121 13947 1307
subst 4182 193 5 11718 13948
mp 1267 1307 13949
intro 13950
mp 369 13940 13951
mp 361 13939 13952
subst 12872 193 5 11718 13953
mp 13937 1307 13954
intro 13955
gen 13956
mp 196 13827 13957
intro 13958
dne 13959
mp 13919 1307 13960
intro 13961
spec 97 6 1307
subst 12799 0 1 12482 13963
mp 13919 1307 13964
intro 13965
mp 192 13962 13966
intro 13967
dne 13968
intro 13969
gen 13970
intro 13971
gen 13972
mp 13923 13933 13973
mp 207 13915 13974
intro 13975
imp 13776 89
= 6 193
imp 13978 89
all 13979
imp 13980 89
imp 13977 13981
imp 198 13982
all 13983
imp 13781 89
= 0 193
imp 13986 89
all 13987
imp 13988 89
imp 13985 13989
ind 198
mp 13781 1307 13785
intro 13992
dne 13993
intro 13994
mp 13990 13991 13995
= 193 193
spec 13979 1 1307
refl 193
law 13999
mp 13997 13998 14000
intro 14001
intro 14002
intro 14003
gen 14004
mp 13984 13996 14005
mp 199 13976 14006
intro 14007
mp 186 13812 1307
spec 110 1 1307
spec 109 5 14010
subst 3908 5 1 1307 3910
mp 2843 14011 14012
mp 204 14009 14013
mp 6322 6323 14014
intro 14015
intro 14016
gen 14017
gen 14018
mp 190 14008 14019
intro 14020
nz 1
law 14022
= 13774 10938
+ 1 6
= 14025 10970
= 6 0
imp 14026 14027
+ 1 168
= 14029 13
= 168 5
imp 14030 14031
all 14032
spec 46 193 1307
spec 14033 0 14034
spec 14028 5 14035
= 13793 1
= 1 10940
refl 10938
law 14039
subst 14038 10938 5 10944 14040
subst 10916 5 10938 14041 1307
+ 17 8511
= 14043 1
+ 17 313
= 14045 10926
spec 8601 51 8602
spec 14046 1 14047
subst 14044 9834 10913 10924 14048
= 13793 25
subst 14050 193 313 10984 13798
subst 14037 9833 10913 14049 14051
subst 14037 10913 7 10959 14052
subst 14037 7 10938 14042 14053
mp 14024 14036 14054
mp 13776 14023 14055
mp 89 1307 14056
intro 14057
gen 14058
mp 179 1307 14059
intro 14060
dne 14061
intro 14062
gen 14063
mp 182 14021 14064
intro 14065
spec 13156 1 1307
+ 380 5
= 14068 193
= 1 135
refl 25
law 14071
subst 14070 25 5 1307 14072
subst 3908 5 25 14073 3910
= 14068 1
+ 51 42
s 25
s 135
= 1 14078
= 14078 1
+ 42 51
+ 5 112
+ 14082 51
= 14083 1
+ 1 10917
spec 9835 17 9837
+ 1 10935
+ 5 9352
= 14088 8
refl 14087
law 14090
subst 14089 10935 10917 11340 14091
+ 14082 1
= 14093 8599
spec 22 17 8292
spec 14094 51 14095
subst 14084 14087 14085 14092 14096
subst 14084 14085 14076 14086 14097
s 42
= 1 14083
+ 42 0
s 14101
+ 14082 0
s 14103
= 14104 193
add0 42
law 14106
refl 14102
law 14108
subst 14105 14101 42 14107 14109
addS 42 0
law 14111
subst 14084 14102 14099 14110 14112
refl 14081
law 14114
subst 14100 14081 14099 14113 14115
= 14078 193
spec 6079 1 6080
refl 14077
law 14119
subst 14117 25 42 14118 14120
subst 14080 14099 14081 14116 14121
subst 14080 14081 14076 14098 14122
subst 14079 14077 14076 14123 14120
+ 9145 5
= 14125 1
+ 51 135
= 14127 313
refl 10926
law 14129
subst 14128 25 42 14118 14130
= 13863 13845
spec 10383 17 10384
spec 14132 1 14133
subst 14126 10926 14076 14131 14134
= 14068 13
refl 169
law 14137
subst 14136 168 10917 11355 14138
subst 14075 10925 14076 14135 14139
subst 14075 14076 14077 14124 14140
subst 14069 25 5 14074 14141
mp 170 14067 14142
intro 14143
mp 13158 1307 14144
intro 14145
gen 14146
mp 107 1307 14147
intro 14148
dne 14149
intro 14150
gen 14151
gen 14152
mp 176 14066 14153
intro 14154
spec 130 1 1307
+ 113 5
= 14157 18
= 9068 113
= 5883 112
imp 14159 14160
= 5756 8
= 5755 5
imp 14162 14163
all 14164
spec 40 113 1307
spec 14165 17 14166
spec 14161 5 14167
+ 5883 17
= 14169 1
+ 1 14082
+ 133 5
= 1 14172
= 14172 1
+ 17 127
+ 14175 5
= 14176 1
+ 5 6078
spec 32 112 8617
+ 17 5883
= 14180 25
refl 8599
law 14182
subst 14181 113 6078 13673 14183
+ 14175 1
+ 17 128
= 14185 14186
spec 8250 112 8251
spec 14187 1 14188
subst 14177 8599 14178 14184 14189
subst 14177 14178 14171 14179 14190
= 14172 13
spec 8748 5 8749
refl 159
law 14194
subst 14192 135 14082 14193 14195
subst 14174 14093 14171 14191 14196
subst 14173 159 14171 14197 14195
+ 6078 5
+ 13595 17
= 14200 1
+ 1 135
+ 5 133
= 14203 8
refl 14202
law 14205
subst 14204 135 14082 14193 14206
+ 13595 1
= 14208 8769
spec 22 112 8292
spec 14209 5 14210
subst 14201 14202 14171 14207 14211
= 14169 42
refl 14157
law 14214
subst 14213 113 6078 13673 14215
subst 14170 14199 14171 14212 14216
subst 14170 14171 159 14198 14217
subst 14170 159 18 1307 14218
mp 14158 14168 14219
mp 114 14156 14220
intro 14221
mp 132 1307 14222
intro 14223
gen 14224
mp 162 1307 14225
intro 14226
dne 14227
intro 14228
gen 14229
gen 14230
gen 14231
mp 167 14155 14232
intro 14233
* 446 112
+ 14235 1
= 14236 146
imp 14237 89
all 14238
imp 14239 89
* 590 127
+ 14241 1
= 14242 14235
imp 14243 89
all 14244
imp 14245 89
+ 8978 8851
+ 14235 14247
= 14248 146
spec 14244 14247 1307
+ 9001 64
+ 14241 14251
= 14252 1556
= 1 8141
refl 553
law 14255
subst 14254 553 127 1307 14256
subst 3285 127 553 14257 3449
* 8141 5
+ 9001 14259
+ 14241 14260
* 8141 1
= 14261 14262
= 1 5883
refl 113
law 14265
subst 14264 113 17 1307 14266
subst 3794 17 113 14267 3802
= 14261 1
+ 8978 9116
+ 3217 14270
+ 64 14271
* 553 113
* 8141 5883
= 1 14274
= 14274 1
+ 5 446
* 14277 6078
+ 17 590
* 14279 13595
= 14280 1
+ 64 8978
+ 3217 9116
+ 14282 14283
+ 1522 9001
* 127 590
+ 2767 14286
+ 14285 14287
= 14288 1
+ 8978 14283
+ 64 14290
+ 9001 14287
+ 1522 14292
= 14293 9019
+ 9001 8220
+ 2767 10368
= 14295 14296
spec 11399 3217 11400
spec 14297 9116 14298
refl 14291
law 14300
subst 14294 14290 14271 14299 14301
+ 14285 1
= 14303 13695
spec 9136 8978 9137
spec 14304 14283 14305
subst 14289 14291 14272 14302 14306
* 5 6078
* 446 6078
+ 14308 14309
* 17 13595
* 590 13595
+ 14311 14312
= 14313 1
+ 14282 14309
+ 14285 14312
= 14316 14303
= 14312 1
+ 8508 14235
+ 2775 14241
= 14320 1
+ 3217 14235
+ 2767 14241
= 14323 8220
spec 1533 112 1534
refl 14322
law 14326
subst 14324 14235 9116 14325 14327
+ 1 14241
= 14320 14329
refl 14319
law 14331
subst 14330 8508 3217 8833 14332
subst 14321 14322 14283 14328 14333
* 590 8
+ 2775 1505
= 14335 14336
* 597 8
+ 1566 1504
= 14338 14339
all 14340
spec 74 446 1307
spec 14341 1 14342
spec 14337 112 14343
subst 14318 14319 14283 14334 14344
refl 14315
law 14346
subst 14317 14309 14283 14345 14347
+ 1 14312
= 14313 14349
= 14311 1
+ 59 8978
+ 69 9001
= 14353 11219
refl 14352
law 14355
subst 14354 59 64 10428 14356
spec 8360 1 8361
spec 72 112 14358
subst 14351 14352 14282 14357 14359
refl 14310
law 14361
subst 14350 14308 14282 14360 14362
subst 14314 14315 14284 14348 14363
* 14279 1
+ 70 1505
= 14365 14366
* 135 1
+ 335 59
= 14368 14369
all 14370
spec 80 5 1307
spec 14371 446 14372
spec 14367 6078 14373
subst 14281 14310 14284 14364 14374
subst 14281 14284 14272 14307 14375
* 14277 113
* 14279 5883
= 14378 14365
refl 14377
law 14380
subst 14379 113 6078 13673 14381
* 1 5883
= 14274 14383
spec 8454 5 8455
refl 14273
law 14386
subst 14384 553 14277 14385 14387
subst 14276 14377 14278 14382 14388
subst 14276 14278 14272 14376 14389
subst 14275 14273 14272 14390 14387
+ 3217 8978
+ 64 14392
+ 9116 14393
+ 2767 9001
+ 1522 14395
+ 14286 14396
= 14397 1
+ 9116 14392
+ 64 14399
+ 14286 14395
+ 1522 14401
= 14402 9019
= 14401 1
+ 9116 8978
+ 3217 14405
+ 14286 9001
+ 2767 14407
= 14408 8220
+ 14286 1
+ 1 14286
= 14410 14411
spec 15 9116 1307
spec 14412 8978 14413
refl 14406
law 14415
subst 14409 14405 14270 14414 14416
+ 14286 8220
+ 2767 14410
= 14418 14419
* 446 597
+ 14421 8
+ 14421 1
+ 5 14423
= 14422 14424
all 14425
spec 34 9116 1307
spec 14426 3217 14427
spec 14420 8978 14428
subst 14404 14406 14271 14417 14429
refl 14400
law 14431
subst 14403 14399 14271 14430 14432
+ 14286 9019
+ 1522 14410
= 14434 14435
spec 14426 64 14427
spec 14436 14392 14437
subst 14398 14400 14272 14433 14438
* 553 1
+ 8978 14440
+ 9116 14441
+ 14286 14260
= 14443 14410
= 14260 1
+ 64 3217
+ 8978 14446
+ 1522 2767
+ 9001 14448
= 14449 1
+ 8978 3217
+ 64 14451
+ 9001 2767
+ 1522 14453
= 14454 9019
spec 11220 3217 11221
refl 14452
law 14457
subst 14455 14451 14392 14456 14458
spec 13696 3217 13697
subst 14450 14452 14393 14459 14460
= 14260 10368
= 14259 1
* 14277 1
* 14279 5
= 14465 1
+ 59 8508
+ 69 2775
= 14468 1
+ 64 8508
+ 1522 2775
= 14471 9019
refl 14470
law 14473
subst 14472 8508 3217 8833 14474
= 14468 8837
refl 14467
law 14477
subst 14476 59 64 10428 14478
subst 14469 14470 14446 14475 14479
spec 14367 1 14373
subst 14466 14467 14446 14480 14481
= 14259 64
refl 14440
law 14484
subst 14483 553 14277 14385 14485
subst 14463 14464 14446 14482 14486
refl 14441
law 14488
subst 14462 14440 14446 14487 14489
subst 14445 14447 14393 14461 14490
refl 14442
law 14492
subst 14444 14441 14393 14491 14493
+ 1 14260
= 14261 14495
+ 14235 14441
refl 14497
law 14498
subst 14496 14235 9116 14325 14499
subst 14269 14442 14394 14494 14500
subst 14269 14394 14272 14439 14501
subst 14269 14272 14273 14391 14502
subst 14263 113 17 14268 14503
subst 14253 553 127 14258 14504
mp 14249 14250 14505
intro 14506
mp 14246 1307 14507
intro 14508
gen 14509
mp 116 1307 14510
intro 14511
dne 14512
mp 14240 1307 14513
intro 14514
gen 14515
mp 131 1307 14516
intro 14517
dne 14518
intro 14519
intro 14520
gen 14521
gen 14522
gen 14523
gen 14524
mp 158 14234 14525
intro 14526
+ 1177 1
= 14528 133
imp 14529 89
all 14530
imp 14531 89
+ 590 127
+ 14533 1
= 14534 1177
imp 14535 89
all 14536
imp 14537 89
+ 1177 8
= 14539 133
spec 14536 8 1307
+ 14533 18
= 14542 6078
+ 8141 1
= 14542 14544
= 14542 1
+ 112 446
+ 5 14547
+ 1 14548
+ 553 113
+ 8141 5883
= 1 14551
= 14551 1
+ 14277 6078
+ 14279 13595
= 14555 1
+ 1 14547
+ 5 14557
spec 32 14547 8617
+ 446 6078
+ 5 14560
+ 590 13595
+ 17 14562
= 14563 25
= 14562 1
+ 1 1177
+ 5 14533
= 14567 8
spec 8454 112 8455
refl 14566
law 14570
subst 14568 1177 14547 14569 14571
+ 590 8
+ 5 1030
= 14573 14574
+ 597 8
+ 5 4156
= 14576 14577
all 14578
spec 34 446 1307
spec 14579 1 14580
spec 14575 112 14581
subst 14565 14566 14557 14572 14582
refl 14561
law 14584
subst 14564 14560 14557 14583 14585
+ 14279 1
+ 17 1030
= 14587 14588
spec 8250 446 8251
spec 14589 6078 14590
subst 14556 14561 14558 14586 14591
subst 14556 14558 14549 14559 14592
+ 14277 113
+ 14279 5883
= 14595 14587
refl 14594
law 14597
subst 14596 113 6078 13673 14598
+ 1 5883
= 14551 14600
refl 14550
law 14602
subst 14601 553 14277 14385 14603
subst 14553 14594 14554 14599 14604
subst 14553 14554 14549 14593 14605
subst 14552 14550 14549 14606 14603
+ 14547 13
+ 127 590
+ 14609 8301
= 14610 1
+ 1 14277
+ 112 14612
+ 5 14279
+ 127 14614
= 14615 1
+ 112 14277
+ 1 14617
+ 127 14279
+ 5 14619
= 14620 8
+ 127 25
= 14622 14186
spec 8760 5 8761
spec 14623 446 14624
refl 14618
law 14626
subst 14621 14617 14548 14625 14627
spec 8770 14277 8771
subst 14616 14618 14549 14628 14629
+ 446 13
+ 112 14631
+ 590 8301
+ 127 14633
= 14634 128
= 14633 1
+ 1 553
+ 5 8141
= 14638 8
refl 14637
law 14640
subst 14639 553 14277 14385 14641
spec 14575 5 14581
subst 14636 14637 14612 14642 14643
refl 14632
law 14645
subst 14635 14631 14612 14644 14646
+ 14609 1
+ 127 1030
= 14648 14649
+ 553 1
= 14651 8757
all 14652
spec 23 112 1307
spec 14653 446 14654
spec 14650 13 14655
subst 14611 14632 14613 14647 14656
subst 14611 14613 14549 14630 14657
+ 14547 8
+ 14609 18
= 14660 14648
refl 14659
law 14662
subst 14661 8 13 8559 14663
+ 1 18
= 14542 14665
refl 14539
law 14667
subst 14666 1177 14547 14569 14668
subst 14546 14659 14608 14664 14669
subst 14546 14608 14549 14658 14670
subst 14546 14549 14550 14607 14671
subst 14545 113 17 14268 14672
subst 14543 553 127 14258 14673
mp 14540 14541 14674
intro 14675
mp 14538 1307 14676
intro 14677
gen 14678
mp 116 1307 14679
intro 14680
dne 14681
mp 14532 1307 14682
intro 14683
gen 14684
mp 131 1307 14685
intro 14686
dne 14687
intro 14688
intro 14689
gen 14690
gen 14691
gen 14692
gen 14693
mp 145 14527 14694
intro 14695
= 8768 17
spec 13071 8 1307
+ 446 18
= 14699 1
= 14699 13
= 1 5755
subst 14702 5883 112 1307 5890
refl 112
law 14704
subst 10169 112 5883 14703 14705
+ 1 13595
+ 5755 5
= 1 14708
= 14708 1
+ 6075 5
= 14711 1
+ 5 3424
spec 32 127 8617
+ 17 553
= 14715 25
spec 8524 1 8525
refl 8769
law 14718
subst 14716 128 3424 14717 14719
+ 6075 1
+ 17 5804
= 14721 14722
spec 8250 127 8251
spec 14723 1 14724
subst 14712 8769 14713 14720 14725
subst 14712 14713 14707 14714 14726
= 14708 13
spec 8524 5 8525
refl 9068
law 14730
subst 14728 5883 13595 14729 14731
subst 14710 14208 14707 14727 14732
subst 14709 9068 14707 14733 14731
+ 127 13
+ 446 8301
= 14736 1
+ 5 5755
= 14738 8
refl 14600
law 14740
subst 14739 5883 13595 14729 14741
all 14575
spec 34 127 1307
spec 14743 1 14744
spec 8759 5 14745
subst 14737 14600 14707 14742 14746
= 14699 5804
refl 8768
law 14749
subst 14748 8 13 8559 14750
subst 14700 14735 14707 14747 14751
subst 14700 14707 9068 14734 14752
subst 14701 5883 112 14706 14753
subst 14700 113 17 14268 14754
mp 14697 14698 14755
intro 14756
mp 13073 1307 14757
intro 14758
gen 14759
mp 116 1307 14760
intro 14761
dne 14762
mp 7817 1307 14763
intro 14764
gen 14765
mp 116 1307 14766
intro 14767
dne 14768
intro 14769
intro 14770
gen 14771
gen 14772
gen 14773
mp 126 14696 14774
intro 14775
= 10938 1
spec 106 0 1307
= 10940 1
subst 14779 5 1 1307 10944
mp 14777 14778 14780
intro 14781
intro 14782
gen 14783
gen 14784
mp 111 14776 14785
intro 14786
= 10965 193
spec 100 51 1307
= 1 6
subst 14790 193 313 10984 14000
subst 10969 313 193 14791 10967
mp 14788 14789 14792
intro 14793
gen 14794
mp 103 14787 14795
intro 14796
spec 95 1 1307
spec 3 1 1307
mp 3 14798 14799
intro 14800
gen 14801
mp 98 14797 14802
intro 14803
= 10970 1
spec 90 0 1307
mp 14805 14806 10974
intro 14807
gen 14808
mp 93 14804 14809
intro 14810
* 69 193
* 17 221
= 14812 14813
imp 84 14814
all 14815
* 59 0
* 1 0
* 5 14818
= 14817 14819
ind 84
* 69 0
= 14822 1
* 5 0
* 17 0
= 14825 70
= 1 14824
mul0 1
law 14828
refl 14818
law 14830
subst 14827 14818 0 14829 14831
refl 14824
law 14833
subst 14826 0 14818 14832 14834
= 1 14825
mul0 5
law 14837
subst 14836 14824 0 14838 14834
subst 1364 14824 14819 14835 14839
mul0 59
law 14841
subst 14823 0 14819 14840 14842
mp 14820 14821 14843
* 430 6
= 14845 1
+ 82 69
* 430 5
+ 14848 430
= 14849 1
+ 83 69
+ 11641 430
= 14852 1
+ 59 5
* 17 14854
+ 69 17
* 112 14856
= 14857 335
= 1 13569
mulS 5 1
law 14860
refl 221
law 14862
subst 14859 221 14854 14861 14863
refl 14855
law 14865
subst 14858 14854 221 14864 14866
= 1 14857
+ 69 1
* 112 14869
+ 11641 335
= 14870 14871
spec 9204 59 9205
spec 14872 5 14873
subst 14868 14855 14851 14874 14866
subst 14853 14855 14813 14867 14875
= 14849 10722
refl 14847
law 14878
subst 14877 82 83 1307 14879
subst 14850 14851 14813 14876 14880
mulS 69 1
law 14882
subst 14846 14847 14813 14881 14883
intro 14884
gen 14885
mp 14816 14844 14886
gen 14887
gen 14888
mp 87 14811 14889
intro 14890
+ 112 17
* 14892 5
= 14893 1
* 1 18
* 5 14892
= 14896 1
+ 10336 64
+ 8978 1522
= 14899 1
+ 70 64
+ 148 1522
+ 148 1
= 14902 14903
spec 66 1 1307
spec 65 5 14905
refl 14901
law 14907
subst 14904 64 59 14906 14908
= 14899 13649
spec 65 17 14905
refl 14898
law 14912
subst 14910 10336 70 14911 14913
subst 14900 14901 77 14909 14914
* 5 113
+ 8978 59
= 14916 14917
spec 73 17 8397
spec 14918 5 14919
subst 14897 14898 77 14915 14920
* 14892 1
* 1 14892
= 14922 14923
spec 66 18 1307
spec 14924 1 14925
subst 14894 14895 77 14921 14926
gen 14927
gen 14928
gen 14929
mp 81 14891 14930
intro 14931
* 17 13774
+ 69 220
= 14933 14934
imp 72 14935
all 14936
* 5 10970
+ 59 14824
= 14938 14939
ind 72
* 17 10938
= 14942 1
= 69 1
+ 59 0
+ 69 0
= 14946 14869
refl 14945
law 14948
subst 14947 0 14824 14839 14949
= 1 14946
add0 59
law 14952
subst 14951 14945 59 14953 14949
subst 14944 14945 14939 14950 14954
= 14942 70
refl 14938
law 14957
subst 14956 10970 1 10974 14958
subst 14943 59 14939 14955 14959
mp 14940 14941 14960
* 112 13793
= 14962 1
* 17 9
* 112 13791
= 14965 1
+ 68 17
* 112 18
+ 14968 112
= 14969 1
+ 71 17
+ 430 148
+ 14972 112
= 14973 1
+ 70 17
+ 69 14975
+ 148 112
+ 430 14977
+ 430 1
= 14978 14979
mulS 17 1
law 14981
subst 13489 220 14975 14982 13491
refl 14976
law 14984
subst 14980 14975 220 14983 14985
+ 14972 1
+ 430 14903
= 14987 14988
+ 3097 5
+ 14990 1
+ 3097 8
= 14991 14992
all 14993
spec 23 69 1307
spec 14994 70 14995
spec 14989 17 14996
subst 14974 14976 14934 14986 14997
= 14969 6078
refl 14967
law 15000
subst 14999 68 71 1307 15001
subst 14970 14971 14934 14998 15002
mulS 17 8
law 15004
subst 14966 14967 14934 15003 15005
= 14962 335
refl 14933
law 15008
subst 15007 13774 9 13796 15009
subst 14963 14964 14934 15006 15010
intro 15011
gen 15012
mp 14937 14961 15013
gen 15014
gen 15015
mp 75 14932 15016
intro 15017
= 221 12502
imp 65 15019
all 15020
= 14818 48
ind 65
= 14824 1
* 0 5
= 1 15025
spec 49 1 1307
refl 48
law 15028
subst 15026 48 0 15027 15029
subst 15024 0 48 15030 14829
mp 15022 15023 15031
= 13569 1
= 14856 1
+ 64 5
= 1 5218
spec 62 1 1307
spec 61 5 15037
refl 12502
law 15039
subst 15036 12502 15035 15038 15040
= 14856 42
refl 14854
law 15043
subst 15042 59 64 1307 15044
subst 15034 15035 12502 15041 15045
subst 15033 14854 12502 15046 14861
intro 15047
gen 15048
mp 15021 15032 15049
gen 15050
mp 67 15018 15051
intro 15052
* 6 193
+ 221 193
= 15054 15055
imp 61 15056
all 15057
+ 14818 0
= 12625 15059
ind 61
= 12629 1
+ 14824 0
= 1 15063
add0 14818
law 15065
refl 15059
law 15067
subst 15064 15059 14818 15066 15068
subst 1364 14818 15059 15069 14832
subst 15062 0 15059 15070 12633
mp 15060 15061 15071
* 168 6
= 15073 1
+ 278 168
= 15075 1
+ 60 6
+ 69 5
+ 15078 168
= 15079 1
+ 60 5
s 15081
+ 15078 17
s 15083
= 15084 1
+ 14854 1
s 15086
+ 14856 5
s 15088
= 15089 1
+ 14854 193
+ 14856 6
= 15092 14025
refl 15091
law 15094
subst 15093 14854 221 14864 15095
= 1 15092
addS 14854 1
law 15098
subst 15097 15091 15087 15099 15095
subst 15090 15091 15055 15096 15100
= 15084 193
+ 15078 1
+ 14869 5
= 15103 15104
+ 523 1
+ 14979 5
= 15106 15107
all 15108
spec 29 59 1307
spec 15109 1 15110
spec 15105 5 15111
refl 15082
law 15113
subst 15102 15081 15086 15112 15114
subst 15085 15087 15055 15101 15115
addS 60 5
law 15117
subst 15080 15082 15055 15116 15118
= 15075 14029
subst 15120 58 60 1307 12753
subst 15076 15077 15055 15119 15121
mulS 6 1
law 15123
subst 15074 12751 15055 15122 15124
intro 15125
gen 15126
mp 15058 15072 15127
gen 15128
mp 63 15053 15129
intro 15130
* 51 193
= 15132 193
imp 56 15133
all 15134
* 51 0
= 15136 0
ind 56
mul0 51
law 15139
mp 15137 15138 15140
* 51 6
= 15142 1
+ 55 51
+ 244 51
= 15145 1
+ 55 0
s 15147
+ 244 0
s 15149
= 15150 1
s 55
= 245 193
refl 15152
law 15154
subst 15153 55 1 1307 15155
= 15150 193
add0 55
law 15158
refl 15148
law 15160
subst 15157 15147 55 15159 15161
subst 15151 15152 193 15156 15162
addS 55 0
law 15164
subst 15146 15148 193 15163 15165
mulS 51 1
law 15167
subst 15143 15144 193 15166 15168
intro 15169
gen 15170
mp 15135 15141 15171
mp 57 15131 15172
intro 15173
= 8343 1
+ 14818 1
+ 14824 5
= 15177 1
= 15177 13
refl 15176
law 15180
subst 15179 14818 0 14829 15181
subst 15178 2 1 14799 15182
mulS 1 0
law 15184
subst 15175 15176 1 15183 15185
gen 15186
mp 54 15174 15187
intro 15188
* 0 193
= 15190 0
imp 49 15191
all 15192
* 0 0
= 15194 0
ind 49
mul0 0
law 15197
mp 15195 15196 15198
* 0 6
= 15200 1
+ 48 0
+ 15025 0
= 15203 1
add0 48
law 15205
subst 15204 48 0 1307 15206
mulS 0 1
law 15208
subst 15201 15202 0 15207 15209
intro 15210
gen 15211
mp 15193 15199 15212
mp 50 15189 15213
intro 15214
= 113 25
imp 15216 1351
= 128 8
imp 15218 13502
all 15219
spec 40 17 1307
spec 15220 5 15221
spec 15217 1 15222
= 135 1
= 14082 1
spec 14 5 10966
subst 15225 13 8 15226 1307
subst 15224 42 8 15227 14118
mp 36 15223 15228
intro 15229
gen 15230
gen 15231
gen 15232
mp 47 15215 15233
intro 15234
+ 17 193
= 15236 13774
imp 15237 37
imp 38 15238
all 15239
= 10938 10970
imp 15241 104
ind 38
subst 14779 10970 1 10974 1307
subst 2842 10938 1 15244 14041
intro 15245
mp 15242 15243 15246
= 14077 9
inj 25 8
law 15249
+ 112 6
= 15251 1
subst 15252 13774 9 13796 1307
= 1 15251
addS 17 1
law 15255
refl 15236
law 15257
subst 15254 15236 14077 15256 15258
subst 14080 15236 9 15253 15259
mp 15248 15250 15260
mp 36 1307 15261
intro 15262
intro 15263
gen 15264
mp 15240 15247 15265
gen 15266
gen 15267
mp 41 15235 15268
intro 15269
+ 112 18
= 15271 1
+ 14892 5
= 15273 1
+ 8301 1
+ 17 112
+ 15276 1
= 15277 9046
spec 8250 17 8251
spec 15278 1 15279
= 15273 13
spec 6079 5 6080
refl 19
law 15283
subst 15281 18 8301 15282 15284
subst 15274 15275 31 15280 15285
= 1 15273
+ 14892 1
= 15288 9045
spec 9070 5 9071
spec 15289 1 15290
subst 15287 19 20 15291 15284
subst 15272 19 31 15286 15292
gen 15293
gen 15294
gen 15295
mp 35 15270 15296
intro 15297
+ 17 13
+ 135 17
= 1 15300
spec 9070 1 9071
spec 8249 5 15302
refl 26
law 15304
subst 15301 26 15299 15303 15305
= 15271 113
refl 20
law 15308
subst 15307 8 13 8559 15309
subst 15272 15299 26 15306 15310
subst 15274 20 26 15311 15291
gen 15312
gen 15313
gen 15314
mp 30 15298 15315
intro 15316
+ 18 193
+ 17 13774
= 15318 15319
imp 21 15320
all 15321
+ 8 0
+ 5 10970
= 15323 15324
ind 21
+ 18 0
= 15327 1
= 18 25
= 1 10938
refl 10970
law 15331
subst 15330 10970 1 10974 15332
refl 8
law 15334
subst 15329 1 10970 15333 15335
add0 8
law 15337
subst 15328 8 15324 15336 15338
mp 15325 15326 15339
+ 14892 6
= 15341 1
s 19
s 15273
= 15344 1
s 20
s 15271
= 15347 1
+ 17 9
+ 112 13791
= 15350 113
refl 15349
law 15352
subst 15351 9 13774 13799 15353
= 1 15350
addS 17 8
law 15356
subst 15355 15349 15346 15357 15353
subst 15348 15349 15319 15354 15358
= 15344 193
refl 15343
law 15361
subst 15360 19 20 1307 15362
subst 15345 15346 15319 15359 15363
addS 18 1
law 15365
subst 15342 15343 15319 15364 15366
intro 15367
gen 15368
mp 15322 15340 15369
gen 15370
gen 15371
mp 24 15317 15372
intro 15373
= 13774 10908
imp 14 15375
all 15376
= 10970 2
ind 14
+ 0 5
= 1 15380
refl 2
law 15382
subst 15381 2 1 14799 15383
subst 14777 1 2 15384 10974
mp 15378 15379 15385
s 13
= 1 10911
spec 11 1 1307
spec 10 5 15389
subst 15388 10908 15387 15390 10986
= 13791 193
refl 9
law 15393
subst 15392 8 13 1307 15394
subst 13792 15387 10908 15391 15395
subst 14037 9 10908 15396 13796
intro 15397
gen 15398
mp 15377 15386 15399
gen 15400
mp 16 15374 15401
intro 15402
+ 6 193
s 13774
= 15404 15405
imp 10 15406
all 15407
+ 193 0
= 15409 10971
ind 10
+ 6 0
= 15412 1
subst 13978 1 10970 15333 14000
add0 193
law 15415
subst 15413 193 10971 15414 15416
mp 15410 15411 15417
+ 168 6
= 15419 1
s 7
s 10914
= 15422 1
s 9
s 13791
= 15425 193
refl 15424
law 15427
subst 15426 9 13774 13799 15428
= 15422 193
refl 15421
law 15431
subst 15430 7 9 1307 15432
subst 15423 15424 15405 15429 15433
addS 6 1
law 15435
subst 15420 15421 15405 15434 15436
intro 15437
gen 15438
mp 15408 15418 15439
gen 15440
mp 12 15403 15441
intro 15442
+ 0 193
= 15444 193
imp 3 15445
all 15446
+ 0 0
= 15448 0
ind 3
add0 0
law 15451
mp 15449 15450 15452
+ 0 6
= 15454 1
s 2
s 15380
= 15457 193
refl 15456
law 15459
subst 15458 2 1 1307 15460
addS 0 1
law 15462
subst 15455 15456 193 15461 15463
intro 15464
gen 15465
mp 15447 15453 15466
mp 4 15443 15467"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (n2 = n3))))))) :=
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
