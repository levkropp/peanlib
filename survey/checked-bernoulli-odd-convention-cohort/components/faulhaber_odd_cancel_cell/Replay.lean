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
all 233
= 10 20
imp 235 5
all 236
imp 237 5
* 41 20
s 239
= 49 240
imp 241 5
all 242
imp 243 5
v n7
* 1 240
+ 246 25
= 245 247
imp 248 5
all 249
imp 250 5
imp 251 5
imp 244 252
imp 253 5
v n13
* 128 255
s 256
= 42 257
imp 258 5
all 259
imp 260 5
v n14
* 1 257
+ 263 0
= 262 264
imp 265 5
all 266
imp 267 5
imp 268 5
imp 261 269
imp 270 5
* 128 43
s 272
= 49 273
imp 274 5
all 275
imp 276 5
v n12
* 1 273
+ 279 25
= 278 280
imp 281 5
all 282
imp 283 5
imp 284 5
imp 277 285
imp 286 5
+ 1 1
= 56 288
imp 289 5
all 290
imp 291 5
= 0 25
imp 292 293
imp 292 5
= 0 1
imp 295 296
imp 297 5
imp 294 298
imp 299 5
imp 300 5
imp 287 301
imp 302 5
imp 303 5
imp 271 304
imp 305 5
imp 306 5
all 307
imp 308 5
imp 309 5
all 310
imp 311 5
imp 254 312
imp 162 313
all 314
all 315
* 9 56
s 317
= 42 318
imp 319 5
all 320
imp 321 5
* 1 318
+ 323 0
= 18 324
imp 325 5
all 326
imp 327 5
imp 328 5
imp 322 329
imp 330 5
* 9 245
s 332
= 49 333
imp 334 5
all 335
imp 336 5
* 1 333
+ 338 25
= 130 339
imp 340 5
all 341
imp 342 5
imp 343 5
imp 337 344
imp 345 5
= 3 288
imp 347 5
all 348
imp 349 5
imp 350 5
= 25 1
imp 351 352
imp 346 353
imp 331 354
imp 316 355
imp 238 356
all 357
all 358
all 359
all 360
all 361
all 362
all 363
all 364
all 365
all 366
= 129 3
imp 368 5
all 369
imp 370 5
= 25 15
imp 371 372
+ 3 1
= 374 56
imp 375 5
all 376
imp 377 5
+ 20 3
= 379 245
= 42 278
imp 381 5
all 382
imp 383 5
imp 384 85
all 385
all 386
s 120
* 388 25
s 389
= 90 390
imp 391 5
all 392
imp 393 5
* 1 390
+ 395 18
= 0 396
imp 397 5
all 398
imp 399 5
imp 400 5
imp 394 401
imp 402 5
imp 403 5
imp 387 404
imp 405 5
imp 406 5
imp 40 407
imp 408 5
imp 409 5
all 410
imp 411 5
imp 412 5
all 413
imp 414 5
= 129 94
imp 416 5
all 417
imp 418 5
+ 99 56
= 0 420
imp 421 5
all 422
imp 423 5
imp 424 5
imp 419 425
imp 426 5
imp 427 5
imp 88 428
imp 429 5
imp 430 5
imp 40 431
imp 432 5
imp 433 5
all 434
imp 435 5
imp 436 5
all 437
imp 438 5
* 194 18
= 440 0
imp 441 5
imp 193 442
imp 443 5
imp 444 5
imp 439 445
imp 446 5
imp 447 5
imp 415 448
imp 449 5
imp 450 5
imp 380 451
imp 452 5
imp 453 5
all 454
imp 455 5
imp 456 5
all 457
imp 458 5
imp 459 5
all 460
imp 461 5
imp 462 5
all 463
imp 464 5
imp 378 465
imp 466 5
imp 373 467
imp 468 5
imp 371 16
imp 439 200
imp 471 5
imp 472 5
imp 415 473
imp 474 5
imp 475 5
imp 380 476
imp 477 5
imp 478 5
all 479
imp 480 5
imp 481 5
all 482
imp 483 5
imp 484 5
all 485
imp 486 5
imp 487 5
all 488
imp 489 5
imp 378 490
imp 491 5
imp 470 492
imp 493 5
imp 494 352
imp 469 495
all 496
all 497
all 498
all 499
s 245
+ 501 1
= 502 91
imp 503 5
all 504
imp 505 5
* 41 262
s 507
= 49 508
imp 509 5
all 510
imp 511 5
v n15
* 1 508
+ 514 25
= 513 515
imp 516 5
all 517
imp 518 5
imp 519 5
imp 512 520
imp 521 5
v n20
* 128 523
s 524
= 42 525
imp 526 5
all 527
imp 528 5
v n21
* 1 525
+ 531 0
= 530 532
imp 533 5
all 534
imp 535 5
imp 536 5
imp 529 537
imp 538 5
v n18
* 128 540
s 541
= 49 542
imp 543 5
all 544
imp 545 5
v n19
* 1 542
+ 548 25
= 547 549
imp 550 5
all 551
imp 552 5
imp 553 5
imp 546 554
imp 555 5
imp 556 301
imp 557 5
imp 558 5
imp 539 559
imp 560 5
imp 561 5
all 562
imp 563 5
imp 564 5
all 565
imp 566 5
imp 522 567
imp 47 568
all 569
all 570
* 41 278
s 572
= 49 573
imp 574 5
all 575
imp 576 5
* 1 573
+ 578 25
= 255 579
imp 580 5
all 581
imp 582 5
imp 583 5
imp 577 584
imp 585 5
= 42 542
imp 587 5
all 588
imp 589 5
+ 548 0
= 547 591
imp 592 5
all 593
imp 594 5
imp 595 5
imp 590 596
imp 597 5
= 49 525
imp 599 5
all 600
imp 601 5
+ 531 25
= 530 603
imp 604 5
all 605
imp 606 5
imp 607 5
imp 602 608
imp 609 5
imp 610 301
imp 611 5
imp 612 5
imp 598 613
imp 614 5
imp 615 5
all 616
imp 617 5
imp 618 5
all 619
imp 620 5
imp 586 621
imp 47 622
all 623
all 624
* 92 540
s 626
= 42 627
imp 628 5
all 629
imp 630 5
* 1 627
+ 632 0
= 547 633
imp 634 5
all 635
imp 636 5
imp 637 5
imp 631 638
imp 639 5
+ 388 1
= 641 91
imp 642 5
all 643
imp 644 5
imp 645 16
+ 91 1
= 647 120
imp 648 5
all 649
imp 650 5
+ 278 3
= 652 255
= 42 540
imp 654 5
all 655
imp 656 5
imp 657 85
all 658
all 659
v n16
s 661
* 662 25
s 663
= 90 664
imp 665 5
all 666
imp 667 5
* 1 664
+ 669 18
= 0 670
imp 671 5
all 672
imp 673 5
imp 674 5
imp 668 675
imp 676 5
imp 677 5
imp 660 678
imp 679 5
imp 680 5
imp 40 681
imp 682 5
imp 683 5
all 684
imp 685 5
imp 686 5
all 687
imp 688 5
v n17
= 42 690
imp 691 5
all 692
imp 693 5
imp 694 85
all 695
all 696
s 513
* 698 25
s 699
= 129 700
imp 701 5
all 702
imp 703 5
* 1 700
+ 705 56
= 0 706
imp 707 5
all 708
imp 709 5
imp 710 5
imp 704 711
imp 712 5
imp 713 5
imp 697 714
imp 715 5
imp 716 5
imp 40 717
imp 718 5
imp 719 5
all 720
imp 721 5
imp 722 5
all 723
imp 724 5
imp 725 200
imp 726 5
imp 727 5
imp 689 728
imp 729 5
imp 730 5
imp 653 731
imp 732 5
imp 733 5
all 734
imp 735 5
imp 736 5
all 737
imp 738 5
imp 739 5
all 740
imp 741 5
imp 742 5
all 743
imp 744 5
imp 651 745
imp 746 5
imp 646 747
imp 748 5
= 245 194
imp 750 5
imp 749 751
imp 752 5
imp 753 5
imp 640 754
imp 755 5
imp 756 5
all 757
imp 758 5
imp 759 5
all 760
imp 761 5
* 92 661
s 763
= 42 764
imp 765 5
all 766
imp 767 5
* 1 764
+ 769 0
= 690 770
imp 771 5
all 772
imp 773 5
imp 774 5
imp 768 775
imp 776 5
= 20 194
imp 778 5
imp 749 779
imp 780 5
imp 781 5
imp 777 782
imp 783 5
imp 784 5
all 785
imp 786 5
imp 787 5
all 788
imp 789 5
* 92 262
s 791
= 42 792
imp 793 5
all 794
imp 795 5
* 1 792
+ 797 0
= 513 798
imp 799 5
all 800
imp 801 5
imp 802 5
imp 796 803
imp 804 5
= 18 194
imp 806 5
imp 749 807
imp 808 5
imp 809 5
imp 805 810
imp 811 5
imp 812 5
all 813
imp 814 5
imp 815 5
all 816
imp 817 5
* 92 278
s 819
= 42 820
imp 821 5
all 822
imp 823 5
* 1 820
+ 825 0
= 255 826
imp 827 5
all 828
imp 829 5
imp 830 5
imp 824 831
imp 832 5
= 56 194
imp 834 5
imp 749 835
imp 836 5
imp 837 5
imp 833 838
imp 839 5
imp 840 5
all 841
imp 842 5
imp 843 5
all 844
imp 845 5
+ 245 1
= 847 130
imp 848 5
all 849
imp 850 5
= 245 288
imp 852 5
all 853
imp 854 5
imp 855 5
* 501 661
s 857
= 42 858
imp 859 5
all 860
imp 861 5
* 1 858
+ 863 0
= 690 864
imp 865 5
all 866
imp 867 5
imp 868 5
imp 862 869
imp 870 5
* 501 262
s 872
= 49 873
imp 874 5
all 875
imp 876 5
* 1 873
+ 878 25
= 513 879
imp 880 5
all 881
imp 882 5
imp 883 5
imp 877 884
imp 885 5
+ 18 0
+ 56 3
+ 888 15
= 887 889
imp 890 352
imp 886 891
imp 871 892
imp 856 893
imp 851 894
imp 846 895
imp 818 896
imp 790 897
imp 762 898
imp 625 899
imp 571 900
imp 506 901
all 902
all 903
all 904
all 905
all 906
all 907
all 908
all 909
all 910
all 911
all 912
all 913
all 914
all 915
all 916
all 917
all 918
imp 500 919
imp 367 920
imp 234 921"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 17
+ 122 1
+ 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 17
+ 135 1
* 101 5
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 17
+ 148 1
= 149 6
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 7 5
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 149 5
imp 163 83
all 164
imp 165 83
imp 93 83
imp 166 167
all 168
all 169
= 1 0
imp 171 83
s 1
= 5 173
imp 174 83
all 175
imp 176 83
imp 172 177
all 178
imp 97 83
= 8 17
imp 181 83
all 182
imp 183 83
imp 180 184
all 185
all 186
imp 167 166
imp 97 188
all 189
all 190
imp 184 93
imp 97 192
all 193
all 194
= 8 0
imp 196 171
all 197
all 198
* 17 173
* 5 173
= 200 201
imp 202 37
imp 106 203
all 204
all 205
all 206
all 203
all 208
all 209
= 7 17
imp 211 83
all 212
imp 213 83
imp 180 214
all 215
all 216
s 116
+ 218 1
v n5
s 220
= 219 221
imp 222 83
all 223
imp 224 83
* 218 5
+ 226 101
= 227 220
* 218 1
+ 229 17
= 230 220
imp 231 184
imp 228 232
imp 225 233
all 234
all 235
all 236
all 237
all 238
all 239
s 101
= 149 241
imp 242 83
all 243
imp 244 83
* 241 1
+ 246 17
= 247 116
imp 248 83
all 249
imp 250 83
imp 251 83
imp 245 252
imp 253 83
= 7 241
imp 255 83
all 256
imp 257 83
+ 246 5
= 259 116
imp 260 83
all 261
imp 262 83
imp 263 83
imp 258 264
imp 265 83
imp 266 93
imp 254 267
all 268
all 269
all 270
all 271
* 148 101
s 273
= 7 274
imp 275 83
all 276
imp 277 83
* 1 274
+ 279 5
= 116 280
imp 281 83
all 282
imp 283 83
imp 284 83
imp 278 285
imp 286 83
* 274 1
+ 288 5
= 289 116
imp 290 83
all 291
imp 292 83
imp 293 83
imp 278 294
imp 295 83
imp 287 296
all 297
all 298
all 299
all 300
* 241 116
s 302
= 149 303
imp 304 83
all 305
imp 306 83
* 1 303
+ 308 17
= 220 309
imp 310 83
all 311
imp 312 83
imp 313 83
imp 307 314
imp 315 83
= 7 303
imp 317 83
all 318
imp 319 83
+ 308 5
= 220 321
imp 322 83
all 323
imp 324 83
imp 325 83
imp 320 326
imp 327 83
imp 328 93
imp 316 329
all 330
all 331
all 332
all 333
all 334
+ 51 1
= 336 17
imp 337 83
all 338
imp 339 83
= 336 5
imp 341 83
all 342
imp 343 83
= 336 69
imp 345 83
all 346
imp 347 83
imp 344 348
imp 340 349
all 350
all 351
= 336 6
imp 353 83
all 354
imp 355 83
all 356
= 25 101
imp 358 83
all 359
imp 360 83
+ 241 1
= 362 17
imp 363 83
all 364
imp 365 83
imp 366 171
+ 220 101
v n6
= 368 369
s 51
+ 371 1
* 51 5
s 373
= 372 374
imp 375 83
all 376
imp 377 83
* 1 374
+ 379 51
= 17 380
imp 381 83
all 382
imp 383 83
imp 384 83
imp 378 385
imp 386 83
v n11
= 149 388
imp 389 83
all 390
imp 391 83
* 148 5
s 393
+ 394 1
s 148
* 396 101
s 397
= 395 398
imp 399 83
all 400
imp 401 83
* 1 398
+ 403 393
= 116 404
imp 405 83
all 406
imp 407 83
imp 408 83
imp 402 409
imp 410 83
imp 287 411
imp 392 412
all 413
all 414
+ 221 1
v n9
s 417
* 418 5
s 419
= 416 420
imp 421 83
all 422
imp 423 83
* 1 420
+ 425 220
= 17 426
imp 427 83
all 428
imp 429 83
imp 430 83
imp 424 431
imp 432 83
imp 433 83
imp 415 434
imp 435 83
imp 436 83
imp 387 437
imp 438 83
imp 439 83
all 440
imp 441 83
imp 442 83
all 443
imp 444 83
v n10
= 149 446
imp 447 83
all 448
imp 449 83
imp 450 412
all 451
all 452
v n8
s 454
* 455 5
s 456
= 219 457
imp 458 83
all 459
imp 460 83
* 1 457
+ 462 116
= 17 463
imp 464 83
all 465
imp 466 83
imp 467 83
imp 461 468
imp 469 83
imp 470 83
imp 453 471
imp 472 83
imp 473 83
imp 387 474
imp 475 83
imp 476 83
all 477
imp 478 83
imp 479 83
all 480
imp 481 83
= 149 454
imp 483 83
all 484
imp 485 83
imp 486 412
all 487
all 488
s 369
* 490 5
s 491
= 362 492
imp 493 83
all 494
imp 495 83
* 1 492
+ 497 101
= 17 498
imp 499 83
all 500
imp 501 83
imp 502 83
imp 496 503
imp 504 83
imp 505 83
imp 489 506
imp 507 83
imp 508 83
imp 387 509
imp 510 83
imp 511 83
all 512
imp 513 83
imp 514 83
all 515
imp 516 83
* 59 116
= 518 17
imp 519 83
imp 517 520
imp 521 83
imp 522 83
imp 482 523
imp 524 83
imp 525 83
imp 445 526
imp 527 83
imp 528 83
imp 370 529
imp 530 83
imp 531 83
all 532
imp 533 83
imp 534 83
all 535
imp 536 83
imp 537 83
all 538
imp 539 83
imp 540 83
all 541
imp 542 83
imp 361 543
imp 544 83
imp 367 545
imp 546 83
imp 547 344
imp 361 548
all 549
all 550
all 551
imp 552 552
= 362 369
imp 554 83
all 555
imp 556 83
* 148 369
s 558
= 7 559
imp 560 83
all 561
imp 562 83
v n7
* 1 559
+ 565 5
= 564 566
imp 567 83
all 568
imp 569 83
imp 570 83
imp 563 571
imp 572 83
v n13
* 218 574
s 575
= 149 576
imp 577 83
all 578
imp 579 83
v n14
* 1 576
+ 582 17
= 581 583
imp 584 83
all 585
imp 586 83
imp 587 83
imp 580 588
imp 589 83
* 218 388
s 591
= 7 592
imp 593 83
all 594
imp 595 83
v n12
* 1 592
+ 598 5
= 597 599
imp 600 83
all 601
imp 602 83
imp 603 83
imp 596 604
imp 605 83
+ 1 1
= 116 607
imp 608 83
all 609
imp 610 83
imp 611 37
imp 611 83
= 17 1
imp 613 614
imp 615 83
imp 612 616
imp 617 83
imp 618 83
imp 606 619
imp 620 83
imp 621 83
imp 590 622
imp 623 83
imp 624 83
all 625
imp 626 83
imp 627 83
all 628
imp 629 83
imp 573 630
imp 486 631
all 632
all 633
* 241 564
s 635
= 7 636
imp 637 83
all 638
imp 639 83
* 1 636
+ 641 5
= 454 642
imp 643 83
all 644
imp 645 83
imp 646 83
imp 640 647
imp 648 83
= 101 607
imp 650 83
all 651
imp 652 83
imp 653 83
imp 654 93
imp 649 655
imp 316 656
imp 634 657
imp 557 658
all 659
all 660
all 661
all 662
all 663
all 664
all 665
all 666
all 667
all 668
imp 669 669
= 219 101
imp 671 83
all 672
imp 673 83
= 5 0
imp 674 675
= 102 116
imp 677 83
all 678
imp 679 83
+ 369 101
= 681 564
= 149 597
imp 683 83
all 684
imp 685 83
imp 686 412
all 687
all 688
s 446
* 690 5
s 691
= 416 692
imp 693 83
all 694
imp 695 83
* 1 692
+ 697 220
= 17 698
imp 699 83
all 700
imp 701 83
imp 702 83
imp 696 703
imp 704 83
imp 705 83
imp 689 706
imp 707 83
imp 708 83
imp 387 709
imp 710 83
imp 711 83
all 712
imp 713 83
imp 714 83
all 715
imp 716 83
= 219 420
imp 718 83
all 719
imp 720 83
+ 425 116
= 17 722
imp 723 83
all 724
imp 725 83
imp 726 83
imp 721 727
imp 728 83
imp 729 83
imp 415 730
imp 731 83
imp 732 83
imp 387 733
imp 734 83
imp 735 83
all 736
imp 737 83
imp 738 83
all 739
imp 740 83
* 59 220
= 742 17
imp 743 83
imp 517 744
imp 745 83
imp 746 83
imp 741 747
imp 748 83
imp 749 83
imp 717 750
imp 751 83
imp 752 83
imp 682 753
imp 754 83
imp 755 83
all 756
imp 757 83
imp 758 83
all 759
imp 760 83
imp 761 83
all 762
imp 763 83
imp 764 83
all 765
imp 766 83
imp 680 767
imp 768 83
imp 676 769
imp 770 83
imp 674 171
imp 741 523
imp 773 83
imp 774 83
imp 717 775
imp 776 83
imp 777 83
imp 682 778
imp 779 83
imp 780 83
all 781
imp 782 83
imp 783 83
all 784
imp 785 83
imp 786 83
all 787
imp 788 83
imp 789 83
all 790
imp 791 83
imp 680 792
imp 793 83
imp 772 794
imp 795 83
imp 796 93
imp 771 797
all 798
all 799
all 800
all 801
imp 802 802
v n18
* 418 804
s 805
= 149 806
imp 807 83
all 808
imp 809 83
v n19
* 1 806
+ 812 17
= 811 813
imp 814 83
all 815
imp 816 83
imp 817 83
imp 810 818
imp 819 83
+ 690 1
= 821 417
imp 822 83
all 823
imp 824 83
imp 825 171
+ 417 1
= 827 446
imp 828 83
all 829
imp 830 83
+ 597 101
= 832 574
= 149 804
imp 834 83
all 835
imp 836 83
imp 837 412
all 838
all 839
v n16
s 841
* 842 5
s 843
= 416 844
imp 845 83
all 846
imp 847 83
* 1 844
+ 849 220
= 17 850
imp 851 83
all 852
imp 853 83
imp 854 83
imp 848 855
imp 856 83
imp 857 83
imp 840 858
imp 859 83
imp 860 83
imp 387 861
imp 862 83
imp 863 83
all 864
imp 865 83
imp 866 83
all 867
imp 868 83
v n17
= 149 870
imp 871 83
all 872
imp 873 83
imp 874 412
all 875
all 876
v n15
s 878
* 879 5
s 880
= 219 881
imp 882 83
all 883
imp 884 83
* 1 881
+ 886 116
= 17 887
imp 888 83
all 889
imp 890 83
imp 891 83
imp 885 892
imp 893 83
imp 894 83
imp 877 895
imp 896 83
imp 897 83
imp 387 898
imp 899 83
imp 900 83
all 901
imp 902 83
imp 903 83
all 904
imp 905 83
imp 906 523
imp 907 83
imp 908 83
imp 869 909
imp 910 83
imp 911 83
imp 833 912
imp 913 83
imp 914 83
all 915
imp 916 83
imp 917 83
all 918
imp 919 83
imp 920 83
all 921
imp 922 83
imp 923 83
all 924
imp 925 83
imp 831 926
imp 927 83
imp 826 928
imp 929 83
= 564 59
imp 931 83
imp 930 932
imp 933 83
imp 934 83
imp 820 935
imp 936 83
imp 937 83
all 938
imp 939 83
imp 940 83
all 941
hyp
= 101 17
s 388
* 945 804
s 946
= 149 947
imp 948 83
all 949
imp 950 83
* 1 947
+ 952 17
= 811 953
imp 954 83
all 955
imp 956 83
imp 957 83
imp 951 958
imp 959 83
s 597
+ 961 1
= 962 388
imp 963 83
all 964
imp 965 83
imp 966 171
+ 388 1
= 968 597
imp 969 83
all 970
imp 971 83
+ 581 101
= 973 878
v n20
= 149 975
imp 976 83
all 977
imp 978 83
imp 979 412
all 980
all 981
s 804
* 983 5
s 984
= 416 985
imp 986 83
all 987
imp 988 83
* 1 985
+ 990 220
= 17 991
imp 992 83
all 993
imp 994 83
imp 995 83
imp 989 996
imp 997 83
imp 998 83
imp 982 999
imp 1000 83
imp 1001 83
imp 387 1002
imp 1003 83
imp 1004 83
all 1005
imp 1006 83
imp 1007 83
all 1008
imp 1009 83
= 149 811
imp 1011 83
all 1012
imp 1013 83
imp 1014 412
all 1015
all 1016
s 870
* 1018 5
s 1019
= 219 1020
imp 1021 83
all 1022
imp 1023 83
* 1 1020
+ 1025 116
= 17 1026
imp 1027 83
all 1028
imp 1029 83
imp 1030 83
imp 1024 1031
imp 1032 83
imp 1033 83
imp 1017 1034
imp 1035 83
imp 1036 83
imp 387 1037
imp 1038 83
imp 1039 83
all 1040
imp 1041 83
imp 1042 83
all 1043
imp 1044 83
imp 1045 523
imp 1046 83
imp 1047 83
imp 1010 1048
imp 1049 83
imp 1050 83
imp 974 1051
imp 1052 83
imp 1053 83
all 1054
imp 1055 83
imp 1056 83
all 1057
imp 1058 83
imp 1059 83
all 1060
imp 1061 83
imp 1062 83
all 1063
imp 1064 83
imp 972 1065
imp 1066 83
imp 967 1067
imp 1068 83
= 454 59
imp 1070 83
imp 1069 1071
imp 1072 83
imp 1073 83
imp 960 1074
imp 1075 83
imp 1076 83
all 1077
imp 1078 83
imp 1079 83
all 1080
= 116 101
= 220 116
s 574
* 1084 804
s 1085
= 149 1086
imp 1087 83
all 1088
imp 1089 83
* 1 1086
+ 1091 17
= 811 1092
imp 1093 83
all 1094
imp 1095 83
imp 1096 83
imp 1090 1097
imp 1098 83
s 581
+ 1100 1
= 1101 574
imp 1102 83
all 1103
imp 1104 83
imp 1105 171
+ 574 1
= 1107 581
imp 1108 83
all 1109
imp 1110 83
+ 841 101
= 1112 870
v n22
= 149 1114
imp 1115 83
all 1116
imp 1117 83
imp 1118 412
all 1119
all 1120
s 975
* 1122 5
s 1123
= 416 1124
imp 1125 83
all 1126
imp 1127 83
* 1 1124
+ 1129 220
= 17 1130
imp 1131 83
all 1132
imp 1133 83
imp 1134 83
imp 1128 1135
imp 1136 83
imp 1137 83
imp 1121 1138
imp 1139 83
imp 1140 83
imp 387 1141
imp 1142 83
imp 1143 83
all 1144
imp 1145 83
imp 1146 83
all 1147
imp 1148 83
v n21
= 149 1150
imp 1151 83
all 1152
imp 1153 83
imp 1154 412
all 1155
all 1156
s 811
* 1158 5
s 1159
= 219 1160
imp 1161 83
all 1162
imp 1163 83
* 1 1160
+ 1165 116
= 17 1166
imp 1167 83
all 1168
imp 1169 83
imp 1170 83
imp 1164 1171
imp 1172 83
imp 1173 83
imp 1157 1174
imp 1175 83
imp 1176 83
imp 387 1177
imp 1178 83
imp 1179 83
all 1180
imp 1181 83
imp 1182 83
all 1183
imp 1184 83
imp 1185 523
imp 1186 83
imp 1187 83
imp 1149 1188
imp 1189 83
imp 1190 83
imp 1113 1191
imp 1192 83
imp 1193 83
all 1194
imp 1195 83
imp 1196 83
all 1197
imp 1198 83
imp 1199 83
all 1200
imp 1201 83
imp 1202 83
all 1203
imp 1204 83
imp 1111 1205
imp 1206 83
imp 1106 1207
imp 1208 83
= 417 59
imp 1210 83
imp 1209 1211
imp 1212 83
imp 1213 83
imp 1099 1214
imp 1215 83
imp 1216 83
all 1217
imp 1218 83
imp 1219 83
all 1220
= 369 220
= 564 369
* 879 804
s 1224
= 149 1225
imp 1226 83
all 1227
imp 1228 83
* 1 1225
+ 1230 17
= 811 1231
imp 1232 83
all 1233
imp 1234 83
imp 1235 83
imp 1229 1236
imp 1237 83
+ 842 1
= 1239 878
imp 1240 83
all 1241
imp 1242 83
imp 1243 171
+ 878 1
= 1245 841
imp 1246 83
all 1247
imp 1248 83
+ 804 101
= 1250 811
v n24
= 149 1252
imp 1253 83
all 1254
imp 1255 83
imp 1256 412
all 1257
all 1258
s 1114
* 1260 5
s 1261
= 416 1262
imp 1263 83
all 1264
imp 1265 83
* 1 1262
+ 1267 220
= 17 1268
imp 1269 83
all 1270
imp 1271 83
imp 1272 83
imp 1266 1273
imp 1274 83
imp 1275 83
imp 1259 1276
imp 1277 83
imp 1278 83
imp 387 1279
imp 1280 83
imp 1281 83
all 1282
imp 1283 83
imp 1284 83
all 1285
imp 1286 83
v n23
= 149 1288
imp 1289 83
all 1290
imp 1291 83
imp 1292 412
all 1293
all 1294
s 1150
* 1296 5
s 1297
= 219 1298
imp 1299 83
all 1300
imp 1301 83
* 1 1298
+ 1303 116
= 17 1304
imp 1305 83
all 1306
imp 1307 83
imp 1308 83
imp 1302 1309
imp 1310 83
imp 1311 83
imp 1295 1312
imp 1313 83
imp 1314 83
imp 387 1315
imp 1316 83
imp 1317 83
all 1318
imp 1319 83
imp 1320 83
all 1321
imp 1322 83
imp 1323 523
imp 1324 83
imp 1325 83
imp 1287 1326
imp 1327 83
imp 1328 83
imp 1251 1329
imp 1330 83
imp 1331 83
all 1332
imp 1333 83
imp 1334 83
all 1335
imp 1336 83
imp 1337 83
all 1338
imp 1339 83
imp 1340 83
all 1341
imp 1342 83
imp 1249 1343
imp 1344 83
imp 1244 1345
imp 1346 83
= 446 59
imp 1348 83
imp 1347 1349
imp 1350 83
imp 1351 83
imp 1238 1352
imp 1353 83
imp 1354 83
all 1355
imp 1356 83
imp 1357 83
all 1358
= 454 564
= 417 454
= 446 1
= 454 1
+ 418 1
* 879 1114
s 1365
= 1364 1366
imp 1367 83
all 1368
imp 1369 83
* 1 1366
+ 1371 417
= 1288 1372
imp 1373 83
all 1374
imp 1375 83
imp 1376 83
imp 1370 1377
imp 1378 83
+ 490 1
= 1380 1366
imp 1381 83
all 1382
imp 1383 83
+ 1371 369
= 1288 1385
imp 1386 83
all 1387
imp 1388 83
imp 1389 83
imp 1384 1390
imp 1391 83
s 564
+ 1393 1
* 842 1288
s 1395
= 1394 1396
imp 1397 83
all 1398
imp 1399 83
* 1 1396
+ 1401 564
= 1252 1402
imp 1403 83
all 1404
imp 1405 83
imp 1406 83
imp 1400 1407
imp 1408 83
= 7 1396
imp 1410 83
all 1411
imp 1412 83
+ 1401 5
= 1252 1414
imp 1415 83
all 1416
imp 1417 83
imp 1418 83
imp 1413 1419
imp 1420 83
= 369 1
imp 1421 1422
imp 1409 1423
* 1018 1252
s 1425
= 149 1426
imp 1427 83
all 1428
imp 1429 83
v n25
* 1 1426
+ 1432 17
= 1431 1433
imp 1434 83
all 1435
imp 1436 83
imp 1437 83
imp 1430 1438
imp 1439 83
= 7 1426
imp 1441 83
all 1442
imp 1443 83
+ 1432 5
= 1431 1445
imp 1446 83
all 1447
imp 1448 83
imp 1449 83
imp 1444 1450
imp 1451 83
imp 1452 93
imp 1440 1453
all 1454
* 241 1431
s 1456
= 149 1457
imp 1458 83
all 1459
imp 1460 83
v n26
* 1 1457
+ 1463 17
= 1462 1464
imp 1465 83
all 1466
imp 1467 83
imp 1468 83
imp 1461 1469
imp 1470 83
= 7 1457
imp 1472 83
all 1473
imp 1474 83
+ 1463 5
= 1462 1476
imp 1477 83
all 1478
imp 1479 83
imp 1480 83
imp 1475 1481
imp 1482 83
imp 1483 93
imp 1471 1484
all 1485
all 1486
v n27
= 1488 309
imp 1489 83
all 1490
imp 1491 83
imp 1492 83
imp 307 1493
imp 1494 83
= 1488 321
imp 1496 83
all 1497
imp 1498 83
imp 1499 83
imp 320 1500
imp 1501 83
imp 1502 93
imp 1495 1503
all 1504
all 1505
all 1506
spec 334 1114 943
spec 1507 1150 1508
spec 1487 581 1509
spec 1455 220 1510
spec 1424 454 1511
mp 1392 1512 943
mp 1379 1513 943
* 371 564
= 1515 173
imp 1516 83
all 1517
* 371 369
= 1519 0
imp 1520 83
spec 178 1519 943
= 0 1519
= 336 1515
imp 1524 83
all 1525
imp 1526 83
= 0 1
imp 1528 83
imp 344 1529
spec 169 0 943
spec 1530 1519 1531
= 336 564
imp 1533 83
all 1534
imp 1535 83
= 336 371
imp 1537 83
all 1538
imp 1539 83
* 371 5
= 336 1541
imp 1542 83
all 1543
imp 1544 83
imp 344 1545
imp 1540 1546
spec 351 371 943
spec 1547 369 1548
spec 356 51 943
mp 1540 1549 1550
= 369 0
imp 1243 1552
* 59 446
= 1554 17
imp 1555 83
imp 517 1556
imp 1557 83
imp 1558 83
imp 1323 1559
imp 1560 83
imp 1561 83
imp 1287 1562
imp 1563 83
imp 1564 83
imp 1251 1565
imp 1566 83
imp 1567 83
all 1568
imp 1569 83
imp 1570 83
all 1571
imp 1572 83
imp 1573 83
all 1574
imp 1575 83
imp 1576 83
all 1577
imp 1578 83
imp 1249 1579
imp 1580 83
imp 1553 1581
imp 1582 83
+ 841 1
= 1584 870
imp 1585 83
all 1586
imp 1587 83
+ 1018 1
= 1589 841
imp 1590 83
all 1591
imp 1592 83
imp 1593 171
+ 811 101
= 1595 975
= 149 1431
imp 1597 83
all 1598
imp 1599 83
imp 1600 412
all 1601
all 1602
s 1288
* 1604 5
s 1605
= 416 1606
imp 1607 83
all 1608
imp 1609 83
* 1 1606
+ 1611 220
= 17 1612
imp 1613 83
all 1614
imp 1615 83
imp 1616 83
imp 1610 1617
imp 1618 83
imp 1619 83
imp 1603 1620
imp 1621 83
imp 1622 83
imp 387 1623
imp 1624 83
imp 1625 83
all 1626
imp 1627 83
imp 1628 83
all 1629
imp 1630 83
= 219 1262
imp 1632 83
all 1633
imp 1634 83
+ 1267 116
= 17 1636
imp 1637 83
all 1638
imp 1639 83
imp 1640 83
imp 1635 1641
imp 1642 83
imp 1643 83
imp 1259 1644
imp 1645 83
imp 1646 83
imp 387 1647
imp 1648 83
imp 1649 83
all 1650
imp 1651 83
imp 1652 83
all 1653
imp 1654 83
imp 1655 523
imp 1656 83
imp 1657 83
imp 1631 1658
imp 1659 83
imp 1660 83
imp 1596 1661
imp 1662 83
imp 1663 83
all 1664
imp 1665 83
imp 1666 83
all 1667
imp 1668 83
imp 1669 83
all 1670
imp 1671 83
imp 1672 83
all 1673
imp 1674 83
imp 1588 1675
imp 1676 83
imp 1594 1677
imp 1678 83
imp 1679 344
imp 1588 1680
= 25 804
imp 1682 83
all 1683
imp 1684 83
+ 983 1
= 1686 17
imp 1687 83
all 1688
imp 1689 83
imp 1690 171
= 368 1150
= 149 1462
imp 1693 83
all 1694
imp 1695 83
imp 1696 412
all 1697
all 1698
s 1252
* 1700 5
s 1701
= 416 1702
imp 1703 83
all 1704
imp 1705 83
* 1 1702
+ 1707 220
= 17 1708
imp 1709 83
all 1710
imp 1711 83
imp 1712 83
imp 1706 1713
imp 1714 83
imp 1715 83
imp 1699 1716
imp 1717 83
imp 1718 83
imp 387 1719
imp 1720 83
imp 1721 83
all 1722
imp 1723 83
imp 1724 83
all 1725
imp 1726 83
imp 1727 526
imp 1728 83
imp 1729 83
imp 1692 1730
imp 1731 83
imp 1732 83
all 1733
imp 1734 83
imp 1735 83
all 1736
imp 1737 83
imp 1738 83
all 1739
imp 1740 83
imp 1741 83
all 1742
imp 1743 83
imp 1685 1744
imp 1745 83
imp 1691 1746
imp 1747 83
imp 1748 344
imp 1685 1749
all 1750
mp 552 943 943
spec 551 878 1752
spec 1751 581 1753
spec 1681 369 1754
mp 1249 1755 943
mp 1583 1756 943
mp 1536 1551 1757
mp 1527 1532 1758
= 1 1515
refl 1519
law 1761
subst 1760 1519 0 943 1762
mp 1523 1759 1763
intro 1764
mp 1521 1522 1765
= 454 369
* 454 173
* 369 173
= 1768 1769
* 417 173
* 564 173
= 1771 1772
= 417 564
imp 1773 1774
* 446 173
= 1776 201
= 446 5
imp 1777 1778
all 1779
spec 209 454 943
spec 1780 369 1781
spec 1775 1 1782
* 417 1
* 564 1
= 1784 1785
* 371 454
* 417 1787
= 1788 1
* 454 564
+ 1790 1790
* 369 1515
* 417 454
+ 1793 1793
= 1794 1
+ 581 388
+ 878 597
= 1797 1
+ 574 597
+ 581 574
= 1800 1
* 369 564
+ 1802 1802
* 564 1787
= 1 1804
= 1804 1
+ 564 564
* 369 1807
+ 454 1
* 564 1809
* 564 454
+ 1811 1785
= 1810 1812
* 454 8
* 454 5
* 454 1
+ 1815 1816
= 1814 1817
all 1818
spec 74 369 943
spec 1819 564 1820
spec 1813 564 1821
= 1804 1785
= 1787 1
+ 51 51
* 1825 564
* 1825 454
= 1827 1
* 51 564
+ 1829 1829
* 51 454
+ 1831 1831
= 1832 1
+ 564 1829
+ 454 1831
= 1835 1809
spec 56 564 943
refl 1834
law 1838
subst 1836 1829 564 1837 1839
+ 1 1831
= 1832 1841
refl 1830
law 1843
subst 1842 1829 564 1837 1844
subst 1833 1834 1807 1840 1845
* 1825 1
+ 55 55
= 1847 1848
+ 51 5
* 1850 1
+ 55 59
= 1851 1852
all 1853
spec 80 51 943
spec 1854 51 1855
spec 1849 564 1856
subst 1828 1830 1807 1846 1857
* 1 454
= 1787 1859
= 1 1825
= 1825 1
+ 51 0
s 1863
= 1864 173
add0 51
law 1866
refl 1864
law 1868
subst 1865 1863 51 1867 1869
addS 51 0
law 1871
subst 1862 1864 371 1870 1872
refl 1825
law 1874
subst 1861 1825 371 1873 1875
refl 1515
law 1877
subst 1860 371 1825 1876 1878
subst 1824 1826 1807 1858 1879
refl 1792
law 1881
subst 1823 1515 1807 1880 1882
subst 1806 1808 1803 1822 1883
subst 1805 1792 1803 1884 1882
+ 1 574
+ 1811 1811
= 1886 1887
* 369 220
= 1 581
refl 574
law 1891
subst 1890 574 1889 943 1892
* 564 369
+ 1894 1
= 1895 1887
* 116 101
= 1 574
refl 597
law 1899
subst 1898 597 1897 943 1900
* 1 116
+ 1894 1902
= 1903 1887
= 1 220
= 841 607
imp 1906 83
all 1907
imp 1908 83
imp 1909 83
* 842 1150
s 1911
= 416 1912
imp 1913 83
all 1914
imp 1915 83
* 1 1912
+ 1917 220
= 1114 1918
imp 1919 83
all 1920
imp 1921 83
imp 1922 83
imp 1916 1923
imp 1924 83
* 148 1288
s 1926
= 7 1927
imp 1928 83
all 1929
imp 1930 83
* 1 1927
+ 1932 5
= 1252 1933
imp 1934 83
all 1935
imp 1936 83
imp 1937 83
imp 1931 1938
imp 1939 83
v n29
* 218 1941
s 1942
= 149 1943
imp 1944 83
all 1945
imp 1946 83
v n30
* 1 1943
+ 1949 17
= 1948 1950
imp 1951 83
all 1952
imp 1953 83
imp 1954 83
imp 1947 1955
imp 1956 83
* 218 1488
s 1958
= 7 1959
imp 1960 83
all 1961
imp 1962 83
v n28
* 1 1959
+ 1965 5
= 1964 1966
imp 1967 83
all 1968
imp 1969 83
imp 1970 83
imp 1963 1971
imp 1972 83
imp 1973 619
imp 1974 83
imp 1975 83
imp 1957 1976
imp 1977 83
imp 1978 83
all 1979
imp 1980 83
imp 1981 83
all 1982
imp 1983 83
imp 1940 1984
imp 979 1985
all 1986
all 1987
= 1239 804
imp 1989 83
all 1990
imp 1991 83
= 1589 811
imp 1993 83
all 1994
imp 1995 83
* 148 1252
s 1997
= 7 1998
imp 1999 83
all 2000
imp 2001 83
* 1 1998
+ 2003 5
= 1431 2004
imp 2005 83
all 2006
imp 2007 83
imp 2008 83
imp 2002 2009
imp 2010 83
* 218 1948
s 2012
= 149 2013
imp 2014 83
all 2015
imp 2016 83
v n31
* 1 2013
+ 2019 17
= 2018 2020
imp 2021 83
all 2022
imp 2023 83
imp 2024 83
imp 2017 2025
imp 2026 83
* 218 1964
s 2028
= 7 2029
imp 2030 83
all 2031
imp 2032 83
* 1 2029
+ 2034 5
= 1941 2035
imp 2036 83
all 2037
imp 2038 83
imp 2039 83
imp 2033 2040
imp 2041 83
imp 2042 619
imp 2043 83
imp 2044 83
imp 2027 2045
imp 2046 83
imp 2047 83
all 2048
imp 2049 83
imp 2050 83
all 2051
imp 2052 83
imp 2011 2053
imp 1154 2054
all 2055
all 2056
* 1018 1114
s 2058
= 1380 2059
imp 2060 83
all 2061
imp 2062 83
* 1 2059
+ 2064 369
= 1288 2065
imp 2066 83
all 2067
imp 2068 83
imp 2069 83
imp 2063 2070
imp 2071 83
= 870 607
imp 2073 83
all 2074
imp 2075 83
imp 2076 83
= 220 1
imp 2077 2078
imp 1452 2079
imp 2072 2080
imp 2057 2081
imp 1996 2082
= 1686 975
imp 2084 83
all 2085
imp 2086 83
* 148 1431
s 2088
= 7 2089
imp 2090 83
all 2091
imp 2092 83
* 1 2089
+ 2094 5
= 1462 2095
imp 2096 83
all 2097
imp 2098 83
imp 2099 83
imp 2093 2100
imp 2101 83
* 218 2018
s 2103
= 149 2104
imp 2105 83
all 2106
imp 2107 83
v n32
* 1 2104
+ 2110 17
= 2109 2111
imp 2112 83
all 2113
imp 2114 83
imp 2115 83
imp 2108 2116
imp 2117 83
= 7 1943
imp 2119 83
all 2120
imp 2121 83
+ 1949 5
= 1948 2123
imp 2124 83
all 2125
imp 2126 83
imp 2127 83
imp 2122 2128
imp 2129 83
imp 2130 619
imp 2131 83
imp 2132 83
imp 2118 2133
imp 2134 83
imp 2135 83
all 2136
imp 2137 83
imp 2138 83
all 2139
imp 2140 83
imp 2102 2141
imp 1118 2142
all 2143
all 2144
* 983 1288
s 2146
= 149 2147
imp 2148 83
all 2149
imp 2150 83
* 1 2147
+ 2152 17
= 1252 2153
imp 2154 83
all 2155
imp 2156 83
imp 2157 83
imp 2151 2158
imp 2159 83
* 983 1431
s 2161
= 7 2162
imp 2163 83
all 2164
imp 2165 83
* 1 2162
+ 2167 5
= 1462 2168
imp 2169 83
all 2170
imp 2171 83
imp 2172 83
imp 2166 2173
imp 2174 83
= 804 607
imp 2176 83
all 2177
imp 2178 83
imp 2179 83
imp 2180 93
imp 2175 2181
imp 2160 2182
imp 2145 2183
imp 2087 2184
all 2185
= 362 1150
imp 2187 83
all 2188
imp 2189 83
* 148 1462
s 2191
= 7 2192
imp 2193 83
all 2194
imp 2195 83
* 1 2192
+ 2197 5
= 1488 2198
imp 2199 83
all 2200
imp 2201 83
imp 2202 83
imp 2196 2203
imp 2204 83
* 218 2109
s 2206
= 149 2207
imp 2208 83
all 2209
imp 2210 83
v n33
* 1 2207
+ 2213 17
= 2212 2214
imp 2215 83
all 2216
imp 2217 83
imp 2218 83
imp 2211 2219
imp 2220 83
= 7 2013
imp 2222 83
all 2223
imp 2224 83
+ 2019 5
= 2018 2226
imp 2227 83
all 2228
imp 2229 83
imp 2230 83
imp 2225 2231
imp 2232 83
imp 2233 619
imp 2234 83
imp 2235 83
imp 2221 2236
imp 2237 83
imp 2238 83
all 2239
imp 2240 83
imp 2241 83
all 2242
imp 2243 83
imp 2205 2244
imp 1292 2245
all 2246
all 2247
* 241 1252
s 2249
= 149 2250
imp 2251 83
all 2252
imp 2253 83
* 1 2250
+ 2255 17
= 1431 2256
imp 2257 83
all 2258
imp 2259 83
imp 2260 83
imp 2254 2261
imp 2262 83
* 241 1462
s 2264
= 7 2265
imp 2266 83
all 2267
imp 2268 83
* 1 2265
+ 2270 5
= 1488 2271
imp 2272 83
all 2273
imp 2274 83
imp 2275 83
imp 2269 2276
imp 2277 83
imp 2278 655
imp 2263 2279
imp 2248 2280
imp 2190 2281
all 2282
all 2283
= 362 1114
imp 2285 83
all 2286
imp 2287 83
= 1964 566
imp 2289 83
all 2290
imp 2291 83
imp 2292 83
imp 563 2293
imp 2294 83
* 218 2212
s 2296
= 149 2297
imp 2298 83
all 2299
imp 2300 83
v n34
* 1 2297
+ 2303 17
= 2302 2304
imp 2305 83
all 2306
imp 2307 83
imp 2308 83
imp 2301 2309
imp 2310 83
= 7 2104
imp 2312 83
all 2313
imp 2314 83
+ 2110 5
= 2109 2316
imp 2317 83
all 2318
imp 2319 83
imp 2320 83
imp 2315 2321
imp 2322 83
imp 2323 619
imp 2324 83
imp 2325 83
imp 2311 2326
imp 2327 83
imp 2328 83
all 2329
imp 2330 83
imp 2331 83
all 2332
imp 2333 83
imp 2295 2334
imp 1256 2335
all 2336
all 2337
= 1462 309
imp 2339 83
all 2340
imp 2341 83
imp 2342 83
imp 307 2343
imp 2344 83
* 241 1488
s 2346
= 7 2347
imp 2348 83
all 2349
imp 2350 83
* 1 2347
+ 2352 5
= 1964 2353
imp 2354 83
all 2355
imp 2356 83
imp 2357 83
imp 2351 2358
imp 2359 83
imp 2360 655
imp 2345 2361
imp 2338 2362
imp 2288 2363
all 2364
all 2365
all 2366
= 362 1288
imp 2368 83
all 2369
imp 2370 83
* 218 2302
s 2372
= 149 2373
imp 2374 83
all 2375
imp 2376 83
v n35
* 1 2373
+ 2379 17
= 2378 2380
imp 2381 83
all 2382
imp 2383 83
imp 2384 83
imp 2377 2385
imp 2386 83
= 7 2207
imp 2388 83
all 2389
imp 2390 83
+ 2213 5
= 2212 2392
imp 2393 83
all 2394
imp 2395 83
imp 2396 83
imp 2391 2397
imp 2398 83
imp 2399 619
imp 2400 83
imp 2401 83
imp 2387 2402
imp 2403 83
imp 2404 83
all 2405
imp 2406 83
imp 2407 83
all 2408
imp 2409 83
imp 573 2410
imp 1600 2411
all 2412
all 2413
* 241 1964
s 2415
= 7 2416
imp 2417 83
all 2418
imp 2419 83
* 1 2416
+ 2421 5
= 1941 2422
imp 2423 83
all 2424
imp 2425 83
imp 2426 83
imp 2420 2427
imp 2428 83
imp 2429 655
imp 316 2430
imp 2414 2431
imp 2371 2432
all 2433
all 2434
all 2435
all 2436
* 218 2378
s 2438
= 149 2439
imp 2440 83
all 2441
imp 2442 83
v n36
* 1 2439
+ 2445 17
= 2444 2446
imp 2447 83
all 2448
imp 2449 83
imp 2450 83
imp 2443 2451
imp 2452 83
= 7 2297
imp 2454 83
all 2455
imp 2456 83
+ 2303 5
= 2302 2458
imp 2459 83
all 2460
imp 2461 83
imp 2462 83
imp 2457 2463
imp 2464 83
imp 2465 619
imp 2466 83
imp 2467 83
imp 2453 2468
imp 2469 83
imp 2470 83
all 2471
imp 2472 83
imp 2473 83
all 2474
imp 2475 83
imp 573 2476
imp 486 2477
all 2478
all 2479
* 241 1941
s 2481
= 7 2482
imp 2483 83
all 2484
imp 2485 83
* 1 2482
+ 2487 5
= 1948 2488
imp 2489 83
all 2490
imp 2491 83
imp 2492 83
imp 2486 2493
imp 2494 83
imp 2495 655
imp 316 2496
imp 2480 2497
imp 557 2498
all 2499
all 2500
all 2501
all 2502
all 2503
* 218 2444
s 2505
= 149 2506
imp 2507 83
all 2508
imp 2509 83
v n37
* 1 2506
+ 2512 17
= 2511 2513
imp 2514 83
all 2515
imp 2516 83
imp 2517 83
imp 2510 2518
imp 2519 83
= 2378 599
imp 2521 83
all 2522
imp 2523 83
imp 2524 83
imp 596 2525
imp 2526 83
imp 2527 619
imp 2528 83
imp 2529 83
imp 2520 2530
imp 2531 83
imp 2532 83
all 2533
imp 2534 83
imp 2535 83
all 2536
imp 2537 83
imp 573 2538
imp 486 2539
all 2540
all 2541
= 2018 642
imp 2543 83
all 2544
imp 2545 83
imp 2546 83
imp 640 2547
imp 2548 83
imp 2549 655
imp 316 2550
imp 2542 2551
imp 557 2552
all 2553
all 2554
all 2555
all 2556
all 2557
all 2558
* 218 2511
s 2560
= 149 2561
imp 2562 83
all 2563
imp 2564 83
v n38
* 1 2561
+ 2567 17
= 2566 2568
imp 2569 83
all 2570
imp 2571 83
imp 2572 83
imp 2565 2573
imp 2574 83
imp 2575 622
imp 2576 83
imp 2577 83
all 2578
imp 2579 83
imp 2580 83
all 2581
imp 2582 83
imp 573 2583
imp 486 2584
all 2585
all 2586
imp 2587 657
imp 557 2588
all 2589
all 2590
all 2591
all 2592
all 2593
all 2594
all 2595
v n39
= 2597 583
imp 2598 83
all 2599
imp 2600 83
imp 2601 83
imp 580 2602
imp 2603 83
imp 2604 622
imp 2605 83
imp 2606 83
all 2607
imp 2608 83
imp 2609 83
all 2610
imp 2611 83
imp 573 2612
imp 486 2613
all 2614
all 2615
imp 2616 657
imp 557 2617
all 2618
all 2619
all 2620
all 2621
all 2622
all 2623
all 2624
all 2625
mp 669 943 943
spec 668 1431 2627
spec 2626 1252 2628
spec 2596 1288 2629
spec 2559 1114 2630
spec 2504 870 2631
spec 2437 1150 2632
spec 2367 975 2633
spec 2284 878 2634
spec 2186 116 2635
spec 2083 369 2636
mp 1992 2637 943
mp 1988 2638 943
mp 1925 2639 943
mp 1409 2640 943
mp 1910 2641 943
refl 116
law 2643
subst 1905 116 369 2642 2644
* 564 116
+ 1785 2646
= 2647 1887
= 1 369
= 564 0
imp 1593 2650
* 59 388
= 2652 17
imp 2653 83
imp 517 2654
imp 2655 83
imp 2656 83
imp 1655 2657
imp 2658 83
imp 2659 83
imp 1631 2660
imp 2661 83
imp 2662 83
imp 1596 2663
imp 2664 83
imp 2665 83
all 2666
imp 2667 83
imp 2668 83
all 2669
imp 2670 83
imp 2671 83
all 2672
imp 2673 83
imp 2674 83
all 2675
imp 2676 83
imp 1588 2677
imp 2678 83
imp 2651 2679
imp 2680 83
= 220 0
imp 1593 2682
* 59 417
= 2684 17
imp 2685 83
imp 517 2686
imp 2687 83
imp 2688 83
imp 1655 2689
imp 2690 83
imp 2691 83
imp 1631 2692
imp 2693 83
imp 2694 83
imp 1596 2695
imp 2696 83
imp 2697 83
all 2698
imp 2699 83
imp 2700 83
all 2701
imp 2702 83
imp 2703 83
all 2704
imp 2705 83
imp 2706 83
all 2707
imp 2708 83
imp 1588 2709
imp 2710 83
imp 2683 2711
imp 2712 83
= 1686 870
imp 2714 83
all 2715
imp 2716 83
imp 2717 1552
+ 870 1
= 2719 804
imp 2720 83
all 2721
imp 2722 83
+ 975 101
= 2724 1150
= 219 1606
imp 2726 83
all 2727
imp 2728 83
+ 1611 116
= 17 2730
imp 2731 83
all 2732
imp 2733 83
imp 2734 83
imp 2729 2735
imp 2736 83
imp 2737 83
imp 1603 2738
imp 2739 83
imp 2740 83
imp 387 2741
imp 2742 83
imp 2743 83
all 2744
imp 2745 83
imp 2746 83
all 2747
imp 2748 83
imp 2749 1559
imp 2750 83
imp 2751 83
imp 1727 2752
imp 2753 83
imp 2754 83
imp 2725 2755
imp 2756 83
imp 2757 83
all 2758
imp 2759 83
imp 2760 83
all 2761
imp 2762 83
imp 2763 83
all 2764
imp 2765 83
imp 2766 83
all 2767
imp 2768 83
imp 2723 2769
imp 2770 83
imp 2718 2771
imp 2772 83
imp 2717 171
imp 2749 523
imp 2775 83
imp 2776 83
imp 1727 2777
imp 2778 83
imp 2779 83
imp 2725 2780
imp 2781 83
imp 2782 83
all 2783
imp 2784 83
imp 2785 83
all 2786
imp 2787 83
imp 2788 83
all 2789
imp 2790 83
imp 2791 83
all 2792
imp 2793 83
imp 2723 2794
imp 2795 83
imp 2774 2796
imp 2797 83
imp 2798 1422
imp 2773 2799
+ 1158 1
= 2801 804
imp 2802 83
all 2803
imp 2804 83
imp 2805 675
+ 804 1
= 2807 811
imp 2808 83
all 2809
imp 2810 83
+ 1150 101
= 2812 1114
= 149 1488
imp 2814 83
all 2815
imp 2816 83
imp 2817 412
all 2818
all 2819
s 1431
* 2821 5
s 2822
= 416 2823
imp 2824 83
all 2825
imp 2826 83
* 1 2823
+ 2828 220
= 17 2829
imp 2830 83
all 2831
imp 2832 83
imp 2833 83
imp 2827 2834
imp 2835 83
imp 2836 83
imp 2820 2837
imp 2838 83
imp 2839 83
imp 387 2840
imp 2841 83
imp 2842 83
all 2843
imp 2844 83
imp 2845 83
all 2846
imp 2847 83
= 219 1702
imp 2849 83
all 2850
imp 2851 83
+ 1707 116
= 17 2853
imp 2854 83
all 2855
imp 2856 83
imp 2857 83
imp 2852 2858
imp 2859 83
imp 2860 83
imp 1699 2861
imp 2862 83
imp 2863 83
imp 387 2864
imp 2865 83
imp 2866 83
all 2867
imp 2868 83
imp 2869 83
all 2870
imp 2871 83
imp 2872 747
imp 2873 83
imp 2874 83
imp 2848 2875
imp 2876 83
imp 2877 83
imp 2813 2878
imp 2879 83
imp 2880 83
all 2881
imp 2882 83
imp 2883 83
all 2884
imp 2885 83
imp 2886 83
all 2887
imp 2888 83
imp 2889 83
all 2890
imp 2891 83
imp 2811 2892
imp 2893 83
imp 2806 2894
imp 2895 83
imp 2805 171
imp 2872 523
imp 2898 83
imp 2899 83
imp 2848 2900
imp 2901 83
imp 2902 83
imp 2813 2903
imp 2904 83
imp 2905 83
all 2906
imp 2907 83
imp 2908 83
all 2909
imp 2910 83
imp 2911 83
all 2912
imp 2913 83
imp 2914 83
all 2915
imp 2916 83
imp 2811 2917
imp 2918 83
imp 2897 2919
imp 2920 83
imp 2921 93
imp 2896 2922
all 2923
+ 1122 1
= 2925 101
imp 2926 83
all 2927
imp 2928 83
imp 2929 675
= 102 975
imp 2931 83
all 2932
imp 2933 83
= 681 1288
= 149 1964
imp 2936 83
all 2937
imp 2938 83
imp 2939 412
all 2940
all 2941
s 1462
* 2943 5
s 2944
= 416 2945
imp 2946 83
all 2947
imp 2948 83
* 1 2945
+ 2950 220
= 17 2951
imp 2952 83
all 2953
imp 2954 83
imp 2955 83
imp 2949 2956
imp 2957 83
imp 2958 83
imp 2942 2959
imp 2960 83
imp 2961 83
imp 387 2962
imp 2963 83
imp 2964 83
all 2965
imp 2966 83
imp 2967 83
all 2968
imp 2969 83
imp 2970 750
imp 2971 83
imp 2972 83
imp 2935 2973
imp 2974 83
imp 2975 83
all 2976
imp 2977 83
imp 2978 83
all 2979
imp 2980 83
imp 2981 83
all 2982
imp 2983 83
imp 2984 83
all 2985
imp 2986 83
imp 2934 2987
imp 2988 83
imp 2930 2989
imp 2990 83
imp 2929 171
imp 2970 775
imp 2993 83
imp 2994 83
imp 2935 2995
imp 2996 83
imp 2997 83
all 2998
imp 2999 83
imp 3000 83
all 3001
imp 3002 83
imp 3003 83
all 3004
imp 3005 83
imp 3006 83
all 3007
imp 3008 83
imp 2934 3009
imp 3010 83
imp 2992 3011
imp 3012 83
imp 3013 93
imp 2991 3014
all 3015
all 3016
mp 802 943 943
spec 801 841 3018
spec 3017 878 3019
spec 2924 220 3020
spec 2800 564 3021
mp 2713 3022 943
mp 2681 3023 943
refl 220
law 3025
subst 2649 220 564 3024 3026
= 1812 1887
= 1 116
= 101 0
imp 1593 3030
* 59 564
= 3032 17
imp 3033 83
imp 517 3034
imp 3035 83
imp 3036 83
imp 1655 3037
imp 3038 83
imp 3039 83
imp 1631 3040
imp 3041 83
imp 3042 83
imp 1596 3043
imp 3044 83
imp 3045 83
all 3046
imp 3047 83
imp 3048 83
all 3049
imp 3050 83
imp 3051 83
all 3052
imp 3053 83
imp 3054 83
all 3055
imp 3056 83
imp 1588 3057
imp 3058 83
imp 3031 3059
imp 3060 83
= 116 0
imp 2717 3062
* 59 454
= 3064 17
imp 3065 83
imp 517 3066
imp 3067 83
imp 3068 83
imp 2749 3069
imp 3070 83
imp 3071 83
imp 1727 3072
imp 3073 83
imp 3074 83
imp 2725 3075
imp 3076 83
imp 3077 83
all 3078
imp 3079 83
imp 3080 83
all 3081
imp 3082 83
imp 3083 83
all 3084
imp 3085 83
imp 3086 83
all 3087
imp 3088 83
imp 2723 3089
imp 3090 83
imp 3063 3091
imp 3092 83
= 116 1
imp 2798 3094
imp 3093 3095
spec 2924 101 3020
spec 3096 564 3097
mp 3061 3098 943
mp 2681 3099 943
refl 101
law 3101
subst 3029 101 564 3100 3102
refl 1803
law 3104
subst 3028 564 101 3103 3105
subst 2648 564 220 3027 3106
subst 1904 369 116 2645 3107
subst 1896 1897 597 1901 3108
subst 1888 1889 574 1893 3109
subst 1801 1803 1792 1885 3110
+ 1799 0
+ 1800 0
= 3113 1
+ 597 574
= 1 1800
+ 581 1
+ 1 581
= 3117 3118
spec 15 574 943
spec 3119 597 3120
refl 1799
law 3122
subst 3116 1799 3115 3121 3123
+ 3115 0
add0 3115
law 3126
+ 1 0
= 3113 3128
refl 3112
law 3130
subst 3129 1799 3115 3121 3131
subst 3114 3125 3115 3127 3132
subst 3114 3115 1799 3124 3133
subst 1798 3112 1799 3134 943
subst 1798 1799 1792 3111 3135
+ 1 597
= 1794 3137
= 1 878
refl 581
law 3140
subst 3139 581 1790 943 3141
+ 1793 1
= 1794 3143
= 1 597
refl 388
law 3146
subst 3145 388 69 943 3147
* 1 17
+ 1793 3149
= 1794 3150
= 1 101
* 842 1431
s 3153
= 1364 3154
imp 3155 83
all 3156
imp 3157 83
* 1 3154
+ 3159 417
= 1462 3160
imp 3161 83
all 3162
imp 3163 83
imp 3164 83
imp 3158 3165
imp 3166 83
* 842 811
s 3168
= 362 3169
imp 3170 83
all 3171
imp 3172 83
* 1 3169
+ 3174 101
= 975 3175
imp 3176 83
all 3177
imp 3178 83
imp 3179 83
imp 3173 3180
imp 3181 83
* 148 1150
s 3183
= 7 3184
imp 3185 83
all 3186
imp 3187 83
* 1 3184
+ 3189 5
= 1114 3190
imp 3191 83
all 3192
imp 3193 83
imp 3194 83
imp 3188 3195
imp 3196 83
= 149 1959
imp 3198 83
all 3199
imp 3200 83
+ 1965 17
= 1964 3202
imp 3203 83
all 3204
imp 3205 83
imp 3206 83
imp 3201 3207
imp 3208 83
imp 3209 2133
imp 3210 83
imp 3211 83
all 3212
imp 3213 83
imp 3214 83
all 3215
imp 3216 83
imp 3197 3217
imp 979 3218
all 3219
all 3220
* 148 1114
s 3222
= 7 3223
imp 3224 83
all 3225
imp 3226 83
* 1 3223
+ 3228 5
= 1288 3229
imp 3230 83
all 3231
imp 3232 83
imp 3233 83
imp 3227 3234
imp 3235 83
= 149 2029
imp 3237 83
all 3238
imp 3239 83
+ 2034 17
= 1941 3241
imp 3242 83
all 3243
imp 3244 83
imp 3245 83
imp 3240 3246
imp 3247 83
imp 3248 2236
imp 3249 83
imp 3250 83
all 3251
imp 3252 83
imp 3253 83
all 3254
imp 3255 83
imp 3236 3256
imp 1154 3257
all 3258
all 3259
* 1018 975
s 3261
= 219 3262
imp 3263 83
all 3264
imp 3265 83
* 1 3262
+ 3267 116
= 1150 3268
imp 3269 83
all 3270
imp 3271 83
imp 3272 83
imp 3266 3273
imp 3274 83
* 1018 1462
s 3276
= 7 3277
imp 3278 83
all 3279
imp 3280 83
* 1 3277
+ 3282 5
= 1488 3283
imp 3284 83
all 3285
imp 3286 83
imp 3287 83
imp 3281 3288
imp 3289 83
= 101 1
imp 2077 3291
imp 3290 3292
imp 3275 3293
imp 3260 3294
imp 1996 3295
imp 1957 2326
imp 3297 83
imp 3298 83
all 3299
imp 3300 83
imp 3301 83
all 3302
imp 3303 83
imp 1940 3304
imp 1118 3305
all 3306
all 3307
* 983 1150
s 3309
= 149 3310
imp 3311 83
all 3312
imp 3313 83
* 1 3310
+ 3315 17
= 1114 3316
imp 3317 83
all 3318
imp 3319 83
imp 3320 83
imp 3314 3321
imp 3322 83
* 983 1488
s 3324
= 7 3325
imp 3326 83
all 3327
imp 3328 83
* 1 3325
+ 3330 5
= 1964 3331
imp 3332 83
all 3333
imp 3334 83
imp 3335 83
imp 3329 3336
imp 3337 83
imp 3338 2181
imp 3323 3339
imp 3308 3340
imp 2087 3341
all 3342
imp 2027 2402
imp 3344 83
imp 3345 83
all 3346
imp 3347 83
imp 3348 83
all 3349
imp 3350 83
imp 2011 3351
imp 1292 3352
all 3353
all 3354
* 241 1114
s 3356
= 149 3357
imp 3358 83
all 3359
imp 3360 83
* 1 3357
+ 3362 17
= 1288 3363
imp 3364 83
all 3365
imp 3366 83
imp 3367 83
imp 3361 3368
imp 3369 83
imp 3370 2430
imp 3355 3371
imp 2190 3372
all 3373
all 3374
= 1462 566
imp 3376 83
all 3377
imp 3378 83
imp 3379 83
imp 563 3380
imp 3381 83
imp 2118 2468
imp 3383 83
imp 3384 83
all 3385
imp 3386 83
imp 3387 83
all 3388
imp 3389 83
imp 3382 3390
imp 1256 3391
all 3392
all 3393
= 1252 309
imp 3395 83
all 3396
imp 3397 83
imp 3398 83
imp 307 3399
imp 3400 83
imp 3401 2496
imp 3394 3402
imp 2288 3403
all 3404
all 3405
all 3406
= 7 2373
imp 3408 83
all 3409
imp 3410 83
+ 2379 5
= 2378 3412
imp 3413 83
all 3414
imp 3415 83
imp 3416 83
imp 3411 3417
imp 3418 83
imp 3419 619
imp 3420 83
imp 3421 83
imp 2221 3422
imp 3423 83
imp 3424 83
all 3425
imp 3426 83
imp 3427 83
all 3428
imp 3429 83
imp 573 3430
imp 1600 3431
all 3432
all 3433
* 241 1948
s 3435
= 7 3436
imp 3437 83
all 3438
imp 3439 83
* 1 3436
+ 3441 5
= 2018 3442
imp 3443 83
all 3444
imp 3445 83
imp 3446 83
imp 3440 3447
imp 3448 83
imp 3449 655
imp 316 3450
imp 3434 3451
imp 2371 3452
all 3453
all 3454
all 3455
all 3456
= 7 2439
imp 3458 83
all 3459
imp 3460 83
+ 2445 5
= 2444 3462
imp 3463 83
all 3464
imp 3465 83
imp 3466 83
imp 3461 3467
imp 3468 83
imp 3469 619
imp 3470 83
imp 3471 83
imp 2311 3472
imp 3473 83
imp 3474 83
all 3475
imp 3476 83
imp 3477 83
all 3478
imp 3479 83
imp 573 3480
imp 486 3481
all 3482
all 3483
* 241 2018
s 3485
= 7 3486
imp 3487 83
all 3488
imp 3489 83
* 1 3486
+ 3491 5
= 2109 3492
imp 3493 83
all 3494
imp 3495 83
imp 3496 83
imp 3490 3497
imp 3498 83
imp 3499 655
imp 316 3500
imp 3484 3501
imp 557 3502
all 3503
all 3504
all 3505
all 3506
all 3507
= 2511 599
imp 3509 83
all 3510
imp 3511 83
imp 3512 83
imp 596 3513
imp 3514 83
imp 3515 619
imp 3516 83
imp 3517 83
imp 2387 3518
imp 3519 83
imp 3520 83
all 3521
imp 3522 83
imp 3523 83
all 3524
imp 3525 83
imp 573 3526
imp 486 3527
all 3528
all 3529
= 2212 642
imp 3531 83
all 3532
imp 3533 83
imp 3534 83
imp 640 3535
imp 3536 83
imp 3537 655
imp 316 3538
imp 3530 3539
imp 557 3540
all 3541
all 3542
all 3543
all 3544
all 3545
all 3546
imp 2453 622
imp 3548 83
imp 3549 83
all 3550
imp 3551 83
imp 3552 83
all 3553
imp 3554 83
imp 573 3555
imp 486 3556
all 3557
all 3558
imp 3559 657
imp 557 3560
all 3561
all 3562
all 3563
all 3564
all 3565
all 3566
all 3567
= 2511 583
imp 3569 83
all 3570
imp 3571 83
imp 3572 83
imp 580 3573
imp 3574 83
imp 3575 622
imp 3576 83
imp 3577 83
all 3578
imp 3579 83
imp 3580 83
all 3581
imp 3582 83
imp 573 3583
imp 486 3584
all 3585
all 3586
imp 3587 657
imp 557 3588
all 3589
all 3590
all 3591
all 3592
all 3593
all 3594
all 3595
all 3596
spec 668 1288 2627
spec 3597 1114 3598
spec 3568 1431 3599
spec 3547 1252 3600
spec 3508 870 3601
spec 3457 811 3602
spec 3407 804 3603
spec 3375 878 3604
spec 3343 17 3605
spec 3296 454 3606
mp 1992 3607 943
mp 3221 3608 943
mp 3182 3609 943
mp 3167 3610 943
mp 1910 3611 943
refl 17
law 3613
subst 3152 17 454 3612 3614
+ 1793 1784
= 1794 3616
= 1 17
imp 1593 675
imp 1655 747
imp 3620 83
imp 3621 83
imp 1631 3622
imp 3623 83
imp 3624 83
imp 1596 3625
imp 3626 83
imp 3627 83
all 3628
imp 3629 83
imp 3630 83
all 3631
imp 3632 83
imp 3633 83
all 3634
imp 3635 83
imp 3636 83
all 3637
imp 3638 83
imp 1588 3639
imp 3640 83
imp 3619 3641
imp 3642 83
= 17 0
imp 2717 3644
* 59 369
= 3646 17
imp 3647 83
imp 517 3648
imp 3649 83
imp 3650 83
imp 2749 3651
imp 3652 83
imp 3653 83
imp 1727 3654
imp 3655 83
imp 3656 83
imp 2725 3657
imp 3658 83
imp 3659 83
all 3660
imp 3661 83
imp 3662 83
all 3663
imp 3664 83
imp 3665 83
all 3666
imp 3667 83
imp 3668 83
all 3669
imp 3670 83
imp 2723 3671
imp 3672 83
imp 3645 3673
imp 3674 83
imp 2798 614
imp 3675 3676
spec 2924 5 3020
spec 3677 564 3678
mp 3643 3679 943
mp 2681 3680 943
refl 5
law 3682
subst 3618 5 564 3681 3683
refl 1791
law 3685
subst 3617 564 5 3684 3686
subst 3151 454 17 3615 3687
subst 3144 69 388 3148 3688
subst 3138 1790 581 3142 3689
subst 1795 1796 1792 3136 3690
= 1 1794
+ 1811 1790
* 454 417
+ 3694 1793
+ 3694 1
= 3695 3696
* 1 417
= 1784 3698
spec 66 454 943
spec 3699 564 3700
refl 3693
law 3702
subst 3697 1790 1811 3701 3703
+ 1 1793
= 1794 3705
subst 3706 1790 1811 3701 3686
subst 1795 3693 1887 3704 3707
subst 3692 1791 1887 3708 3686
* 454 1807
+ 454 454
* 417 3711
= 3712 1
* 417 1809
= 3714 3616
* 446 8
* 446 5
* 446 1
+ 3717 3718
= 3716 3719
all 3720
spec 74 454 943
spec 3721 564 3722
spec 3715 564 3723
subst 3713 1791 1887 3708 3724
= 1788 1784
* 454 1515
refl 3727
law 3728
subst 3726 1515 1807 1880 3729
subst 1789 3710 1887 3725 3730
subst 1789 1887 1791 3709 3731
subst 1789 1791 1792 3691 3732
subst 1786 1515 173 943 3733
mp 1770 1783 3734
mp 1767 943 3735
intro 3736
gen 3737
mp 1518 1766 3738
intro 3739
dne 3740
subst 1363 220 454 1514 3741
= 1 454
* 879 1252
s 3744
= 821 3745
imp 3746 83
all 3747
imp 3748 83
* 1 3745
+ 3750 446
= 1431 3751
imp 3752 83
all 3753
imp 3754 83
imp 3755 83
imp 3749 3756
imp 3757 83
+ 455 1
= 3759 3745
imp 3760 83
all 3761
imp 3762 83
+ 3750 454
= 1431 3764
imp 3765 83
all 3766
imp 3767 83
imp 3768 83
imp 3763 3769
imp 3770 83
= 7 3154
imp 3772 83
all 3773
imp 3774 83
+ 3159 5
= 1462 3776
imp 3777 83
all 3778
imp 3779 83
imp 3780 83
imp 3775 3781
imp 3782 83
imp 3783 1363
imp 3167 3784
= 149 3277
imp 3786 83
all 3787
imp 3788 83
+ 3282 17
= 1488 3790
imp 3791 83
all 3792
imp 3793 83
imp 3794 83
imp 3789 3795
imp 3796 83
imp 3290 93
imp 3797 3798
all 3799
= 149 2347
imp 3801 83
all 3802
imp 3803 83
+ 2352 17
= 1964 3805
imp 3806 83
all 3807
imp 3808 83
imp 3809 83
imp 3804 3810
imp 3811 83
imp 2360 93
imp 3812 3813
all 3814
all 3815
= 1941 309
imp 3817 83
all 3818
imp 3819 83
imp 3820 83
imp 307 3821
imp 3822 83
= 1941 321
imp 3824 83
all 3825
imp 3826 83
imp 3827 83
imp 320 3828
imp 3829 83
imp 3830 93
imp 3823 3831
all 3832
all 3833
all 3834
spec 334 1252 943
spec 3835 1288 3836
spec 3816 581 3837
spec 3800 564 3838
spec 3785 417 3839
mp 3771 3840 943
mp 3758 3841 943
refl 564
law 3843
subst 3743 564 417 3842 3844
subst 1362 564 454 3742 3845
intro 3846
mp 1348 943 943
intro 3848
intro 3849
mp 1350 943 3850
intro 3851
dne 3852
mp 1348 3847 3853
intro 3854
mp 1347 943 943
intro 3856
intro 3857
mp 1350 943 3858
intro 3859
dne 3860
mp 1347 3855 3861
intro 3862
mp 1351 943 943
intro 3864
intro 3865
mp 1353 943 3866
intro 3867
dne 3868
mp 1351 3863 3869
intro 3870
mp 1238 943 943
intro 3872
intro 3873
mp 1353 943 3874
intro 3875
dne 3876
mp 1238 3871 3877
intro 3878
mp 1354 3879 943
mp 1361 943 3880
intro 3881
gen 3882
mp 1356 943 3883
intro 3884
dne 3885
mp 1360 943 3886
intro 3887
gen 3888
mp 1359 943 3889
intro 3890
dne 3891
intro 3892
mp 1210 943 943
intro 3894
intro 3895
mp 1212 943 3896
intro 3897
dne 3898
mp 1210 3893 3899
intro 3900
mp 1209 943 943
intro 3902
intro 3903
mp 1212 943 3904
intro 3905
dne 3906
mp 1209 3901 3907
intro 3908
mp 1213 943 943
intro 3910
intro 3911
mp 1215 943 3912
intro 3913
dne 3914
mp 1213 3909 3915
intro 3916
mp 1099 943 943
intro 3918
intro 3919
mp 1215 943 3920
intro 3921
dne 3922
mp 1099 3917 3923
intro 3924
mp 1216 3925 943
mp 1223 943 3926
intro 3927
gen 3928
mp 1218 943 3929
intro 3930
dne 3931
mp 1222 943 3932
intro 3933
gen 3934
mp 1221 943 3935
intro 3936
dne 3937
intro 3938
mp 1070 943 943
intro 3940
intro 3941
mp 1072 943 3942
intro 3943
dne 3944
mp 1070 3939 3945
intro 3946
mp 1069 943 943
intro 3948
intro 3949
mp 1072 943 3950
intro 3951
dne 3952
mp 1069 3947 3953
intro 3954
mp 1073 943 943
intro 3956
intro 3957
mp 1075 943 3958
intro 3959
dne 3960
mp 1073 3955 3961
intro 3962
mp 960 943 943
intro 3964
intro 3965
mp 1075 943 3966
intro 3967
dne 3968
mp 960 3963 3969
intro 3970
mp 1076 3971 943
mp 1083 943 3972
intro 3973
gen 3974
mp 1078 943 3975
intro 3976
dne 3977
mp 1082 943 3978
intro 3979
gen 3980
mp 1081 943 3981
intro 3982
dne 3983
intro 3984
mp 931 943 943
intro 3986
intro 3987
mp 933 943 3988
intro 3989
dne 3990
mp 931 3985 3991
intro 3992
mp 930 943 943
intro 3994
intro 3995
mp 933 943 3996
intro 3997
dne 3998
mp 930 3993 3999
intro 4000
mp 934 943 943
intro 4002
intro 4003
mp 936 943 4004
intro 4005
dne 4006
mp 934 4001 4007
intro 4008
mp 820 943 943
intro 4010
intro 4011
mp 936 943 4012
intro 4013
dne 4014
mp 820 4009 4015
intro 4016
mp 937 4017 943
mp 944 943 4018
intro 4019
gen 4020
mp 939 943 4021
intro 4022
dne 4023
mp 37 943 4024
intro 4025
gen 4026
mp 942 943 4027
intro 4028
dne 4029
intro 4030
intro 4031
intro 4032
intro 4033
intro 4034
intro 4035
intro 4036
intro 4037
intro 4038
intro 4039
intro 4040
intro 4041
gen 4042
gen 4043
gen 4044
gen 4045
gen 4046
gen 4047
gen 4048
gen 4049
gen 4050
gen 4051
gen 4052
gen 4053
gen 4054
gen 4055
gen 4056
gen 4057
gen 4058
intro 4059
intro 4060
intro 4061
intro 4062
intro 943
mp 803 4063 4064
intro 4065
mp 670 4066 4064
intro 4067
mp 553 4068 4064
intro 4069
imp 91 356
spec 155 0 943
spec 4071 1 4072
spec 91 1 943
mp 91 4073 4074
gen 4075
mp 357 4070 4076
intro 4077
* 51 51
+ 4079 1
= 4080 69
imp 4081 83
all 4082
imp 4083 83
= 336 4079
imp 4085 83
all 4086
imp 4087 83
= 4080 5
imp 4089 83
all 4090
imp 4091 83
imp 4092 344
imp 4088 4093
imp 97 344
imp 340 4095
all 4096
spec 114 51 943
spec 4097 4079 4098
spec 4094 59 4099
= 51 4079
= 51 1
imp 4102 344
spec 99 51 943
spec 4103 4079 4104
= 1 4079
spec 56 51 943
refl 4079
law 4108
subst 4106 4079 51 4107 4109
mp 4101 4105 4110
mp 4088 4100 4111
= 336 101
imp 4113 83
all 4114
imp 4115 83
= 4080 137
imp 4117 83
all 4118
imp 4119 83
imp 344 4120
imp 4116 4121
= 336 116
imp 4123 83
all 4124
imp 4125 83
* 51 17
+ 4127 1
* 116 5
= 4128 4129
imp 4130 83
all 4131
imp 4132 83
imp 97 4133
imp 4126 4134
all 4135
= 4128 137
imp 4137 83
all 4138
imp 4139 83
imp 97 4140
imp 4116 4141
all 4142
all 4143
spec 146 51 943
spec 4144 5 4145
spec 4136 51 4146
spec 4122 1 4147
mp 340 4148 943
mp 344 4149 943
mp 4084 4112 4150
intro 4151
intro 4152
gen 4153
gen 4154
mp 352 4078 4155
intro 4156
* 303 1
+ 4158 5
= 4159 220
imp 4160 83
all 4161
imp 4162 83
imp 4163 83
imp 320 4164
imp 4165 83
+ 4158 17
= 4167 220
imp 4168 83
all 4169
imp 4170 83
imp 4171 83
imp 307 4172
imp 4173 83
* 218 220
s 4175
= 362 4176
imp 4177 83
all 4178
imp 4179 83
* 4176 1
+ 4181 101
= 4182 369
imp 4183 83
all 4184
imp 4185 83
imp 4186 83
imp 4180 4187
imp 4188 83
= 7 4176
imp 4190 83
all 4191
imp 4192 83
+ 4181 5
= 4194 369
imp 4195 83
all 4196
imp 4197 83
imp 4198 83
imp 4193 4199
imp 4200 83
imp 4201 614
imp 4189 4202
* 221 369
s 4204
= 149 4205
imp 4206 83
all 4207
imp 4208 83
* 4205 1
+ 4210 17
= 4211 564
imp 4212 83
all 4213
imp 4214 83
imp 4215 83
imp 4209 4216
imp 4217 83
= 7 4205
imp 4219 83
all 4220
imp 4221 83
+ 4210 5
= 4223 564
imp 4224 83
all 4225
imp 4226 83
imp 4227 83
imp 4222 4228
imp 4229 83
imp 4230 93
imp 4218 4231
all 4232
= 247 454
imp 4234 83
all 4235
imp 4236 83
imp 4237 83
imp 245 4238
imp 4239 83
= 259 454
imp 4241 83
all 4242
imp 4243 83
imp 4244 83
imp 258 4245
imp 4246 83
imp 4247 93
imp 4240 4248
all 4249
all 4250
spec 271 116 943
spec 4251 273 4252
spec 4233 5 4253
spec 4203 1 4254
* 1 4176
+ 4256 5
= 369 4257
imp 4258 83
all 4259
imp 4260 83
imp 4261 83
imp 4193 4262
imp 4263 83
imp 4264 4201
* 559 1
+ 4266 5
= 4267 564
imp 4268 83
all 4269
imp 4270 83
imp 4271 83
imp 563 4272
imp 4273 83
imp 573 4274
all 4275
= 454 280
imp 4277 83
all 4278
imp 4279 83
imp 4280 83
imp 278 4281
imp 4282 83
= 289 454
imp 4284 83
all 4285
imp 4286 83
imp 4287 83
imp 278 4288
imp 4289 83
imp 4283 4290
all 4291
all 4292
spec 300 116 943
spec 4293 101 4294
spec 4276 17 4295
spec 4265 5 4296
mp 316 4297 943
mp 4174 4255 4298
spec 4265 1 4296
mp 328 4300 943
mp 4166 4299 4301
intro 4302
intro 4303
gen 4304
gen 4305
gen 4306
gen 4307
gen 4308
mp 335 4157 4309
intro 4310
mp 278 943 943
intro 4312
intro 4313
mp 286 943 4314
intro 4315
dne 4316
mp 278 943 4317
mp 284 943 943
intro 4319
intro 4320
mp 286 943 4321
intro 4322
dne 4323
spec 4169 1 943
* 303 5
+ 4326 17
= 4327 1
subst 1905 116 280 943 2644
= 4327 42
= 4158 308
spec 66 274 943
spec 4331 1 4332
refl 289
law 4334
subst 4330 288 279 4333 4335
subst 4328 280 116 4329 4336
mp 290 4325 4337
intro 4338
mp 4171 943 4339
intro 4340
gen 4341
mp 283 4324 4342
intro 4343
dne 4344
mp 293 4318 4345
intro 4346
intro 4347
gen 4348
gen 4349
gen 4350
gen 4351
mp 301 4311 4352
intro 4353
imp 231 83
all 4355
+ 226 17
= 227 4357
+ 1 116
+ 1 101
= 4359 4360
imp 4361 1082
+ 1 220
= 4363 13
= 220 5
imp 4364 4365
all 4366
spec 46 101 943
spec 4367 17 4368
spec 4362 226 4369
* 221 17
+ 4371 116
= 4372 1
* 221 1
+ 4374 101
+ 4371 101
= 4375 4376
= 1 5
= 8 101
imp 4379 83
all 4380
imp 4381 83
imp 4382 614
imp 110 4383
spec 194 5 943
spec 4384 1 4385
= 362 221
imp 4387 83
all 4388
imp 4389 83
= 219 490
imp 4391 83
all 4392
imp 4393 83
* 221 5
+ 4395 101
= 4396 369
+ 4374 116
= 4398 369
imp 4399 184
imp 4397 4400
imp 4394 4401
= 416 1393
imp 4403 83
all 4404
imp 4405 83
+ 491 116
= 4407 564
* 490 1
+ 4409 220
= 4410 564
imp 4411 184
imp 4408 4412
imp 4406 4413
all 4414
= 1380 455
imp 4416 83
all 4417
imp 4418 83
* 1393 5
+ 4420 220
= 4421 454
* 1393 1
+ 4423 17
= 4424 454
imp 4425 184
imp 4422 4426
imp 4419 4427
all 4428
all 4429
= 219 418
imp 4431 83
all 4432
imp 4433 83
+ 456 101
= 4435 417
* 455 1
+ 4437 17
= 4438 417
imp 4439 184
imp 4436 4440
imp 4434 4441
all 4442
all 4443
all 4444
= 227 446
= 230 446
imp 4447 184
imp 4446 4448
imp 225 4449
all 4450
all 4451
all 4452
all 4453
spec 239 220 943
spec 4454 116 4455
spec 4445 17 4456
spec 4430 101 4457
spec 4415 1 4458
spec 4402 5 4459
mp 4390 4460 943
mp 231 4461 943
mp 228 4462 943
mp 97 4386 4463
= 416 490
imp 4465 83
all 4466
imp 4467 83
= 4372 369
= 4375 369
imp 4470 4382
imp 4469 4471
imp 4468 4472
= 1380 1393
imp 4474 83
all 4475
imp 4476 83
+ 491 220
= 4478 564
+ 4409 116
= 4480 564
imp 4481 184
imp 4479 4482
imp 4477 4483
all 4484
= 1394 455
imp 4486 83
all 4487
imp 4488 83
+ 4420 369
= 4490 454
imp 4491 4426
imp 4489 4492
all 4493
all 4494
spec 4445 101 4456
spec 4495 17 4496
spec 4485 5 4497
spec 4473 1 4498
mp 225 4499 943
mp 228 4500 943
mp 231 4501 943
mp 184 4464 4502
subst 3618 5 1 4503 3683
refl 1
law 4505
subst 4378 1 5 4504 4506
refl 4357
law 4508
subst 4377 5 1 4507 4509
= 1 4396
refl 230
law 4512
subst 4511 230 220 943 4513
subst 1422 230 4357 4510 4514
subst 4373 220 4357 4515 943
mp 4358 4370 4516
mp 944 943 4517
intro 4518
gen 4519
mp 4356 943 4520
intro 4521
dne 4522
mp 37 943 4523
intro 4524
gen 4525
mp 250 943 4526
intro 4527
dne 4528
intro 4529
mp 263 943 943
intro 4531
intro 4532
mp 265 943 4533
intro 4534
dne 4535
mp 263 4530 4536
intro 4537
mp 258 943 943
intro 4539
intro 4540
mp 265 943 4541
intro 4542
dne 4543
mp 258 4538 4544
intro 4545
mp 266 4546 943
intro 4547
mp 251 943 943
intro 4549
intro 4550
mp 253 943 4551
intro 4552
dne 4553
mp 251 4548 4554
intro 4555
mp 245 943 943
intro 4557
intro 4558
mp 253 943 4559
intro 4560
dne 4561
mp 245 4556 4562
intro 4563
mp 254 4564 943
intro 4565
intro 4566
gen 4567
gen 4568
gen 4569
gen 4570
mp 272 4354 4571
intro 4572
s 4372
+ 4574 1
= 4575 4372
imp 4576 83
all 4577
imp 4578 83
spec 161 227 943
+ 4396 1
= 4581 4372
imp 4582 83
all 4583
imp 4584 83
= 4575 4396
imp 4586 83
all 4587
imp 4588 83
* 490 101
+ 4590 220
s 4591
+ 4592 1
* 490 17
+ 4594 116
= 4593 4595
imp 4596 83
all 4597
imp 4598 83
+ 4595 1
= 4600 5
imp 4601 83
all 4602
imp 4603 83
= 4593 5
imp 4605 83
all 4606
imp 4607 83
imp 4604 4608
imp 4599 4609
* 1393 116
+ 4611 369
s 4612
+ 4613 1
= 4614 17
imp 4615 83
all 4616
imp 4617 83
= 4614 5
imp 4619 83
all 4620
imp 4621 83
imp 97 4622
imp 4618 4623
all 4624
s 227
spec 114 4626 943
spec 4625 230 4627
spec 4610 227 4628
+ 4371 221
+ 4630 1
= 4631 4396
imp 4632 83
all 4633
imp 4634 83
= 4575 4630
imp 4636 83
all 4637
imp 4638 83
+ 4590 490
= 4593 4640
imp 4641 83
all 4642
imp 4643 83
+ 4640 1
= 4645 5
imp 4646 83
all 4647
imp 4648 83
imp 4649 4608
imp 4644 4650
+ 226 218
spec 4625 4652 4627
spec 4651 230 4653
+ 4371 218
+ 4655 1
= 4656 4630
imp 4657 83
all 4658
imp 4659 83
= 4575 4655
imp 4661 83
all 4662
imp 4663 83
+ 4590 221
= 4593 4665
imp 4666 83
all 4667
imp 4668 83
+ 4665 1
= 4670 5
imp 4671 83
all 4672
imp 4673 83
imp 4674 4608
imp 4669 4675
+ 226 241
spec 4625 4677 4627
spec 4676 4652 4678
= 4626 4677
= 4574 1
imp 4681 4608
spec 99 4626 943
spec 4682 4677 4683
= 1 4655
addS 226 101
law 4686
refl 4677
law 4688
subst 4685 4677 4626 4687 4689
mp 4680 4684 4690
mp 4664 4679 4691
+ 4371 1
= 4693 4371
imp 4694 83
all 4695
imp 4696 83
+ 4590 1
= 4698 4590
imp 4699 83
all 4700
imp 4701 83
= 416 5
imp 4703 83
all 4704
imp 4705 83
+ 4590 5
= 4670 4707
imp 4708 83
all 4709
imp 4710 83
imp 4706 4711
imp 4702 4712
+ 4611 1
= 4714 4611
imp 4715 83
all 4716
imp 4717 83
+ 4611 17
+ 4719 1
+ 4611 5
= 4720 4721
imp 4722 83
all 4723
imp 4724 83
imp 97 4725
imp 4718 4726
all 4727
* 455 220
+ 4729 1
= 4730 101
imp 4731 83
all 4732
imp 4733 83
+ 4729 17
+ 4735 1
= 4736 124
imp 4737 83
all 4738
imp 4739 83
imp 97 4740
imp 4734 4741
all 4742
all 4743
spec 133 226 943
spec 4744 226 4745
spec 4728 241 4746
spec 4713 218 4747
spec 86 226 943
mp 4697 4748 4749
mp 225 4750 943
mp 4660 4692 4751
mp 4639 4654 4752
+ 4395 1
= 4754 4396
imp 4755 83
all 4756
imp 4757 83
= 4631 4395
imp 4759 83
all 4760
imp 4761 83
= 4645 4594
imp 4763 83
all 4764
imp 4765 83
+ 4594 1
= 4767 5
imp 4768 83
all 4769
imp 4770 83
imp 4771 4649
imp 4766 4772
+ 4611 1393
+ 4774 1
= 4775 17
imp 4776 83
all 4777
imp 4778 83
= 4775 5
imp 4780 83
all 4781
imp 4782 83
imp 97 4783
imp 4779 4784
all 4785
spec 114 4652 943
spec 4786 229 4787
spec 4773 230 4788
* 221 148
+ 4790 1
= 4791 4395
imp 4792 83
all 4793
imp 4794 83
= 4631 4790
imp 4796 83
all 4797
imp 4798 83
* 490 241
= 4645 4800
imp 4801 83
all 4802
imp 4803 83
+ 4800 1
= 4805 5
imp 4806 83
all 4807
imp 4808 83
imp 4809 4649
imp 4804 4810
* 218 6
spec 4786 4812 4787
spec 4811 229 4813
= 4652 4812
= 4630 1
imp 4816 4649
spec 99 4652 943
spec 4817 4812 4818
= 1 4790
mulS 218 5
law 4821
refl 4812
law 4823
subst 4820 4812 4652 4822 4824
mp 4815 4819 4825
mp 4799 4814 4826
= 416 221
imp 4828 83
all 4829
imp 4830 83
= 1380 490
imp 4832 83
all 4833
imp 4834 83
= 362 5
imp 4836 83
all 4837
imp 4838 83
= 4805 491
imp 4840 83
all 4841
imp 4842 83
imp 4839 4843
imp 4835 4844
= 1394 1393
imp 4846 83
all 4847
imp 4848 83
* 1393 17
+ 4850 1
= 4851 4420
imp 4852 83
all 4853
imp 4854 83
imp 97 4855
imp 4849 4856
all 4857
= 3759 101
imp 4859 83
all 4860
imp 4861 83
* 455 17
+ 4863 1
= 4864 137
imp 4865 83
all 4866
imp 4867 83
imp 97 4868
imp 4862 4869
all 4870
all 4871
spec 146 218 943
spec 4872 218 4873
spec 4858 6 4874
spec 4845 1 4875
spec 86 218 943
mp 4831 4876 4877
mp 166 4878 943
mp 4795 4827 4879
mp 4762 4789 4880
= 230 230
spec 4756 17 943
mp 4882 4883 4513
intro 4884
mp 4758 4881 4885
mp 4635 4753 4886
mp 4589 4629 4887
= 230 227
= 4396 1
imp 4890 4604
spec 99 230 943
spec 4891 227 4892
= 1 4372
refl 227
law 4895
subst 4894 227 220 943 4896
subst 4890 220 227 4897 943
mp 4889 4893 4898
mp 4585 4888 4899
mp 4579 4580 4900
intro 4901
imp 184 83
spec 216 1 943
spec 215 5 4904
mp 4903 4905 943
mp 166 4902 4906
intro 4907
dne 4908
intro 4909
intro 4910
intro 4911
gen 4912
gen 4913
gen 4914
gen 4915
gen 4916
gen 4917
mp 240 4573 4918
intro 4919
imp 4378 83
spec 190 1 943
spec 189 5 4922
imp 110 83
imp 4924 4382
spec 186 5 943
spec 4925 1 4926
mp 180 4927 943
mp 184 4923 4928
imp 614 110
spec 99 5 943
spec 4930 1 4931
subst 4378 1 5 943 4506
mp 93 4932 4933
mp 97 943 4934
intro 4935
mp 4921 4929 4936
intro 4937
gen 4938
gen 4939
mp 217 4920 4940
intro 4941
imp 106 83
= 201 200
* 101 173
= 200 4945
= 17 101
imp 4946 4947
imp 680 4948
= 117 17
imp 4950 83
all 4951
imp 4952 83
= 4945 201
= 101 5
imp 4954 4955
imp 4953 4956
all 4957
spec 206 5 943
spec 4958 17 4959
spec 4949 1 4960
= 117 5
imp 4962 83
all 4963
imp 4964 83
imp 4965 83
= 8 116
imp 4967 83
all 4968
imp 4969 83
imp 4966 4970
spec 186 17 943
spec 4971 5 4972
mp 4943 4973 943
mp 361 4961 4974
* 101 6
= 1 4976
refl 200
law 4978
subst 4977 200 201 943 4979
mp 4944 4975 4980
subst 3618 5 17 4981 3683
mp 37 943 4982
intro 4983
= 4945 200
imp 4985 944
imp 121 4986
+ 220 1
= 4988 17
imp 4989 83
all 4990
imp 4991 83
* 116 173
= 4993 201
= 116 5
imp 4994 4995
imp 4992 4996
all 4997
spec 206 17 943
spec 4998 5 4999
spec 4987 1 5000
mp 106 5001 943
mp 202 5002 943
mp 37 943 5003
intro 5004
mp 4943 4984 5005
intro 5006
dne 5007
intro 5008
gen 5009
gen 5010
gen 5011
mp 210 4942 5012
intro 5013
* 1 6
= 5015 0
= 116 117
subst 4378 1 0 943 4506
+ 116 0
= 1 5019
+ 101 0
add0 101
law 5022
refl 5021
law 5024
subst 5020 5021 101 5023 5025
subst 5017 0 1 5018 5026
subst 3094 102 17 943 5027
intro 5028
+ 64 1
= 5030 0
* 5 17
+ 5032 1
= 5033 0
imp 5034 171
spec 198 64 943
spec 5035 1 5036
+ 5032 5
= 5038 1
* 5 148
= 1 5040
mulS 1 5
law 5042
refl 5015
law 5044
subst 5041 5015 5030 5043 5045
subst 5039 5015 0 943 5046
mp 5031 5037 5047
mp 171 5029 5048
intro 5049
+ 4976 5015
+ 4976 0
= 5051 5052
+ 1 5040
= 5054 3128
= 5040 0
imp 5055 5056
* 17 241
+ 1 5058
= 5059 13
= 5058 5
imp 5060 5061
all 5062
spec 46 5015 943
spec 5063 0 5064
spec 5057 4976 5065
* 116 148
+ 5067 5040
= 5068 1
* 102 6
+ 116 5
* 5071 148
= 5072 1
* 17 6
* 101 148
= 5075 1
+ 5067 0
= 1 5077
add0 4976
law 5079
refl 5052
law 5081
subst 5078 5052 4976 5080 5082
= 1 5067
refl 4976
law 5085
subst 5084 4976 5074 943 5086
subst 5076 4976 5052 5083 5087
* 1 148
= 5072 5089
refl 5070
law 5091
subst 5090 102 17 943 5092
subst 5073 5074 5052 5088 5093
* 5 101
+ 5095 101
+ 64 5096
+ 1 5097
= 1 5072
* 4360 1850
+ 5 116
+ 51 17
* 5101 5102
= 5103 1
+ 1 64
+ 5105 5096
+ 5 5032
+ 5107 1
+ 5 5033
= 5108 5109
spec 23 1 943
spec 22 64 5111
spec 5110 5096 5112
* 1 1850
* 101 1850
+ 5114 5115
* 5 5102
* 116 5102
+ 5117 5118
= 5119 1
+ 5105 5115
+ 5107 5118
= 5122 5108
= 5118 1
+ 101 5095
= 117 4359
spec 15 101 943
spec 5126 5095 5127
* 101 51
+ 5129 137
* 116 51
+ 5131 135
= 5132 1
+ 101 137
+ 116 135
= 5135 117
* 116 1
= 5137 1902
spec 66 101 943
spec 5138 5 5139
refl 5134
law 5141
subst 5136 137 5095 5140 5142
+ 1 135
= 5132 5144
spec 53 101 943
refl 5130
law 5147
subst 5145 5129 101 5146 5148
subst 5133 5134 5125 5143 5149
* 116 336
+ 5131 5137
= 5151 5152
* 220 8
* 220 5
* 220 1
+ 5155 5156
= 5154 5157
all 5158
spec 74 101 943
spec 5159 51 5160
spec 5153 5 5161
subst 5124 5130 5125 5150 5162
subst 5124 5125 5096 5128 5163
refl 5121
law 5165
subst 5123 5115 5096 5164 5166
+ 1 5118
= 5119 5168
= 5117 1
+ 52 64
* 5 51
+ 5172 5032
+ 1 5032
= 5173 5174
spec 53 1 943
refl 5171
law 5177
subst 5175 52 1 5176 5178
* 5 336
+ 5172 59
= 5180 5181
spec 74 1 943
spec 73 51 5183
spec 5182 5 5184
subst 5170 5171 5105 5179 5185
refl 5116
law 5187
subst 5169 5114 5105 5186 5188
subst 5120 5121 5106 5167 5189
* 5101 1
+ 59 5137
= 5191 5192
spec 80 1 943
spec 79 101 5194
spec 5193 1850 5195
subst 5104 5116 5106 5190 5196
subst 5104 5106 5098 5113 5197
* 4360 6
* 5101 148
= 5200 5191
= 148 1
+ 5 51
= 25 42
spec 15 5 943
spec 5204 51 5205
+ 17 51
= 1 5207
= 5207 1
+ 5 0
s 5210
+ 17 0
s 5212
= 5213 173
add0 5
law 5215
refl 5211
law 5217
subst 5214 5210 5 5216 5218
addS 5 0
law 5220
subst 5209 5211 6 5219 5221
refl 5203
law 5223
subst 5208 5203 6 5222 5224
subst 5202 5203 1850 5206 5225
refl 5199
law 5227
subst 5201 6 1850 5226 5228
spec 5126 1 5127
subst 5090 102 4360 5230 5092
subst 5073 5199 5100 5229 5231
subst 5073 5100 5098 5198 5232
subst 5099 5070 5098 5233 5092
+ 5096 5105
* 17 116
+ 5236 116
+ 5237 5107
= 5238 1
+ 64 101
+ 1 5240
+ 5095 5241
+ 5032 116
+ 5 5243
+ 5236 5244
= 5245 1
+ 5095 5240
+ 1 5247
+ 5236 5243
+ 5 5249
= 5250 8
+ 5236 5033
+ 5236 1
+ 5032 5253
= 5252 5254
* 101 220
+ 5256 8
+ 5256 1
+ 5 5258
= 5257 5259
all 5260
spec 34 5095 943
spec 5261 64 5262
spec 5255 101 5263
refl 5248
law 5265
subst 5251 5247 5097 5264 5266
+ 5236 8
+ 5 5253
= 5268 5269
spec 5261 1 5262
spec 5270 5240 5271
subst 5246 5248 5098 5267 5272
+ 101 5105
+ 5095 5274
+ 116 5107
+ 5236 5276
= 5277 5253
= 5276 1
+ 101 64
+ 1 5280
+ 116 5032
+ 5 5282
= 5283 8
spec 5126 64 5127
refl 5281
law 5286
subst 5284 5280 5240 5285 5287
+ 116 8
+ 5 117
= 5289 5290
+ 220 8
+ 5 4988
= 5292 5293
all 5294
spec 34 101 943
spec 5295 1 5296
spec 5291 64 5297
subst 5279 5281 5241 5288 5298
refl 5275
law 5300
subst 5278 5274 5241 5299 5301
+ 5237 1
+ 5236 117
= 5303 5304
+ 5256 5
+ 5306 1
= 5307 5257
all 5308
spec 23 5095 943
spec 5309 101 5310
spec 5305 5105 5311
subst 5239 5275 5242 5302 5312
subst 5239 5242 5098 5273 5313
+ 5096 5015
+ 5237 5040
= 5316 5303
= 5040 1
= 5040 59
subst 5319 6 1850 5226 5045
subst 5318 5114 5105 5186 5320
refl 5315
law 5322
subst 5317 5015 5105 5321 5323
= 5068 5054
= 5067 1
= 5067 5137
subst 5327 6 1850 5226 5086
subst 5326 5115 5096 5164 5328
refl 5051
law 5330
subst 5325 4976 5096 5329 5331
subst 5069 5315 5235 5324 5332
subst 5069 5235 5098 5314 5333
subst 5069 5098 5070 5234 5334
subst 5069 5070 5052 5094 5335
mp 5053 5066 5336
mp 5016 5050 5337
mp 944 943 5338
intro 5339
gen 5340
mp 105 943 5341
intro 5342
dne 5343
intro 5344
intro 5345
gen 5346
gen 5347
gen 5348
mp 207 5014 5349
intro 5350
+ 5 173
= 5352 0
= 173 0
imp 5353 5354
imp 197 5355
all 5356
= 3128 0
= 0 0
imp 5358 5359
ind 197
refl 0
law 5362
intro 5363
mp 5360 5361 5364
= 9 0
nz 8
law 5367
s 18
= 5369 1
+ 17 6
= 1 5371
addS 5 1
law 5373
refl 5352
law 5375
subst 5372 5352 9 5374 5376
subst 5370 5352 0 943 5377
mp 5366 5368 5378
intro 5379
dne 5380
intro 5381
intro 5382
gen 5383
mp 5357 5365 5384
gen 5385
mp 199 5351 5386
intro 5387
= 149 17
imp 5389 83
all 5390
imp 5391 83
spec 161 5 943
imp 97 4839
imp 366 5394
= 219 17
imp 5396 83
all 5397
imp 5398 83
= 219 5
imp 5400 83
all 5401
imp 5402 83
imp 97 5403
imp 5399 5404
all 5405
spec 114 6 943
spec 5406 1 5407
spec 5395 5 5408
imp 614 83
imp 5410 4839
imp 110 5411
spec 190 5 943
spec 5412 1 5413
mp 97 5414 943
mp 167 5415 943
mp 166 5409 5416
mp 184 5417 943
mp 5392 5393 5418
intro 5419
dne 5420
intro 5421
intro 5422
gen 5423
gen 5424
mp 195 5388 5425
intro 5426
spec 178 1 943
mp 172 5428 943
spec 672 1 943
+ 218 5
= 5431 1
= 1 122
refl 124
law 5434
subst 5433 124 17 943 5435
subst 3152 17 124 5436 3614
= 5431 117
subst 3618 5 173 943 3683
+ 51 4360
+ 101 173
+ 116 6
= 1 5442
= 5442 1
+ 101 336
+ 116 1850
= 5446 1
+ 51 102
+ 51 5071
= 5449 336
refl 5448
law 5451
subst 5450 102 4360 5230 5452
+ 116 336
+ 51 117
= 5454 5455
spec 5295 51 5296
spec 5456 1 5457
subst 5447 5448 5440 5453 5458
= 5442 117
= 6 1
+ 1 51
spec 15 1 943
spec 14 51 5463
= 1 5203
= 5203 1
s 3128
= 5211 173
add0 1
law 5469
refl 5467
law 5471
subst 5468 3128 1 5470 5472
addS 1 0
law 5474
subst 5466 5467 173 5473 5475
refl 5462
law 5477
subst 5465 5462 173 5476 5478
subst 5461 5462 336 5464 5479
refl 5441
law 5481
subst 5460 173 336 5480 5482
subst 5444 5445 5440 5459 5483
subst 5443 5441 5440 5484 5482
+ 51 101
+ 5486 1
+ 51 116
+ 5488 5
= 5489 1
+ 5488 1
= 5491 5455
+ 1850 1
+ 51 8
= 5493 5494
all 5495
spec 23 51 943
spec 5496 101 5497
spec 5492 1 5498
subst 5490 5448 5440 5453 5499
= 5431 13
= 218 1
+ 101 51
spec 5126 51 5127
+ 116 51
= 1 5505
= 5505 1
s 5021
s 5019
= 5509 173
refl 5508
law 5511
subst 5510 5021 101 5023 5512
addS 101 0
law 5514
subst 5507 5508 241 5513 5515
refl 5503
law 5517
subst 5506 5503 241 5516 5518
subst 5502 5503 5486 5504 5519
refl 362
law 5521
subst 5501 241 5486 5520 5522
subst 5432 5487 5440 5500 5523
subst 5432 5440 5441 5485 5524
subst 5438 173 5 5439 5525
subst 5432 124 17 5437 5526
mp 363 5430 5527
intro 5528
mp 674 943 5529
intro 5530
gen 5531
mp 176 5429 5532
intro 5533
dne 5534
mp 366 943 5535
intro 5536
= 101 102
= 1 5021
add0 17
law 5540
refl 5212
law 5542
subst 5539 5212 17 5541 5543
subst 5538 0 1 5018 5544
subst 3291 25 5 943 5545
mp 37 943 5546
intro 5547
dne 5548
mp 366 943 5549
intro 5550
mp 172 5537 5551
intro 5552
dne 5553
mp 366 943 5554
intro 5555
gen 5556
mp 96 943 5557
intro 5558
dne 5559
intro 5560
intro 5561
gen 5562
gen 5563
mp 191 5427 5564
intro 5565
imp 166 83
= 8 148
imp 5568 83
all 5569
imp 5570 83
imp 5567 5571
all 5572
imp 186 5573
all 5574
imp 91 83
imp 196 83
all 5577
imp 5578 83
imp 5576 5579
all 5580
ind 186
mp 91 943 4074
intro 5583
dne 5584
intro 5585
gen 5586
mp 5581 5582 5587
= 25 241
imp 5589 83
all 5590
imp 5591 83
= 8 218
imp 5593 83
all 5594
imp 5595 83
spec 155 1 943
spec 154 17 5597
spec 4971 1 943
= 219 6
imp 5600 83
all 5601
imp 5602 83
imp 4965 5603
spec 155 17 943
spec 5604 1 5605
mp 110 5606 943
subst 5403 173 5 5439 5607
mp 366 943 5608
intro 5609
mp 4924 5599 5610
mp 4382 5598 5611
subst 5596 173 5 5439 5612
mp 5592 943 5613
intro 5614
gen 5615
mp 176 5429 5616
intro 5617
dne 5618
mp 5571 943 5619
intro 5620
= 8 241
imp 5622 83
all 5623
imp 5624 83
spec 91 6 943
subst 5625 0 1 5018 5626
mp 5571 943 5627
intro 5628
mp 172 5621 5629
intro 5630
dne 5631
intro 5632
gen 5633
intro 5634
gen 5635
mp 5575 5588 5636
mp 187 5566 5637
intro 5638
imp 5354 83
= 6 173
imp 5641 83
all 5642
imp 5643 83
imp 5640 5644
imp 178 5645
all 5646
imp 5359 83
= 0 173
imp 5649 83
all 5650
imp 5651 83
imp 5648 5652
ind 178
mp 5359 943 5363
intro 5655
dne 5656
intro 5657
mp 5653 5654 5658
= 173 173
spec 5642 1 943
refl 173
law 5662
mp 5660 5661 5663
intro 5664
intro 5665
intro 5666
gen 5667
mp 5647 5659 5668
mp 179 5639 5669
intro 5670
mp 166 5409 943
spec 99 1 943
spec 98 5 5673
subst 3618 5 1 943 3683
mp 4378 5674 5675
mp 184 5672 5676
mp 5392 5393 5677
intro 5678
intro 5679
gen 5680
gen 5681
mp 170 5671 5682
intro 5683
nz 1
law 5685
= 5352 5210
+ 1 6
= 5688 3128
= 6 0
imp 5689 5690
+ 1 148
= 5692 13
= 148 5
imp 5693 5694
all 5695
spec 46 173 943
spec 5696 0 5697
spec 5691 5 5698
= 5371 1
+ 148 5
= 5701 1
= 1 5212
refl 5210
law 5704
subst 5703 5210 5 5216 5705
subst 5702 5 5210 5706 943
+ 51 13
= 1 5701
+ 5102 5
= 5710 1
+ 51 18
= 5712 336
spec 5204 1 5205
refl 5494
law 5715
subst 5713 8 13 5714 5716
+ 5102 1
+ 51 25
= 5718 5719
spec 5496 5 5497
spec 5720 1 5721
subst 5711 5494 5708 5717 5722
= 5701 13
refl 7
law 5725
subst 5724 6 1850 5226 5726
subst 5702 5493 5708 5723 5727
subst 5709 7 5708 5728 5726
+ 5 336
+ 17 1850
= 5731 1
+ 17 336
= 5733 5719
+ 101 8
+ 5 102
= 5735 5736
all 5737
spec 34 5 943
spec 5738 51 5739
spec 5734 1 5740
subst 5732 5494 5708 5717 5741
= 5371 25
subst 5743 173 336 5480 5376
subst 5700 5730 5708 5742 5744
subst 5700 5708 7 5729 5745
subst 5700 7 5210 5707 5746
mp 5687 5699 5747
mp 5354 5686 5748
mp 83 943 5749
intro 5750
gen 5751
mp 159 943 5752
intro 5753
dne 5754
intro 5755
gen 5756
mp 162 5684 5757
intro 5758
= 362 148
imp 5760 83
all 5761
imp 5762 83
spec 5761 1 943
+ 241 5
= 5765 173
= 1 124
refl 25
law 5768
subst 5767 25 5 943 5769
subst 3618 5 25 5770 3683
= 5765 1
+ 51 42
s 25
s 124
= 1 5775
= 5775 1
+ 42 51
+ 5 101
+ 5779 51
= 5780 1
+ 1 5102
= 5730 5494
spec 34 1 943
spec 33 51 5784
spec 5783 17 5785
+ 1 5207
+ 5 5503
= 5788 8
= 102 4360
spec 15 17 943
spec 5790 51 5791
refl 5787
law 5793
subst 5789 5207 5102 5792 5794
+ 5779 1
= 5796 5736
spec 22 17 5111
spec 5797 51 5798
subst 5781 5787 5782 5795 5799
subst 5781 5782 5773 5786 5800
s 42
= 1 5780
+ 42 0
s 5804
+ 5779 0
s 5806
= 5807 173
add0 42
law 5809
refl 5805
law 5811
subst 5808 5804 42 5810 5812
addS 42 0
law 5814
subst 5781 5805 5802 5813 5815
refl 5778
law 5817
subst 5803 5778 5802 5816 5818
= 5775 173
spec 5790 1 5791
refl 5774
law 5822
subst 5820 25 42 5821 5823
subst 5777 5802 5778 5819 5824
subst 5777 5778 5773 5801 5825
subst 5776 5774 5773 5826 5823
+ 5486 5
= 5828 1
+ 51 124
= 5830 336
refl 5719
law 5832
subst 5831 25 42 5821 5833
= 5487 5448
spec 5496 17 5497
spec 5835 1 5836
subst 5829 5719 5773 5834 5837
= 5765 13
= 241 1
= 1 5503
= 5503 1
= 5508 173
refl 5213
law 5844
subst 5843 5212 17 5541 5845
addS 17 0
law 5847
subst 5842 5213 148 5846 5848
refl 5207
law 5850
subst 5841 5207 148 5849 5851
subst 5840 5207 5102 5792 5852
refl 149
law 5854
subst 5839 148 5102 5853 5855
subst 5772 5718 5773 5838 5856
subst 5772 5773 5774 5827 5857
subst 5766 25 5 5771 5858
mp 150 5764 5859
intro 5860
mp 5763 943 5861
intro 5862
gen 5863
mp 96 943 5864
intro 5865
dne 5866
intro 5867
gen 5868
gen 5869
mp 156 5759 5870
intro 5871
* 220 101
+ 5873 1
= 5874 135
imp 5875 83
all 5876
imp 5877 83
* 369 116
+ 5879 1
= 5880 5873
imp 5881 83
all 5882
imp 5883 83
+ 5095 5137
+ 5873 5885
= 5886 135
spec 5882 5885 943
+ 5236 64
+ 5879 5889
* 1 101
= 5890 5891
+ 220 5
+ 369 17
= 1 5894
refl 5893
law 5896
subst 5895 5893 116 943 5897
subst 1905 116 5893 5898 2644
* 5894 5
+ 5236 5900
+ 5879 5901
* 5894 1
= 5902 5903
= 1 5071
refl 102
law 5906
subst 5905 102 17 943 5907
subst 3152 17 102 5908 3614
= 5902 1
* 1 220
+ 5095 5256
+ 5911 5912
+ 64 5913
* 5893 102
* 5894 5071
= 1 5916
= 5916 1
+ 5 220
* 5919 4360
+ 17 369
* 5921 5101
= 5922 1
+ 64 5095
+ 5911 5256
+ 5924 5925
+ 5032 5236
* 5 369
* 116 369
+ 5928 5929
+ 5927 5930
= 5931 1
+ 5095 5925
+ 64 5933
+ 5236 5930
+ 5032 5935
= 5936 5033
+ 5928 1
+ 5236 5938
+ 5928 5253
= 5939 5940
spec 5261 5911 5262
spec 5941 5256 5942
refl 5934
law 5944
subst 5937 5933 5913 5943 5945
+ 5927 1
= 5947 5254
* 17 101
+ 5949 5
+ 5950 1
+ 5949 8
= 5951 5952
all 5953
spec 23 64 943
spec 5954 5095 5955
spec 5948 5925 5956
subst 5932 5934 5914 5946 5957
* 5 4360
* 220 4360
+ 5959 5960
* 17 5101
* 369 5101
+ 5962 5963
= 5964 1
+ 5924 5960
+ 5927 5963
= 5967 5947
= 5963 1
+ 5156 5873
* 369 5
+ 5971 5879
= 5972 1
+ 5911 5873
+ 5928 5879
= 5975 5938
* 369 1
* 1 369
= 5977 5978
spec 66 220 943
spec 5979 101 5980
refl 5974
law 5982
subst 5976 5873 5256 5981 5983
+ 1 5879
= 5972 5985
spec 5979 1 5980
refl 5970
law 5988
subst 5986 5156 5911 5987 5989
subst 5973 5974 5925 5984 5990
* 369 8
+ 5971 5977
= 5992 5993
* 564 8
* 564 5
+ 5996 1785
= 5995 5997
all 5998
spec 74 220 943
spec 5999 1 6000
spec 5994 101 6001
subst 5969 5970 5925 5991 6002
refl 5966
law 6004
subst 5968 5960 5925 6003 6005
+ 1 5963
= 5964 6007
= 5962 1
+ 59 5095
+ 69 5236
+ 1 5236
= 6011 6012
= 70 3149
spec 66 5 943
spec 6014 1 6015
refl 6010
law 6017
subst 6013 59 64 6016 6018
* 101 8
* 101 1
+ 137 6021
= 6020 6022
all 6023
spec 74 5 943
spec 6024 1 6025
spec 72 101 6026
subst 6009 6010 5924 6019 6027
refl 5961
law 6029
subst 6008 5959 5924 6028 6030
subst 5965 5966 5926 6006 6031
* 5921 1
+ 70 5977
= 6033 6034
* 124 1
+ 6021 59
= 6036 6037
all 6038
spec 80 5 943
spec 6039 220 6040
spec 6035 4360 6041
subst 5923 5961 5926 6032 6042
subst 5923 5926 5914 5958 6043
* 5919 102
* 5921 5071
= 6046 6033
refl 6045
law 6048
subst 6047 102 4360 5230 6049
* 1 5071
= 5916 6051
+ 369 1
+ 1 369
= 6053 6054
spec 15 220 943
spec 6055 5 6056
refl 5915
law 6058
subst 6052 5893 5919 6057 6059
subst 5918 6045 5920 6050 6060
subst 5918 5920 5914 6044 6061
subst 5917 5915 5914 6062 6059
+ 5911 5095
+ 64 6064
+ 5256 6065
+ 5928 5236
+ 5032 6067
+ 5929 6068
= 6069 1
+ 5256 6064
+ 64 6071
+ 5929 6067
+ 5032 6073
= 6074 5033
= 6073 1
+ 5256 5095
+ 5911 6077
+ 5929 5236
+ 5928 6079
= 6080 5938
+ 5929 1
+ 1 5929
= 6082 6083
spec 15 5256 943
spec 6084 5095 6085
refl 6078
law 6087
subst 6081 6077 5912 6086 6088
+ 5929 5938
+ 5928 6082
= 6090 6091
* 220 564
+ 6093 8
+ 6093 1
+ 5 6095
= 6094 6096
all 6097
spec 34 5256 943
spec 6098 5911 6099
spec 6092 5095 6100
subst 6076 6078 5913 6089 6101
refl 6072
law 6103
subst 6075 6071 5913 6102 6104
+ 5929 5033
+ 5032 6082
= 6106 6107
spec 6098 64 6099
spec 6108 6064 6109
subst 6070 6072 5914 6105 6110
* 5893 1
+ 5095 6112
+ 5256 6113
+ 5929 5901
= 6115 6082
= 5901 1
+ 64 5911
+ 5095 6118
+ 5032 5928
+ 5236 6120
= 6121 1
+ 5095 5911
+ 64 6123
+ 5236 5928
+ 5032 6125
= 6126 5033
= 5253 6012
spec 15 5095 943
spec 6128 5911 6129
refl 6124
law 6131
subst 6127 6123 6064 6130 6132
spec 5255 5911 5263
subst 6122 6124 6065 6133 6134
= 5901 5253
= 5900 1
* 5919 1
* 5921 5
= 6139 1
+ 59 5156
+ 69 5971
= 6142 1
+ 64 5156
+ 5032 5971
= 6145 5033
refl 6144
law 6147
subst 6146 5156 5911 5987 6148
+ 1 5971
= 6142 6150
refl 6141
law 6152
subst 6151 59 64 6016 6153
subst 6143 6144 6118 6149 6154
spec 6035 1 6041
subst 6140 6141 6118 6155 6156
= 5900 64
refl 6112
law 6159
subst 6158 5893 5919 6057 6160
subst 6137 6138 6118 6157 6161
refl 6113
law 6163
subst 6136 6112 6118 6162 6164
subst 6117 6119 6065 6135 6165
refl 6114
law 6167
subst 6116 6113 6065 6166 6168
+ 1 5901
= 5902 6170
+ 5873 6113
refl 6172
law 6173
subst 6171 5873 5256 5981 6174
subst 5910 6114 6066 6169 6175
subst 5910 6066 5914 6111 6176
subst 5910 5914 5915 6063 6177
subst 5904 102 17 5909 6178
subst 5892 5893 116 5899 6179
mp 5887 5888 6180
intro 6181
mp 5884 943 6182
intro 6183
gen 6184
mp 105 943 6185
intro 6186
dne 6187
mp 5878 943 6188
intro 6189
gen 6190
mp 120 943 6191
intro 6192
dne 6193
intro 6194
intro 6195
gen 6196
gen 6197
gen 6198
gen 6199
mp 147 5872 6200
intro 6201
+ 368 1
= 6203 122
imp 6204 83
all 6205
imp 6206 83
+ 369 116
+ 6208 1
= 6209 368
imp 6210 83
all 6211
imp 6212 83
+ 368 8
= 6214 122
spec 6211 8 943
+ 6208 18
= 6217 4360
+ 5894 1
= 6217 6219
= 6217 1
+ 101 220
+ 5 6222
+ 1 6223
+ 5893 102
+ 5894 5071
= 1 6226
= 6226 1
+ 5919 4360
+ 5921 5101
= 6230 1
+ 1 6222
+ 5 6232
spec 5738 1 5739
spec 32 6222 6234
+ 220 4360
+ 5 6236
+ 369 5101
+ 17 6238
= 6239 25
= 6238 1
+ 1 368
+ 5 6208
= 6243 8
spec 6055 101 6056
refl 6242
law 6246
subst 6244 368 6222 6245 6247
+ 369 8
+ 5 6053
= 6249 6250
+ 564 8
+ 564 1
+ 5 6253
= 6252 6254
all 6255
spec 34 220 943
spec 6256 1 6257
spec 6251 101 6258
subst 6241 6242 6232 6248 6259
refl 6237
law 6261
subst 6240 6236 6232 6260 6262
+ 5921 1
+ 17 6053
= 6264 6265
+ 124 1
= 6267 5735
all 6268
spec 23 5 943
spec 6269 220 6270
spec 6266 4360 6271
subst 6231 6237 6233 6263 6272
subst 6231 6233 6224 6235 6273
+ 5919 102
+ 5921 5071
= 6276 6264
refl 6275
law 6278
subst 6277 102 4360 5230 6279
+ 1 5071
= 6226 6281
refl 6225
law 6283
subst 6282 5893 5919 6057 6284
subst 6228 6275 6229 6280 6285
subst 6228 6229 6224 6274 6286
subst 6227 6225 6224 6287 6284
+ 6222 13
+ 116 369
+ 5 17
+ 6290 6291
= 6292 1
+ 1 5919
+ 101 6294
+ 5 5921
+ 116 6296
= 6297 1
+ 101 5919
+ 1 6299
+ 116 5921
+ 5 6301
= 6302 8
+ 116 25
+ 17 117
= 6304 6305
spec 5295 5 5296
spec 6306 220 6307
refl 6300
law 6309
subst 6303 6299 6223 6308 6310
spec 5291 5919 5297
subst 6298 6300 6224 6311 6312
+ 220 13
+ 101 6314
+ 369 6291
+ 116 6316
= 6317 117
= 6316 1
+ 1 5893
+ 5 5894
= 6321 8
refl 6320
law 6323
subst 6322 5893 5919 6057 6324
spec 6251 5 6258
subst 6319 6320 6294 6325 6326
refl 6315
law 6328
subst 6318 6314 6294 6327 6329
+ 6290 1
+ 116 6053
= 6331 6332
+ 5893 1
= 6334 5292
all 6335
spec 23 101 943
spec 6336 220 6337
spec 6333 13 6338
subst 6293 6315 6295 6330 6339
subst 6293 6295 6224 6313 6340
+ 6222 8
+ 6290 18
= 6343 6331
refl 6342
law 6345
subst 6344 8 13 5714 6346
+ 1 18
= 6217 6348
refl 6214
law 6350
subst 6349 368 6222 6245 6351
subst 6221 6342 6289 6347 6352
subst 6221 6289 6224 6341 6353
subst 6221 6224 6225 6288 6354
subst 6220 102 17 5909 6355
subst 6218 5893 116 5899 6356
mp 6215 6216 6357
intro 6358
mp 6213 943 6359
intro 6360
gen 6361
mp 105 943 6362
intro 6363
dne 6364
mp 6207 943 6365
intro 6366
gen 6367
mp 120 943 6368
intro 6369
dne 6370
intro 6371
intro 6372
gen 6373
gen 6374
gen 6375
gen 6376
mp 134 6202 6377
intro 6378
= 4988 101
imp 6380 83
all 6381
imp 6382 83
= 5289 17
spec 6381 8 943
+ 220 18
= 6386 1
= 6386 13
+ 220 17
= 1 6389
refl 5071
law 6391
subst 6390 5071 101 943 6392
subst 3029 101 5071 6393 3102
+ 1 5101
+ 5071 1
+ 6389 5
= 1 6397
= 6397 1
+ 5101 1
+ 17 220
+ 6401 5
= 6402 1
+ 5 4359
spec 32 116 6234
+ 17 5893
= 6406 25
= 4988 4363
spec 15 116 943
spec 6408 1 6409
refl 5290
law 6411
subst 6407 117 4359 6410 6412
+ 6401 1
+ 17 4988
= 6414 6415
spec 6269 116 6270
spec 6416 1 6417
subst 6403 5290 6404 6413 6418
subst 6403 6404 6395 6405 6419
= 6397 13
spec 6408 5 6409
refl 6396
law 6423
subst 6421 5071 5101 6422 6424
subst 6399 6400 6395 6420 6425
subst 6398 6396 6395 6426 6424
+ 116 13
+ 220 6291
= 6429 1
+ 5 6389
= 6431 8
refl 6281
law 6433
subst 6432 5071 5101 6422 6434
all 6251
spec 34 116 943
spec 6436 1 6437
spec 5294 5 6438
subst 6430 6281 6395 6435 6439
= 6386 4988
refl 5289
law 6442
subst 6441 8 13 5714 6443
subst 6387 6428 6395 6440 6444
subst 6387 6395 6396 6427 6445
subst 6388 5071 101 6394 6446
subst 6387 102 17 5909 6447
mp 6384 6385 6448
intro 6449
mp 6383 943 6450
intro 6451
gen 6452
mp 105 943 6453
intro 6454
dne 6455
mp 4953 943 6456
intro 6457
gen 6458
mp 105 943 6459
intro 6460
dne 6461
intro 6462
intro 6463
gen 6464
gen 6465
gen 6466
mp 115 6379 6467
intro 6468
= 5210 1
spec 95 0 943
= 5212 1
subst 6472 5 1 943 5216
mp 6470 6471 6473
intro 6474
intro 6475
gen 6476
gen 6477
mp 100 6469 6478
intro 6479
spec 89 1 943
spec 3 1 943
mp 3 6481 6482
intro 6483
gen 6484
mp 92 6480 6485
intro 6486
= 3128 1
spec 84 0 943
mp 6488 6489 5470
intro 6490
gen 6491
mp 87 6487 6492
intro 6493
+ 101 17
* 6495 5
= 6496 1
* 1 18
* 5 6495
= 6499 1
+ 3149 64
+ 5095 5032
= 6502 1
+ 70 64
+ 137 5032
+ 137 1
= 6505 6506
spec 66 1 943
spec 65 5 6508
refl 6504
law 6510
subst 6507 64 59 6509 6511
= 6502 5174
spec 65 17 6508
refl 6501
law 6515
subst 6513 3149 70 6514 6516
subst 6503 6504 77 6512 6517
* 5 102
+ 5095 59
= 6519 6520
spec 73 17 5183
spec 6521 5 6522
subst 6500 6501 77 6518 6523
* 6495 1
* 1 6495
= 6525 6526
spec 66 18 943
spec 6527 1 6528
subst 6497 6498 77 6524 6529
gen 6530
gen 6531
gen 6532
mp 81 6494 6533
intro 6534
* 17 5352
+ 69 200
= 6536 6537
imp 72 6538
all 6539
* 5 3128
* 5 0
+ 59 6542
= 6541 6543
ind 72
* 17 5210
= 6546 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 6550 6551
* 17 0
= 1 6553
mul0 5
law 6555
refl 6542
law 6557
subst 6554 6542 0 6556 6558
refl 6549
law 6560
subst 6552 0 6542 6559 6561
= 1 6550
add0 59
law 6564
subst 6563 6549 59 6565 6561
subst 6548 6549 6543 6562 6566
= 6546 70
refl 6541
law 6569
subst 6568 3128 1 5470 6570
subst 6547 59 6543 6567 6571
mp 6544 6545 6572
* 101 5371
= 6574 1
* 17 9
* 101 5369
= 6577 1
+ 68 17
* 101 18
+ 6580 101
= 6581 1
+ 71 17
* 101 17
+ 6584 137
+ 6585 101
= 6586 1
+ 70 17
+ 69 6588
+ 137 101
+ 6584 6590
+ 6584 1
= 6591 6592
mulS 17 1
law 6594
subst 4977 200 6588 6595 4979
refl 6589
law 6597
subst 6593 6588 200 6596 6598
+ 6585 1
+ 6584 6506
= 6600 6601
+ 1897 5
+ 6603 1
+ 1897 8
= 6604 6605
all 6606
spec 23 69 943
spec 6607 70 6608
spec 6602 17 6609
subst 6587 6589 6537 6599 6610
= 6581 4360
refl 6579
law 6613
subst 6612 68 71 943 6614
subst 6582 6583 6537 6611 6615
mulS 17 8
law 6617
subst 6578 6579 6537 6616 6618
= 6574 6021
refl 6536
law 6621
subst 6620 5352 9 5374 6622
subst 6575 6576 6537 6619 6623
intro 6624
gen 6625
mp 6540 6573 6626
gen 6627
gen 6628
mp 75 6535 6629
intro 6630
* 173 5
= 201 6632
imp 65 6633
all 6634
* 1 0
= 6636 48
ind 65
= 6542 1
* 0 5
= 1 6640
spec 49 1 943
refl 48
law 6643
subst 6641 48 0 6642 6644
mul0 1
law 6646
subst 6639 0 48 6645 6647
mp 6637 6638 6648
= 5074 1
+ 59 5
+ 69 17
= 6652 1
+ 64 5
* 6 17
= 1 6655
spec 62 1 943
spec 61 5 6657
refl 6632
law 6659
subst 6656 6632 6654 6658 6660
= 6652 42
refl 6651
law 6663
subst 6662 59 64 943 6664
subst 6653 6654 6632 6661 6665
mulS 5 1
law 6667
subst 6650 6651 6632 6666 6668
intro 6669
gen 6670
mp 6635 6649 6671
gen 6672
mp 67 6631 6673
intro 6674
* 6 173
+ 201 173
= 6676 6677
imp 61 6678
all 6679
* 173 0
+ 6636 0
= 6681 6682
ind 61
* 6 0
= 6685 1
+ 6542 0
= 1 6687
add0 6636
law 6689
refl 6682
law 6691
subst 6688 6682 6636 6690 6692
= 1 6542
refl 6636
law 6695
subst 6694 6636 0 6647 6696
subst 1528 6636 6682 6693 6697
mul0 173
law 6699
subst 6686 0 6682 6698 6700
mp 6683 6684 6701
* 148 6
= 6703 1
+ 58 6
+ 393 148
= 6706 1
+ 60 6
+ 69 5
+ 6709 148
= 6710 1
+ 60 5
s 6712
+ 6709 17
s 6714
= 6715 1
+ 6651 1
s 6717
+ 6652 5
s 6719
= 6720 1
+ 6651 173
+ 6652 6
= 6723 5688
= 1 5074
refl 201
law 6726
subst 6725 201 6651 6668 6727
refl 6722
law 6729
subst 6724 6651 201 6728 6730
= 1 6723
addS 6651 1
law 6733
subst 6732 6722 6718 6734 6730
subst 6721 6722 6677 6731 6735
= 6715 173
+ 6709 1
+ 6551 5
= 6738 6739
+ 6584 5
+ 6741 1
+ 6592 5
= 6742 6743
all 6744
spec 29 59 943
spec 6745 1 6746
spec 6740 5 6747
refl 6713
law 6749
subst 6737 6712 6717 6748 6750
subst 6716 6718 6677 6736 6751
addS 60 5
law 6753
subst 6711 6713 6677 6752 6754
= 6706 5692
refl 6705
law 6757
subst 6756 58 60 943 6758
subst 6707 6708 6677 6755 6759
mulS 6 1
law 6761
subst 6704 6705 6677 6760 6762
intro 6763
gen 6764
mp 6680 6702 6765
gen 6766
mp 63 6675 6767
intro 6768
* 51 173
= 6770 173
imp 56 6771
all 6772
* 51 0
= 6774 0
ind 56
mul0 51
law 6777
mp 6775 6776 6778
* 51 6
= 6780 1
+ 55 51
+ 373 51
= 6783 1
+ 55 0
s 6785
+ 373 0
s 6787
= 6788 1
s 55
= 374 173
refl 6790
law 6792
subst 6791 55 1 943 6793
= 6788 173
add0 55
law 6796
refl 6786
law 6798
subst 6795 6785 55 6797 6799
subst 6789 6790 173 6794 6800
addS 55 0
law 6802
subst 6784 6786 173 6801 6803
mulS 51 1
law 6805
subst 6781 6782 173 6804 6806
intro 6807
gen 6808
mp 6773 6779 6809
mp 57 6769 6810
intro 6811
= 5172 1
+ 6636 1
+ 6542 5
= 6815 1
= 6815 13
refl 6814
law 6818
subst 6817 6636 0 6647 6819
subst 6816 2 1 6482 6820
mulS 1 0
law 6822
subst 6813 6814 1 6821 6823
gen 6824
mp 54 6812 6825
intro 6826
* 0 173
= 6828 0
imp 49 6829
all 6830
* 0 0
= 6832 0
ind 49
mul0 0
law 6835
mp 6833 6834 6836
* 0 6
= 6838 1
+ 48 0
+ 6640 0
= 6841 1
add0 48
law 6843
subst 6842 48 0 943 6844
mulS 0 1
law 6846
subst 6839 6840 0 6845 6847
intro 6848
gen 6849
mp 6831 6837 6850
mp 50 6827 6851
intro 6852
= 102 25
imp 6854 944
= 117 8
imp 6856 4995
all 6857
spec 40 17 943
spec 6858 5 6859
spec 6855 1 6860
= 124 1
= 5779 1
spec 14 5 5463
subst 6863 13 8 6864 943
subst 6862 42 8 6865 5821
mp 36 6861 6866
intro 6867
gen 6868
gen 6869
gen 6870
mp 47 6853 6871
intro 6872
+ 17 173
= 6874 5352
imp 6875 37
imp 38 6876
all 6877
= 5210 3128
imp 6879 93
ind 38
subst 6472 3128 1 5470 943
subst 614 5210 1 6882 5706
intro 6883
mp 6880 6881 6884
= 5774 9
inj 25 8
law 6887
+ 101 6
= 6889 1
subst 6890 5352 9 5374 943
= 1 6889
addS 17 1
law 6893
refl 6874
law 6895
subst 6892 6874 5774 6894 6896
subst 5777 6874 9 6891 6897
mp 6886 6888 6898
mp 36 943 6899
intro 6900
intro 6901
gen 6902
mp 6878 6885 6903
gen 6904
gen 6905
mp 41 6873 6906
intro 6907
+ 101 18
= 6909 1
+ 6495 5
= 6911 1
+ 6291 1
+ 17 101
+ 6914 1
+ 17 102
= 6915 6916
spec 6269 17 6270
spec 6917 1 6918
= 6911 13
spec 5790 5 5791
refl 19
law 6922
subst 6920 18 6291 6921 6923
subst 6912 6913 31 6919 6924
= 1 6911
+ 6495 1
+ 101 25
= 6927 6928
= 6396 5289
all 6930
spec 23 17 943
spec 6931 5 6932
spec 6929 1 6933
subst 6926 19 20 6934 6923
subst 6910 19 31 6925 6935
gen 6936
gen 6937
gen 6938
mp 35 6908 6939
intro 6940
+ 17 13
+ 124 17
= 1 6943
spec 6931 1 6932
spec 6268 5 6945
refl 26
law 6947
subst 6944 26 6942 6946 6948
= 6909 102
refl 20
law 6951
subst 6950 8 13 5714 6952
subst 6910 6942 26 6949 6953
subst 6912 20 26 6954 6934
gen 6955
gen 6956
gen 6957
mp 30 6941 6958
intro 6959
+ 18 173
+ 17 5352
= 6961 6962
imp 21 6963
all 6964
+ 8 0
+ 5 3128
= 6966 6967
ind 21
+ 18 0
= 6970 1
= 18 25
= 1 5210
refl 3128
law 6974
subst 6973 3128 1 5470 6975
refl 8
law 6977
subst 6972 1 3128 6976 6978
add0 8
law 6980
subst 6971 8 6967 6979 6981
mp 6968 6969 6982
+ 6495 6
= 6984 1
s 19
s 6911
= 6987 1
s 20
s 6909
= 6990 1
+ 17 9
+ 101 5369
= 6993 102
refl 6992
law 6995
subst 6994 9 5352 5377 6996
= 1 6993
addS 17 8
law 6999
subst 6998 6992 6989 7000 6996
subst 6991 6992 6962 6997 7001
= 6987 173
refl 6986
law 7004
subst 7003 19 20 943 7005
subst 6988 6989 6962 7002 7006
addS 18 1
law 7008
subst 6985 6986 6962 7007 7009
intro 7010
gen 7011
mp 6965 6983 7012
gen 7013
gen 7014
mp 24 6960 7015
intro 7016
+ 173 5
= 5352 7018
imp 14 7019
all 7020
= 3128 2
ind 14
+ 0 5
= 1 7024
refl 2
law 7026
subst 7025 2 1 6482 7027
subst 6470 1 2 7028 5470
mp 7022 7023 7029
s 13
+ 6 17
= 1 7032
spec 11 1 943
spec 10 5 7034
refl 7018
law 7036
subst 7033 7018 7031 7035 7037
= 5369 173
refl 9
law 7040
subst 7039 8 13 943 7041
subst 5370 7031 7018 7038 7042
subst 5700 9 7018 7043 5374
intro 7044
gen 7045
mp 7021 7030 7046
gen 7047
mp 16 7017 7048
intro 7049
+ 6 173
s 5352
= 7051 7052
imp 10 7053
all 7054
+ 173 0
= 7056 5467
ind 10
+ 6 0
= 7059 1
subst 5641 1 3128 6976 5663
add0 173
law 7062
subst 7060 173 5467 7061 7063
mp 7057 7058 7064
+ 148 6
= 7066 1
s 7
s 5701
= 7069 1
s 9
s 5369
= 7072 173
refl 7071
law 7074
subst 7073 9 5352 5377 7075
= 7069 173
refl 7068
law 7078
subst 7077 7 9 943 7079
subst 7070 7071 7052 7076 7080
addS 6 1
law 7082
subst 7067 7068 7052 7081 7083
intro 7084
gen 7085
mp 7055 7065 7086
gen 7087
mp 12 7050 7088
intro 7089
+ 0 173
= 7091 173
imp 3 7092
all 7093
+ 0 0
= 7095 0
ind 3
add0 0
law 7098
mp 7096 7097 7099
+ 0 6
= 7101 1
s 2
s 7024
= 7104 173
refl 7103
law 7106
subst 7105 2 1 943 7107
addS 0 1
law 7109
subst 7102 7103 173 7108 7110
intro 7111
gen 7112
mp 7094 7100 7113
mp 4 7090 7114"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → (n11 = n12)) → (((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → False) → (n11 = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((n7 = (n10 + n10)) → False)) → False) → False) → (n8 = n9)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n10) + n17) = n8) → False)) → False) → ((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n8) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n5))) → False)) → False) → (((∀ n19 : Nat, ((n4 = ((n19 * (Nat.succ ((Nat.succ n17) * n5))) + n18)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n17) * n1))) → False)) → False) → (((∀ n21 : Nat, ((n0 = ((n21 * (Nat.succ ((Nat.succ n17) * n1))) + n19)) → False)) → False) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n17) * n3))) → False)) → False) → (((∀ n21 : Nat, ((n2 = ((n21 * (Nat.succ ((Nat.succ n17) * n3))) + n20)) → False)) → False) → False)) → False) → ((((((∀ n21 : Nat, ((n17 = (n21 + n21)) → False)) → False) → (n18 = n19)) → (((((∀ n21 : Nat, ((n17 = (n21 + n21)) → False)) → False) → False) → (n18 = n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n8) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n7))) → False)) → False) → (((∀ n19 : Nat, ((n6 = ((n19 * (Nat.succ ((Nat.succ n17) * n7))) + n18)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n17) * n3))) → False)) → False) → (((∀ n21 : Nat, ((n2 = ((n21 * (Nat.succ ((Nat.succ n17) * n3))) + n19)) → False)) → False) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n17) * n1))) → False)) → False) → (((∀ n21 : Nat, ((n0 = ((n21 * (Nat.succ ((Nat.succ n17) * n1))) + n20)) → False)) → False) → False)) → False) → ((((((∀ n21 : Nat, ((n17 = (n21 + n21)) → False)) → False) → (n18 = n19)) → (((((∀ n21 : Nat, ((n17 = (n21 + n21)) → False)) → False) → False) → (n18 = n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n10) * n1))) + n17)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n9) + n19) = n10) → False)) → False) → (n18 = 0)) → ((((∀ n19 : Nat, (((n10 + n19) = n9) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n10 + n19) = n9) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n9) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n10) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n18) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n19 : Nat, ((n2 = ((n19 * (Nat.succ ((Nat.succ n10) * n3))) + n17)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n9) + n19) = n10) → False)) → False) → (n18 = 0)) → ((((∀ n19 : Nat, (((n10 + n19) = n9) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n10 + n19) = n9) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n9) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n10) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n18) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n12 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n19 : Nat, ((n4 = ((n19 * (Nat.succ ((Nat.succ n10) * n5))) + n17)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n9) + n19) = n10) → False)) → False) → (n18 = 0)) → ((((∀ n19 : Nat, (((n10 + n19) = n9) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n10 + n19) = n9) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n9) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n10) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n18) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n13 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n19 : Nat, ((n6 = ((n19 * (Nat.succ ((Nat.succ n10) * n7))) + n17)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n9) + n19) = n10) → False)) → False) → (n18 = 0)) → ((((∀ n19 : Nat, (((n10 + n19) = n9) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n10 + n19) = n9) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n9) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n10) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n18) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n14 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((n10 + n17) = n9) → False)) → False) → ((((∀ n17 : Nat, ((n10 = (n17 + n17)) → False)) → False) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n10) * n1))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ n10) * n3))) + n16)) → False)) → False) → False)) → False) → (((n11 + n14) = ((n12 + n13) + 0)) → (n15 = n16))))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n0)) → ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → (n11 = n12)) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → False) → (n11 = n13))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n10 : Nat, (n7 = (n10 + n10))) → False) → (n8 = n9)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (n2 = n3))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n10) + n17) = n8)) → ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n8)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n5)))) ∧ (∃ n19 : Nat, (n4 = ((n19 * (Nat.succ ((Nat.succ n17) * n5))) + n18)))) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n17) * n1)))) ∧ (∃ n21 : Nat, (n0 = ((n21 * (Nat.succ ((Nat.succ n17) * n1))) + n19)))) ∧ (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n17) * n3)))) ∧ (∃ n21 : Nat, (n2 = ((n21 * (Nat.succ ((Nat.succ n17) * n3))) + n20)))) ∧ (((∃ n21 : Nat, (n17 = (n21 + n21))) → (n18 = n19)) ∧ (((∃ n21 : Nat, (n17 = (n21 + n21))) → False) → (n18 = n20))))))))))) → ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n8)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n7)))) ∧ (∃ n19 : Nat, (n6 = ((n19 * (Nat.succ ((Nat.succ n17) * n7))) + n18)))) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n17) * n3)))) ∧ (∃ n21 : Nat, (n2 = ((n21 * (Nat.succ ((Nat.succ n17) * n3))) + n19)))) ∧ (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n17) * n1)))) ∧ (∃ n21 : Nat, (n0 = ((n21 * (Nat.succ ((Nat.succ n17) * n1))) + n20)))) ∧ (((∃ n21 : Nat, (n17 = (n21 + n21))) → (n18 = n19)) ∧ (((∃ n21 : Nat, (n17 = (n21 + n21))) → False) → (n18 = n20))))))))))) → ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n10) * n1))) + n17)))) ∧ ((((∃ n19 : Nat, (((Nat.succ n9) + n19) = n10)) → (n18 = 0)) ∧ ((∃ n19 : Nat, ((n10 + n19) = n9)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n10 + n19) = n9) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n9) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n10)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n18) = n20))))))))))) ∧ (n11 = (n17 * n18)))))) → ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n19 : Nat, (n2 = ((n19 * (Nat.succ ((Nat.succ n10) * n3))) + n17)))) ∧ ((((∃ n19 : Nat, (((Nat.succ n9) + n19) = n10)) → (n18 = 0)) ∧ ((∃ n19 : Nat, ((n10 + n19) = n9)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n10 + n19) = n9) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n9) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n10)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n18) = n20))))))))))) ∧ (n12 = (n17 * n18)))))) → ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n19 : Nat, (n4 = ((n19 * (Nat.succ ((Nat.succ n10) * n5))) + n17)))) ∧ ((((∃ n19 : Nat, (((Nat.succ n9) + n19) = n10)) → (n18 = 0)) ∧ ((∃ n19 : Nat, ((n10 + n19) = n9)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n10 + n19) = n9) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n9) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n10)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n18) = n20))))))))))) ∧ (n13 = (n17 * n18)))))) → ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n19 : Nat, (n6 = ((n19 * (Nat.succ ((Nat.succ n10) * n7))) + n17)))) ∧ ((((∃ n19 : Nat, (((Nat.succ n9) + n19) = n10)) → (n18 = 0)) ∧ ((∃ n19 : Nat, ((n10 + n19) = n9)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n10 + n19) = n9) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n9) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n10)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n10) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n10) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n18) = n20))))))))))) ∧ (n14 = (n17 * n18)))))) → ((∃ n17 : Nat, ((n10 + n17) = n9)) → (((∃ n17 : Nat, (n10 = (n17 + n17))) → False) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n10) * n1))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ n10) * n3))) + n16)))) → (((n11 + n14) = ((n12 + n13) + 0)) → (n15 = n16))))))))))))))))))))))))))))))))) :=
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
