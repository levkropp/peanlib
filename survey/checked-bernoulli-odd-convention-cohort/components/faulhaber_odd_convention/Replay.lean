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
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n8
= 12 13
imp 14 6
all 15
imp 16 6
v n1
s 18
+ 19 2
* 11 4
s 21
= 20 22
imp 23 6
all 24
imp 25 6
v n7
* 2 22
+ 28 18
= 27 29
imp 30 6
all 31
imp 32 6
imp 33 6
imp 26 34
imp 35 6
v n4
s 37
v n13
* 38 39
s 40
= 12 41
imp 42 6
all 43
imp 44 6
v n14
* 2 41
+ 47 10
= 46 48
imp 49 6
all 50
imp 51 6
imp 52 6
imp 45 53
imp 54 6
v n11
* 38 56
s 57
= 20 58
imp 59 6
all 60
imp 61 6
v n12
* 2 58
+ 64 18
= 63 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 62 70
imp 71 6
+ 2 2
= 37 73
imp 74 6
all 75
imp 76 6
= 10 18
imp 77 78
imp 77 6
= 10 2
imp 80 81
imp 82 6
imp 79 83
imp 84 6
imp 85 6
imp 72 86
imp 87 6
imp 88 6
imp 55 89
imp 90 6
imp 91 6
all 92
imp 93 6
imp 94 6
all 95
imp 96 6
imp 36 97
imp 17 98
all 99
all 100
* 1 37
s 102
= 12 103
imp 104 6
all 105
imp 106 6
v n5
* 2 103
+ 109 10
= 108 110
imp 111 6
all 112
imp 113 6
imp 114 6
imp 107 115
imp 116 6
* 1 27
s 118
= 20 119
imp 120 6
all 121
imp 122 6
* 2 119
+ 124 18
= 13 125
imp 126 6
all 127
imp 128 6
imp 129 6
imp 123 130
imp 131 6
= 0 73
imp 133 6
all 134
imp 135 6
imp 136 6
= 18 2
imp 137 138
imp 132 139
imp 117 140
imp 101 141
imp 9 142
all 143
all 144
all 145
all 146
all 147
all 148
all 149
all 150
all 151
all 152
v n9
* 1 154
s 155
= 20 156
imp 157 6
all 158
imp 159 6
v n10
* 2 156
+ 162 18
= 161 163
imp 164 6
all 165
imp 166 6
imp 167 6
imp 160 168
imp 169 6
imp 136 138
imp 170 171
imp 117 172
imp 101 173
imp 9 174
all 175
all 176
all 177
all 178
all 179
all 180
all 181
all 182
all 183
all 184
= 12 0
imp 186 6
all 187
imp 188 6
* 38 63
s 190
= 12 191
imp 192 6
all 193
imp 194 6
* 2 191
+ 196 10
= 39 197
imp 198 6
all 199
imp 200 6
imp 201 6
imp 195 202
imp 203 6
* 38 161
s 205
= 20 206
imp 207 6
all 208
imp 209 6
* 2 206
+ 211 18
= 56 212
imp 213 6
all 214
imp 215 6
imp 216 6
imp 210 217
imp 218 6
imp 219 86
imp 220 6
imp 221 6
imp 204 222
imp 223 6
imp 224 6
all 225
imp 226 6
imp 227 6
all 228
imp 229 6
imp 36 230
imp 189 231
all 232
all 233
* 11 37
s 235
= 20 236
imp 237 6
all 238
imp 239 6
* 2 236
+ 241 18
= 108 242
imp 243 6
all 244
imp 245 6
imp 246 6
imp 240 247
imp 248 6
= 12 206
imp 250 6
all 251
imp 252 6
+ 211 10
= 56 254
imp 255 6
all 256
imp 257 6
imp 258 6
imp 253 259
imp 260 6
= 20 191
imp 262 6
all 263
imp 264 6
+ 196 18
= 39 266
imp 267 6
all 268
imp 269 6
imp 270 6
imp 265 271
imp 272 6
imp 273 86
imp 274 6
imp 275 6
imp 261 276
imp 277 6
imp 278 6
all 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 249 284
imp 189 285
all 286
all 287
= 3 37
imp 289 6
all 290
imp 291 6
z
s 293
s 294
+ 295 2
= 296 0
imp 297 6
all 298
imp 299 6
* 1 56
s 301
= 12 302
imp 303 6
all 304
imp 305 6
* 2 302
+ 307 10
= 63 308
imp 309 6
all 310
imp 311 6
imp 312 6
imp 306 313
imp 314 6
imp 170 138
imp 315 316
imp 137 317
imp 300 318
imp 292 319
all 320
all 321
all 322
s 108
+ 324 2
= 325 4
imp 326 6
all 327
imp 328 6
= 37 294
imp 330 6
+ 38 2
* 324 39
s 333
= 332 334
imp 335 6
all 336
imp 337 6
* 2 334
+ 339 37
= 46 340
imp 341 6
all 342
imp 343 6
imp 344 6
imp 338 345
imp 346 6
* 324 56
s 348
= 3 349
imp 350 6
all 351
imp 352 6
* 2 349
+ 354 0
= 63 355
imp 356 6
all 357
imp 358 6
imp 359 6
imp 353 360
imp 361 6
* 324 154
s 363
= 12 364
imp 365 6
all 366
imp 367 6
* 2 364
+ 369 10
= 161 370
imp 371 6
all 372
imp 373 6
imp 374 6
imp 368 375
imp 376 6
* 324 27
s 378
= 20 379
imp 380 6
all 381
imp 382 6
* 2 379
+ 384 18
= 13 385
imp 386 6
all 387
imp 388 6
imp 389 6
imp 383 390
imp 391 6
= 0 18
imp 81 6
imp 393 394
imp 395 6
imp 392 396
imp 377 397
imp 362 398
imp 347 399
imp 331 400
imp 329 401
all 402
all 403
all 404
all 405
all 406
imp 323 407
imp 288 408
imp 234 409
all 410
all 411
all 412
all 413
all 414
all 415
all 416
all 417
all 418
imp 185 419
imp 153 420"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
+ 57 5
+ 72 1
= 73 18
imp 74 44
all 75
imp 76 44
imp 77 62
all 78
all 79
all 80
s 17
+ 82 1
= 83 6
imp 84 44
all 85
imp 86 44
imp 53 87
all 88
all 89
= 7 5
imp 91 44
all 92
imp 93 44
imp 94 44
all 95
= 1 0
imp 97 44
s 1
= 5 99
imp 100 44
all 101
imp 102 44
imp 98 103
all 104
imp 53 44
= 8 17
imp 107 44
all 108
imp 109 44
imp 106 110
all 111
all 112
imp 49 44
= 83 5
imp 115 44
all 116
imp 117 44
imp 114 118
imp 53 119
all 120
all 121
imp 110 49
imp 53 123
all 124
all 125
= 7 17
imp 127 44
all 128
imp 129 44
imp 106 130
all 131
all 132
imp 87 53
all 134
all 135
= 8 0
imp 137 44
all 138
imp 139 44
imp 140 97
all 141
s 0
= 1 143
imp 144 44
+ 1 1
= 5 146
imp 147 44
all 148
imp 149 44
imp 150 44
s 143
+ 152 1
= 153 5
imp 154 44
all 155
imp 156 44
imp 151 157
imp 145 158
all 159
s 57
+ 161 1
v n6
= 162 163
imp 164 44
all 165
imp 166 44
v n8
= 83 168
imp 169 44
all 170
imp 171 44
* 82 163
s 173
= 7 174
imp 175 44
all 176
imp 177 44
v n7
* 1 174
+ 180 5
= 179 181
imp 182 44
all 183
imp 184 44
imp 185 44
imp 178 186
imp 187 44
v n4
s 189
v n13
* 190 191
s 192
= 83 193
imp 194 44
all 195
imp 196 44
v n14
* 1 193
+ 199 17
= 198 200
imp 201 44
all 202
imp 203 44
imp 204 44
imp 197 205
imp 206 44
v n11
* 190 208
s 209
= 7 210
imp 211 44
all 212
imp 213 44
v n12
* 1 210
+ 216 5
= 215 217
imp 218 44
all 219
imp 220 44
imp 221 44
imp 214 222
imp 223 44
= 189 146
imp 225 44
all 226
imp 227 44
imp 228 32
imp 228 44
= 17 1
imp 230 231
imp 232 44
imp 229 233
imp 234 44
imp 235 44
imp 224 236
imp 237 44
imp 238 44
imp 207 239
imp 240 44
imp 241 44
all 242
imp 243 44
imp 244 44
all 245
imp 246 44
imp 188 247
imp 172 248
all 249
all 250
* 161 189
s 252
= 83 253
imp 254 44
all 255
imp 256 44
v n5
* 1 253
+ 259 17
= 258 260
imp 261 44
all 262
imp 263 44
imp 264 44
imp 257 265
imp 266 44
* 161 179
s 268
= 7 269
imp 270 44
all 271
imp 272 44
* 1 269
+ 274 5
= 168 275
imp 276 44
all 277
imp 278 44
imp 279 44
imp 273 280
imp 281 44
= 57 146
imp 283 44
all 284
imp 285 44
imp 286 44
imp 287 49
imp 282 288
imp 267 289
imp 251 290
imp 167 291
all 292
all 293
all 294
all 295
all 296
all 297
all 298
all 299
all 300
all 301
imp 302 302
v n9
* 161 304
s 305
= 7 306
imp 307 44
all 308
imp 309 44
v n10
* 1 306
+ 312 5
= 311 313
imp 314 44
all 315
imp 316 44
imp 317 44
imp 310 318
imp 319 44
imp 286 49
imp 320 321
imp 267 322
imp 251 323
imp 167 324
all 325
all 326
all 327
all 328
all 329
all 330
all 331
all 332
all 333
all 334
imp 335 335
= 258 146
imp 337 44
all 338
imp 339 44
imp 340 44
= 57 5
imp 231 44
imp 342 343
imp 344 44
hyp
= 153 258
imp 347 44
all 348
imp 349 44
= 57 17
= 189 1
= 1 17
s 258
* 354 208
s 355
= 162 356
imp 357 44
all 358
imp 359 44
* 1 356
+ 361 57
= 215 362
imp 363 44
all 364
imp 365 44
imp 366 44
imp 360 367
imp 368 44
* 354 304
s 370
= 83 371
imp 372 44
all 373
imp 374 44
* 1 371
+ 376 17
= 311 377
imp 378 44
all 379
imp 380 44
imp 381 44
imp 375 382
imp 383 44
* 82 208
s 385
= 7 386
imp 387 44
all 388
imp 389 44
* 1 386
+ 391 5
= 215 392
imp 393 44
all 394
imp 395 44
imp 396 44
imp 390 397
imp 398 44
v n17
* 190 400
s 401
= 83 402
imp 403 44
all 404
imp 405 44
v n18
* 1 402
+ 408 17
= 407 409
imp 410 44
all 411
imp 412 44
imp 413 44
imp 406 414
imp 415 44
v n15
* 190 417
s 418
= 7 419
imp 420 44
all 421
imp 422 44
v n16
* 1 419
+ 425 5
= 424 426
imp 427 44
all 428
imp 429 44
imp 430 44
imp 423 431
imp 432 44
imp 433 236
imp 434 44
imp 435 44
imp 416 436
imp 437 44
imp 438 44
all 439
imp 440 44
imp 441 44
all 442
imp 443 44
imp 399 444
imp 172 445
all 446
all 447
+ 354 1
= 449 163
imp 450 44
all 451
imp 452 44
s 163
+ 454 1
= 455 179
imp 456 44
all 457
imp 458 44
= 83 304
imp 460 44
all 461
imp 462 44
* 82 215
s 464
= 7 465
imp 466 44
all 467
imp 468 44
* 1 465
+ 470 5
= 191 471
imp 472 44
all 473
imp 474 44
imp 475 44
imp 469 476
imp 477 44
* 190 407
s 479
= 83 480
imp 481 44
all 482
imp 483 44
v n19
* 1 480
+ 486 17
= 485 487
imp 488 44
all 489
imp 490 44
imp 491 44
imp 484 492
imp 493 44
* 190 424
s 495
= 7 496
imp 497 44
all 498
imp 499 44
* 1 496
+ 501 5
= 400 502
imp 503 44
all 504
imp 505 44
imp 506 44
imp 500 507
imp 508 44
imp 509 236
imp 510 44
imp 511 44
imp 494 512
imp 513 44
imp 514 44
all 515
imp 516 44
imp 517 44
all 518
imp 519 44
imp 478 520
imp 463 521
all 522
all 523
* 454 311
s 525
= 162 526
imp 527 44
all 528
imp 529 44
* 1 526
+ 531 57
= 208 532
imp 533 44
all 534
imp 535 44
imp 536 44
imp 530 537
imp 538 44
* 454 215
s 540
= 7 541
imp 542 44
all 543
imp 544 44
* 1 541
+ 546 5
= 191 547
imp 548 44
all 549
imp 550 44
imp 551 44
imp 545 552
imp 553 44
= 163 146
imp 555 44
all 556
imp 557 44
imp 558 44
imp 559 231
imp 554 560
imp 539 561
imp 524 562
imp 459 563
s 179
+ 565 1
= 566 168
imp 567 44
all 568
imp 569 44
= 83 311
imp 571 44
all 572
imp 573 44
* 82 191
s 575
= 7 576
imp 577 44
all 578
imp 579 44
* 1 576
+ 581 5
= 198 582
imp 583 44
all 584
imp 585 44
imp 586 44
imp 580 587
imp 588 44
* 190 485
s 590
= 83 591
imp 592 44
all 593
imp 594 44
v n20
* 1 591
+ 597 17
= 596 598
imp 599 44
all 600
imp 601 44
imp 602 44
imp 595 603
imp 604 44
= 7 402
imp 606 44
all 607
imp 608 44
+ 408 5
= 407 610
imp 611 44
all 612
imp 613 44
imp 614 44
imp 609 615
imp 616 44
imp 617 236
imp 618 44
imp 619 44
imp 605 620
imp 621 44
imp 622 44
all 623
imp 624 44
imp 625 44
all 626
imp 627 44
imp 589 628
imp 574 629
all 630
all 631
* 565 208
s 633
= 83 634
imp 635 44
all 636
imp 637 44
* 1 634
+ 639 17
= 215 640
imp 641 44
all 642
imp 643 44
imp 644 44
imp 638 645
imp 646 44
* 565 191
s 648
= 7 649
imp 650 44
all 651
imp 652 44
* 1 649
+ 654 5
= 198 655
imp 656 44
all 657
imp 658 44
imp 659 44
imp 653 660
imp 661 44
= 179 146
imp 663 44
all 664
imp 665 44
imp 666 44
imp 667 49
imp 662 668
imp 647 669
imp 632 670
imp 570 671
all 672
= 162 304
imp 674 44
all 675
imp 676 44
= 83 208
imp 678 44
all 679
imp 680 44
* 82 198
s 682
= 7 683
imp 684 44
all 685
imp 686 44
* 1 683
+ 688 5
= 417 689
imp 690 44
all 691
imp 692 44
imp 693 44
imp 687 694
imp 695 44
* 190 596
s 697
= 83 698
imp 699 44
all 700
imp 701 44
v n21
* 1 698
+ 704 17
= 703 705
imp 706 44
all 707
imp 708 44
imp 709 44
imp 702 710
imp 711 44
= 7 480
imp 713 44
all 714
imp 715 44
+ 486 5
= 485 717
imp 718 44
all 719
imp 720 44
imp 721 44
imp 716 722
imp 723 44
imp 724 236
imp 725 44
imp 726 44
imp 712 727
imp 728 44
imp 729 44
all 730
imp 731 44
imp 732 44
all 733
imp 734 44
imp 696 735
imp 681 736
all 737
all 738
* 161 215
s 740
= 83 741
imp 742 44
all 743
imp 744 44
* 1 741
+ 746 17
= 191 747
imp 748 44
all 749
imp 750 44
imp 751 44
imp 745 752
imp 753 44
* 161 198
s 755
= 7 756
imp 757 44
all 758
imp 759 44
* 1 756
+ 761 5
= 417 762
imp 763 44
all 764
imp 765 44
imp 766 44
imp 760 767
imp 768 44
imp 769 288
imp 754 770
imp 739 771
imp 677 772
all 773
all 774
= 162 311
imp 776 44
all 777
imp 778 44
= 83 215
imp 780 44
all 781
imp 782 44
= 424 181
imp 784 44
all 785
imp 786 44
imp 787 44
imp 178 788
imp 789 44
* 190 703
s 791
= 83 792
imp 793 44
all 794
imp 795 44
v n22
* 1 792
+ 798 17
= 797 799
imp 800 44
all 801
imp 802 44
imp 803 44
imp 796 804
imp 805 44
= 7 591
imp 807 44
all 808
imp 809 44
+ 597 5
= 596 811
imp 812 44
all 813
imp 814 44
imp 815 44
imp 810 816
imp 817 44
imp 818 236
imp 819 44
imp 820 44
imp 806 821
imp 822 44
imp 823 44
all 824
imp 825 44
imp 826 44
all 827
imp 828 44
imp 790 829
imp 783 830
all 831
all 832
= 198 260
imp 834 44
all 835
imp 836 44
imp 837 44
imp 257 838
imp 839 44
* 161 417
s 841
= 7 842
imp 843 44
all 844
imp 845 44
* 1 842
+ 847 5
= 424 848
imp 849 44
all 850
imp 851 44
imp 852 44
imp 846 853
imp 854 44
imp 855 288
imp 840 856
imp 833 857
imp 779 858
all 859
all 860
all 861
= 162 208
imp 863 44
all 864
imp 865 44
= 83 191
imp 867 44
all 868
imp 869 44
* 190 797
s 871
= 83 872
imp 873 44
all 874
imp 875 44
v n23
* 1 872
+ 878 17
= 877 879
imp 880 44
all 881
imp 882 44
imp 883 44
imp 876 884
imp 885 44
= 7 698
imp 887 44
all 888
imp 889 44
+ 704 5
= 703 891
imp 892 44
all 893
imp 894 44
imp 895 44
imp 890 896
imp 897 44
imp 898 236
imp 899 44
imp 900 44
imp 886 901
imp 902 44
imp 903 44
all 904
imp 905 44
imp 906 44
all 907
imp 908 44
imp 188 909
imp 870 910
all 911
all 912
* 161 424
s 914
= 7 915
imp 916 44
all 917
imp 918 44
* 1 915
+ 920 5
= 400 921
imp 922 44
all 923
imp 924 44
imp 925 44
imp 919 926
imp 927 44
imp 928 288
imp 267 929
imp 913 930
imp 866 931
all 932
all 933
all 934
all 935
* 190 877
s 937
= 83 938
imp 939 44
all 940
imp 941 44
v n24
* 1 938
+ 944 17
= 943 945
imp 946 44
all 947
imp 948 44
imp 949 44
imp 942 950
imp 951 44
= 7 792
imp 953 44
all 954
imp 955 44
+ 798 5
= 797 957
imp 958 44
all 959
imp 960 44
imp 961 44
imp 956 962
imp 963 44
imp 964 236
imp 965 44
imp 966 44
imp 952 967
imp 968 44
imp 969 44
all 970
imp 971 44
imp 972 44
all 973
imp 974 44
imp 188 975
imp 172 976
all 977
all 978
* 161 400
s 980
= 7 981
imp 982 44
all 983
imp 984 44
* 1 981
+ 986 5
= 407 987
imp 988 44
all 989
imp 990 44
imp 991 44
imp 985 992
imp 993 44
imp 994 288
imp 267 995
imp 979 996
imp 167 997
all 998
all 999
all 1000
all 1001
all 1002
* 190 943
s 1004
= 83 1005
imp 1006 44
all 1007
imp 1008 44
v n25
* 1 1005
+ 1011 17
= 1010 1012
imp 1013 44
all 1014
imp 1015 44
imp 1016 44
imp 1009 1017
imp 1018 44
= 877 217
imp 1020 44
all 1021
imp 1022 44
imp 1023 44
imp 214 1024
imp 1025 44
imp 1026 236
imp 1027 44
imp 1028 44
imp 1019 1029
imp 1030 44
imp 1031 44
all 1032
imp 1033 44
imp 1034 44
all 1035
imp 1036 44
imp 188 1037
imp 172 1038
all 1039
all 1040
= 485 275
imp 1042 44
all 1043
imp 1044 44
imp 1045 44
imp 273 1046
imp 1047 44
imp 1048 288
imp 267 1049
imp 1041 1050
imp 167 1051
all 1052
all 1053
all 1054
all 1055
all 1056
all 1057
* 190 1010
s 1059
= 83 1060
imp 1061 44
all 1062
imp 1063 44
v n26
* 1 1060
+ 1066 17
= 1065 1067
imp 1068 44
all 1069
imp 1070 44
imp 1071 44
imp 1064 1072
imp 1073 44
imp 1074 239
imp 1075 44
imp 1076 44
all 1077
imp 1078 44
imp 1079 44
all 1080
imp 1081 44
imp 188 1082
imp 172 1083
all 1084
all 1085
imp 1086 290
imp 167 1087
all 1088
all 1089
all 1090
all 1091
all 1092
all 1093
all 1094
v n27
= 1096 200
imp 1097 44
all 1098
imp 1099 44
imp 1100 44
imp 197 1101
imp 1102 44
imp 1103 239
imp 1104 44
imp 1105 44
all 1106
imp 1107 44
imp 1108 44
all 1109
imp 1110 44
imp 188 1111
imp 172 1112
all 1113
all 1114
imp 1115 290
imp 167 1116
all 1117
all 1118
all 1119
all 1120
all 1121
all 1122
all 1123
all 1124
mp 302 346 346
spec 301 191 1126
spec 1125 215 1127
spec 1095 208 1128
spec 1058 311 1129
spec 1003 258 1130
spec 936 304 1131
spec 862 168 1132
spec 775 189 1133
spec 673 5 1134
spec 564 17 1135
mp 453 1136 346
mp 448 1137 346
mp 384 1138 346
mp 369 1139 346
mp 341 1140 346
refl 5
law 1142
subst 353 5 17 1141 1143
subst 352 17 5 1144 346
mp 342 346 1145
= 57 1
= 1 5
+ 190 1
* 354 191
s 1150
= 1149 1151
imp 1152 44
all 1153
imp 1154 44
* 1 1151
+ 1156 189
= 198 1157
imp 1158 44
all 1159
imp 1160 44
imp 1161 44
imp 1155 1162
imp 1163 44
* 354 179
s 1165
= 7 1166
imp 1167 44
all 1168
imp 1169 44
* 1 1166
+ 1171 5
= 168 1172
imp 1173 44
all 1174
imp 1175 44
imp 1176 44
imp 1170 1177
imp 1178 44
* 82 304
s 1180
= 7 1181
imp 1182 44
all 1183
imp 1184 44
* 1 1181
+ 1186 5
= 311 1187
imp 1188 44
all 1189
imp 1190 44
imp 1191 44
imp 1185 1192
imp 1193 44
= 83 419
imp 1195 44
all 1196
imp 1197 44
+ 425 17
= 424 1199
imp 1200 44
all 1201
imp 1202 44
imp 1203 44
imp 1198 1204
imp 1205 44
imp 1206 620
imp 1207 44
imp 1208 44
all 1209
imp 1210 44
imp 1211 44
all 1212
imp 1213 44
imp 1194 1214
imp 172 1215
all 1216
all 1217
* 82 311
s 1219
= 7 1220
imp 1221 44
all 1222
imp 1223 44
* 1 1220
+ 1225 5
= 208 1226
imp 1227 44
all 1228
imp 1229 44
imp 1230 44
imp 1224 1231
imp 1232 44
= 83 496
imp 1234 44
all 1235
imp 1236 44
+ 501 17
= 400 1238
imp 1239 44
all 1240
imp 1241 44
imp 1242 44
imp 1237 1243
imp 1244 44
imp 1245 727
imp 1246 44
imp 1247 44
all 1248
imp 1249 44
imp 1250 44
all 1251
imp 1252 44
imp 1233 1253
imp 463 1254
all 1255
all 1256
* 454 168
s 1258
= 83 1259
imp 1260 44
all 1261
imp 1262 44
* 1 1259
+ 1264 17
= 304 1265
imp 1266 44
all 1267
imp 1268 44
imp 1269 44
imp 1263 1270
imp 1271 44
* 454 198
s 1273
= 7 1274
imp 1275 44
all 1276
imp 1277 44
* 1 1274
+ 1279 5
= 417 1280
imp 1281 44
all 1282
imp 1283 44
imp 1284 44
imp 1278 1285
imp 1286 44
imp 559 49
imp 1287 1288
imp 1272 1289
imp 1257 1290
imp 459 1291
imp 416 821
imp 1293 44
imp 1294 44
all 1295
imp 1296 44
imp 1297 44
all 1298
imp 1299 44
imp 399 1300
imp 574 1301
all 1302
all 1303
* 565 304
s 1305
= 83 1306
imp 1307 44
all 1308
imp 1309 44
* 1 1306
+ 1311 17
= 311 1312
imp 1313 44
all 1314
imp 1315 44
imp 1316 44
imp 1310 1317
imp 1318 44
* 565 417
s 1320
= 7 1321
imp 1322 44
all 1323
imp 1324 44
* 1 1321
+ 1326 5
= 424 1327
imp 1328 44
all 1329
imp 1330 44
imp 1331 44
imp 1325 1332
imp 1333 44
imp 1334 668
imp 1319 1335
imp 1304 1336
imp 570 1337
all 1338
imp 494 901
imp 1340 44
imp 1341 44
all 1342
imp 1343 44
imp 1344 44
all 1345
imp 1346 44
imp 478 1347
imp 681 1348
all 1349
all 1350
* 161 311
s 1352
= 83 1353
imp 1354 44
all 1355
imp 1356 44
* 1 1353
+ 1358 17
= 208 1359
imp 1360 44
all 1361
imp 1362 44
imp 1363 44
imp 1357 1364
imp 1365 44
imp 1366 929
imp 1351 1367
imp 677 1368
all 1369
all 1370
= 198 181
imp 1372 44
all 1373
imp 1374 44
imp 1375 44
imp 178 1376
imp 1377 44
imp 605 967
imp 1379 44
imp 1380 44
all 1381
imp 1382 44
imp 1383 44
all 1384
imp 1385 44
imp 1378 1386
imp 783 1387
all 1388
all 1389
= 215 260
imp 1391 44
all 1392
imp 1393 44
imp 1394 44
imp 257 1395
imp 1396 44
imp 1397 995
imp 1390 1398
imp 779 1399
all 1400
all 1401
all 1402
= 7 872
imp 1404 44
all 1405
imp 1406 44
+ 878 5
= 877 1408
imp 1409 44
all 1410
imp 1411 44
imp 1412 44
imp 1407 1413
imp 1414 44
imp 1415 236
imp 1416 44
imp 1417 44
imp 712 1418
imp 1419 44
imp 1420 44
all 1421
imp 1422 44
imp 1423 44
all 1424
imp 1425 44
imp 188 1426
imp 870 1427
all 1428
all 1429
* 161 407
s 1431
= 7 1432
imp 1433 44
all 1434
imp 1435 44
* 1 1432
+ 1437 5
= 485 1438
imp 1439 44
all 1440
imp 1441 44
imp 1442 44
imp 1436 1443
imp 1444 44
imp 1445 288
imp 267 1446
imp 1430 1447
imp 866 1448
all 1449
all 1450
all 1451
all 1452
= 7 938
imp 1454 44
all 1455
imp 1456 44
+ 944 5
= 943 1458
imp 1459 44
all 1460
imp 1461 44
imp 1462 44
imp 1457 1463
imp 1464 44
imp 1465 236
imp 1466 44
imp 1467 44
imp 806 1468
imp 1469 44
imp 1470 44
all 1471
imp 1472 44
imp 1473 44
all 1474
imp 1475 44
imp 188 1476
imp 172 1477
all 1478
all 1479
* 161 485
s 1481
= 7 1482
imp 1483 44
all 1484
imp 1485 44
* 1 1482
+ 1487 5
= 596 1488
imp 1489 44
all 1490
imp 1491 44
imp 1492 44
imp 1486 1493
imp 1494 44
imp 1495 288
imp 267 1496
imp 1480 1497
imp 167 1498
all 1499
all 1500
all 1501
all 1502
all 1503
= 1010 217
imp 1505 44
all 1506
imp 1507 44
imp 1508 44
imp 214 1509
imp 1510 44
imp 1511 236
imp 1512 44
imp 1513 44
imp 886 1514
imp 1515 44
imp 1516 44
all 1517
imp 1518 44
imp 1519 44
all 1520
imp 1521 44
imp 188 1522
imp 172 1523
all 1524
all 1525
= 703 275
imp 1527 44
all 1528
imp 1529 44
imp 1530 44
imp 273 1531
imp 1532 44
imp 1533 288
imp 267 1534
imp 1526 1535
imp 167 1536
all 1537
all 1538
all 1539
all 1540
all 1541
all 1542
imp 952 239
imp 1544 44
imp 1545 44
all 1546
imp 1547 44
imp 1548 44
all 1549
imp 1550 44
imp 188 1551
imp 172 1552
all 1553
all 1554
imp 1555 290
imp 167 1556
all 1557
all 1558
all 1559
all 1560
all 1561
all 1562
all 1563
= 1010 200
imp 1565 44
all 1566
imp 1567 44
imp 1568 44
imp 197 1569
imp 1570 44
imp 1571 239
imp 1572 44
imp 1573 44
all 1574
imp 1575 44
imp 1576 44
all 1577
imp 1578 44
imp 188 1579
imp 172 1580
all 1581
all 1582
imp 1583 290
imp 167 1584
all 1585
all 1586
all 1587
all 1588
all 1589
all 1590
all 1591
all 1592
spec 301 208 1126
spec 1593 311 1594
spec 1564 191 1595
spec 1543 215 1596
spec 1504 258 1597
spec 1453 179 1598
spec 1403 163 1599
spec 1371 189 1600
spec 1339 1 1601
spec 1292 57 1602
mp 453 1603 346
mp 1218 1604 346
mp 1179 1605 346
mp 1164 1606 346
mp 341 1607 346
refl 1
law 1609
subst 1148 1 57 1608 1610
= 1 189
refl 57
law 1613
subst 1612 57 17 346 1614
subst 1147 57 1 1611 1615
mp 231 1146 1616
intro 1617
intro 1618
= 153 163
imp 1620 44
all 1621
imp 1622 44
= 449 1274
imp 1624 44
all 1625
imp 1626 44
+ 1279 258
= 417 1628
imp 1629 44
all 1630
imp 1631 44
imp 1632 44
imp 1627 1633
imp 1634 44
imp 554 352
imp 1635 1636
imp 559 1637
imp 1623 1638
imp 459 1639
= 153 179
imp 1641 44
all 1642
imp 1643 44
= 83 1321
imp 1645 44
all 1646
imp 1647 44
+ 1326 17
= 424 1649
imp 1650 44
all 1651
imp 1652 44
imp 1653 44
imp 1648 1654
imp 1655 44
imp 662 49
imp 1656 1657
imp 667 1658
imp 1644 1659
imp 570 1660
all 1661
= 153 57
imp 1663 44
all 1664
imp 1665 44
= 83 915
imp 1667 44
all 1668
imp 1669 44
+ 920 17
= 400 1671
imp 1672 44
all 1673
imp 1674 44
imp 1675 44
imp 1670 1676
imp 1677 44
imp 769 49
imp 1678 1679
imp 287 1680
imp 1666 1681
imp 677 1682
all 1683
all 1684
spec 1685 189 346
spec 1662 57 1686
spec 1640 17 1687
mp 453 1688 346
mp 350 1689 346
mp 341 1690 346
mp 1164 1691 346
mp 369 1692 346
mp 351 1619 1693
intro 1694
= 189 143
imp 1696 44
spec 159 189 346
mp 1697 1698 346
mp 341 1699 346
mp 350 1695 1700
mp 345 346 1701
intro 1702
imp 558 231
imp 1287 1704
imp 539 1705
imp 524 1706
imp 459 1707
imp 666 49
imp 1334 1709
imp 647 1710
imp 632 1711
imp 570 1712
all 1713
imp 928 321
imp 754 1715
imp 739 1716
imp 677 1717
all 1718
all 1719
imp 994 321
imp 840 1721
imp 833 1722
imp 779 1723
all 1724
all 1725
all 1726
imp 1445 321
imp 267 1728
imp 913 1729
imp 866 1730
all 1731
all 1732
all 1733
all 1734
imp 1495 321
imp 267 1736
imp 979 1737
imp 167 1738
all 1739
all 1740
all 1741
all 1742
all 1743
* 161 596
s 1745
= 7 1746
imp 1747 44
all 1748
imp 1749 44
* 1 1746
+ 1751 5
= 703 1752
imp 1753 44
all 1754
imp 1755 44
imp 1756 44
imp 1750 1757
imp 1758 44
imp 1759 321
imp 267 1760
imp 1041 1761
imp 167 1762
all 1763
all 1764
all 1765
all 1766
all 1767
all 1768
* 161 703
s 1770
= 7 1771
imp 1772 44
all 1773
imp 1774 44
* 1 1771
+ 1776 5
= 797 1777
imp 1778 44
all 1779
imp 1780 44
imp 1781 44
imp 1775 1782
imp 1783 44
imp 1784 321
imp 267 1785
imp 1086 1786
imp 167 1787
all 1788
all 1789
all 1790
all 1791
all 1792
all 1793
all 1794
= 877 313
imp 1796 44
all 1797
imp 1798 44
imp 1799 44
imp 310 1800
imp 1801 44
imp 1802 321
imp 267 1803
imp 1115 1804
imp 167 1805
all 1806
all 1807
all 1808
all 1809
all 1810
all 1811
all 1812
all 1813
mp 335 346 346
spec 334 191 1815
spec 1814 215 1816
spec 1795 208 1817
spec 1769 311 1818
spec 1744 258 1819
spec 1735 304 1820
spec 1727 168 1821
spec 1720 189 1822
spec 1714 5 1823
spec 1708 57 1824
mp 453 1825 346
mp 448 1826 346
mp 384 1827 346
mp 1164 1828 346
mp 340 1829 346
subst 353 5 57 1830 1143
mp 342 346 1831
imp 558 49
imp 554 1833
imp 1272 1834
imp 1257 1835
imp 459 1836
imp 662 1709
imp 1319 1838
imp 1304 1839
imp 570 1840
all 1841
imp 769 321
imp 1366 1843
imp 1351 1844
imp 677 1845
all 1846
all 1847
imp 855 321
imp 1397 1849
imp 1390 1850
imp 779 1851
all 1852
all 1853
all 1854
imp 267 1715
imp 1430 1856
imp 866 1857
all 1858
all 1859
all 1860
all 1861
imp 267 1721
imp 1480 1863
imp 167 1864
all 1865
all 1866
all 1867
all 1868
all 1869
imp 1526 1729
imp 167 1871
all 1872
all 1873
all 1874
all 1875
all 1876
all 1877
imp 1555 1737
imp 167 1879
all 1880
all 1881
all 1882
all 1883
all 1884
all 1885
all 1886
= 703 313
imp 1888 44
all 1889
imp 1890 44
imp 1891 44
imp 310 1892
imp 1893 44
imp 1894 321
imp 267 1895
imp 1583 1896
imp 167 1897
all 1898
all 1899
all 1900
all 1901
all 1902
all 1903
all 1904
all 1905
spec 334 208 1815
spec 1906 311 1907
spec 1887 191 1908
spec 1878 215 1909
spec 1870 258 1910
spec 1862 179 1911
spec 1855 163 1912
spec 1848 189 1913
spec 1842 1 1914
spec 1837 17 1915
mp 453 1916 346
mp 1218 1917 346
mp 1179 1918 346
mp 369 1919 346
mp 340 1920 346
subst 1148 1 17 1921 1610
mp 231 1832 1922
intro 1923
mp 345 346 1924
intro 1925
mp 341 1703 1926
intro 1927
dne 1928
intro 1929
intro 1930
intro 1931
intro 1932
intro 1933
intro 1934
gen 1935
gen 1936
gen 1937
gen 1938
gen 1939
intro 1940
intro 1941
intro 1942
gen 1943
gen 1944
gen 1945
gen 1946
gen 1947
gen 1948
gen 1949
gen 1950
gen 1951
intro 1952
intro 1953
intro 1954
intro 346
mp 336 1955 1956
intro 1957
mp 303 1958 1956
intro 1959
= 8 143
imp 1961 44
all 1962
imp 1963 44
imp 1964 44
spec 132 1 346
spec 131 143 1966
= 7 143
imp 1968 44
all 1969
imp 1970 44
subst 1148 1 0 346 1610
+ 0 0
= 0 1973
= 0 146
imp 1975 44
spec 1976 0 346
= 1 1973
add0 0
law 1979
refl 1973
law 1981
subst 1978 1973 0 1980 1982
mp 1974 1977 1983
intro 1984
subst 150 0 1 1972 1985
mp 150 346 1986
intro 1987
spec 141 1 346
mp 140 1989 346
mp 97 1988 1990
intro 1991
spec 135 1 346
spec 134 0 1993
mp 1971 1994 346
mp 140 1992 1995
intro 1996
spec 121 1 346
spec 120 143 1998
mp 1964 1999 346
mp 145 2000 346
mp 1971 1997 2001
intro 2002
mp 1965 1967 2003
intro 2004
intro 2005
gen 2006
mp 160 1960 2007
intro 2008
spec 125 1 346
spec 124 0 2010
mp 140 2011 346
spec 47 1 346
mp 47 2012 2013
intro 2014
gen 2015
mp 142 2009 2016
intro 2017
+ 17 143
+ 2019 1
+ 5 143
= 2020 2021
imp 2022 44
all 2023
imp 2024 44
+ 189 5
+ 2026 1
= 2027 18
imp 2028 44
all 2029
imp 2030 44
+ 189 1
= 2032 17
imp 2033 44
all 2034
imp 2035 44
imp 2031 2036
all 2037
spec 80 5 346
spec 2038 1 2039
spec 78 143 2040
= 83 2021
imp 2042 44
all 2043
imp 2044 44
= 2020 82
imp 2046 44
all 2047
imp 2048 44
+ 57 143
+ 2050 1
= 2051 161
imp 2052 44
all 2053
imp 2054 44
= 162 5
imp 2056 44
all 2057
imp 2058 44
= 2051 5
imp 2060 44
all 2061
imp 2062 44
imp 2059 2063
imp 2055 2064
+ 1 143
+ 189 143
+ 2067 1
= 2068 17
imp 2069 44
all 2070
imp 2071 44
= 2068 5
imp 2073 44
all 2074
imp 2075 44
imp 53 2076
imp 2072 2077
all 2078
spec 70 2021 346
spec 2079 6 2080
spec 2065 2066 2081
= 2021 6
= 2019 1
imp 2084 2063
spec 55 2021 346
spec 2085 6 2086
+ 143 5
= 1 82
= 82 1
= 25 37
spec 15 5 346
spec 2091 143 2092
= 1 2019
+ 5 0
s 2095
+ 17 0
s 2097
= 2098 99
add0 5
law 2100
refl 2096
law 2102
subst 2099 2095 5 2101 2103
addS 5 0
law 2105
subst 2084 2096 6 2104 2106
refl 2021
law 2108
subst 2094 2021 6 2107 2109
subst 2090 2021 2088 2093 2110
refl 6
law 2112
subst 2089 6 2088 2111 2113
subst 2084 2088 6 2114 2093
mp 2083 2087 2115
mp 2049 2082 2116
= 7 2021
imp 2118 44
all 2119
imp 2120 44
= 162 82
imp 2122 44
all 2123
imp 2124 44
imp 118 2059
imp 2125 2126
= 1149 17
imp 2128 44
all 2129
imp 2130 44
= 1149 5
imp 2132 44
all 2133
imp 2134 44
imp 53 2135
imp 2131 2136
all 2137
spec 70 6 346
spec 2138 99 2139
spec 2127 2066 2140
mp 87 2141 346
= 99 2066
= 6 1
imp 2144 118
spec 55 99 346
spec 2145 2066 2146
+ 143 1
= 1 2021
spec 15 1 346
spec 14 143 2150
refl 2066
law 2152
subst 2149 2066 2148 2151 2153
= 2021 1
+ 1 0
s 2156
= 2096 99
add0 1
law 2159
refl 2157
law 2161
subst 2158 2156 1 2160 2162
addS 1 0
law 2164
subst 2155 2157 99 2163 2165
subst 2149 2066 99 2166 2153
subst 2144 2066 2148 2151 2167
subst 2144 2148 2066 2154 2168
mp 2143 2147 2169
mp 2121 2142 2170
mp 2045 2117 2171
mp 2025 2041 2172
intro 2173
gen 2174
gen 2175
mp 136 2018 2176
intro 2177
imp 1148 44
spec 120 5 1998
imp 66 44
= 8 57
imp 2182 44
all 2183
imp 2184 44
imp 2181 2185
spec 112 5 346
spec 2186 1 2187
mp 106 2188 346
mp 110 2180 2189
imp 231 66
spec 55 5 346
spec 2191 1 2192
subst 1148 1 5 346 1610
mp 49 2193 2194
mp 53 346 2195
intro 2196
mp 2179 2190 2197
intro 2198
gen 2199
gen 2200
mp 133 2178 2201
intro 2202
= 83 17
imp 2204 44
all 2205
imp 2206 44
spec 95 5 346
= 162 17
imp 2209 44
all 2210
imp 2211 44
imp 53 2059
imp 2212 2213
spec 2138 1 2139
spec 2214 5 2215
imp 343 2059
imp 66 2217
spec 121 5 346
spec 2218 1 2219
mp 53 2220 346
mp 114 2221 346
mp 118 2216 2222
mp 110 2223 346
mp 2207 2208 2224
intro 2225
dne 2226
intro 2227
intro 2228
gen 2229
gen 2230
mp 126 2203 2231
intro 2232
spec 104 1 346
mp 98 2234 346
= 1149 57
imp 2236 44
all 2237
imp 2238 44
spec 2237 1 346
+ 190 5
= 2241 1
= 1 57
+ 189 17
= 1 2244
refl 72
law 2246
subst 2245 72 17 346 2247
refl 17
law 2249
subst 2243 17 72 2248 2250
= 2241 2032
subst 353 5 99 346 1143
+ 1 57
+ 143 2254
+ 57 99
+ 189 6
= 1 2257
= 2257 1
+ 57 2148
+ 189 2088
= 2261 1
+ 143 58
+ 143 2026
= 2264 2148
+ 1 189
= 2032 2266
spec 15 57 346
spec 2267 1 2268
refl 2263
law 2270
subst 2265 58 2254 2269 2271
+ 189 2148
+ 143 2032
= 2273 2274
+ 258 8
+ 258 1
+ 5 2277
= 2276 2278
all 2279
spec 29 57 346
spec 2280 143 2281
spec 2275 1 2282
subst 2262 2263 2255 2272 2283
= 2257 2032
refl 2256
law 2286
subst 2285 99 2148 2168 2287
subst 2259 2260 2255 2284 2288
subst 2258 2256 2255 2289 2287
+ 143 57
+ 2291 1
+ 143 189
+ 2293 5
= 2294 1
+ 2293 1
= 2296 2274
+ 2088 1
+ 143 8
= 2298 2299
all 2300
spec 23 143 346
spec 2301 57 2302
spec 2297 1 2303
subst 2295 2263 2255 2272 2304
= 2241 13
= 190 1
spec 2267 143 2268
= 1 2067
= 2067 1
+ 57 0
s 2311
+ 189 0
s 2313
= 2314 99
add0 57
law 2316
refl 2312
law 2318
subst 2315 2311 57 2317 2319
addS 57 0
law 2321
subst 2310 2312 161 2320 2322
refl 2050
law 2324
subst 2309 2050 161 2323 2325
subst 2307 2050 2291 2308 2326
refl 162
law 2328
subst 2306 161 2291 2327 2329
subst 2242 2292 2255 2305 2330
subst 2242 2255 2256 2290 2331
subst 2252 99 5 2253 2332
subst 2242 72 17 2251 2333
mp 2209 2240 2334
intro 2335
mp 2239 346 2336
intro 2337
gen 2338
mp 102 2235 2339
intro 2340
dne 2341
mp 2212 346 2342
intro 2343
= 57 58
= 1 2311
add0 17
law 2347
refl 2097
law 2349
subst 2346 2097 17 2348 2350
subst 2345 0 1 1972 2351
subst 1147 25 5 346 2352
mp 32 346 2353
intro 2354
dne 2355
mp 2212 346 2356
intro 2357
mp 98 2344 2358
intro 2359
dne 2360
mp 2212 346 2361
intro 2362
gen 2363
mp 52 346 2364
intro 2365
dne 2366
intro 2367
intro 2368
gen 2369
gen 2370
mp 122 2233 2371
intro 2372
imp 118 44
= 8 82
imp 2375 44
all 2376
imp 2377 44
imp 2374 2378
all 2379
imp 112 2380
all 2381
imp 47 44
imp 2383 140
all 2384
ind 112
mp 47 346 2013
intro 2387
dne 2388
intro 2389
gen 2390
mp 2385 2386 2391
= 25 161
imp 2393 44
all 2394
imp 2395 44
= 8 190
imp 2397 44
all 2398
imp 2399 44
spec 89 1 346
spec 88 17 2401
= 2032 5
imp 2403 44
all 2404
imp 2405 44
imp 2406 44
= 8 189
imp 2408 44
all 2409
imp 2410 44
imp 2407 2411
spec 2412 1 346
= 1149 6
imp 2414 44
all 2415
imp 2416 44
imp 2406 2417
spec 89 17 346
spec 2418 1 2419
mp 66 2420 346
subst 2135 99 5 2253 2421
mp 2212 346 2422
intro 2423
mp 2181 2413 2424
mp 2185 2402 2425
subst 2400 99 5 2253 2426
mp 2396 346 2427
intro 2428
gen 2429
mp 102 2235 2430
intro 2431
dne 2432
mp 2378 346 2433
intro 2434
= 8 161
imp 2436 44
all 2437
imp 2438 44
spec 47 6 346
subst 2439 0 1 1972 2440
mp 2378 346 2441
intro 2442
mp 98 2435 2443
intro 2444
dne 2445
intro 2446
gen 2447
intro 2448
gen 2449
mp 2382 2392 2450
mp 113 2373 2451
intro 2452
= 99 0
imp 2454 44
= 6 99
imp 2456 44
all 2457
imp 2458 44
imp 2455 2459
imp 104 2460
all 2461
= 0 0
imp 2463 44
= 0 99
imp 2465 44
all 2466
imp 2467 44
imp 2464 2468
ind 104
refl 0
law 2471
mp 2463 346 2472
intro 2473
dne 2474
intro 2475
mp 2469 2470 2476
= 99 99
spec 2457 1 346
refl 99
law 2480
mp 2478 2479 2481
intro 2482
intro 2483
intro 2484
gen 2485
mp 2462 2477 2486
mp 105 2453 2487
intro 2488
nz 1
law 2490
+ 5 99
= 2492 2095
+ 1 6
= 2494 2156
= 6 0
imp 2495 2496
+ 1 82
= 2498 13
= 82 5
imp 2499 2500
all 2501
spec 41 99 346
spec 2502 0 2503
spec 2497 5 2504
+ 17 6
= 2506 1
+ 82 5
= 2508 1
= 1 2097
refl 2095
law 2511
subst 2510 2095 5 2101 2512
subst 2509 5 2095 2513 346
+ 143 13
= 1 2508
+ 143 17
+ 2517 5
= 2518 1
+ 143 18
= 2520 2148
spec 2091 1 2092
refl 2299
law 2523
subst 2521 8 13 2522 2524
+ 2517 1
+ 143 25
= 2526 2527
spec 2301 5 2302
spec 2528 1 2529
subst 2519 2299 2515 2525 2530
= 2508 13
refl 7
law 2533
subst 2532 6 2088 2111 2534
subst 2509 2298 2515 2531 2535
subst 2516 7 2515 2536 2534
+ 5 2148
+ 17 2088
= 2539 1
+ 17 2148
= 2541 2527
+ 57 8
+ 5 58
= 2543 2544
all 2545
spec 29 5 346
spec 2546 143 2547
spec 2542 1 2548
subst 2540 2299 2515 2525 2549
= 2506 25
refl 2492
law 2552
subst 2551 99 2148 2168 2553
subst 2507 2538 2515 2550 2554
subst 2507 2515 7 2537 2555
subst 2507 7 2095 2514 2556
mp 2493 2505 2557
mp 2454 2491 2558
mp 44 346 2559
intro 2560
gen 2561
mp 93 346 2562
intro 2563
dne 2564
intro 2565
gen 2566
mp 96 2489 2567
intro 2568
spec 2123 1 346
+ 161 5
= 2571 99
= 1 72
refl 25
law 2574
subst 2573 25 5 346 2575
subst 353 5 25 2576 1143
= 2571 1
+ 143 37
s 25
s 72
= 1 2581
= 2581 1
+ 37 143
+ 5 57
+ 2585 143
= 2586 1
+ 1 2517
= 2538 2299
spec 29 1 346
spec 28 143 2590
spec 2589 17 2591
+ 1 2019
+ 5 2050
= 2594 8
= 58 2254
spec 15 17 346
spec 2596 143 2597
refl 2593
law 2599
subst 2595 2019 2517 2598 2600
+ 2585 1
= 2602 2544
spec 23 1 346
spec 22 17 2604
spec 2603 143 2605
subst 2587 2593 2588 2601 2606
subst 2587 2588 2579 2592 2607
s 37
= 1 2586
+ 37 0
s 2611
+ 2585 0
s 2613
= 2614 99
add0 37
law 2616
refl 2612
law 2618
subst 2615 2611 37 2617 2619
addS 37 0
law 2621
subst 2587 2612 2609 2620 2622
refl 2584
law 2624
subst 2610 2584 2609 2623 2625
= 2581 99
spec 2596 1 2597
refl 2580
law 2629
subst 2627 25 37 2628 2630
subst 2583 2609 2584 2626 2631
subst 2583 2584 2579 2608 2632
subst 2582 2580 2579 2633 2630
+ 2291 5
= 2635 1
+ 143 72
= 2637 2148
refl 2527
law 2639
subst 2638 25 37 2628 2640
= 2292 2263
spec 2301 17 2302
spec 2642 1 2643
subst 2636 2527 2579 2641 2644
= 2571 13
= 161 1
= 1 2050
= 2050 1
= 2312 99
refl 2098
law 2651
subst 2650 2097 17 2348 2652
addS 17 0
law 2654
subst 2649 2098 82 2653 2655
refl 2019
law 2657
subst 2648 2019 82 2656 2658
subst 2647 2019 2517 2598 2659
refl 83
law 2661
subst 2646 82 2517 2660 2662
subst 2578 2526 2579 2645 2663
subst 2578 2579 2580 2634 2664
subst 2572 25 5 2577 2665
mp 84 2570 2666
intro 2667
mp 2125 346 2668
intro 2669
gen 2670
mp 52 346 2671
intro 2672
dne 2673
intro 2674
gen 2675
gen 2676
mp 90 2569 2677
intro 2678
= 2032 57
imp 2680 44
all 2681
imp 2682 44
spec 2681 1 346
+ 58 5
= 2685 18
= 2027 58
= 2026 57
imp 2687 2688
+ 258 17
+ 2690 1
= 2691 8
= 2690 5
imp 2692 2693
all 2694
spec 35 58 346
spec 2695 17 2696
spec 2689 5 2697
+ 2026 17
= 2699 1
+ 1 2585
+ 2244 5
= 1 2702
= 2702 1
+ 17 189
+ 2705 5
= 2706 1
+ 5 2254
spec 2546 1 2547
spec 27 57 2709
+ 17 2026
= 2711 25
refl 2544
law 2713
subst 2712 58 2254 2269 2714
+ 2705 1
+ 17 2032
= 2716 2717
= 73 2543
all 2719
spec 23 5 346
spec 2720 57 2721
spec 2718 1 2722
subst 2707 2544 2708 2715 2723
subst 2707 2708 2701 2710 2724
= 2702 13
spec 2267 5 2268
refl 73
law 2728
subst 2726 72 2585 2727 2729
subst 2704 2602 2701 2725 2730
subst 2703 73 2701 2731 2729
+ 2254 5
+ 5 189
+ 2734 17
= 2735 1
+ 1 72
+ 5 2244
= 2738 8
refl 2737
law 2740
subst 2739 72 2585 2727 2741
+ 2734 1
+ 5 2032
= 2743 2744
spec 22 57 2604
spec 2745 5 2746
subst 2736 2737 2701 2742 2747
= 2699 37
refl 2685
law 2750
subst 2749 58 2254 2269 2751
subst 2700 2733 2701 2748 2752
subst 2700 2701 73 2732 2753
subst 2700 73 18 346 2754
mp 2686 2698 2755
mp 59 2684 2756
intro 2757
mp 2683 346 2758
intro 2759
gen 2760
mp 76 346 2761
intro 2762
dne 2763
intro 2764
gen 2765
gen 2766
gen 2767
mp 81 2679 2768
intro 2769
= 2277 57
imp 2771 44
all 2772
imp 2773 44
+ 189 8
= 2775 17
spec 2772 8 346
+ 258 18
= 2778 1
= 1 2026
refl 58
law 2781
subst 2780 58 17 346 2782
subst 2243 17 58 2783 2250
= 2778 13
= 1 2690
refl 2026
law 2787
subst 2786 2026 57 346 2788
subst 1612 57 2026 2789 1614
+ 1 2734
+ 2690 5
= 1 2792
= 2792 1
+ 17 258
+ 2795 5
= 2796 1
+ 5 2266
spec 27 189 2709
+ 258 5
+ 17 2800
= 2801 25
+ 1 258
= 2277 2803
spec 15 189 346
spec 2804 1 2805
refl 2744
law 2807
subst 2802 2032 2266 2806 2808
+ 2795 1
+ 17 2277
= 2810 2811
spec 2720 189 2721
spec 2812 1 2813
subst 2797 2744 2798 2809 2814
subst 2797 2798 2791 2799 2815
= 2792 13
spec 2804 5 2805
refl 2027
law 2819
subst 2817 2026 2734 2818 2820
subst 2794 2743 2791 2816 2821
subst 2793 2027 2791 2822 2820
+ 189 13
+ 5 17
+ 258 2825
= 2826 1
+ 1 2026
+ 5 2690
= 2829 8
refl 2828
law 2831
subst 2830 2026 2734 2818 2832
+ 163 8
+ 163 1
+ 5 2835
= 2834 2836
all 2837
spec 29 189 346
spec 2838 1 2839
spec 2279 5 2840
subst 2827 2828 2791 2833 2841
= 2778 2277
refl 2775
law 2844
subst 2843 8 13 2522 2845
subst 2779 2824 2791 2842 2846
subst 2779 2791 2027 2823 2847
subst 2785 2026 57 2790 2848
subst 2779 58 17 2784 2849
mp 2776 2777 2850
intro 2851
mp 2774 346 2852
intro 2853
gen 2854
mp 61 346 2855
intro 2856
dne 2857
mp 2036 346 2858
intro 2859
gen 2860
mp 61 346 2861
intro 2862
dne 2863
intro 2864
intro 2865
gen 2866
gen 2867
gen 2868
mp 71 2770 2869
intro 2870
= 2095 1
spec 51 0 346
= 2097 1
subst 2874 5 1 346 2101
mp 2872 2873 2875
intro 2876
intro 2877
gen 2878
gen 2879
mp 56 2871 2880
intro 2881
spec 45 1 346
spec 3 1 346
mp 3 2883 2884
intro 2885
gen 2886
mp 48 2882 2887
intro 2888
= 58 25
imp 2890 351
= 2032 8
= 189 5
imp 2892 2893
all 2894
spec 35 17 346
spec 2895 5 2896
spec 2891 1 2897
= 72 1
= 2585 1
spec 14 5 2150
subst 2900 13 8 2901 346
subst 2899 37 8 2902 2628
mp 31 2898 2903
intro 2904
gen 2905
gen 2906
gen 2907
mp 42 2889 2908
intro 2909
+ 17 99
= 2911 2492
imp 2912 32
imp 33 2913
all 2914
= 2095 2156
imp 2916 49
ind 33
subst 2874 2156 1 2160 346
subst 231 2095 1 2919 2513
intro 2920
mp 2917 2918 2921
= 2580 9
inj 25 8
law 2924
+ 57 6
= 2926 1
addS 5 1
law 2928
subst 2927 2492 9 2929 346
= 1 2926
addS 17 1
law 2932
refl 2911
law 2934
subst 2931 2911 2580 2933 2935
subst 2583 2911 9 2930 2936
mp 2923 2925 2937
mp 31 346 2938
intro 2939
intro 2940
gen 2941
mp 2915 2922 2942
gen 2943
gen 2944
mp 36 2910 2945
intro 2946
+ 57 18
= 2948 1
+ 57 17
+ 2950 5
= 2951 1
+ 2825 1
+ 17 57
+ 2954 1
+ 17 58
= 2955 2956
spec 2720 17 2721
spec 2957 1 2958
= 2951 13
spec 2596 5 2597
refl 19
law 2962
subst 2960 18 2825 2961 2963
subst 2952 2953 26 2959 2964
= 1 2951
+ 2950 1
+ 57 25
= 2967 2968
= 2027 2775
all 2970
spec 23 17 346
spec 2971 5 2972
spec 2969 1 2973
subst 2966 19 20 2974 2963
subst 2949 19 26 2965 2975
gen 2976
gen 2977
gen 2978
mp 30 2947 2979
intro 2980
+ 18 99
+ 17 2492
= 2982 2983
imp 21 2984
all 2985
+ 8 0
+ 5 2156
= 2987 2988
ind 21
+ 18 0
= 2991 1
= 18 25
= 1 2095
refl 2156
law 2995
subst 2994 2156 1 2160 2996
refl 8
law 2998
subst 2993 1 2156 2997 2999
add0 8
law 3001
subst 2992 8 2988 3000 3002
mp 2989 2990 3003
+ 2950 6
= 3005 1
s 19
s 2951
= 3008 1
s 20
s 2948
= 3011 1
+ 17 9
s 18
+ 57 3014
= 3015 58
= 1 2506
subst 3017 2492 9 2929 2553
refl 3013
law 3019
subst 3016 9 2492 3018 3020
= 1 3015
addS 17 8
law 3023
subst 3022 3013 3010 3024 3020
subst 3012 3013 2983 3021 3025
= 3008 99
refl 3007
law 3028
subst 3027 19 20 346 3029
subst 3009 3010 2983 3026 3030
addS 18 1
law 3032
subst 3006 3007 2983 3031 3033
intro 3034
gen 3035
mp 2986 3004 3036
gen 3037
gen 3038
mp 24 2981 3039
intro 3040
+ 99 5
= 2492 3042
imp 14 3043
all 3044
= 2156 2
ind 14
+ 0 5
= 1 3048
refl 2
law 3050
subst 3049 2 1 2884 3051
subst 2872 1 2 3052 2160
mp 3046 3047 3053
= 3014 1
s 13
+ 6 17
= 1 3057
spec 11 1 346
spec 10 5 3059
refl 3042
law 3061
subst 3058 3042 3056 3060 3062
= 3014 99
refl 9
law 3065
subst 3064 8 13 346 3066
subst 3055 3056 3042 3063 3067
subst 2507 9 3042 3068 2929
intro 3069
gen 3070
mp 3045 3054 3071
gen 3072
mp 16 3041 3073
intro 3074
+ 6 99
s 2492
= 3076 3077
imp 10 3078
all 3079
+ 99 0
= 3081 2157
ind 10
+ 6 0
= 3084 1
subst 2456 1 2156 2997 2481
add0 99
law 3087
subst 3085 99 2157 3086 3088
mp 3082 3083 3089
+ 82 6
= 3091 1
s 7
s 2508
= 3094 1
s 9
s 3014
= 3097 99
refl 3096
law 3099
subst 3098 9 2492 3018 3100
= 3094 99
refl 3093
law 3103
subst 3102 7 9 346 3104
subst 3095 3096 3077 3101 3105
addS 6 1
law 3107
subst 3092 3093 3077 3106 3108
intro 3109
gen 3110
mp 3080 3090 3111
gen 3112
mp 12 3075 3113
intro 3114
+ 0 99
= 3116 99
imp 3 3117
all 3118
= 1973 0
ind 3
mp 3120 3121 1980
+ 0 6
= 3123 1
s 2
s 3048
= 3126 99
refl 3125
law 3128
subst 3127 2 1 346 3129
addS 0 1
law 3131
subst 3124 3125 99 3130 3132
intro 3133
gen 3134
mp 3119 3122 3135
mp 4 3115 3136"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → (n11 = n12)) → (((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → False) → (n11 = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((n7 = (n10 + n10)) → False)) → False) → False) → (n8 = n9)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → (n11 = n12)) → (((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → False) → (n11 = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((n7 = (n10 + n10)) → False)) → False) → (n8 = n9)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n8) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n9) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n9) * n1))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((n9 = (n13 + n13)) → False)) → False) → (n10 = n11)) → (((((∀ n13 : Nat, ((n9 = (n13 + n13)) → False)) → False) → False) → (n10 = n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n8) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n9) * n7))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((n9 = (n13 + n13)) → False)) → False) → (n10 = n11)) → (((((∀ n13 : Nat, ((n9 = (n13 + n13)) → False)) → False) → False) → (n10 = n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n9) → False)) → False) → ((((∀ n12 : Nat, ((n9 = (n12 + n12)) → False)) → False) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → (n10 = n11))))))))) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n9) * n5))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n9) * n7))) + n13)) → False)) → False) → False)) → False) → (((n10 = n12) → ((n11 = n13) → False)) → False)))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → (n11 = n12)) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → False) → (n11 = n13))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n10 : Nat, (n7 = (n10 + n10))) → False) → (n8 = n9)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → (n11 = n12)) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → False) → (n11 = n13))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → ((∃ n10 : Nat, (n7 = (n10 + n10))) → (n8 = n9)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n8)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n9) * n5))) + n10)))) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n9) * n1))) + n11)))) ∧ (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n12)))) ∧ (((∃ n13 : Nat, (n9 = (n13 + n13))) → (n10 = n11)) ∧ (((∃ n13 : Nat, (n9 = (n13 + n13))) → False) → (n10 = n12))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n8)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n9) * n7))) + n10)))) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) ∧ (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ (((∃ n13 : Nat, (n9 = (n13 + n13))) → (n10 = n11)) ∧ (((∃ n13 : Nat, (n9 = (n13 + n13))) → False) → (n10 = n12))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n9)) → (((∃ n12 : Nat, (n9 = (n12 + n12))) → False) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → (n10 = n11))))))))) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n8)) → (((n9 = (Nat.succ 0)) → False) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n9) * n5))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n9) * n7))) + n13)))) → ((n10 = n12) ∧ (n11 = n13))))))))))))))))))))))))))) :=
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
