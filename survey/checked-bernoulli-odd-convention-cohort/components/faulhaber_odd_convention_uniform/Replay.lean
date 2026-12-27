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
v n13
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
+ 126 40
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
s 33
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 33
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
= 12 35
imp 182 6
all 183
imp 184 6
+ 41 10
= 40 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 185 191
imp 192 6
v n16
* 115 194
s 195
= 12 196
imp 197 6
all 198
imp 199 6
v n17
* 2 196
+ 202 10
= 201 203
imp 204 6
all 205
imp 206 6
imp 207 6
imp 200 208
imp 209 6
v n21
= 12 211
imp 212 6
all 213
imp 214 6
imp 215 111
all 216
all 217
s 13
+ 219 2
v n19
s 221
* 222 30
s 223
= 220 224
imp 225 6
all 226
imp 227 6
* 2 224
+ 229 13
= 10 230
imp 231 6
all 232
imp 233 6
imp 234 6
imp 228 235
imp 236 6
imp 237 6
imp 218 238
imp 239 6
imp 240 6
imp 70 241
imp 242 6
imp 243 6
all 244
imp 245 6
imp 246 6
all 247
imp 248 6
s 4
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
= 147 0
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
s 201
s 312
+ 313 2
= 314 177
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 177 2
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
= 12 201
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
= 161 380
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
= 12 117
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 219 30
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
imp 249 480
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
imp 210 500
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
imp 193 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 181 539
all 540
imp 541 6
imp 176 542
imp 543 6
imp 544 6
imp 159 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 163
imp 554 6
all 555
imp 556 6
+ 168 0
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
imp 193 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 181 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 159 606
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
imp 146 625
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
= 12 326
imp 646 6
all 647
imp 648 6
* 11 177
s 650
= 32 651
imp 652 6
all 653
imp 654 6
* 2 651
+ 656 30
= 71 657
imp 658 6
all 659
imp 660 6
imp 661 6
imp 655 662
imp 663 6
s 20
+ 665 2
= 666 224
imp 667 6
all 668
imp 669 6
+ 229 20
= 10 671
imp 672 6
all 673
imp 674 6
imp 675 6
imp 670 676
imp 677 6
imp 678 6
imp 218 679
imp 680 6
imp 681 6
imp 70 682
imp 683 6
imp 684 6
all 685
imp 686 6
imp 687 6
all 688
imp 689 6
= 12 259
imp 691 6
all 692
imp 693 6
imp 694 111
all 695
all 696
s 177
s 698
* 699 30
s 700
= 220 701
imp 702 6
all 703
imp 704 6
* 2 701
+ 706 13
= 10 707
imp 708 6
all 709
imp 710 6
imp 711 6
imp 705 712
imp 713 6
imp 714 6
imp 697 715
imp 716 6
imp 717 6
imp 70 718
imp 719 6
imp 720 6
all 721
imp 722 6
imp 723 6
all 724
imp 725 6
= 0 51
imp 727 288
= 147 33
imp 729 6
all 730
imp 731 6
= 32 40
imp 733 6
all 734
imp 735 6
* 33 0
+ 737 2
= 738 40
imp 739 6
imp 736 740
imp 741 6
imp 742 6
all 743
imp 744 6
imp 732 745
imp 746 6
imp 728 747
imp 748 6
= 666 20
imp 750 6
all 751
imp 752 6
imp 753 289
+ 20 2
= 755 20
imp 756 6
all 757
imp 758 6
+ 71 0
= 760 71
= 12 377
imp 762 6
all 763
imp 764 6
imp 765 111
all 766
all 767
* 250 30
s 769
= 116 770
imp 771 6
all 772
imp 773 6
* 2 770
+ 775 40
= 10 776
imp 777 6
all 778
imp 779 6
imp 780 6
imp 774 781
imp 782 6
imp 783 6
imp 768 784
imp 785 6
imp 786 6
imp 70 787
imp 788 6
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
= 161 770
imp 796 6
all 797
imp 798 6
+ 775 33
= 10 800
imp 801 6
all 802
imp 803 6
imp 804 6
imp 799 805
imp 806 6
imp 807 6
imp 768 808
imp 809 6
imp 810 6
imp 70 811
imp 812 6
imp 813 6
all 814
imp 815 6
imp 816 6
all 817
imp 818 6
* 50 40
= 820 10
imp 821 6
imp 439 822
imp 823 6
imp 824 6
imp 819 825
imp 826 6
imp 827 6
imp 795 828
imp 829 6
imp 830 6
imp 761 831
imp 832 6
imp 833 6
all 834
imp 835 6
imp 836 6
all 837
imp 838 6
imp 839 6
all 840
imp 841 6
imp 842 6
all 843
imp 844 6
imp 759 845
imp 846 6
imp 754 847
imp 848 6
* 665 71
s 850
= 32 851
imp 852 6
all 853
imp 854 6
* 2 851
+ 856 30
= 258 857
imp 858 6
all 859
imp 860 6
imp 861 6
imp 855 862
imp 863 6
* 10 30
* 865 2
= 40 866
imp 867 6
imp 864 868
imp 869 6
imp 870 6
imp 849 871
imp 872 6
imp 873 6
imp 749 874
imp 875 6
imp 876 6
imp 726 877
imp 878 6
imp 879 6
imp 690 880
imp 881 6
imp 882 6
all 883
imp 884 6
imp 885 6
all 886
imp 887 6
imp 888 6
all 889
imp 890 6
imp 891 6
all 892
imp 893 6
imp 894 6
all 895
imp 896 6
imp 664 897
imp 649 898
all 899
all 900
* 11 20
s 902
= 32 903
imp 904 6
all 905
imp 906 6
* 2 903
+ 908 30
= 117 909
imp 910 6
all 911
imp 912 6
imp 913 6
imp 907 914
imp 915 6
* 665 117
s 917
= 32 918
imp 919 6
all 920
imp 921 6
* 2 918
+ 923 30
= 177 924
imp 925 6
all 926
imp 927 6
imp 928 6
imp 922 929
imp 930 6
imp 931 868
imp 932 6
imp 933 6
imp 849 934
imp 935 6
imp 936 6
imp 749 937
imp 938 6
imp 939 6
imp 726 940
imp 941 6
imp 942 6
imp 690 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 951 6
all 952
imp 953 6
imp 954 6
all 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 916 960
imp 649 961
all 962
all 963
= 12 566
imp 965 6
all 966
imp 967 6
imp 968 111
all 969
all 970
+ 259 2
s 326
* 973 30
s 974
= 972 975
imp 976 6
all 977
imp 978 6
* 2 975
+ 980 258
= 10 981
imp 982 6
all 983
imp 984 6
imp 985 6
imp 979 986
imp 987 6
imp 988 6
imp 971 989
imp 990 6
imp 991 6
imp 70 992
imp 993 6
imp 994 6
all 995
imp 996 6
imp 997 6
all 998
imp 999 6
+ 0 2
= 1001 4
imp 1002 6
all 1003
imp 1004 6
* 115 30
s 1006
= 161 1007
imp 1008 6
all 1009
imp 1010 6
* 2 1007
+ 1012 33
= 10 1013
imp 1014 6
all 1015
imp 1016 6
imp 1017 6
imp 1011 1018
imp 1019 6
= 32 13
imp 1021 6
all 1022
imp 1023 6
* 115 201
s 1025
= 12 1026
imp 1027 6
all 1028
imp 1029 6
v n18
* 2 1026
+ 1032 10
= 1031 1033
imp 1034 6
all 1035
imp 1036 6
imp 1037 6
imp 1030 1038
imp 1039 6
+ 72 2
= 1041 40
imp 1042 6
all 1043
imp 1044 6
imp 1045 319
+ 40 2
= 1047 71
imp 1048 6
all 1049
imp 1050 6
+ 117 0
= 1052 4
= 12 1031
imp 1054 6
all 1055
imp 1056 6
imp 1057 111
all 1058
all 1059
s 194
* 1061 30
s 1062
= 116 1063
imp 1064 6
all 1065
imp 1066 6
* 2 1063
+ 1068 40
= 10 1069
imp 1070 6
all 1071
imp 1072 6
imp 1073 6
imp 1067 1074
imp 1075 6
imp 1076 6
imp 1060 1077
imp 1078 6
imp 1079 6
imp 70 1080
imp 1081 6
imp 1082 6
all 1083
imp 1084 6
imp 1085 6
all 1086
imp 1087 6
= 12 4
imp 1089 6
all 1090
imp 1091 6
imp 1092 111
all 1093
all 1094
* 259 30
s 1096
= 161 1097
imp 1098 6
all 1099
imp 1100 6
* 2 1097
+ 1102 33
= 10 1103
imp 1104 6
all 1105
imp 1106 6
imp 1107 6
imp 1101 1108
imp 1109 6
imp 1110 6
imp 1095 1111
imp 1112 6
imp 1113 6
imp 70 1114
imp 1115 6
imp 1116 6
all 1117
imp 1118 6
imp 1119 6
all 1120
imp 1121 6
imp 1122 445
imp 1123 6
imp 1124 6
imp 1088 1125
imp 1126 6
imp 1127 6
imp 1053 1128
imp 1129 6
imp 1130 6
all 1131
imp 1132 6
imp 1133 6
all 1134
imp 1135 6
imp 1136 6
all 1137
imp 1138 6
imp 1139 6
all 1140
imp 1141 6
imp 1051 1142
imp 1143 6
imp 1046 1144
imp 1145 6
= 10 50
imp 1147 6
imp 1146 1148
imp 1149 6
imp 1150 6
imp 1040 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
imp 1156 6
all 1157
imp 1158 6
imp 1159 528
imp 1160 6
imp 1161 6
imp 193 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 1024 1170
all 1171
imp 1172 6
imp 1020 1173
imp 1174 6
imp 1175 6
imp 159 1176
imp 1177 6
imp 1178 6
all 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
= 3 1007
imp 1185 6
all 1186
imp 1187 6
+ 1012 0
= 10 1189
imp 1190 6
all 1191
imp 1192 6
imp 1193 6
imp 1188 1194
imp 1195 6
* 115 377
s 1197
= 12 1198
imp 1199 6
all 1200
imp 1201 6
* 2 1198
+ 1203 10
= 194 1204
imp 1205 6
all 1206
imp 1207 6
imp 1208 6
imp 1202 1209
imp 1210 6
imp 1211 1151
imp 1212 6
imp 1213 6
all 1214
imp 1215 6
imp 1216 6
all 1217
imp 1218 6
imp 1219 528
imp 1220 6
imp 1221 6
imp 193 1222
imp 1223 6
imp 1224 6
all 1225
imp 1226 6
imp 1227 6
all 1228
imp 1229 6
imp 1024 1230
all 1231
imp 1232 6
imp 1196 1233
imp 1234 6
imp 1235 6
imp 159 1236
imp 1237 6
imp 1238 6
all 1239
imp 1240 6
imp 1241 6
all 1242
imp 1243 6
* 10 258
+ 2 1245
= 30 1246
imp 1244 1247
imp 1184 1248
imp 1005 1249
all 1250
all 1251
all 1252
imp 1253 6
imp 1000 1254
imp 1255 6
imp 1256 6
imp 964 1257
imp 1258 6
imp 1259 6
imp 901 1260
imp 1261 6
imp 1262 6
imp 645 1263
imp 1264 6
imp 1265 6
all 1266
imp 1267 6
imp 1268 6
all 1269
imp 1270 6
imp 1271 6
all 1272
imp 1273 6
imp 1274 6
all 1275
imp 1276 6
= 3 177
imp 1278 6
all 1279
imp 1280 6
= 55 0
imp 1282 6
all 1283
imp 1284 6
+ 2 2
= 0 1286
imp 1287 6
all 1288
imp 1289 6
imp 1290 6
= 30 2
imp 49 1292
imp 29 1293
imp 1291 1294
imp 1285 1295
imp 1281 1296
all 1297
all 1298
all 1299
imp 1300 6
imp 1277 1301
imp 1302 6
imp 1303 6
all 1304
imp 1305 6
imp 1306 6
all 1307
imp 1308 6
imp 1309 6
all 1310
imp 1311 6
imp 1312 6
all 1313
imp 1314 6
imp 1315 6
all 1316
imp 1317 6
all 1318
= 12 40
imp 1320 6
all 1321
imp 1322 6
* 160 71
s 1324
= 12 1325
imp 1326 6
all 1327
imp 1328 6
* 2 1325
+ 1330 10
= 258 1331
imp 1332 6
all 1333
imp 1334 6
imp 1335 6
imp 1329 1336
imp 1337 6
* 160 117
s 1339
= 32 1340
imp 1341 6
all 1342
imp 1343 6
* 2 1340
+ 1345 30
= 177 1346
imp 1347 6
all 1348
imp 1349 6
imp 1350 6
imp 1344 1351
imp 1352 6
= 33 1286
imp 1354 6
all 1355
imp 1356 6
= 10 30
imp 1357 1358
imp 1357 6
= 10 2
imp 1360 1361
imp 1362 6
imp 1359 1363
imp 1364 6
imp 1365 6
imp 1353 1366
imp 1367 6
imp 1368 6
imp 1338 1369
imp 1370 6
imp 1371 6
all 1372
imp 1373 6
imp 1374 6
all 1375
imp 1376 6
imp 91 1377
imp 1323 1378
all 1379
all 1380
imp 1381 6
all 1382
imp 1383 6
imp 1384 6
all 1385
imp 1386 6
all 1387
all 1388
all 1389
all 1390
all 1391
= 1001 177
imp 1393 6
all 1394
imp 1395 6
* 115 221
s 1397
= 12 1398
imp 1399 6
all 1400
imp 1401 6
* 2 1398
+ 1403 10
= 328 1404
imp 1405 6
all 1406
imp 1407 6
imp 1408 6
imp 1402 1409
imp 1410 6
imp 1411 1151
imp 1412 6
imp 1413 6
all 1414
imp 1415 6
imp 1416 6
all 1417
imp 1418 6
imp 1419 528
imp 1420 6
imp 1421 6
imp 193 1422
imp 1423 6
imp 1424 6
all 1425
imp 1426 6
imp 1427 6
all 1428
imp 1429 6
imp 1024 1430
all 1431
imp 1432 6
imp 1020 1433
imp 1434 6
imp 1435 6
imp 159 1436
imp 1437 6
imp 1438 6
all 1439
imp 1440 6
imp 1441 6
all 1442
imp 1443 6
imp 1196 1173
imp 1445 6
imp 1446 6
imp 159 1447
imp 1448 6
imp 1449 6
all 1450
imp 1451 6
imp 1452 6
all 1453
imp 1454 6
* 10 20
+ 2 1456
= 30 1457
imp 1455 1458
imp 1444 1459
imp 1396 1460
all 1461
all 1462
all 1463
* 11 40
s 1465
= 32 1466
imp 1467 6
all 1468
imp 1469 6
* 2 1466
+ 1471 30
= 13 1472
imp 1473 6
all 1474
imp 1475 6
imp 1476 6
imp 1470 1477
imp 1478 6
* 160 4
s 1480
= 12 1481
imp 1482 6
all 1483
imp 1484 6
* 2 1481
+ 1486 10
= 566 1487
imp 1488 6
all 1489
imp 1490 6
imp 1491 6
imp 1485 1492
imp 1493 6
* 160 258
s 1495
= 32 1496
imp 1497 6
all 1498
imp 1499 6
* 2 1496
+ 1501 30
= 326 1502
imp 1503 6
all 1504
imp 1505 6
imp 1506 6
imp 1500 1507
imp 1508 6
imp 1509 1366
imp 1510 6
imp 1511 6
imp 1494 1512
imp 1513 6
imp 1514 6
all 1515
imp 1516 6
imp 1517 6
all 1518
imp 1519 6
imp 1479 1520
imp 409 1521
all 1522
all 1523
= 12 1496
imp 1525 6
all 1526
imp 1527 6
+ 1501 10
= 326 1529
imp 1530 6
all 1531
imp 1532 6
imp 1533 6
imp 1528 1534
imp 1535 6
= 32 1481
imp 1537 6
all 1538
imp 1539 6
+ 1486 30
= 566 1541
imp 1542 6
all 1543
imp 1544 6
imp 1545 6
imp 1540 1546
imp 1547 6
imp 1548 1366
imp 1549 6
imp 1550 6
imp 1536 1551
imp 1552 6
imp 1553 6
all 1554
imp 1555 6
imp 1556 6
all 1557
imp 1558 6
imp 91 1559
imp 409 1560
all 1561
all 1562
* 115 4
s 1564
= 12 1565
imp 1566 6
all 1567
imp 1568 6
* 2 1565
+ 1570 10
= 566 1571
imp 1572 6
all 1573
imp 1574 6
imp 1575 6
imp 1569 1576
imp 1577 6
imp 1578 1151
imp 1579 6
imp 1580 6
all 1581
imp 1582 6
imp 1583 6
all 1584
imp 1585 6
imp 1586 528
imp 1587 6
imp 1588 6
imp 193 1589
imp 1590 6
imp 1591 6
all 1592
imp 1593 6
imp 1594 6
all 1595
imp 1596 6
imp 1024 1597
all 1598
imp 1599 6
imp 1020 1600
imp 1601 6
imp 1602 6
imp 159 1603
imp 1604 6
imp 1605 6
all 1606
imp 1607 6
imp 1608 6
all 1609
imp 1610 6
* 115 258
s 1612
= 12 1613
imp 1614 6
all 1615
imp 1616 6
* 2 1613
+ 1618 10
= 326 1619
imp 1620 6
all 1621
imp 1622 6
imp 1623 6
imp 1617 1624
imp 1625 6
imp 1626 1151
imp 1627 6
imp 1628 6
all 1629
imp 1630 6
imp 1631 6
all 1632
imp 1633 6
imp 1634 528
imp 1635 6
imp 1636 6
imp 193 1637
imp 1638 6
imp 1639 6
all 1640
imp 1641 6
imp 1642 6
all 1643
imp 1644 6
imp 1024 1645
all 1646
imp 1647 6
imp 1196 1648
imp 1649 6
imp 1650 6
imp 159 1651
imp 1652 6
imp 1653 6
all 1654
imp 1655 6
imp 1656 6
all 1657
imp 1658 6
= 10 53
+ 2 20
= 30 1661
imp 1660 1662
imp 1660 6
imp 1664 1292
imp 1665 6
imp 1663 1666
imp 1667 6
imp 1659 1668
imp 1611 1669
imp 1396 1670
all 1671
all 1672
all 1673
imp 1563 1674
imp 1524 1675
imp 1464 1676
all 1677
all 1678
all 1679
all 1680
all 1681
all 1682
all 1683
all 1684
all 1685
all 1686
imp 1659 1458
imp 1611 1688
imp 1396 1689
all 1690
all 1691
all 1692
imp 1277 1693
all 1694
all 1695
all 1696
all 1697
all 1698
all 1699
= 12 0
imp 1701 6
all 1702
imp 1703 6
* 11 13
s 1705
= 32 1706
imp 1707 6
all 1708
imp 1709 6
* 2 1706
+ 1711 30
= 20 1712
imp 1713 6
all 1714
imp 1715 6
imp 1716 6
imp 1710 1717
imp 1718 6
* 160 326
s 1720
= 12 1721
imp 1722 6
all 1723
imp 1724 6
* 2 1721
+ 1726 10
= 4 1727
imp 1728 6
all 1729
imp 1730 6
imp 1731 6
imp 1725 1732
imp 1733 6
= 32 1325
imp 1735 6
all 1736
imp 1737 6
+ 1330 30
= 258 1739
imp 1740 6
all 1741
imp 1742 6
imp 1743 6
imp 1738 1744
imp 1745 6
imp 1746 1366
imp 1747 6
imp 1748 6
imp 1734 1749
imp 1750 6
imp 1751 6
all 1752
imp 1753 6
imp 1754 6
all 1755
imp 1756 6
imp 1719 1757
imp 1704 1758
all 1759
all 1760
* 11 33
s 1762
= 32 1763
imp 1764 6
all 1765
imp 1766 6
* 2 1763
+ 1768 30
= 40 1769
imp 1770 6
all 1771
imp 1772 6
imp 1773 6
imp 1767 1774
imp 1775 6
= 32 1721
imp 1777 6
all 1778
imp 1779 6
+ 1726 30
= 4 1781
imp 1782 6
all 1783
imp 1784 6
imp 1785 6
imp 1780 1786
imp 1787 6
imp 1788 1366
imp 1789 6
imp 1790 6
imp 1338 1791
imp 1792 6
imp 1793 6
all 1794
imp 1795 6
imp 1796 6
all 1797
imp 1798 6
imp 1776 1799
imp 1704 1800
all 1801
all 1802
= 3 33
imp 1804 6
all 1805
imp 1806 6
* 1 258
s 1808
= 12 1809
imp 1810 6
all 1811
imp 1812 6
* 2 1809
+ 1814 10
= 326 1815
imp 1816 6
all 1817
imp 1818 6
imp 1819 6
imp 1813 1820
imp 1821 6
* 1 177
s 1823
= 32 1824
imp 1825 6
all 1826
imp 1827 6
* 2 1824
+ 1829 30
= 71 1830
imp 1831 6
all 1832
imp 1833 6
imp 1834 6
imp 1828 1835
imp 1836 6
imp 1837 1292
imp 1822 1838
imp 1291 1839
imp 1285 1840
imp 1807 1841
all 1842
all 1843
all 1844
= 116 13
imp 1846 6
all 1847
imp 1848 6
= 33 53
imp 1850 6
= 161 1565
imp 1852 6
all 1853
imp 1854 6
+ 1570 33
= 566 1856
imp 1857 6
all 1858
imp 1859 6
imp 1860 6
imp 1855 1861
imp 1862 6
= 3 1613
imp 1864 6
all 1865
imp 1866 6
+ 1618 0
= 326 1868
imp 1869 6
all 1870
imp 1871 6
imp 1872 6
imp 1867 1873
imp 1874 6
* 115 177
s 1876
= 12 1877
imp 1878 6
all 1879
imp 1880 6
* 2 1877
+ 1882 10
= 71 1883
imp 1884 6
all 1885
imp 1886 6
imp 1887 6
imp 1881 1888
imp 1889 6
* 115 20
s 1891
= 32 1892
imp 1893 6
all 1894
imp 1895 6
* 2 1892
+ 1897 30
= 117 1898
imp 1899 6
all 1900
imp 1901 6
imp 1902 6
imp 1896 1903
imp 1904 6
= 0 30
imp 1361 6
imp 1906 1907
imp 1908 6
imp 1905 1909
imp 1890 1910
imp 1875 1911
imp 1863 1912
imp 1851 1913
imp 1849 1914
all 1915
all 1916
all 1917
all 1918
all 1919
imp 1845 1920
imp 1803 1921
imp 1761 1922
all 1923
all 1924
all 1925
all 1926
all 1927
all 1928
all 1929
all 1930
all 1931
= 3 201
imp 1933 6
all 1934
imp 1935 6
imp 1936 641
all 1937
all 1938
all 1939
= 12 194
imp 1941 6
all 1942
imp 1943 6
* 11 4
s 1945
= 32 1946
imp 1947 6
all 1948
imp 1949 6
* 2 1946
+ 1951 30
= 566 1952
imp 1953 6
all 1954
imp 1955 6
imp 1956 6
imp 1950 1957
imp 1958 6
= 12 331
imp 1960 6
all 1961
imp 1962 6
imp 1963 111
all 1964
all 1965
* 341 30
s 1967
= 666 1968
imp 1969 6
all 1970
imp 1971 6
* 2 1968
+ 1973 20
= 10 1974
imp 1975 6
all 1976
imp 1977 6
imp 1978 6
imp 1972 1979
imp 1980 6
imp 1981 6
imp 1966 1982
imp 1983 6
imp 1984 6
imp 70 1985
imp 1986 6
imp 1987 6
all 1988
imp 1989 6
imp 1990 6
all 1991
imp 1992 6
imp 1993 880
imp 1994 6
imp 1995 6
all 1996
imp 1997 6
imp 1998 6
all 1999
imp 2000 6
imp 2001 6
all 2002
imp 2003 6
imp 2004 6
all 2005
imp 2006 6
imp 2007 6
all 2008
imp 2009 6
imp 1959 2010
imp 1944 2011
all 2012
all 2013
* 11 258
s 2015
= 32 2016
imp 2017 6
all 2018
imp 2019 6
* 2 2016
+ 2021 30
= 326 2022
imp 2023 6
all 2024
imp 2025 6
imp 2026 6
imp 2020 2027
imp 2028 6
imp 1993 943
imp 2030 6
imp 2031 6
all 2032
imp 2033 6
imp 2034 6
all 2035
imp 2036 6
imp 2037 6
all 2038
imp 2039 6
imp 2040 6
all 2041
imp 2042 6
imp 2043 6
all 2044
imp 2045 6
imp 2029 2046
imp 1944 2047
all 2048
all 2049
+ 378 2
= 2051 1063
imp 2052 6
all 2053
imp 2054 6
+ 1068 377
= 10 2056
imp 2057 6
all 2058
imp 2059 6
imp 2060 6
imp 2055 2061
imp 2062 6
imp 2063 6
imp 1060 2064
imp 2065 6
imp 2066 6
imp 70 2067
imp 2068 6
imp 2069 6
all 2070
imp 2071 6
imp 2072 6
all 2073
imp 2074 6
= 1001 201
imp 2076 6
all 2077
imp 2078 6
* 115 211
s 2080
= 12 2081
imp 2082 6
all 2083
imp 2084 6
v n22
* 2 2081
+ 2087 10
= 2086 2088
imp 2089 6
all 2090
imp 2091 6
imp 2092 6
imp 2085 2093
imp 2094 6
imp 2095 1151
imp 2096 6
imp 2097 6
all 2098
imp 2099 6
imp 2100 6
all 2101
imp 2102 6
imp 2103 528
imp 2104 6
imp 2105 6
imp 193 2106
imp 2107 6
imp 2108 6
all 2109
imp 2110 6
imp 2111 6
all 2112
imp 2113 6
imp 1024 2114
all 2115
imp 2116 6
imp 1020 2117
imp 2118 6
imp 2119 6
imp 159 2120
imp 2121 6
imp 2122 6
all 2123
imp 2124 6
imp 2125 6
all 2126
imp 2127 6
imp 1196 1433
imp 2129 6
imp 2130 6
imp 159 2131
imp 2132 6
imp 2133 6
all 2134
imp 2135 6
imp 2136 6
all 2137
imp 2138 6
* 10 377
+ 2 2140
= 30 2141
imp 2139 2142
imp 2128 2143
imp 2079 2144
all 2145
all 2146
all 2147
imp 2148 6
imp 2075 2149
imp 2150 6
imp 2151 6
imp 2050 2152
imp 2153 6
imp 2154 6
imp 2014 2155
imp 2156 6
imp 2157 6
imp 1940 2158
imp 2159 6
imp 2160 6
all 2161
imp 2162 6
imp 2163 6
all 2164
imp 2165 6
imp 2166 6
all 2167
imp 2168 6
imp 2169 6
all 2170
imp 2171 6
* 160 177
s 2173
= 32 2174
imp 2175 6
all 2176
imp 2177 6
* 2 2174
+ 2179 30
= 71 2180
imp 2181 6
all 2182
imp 2183 6
imp 2184 6
imp 2178 2185
imp 2186 6
imp 2187 1366
imp 2188 6
imp 2189 6
imp 1536 2190
imp 2191 6
imp 2192 6
all 2193
imp 2194 6
imp 2195 6
all 2196
imp 2197 6
imp 1479 2198
imp 649 2199
all 2200
all 2201
= 12 2174
imp 2203 6
all 2204
imp 2205 6
+ 2179 10
= 71 2207
imp 2208 6
all 2209
imp 2210 6
imp 2211 6
imp 2206 2212
imp 2213 6
imp 2214 1512
imp 2215 6
imp 2216 6
all 2217
imp 2218 6
imp 2219 6
all 2220
imp 2221 6
imp 91 2222
imp 649 2223
all 2224
all 2225
+ 2 258
= 30 2227
imp 1660 2228
imp 2229 1666
imp 2230 6
imp 1659 2231
imp 1611 2232
imp 1005 2233
all 2234
all 2235
all 2236
* 1 71
s 2238
= 12 2239
imp 2240 6
all 2241
imp 2242 6
* 2 2239
+ 2244 10
= 258 2245
imp 2246 6
all 2247
imp 2248 6
imp 2249 6
imp 2243 2250
imp 2251 6
* 1 117
s 2253
= 32 2254
imp 2255 6
all 2256
imp 2257 6
* 2 2254
+ 2259 30
= 177 2260
imp 2261 6
all 2262
imp 2263 6
imp 2264 6
imp 2258 2265
imp 2266 6
imp 2267 1292
imp 2252 2268
imp 1291 2269
imp 1285 2270
imp 9 2271
all 2272
all 2273
all 2274
= 116 377
imp 2276 6
all 2277
imp 2278 6
* 115 326
s 2280
= 161 2281
imp 2282 6
all 2283
imp 2284 6
* 2 2281
+ 2286 33
= 4 2287
imp 2288 6
all 2289
imp 2290 6
imp 2291 6
imp 2285 2292
imp 2293 6
* 115 71
s 2295
= 3 2296
imp 2297 6
all 2298
imp 2299 6
* 2 2296
+ 2301 0
= 258 2302
imp 2303 6
all 2304
imp 2305 6
imp 2306 6
imp 2300 2307
imp 2308 6
* 115 117
s 2310
= 12 2311
imp 2312 6
all 2313
imp 2314 6
* 2 2311
+ 2316 10
= 177 2317
imp 2318 6
all 2319
imp 2320 6
imp 2321 6
imp 2315 2322
imp 2323 6
* 115 13
s 2325
= 32 2326
imp 2327 6
all 2328
imp 2329 6
* 2 2326
+ 2331 30
= 20 2332
imp 2333 6
all 2334
imp 2335 6
imp 2336 6
imp 2330 2337
imp 2338 6
imp 2339 1909
imp 2324 2340
imp 2309 2341
imp 2294 2342
imp 1851 2343
imp 2279 2344
all 2345
all 2346
all 2347
all 2348
all 2349
imp 2350 6
imp 2275 2351
imp 2352 6
imp 2353 6
imp 2237 2354
imp 2355 6
imp 2356 6
imp 2226 2357
imp 2358 6
imp 2359 6
imp 2202 2360
imp 2361 6
imp 2362 6
imp 2172 2363
imp 2364 6
imp 2365 6
all 2366
imp 2367 6
imp 2368 6
all 2369
imp 2370 6
imp 2371 6
all 2372
imp 2373 6
imp 2374 6
all 2375
imp 2376 6
imp 2377 6
all 2378
imp 2379 6
imp 2380 6
all 2381
imp 2382 6
imp 2383 6
all 2384
imp 2385 6
imp 2386 6
all 2387
imp 2388 6
imp 2389 6
all 2390
imp 2391 6
all 2392
imp 1932 2393
imp 1700 2394
imp 1687 2395
imp 1392 2396
imp 1319 2397"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n13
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
+ 126 40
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
s 33
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 33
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
= 12 35
imp 182 6
all 183
imp 184 6
+ 41 10
= 40 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 185 191
imp 192 6
v n16
* 115 194
s 195
= 12 196
imp 197 6
all 198
imp 199 6
v n17
* 2 196
+ 202 10
= 201 203
imp 204 6
all 205
imp 206 6
imp 207 6
imp 200 208
imp 209 6
v n21
= 12 211
imp 212 6
all 213
imp 214 6
imp 215 111
all 216
all 217
s 13
+ 219 2
v n19
s 221
* 222 30
s 223
= 220 224
imp 225 6
all 226
imp 227 6
* 2 224
+ 229 13
= 10 230
imp 231 6
all 232
imp 233 6
imp 234 6
imp 228 235
imp 236 6
imp 237 6
imp 218 238
imp 239 6
imp 240 6
imp 70 241
imp 242 6
imp 243 6
all 244
imp 245 6
imp 246 6
all 247
imp 248 6
s 4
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
= 147 0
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
s 201
s 312
+ 313 2
= 314 177
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 177 2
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
= 12 201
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
= 161 380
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
= 12 117
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 219 30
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
imp 249 480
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
imp 210 500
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
imp 193 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 181 539
all 540
imp 541 6
imp 176 542
imp 543 6
imp 544 6
imp 159 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 163
imp 554 6
all 555
imp 556 6
+ 168 0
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
imp 193 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 181 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 159 606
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
imp 146 625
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
= 12 326
imp 646 6
all 647
imp 648 6
* 11 177
s 650
= 32 651
imp 652 6
all 653
imp 654 6
* 2 651
+ 656 30
= 71 657
imp 658 6
all 659
imp 660 6
imp 661 6
imp 655 662
imp 663 6
s 20
+ 665 2
= 666 224
imp 667 6
all 668
imp 669 6
+ 229 20
= 10 671
imp 672 6
all 673
imp 674 6
imp 675 6
imp 670 676
imp 677 6
imp 678 6
imp 218 679
imp 680 6
imp 681 6
imp 70 682
imp 683 6
imp 684 6
all 685
imp 686 6
imp 687 6
all 688
imp 689 6
= 12 259
imp 691 6
all 692
imp 693 6
imp 694 111
all 695
all 696
s 177
s 698
* 699 30
s 700
= 220 701
imp 702 6
all 703
imp 704 6
* 2 701
+ 706 13
= 10 707
imp 708 6
all 709
imp 710 6
imp 711 6
imp 705 712
imp 713 6
imp 714 6
imp 697 715
imp 716 6
imp 717 6
imp 70 718
imp 719 6
imp 720 6
all 721
imp 722 6
imp 723 6
all 724
imp 725 6
= 0 51
imp 727 288
= 147 33
imp 729 6
all 730
imp 731 6
= 32 40
imp 733 6
all 734
imp 735 6
* 33 0
+ 737 2
= 738 40
imp 739 6
imp 736 740
imp 741 6
imp 742 6
all 743
imp 744 6
imp 732 745
imp 746 6
imp 728 747
imp 748 6
= 666 20
imp 750 6
all 751
imp 752 6
imp 753 289
+ 20 2
= 755 20
imp 756 6
all 757
imp 758 6
+ 71 0
= 760 71
= 12 377
imp 762 6
all 763
imp 764 6
imp 765 111
all 766
all 767
* 250 30
s 769
= 116 770
imp 771 6
all 772
imp 773 6
* 2 770
+ 775 40
= 10 776
imp 777 6
all 778
imp 779 6
imp 780 6
imp 774 781
imp 782 6
imp 783 6
imp 768 784
imp 785 6
imp 786 6
imp 70 787
imp 788 6
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
= 161 770
imp 796 6
all 797
imp 798 6
+ 775 33
= 10 800
imp 801 6
all 802
imp 803 6
imp 804 6
imp 799 805
imp 806 6
imp 807 6
imp 768 808
imp 809 6
imp 810 6
imp 70 811
imp 812 6
imp 813 6
all 814
imp 815 6
imp 816 6
all 817
imp 818 6
* 50 40
= 820 10
imp 821 6
imp 439 822
imp 823 6
imp 824 6
imp 819 825
imp 826 6
imp 827 6
imp 795 828
imp 829 6
imp 830 6
imp 761 831
imp 832 6
imp 833 6
all 834
imp 835 6
imp 836 6
all 837
imp 838 6
imp 839 6
all 840
imp 841 6
imp 842 6
all 843
imp 844 6
imp 759 845
imp 846 6
imp 754 847
imp 848 6
* 665 71
s 850
= 32 851
imp 852 6
all 853
imp 854 6
* 2 851
+ 856 30
= 258 857
imp 858 6
all 859
imp 860 6
imp 861 6
imp 855 862
imp 863 6
* 10 30
* 865 2
= 40 866
imp 867 6
imp 864 868
imp 869 6
imp 870 6
imp 849 871
imp 872 6
imp 873 6
imp 749 874
imp 875 6
imp 876 6
imp 726 877
imp 878 6
imp 879 6
imp 690 880
imp 881 6
imp 882 6
all 883
imp 884 6
imp 885 6
all 886
imp 887 6
imp 888 6
all 889
imp 890 6
imp 891 6
all 892
imp 893 6
imp 894 6
all 895
imp 896 6
imp 664 897
imp 649 898
all 899
all 900
* 11 20
s 902
= 32 903
imp 904 6
all 905
imp 906 6
* 2 903
+ 908 30
= 117 909
imp 910 6
all 911
imp 912 6
imp 913 6
imp 907 914
imp 915 6
* 665 117
s 917
= 32 918
imp 919 6
all 920
imp 921 6
* 2 918
+ 923 30
= 177 924
imp 925 6
all 926
imp 927 6
imp 928 6
imp 922 929
imp 930 6
imp 931 868
imp 932 6
imp 933 6
imp 849 934
imp 935 6
imp 936 6
imp 749 937
imp 938 6
imp 939 6
imp 726 940
imp 941 6
imp 942 6
imp 690 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 951 6
all 952
imp 953 6
imp 954 6
all 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 916 960
imp 649 961
all 962
all 963
= 12 566
imp 965 6
all 966
imp 967 6
imp 968 111
all 969
all 970
+ 259 2
s 326
* 973 30
s 974
= 972 975
imp 976 6
all 977
imp 978 6
* 2 975
+ 980 258
= 10 981
imp 982 6
all 983
imp 984 6
imp 985 6
imp 979 986
imp 987 6
imp 988 6
imp 971 989
imp 990 6
imp 991 6
imp 70 992
imp 993 6
imp 994 6
all 995
imp 996 6
imp 997 6
all 998
imp 999 6
+ 0 2
= 1001 4
imp 1002 6
all 1003
imp 1004 6
* 115 30
s 1006
= 161 1007
imp 1008 6
all 1009
imp 1010 6
* 2 1007
+ 1012 33
= 10 1013
imp 1014 6
all 1015
imp 1016 6
imp 1017 6
imp 1011 1018
imp 1019 6
= 32 13
imp 1021 6
all 1022
imp 1023 6
* 115 201
s 1025
= 12 1026
imp 1027 6
all 1028
imp 1029 6
v n18
* 2 1026
+ 1032 10
= 1031 1033
imp 1034 6
all 1035
imp 1036 6
imp 1037 6
imp 1030 1038
imp 1039 6
+ 72 2
= 1041 40
imp 1042 6
all 1043
imp 1044 6
imp 1045 319
+ 40 2
= 1047 71
imp 1048 6
all 1049
imp 1050 6
+ 117 0
= 1052 4
= 12 1031
imp 1054 6
all 1055
imp 1056 6
imp 1057 111
all 1058
all 1059
s 194
* 1061 30
s 1062
= 116 1063
imp 1064 6
all 1065
imp 1066 6
* 2 1063
+ 1068 40
= 10 1069
imp 1070 6
all 1071
imp 1072 6
imp 1073 6
imp 1067 1074
imp 1075 6
imp 1076 6
imp 1060 1077
imp 1078 6
imp 1079 6
imp 70 1080
imp 1081 6
imp 1082 6
all 1083
imp 1084 6
imp 1085 6
all 1086
imp 1087 6
= 12 4
imp 1089 6
all 1090
imp 1091 6
imp 1092 111
all 1093
all 1094
* 259 30
s 1096
= 161 1097
imp 1098 6
all 1099
imp 1100 6
* 2 1097
+ 1102 33
= 10 1103
imp 1104 6
all 1105
imp 1106 6
imp 1107 6
imp 1101 1108
imp 1109 6
imp 1110 6
imp 1095 1111
imp 1112 6
imp 1113 6
imp 70 1114
imp 1115 6
imp 1116 6
all 1117
imp 1118 6
imp 1119 6
all 1120
imp 1121 6
imp 1122 445
imp 1123 6
imp 1124 6
imp 1088 1125
imp 1126 6
imp 1127 6
imp 1053 1128
imp 1129 6
imp 1130 6
all 1131
imp 1132 6
imp 1133 6
all 1134
imp 1135 6
imp 1136 6
all 1137
imp 1138 6
imp 1139 6
all 1140
imp 1141 6
imp 1051 1142
imp 1143 6
imp 1046 1144
imp 1145 6
= 10 50
imp 1147 6
imp 1146 1148
imp 1149 6
imp 1150 6
imp 1040 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
imp 1156 6
all 1157
imp 1158 6
imp 1159 528
imp 1160 6
imp 1161 6
imp 193 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 1024 1170
all 1171
imp 1172 6
imp 1020 1173
imp 1174 6
imp 1175 6
imp 159 1176
imp 1177 6
imp 1178 6
all 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
= 3 1007
imp 1185 6
all 1186
imp 1187 6
+ 1012 0
= 10 1189
imp 1190 6
all 1191
imp 1192 6
imp 1193 6
imp 1188 1194
imp 1195 6
* 115 377
s 1197
= 12 1198
imp 1199 6
all 1200
imp 1201 6
* 2 1198
+ 1203 10
= 194 1204
imp 1205 6
all 1206
imp 1207 6
imp 1208 6
imp 1202 1209
imp 1210 6
imp 1211 1151
imp 1212 6
imp 1213 6
all 1214
imp 1215 6
imp 1216 6
all 1217
imp 1218 6
imp 1219 528
imp 1220 6
imp 1221 6
imp 193 1222
imp 1223 6
imp 1224 6
all 1225
imp 1226 6
imp 1227 6
all 1228
imp 1229 6
imp 1024 1230
all 1231
imp 1232 6
imp 1196 1233
imp 1234 6
imp 1235 6
imp 159 1236
imp 1237 6
imp 1238 6
all 1239
imp 1240 6
imp 1241 6
all 1242
imp 1243 6
* 10 258
+ 2 1245
= 30 1246
imp 1244 1247
imp 1184 1248
imp 1005 1249
all 1250
all 1251
all 1252
imp 1253 6
imp 1000 1254
imp 1255 6
imp 1256 6
imp 964 1257
imp 1258 6
imp 1259 6
imp 901 1260
imp 1261 6
imp 1262 6
imp 645 1263
imp 1264 6
imp 1265 6
all 1266
imp 1267 6
imp 1268 6
all 1269
imp 1270 6
imp 1271 6
all 1272
imp 1273 6
imp 1274 6
all 1275
imp 1276 6
= 3 177
imp 1278 6
all 1279
imp 1280 6
= 55 0
imp 1282 6
all 1283
imp 1284 6
+ 2 2
= 0 1286
imp 1287 6
all 1288
imp 1289 6
imp 1290 6
= 30 2
imp 49 1292
imp 29 1293
imp 1291 1294
imp 1285 1295
imp 1281 1296
all 1297
all 1298
all 1299
imp 1300 6
imp 1277 1301
imp 1302 6
imp 1303 6
all 1304
imp 1305 6
imp 1306 6
all 1307
imp 1308 6
imp 1309 6
all 1310
imp 1311 6
imp 1312 6
all 1313
imp 1314 6
imp 1315 6
all 1316
imp 1317 6
all 1318
imp 1319 1319
= 12 40
imp 1321 6
all 1322
imp 1323 6
* 160 71
s 1325
= 12 1326
imp 1327 6
all 1328
imp 1329 6
* 2 1326
+ 1331 10
= 258 1332
imp 1333 6
all 1334
imp 1335 6
imp 1336 6
imp 1330 1337
imp 1338 6
* 160 117
s 1340
= 32 1341
imp 1342 6
all 1343
imp 1344 6
* 2 1341
+ 1346 30
= 177 1347
imp 1348 6
all 1349
imp 1350 6
imp 1351 6
imp 1345 1352
imp 1353 6
= 33 1286
imp 1355 6
all 1356
imp 1357 6
= 10 30
imp 1358 1359
imp 1358 6
= 10 2
imp 1361 1362
imp 1363 6
imp 1360 1364
imp 1365 6
imp 1366 6
imp 1354 1367
imp 1368 6
imp 1369 6
imp 1339 1370
imp 1371 6
imp 1372 6
all 1373
imp 1374 6
imp 1375 6
all 1376
imp 1377 6
imp 91 1378
imp 1324 1379
all 1380
all 1381
imp 1382 6
all 1383
imp 1384 6
imp 1385 6
all 1386
imp 1387 6
all 1388
all 1389
all 1390
all 1391
all 1392
imp 1393 1393
= 1001 177
imp 1395 6
all 1396
imp 1397 6
* 115 221
s 1399
= 12 1400
imp 1401 6
all 1402
imp 1403 6
* 2 1400
+ 1405 10
= 328 1406
imp 1407 6
all 1408
imp 1409 6
imp 1410 6
imp 1404 1411
imp 1412 6
imp 1413 1151
imp 1414 6
imp 1415 6
all 1416
imp 1417 6
imp 1418 6
all 1419
imp 1420 6
imp 1421 528
imp 1422 6
imp 1423 6
imp 193 1424
imp 1425 6
imp 1426 6
all 1427
imp 1428 6
imp 1429 6
all 1430
imp 1431 6
imp 1024 1432
all 1433
imp 1434 6
imp 1020 1435
imp 1436 6
imp 1437 6
imp 159 1438
imp 1439 6
imp 1440 6
all 1441
imp 1442 6
imp 1443 6
all 1444
imp 1445 6
imp 1196 1173
imp 1447 6
imp 1448 6
imp 159 1449
imp 1450 6
imp 1451 6
all 1452
imp 1453 6
imp 1454 6
all 1455
imp 1456 6
* 10 20
+ 2 1458
= 30 1459
imp 1457 1460
imp 1446 1461
imp 1398 1462
all 1463
all 1464
all 1465
* 11 40
s 1467
= 32 1468
imp 1469 6
all 1470
imp 1471 6
* 2 1468
+ 1473 30
= 13 1474
imp 1475 6
all 1476
imp 1477 6
imp 1478 6
imp 1472 1479
imp 1480 6
* 160 4
s 1482
= 12 1483
imp 1484 6
all 1485
imp 1486 6
* 2 1483
+ 1488 10
= 566 1489
imp 1490 6
all 1491
imp 1492 6
imp 1493 6
imp 1487 1494
imp 1495 6
* 160 258
s 1497
= 32 1498
imp 1499 6
all 1500
imp 1501 6
* 2 1498
+ 1503 30
= 326 1504
imp 1505 6
all 1506
imp 1507 6
imp 1508 6
imp 1502 1509
imp 1510 6
imp 1511 1367
imp 1512 6
imp 1513 6
imp 1496 1514
imp 1515 6
imp 1516 6
all 1517
imp 1518 6
imp 1519 6
all 1520
imp 1521 6
imp 1481 1522
imp 409 1523
all 1524
all 1525
= 12 1498
imp 1527 6
all 1528
imp 1529 6
+ 1503 10
= 326 1531
imp 1532 6
all 1533
imp 1534 6
imp 1535 6
imp 1530 1536
imp 1537 6
= 32 1483
imp 1539 6
all 1540
imp 1541 6
+ 1488 30
= 566 1543
imp 1544 6
all 1545
imp 1546 6
imp 1547 6
imp 1542 1548
imp 1549 6
imp 1550 1367
imp 1551 6
imp 1552 6
imp 1538 1553
imp 1554 6
imp 1555 6
all 1556
imp 1557 6
imp 1558 6
all 1559
imp 1560 6
imp 91 1561
imp 409 1562
all 1563
all 1564
* 115 4
s 1566
= 12 1567
imp 1568 6
all 1569
imp 1570 6
* 2 1567
+ 1572 10
= 566 1573
imp 1574 6
all 1575
imp 1576 6
imp 1577 6
imp 1571 1578
imp 1579 6
imp 1580 1151
imp 1581 6
imp 1582 6
all 1583
imp 1584 6
imp 1585 6
all 1586
imp 1587 6
imp 1588 528
imp 1589 6
imp 1590 6
imp 193 1591
imp 1592 6
imp 1593 6
all 1594
imp 1595 6
imp 1596 6
all 1597
imp 1598 6
imp 1024 1599
all 1600
imp 1601 6
imp 1020 1602
imp 1603 6
imp 1604 6
imp 159 1605
imp 1606 6
imp 1607 6
all 1608
imp 1609 6
imp 1610 6
all 1611
imp 1612 6
* 115 258
s 1614
= 12 1615
imp 1616 6
all 1617
imp 1618 6
* 2 1615
+ 1620 10
= 326 1621
imp 1622 6
all 1623
imp 1624 6
imp 1625 6
imp 1619 1626
imp 1627 6
imp 1628 1151
imp 1629 6
imp 1630 6
all 1631
imp 1632 6
imp 1633 6
all 1634
imp 1635 6
imp 1636 528
imp 1637 6
imp 1638 6
imp 193 1639
imp 1640 6
imp 1641 6
all 1642
imp 1643 6
imp 1644 6
all 1645
imp 1646 6
imp 1024 1647
all 1648
imp 1649 6
imp 1196 1650
imp 1651 6
imp 1652 6
imp 159 1653
imp 1654 6
imp 1655 6
all 1656
imp 1657 6
imp 1658 6
all 1659
imp 1660 6
= 10 53
+ 2 20
= 30 1663
imp 1662 1664
imp 1662 6
imp 1666 1292
imp 1667 6
imp 1665 1668
imp 1669 6
imp 1661 1670
imp 1613 1671
imp 1398 1672
all 1673
all 1674
all 1675
imp 1565 1676
imp 1526 1677
imp 1466 1678
all 1679
all 1680
all 1681
all 1682
all 1683
all 1684
all 1685
all 1686
all 1687
all 1688
imp 1689 1689
imp 1661 1460
imp 1613 1691
imp 1398 1692
all 1693
all 1694
all 1695
imp 1277 1696
all 1697
all 1698
all 1699
all 1700
all 1701
all 1702
imp 1703 1703
= 12 0
imp 1705 6
all 1706
imp 1707 6
* 11 13
s 1709
= 32 1710
imp 1711 6
all 1712
imp 1713 6
* 2 1710
+ 1715 30
= 20 1716
imp 1717 6
all 1718
imp 1719 6
imp 1720 6
imp 1714 1721
imp 1722 6
* 160 326
s 1724
= 12 1725
imp 1726 6
all 1727
imp 1728 6
* 2 1725
+ 1730 10
= 4 1731
imp 1732 6
all 1733
imp 1734 6
imp 1735 6
imp 1729 1736
imp 1737 6
= 32 1326
imp 1739 6
all 1740
imp 1741 6
+ 1331 30
= 258 1743
imp 1744 6
all 1745
imp 1746 6
imp 1747 6
imp 1742 1748
imp 1749 6
imp 1750 1367
imp 1751 6
imp 1752 6
imp 1738 1753
imp 1754 6
imp 1755 6
all 1756
imp 1757 6
imp 1758 6
all 1759
imp 1760 6
imp 1723 1761
imp 1708 1762
all 1763
all 1764
* 11 33
s 1766
= 32 1767
imp 1768 6
all 1769
imp 1770 6
* 2 1767
+ 1772 30
= 40 1773
imp 1774 6
all 1775
imp 1776 6
imp 1777 6
imp 1771 1778
imp 1779 6
= 32 1725
imp 1781 6
all 1782
imp 1783 6
+ 1730 30
= 4 1785
imp 1786 6
all 1787
imp 1788 6
imp 1789 6
imp 1784 1790
imp 1791 6
imp 1792 1367
imp 1793 6
imp 1794 6
imp 1339 1795
imp 1796 6
imp 1797 6
all 1798
imp 1799 6
imp 1800 6
all 1801
imp 1802 6
imp 1780 1803
imp 1708 1804
all 1805
all 1806
= 3 33
imp 1808 6
all 1809
imp 1810 6
* 1 258
s 1812
= 12 1813
imp 1814 6
all 1815
imp 1816 6
* 2 1813
+ 1818 10
= 326 1819
imp 1820 6
all 1821
imp 1822 6
imp 1823 6
imp 1817 1824
imp 1825 6
* 1 177
s 1827
= 32 1828
imp 1829 6
all 1830
imp 1831 6
* 2 1828
+ 1833 30
= 71 1834
imp 1835 6
all 1836
imp 1837 6
imp 1838 6
imp 1832 1839
imp 1840 6
imp 1841 1292
imp 1826 1842
imp 1291 1843
imp 1285 1844
imp 1811 1845
all 1846
all 1847
all 1848
= 116 13
imp 1850 6
all 1851
imp 1852 6
= 33 53
imp 1854 6
= 161 1567
imp 1856 6
all 1857
imp 1858 6
+ 1572 33
= 566 1860
imp 1861 6
all 1862
imp 1863 6
imp 1864 6
imp 1859 1865
imp 1866 6
= 3 1615
imp 1868 6
all 1869
imp 1870 6
+ 1620 0
= 326 1872
imp 1873 6
all 1874
imp 1875 6
imp 1876 6
imp 1871 1877
imp 1878 6
* 115 177
s 1880
= 12 1881
imp 1882 6
all 1883
imp 1884 6
* 2 1881
+ 1886 10
= 71 1887
imp 1888 6
all 1889
imp 1890 6
imp 1891 6
imp 1885 1892
imp 1893 6
* 115 20
s 1895
= 32 1896
imp 1897 6
all 1898
imp 1899 6
* 2 1896
+ 1901 30
= 117 1902
imp 1903 6
all 1904
imp 1905 6
imp 1906 6
imp 1900 1907
imp 1908 6
= 0 30
imp 1362 6
imp 1910 1911
imp 1912 6
imp 1909 1913
imp 1894 1914
imp 1879 1915
imp 1867 1916
imp 1855 1917
imp 1853 1918
all 1919
all 1920
all 1921
all 1922
all 1923
imp 1849 1924
imp 1807 1925
imp 1765 1926
all 1927
all 1928
all 1929
all 1930
all 1931
all 1932
all 1933
all 1934
all 1935
imp 1936 1936
hyp
mp 1319 1938 1938
spec 1318 2 1939
= 3 1031
imp 1941 6
all 1942
imp 1943 6
imp 1944 641
all 1945
all 1946
all 1947
* 11 4
s 1949
= 32 1950
imp 1951 6
all 1952
imp 1953 6
* 2 1950
+ 1955 30
= 566 1956
imp 1957 6
all 1958
imp 1959 6
imp 1960 6
imp 1954 1961
imp 1962 6
v n26
= 12 1964
imp 1965 6
all 1966
imp 1967 6
imp 1968 111
all 1969
all 1970
v n24
s 1972
* 1973 30
s 1974
= 666 1975
imp 1976 6
all 1977
imp 1978 6
* 2 1975
+ 1980 20
= 10 1981
imp 1982 6
all 1983
imp 1984 6
imp 1985 6
imp 1979 1986
imp 1987 6
imp 1988 6
imp 1971 1989
imp 1990 6
imp 1991 6
imp 70 1992
imp 1993 6
imp 1994 6
all 1995
imp 1996 6
imp 1997 6
all 1998
imp 1999 6
imp 2000 880
imp 2001 6
imp 2002 6
all 2003
imp 2004 6
imp 2005 6
all 2006
imp 2007 6
imp 2008 6
all 2009
imp 2010 6
imp 2011 6
all 2012
imp 2013 6
imp 2014 6
all 2015
imp 2016 6
imp 1963 2017
imp 373 2018
all 2019
all 2020
* 11 258
s 2022
= 32 2023
imp 2024 6
all 2025
imp 2026 6
* 2 2023
+ 2028 30
= 326 2029
imp 2030 6
all 2031
imp 2032 6
imp 2033 6
imp 2027 2034
imp 2035 6
imp 2000 943
imp 2037 6
imp 2038 6
all 2039
imp 2040 6
imp 2041 6
all 2042
imp 2043 6
imp 2044 6
all 2045
imp 2046 6
imp 2047 6
all 2048
imp 2049 6
imp 2050 6
all 2051
imp 2052 6
imp 2036 2053
imp 373 2054
all 2055
all 2056
= 12 221
imp 2058 6
all 2059
imp 2060 6
imp 2061 111
all 2062
all 2063
+ 378 2
* 312 30
s 2066
= 2065 2067
imp 2068 6
all 2069
imp 2070 6
* 2 2067
+ 2072 377
= 10 2073
imp 2074 6
all 2075
imp 2076 6
imp 2077 6
imp 2071 2078
imp 2079 6
imp 2080 6
imp 2064 2081
imp 2082 6
imp 2083 6
imp 70 2084
imp 2085 6
imp 2086 6
all 2087
imp 2088 6
imp 2089 6
all 2090
imp 2091 6
= 1001 1031
imp 2093 6
all 2094
imp 2095 6
* 115 211
s 2097
= 12 2098
imp 2099 6
all 2100
imp 2101 6
v n22
* 2 2098
+ 2104 10
= 2103 2105
imp 2106 6
all 2107
imp 2108 6
imp 2109 6
imp 2102 2110
imp 2111 6
imp 2112 1151
imp 2113 6
imp 2114 6
all 2115
imp 2116 6
imp 2117 6
all 2118
imp 2119 6
imp 2120 528
imp 2121 6
imp 2122 6
imp 193 2123
imp 2124 6
imp 2125 6
all 2126
imp 2127 6
imp 2128 6
all 2129
imp 2130 6
imp 1024 2131
all 2132
imp 2133 6
imp 1020 2134
imp 2135 6
imp 2136 6
imp 159 2137
imp 2138 6
imp 2139 6
all 2140
imp 2141 6
imp 2142 6
all 2143
imp 2144 6
imp 1196 1435
imp 2146 6
imp 2147 6
imp 159 2148
imp 2149 6
imp 2150 6
all 2151
imp 2152 6
imp 2153 6
all 2154
imp 2155 6
* 10 377
+ 2 2157
= 30 2158
imp 2156 2159
imp 2145 2160
imp 2096 2161
all 2162
all 2163
all 2164
imp 2165 6
imp 2092 2166
imp 2167 6
imp 2168 6
imp 2057 2169
imp 2170 6
imp 2171 6
imp 2021 2172
imp 2173 6
imp 2174 6
imp 1948 2175
imp 2176 6
imp 2177 6
all 2178
imp 2179 6
imp 2180 6
all 2181
imp 2182 6
imp 2183 6
all 2184
imp 2185 6
imp 2186 6
all 2187
imp 2188 6
* 160 177
s 2190
= 32 2191
imp 2192 6
all 2193
imp 2194 6
* 2 2191
+ 2196 30
= 71 2197
imp 2198 6
all 2199
imp 2200 6
imp 2201 6
imp 2195 2202
imp 2203 6
imp 2204 1367
imp 2205 6
imp 2206 6
imp 1538 2207
imp 2208 6
imp 2209 6
all 2210
imp 2211 6
imp 2212 6
all 2213
imp 2214 6
imp 1481 2215
imp 1092 2216
all 2217
all 2218
= 12 2191
imp 2220 6
all 2221
imp 2222 6
+ 2196 10
= 71 2224
imp 2225 6
all 2226
imp 2227 6
imp 2228 6
imp 2223 2229
imp 2230 6
imp 2231 1514
imp 2232 6
imp 2233 6
all 2234
imp 2235 6
imp 2236 6
all 2237
imp 2238 6
imp 91 2239
imp 1092 2240
all 2241
all 2242
= 1001 566
imp 2244 6
all 2245
imp 2246 6
+ 2 258
= 30 2248
imp 1662 2249
imp 2250 1668
imp 2251 6
imp 1661 2252
imp 1613 2253
imp 2247 2254
all 2255
all 2256
all 2257
= 3 566
imp 2259 6
all 2260
imp 2261 6
* 1 71
s 2263
= 12 2264
imp 2265 6
all 2266
imp 2267 6
* 2 2264
+ 2269 10
= 258 2270
imp 2271 6
all 2272
imp 2273 6
imp 2274 6
imp 2268 2275
imp 2276 6
* 1 117
s 2278
= 32 2279
imp 2280 6
all 2281
imp 2282 6
* 2 2279
+ 2284 30
= 177 2285
imp 2286 6
all 2287
imp 2288 6
imp 2289 6
imp 2283 2290
imp 2291 6
imp 2292 1292
imp 2277 2293
imp 1291 2294
imp 1285 2295
imp 2262 2296
all 2297
all 2298
all 2299
= 116 194
imp 2301 6
all 2302
imp 2303 6
* 115 326
s 2305
= 161 2306
imp 2307 6
all 2308
imp 2309 6
* 2 2306
+ 2311 33
= 4 2312
imp 2313 6
all 2314
imp 2315 6
imp 2316 6
imp 2310 2317
imp 2318 6
* 115 71
s 2320
= 3 2321
imp 2322 6
all 2323
imp 2324 6
* 2 2321
+ 2326 0
= 258 2327
imp 2328 6
all 2329
imp 2330 6
imp 2331 6
imp 2325 2332
imp 2333 6
* 115 117
s 2335
= 12 2336
imp 2337 6
all 2338
imp 2339 6
* 2 2336
+ 2341 10
= 177 2342
imp 2343 6
all 2344
imp 2345 6
imp 2346 6
imp 2340 2347
imp 2348 6
* 115 13
s 2350
= 32 2351
imp 2352 6
all 2353
imp 2354 6
* 2 2351
+ 2356 30
= 20 2357
imp 2358 6
all 2359
imp 2360 6
imp 2361 6
imp 2355 2362
imp 2363 6
imp 2364 1913
imp 2349 2365
imp 2334 2366
imp 2319 2367
imp 1855 2368
imp 2304 2369
all 2370
all 2371
all 2372
all 2373
all 2374
imp 2375 6
imp 2300 2376
imp 2377 6
imp 2378 6
imp 2258 2379
imp 2380 6
imp 2381 6
imp 2243 2382
imp 2383 6
imp 2384 6
imp 2219 2385
imp 2386 6
imp 2387 6
imp 2189 2388
imp 2389 6
imp 2390 6
all 2391
imp 2392 6
imp 2393 6
all 2394
imp 2395 6
imp 2396 6
all 2397
imp 2398 6
imp 2399 6
all 2400
imp 2401 6
imp 2402 6
all 2403
imp 2404 6
imp 2405 6
all 2406
imp 2407 6
imp 2408 6
all 2409
imp 2410 6
imp 2411 6
all 2412
imp 2413 6
imp 2414 6
all 2415
imp 2416 6
= 3 221
imp 2418 6
all 2419
imp 2420 6
imp 2421 641
all 2422
all 2423
all 2424
v n27
= 12 2426
imp 2427 6
all 2428
imp 2429 6
imp 2430 111
all 2431
all 2432
* 332 30
s 2434
= 666 2435
imp 2436 6
all 2437
imp 2438 6
* 2 2435
+ 2440 20
= 10 2441
imp 2442 6
all 2443
imp 2444 6
imp 2445 6
imp 2439 2446
imp 2447 6
imp 2448 6
imp 2433 2449
imp 2450 6
imp 2451 6
imp 70 2452
imp 2453 6
imp 2454 6
all 2455
imp 2456 6
imp 2457 6
all 2458
imp 2459 6
imp 2460 880
imp 2461 6
imp 2462 6
all 2463
imp 2464 6
imp 2465 6
all 2466
imp 2467 6
imp 2468 6
all 2469
imp 2470 6
imp 2471 6
all 2472
imp 2473 6
imp 2474 6
all 2475
imp 2476 6
imp 1963 2477
imp 1057 2478
all 2479
all 2480
imp 2460 943
imp 2482 6
imp 2483 6
all 2484
imp 2485 6
imp 2486 6
all 2487
imp 2488 6
imp 2489 6
all 2490
imp 2491 6
imp 2492 6
all 2493
imp 2494 6
imp 2495 6
all 2496
imp 2497 6
imp 2036 2498
imp 1057 2499
all 2500
all 2501
= 12 328
imp 2503 6
all 2504
imp 2505 6
imp 2506 111
all 2507
all 2508
s 1031
* 2510 30
s 2511
= 2065 2512
imp 2513 6
all 2514
imp 2515 6
* 2 2512
+ 2517 377
= 10 2518
imp 2519 6
all 2520
imp 2521 6
imp 2522 6
imp 2516 2523
imp 2524 6
imp 2525 6
imp 2509 2526
imp 2527 6
imp 2528 6
imp 70 2529
imp 2530 6
imp 2531 6
all 2532
imp 2533 6
imp 2534 6
all 2535
imp 2536 6
= 1001 221
imp 2538 6
all 2539
imp 2540 6
imp 2541 2161
all 2542
all 2543
all 2544
imp 2545 6
imp 2537 2546
imp 2547 6
imp 2548 6
imp 2502 2549
imp 2550 6
imp 2551 6
imp 2481 2552
imp 2553 6
imp 2554 6
imp 2425 2555
imp 2556 6
imp 2557 6
all 2558
imp 2559 6
imp 2560 6
all 2561
imp 2562 6
imp 2563 6
all 2564
imp 2565 6
imp 2566 6
all 2567
imp 2568 6
imp 968 2216
all 2570
all 2571
imp 968 2240
all 2573
all 2574
= 1001 377
imp 2576 6
all 2577
imp 2578 6
imp 2579 2254
all 2580
all 2581
all 2582
= 3 377
imp 2584 6
all 2585
imp 2586 6
imp 2587 2296
all 2588
all 2589
all 2590
= 116 201
imp 2592 6
all 2593
imp 2594 6
imp 2595 2369
all 2596
all 2597
all 2598
all 2599
all 2600
imp 2601 6
imp 2591 2602
imp 2603 6
imp 2604 6
imp 2583 2605
imp 2606 6
imp 2607 6
imp 2575 2608
imp 2609 6
imp 2610 6
imp 2572 2611
imp 2612 6
imp 2613 6
imp 2569 2614
imp 2615 6
imp 2616 6
all 2617
imp 2618 6
imp 2619 6
all 2620
imp 2621 6
imp 2622 6
all 2623
imp 2624 6
imp 2625 6
all 2626
imp 2627 6
imp 2628 6
all 2629
imp 2630 6
imp 2631 6
all 2632
imp 2633 6
imp 2634 6
all 2635
imp 2636 6
imp 2637 6
all 2638
imp 2639 6
imp 2640 6
all 2641
imp 2642 6
= 3 328
imp 2644 6
all 2645
imp 2646 6
imp 2647 641
all 2648
all 2649
all 2650
v n28
= 12 2652
imp 2653 6
all 2654
imp 2655 6
imp 2656 111
all 2657
all 2658
s 1964
* 2660 30
s 2661
= 666 2662
imp 2663 6
all 2664
imp 2665 6
* 2 2662
+ 2667 20
= 10 2668
imp 2669 6
all 2670
imp 2671 6
imp 2672 6
imp 2666 2673
imp 2674 6
imp 2675 6
imp 2659 2676
imp 2677 6
imp 2678 6
imp 70 2679
imp 2680 6
imp 2681 6
all 2682
imp 2683 6
imp 2684 6
all 2685
imp 2686 6
imp 2687 880
imp 2688 6
imp 2689 6
all 2690
imp 2691 6
imp 2692 6
all 2693
imp 2694 6
imp 2695 6
all 2696
imp 2697 6
imp 2698 6
all 2699
imp 2700 6
imp 2701 6
all 2702
imp 2703 6
imp 1963 2704
imp 2061 2705
all 2706
all 2707
imp 2687 943
imp 2709 6
imp 2710 6
all 2711
imp 2712 6
imp 2713 6
all 2714
imp 2715 6
imp 2716 6
all 2717
imp 2718 6
imp 2719 6
all 2720
imp 2721 6
imp 2722 6
all 2723
imp 2724 6
imp 2036 2725
imp 2061 2726
all 2727
all 2728
= 2065 224
imp 2730 6
all 2731
imp 2732 6
+ 229 377
= 10 2734
imp 2735 6
all 2736
imp 2737 6
imp 2738 6
imp 2733 2739
imp 2740 6
imp 2741 6
imp 218 2742
imp 2743 6
imp 2744 6
imp 70 2745
imp 2746 6
imp 2747 6
all 2748
imp 2749 6
imp 2750 6
all 2751
imp 2752 6
= 1001 328
imp 2754 6
all 2755
imp 2756 6
imp 2757 2161
all 2758
all 2759
all 2760
imp 2761 6
imp 2753 2762
imp 2763 6
imp 2764 6
imp 2729 2765
imp 2766 6
imp 2767 6
imp 2708 2768
imp 2769 6
imp 2770 6
imp 2651 2771
imp 2772 6
imp 2773 6
all 2774
imp 2775 6
imp 2776 6
all 2777
imp 2778 6
imp 2779 6
all 2780
imp 2781 6
imp 2782 6
all 2783
imp 2784 6
imp 765 2216
all 2786
all 2787
imp 765 2240
all 2789
all 2790
= 1001 194
imp 2792 6
all 2793
imp 2794 6
imp 2795 2254
all 2796
all 2797
all 2798
= 3 194
imp 2800 6
all 2801
imp 2802 6
imp 2803 2296
all 2804
all 2805
all 2806
= 116 1031
imp 2808 6
all 2809
imp 2810 6
imp 2811 2369
all 2812
all 2813
all 2814
all 2815
all 2816
imp 2817 6
imp 2807 2818
imp 2819 6
imp 2820 6
imp 2799 2821
imp 2822 6
imp 2823 6
imp 2791 2824
imp 2825 6
imp 2826 6
imp 2788 2827
imp 2828 6
imp 2829 6
imp 2785 2830
imp 2831 6
imp 2832 6
all 2833
imp 2834 6
imp 2835 6
all 2836
imp 2837 6
imp 2838 6
all 2839
imp 2840 6
imp 2841 6
all 2842
imp 2843 6
imp 2844 6
all 2845
imp 2846 6
imp 2847 6
all 2848
imp 2849 6
imp 2850 6
all 2851
imp 2852 6
imp 2853 6
all 2854
imp 2855 6
imp 2856 6
all 2857
imp 2858 6
= 3 211
imp 2860 6
all 2861
imp 2862 6
imp 2863 641
all 2864
all 2865
all 2866
v n29
= 12 2868
imp 2869 6
all 2870
imp 2871 6
imp 2872 111
all 2873
all 2874
s 2426
* 2876 30
s 2877
= 666 2878
imp 2879 6
all 2880
imp 2881 6
* 2 2878
+ 2883 20
= 10 2884
imp 2885 6
all 2886
imp 2887 6
imp 2888 6
imp 2882 2889
imp 2890 6
imp 2891 6
imp 2875 2892
imp 2893 6
imp 2894 6
imp 70 2895
imp 2896 6
imp 2897 6
all 2898
imp 2899 6
imp 2900 6
all 2901
imp 2902 6
imp 2903 880
imp 2904 6
imp 2905 6
all 2906
imp 2907 6
imp 2908 6
all 2909
imp 2910 6
imp 2911 6
all 2912
imp 2913 6
imp 2914 6
all 2915
imp 2916 6
imp 2917 6
all 2918
imp 2919 6
imp 1963 2920
imp 2506 2921
all 2922
all 2923
imp 2903 943
imp 2925 6
imp 2926 6
all 2927
imp 2928 6
imp 2929 6
all 2930
imp 2931 6
imp 2932 6
all 2933
imp 2934 6
imp 2935 6
all 2936
imp 2937 6
imp 2938 6
all 2939
imp 2940 6
imp 2036 2941
imp 2506 2942
all 2943
all 2944
= 12 2103
imp 2946 6
all 2947
imp 2948 6
imp 2949 111
all 2950
all 2951
* 329 30
s 2953
= 2065 2954
imp 2955 6
all 2956
imp 2957 6
* 2 2954
+ 2959 377
= 10 2960
imp 2961 6
all 2962
imp 2963 6
imp 2964 6
imp 2958 2965
imp 2966 6
imp 2967 6
imp 2952 2968
imp 2969 6
imp 2970 6
imp 70 2971
imp 2972 6
imp 2973 6
all 2974
imp 2975 6
imp 2976 6
all 2977
imp 2978 6
= 1001 211
imp 2980 6
all 2981
imp 2982 6
imp 2983 2161
all 2984
all 2985
all 2986
imp 2987 6
imp 2979 2988
imp 2989 6
imp 2990 6
imp 2945 2991
imp 2992 6
imp 2993 6
imp 2924 2994
imp 2995 6
imp 2996 6
imp 2867 2997
imp 2998 6
imp 2999 6
all 3000
imp 3001 6
imp 3002 6
all 3003
imp 3004 6
imp 3005 6
all 3006
imp 3007 6
imp 3008 6
all 3009
imp 3010 6
= 12 194
imp 3012 6
all 3013
imp 3014 6
imp 3015 2216
all 3016
all 3017
imp 3015 2240
all 3019
all 3020
= 1001 201
imp 3022 6
all 3023
imp 3024 6
imp 3025 2254
all 3026
all 3027
all 3028
= 3 201
imp 3030 6
all 3031
imp 3032 6
imp 3033 2296
all 3034
all 3035
all 3036
= 116 221
imp 3038 6
all 3039
imp 3040 6
imp 3041 2369
all 3042
all 3043
all 3044
all 3045
all 3046
imp 3047 6
imp 3037 3048
imp 3049 6
imp 3050 6
imp 3029 3051
imp 3052 6
imp 3053 6
imp 3021 3054
imp 3055 6
imp 3056 6
imp 3018 3057
imp 3058 6
imp 3059 6
imp 3011 3060
imp 3061 6
imp 3062 6
all 3063
imp 3064 6
imp 3065 6
all 3066
imp 3067 6
imp 3068 6
all 3069
imp 3070 6
imp 3071 6
all 3072
imp 3073 6
imp 3074 6
all 3075
imp 3076 6
imp 3077 6
all 3078
imp 3079 6
imp 3080 6
all 3081
imp 3082 6
imp 3083 6
all 3084
imp 3085 6
imp 3086 6
all 3087
imp 3088 6
= 3 2103
imp 3090 6
all 3091
imp 3092 6
imp 3093 641
all 3094
all 3095
all 3096
v n30
= 12 3098
imp 3099 6
all 3100
imp 3101 6
imp 3102 111
all 3103
all 3104
s 2652
* 3106 30
s 3107
= 666 3108
imp 3109 6
all 3110
imp 3111 6
* 2 3108
+ 3113 20
= 10 3114
imp 3115 6
all 3116
imp 3117 6
imp 3118 6
imp 3112 3119
imp 3120 6
imp 3121 6
imp 3105 3122
imp 3123 6
imp 3124 6
imp 70 3125
imp 3126 6
imp 3127 6
all 3128
imp 3129 6
imp 3130 6
all 3131
imp 3132 6
imp 3133 880
imp 3134 6
imp 3135 6
all 3136
imp 3137 6
imp 3138 6
all 3139
imp 3140 6
imp 3141 6
all 3142
imp 3143 6
imp 3144 6
all 3145
imp 3146 6
imp 3147 6
all 3148
imp 3149 6
imp 1963 3150
imp 215 3151
all 3152
all 3153
imp 3133 943
imp 3155 6
imp 3156 6
all 3157
imp 3158 6
imp 3159 6
all 3160
imp 3161 6
imp 3162 6
all 3163
imp 3164 6
imp 3165 6
all 3166
imp 3167 6
imp 3168 6
all 3169
imp 3170 6
imp 2036 3171
imp 215 3172
all 3173
all 3174
= 12 340
imp 3176 6
all 3177
imp 3178 6
imp 3179 111
all 3180
all 3181
s 211
* 3183 30
s 3184
= 2065 3185
imp 3186 6
all 3187
imp 3188 6
* 2 3185
+ 3190 377
= 10 3191
imp 3192 6
all 3193
imp 3194 6
imp 3195 6
imp 3189 3196
imp 3197 6
imp 3198 6
imp 3182 3199
imp 3200 6
imp 3201 6
imp 70 3202
imp 3203 6
imp 3204 6
all 3205
imp 3206 6
imp 3207 6
all 3208
imp 3209 6
= 1001 2103
imp 3211 6
all 3212
imp 3213 6
imp 3214 2161
all 3215
all 3216
all 3217
imp 3218 6
imp 3210 3219
imp 3220 6
imp 3221 6
imp 3175 3222
imp 3223 6
imp 3224 6
imp 3154 3225
imp 3226 6
imp 3227 6
imp 3097 3228
imp 3229 6
imp 3230 6
all 3231
imp 3232 6
imp 3233 6
all 3234
imp 3235 6
imp 3236 6
all 3237
imp 3238 6
imp 3239 6
all 3240
imp 3241 6
imp 373 2216
all 3243
all 3244
imp 373 2240
all 3246
all 3247
imp 2096 2254
all 3249
all 3250
all 3251
imp 1944 2296
all 3253
all 3254
all 3255
= 116 328
imp 3257 6
all 3258
imp 3259 6
imp 3260 2369
all 3261
all 3262
all 3263
all 3264
all 3265
imp 3266 6
imp 3256 3267
imp 3268 6
imp 3269 6
imp 3252 3270
imp 3271 6
imp 3272 6
imp 3248 3273
imp 3274 6
imp 3275 6
imp 3245 3276
imp 3277 6
imp 3278 6
imp 3242 3279
imp 3280 6
imp 3281 6
all 3282
imp 3283 6
imp 3284 6
all 3285
imp 3286 6
imp 3287 6
all 3288
imp 3289 6
imp 3290 6
all 3291
imp 3292 6
imp 3293 6
all 3294
imp 3295 6
imp 3296 6
all 3297
imp 3298 6
imp 3299 6
all 3300
imp 3301 6
imp 3302 6
all 3303
imp 3304 6
imp 3305 6
all 3306
imp 3307 6
= 12 71
imp 3309 6
all 3310
imp 3311 6
* 160 20
s 3313
= 32 3314
imp 3315 6
all 3316
imp 3317 6
* 2 3314
+ 3319 30
= 117 3320
imp 3321 6
all 3322
imp 3323 6
imp 3324 6
imp 3318 3325
imp 3326 6
imp 3327 1367
imp 3328 6
imp 3329 6
imp 2231 3330
imp 3331 6
imp 3332 6
all 3333
imp 3334 6
imp 3335 6
all 3336
imp 3337 6
imp 91 3338
imp 3312 3339
all 3340
all 3341
imp 3342 6
all 3343
imp 3344 6
imp 3345 6
all 3346
= 71 1347
imp 3348 6
all 3349
imp 3350 6
imp 3351 6
imp 1345 3352
imp 3353 6
imp 3354 1367
imp 3355 6
imp 3356 6
imp 1538 3357
imp 3358 6
imp 3359 6
all 3360
imp 3361 6
imp 3362 6
all 3363
imp 3364 6
imp 91 3365
imp 1324 3366
all 3367
all 3368
imp 3369 6
all 3370
imp 3371 6
imp 3372 6
all 3373
imp 3374 6
all 3375
imp 1738 1370
imp 3377 6
imp 3378 6
all 3379
imp 3380 6
imp 3381 6
all 3382
imp 3383 6
imp 91 3384
imp 1324 3385
all 3386
all 3387
imp 3388 6
all 3389
imp 3390 6
imp 3391 6
all 3392
imp 3393 6
all 3394
all 3395
= 566 1332
imp 3397 6
all 3398
imp 3399 6
imp 3400 6
imp 1330 3401
imp 3402 6
imp 3403 1370
imp 3404 6
imp 3405 6
all 3406
imp 3407 6
imp 3408 6
all 3409
imp 3410 6
imp 91 3411
imp 1324 3412
all 3413
all 3414
imp 3415 6
all 3416
imp 3417 6
imp 3418 6
all 3419
imp 3420 6
all 3421
all 3422
all 3423
mp 1393 1938 1938
spec 1392 0 3425
spec 3424 10 3426
spec 3396 30 3427
spec 3376 2 3428
spec 1388 40 3429
= 3 340
imp 3431 6
all 3432
imp 3433 6
imp 3434 641
all 3435
all 3436
all 3437
v n31
= 12 3439
imp 3440 6
all 3441
imp 3442 6
imp 3443 111
all 3444
all 3445
s 2868
* 3447 30
s 3448
= 666 3449
imp 3450 6
all 3451
imp 3452 6
* 2 3449
+ 3454 20
= 10 3455
imp 3456 6
all 3457
imp 3458 6
imp 3459 6
imp 3453 3460
imp 3461 6
imp 3462 6
imp 3446 3463
imp 3464 6
imp 3465 6
imp 70 3466
imp 3467 6
imp 3468 6
all 3469
imp 3470 6
imp 3471 6
all 3472
imp 3473 6
imp 3474 880
imp 3475 6
imp 3476 6
all 3477
imp 3478 6
imp 3479 6
all 3480
imp 3481 6
imp 3482 6
all 3483
imp 3484 6
imp 3485 6
all 3486
imp 3487 6
imp 3488 6
all 3489
imp 3490 6
imp 1963 3491
imp 2949 3492
all 3493
all 3494
imp 3474 943
imp 3496 6
imp 3497 6
all 3498
imp 3499 6
imp 3500 6
all 3501
imp 3502 6
imp 3503 6
all 3504
imp 3505 6
imp 3506 6
all 3507
imp 3508 6
imp 3509 6
all 3510
imp 3511 6
imp 2036 3512
imp 2949 3513
all 3514
all 3515
= 12 1972
imp 3517 6
all 3518
imp 3519 6
imp 3520 111
all 3521
all 3522
s 2103
* 3524 30
s 3525
= 2065 3526
imp 3527 6
all 3528
imp 3529 6
* 2 3526
+ 3531 377
= 10 3532
imp 3533 6
all 3534
imp 3535 6
imp 3536 6
imp 3530 3537
imp 3538 6
imp 3539 6
imp 3523 3540
imp 3541 6
imp 3542 6
imp 70 3543
imp 3544 6
imp 3545 6
all 3546
imp 3547 6
imp 3548 6
all 3549
imp 3550 6
= 1001 340
imp 3552 6
all 3553
imp 3554 6
imp 3555 2161
all 3556
all 3557
all 3558
imp 3559 6
imp 3551 3560
imp 3561 6
imp 3562 6
imp 3516 3563
imp 3564 6
imp 3565 6
imp 3495 3566
imp 3567 6
imp 3568 6
imp 3438 3569
imp 3570 6
imp 3571 6
all 3572
imp 3573 6
imp 3574 6
all 3575
imp 3576 6
imp 3577 6
all 3578
imp 3579 6
imp 3580 6
all 3581
imp 3582 6
imp 1057 2216
all 3584
all 3585
imp 1057 2240
all 3587
all 3588
imp 2541 2254
all 3590
all 3591
all 3592
imp 2421 2296
all 3594
all 3595
all 3596
= 116 211
imp 3598 6
all 3599
imp 3600 6
imp 3601 2369
all 3602
all 3603
all 3604
all 3605
all 3606
imp 3607 6
imp 3597 3608
imp 3609 6
imp 3610 6
imp 3593 3611
imp 3612 6
imp 3613 6
imp 3589 3614
imp 3615 6
imp 3616 6
imp 3586 3617
imp 3618 6
imp 3619 6
imp 3583 3620
imp 3621 6
imp 3622 6
all 3623
imp 3624 6
imp 3625 6
all 3626
imp 3627 6
imp 3628 6
all 3629
imp 3630 6
imp 3631 6
all 3632
imp 3633 6
imp 3634 6
all 3635
imp 3636 6
imp 3637 6
all 3638
imp 3639 6
imp 3640 6
all 3641
imp 3642 6
imp 3643 6
all 3644
imp 3645 6
imp 3646 6
all 3647
imp 3648 6
= 3 1972
imp 3650 6
all 3651
imp 3652 6
imp 3653 641
all 3654
all 3655
all 3656
v n32
= 12 3658
imp 3659 6
all 3660
imp 3661 6
imp 3662 111
all 3663
all 3664
s 3098
* 3666 30
s 3667
= 666 3668
imp 3669 6
all 3670
imp 3671 6
* 2 3668
+ 3673 20
= 10 3674
imp 3675 6
all 3676
imp 3677 6
imp 3678 6
imp 3672 3679
imp 3680 6
imp 3681 6
imp 3665 3682
imp 3683 6
imp 3684 6
imp 70 3685
imp 3686 6
imp 3687 6
all 3688
imp 3689 6
imp 3690 6
all 3691
imp 3692 6
imp 3693 880
imp 3694 6
imp 3695 6
all 3696
imp 3697 6
imp 3698 6
all 3699
imp 3700 6
imp 3701 6
all 3702
imp 3703 6
imp 3704 6
all 3705
imp 3706 6
imp 3707 6
all 3708
imp 3709 6
imp 1963 3710
imp 3179 3711
all 3712
all 3713
imp 3693 943
imp 3715 6
imp 3716 6
all 3717
imp 3718 6
imp 3719 6
all 3720
imp 3721 6
imp 3722 6
all 3723
imp 3724 6
imp 3725 6
all 3726
imp 3727 6
imp 3728 6
all 3729
imp 3730 6
imp 2036 3731
imp 3179 3732
all 3733
all 3734
= 12 331
imp 3736 6
all 3737
imp 3738 6
imp 3739 111
all 3740
all 3741
* 341 30
s 3743
= 2065 3744
imp 3745 6
all 3746
imp 3747 6
* 2 3744
+ 3749 377
= 10 3750
imp 3751 6
all 3752
imp 3753 6
imp 3754 6
imp 3748 3755
imp 3756 6
imp 3757 6
imp 3742 3758
imp 3759 6
imp 3760 6
imp 70 3761
imp 3762 6
imp 3763 6
all 3764
imp 3765 6
imp 3766 6
all 3767
imp 3768 6
= 1001 1972
imp 3770 6
all 3771
imp 3772 6
imp 3773 2161
all 3774
all 3775
all 3776
imp 3777 6
imp 3769 3778
imp 3779 6
imp 3780 6
imp 3735 3781
imp 3782 6
imp 3783 6
imp 3714 3784
imp 3785 6
imp 3786 6
imp 3657 3787
imp 3788 6
imp 3789 6
all 3790
imp 3791 6
imp 3792 6
all 3793
imp 3794 6
imp 3795 6
all 3796
imp 3797 6
imp 3798 6
all 3799
imp 3800 6
imp 2061 2216
all 3802
all 3803
imp 2061 2240
all 3805
all 3806
imp 2757 2254
all 3808
all 3809
all 3810
imp 2647 2296
all 3812
all 3813
all 3814
= 116 2103
imp 3816 6
all 3817
imp 3818 6
imp 3819 2369
all 3820
all 3821
all 3822
all 3823
all 3824
imp 3825 6
imp 3815 3826
imp 3827 6
imp 3828 6
imp 3811 3829
imp 3830 6
imp 3831 6
imp 3807 3832
imp 3833 6
imp 3834 6
imp 3804 3835
imp 3836 6
imp 3837 6
imp 3801 3838
imp 3839 6
imp 3840 6
all 3841
imp 3842 6
imp 3843 6
all 3844
imp 3845 6
imp 3846 6
all 3847
imp 3848 6
imp 3849 6
all 3850
imp 3851 6
imp 3852 6
all 3853
imp 3854 6
imp 3855 6
all 3856
imp 3857 6
imp 3858 6
all 3859
imp 3860 6
imp 3861 6
all 3862
imp 3863 6
imp 3864 6
all 3865
imp 3866 6
imp 649 2240
all 3868
all 3869
imp 3870 6
all 3871
imp 3872 6
imp 3873 6
all 3874
imp 91 1803
imp 1324 3876
all 3877
all 3878
imp 3879 6
all 3880
imp 3881 6
imp 3882 6
all 3883
imp 3884 6
= 566 1347
imp 3886 6
all 3887
imp 3888 6
imp 3889 6
imp 1345 3890
imp 3891 6
imp 3892 1367
imp 3893 6
imp 3894 6
imp 1538 3895
imp 3896 6
imp 3897 6
all 3898
imp 3899 6
imp 3900 6
all 3901
imp 3902 6
imp 91 3903
imp 1324 3904
all 3905
all 3906
imp 3907 6
all 3908
imp 3909 6
imp 3910 6
all 3911
imp 3912 6
all 3913
spec 3396 40 3427
spec 3914 33 3915
spec 3885 20 3916
= 3 331
imp 3918 6
all 3919
imp 3920 6
imp 3921 641
all 3922
all 3923
all 3924
v n33
= 12 3926
imp 3927 6
all 3928
imp 3929 6
imp 3930 111
all 3931
all 3932
s 3439
* 3934 30
s 3935
= 666 3936
imp 3937 6
all 3938
imp 3939 6
* 2 3936
+ 3941 20
= 10 3942
imp 3943 6
all 3944
imp 3945 6
imp 3946 6
imp 3940 3947
imp 3948 6
imp 3949 6
imp 3933 3950
imp 3951 6
imp 3952 6
imp 70 3953
imp 3954 6
imp 3955 6
all 3956
imp 3957 6
imp 3958 6
all 3959
imp 3960 6
imp 3961 880
imp 3962 6
imp 3963 6
all 3964
imp 3965 6
imp 3966 6
all 3967
imp 3968 6
imp 3969 6
all 3970
imp 3971 6
imp 3972 6
all 3973
imp 3974 6
imp 3975 6
all 3976
imp 3977 6
imp 1963 3978
imp 3520 3979
all 3980
all 3981
imp 3961 943
imp 3983 6
imp 3984 6
all 3985
imp 3986 6
imp 3987 6
all 3988
imp 3989 6
imp 3990 6
all 3991
imp 3992 6
imp 3993 6
all 3994
imp 3995 6
imp 3996 6
all 3997
imp 3998 6
imp 2036 3999
imp 3520 4000
all 4001
all 4002
= 2065 1975
imp 4004 6
all 4005
imp 4006 6
+ 1980 377
= 10 4008
imp 4009 6
all 4010
imp 4011 6
imp 4012 6
imp 4007 4013
imp 4014 6
imp 4015 6
imp 1971 4016
imp 4017 6
imp 4018 6
imp 70 4019
imp 4020 6
imp 4021 6
all 4022
imp 4023 6
imp 4024 6
all 4025
imp 4026 6
= 1001 331
imp 4028 6
all 4029
imp 4030 6
imp 4031 2161
all 4032
all 4033
all 4034
imp 4035 6
imp 4027 4036
imp 4037 6
imp 4038 6
imp 4003 4039
imp 4040 6
imp 4041 6
imp 3982 4042
imp 4043 6
imp 4044 6
imp 3925 4045
imp 4046 6
imp 4047 6
all 4048
imp 4049 6
imp 4050 6
all 4051
imp 4052 6
imp 4053 6
all 4054
imp 4055 6
imp 4056 6
all 4057
imp 4058 6
imp 2506 2216
all 4060
all 4061
imp 2506 2240
all 4063
all 4064
imp 2983 2254
all 4066
all 4067
all 4068
imp 2863 2296
all 4070
all 4071
all 4072
= 116 340
imp 4074 6
all 4075
imp 4076 6
imp 4077 2369
all 4078
all 4079
all 4080
all 4081
all 4082
imp 4083 6
imp 4073 4084
imp 4085 6
imp 4086 6
imp 4069 4087
imp 4088 6
imp 4089 6
imp 4065 4090
imp 4091 6
imp 4092 6
imp 4062 4093
imp 4094 6
imp 4095 6
imp 4059 4096
imp 4097 6
imp 4098 6
all 4099
imp 4100 6
imp 4101 6
all 4102
imp 4103 6
imp 4104 6
all 4105
imp 4106 6
imp 4107 6
all 4108
imp 4109 6
imp 4110 6
all 4111
imp 4112 6
imp 4113 6
all 4114
imp 4115 6
imp 4116 6
all 4117
imp 4118 6
imp 4119 6
all 4120
imp 4121 6
imp 4122 6
all 4123
imp 4124 6
= 3 1964
imp 4126 6
all 4127
imp 4128 6
imp 4129 641
all 4130
all 4131
all 4132
v n34
= 12 4134
imp 4135 6
all 4136
imp 4137 6
imp 4138 111
all 4139
all 4140
s 3658
* 4142 30
s 4143
= 666 4144
imp 4145 6
all 4146
imp 4147 6
* 2 4144
+ 4149 20
= 10 4150
imp 4151 6
all 4152
imp 4153 6
imp 4154 6
imp 4148 4155
imp 4156 6
imp 4157 6
imp 4141 4158
imp 4159 6
imp 4160 6
imp 70 4161
imp 4162 6
imp 4163 6
all 4164
imp 4165 6
imp 4166 6
all 4167
imp 4168 6
imp 4169 880
imp 4170 6
imp 4171 6
all 4172
imp 4173 6
imp 4174 6
all 4175
imp 4176 6
imp 4177 6
all 4178
imp 4179 6
imp 4180 6
all 4181
imp 4182 6
imp 4183 6
all 4184
imp 4185 6
imp 1963 4186
imp 3739 4187
all 4188
all 4189
imp 4169 943
imp 4191 6
imp 4192 6
all 4193
imp 4194 6
imp 4195 6
all 4196
imp 4197 6
imp 4198 6
all 4199
imp 4200 6
imp 4201 6
all 4202
imp 4203 6
imp 4204 6
all 4205
imp 4206 6
imp 2036 4207
imp 3739 4208
all 4209
all 4210
= 2065 2435
imp 4212 6
all 4213
imp 4214 6
+ 2440 377
= 10 4216
imp 4217 6
all 4218
imp 4219 6
imp 4220 6
imp 4215 4221
imp 4222 6
imp 4223 6
imp 2433 4224
imp 4225 6
imp 4226 6
imp 70 4227
imp 4228 6
imp 4229 6
all 4230
imp 4231 6
imp 4232 6
all 4233
imp 4234 6
= 1001 1964
imp 4236 6
all 4237
imp 4238 6
imp 4239 2161
all 4240
all 4241
all 4242
imp 4243 6
imp 4235 4244
imp 4245 6
imp 4246 6
imp 4211 4247
imp 4248 6
imp 4249 6
imp 4190 4250
imp 4251 6
imp 4252 6
imp 4133 4253
imp 4254 6
imp 4255 6
all 4256
imp 4257 6
imp 4258 6
all 4259
imp 4260 6
imp 4261 6
all 4262
imp 4263 6
imp 4264 6
all 4265
imp 4266 6
imp 215 2216
all 4268
all 4269
imp 215 2240
all 4271
all 4272
imp 3214 2254
all 4274
all 4275
all 4276
imp 3093 2296
all 4278
all 4279
all 4280
= 116 1972
imp 4282 6
all 4283
imp 4284 6
imp 4285 2369
all 4286
all 4287
all 4288
all 4289
all 4290
imp 4291 6
imp 4281 4292
imp 4293 6
imp 4294 6
imp 4277 4295
imp 4296 6
imp 4297 6
imp 4273 4298
imp 4299 6
imp 4300 6
imp 4270 4301
imp 4302 6
imp 4303 6
imp 4267 4304
imp 4305 6
imp 4306 6
all 4307
imp 4308 6
imp 4309 6
all 4310
imp 4311 6
imp 4312 6
all 4313
imp 4314 6
imp 4315 6
all 4316
imp 4317 6
imp 4318 6
all 4319
imp 4320 6
imp 4321 6
all 4322
imp 4323 6
imp 4324 6
all 4325
imp 4326 6
imp 4327 6
all 4328
imp 4329 6
imp 4330 6
all 4331
imp 4332 6
+ 341 2
= 4334 1975
imp 4335 6
all 4336
imp 4337 6
+ 1980 340
= 10 4339
imp 4340 6
all 4341
imp 4342 6
imp 4343 6
imp 4338 4344
imp 4345 6
imp 4346 6
imp 1971 4347
imp 4348 6
imp 4349 6
imp 70 4350
imp 4351 6
imp 4352 6
all 4353
imp 4354 6
imp 4355 6
all 4356
imp 4357 6
* 10 340
+ 2 4359
= 30 4360
imp 2156 4361
imp 2145 4362
imp 4031 4363
all 4364
all 4365
all 4366
imp 4367 6
imp 4358 4368
imp 4369 6
imp 4370 6
imp 4003 4371
imp 4372 6
imp 4373 6
imp 3982 4374
imp 4375 6
imp 4376 6
imp 3925 4377
imp 4378 6
imp 4379 6
all 4380
imp 4381 6
imp 4382 6
all 4383
imp 4384 6
imp 4385 6
all 4386
imp 4387 6
imp 4388 6
all 4389
imp 4390 6
+ 2 221
= 30 4392
imp 1662 4393
imp 4394 1668
imp 4395 6
imp 1661 4396
imp 1613 4397
imp 2983 4398
all 4399
all 4400
all 4401
imp 4402 4087
imp 4403 6
imp 4404 6
imp 4065 4405
imp 4406 6
imp 4407 6
imp 4062 4408
imp 4409 6
imp 4410 6
imp 4391 4411
imp 4412 6
imp 4413 6
all 4414
imp 4415 6
imp 4416 6
all 4417
imp 4418 6
imp 4419 6
all 4420
imp 4421 6
imp 4422 6
all 4423
imp 4424 6
imp 4425 6
all 4426
imp 4427 6
imp 4428 6
all 4429
imp 4430 6
imp 4431 6
all 4432
imp 4433 6
imp 4434 6
all 4435
imp 4436 6
spec 4331 117 1938
= 211 1956
imp 4439 6
all 4440
imp 4441 6
imp 4442 6
imp 1954 4443
imp 4444 6
imp 4445 3710
imp 3179 4446
all 4447
all 4448
+ 3524 2
= 4450 3744
imp 4451 6
all 4452
imp 4453 6
+ 3749 2103
= 10 4455
imp 4456 6
all 4457
imp 4458 6
imp 4459 6
imp 4454 4460
imp 4461 6
imp 4462 6
imp 3742 4463
imp 4464 6
imp 4465 6
imp 70 4466
imp 4467 6
imp 4468 6
all 4469
imp 4470 6
imp 4471 6
all 4472
imp 4473 6
= 2868 2105
imp 4475 6
all 4476
imp 4477 6
imp 4478 6
imp 2102 4479
imp 4480 6
imp 4481 1151
imp 4482 6
imp 4483 6
all 4484
imp 4485 6
imp 4486 6
all 4487
imp 4488 6
imp 4489 528
imp 4490 6
imp 4491 6
imp 193 4492
imp 4493 6
imp 4494 6
all 4495
imp 4496 6
imp 4497 6
all 4498
imp 4499 6
imp 1024 4500
all 4501
imp 4502 6
imp 1020 4503
imp 4504 6
imp 4505 6
imp 159 4506
imp 4507 6
imp 4508 6
all 4509
imp 4510 6
imp 4511 6
all 4512
imp 4513 6
* 10 2103
+ 2 4515
= 30 4516
imp 2156 4517
imp 4514 4518
imp 3773 4519
all 4520
all 4521
all 4522
imp 4523 6
imp 4474 4524
imp 4525 6
imp 4526 6
imp 3735 4527
imp 4528 6
imp 4529 6
imp 4449 4530
imp 4531 6
imp 4532 6
imp 3657 4533
imp 4534 6
imp 4535 6
all 4536
imp 4537 6
imp 4538 6
all 4539
imp 4540 6
imp 4541 6
all 4542
imp 4543 6
imp 4544 6
all 4545
imp 4546 6
= 221 1531
imp 4548 6
all 4549
imp 4550 6
imp 4551 6
imp 1530 4552
imp 4553 6
imp 4554 2207
imp 4555 6
imp 4556 6
all 4557
imp 4558 6
imp 4559 6
all 4560
imp 4561 6
imp 1481 4562
imp 2061 4563
all 4564
all 4565
= 221 1504
imp 4567 6
all 4568
imp 4569 6
imp 4570 6
imp 1502 4571
imp 4572 6
imp 4573 1367
imp 4574 6
imp 4575 6
imp 2231 4576
imp 4577 6
imp 4578 6
all 4579
imp 4580 6
imp 4581 6
all 4582
imp 4583 6
imp 91 4584
imp 2061 4585
all 4586
all 4587
+ 2 1031
= 30 4589
imp 1662 4590
imp 4591 1668
imp 4592 6
imp 1661 4593
imp 1613 4594
imp 2757 4595
all 4596
all 4597
all 4598
= 1031 2270
imp 4600 6
all 4601
imp 4602 6
imp 4603 6
imp 2268 4604
imp 4605 6
imp 4606 2293
imp 1291 4607
imp 1285 4608
imp 2647 4609
all 4610
all 4611
all 4612
= 328 2312
imp 4614 6
all 4615
imp 4616 6
imp 4617 6
imp 2310 4618
imp 4619 6
imp 4620 2367
imp 1855 4621
imp 3819 4622
all 4623
all 4624
all 4625
all 4626
all 4627
imp 4628 6
imp 4613 4629
imp 4630 6
imp 4631 6
imp 4599 4632
imp 4633 6
imp 4634 6
imp 4588 4635
imp 4636 6
imp 4637 6
imp 4566 4638
imp 4639 6
imp 4640 6
imp 4547 4641
imp 4642 6
imp 4643 6
all 4644
imp 4645 6
imp 4646 6
all 4647
imp 4648 6
imp 4649 6
all 4650
imp 4651 6
imp 4652 6
all 4653
imp 4654 6
imp 4655 6
all 4656
imp 4657 6
imp 4658 6
all 4659
imp 4660 6
imp 4661 6
all 4662
imp 4663 6
spec 4435 20 1938
* 11 221
s 4666
= 32 4667
imp 4668 6
all 4669
imp 4670 6
* 2 4667
+ 4672 30
= 328 4673
imp 4674 6
all 4675
imp 4676 6
imp 4677 6
imp 4671 4678
imp 4679 6
imp 4680 3491
imp 2949 4681
all 4682
all 4683
+ 3183 2
= 4685 3526
imp 4686 6
all 4687
imp 4688 6
+ 3531 211
= 10 4690
imp 4691 6
all 4692
imp 4693 6
imp 4694 6
imp 4689 4695
imp 4696 6
imp 4697 6
imp 3523 4698
imp 4699 6
imp 4700 6
imp 70 4701
imp 4702 6
imp 4703 6
all 4704
imp 4705 6
imp 4706 6
all 4707
imp 4708 6
* 115 2426
s 4710
= 12 4711
imp 4712 6
all 4713
imp 4714 6
* 2 4711
+ 4716 10
= 2652 4717
imp 4718 6
all 4719
imp 4720 6
imp 4721 6
imp 4715 4722
imp 4723 6
imp 4724 1151
imp 4725 6
imp 4726 6
all 4727
imp 4728 6
imp 4729 6
all 4730
imp 4731 6
imp 4732 528
imp 4733 6
imp 4734 6
imp 193 4735
imp 4736 6
imp 4737 6
all 4738
imp 4739 6
imp 4740 6
all 4741
imp 4742 6
imp 1024 4743
all 4744
imp 4745 6
imp 1020 4746
imp 4747 6
imp 4748 6
imp 159 4749
imp 4750 6
imp 4751 6
all 4752
imp 4753 6
imp 4754 6
all 4755
imp 4756 6
* 10 211
+ 2 4758
= 30 4759
imp 2156 4760
imp 4757 4761
imp 3555 4762
all 4763
all 4764
all 4765
imp 4766 6
imp 4709 4767
imp 4768 6
imp 4769 6
imp 3516 4770
imp 4771 6
imp 4772 6
imp 4684 4773
imp 4774 6
imp 4775 6
imp 3438 4776
imp 4777 6
imp 4778 6
all 4779
imp 4780 6
imp 4781 6
all 4782
imp 4783 6
imp 4784 6
all 4785
imp 4786 6
imp 4787 6
all 4788
imp 4789 6
* 160 201
s 4791
= 12 4792
imp 4793 6
all 4794
imp 4795 6
* 2 4792
+ 4797 10
= 1031 4798
imp 4799 6
all 4800
imp 4801 6
imp 4802 6
imp 4796 4803
imp 4804 6
imp 4805 2207
imp 4806 6
imp 4807 6
all 4808
imp 4809 6
imp 4810 6
all 4811
imp 4812 6
imp 1481 4813
imp 1057 4814
all 4815
all 4816
= 32 4792
imp 4818 6
all 4819
imp 4820 6
+ 4797 30
= 1031 4822
imp 4823 6
all 4824
imp 4825 6
imp 4826 6
imp 4821 4827
imp 4828 6
imp 4829 1367
imp 4830 6
imp 4831 6
imp 2231 4832
imp 4833 6
imp 4834 6
all 4835
imp 4836 6
imp 4837 6
all 4838
imp 4839 6
imp 91 4840
imp 1057 4841
all 4842
all 4843
+ 2 201
= 30 4845
imp 1662 4846
imp 4847 1668
imp 4848 6
imp 1661 4849
imp 1613 4850
imp 2541 4851
all 4852
all 4853
all 4854
* 1 194
s 4856
= 12 4857
imp 4858 6
all 4859
imp 4860 6
* 2 4857
+ 4862 10
= 201 4863
imp 4864 6
all 4865
imp 4866 6
imp 4867 6
imp 4861 4868
imp 4869 6
imp 4870 2293
imp 1291 4871
imp 1285 4872
imp 2421 4873
all 4874
all 4875
all 4876
* 115 1031
s 4878
= 161 4879
imp 4880 6
all 4881
imp 4882 6
* 2 4879
+ 4884 33
= 221 4885
imp 4886 6
all 4887
imp 4888 6
imp 4889 6
imp 4883 4890
imp 4891 6
imp 4892 2367
imp 1855 4893
imp 3601 4894
all 4895
all 4896
all 4897
all 4898
all 4899
imp 4900 6
imp 4877 4901
imp 4902 6
imp 4903 6
imp 4855 4904
imp 4905 6
imp 4906 6
imp 4844 4907
imp 4908 6
imp 4909 6
imp 4817 4910
imp 4911 6
imp 4912 6
imp 4790 4913
imp 4914 6
imp 4915 6
all 4916
imp 4917 6
imp 4918 6
all 4919
imp 4920 6
imp 4921 6
all 4922
imp 4923 6
imp 4924 6
all 4925
imp 4926 6
imp 4927 6
all 4928
imp 4929 6
imp 4930 6
all 4931
imp 4932 6
spec 4662 13 1938
* 11 1031
s 4935
= 32 4936
imp 4937 6
all 4938
imp 4939 6
* 2 4936
+ 4941 30
= 221 4942
imp 4943 6
all 4944
imp 4945 6
imp 4946 6
imp 4940 4947
imp 4948 6
imp 4949 3150
imp 215 4950
all 4951
all 4952
= 201 2029
imp 4954 6
all 4955
imp 4956 6
imp 4957 6
imp 2027 4958
imp 4959 6
imp 4960 3171
imp 215 4961
all 4962
all 4963
+ 329 2
= 4965 3185
imp 4966 6
all 4967
imp 4968 6
+ 3190 328
= 10 4970
imp 4971 6
all 4972
imp 4973 6
imp 4974 6
imp 4969 4975
imp 4976 6
imp 4977 6
imp 3182 4978
imp 4979 6
imp 4980 6
imp 70 4981
imp 4982 6
imp 4983 6
all 4984
imp 4985 6
imp 4986 6
all 4987
imp 4988 6
* 115 1964
s 4990
= 12 4991
imp 4992 6
all 4993
imp 4994 6
* 2 4991
+ 4996 10
= 2426 4997
imp 4998 6
all 4999
imp 5000 6
imp 5001 6
imp 4995 5002
imp 5003 6
imp 5004 1151
imp 5005 6
imp 5006 6
all 5007
imp 5008 6
imp 5009 6
all 5010
imp 5011 6
imp 5012 528
imp 5013 6
imp 5014 6
imp 193 5015
imp 5016 6
imp 5017 6
all 5018
imp 5019 6
imp 5020 6
all 5021
imp 5022 6
imp 1024 5023
all 5024
imp 5025 6
imp 1020 5026
imp 5027 6
imp 5028 6
imp 159 5029
imp 5030 6
imp 5031 6
all 5032
imp 5033 6
imp 5034 6
all 5035
imp 5036 6
= 331 1406
imp 5038 6
all 5039
imp 5040 6
imp 5041 6
imp 1404 5042
imp 5043 6
imp 5044 1151
imp 5045 6
imp 5046 6
all 5047
imp 5048 6
imp 5049 6
all 5050
imp 5051 6
imp 5052 528
imp 5053 6
imp 5054 6
imp 193 5055
imp 5056 6
imp 5057 6
all 5058
imp 5059 6
imp 5060 6
all 5061
imp 5062 6
imp 1024 5063
all 5064
imp 5065 6
imp 1196 5066
imp 5067 6
imp 5068 6
imp 159 5069
imp 5070 6
imp 5071 6
all 5072
imp 5073 6
imp 5074 6
all 5075
imp 5076 6
* 10 328
+ 2 5078
= 30 5079
imp 5077 5080
imp 5037 5081
imp 3214 5082
all 5083
all 5084
all 5085
imp 5086 6
imp 4989 5087
imp 5088 6
imp 5089 6
imp 4964 5090
imp 5091 6
imp 5092 6
imp 4953 5093
imp 5094 6
imp 5095 6
imp 3097 5096
imp 5097 6
imp 5098 6
all 5099
imp 5100 6
imp 5101 6
all 5102
imp 5103 6
imp 5104 6
all 5105
imp 5106 6
imp 5107 6
all 5108
imp 5109 6
* 160 194
s 5111
= 12 5112
imp 5113 6
all 5114
imp 5115 6
* 2 5112
+ 5117 10
= 201 5118
imp 5119 6
all 5120
imp 5121 6
imp 5122 6
imp 5116 5123
imp 5124 6
= 377 2197
imp 5126 6
all 5127
imp 5128 6
imp 5129 6
imp 2195 5130
imp 5131 6
imp 5132 1367
imp 5133 6
imp 5134 6
imp 5125 5135
imp 5136 6
imp 5137 6
all 5138
imp 5139 6
imp 5140 6
all 5141
imp 5142 6
imp 1481 5143
imp 373 5144
all 5145
all 5146
= 377 2224
imp 5148 6
all 5149
imp 5150 6
imp 5151 6
imp 2223 5152
imp 5153 6
= 32 5112
imp 5155 6
all 5156
imp 5157 6
+ 5117 30
= 201 5159
imp 5160 6
all 5161
imp 5162 6
imp 5163 6
imp 5158 5164
imp 5165 6
imp 5166 1367
imp 5167 6
imp 5168 6
imp 5154 5169
imp 5170 6
imp 5171 6
all 5172
imp 5173 6
imp 5174 6
all 5175
imp 5176 6
imp 91 5177
imp 373 5178
all 5179
all 5180
+ 2 194
= 30 5182
imp 1662 5183
imp 5184 1668
imp 5185 6
imp 1661 5186
imp 1613 5187
imp 2096 5188
all 5189
all 5190
all 5191
* 1 377
s 5193
= 12 5194
imp 5195 6
all 5196
imp 5197 6
* 2 5194
+ 5199 10
= 194 5200
imp 5201 6
all 5202
imp 5203 6
imp 5204 6
imp 5198 5205
imp 5206 6
= 566 2285
imp 5208 6
all 5209
imp 5210 6
imp 5211 6
imp 2283 5212
imp 5213 6
imp 5214 1292
imp 5207 5215
imp 1291 5216
imp 1285 5217
imp 1944 5218
all 5219
all 5220
all 5221
= 161 1026
imp 5223 6
all 5224
imp 5225 6
+ 1032 33
= 1031 5227
imp 5228 6
all 5229
imp 5230 6
imp 5231 6
imp 5226 5232
imp 5233 6
= 194 2327
imp 5235 6
all 5236
imp 5237 6
imp 5238 6
imp 2325 5239
imp 5240 6
imp 5241 2366
imp 5234 5242
imp 1855 5243
imp 3260 5244
all 5245
all 5246
all 5247
all 5248
all 5249
imp 5250 6
imp 5222 5251
imp 5252 6
imp 5253 6
imp 5192 5254
imp 5255 6
imp 5256 6
imp 5181 5257
imp 5258 6
imp 5259 6
imp 5147 5260
imp 5261 6
imp 5262 6
imp 5110 5263
imp 5264 6
imp 5265 6
all 5266
imp 5267 6
imp 5268 6
all 5269
imp 5270 6
imp 5271 6
all 5272
imp 5273 6
imp 5274 6
all 5275
imp 5276 6
imp 5277 6
all 5278
imp 5279 6
spec 4931 40 1938
* 11 201
s 5282
= 32 5283
imp 5284 6
all 5285
imp 5286 6
* 2 5283
+ 5288 30
= 1031 5289
imp 5290 6
all 5291
imp 5292 6
imp 5293 6
imp 5287 5294
imp 5295 6
imp 5296 2920
imp 2506 5297
all 5298
all 5299
* 11 377
s 5301
= 32 5302
imp 5303 6
all 5304
imp 5305 6
* 2 5302
+ 5307 30
= 194 5308
imp 5309 6
all 5310
imp 5311 6
imp 5312 6
imp 5306 5313
imp 5314 6
imp 5315 2941
imp 2506 5316
all 5317
all 5318
+ 222 2
= 5320 2954
imp 5321 6
all 5322
imp 5323 6
+ 2959 221
= 10 5325
imp 5326 6
all 5327
imp 5328 6
imp 5329 6
imp 5324 5330
imp 5331 6
imp 5332 6
imp 2952 5333
imp 5334 6
imp 5335 6
imp 70 5336
imp 5337 6
imp 5338 6
all 5339
imp 5340 6
imp 5341 6
all 5342
imp 5343 6
* 115 331
s 5345
= 12 5346
imp 5347 6
all 5348
imp 5349 6
* 2 5346
+ 5351 10
= 1964 5352
imp 5353 6
all 5354
imp 5355 6
imp 5356 6
imp 5350 5357
imp 5358 6
imp 5359 1151
imp 5360 6
imp 5361 6
all 5362
imp 5363 6
imp 5364 6
all 5365
imp 5366 6
imp 5367 528
imp 5368 6
imp 5369 6
imp 193 5370
imp 5371 6
imp 5372 6
all 5373
imp 5374 6
imp 5375 6
all 5376
imp 5377 6
imp 1024 5378
all 5379
imp 5380 6
imp 1020 5381
imp 5382 6
imp 5383 6
imp 159 5384
imp 5385 6
imp 5386 6
all 5387
imp 5388 6
imp 5389 6
all 5390
imp 5391 6
* 115 340
s 5393
= 12 5394
imp 5395 6
all 5396
imp 5397 6
* 2 5394
+ 5399 10
= 1972 5400
imp 5401 6
all 5402
imp 5403 6
imp 5404 6
imp 5398 5405
imp 5406 6
imp 5407 1151
imp 5408 6
imp 5409 6
all 5410
imp 5411 6
imp 5412 6
all 5413
imp 5414 6
imp 5415 528
imp 5416 6
imp 5417 6
imp 193 5418
imp 5419 6
imp 5420 6
all 5421
imp 5422 6
imp 5423 6
all 5424
imp 5425 6
imp 1024 5426
all 5427
imp 5428 6
imp 1196 5429
imp 5430 6
imp 5431 6
imp 159 5432
imp 5433 6
imp 5434 6
all 5435
imp 5436 6
imp 5437 6
all 5438
imp 5439 6
* 10 221
+ 2 5441
= 30 5442
imp 5440 5443
imp 5392 5444
imp 2983 5445
all 5446
all 5447
all 5448
imp 5449 6
imp 5344 5450
imp 5451 6
imp 5452 6
imp 5319 5453
imp 5454 6
imp 5455 6
imp 5300 5456
imp 5457 6
imp 5458 6
imp 2867 5459
imp 5460 6
imp 5461 6
all 5462
imp 5463 6
imp 5464 6
all 5465
imp 5466 6
imp 5467 6
all 5468
imp 5469 6
imp 5470 6
all 5471
imp 5472 6
* 160 377
s 5474
= 12 5475
imp 5476 6
all 5477
imp 5478 6
* 2 5475
+ 5480 10
= 194 5481
imp 5482 6
all 5483
imp 5484 6
imp 5485 6
imp 5479 5486
imp 5487 6
imp 5488 1553
imp 5489 6
imp 5490 6
all 5491
imp 5492 6
imp 5493 6
all 5494
imp 5495 6
imp 1481 5496
imp 3015 5497
all 5498
all 5499
= 32 5475
imp 5501 6
all 5502
imp 5503 6
+ 5480 30
= 194 5505
imp 5506 6
all 5507
imp 5508 6
imp 5509 6
imp 5504 5510
imp 5511 6
imp 5512 1367
imp 5513 6
imp 5514 6
imp 1496 5515
imp 5516 6
imp 5517 6
all 5518
imp 5519 6
imp 5520 6
all 5521
imp 5522 6
imp 91 5523
imp 3015 5524
all 5525
all 5526
+ 2 377
= 30 5528
imp 1662 5529
imp 5530 1668
imp 5531 6
imp 1661 5532
imp 1613 5533
imp 3025 5534
all 5535
all 5536
all 5537
* 1 566
s 5539
= 12 5540
imp 5541 6
all 5542
imp 5543 6
* 2 5540
+ 5545 10
= 377 5546
imp 5547 6
all 5548
imp 5549 6
imp 5550 6
imp 5544 5551
imp 5552 6
* 1 326
s 5554
= 32 5555
imp 5556 6
all 5557
imp 5558 6
* 2 5555
+ 5560 30
= 4 5561
imp 5562 6
all 5563
imp 5564 6
imp 5565 6
imp 5559 5566
imp 5567 6
imp 5568 1292
imp 5553 5569
imp 1291 5570
imp 1285 5571
imp 3033 5572
all 5573
all 5574
all 5575
= 161 196
imp 5577 6
all 5578
imp 5579 6
+ 202 33
= 201 5581
imp 5582 6
all 5583
imp 5584 6
imp 5585 6
imp 5580 5586
imp 5587 6
= 3 568
imp 5589 6
all 5590
imp 5591 6
+ 573 0
= 377 5593
imp 5594 6
all 5595
imp 5596 6
imp 5597 6
imp 5592 5598
imp 5599 6
imp 5600 2366
imp 5588 5601
imp 1855 5602
imp 3041 5603
all 5604
all 5605
all 5606
all 5607
all 5608
imp 5609 6
imp 5576 5610
imp 5611 6
imp 5612 6
imp 5538 5613
imp 5614 6
imp 5615 6
imp 5527 5616
imp 5617 6
imp 5618 6
imp 5500 5619
imp 5620 6
imp 5621 6
imp 5473 5622
imp 5623 6
imp 5624 6
all 5625
imp 5626 6
imp 5627 6
all 5628
imp 5629 6
imp 5630 6
all 5631
imp 5632 6
imp 5633 6
all 5634
imp 5635 6
spec 5278 33 1938
* 11 194
s 5638
= 32 5639
imp 5640 6
all 5641
imp 5642 6
* 2 5639
+ 5644 30
= 201 5645
imp 5646 6
all 5647
imp 5648 6
imp 5649 6
imp 5643 5650
imp 5651 6
imp 5652 2704
imp 2061 5653
all 5654
all 5655
* 11 566
s 5657
= 32 5658
imp 5659 6
all 5660
imp 5661 6
* 2 5658
+ 5663 30
= 377 5664
imp 5665 6
all 5666
imp 5667 6
imp 5668 6
imp 5662 5669
imp 5670 6
imp 5671 2725
imp 2061 5672
all 5673
all 5674
+ 2510 2
= 5676 224
imp 5677 6
all 5678
imp 5679 6
+ 229 1031
= 10 5681
imp 5682 6
all 5683
imp 5684 6
imp 5685 6
imp 5680 5686
imp 5687 6
imp 5688 6
imp 218 5689
imp 5690 6
imp 5691 6
imp 70 5692
imp 5693 6
imp 5694 6
all 5695
imp 5696 6
imp 5697 6
all 5698
imp 5699 6
* 115 1972
s 5701
= 12 5702
imp 5703 6
all 5704
imp 5705 6
* 2 5702
+ 5707 10
= 331 5708
imp 5709 6
all 5710
imp 5711 6
imp 5712 6
imp 5706 5713
imp 5714 6
imp 5715 1151
imp 5716 6
imp 5717 6
all 5718
imp 5719 6
imp 5720 6
all 5721
imp 5722 6
imp 5723 528
imp 5724 6
imp 5725 6
imp 193 5726
imp 5727 6
imp 5728 6
all 5729
imp 5730 6
imp 5731 6
all 5732
imp 5733 6
imp 1024 5734
all 5735
imp 5736 6
imp 1020 5737
imp 5738 6
imp 5739 6
imp 159 5740
imp 5741 6
imp 5742 6
all 5743
imp 5744 6
imp 5745 6
all 5746
imp 5747 6
* 115 2103
s 5749
= 12 5750
imp 5751 6
all 5752
imp 5753 6
* 2 5750
+ 5755 10
= 340 5756
imp 5757 6
all 5758
imp 5759 6
imp 5760 6
imp 5754 5761
imp 5762 6
imp 5763 1151
imp 5764 6
imp 5765 6
all 5766
imp 5767 6
imp 5768 6
all 5769
imp 5770 6
imp 5771 528
imp 5772 6
imp 5773 6
imp 193 5774
imp 5775 6
imp 5776 6
all 5777
imp 5778 6
imp 5779 6
all 5780
imp 5781 6
imp 1024 5782
all 5783
imp 5784 6
imp 1196 5785
imp 5786 6
imp 5787 6
imp 159 5788
imp 5789 6
imp 5790 6
all 5791
imp 5792 6
imp 5793 6
all 5794
imp 5795 6
* 10 1031
+ 2 5797
= 30 5798
imp 5796 5799
imp 5748 5800
imp 2757 5801
all 5802
all 5803
all 5804
imp 5805 6
imp 5700 5806
imp 5807 6
imp 5808 6
imp 5675 5809
imp 5810 6
imp 5811 6
imp 5656 5812
imp 5813 6
imp 5814 6
imp 2651 5815
imp 5816 6
imp 5817 6
all 5818
imp 5819 6
imp 5820 6
all 5821
imp 5822 6
imp 5823 6
all 5824
imp 5825 6
imp 5826 6
all 5827
imp 5828 6
= 177 1474
imp 5830 6
all 5831
imp 5832 6
imp 5833 6
imp 1472 5834
imp 5835 6
* 160 566
s 5837
= 12 5838
imp 5839 6
all 5840
imp 5841 6
* 2 5838
+ 5843 10
= 377 5844
imp 5845 6
all 5846
imp 5847 6
imp 5848 6
imp 5842 5849
imp 5850 6
imp 5851 1795
imp 5852 6
imp 5853 6
all 5854
imp 5855 6
imp 5856 6
all 5857
imp 5858 6
imp 5836 5859
imp 765 5860
all 5861
all 5862
= 32 5838
imp 5864 6
all 5865
imp 5866 6
+ 5843 30
= 377 5868
imp 5869 6
all 5870
imp 5871 6
imp 5872 6
imp 5867 5873
imp 5874 6
imp 5875 1367
imp 5876 6
imp 5877 6
imp 1738 5878
imp 5879 6
imp 5880 6
all 5881
imp 5882 6
imp 5883 6
all 5884
imp 5885 6
imp 91 5886
imp 765 5887
all 5888
all 5889
= 201 1573
imp 5891 6
all 5892
imp 5893 6
imp 5894 6
imp 1571 5895
imp 5896 6
imp 5897 1151
imp 5898 6
imp 5899 6
all 5900
imp 5901 6
imp 5902 6
all 5903
imp 5904 6
imp 5905 528
imp 5906 6
imp 5907 6
imp 193 5908
imp 5909 6
imp 5910 6
all 5911
imp 5912 6
imp 5913 6
all 5914
imp 5915 6
imp 1024 5916
all 5917
imp 5918 6
imp 1020 5919
imp 5920 6
imp 5921 6
imp 159 5922
imp 5923 6
imp 5924 6
all 5925
imp 5926 6
imp 5927 6
all 5928
imp 5929 6
+ 2 566
= 30 5931
imp 1662 5932
imp 5933 1668
imp 5934 6
imp 1661 5935
imp 5930 5936
imp 2795 5937
all 5938
all 5939
all 5940
* 1 4
s 5942
= 12 5943
imp 5944 6
all 5945
imp 5946 6
* 2 5943
+ 5948 10
= 566 5949
imp 5950 6
all 5951
imp 5952 6
imp 5953 6
imp 5947 5954
imp 5955 6
= 32 1813
imp 5957 6
all 5958
imp 5959 6
+ 1818 30
= 326 5961
imp 5962 6
all 5963
imp 5964 6
imp 5965 6
imp 5960 5966
imp 5967 6
imp 5968 1292
imp 5956 5969
imp 1291 5970
imp 1285 5971
imp 2803 5972
all 5973
all 5974
all 5975
= 161 1198
imp 5977 6
all 5978
imp 5979 6
+ 1203 33
= 194 5981
imp 5982 6
all 5983
imp 5984 6
imp 5985 6
imp 5980 5986
imp 5987 6
= 3 1567
imp 5989 6
all 5990
imp 5991 6
+ 1572 0
= 566 5993
imp 5994 6
all 5995
imp 5996 6
imp 5997 6
imp 5992 5998
imp 5999 6
= 326 2342
imp 6001 6
all 6002
imp 6003 6
imp 6004 6
imp 2340 6005
imp 6006 6
imp 6007 2365
imp 6000 6008
imp 5988 6009
imp 1855 6010
imp 2811 6011
all 6012
all 6013
all 6014
all 6015
all 6016
imp 6017 6
imp 5976 6018
imp 6019 6
imp 6020 6
imp 5941 6021
imp 6022 6
imp 6023 6
imp 5890 6024
imp 6025 6
imp 6026 6
imp 5863 6027
imp 6028 6
imp 6029 6
imp 5829 6030
imp 6031 6
imp 6032 6
all 6033
imp 6034 6
imp 6035 6
all 6036
imp 6037 6
imp 6038 6
all 6039
imp 6040 6
spec 5634 0 1938
imp 5315 2477
imp 1057 6043
all 6044
all 6045
imp 1963 2498
imp 1057 6047
all 6048
all 6049
+ 312 2
= 6051 2512
imp 6052 6
all 6053
imp 6054 6
+ 2517 201
= 10 6056
imp 6057 6
all 6058
imp 6059 6
imp 6060 6
imp 6055 6061
imp 6062 6
imp 6063 6
imp 2509 6064
imp 6065 6
imp 6066 6
imp 70 6067
imp 6068 6
imp 6069 6
all 6070
imp 6071 6
imp 6072 6
all 6073
imp 6074 6
imp 1020 5429
imp 6076 6
imp 6077 6
imp 159 6078
imp 6079 6
imp 6080 6
all 6081
imp 6082 6
imp 6083 6
all 6084
imp 6085 6
imp 1196 2134
imp 6087 6
imp 6088 6
imp 159 6089
imp 6090 6
imp 6091 6
all 6092
imp 6093 6
imp 6094 6
all 6095
imp 6096 6
* 10 201
+ 2 6098
= 30 6099
imp 6097 6100
imp 6086 6101
imp 2541 6102
all 6103
all 6104
all 6105
imp 6106 6
imp 6075 6107
imp 6108 6
imp 6109 6
imp 6050 6110
imp 6111 6
imp 6112 6
imp 6046 6113
imp 6114 6
imp 6115 6
imp 2425 6116
imp 6117 6
imp 6118 6
all 6119
imp 6120 6
imp 6121 6
all 6122
imp 6123 6
imp 6124 6
all 6125
imp 6126 6
imp 6127 6
all 6128
imp 6129 6
imp 916 1522
imp 968 6131
all 6132
all 6133
imp 968 1562
all 6135
all 6136
imp 1020 1233
imp 6138 6
imp 6139 6
imp 159 6140
imp 6141 6
imp 6142 6
all 6143
imp 6144 6
imp 6145 6
all 6146
imp 6147 6
+ 2 4
= 30 6149
imp 1662 6150
imp 6151 1668
imp 6152 6
imp 1661 6153
imp 6148 6154
imp 2579 6155
all 6156
all 6157
all 6158
= 12 5555
imp 6160 6
all 6161
imp 6162 6
+ 5560 10
= 4 6164
imp 6165 6
all 6166
imp 6167 6
imp 6168 6
imp 6163 6169
imp 6170 6
= 32 2264
imp 6172 6
all 6173
imp 6174 6
+ 2269 30
= 258 6176
imp 6177 6
all 6178
imp 6179 6
imp 6180 6
imp 6175 6181
imp 6182 6
imp 6183 1292
imp 6171 6184
imp 1291 6185
imp 1285 6186
imp 2587 6187
all 6188
all 6189
all 6190
= 161 568
imp 6192 6
all 6193
imp 6194 6
+ 573 33
= 377 6196
imp 6197 6
all 6198
imp 6199 6
imp 6200 6
imp 6195 6201
imp 6202 6
= 3 2306
imp 6204 6
all 6205
imp 6206 6
+ 2311 0
= 4 6208
imp 6209 6
all 6210
imp 6211 6
imp 6212 6
imp 6207 6213
imp 6214 6
= 12 2321
imp 6216 6
all 6217
imp 6218 6
+ 2326 10
= 258 6220
imp 6221 6
all 6222
imp 6223 6
imp 6224 6
imp 6219 6225
imp 6226 6
imp 6227 2365
imp 6215 6228
imp 6203 6229
imp 1855 6230
imp 2595 6231
all 6232
all 6233
all 6234
all 6235
all 6236
imp 6237 6
imp 6191 6238
imp 6239 6
imp 6240 6
imp 6159 6241
imp 6242 6
imp 6243 6
imp 6137 6244
imp 6245 6
imp 6246 6
imp 6134 6247
imp 6248 6
imp 6249 6
imp 6130 6250
imp 6251 6
imp 6252 6
all 6253
imp 6254 6
imp 6255 6
all 6256
imp 6257 6
spec 6039 10 1938
imp 5671 2017
imp 373 6260
all 6261
all 6262
* 11 326
s 6264
= 32 6265
imp 6266 6
all 6267
imp 6268 6
* 2 6265
+ 6270 30
= 4 6271
imp 6272 6
all 6273
imp 6274 6
imp 6275 6
imp 6269 6276
imp 6277 6
imp 6278 2053
imp 373 6279
all 6280
all 6281
+ 1061 2
= 6283 2067
imp 6284 6
all 6285
imp 6286 6
+ 2072 194
= 10 6288
imp 6289 6
all 6290
imp 6291 6
imp 6292 6
imp 6287 6293
imp 6294 6
imp 6295 6
imp 2064 6296
imp 6297 6
imp 6298 6
imp 70 6299
imp 6300 6
imp 6301 6
all 6302
imp 6303 6
imp 6304 6
all 6305
imp 6306 6
imp 1020 5785
imp 6308 6
imp 6309 6
imp 159 6310
imp 6311 6
imp 6312 6
all 6313
imp 6314 6
imp 6315 6
all 6316
imp 6317 6
* 115 328
s 6319
= 12 6320
imp 6321 6
all 6322
imp 6323 6
* 2 6320
+ 6325 10
= 211 6326
imp 6327 6
all 6328
imp 6329 6
imp 6330 6
imp 6324 6331
imp 6332 6
imp 6333 1151
imp 6334 6
imp 6335 6
all 6336
imp 6337 6
imp 6338 6
all 6339
imp 6340 6
imp 6341 528
imp 6342 6
imp 6343 6
imp 193 6344
imp 6345 6
imp 6346 6
all 6347
imp 6348 6
imp 6349 6
all 6350
imp 6351 6
imp 1024 6352
all 6353
imp 6354 6
imp 1196 6355
imp 6356 6
imp 6357 6
imp 159 6358
imp 6359 6
imp 6360 6
all 6361
imp 6362 6
imp 6363 6
all 6364
imp 6365 6
* 10 194
+ 2 6367
= 30 6368
imp 6366 6369
imp 6318 6370
imp 2096 6371
all 6372
all 6373
all 6374
imp 6375 6
imp 6307 6376
imp 6377 6
imp 6378 6
imp 6282 6379
imp 6380 6
imp 6381 6
imp 6263 6382
imp 6383 6
imp 6384 6
imp 1948 6385
imp 6386 6
imp 6387 6
all 6388
imp 6389 6
imp 6390 6
all 6391
imp 6392 6
imp 6393 6
all 6394
imp 6395 6
imp 6396 6
all 6397
imp 6398 6
imp 1092 1762
all 6400
all 6401
= 40 84
imp 6403 6
all 6404
imp 6405 6
imp 6406 6
imp 82 6407
imp 6408 6
imp 6409 1803
imp 1092 6410
all 6411
all 6412
imp 581 1151
imp 6414 6
imp 6415 6
all 6416
imp 6417 6
imp 6418 6
all 6419
imp 6420 6
imp 6421 528
imp 6422 6
imp 6423 6
imp 193 6424
imp 6425 6
imp 6426 6
all 6427
imp 6428 6
imp 6429 6
all 6430
imp 6431 6
imp 1024 6432
all 6433
imp 6434 6
imp 1020 6435
imp 6436 6
imp 6437 6
imp 159 6438
imp 6439 6
imp 6440 6
all 6441
imp 6442 6
imp 6443 6
all 6444
imp 6445 6
= 4 1621
imp 6447 6
all 6448
imp 6449 6
imp 6450 6
imp 1619 6451
imp 6452 6
imp 6453 1151
imp 6454 6
imp 6455 6
all 6456
imp 6457 6
imp 6458 6
all 6459
imp 6460 6
imp 6461 528
imp 6462 6
imp 6463 6
imp 193 6464
imp 6465 6
imp 6466 6
all 6467
imp 6468 6
imp 6469 6
all 6470
imp 6471 6
imp 1024 6472
all 6473
imp 6474 6
imp 1196 6475
imp 6476 6
imp 6477 6
imp 159 6478
imp 6479 6
imp 6480 6
all 6481
imp 6482 6
imp 6483 6
all 6484
imp 6485 6
+ 2 326
= 30 6487
imp 1662 6488
imp 6489 1668
imp 6490 6
imp 6486 6491
imp 6446 6492
imp 2247 6493
all 6494
all 6495
all 6496
imp 2262 1845
all 6498
all 6499
all 6500
= 117 2357
imp 6502 6
all 6503
imp 6504 6
imp 6505 6
imp 2355 6506
imp 6507 6
imp 6508 1913
imp 1894 6509
imp 1879 6510
imp 1867 6511
imp 1855 6512
imp 2304 6513
all 6514
all 6515
all 6516
all 6517
all 6518
imp 6519 6
imp 6501 6520
imp 6521 6
imp 6522 6
imp 6497 6523
imp 6524 6
imp 6525 6
imp 6413 6526
imp 6527 6
imp 6528 6
imp 6402 6529
imp 6530 6
imp 6531 6
imp 6399 6532
imp 6533 6
imp 6534 6
all 6535
imp 6536 6
spec 6256 30 1938
imp 3033 641
all 6539
all 6540
all 6541
= 666 3744
imp 6543 6
all 6544
imp 6545 6
+ 3749 20
= 10 6547
imp 6548 6
all 6549
imp 6550 6
imp 6551 6
imp 6546 6552
imp 6553 6
imp 6554 6
imp 3742 6555
imp 6556 6
imp 6557 6
imp 70 6558
imp 6559 6
imp 6560 6
all 6561
imp 6562 6
imp 6563 6
all 6564
imp 6565 6
imp 6566 880
imp 6567 6
imp 6568 6
all 6569
imp 6570 6
imp 6571 6
all 6572
imp 6573 6
imp 6574 6
all 6575
imp 6576 6
imp 6577 6
all 6578
imp 6579 6
imp 6580 6
all 6581
imp 6582 6
imp 1963 6583
imp 3015 6584
all 6585
all 6586
imp 6566 943
imp 6588 6
imp 6589 6
all 6590
imp 6591 6
imp 6592 6
all 6593
imp 6594 6
imp 6595 6
all 6596
imp 6597 6
imp 6598 6
all 6599
imp 6600 6
imp 6601 6
all 6602
imp 6603 6
imp 2036 6604
imp 3015 6605
all 6606
all 6607
= 2065 1063
imp 6609 6
all 6610
imp 6611 6
+ 1068 377
= 10 6613
imp 6614 6
all 6615
imp 6616 6
imp 6617 6
imp 6612 6618
imp 6619 6
imp 6620 6
imp 1060 6621
imp 6622 6
imp 6623 6
imp 70 6624
imp 6625 6
imp 6626 6
all 6627
imp 6628 6
imp 6629 6
all 6630
imp 6631 6
imp 3025 2161
all 6633
all 6634
all 6635
imp 6636 6
imp 6632 6637
imp 6638 6
imp 6639 6
imp 6608 6640
imp 6641 6
imp 6642 6
imp 6587 6643
imp 6644 6
imp 6645 6
imp 6542 6646
imp 6647 6
imp 6648 6
all 6649
imp 6650 6
imp 6651 6
all 6652
imp 6653 6
imp 6654 6
all 6655
imp 6656 6
imp 6657 6
all 6658
imp 6659 6
imp 649 2216
all 6661
all 6662
imp 1005 2254
all 6664
all 6665
all 6666
imp 9 2296
all 6668
all 6669
all 6670
= 116 377
imp 6672 6
all 6673
imp 6674 6
imp 6675 2369
all 6676
all 6677
all 6678
all 6679
all 6680
imp 6681 6
imp 6671 6682
imp 6683 6
imp 6684 6
imp 6667 6685
imp 6686 6
imp 6687 6
imp 3870 6688
imp 6689 6
imp 6690 6
imp 6663 6691
imp 6692 6
imp 6693 6
imp 6660 6694
imp 6695 6
spec 6535 2 1938
mp 6660 1938 1938
mp 6663 1938 1938
mp 3870 1938 1938
= 12 4879
imp 6701 6
all 6702
imp 6703 6
+ 4884 10
= 221 6705
imp 6706 6
all 6707
imp 6708 6
imp 6709 6
imp 6704 6710
imp 6711 6
imp 6712 1151
imp 6713 6
imp 6714 6
all 6715
imp 6716 6
imp 6717 6
all 6718
imp 6719 6
imp 6720 528
imp 6721 6
imp 6722 6
imp 193 6723
imp 6724 6
imp 6725 6
all 6726
imp 6727 6
imp 6728 6
all 6729
imp 6730 6
imp 1024 6731
all 6732
imp 6733 6
imp 1020 6734
imp 6735 6
imp 6736 6
imp 159 6737
imp 6738 6
imp 6739 6
all 6740
imp 6741 6
imp 6742 6
all 6743
imp 6744 6
imp 210 1151
imp 6746 6
imp 6747 6
all 6748
imp 6749 6
imp 6750 6
all 6751
imp 6752 6
imp 6753 528
imp 6754 6
imp 6755 6
imp 193 6756
imp 6757 6
imp 6758 6
all 6759
imp 6760 6
imp 6761 6
all 6762
imp 6763 6
imp 1024 6764
all 6765
imp 6766 6
imp 1196 6767
imp 6768 6
imp 6769 6
imp 159 6770
imp 6771 6
imp 6772 6
all 6773
imp 6774 6
imp 6775 6
all 6776
imp 6777 6
* 10 326
+ 2 6779
= 30 6780
imp 6778 6781
imp 6745 6782
imp 2247 6783
all 6784
all 6785
all 6786
imp 6413 6497
imp 6402 6788
imp 6787 6789
* 10 4
+ 2 6791
= 30 6792
imp 1457 6793
imp 1446 6794
imp 2579 6795
all 6796
all 6797
all 6798
imp 6137 6159
imp 6134 6800
imp 6799 6801
all 6802
imp 1020 6355
imp 6804 6
imp 6805 6
imp 159 6806
imp 6807 6
imp 6808 6
all 6809
imp 6810 6
imp 6811 6
all 6812
imp 6813 6
imp 1196 6734
imp 6815 6
imp 6816 6
imp 159 6817
imp 6818 6
imp 6819 6
all 6820
imp 6821 6
imp 6822 6
all 6823
imp 6824 6
* 10 566
+ 2 6826
= 30 6827
imp 6825 6828
imp 6814 6829
imp 2795 6830
all 6831
all 6832
all 6833
imp 5890 5941
imp 5863 6835
imp 6834 6836
all 6837
all 6838
imp 5527 5538
imp 5500 6840
imp 6636 6841
all 6842
all 6843
all 6844
imp 6366 1460
imp 6318 6846
imp 2096 6847
all 6848
all 6849
all 6850
imp 5125 5878
imp 6852 6
imp 6853 6
all 6854
imp 6855 6
imp 6856 6
all 6857
imp 6858 6
imp 1481 6859
imp 373 6860
all 6861
all 6862
imp 5851 5169
imp 6864 6
imp 6865 6
all 6866
imp 6867 6
imp 6868 6
all 6869
imp 6870 6
imp 91 6871
imp 373 6872
all 6873
all 6874
imp 2096 1672
all 6876
all 6877
all 6878
imp 6875 6879
imp 6863 6880
imp 6851 6881
all 6882
all 6883
all 6884
all 6885
imp 6097 1460
imp 6086 6887
imp 1398 6888
all 6889
all 6890
all 6891
imp 4805 5515
imp 6893 6
imp 6894 6
all 6895
imp 6896 6
imp 6897 6
all 6898
imp 6899 6
imp 1481 6900
imp 409 6901
all 6902
all 6903
imp 5488 4832
imp 6905 6
imp 6906 6
all 6907
imp 6908 6
imp 6909 6
all 6910
imp 6911 6
imp 91 6912
imp 409 6913
all 6914
all 6915
imp 6916 1676
imp 6904 6917
imp 6892 6918
all 6919
all 6920
all 6921
all 6922
all 6923
= 340 1033
imp 6925 6
all 6926
imp 6927 6
imp 6928 6
imp 1030 6929
imp 6930 6
imp 6931 1151
imp 6932 6
imp 6933 6
all 6934
imp 6935 6
imp 6936 6
all 6937
imp 6938 6
imp 6939 528
imp 6940 6
imp 6941 6
imp 193 6942
imp 6943 6
imp 6944 6
all 6945
imp 6946 6
imp 6947 6
all 6948
imp 6949 6
imp 1024 6950
all 6951
imp 6952 6
imp 1196 6953
imp 6954 6
imp 6955 6
imp 159 6956
imp 6957 6
imp 6958 6
all 6959
imp 6960 6
imp 6961 6
all 6962
imp 6963 6
imp 6964 1460
imp 5748 6965
imp 1398 6966
all 6967
all 6968
all 6969
* 160 1031
s 6971
= 12 6972
imp 6973 6
all 6974
imp 6975 6
* 2 6972
+ 6977 10
= 221 6978
imp 6979 6
all 6980
imp 6981 6
imp 6982 6
imp 6976 6983
imp 6984 6
= 201 1504
imp 6986 6
all 6987
imp 6988 6
imp 6989 6
imp 1502 6990
imp 6991 6
imp 6992 1367
imp 6993 6
imp 6994 6
imp 6985 6995
imp 6996 6
imp 6997 6
all 6998
imp 6999 6
imp 7000 6
all 7001
imp 7002 6
imp 1481 7003
imp 409 7004
all 7005
all 7006
= 201 1531
imp 7008 6
all 7009
imp 7010 6
imp 7011 6
imp 1530 7012
imp 7013 6
= 32 6972
imp 7015 6
all 7016
imp 7017 6
+ 6977 30
= 221 7019
imp 7020 6
all 7021
imp 7022 6
imp 7023 6
imp 7018 7024
imp 7025 6
imp 7026 1367
imp 7027 6
imp 7028 6
imp 7014 7029
imp 7030 6
imp 7031 6
all 7032
imp 7033 6
imp 7034 6
all 7035
imp 7036 6
imp 91 7037
imp 409 7038
all 7039
all 7040
imp 7041 1676
imp 7007 7042
imp 6970 7043
all 7044
all 7045
all 7046
all 7047
all 7048
all 7049
imp 5392 1461
imp 1398 7051
all 7052
all 7053
all 7054
* 160 221
s 7056
= 12 7057
imp 7058 6
all 7059
imp 7060 6
* 2 7057
+ 7062 10
= 328 7063
imp 7064 6
all 7065
imp 7066 6
imp 7067 6
imp 7061 7068
imp 7069 6
imp 7070 1514
imp 7071 6
imp 7072 6
all 7073
imp 7074 6
imp 7075 6
all 7076
imp 7077 6
imp 1481 7078
imp 409 7079
all 7080
all 7081
= 32 7057
imp 7083 6
all 7084
imp 7085 6
+ 7062 30
= 328 7087
imp 7088 6
all 7089
imp 7090 6
imp 7091 6
imp 7086 7092
imp 7093 6
imp 7094 1367
imp 7095 6
imp 7096 6
imp 1538 7097
imp 7098 6
imp 7099 6
all 7100
imp 7101 6
imp 7102 6
all 7103
imp 7104 6
imp 91 7105
imp 409 7106
all 7107
all 7108
imp 7109 1676
imp 7082 7110
imp 7055 7111
all 7112
all 7113
all 7114
all 7115
all 7116
all 7117
all 7118
= 2426 1406
imp 7120 6
all 7121
imp 7122 6
imp 7123 6
imp 1404 7124
imp 7125 6
imp 7126 1151
imp 7127 6
imp 7128 6
all 7129
imp 7130 6
imp 7131 6
all 7132
imp 7133 6
imp 7134 528
imp 7135 6
imp 7136 6
imp 193 7137
imp 7138 6
imp 7139 6
all 7140
imp 7141 6
imp 7142 6
all 7143
imp 7144 6
imp 1024 7145
all 7146
imp 7147 6
imp 1020 7148
imp 7149 6
imp 7150 6
imp 159 7151
imp 7152 6
imp 7153 6
all 7154
imp 7155 6
imp 7156 6
all 7157
imp 7158 6
imp 7159 1461
imp 1398 7160
all 7161
all 7162
all 7163
= 211 1489
imp 7165 6
all 7166
imp 7167 6
imp 7168 6
imp 1487 7169
imp 7170 6
imp 7171 1514
imp 7172 6
imp 7173 6
all 7174
imp 7175 6
imp 7176 6
all 7177
imp 7178 6
imp 1481 7179
imp 409 7180
all 7181
all 7182
= 211 1543
imp 7184 6
all 7185
imp 7186 6
imp 7187 6
imp 1542 7188
imp 7189 6
imp 7190 1367
imp 7191 6
imp 7192 6
imp 1538 7193
imp 7194 6
imp 7195 6
all 7196
imp 7197 6
imp 7198 6
all 7199
imp 7200 6
imp 91 7201
imp 409 7202
all 7203
all 7204
imp 7205 1676
imp 7183 7206
imp 7164 7207
all 7208
all 7209
all 7210
all 7211
all 7212
all 7213
all 7214
all 7215
mp 1689 1938 1938
spec 1688 20 7217
spec 7216 13 7218
spec 7119 40 7219
spec 7050 33 7220
spec 6924 177 7221
spec 6886 117 7222
spec 6845 0 7223
spec 6839 10 7224
spec 6803 30 7225
spec 6790 2 7226
= 4 909
imp 7228 6
all 7229
imp 7230 6
imp 7231 6
imp 907 7232
imp 7233 6
imp 7234 2053
imp 373 7235
all 7236
all 7237
= 211 1204
imp 7239 6
all 7240
imp 7241 6
imp 7242 6
imp 1202 7243
imp 7244 6
imp 7245 1151
imp 7246 6
imp 7247 6
all 7248
imp 7249 6
imp 7250 6
all 7251
imp 7252 6
imp 7253 528
imp 7254 6
imp 7255 6
imp 193 7256
imp 7257 6
imp 7258 6
all 7259
imp 7260 6
imp 7261 6
all 7262
imp 7263 6
imp 1024 7264
all 7265
imp 7266 6
imp 1196 7267
imp 7268 6
imp 7269 6
imp 159 7270
imp 7271 6
imp 7272 6
all 7273
imp 7274 6
imp 7275 6
all 7276
imp 7277 6
imp 7278 6369
imp 6318 7279
imp 2096 7280
all 7281
all 7282
all 7283
imp 7284 6
imp 6307 7285
imp 7286 6
imp 7287 6
imp 7238 7288
imp 7289 6
imp 7290 6
imp 6263 7291
imp 7292 6
imp 7293 6
imp 1948 7294
imp 7295 6
imp 7296 6
all 7297
imp 7298 6
imp 7299 6
all 7300
imp 7301 6
imp 7302 6
all 7303
imp 7304 6
imp 7305 6
all 7306
imp 7307 6
= 201 1621
imp 7309 6
all 7310
imp 7311 6
imp 7312 6
imp 1619 7313
imp 7314 6
imp 7315 1151
imp 7316 6
imp 7317 6
all 7318
imp 7319 6
imp 7320 6
all 7321
imp 7322 6
imp 7323 528
imp 7324 6
imp 7325 6
imp 193 7326
imp 7327 6
imp 7328 6
all 7329
imp 7330 6
imp 7331 6
all 7332
imp 7333 6
imp 1024 7334
all 7335
imp 7336 6
imp 1196 7337
imp 7338 6
imp 7339 6
imp 159 7340
imp 7341 6
imp 7342 6
all 7343
imp 7344 6
imp 7345 6
all 7346
imp 7347 6
imp 7348 6781
imp 6745 7349
imp 2247 7350
all 7351
all 7352
all 7353
imp 7308 7354
imp 916 2498
imp 1057 7356
all 7357
all 7358
imp 1244 6100
imp 6086 7360
imp 2541 7361
all 7362
all 7363
all 7364
imp 7365 6
imp 6075 7366
imp 7367 6
imp 7368 6
imp 7359 7369
imp 7370 6
imp 7371 6
imp 6046 7372
imp 7373 6
imp 7374 6
imp 2425 7375
imp 7376 6
imp 7377 6
all 7378
imp 7379 6
imp 7380 6
all 7381
imp 7382 6
imp 7383 6
all 7384
imp 7385 6
imp 7386 6
all 7387
imp 7388 6
imp 1661 6793
imp 1446 7390
imp 2579 7391
all 7392
all 7393
all 7394
imp 7389 7395
all 7396
= 201 657
imp 7398 6
all 7399
imp 7400 6
imp 7401 6
imp 655 7402
imp 7403 6
imp 7404 2704
imp 2061 7405
all 7406
all 7407
imp 916 2725
imp 2061 7409
all 7410
all 7411
= 331 1033
imp 7413 6
all 7414
imp 7415 6
imp 7416 6
imp 1030 7417
imp 7418 6
imp 7419 1151
imp 7420 6
imp 7421 6
all 7422
imp 7423 6
imp 7424 6
all 7425
imp 7426 6
imp 7427 528
imp 7428 6
imp 7429 6
imp 193 7430
imp 7431 6
imp 7432 6
all 7433
imp 7434 6
imp 7435 6
all 7436
imp 7437 6
imp 1024 7438
all 7439
imp 7440 6
imp 1020 7441
imp 7442 6
imp 7443 6
imp 159 7444
imp 7445 6
imp 7446 6
all 7447
imp 7448 6
imp 7449 6
all 7450
imp 7451 6
imp 1244 5799
imp 7452 7453
imp 2757 7454
all 7455
all 7456
all 7457
imp 7458 6
imp 5700 7459
imp 7460 6
imp 7461 6
imp 7412 7462
imp 7463 6
imp 7464 6
imp 7408 7465
imp 7466 6
imp 7467 6
imp 2651 7468
imp 7469 6
imp 7470 6
all 7471
imp 7472 6
imp 7473 6
all 7474
imp 7475 6
imp 7476 6
all 7477
imp 7478 6
imp 7479 6
all 7480
imp 7481 6
= 211 1573
imp 7483 6
all 7484
imp 7485 6
imp 7486 6
imp 1571 7487
imp 7488 6
imp 7489 1151
imp 7490 6
imp 7491 6
all 7492
imp 7493 6
imp 7494 6
all 7495
imp 7496 6
imp 7497 528
imp 7498 6
imp 7499 6
imp 193 7500
imp 7501 6
imp 7502 6
all 7503
imp 7504 6
imp 7505 6
all 7506
imp 7507 6
imp 1024 7508
all 7509
imp 7510 6
imp 1020 7511
imp 7512 6
imp 7513 6
imp 159 7514
imp 7515 6
imp 7516 6
all 7517
imp 7518 6
imp 7519 6
all 7520
imp 7521 6
imp 1661 6828
imp 7522 7523
imp 2795 7524
all 7525
all 7526
all 7527
imp 7482 7528
all 7529
all 7530
imp 664 2920
imp 2506 7532
all 7533
all 7534
imp 916 2941
imp 2506 7536
all 7537
all 7538
imp 1244 5443
imp 1184 7540
imp 2983 7541
all 7542
all 7543
all 7544
imp 7545 6
imp 5344 7546
imp 7547 6
imp 7548 6
imp 7539 7549
imp 7550 6
imp 7551 6
imp 7535 7552
imp 7553 6
imp 7554 6
imp 2867 7555
imp 7556 6
imp 7557 6
all 7558
imp 7559 6
imp 7560 6
all 7561
imp 7562 6
imp 7563 6
all 7564
imp 7565 6
imp 7566 6
all 7567
imp 7568 6
imp 1661 2159
imp 1613 7570
imp 3025 7571
all 7572
all 7573
all 7574
imp 7569 7575
all 7576
all 7577
all 7578
imp 664 3150
imp 215 7580
all 7581
all 7582
imp 916 3171
imp 215 7584
all 7585
all 7586
= 972 3185
imp 7588 6
all 7589
imp 7590 6
+ 3190 258
= 10 7592
imp 7593 6
all 7594
imp 7595 6
imp 7596 6
imp 7591 7597
imp 7598 6
imp 7599 6
imp 3182 7600
imp 7601 6
imp 7602 6
imp 70 7603
imp 7604 6
imp 7605 6
all 7606
imp 7607 6
imp 7608 6
all 7609
imp 7610 6
imp 3214 1249
all 7612
all 7613
all 7614
imp 7615 6
imp 7611 7616
imp 7617 6
imp 7618 6
imp 7587 7619
imp 7620 6
imp 7621 6
imp 7583 7622
imp 7623 6
imp 7624 6
imp 3097 7625
imp 7626 6
imp 7627 6
all 7628
imp 7629 6
imp 7630 6
all 7631
imp 7632 6
imp 7633 6
all 7634
imp 7635 6
imp 7636 6
all 7637
imp 7638 6
imp 2096 1692
all 7640
all 7641
all 7642
imp 7639 7643
all 7644
all 7645
all 7646
all 7647
mp 1703 1938 1938
spec 1702 177 7649
spec 7648 117 7650
spec 7579 20 7651
spec 7531 13 7652
spec 7397 40 7653
spec 7355 33 7654
mp 6660 7655 1938
mp 1253 7227 7656
mp 6663 7657 1938
mp 3870 7658 1938
mp 6667 1938 7659
mp 6671 1938 1938
imp 1708 6131
all 7662
all 7663
= 13 1773
imp 7665 6
all 7666
imp 7667 6
imp 7668 6
imp 1771 7669
imp 7670 6
imp 7671 1561
imp 1708 7672
all 7673
all 7674
imp 1811 6187
all 7676
all 7677
all 7678
= 177 1902
imp 7680 6
all 7681
imp 7682 6
imp 7683 6
imp 1900 7684
imp 7685 6
imp 7686 1913
imp 6227 7687
imp 6215 7688
imp 6203 7689
imp 1855 7690
imp 1853 7691
all 7692
all 7693
all 7694
all 7695
all 7696
imp 7679 7697
imp 7675 7698
imp 7664 7699
all 7700
* 11 117
s 7702
= 32 7703
imp 7704 6
all 7705
imp 7706 6
* 2 7703
+ 7708 30
= 177 7709
imp 7710 6
all 7711
imp 7712 6
imp 7713 6
imp 7707 7714
imp 7715 6
imp 7716 5859
imp 1708 7717
all 7718
all 7719
imp 1780 5886
imp 1708 7721
all 7722
all 7723
imp 1811 5972
all 7725
all 7726
all 7727
imp 1628 1914
imp 6000 7729
imp 5988 7730
imp 1855 7731
imp 1853 7732
all 7733
all 7734
all 7735
all 7736
all 7737
imp 7728 7738
imp 7724 7739
imp 7720 7740
all 7741
all 7742
= 71 1716
imp 7744 6
all 7745
imp 7746 6
imp 7747 6
imp 1714 7748
imp 7749 6
imp 7750 5496
imp 1708 7751
all 7752
all 7753
imp 1780 5523
imp 1708 7755
all 7756
all 7757
imp 1811 5572
all 7759
all 7760
all 7761
= 4 1887
imp 7763 6
all 7764
imp 7765 6
imp 7766 6
imp 1885 7767
imp 7768 6
imp 7769 1914
imp 5600 7770
imp 5588 7771
imp 1855 7772
imp 1853 7773
all 7774
all 7775
all 7776
all 7777
all 7778
imp 7762 7779
imp 7758 7780
imp 7754 7781
all 7782
all 7783
all 7784
imp 1723 6859
imp 1708 7786
all 7787
all 7788
imp 1780 6871
imp 1708 7790
all 7791
all 7792
= 32 5943
imp 7794 6
all 7795
imp 7796 6
+ 5948 30
= 566 7798
imp 7799 6
all 7800
imp 7801 6
imp 7802 6
imp 7797 7803
imp 7804 6
imp 7805 1292
imp 5207 7806
imp 1291 7807
imp 1285 7808
imp 1811 7809
all 7810
all 7811
all 7812
= 3 1198
imp 7814 6
all 7815
imp 7816 6
+ 1203 0
= 194 7818
imp 7819 6
all 7820
imp 7821 6
imp 7822 6
imp 7817 7823
imp 7824 6
imp 7825 1915
imp 5234 7826
imp 1855 7827
imp 1853 7828
all 7829
all 7830
all 7831
all 7832
all 7833
imp 7813 7834
imp 7793 7835
imp 7789 7836
all 7837
all 7838
all 7839
all 7840
= 194 1743
imp 7842 6
all 7843
imp 7844 6
imp 7845 6
imp 1742 7846
imp 7847 6
imp 7848 1367
imp 7849 6
imp 7850 6
imp 4805 7851
imp 7852 6
imp 7853 6
all 7854
imp 7855 6
imp 7856 6
all 7857
imp 7858 6
imp 1723 7859
imp 1708 7860
all 7861
all 7862
= 194 1332
imp 7864 6
all 7865
imp 7866 6
imp 7867 6
imp 1330 7868
imp 7869 6
imp 7870 4832
imp 7871 6
imp 7872 6
all 7873
imp 7874 6
imp 7875 6
all 7876
imp 7877 6
imp 1780 7878
imp 1708 7879
all 7880
all 7881
= 377 1834
imp 7883 6
all 7884
imp 7885 6
imp 7886 6
imp 1832 7887
imp 7888 6
imp 7889 1292
imp 4870 7890
imp 1291 7891
imp 1285 7892
imp 1811 7893
all 7894
all 7895
all 7896
= 201 1872
imp 7898 6
all 7899
imp 7900 6
imp 7901 6
imp 1871 7902
imp 7903 6
imp 7904 1915
imp 4892 7905
imp 1855 7906
imp 1853 7907
all 7908
all 7909
all 7910
all 7911
all 7912
imp 7897 7913
imp 7882 7914
imp 7863 7915
all 7916
all 7917
all 7918
all 7919
all 7920
imp 6985 1753
imp 7922 6
imp 7923 6
all 7924
imp 7925 6
imp 7926 6
all 7927
imp 7928 6
imp 1723 7929
imp 1708 7930
all 7931
all 7932
imp 1339 7029
imp 7934 6
imp 7935 6
all 7936
imp 7937 6
imp 7938 6
all 7939
imp 7940 6
imp 1780 7941
imp 1708 7942
all 7943
all 7944
* 1 201
s 7946
= 12 7947
imp 7948 6
all 7949
imp 7950 6
* 2 7947
+ 7952 10
= 1031 7953
imp 7954 6
all 7955
imp 7956 6
imp 7957 6
imp 7951 7958
imp 7959 6
imp 7960 1842
imp 1291 7961
imp 1285 7962
imp 1811 7963
all 7964
all 7965
all 7966
= 161 1400
imp 7968 6
all 7969
imp 7970 6
+ 1405 33
= 328 7972
imp 7973 6
all 7974
imp 7975 6
imp 7976 6
imp 7971 7977
imp 7978 6
imp 7979 1916
imp 1855 7980
imp 1853 7981
all 7982
all 7983
all 7984
all 7985
all 7986
imp 7967 7987
imp 7945 7988
imp 7933 7989
all 7990
all 7991
all 7992
all 7993
all 7994
all 7995
= 328 1731
imp 7997 6
all 7998
imp 7999 6
imp 8000 6
imp 1729 8001
imp 8002 6
imp 8003 1753
imp 8004 6
imp 8005 6
all 8006
imp 8007 6
imp 8008 6
all 8009
imp 8010 6
imp 1723 8011
imp 1708 8012
all 8013
all 8014
= 328 1785
imp 8016 6
all 8017
imp 8018 6
imp 8019 6
imp 1784 8020
imp 8021 6
imp 8022 1367
imp 8023 6
imp 8024 6
imp 1339 8025
imp 8026 6
imp 8027 6
all 8028
imp 8029 6
imp 8030 6
all 8031
imp 8032 6
imp 1780 8033
imp 1708 8034
all 8035
all 8036
= 221 1819
imp 8038 6
all 8039
imp 8040 6
imp 8041 6
imp 1817 8042
imp 8043 6
imp 8044 1842
imp 1291 8045
imp 1285 8046
imp 1811 8047
all 8048
all 8049
all 8050
= 211 1860
imp 8052 6
all 8053
imp 8054 6
imp 8055 6
imp 1859 8056
imp 8057 6
imp 8058 1916
imp 1855 8059
imp 1853 8060
all 8061
all 8062
all 8063
all 8064
all 8065
imp 8051 8066
imp 8037 8067
imp 8015 8068
all 8069
all 8070
all 8071
all 8072
all 8073
all 8074
all 8075
mp 1936 1938 1938
spec 1935 20 8077
spec 8076 13 8078
spec 7996 40 8079
spec 7921 33 8080
spec 7841 0 8081
spec 7785 10 8082
spec 7743 30 8083
spec 7701 2 8084
spec 1927 177 8085
mp 6663 8086 1938
mp 3870 8087 1938
mp 6671 8088 1938
mp 6681 7661 8089
intro 8090
mp 6684 7660 8091
intro 8092
mp 6687 6700 8093
intro 8094
mp 6690 6699 8095
intro 8096
mp 6693 6698 8097
intro 8098
mp 6696 6697 8099
intro 8100
mp 6537 6538 8101
intro 8102
mp 6258 6259 8103
intro 8104
mp 6041 6042 8105
intro 8106
mp 5636 5637 8107
intro 8108
mp 5280 5281 8109
intro 8110
mp 4933 4934 8111
intro 8112
mp 4664 4665 8113
intro 8114
mp 4437 4438 8115
intro 8116
mp 4333 1938 8117
intro 8118
gen 8119
mp 3872 1938 8120
intro 8121
dne 8122
mp 4125 1938 8123
intro 8124
gen 8125
mp 3875 3917 8126
intro 8127
dne 8128
mp 3867 1938 8129
intro 8130
gen 8131
mp 3344 1938 8132
intro 8133
dne 8134
mp 3649 1938 8135
intro 8136
gen 8137
mp 3347 3430 8138
intro 8139
dne 8140
intro 8141
mp 1300 1938 1938
intro 8143
intro 8144
mp 1302 1938 8145
intro 8146
dne 8147
mp 1300 8142 8148
intro 8149
mp 1277 1938 1938
intro 8151
intro 8152
mp 1302 1938 8153
intro 8154
dne 8155
mp 1277 8150 8156
intro 8157
mp 1303 8158 1938
mp 3308 1938 8159
intro 8160
gen 8161
mp 1305 1938 8162
intro 8163
dne 8164
mp 3089 1938 8165
intro 8166
gen 8167
mp 1308 1938 8168
intro 8169
dne 8170
mp 2859 1938 8171
intro 8172
gen 8173
mp 1311 1938 8174
intro 8175
dne 8176
mp 2643 1938 8177
intro 8178
gen 8179
mp 1314 1938 8180
intro 8181
dne 8182
mp 2417 1938 8183
intro 8184
gen 8185
mp 1317 1940 8186
intro 8187
dne 8188
gen 8189
intro 8190
intro 8191
intro 8192
intro 8193
intro 8194
intro 8195
intro 1938
mp 1937 8196 8197
intro 8198
mp 1704 8199 8197
intro 8200
mp 1690 8201 8197
intro 8202
mp 1394 8203 8197
intro 8204
mp 1320 8205 8197"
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
