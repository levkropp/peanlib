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
all 264
= 167 19
imp 266 6
all 267
imp 268 6
* 42 19
s 270
= 50 271
imp 272 6
all 273
imp 274 6
* 2 271
+ 276 10
= 21 277
imp 278 6
all 279
imp 280 6
imp 281 6
imp 275 282
imp 283 6
v n13
* 1 285
s 286
= 43 287
imp 288 6
all 289
imp 290 6
v n14
* 2 287
+ 293 32
= 292 294
imp 295 6
all 296
imp 297 6
imp 298 6
imp 291 299
imp 300 6
* 1 121
s 302
= 50 303
imp 304 6
all 305
imp 306 6
* 2 303
+ 308 10
= 44 309
imp 310 6
all 311
imp 312 6
imp 313 6
imp 307 314
imp 315 6
+ 2 2
= 0 317
imp 318 6
all 319
imp 320 6
= 32 10
imp 321 322
imp 321 6
= 32 2
imp 324 325
imp 326 6
imp 323 327
imp 328 6
imp 329 6
imp 316 330
imp 331 6
imp 332 6
imp 301 333
imp 334 6
imp 335 6
all 336
imp 337 6
imp 338 6
all 339
imp 340 6
imp 284 341
imp 162 342
all 343
all 344
* 166 0
s 346
= 43 347
imp 348 6
all 349
imp 350 6
* 2 347
+ 352 32
= 89 353
imp 354 6
all 355
imp 356 6
imp 357 6
imp 351 358
imp 359 6
* 166 21
s 361
= 50 362
imp 363 6
all 364
imp 365 6
* 2 362
+ 367 10
= 158 368
imp 369 6
all 370
imp 371 6
imp 372 6
imp 366 373
imp 374 6
= 4 317
imp 376 6
all 377
imp 378 6
imp 379 6
imp 380 259
imp 375 381
imp 360 382
imp 345 383
imp 269 384
all 385
all 386
all 387
all 388
all 389
all 390
all 391
all 392
all 393
all 394
* 166 129
s 396
= 50 397
imp 398 6
all 399
imp 400 6
* 2 397
+ 402 10
= 92 403
imp 404 6
all 405
imp 406 6
imp 407 6
imp 401 408
imp 409 6
imp 379 259
imp 410 411
imp 360 412
imp 345 413
imp 269 414
all 415
all 416
all 417
all 418
all 419
all 420
all 421
all 422
all 423
all 424
= 91 21
imp 426 6
all 427
imp 428 6
= 43 129
imp 430 6
all 431
imp 432 6
* 42 44
s 434
= 50 435
imp 436 6
all 437
imp 438 6
* 2 435
+ 440 10
= 285 441
imp 442 6
all 443
imp 444 6
imp 445 6
imp 439 446
imp 447 6
v n18
* 1 449
s 450
= 43 451
imp 452 6
all 453
imp 454 6
v n19
* 2 451
+ 457 32
= 456 458
imp 459 6
all 460
imp 461 6
imp 462 6
imp 455 463
imp 464 6
v n16
* 1 466
s 467
= 50 468
imp 469 6
all 470
imp 471 6
v n17
* 2 468
+ 474 10
= 473 475
imp 476 6
all 477
imp 478 6
imp 479 6
imp 472 480
imp 481 6
imp 482 330
imp 483 6
imp 484 6
imp 465 485
imp 486 6
imp 487 6
all 488
imp 489 6
imp 490 6
all 491
imp 492 6
imp 448 493
imp 433 494
all 495
all 496
* 42 92
s 498
= 50 499
imp 500 6
all 501
imp 502 6
* 2 499
+ 504 10
= 121 505
imp 506 6
all 507
imp 508 6
imp 509 6
imp 503 510
imp 511 6
= 43 468
imp 513 6
all 514
imp 515 6
+ 474 32
= 473 517
imp 518 6
all 519
imp 520 6
imp 521 6
imp 516 522
imp 523 6
= 50 451
imp 525 6
all 526
imp 527 6
+ 457 10
= 456 529
imp 530 6
all 531
imp 532 6
imp 533 6
imp 528 534
imp 535 6
imp 536 330
imp 537 6
imp 538 6
imp 524 539
imp 540 6
imp 541 6
all 542
imp 543 6
imp 544 6
all 545
imp 546 6
imp 512 547
imp 433 548
all 549
all 550
s 21
* 552 466
s 553
= 43 554
imp 555 6
all 556
imp 557 6
* 2 554
+ 559 32
= 473 560
imp 561 6
all 562
imp 563 6
imp 564 6
imp 558 565
imp 566 6
s 158
+ 568 2
= 569 21
imp 570 6
all 571
imp 572 6
imp 573 227
+ 21 2
= 575 158
imp 576 6
all 577
imp 578 6
+ 92 4
= 580 121
= 43 466
imp 582 6
all 583
imp 584 6
imp 585 85
all 586
all 587
s 292
* 589 10
s 590
= 91 591
imp 592 6
all 593
imp 594 6
* 2 591
+ 596 89
= 32 597
imp 598 6
all 599
imp 600 6
imp 601 6
imp 595 602
imp 603 6
imp 604 6
imp 588 605
imp 606 6
imp 607 6
imp 41 608
imp 609 6
imp 610 6
all 611
imp 612 6
imp 613 6
all 614
imp 615 6
v n15
= 43 617
imp 618 6
all 619
imp 620 6
imp 621 85
all 622
all 623
s 285
* 625 10
s 626
= 3 627
imp 628 6
all 629
imp 630 6
* 2 627
+ 632 0
= 32 633
imp 634 6
all 635
imp 636 6
imp 637 6
imp 631 638
imp 639 6
imp 640 6
imp 624 641
imp 642 6
imp 643 6
imp 41 644
imp 645 6
imp 646 6
all 647
imp 648 6
imp 649 6
all 650
imp 651 6
imp 652 234
imp 653 6
imp 654 6
imp 616 655
imp 656 6
imp 657 6
imp 581 658
imp 659 6
imp 660 6
all 661
imp 662 6
imp 663 6
all 664
imp 665 6
imp 666 6
all 667
imp 668 6
imp 669 6
all 670
imp 671 6
imp 579 672
imp 673 6
imp 574 674
imp 675 6
= 89 196
imp 677 6
imp 676 678
imp 679 6
imp 680 6
imp 567 681
imp 682 6
imp 683 6
all 684
imp 685 6
imp 686 6
all 687
imp 688 6
* 552 292
s 690
= 43 691
imp 692 6
all 693
imp 694 6
* 2 691
+ 696 32
= 617 697
imp 698 6
all 699
imp 700 6
imp 701 6
imp 695 702
imp 703 6
= 0 196
imp 705 6
imp 676 706
imp 707 6
imp 708 6
imp 704 709
imp 710 6
imp 711 6
all 712
imp 713 6
imp 714 6
all 715
imp 716 6
* 552 44
s 718
= 43 719
imp 720 6
all 721
imp 722 6
* 2 719
+ 724 32
= 285 725
imp 726 6
all 727
imp 728 6
imp 729 6
imp 723 730
imp 731 6
= 4 196
imp 733 6
imp 676 734
imp 735 6
imp 736 6
imp 732 737
imp 738 6
imp 739 6
all 740
imp 741 6
imp 742 6
all 743
imp 744 6
* 552 92
s 746
= 43 747
imp 748 6
all 749
imp 750 6
* 2 747
+ 752 32
= 121 753
imp 754 6
all 755
imp 756 6
imp 757 6
imp 751 758
imp 759 6
= 32 196
imp 761 6
imp 676 762
imp 763 6
imp 764 6
imp 760 765
imp 766 6
imp 767 6
all 768
imp 769 6
imp 770 6
all 771
imp 772 6
= 89 317
imp 774 6
all 775
imp 776 6
imp 777 6
= 50 691
imp 779 6
all 780
imp 781 6
+ 696 10
= 617 783
imp 784 6
all 785
imp 786 6
imp 787 6
imp 782 788
imp 789 6
imp 790 259
imp 567 791
all 792
all 793
imp 778 794
+ 32 10
+ 796 11
= 14 797
imp 795 798
imp 773 799
imp 745 800
imp 717 801
imp 689 802
imp 551 803
imp 497 804
imp 429 805
all 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
all 814
all 815
all 816
all 817
all 818
all 819
all 820
imp 425 821
imp 395 822
imp 265 823"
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
* 0 1
= 31 0
all 32
* 6 1
* 5 1
+ 35 1
= 34 36
all 37
all 38
* 1 5
= 35 40
all 41
all 42
v n4
s 44
+ 45 1
v n3
= 46 47
bot
imp 48 49
all 50
imp 51 49
= 5 0
imp 52 53
+ 47 1
= 55 44
imp 56 49
all 57
imp 58 49
v n6
+ 60 47
v n7
= 61 62
s 0
s 64
+ 65 1
* 64 5
s 67
= 66 68
imp 69 49
all 70
imp 71 49
* 1 68
+ 73 64
= 17 74
imp 75 49
all 76
imp 77 49
imp 78 49
imp 72 79
imp 80 49
s 17
+ 82 1
v n12
= 83 84
imp 85 49
all 86
imp 87 49
* 82 47
s 89
= 7 90
imp 91 49
all 92
imp 93 49
* 1 90
+ 95 5
= 44 96
imp 97 49
all 98
imp 99 49
imp 100 49
imp 94 101
imp 102 49
* 82 5
s 104
+ 105 1
s 82
* 107 47
s 108
= 106 109
imp 110 49
all 111
imp 112 49
* 1 109
+ 114 104
= 44 115
imp 116 49
all 117
imp 118 49
imp 119 49
imp 113 120
imp 121 49
imp 103 122
imp 88 123
all 124
all 125
v n5
s 127
+ 128 1
v n10
s 130
* 131 5
s 132
= 129 133
imp 134 49
all 135
imp 136 49
* 1 133
+ 138 127
= 17 139
imp 140 49
all 141
imp 142 49
imp 143 49
imp 137 144
imp 145 49
imp 146 49
imp 126 147
imp 148 49
imp 149 49
imp 81 150
imp 151 49
imp 152 49
all 153
imp 154 49
imp 155 49
all 156
imp 157 49
v n11
= 83 159
imp 160 49
all 161
imp 162 49
imp 163 123
all 164
all 165
v n9
s 167
* 168 5
s 169
= 46 170
imp 171 49
all 172
imp 173 49
* 1 170
+ 175 44
= 17 176
imp 177 49
all 178
imp 179 49
imp 180 49
imp 174 181
imp 182 49
imp 183 49
imp 166 184
imp 185 49
imp 186 49
imp 81 187
imp 188 49
imp 189 49
all 190
imp 191 49
imp 192 49
all 193
imp 194 49
v n8
= 83 196
imp 197 49
all 198
imp 199 49
imp 200 123
all 201
all 202
s 47
+ 204 1
s 60
* 206 5
s 207
= 205 208
imp 209 49
all 210
imp 211 49
* 1 208
+ 213 47
= 17 214
imp 215 49
all 216
imp 217 49
imp 218 49
imp 212 219
imp 220 49
imp 221 49
imp 203 222
imp 223 49
imp 224 49
imp 81 225
imp 226 49
imp 227 49
all 228
imp 229 49
imp 230 49
all 231
imp 232 49
* 35 127
= 234 17
imp 235 49
imp 233 236
imp 237 49
imp 238 49
imp 195 239
imp 240 49
imp 241 49
imp 158 242
imp 243 49
imp 244 49
imp 63 245
imp 246 49
imp 247 49
all 248
imp 249 49
imp 250 49
all 251
imp 252 49
imp 253 49
all 254
imp 255 49
imp 256 49
all 257
imp 258 49
imp 59 259
imp 260 49
imp 54 261
imp 262 49
= 1 0
imp 52 264
* 35 44
= 266 17
imp 267 49
imp 233 268
imp 269 49
imp 270 49
imp 195 271
imp 272 49
imp 273 49
imp 158 274
imp 275 49
imp 276 49
imp 63 277
imp 278 49
imp 279 49
all 280
imp 281 49
imp 282 49
all 283
imp 284 49
imp 285 49
all 286
imp 287 49
imp 288 49
all 289
imp 290 49
imp 59 291
imp 292 49
imp 265 293
imp 294 49
= 5 1
imp 295 296
imp 263 297
all 298
all 299
all 300
all 301
imp 302 302
= 205 60
imp 304 49
all 305
imp 306 49
* 82 60
s 308
= 7 309
imp 310 49
all 311
imp 312 49
* 1 309
+ 314 5
= 62 315
imp 316 49
all 317
imp 318 49
imp 319 49
imp 313 320
imp 321 49
v n13
* 45 323
s 324
= 83 325
imp 326 49
all 327
imp 328 49
v n14
* 1 325
+ 331 17
= 330 332
imp 333 49
all 334
imp 335 49
imp 336 49
imp 329 337
imp 338 49
* 45 159
s 340
= 7 341
imp 342 49
all 343
imp 344 49
* 1 341
+ 346 5
= 84 347
imp 348 49
all 349
imp 350 49
imp 351 49
imp 345 352
imp 353 49
+ 1 1
= 44 355
imp 356 49
all 357
imp 358 49
= 17 5
imp 359 360
imp 359 49
= 17 1
imp 362 363
imp 364 49
imp 361 365
imp 366 49
imp 367 49
imp 354 368
imp 369 49
imp 370 49
imp 339 371
imp 372 49
imp 373 49
all 374
imp 375 49
imp 376 49
all 377
imp 378 49
imp 322 379
imp 200 380
all 381
all 382
* 204 44
s 384
= 83 385
imp 386 49
all 387
imp 388 49
* 1 385
+ 390 17
= 127 391
imp 392 49
all 393
imp 394 49
imp 395 49
imp 389 396
imp 397 49
* 204 62
s 399
= 7 400
imp 401 49
all 402
imp 403 49
* 1 400
+ 405 5
= 196 406
imp 407 49
all 408
imp 409 49
imp 410 49
imp 404 411
imp 412 49
= 47 355
imp 414 49
all 415
imp 416 49
imp 417 49
imp 418 296
imp 413 419
imp 398 420
imp 383 421
imp 307 422
all 423
all 424
all 425
all 426
all 427
all 428
all 429
all 430
all 431
all 432
imp 433 433
* 204 167
s 435
= 7 436
imp 437 49
all 438
imp 439 49
* 1 436
+ 441 5
= 130 442
imp 443 49
all 444
imp 445 49
imp 446 49
imp 440 447
imp 448 49
imp 417 296
imp 449 450
imp 398 451
imp 383 452
imp 307 453
all 454
all 455
all 456
all 457
all 458
all 459
all 460
all 461
all 462
all 463
imp 464 464
s 62
v n16
* 466 467
s 468
= 83 469
imp 470 49
all 471
imp 472 49
v n17
* 1 469
+ 475 17
= 474 476
imp 477 49
all 478
imp 479 49
imp 480 49
imp 473 481
imp 482 49
s 196
+ 484 1
= 485 62
imp 486 49
all 487
imp 488 49
imp 489 264
+ 62 1
= 491 196
imp 492 49
all 493
imp 494 49
+ 130 47
= 496 159
= 83 467
imp 498 49
all 499
imp 500 49
imp 501 123
all 502
all 503
s 330
* 505 5
s 506
= 129 507
imp 508 49
all 509
imp 510 49
* 1 507
+ 512 127
= 17 513
imp 514 49
all 515
imp 516 49
imp 517 49
imp 511 518
imp 519 49
imp 520 49
imp 504 521
imp 522 49
imp 523 49
imp 81 524
imp 525 49
imp 526 49
all 527
imp 528 49
imp 529 49
all 530
imp 531 49
v n15
= 83 533
imp 534 49
all 535
imp 536 49
imp 537 123
all 538
all 539
s 323
* 541 5
s 542
= 46 543
imp 544 49
all 545
imp 546 49
* 1 543
+ 548 44
= 17 549
imp 550 49
all 551
imp 552 49
imp 553 49
imp 547 554
imp 555 49
imp 556 49
imp 540 557
imp 558 49
imp 559 49
imp 81 560
imp 561 49
imp 562 49
all 563
imp 564 49
imp 565 49
all 566
imp 567 49
imp 568 271
imp 569 49
imp 570 49
imp 532 571
imp 572 49
imp 573 49
imp 497 574
imp 575 49
imp 576 49
all 577
imp 578 49
imp 579 49
all 580
imp 581 49
imp 582 49
all 583
imp 584 49
imp 585 49
all 586
imp 587 49
imp 495 588
imp 589 49
imp 490 590
imp 591 49
= 127 35
imp 593 49
imp 592 594
imp 595 49
imp 596 49
imp 483 597
imp 598 49
imp 599 49
all 600
imp 601 49
imp 602 49
all 603
hyp
+ 44 5
+ 47 17
+ 607 0
= 606 608
+ 127 17
+ 44 47
+ 611 0
= 610 612
* 168 467
s 614
= 83 615
imp 616 49
all 617
imp 618 49
* 1 615
+ 620 17
= 474 621
imp 622 49
all 623
imp 624 49
imp 625 49
imp 619 626
imp 627 49
+ 131 1
= 629 167
imp 630 49
all 631
imp 632 49
imp 633 264
+ 167 1
= 635 130
imp 636 49
all 637
imp 638 49
+ 84 47
= 640 323
v n18
= 83 642
imp 643 49
all 644
imp 645 49
imp 646 123
all 647
all 648
s 467
* 650 5
s 651
= 129 652
imp 653 49
all 654
imp 655 49
* 1 652
+ 657 127
= 17 658
imp 659 49
all 660
imp 661 49
imp 662 49
imp 656 663
imp 664 49
imp 665 49
imp 649 666
imp 667 49
imp 668 49
imp 81 669
imp 670 49
imp 671 49
all 672
imp 673 49
imp 674 49
all 675
imp 676 49
= 83 474
imp 678 49
all 679
imp 680 49
imp 681 123
all 682
all 683
s 533
* 685 5
s 686
= 46 687
imp 688 49
all 689
imp 690 49
* 1 687
+ 692 44
= 17 693
imp 694 49
all 695
imp 696 49
imp 697 49
imp 691 698
imp 699 49
imp 700 49
imp 684 701
imp 702 49
imp 703 49
imp 81 704
imp 705 49
imp 706 49
all 707
imp 708 49
imp 709 49
all 710
imp 711 49
imp 712 271
imp 713 49
imp 714 49
imp 677 715
imp 716 49
imp 717 49
imp 641 718
imp 719 49
imp 720 49
all 721
imp 722 49
imp 723 49
all 724
imp 725 49
imp 726 49
all 727
imp 728 49
imp 729 49
all 730
imp 731 49
imp 639 732
imp 733 49
imp 634 734
imp 735 49
= 60 35
imp 737 49
imp 736 738
imp 739 49
imp 740 49
imp 628 741
imp 742 49
imp 743 49
all 744
imp 745 49
imp 746 49
all 747
+ 127 44
+ 749 0
= 61 750
+ 62 44
+ 60 127
+ 753 0
= 752 754
s 159
* 756 467
s 757
= 83 758
imp 759 49
all 760
imp 761 49
* 1 758
+ 763 17
= 474 764
imp 765 49
all 766
imp 767 49
imp 768 49
imp 762 769
imp 770 49
s 84
+ 772 1
= 773 159
imp 774 49
all 775
imp 776 49
imp 777 264
+ 159 1
= 779 84
imp 780 49
all 781
imp 782 49
+ 330 47
= 784 533
v n20
= 83 786
imp 787 49
all 788
imp 789 49
imp 790 123
all 791
all 792
s 642
* 794 5
s 795
= 129 796
imp 797 49
all 798
imp 799 49
* 1 796
+ 801 127
= 17 802
imp 803 49
all 804
imp 805 49
imp 806 49
imp 800 807
imp 808 49
imp 809 49
imp 793 810
imp 811 49
imp 812 49
imp 81 813
imp 814 49
imp 815 49
all 816
imp 817 49
imp 818 49
all 819
imp 820 49
v n19
= 83 822
imp 823 49
all 824
imp 825 49
imp 826 123
all 827
all 828
s 474
* 830 5
s 831
= 46 832
imp 833 49
all 834
imp 835 49
* 1 832
+ 837 44
= 17 838
imp 839 49
all 840
imp 841 49
imp 842 49
imp 836 843
imp 844 49
imp 845 49
imp 829 846
imp 847 49
imp 848 49
imp 81 849
imp 850 49
imp 851 49
all 852
imp 853 49
imp 854 49
all 855
imp 856 49
imp 857 271
imp 858 49
imp 859 49
imp 821 860
imp 861 49
imp 862 49
imp 785 863
imp 864 49
imp 865 49
all 866
imp 867 49
imp 868 49
all 869
imp 870 49
imp 871 49
all 872
imp 873 49
imp 874 49
all 875
imp 876 49
imp 783 877
imp 878 49
imp 778 879
imp 880 49
= 62 35
imp 882 49
imp 881 883
imp 884 49
imp 885 49
imp 771 886
imp 887 49
imp 888 49
all 889
imp 890 49
imp 891 49
all 892
+ 196 127
+ 62 60
+ 895 0
= 894 896
+ 167 60
+ 196 62
+ 899 0
= 898 900
* 541 467
s 902
= 83 903
imp 904 49
all 905
imp 906 49
* 1 903
+ 908 17
= 474 909
imp 910 49
all 911
imp 912 49
imp 913 49
imp 907 914
imp 915 49
+ 505 1
= 917 323
imp 918 49
all 919
imp 920 49
imp 921 264
+ 323 1
= 923 330
imp 924 49
all 925
imp 926 49
+ 467 47
= 928 474
v n22
= 83 930
imp 931 49
all 932
imp 933 49
imp 934 123
all 935
all 936
s 786
* 938 5
s 939
= 129 940
imp 941 49
all 942
imp 943 49
* 1 940
+ 945 127
= 17 946
imp 947 49
all 948
imp 949 49
imp 950 49
imp 944 951
imp 952 49
imp 953 49
imp 937 954
imp 955 49
imp 956 49
imp 81 957
imp 958 49
imp 959 49
all 960
imp 961 49
imp 962 49
all 963
imp 964 49
v n21
= 83 966
imp 967 49
all 968
imp 969 49
imp 970 123
all 971
all 972
s 822
* 974 5
s 975
= 46 976
imp 977 49
all 978
imp 979 49
* 1 976
+ 981 44
= 17 982
imp 983 49
all 984
imp 985 49
imp 986 49
imp 980 987
imp 988 49
imp 989 49
imp 973 990
imp 991 49
imp 992 49
imp 81 993
imp 994 49
imp 995 49
all 996
imp 997 49
imp 998 49
all 999
imp 1000 49
imp 1001 271
imp 1002 49
imp 1003 49
imp 965 1004
imp 1005 49
imp 1006 49
imp 929 1007
imp 1008 49
imp 1009 49
all 1010
imp 1011 49
imp 1012 49
all 1013
imp 1014 49
imp 1015 49
all 1016
imp 1017 49
imp 1018 49
all 1019
imp 1020 49
imp 927 1021
imp 1022 49
imp 922 1023
imp 1024 49
= 196 35
imp 1026 49
imp 1025 1027
imp 1028 49
imp 1029 49
imp 916 1030
imp 1031 49
imp 1032 49
all 1033
imp 1034 49
imp 1035 49
all 1036
+ 130 62
+ 167 196
+ 1039 0
= 1038 1040
+ 159 196
+ 130 167
+ 1043 0
= 1042 1044
= 323 355
imp 1046 49
all 1047
imp 1048 49
imp 1049 49
= 62 127
+ 1 167
+ 159 130
+ 1053 0
= 1052 1054
* 62 60
= 1 84
refl 159
law 1058
subst 1057 159 1056 605 1059
* 196 62
+ 1061 167
+ 1 130
+ 1063 0
= 1062 1064
* 127 44
= 1 159
refl 130
law 1068
subst 1067 130 1066 605 1069
* 60 127
+ 1071 1
+ 1072 0
= 1062 1073
* 47 17
= 1 130
refl 167
law 1077
subst 1076 167 1075 605 1078
+ 1061 1
* 44 47
+ 1071 1081
+ 1082 0
= 1080 1083
= 1 167
refl 196
law 1086
subst 1085 196 35 605 1087
* 17 5
+ 1061 1089
* 60 1
+ 1091 1081
+ 1092 0
= 1090 1093
= 1 127
= 60 0
imp 921 1096
* 35 130
= 1098 17
imp 1099 49
imp 233 1100
imp 1101 49
imp 1102 49
imp 1001 1103
imp 1104 49
imp 1105 49
imp 965 1106
imp 1107 49
imp 1108 49
imp 929 1109
imp 1110 49
imp 1111 49
all 1112
imp 1113 49
imp 1114 49
all 1115
imp 1116 49
imp 1117 49
all 1118
imp 1119 49
imp 1120 49
all 1121
imp 1122 49
imp 927 1123
imp 1124 49
imp 1097 1125
imp 1126 49
= 44 0
imp 921 1128
* 35 196
= 1130 17
imp 1131 49
imp 233 1132
imp 1133 49
imp 1134 49
imp 1001 1135
imp 1136 49
imp 1137 49
imp 965 1138
imp 1139 49
imp 1140 49
imp 929 1141
imp 1142 49
imp 1143 49
all 1144
imp 1145 49
imp 1146 49
all 1147
imp 1148 49
imp 1149 49
all 1150
imp 1151 49
imp 1152 49
all 1153
imp 1154 49
imp 927 1155
imp 1156 49
imp 1129 1157
imp 1158 49
+ 685 1
= 1160 330
imp 1161 49
all 1162
imp 1163 49
= 127 0
imp 1164 1165
+ 330 1
= 1167 533
imp 1168 49
all 1169
imp 1170 49
+ 474 47
= 1172 642
v n23
= 83 1174
imp 1175 49
all 1176
imp 1177 49
imp 1178 123
all 1179
all 1180
s 966
* 1182 5
s 1183
= 129 1184
imp 1185 49
all 1186
imp 1187 49
* 1 1184
+ 1189 127
= 17 1190
imp 1191 49
all 1192
imp 1193 49
imp 1194 49
imp 1188 1195
imp 1196 49
imp 1197 49
imp 1181 1198
imp 1199 49
imp 1200 49
imp 81 1201
imp 1202 49
imp 1203 49
all 1204
imp 1205 49
imp 1206 49
all 1207
imp 1208 49
= 46 940
imp 1210 49
all 1211
imp 1212 49
+ 945 44
= 17 1214
imp 1215 49
all 1216
imp 1217 49
imp 1218 49
imp 1213 1219
imp 1220 49
imp 1221 49
imp 937 1222
imp 1223 49
imp 1224 49
imp 81 1225
imp 1226 49
imp 1227 49
all 1228
imp 1229 49
imp 1230 49
all 1231
imp 1232 49
* 35 167
= 1234 17
imp 1235 49
imp 233 1236
imp 1237 49
imp 1238 49
imp 1233 1239
imp 1240 49
imp 1241 49
imp 1209 1242
imp 1243 49
imp 1244 49
imp 1173 1245
imp 1246 49
imp 1247 49
all 1248
imp 1249 49
imp 1250 49
all 1251
imp 1252 49
imp 1253 49
all 1254
imp 1255 49
imp 1256 49
all 1257
imp 1258 49
imp 1171 1259
imp 1260 49
imp 1166 1261
imp 1262 49
imp 1164 264
imp 1233 271
imp 1265 49
imp 1266 49
imp 1209 1267
imp 1268 49
imp 1269 49
imp 1173 1270
imp 1271 49
imp 1272 49
all 1273
imp 1274 49
imp 1275 49
all 1276
imp 1277 49
imp 1278 49
all 1279
imp 1280 49
imp 1281 49
all 1282
imp 1283 49
imp 1171 1284
imp 1285 49
imp 1264 1286
imp 1287 49
= 127 1
imp 1288 1289
imp 1263 1290
+ 650 1
= 1292 533
imp 1293 49
all 1294
imp 1295 49
imp 1296 53
+ 533 1
= 1298 467
imp 1299 49
all 1300
imp 1301 49
+ 642 47
= 1303 822
v n24
= 83 1305
imp 1306 49
all 1307
imp 1308 49
imp 1309 123
all 1310
all 1311
s 930
* 1313 5
s 1314
= 129 1315
imp 1316 49
all 1317
imp 1318 49
* 1 1315
+ 1320 127
= 17 1321
imp 1322 49
all 1323
imp 1324 49
imp 1325 49
imp 1319 1326
imp 1327 49
imp 1328 49
imp 1312 1329
imp 1330 49
imp 1331 49
imp 81 1332
imp 1333 49
imp 1334 49
all 1335
imp 1336 49
imp 1337 49
all 1338
imp 1339 49
= 46 1184
imp 1341 49
all 1342
imp 1343 49
+ 1189 44
= 17 1345
imp 1346 49
all 1347
imp 1348 49
imp 1349 49
imp 1344 1350
imp 1351 49
imp 1352 49
imp 1181 1353
imp 1354 49
imp 1355 49
imp 81 1356
imp 1357 49
imp 1358 49
all 1359
imp 1360 49
imp 1361 49
all 1362
imp 1363 49
imp 1364 239
imp 1365 49
imp 1366 49
imp 1340 1367
imp 1368 49
imp 1369 49
imp 1304 1370
imp 1371 49
imp 1372 49
all 1373
imp 1374 49
imp 1375 49
all 1376
imp 1377 49
imp 1378 49
all 1379
imp 1380 49
imp 1381 49
all 1382
imp 1383 49
imp 1302 1384
imp 1385 49
imp 1297 1386
imp 1387 49
imp 1296 264
imp 1364 271
imp 1390 49
imp 1391 49
imp 1340 1392
imp 1393 49
imp 1394 49
imp 1304 1395
imp 1396 49
imp 1397 49
all 1398
imp 1399 49
imp 1400 49
all 1401
imp 1402 49
imp 1403 49
all 1404
imp 1405 49
imp 1406 49
all 1407
imp 1408 49
imp 1302 1409
imp 1410 49
imp 1389 1411
imp 1412 49
imp 1413 296
imp 1388 1414
all 1415
+ 830 1
= 1417 47
imp 1418 49
all 1419
imp 1420 49
imp 1421 53
= 55 474
imp 1423 49
all 1424
imp 1425 49
= 61 786
v n25
= 83 1428
imp 1429 49
all 1430
imp 1431 49
imp 1432 123
all 1433
all 1434
s 1174
* 1436 5
s 1437
= 129 1438
imp 1439 49
all 1440
imp 1441 49
* 1 1438
+ 1443 127
= 17 1444
imp 1445 49
all 1446
imp 1447 49
imp 1448 49
imp 1442 1449
imp 1450 49
imp 1451 49
imp 1435 1452
imp 1453 49
imp 1454 49
imp 81 1455
imp 1456 49
imp 1457 49
all 1458
imp 1459 49
imp 1460 49
all 1461
imp 1462 49
imp 1463 242
imp 1464 49
imp 1465 49
imp 1427 1466
imp 1467 49
imp 1468 49
all 1469
imp 1470 49
imp 1471 49
all 1472
imp 1473 49
imp 1474 49
all 1475
imp 1476 49
imp 1477 49
all 1478
imp 1479 49
imp 1426 1480
imp 1481 49
imp 1422 1482
imp 1483 49
imp 1421 264
imp 1463 274
imp 1486 49
imp 1487 49
imp 1427 1488
imp 1489 49
imp 1490 49
all 1491
imp 1492 49
imp 1493 49
all 1494
imp 1495 49
imp 1496 49
all 1497
imp 1498 49
imp 1499 49
all 1500
imp 1501 49
imp 1426 1502
imp 1503 49
imp 1485 1504
imp 1505 49
imp 1506 296
imp 1484 1507
all 1508
all 1509
mp 302 605 605
spec 301 323 1511
spec 1510 84 1512
spec 1416 44 1513
spec 1291 60 1514
mp 1159 1515 605
mp 1127 1516 605
refl 44
law 1518
subst 1095 44 60 1517 1519
* 60 62
* 44 1
+ 1521 1522
+ 1523 0
= 1090 1524
= 1 47
= 17 0
imp 921 1527
* 35 60
= 1529 17
imp 1530 49
imp 233 1531
imp 1532 49
imp 1533 49
imp 1001 1534
imp 1535 49
imp 1536 49
imp 965 1537
imp 1538 49
imp 1539 49
imp 929 1540
imp 1541 49
imp 1542 49
all 1543
imp 1544 49
imp 1545 49
all 1546
imp 1547 49
imp 1548 49
all 1549
imp 1550 49
imp 1551 49
all 1552
imp 1553 49
imp 927 1554
imp 1555 49
imp 1528 1556
imp 1557 49
= 47 0
imp 1164 1559
* 35 62
= 1561 17
imp 1562 49
imp 233 1563
imp 1564 49
imp 1565 49
imp 1233 1566
imp 1567 49
imp 1568 49
imp 1209 1569
imp 1570 49
imp 1571 49
imp 1173 1572
imp 1573 49
imp 1574 49
all 1575
imp 1576 49
imp 1577 49
all 1578
imp 1579 49
imp 1580 49
all 1581
imp 1582 49
imp 1583 49
all 1584
imp 1585 49
imp 1171 1586
imp 1587 49
imp 1560 1588
imp 1589 49
= 47 1
imp 1288 1591
imp 1590 1592
spec 1416 17 1513
spec 1593 60 1594
mp 1558 1595 605
mp 1127 1596 605
refl 17
law 1598
subst 1526 17 60 1597 1599
* 17 1
+ 1061 1601
* 44 62
+ 1521 1603
+ 1604 0
= 1602 1605
= 1 5
imp 1164 53
imp 1233 239
imp 1609 49
imp 1610 49
imp 1209 1611
imp 1612 49
imp 1613 49
imp 1173 1614
imp 1615 49
imp 1616 49
all 1617
imp 1618 49
imp 1619 49
all 1620
imp 1621 49
imp 1622 49
all 1623
imp 1624 49
imp 1625 49
all 1626
imp 1627 49
imp 1171 1628
imp 1629 49
imp 1608 1630
imp 1631 49
imp 1288 296
imp 1632 1633
spec 1416 1 1513
spec 1634 60 1635
mp 1025 1636 605
mp 1127 1637 605
refl 1
law 1639
subst 1607 1 60 1638 1640
* 17 62
+ 1061 1642
* 1 62
+ 1521 1644
+ 1645 0
= 1643 1646
= 1 44
+ 206 1
* 541 786
s 1650
= 1649 1651
imp 1652 49
all 1653
imp 1654 49
* 1 1651
+ 1656 60
= 966 1657
imp 1658 49
all 1659
imp 1660 49
imp 1661 49
imp 1655 1662
imp 1663 49
* 541 642
s 1665
= 46 1666
imp 1667 49
all 1668
imp 1669 49
* 1 1666
+ 1671 44
= 822 1672
imp 1673 49
all 1674
imp 1675 49
imp 1676 49
imp 1670 1677
imp 1678 49
* 82 786
s 1680
= 7 1681
imp 1682 49
all 1683
imp 1684 49
* 1 1681
+ 1686 5
= 966 1687
imp 1688 49
all 1689
imp 1690 49
imp 1691 49
imp 1685 1692
imp 1693 49
v n26
* 45 1695
s 1696
= 83 1697
imp 1698 49
all 1699
imp 1700 49
v n27
* 1 1697
+ 1703 17
= 1702 1704
imp 1705 49
all 1706
imp 1707 49
imp 1708 49
imp 1701 1709
imp 1710 49
* 45 1305
s 1712
= 7 1713
imp 1714 49
all 1715
imp 1716 49
* 1 1713
+ 1718 5
= 1428 1719
imp 1720 49
all 1721
imp 1722 49
imp 1723 49
imp 1717 1724
imp 1725 49
imp 1726 368
imp 1727 49
imp 1728 49
imp 1711 1729
imp 1730 49
imp 1731 49
all 1732
imp 1733 49
imp 1734 49
all 1735
imp 1736 49
imp 1694 1737
imp 681 1738
all 1739
all 1740
+ 541 1
= 1742 533
imp 1743 49
all 1744
imp 1745 49
= 917 467
imp 1747 49
all 1748
imp 1749 49
* 82 966
s 1751
= 7 1752
imp 1753 49
all 1754
imp 1755 49
* 1 1752
+ 1757 5
= 930 1758
imp 1759 49
all 1760
imp 1761 49
imp 1762 49
imp 1756 1763
imp 1764 49
* 45 1702
s 1766
= 83 1767
imp 1768 49
all 1769
imp 1770 49
v n28
* 1 1767
+ 1773 17
= 1772 1774
imp 1775 49
all 1776
imp 1777 49
imp 1778 49
imp 1771 1779
imp 1780 49
* 45 1428
s 1782
= 7 1783
imp 1784 49
all 1785
imp 1786 49
* 1 1783
+ 1788 5
= 1695 1789
imp 1790 49
all 1791
imp 1792 49
imp 1793 49
imp 1787 1794
imp 1795 49
imp 1796 368
imp 1797 49
imp 1798 49
imp 1781 1799
imp 1800 49
imp 1801 49
all 1802
imp 1803 49
imp 1804 49
all 1805
imp 1806 49
imp 1765 1807
imp 646 1808
all 1809
all 1810
* 505 822
s 1812
= 129 1813
imp 1814 49
all 1815
imp 1816 49
* 1 1813
+ 1818 127
= 786 1819
imp 1820 49
all 1821
imp 1822 49
imp 1823 49
imp 1817 1824
imp 1825 49
* 505 966
s 1827
= 7 1828
imp 1829 49
all 1830
imp 1831 49
* 1 1828
+ 1833 5
= 930 1834
imp 1835 49
all 1836
imp 1837 49
imp 1838 49
imp 1832 1839
imp 1840 49
= 330 355
imp 1842 49
all 1843
imp 1844 49
imp 1845 49
= 44 1
imp 1846 1847
imp 1841 1848
imp 1826 1849
imp 1811 1850
imp 1750 1851
= 1160 474
imp 1853 49
all 1854
imp 1855 49
* 82 930
s 1857
= 7 1858
imp 1859 49
all 1860
imp 1861 49
* 1 1858
+ 1863 5
= 1174 1864
imp 1865 49
all 1866
imp 1867 49
imp 1868 49
imp 1862 1869
imp 1870 49
* 45 1772
s 1872
= 83 1873
imp 1874 49
all 1875
imp 1876 49
v n29
* 1 1873
+ 1879 17
= 1878 1880
imp 1881 49
all 1882
imp 1883 49
imp 1884 49
imp 1877 1885
imp 1886 49
= 7 1697
imp 1888 49
all 1889
imp 1890 49
+ 1703 5
= 1702 1892
imp 1893 49
all 1894
imp 1895 49
imp 1896 49
imp 1891 1897
imp 1898 49
imp 1899 368
imp 1900 49
imp 1901 49
imp 1887 1902
imp 1903 49
imp 1904 49
all 1905
imp 1906 49
imp 1907 49
all 1908
imp 1909 49
imp 1871 1910
imp 826 1911
all 1912
all 1913
* 685 786
s 1915
= 83 1916
imp 1917 49
all 1918
imp 1919 49
* 1 1916
+ 1921 17
= 966 1922
imp 1923 49
all 1924
imp 1925 49
imp 1926 49
imp 1920 1927
imp 1928 49
* 685 930
s 1930
= 7 1931
imp 1932 49
all 1933
imp 1934 49
* 1 1931
+ 1936 5
= 1174 1937
imp 1938 49
all 1939
imp 1940 49
imp 1941 49
imp 1935 1942
imp 1943 49
= 533 355
imp 1945 49
all 1946
imp 1947 49
imp 1948 49
imp 1949 296
imp 1944 1950
imp 1929 1951
imp 1914 1952
imp 1856 1953
all 1954
= 205 642
imp 1956 49
all 1957
imp 1958 49
* 82 1174
s 1960
= 7 1961
imp 1962 49
all 1963
imp 1964 49
* 1 1961
+ 1966 5
= 1305 1967
imp 1968 49
all 1969
imp 1970 49
imp 1971 49
imp 1965 1972
imp 1973 49
* 45 1878
s 1975
= 83 1976
imp 1977 49
all 1978
imp 1979 49
v n30
* 1 1976
+ 1982 17
= 1981 1983
imp 1984 49
all 1985
imp 1986 49
imp 1987 49
imp 1980 1988
imp 1989 49
= 7 1767
imp 1991 49
all 1992
imp 1993 49
+ 1773 5
= 1772 1995
imp 1996 49
all 1997
imp 1998 49
imp 1999 49
imp 1994 2000
imp 2001 49
imp 2002 368
imp 2003 49
imp 2004 49
imp 1990 2005
imp 2006 49
imp 2007 49
all 2008
imp 2009 49
imp 2010 49
all 2011
imp 2012 49
imp 1974 2013
imp 790 2014
all 2015
all 2016
* 204 966
s 2018
= 83 2019
imp 2020 49
all 2021
imp 2022 49
* 1 2019
+ 2024 17
= 930 2025
imp 2026 49
all 2027
imp 2028 49
imp 2029 49
imp 2023 2030
imp 2031 49
* 204 1174
s 2033
= 7 2034
imp 2035 49
all 2036
imp 2037 49
* 1 2034
+ 2039 5
= 1305 2040
imp 2041 49
all 2042
imp 2043 49
imp 2044 49
imp 2038 2045
imp 2046 49
imp 2047 419
imp 2032 2048
imp 2017 2049
imp 1959 2050
all 2051
all 2052
= 205 822
imp 2054 49
all 2055
imp 2056 49
= 1428 315
imp 2058 49
all 2059
imp 2060 49
imp 2061 49
imp 313 2062
imp 2063 49
* 45 1981
s 2065
= 83 2066
imp 2067 49
all 2068
imp 2069 49
v n31
* 1 2066
+ 2072 17
= 2071 2073
imp 2074 49
all 2075
imp 2076 49
imp 2077 49
imp 2070 2078
imp 2079 49
= 7 1873
imp 2081 49
all 2082
imp 2083 49
+ 1879 5
= 1878 2085
imp 2086 49
all 2087
imp 2088 49
imp 2089 49
imp 2084 2090
imp 2091 49
imp 2092 368
imp 2093 49
imp 2094 49
imp 2080 2095
imp 2096 49
imp 2097 49
all 2098
imp 2099 49
imp 2100 49
all 2101
imp 2102 49
imp 2064 2103
imp 970 2104
all 2105
all 2106
= 1174 391
imp 2108 49
all 2109
imp 2110 49
imp 2111 49
imp 389 2112
imp 2113 49
* 204 1305
s 2115
= 7 2116
imp 2117 49
all 2118
imp 2119 49
* 1 2116
+ 2121 5
= 1428 2122
imp 2123 49
all 2124
imp 2125 49
imp 2126 49
imp 2120 2127
imp 2128 49
imp 2129 419
imp 2114 2130
imp 2107 2131
imp 2057 2132
all 2133
all 2134
all 2135
= 205 786
imp 2137 49
all 2138
imp 2139 49
* 45 2071
s 2141
= 83 2142
imp 2143 49
all 2144
imp 2145 49
v n32
* 1 2142
+ 2148 17
= 2147 2149
imp 2150 49
all 2151
imp 2152 49
imp 2153 49
imp 2146 2154
imp 2155 49
= 7 1976
imp 2157 49
all 2158
imp 2159 49
+ 1982 5
= 1981 2161
imp 2162 49
all 2163
imp 2164 49
imp 2165 49
imp 2160 2166
imp 2167 49
imp 2168 368
imp 2169 49
imp 2170 49
imp 2156 2171
imp 2172 49
imp 2173 49
all 2174
imp 2175 49
imp 2176 49
all 2177
imp 2178 49
imp 322 2179
imp 934 2180
all 2181
all 2182
* 204 1428
s 2184
= 7 2185
imp 2186 49
all 2187
imp 2188 49
* 1 2185
+ 2190 5
= 1695 2191
imp 2192 49
all 2193
imp 2194 49
imp 2195 49
imp 2189 2196
imp 2197 49
imp 2198 419
imp 398 2199
imp 2183 2200
imp 2140 2201
all 2202
all 2203
all 2204
all 2205
* 45 2147
s 2207
= 83 2208
imp 2209 49
all 2210
imp 2211 49
v n33
* 1 2208
+ 2214 17
= 2213 2215
imp 2216 49
all 2217
imp 2218 49
imp 2219 49
imp 2212 2220
imp 2221 49
= 7 2066
imp 2223 49
all 2224
imp 2225 49
+ 2072 5
= 2071 2227
imp 2228 49
all 2229
imp 2230 49
imp 2231 49
imp 2226 2232
imp 2233 49
imp 2234 368
imp 2235 49
imp 2236 49
imp 2222 2237
imp 2238 49
imp 2239 49
all 2240
imp 2241 49
imp 2242 49
all 2243
imp 2244 49
imp 322 2245
imp 200 2246
all 2247
all 2248
* 204 1695
s 2250
= 7 2251
imp 2252 49
all 2253
imp 2254 49
* 1 2251
+ 2256 5
= 1702 2257
imp 2258 49
all 2259
imp 2260 49
imp 2261 49
imp 2255 2262
imp 2263 49
imp 2264 419
imp 398 2265
imp 2249 2266
imp 307 2267
all 2268
all 2269
all 2270
all 2271
all 2272
* 45 2213
s 2274
= 83 2275
imp 2276 49
all 2277
imp 2278 49
v n34
* 1 2275
+ 2281 17
= 2280 2282
imp 2283 49
all 2284
imp 2285 49
imp 2286 49
imp 2279 2287
imp 2288 49
= 2147 347
imp 2290 49
all 2291
imp 2292 49
imp 2293 49
imp 345 2294
imp 2295 49
imp 2296 368
imp 2297 49
imp 2298 49
imp 2289 2299
imp 2300 49
imp 2301 49
all 2302
imp 2303 49
imp 2304 49
all 2305
imp 2306 49
imp 322 2307
imp 200 2308
all 2309
all 2310
= 1772 406
imp 2312 49
all 2313
imp 2314 49
imp 2315 49
imp 404 2316
imp 2317 49
imp 2318 419
imp 398 2319
imp 2311 2320
imp 307 2321
all 2322
all 2323
all 2324
all 2325
all 2326
all 2327
* 45 2280
s 2329
= 83 2330
imp 2331 49
all 2332
imp 2333 49
v n35
* 1 2330
+ 2336 17
= 2335 2337
imp 2338 49
all 2339
imp 2340 49
imp 2341 49
imp 2334 2342
imp 2343 49
imp 2344 371
imp 2345 49
imp 2346 49
all 2347
imp 2348 49
imp 2349 49
all 2350
imp 2351 49
imp 322 2352
imp 200 2353
all 2354
all 2355
imp 2356 421
imp 307 2357
all 2358
all 2359
all 2360
all 2361
all 2362
all 2363
all 2364
v n36
= 2366 332
imp 2367 49
all 2368
imp 2369 49
imp 2370 49
imp 329 2371
imp 2372 49
imp 2373 371
imp 2374 49
imp 2375 49
all 2376
imp 2377 49
imp 2378 49
all 2379
imp 2380 49
imp 322 2381
imp 200 2382
all 2383
all 2384
imp 2385 421
imp 307 2386
all 2387
all 2388
all 2389
all 2390
all 2391
all 2392
all 2393
all 2394
mp 433 605 605
spec 432 930 2396
spec 2395 966 2397
spec 2365 786 2398
spec 2328 822 2399
spec 2273 330 2400
spec 2206 642 2401
spec 2136 474 2402
spec 2053 84 2403
spec 1955 47 2404
spec 1852 127 2405
mp 1746 2406 605
mp 1741 2407 605
mp 1679 2408 605
mp 1664 2409 605
mp 1050 2410 605
refl 47
law 2412
subst 1648 47 127 2411 2413
+ 1061 1644
+ 1521 1521
+ 2416 0
= 2415 2417
= 1 17
* 541 930
s 2420
= 485 2421
imp 2422 49
all 2423
imp 2424 49
* 1 2421
+ 2426 196
= 1174 2427
imp 2428 49
all 2429
imp 2430 49
imp 2431 49
imp 2425 2432
imp 2433 49
* 82 642
s 2435
= 7 2436
imp 2437 49
all 2438
imp 2439 49
* 1 2436
+ 2441 5
= 822 2442
imp 2443 49
all 2444
imp 2445 49
imp 2446 49
imp 2440 2447
imp 2448 49
= 83 1713
imp 2450 49
all 2451
imp 2452 49
+ 1718 17
= 1428 2454
imp 2455 49
all 2456
imp 2457 49
imp 2458 49
imp 2453 2459
imp 2460 49
imp 2461 1902
imp 2462 49
imp 2463 49
all 2464
imp 2465 49
imp 2466 49
all 2467
imp 2468 49
imp 2449 2469
imp 681 2470
all 2471
all 2472
* 82 822
s 2474
= 7 2475
imp 2476 49
all 2477
imp 2478 49
* 1 2475
+ 2480 5
= 786 2481
imp 2482 49
all 2483
imp 2484 49
imp 2485 49
imp 2479 2486
imp 2487 49
= 83 1783
imp 2489 49
all 2490
imp 2491 49
+ 1788 17
= 1695 2493
imp 2494 49
all 2495
imp 2496 49
imp 2497 49
imp 2492 2498
imp 2499 49
imp 2500 2005
imp 2501 49
imp 2502 49
all 2503
imp 2504 49
imp 2505 49
all 2506
imp 2507 49
imp 2488 2508
imp 646 2509
all 2510
all 2511
* 505 474
s 2513
= 205 2514
imp 2515 49
all 2516
imp 2517 49
* 1 2514
+ 2519 47
= 642 2520
imp 2521 49
all 2522
imp 2523 49
imp 2524 49
imp 2518 2525
imp 2526 49
* 505 1174
s 2528
= 7 2529
imp 2530 49
all 2531
imp 2532 49
* 1 2529
+ 2534 5
= 1305 2535
imp 2536 49
all 2537
imp 2538 49
imp 2539 49
imp 2533 2540
imp 2541 49
imp 1846 363
imp 2542 2543
imp 2527 2544
imp 2512 2545
imp 1750 2546
imp 1711 2095
imp 2548 49
imp 2549 49
all 2550
imp 2551 49
imp 2552 49
all 2553
imp 2554 49
imp 1694 2555
imp 826 2556
all 2557
all 2558
* 685 642
s 2560
= 83 2561
imp 2562 49
all 2563
imp 2564 49
* 1 2561
+ 2566 17
= 822 2567
imp 2568 49
all 2569
imp 2570 49
imp 2571 49
imp 2565 2572
imp 2573 49
* 685 1305
s 2575
= 7 2576
imp 2577 49
all 2578
imp 2579 49
* 1 2576
+ 2581 5
= 1428 2582
imp 2583 49
all 2584
imp 2585 49
imp 2586 49
imp 2580 2587
imp 2588 49
imp 2589 1950
imp 2574 2590
imp 2559 2591
imp 1856 2592
all 2593
imp 1781 2171
imp 2595 49
imp 2596 49
all 2597
imp 2598 49
imp 2599 49
all 2600
imp 2601 49
imp 1765 2602
imp 790 2603
all 2604
all 2605
* 204 822
s 2607
= 83 2608
imp 2609 49
all 2610
imp 2611 49
* 1 2608
+ 2613 17
= 786 2614
imp 2615 49
all 2616
imp 2617 49
imp 2618 49
imp 2612 2619
imp 2620 49
imp 2621 2199
imp 2606 2622
imp 1959 2623
all 2624
all 2625
= 1174 315
imp 2627 49
all 2628
imp 2629 49
imp 2630 49
imp 313 2631
imp 2632 49
imp 1887 2237
imp 2634 49
imp 2635 49
all 2636
imp 2637 49
imp 2638 49
all 2639
imp 2640 49
imp 2633 2641
imp 970 2642
all 2643
all 2644
= 966 391
imp 2646 49
all 2647
imp 2648 49
imp 2649 49
imp 389 2650
imp 2651 49
imp 2652 2265
imp 2645 2653
imp 2057 2654
all 2655
all 2656
all 2657
= 7 2142
imp 2659 49
all 2660
imp 2661 49
+ 2148 5
= 2147 2663
imp 2664 49
all 2665
imp 2666 49
imp 2667 49
imp 2662 2668
imp 2669 49
imp 2670 368
imp 2671 49
imp 2672 49
imp 1990 2673
imp 2674 49
imp 2675 49
all 2676
imp 2677 49
imp 2678 49
all 2679
imp 2680 49
imp 322 2681
imp 934 2682
all 2683
all 2684
* 204 1702
s 2686
= 7 2687
imp 2688 49
all 2689
imp 2690 49
* 1 2687
+ 2692 5
= 1772 2693
imp 2694 49
all 2695
imp 2696 49
imp 2697 49
imp 2691 2698
imp 2699 49
imp 2700 419
imp 398 2701
imp 2685 2702
imp 2140 2703
all 2704
all 2705
all 2706
all 2707
= 7 2208
imp 2709 49
all 2710
imp 2711 49
+ 2214 5
= 2213 2713
imp 2714 49
all 2715
imp 2716 49
imp 2717 49
imp 2712 2718
imp 2719 49
imp 2720 368
imp 2721 49
imp 2722 49
imp 2080 2723
imp 2724 49
imp 2725 49
all 2726
imp 2727 49
imp 2728 49
all 2729
imp 2730 49
imp 322 2731
imp 200 2732
all 2733
all 2734
* 204 1772
s 2736
= 7 2737
imp 2738 49
all 2739
imp 2740 49
* 1 2737
+ 2742 5
= 1878 2743
imp 2744 49
all 2745
imp 2746 49
imp 2747 49
imp 2741 2748
imp 2749 49
imp 2750 419
imp 398 2751
imp 2735 2752
imp 307 2753
all 2754
all 2755
all 2756
all 2757
all 2758
= 2280 347
imp 2760 49
all 2761
imp 2762 49
imp 2763 49
imp 345 2764
imp 2765 49
imp 2766 368
imp 2767 49
imp 2768 49
imp 2156 2769
imp 2770 49
imp 2771 49
all 2772
imp 2773 49
imp 2774 49
all 2775
imp 2776 49
imp 322 2777
imp 200 2778
all 2779
all 2780
= 1981 406
imp 2782 49
all 2783
imp 2784 49
imp 2785 49
imp 404 2786
imp 2787 49
imp 2788 419
imp 398 2789
imp 2781 2790
imp 307 2791
all 2792
all 2793
all 2794
all 2795
all 2796
all 2797
imp 2222 371
imp 2799 49
imp 2800 49
all 2801
imp 2802 49
imp 2803 49
all 2804
imp 2805 49
imp 322 2806
imp 200 2807
all 2808
all 2809
imp 2810 421
imp 307 2811
all 2812
all 2813
all 2814
all 2815
all 2816
all 2817
all 2818
= 2280 332
imp 2820 49
all 2821
imp 2822 49
imp 2823 49
imp 329 2824
imp 2825 49
imp 2826 371
imp 2827 49
imp 2828 49
all 2829
imp 2830 49
imp 2831 49
all 2832
imp 2833 49
imp 322 2834
imp 200 2835
all 2836
all 2837
imp 2838 421
imp 307 2839
all 2840
all 2841
all 2842
all 2843
all 2844
all 2845
all 2846
all 2847
spec 432 786 2396
spec 2848 822 2849
spec 2819 930 2850
spec 2798 966 2851
spec 2759 330 2852
spec 2708 467 2853
spec 2658 533 2854
spec 2626 84 2855
spec 2594 5 2856
spec 2547 62 2857
mp 1746 2858 605
mp 2473 2859 605
mp 916 2860 605
mp 2434 2861 605
mp 1050 2862 605
refl 5
law 2864
subst 2419 5 62 2863 2865
+ 1644 1644
= 2867 2417
= 1 196
refl 62
law 2870
subst 2869 62 127 605 2871
= 1 2417
* 127 60
+ 2874 2874
+ 2875 0
add0 2875
law 2877
refl 2876
law 2879
subst 2873 2876 2875 2878 2880
subst 2868 127 62 2872 2881
subst 2418 62 5 2866 2882
subst 1647 127 47 2414 2883
subst 1606 60 1 1641 2884
subst 1525 60 17 1600 2885
subst 1094 60 44 1520 2886
subst 1084 35 196 1088 2887
subst 1074 1075 167 1079 2888
subst 1065 1066 130 1070 2889
subst 1055 1056 159 1060 2890
intro 2891
+ 168 1
= 2893 2529
imp 2894 49
all 2895
imp 2896 49
+ 2534 167
= 1305 2898
imp 2899 49
all 2900
imp 2901 49
imp 2902 49
imp 2897 2903
imp 2904 49
= 196 1
imp 1841 2906
imp 2905 2907
= 83 2576
imp 2909 49
all 2910
imp 2911 49
+ 2581 17
= 1428 2913
imp 2914 49
all 2915
imp 2916 49
imp 2917 49
imp 2912 2918
imp 2919 49
imp 1944 296
imp 2920 2921
all 2922
mp 1050 605 605
spec 2923 62 2924
spec 2908 127 2925
mp 2434 2926 605
mp 1664 2927 605
mp 1051 2892 2928
mp 1045 605 2929
intro 2930
imp 1845 1847
imp 2542 2932
imp 1826 2933
imp 1811 2934
imp 1750 2935
imp 1948 296
imp 2589 2937
imp 1929 2938
imp 1914 2939
imp 1856 2940
all 2941
imp 2198 450
imp 2032 2943
imp 2017 2944
imp 1959 2945
all 2946
all 2947
imp 2264 450
imp 2114 2949
imp 2107 2950
imp 2057 2951
all 2952
all 2953
all 2954
imp 2700 450
imp 398 2956
imp 2183 2957
imp 2140 2958
all 2959
all 2960
all 2961
all 2962
imp 2750 450
imp 398 2964
imp 2249 2965
imp 307 2966
all 2967
all 2968
all 2969
all 2970
all 2971
* 204 1878
s 2973
= 7 2974
imp 2975 49
all 2976
imp 2977 49
* 1 2974
+ 2979 5
= 1981 2980
imp 2981 49
all 2982
imp 2983 49
imp 2984 49
imp 2978 2985
imp 2986 49
imp 2987 450
imp 398 2988
imp 2311 2989
imp 307 2990
all 2991
all 2992
all 2993
all 2994
all 2995
all 2996
* 204 1981
s 2998
= 7 2999
imp 3000 49
all 3001
imp 3002 49
* 1 2999
+ 3004 5
= 2071 3005
imp 3006 49
all 3007
imp 3008 49
imp 3009 49
imp 3003 3010
imp 3011 49
imp 3012 450
imp 398 3013
imp 2356 3014
imp 307 3015
all 3016
all 3017
all 3018
all 3019
all 3020
all 3021
all 3022
= 2147 442
imp 3024 49
all 3025
imp 3026 49
imp 3027 49
imp 440 3028
imp 3029 49
imp 3030 450
imp 398 3031
imp 2385 3032
imp 307 3033
all 3034
all 3035
all 3036
all 3037
all 3038
all 3039
all 3040
all 3041
mp 464 605 605
spec 463 930 3043
spec 3042 966 3044
spec 3023 786 3045
spec 2997 822 3046
spec 2972 330 3047
spec 2963 642 3048
spec 2955 474 3049
spec 2948 84 3050
spec 2942 47 3051
spec 2936 62 3052
mp 1746 3053 605
mp 1741 3054 605
mp 1679 3055 605
mp 2434 3056 605
mp 1049 3057 605
subst 1648 47 62 3058 2413
+ 1521 1061
+ 3060 0
= 2415 3061
imp 1845 363
imp 1841 3063
imp 2527 3064
imp 2512 3065
imp 1750 3066
imp 1944 2937
imp 2574 3068
imp 2559 3069
imp 1856 3070
all 3071
imp 2047 450
imp 2621 3073
imp 2606 3074
imp 1959 3075
all 3076
all 3077
imp 2129 450
imp 2652 3079
imp 2645 3080
imp 2057 3081
all 3082
all 3083
all 3084
imp 398 2943
imp 2685 3086
imp 2140 3087
all 3088
all 3089
all 3090
all 3091
imp 398 2949
imp 2735 3093
imp 307 3094
all 3095
all 3096
all 3097
all 3098
all 3099
imp 2781 2957
imp 307 3101
all 3102
all 3103
all 3104
all 3105
all 3106
all 3107
imp 2810 2965
imp 307 3109
all 3110
all 3111
all 3112
all 3113
all 3114
all 3115
all 3116
= 1981 442
imp 3118 49
all 3119
imp 3120 49
imp 3121 49
imp 440 3122
imp 3123 49
imp 3124 450
imp 398 3125
imp 2838 3126
imp 307 3127
all 3128
all 3129
all 3130
all 3131
all 3132
all 3133
all 3134
all 3135
spec 463 786 3043
spec 3136 822 3137
spec 3117 930 3138
spec 3108 966 3139
spec 3100 330 3140
spec 3092 467 3141
spec 3085 533 3142
spec 3078 84 3143
spec 3072 5 3144
spec 3067 127 3145
mp 1746 3146 605
mp 2473 3147 605
mp 916 3148 605
mp 1664 3149 605
mp 1049 3150 605
subst 2419 5 127 3151 2865
+ 1061 1521
= 3153 1
+ 2874 1521
+ 2874 1056
+ 3156 0
= 1 3061
= 3061 1
+ 3155 0
add0 3155
law 3161
+ 1 0
= 3061 3163
+ 1521 1
= 3060 3165
* 196 1
* 1 196
= 3167 3168
spec 42 62 605
spec 3169 60 3170
refl 3156
law 3172
subst 3166 1056 1521 3171 3173
refl 3157
law 3175
subst 3164 3156 3155 3174 3176
subst 3159 3160 3155 3162 3177
subst 3158 3157 3155 3178 3176
+ 1521 2874
* 62 196
+ 3181 1
+ 1 3181
= 3182 3183
spec 15 1521 605
spec 3184 2874 3185
+ 1 1521
= 3153 3187
+ 1056 2874
refl 3189
law 3190
subst 3188 1056 1521 3171 3191
subst 3154 3180 3155 3186 3192
subst 3154 3155 3157 3179 3193
subst 3062 127 5 3152 3194
subst 1647 62 47 3059 3195
subst 1606 60 1 1641 3196
subst 1525 60 17 1600 3197
subst 1094 60 44 1520 3198
subst 1084 35 196 1088 3199
subst 1074 1075 167 1079 3200
subst 1065 1066 130 1070 3201
subst 1055 1056 159 1060 3202
mp 1045 605 3203
intro 3204
mp 1050 2931 3205
intro 3206
dne 3207
intro 3208
mp 1026 605 605
intro 3210
intro 3211
mp 1028 605 3212
intro 3213
dne 3214
mp 1026 3209 3215
intro 3216
mp 1025 605 605
intro 3218
intro 3219
mp 1028 605 3220
intro 3221
dne 3222
mp 1025 3217 3223
intro 3224
mp 1029 605 605
intro 3226
intro 3227
mp 1031 605 3228
intro 3229
dne 3230
mp 1029 3225 3231
intro 3232
mp 916 605 605
intro 3234
intro 3235
mp 1031 605 3236
intro 3237
dne 3238
mp 916 3233 3239
intro 3240
mp 1032 3241 605
mp 1045 605 3242
intro 3243
gen 3244
mp 1034 605 3245
intro 3246
dne 3247
mp 1041 605 3248
intro 3249
gen 3250
mp 1037 605 3251
intro 3252
dne 3253
intro 3254
mp 882 605 605
intro 3256
intro 3257
mp 884 605 3258
intro 3259
dne 3260
mp 882 3255 3261
intro 3262
mp 881 605 605
intro 3264
intro 3265
mp 884 605 3266
intro 3267
dne 3268
mp 881 3263 3269
intro 3270
mp 885 605 605
intro 3272
intro 3273
mp 887 605 3274
intro 3275
dne 3276
mp 885 3271 3277
intro 3278
mp 771 605 605
intro 3280
intro 3281
mp 887 605 3282
intro 3283
dne 3284
mp 771 3279 3285
intro 3286
mp 888 3287 605
mp 901 605 3288
intro 3289
gen 3290
mp 890 605 3291
intro 3292
dne 3293
mp 897 605 3294
intro 3295
gen 3296
mp 893 605 3297
intro 3298
dne 3299
intro 3300
mp 737 605 605
intro 3302
intro 3303
mp 739 605 3304
intro 3305
dne 3306
mp 737 3301 3307
intro 3308
mp 736 605 605
intro 3310
intro 3311
mp 739 605 3312
intro 3313
dne 3314
mp 736 3309 3315
intro 3316
mp 740 605 605
intro 3318
intro 3319
mp 742 605 3320
intro 3321
dne 3322
mp 740 3317 3323
intro 3324
mp 628 605 605
intro 3326
intro 3327
mp 742 605 3328
intro 3329
dne 3330
mp 628 3325 3331
intro 3332
mp 743 3333 605
mp 755 605 3334
intro 3335
gen 3336
mp 745 605 3337
intro 3338
dne 3339
mp 751 605 3340
intro 3341
gen 3342
mp 748 605 3343
intro 3344
dne 3345
intro 3346
mp 593 605 605
intro 3348
intro 3349
mp 595 605 3350
intro 3351
dne 3352
mp 593 3347 3353
intro 3354
mp 592 605 605
intro 3356
intro 3357
mp 595 605 3358
intro 3359
dne 3360
mp 592 3355 3361
intro 3362
mp 596 605 605
intro 3364
intro 3365
mp 598 605 3366
intro 3367
dne 3368
mp 596 3363 3369
intro 3370
mp 483 605 605
intro 3372
intro 3373
mp 598 605 3374
intro 3375
dne 3376
mp 483 3371 3377
intro 3378
mp 599 3379 605
mp 613 605 3380
intro 3381
gen 3382
mp 601 605 3383
intro 3384
dne 3385
mp 609 605 3386
intro 3387
gen 3388
mp 604 605 3389
intro 3390
dne 3391
intro 3392
intro 3393
intro 3394
intro 3395
intro 3396
intro 3397
intro 3398
intro 3399
gen 3400
gen 3401
gen 3402
gen 3403
gen 3404
gen 3405
gen 3406
gen 3407
gen 3408
gen 3409
gen 3410
gen 3411
gen 3412
gen 3413
gen 3414
intro 3415
intro 3416
intro 3417
intro 3418
intro 605
mp 465 3419 3420
intro 3421
mp 434 3422 3420
intro 3423
mp 303 3424 3420
intro 3425
s 1
* 5 3427
* 3427 5
= 3428 3429
imp 41 3430
all 3431
* 1 0
= 3433 31
ind 41
* 5 0
= 3436 1
* 0 5
= 1 3438
spec 32 1 605
refl 31
law 3441
subst 3439 31 0 3440 3442
mul0 1
law 3444
subst 3437 0 31 3443 3445
mp 3434 3435 3446
* 17 6
= 3448 1
+ 35 5
+ 1089 17
= 3451 1
+ 40 5
* 6 17
= 1 3454
spec 38 1 605
spec 37 5 3456
refl 3429
law 3458
subst 3455 3429 3453 3457 3459
+ 1 17
= 3451 3461
refl 3450
law 3463
subst 3462 35 40 605 3464
subst 3452 3453 3429 3460 3465
mulS 5 1
law 3467
subst 3449 3450 3429 3466 3468
intro 3469
gen 3470
mp 3432 3447 3471
gen 3472
mp 43 3426 3473
intro 3474
* 6 3427
+ 3428 3427
= 3476 3477
imp 37 3478
all 3479
* 3427 0
+ 3433 0
= 3481 3482
ind 37
* 6 0
= 3485 1
= 0 1
+ 3436 0
= 1 3488
add0 3433
law 3490
refl 3482
law 3492
subst 3489 3482 3433 3491 3493
= 1 3436
refl 3433
law 3496
subst 3495 3433 0 3445 3497
subst 3487 3433 3482 3494 3498
mul0 3427
law 3500
subst 3486 0 3482 3499 3501
mp 3483 3484 3502
* 82 6
= 3504 1
+ 34 6
+ 104 82
= 3507 1
+ 36 6
+ 1089 5
+ 3510 82
= 3511 1
+ 36 5
s 3513
+ 3510 17
s 3515
= 3516 1
+ 3450 1
s 3518
+ 3451 5
s 3520
= 3521 1
+ 3450 3427
+ 3451 6
+ 1 6
= 3524 3525
= 1 3448
refl 3428
law 3528
subst 3527 3428 3450 3468 3529
refl 3523
law 3531
subst 3526 3450 3428 3530 3532
= 1 3524
addS 3450 1
law 3535
subst 3534 3523 3519 3536 3532
subst 3522 3523 3477 3533 3537
= 3516 3427
+ 3510 1
+ 1089 1
+ 3541 5
= 3540 3542
+ 1075 5
+ 3544 1
+ 1075 1
+ 3546 5
= 3545 3547
all 3548
spec 29 35 605
spec 3549 1 3550
spec 3543 5 3551
refl 3514
law 3553
subst 3539 3513 3518 3552 3554
subst 3517 3519 3477 3538 3555
addS 36 5
law 3557
subst 3512 3514 3477 3556 3558
+ 1 82
= 3507 3560
refl 3506
law 3562
subst 3561 34 36 605 3563
subst 3508 3509 3477 3559 3564
mulS 6 1
law 3566
subst 3505 3506 3477 3565 3567
intro 3568
gen 3569
mp 3480 3503 3570
gen 3571
mp 39 3475 3572
intro 3573
* 0 3427
= 3575 0
imp 32 3576
all 3577
* 0 0
= 3579 0
ind 32
mul0 0
law 3582
mp 3580 3581 3583
* 0 6
= 3585 1
+ 31 0
+ 3438 0
= 3588 1
add0 31
law 3590
subst 3589 31 0 605 3591
mulS 0 1
law 3593
subst 3586 3587 0 3592 3594
intro 3595
gen 3596
mp 3578 3584 3597
mp 33 3574 3598
intro 3599
+ 607 5
= 3601 1
+ 47 18
= 3603 1
+ 17 13
+ 47 5
+ 3606 17
= 1 3607
+ 3606 1
+ 47 8
= 3609 3610
+ 606 1
+ 44 8
= 3612 3613
all 3614
spec 23 17 605
spec 3615 1 3616
spec 3611 5 3617
refl 26
law 3619
subst 3608 26 3605 3618 3620
= 3603 55
= 25 3461
spec 15 5 605
spec 3623 1 3624
refl 20
law 3626
subst 3622 8 13 3625 3627
subst 3604 3605 26 3621 3628
+ 607 1
+ 47 25
= 3630 3631
spec 3615 5 3616
spec 3632 1 3633
subst 3602 20 26 3629 3634
gen 3635
gen 3636
gen 3637
mp 30 3600 3638
intro 3639
+ 18 3427
+ 5 3427
+ 17 3642
= 3641 3643
imp 21 3644
all 3645
+ 8 0
+ 5 3163
= 3647 3648
ind 21
+ 18 0
= 3651 1
= 18 25
+ 5 0
= 1 3654
add0 1
law 3656
refl 3163
law 3658
subst 3655 3163 1 3657 3659
refl 8
law 3661
subst 3653 1 3163 3660 3662
add0 8
law 3664
subst 3652 8 3648 3663 3665
mp 3649 3650 3666
+ 607 6
= 3668 1
s 19
s 3601
= 3671 1
s 20
s 3603
= 3674 1
+ 17 9
s 18
+ 47 3677
= 3678 55
+ 17 6
= 1 3680
addS 5 1
law 3682
refl 3642
law 3684
subst 3681 3642 9 3683 3685
refl 3676
law 3687
subst 3679 9 3642 3686 3688
= 1 3678
addS 17 8
law 3691
subst 3690 3676 3673 3692 3688
subst 3675 3676 3643 3689 3693
= 3671 3427
refl 3670
law 3696
subst 3695 19 20 605 3697
subst 3672 3673 3643 3694 3698
addS 18 1
law 3700
subst 3669 3670 3643 3699 3701
intro 3702
gen 3703
mp 3646 3667 3704
gen 3705
gen 3706
mp 24 3640 3707
intro 3708
+ 3427 5
= 3642 3710
imp 14 3711
all 3712
= 3163 2
ind 14
= 3654 1
+ 0 5
= 1 3717
spec 3 1 605
refl 2
law 3720
subst 3718 2 1 3719 3721
subst 3716 1 2 3722 3657
mp 3714 3715 3723
= 3680 1
= 3677 1
s 13
+ 6 17
= 1 3728
spec 11 1 605
spec 10 5 3730
refl 3710
law 3732
subst 3729 3710 3727 3731 3733
= 3677 3427
refl 9
law 3736
subst 3735 8 13 605 3737
subst 3726 3727 3710 3734 3738
subst 3725 9 3710 3739 3683
intro 3740
gen 3741
mp 3713 3724 3742
gen 3743
mp 16 3709 3744
intro 3745
+ 6 3427
s 3642
= 3747 3748
imp 10 3749
all 3750
+ 3427 0
s 3163
= 3752 3753
ind 10
+ 6 0
= 3756 1
= 6 3427
refl 3427
law 3759
subst 3758 1 3163 3660 3760
add0 3427
law 3762
subst 3757 3427 3753 3761 3763
mp 3754 3755 3764
+ 82 6
= 3766 1
s 7
+ 82 5
s 3769
= 3770 1
s 9
s 3677
= 3773 3427
refl 3772
law 3775
subst 3774 9 3642 3686 3776
= 3770 3427
refl 3768
law 3779
subst 3778 7 9 605 3780
subst 3771 3772 3748 3777 3781
addS 6 1
law 3783
subst 3767 3768 3748 3782 3784
intro 3785
gen 3786
mp 3751 3765 3787
gen 3788
mp 12 3746 3789
intro 3790
+ 0 3427
= 3792 3427
imp 3 3793
all 3794
+ 0 0
= 3796 0
ind 3
add0 0
law 3799
mp 3797 3798 3800
+ 0 6
= 3802 1
s 2
s 3717
= 3805 3427
refl 3804
law 3807
subst 3806 2 1 605 3808
addS 0 1
law 3810
subst 3803 3804 3427 3809 3811
intro 3812
gen 3813
mp 3795 3801 3814
mp 4 3791 3815"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → (n11 = n12)) → (((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → False) → (n11 = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((n7 = (n10 + n10)) → False)) → False) → False) → (n8 = n9)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → (n11 = n12)) → (((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → False) → (n11 = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((n7 = (n10 + n10)) → False)) → False) → (n8 = n9)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ n15) * n5))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n15) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n15) * n1))) + n17)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n15) * n3))) → False)) → False) → (((∀ n19 : Nat, ((n2 = ((n19 * (Nat.succ ((Nat.succ n15) * n3))) + n18)) → False)) → False) → False)) → False) → ((((((∀ n19 : Nat, ((n15 = (n19 + n19)) → False)) → False) → (n16 = n17)) → (((((∀ n19 : Nat, ((n15 = (n19 + n19)) → False)) → False) → False) → (n16 = n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n7))) → False)) → False) → (((∀ n17 : Nat, ((n6 = ((n17 * (Nat.succ ((Nat.succ n15) * n7))) + n16)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n15) * n3))) → False)) → False) → (((∀ n19 : Nat, ((n2 = ((n19 * (Nat.succ ((Nat.succ n15) * n3))) + n17)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n15) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n15) * n1))) + n18)) → False)) → False) → False)) → False) → ((((((∀ n19 : Nat, ((n15 = (n19 + n19)) → False)) → False) → (n16 = n17)) → (((((∀ n19 : Nat, ((n15 = (n19 + n19)) → False)) → False) → False) → (n16 = n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n10) * n1))) + n15)) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n9) + n17) = n10) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n10 + n17) = n9) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n10 + n17) = n9) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n9) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n9) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n9) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ n10) * n3))) + n15)) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n9) + n17) = n10) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n10 + n17) = n9) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n10 + n17) = n9) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n9) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n9) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n9) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n12 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ n10) * n5))) + n15)) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n9) + n17) = n10) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n10 + n17) = n9) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n10 + n17) = n9) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n9) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n9) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n9) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n13 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n17 : Nat, ((n6 = ((n17 * (Nat.succ ((Nat.succ n10) * n7))) + n15)) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n9) + n17) = n10) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n10 + n17) = n9) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n10 + n17) = n9) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n9) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n9) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n9) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n14 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((n10 = (n15 + n15)) → False)) → False) → False) → (∀ n15 : Nat, (∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n10) * n1))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ n10) * n3))) + n16)) → False)) → False) → False)) → False) → (n15 = n16)))))) → ((n11 + n14) = ((n12 + n13) + 0)))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (n2 = n3))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → (n11 = n12)) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → False) → (n11 = n13))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n10 : Nat, (n7 = (n10 + n10))) → False) → (n8 = n9)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → (n11 = n12)) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → False) → (n11 = n13))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → ((∃ n10 : Nat, (n7 = (n10 + n10))) → (n8 = n9)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = n8)) → ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ n15) * n5))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n15) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n15) * n1))) + n17)))) ∧ (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n15) * n3)))) ∧ (∃ n19 : Nat, (n2 = ((n19 * (Nat.succ ((Nat.succ n15) * n3))) + n18)))) ∧ (((∃ n19 : Nat, (n15 = (n19 + n19))) → (n16 = n17)) ∧ (((∃ n19 : Nat, (n15 = (n19 + n19))) → False) → (n16 = n18))))))))))) → ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n7)))) ∧ (∃ n17 : Nat, (n6 = ((n17 * (Nat.succ ((Nat.succ n15) * n7))) + n16)))) → (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n15) * n3)))) ∧ (∃ n19 : Nat, (n2 = ((n19 * (Nat.succ ((Nat.succ n15) * n3))) + n17)))) ∧ (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n15) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n15) * n1))) + n18)))) ∧ (((∃ n19 : Nat, (n15 = (n19 + n19))) → (n16 = n17)) ∧ (((∃ n19 : Nat, (n15 = (n19 + n19))) → False) → (n16 = n18))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n10) * n1))) + n15)))) ∧ ((((∃ n17 : Nat, (((Nat.succ n9) + n17) = n10)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n10 + n17) = n9)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n10 + n17) = n9) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n9)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n9) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n9) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n11 = (n15 * n16)))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ n10) * n3))) + n15)))) ∧ ((((∃ n17 : Nat, (((Nat.succ n9) + n17) = n10)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n10 + n17) = n9)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n10 + n17) = n9) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n9)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n9) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n9) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n12 = (n15 * n16)))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ n10) * n5))) + n15)))) ∧ ((((∃ n17 : Nat, (((Nat.succ n9) + n17) = n10)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n10 + n17) = n9)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n10 + n17) = n9) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n9)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n9) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n9) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n13 = (n15 * n16)))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n17 : Nat, (n6 = ((n17 * (Nat.succ ((Nat.succ n10) * n7))) + n15)))) ∧ ((((∃ n17 : Nat, (((Nat.succ n9) + n17) = n10)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n10 + n17) = n9)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n10 + n17) = n9) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n9)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n9) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n9) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n14 = (n15 * n16)))))) → ((((∃ n15 : Nat, (n10 = (n15 + n15))) → False) → (∀ n15 : Nat, (∀ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n10) * n1))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ n10) * n3))) + n16)))) → (n15 = n16)))))) → ((n11 + n14) = ((n12 + n13) + 0)))))))))))))))))))))))))))) :=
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
