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
s 0
v n0
+ 1 2
z
s 4
v n6
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n7
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
v n5
s 24
+ 25 2
= 26 4
imp 27 10
all 28
imp 29 10
= 2 4
imp 30 31
+ 4 2
= 33 24
imp 34 10
all 35
imp 36 10
v n3
+ 4 38
v n8
= 39 40
s 5
+ 42 2
v n1
* 5 44
s 45
= 43 46
imp 47 10
all 48
imp 49 10
* 2 46
+ 51 5
= 0 52
imp 53 10
all 54
imp 55 10
imp 56 10
imp 50 57
imp 58 10
v n13
= 3 60
imp 61 10
all 62
imp 63 10
s 44
+ 65 2
* 1 38
s 67
= 66 68
imp 69 10
all 70
imp 71 10
v n4
* 2 68
+ 74 44
= 73 75
imp 76 10
all 77
imp 78 10
imp 79 10
imp 72 80
imp 81 10
* 1 44
s 83
+ 84 2
s 1
* 86 38
s 87
= 85 88
imp 89 10
all 90
imp 91 10
* 2 88
+ 93 83
= 73 94
imp 95 10
all 96
imp 97 10
imp 98 10
imp 92 99
imp 100 10
imp 82 101
imp 64 102
all 103
all 104
v n11
s 106
* 107 44
s 108
= 26 109
imp 110 10
all 111
imp 112 10
* 2 109
+ 114 24
= 0 115
imp 116 10
all 117
imp 118 10
imp 119 10
imp 113 120
imp 121 10
imp 122 10
imp 105 123
imp 124 10
imp 125 10
imp 59 126
imp 127 10
imp 128 10
all 129
imp 130 10
imp 131 10
all 132
imp 133 10
= 3 4
imp 135 10
all 136
imp 137 10
imp 138 102
all 139
all 140
s 73
+ 142 2
= 143 46
imp 144 10
all 145
imp 146 10
+ 51 73
= 0 148
imp 149 10
all 150
imp 151 10
imp 152 10
imp 147 153
imp 154 10
imp 155 10
imp 141 156
imp 157 10
imp 158 10
imp 59 159
imp 160 10
imp 161 10
all 162
imp 163 10
imp 164 10
all 165
imp 166 10
= 3 40
imp 168 10
all 169
imp 170 10
imp 171 102
all 172
all 173
s 38
+ 175 2
s 6
* 177 44
s 178
= 176 179
imp 180 10
all 181
imp 182 10
* 2 179
+ 184 38
= 0 185
imp 186 10
all 187
imp 188 10
imp 189 10
imp 183 190
imp 191 10
imp 192 10
imp 174 193
imp 194 10
imp 195 10
imp 59 196
imp 197 10
imp 198 10
all 199
imp 200 10
imp 201 10
all 202
imp 203 10
* 44 2
* 205 73
= 206 0
imp 207 10
imp 204 208
imp 209 10
imp 210 10
imp 167 211
imp 212 10
imp 213 10
imp 134 214
imp 215 10
imp 216 10
imp 41 217
imp 218 10
imp 219 10
all 220
imp 221 10
imp 222 10
all 223
imp 224 10
imp 225 10
all 226
imp 227 10
imp 228 10
all 229
imp 230 10
imp 37 231
imp 232 10
imp 32 233
imp 234 10
= 38 205
imp 236 10
imp 235 237
imp 238 10
imp 239 10
imp 23 240
imp 241 10
imp 242 10
all 243
imp 244 10
imp 245 10
all 246
imp 247 10
* 5 73
s 249
= 66 250
imp 251 10
all 252
imp 253 10
* 2 250
+ 255 44
= 24 256
imp 257 10
all 258
imp 259 10
imp 260 10
imp 254 261
imp 262 10
= 44 2
imp 263 264
imp 248 265
all 266
all 267
all 268
all 269
all 270"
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
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
imp 186 89
imp 356 204
all 357
all 358
s 51
+ 360 1
* 51 5
s 362
= 361 363
imp 364 89
all 365
imp 366 89
* 1 363
+ 368 51
= 17 369
imp 370 89
all 371
imp 372 89
imp 373 89
imp 367 374
imp 375 89
= 169 0
imp 377 89
all 378
imp 379 89
* 168 5
s 381
+ 382 1
s 168
* 384 112
s 385
= 383 386
imp 387 89
all 388
imp 389 89
* 1 386
+ 391 381
= 127 392
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 307 399
imp 380 400
all 401
all 402
imp 376 89
imp 403 404
imp 405 89
imp 406 89
imp 376 407
imp 408 89
imp 409 89
all 410
imp 411 89
imp 412 89
all 413
imp 414 89
+ 51 1
= 416 6
imp 417 89
all 418
imp 419 89
all 420
= 416 17
imp 422 89
all 423
imp 424 89
= 416 5
imp 426 89
all 427
imp 428 89
= 416 69
imp 430 89
all 431
imp 432 89
imp 429 433
imp 425 434
all 435
all 436
* 112 1
= 438 17
imp 439 89
all 440
imp 441 89
= 438 69
imp 443 89
all 444
imp 445 89
imp 442 446
all 447
all 448
all 449
imp 173 108
all 451
all 452
= 25 69
imp 454 89
all 455
imp 456 89
imp 429 457
all 458
all 459
= 8 112
imp 461 89
all 462
imp 463 89
= 59 17
imp 465 89
all 466
imp 467 89
imp 464 468
imp 429 469
all 470
imp 121 89
imp 471 472
imp 473 89
imp 474 89
imp 429 475
imp 476 89
imp 477 89
all 478
imp 479 89
all 480
all 481
= 279 17
imp 483 89
all 484
imp 485 89
imp 486 89
imp 278 487
imp 488 89
imp 489 89
all 490
imp 491 89
all 492
all 493
imp 316 307
all 495
all 496
all 497
all 498
imp 307 89
all 500
imp 501 89
all 502
all 503
all 504
imp 429 197
all 506
* 5 5
* 5 508
s 509
= 58 510
imp 511 89
all 512
imp 513 89
imp 429 514
all 515
* 112 17
* 517 59
* 148 70
= 518 519
all 520
all 521
all 522
all 523
= 416 127
imp 525 89
all 526
imp 527 89
= 8 127
imp 529 89
all 530
imp 531 89
= 59 240
imp 533 89
all 534
imp 535 89
imp 532 536
imp 429 537
all 538
= 25 112
imp 540 89
all 541
imp 542 89
* 168 240
s 544
* 545 5
* 261 240
s 547
* 548 1
s 549
= 546 550
imp 551 89
all 552
imp 553 89
imp 554 89
all 555
imp 556 89
imp 234 557
imp 543 558
imp 539 559
imp 528 560
all 561
all 562
all 563
all 564
s 70
* 5 566
+ 567 1
* 17 568
s 569
s 69
* 571 566
= 570 572
all 573
all 574
all 575
= 59 112
imp 577 89
all 578
imp 579 89
imp 204 580
imp 429 581
all 582
= 7 112
imp 584 89
all 585
imp 586 89
* 6 127
s 588
* 589 1
* 323 17
s 591
= 590 592
imp 593 89
all 594
imp 595 89
imp 587 596
all 597
imp 598 89
all 599
imp 600 89
imp 583 601
imp 425 602
all 603
all 604
s 266
+ 517 5
* 606 607
+ 17 608
* 1 607
+ 610 17
* 611 261
+ 612 5
= 609 613
all 614
all 615
all 616
all 617
* 323 1
= 619 5
imp 620 89
all 621
imp 622 89
+ 240 5
= 624 329
imp 625 89
all 626
imp 627 89
imp 628 89
imp 327 629
imp 630 89
imp 623 631
imp 336 632
all 633
all 634
all 635
all 636
all 637
= 416 112
imp 639 89
all 640
imp 641 89
= 59 127
imp 643 89
all 644
imp 645 89
imp 464 646
imp 429 647
all 648
= 5 329
imp 650 89
all 651
imp 652 89
imp 653 89
imp 327 654
imp 655 89
= 169 240
imp 657 89
all 658
imp 659 89
v n6
* 168 661
s 662
= 7 663
imp 664 89
all 665
imp 666 89
v n7
* 1 663
+ 669 5
= 668 670
imp 671 89
all 672
imp 673 89
imp 674 89
imp 667 675
imp 676 89
= 112 670
imp 678 89
all 679
imp 680 89
imp 681 89
imp 667 682
imp 683 89
imp 677 684
imp 660 685
all 686
all 687
imp 688 89
imp 656 689
imp 690 89
imp 691 89
all 692
imp 693 89
imp 464 694
imp 649 695
imp 642 696
all 697
all 698
all 699
all 700
imp 307 532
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
imp 677 725
imp 660 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 471 733
imp 429 734
all 735
all 736
all 737
all 738
+ 261 1
s 246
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
= 169 661
imp 755 89
all 756
imp 757 89
* 168 668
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
imp 774 307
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
imp 807 677
imp 660 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 240 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 677
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 400
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 376 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 661
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 400
all 853
all 854
* 238 112
s 856
+ 857 1
s 238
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
imp 376 878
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
= 740 363
imp 894 89
all 895
imp 896 89
+ 368 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 403 906
imp 907 89
imp 908 89
imp 376 909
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
imp 376 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 668
imp 945 89
all 946
imp 947 89
imp 948 400
all 949
all 950
* 241 5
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
imp 376 970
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
imp 847 429
all 990
all 991
= 239 953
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
imp 376 1008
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
s 668
+ 1022 1
= 1023 661
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 661 1
= 1030 668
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
imp 1042 400
all 1043
all 1044
+ 241 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 240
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
imp 376 1067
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
imp 1080 400
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 239 1087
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
imp 376 1104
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
imp 1116 400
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
imp 376 1138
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
+ 240 112
= 1177 661
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 400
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
+ 1194 240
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
imp 376 1206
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
imp 1218 400
all 1219
all 1220
s 765
* 1222 5
s 1223
= 239 1224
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
imp 376 1241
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
imp 543 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 239 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 661 112
= 1312 668
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 400
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 240
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 376 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 239 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 376 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 240
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
imp 1251 1176
imp 1146 1434
imp 1249 1435
imp 1214 1436
imp 1178 1437
all 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
= 7 0
imp 1446 89
all 1447
imp 1448 89
= 51 0
imp 1449 1450
+ 0 112
= 1452 127
= 169 798
imp 1454 89
all 1455
imp 1456 89
imp 1457 400
all 1458
all 1459
* 1022 5
s 1461
= 1046 1462
imp 1463 89
all 1464
imp 1465 89
* 1 1462
+ 1467 240
= 17 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1466 1473
imp 1474 89
imp 1475 89
imp 1460 1476
imp 1477 89
imp 1478 89
imp 376 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
= 239 363
imp 1488 89
all 1489
imp 1490 89
+ 368 127
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 403 1500
imp 1501 89
imp 1502 89
imp 376 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
* 59 51
= 1512 17
imp 1513 89
imp 1146 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 1519 89
imp 1487 1520
imp 1521 89
imp 1522 89
imp 1453 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 97 1537
imp 1538 89
imp 1451 1539
imp 1540 89
all 1541
* 51 661
s 1543
= 169 1544
imp 1545 89
all 1546
imp 1547 89
* 1 1544
+ 1549 17
= 668 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1548 1555
imp 1556 89
= 1046 0
imp 1558 89
all 1559
imp 1560 89
imp 1561 191
= 2 240
imp 1563 89
all 1564
imp 1565 89
= 1452 765
= 169 1047
imp 1568 89
all 1569
imp 1570 89
imp 1571 400
all 1572
all 1573
s 1179
* 1575 5
s 1576
= 1046 1577
imp 1578 89
all 1579
imp 1580 89
* 1 1577
+ 1582 240
= 17 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1581 1588
imp 1589 89
imp 1590 89
imp 1574 1591
imp 1592 89
imp 1593 89
imp 376 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1511 1272
imp 1603 89
imp 1604 89
imp 1602 1605
imp 1606 89
imp 1607 89
imp 1567 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1566 1622
imp 1623 89
imp 1562 1624
imp 1625 89
= 112 59
imp 1627 89
imp 1626 1628
imp 1629 89
imp 1630 89
imp 1557 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
all 1637
hyp
= 112 17
= 127 1
= 64 112
= 1 17
= 740 1544
imp 1644 89
all 1645
imp 1646 89
+ 1549 112
= 668 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1647 1653
imp 1654 89
* 51 668
s 1656
= 740 1657
imp 1658 89
all 1659
imp 1660 89
* 1 1657
+ 1662 112
= 765 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1661 1668
imp 1669 89
= 7 1657
imp 1671 89
all 1672
imp 1673 89
+ 1662 5
= 765 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
imp 1674 1680
imp 1681 89
= 17 1
imp 1682 1683
imp 1670 1684
* 51 765
s 1686
= 169 1687
imp 1688 89
all 1689
imp 1690 89
* 1 1687
+ 1692 17
= 798 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1691 1698
imp 1699 89
= 7 1687
imp 1701 89
all 1702
imp 1703 89
+ 1692 5
= 798 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1704 1710
imp 1711 89
imp 1712 104
imp 1700 1713
all 1714
* 261 798
s 1716
= 169 1717
imp 1718 89
all 1719
imp 1720 89
* 1 1717
+ 1722 17
= 1036 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1721 1728
imp 1729 89
= 7 1717
imp 1731 89
all 1732
imp 1733 89
+ 1722 5
= 1036 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1734 1740
imp 1741 89
imp 1742 104
imp 1730 1743
all 1744
all 1745
= 1179 329
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 327 1751
imp 1752 89
= 1179 341
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 340 1758
imp 1759 89
imp 1760 104
imp 1753 1761
all 1762
all 1763
all 1764
spec 354 661 1639
spec 1765 240 1766
spec 1746 0 1767
spec 1715 5 1768
spec 1685 17 1769
mp 1557 1770 1639
mp 1655 1771 1639
refl 5
law 1773
subst 1643 5 17 1772 1774
= 438 112
= 1 5
imp 1561 1450
imp 1602 1520
imp 1779 89
imp 1780 89
imp 1567 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1566 1795
imp 1796 89
imp 1778 1797
imp 1798 89
+ 848 1
= 1800 0
imp 1801 89
all 1802
imp 1803 89
imp 1804 1306
= 2 661
imp 1806 89
all 1807
imp 1808 89
= 1452 798
= 1046 1087
imp 1811 89
all 1812
imp 1813 89
+ 1092 240
= 17 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1814 1820
imp 1821 89
imp 1822 89
imp 1083 1823
imp 1824 89
imp 1825 89
imp 376 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1511 1378
imp 1835 89
imp 1836 89
imp 1834 1837
imp 1838 89
imp 1839 89
imp 1810 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1809 1854
imp 1855 89
imp 1805 1856
imp 1857 89
imp 1804 191
imp 1834 1605
imp 1860 89
imp 1861 89
imp 1810 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1809 1876
imp 1877 89
imp 1859 1878
imp 1879 89
imp 1880 104
imp 1858 1881
= 1023 0
imp 1883 89
all 1884
imp 1885 89
imp 1886 1306
= 2 668
imp 1888 89
all 1889
imp 1890 89
= 1452 1036
imp 1075 1837
imp 1893 89
imp 1894 89
imp 1892 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1891 1909
imp 1910 89
imp 1887 1911
imp 1912 89
imp 1886 191
imp 1075 1605
imp 1915 89
imp 1916 89
imp 1892 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1891 1931
imp 1932 89
imp 1914 1933
imp 1934 89
imp 1935 104
imp 1913 1936
all 1937
+ 1222 1
= 1939 112
imp 1940 89
all 1941
imp 1942 89
imp 1943 1306
= 113 765
imp 1945 89
all 1946
imp 1947 89
= 1312 1179
v n16
= 169 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 400
all 1955
all 1956
s 1076
* 1958 5
s 1959
= 1046 1960
imp 1961 89
all 1962
imp 1963 89
* 1 1960
+ 1965 240
= 17 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1964 1971
imp 1972 89
imp 1973 89
imp 1957 1974
imp 1975 89
imp 1976 89
imp 376 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1985 1381
imp 1986 89
imp 1987 89
imp 1949 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 1948 2002
imp 2003 89
imp 1944 2004
imp 2005 89
imp 1943 191
imp 1985 1406
imp 2008 89
imp 2009 89
imp 1949 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 1948 2024
imp 2025 89
imp 2007 2026
imp 2027 89
imp 2028 104
imp 2006 2029
all 2030
all 2031
spec 1432 127 1639
spec 2032 0 2033
spec 1938 1 2034
spec 1882 51 2035
mp 1626 2036 1639
spec 1541 127 1639
mp 1799 2037 2038
refl 1
law 2040
subst 1777 1 51 2039 2041
spec 53 17 1639
subst 1776 51 1 2042 2043
subst 1642 17 5 1775 2044
subst 1641 59 17 2045 1639
intro 2046
mp 1627 1639 1639
intro 2048
intro 2049
mp 1629 1639 2050
intro 2051
dne 2052
mp 1627 2047 2053
intro 2054
mp 1626 1639 1639
intro 2056
intro 2057
mp 1629 1639 2058
intro 2059
dne 2060
mp 1626 2055 2061
intro 2062
mp 1630 1639 1639
intro 2064
intro 2065
mp 1632 1639 2066
intro 2067
dne 2068
mp 1630 2063 2069
intro 2070
mp 1557 1639 1639
intro 2072
intro 2073
mp 1632 1639 2074
intro 2075
dne 2076
mp 1557 2071 2077
intro 2078
mp 1633 2079 1639
mp 1640 1639 2080
intro 2081
gen 2082
mp 1635 1639 2083
intro 2084
dne 2085
mp 37 1639 2086
intro 2087
gen 2088
mp 1638 1639 2089
intro 2090
dne 2091
intro 2092
intro 2093
gen 2094
gen 2095
gen 2096
gen 2097
gen 2098
intro 2099
spec 892 1 1639
imp 380 1450
= 2 17
imp 2103 89
all 2104
imp 2105 89
= 1452 240
= 1046 1224
imp 2108 89
all 2109
imp 2110 89
+ 1229 240
= 17 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2111 2117
imp 2118 89
imp 2119 89
imp 1221 2120
imp 2121 89
imp 2122 89
imp 376 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 1520
imp 2132 89
imp 2133 89
imp 2107 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2106 2148
imp 2149 89
imp 2102 2150
imp 2151 89
* 55 51
= 2153 1
+ 0 5
= 2155 5
+ 0 17
= 2157 17
= 2153 5
= 740 0
imp 2160 89
all 2161
imp 2162 89
imp 2163 1450
= 2 112
imp 2165 89
all 2166
imp 2167 89
= 1452 661
imp 1214 1520
imp 2170 89
imp 2171 89
imp 2169 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2168 2186
imp 2187 89
imp 2164 2188
imp 2189 89
imp 2159 2190
imp 978 2191
imp 415 2192
imp 1016 2193
imp 2158 2194
= 1452 112
= 1046 1121
imp 2197 89
all 2198
imp 2199 89
+ 1126 240
= 17 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2200 2206
imp 2207 89
imp 2208 89
imp 1119 2209
imp 2210 89
imp 2211 89
imp 376 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
= 239 0
imp 2221 89
all 2222
imp 2223 89
imp 2224 1450
= 2 127
imp 2226 89
all 2227
imp 2228 89
= 1452 668
imp 1348 1520
imp 2231 89
imp 2232 89
imp 2230 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2229 2247
imp 2248 89
imp 2225 2249
imp 2250 89
imp 1513 2251
imp 1146 2252
imp 1511 2253
imp 2220 2254
imp 2196 2255
all 2256
+ 0 127
= 2258 127
= 740 1462
imp 2260 89
all 2261
imp 2262 89
+ 1467 112
= 17 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2263 2269
imp 2270 89
imp 2271 89
imp 1460 2272
imp 2273 89
imp 2274 89
imp 376 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 1513 1799
imp 2283 2284
imp 1511 2285
imp 1487 2286
imp 2259 2287
all 2288
all 2289
imp 1804 1450
imp 1834 1520
imp 2292 89
imp 2293 89
imp 1810 2294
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
imp 1809 2308
imp 2309 89
imp 2291 2310
imp 2311 89
imp 1513 2312
imp 1146 2313
imp 1511 2314
imp 2131 2315
imp 2107 2316
all 2317
all 2318
all 2319
imp 1886 1028
imp 1511 1152
imp 2322 89
imp 2323 89
imp 1075 2324
imp 2325 89
imp 2326 89
imp 1892 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 1891 2341
imp 2342 89
imp 2321 2343
imp 2344 89
imp 1251 2345
imp 1146 2346
imp 1511 2347
imp 1214 2348
imp 2169 2349
all 2350
all 2351
all 2352
all 2353
= 1177 668
= 1939 661
imp 2356 89
all 2357
imp 2358 89
imp 2359 1028
= 1030 765
imp 2361 89
all 2362
imp 2363 89
= 1035 1179
imp 1985 1155
imp 2366 89
imp 2367 89
imp 2365 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2364 2382
imp 2383 89
imp 2360 2384
imp 2385 89
imp 1251 2386
imp 1146 2387
imp 1249 2388
imp 1348 2389
imp 2355 2390
all 2391
all 2392
all 2393
all 2394
all 2395
spec 1444 5 1639
spec 2396 0 2397
spec 2354 51 2398
spec 2320 5 2399
spec 2290 1 2400
spec 2257 51 2401
spec 2195 1 2402
spec 3 5 1639
mp 2156 2403 2404
mp 847 2405 1639
mp 415 2406 1639
mp 847 2407 1639
* 362 51
= 2409 1
spec 53 1 1639
= 2409 52
spec 56 1 1639
refl 2153
law 2414
subst 2412 55 1 2413 2415
subst 2410 52 1 2411 2416
mp 2154 2408 2417
mp 2152 1639 2418
intro 2419
gen 2420
mp 891 2101 2421
intro 2422
dne 2423
gen 2424
mp 1542 2100 2425
intro 2426
= 1023 668
imp 2428 89
all 2429
imp 2430 89
spec 181 661 1639
= 1939 668
imp 2433 89
all 2434
imp 2435 89
+ 668 1
= 2437 5
imp 2438 89
all 2439
imp 2440 89
= 1939 5
imp 2442 89
all 2443
imp 2444 89
imp 2441 2445
imp 2436 2446
+ 1187 1
= 2448 17
imp 2449 89
all 2450
imp 2451 89
= 2448 5
imp 2453 89
all 2454
imp 2455 89
imp 108 2456
imp 2452 2457
all 2458
spec 125 848 1639
spec 2459 240 2460
spec 2447 661 2461
mp 1027 2462 1639
spec 1032 112 1639
mp 1178 2464 1639
intro 2465
mp 1034 2463 2466
mp 2431 2432 2467
intro 2468
dne 2469
intro 2470
mp 1029 1639 2471
+ 765 661
= 2473 798
= 239 1577
imp 2475 89
all 2476
imp 2477 89
+ 1582 127
= 17 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2478 2484
imp 2485 89
imp 2486 89
imp 1574 2487
imp 2488 89
imp 2489 89
imp 376 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
= 740 1189
imp 2499 89
all 2500
imp 2501 89
+ 1194 112
= 17 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2502 2508
imp 2509 89
imp 2510 89
imp 1186 2511
imp 2512 89
imp 2513 89
imp 376 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
* 59 668
= 2523 17
imp 2524 89
imp 2522 2525
imp 2526 89
imp 2527 89
imp 2498 2528
imp 2529 89
imp 2530 89
imp 1834 2531
imp 2532 89
imp 2533 89
imp 2474 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
spec 1170 112 1639
+ 668 240
= 2547 765
= 1023 1577
imp 2549 89
all 2550
imp 2551 89
+ 1582 668
= 17 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2552 2558
imp 2559 89
imp 2560 89
imp 1574 2561
imp 2562 89
imp 2563 89
imp 376 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
= 239 1323
imp 2573 89
all 2574
imp 2575 89
+ 1328 127
= 17 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2576 2582
imp 2583 89
imp 2584 89
imp 1320 2585
imp 2586 89
imp 2587 89
imp 376 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
= 740 1224
imp 2597 89
all 2598
imp 2599 89
+ 1229 112
= 17 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2600 2606
imp 2607 89
imp 2608 89
imp 1221 2609
imp 2610 89
imp 2611 89
imp 376 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
* 59 661
= 2621 127
imp 2622 89
imp 2620 2623
imp 2624 89
imp 2625 89
imp 2596 2626
imp 2627 89
imp 2628 89
imp 2572 2629
imp 2630 89
imp 2631 89
imp 2548 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
spec 2543 17 1639
+ 661 127
= 2642 668
= 1800 1323
imp 2644 89
all 2645
imp 2646 89
+ 1328 661
= 17 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 2647 2653
imp 2654 89
imp 2655 89
imp 1320 2656
imp 2657 89
imp 2658 89
imp 376 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
* 70 240
= 2668 112
imp 2669 89
imp 2283 2670
imp 2671 89
imp 2672 89
imp 1214 2673
imp 2674 89
imp 2675 89
imp 2667 2676
imp 2677 89
imp 2678 89
imp 2643 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
spec 2638 5 1639
spec 2682 1 1639
mp 1178 1639 1639
mp 1214 1639 1639
mp 1249 1639 1639
mp 1146 1639 1639
mp 1251 2690 1639
intro 2691
mp 1271 2689 2692
intro 2693
mp 1274 2688 2694
intro 2695
mp 1277 2687 2696
intro 2697
mp 1280 2686 2698
intro 2699
mp 2684 2685 2700
intro 2701
mp 2640 2641 2702
intro 2703
mp 2545 2546 2704
intro 2705
intro 2706
mp 1173 2472 2707
intro 2708
intro 2709
intro 2710
intro 2711
intro 2712
intro 2713
gen 2714
gen 2715
gen 2716
gen 2717
gen 2718
gen 2719
gen 2720
mp 1445 2427 2721
intro 2722
imp 1305 89
= 1046 5
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
= 8 240
imp 2730 89
all 2731
imp 2732 89
imp 2729 2733
spec 358 112 1639
spec 2734 17 2735
mp 2724 2736 1639
imp 2620 89
all 2738
spec 892 127 1639
= 127 112
imp 1146 89
all 2742
spec 892 17 1639
= 240 127
= 69 193
imp 2746 89
all 2747
= 59 0
imp 2749 89
spec 198 59 1639
= 0 59
= 0 1
imp 2753 89
imp 429 2754
spec 189 0 1639
spec 2755 59 2756
= 416 148
imp 2758 89
all 2759
imp 2760 89
imp 429 2761
imp 642 2762
spec 436 5 1639
spec 2763 1 2764
= 740 1323
imp 2766 89
all 2767
imp 2768 89
+ 1328 112
= 17 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2769 2775
imp 2776 89
imp 2777 89
imp 1320 2778
imp 2779 89
imp 2780 89
imp 376 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 429
spec 991 661 1639
spec 2790 5 2791
mp 1372 2792 1639
mp 425 2765 2793
imp 2283 429
spec 991 112 1639
spec 2795 1 2796
mp 1146 2797 1639
mp 429 2794 2798
mp 433 2757 2799
= 1 69
refl 59
law 2802
subst 2801 59 0 1639 2803
mp 2752 2800 2804
intro 2805
mp 2750 2751 2806
= 661 240
* 661 193
* 240 193
= 2809 2810
* 668 193
= 2812 2809
= 668 661
imp 2813 2814
* 765 193
= 2816 221
= 765 5
imp 2817 2818
all 2819
spec 229 661 1639
spec 2820 240 2821
spec 2815 1 2822
* 668 1
* 661 1
= 2824 2825
* 668 517
= 2827 1
* 69 661
* 240 69
* 517 668
= 2831 1
* 69 240
* 517 661
= 2834 1
* 17 240
* 5 2836
* 661 517
= 1 2838
= 2838 1
* 5 17
* 240 2841
* 17 112
* 661 2843
= 2844 1
* 240 17
* 5 2846
* 661 112
* 17 2848
= 2849 70
* 1 661
= 2825 2851
spec 66 240 1639
spec 2852 17 2853
refl 2847
law 2855
subst 2850 2846 2836 2854 2856
* 5 240
* 2858 17
* 17 661
* 2860 1
* 17 2825
= 2861 2862
* 148 1
* 112 59
= 2864 2865
all 2866
spec 86 5 1639
spec 2867 240 2868
spec 2863 17 2869
* 240 5
* 2871 17
* 661 17
* 2873 112
* 1 112
= 2874 2875
spec 2852 5 2853
refl 2872
law 2878
subst 2876 2871 2858 2877 2879
= 1 2874
* 2873 1
* 661 70
= 2882 2883
* 668 5
* 2885 1
* 668 59
= 2886 2887
all 2888
spec 86 240 1639
spec 2889 5 2890
spec 2884 17 2891
subst 2881 2872 2842 2892 2879
subst 2845 2872 2859 2880 2893
subst 2845 2859 2847 2870 2894
subst 2845 2847 2837 2857 2895
= 2838 2825
= 438 2875
spec 66 17 1639
spec 2898 5 2899
refl 2830
law 2901
subst 2897 69 2841 2900 2902
subst 2840 2842 2837 2896 2903
subst 2839 2830 2837 2904 2902
* 2841 240
* 2843 1
* 17 438
= 2907 2908
spec 2867 17 2868
spec 2909 240 2910
= 2834 2851
refl 2833
law 2913
subst 2912 69 2841 2900 2914
subst 2835 2906 2837 2911 2915
subst 2835 2837 2830 2905 2916
= 1 2834
= 239 1462
imp 2919 89
all 2920
imp 2921 89
+ 1467 127
= 17 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2922 2928
imp 2929 89
imp 2930 89
imp 1460 2931
imp 2932 89
imp 2933 89
imp 376 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
= 1800 1577
imp 2943 89
all 2944
imp 2945 89
+ 1582 661
= 17 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2946 2952
imp 2953 89
imp 2954 89
imp 1574 2955
imp 2956 89
imp 2957 89
imp 376 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
+ 668 127
= 2967 765
= 2448 765
imp 2969 89
all 2970
imp 2971 89
= 240 0
imp 2972 2973
+ 765 1
= 2975 798
imp 2976 89
all 2977
imp 2978 89
+ 1179 112
= 2980 1084
v n17
= 169 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 400
all 2987
all 2988
s 1038
* 2990 5
s 2991
= 1046 2992
imp 2993 89
all 2994
imp 2995 89
* 1 2992
+ 2997 240
= 17 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2996 3003
imp 3004 89
imp 3005 89
imp 2989 3006
imp 3007 89
imp 3008 89
imp 376 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
= 239 1960
imp 3018 89
all 3019
imp 3020 89
+ 1965 127
= 17 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3021 3027
imp 3028 89
imp 3029 89
imp 1957 3030
imp 3031 89
imp 3032 89
imp 376 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
* 59 798
= 3042 17
imp 3043 89
imp 1146 3044
imp 3045 89
imp 3046 89
imp 3041 3047
imp 3048 89
imp 3049 89
imp 3017 3050
imp 3051 89
imp 3052 89
imp 2981 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 2979 3067
imp 3068 89
imp 2974 3069
imp 3070 89
+ 1321 1
= 3072 798
imp 3073 89
all 3074
imp 3075 89
= 661 0
imp 3076 3077
+ 798 1
= 3079 1036
imp 3080 89
all 3081
imp 3082 89
+ 1084 112
= 3084 1047
v n18
= 169 3086
imp 3087 89
all 3088
imp 3089 89
imp 3090 400
all 3091
all 3092
s 1950
* 3094 5
s 3095
= 1046 3096
imp 3097 89
all 3098
imp 3099 89
* 1 3096
+ 3101 240
= 17 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3100 3107
imp 3108 89
imp 3109 89
imp 3093 3110
imp 3111 89
imp 3112 89
imp 376 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
= 239 2992
imp 3122 89
all 3123
imp 3124 89
+ 2997 127
= 17 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3125 3131
imp 3132 89
imp 3133 89
imp 2989 3134
imp 3135 89
imp 3136 89
imp 376 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
* 59 1036
= 3146 17
imp 3147 89
imp 1146 3148
imp 3149 89
imp 3150 89
imp 3145 3151
imp 3152 89
imp 3153 89
imp 3121 3154
imp 3155 89
imp 3156 89
imp 3085 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3083 3171
imp 3172 89
imp 3078 3173
imp 3174 89
+ 765 240
= 3176 798
= 1023 1087
imp 3178 89
all 3179
imp 3180 89
+ 1092 668
= 17 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3181 3187
imp 3188 89
imp 3189 89
imp 1083 3190
imp 3191 89
imp 3192 89
imp 376 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
* 438 661
= 3202 127
imp 2620 3203
imp 2966 3204
imp 3201 3205
imp 3177 3206
imp 3175 3207
+ 1575 1
= 3209 1036
imp 3210 89
all 3211
imp 3212 89
= 668 0
imp 3213 3214
+ 1036 1
= 3216 1179
imp 3217 89
all 3218
imp 3219 89
+ 1047 112
= 3221 1076
v n19
= 169 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 400
all 3228
all 3229
s 2982
* 3231 5
s 3232
= 1046 3233
imp 3234 89
all 3235
imp 3236 89
* 1 3233
+ 3238 240
= 17 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3237 3244
imp 3245 89
imp 3246 89
imp 3230 3247
imp 3248 89
imp 3249 89
imp 376 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
= 239 3096
imp 3259 89
all 3260
imp 3261 89
+ 3101 127
= 17 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3262 3268
imp 3269 89
imp 3270 89
imp 3093 3271
imp 3272 89
imp 3273 89
imp 376 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
* 59 1179
= 3283 17
imp 3284 89
imp 1146 3285
imp 3286 89
imp 3287 89
imp 3282 3288
imp 3289 89
imp 3290 89
imp 3258 3291
imp 3292 89
imp 3293 89
imp 3222 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3220 3308
imp 3309 89
imp 3215 3310
imp 3311 89
+ 798 661
= 3313 1036
= 1939 1050
imp 3315 89
all 3316
imp 3317 89
+ 1055 765
= 17 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3318 3324
imp 3325 89
imp 3326 89
imp 1045 3327
imp 3328 89
imp 3329 89
imp 376 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
= 2523 240
imp 2522 3339
imp 1112 3340
imp 3338 3341
imp 3314 3342
imp 3312 3343
all 3344
+ 1085 1
= 3346 1179
imp 3347 89
all 3348
imp 3349 89
= 765 0
imp 3350 3351
+ 1179 1
= 3353 1084
imp 3354 89
all 3355
imp 3356 89
+ 1076 112
= 3358 1038
v n20
= 169 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 400
all 3365
all 3366
s 3086
* 3368 5
s 3369
= 1046 3370
imp 3371 89
all 3372
imp 3373 89
* 1 3370
+ 3375 240
= 17 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3374 3381
imp 3382 89
imp 3383 89
imp 3367 3384
imp 3385 89
imp 3386 89
imp 376 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
= 239 3233
imp 3396 89
all 3397
imp 3398 89
+ 3238 127
= 17 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3399 3405
imp 3406 89
imp 3407 89
imp 3230 3408
imp 3409 89
imp 3410 89
imp 376 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
* 59 1084
= 3420 17
imp 3421 89
imp 1146 3422
imp 3423 89
imp 3424 89
imp 3419 3425
imp 3426 89
imp 3427 89
imp 3395 3428
imp 3429 89
imp 3430 89
imp 3359 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3357 3445
imp 3446 89
imp 3352 3447
imp 3448 89
+ 1036 668
= 3450 1179
= 239 1050
imp 3452 89
all 3453
imp 3454 89
+ 1055 127
= 17 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3455 3461
imp 3462 89
imp 3463 89
imp 1045 3464
imp 3465 89
imp 3466 89
imp 376 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 2789 1148
imp 3475 3476
imp 1985 3477
imp 3451 3478
imp 3449 3479
all 3480
all 3481
+ 1048 1
= 3483 1084
imp 3484 89
all 3485
imp 3486 89
= 798 0
imp 3487 3488
+ 1084 1
= 3490 1047
imp 3491 89
all 3492
imp 3493 89
+ 1038 112
= 3495 1950
v n21
= 169 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 400
all 3502
all 3503
s 3223
* 3505 5
s 3506
= 1046 3507
imp 3508 89
all 3509
imp 3510 89
* 1 3507
+ 3512 240
= 17 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3511 3518
imp 3519 89
imp 3520 89
imp 3504 3521
imp 3522 89
imp 3523 89
imp 376 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
= 239 3370
imp 3533 89
all 3534
imp 3535 89
+ 3375 127
= 17 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3536 3542
imp 3543 89
imp 3544 89
imp 3367 3545
imp 3546 89
imp 3547 89
imp 376 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
* 59 1047
= 3557 17
imp 3558 89
imp 1146 3559
imp 3560 89
imp 3561 89
imp 3556 3562
imp 3563 89
imp 3564 89
imp 3532 3565
imp 3566 89
imp 3567 89
imp 3496 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3494 3582
imp 3583 89
imp 3489 3584
imp 3585 89
imp 1146 3043
imp 3041 3587
imp 3017 3588
imp 2981 3589
imp 3586 3590
all 3591
all 3592
all 3593
+ 1958 1
= 3595 1047
imp 3596 89
all 3597
imp 3598 89
imp 3599 1028
+ 1047 1
= 3601 1076
imp 3602 89
all 3603
imp 3604 89
+ 1950 112
= 3606 2982
v n22
= 169 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 400
all 3613
all 3614
s 3360
* 3616 5
s 3617
= 1046 3618
imp 3619 89
all 3620
imp 3621 89
* 1 3618
+ 3623 240
= 17 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3622 3629
imp 3630 89
imp 3631 89
imp 3615 3632
imp 3633 89
imp 3634 89
imp 376 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
= 239 3507
imp 3644 89
all 3645
imp 3646 89
+ 3512 127
= 17 3648
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 3647 3653
imp 3654 89
imp 3655 89
imp 3504 3656
imp 3657 89
imp 3658 89
imp 376 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 1152
imp 3668 89
imp 3669 89
imp 3643 3670
imp 3671 89
imp 3672 89
imp 3607 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3605 3687
imp 3688 89
imp 3600 3689
imp 3690 89
imp 3145 1252
imp 3121 3692
imp 3085 3693
imp 3691 3694
all 3695
all 3696
all 3697
all 3698
+ 2990 1
= 3700 661
imp 3701 89
all 3702
imp 3703 89
imp 3704 1028
= 1030 1038
imp 3706 89
all 3707
imp 3708 89
= 1035 3086
v n23
= 169 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 400
all 3716
all 3717
s 3497
* 3719 5
s 3720
= 1046 3721
imp 3722 89
all 3723
imp 3724 89
* 1 3721
+ 3726 240
= 17 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 3725 3732
imp 3733 89
imp 3734 89
imp 3718 3735
imp 3736 89
imp 3737 89
imp 376 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 1155
imp 3747 89
imp 3748 89
imp 3710 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3709 3763
imp 3764 89
imp 3705 3765
imp 3766 89
= 1177 1076
imp 3258 1253
imp 3768 3769
imp 3767 3770
all 3771
all 3772
all 3773
all 3774
all 3775
spec 1262 765 1639
spec 3776 668 3777
spec 3699 240 3778
spec 3594 127 3779
spec 3482 112 3780
spec 3345 17 3781
spec 3208 5 3782
mp 3071 3783 1639
mp 2968 3784 1639
mp 2966 3785 1639
mp 1348 3786 1639
mp 2942 3787 1639
subst 2918 2833 112 3788 2914
subst 1641 2833 2830 2917 3789
imp 2972 3077
imp 3041 3151
imp 3792 89
imp 3793 89
imp 3017 3794
imp 3795 89
imp 3796 89
imp 2981 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 2979 3811
imp 3812 89
imp 3791 3813
imp 3814 89
imp 3076 3214
imp 3145 3288
imp 3817 89
imp 3818 89
imp 3121 3819
imp 3820 89
imp 3821 89
imp 3085 3822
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
imp 3083 3836
imp 3837 89
imp 3816 3838
imp 3839 89
* 438 668
= 3841 127
imp 2620 3842
imp 2966 3843
imp 3201 3844
imp 3177 3845
imp 3840 3846
imp 3213 3351
imp 3282 3425
imp 3849 89
imp 3850 89
imp 3258 3851
imp 3852 89
imp 3853 89
imp 3222 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3220 3868
imp 3869 89
imp 3848 3870
imp 3871 89
= 1147 240
imp 2522 3873
imp 1112 3874
imp 3338 3875
imp 3314 3876
imp 3872 3877
all 3878
imp 3350 3488
imp 3419 3562
imp 3881 89
imp 3882 89
imp 3395 3883
imp 3884 89
imp 3885 89
imp 3359 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3357 3900
imp 3901 89
imp 3880 3902
imp 3903 89
imp 2789 3043
imp 3475 3905
imp 1985 3906
imp 3451 3907
imp 3904 3908
all 3909
all 3910
= 1036 0
imp 3487 3912
* 59 1076
= 3914 17
imp 3915 89
imp 1146 3916
imp 3917 89
imp 3918 89
imp 3556 3919
imp 3920 89
imp 3921 89
imp 3532 3922
imp 3923 89
imp 3924 89
imp 3496 3925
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
imp 3494 3939
imp 3940 89
imp 3913 3941
imp 3942 89
imp 1146 3147
imp 3041 3944
imp 3017 3945
imp 2981 3946
imp 3943 3947
all 3948
all 3949
all 3950
spec 3699 661 3778
spec 3951 127 3952
spec 3911 112 3953
spec 3879 17 3954
spec 3847 5 3955
mp 3815 3956 1639
mp 2968 3957 1639
mp 2966 3958 1639
mp 1348 3959 1639
mp 2942 3960 1639
subst 2832 112 2830 3790 3961
* 5 2860
= 1 2831
* 2841 661
spec 2909 661 2910
* 1 668
= 2831 3967
refl 2829
law 3969
subst 3968 69 2841 2900 3970
subst 2832 3965 3963 3966 3971
subst 3964 2829 3963 3972 3970
* 661 2841
* 668 2843
= 3975 1
* 5 2873
* 668 112
* 17 3978
= 3979 70
= 2824 3967
spec 66 661 1639
spec 3981 17 3982
refl 3977
law 3984
subst 3980 2873 2860 3983 3985
* 5 661
* 3987 17
* 17 668
* 3989 1
* 17 2824
= 3990 3991
spec 2867 661 2868
spec 3992 17 3993
* 661 5
* 3995 17
* 668 17
* 3997 112
= 3998 2875
spec 3981 5 3982
refl 3996
law 4001
subst 3999 3995 3987 4000 4002
= 1 3998
* 3997 1
* 668 70
= 4005 4006
* 765 5
* 4008 1
* 765 59
= 4009 4010
all 4011
spec 86 661 1639
spec 4012 5 4013
spec 4007 17 4014
subst 4004 3996 3974 4015 4002
subst 3976 3996 3988 4003 4016
subst 3976 3988 3977 3994 4017
subst 3976 3977 3963 3986 4018
= 2827 2824
* 661 69
refl 4021
law 4022
subst 4020 69 2841 2900 4023
subst 2828 3974 3963 4019 4024
subst 2828 3963 2829 3973 4025
subst 2828 2829 2830 3962 4026
subst 2826 69 193 1639 4027
mp 2811 2823 4028
mp 2808 1639 4029
intro 4030
gen 4031
mp 2748 2807 4032
intro 4033
dne 4034
mp 2745 1639 4035
intro 4036
gen 4037
mp 2743 2744 4038
intro 4039
dne 4040
mp 2741 1639 4041
intro 4042
gen 4043
mp 2739 2740 4044
intro 4045
dne 4046
mp 1640 1639 4047
intro 4048
gen 4049
mp 2739 2740 4050
intro 4051
dne 4052
mp 37 1639 4053
intro 4054
gen 4055
mp 1310 2737 4056
intro 4057
dne 4058
mp 104 1639 4059
intro 4060
= 1046 127
imp 4062 89
all 4063
imp 4064 89
imp 4065 191
= 128 240
imp 4067 89
all 4068
imp 4069 89
+ 668 112
= 4071 765
imp 2596 1272
imp 4073 89
imp 4074 89
imp 1602 4075
imp 4076 89
imp 4077 89
imp 4072 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4070 4092
imp 4093 89
imp 4066 4094
imp 4095 89
imp 4096 191
imp 4065 4097
= 1800 17
imp 4099 89
all 4100
imp 4101 89
imp 4102 191
= 25 661
imp 4104 89
all 4105
imp 4106 89
= 1177 798
imp 1834 1275
imp 4109 89
imp 4110 89
imp 4108 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4107 4125
imp 4126 89
imp 4103 4127
imp 4128 89
imp 4129 191
imp 4102 4130
all 4131
spec 1300 112 1639
spec 4132 17 4133
spec 4098 1 4134
mp 1305 4135 1639
mp 1427 4136 1639
subst 1777 1 0 4137 2041
spec 4098 5 4134
mp 1305 4139 1639
mp 1402 4140 1639
subst 1683 0 1 4138 4141
mp 104 1639 4142
intro 4143
mp 2724 4061 4144
intro 4145
dne 4146
intro 4147
intro 4148
gen 4149
gen 4150
gen 4151
gen 4152
mp 1433 2723 4153
intro 4154
mp 1268 1639 1639
intro 4156
intro 4157
mp 1295 1639 4158
intro 4159
dne 4160
mp 1267 4161 1639
intro 4162
intro 4163
gen 4164
gen 4165
gen 4166
mp 1301 4155 4167
intro 4168
mp 1173 1639 1639
intro 4170
intro 4171
mp 1175 1639 4172
intro 4173
dne 4174
mp 1034 4175 2466
= 2833 112
= 2834 127
* 127 112
* 4179 668
= 4180 240
* 240 127
* 4182 765
= 4183 661
* 661 240
* 4185 798
= 4186 1
= 1 668
= 2448 1050
imp 4189 89
all 4190
imp 4191 89
+ 1055 798
= 17 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4192 4198
imp 4199 89
imp 4200 89
imp 1045 4201
imp 4202 89
imp 4203 89
imp 376 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
= 3072 1960
imp 4213 89
all 4214
imp 4215 89
+ 1965 1036
= 17 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4216 4222
imp 4223 89
imp 4224 89
imp 1957 4225
imp 4226 89
imp 4227 89
imp 376 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
= 740 1960
imp 4237 89
all 4238
imp 4239 89
+ 1965 112
= 17 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4240 4246
imp 4247 89
imp 4248 89
imp 1957 4249
imp 4250 89
imp 4251 89
imp 376 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
= 668 1
imp 4260 4261
imp 4236 4262
= 740 2992
imp 4264 89
all 4265
imp 4266 89
+ 2997 112
= 17 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4267 4273
imp 4274 89
imp 4275 89
imp 2989 4276
imp 4277 89
imp 4278 89
imp 376 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 104
imp 3145 4288
all 4289
spec 1020 1036 1639
spec 4290 661 4291
spec 4263 17 4292
mp 4212 4293 1639
mp 1075 4294 1639
refl 661
law 4296
subst 4188 661 17 4295 4297
* 1 240
* 4299 798
= 4300 112
= 1 661
= 1939 1087
imp 4303 89
all 4304
imp 4305 89
+ 1092 765
= 17 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
imp 4306 4312
imp 4313 89
imp 4314 89
imp 1083 4315
imp 4316 89
imp 4317 89
imp 376 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
= 740 1050
imp 4327 89
all 4328
imp 4329 89
+ 1055 112
= 17 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4330 4336
imp 4337 89
imp 4338 89
imp 1045 4339
imp 4340 89
imp 4341 89
imp 376 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
= 661 1
imp 4350 4351
imp 4212 4352
imp 4260 104
imp 3041 4354
all 4355
spec 1020 798 1639
spec 4356 240 4357
spec 4353 5 4358
mp 4326 4359 1639
mp 1112 4360 1639
refl 240
law 4362
subst 4302 240 5 4361 4363
* 70 798
= 4365 112
= 1 240
= 1023 1323
imp 4368 89
all 4369
imp 4370 89
+ 1328 668
= 17 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 4371 4377
imp 4378 89
imp 4379 89
imp 1320 4380
imp 4381 89
imp 4382 89
imp 376 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
= 1939 1577
imp 4392 89
all 4393
imp 4394 89
+ 1582 765
= 17 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4395 4401
imp 4402 89
imp 4403 89
imp 1574 4404
imp 4405 89
imp 4406 89
imp 376 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
= 740 1577
imp 4416 89
all 4417
imp 4418 89
+ 1582 112
= 17 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4419 4425
imp 4426 89
imp 4427 89
imp 1574 4428
imp 4429 89
imp 4430 89
imp 376 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
= 240 1
imp 4439 4440
imp 4415 4441
= 740 1087
imp 4443 89
all 4444
imp 4445 89
+ 1092 112
= 17 4447
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
imp 4446 4452
imp 4453 89
imp 4454 89
imp 1083 4455
imp 4456 89
imp 4457 89
imp 376 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 104
imp 1112 4467
all 4468
spec 1020 668 1639
spec 4469 127 4470
spec 4442 1 4471
mp 4391 4472 1639
imp 660 400
all 4474
all 4475
* 261 5
s 4477
= 239 4478
imp 4479 89
all 4480
imp 4481 89
* 1 4478
+ 4483 127
= 17 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4482 4489
imp 4490 89
imp 4491 89
imp 4476 4492
imp 4493 89
imp 4494 89
imp 376 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
+ 798 668
= 1035 4504
+ 1 127
+ 1 765
= 4506 4507
= 127 765
imp 4508 4509
+ 1 240
= 4511 13
= 240 5
imp 4512 4513
all 4514
spec 46 112 1639
spec 4515 668 4516
spec 4510 798 4517
+ 1036 127
= 4519 1
+ 1036 765
= 1 4521
refl 4504
law 4523
subst 4522 4504 1036 1639 4524
subst 4520 1036 4504 4525 1639
mp 4505 4518 4526
subst 4503 112 668 4527 1639
mp 2789 4473 4528
refl 127
law 4530
subst 4367 127 1 4529 4531
subst 4366 1 127 4532 1639
subst 4301 5 240 4364 4533
subst 4187 17 661 4298 4534
intro 4535
mp 1148 1639 1639
intro 4537
intro 4538
mp 1150 1639 4539
intro 4540
dne 4541
mp 1148 4536 4542
intro 4543
intro 2690
intro 4545
mp 1150 1639 4546
intro 4547
dne 4548
mp 1146 4544 4549
intro 4550
mp 1151 1639 1639
intro 4552
intro 4553
mp 1153 1639 4554
intro 4555
dne 4556
mp 1151 4551 4557
intro 4558
mp 1112 1639 1639
intro 4560
intro 4561
mp 1153 1639 4562
intro 4563
dne 4564
mp 1112 4559 4565
intro 4566
mp 1154 1639 1639
intro 4568
intro 4569
mp 1156 1639 4570
intro 4571
dne 4572
mp 1154 4567 4573
intro 4574
mp 1075 1639 1639
intro 4576
intro 4577
mp 1156 1639 4578
intro 4579
dne 4580
mp 1075 4575 4581
intro 4582
mp 1157 1639 1639
intro 4584
intro 4585
mp 1159 1639 4586
intro 4587
dne 4588
mp 1157 4583 4589
intro 4590
mp 1037 1639 1639
intro 4592
intro 4593
mp 1159 1639 4594
intro 4595
dne 4596
mp 1037 4591 4597
intro 4598
mp 1160 4599 1639
mp 4184 1639 4600
intro 4601
gen 4602
mp 1162 1639 4603
intro 4604
dne 4605
mp 4181 1639 4606
intro 4607
gen 4608
mp 1165 1639 4609
intro 4610
dne 4611
mp 4178 1639 4612
intro 4613
gen 4614
mp 1168 1639 4615
intro 4616
dne 4617
mp 4177 1639 4618
intro 4619
gen 4620
mp 1171 4176 4621
intro 4622
dne 4623
intro 4624
intro 4625
intro 4626
intro 4627
intro 4628
gen 4629
gen 4630
gen 4631
gen 4632
gen 4633
gen 4634
gen 4635
mp 1263 4169 4636
intro 4637
= 169 1022
imp 4639 89
all 4640
imp 4641 89
imp 4642 400
all 4643
all 4644
s 241
* 4646 5
s 4647
= 239 4648
imp 4649 89
all 4650
imp 4651 89
* 1 4648
+ 4653 127
= 17 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4652 4659
imp 4660 89
imp 4661 89
imp 4645 4662
imp 4663 89
imp 4664 89
imp 376 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
= 740 4648
imp 4674 89
all 4675
imp 4676 89
+ 4653 112
= 17 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4677 4683
imp 4684 89
imp 4685 89
imp 4645 4686
imp 4687 89
imp 4688 89
imp 376 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 104
imp 4673 4698
all 4699
all 4700
imp 1020 4701
all 4702
imp 917 104
imp 1511 4704
all 4705
all 4706
ind 1020
spec 919 1 1639
mp 917 4709 1639
subst 1777 1 51 4710 2041
spec 919 5 1639
mp 1511 4712 1639
subst 1683 51 1 4711 4713
intro 4714
intro 4715
gen 4716
gen 4717
mp 4707 4708 4718
= 17 266
imp 4720 89
imp 1146 4721
imp 4722 89
imp 4723 89
all 4724
= 169 1222
imp 4726 89
all 4727
imp 4728 89
imp 4729 400
all 4730
all 4731
s 848
* 4733 5
s 4734
= 740 4735
imp 4736 89
all 4737
imp 4738 89
* 1 4735
+ 4740 112
= 17 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
imp 4739 4746
imp 4747 89
imp 4748 89
imp 4732 4749
imp 4750 89
imp 4751 89
imp 376 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
= 5 249
imp 4761 89
imp 2283 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4760 4767
spec 988 17 1639
spec 4768 5 4769
mp 4673 4770 1639
= 17 249
imp 4772 89
imp 2283 4773
imp 4774 89
imp 4775 89
all 4776
= 239 4735
imp 4778 89
all 4779
imp 4780 89
+ 4740 127
= 17 4782
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
imp 4781 4787
imp 4788 89
imp 4789 89
imp 4732 4790
imp 4791 89
imp 4792 89
imp 376 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
= 169 1187
imp 4802 89
all 4803
imp 4804 89
imp 4805 400
all 4806
all 4807
s 1022
* 4809 5
s 4810
= 740 4811
imp 4812 89
all 4813
imp 4814 89
* 1 4811
+ 4816 112
= 17 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4815 4822
imp 4823 89
imp 4824 89
imp 4808 4825
imp 4826 89
imp 4827 89
imp 376 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
* 241 1
= 5 4837
imp 4838 89
imp 2620 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4836 4844
spec 988 112 1639
spec 4845 5 4846
mp 4801 4847 1639
* 241 17
= 4849 1
= 1 112
mp 4772 1639 1639
intro 4852
intro 4853
mp 4774 1639 4854
intro 4855
dne 4856
refl 17
law 4858
subst 4851 17 249 4857 4859
= 4849 4837
imp 2620 1683
imp 2131 4862
imp 2522 104
imp 1372 4864
all 4865
spec 4866 5 1639
spec 4863 1 4867
= 112 246
imp 4869 89
imp 2942 4870
mp 2942 1639 1639
intro 4872
intro 4873
mp 4871 1639 4874
intro 4875
dne 4876
mp 2942 4868 4877
mp 2283 1639 1639
intro 4879
intro 4880
mp 4774 1639 4881
intro 4882
dne 4883
mp 2283 4878 4884
refl 246
law 4886
subst 4861 5 1 4885 4887
subst 4850 249 17 4860 4888
mp 4869 1639 1639
intro 4890
intro 4891
mp 4871 1639 4892
intro 4893
dne 4894
subst 1641 246 17 4889 4895
mp 1640 1639 4896
intro 4897
gen 4898
mp 4777 4848 4899
intro 4900
dne 4901
mp 37 1639 4902
intro 4903
gen 4904
mp 4725 4771 4905
intro 4906
dne 4907
intro 4908
intro 4909
gen 4910
gen 4911
intro 4912
gen 4913
mp 4703 4719 4914
mp 1021 4638 4915
intro 4916
imp 944 429
all 4918
imp 991 4919
all 4920
imp 917 429
all 4922
ind 991
spec 420 0 1639
subst 429 51 1 4711 4925
intro 4926
gen 4927
mp 4923 4924 4928
= 5 266
imp 4930 89
imp 1146 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4697 4936
spec 988 5 1639
spec 4937 1 4938
mp 944 4939 1639
subst 1643 5 979 1639 1774
= 416 261
imp 4942 89
all 4943
imp 4944 89
= 416 238
imp 4946 89
all 4947
imp 4948 89
= 416 246
imp 4950 89
all 4951
imp 4952 89
imp 429 4953
imp 4949 4954
spec 436 168 1639
spec 4955 1 4956
spec 420 17 1639
mp 4945 4957 4958
imp 1146 429
spec 4960 1 1639
mp 978 4961 1639
mp 429 4959 4962
subst 429 979 5 4941 4963
intro 4964
mp 980 1639 1639
intro 4966
intro 4967
mp 982 1639 4968
intro 4969
dne 4970
mp 980 4965 4971
intro 4972
mp 978 1639 1639
intro 4974
intro 4975
mp 982 1639 4976
intro 4977
dne 4978
mp 978 4973 4979
intro 4980
mp 983 4981 1639
mp 425 1639 4982
intro 4983
gen 4984
mp 985 4940 4985
intro 4986
dne 4987
intro 4988
gen 4989
intro 4990
gen 4991
mp 4921 4929 4992
mp 992 4917 4993
intro 4994
imp 4725 89
= 112 249
imp 4997 89
imp 2283 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
s 4849
= 7 5004
imp 5005 89
all 5006
imp 5007 89
* 1 5004
+ 5009 5
= 112 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 5008 5015
imp 5016 89
imp 5017 89
all 5018
= 240 300
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 298 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
all 5029
spec 504 5 1639
spec 5030 1 5031
spec 502 112 5032
= 127 4837
imp 5034 89
imp 2620 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
spec 5038 1 1639
= 127 369
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 367 5046
imp 5047 89
= 661 300
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 298 5053
imp 5054 89
= 661 392
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 390 5060
imp 5061 89
imp 5055 5062
imp 1116 5063
all 5064
all 5065
= 169 1121
imp 5067 89
all 5068
imp 5069 89
+ 1126 17
= 127 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5070 5076
imp 5077 89
imp 5078 89
imp 5066 5079
imp 5080 89
imp 5081 89
imp 5048 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
spec 2281 17 1639
* 51 17
s 5089
= 361 5090
imp 5091 89
all 5092
imp 5093 89
* 1 5090
+ 5095 51
= 112 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 5094 5101
imp 5102 89
* 384 127
s 5104
= 383 5105
imp 5106 89
all 5107
imp 5108 89
* 1 5105
+ 5110 381
= 240 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 5109 5116
imp 5117 89
imp 822 5118
imp 948 5119
all 5120
all 5121
imp 5122 5018
imp 5123 89
imp 5124 89
imp 5103 5125
imp 5126 89
spec 5085 5 1639
mp 5103 1639 1639
= 740 1222
imp 5130 89
all 5131
imp 5132 89
= 7 548
imp 5134 89
all 5135
imp 5136 89
* 1 548
+ 5138 5
= 661 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5137 5144
imp 5145 89
+ 4478 1
s 261
* 5148 240
s 5149
= 5147 5150
imp 5151 89
all 5152
imp 5153 89
* 1 5150
+ 5155 4477
= 661 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5154 5161
imp 5162 89
imp 5146 5163
imp 5133 5164
* 384 661
s 5166
= 383 5167
imp 5168 89
all 5169
imp 5170 89
* 1 5167
+ 5172 381
= 668 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5171 5178
imp 5179 89
imp 677 5180
imp 4805 5181
all 5182
spec 5183 5 1639
spec 5165 1 5184
= 2437 1022
imp 5186 89
all 5187
imp 5188 89
= 740 765
imp 5190 89
all 5191
imp 5192 89
= 2975 5
imp 5194 89
all 5195
imp 5196 89
= 740 5
imp 5198 89
all 5199
imp 5200 89
imp 5197 5201
imp 5193 5202
= 239 17
imp 5204 89
all 5205
imp 5206 89
= 239 5
imp 5208 89
all 5209
imp 5210 89
imp 108 5211
imp 5207 5212
all 5213
spec 125 6 1639
spec 5214 661 5215
spec 5203 848 5216
mp 948 5217 1639
spec 102 661 1639
mp 5189 5218 5219
mp 4642 5185 5220
mp 822 5221 1639
intro 5222
intro 5223
gen 5224
gen 5225
mp 5122 1639 5226
mp 5017 5227 1639
intro 5228
mp 5124 5129 5229
intro 5230
mp 5127 5128 5231
intro 5232
mp 5087 5088 5233
intro 5234
mp 2283 1639 5235
+ 953 1
* 4646 17
s 5238
= 5237 5239
imp 5240 89
all 5241
imp 5242 89
* 1 5239
+ 5244 952
= 112 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5243 5250
imp 5251 89
= 239 5239
imp 5253 89
all 5254
imp 5255 89
+ 5244 127
= 112 5257
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
imp 5256 5262
imp 5263 89
* 4733 112
s 5265
= 1046 5266
imp 5267 89
all 5268
imp 5269 89
* 1 5266
+ 5271 240
= 127 5272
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
= 127 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5283 5289
imp 5290 89
imp 5291 1641
imp 5279 5292
* 4809 127
s 5294
= 169 5295
imp 5296 89
all 5297
imp 5298 89
* 1 5295
+ 5300 17
= 240 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5299 5306
imp 5307 89
= 7 5295
imp 5309 89
all 5310
imp 5311 89
+ 5300 5
= 240 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5312 5318
imp 5319 89
imp 5320 104
imp 5308 5321
all 5322
= 169 548
imp 5324 89
all 5325
imp 5326 89
+ 5138 17
= 661 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5327 5333
imp 5334 89
imp 5146 104
imp 5335 5336
all 5337
all 5338
= 668 329
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
imp 327 5344
imp 5345 89
= 668 341
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 340 5351
imp 5352 89
imp 5353 104
imp 5346 5354
all 5355
all 5356
all 5357
spec 354 17 1639
spec 5358 5 5359
spec 5339 238 5360
spec 5323 112 5361
spec 5293 249 5362
mp 5264 5363 1639
= 1046 241
imp 5365 89
all 5366
imp 5367 89
= 1800 848
imp 5369 89
all 5370
imp 5371 89
* 848 112
s 5373
= 7 5374
imp 5375 89
all 5376
imp 5377 89
* 1 5374
+ 5379 5
= 127 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5378 5385
imp 5386 89
+ 1121 1
= 5388 5266
imp 5389 89
all 5390
imp 5391 89
+ 5271 1120
= 127 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5392 5398
imp 5399 89
imp 5387 5400
imp 5372 5401
imp 4642 5119
all 5403
spec 5404 127 1639
spec 5402 1 5405
spec 92 238 1639
mp 5368 5406 5407
mp 5017 5408 1639
mp 5252 5364 5409
mp 4997 5236 5410
intro 5411
mp 5000 5041 5412
intro 5413
mp 5040 1639 5414
intro 5415
gen 5416
mp 5019 5033 5417
intro 5418
dne 5419
intro 5420
mp 932 1639 1639
intro 5422
intro 5423
mp 934 1639 5424
intro 5425
dne 5426
mp 932 5421 5427
intro 5428
mp 855 1639 1639
intro 5430
intro 5431
mp 934 1639 5432
intro 5433
dne 5434
mp 855 5429 5435
intro 5436
mp 935 1639 1639
intro 5438
intro 5439
mp 937 1639 5440
intro 5441
dne 5442
mp 935 5437 5443
intro 5444
mp 376 1639 1639
intro 5446
intro 5447
mp 937 1639 5448
intro 5449
dne 5450
mp 376 5445 5451
intro 5452
mp 938 5453 1639
mp 5003 1639 5454
intro 5455
gen 5456
mp 940 1639 5457
intro 5458
dne 5459
mp 4996 1639 5460
intro 5461
gen 5462
mp 943 1639 5463
intro 5464
dne 5465
intro 5466
gen 5467
gen 5468
mp 989 4995 5469
intro 5470
= 5 51
= 17 51
= 239 5090
imp 5474 89
all 5475
imp 5476 89
+ 5095 127
= 112 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5477 5483
imp 5484 89
= 7 5090
imp 5486 89
all 5487
imp 5488 89
+ 5095 5
= 112 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5489 5495
imp 5496 89
= 112 1
imp 5497 5498
imp 5485 5499
* 51 112
s 5501
= 169 5502
imp 5503 89
all 5504
imp 5505 89
* 1 5502
+ 5507 17
= 127 5508
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 5506 5513
imp 5514 89
= 7 5502
imp 5516 89
all 5517
imp 5518 89
+ 5507 5
= 127 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5519 5525
imp 5526 89
imp 5527 104
imp 5515 5528
all 5529
= 661 329
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 327 5535
imp 5536 89
= 661 341
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 340 5542
imp 5543 89
imp 5544 104
imp 5537 5545
all 5546
all 5547
all 5548
spec 354 5 1639
spec 5549 1 5550
spec 352 0 5551
spec 5530 17 5552
spec 5500 51 5553
mp 905 5554 1639
mp 376 5555 1639
intro 5556
mp 905 1639 1639
intro 5558
intro 5559
mp 907 1639 5560
intro 5561
dne 5562
mp 905 5557 5563
intro 5564
mp 403 1639 1639
intro 5566
intro 5567
mp 907 1639 5568
intro 5569
dne 5570
mp 403 5565 5571
intro 5572
mp 908 1639 1639
intro 5574
intro 5575
mp 910 1639 5576
intro 5577
dne 5578
mp 908 5573 5579
intro 5580
mp 910 1639 5448
intro 5582
dne 5583
mp 376 5581 5584
intro 5585
mp 911 5586 1639
mp 5473 1639 5587
intro 5588
gen 5589
mp 913 1639 5590
intro 5591
dne 5592
mp 5472 1639 5593
intro 5594
gen 5595
mp 916 1639 5596
intro 5597
dne 5598
intro 5599
gen 5600
mp 920 5471 5601
intro 5602
imp 944 89
all 5604
imp 5605 89
imp 892 5606
all 5607
imp 917 89
all 5609
imp 5610 89
ind 892
spec 5609 51 1639
mp 415 5613 1639
intro 5614
mp 5611 5612 5615
imp 4697 89
all 5617
imp 5618 89
spec 5617 58 1639
* 241 112
s 5621
+ 5622 1
= 5623 4648
imp 5624 89
all 5625
imp 5626 89
+ 4653 5621
= 17 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
imp 5627 5633
imp 5634 89
imp 5635 89
imp 4645 5636
imp 5637 89
imp 5638 89
imp 376 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 978 5647
spec 888 5 1639
spec 5648 1 5649
mp 847 5650 1639
mp 886 5620 5651
intro 5652
mp 5619 1639 5653
intro 5654
gen 5655
mp 891 1639 5656
intro 5657
dne 5658
intro 5659
gen 5660
mp 5608 5616 5661
mp 893 5603 5662
intro 5663
* 241 127
s 5665
+ 5666 1
= 5667 4648
imp 5668 89
all 5669
imp 5670 89
+ 4653 5665
= 17 5672
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 5671 5677
imp 5678 89
imp 5679 89
imp 4645 5680
imp 5681 89
imp 5682 89
imp 376 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
* 848 240
s 5692
+ 5693 1
= 5694 4735
imp 5695 89
all 5696
imp 5697 89
+ 4740 5692
= 17 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 5698 5704
imp 5705 89
imp 5706 89
imp 4732 5707
imp 5708 89
imp 5709 89
imp 376 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
= 7 545
imp 5719 89
all 5720
imp 5721 89
* 1 545
+ 5723 5
= 661 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5722 5729
imp 5730 89
imp 5731 307
imp 4729 5732
all 5733
all 5734
imp 5735 89
imp 5706 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 677 307
imp 4805 5744
all 5745
all 5746
imp 5747 89
imp 4824 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
* 261 17
= 798 767
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 764 5762
imp 5763 89
imp 5764 307
imp 758 5765
all 5766
all 5767
imp 5768 89
imp 754 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
all 5777
all 5778
spec 790 5 1639
spec 5779 1 5780
spec 788 261 5781
spec 5756 5757 5782
* 1022 661
s 5784
+ 5785 1
= 5786 4811
imp 5787 89
all 5788
imp 5789 89
+ 4816 5784
= 17 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5790 5796
imp 5797 89
imp 5798 89
imp 4808 5799
imp 5800 89
imp 5801 89
imp 376 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
= 169 1321
imp 5811 89
all 5812
imp 5813 89
imp 5814 400
all 5815
all 5816
* 1222 668
s 5818
+ 5819 1
s 1222
* 5821 5
s 5822
= 5820 5823
imp 5824 89
all 5825
imp 5826 89
* 1 5823
+ 5828 5818
= 17 5829
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
imp 5827 5834
imp 5835 89
imp 5836 89
imp 5817 5837
imp 5838 89
imp 5839 89
imp 376 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
= 112 369
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 367 5853
imp 5854 89
= 240 392
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 390 5860
imp 5861 89
imp 5026 5862
imp 4805 5863
all 5864
all 5865
= 112 5791
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5790 5871
imp 5872 89
imp 5873 89
imp 5866 5874
imp 5875 89
imp 5876 89
imp 5855 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
spec 5846 5 1639
spec 5880 1 1639
= 361 5502
imp 5885 89
all 5886
imp 5887 89
+ 5507 51
= 127 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5888 5894
imp 5895 89
= 416 848
imp 5897 89
all 5898
imp 5899 89
= 416 1022
imp 5901 89
all 5902
imp 5903 89
* 51 127
s 5905
= 7 5906
imp 5907 89
all 5908
imp 5909 89
* 1 5906
+ 5911 5
= 240 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 5910 5917
imp 5918 89
imp 5919 5497
imp 5904 5920
spec 5734 0 1639
spec 5921 51 5922
spec 420 240 1639
mp 5900 5923 5924
mp 5896 5925 1639
mp 376 1639 5926
= 5 668
imp 5928 89
* 384 240
s 5930
= 383 5931
imp 5932 89
all 5933
imp 5934 89
* 1 5931
+ 5936 381
= 661 5937
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 5935 5942
imp 5943 89
+ 384 1
= 5945 1222
imp 5946 89
all 5947
imp 5948 89
+ 5148 1
= 5950 1187
imp 5951 89
all 5952
imp 5953 89
* 5148 661
s 5955
= 7 5956
imp 5957 89
all 5958
imp 5959 89
* 1 5956
+ 5961 5
= 668 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5960 5967
imp 5968 89
* 5148 127
s 5970
= 7 5971
imp 5972 89
all 5973
imp 5974 89
* 1 5971
+ 5976 5
= 240 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5975 5982
imp 5983 89
imp 5969 5984
imp 5954 5985
imp 774 5731
imp 5814 5987
all 5988
spec 5989 6 1639
spec 5986 58 5990
= 5950 6
imp 5992 89
all 5993
imp 5994 89
imp 5201 5995
spec 175 6 1639
spec 5996 668 5997
mp 1116 5998 1639
mp 5949 5991 5999
= 740 798
imp 6001 89
all 6002
imp 6003 89
* 261 661
s 6005
= 7 6006
imp 6007 89
all 6008
imp 6009 89
* 1 6006
+ 6011 5
= 668 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 6010 6017
imp 6018 89
= 5147 5956
imp 6020 89
all 6021
imp 6022 89
+ 5961 4477
= 668 6024
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 6023 6029
imp 6030 89
imp 6019 6031
imp 6004 6032
* 384 668
s 6034
= 383 6035
imp 6036 89
all 6037
imp 6038 89
* 1 6035
+ 6040 381
= 765 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 6039 6046
imp 6047 89
imp 774 6048
imp 1218 6049
all 6050
spec 6051 5 1639
spec 6033 1 6052
mp 1116 6053 1639
all 5989
= 169 1575
imp 6056 89
all 6057
imp 6058 89
imp 6059 808
all 6060
all 6061
= 740 1187
imp 6063 89
all 6064
imp 6065 89
imp 348 6019
imp 6066 6067
imp 6062 6068
= 169 1085
imp 6070 89
all 6071
imp 6072 89
* 168 798
s 6074
= 7 6075
imp 6076 89
all 6077
imp 6078 89
* 1 6075
+ 6080 5
= 1036 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6079 6086
imp 6087 89
imp 6088 774
imp 6073 6089
all 6090
all 6091
imp 5731 774
imp 5814 6093
imp 6092 6094
all 6095
* 168 1036
s 6097
= 7 6098
imp 6099 89
all 6100
imp 6101 89
* 1 6098
+ 6103 5
= 1179 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6102 6109
imp 6110 89
imp 6111 807
imp 660 6112
all 6113
all 6114
imp 677 807
imp 815 6116
imp 6115 6117
all 6118
all 6119
* 168 1179
s 6121
= 7 6122
imp 6123 89
all 6124
imp 6125 89
* 1 6122
+ 6127 5
= 1084 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6126 6133
imp 6134 89
= 1036 670
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 667 6140
imp 6141 89
imp 6135 6142
imp 660 6143
all 6144
all 6145
= 765 718
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 716 6151
imp 6152 89
imp 6153 6088
imp 815 6154
imp 6146 6155
all 6156
all 6157
all 6158
* 168 1084
s 6160
= 7 6161
imp 6162 89
all 6163
imp 6164 89
* 1 6161
+ 6166 5
= 1047 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6165 6172
imp 6173 89
imp 6174 677
imp 660 6175
all 6176
all 6177
imp 822 6111
imp 815 6179
imp 6178 6180
all 6181
all 6182
all 6183
all 6184
= 1076 800
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 797 6190
imp 6191 89
imp 6192 677
imp 660 6193
all 6194
all 6195
= 1084 670
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 667 6201
imp 6202 89
imp 822 6203
imp 815 6204
imp 6196 6205
all 6206
all 6207
all 6208
all 6209
all 6210
spec 831 240 1639
spec 6211 127 6212
spec 6185 112 6213
spec 6159 17 6214
spec 6120 1022 6215
spec 6096 5 6216
spec 6069 1 6217
mp 6055 6218 1639
mp 4729 6219 1639
mp 307 6220 1639
mp 5731 6054 6221
mp 5944 6000 6222
intro 6223
= 25 765
imp 6225 89
all 6226
imp 6227 89
imp 1683 89
imp 6229 5201
imp 121 6230
spec 210 5 1639
spec 6231 668 6232
= 740 6
imp 6234 89
all 6235
imp 6236 89
imp 6237 121
spec 452 5 1639
spec 6238 668 6239
mp 4729 6240 1639
mp 6228 6233 6241
mp 5929 6242 1639
mp 1116 6224 6243
mp 399 1639 6244
intro 6245
* 6 17
s 6247
+ 6248 1
s 6
* 6250 127
s 6251
= 6249 6252
imp 6253 89
all 6254
imp 6255 89
* 1 6252
+ 6257 6247
= 240 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 6256 6263
imp 6264 89
subst 1643 5 668 1639 1774
+ 1189 1
s 1187
* 6268 127
s 6269
= 6267 6270
imp 6271 89
all 6272
imp 6273 89
* 1 6270
+ 6275 1188
= 240 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 6274 6281
imp 6282 89
* 1222 112
s 6284
= 7 6285
imp 6286 89
all 6287
imp 6288 89
* 1 6285
+ 6290 5
= 127 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6289 6296
imp 6297 89
= 1023 6285
imp 6299 89
all 6300
imp 6301 89
+ 6290 668
= 127 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6302 6308
imp 6309 89
* 1187 127
s 6311
= 1939 6312
imp 6313 89
all 6314
imp 6315 89
* 1 6312
+ 6317 765
= 240 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6316 6323
imp 6324 89
= 7 6312
imp 6326 89
all 6327
imp 6328 89
+ 6317 5
= 240 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6329 6335
imp 6336 89
imp 6337 4261
imp 6325 6338
* 1321 240
s 6340
= 169 6341
imp 6342 89
all 6343
imp 6344 89
* 1 6341
+ 6346 17
= 661 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6345 6352
imp 6353 89
= 7 6341
imp 6355 89
all 6356
imp 6357 89
+ 6346 5
= 661 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6358 6364
imp 6365 89
imp 6366 104
imp 6354 6367
all 6368
= 169 6006
imp 6370 89
all 6371
imp 6372 89
+ 6011 17
= 668 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6373 6379
imp 6380 89
imp 6019 104
imp 6381 6382
all 6383
all 6384
= 765 329
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 327 6390
imp 6391 89
= 765 341
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 340 6397
imp 6398 89
imp 6399 104
imp 6392 6400
all 6401
all 6402
all 6403
spec 354 112 1639
spec 6404 17 6405
spec 6385 668 6406
spec 6369 661 6407
spec 6339 1 6408
* 1222 240
s 6410
= 1023 6411
imp 6412 89
all 6413
imp 6414 89
* 1 6411
+ 6416 668
= 661 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6415 6422
imp 6423 89
= 1939 1222
imp 6425 89
all 6426
imp 6427 89
= 2448 1187
imp 6429 89
all 6430
imp 6431 89
* 1187 661
s 6433
= 7 6434
imp 6435 89
all 6436
imp 6437 89
* 1 6434
+ 6439 5
= 668 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6438 6445
imp 6446 89
imp 6447 6337
imp 6432 6448
spec 5989 668 1639
spec 6449 661 6450
spec 92 1022 1639
mp 6428 6451 6452
mp 6424 6453 1639
mp 6310 6409 6454
= 169 589
imp 6456 89
all 6457
imp 6458 89
* 1 589
+ 6460 17
= 240 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 6459 6466
imp 6467 89
subst 6468 5 668 1639 1639
mp 6298 6455 6469
subst 6283 661 1 6470 1639
subst 6265 668 5 6266 6471
mp 399 1639 6472
intro 6473
mp 5929 6246 6474
intro 6475
dne 6476
intro 6477
intro 6478
gen 6479
gen 6480
mp 4732 1639 6481
mp 5706 6482 1639
intro 6483
mp 5709 5927 6484
intro 6485
mp 5712 5884 6486
intro 6487
mp 5882 5883 6488
intro 6489
intro 6490
mp 5735 1639 1639
intro 6492
intro 6493
mp 5737 1639 6494
intro 6495
dne 6496
mp 5735 6491 6497
intro 6498
mp 5706 1639 1639
intro 6500
intro 6501
mp 5737 1639 6502
intro 6503
dne 6504
mp 5706 6499 6505
intro 6506
mp 5738 6507 1639
mp 5848 1639 6508
intro 6509
gen 6510
mp 5740 1639 6511
intro 6512
dne 6513
mp 5810 1639 6514
intro 6515
gen 6516
mp 5743 5783 6517
intro 6518
dne 6519
intro 6520
mp 754 1639 1639
intro 6522
intro 6523
mp 837 1639 6524
intro 6525
dne 6526
mp 754 6521 6527
intro 6528
mp 835 1639 1639
intro 6530
intro 6531
mp 837 1639 6532
intro 6533
dne 6534
mp 835 6529 6535
intro 6536
mp 838 1639 1639
intro 6538
intro 6539
mp 840 1639 6540
intro 6541
dne 6542
mp 838 6537 6543
intro 6544
mp 840 1639 5448
intro 6546
dne 6547
mp 376 6545 6548
intro 6549
mp 841 6550 1639
mp 5718 1639 6551
intro 6552
gen 6553
mp 843 1639 6554
intro 6555
dne 6556
mp 5691 1639 6557
intro 6558
gen 6559
mp 846 1639 6560
intro 6561
dne 6562
intro 6563
gen 6564
gen 6565
mp 889 5664 6566
intro 6567
* 261 668
s 6569
= 7 6570
imp 6571 89
all 6572
imp 6573 89
* 1 6570
+ 6575 5
= 765 6576
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
imp 6574 6581
imp 6582 89
imp 6583 89
all 6584
imp 807 89
all 6586
imp 6587 89
= 1036 300
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 298 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
all 6598
spec 504 661 1639
spec 6599 240 6600
spec 6588 5 6601
= 169 6570
imp 6603 89
all 6604
imp 6605 89
+ 6575 17
= 765 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6606 6612
imp 6613 89
* 238 765
s 6615
= 7 6616
imp 6617 89
all 6618
imp 6619 89
* 1 6616
+ 6621 5
= 798 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6620 6627
imp 6628 89
* 238 661
s 6630
= 169 6631
imp 6632 89
all 6633
imp 6634 89
* 1 6631
+ 6636 17
= 668 6637
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 6635 6642
imp 6643 89
= 7 6631
imp 6645 89
all 6646
imp 6647 89
+ 6636 5
= 668 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6648 6654
imp 6655 89
imp 6656 104
imp 6644 6657
* 241 668
s 6659
= 169 6660
imp 6661 89
all 6662
imp 6663 89
* 1 6660
+ 6665 17
= 765 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6664 6671
imp 6672 89
= 7 6660
imp 6674 89
all 6675
imp 6676 89
+ 6665 5
= 765 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6677 6683
imp 6684 89
imp 6685 104
imp 6673 6686
all 6687
* 261 765
s 6689
= 169 6690
imp 6691 89
all 6692
imp 6693 89
* 1 6690
+ 6695 17
= 798 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6694 6701
imp 6702 89
= 7 6690
imp 6704 89
all 6705
imp 6706 89
+ 6695 5
= 798 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6707 6713
imp 6714 89
imp 6715 104
imp 6703 6716
all 6717
all 6718
= 1036 329
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 327 6724
imp 6725 89
= 1036 341
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 340 6731
imp 6732 89
imp 6733 104
imp 6726 6734
all 6735
all 6736
all 6737
spec 354 240 1639
spec 6738 127 6739
spec 6719 17 6740
spec 6688 1 6741
spec 6658 5 6742
= 740 127
imp 6744 89
all 6745
imp 6746 89
= 239 240
imp 6748 89
all 6749
imp 6750 89
imp 6629 6656
imp 6751 6752
imp 758 6089
all 6754
spec 6755 17 1639
spec 6753 1 6756
mp 6747 6757 1639
mp 6583 6758 1639
mp 5146 6743 6759
mp 5335 6760 1639
subst 6629 1 5 6761 1639
mp 6614 1639 6762
intro 6763
gen 6764
mp 6585 6602 6765
intro 6766
dne 6767
intro 6768
intro 6769
intro 6770
gen 6771
gen 6772
gen 6773
gen 6774
gen 6775
gen 6776
gen 6777
mp 832 6568 6778
intro 6779
imp 532 468
imp 429 6781
all 6782
+ 240 17
+ 6784 1
= 6785 5
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6783 6790
imp 6791 89
imp 6792 89
imp 429 6793
imp 6794 89
imp 6795 89
all 6796
+ 1312 1
= 6798 5
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 471 6803
imp 6804 89
imp 6805 89
imp 429 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
spec 481 113 1639
spec 6811 5 6812
imp 807 307
imp 948 6814
all 6815
all 6816
imp 6817 89
imp 1004 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 774 725
imp 758 6827
all 6828
all 6829
imp 6830 89
all 6831
+ 240 1
= 6833 5
imp 6834 89
all 6835
imp 6836 89
imp 2733 468
imp 429 6838
all 6839
= 1030 5
imp 6841 89
all 6842
imp 6843 89
imp 807 725
imp 948 6845
all 6846
all 6847
imp 6848 89
all 6849
imp 6850 89
imp 6844 6851
imp 6840 6852
imp 429 6853
imp 6088 725
imp 660 6855
all 6856
all 6857
imp 6858 89
all 6859
imp 6860 89
imp 2441 6861
imp 471 6862
imp 429 6863
all 6864
= 1179 670
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 667 6870
imp 6871 89
imp 6872 725
imp 660 6873
all 6874
all 6875
imp 6876 89
all 6877
imp 6878 89
imp 5197 6879
imp 471 6880
imp 429 6881
all 6882
all 6883
spec 738 127 1639
spec 6884 112 6885
spec 6865 17 6886
spec 6854 1 6887
mp 429 6888 1639
mp 6783 6889 1639
= 6833 6784
imp 6891 89
all 6892
imp 6893 89
= 1030 1312
imp 6895 89
all 6896
imp 6897 89
imp 6802 6844
imp 6898 6899
= 2437 17
imp 6901 89
all 6902
imp 6903 89
imp 108 2441
imp 6904 6905
all 6906
+ 127 5
spec 125 127 1639
spec 6907 6908 6909
spec 6900 1 6910
= 6908 6908
spec 6892 5 1639
refl 6908
law 6914
mp 6912 6913 6915
intro 6916
mp 6894 6911 6917
mp 6789 6918 1639
mp 6837 6890 6919
imp 6088 307
imp 1116 6921
all 6922
all 6923
imp 6924 89
imp 2208 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
= 239 5622
imp 6934 89
all 6935
imp 6936 89
* 1 5622
+ 6938 127
= 5 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 6937 6944
imp 6945 89
= 127 5724
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 5722 6951
imp 6952 89
= 112 5724
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 5722 6958
imp 6959 89
imp 6953 6960
imp 948 6961
all 6962
all 6963
imp 6964 89
imp 6946 6965
imp 6966 89
imp 6967 89
all 6968
imp 2733 580
imp 429 6970
all 6971
= 8 661
imp 6973 89
all 6974
imp 6975 89
imp 6976 646
imp 429 6977
all 6978
* 848 127
s 6980
= 169 6981
imp 6982 89
all 6983
imp 6984 89
* 1 6981
+ 6986 17
= 5 6987
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 6985 6992
imp 6993 89
= 240 670
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 667 6999
imp 7000 89
imp 7001 684
imp 1116 7002
all 7003
all 7004
imp 7005 89
imp 6994 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 464 7011
imp 6979 7012
imp 642 7013
imp 464 536
imp 429 7015
all 7016
= 5 5328
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 5327 7022
imp 7023 89
= 661 767
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 764 7029
imp 7030 89
= 112 767
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 764 7036
imp 7037 89
imp 7031 7038
imp 660 7039
all 7040
all 7041
imp 7042 89
imp 7024 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 532 7048
imp 7017 7049
imp 528 7050
all 7051
spec 700 1 1639
spec 699 5 7053
spec 7052 112 7054
spec 7014 17 7055
mp 425 7056 1639
mp 6972 7057 1639
= 6798 17
imp 7059 89
all 7060
imp 7061 89
= 113 1312
imp 7063 89
all 7064
imp 7065 89
= 128 2967
imp 7067 89
all 7068
imp 7069 89
+ 2967 1
= 7071 5
imp 7072 89
all 7073
imp 7074 89
imp 7075 710
imp 7070 7076
= 6833 17
imp 7078 89
all 7079
imp 7080 89
imp 108 6837
imp 7081 7082
all 7083
spec 125 17 1639
spec 7084 6784 7085
spec 7077 5 7086
+ 17 240
= 7088 6784
spec 7064 240 1639
+ 1 112
= 113 7091
spec 15 17 1639
spec 7092 240 7093
mp 7089 7090 7094
intro 7095
mp 7066 7087 7096
mp 7062 7097 1639
mp 117 7058 7098
= 1800 1462
imp 7100 89
all 7101
imp 7102 89
+ 1467 661
= 17 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7103 7109
imp 7110 89
imp 6111 307
imp 1457 7112
all 7113
all 7114
imp 7115 89
imp 7111 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
spec 7122 1 1639
imp 807 6960
imp 948 7126
all 7127
all 7128
imp 7129 89
imp 6946 7130
imp 7131 89
spec 6928 17 1639
mp 6946 1639 1639
= 240 6012
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
imp 6010 7139
imp 7140 89
= 127 6012
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 6010 7146
imp 7147 89
imp 7141 7148
imp 5193 7149
= 240 767
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 764 7155
imp 7156 89
imp 7031 7157
imp 1457 7158
all 7159
spec 7160 5 1639
spec 7150 1 7161
mp 948 7162 1639
imp 1742 7141
imp 5193 7164
imp 6111 7031
imp 1457 7166
all 7167
spec 7168 5 1639
spec 7165 1 7169
mp 948 7170 1639
mp 807 7171 1639
mp 6953 7163 7172
intro 7173
intro 7174
gen 7175
gen 7176
mp 7129 7134 7177
intro 7178
mp 7132 7133 7179
intro 7180
mp 6930 7125 7181
intro 7182
intro 7183
mp 6964 1639 1639
intro 7185
intro 7186
mp 6966 1639 7187
intro 7188
dne 7189
mp 6964 7184 7190
intro 7191
intro 7134
intro 7193
mp 6966 1639 7194
intro 7195
dne 7196
mp 6946 7192 7197
intro 7198
mp 6967 7199 1639
mp 7124 1639 7200
intro 7201
gen 7202
mp 6969 7099 7203
intro 7204
dne 7205
mp 6933 1639 7206
intro 7207
gen 7208
mp 6832 6920 7209
intro 7210
dne 7211
intro 7212
mp 6789 1639 1639
intro 7214
intro 7215
mp 6791 1639 7216
intro 7217
dne 7218
mp 6789 7213 7219
intro 7220
mp 6783 1639 1639
intro 7222
intro 7223
mp 6791 1639 7224
intro 7225
dne 7226
mp 6783 7221 7227
intro 7228
mp 6792 1639 1639
intro 7230
intro 7231
mp 6794 1639 7232
intro 7233
dne 7234
mp 6792 7229 7235
intro 7236
mp 429 1639 1639
intro 7238
intro 7239
mp 6794 1639 7240
intro 7241
dne 7242
mp 429 7237 7243
intro 7244
mp 6795 7245 1639
mp 6826 1639 7246
intro 7247
gen 7248
mp 6797 6813 7249
intro 7250
dne 7251
gen 7252
gen 7253
gen 7254
gen 7255
mp 791 6780 7256
intro 7257
= 169 127
imp 7259 89
all 7260
imp 7261 89
imp 774 6960
imp 7262 7263
all 7264
all 7265
imp 7266 89
all 7267
imp 7268 89
imp 464 7269
all 7270
= 25 17
imp 7272 89
all 7273
imp 7274 89
spec 7270 5 1639
spec 92 5 1639
mp 7275 7276 7277
intro 7278
= 169 238
imp 7280 89
all 7281
imp 7282 89
imp 7283 7263
all 7284
all 7285
imp 7286 89
all 7287
imp 7288 89
imp 587 7289
imp 7270 7290
all 7291
imp 380 726
all 7293
all 7294
imp 7295 89
all 7296
imp 7297 89
imp 2106 7298
ind 7270
= 0 300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 298 7305
imp 7306 89
imp 5731 7307
imp 380 7308
all 7309
all 7310
spec 7296 0 1639
= 169 17
imp 7313 89
all 7314
imp 7315 89
spec 181 5 1639
imp 97 5201
imp 2163 7318
spec 5214 0 5215
spec 7319 5 7320
mp 380 7321 1639
spec 97 5 1639
mp 2106 7322 7323
mp 7316 7317 7324
intro 7325
dne 7326
intro 7327
intro 7328
gen 7329
gen 7330
mp 7311 7312 7331
intro 7332
intro 7333
mp 7299 7300 7334
mp 464 1639 1639
= 169 241
imp 7337 89
all 7338
imp 7339 89
imp 807 684
imp 7340 7341
all 7342
all 7343
imp 7344 89
all 7345
imp 7346 89
imp 6019 89
all 7348
imp 774 89
all 7350
imp 7351 89
= 798 300
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 298 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
all 7362
spec 504 240 1639
spec 7363 127 7364
spec 7352 5 7365
imp 6088 7038
imp 852 7367
all 7368
all 7369
imp 7370 89
all 7371
imp 7372 89
* 238 240
s 7374
= 169 7375
imp 7376 89
all 7377
imp 7378 89
* 1 7375
+ 7380 17
= 5 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 7379 7386
imp 7387 89
imp 7157 7038
imp 758 7389
all 7390
all 7391
imp 7392 89
imp 7388 7393
imp 7394 89
imp 7395 89
all 7396
= 416 240
imp 7398 89
all 7399
imp 7400 89
= 59 661
imp 7402 89
all 7403
imp 7404 89
imp 2733 7405
imp 429 7406
all 7407
* 241 661
s 7409
= 169 7410
imp 7411 89
all 7412
imp 7413 89
* 1 7410
+ 7415 17
= 5 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 7414 7421
imp 7422 89
= 661 800
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
imp 797 7428
imp 7429 89
= 112 800
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 797 7435
imp 7436 89
imp 7430 7437
imp 948 7438
all 7439
all 7440
imp 7441 89
imp 7423 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 2733 7447
imp 7408 7448
imp 7401 7449
= 416 661
imp 7451 89
all 7452
imp 7453 89
= 59 668
imp 7455 89
all 7456
imp 7457 89
imp 464 7458
imp 429 7459
all 7460
= 5 6607
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
imp 6606 7466
imp 7467 89
= 668 6081
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
imp 6079 7473
imp 7474 89
= 112 6081
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 6079 7480
imp 7481 89
imp 7475 7482
imp 660 7483
all 7484
all 7485
imp 7486 89
imp 7468 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 6976 7492
imp 7461 7493
imp 7454 7494
all 7495
= 765 670
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 667 7501
imp 7502 89
imp 7503 684
imp 660 7504
all 7505
all 7506
imp 7507 89
imp 656 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 464 7513
imp 649 7514
imp 642 7515
all 7516
all 7517
spec 700 5 1639
spec 7518 112 7519
spec 7496 17 7520
spec 7450 1 7521
mp 528 7522 1639
= 8 668
imp 7524 89
all 7525
imp 7526 89
imp 7527 7405
imp 429 7528
spec 7529 1 1639
mp 429 7530 1639
= 128 661
imp 7532 89
all 7533
imp 7534 89
= 25 240
imp 7536 89
all 7537
imp 7538 89
imp 6837 108
imp 7539 7540
spec 125 1 1639
spec 124 112 7542
spec 7541 240 7543
mp 532 7544 1639
mp 7535 7545 1639
mp 6976 7531 7546
intro 7547
intro 7548
gen 7549
mp 539 7523 7550
= 2437 127
imp 7552 89
all 7553
imp 7554 89
imp 5197 108
imp 6228 7556
spec 124 661 7542
spec 7557 112 7558
* 238 668
s 7560
= 7 7561
imp 7562 89
all 7563
imp 7564 89
* 1 7561
+ 7566 5
= 765 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7565 7572
imp 7573 89
= 8 765
imp 7575 89
all 7576
imp 7577 89
imp 7574 7578
= 8 798
imp 7580 89
all 7581
imp 7582 89
imp 807 7583
all 7584
= 8 1036
imp 7586 89
all 7587
imp 7588 89
imp 6595 7589
all 7590
all 7591
spec 705 661 1639
spec 7592 240 7593
spec 7585 17 7594
spec 7579 1 7595
mp 6019 7596 1639
mp 7527 7559 7597
mp 7555 7598 1639
mp 532 7551 7599
imp 6111 7437
imp 4642 7601
all 7602
all 7603
imp 7604 89
all 7605
imp 7606 89
spec 7605 1 1639
= 5 240
imp 7609 89
= 740 668
imp 7611 89
all 7612
imp 7613 89
= 661 6708
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 6707 7619
imp 7620 89
= 127 6708
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 6707 7626
imp 7627 89
imp 7621 7628
imp 7614 7629
= 240 6081
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 6079 7635
imp 7636 89
imp 7475 7637
imp 1116 7638
all 7639
spec 7640 5 1639
spec 7630 1 7641
mp 758 7642 1639
* 261 1036
s 7644
= 7 7645
imp 7646 89
all 7647
imp 7648 89
* 1 7645
+ 7650 5
= 1179 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7649 7656
imp 7657 89
imp 7658 7621
imp 7614 7659
imp 6135 7475
imp 1116 7661
all 7662
spec 7663 5 1639
spec 7660 1 7664
mp 758 7665 1639
mp 6088 7666 1639
mp 7157 7643 7667
intro 7668
spec 6231 240 6232
spec 6238 240 6239
mp 852 7671 1639
mp 4107 7670 7672
mp 7610 7673 1639
mp 758 7669 7674
mp 7038 1639 7675
intro 7676
* 6 765
s 7678
= 169 7679
imp 7680 89
all 7681
imp 7682 89
* 1 7679
+ 7684 17
= 127 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7683 7690
imp 7691 89
subst 1643 5 240 1639 1774
* 848 798
s 7694
= 7 7695
imp 7696 89
all 7697
imp 7698 89
* 1 7695
+ 7700 5
= 1036 7701
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 7699 7706
imp 7707 89
* 1022 765
s 7709
= 7 7710
imp 7711 89
all 7712
imp 7713 89
* 1 7710
+ 7715 5
= 127 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7714 7721
imp 7722 89
= 239 7695
imp 7724 89
all 7725
imp 7726 89
+ 7700 127
= 1036 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 7727 7733
imp 7734 89
* 1022 1036
s 7736
= 1046 7737
imp 7738 89
all 7739
imp 7740 89
* 1 7737
+ 7742 240
= 1179 7743
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
imp 7741 7748
imp 7749 89
= 7 7737
imp 7751 89
all 7752
imp 7753 89
+ 7742 5
= 1179 7755
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7754 7760
imp 7761 89
imp 7762 1641
imp 7750 7763
* 1222 1179
s 7765
= 169 7766
imp 7767 89
all 7768
imp 7769 89
* 1 7766
+ 7771 17
= 1084 7772
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 7770 7777
imp 7778 89
= 7 7766
imp 7780 89
all 7781
imp 7782 89
+ 7771 5
= 1084 7784
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 7783 7789
imp 7790 89
imp 7791 104
imp 7779 7792
all 7793
* 261 1084
s 7795
= 169 7796
imp 7797 89
all 7798
imp 7799 89
* 1 7796
+ 7801 17
= 1047 7802
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 7800 7807
imp 7808 89
= 7 7796
imp 7810 89
all 7811
imp 7812 89
+ 7801 5
= 1047 7814
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
imp 7813 7819
imp 7820 89
imp 7821 104
imp 7809 7822
all 7823
all 7824
= 1076 329
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 327 7830
imp 7831 89
= 1076 341
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 340 7837
imp 7838 89
imp 7839 104
imp 7832 7840
all 7841
all 7842
all 7843
spec 354 798 1639
spec 7844 765 7845
spec 7825 240 7846
spec 7794 112 7847
spec 7764 1 7848
mp 7735 7849 1639
mp 7708 7850 1639
subst 7723 112 1 7851 1639
intro 7852
* 6 1036
s 7854
= 169 7855
imp 7856 89
all 7857
imp 7858 89
* 1 7855
+ 7860 17
= 1179 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7859 7866
imp 7867 89
subst 4302 240 5 7693 4363
subst 7868 5 240 7869 1639
mp 7708 7853 7870
subst 7692 240 5 7693 7871
mp 7038 1639 7872
intro 7873
mp 7610 7677 7874
intro 7875
dne 7876
intro 7877
intro 7878
gen 7879
gen 7880
mp 7370 7608 7881
intro 7882
intro 7883
mp 7392 1639 1639
intro 7885
intro 7886
mp 7394 1639 7887
intro 7888
dne 7889
mp 7392 7884 7890
intro 7891
mp 7388 1639 1639
intro 7893
intro 7894
mp 7394 1639 7895
intro 7896
dne 7897
mp 7388 7892 7898
intro 7899
mp 7395 7900 1639
mp 7607 1639 7901
intro 7902
gen 7903
mp 7397 7600 7904
intro 7905
dne 7906
mp 7373 1639 7907
intro 7908
gen 7909
mp 7349 7366 7910
intro 7911
dne 7912
mp 7347 1639 7913
intro 7914
gen 7915
mp 7268 7336 7916
intro 7917
dne 7918
intro 7919
= 25 168
imp 7921 89
all 7922
imp 7923 89
imp 186 108
imp 7924 7925
spec 124 193 7542
spec 7926 17 7927
spec 102 1 1639
mp 102 7928 7929
mp 587 7930 1639
mp 464 7920 7931
intro 7932
intro 7933
gen 7934
mp 7292 7335 7935
mp 7271 7279 7936
intro 7937
intro 7938
intro 7939
gen 7940
gen 7941
gen 7942
gen 7943
mp 739 7258 7944
intro 7945
mp 304 1639 1639
intro 7947
intro 7948
mp 306 1639 7949
intro 7950
dne 7951
+ 5 299
= 7953 127
spec 7537 299 1639
* 5 323
+ 17 7956
= 7957 1
subst 4367 127 300 1639 4531
= 25 42
spec 15 5 1639
spec 7960 299 7961
subst 7958 300 127 7959 7962
mp 7954 7955 7963
intro 7964
mp 7539 1639 7965
intro 7966
gen 7967
mp 303 7952 7968
intro 7969
dne 7970
intro 7971
gen 7972
gen 7973
gen 7974
gen 7975
mp 706 7946 7976
intro 7977
= 7 127
imp 7979 89
all 7980
imp 7981 89
* 6 240
s 7983
* 7984 1
* 7375 17
s 7986
= 7985 7987
imp 7988 89
all 7989
imp 7990 89
imp 7982 7991
all 7992
imp 7993 89
all 7994
imp 204 536
imp 429 7996
all 7997
* 6 661
s 7999
* 8000 1
* 6006 17
s 8002
= 8001 8003
imp 8004 89
all 8005
imp 8006 89
imp 587 8007
all 8008
imp 8009 89
all 8010
imp 8011 89
imp 7998 8012
imp 528 8013
spec 604 17 1639
spec 8014 5 8015
mp 642 8016 1639
mp 649 8017 1639
= 740 7375
imp 8019 89
all 8020
imp 8021 89
+ 7380 112
= 5 8023
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 8022 8028
imp 8029 89
imp 774 7038
imp 758 8031
all 8032
all 8033
imp 8034 89
imp 8030 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
* 323 5
s 8041
* 322 240
+ 8043 17
* 8042 8044
+ 240 8045
= 8046 329
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 327 8051
imp 8052 89
* 7410 112
s 8054
* 7409 668
+ 8056 127
* 8055 8057
+ 668 8058
= 8059 670
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 667 8064
imp 8065 89
imp 677 8066
imp 660 8067
all 8068
all 8069
imp 8070 89
imp 8053 8071
imp 8072 89
s 308
* 293 127
+ 8075 5
* 8074 8076
+ 127 8077
spec 8038 8078 1639
= 25 322
imp 8080 89
all 8081
imp 8082 89
imp 121 6237
spec 175 5 1639
spec 8084 293 8085
= 128 322
imp 8087 89
all 8088
imp 8089 89
= 25 127
imp 8091 89
all 8092
imp 8093 89
= 113 240
imp 8095 89
all 8096
imp 8097 89
imp 6837 121
imp 8098 8099
= 128 17
imp 8101 89
all 8102
imp 8103 89
imp 108 710
imp 8104 8105
all 8106
spec 125 5 1639
spec 8107 112 8108
spec 8100 293 8109
mp 8094 8110 1639
+ 5905 1
= 8112 322
imp 8113 89
all 8114
imp 8115 89
= 128 5905
imp 8117 89
all 8118
imp 8119 89
* 51 240
= 6833 8121
imp 8122 89
all 8123
imp 8124 89
+ 8121 1
= 8126 5
imp 8127 89
all 8128
imp 8129 89
imp 8130 6837
imp 8125 8131
= 1030 17
imp 8133 89
all 8134
imp 8135 89
imp 108 6844
imp 8136 8137
all 8138
spec 125 112 1639
spec 8139 5501 8140
spec 8132 293 8141
= 112 5501
imp 1641 6837
spec 110 112 1639
spec 8144 5501 8145
= 1 5905
spec 56 112 1639
refl 5501
law 8149
subst 8147 5501 112 8148 8150
mp 8143 8146 8151
mp 8120 8142 8152
= 128 127
imp 8154 89
all 8155
imp 8156 89
= 8126 246
imp 8158 89
all 8159
imp 8160 89
imp 6837 8161
imp 4949 8162
= 416 241
imp 8164 89
all 8165
imp 8166 89
+ 5089 1
= 8168 952
imp 8169 89
all 8170
imp 8171 89
imp 108 8172
imp 8167 8173
all 8174
= 8168 148
imp 8176 89
all 8177
imp 8178 89
imp 108 8179
imp 642 8180
all 8181
all 8182
spec 157 51 1639
spec 8183 168 8184
spec 8175 112 8185
spec 8163 112 8186
mp 4945 8187 4958
spec 92 112 1639
mp 8157 8188 8189
mp 8116 8153 8190
mp 8090 8111 8191
mp 8083 8086 8192
mp 327 1639 8193
* 1 8076
+ 8195 127
* 8196 294
+ 8197 5
= 8078 8198
spec 8048 8196 1639
s 619
* 8201 8044
+ 240 8202
* 1 8044
+ 8204 240
* 8205 323
+ 8206 17
= 8203 8207
* 7375 1
s 8209
* 7374 661
+ 8211 5
* 8210 8212
+ 661 8213
* 1 8212
+ 8215 661
* 8216 7375
+ 8217 5
= 8214 8218
all 8219
* 7410 1
s 8221
* 7409 17
+ 8223 5
* 8222 8224
+ 17 8225
* 1 8224
+ 8227 17
* 8228 7410
+ 8229 5
= 8226 8230
all 8231
all 8232
spec 617 293 1639
spec 8233 127 8234
spec 8220 5 8235
spec 8208 1 8236
mp 8199 8200 8237
intro 8238
mp 8050 8194 8239
intro 8240
mp 8053 1639 8241
* 663 1
= 8243 8058
imp 8244 89
all 8245
imp 8246 89
* 6570 1
= 8248 5
imp 8249 89
all 8250
imp 8251 89
+ 765 5
= 8253 6607
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
imp 6606 8258
imp 8259 89
imp 8252 8260
imp 6614 8261
+ 8211 112
* 7987 8263
= 169 6616
imp 8265 89
all 8266
imp 8267 89
+ 6621 17
= 798 8269
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
imp 8268 8274
imp 8275 89
* 6616 1
= 8277 5
imp 8278 89
all 8279
imp 8280 89
+ 798 5
= 8282 8269
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 8268 8287
imp 8288 89
imp 8281 8289
imp 8276 8290
all 8291
* 1717 1
= 8293 5
imp 8294 89
all 8295
imp 8296 89
+ 1036 5
= 8298 1723
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
imp 1721 8303
imp 8304 89
imp 8297 8305
imp 1730 8306
all 8307
all 8308
+ 1179 5
= 8310 329
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
imp 327 8315
imp 8316 89
imp 623 8317
imp 1753 8318
all 8319
all 8320
all 8321
spec 637 661 1639
spec 8322 240 8323
spec 8309 5 8324
spec 8292 1 8325
spec 8262 8264 8326
mp 677 8327 1639
= 8243 8055
imp 8329 89
all 8330
imp 8331 89
* 848 668
s 8333
* 8334 127
s 8335
= 8248 8336
imp 8337 89
all 8338
imp 8339 89
* 8336 5
= 8248 8341
imp 8342 89
all 8343
imp 8344 89
imp 8340 8345
= 8277 17
imp 8347 89
all 8348
imp 8349 89
= 8277 69
imp 8351 89
all 8352
imp 8353 89
imp 8350 8354
all 8355
spec 449 7984 1639
spec 8356 7987 8357
spec 8346 8263 8358
= 7 661
imp 8360 89
all 8361
imp 8362 89
* 6 668
s 8364
* 8365 1
= 8366 8336
imp 8367 89
all 8368
imp 8369 89
imp 8363 8370
spec 8371 5 1639
mp 660 8372 1639
mp 8332 8359 8373
mp 8247 8328 8374
intro 8375
intro 8376
gen 8377
gen 8378
mp 8070 8242 8379
intro 8380
mp 8073 8079 8381
intro 8382
mp 8040 1639 8383
intro 8384
gen 8385
mp 7995 8018 8386
intro 8387
dne 8388
intro 8389
intro 8390
intro 8391
gen 8392
gen 8393
gen 8394
gen 8395
mp 701 7978 8396
intro 8397
mp 327 1639 1639
intro 8399
intro 8400
mp 335 1639 8401
intro 8402
dne 8403
mp 327 1639 8404
mp 333 1639 1639
intro 8406
intro 8407
mp 335 1639 8408
intro 8409
dne 8410
+ 661 17
= 8412 8023
imp 8413 89
all 8414
imp 8415 89
= 8209 17
imp 8417 89
all 8418
+ 7415 127
= 4071 8420
imp 8421 89
all 8422
imp 8423 89
* 8 7375
+ 8425 112
= 8412 8426
spec 8422 8 1639
* 18 7410
+ 8429 127
= 7091 8430
* 5 7375
+ 8432 112
subst 4188 661 8433 1639 4297
* 17 7410
+ 8435 127
+ 8436 1
= 8437 8430
* 7410 5
= 1 8439
refl 8209
law 8441
subst 8440 8209 17 1639 8442
subst 4851 17 8209 8443 4859
+ 8436 8439
= 8445 1
* 127 240
* 1 8447
* 5 8447
+ 2858 112
+ 8449 8450
+ 5 8451
+ 4299 8452
+ 8448 8453
+ 1 8454
= 1 8430
= 8430 1
+ 8449 2858
+ 5 8458
+ 4299 8459
+ 8448 8460
+ 1 8461
+ 8462 112
* 240 661
* 5 8464
* 17 8464
+ 8466 2860
+ 17 8467
+ 3987 8468
+ 8465 8469
+ 5 8470
+ 8471 127
= 8472 1
+ 8461 112
+ 1 8474
+ 8470 127
+ 5 8476
= 8477 8
= 8476 1
+ 8460 112
+ 8448 8480
+ 8469 127
+ 8465 8482
+ 8465 1
= 8483 8484
= 8482 1
+ 8459 112
+ 4299 8487
+ 8468 127
+ 3987 8489
+ 3987 1
= 8490 8491
= 8489 1
+ 8458 112
+ 5 8494
+ 8467 127
+ 17 8496
= 8497 25
+ 8467 1
+ 2860 1
+ 8466 8500
= 8499 8501
* 661 668
* 112 8503
+ 8504 5
+ 8505 1
+ 8504 8
= 8506 8507
all 8508
spec 23 8449 1639
spec 8509 2858 8510
spec 8502 112 8511
refl 8495
law 8513
subst 8498 8494 8451 8512 8514
+ 8468 1
+ 17 8499
= 8516 8517
+ 112 8
= 159 8519
all 8520
spec 23 5 1639
spec 8521 8458 8522
spec 8518 112 8523
subst 8493 8495 8452 8515 8524
refl 8488
law 8526
subst 8492 8487 8452 8525 8527
+ 8469 1
+ 3987 8516
= 8529 8530
+ 3989 5
+ 8532 1
+ 3989 8
= 8533 8534
all 8535
spec 23 4299 1639
spec 8536 8459 8537
spec 8531 112 8538
subst 8486 8488 8453 8528 8539
refl 8481
law 8541
subst 8485 8480 8453 8540 8542
+ 8470 1
+ 8465 8529
= 8544 8545
* 17 8503
+ 8547 5
+ 8548 1
+ 8547 8
= 8549 8550
all 8551
spec 23 8448 1639
spec 8552 8460 8553
spec 8546 112 8554
subst 8479 8481 8454 8543 8555
refl 8475
law 8557
subst 8478 8474 8454 8556 8558
+ 8471 1
+ 5 8544
= 8560 8561
spec 23 1 1639
spec 22 8461 8563
spec 8562 112 8564
subst 8473 8475 8455 8559 8565
= 8430 4506
= 8429 1
+ 8447 240
+ 51 8569
* 13 8570
+ 5 17
+ 8464 661
+ 51 8573
* 8572 8574
= 8575 1
+ 8448 4299
+ 1 8577
+ 8578 8459
+ 8465 3987
+ 5 8580
+ 8581 8468
= 8582 1
+ 8577 8459
+ 1 8584
+ 8580 8468
+ 5 8586
= 8587 8
+ 8580 1
+ 8465 8491
= 8589 8590
spec 8552 4299 8553
spec 8591 8459 8592
refl 8585
law 8594
subst 8588 8584 8461 8593 8595
+ 8581 1
+ 5 8589
= 8597 8598
spec 22 8577 8563
spec 8599 8459 8600
subst 8583 8585 8462 8596 8601
* 1 8570
* 5 8570
+ 8603 8604
* 5 8574
* 17 8574
+ 8606 8607
= 8608 1
+ 8578 8604
+ 8581 8607
= 8611 8597
= 8607 1
* 5 51
* 5 8569
+ 8614 8615
* 17 51
* 17 8573
+ 8617 8618
= 8619 1
+ 5 8615
+ 17 8618
= 8622 25
+ 8464 1
* 17 8624
+ 8466 70
= 8625 8626
* 112 8
+ 148 438
= 8628 8629
all 8630
spec 74 5 1639
spec 8631 8447 8632
spec 8627 240 8633
refl 8621
law 8635
subst 8623 8615 8458 8634 8636
+ 1 8618
= 8619 8638
spec 53 5 1639
refl 8616
law 8641
subst 8639 8614 5 8640 8642
subst 8620 8621 8459 8637 8643
* 17 416
+ 8617 70
= 8645 8646
spec 8631 51 8632
spec 8647 8569 8648
subst 8613 8616 8459 8644 8649
refl 8610
law 8651
subst 8612 8604 8459 8650 8652
+ 1 8607
= 8608 8654
= 8606 1
* 1 8569
+ 52 8657
* 5 8573
+ 8614 8659
= 8660 1
+ 1 8657
+ 5 8659
= 8663 8
* 5 8624
+ 8465 59
= 8665 8666
spec 74 1 1639
spec 73 8447 8668
spec 8667 240 8669
refl 8662
law 8671
subst 8664 8657 8577 8670 8672
+ 1 8659
= 8660 8674
refl 8658
law 8676
subst 8675 52 1 2411 8677
subst 8661 8662 8578 8673 8678
* 5 416
+ 8614 59
= 8680 8681
spec 73 51 8668
spec 8682 8569 8683
subst 8656 8658 8578 8679 8684
refl 8605
law 8686
subst 8655 8603 8578 8685 8687
subst 8609 8610 8579 8653 8688
* 8572 1
+ 59 70
= 8690 8691
spec 80 1 1639
spec 79 5 8693
spec 8692 8570 8694
subst 8576 8605 8579 8689 8695
subst 8576 8579 8462 8602 8696
* 13 7375
* 8572 7410
= 8699 8690
= 7410 1
+ 8569 51
+ 8573 51
= 8703 1
+ 51 240
+ 8447 8705
+ 8464 416
+ 51 8624
= 8707 8708
+ 8503 8
+ 8503 1
+ 5 8711
= 8710 8712
all 8713
spec 34 8447 1639
spec 8714 51 8715
spec 8709 240 8716
+ 240 51
+ 8447 8718
+ 661 51
+ 8464 8720
= 8721 8624
+ 1 661
= 1030 8723
spec 15 240 1639
spec 8724 51 8725
refl 8719
law 8727
subst 8722 8718 8705 8726 8728
+ 8573 1
+ 8464 1030
= 8730 8731
+ 8503 5
+ 8733 1
= 8734 8710
all 8735
spec 23 8447 1639
spec 8736 240 8737
spec 8732 51 8738
subst 8704 8719 8706 8729 8739
subst 8704 8706 8570 8717 8740
s 8569
= 1 8703
+ 8569 0
s 8744
+ 8573 0
s 8746
= 8747 193
add0 8569
law 8749
refl 8745
law 8751
subst 8748 8744 8569 8750 8752
addS 8569 0
law 8754
subst 8704 8745 8742 8753 8755
refl 8702
law 8757
subst 8743 8702 8742 8756 8758
= 7410 193
= 7409 1
+ 51 127
* 8762 240
* 8705 661
= 8764 1
+ 240 8447
spec 8724 8447 8725
+ 8121 8447
+ 1543 8464
+ 1 8464
= 8769 8770
spec 56 240 1639
refl 8768
law 8773
subst 8771 8121 240 8772 8774
* 8705 1
* 240 1
+ 55 8777
= 8776 8778
+ 51 5
* 8780 1
+ 55 59
= 8781 8782
all 8783
spec 80 51 1639
spec 8784 127 8785
spec 8779 240 8786
subst 8765 8768 8766 8775 8787
subst 8765 8766 8569 8767 8788
= 7409 2851
= 241 1
+ 127 51
= 6833 4511
spec 15 127 1639
spec 8793 51 8794
= 1 8718
= 8718 1
+ 127 0
s 8798
+ 240 0
s 8800
= 8801 193
add0 127
law 8803
refl 8799
law 8805
subst 8802 8798 127 8804 8806
addS 127 0
law 8808
subst 8797 8799 238 8807 8809
refl 8792
law 8811
subst 8796 8792 238 8810 8812
subst 8791 8792 8762 8795 8813
refl 7374
law 8815
subst 8790 238 8762 8814 8816
subst 8761 8763 8569 8789 8817
refl 7375
law 8819
subst 8760 7374 8569 8818 8820
subst 8701 8742 8702 8759 8821
subst 8701 8702 8570 8741 8822
refl 8698
law 8824
subst 8700 7375 8570 8823 8825
= 8429 7415
spec 7960 1 7961
refl 8425
law 8829
subst 8827 8 13 8828 8830
subst 8568 8698 8571 8826 8831
subst 8568 8571 8462 8697 8832
refl 8426
law 8834
subst 8567 8425 8462 8833 8835
subst 8457 8463 8455 8566 8836
subst 8456 8426 8455 8837 8835
+ 8452 8578
+ 2860 127
+ 8466 8840
+ 17 8841
+ 8842 8581
= 8843 1
+ 4299 8451
+ 8448 8845
+ 1 8846
+ 5 8847
+ 3987 8841
+ 8465 8849
+ 5 8850
+ 17 8851
= 8852 1
+ 5 8846
+ 1 8854
+ 17 8850
+ 5 8856
= 8857 8
= 8856 1
+ 5 8845
+ 8448 8860
+ 17 8849
+ 8465 8862
= 8863 8484
+ 17 8491
+ 3987 25
= 8865 8866
+ 5 113
= 8519 8868
all 8869
spec 34 5 1639
spec 8870 4299 8871
spec 8867 8451 8872
refl 8861
law 8874
subst 8864 8860 8453 8873 8875
+ 17 8484
+ 8465 25
= 8877 8878
spec 8870 8448 8871
spec 8879 8845 8880
subst 8859 8861 8454 8876 8881
refl 8855
law 8883
subst 8858 8854 8454 8882 8884
spec 8870 1 8871
spec 32 8846 8886
subst 8853 8855 8455 8885 8887
+ 8451 8578
+ 5 8889
+ 8841 8581
+ 17 8891
= 8892 25
= 8891 1
+ 4299 8450
+ 8448 8895
+ 1 8896
+ 8449 8897
+ 3987 8840
+ 8465 8899
+ 5 8900
+ 8466 8901
= 8902 1
+ 8449 8896
+ 1 8904
+ 8466 8900
+ 5 8906
= 8907 8
= 8906 1
+ 8449 8895
+ 8448 8910
+ 8466 8899
+ 8465 8912
= 8913 8484
+ 8466 8491
+ 8466 1
+ 3987 8916
= 8915 8917
+ 8504 1
+ 5 8919
= 8507 8920
all 8921
spec 34 8449 1639
spec 8922 4299 8923
spec 8918 8450 8924
refl 8911
law 8926
subst 8914 8910 8845 8925 8927
+ 8466 8484
+ 8465 8916
= 8929 8930
spec 8922 8448 8923
spec 8931 8895 8932
subst 8909 8911 8846 8928 8933
refl 8905
law 8935
subst 8908 8904 8846 8934 8936
+ 8466 8
+ 5 8916
= 8938 8939
spec 8922 1 8923
spec 8940 8896 8941
subst 8903 8905 8847 8937 8942
+ 8450 8578
+ 8449 8944
+ 8840 8581
+ 8466 8946
= 8947 8916
= 8946 1
+ 4299 112
+ 8448 8950
+ 1 8951
+ 2858 8952
+ 3987 127
+ 8465 8954
+ 5 8955
+ 2860 8956
= 8957 1
+ 2858 8951
+ 1 8959
+ 2860 8955
+ 5 8961
= 8962 8
= 8961 1
+ 2858 8950
+ 8448 8965
+ 2860 8954
+ 8465 8967
= 8968 8484
+ 2860 8491
+ 3987 8500
= 8970 8971
* 112 668
+ 8973 8
+ 8973 1
+ 5 8975
= 8974 8976
all 8977
spec 34 2858 1639
spec 8978 4299 8979
spec 8972 112 8980
refl 8966
law 8982
subst 8969 8965 8895 8981 8983
+ 2860 8484
+ 8465 8500
= 8985 8986
spec 8978 8448 8979
spec 8987 8950 8988
subst 8964 8966 8896 8984 8989
refl 8960
law 8991
subst 8963 8959 8896 8990 8992
+ 2860 8
+ 5 8500
= 8994 8995
spec 8978 1 8979
spec 8996 8951 8997
subst 8958 8960 8897 8993 8998
+ 112 8578
+ 2858 9000
+ 127 8581
+ 2860 9002
= 9003 8500
= 9002 1
+ 112 8577
+ 1 9006
+ 127 8580
+ 5 9008
= 9009 8
= 9008 1
+ 112 4299
+ 8448 9012
+ 127 3987
+ 8465 9014
= 9015 8484
= 128 4506
spec 15 112 1639
spec 9017 4299 9018
refl 9013
law 9020
subst 9016 9012 8950 9019 9021
+ 127 8484
+ 8465 128
= 9023 9024
+ 240 8
+ 5 6833
= 9026 9027
all 9028
spec 34 112 1639
spec 9029 8448 9030
spec 9025 4299 9031
subst 9011 9013 8951 9022 9032
refl 9007
law 9034
subst 9010 9006 8951 9033 9035
+ 127 8
+ 5 128
= 9037 9038
spec 9029 1 9030
spec 9039 8577 9040
subst 9005 9007 8952 9036 9041
refl 9001
law 9043
subst 9004 9000 8952 9042 9044
+ 8840 1
+ 2860 128
= 9046 9047
+ 8973 5
+ 9049 1
= 9050 8974
all 9051
spec 23 2858 1639
spec 9052 112 9053
spec 9048 8578 9054
subst 8949 9001 8953 9045 9055
subst 8949 8953 8897 8999 9056
refl 8945
law 9058
subst 8948 8944 8897 9057 9059
+ 8841 1
+ 8466 9046
= 9061 9062
spec 8509 8450 8510
spec 9063 8578 9064
subst 8894 8945 8898 9060 9065
subst 8894 8898 8847 8943 9066
refl 8890
law 9068
subst 8893 8889 8847 9067 9069
+ 8842 1
+ 17 9061
= 9071 9072
spec 8521 8451 8522
spec 9073 8578 9074
subst 8844 8890 8848 9070 9075
subst 8844 8848 8455 8888 9076
+ 8452 8209
+ 8842 8439
= 9079 9071
= 8439 1
* 8570 1
* 8574 5
= 9083 1
* 8569 1
+ 55 9085
* 8573 5
+ 362 9087
= 9088 1
+ 1 9085
+ 5 9087
= 9091 8
= 9087 1
* 8447 1
+ 9094 8777
* 8464 5
+ 9096 3995
= 9097 1
+ 8448 8777
+ 8465 3995
= 9100 8484
spec 2852 1 2853
refl 9099
law 9103
subst 9101 8777 4299 9102 9104
+ 1 3995
= 9097 9106
= 9096 1
* 127 4299
* 240 3987
= 9110 1
* 1 127
* 9112 240
* 2858 1
* 5 8777
= 9114 9115
spec 86 1 1639
spec 85 127 9117
spec 9116 240 9118
* 127 1
* 9120 240
* 2871 661
= 9122 2851
= 8777 4299
spec 66 127 1639
spec 9124 1 9125
refl 9121
law 9127
subst 9123 9120 9112 9126 9128
= 1 9122
* 2871 1
* 240 59
= 9131 9132
* 3995 1
* 661 59
= 9134 9135
all 9136
spec 86 127 1639
spec 9137 1 9138
spec 9133 240 9139
subst 9130 9121 9109 9140 9128
subst 9111 9121 9113 9129 9141
subst 9111 9113 8448 9119 9142
* 127 8777
* 240 3995
= 9145 8777
refl 9144
law 9147
subst 9146 8777 4299 9102 9148
* 8464 1
* 240 2825
= 9150 9151
spec 9137 240 9138
spec 9152 1 9153
subst 9108 9144 9109 9149 9154
subst 9108 9109 8448 9143 9155
refl 9095
law 9157
subst 9107 9094 8448 9156 9158
subst 9098 9099 8577 9105 9159
* 8573 1
+ 9150 2825
= 9161 9162
* 8733 1
* 8503 1
+ 9165 59
= 9164 9166
all 9167
spec 80 8447 1639
spec 9168 240 9169
spec 9163 1 9170
subst 9093 9095 8577 9160 9171
refl 9090
law 9173
subst 9092 9085 8577 9172 9174
+ 1 9087
= 9088 9176
refl 9086
law 9178
subst 9177 55 1 2413 9179
subst 9089 9090 8578 9175 9180
* 8574 1
+ 55 9161
= 9182 9183
spec 8784 8569 8785
spec 9184 1 9185
subst 9084 9086 8578 9181 9186
= 8439 64
subst 9188 7375 8570 8823 8442
subst 9081 9082 8578 9187 9189
refl 9078
law 9191
subst 9080 8209 8578 9190 9192
+ 1 8439
= 8445 9194
= 8436 1
= 8436 4506
= 8435 1
= 8435 70
refl 8432
law 9200
subst 9199 7375 8570 8823 9201
subst 9198 8604 8459 8650 9202
refl 8433
law 9204
subst 9197 8432 8459 9203 9205
subst 9196 8487 8452 8525 9206
+ 8433 8209
refl 9208
law 9209
subst 9195 8433 8452 9207 9210
subst 8446 9078 8839 9193 9211
subst 8446 8839 8455 9077 9212
subst 8446 8455 8426 8838 9213
subst 8438 8209 17 8444 9214
subst 8431 8433 661 8434 9215
mp 8427 8428 9216
intro 9217
mp 8424 1639 9218
intro 9219
gen 9220
mp 8419 1639 9221
intro 9222
dne 9223
mp 8416 1639 9224
intro 9225
gen 9226
mp 332 8411 9227
intro 9228
dne 9229
mp 628 8405 9230
intro 9231
intro 9232
intro 9233
gen 9234
gen 9235
gen 9236
gen 9237
gen 9238
mp 638 8398 9239
intro 9240
+ 4179 17
* 741 9242
+ 112 9243
= 9244 1
* 5 112
* 1 9246
* 1 2843
* 112 112
* 17 9249
* 1 9250
+ 17 2843
+ 5 9252
+ 9251 9253
+ 9248 9254
+ 9247 9255
+ 64 9256
* 5 9242
+ 9258 112
* 9259 238
+ 9260 17
= 1 9261
= 9261 1
+ 9251 9252
+ 9248 9264
+ 9247 9265
+ 64 9266
+ 9267 5
* 17 127
* 5 9269
* 112 127
* 5 9271
* 127 127
* 112 9273
* 5 9274
+ 112 9271
+ 9275 9276
+ 9272 9277
+ 9270 9278
+ 2841 9279
+ 9280 17
= 9281 1
+ 9266 5
+ 64 9283
+ 9279 17
+ 2841 9285
+ 2841 1
= 9286 9287
= 9285 1
+ 9265 5
+ 9247 9290
+ 9278 17
+ 9270 9292
+ 9270 1
= 9293 9294
= 9292 1
+ 9264 5
+ 9248 9297
+ 9277 17
+ 9272 9299
+ 9272 1
= 9300 9301
= 9299 1
+ 9252 5
+ 9251 9304
+ 9276 17
+ 9275 9306
+ 9275 1
= 9307 9308
= 9306 1
+ 5 2843
+ 17 9311
+ 112 25
+ 17 113
= 9313 9314
all 9039
spec 34 17 1639
spec 9316 5 9317
spec 9315 2843 9318
+ 2843 5
+ 17 9320
+ 9271 17
+ 112 9322
= 9323 113
+ 9271 1
+ 1 9271
= 9325 9326
spec 15 2843 1639
spec 9327 5 9328
refl 9321
law 9330
subst 9324 9320 9311 9329 9331
+ 9276 1
+ 112 9325
= 9333 9334
+ 6908 1
= 9336 9037
all 9337
spec 23 17 1639
spec 9338 2843 9339
spec 9335 5 9340
subst 9310 9321 9312 9332 9341
subst 9310 9312 9253 9319 9342
refl 9305
law 9344
subst 9309 9304 9253 9343 9345
+ 9277 1
+ 9275 9333
= 9347 9348
* 240 240
* 127 9350
* 17 9351
+ 9352 5
+ 9353 1
+ 9352 8
= 9354 9355
all 9356
spec 23 9251 1639
spec 9357 9252 9358
spec 9349 5 9359
subst 9303 9305 9254 9346 9360
refl 9298
law 9362
subst 9302 9297 9254 9361 9363
+ 9278 1
+ 9272 9347
= 9365 9366
* 17 8447
+ 9368 5
+ 9369 1
+ 9368 8
= 9370 9371
all 9372
spec 23 9248 1639
spec 9373 9264 9374
spec 9367 5 9375
subst 9296 9298 9255 9364 9376
refl 9291
law 9378
subst 9295 9290 9255 9377 9379
+ 9279 1
+ 9270 9365
= 9381 9382
* 112 240
* 17 9384
+ 9385 5
+ 9386 1
+ 9385 8
= 9387 9388
all 9389
spec 23 9247 1639
spec 9390 9265 9391
spec 9383 5 9392
subst 9289 9291 9256 9380 9393
refl 9284
law 9395
subst 9288 9283 9256 9394 9396
+ 9280 1
+ 2841 9381
= 9398 9399
+ 9320 1
+ 2843 8
= 9401 9402
all 9403
spec 23 64 1639
spec 9404 9266 9405
spec 9400 5 9406
subst 9282 9284 9257 9397 9407
= 9261 42
= 9260 1
+ 9248 17
+ 64 9411
+ 51 112
* 9412 9413
+ 9272 112
+ 2841 9415
* 9416 8762
= 9417 1
+ 64 9247
+ 9419 9265
+ 2841 9270
+ 9421 1
+ 2841 9294
= 9422 9423
spec 9404 9247 9405
spec 9424 9265 9425
* 64 9413
* 9411 9413
+ 9427 9428
* 2841 8762
* 9415 8762
+ 9430 9431
= 9432 1
+ 9419 9428
+ 9421 9431
= 9435 9422
= 9431 1
+ 9248 9251
+ 9438 9252
+ 9272 9275
+ 9440 1
+ 9272 9308
= 9441 9442
spec 9373 9251 9374
spec 9443 9252 9444
* 9248 9413
* 17 9413
+ 9446 9447
* 9272 8762
* 112 8762
+ 9449 9450
= 9451 1
+ 9438 9447
+ 9440 9450
= 9454 9441
= 9450 1
+ 8617 2843
* 112 51
+ 9458 9271
= 9459 9326
refl 9457
law 9461
subst 9460 8617 17 2043 9462
* 112 416
+ 9458 438
= 9464 9465
* 127 8
* 127 5
+ 9468 9120
= 9467 9469
all 9470
spec 74 17 1639
spec 9471 51 9472
spec 9466 112 9473
subst 9456 9457 9252 9463 9474
refl 9453
law 9476
subst 9455 9447 9252 9475 9477
+ 1 9450
= 9451 9479
= 9449 1
* 9248 51
* 9248 112
+ 9482 9483
* 9272 51
* 9272 127
+ 9485 9486
= 9487 1
+ 9248 9483
+ 9272 9486
= 9490 9301
= 9486 1
* 2843 112
* 1 9493
* 9271 127
* 5 9495
= 9496 59
* 9271 1
* 112 9120
= 9498 9499
* 9468 1
* 127 59
= 9501 9502
all 9503
spec 86 17 1639
spec 9504 112 9505
spec 9500 112 9506
refl 9494
law 9508
subst 9497 9493 9250 9507 9509
* 9272 1
* 5 9498
= 9511 9512
spec 85 2843 9117
spec 9513 112 9514
subst 9492 9494 9251 9510 9515
refl 9489
law 9517
subst 9491 9483 9251 9516 9518
+ 1 9486
= 9487 9520
spec 53 9248 1639
refl 9484
law 9523
subst 9521 9482 9248 9522 9524
subst 9488 9489 9438 9519 9525
* 9272 416
+ 9485 9511
= 9527 9528
* 9368 8
* 9368 5
* 9368 1
+ 9531 9532
= 9530 9533
all 9534
spec 74 9248 1639
spec 9535 51 9536
spec 9529 112 9537
subst 9481 9484 9438 9526 9538
refl 9448
law 9540
subst 9480 9446 9438 9539 9541
subst 9452 9453 9439 9478 9542
* 9415 1
+ 9511 438
= 9544 9545
* 9369 1
+ 9532 59
= 9547 9548
all 9549
spec 80 9248 1639
spec 9550 17 9551
spec 9546 9413 9552
subst 9437 9448 9439 9543 9553
subst 9437 9439 9265 9445 9554
refl 9434
law 9556
subst 9436 9428 9265 9555 9557
+ 1 9431
= 9432 9559
= 9430 1
* 64 51
* 64 112
+ 9562 9563
* 2841 51
* 2841 127
+ 9565 9566
= 9567 1
+ 64 9563
+ 2841 9566
= 9570 9287
* 2841 1
* 5 70
= 9572 9573
spec 85 5 9117
spec 9574 112 9575
refl 9569
law 9577
subst 9571 9563 9247 9576 9578
+ 1 9566
= 9567 9580
spec 53 64 1639
refl 9564
law 9583
subst 9581 9562 64 9582 9584
subst 9568 9569 9419 9579 9585
* 2841 416
+ 9565 9572
= 9587 9588
* 2843 8
* 2843 5
+ 9591 2907
= 9590 9592
all 9593
spec 74 64 1639
spec 9594 51 9595
spec 9589 112 9596
subst 9561 9564 9419 9586 9597
refl 9429
law 9599
subst 9560 9427 9419 9598 9600
subst 9433 9434 9420 9558 9601
* 9416 1
+ 9572 9544
= 9603 9604
* 9320 1
+ 2907 59
= 9606 9607
all 9608
spec 80 64 1639
spec 9609 9411 9610
spec 9605 9413 9611
subst 9418 9429 9420 9602 9612
subst 9418 9420 9267 9426 9613
* 9412 261
* 9416 238
= 9616 9603
= 238 1
+ 112 51
spec 9017 51 9018
= 1 8792
= 8792 1
+ 112 0
s 9623
= 8799 193
add0 112
law 9626
refl 9624
law 9628
subst 9625 9623 112 9627 9629
addS 112 0
law 9631
subst 9622 9624 261 9630 9632
refl 9619
law 9634
subst 9621 9619 261 9633 9635
subst 9618 9619 9413 9620 9636
refl 9615
law 9638
subst 9617 261 9413 9637 9639
* 1 238
= 9260 9641
= 9259 1
+ 64 9248
+ 9644 17
+ 2841 9272
+ 9646 1
+ 2841 9301
= 9647 9648
spec 9404 9248 9405
spec 9649 17 9650
= 9259 7091
= 9258 1
* 1 9311
* 5 25
+ 2841 59
= 9655 9656
spec 73 5 8668
spec 9657 2843 9658
= 9258 59
= 9242 1
= 9242 42
= 9120 9112
spec 66 112 1639
spec 9663 17 9664
refl 607
law 9666
subst 9662 517 2843 9665 9667
subst 9661 9320 9311 9329 9668
refl 610
law 9670
subst 9660 607 9311 9669 9671
subst 9653 9654 9644 9659 9672
refl 611
law 9674
subst 9652 610 9644 9673 9675
subst 9643 9645 9412 9651 9676
refl 612
law 9678
subst 9642 611 9412 9677 9679
subst 9410 9615 9414 9640 9680
subst 9410 9414 9267 9614 9681
refl 613
law 9683
subst 9409 612 9267 9682 9684
subst 9263 9268 9257 9408 9685
subst 9262 613 9257 9686 9684
+ 9251 9311
+ 9248 9688
+ 9247 9689
+ 64 9690
+ 17 9691
+ 17 9271
+ 9275 9693
+ 9272 9694
+ 9270 9695
+ 2841 9696
+ 112 9697
= 9698 1
+ 17 9690
+ 64 9700
+ 112 9696
+ 2841 9702
= 9703 9287
= 9702 1
+ 17 9689
+ 9247 9706
+ 112 9695
+ 9270 9708
= 9709 9294
= 9708 1
+ 17 9688
+ 9248 9712
+ 112 9694
+ 9272 9714
= 9715 9301
= 9714 1
+ 9251 9312
+ 112 9693
+ 9275 9719
= 9720 9308
refl 9718
law 9722
subst 9721 9312 9253 9319 9723
+ 112 9308
+ 9275 113
= 9725 9726
spec 9316 9251 9317
spec 9727 9311 9728
subst 9717 9718 9254 9724 9729
refl 9713
law 9731
subst 9716 9712 9254 9730 9732
+ 112 9301
+ 9272 113
= 9734 9735
spec 9316 9248 9317
spec 9736 9688 9737
subst 9711 9713 9255 9733 9738
refl 9707
law 9740
subst 9710 9706 9255 9739 9741
+ 112 9294
+ 9270 113
= 9743 9744
spec 9316 9247 9317
spec 9745 9689 9746
subst 9705 9707 9256 9742 9747
refl 9701
law 9749
subst 9704 9700 9256 9748 9750
+ 112 9287
+ 2841 113
= 9752 9753
spec 9316 64 9317
spec 9754 9690 9755
subst 9699 9701 9257 9751 9756
= 9244 113
= 9243 1
+ 1 2875
+ 51 9760
* 9761 9311
* 5 127
+ 5 9763
+ 51 9764
* 9765 9693
= 9766 1
+ 9247 9438
+ 64 9768
+ 9311 9769
+ 9270 9440
+ 2841 9771
+ 9693 9772
= 9773 1
+ 9251 2843
+ 9248 9775
+ 9247 9776
+ 64 9777
+ 5 9778
+ 9275 9271
+ 9272 9780
+ 9270 9781
+ 2841 9782
+ 17 9783
= 9784 1
+ 5 9777
+ 64 9786
+ 17 9782
+ 2841 9788
= 9789 9287
= 9788 1
+ 5 9776
+ 9247 9792
+ 17 9781
+ 9270 9794
= 9795 9294
= 9794 1
+ 5 9775
+ 9248 9798
+ 17 9780
+ 9272 9800
= 9801 9301
+ 17 9308
+ 9275 25
= 9803 9804
spec 8870 9251 8871
spec 9805 2843 9806
refl 9799
law 9808
subst 9802 9798 9688 9807 9809
+ 17 9301
+ 9272 25
= 9811 9812
spec 8870 9248 8871
spec 9813 9775 9814
subst 9797 9799 9689 9810 9815
refl 9793
law 9817
subst 9796 9792 9689 9816 9818
+ 17 9294
+ 9270 25
= 9820 9821
spec 8870 9247 8871
spec 9822 9776 9823
subst 9791 9793 9690 9819 9824
refl 9787
law 9826
subst 9790 9786 9690 9825 9827
+ 17 9287
+ 2841 25
= 9829 9830
spec 8870 64 8871
spec 9831 9777 9832
subst 9785 9787 9691 9828 9833
+ 2843 9769
+ 5 9835
+ 9271 9772
+ 17 9837
= 9838 25
= 9837 1
+ 2843 9768
+ 64 9841
+ 9271 9771
+ 2841 9843
= 9844 9287
= 9843 1
+ 2843 9438
+ 9247 9847
+ 9271 9440
+ 9270 9849
= 9850 9294
= 9849 1
+ 2843 9251
+ 9248 9853
+ 9271 9275
+ 9272 9855
= 9856 9301
spec 9327 9251 9328
refl 9854
law 9859
subst 9857 9853 9775 9858 9860
+ 9271 9301
+ 9272 9325
= 9862 9863
+ 8447 8
+ 8447 1
+ 5 9866
= 9865 9867
all 9868
spec 34 2843 1639
spec 9869 9248 9870
spec 9864 9251 9871
subst 9852 9854 9776 9861 9872
refl 9848
law 9874
subst 9851 9847 9776 9873 9875
+ 9271 9294
+ 9270 9325
= 9877 9878
spec 9869 9247 9870
spec 9879 9438 9880
subst 9846 9848 9777 9876 9881
refl 9842
law 9883
subst 9845 9841 9777 9882 9884
+ 9271 9287
+ 2841 9325
= 9886 9887
spec 9869 64 9870
spec 9888 9768 9889
subst 9840 9842 9778 9885 9890
refl 9836
law 9892
subst 9839 9835 9778 9891 9893
+ 9693 1
+ 17 9325
= 9895 9896
spec 8521 2843 8522
spec 9897 9769 9898
subst 9774 9836 9779 9894 9899
subst 9774 9779 9691 9834 9900
* 51 9311
* 9760 9311
+ 9902 9903
* 51 9693
* 9764 9693
+ 9905 9906
= 9907 1
+ 9311 9903
+ 9693 9906
= 9910 9895
= 9906 1
+ 9247 9251
+ 9644 9913
+ 9270 9275
+ 9646 9915
= 9916 1
+ 9248 9913
+ 64 9918
+ 9272 9915
+ 2841 9920
= 9921 9287
+ 9272 9294
+ 9270 9301
= 9923 9924
+ 9368 1
+ 5 9926
= 9371 9927
all 9928
spec 34 9248 1639
spec 9929 9247 9930
spec 9925 9251 9931
refl 9919
law 9933
subst 9922 9918 9768 9932 9934
spec 9649 9913 9650
subst 9917 9919 9769 9935 9936
* 2875 9311
+ 9654 9938
* 5 9693
* 9763 9693
+ 9940 9941
= 9942 1
+ 9644 9938
+ 9646 9941
= 9945 9647
= 9941 1
* 2875 5
* 2875 2843
+ 9948 9949
* 9763 17
* 9763 9271
+ 9951 9952
= 9953 1
+ 9247 9949
+ 9270 9952
= 9956 9294
= 9952 1
* 112 2843
* 1 9959
* 127 9271
* 5 9961
= 9962 59
= 9961 1
* 517 112
* 4179 127
= 9966 9112
refl 9965
law 9968
subst 9967 517 2843 9665 9969
= 1 9966
* 4179 1
* 127 438
= 9972 9973
all 9133
spec 86 112 1639
spec 9975 17 9976
spec 9974 112 9977
subst 9971 9965 9959 9978 9969
subst 9964 9965 9493 9970 9979
subst 9964 9493 9250 9507 9980
refl 9960
law 9982
subst 9963 9959 9250 9981 9983
* 9763 1
* 5 9120
= 9985 9986
spec 85 112 9117
spec 9987 2843 9988
subst 9958 9960 9251 9984 9989
refl 9955
law 9991
subst 9957 9949 9251 9990 9992
+ 1 9952
= 9953 9994
= 9951 1
* 1 148
* 5 146
= 9998 59
spec 9663 5 9664
refl 9997
law 10001
subst 9999 148 9246 10000 10002
spec 9987 5 9988
subst 9996 9997 9247 10003 10004
refl 9950
law 10006
subst 9995 9948 9247 10005 10007
subst 9954 9955 9913 9993 10008
* 9763 25
+ 9951 9985
= 10010 10011
* 2836 8
* 2836 5
* 2836 1
+ 10014 10015
= 10013 10016
all 10017
spec 74 2875 1639
spec 10018 5 10019
spec 10012 2843 10020
subst 9947 9950 9913 10009 10021
refl 9944
law 10023
subst 9946 9938 9913 10022 10024
+ 1 9941
= 9942 10026
refl 9939
law 10028
subst 10027 9654 9644 9659 10029
subst 9943 9944 9914 10025 10030
* 9764 1
+ 59 9985
= 10032 10033
spec 79 2875 8693
spec 10034 9311 10035
subst 9912 9939 9914 10031 10036
subst 9912 9914 9769 9937 10037
refl 9909
law 10039
subst 9911 9903 9769 10038 10040
+ 1 9906
= 9907 10042
= 9905 1
* 51 2843
+ 362 10045
* 51 9271
+ 5089 10047
= 10048 1
+ 5 10045
+ 17 10047
= 10051 25
spec 56 2843 1639
refl 10050
law 10054
subst 10052 10045 2843 10053 10055
+ 1 10047
= 10048 10057
spec 56 5 1639
refl 10046
law 10060
subst 10058 362 5 10059 10061
subst 10049 10050 9311 10056 10062
* 51 25
+ 5089 55
= 10064 10065
* 51 8
+ 362 55
= 10067 10068
all 10069
spec 74 51 1639
spec 10070 5 10071
spec 10066 2843 10072
subst 10044 10046 9311 10063 10073
refl 9904
law 10075
subst 10043 9902 9311 10074 10076
subst 9908 9909 9770 10041 10077
* 9765 1
+ 55 10032
= 10079 10080
spec 8784 9760 8785
spec 10081 9311 10082
subst 9767 9904 9770 10078 10083
subst 9767 9770 9691 9901 10084
* 9761 607
* 9765 9242
= 10087 10079
refl 10086
law 10089
subst 10088 607 9311 9669 10090
* 1 9242
= 9243 10092
= 741 1
+ 9760 51
+ 9764 51
= 10096 1
+ 51 2875
+ 1 10098
+ 5 416
+ 51 8
= 10100 10101
spec 34 1 1639
spec 33 51 10103
spec 10102 2875 10104
+ 2875 51
+ 1 10106
+ 9763 51
+ 5 10108
= 10109 8
+ 9763 1
+ 1 9763
= 10111 10112
spec 15 2875 1639
spec 10113 51 10114
refl 10107
law 10116
subst 10110 10106 10098 10115 10117
+ 9764 1
+ 5 10111
= 10119 10120
spec 22 2875 8563
spec 10121 51 10122
subst 10097 10107 10099 10118 10123
subst 10097 10099 9761 10105 10124
s 9760
= 1 10096
+ 9760 0
s 10128
+ 9764 0
s 10130
= 10131 193
add0 9760
law 10133
refl 10129
law 10135
subst 10132 10128 9760 10134 10136
addS 9760 0
law 10138
subst 10097 10129 10126 10137 10139
refl 10095
law 10141
subst 10127 10095 10126 10140 10142
= 741 193
= 246 1
* 9413 1
* 8762 5
= 10147 1
+ 55 438
+ 362 9468
= 10150 1
+ 1 438
+ 5 9468
= 10153 8
spec 9663 1 9664
refl 10152
law 10156
subst 10154 438 2875 10155 10157
+ 1 9468
= 10150 10159
refl 10149
law 10161
subst 10160 55 1 2413 10162
subst 10151 10152 9760 10158 10163
* 8762 1
+ 55 9120
= 10165 10166
spec 8784 112 8785
spec 10167 1 10168
subst 10148 10149 9760 10164 10169
= 246 64
refl 266
law 10172
subst 10171 261 9413 9637 10173
subst 10145 10146 9760 10170 10174
refl 606
law 10176
subst 10144 266 9760 10175 10177
subst 10094 10126 10095 10143 10178
subst 10094 10095 9761 10125 10179
refl 608
law 10181
subst 10093 606 9761 10180 10182
subst 9759 10086 9762 10091 10183
subst 9759 9762 9691 10085 10184
refl 609
law 10186
subst 9758 608 9691 10185 10187
subst 9245 9692 9257 9757 10188
subst 9245 9257 613 9687 10189
gen 10190
gen 10191
gen 10192
gen 10193
mp 618 9241 10194
intro 10195
imp 587 7991
all 10197
imp 10198 89
all 10199
imp 10200 89
imp 204 10201
all 10202
spec 10202 1 1639
spec 92 1 1639
mp 92 10204 10205
intro 10206
imp 278 7991
all 10208
imp 10209 89
all 10210
imp 10211 89
imp 234 10212
imp 10202 10213
all 10214
imp 1449 596
all 10216
imp 10217 89
all 10218
imp 10219 89
imp 97 10220
ind 10202
* 6 112
s 10223
* 10224 1
* 294 0
s 10226
= 10225 10227
imp 10228 89
all 10229
imp 10230 89
imp 1449 10231
all 10232
spec 10218 0 1639
spec 181 1 1639
imp 97 186
imp 380 10236
imp 108 5201
imp 1267 10238
all 10239
spec 125 193 1639
spec 10240 0 10241
spec 10237 1 10242
mp 1449 10243 1639
spec 97 1 1639
mp 97 10244 10245
mp 180 10235 10246
intro 10247
dne 10248
intro 10249
gen 10250
mp 10233 10234 10251
intro 10252
intro 10253
mp 10221 10222 10254
spec 7926 5 7927
mp 102 10256 7929
mp 234 10257 1639
mp 204 1639 10258
= 7 238
imp 10260 89
all 10261
imp 10262 89
* 7410 17
s 10264
= 8001 10265
imp 10266 89
all 10267
imp 10268 89
imp 10263 10269
all 10270
imp 10271 89
all 10272
imp 10273 89
* 548 5
= 10275 8210
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
= 113 112
imp 10282 89
all 10283
imp 10284 89
* 663 5
= 10286 8222
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 7982 10293
imp 8157 10294
imp 7408 10295
imp 7401 10296
imp 6976 7458
imp 429 10298
all 10299
* 760 5
s 8248
= 10301 10302
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 234 10309
imp 7539 10310
imp 10300 10311
imp 7454 10312
all 10313
= 416 668
imp 10315 89
all 10316
imp 10317 89
= 59 765
imp 10319 89
all 10320
imp 10321 89
imp 532 10322
imp 429 10323
all 10324
* 793 5
* 6690 1
s 10327
= 10326 10328
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 234 10335
imp 543 10336
imp 10325 10337
imp 10318 10338
all 10339
all 10340
spec 564 112 1639
spec 10341 17 10342
spec 10314 17 10343
spec 10297 5 10344
mp 528 10345 1639
mp 539 10346 1639
spec 92 17 1639
mp 10285 10347 10348
mp 815 10349 1639
= 7 241
imp 10351 89
all 10352
imp 10353 89
* 8334 17
s 10355
= 8366 10356
imp 10357 89
all 10358
imp 10359 89
imp 10354 10360
all 10361
imp 10362 89
all 10363
imp 10364 89
= 7 848
imp 10366 89
all 10367
imp 10368 89
* 7679 1
* 7710 17
s 10371
= 10370 10372
imp 10373 89
all 10374
imp 10375 89
imp 10369 10376
all 10377
imp 10378 89
all 10379
imp 10380 89
* 127 10356
+ 10382 17
* 8334 10383
s 10384
= 8366 10385
imp 10386 89
all 10387
imp 10388 89
imp 10354 10389
all 10390
* 17 8210
+ 10392 1
spec 10379 10393 1639
* 793 1
= 10395 5
imp 10396 89
all 10397
imp 10398 89
s 8439
* 8055 10400
* 112 10400
+ 10402 5
* 7410 10403
s 10404
= 1 10385
* 8334 1
s 10407
* 127 10408
+ 10409 1
* 8334 10410
s 10411
* 8336 10408
= 10412 10413
* 7710 1
s 10415
* 5 10416
+ 10417 1
* 7710 10418
s 10419
* 7710 5
s 10421
* 10422 10416
= 10420 10423
all 10424
spec 575 7410 1639
spec 10425 112 10426
spec 10414 5 10427
refl 10405
law 10429
subst 10406 10405 10401 10428 10430
= 1 127
imp 10432 89
* 8336 10356
= 8366 10434
imp 10435 89
all 10436
imp 10437 89
* 7710 240
s 10439
= 10395 10440
imp 10441 89
all 10442
imp 10443 89
* 10440 5
= 10395 10445
imp 10446 89
all 10447
imp 10448 89
imp 10444 10449
= 8293 17
imp 10451 89
all 10452
imp 10453 89
= 8293 69
imp 10455 89
all 10456
imp 10457 89
imp 10454 10458
all 10459
* 193 661
s 10461
spec 449 10462 1639
spec 10460 8055 10463
spec 10450 10400 10464
= 7 240
imp 10466 89
all 10467
imp 10468 89
= 10370 10440
imp 10470 89
all 10471
imp 10472 89
imp 8363 10473
spec 10474 1 1639
spec 210 1 1639
spec 209 127 10476
spec 452 1 1639
spec 451 127 10478
mp 10354 10479 1639
mp 2733 10477 10480
mp 10433 10481 1639
mp 10469 10475 10482
mp 8370 10465 10483
mp 10438 1639 10484
intro 10485
* 7710 112
s 10487
* 10440 10488
= 10370 10489
imp 10490 89
all 10491
imp 10492 89
subst 1777 1 127 1639 2041
* 848 765
s 10495
* 10496 1
= 10497 5
imp 10498 89
all 10499
imp 10500 89
* 10400 8055
= 1 10434
* 8336 1
* 1 8336
= 10504 10505
spec 66 8055 1639
spec 10506 10400 10507
refl 10401
law 10509
subst 10503 10401 10502 10508 10510
* 6660 1
= 10512 10356
imp 10513 89
all 10514
imp 10515 89
= 10497 10488
imp 10517 89
all 10518
imp 10519 89
* 10488 5
= 10497 10521
imp 10522 89
all 10523
imp 10524 89
imp 10520 10525
* 1022 798
s 10527
* 10528 1
= 10529 17
imp 10530 89
all 10531
imp 10532 89
= 10529 69
imp 10534 89
all 10535
imp 10536 89
imp 10533 10537
all 10538
spec 449 6631 1639
spec 10539 10400 10540
spec 10526 8055 10541
* 6631 17
= 10543 10400
spec 10514 17 1639
mp 10544 10545 1639
intro 10546
mp 10516 10542 10547
subst 10501 10502 10401 10511 10548
subst 10493 127 1 10494 10549
mp 10438 1639 10550
intro 10551
mp 10433 10486 10552
intro 10553
dne 10554
subst 10399 10401 10405 10431 10555
intro 10556
gen 10557
mp 10391 10394 10558
intro 10559
mp 10381 1639 10560
intro 10561
gen 10562
mp 10278 1639 10563
intro 10564
dne 10565
mp 10365 1639 10566
intro 10567
gen 10568
mp 10281 10350 10569
intro 10570
dne 10571
mp 10274 1639 10572
intro 10573
gen 10574
mp 10200 10259 10575
intro 10576
dne 10577
intro 10578
intro 10579
gen 10580
mp 10215 10255 10581
mp 10203 10207 10582
intro 10583
intro 10584
gen 10585
gen 10586
mp 605 10196 10587
intro 10588
s 148
* 17 10590
+ 10591 5
* 112 10592
s 10593
= 10594 1
* 17 17
* 5 10596
* 1 10597
* 1 17
+ 10599 2841
+ 10598 10600
+ 51 10601
s 517
* 10603 10590
= 1 10604
= 10604 1
+ 51 2841
+ 51 10599
* 10607 10608
+ 51 2843
+ 51 9246
* 10610 10611
= 10612 1
+ 10598 2841
+ 10608 10614
* 5 9250
+ 10616 2843
+ 10611 10617
= 10618 1
+ 10599 10614
+ 51 10620
+ 9246 10617
+ 51 10622
= 10623 416
+ 10616 1
+ 9246 10625
+ 9246 1
+ 10616 10627
= 10626 10628
+ 9269 8
+ 9269 1
+ 5 10631
= 10630 10632
all 10633
spec 34 10599 1639
spec 10634 10598 10635
spec 10629 2841 10636
refl 10621
law 10638
subst 10624 10620 10601 10637 10639
+ 10611 1
+ 51 10627
= 10641 10642
+ 8780 1
= 10644 10101
all 10645
spec 23 51 1639
spec 10646 10599 10647
spec 10643 10614 10648
subst 10619 10621 10602 10640 10649
* 51 10608
* 2841 10608
+ 10651 10652
* 51 10611
* 2843 10611
+ 10654 10655
= 10656 1
+ 10608 10652
+ 10611 10655
= 10659 10641
= 10655 1
+ 2841 10598
+ 2843 1
+ 1 2843
= 10663 10664
spec 15 2841 1639
spec 10665 10598 10666
* 2841 10599
+ 9565 10668
* 2843 51
* 2843 9246
+ 10670 10671
= 10672 1
+ 2841 10668
+ 2843 10671
= 10675 10663
= 10671 1
* 1 10596
* 5 10678
* 5 9249
* 17 10680
= 10681 1
* 64 10596
spec 9574 10596 9575
* 59 10596
* 69 9249
* 1 9249
= 10686 10687
= 70 10599
spec 66 5 1639
spec 10689 1 10690
refl 10685
law 10692
subst 10688 59 64 10691 10693
= 1 10686
spec 2867 1 2868
spec 84 10596 10696
subst 10695 10685 10679 10697 10693
subst 10682 10685 10683 10694 10698
subst 10682 10683 10598 10684 10699
* 17 10599
* 5 10701
* 112 9246
* 17 10703
= 10704 70
= 10703 1
* 10599 17
* 9246 1
* 5 438
= 10708 10709
spec 85 17 9117
spec 10710 17 10711
* 70 17
* 148 112
= 10714 2875
spec 2898 1 2899
refl 10713
law 10717
subst 10715 70 10599 10716 10718
= 1 10714
spec 9504 1 9505
spec 2866 17 10721
subst 10720 10713 10701 10722 10718
subst 10706 10713 10707 10719 10723
subst 10706 10707 10678 10712 10724
refl 10702
law 10726
subst 10705 10701 10678 10725 10727
spec 2909 10599 2910
subst 10677 10702 10679 10728 10729
subst 10677 10679 10598 10700 10730
refl 10674
law 10732
subst 10676 10668 10598 10731 10733
+ 1 10671
= 10672 10735
spec 53 2841 1639
refl 10669
law 10738
subst 10736 9565 2841 10737 10739
subst 10673 10674 10662 10734 10740
* 2843 416
+ 10670 2907
= 10742 10743
* 9271 8
* 9271 5
+ 10746 9498
= 10745 10747
all 10748
spec 74 2841 1639
spec 10749 51 10750
spec 10744 10599 10751
subst 10661 10669 10662 10741 10752
subst 10661 10662 10614 10667 10753
refl 10658
law 10755
subst 10660 10652 10614 10754 10756
+ 1 10655
= 10656 10758
= 10654 1
* 51 51
* 51 10599
+ 10761 10762
* 51 9246
+ 10761 10764
= 10765 1
+ 51 10762
+ 51 10764
= 10768 416
spec 56 10599 1639
refl 10767
law 10771
subst 10769 10762 10599 10770 10772
+ 1 10764
= 10765 10774
spec 56 51 1639
refl 10763
law 10777
subst 10775 10761 51 10776 10778
subst 10766 10767 10608 10773 10779
* 51 416
+ 10761 55
= 10781 10782
spec 10070 51 10071
spec 10783 10599 10784
subst 10760 10763 10608 10780 10785
refl 10653
law 10787
subst 10759 10651 10608 10786 10788
subst 10657 10658 10615 10757 10789
* 10610 1
+ 55 2907
= 10791 10792
spec 8784 2841 8785
spec 10793 10608 10794
subst 10613 10653 10615 10790 10795
subst 10613 10615 10602 10650 10796
* 10607 566
* 10610 10590
= 10799 10791
= 10590 1
+ 10599 51
+ 1 9246
= 10627 10803
spec 15 10599 1639
spec 10804 51 10805
s 10599
+ 9246 51
= 1 10808
= 10808 1
+ 10599 0
s 10811
+ 9246 0
s 10813
= 10814 193
add0 10599
law 10816
refl 10812
law 10818
subst 10815 10811 10599 10817 10819
addS 10599 0
law 10821
subst 10810 10812 10807 10820 10822
refl 10802
law 10824
subst 10809 10802 10807 10823 10825
= 10590 193
refl 566
law 10828
subst 10827 70 10599 10716 10829
subst 10801 10807 10802 10826 10830
subst 10801 10802 10608 10806 10831
refl 10798
law 10833
subst 10800 566 10608 10832 10834
* 1 10590
= 10604 10836
= 10603 1
+ 2841 51
spec 10665 51 10666
s 2841
+ 2843 51
= 1 10842
= 10842 1
+ 2841 0
s 10845
+ 2843 0
s 10847
= 10848 193
add0 2841
law 10850
refl 10846
law 10852
subst 10849 10845 2841 10851 10853
addS 2841 0
law 10855
subst 10844 10846 10841 10854 10856
refl 10839
law 10858
subst 10843 10839 10841 10857 10859
= 10603 193
refl 571
law 10862
subst 10861 69 2841 2900 10863
subst 10838 10841 10839 10860 10864
subst 10838 10839 10607 10840 10865
refl 572
law 10867
subst 10837 571 10607 10866 10868
subst 10606 10798 10609 10835 10869
subst 10606 10609 10602 10797 10870
subst 10605 572 10602 10871 10868
+ 10601 51
+ 9246 2843
+ 10616 10874
+ 10875 51
= 10876 1
+ 51 10600
+ 10598 10878
+ 10616 416
+ 51 10625
= 10880 10881
* 17 9274
+ 10883 8
+ 10883 1
+ 5 10885
= 10884 10886
all 10887
spec 34 10598 1639
spec 10888 51 10889
spec 10882 10600 10890
+ 10600 51
+ 10598 10892
+ 10874 51
+ 10616 10894
= 10895 10625
= 10894 1
+ 10599 10607
+ 9246 416
= 10899 10642
spec 10634 51 10635
spec 10900 2841 10901
+ 10599 10839
+ 9246 10842
= 10904 10627
refl 10903
law 10906
subst 10905 10839 10607 10840 10907
+ 10874 1
+ 9246 10663
= 10909 10910
+ 9269 5
+ 10912 1
= 10913 10630
all 10914
spec 23 10599 1639
spec 10915 2841 10916
spec 10911 51 10917
subst 10897 10903 10898 10908 10918
subst 10897 10898 10878 10902 10919
refl 10893
law 10921
subst 10896 10892 10878 10920 10922
+ 10875 1
+ 10616 10909
= 10924 10925
+ 10883 5
+ 10927 1
= 10928 10884
all 10929
spec 23 10598 1639
spec 10930 10600 10931
spec 10926 51 10932
subst 10877 10893 10879 10923 10933
subst 10877 10879 10602 10891 10934
s 10601
= 1 10876
+ 10601 0
s 10938
+ 10875 0
s 10940
= 10941 193
add0 10601
law 10943
refl 10939
law 10945
subst 10942 10938 10601 10944 10946
addS 10601 0
law 10948
subst 10877 10939 10936 10947 10949
refl 10873
law 10951
subst 10937 10873 10936 10950 10952
= 10594 193
= 10593 1
* 1 2841
+ 10956 5
+ 1 10957
* 17 10958
* 5 2843
+ 10960 17
+ 5 10961
* 112 10962
= 10963 1
* 17 10957
+ 70 10965
* 112 10961
+ 148 10967
= 10968 1
+ 10599 10965
+ 9246 10967
= 10971 10627
= 10967 1
* 17 10956
+ 10974 69
* 112 10960
+ 10976 517
= 10977 1
+ 10598 69
+ 10616 517
= 10980 10625
refl 10979
law 10982
subst 10981 69 2841 2900 10983
+ 1 517
= 10977 10985
= 10976 1
* 17 2841
* 1 10988
* 5 9959
= 10990 59
= 9959 1
* 2841 17
spec 2909 17 2910
* 69 17
= 9965 2875
refl 10995
law 10997
subst 10996 69 2841 2900 10998
= 1 9965
* 517 1
* 112 70
= 11001 11002
spec 9504 5 9505
spec 11003 17 11004
subst 11000 10995 10988 11005 10998
subst 10992 10995 10993 10999 11006
subst 10992 10993 10597 10994 11007
refl 10989
law 11009
subst 10991 10988 10597 11008 11010
* 10599 2841
spec 10710 2841 10711
* 70 2841
* 148 2843
= 11015 9248
refl 11014
law 11017
subst 11016 70 10599 10716 11018
= 1 11015
spec 2866 2841 10721
subst 11020 11014 10974 11021 11018
subst 10987 11014 11012 11019 11022
subst 10987 11012 10989 11013 11023
subst 10987 10989 10598 11011 11024
refl 10975
law 11026
subst 10986 10974 10598 11025 11027
subst 10978 10979 10614 10984 11028
+ 10960 1
* 112 11030
+ 10976 438
= 11031 11032
spec 9471 10956 9472
spec 11033 5 11034
subst 10973 10975 10614 11029 11035
refl 10970
law 11037
subst 10972 10965 10614 11036 11038
+ 1 10967
= 10968 11040
refl 10966
law 11042
subst 11041 70 10599 10716 11043
subst 10969 10970 10620 11039 11044
spec 9471 1 9472
spec 8630 10957 11046
subst 10964 10966 10620 11045 11047
subst 10964 10620 10601 10637 11048
= 10593 438
= 10592 1
+ 10957 1
+ 10961 5
= 11053 1
+ 10956 13
+ 10960 8
+ 5 11030
= 11056 11057
* 17 9271
+ 11059 8
+ 11059 1
+ 5 11061
= 11060 11062
all 11063
spec 34 10956 1639
spec 11064 1 11065
spec 11058 5 11066
+ 10956 8
+ 10960 18
= 11069 11030
refl 11068
law 11071
subst 11070 8 13 8828 11072
+ 10961 1
+ 10960 25
= 11074 11075
+ 11059 5
+ 11077 1
= 11078 11060
all 11079
spec 23 10956 1639
spec 11080 5 11081
spec 11076 1 11082
subst 11054 11068 11055 11073 11083
subst 11054 11055 10958 11067 11084
= 10592 13
= 10591 1
* 5 10608
* 17 10611
= 11089 1
+ 5 10956
spec 7960 10956 7961
* 5 10599
+ 8614 11093
* 17 9246
+ 8617 11095
= 11096 1
+ 5 11093
+ 17 11095
= 11099 25
= 11095 1
* 64 17
spec 9574 17 9575
* 59 17
* 69 112
= 11105 2875
refl 11104
law 11107
subst 11106 59 64 10691 11108
= 1 11105
spec 84 17 10696
subst 11110 11104 11093 11111 11108
subst 11101 11104 11102 11109 11112
subst 11101 11102 10956 11103 11113
refl 11098
law 11115
subst 11100 11093 10956 11114 11116
+ 1 11095
= 11096 11118
refl 11094
law 11120
subst 11119 8614 5 8640 11121
subst 11097 11098 11091 11117 11122
spec 8647 10599 8648
subst 11090 11094 11091 11123 11124
subst 11090 11091 10957 11092 11125
= 10591 70
refl 567
law 11128
subst 11127 566 10608 10832 11129
subst 11087 11088 10957 11126 11130
refl 568
law 11132
subst 11086 567 10957 11131 11133
subst 11051 11052 10958 11085 11134
refl 569
law 11136
subst 11050 568 10958 11135 11137
subst 10955 10959 10601 11049 11138
refl 570
law 11140
subst 10954 569 10601 11139 11141
subst 10595 10936 10873 10953 11142
subst 10595 10873 10602 10935 11143
subst 10595 10602 572 10872 11144
gen 11145
gen 11146
gen 11147
mp 576 10589 11148
intro 11149
* 6006 5
* 6631 1
s 11152
= 11151 11153
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
= 58 240
imp 11161 89
all 11162
spec 7407 193 1639
spec 420 1 1639
mp 420 11164 11165
imp 710 186
imp 7262 11167
spec 10240 17 10241
spec 11168 112 11169
+ 193 5
= 11171 17
spec 585 5 1639
+ 6 17
= 11174 1
+ 51 13
+ 168 5
= 1 11177
= 11177 1
+ 51 17
+ 11180 5
= 11181 1
+ 51 18
= 11183 416
refl 10101
law 11185
subst 11184 8 13 8828 11186
+ 11180 1
+ 51 25
= 11188 11189
spec 10646 5 10647
spec 11190 1 11191
subst 11182 10101 11176 11187 11192
= 11177 13
= 168 1
+ 5 51
spec 7960 51 7961
+ 17 51
= 1 11198
= 11198 1
+ 5 0
s 11201
+ 17 0
s 11203
= 11204 193
add0 5
law 11206
refl 11202
law 11208
subst 11205 11201 5 11207 11209
addS 5 0
law 11211
subst 11200 11202 6 11210 11212
refl 11196
law 11214
subst 11199 11196 6 11213 11215
subst 11195 11196 8780 11197 11216
refl 7
law 11218
subst 11194 6 8780 11217 11219
subst 11179 10644 11176 11193 11220
subst 11178 7 11176 11221 11219
+ 416 5
spec 10646 1 10647
spec 10645 5 11224
= 11174 42
= 6 1
+ 1 51
spec 15 1 1639
spec 14 51 11229
= 1 11196
= 11196 1
+ 1 0
s 11233
= 11202 193
add0 1
law 11236
refl 11234
law 11238
subst 11235 11233 1 11237 11239
addS 1 0
law 11241
subst 11232 11234 193 11240 11242
refl 11228
law 11244
subst 11231 11228 193 11243 11245
subst 11227 11228 416 11230 11246
refl 11171
law 11248
subst 11226 193 416 11247 11249
subst 11175 11223 11176 11225 11250
subst 11175 11176 7 11222 11251
subst 11175 7 17 1639 11252
mp 11172 11173 11253
intro 11254
mp 587 11170 11255
mp 1311 11256 1639
mp 7982 11166 11257
* 7561 5
s 10512
= 11259 11260
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
* 6006 1
* 6005 6005
* 6005 11269
s 11270
= 11268 11271
imp 11272 89
all 11273
= 416 6005
imp 11275 89
all 11276
imp 11277 89
spec 515 544 1639
spec 4955 240 4956
mp 4945 11280 4958
mp 7454 11281 1639
mp 11278 11279 11282
* 241 765
s 11284
* 11285 5
s 10497
= 11286 11287
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
* 238 17
* 238 7560
* 11295 11296
+ 11297 5
* 7561 11298
= 11299 11260
imp 11300 89
all 11301
imp 11302 89
* 261 6005
* 4477 11304
+ 11305 1
spec 11292 11306 1639
* 6006 11306
* 6631 11305
s 11309
= 11308 11310
spec 11301 11305 1639
= 11299 1
* 6006 11305
+ 11314 11268
* 7561 11297
+ 11316 11259
= 11317 1
+ 11314 11271
* 7560 7560
* 7560 11320
s 11321
+ 11316 11322
= 11323 1
* 662 11305
s 11325
+ 11314 11326
* 6569 11297
s 11328
+ 11316 11329
= 11330 1
+ 6006 662
* 11332 11305
s 11333
+ 7561 6569
* 11335 11297
s 11336
* 1 11297
s 11338
= 11337 11339
= 1 6660
= 6660 1
+ 261 168
* 11343 661
s 11344
+ 238 261
* 11346 668
s 11347
= 11348 1
+ 6005 662
s 11350
= 1 11335
+ 7561 1
+ 7560 1
s 11354
= 11353 11355
spec 11 6005 1639
spec 11356 662 11357
refl 11332
law 11359
subst 11352 11332 11351 11358 11360
= 11348 193
* 11346 1
+ 249 266
= 11363 11364
+ 241 5
* 11366 1
+ 4837 59
= 11367 11368
all 11369
spec 80 261 1639
spec 11370 168 11371
spec 11365 661 11372
refl 11345
law 11374
subst 11362 11344 11350 11373 11375
subst 11349 11351 11332 11361 11376
s 3967
= 6660 11378
+ 261 17
s 11380
= 1 11346
addS 261 17
law 11383
refl 11343
law 11385
subst 11382 11343 11381 11384 11386
= 241 193
+ 238 112
= 1 11389
refl 11380
law 11391
subst 11390 11380 127 1639 11392
refl 238
law 11394
subst 11388 127 11380 11393 11395
subst 8791 11381 11343 11387 11396
refl 6631
law 11398
subst 11379 238 11343 11397 11399
subst 11342 11345 11332 11377 11400
subst 11341 6631 11332 11401 11399
refl 11334
law 11403
subst 11340 11332 6631 11402 11404
+ 11314 11325
s 11406
+ 11316 11328
s 11408
= 11409 193
= 1 11336
* 11335 1
* 7561 1
* 6569 1
+ 11413 11414
= 11412 11415
+ 11285 5
* 11417 1
* 11285 1
+ 11419 59
= 11418 11420
all 11421
spec 80 6006 1639
spec 11422 662 11423
spec 11416 11305 11424
refl 11333
law 11426
subst 11411 11333 11406 11425 11427
refl 11407
law 11429
subst 11410 11406 11333 11428 11430
addS 11314 11325
law 11432
subst 11331 11407 11334 11431 11433
subst 11331 11334 11310 11405 11434
+ 11316 193
= 11323 11436
= 1 11328
= 11328 1
* 168 4477
* 661 11304
* 11440 11441
* 668 11296
* 1 11443
= 11444 11321
* 261 11295
= 1 11446
= 11446 1
* 261 381
* 238 5757
= 11450 249
refl 11449
law 11452
subst 11451 381 661 1639 11453
+ 10960 9246
+ 2841 11455
+ 5 11456
= 1 11450
= 11450 1
+ 5 2841
* 9413 11460
* 8762 9252
= 11462 1
+ 11460 11455
+ 9252 1
+ 17 10663
= 11465 11466
spec 8521 2841 8522
spec 11467 11455 11468
* 51 11460
* 112 11460
+ 11470 11471
* 51 9252
* 127 9252
+ 11473 11474
= 11475 1
+ 11460 11471
+ 9252 11474
= 11478 11465
= 11474 1
+ 9246 10960
+ 1 9269
= 10631 11482
spec 15 9246 1639
spec 11483 10960 11484
* 112 2841
+ 148 11486
* 127 2843
+ 146 11488
= 11489 1
+ 9246 11486
+ 9269 11488
= 11492 10631
= 11488 1
* 5 517
* 17 4179
= 11496 70
refl 11495
law 11498
subst 11497 517 2843 9665 11499
* 9246 17
* 9269 1
* 17 9120
= 11502 11503
spec 2867 112 2868
spec 11504 17 11505
* 148 17
* 146 112
= 11508 2875
refl 11507
law 11510
subst 11509 148 9246 10000 11511
= 1 11508
* 146 1
* 127 70
= 11514 11515
spec 9975 5 9976
spec 11516 17 11517
subst 11513 11507 11486 11518 11511
subst 11494 11507 11501 11512 11519
subst 11494 11501 11495 11506 11520
subst 11494 11495 10960 11500 11521
refl 11491
law 11523
subst 11493 11486 10960 11522 11524
+ 1 11488
= 11489 11526
refl 11487
law 11528
subst 11527 148 9246 10000 11529
subst 11490 11491 11481 11525 11530
* 127 25
+ 146 9120
= 11532 11533
* 240 8
+ 2871 8777
= 11535 11536
all 11537
spec 74 112 1639
spec 11538 5 11539
spec 11534 2841 11540
subst 11480 11487 11481 11531 11541
subst 11480 11481 11455 11485 11542
refl 11477
law 11544
subst 11479 11471 11455 11543 11545
+ 1 11474
= 11475 11547
= 11473 1
* 51 2841
+ 362 11550
+ 5089 10045
= 11552 1
+ 5 11550
+ 17 10045
= 11555 25
spec 56 2841 1639
refl 11554
law 11558
subst 11556 11550 2841 11557 11559
+ 1 10045
= 11552 11561
refl 11551
law 11563
subst 11562 362 5 10059 11564
subst 11553 11554 11460 11560 11565
spec 10066 2841 10072
subst 11549 11551 11460 11566 11567
refl 11472
law 11569
subst 11548 11470 11460 11568 11570
subst 11476 11477 11464 11546 11571
spec 10167 11460 10168
subst 11463 11472 11464 11572 11573
subst 11463 11464 11457 11469 11574
* 9413 381
* 8762 5757
= 11577 10165
= 5757 1
* 11180 5
* 9413 17
= 11581 1
+ 362 69
+ 5089 517
= 11584 1
+ 5 69
+ 17 517
= 11587 25
refl 11586
law 11589
subst 11588 69 2841 2900 11590
= 11584 10985
refl 11583
law 11593
subst 11592 362 5 10059 11594
subst 11585 11586 11460 11591 11595
= 10146 10149
spec 8784 17 8785
spec 11597 5 11598
subst 11582 11583 11460 11596 11599
= 5757 10599
= 261 1
spec 7092 51 7093
= 1 9619
= 9619 1
= 9624 193
add0 17
law 11607
refl 11204
law 11609
subst 11606 11203 17 11608 11610
addS 17 0
law 11612
subst 11605 11204 168 11611 11613
refl 11198
law 11615
subst 11604 11198 168 11614 11616
subst 11602 11198 11180 11603 11617
refl 381
law 11619
subst 11601 168 11180 11618 11620
subst 11579 11580 11460 11600 11621
refl 11576
law 11623
subst 11578 381 11460 11622 11624
* 1 5757
= 11450 11626
subst 11627 261 9413 9637 11453
subst 11459 11576 11461 11625 11628
subst 11459 11461 11457 11575 11629
subst 11458 11449 11457 11630 11453
+ 5 9246
* 11180 11632
+ 17 9269
* 9413 11634
= 11635 1
+ 2841 10960
+ 11632 11637
+ 2843 11059
+ 11634 11639
= 11640 1
+ 9246 11637
+ 5 11642
+ 9269 11639
+ 17 11644
= 11645 25
= 11644 1
+ 2841 11481
+ 9269 11059
+ 2843 11649
= 11650 10663
refl 11648
law 11652
subst 11651 11481 11455 11485 11653
+ 9269 10663
+ 2843 10631
= 11655 11656
+ 9384 8
+ 9384 1
+ 5 11659
= 11658 11660
all 11661
spec 34 9246 1639
spec 11662 2841 11663
spec 11657 10960 11664
subst 11647 11648 11456 11654 11665
refl 11643
law 11667
subst 11646 11642 11456 11666 11668
+ 11634 1
+ 17 10631
= 11670 11671
spec 8521 9246 8522
spec 11672 11637 11673
subst 11641 11643 11457 11669 11674
* 51 11632
* 17 11632
+ 11676 11677
* 51 11634
* 112 11634
+ 11679 11680
= 11681 1
+ 11632 11677
+ 11634 11680
= 11684 11670
= 11680 1
+ 69 11095
* 112 9269
+ 517 11688
= 11689 1
+ 2841 11095
+ 2843 11688
= 11692 10663
= 11688 1
* 2841 112
spec 2909 112 2910
* 517 127
= 11697 9112
refl 11105
law 11699
subst 11698 69 2841 2900 11700
= 1 11697
spec 11003 112 11004
subst 11702 11105 11095 11703 11700
subst 11694 11105 11695 11701 11704
subst 11694 11695 10960 11696 11705
refl 11691
law 11707
subst 11693 11095 10960 11706 11708
+ 1 11688
= 11689 11710
refl 11687
law 11712
subst 11711 69 2841 2900 11713
subst 11690 11691 11637 11709 11714
* 112 25
+ 517 438
= 11716 11717
spec 9471 5 9472
spec 11718 9246 11719
subst 11686 11687 11637 11715 11720
refl 11683
law 11722
subst 11685 11677 11637 11721 11723
+ 1 11680
= 11681 11725
= 11679 1
+ 362 10764
* 51 9269
+ 5089 11729
= 11730 1
+ 5 10764
+ 17 11729
= 11733 25
spec 56 9246 1639
refl 11732
law 11736
subst 11734 10764 9246 11735 11737
+ 1 11729
= 11730 11739
refl 11728
law 11741
subst 11740 362 5 10059 11742
subst 11731 11732 11632 11738 11743
spec 10066 9246 10072
subst 11727 11728 11632 11744 11745
refl 11678
law 11747
subst 11726 11676 11632 11746 11748
subst 11682 11683 11638 11724 11749
spec 11597 11632 11598
subst 11636 11678 11638 11750 11751
subst 11636 11638 11457 11675 11752
* 11180 4477
* 9413 11295
= 11755 10146
= 11295 1
* 9413 5
* 8762 17
= 11759 1
+ 362 148
+ 5089 146
= 11762 1
+ 5 148
+ 17 146
= 11765 25
refl 11764
law 11767
subst 11766 148 9246 10000 11768
+ 1 146
= 11762 11770
refl 11761
law 11772
subst 11771 362 5 10059 11773
subst 11763 11764 11632 11769 11774
spec 10167 5 10168
subst 11760 11761 11632 11775 11776
= 11295 10599
refl 4477
law 11779
subst 11778 261 9413 9637 11780
subst 11757 11758 11632 11777 11781
refl 11754
law 11783
subst 11756 4477 11632 11782 11784
* 1 11295
= 11446 11786
refl 11440
law 11788
subst 11787 168 11180 11618 11789
subst 11448 11754 11633 11785 11790
subst 11448 11633 11457 11753 11791
subst 11448 11457 11449 11631 11792
subst 11448 11449 6005 11454 11793
subst 11447 11440 6005 11794 11789
* 7560 1
= 11796 11321
= 1 11443
= 11443 1
* 661 261
* 11800 6005
* 668 238
* 11802 7560
* 1 7560
= 11803 11804
spec 3981 261 3982
refl 11801
law 11807
subst 11805 11800 6005 11806 11808
= 1 11803
* 11802 1
* 668 249
= 11811 11812
spec 4012 261 4013
spec 11813 6005 11814
subst 11810 11801 11441 11815 11808
subst 11799 11801 11269 11809 11816
refl 11441
law 11818
subst 11798 11441 11269 11817 11819
refl 11270
law 11821
subst 11797 11269 11441 11820 11822
subst 11445 6005 11440 11795 11823
* 11295 1
* 6569 11825
* 11446 2824
= 11826 11827
* 6615 59
* 765 1
* 246 11830
= 11829 11831
all 11832
* 4849 59
* 952 70
= 11834 11835
all 11836
all 11837
spec 523 168 1639
spec 11838 661 11839
spec 11833 4477 11840
spec 11828 11304 11841
subst 11439 11442 11270 11824 11842
refl 11325
law 11844
subst 11438 11325 11270 11843 11845
refl 11319
law 11847
subst 11437 11270 11325 11846 11848
subst 11324 11327 11310 11435 11849
+ 11316 1
= 11317 11851
refl 11315
law 11853
subst 11852 11268 11271 1639 11854
subst 11318 11319 11310 11850 11855
+ 11297 1
* 7561 11857
+ 11316 11413
= 11858 11859
* 11285 8
+ 11286 11419
= 11861 11862
all 11863
spec 74 6006 1639
spec 11864 11305 11865
spec 11860 1 11866
subst 11313 11315 11310 11856 11867
mp 11311 11312 11868
intro 11869
mp 11303 11307 11870
intro 11871
mp 11294 1639 11872
intro 11873
gen 11874
mp 11274 11283 11875
intro 11876
dne 11877
mp 11267 1639 11878
intro 11879
gen 11880
mp 11163 11258 11881
intro 11882
dne 11883
mp 11160 1639 11884
intro 11885
gen 11886
mp 233 1639 11887
intro 11888
dne 11889
intro 11890
intro 11891
intro 11892
intro 11893
gen 11894
gen 11895
gen 11896
gen 11897
mp 565 11150 11898
intro 11899
* 4179 69
= 11901 1
* 112 83
* 112 69
* 127 11904
= 11905 1
* 112 9573
* 146 148
= 1 11908
spec 11516 70 11517
refl 519
law 11911
subst 11909 519 11907 11910 11912
= 11905 9120
= 11904 1
* 17 148
= 1 11916
= 11916 1
= 11916 70
refl 9573
law 11920
subst 11919 70 10599 10716 11921
subst 11918 11093 10956 11114 11922
subst 11917 9573 10956 11923 11921
* 17 64
= 11486 1
* 1 69
= 11495 59
refl 11927
law 11929
subst 11928 69 2841 2900 11930
* 10599 5
spec 10710 5 10711
* 70 5
= 11507 10599
refl 11934
law 11936
subst 11935 70 10599 10716 11937
= 1 11507
spec 2866 5 10721
subst 11939 11934 11925 11940 11937
subst 11926 11934 11932 11938 11941
subst 11926 11932 11927 11933 11942
subst 11926 11927 10956 11931 11943
= 11904 438
refl 83
law 11946
subst 11945 59 64 10691 11947
subst 11915 11925 10956 11944 11948
subst 11915 10956 9573 11924 11949
refl 11903
law 11951
subst 11914 83 9573 11950 11952
subst 11906 11907 519 11913 11953
spec 9974 59 9977
subst 11902 11903 519 11954 11955
gen 11956
gen 11957
gen 11958
gen 11959
mp 524 11900 11960
intro 11961
spec 506 1 1639
mp 429 11963 1639
* 17 10596
s 11965
= 979 11966
imp 11967 89
all 11968
imp 11969 89
s 59
* 6 11971
= 11972 510
spec 11968 11971 1639
s 64
* 193 11975
* 1 1
* 1 11977
s 11978
= 11976 11979
subst 1643 5 193 1639 1774
* 6 5
s 11982
* 6250 11983
= 11984 1
+ 11977 11978
+ 11977 11986
+ 11977 11987
+ 1 11988
+ 1 11989
+ 1 11990
+ 51 11991
+ 51 11992
* 193 193
* 193 11994
s 11995
* 6 6
* 6 11997
s 11998
= 1 11999
= 11999 1
+ 11992 51
+ 508 509
+ 508 12003
+ 508 12004
+ 5 12005
+ 5 12006
+ 5 12007
+ 51 12008
+ 12009 51
= 12010 1
+ 11991 51
+ 51 12012
+ 12008 51
+ 51 12014
= 12015 416
= 12014 1
+ 51 11990
+ 1 12018
spec 10102 11990 10104
+ 11990 51
+ 1 12021
+ 12007 51
+ 5 12023
= 12024 8
= 12023 1
+ 51 11989
+ 1 12027
spec 10102 11989 10104
+ 11989 51
+ 1 12030
+ 12006 51
+ 5 12032
= 12033 8
= 12032 1
+ 51 11988
+ 1 12036
spec 10102 11988 10104
+ 11988 51
+ 1 12039
+ 12005 51
+ 5 12041
= 12042 8
= 12041 1
+ 51 11987
+ 11977 12045
+ 508 416
+ 508 1
+ 51 12048
= 12047 12049
+ 10596 8
+ 10596 1
+ 5 12052
= 12051 12053
all 12054
spec 34 11977 1639
spec 12055 51 12056
spec 12050 11987 12057
+ 11987 51
+ 11977 12059
+ 12004 51
+ 508 12061
= 12062 12048
= 12061 1
+ 51 11986
+ 11977 12065
spec 12050 11986 12057
+ 11986 51
+ 11977 12068
+ 12003 51
+ 508 12070
= 12071 12048
= 12070 1
+ 51 11978
+ 11977 12074
spec 12050 11978 12057
+ 11978 51
+ 11977 12077
+ 509 51
+ 508 12079
= 12080 12048
+ 509 1
+ 1 509
= 12082 12083
spec 15 11978 1639
spec 12084 51 12085
refl 12078
law 12087
subst 12081 12077 12074 12086 12088
+ 12003 1
+ 508 12082
= 12090 12091
+ 10596 5
+ 12093 1
= 12094 12051
all 12095
spec 23 11977 1639
spec 12096 11978 12097
spec 12092 51 12098
subst 12073 12078 12075 12089 12099
subst 12073 12075 12065 12076 12100
refl 12069
law 12102
subst 12072 12068 12065 12101 12103
+ 12004 1
+ 508 12090
= 12105 12106
spec 12096 11986 12097
spec 12107 51 12108
subst 12064 12069 12066 12104 12109
subst 12064 12066 12045 12067 12110
refl 12060
law 12112
subst 12063 12059 12045 12111 12113
+ 12005 1
+ 508 12105
= 12115 12116
spec 12096 11987 12097
spec 12117 51 12118
subst 12044 12060 12046 12114 12119
subst 12044 12046 12036 12058 12120
refl 12040
law 12122
subst 12043 12039 12036 12121 12123
+ 12006 1
+ 5 12115
= 12125 12126
spec 22 11988 8563
spec 12127 51 12128
subst 12035 12040 12037 12124 12129
subst 12035 12037 12027 12038 12130
refl 12031
law 12132
subst 12034 12030 12027 12131 12133
+ 12007 1
+ 5 12125
= 12135 12136
spec 22 11989 8563
spec 12137 51 12138
subst 12026 12031 12028 12134 12139
subst 12026 12028 12018 12029 12140
refl 12022
law 12142
subst 12025 12021 12018 12141 12143
+ 12008 1
+ 5 12135
= 12145 12146
spec 22 11990 8563
spec 12147 51 12148
subst 12017 12022 12019 12144 12149
subst 12017 12019 11992 12020 12150
refl 12013
law 12152
subst 12016 12012 11992 12151 12153
+ 12009 1
+ 51 12145
= 12155 12156
spec 10646 11991 10647
spec 12157 51 12158
subst 12011 12013 11993 12154 12159
s 11992
= 1 12010
+ 11992 0
s 12163
+ 12009 0
s 12165
= 12166 193
add0 11992
law 12168
refl 12164
law 12170
subst 12167 12163 11992 12169 12171
addS 11992 0
law 12173
subst 12011 12164 12161 12172 12174
refl 12002
law 12176
subst 12162 12002 12161 12175 12177
= 11999 193
= 11998 1
+ 1 11977
+ 1 12181
+ 51 12182
* 416 12183
+ 5 508
+ 5 12185
+ 51 12186
* 8780 12187
= 12188 1
+ 1 11987
+ 12183 12190
+ 5 12004
+ 12187 12192
= 12193 1
+ 12182 12190
+ 51 12195
+ 12186 12192
+ 51 12197
= 12198 416
= 12197 1
+ 12181 12190
+ 1 12201
+ 12185 12192
+ 5 12203
= 12204 8
= 12203 1
+ 11977 12190
+ 1 12207
+ 508 12192
+ 5 12209
= 12210 8
+ 508 8
+ 5 12048
= 12212 12213
spec 12055 1 12056
spec 12214 11987 12215
refl 12208
law 12217
subst 12211 12207 11989 12216 12218
+ 12185 1
= 12220 12213
spec 22 11977 8563
spec 12221 12190 12222
subst 12206 12208 11990 12219 12223
refl 12202
law 12225
subst 12205 12201 11990 12224 12226
+ 12186 1
+ 5 12220
= 12228 12229
spec 22 12181 8563
spec 12230 12190 12231
subst 12200 12202 11991 12227 12232
refl 12196
law 12234
subst 12199 12195 11991 12233 12235
+ 12187 1
+ 51 12228
= 12237 12238
spec 10646 12182 10647
spec 12239 12190 12240
subst 12194 12196 11992 12236 12241
* 51 12183
* 1 12183
+ 12243 12244
* 51 12187
* 5 12187
+ 12246 12247
= 12248 1
+ 12183 12244
+ 12187 12247
= 12251 12237
= 12247 1
* 1 12182
+ 52 12254
* 5 12186
+ 8614 12256
= 12257 1
+ 1 12254
+ 5 12256
= 12260 8
= 12256 1
* 1 12181
+ 11977 12263
* 5 12185
+ 508 12265
= 12266 12048
* 5 8
+ 508 59
= 12268 12269
spec 73 1 8668
spec 12270 11977 12271
refl 12264
law 12273
subst 12267 12263 11986 12272 12274
spec 12270 12181 12271
subst 12262 12264 11987 12275 12276
refl 12259
law 12278
subst 12261 12254 11987 12277 12279
+ 1 12256
= 12257 12281
refl 12255
law 12283
subst 12282 52 1 2411 12284
subst 12258 12259 12190 12280 12285
spec 8682 12182 8683
subst 12253 12255 12190 12286 12287
refl 12250
law 12289
subst 12252 12244 12190 12288 12290
+ 1 12247
= 12248 12292
= 12246 1
* 51 12182
+ 10761 12295
* 51 12186
+ 10761 12297
= 12298 1
+ 51 12295
+ 51 12297
= 12301 416
= 12297 1
* 51 12181
+ 55 12304
* 51 12185
+ 362 12306
= 12307 1
+ 1 12304
+ 5 12306
= 12310 8
= 12306 1
* 51 11977
+ 55 12313
* 51 508
+ 362 12315
= 12316 1
+ 1 12313
+ 5 12315
= 12319 8
spec 56 11977 1639
refl 12318
law 12322
subst 12320 12313 11977 12321 12323
+ 1 12315
= 12316 12325
refl 12314
law 12327
subst 12326 55 1 2413 12328
subst 12317 12318 12181 12324 12329
spec 10070 1 10071
spec 10069 11977 12331
subst 12312 12314 12181 12330 12332
refl 12309
law 12334
subst 12311 12304 12181 12333 12335
+ 1 12306
= 12307 12337
refl 12305
law 12339
subst 12338 55 1 2413 12340
subst 12308 12309 12182 12336 12341
spec 10069 12181 12331
subst 12303 12305 12182 12342 12343
refl 12300
law 12345
subst 12302 12295 12182 12344 12346
+ 1 12297
= 12298 12348
refl 12296
law 12350
subst 12349 10761 51 10776 12351
subst 12299 12300 12183 12347 12352
spec 10783 12182 10784
subst 12294 12296 12183 12353 12354
refl 12245
law 12356
subst 12293 12243 12183 12355 12357
subst 12249 12250 12191 12291 12358
spec 8784 1 8785
spec 8783 12183 12360
subst 12189 12245 12191 12359 12361
subst 12189 12191 11992 12242 12362
* 416 11994
* 8780 11997
= 12365 8781
= 11997 1
* 416 416
* 8780 8780
= 12369 1
+ 416 12181
spec 10645 12181 11224
* 1 416
+ 10781 12373
* 51 8780
* 5 8780
+ 12375 12376
= 12377 1
+ 416 12373
+ 8780 12376
= 12380 10644
= 12376 1
+ 52 11977
+ 8614 508
+ 1 508
= 12384 12385
refl 12383
law 12387
subst 12386 52 1 2411 12388
spec 8682 1 8683
subst 12382 12383 12181 12389 12390
refl 12379
law 12392
subst 12381 12373 12181 12391 12393
+ 1 12376
= 12377 12395
= 12375 1
+ 10761 362
= 12398 1
+ 51 55
+ 51 362
= 12401 416
refl 12400
law 12403
subst 12402 55 1 2413 12404
+ 1 362
= 12398 12406
refl 10782
law 12408
subst 12407 10761 51 10776 12409
subst 12399 12400 416 12405 12410
spec 10783 1 10784
subst 12397 10782 416 12411 12412
refl 12374
law 12414
subst 12396 10781 416 12413 12415
subst 12378 12379 12371 12394 12416
spec 8783 416 12360
subst 12370 12374 12371 12417 12418
subst 12370 12371 12183 12372 12419
* 416 193
* 8780 6
= 12422 8781
refl 12421
law 12424
subst 12423 193 416 11247 12425
* 1 6
= 11997 12427
refl 11994
law 12429
subst 12428 193 416 11247 12430
subst 12367 12421 12368 12426 12431
subst 12367 12368 12183 12420 12432
refl 12364
law 12434
subst 12366 11994 12183 12433 12435
* 1 11997
= 11998 12437
refl 11995
law 12439
subst 12438 193 416 11247 12440
subst 12180 12364 12184 12436 12441
subst 12180 12184 11992 12363 12442
refl 11996
law 12444
subst 12179 11995 11992 12443 12445
subst 12001 12161 12002 12178 12446
subst 12001 12002 11993 12160 12447
subst 12000 11996 11993 12448 12445
+ 51 416
+ 51 12181
* 12450 12451
+ 51 8780
+ 51 12185
* 12453 12454
= 12455 1
+ 1 12190
+ 51 12457
+ 12451 12458
+ 5 12192
+ 51 12460
+ 12454 12461
= 12462 1
+ 12181 12458
+ 51 12464
+ 12185 12461
+ 51 12466
= 12467 416
= 12466 1
+ 11977 12458
+ 1 12470
+ 508 12461
+ 5 12472
= 12473 8
= 12472 1
+ 11977 12457
+ 51 12476
+ 508 12460
+ 51 12478
= 12479 416
= 12478 1
spec 12214 12190 12215
subst 12481 12208 11990 12219 12482
refl 12477
law 12484
subst 12480 12476 11990 12483 12485
spec 12050 12457 12057
subst 12475 12477 12018 12486 12487
refl 12471
law 12489
subst 12474 12470 12018 12488 12490
spec 12221 12458 12222
subst 12469 12471 12019 12491 12492
subst 12469 12019 11992 12020 12493
refl 12465
law 12495
subst 12468 12464 11992 12494 12496
+ 12454 1
+ 51 12220
= 12498 12499
spec 10646 12181 10647
spec 12500 12458 12501
subst 12463 12465 11993 12497 12502
* 51 12451
* 416 12451
+ 12504 12505
* 51 12454
* 8780 12454
+ 12507 12508
= 12509 1
+ 12451 12505
+ 12454 12508
= 12512 12498
= 12508 1
+ 1 11986
+ 12451 12515
+ 5 12003
+ 12454 12517
= 12518 1
+ 12181 12515
+ 51 12520
+ 12185 12517
+ 51 12522
= 12523 416
= 12522 1
+ 11977 12515
+ 1 12526
+ 508 12517
+ 5 12528
= 12529 8
spec 12214 11986 12215
refl 12527
law 12532
subst 12530 12526 12190 12531 12533
spec 12221 12515 12222
subst 12525 12527 12457 12534 12535
refl 12521
law 12537
subst 12524 12520 12457 12536 12538
spec 12500 12515 12501
subst 12519 12521 12458 12539 12540
* 1 12451
+ 12504 12542
* 5 12454
+ 12507 12544
= 12545 1
+ 12451 12542
+ 12454 12544
= 12548 12498
= 12544 1
+ 52 12263
+ 8614 12265
= 12552 1
+ 1 12263
+ 5 12265
= 12555 8
refl 12554
law 12557
subst 12556 12263 11986 12272 12558
+ 1 12265
= 12552 12560
refl 12551
law 12562
subst 12561 52 1 2411 12563
subst 12553 12554 12515 12559 12564
spec 8682 12181 8683
subst 12550 12551 12515 12565 12566
refl 12547
law 12568
subst 12549 12542 12515 12567 12569
+ 1 12544
= 12545 12571
= 12507 1
+ 10761 12304
+ 10761 12306
= 12575 1
+ 51 12304
+ 51 12306
= 12578 416
refl 12577
law 12580
subst 12579 12304 12181 12333 12581
= 12575 12337
refl 12574
law 12584
subst 12583 10761 51 10776 12585
subst 12576 12577 12451 12582 12586
spec 10783 12181 10784
subst 12573 12574 12451 12587 12588
refl 12543
law 12590
subst 12572 12504 12451 12589 12591
subst 12546 12547 12516 12570 12592
spec 8783 12451 12360
subst 12514 12543 12516 12593 12594
subst 12514 12516 12458 12541 12595
refl 12511
law 12597
subst 12513 12505 12458 12596 12598
+ 1 12508
= 12509 12600
refl 12506
law 12602
subst 12601 12504 12451 12589 12603
subst 12510 12511 12459 12599 12604
* 12453 1
+ 55 8781
= 12606 12607
spec 8784 416 8785
spec 12608 12451 12609
subst 12456 12506 12459 12605 12610
subst 12456 12459 11993 12503 12611
* 193 1
s 12613
* 12450 12614
* 12453 11983
= 12616 12606
= 11983 1
+ 12181 51
+ 12185 51
= 12620 1
+ 51 11977
+ 1 12622
spec 10102 11977 10104
+ 11977 51
+ 1 12625
+ 508 51
+ 5 12627
= 12628 8
= 12048 12385
spec 15 11977 1639
spec 12630 51 12631
refl 12626
law 12633
subst 12629 12625 12622 12632 12634
spec 12221 51 12222
subst 12621 12626 12623 12635 12636
subst 12621 12623 12451 12624 12637
s 12181
= 1 12620
+ 12181 0
s 12641
+ 12185 0
s 12643
= 12644 193
add0 12181
law 12646
refl 12642
law 12648
subst 12645 12641 12181 12647 12649
addS 12181 0
law 12651
subst 12621 12642 12639 12650 12652
refl 12619
law 12654
subst 12640 12619 12639 12653 12655
= 11983 193
= 11982 1
* 416 1
* 8780 5
= 12660 1
+ 55 11977
+ 362 508
= 12663 12385
refl 12662
law 12665
subst 12664 55 1 2413 12666
spec 8783 1 12360
subst 12661 12662 12181 12667 12668
= 11982 64
refl 12613
law 12671
subst 12670 193 416 11247 12672
subst 12658 12659 12181 12669 12673
refl 12614
law 12675
subst 12657 12613 12181 12674 12676
subst 12618 12639 12619 12656 12677
subst 12618 12619 12451 12638 12678
refl 12615
law 12680
subst 12617 12614 12451 12679 12681
* 1 11983
= 11984 12683
s 193
= 6250 1
+ 416 51
+ 8780 51
= 12688 1
+ 51 11228
+ 51 11196
= 12691 416
refl 12690
law 12693
subst 12692 11228 416 11230 12694
spec 10645 51 11224
subst 12689 12690 12450 12695 12696
s 416
= 1 12688
+ 416 0
s 12700
+ 8780 0
s 12702
= 12703 193
add0 416
law 12705
refl 12701
law 12707
subst 12704 12700 416 12706 12708
addS 416 0
law 12710
subst 12689 12701 12698 12709 12711
refl 12687
law 12713
subst 12699 12687 12698 12712 12714
= 6250 193
refl 12685
law 12717
subst 12716 193 416 11247 12718
subst 12686 12698 12687 12715 12719
subst 12686 12687 12450 12697 12720
* 12685 12614
refl 12722
law 12723
subst 12684 12685 12450 12721 12724
subst 11985 12615 12452 12682 12725
subst 11985 12452 11993 12612 12726
subst 11985 11993 11996 12449 12727
subst 11980 193 5 11981 12728
mp 11973 11974 12729
intro 12730
mp 11970 1639 12731
intro 12732
gen 12733
mp 196 11964 12734
intro 12735
dne 12736
intro 12737
gen 12738
mp 516 11962 12739
intro 12740
spec 198 1 1639
spec 2755 1 2756
mp 429 12743 1639
subst 1777 1 0 1639 2041
mp 2753 12744 12745
intro 12746
mp 192 12742 12747
intro 12748
gen 12749
mp 507 12741 12750
intro 12751
imp 316 89
all 12753
+ 619 5
= 12755 17
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
imp 340 12760
imp 12761 89
imp 12762 89
all 12763
imp 12764 89
* 193 5
spec 493 12766 1639
spec 12765 17 12767
imp 348 89
all 12769
imp 12770 89
spec 12769 1 1639
= 12755 240
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
imp 340 12777
imp 12778 89
imp 12779 348
* 545 1
+ 12781 5
= 12782 661
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 5722 12787
imp 12788 89
imp 12789 5731
all 12790
= 309 668
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
imp 298 12796
imp 12797 89
= 668 300
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
imp 298 12803
imp 12804 89
imp 12798 12805
all 12806
all 12807
spec 498 112 1639
spec 12808 17 12809
spec 12791 5 12810
spec 12780 1 12811
mp 316 12812 1639
mp 307 12772 12813
intro 12814
mp 12771 1639 12815
intro 12816
gen 12817
mp 12754 12768 12818
intro 12819
dne 12820
gen 12821
gen 12822
gen 12823
mp 505 12752 12824
intro 12825
mp 298 1639 1639
intro 12827
intro 12828
mp 315 1639 12829
intro 12830
dne 12831
mp 298 1639 12832
mp 313 1639 1639
intro 12834
intro 12835
mp 315 1639 12836
intro 12837
dne 12838
spec 331 1 1639
+ 8041 17
= 12841 42
= 619 328
spec 66 294 1639
spec 12843 1 12844
refl 309
law 12846
subst 12842 308 299 12845 12847
= 1 12841
subst 12849 309 127 1639 12847
subst 4440 309 300 12848 12850
mp 301 12840 12851
intro 12852
mp 333 1639 12853
intro 12854
gen 12855
mp 312 12839 12856
intro 12857
dne 12858
mp 304 12833 12859
intro 12860
intro 12861
gen 12862
gen 12863
gen 12864
gen 12865
mp 499 12826 12866
intro 12867
= 279 168
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
imp 278 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 492 12878
all 12879
= 7 168
imp 12881 89
all 12882
imp 12883 89
+ 979 5
= 12885 0
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
imp 12884 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
ind 492
+ 58 0
= 12897 0
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
imp 420 12902
imp 12903 89
spec 12893 0 1639
mp 420 1639 11165
* 193 0
+ 12907 0
= 12908 0
spec 12899 0 1639
* 6 0
+ 12911 0
= 12912 1
mul0 193
law 12914
add0 12907
law 12916
subst 12913 12907 0 12915 12917
mp 12909 12910 12918
intro 12919
mp 12901 12906 12920
intro 12921
mp 12904 12905 12922
intro 12923
mp 12895 12896 12924
+ 249 5
= 12926 261
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 10263 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
mp 486 1639 1639
intro 12937
intro 12938
mp 488 1639 12939
intro 12940
dne 12941
+ 4837 5
= 12943 238
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
imp 10354 12948
imp 12949 89
imp 12950 89
all 12951
imp 12952 89
= 6 261
imp 12954 89
= 5945 238
imp 12956 89
all 12957
imp 12958 89
+ 249 168
= 12960 261
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
imp 12959 12965
imp 12966 89
spec 12951 6 1639
imp 11195 89
= 5950 5
imp 12970 89
all 12971
imp 12972 89
imp 12969 12973
imp 5201 12974
spec 210 6 1639
spec 12975 261 12976
mp 7283 12977 1639
mp 12955 12978 1639
mp 12959 1639 12979
+ 266 6
= 12981 168
spec 12962 1 1639
+ 246 168
= 12984 1
s 279
+ 246 17
s 12987
= 12988 193
refl 12986
law 12990
subst 12989 279 17 1639 12991
addS 266 5
law 12993
subst 12985 12986 168 12992 12994
mp 12982 12983 12995
intro 12996
mp 12964 12980 12997
intro 12998
mp 12967 12968 12999
intro 13000
mp 12953 1639 13001
intro 13002
+ 249 0
= 13004 261
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
imp 4949 13009
imp 13010 89
spec 12951 0 1639
spec 420 112 1639
mp 4949 1639 13013
* 261 193
+ 13015 0
= 13016 168
spec 13006 193 1639
* 238 6
+ 13019 0
= 13020 1
+ 266 261
+ 246 238
= 13023 1
+ 64 1
+ 64 168
= 13025 13026
= 1 238
= 1 168
refl 6
law 13030
subst 13029 6 261 1639 13031
refl 261
law 13033
subst 13028 261 6 13032 13034
+ 58 6
refl 13036
law 13037
subst 13027 6 261 13035 13038
subst 13024 12981 168 12995 13039
mulS 261 1
law 13041
add0 13015
law 13043
subst 13021 13015 13022 13042 13044
subst 13021 13022 168 13040 13045
mp 13017 13018 13046
intro 13047
mp 13008 13014 13048
intro 13049
mp 13011 13012 13050
intro 13051
mp 12953 1639 13052
intro 13053
mp 12955 13003 13054
intro 13055
dne 13056
mp 12953 1639 13057
intro 13058
gen 13059
mp 485 12942 13060
intro 13061
dne 13062
intro 13063
mp 278 1639 1639
intro 13065
intro 13066
mp 488 1639 13067
intro 13068
dne 13069
mp 278 13064 13070
mp 12936 1639 13071
intro 13072
gen 13073
mp 491 1639 13074
intro 13075
dne 13076
intro 13077
gen 13078
mp 12880 12925 13079
gen 13080
mp 494 12868 13081
intro 13082
= 8 261
imp 13084 89
all 13085
imp 13086 89
imp 13087 468
imp 429 13088
all 13089
imp 13090 472
imp 13091 89
imp 13092 89
imp 429 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 480 13098
all 13099
imp 216 89
all 13101
imp 13102 89
imp 13103 468
imp 429 13104
all 13105
imp 13106 200
imp 13107 89
imp 13108 89
imp 429 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
ind 480
= 59 168
imp 13116 89
all 13117
imp 13118 89
imp 13103 13119
imp 429 13120
all 13121
imp 102 89
imp 13122 13123
imp 13124 89
imp 13125 89
imp 420 13126
imp 13127 89
spec 13112 193 1639
= 416 0
imp 13130 89
all 13131
imp 13132 89
spec 181 0 1639
imp 108 429
imp 425 13135
all 13136
spec 125 51 1639
spec 13137 1 13138
spec 13136 0 13139
mp 429 13140 1639
mp 13103 13141 1639
mp 13133 13134 13142
intro 13143
dne 13144
intro 13145
intro 13146
gen 13147
mp 13122 1639 13148
mp 102 13149 7929
intro 13150
mp 13125 12906 13151
intro 13152
mp 13128 13129 13153
intro 13154
mp 13114 13115 13155
= 8 238
imp 13157 89
all 13158
imp 13159 89
imp 13160 468
imp 429 13161
all 13162
imp 710 89
imp 13163 13164
imp 13165 89
imp 13166 89
imp 429 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
* 5 168
= 416 13173
imp 13174 89
all 13175
imp 13176 89
* 17 261
= 59 13178
imp 13179 89
all 13180
imp 13181 89
imp 13087 13182
imp 429 13183
all 13184
= 113 13173
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
imp 13185 13190
imp 13191 89
imp 13192 89
imp 13177 13193
imp 13194 89
spec 13170 12427 1639
= 416 168
imp 13197 89
all 13198
imp 13199 89
spec 436 1 1639
spec 435 6 13201
mp 429 13202 1639
spec 420 5 1639
mp 13200 13203 13204
mp 13177 1639 13205
imp 13029 89
= 70 112
imp 13208 89
all 13209
imp 13210 89
= 70 148
imp 13212 89
all 13213
imp 13214 89
imp 13211 13215
spec 449 1 1639
spec 448 5 13217
spec 13216 168 13218
imp 532 580
imp 429 13220
spec 13221 1 1639
mp 429 13222 1639
spec 451 17 10478
spec 209 168 10476
mp 13087 13225 1639
mp 13207 13226 1639
mp 278 13224 13227
mp 464 13223 13228
mp 468 13219 13229
mp 13182 1639 13230
intro 13231
= 64 13173
spec 13180 5 1639
= 10599 13178
subst 1777 1 168 1639 2041
* 1 261
= 266 13237
spec 66 168 1639
spec 13238 5 13239
subst 13235 168 1 13236 13240
mp 13233 13234 13241
intro 13242
mp 13182 1639 13243
intro 13244
mp 13207 13232 13245
intro 13246
dne 13247
intro 13248
intro 13249
gen 13250
mp 13185 1639 13251
= 8 13173
imp 13253 89
all 13254
imp 13255 89
spec 7084 1 7085
spec 8106 12427 13257
mp 121 13258 1639
spec 459 1 1639
spec 458 6 13260
mp 13200 13261 13204
mp 13256 13259 13262
mp 13189 13252 13263
intro 13264
mp 13192 13206 13265
intro 13266
mp 13195 13196 13267
intro 13268
intro 13269
mp 121 1639 1639
intro 13271
intro 13272
mp 473 1639 13273
intro 13274
dne 13275
mp 121 13270 13276
intro 13277
mp 471 1639 1639
intro 13279
intro 13280
mp 473 1639 13281
intro 13282
dne 13283
mp 471 13278 13284
intro 13285
mp 474 1639 1639
intro 13287
intro 13288
mp 476 1639 13289
intro 13290
dne 13291
mp 474 13286 13292
intro 13293
mp 476 1639 7240
intro 13295
dne 13296
mp 429 13294 13297
intro 13298
mp 477 13299 1639
mp 13172 1639 13300
intro 13301
gen 13302
mp 479 1639 13303
intro 13304
dne 13305
intro 13306
gen 13307
mp 13100 13156 13308
gen 13309
mp 482 13083 13310
intro 13311
+ 8617 1
= 13313 69
imp 13314 89
all 13315
imp 13316 89
= 25 8617
imp 13318 89
all 13319
imp 13320 89
= 113 9458
imp 13322 89
all 13323
imp 13324 89
+ 9458 1
= 13326 5
imp 13327 89
all 13328
imp 13329 89
imp 13330 121
imp 13325 13331
spec 8107 8614 8108
spec 13332 59 13333
= 5 8614
imp 1683 121
spec 110 5 1639
spec 13336 8614 13337
= 1 8617
refl 8614
law 13340
subst 13339 8614 5 8640 13341
mp 13335 13338 13342
mp 13321 13334 13343
= 13326 148
imp 13345 89
all 13346
imp 13347 89
imp 429 13348
imp 10285 13349
= 147 9468
imp 13351 89
all 13352
imp 13353 89
imp 108 13354
imp 8157 13355
all 13356
= 6833 112
imp 13358 89
all 13359
imp 13360 89
+ 2846 1
= 13362 148
imp 13363 89
all 13364
imp 13365 89
imp 108 13366
imp 13361 13367
all 13368
all 13369
spec 157 5 1639
spec 13370 5 13371
spec 13357 51 13372
spec 13350 1 13373
mp 7275 13374 7277
mp 429 13375 1639
mp 13317 13344 13376
intro 13377
gen 13378
gen 13379
mp 460 13312 13380
intro 13381
+ 11198 1
= 13383 11196
imp 13384 89
all 13385
imp 13386 89
= 9336 18
imp 13388 89
all 13389
imp 13390 89
imp 13391 8104
all 13392
spec 166 5 1639
spec 13393 1 13394
spec 164 51 13395
= 169 11196
imp 13397 89
all 13398
imp 13399 89
= 13383 168
imp 13401 89
all 13402
imp 13403 89
+ 9619 1
= 13405 261
imp 13406 89
all 13407
imp 13408 89
= 13405 5
imp 13410 89
all 13411
imp 13412 89
imp 5201 13413
imp 13409 13414
+ 8792 1
= 13416 17
imp 13417 89
all 13418
imp 13419 89
= 13416 5
imp 13421 89
all 13422
imp 13423 89
imp 108 13424
imp 13420 13425
all 13426
spec 125 11196 1639
spec 13427 6 13428
spec 13415 11228 13429
= 11196 6
imp 11200 13413
spec 110 11196 1639
spec 13432 6 13433
subst 13029 6 8780 11217 13031
subst 11200 8780 6 13435 11197
mp 13431 13434 13436
mp 13404 13430 13437
= 7 11196
imp 13439 89
all 13440
imp 13441 89
= 740 168
imp 13443 89
all 13444
imp 13445 89
imp 186 5201
imp 13446 13447
spec 5214 193 5215
spec 13448 11228 13449
mp 173 13450 1639
= 193 11228
imp 11227 186
spec 110 193 1639
spec 13453 11228 13454
subst 11231 11228 416 11230 11245
subst 11227 416 11228 13456 11247
mp 13452 13455 13457
mp 13442 13451 13458
mp 13400 13438 13459
mp 13387 13396 13460
intro 13461
gen 13462
gen 13463
mp 453 13382 13464
intro 13465
= 9120 517
imp 13467 89
all 13468
imp 13469 89
* 112 64
= 13471 69
spec 13468 64 1639
* 127 2841
= 13474 1
* 438 5
* 9468 17
= 13477 10599
refl 13476
law 13479
subst 13478 438 17 1639 13480
= 1 13477
spec 9975 1 9976
spec 9503 5 13483
subst 13482 13476 13471 13484 13480
subst 13475 13476 69 13481 13485
mp 13472 13473 13486
intro 13487
mp 13470 1639 13488
intro 13489
gen 13490
mp 441 1639 13491
intro 13492
dne 13493
intro 13494
gen 13495
gen 13496
gen 13497
mp 450 13466 13498
intro 13499
+ 10761 1
= 13501 69
imp 13502 89
all 13503
imp 13504 89
= 416 10761
imp 13506 89
all 13507
imp 13508 89
= 13501 5
imp 13510 89
all 13511
imp 13512 89
imp 13513 429
imp 13509 13514
spec 13137 10761 13138
spec 13515 59 13516
= 51 10761
= 51 1
imp 13519 429
spec 110 51 1639
spec 13520 10761 13521
= 1 10761
refl 10761
law 13524
subst 13523 10761 51 10776 13525
mp 13518 13522 13526
mp 13509 13517 13527
= 13501 148
imp 13529 89
all 13530
imp 13531 89
imp 429 13532
imp 642 13533
= 8168 9468
imp 13535 89
all 13536
imp 13537 89
imp 108 13538
imp 528 13539
all 13540
spec 8183 5 8184
spec 13541 51 13542
spec 13534 1 13543
mp 425 13544 1639
mp 429 13545 1639
mp 13505 13528 13546
intro 13547
intro 13548
gen 13549
gen 13550
mp 437 13500 13551
intro 13552
imp 97 420
spec 175 0 1639
spec 13554 1 13555
mp 97 13556 10245
gen 13557
mp 421 13553 13558
intro 13559
= 51 369
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 367 13565
imp 13566 89
= 51 300
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
imp 298 13572
imp 13573 89
= 51 392
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
imp 390 13579
imp 13580 89
imp 13574 13581
imp 380 13582
all 13583
all 13584
imp 13567 89
imp 13585 13586
imp 13587 89
imp 13588 89
imp 13567 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
spec 413 51 1639
s 10761
= 361 13596
imp 13597 89
all 13598
imp 13599 89
* 1 13596
+ 13601 51
= 51 13602
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
imp 13600 13607
imp 13608 89
* 168 51
s 13610
= 7 13611
imp 13612 89
all 13613
imp 13614 89
* 1 13611
+ 13616 5
= 51 13617
imp 13618 89
all 13619
imp 13620 89
imp 13621 89
imp 13615 13622
imp 13623 89
* 384 51
s 13625
= 383 13626
imp 13627 89
all 13628
imp 13629 89
* 1 13626
+ 13631 381
= 51 13632
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
imp 13630 13637
imp 13638 89
imp 13624 13639
imp 380 13640
all 13641
all 13642
imp 13609 89
imp 13643 13644
imp 13645 89
imp 13646 89
imp 13609 13647
imp 13648 89
spec 13592 51 1639
+ 360 0
= 13651 13596
spec 13598 0 1639
= 13651 1
+ 51 51
= 1 13596
= 13596 1
= 1 13655
= 13655 1
+ 51 0
s 13660
= 13661 193
add0 51
law 13663
refl 13661
law 13665
subst 13662 13660 51 13664 13666
addS 51 0
law 13668
subst 13659 13661 360 13667 13669
refl 13655
law 13671
subst 13658 13655 360 13670 13672
= 13596 193
refl 13596
law 13675
subst 13674 10761 51 10776 13676
subst 13657 360 13655 13673 13677
subst 13656 13596 13655 13678 13676
+ 13655 0
add0 13655
law 13681
= 13651 11233
refl 13651
law 13684
subst 13683 360 13655 13673 13685
subst 13654 13680 13655 13682 13686
subst 13654 13655 13596 13679 13687
mp 13652 13653 13688
intro 13689
mp 13600 1639 13690
* 0 13596
+ 13692 51
= 51 13693
spec 13604 0 1639
= 1 13693
= 13693 1
+ 0 51
spec 3 51 1639
= 13693 11228
= 13692 1
* 0 13655
spec 49 13655 1639
= 13692 48
refl 13692
law 13705
subst 13704 13596 13655 13678 13706
subst 13701 13702 0 13703 13707
refl 13693
law 13709
subst 13700 13692 0 13708 13710
subst 13697 13698 51 13699 13711
subst 13696 13693 51 13712 13710
mp 13694 13695 13713
intro 13714
mp 13606 13691 13715
intro 13716
mp 13609 1639 13717
mp 13643 1639 7331
mp 13609 13719 13717
intro 13720
mp 13646 13718 13721
intro 13722
mp 13649 13650 13723
intro 13724
mp 13594 13595 13725
intro 13726
mp 415 13560 13727
intro 13728
imp 204 89
spec 236 1 1639
spec 235 5 13731
mp 13730 13732 1639
mp 186 1639 13733
intro 13734
dne 13735
intro 13736
gen 13737
gen 13738
mp 359 13729 13739
intro 13740
+ 619 17
= 13742 240
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 327 13747
imp 13748 89
+ 8209 112
= 13750 661
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
imp 8022 13755
imp 13756 89
= 7 7375
imp 13758 89
all 13759
imp 13760 89
+ 8209 5
= 13762 661
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 13761 13767
imp 13768 89
imp 13769 1683
imp 13757 13770
+ 8221 17
= 13772 668
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
imp 7414 13777
imp 13778 89
= 7 7410
imp 13780 89
all 13781
imp 13782 89
+ 8221 5
= 13784 668
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 13783 13789
imp 13790 89
imp 13791 104
imp 13779 13792
all 13793
= 267 765
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
imp 265 13799
imp 13800 89
= 279 765
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
imp 278 13806
imp 13807 89
imp 13808 104
imp 13801 13809
all 13810
all 13811
spec 291 127 1639
spec 13812 293 13813
spec 13794 5 13814
spec 13771 1 13815
+ 7380 5
= 661 13817
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
imp 13761 13822
imp 13823 89
imp 13824 13769
+ 8243 5
= 13826 668
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
imp 667 13831
imp 13832 89
imp 677 13833
all 13834
= 765 300
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
imp 298 13840
imp 13841 89
= 309 765
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 298 13847
imp 13848 89
imp 13842 13849
all 13850
all 13851
spec 320 127 1639
spec 13852 112 13853
spec 13835 17 13854
spec 13825 5 13855
mp 336 13856 1639
mp 13749 13816 13857
spec 13825 1 13855
mp 348 13859 1639
mp 12779 13858 13860
intro 13861
intro 13862
gen 13863
gen 13864
gen 13865
gen 13866
gen 13867
mp 355 13741 13868
intro 13869
mp 306 1639 12829
intro 13871
dne 13872
mp 298 1639 13873
spec 13744 1 1639
= 12841 1
subst 13876 300 127 7959 12848
mp 310 13875 13877
intro 13878
mp 13746 1639 13879
intro 13880
gen 13881
mp 303 7952 13882
intro 13883
dne 13884
mp 313 13874 13885
intro 13886
intro 13887
gen 13888
gen 13889
gen 13890
gen 13891
mp 321 13870 13892
intro 13893
imp 251 89
all 13895
= 247 12987
= 4506 7091
imp 13898 2741
spec 4515 17 4516
spec 13899 246 13900
+ 4849 127
= 13902 1
+ 4837 112
+ 4849 112
= 13904 13905
imp 464 1683
imp 121 13907
spec 214 5 1639
spec 13908 1 13909
= 740 241
imp 13911 89
all 13912
imp 13913 89
= 239 848
imp 13915 89
all 13916
imp 13917 89
+ 952 112
= 13919 661
+ 4837 127
= 13921 661
imp 13922 204
imp 13920 13923
imp 13918 13924
= 1046 1022
imp 13926 89
all 13927
imp 13928 89
+ 1120 127
= 13930 668
* 848 1
+ 13932 240
= 13933 668
imp 13934 204
imp 13931 13935
imp 13929 13936
all 13937
= 1800 1222
imp 13939 89
all 13940
imp 13941 89
+ 1461 240
= 13943 765
* 1022 1
+ 13945 17
= 13946 765
imp 13947 204
imp 13944 13948
imp 13942 13949
all 13950
all 13951
= 239 1187
imp 13953 89
all 13954
imp 13955 89
+ 1223 112
= 13957 798
* 1222 1
+ 13959 17
= 13960 798
imp 13961 204
imp 13958 13962
imp 13956 13963
all 13964
all 13965
all 13966
= 247 1036
= 250 1036
imp 13969 204
imp 13968 13970
imp 245 13971
all 13972
all 13973
all 13974
all 13975
spec 259 240 1639
spec 13976 127 13977
spec 13967 17 13978
spec 13952 112 13979
spec 13938 1 13980
spec 13925 5 13981
mp 13914 13982 1639
mp 251 13983 1639
mp 248 13984 1639
mp 108 13910 13985
= 1046 848
imp 13987 89
all 13988
imp 13989 89
= 13902 661
= 13904 661
imp 13992 464
imp 13991 13993
imp 13990 13994
= 1800 1022
imp 13996 89
all 13997
imp 13998 89
+ 1120 240
= 14000 668
+ 13932 127
= 14002 668
imp 14003 204
imp 14001 14004
imp 13999 14005
all 14006
= 1023 1222
imp 14008 89
all 14009
imp 14010 89
+ 1461 661
= 14012 765
imp 14013 13948
imp 14011 14014
all 14015
all 14016
spec 13967 112 13978
spec 14017 17 14018
spec 14007 5 14019
spec 13995 1 14020
mp 245 14021 1639
mp 248 14022 1639
mp 251 14023 1639
mp 204 13986 14024
subst 1643 5 1 14025 1774
subst 1777 1 5 14026 2041
refl 12987
law 14028
subst 13906 5 1 14027 14029
= 1 13919
refl 250
law 14032
subst 14031 250 240 1639 14033
subst 4351 250 12987 14030 14034
subst 13903 240 12987 14035 1639
mp 13897 13901 14036
mp 1640 1639 14037
intro 14038
gen 14039
mp 13896 1639 14040
intro 14041
dne 14042
mp 37 1639 14043
intro 14044
gen 14045
mp 270 1639 14046
intro 14047
dne 14048
intro 14049
mp 283 1639 1639
intro 14051
intro 14052
mp 285 1639 14053
intro 14054
dne 14055
mp 283 14050 14056
intro 14057
mp 285 1639 13067
intro 14059
dne 14060
mp 278 14058 14061
intro 14062
mp 286 14063 1639
intro 14064
mp 271 1639 1639
intro 14066
intro 14067
mp 273 1639 14068
intro 14069
dne 14070
mp 271 14065 14071
intro 14072
mp 265 1639 1639
intro 14074
intro 14075
mp 273 1639 14076
intro 14077
dne 14078
mp 265 14073 14079
intro 14080
mp 274 14081 1639
intro 14082
intro 14083
gen 14084
gen 14085
gen 14086
gen 14087
mp 292 13894 14088
intro 14089
s 13902
+ 14091 1
= 14092 13902
imp 14093 89
all 14094
imp 14095 89
spec 181 247 1639
+ 13919 1
= 14098 13902
imp 14099 89
all 14100
imp 14101 89
= 14092 13919
imp 14103 89
all 14104
imp 14105 89
+ 5373 240
s 14107
+ 14108 1
* 848 17
+ 14110 127
= 14109 14111
imp 14112 89
all 14113
imp 14114 89
+ 14111 1
= 14116 5
imp 14117 89
all 14118
imp 14119 89
= 14109 5
imp 14121 89
all 14122
imp 14123 89
imp 14120 14124
imp 14115 14125
* 1022 127
+ 14127 661
s 14128
+ 14129 1
= 14130 17
imp 14131 89
all 14132
imp 14133 89
= 14130 5
imp 14135 89
all 14136
imp 14137 89
imp 108 14138
imp 14134 14139
all 14140
s 247
spec 125 14142 1639
spec 14141 250 14143
spec 14126 247 14144
+ 4849 241
+ 14146 1
= 14147 13919
imp 14148 89
all 14149
imp 14150 89
= 14092 14146
imp 14152 89
all 14153
imp 14154 89
+ 5373 848
= 14109 14156
imp 14157 89
all 14158
imp 14159 89
+ 14156 1
= 14161 5
imp 14162 89
all 14163
imp 14164 89
imp 14165 14124
imp 14160 14166
spec 14141 13023 14143
spec 14167 250 14168
+ 4849 238
+ 14170 1
= 14171 14146
imp 14172 89
all 14173
imp 14174 89
= 14092 14170
imp 14176 89
all 14177
imp 14178 89
+ 5373 241
= 14109 14180
imp 14181 89
all 14182
imp 14183 89
+ 14180 1
= 14185 5
imp 14186 89
all 14187
imp 14188 89
imp 14189 14124
imp 14184 14190
+ 246 261
spec 14141 14192 14143
spec 14191 13023 14193
= 14142 14192
= 14091 1
imp 14196 14124
spec 110 14142 1639
spec 14197 14192 14198
= 1 14170
addS 246 112
law 14201
refl 14192
law 14203
subst 14200 14192 14142 14202 14204
mp 14195 14199 14205
mp 14179 14194 14206
+ 4849 1
= 14208 4849
imp 14209 89
all 14210
imp 14211 89
+ 5373 1
= 14213 5373
imp 14214 89
all 14215
imp 14216 89
+ 5373 5
= 14185 14218
imp 14219 89
all 14220
imp 14221 89
imp 2728 14222
imp 14217 14223
+ 14127 1
= 14225 14127
imp 14226 89
all 14227
imp 14228 89
+ 14127 17
+ 14230 1
+ 14127 5
= 14231 14232
imp 14233 89
all 14234
imp 14235 89
imp 108 14236
imp 14229 14237
all 14238
+ 6410 1
= 14240 112
imp 14241 89
all 14242
imp 14243 89
+ 6410 17
+ 14245 1
= 14246 135
imp 14247 89
all 14248
imp 14249 89
imp 108 14250
imp 14244 14251
all 14252
all 14253
spec 144 246 1639
spec 14254 246 14255
spec 14239 261 14256
spec 14224 238 14257
spec 92 246 1639
mp 14212 14258 14259
mp 245 14260 1639
mp 14175 14207 14261
mp 14155 14169 14262
+ 952 1
= 14264 13919
imp 14265 89
all 14266
imp 14267 89
= 14147 952
imp 14269 89
all 14270
imp 14271 89
= 14161 14110
imp 14273 89
all 14274
imp 14275 89
+ 14110 1
= 14277 5
imp 14278 89
all 14279
imp 14280 89
imp 14281 14165
imp 14276 14282
+ 14127 1022
+ 14284 1
= 14285 17
imp 14286 89
all 14287
imp 14288 89
= 14285 5
imp 14290 89
all 14291
imp 14292 89
imp 108 14293
imp 14289 14294
all 14295
spec 125 13023 1639
spec 14296 249 14297
spec 14283 250 14298
* 241 168
+ 14300 1
= 14301 952
imp 14302 89
all 14303
imp 14304 89
= 14147 14300
imp 14306 89
all 14307
imp 14308 89
* 848 261
= 14161 14310
imp 14311 89
all 14312
imp 14313 89
+ 14310 1
= 14315 5
imp 14316 89
all 14317
imp 14318 89
imp 14319 14165
imp 14314 14320
spec 14296 13019 14297
spec 14321 249 14322
= 13023 13019
= 14146 1
imp 14325 14165
spec 110 13023 1639
spec 14326 13019 14327
= 1 14300
mulS 238 5
law 14330
refl 13019
law 14332
subst 14329 13019 13023 14331 14333
mp 14324 14328 14334
mp 14309 14323 14335
= 14315 1120
imp 14337 89
all 14338
imp 14339 89
imp 5201 14340
imp 5372 14341
= 1023 1022
imp 14343 89
all 14344
imp 14345 89
* 1022 17
+ 14347 1
= 14348 1461
imp 14349 89
all 14350
imp 14351 89
imp 108 14352
imp 14346 14353
all 14354
* 1222 17
+ 14356 1
= 14357 148
imp 14358 89
all 14359
imp 14360 89
imp 108 14361
imp 1943 14362
all 14363
all 14364
spec 157 238 1639
spec 14365 238 14366
spec 14355 6 14367
spec 14342 1 14368
mp 5368 14369 5407
mp 186 14370 1639
mp 14305 14336 14371
mp 14272 14299 14372
= 250 250
spec 14266 17 1639
mp 14374 14375 14033
intro 14376
mp 14268 14373 14377
mp 14151 14263 14378
mp 14106 14145 14379
= 250 247
= 13919 1
imp 14382 14120
spec 110 250 1639
spec 14383 247 14384
= 1 13902
refl 247
law 14387
subst 14386 247 240 1639 14388
subst 14382 240 247 14389 1639
mp 14381 14385 14390
mp 14102 14380 14391
mp 14096 14097 14392
intro 14393
mp 186 14394 13733
intro 14395
dne 14396
intro 14397
intro 14398
intro 14399
gen 14400
gen 14401
gen 14402
gen 14403
gen 14404
gen 14405
mp 260 14090 14406
intro 14407
imp 1777 89
spec 209 5 10476
imp 472 464
spec 206 5 1639
spec 14411 1 14412
mp 200 14413 1639
mp 204 14410 14414
spec 13336 1 13337
subst 1777 1 5 1639 2041
mp 104 14416 14417
mp 108 1639 14418
intro 14419
mp 14409 14415 14420
intro 14421
gen 14422
gen 14423
mp 237 14408 14424
intro 14425
imp 117 89
= 221 220
* 112 193
= 220 14429
= 17 112
imp 14430 14431
imp 1311 14432
= 14429 221
= 112 5
imp 14434 14435
imp 8104 14436
all 14437
spec 226 5 1639
spec 14438 17 14439
spec 14433 1 14440
imp 13164 532
spec 206 17 1639
spec 14442 5 14443
mp 14427 14444 1639
mp 543 14441 14445
* 112 6
= 1 14447
refl 220
law 14449
subst 14448 220 221 1639 14450
mp 14428 14446 14451
subst 1643 5 17 14452 1774
mp 37 1639 14453
intro 14454
= 14429 220
imp 14456 1640
imp 132 14457
* 127 193
= 14459 221
= 127 5
imp 14460 14461
imp 7081 14462
all 14463
spec 226 17 1639
spec 14464 5 14465
spec 14458 1 14466
mp 117 14467 1639
mp 222 14468 1639
mp 37 1639 14469
intro 14470
mp 14427 14455 14471
intro 14472
dne 14473
intro 14474
gen 14475
gen 14476
gen 14477
mp 230 14426 14478
intro 14479
= 12427 0
= 127 128
= 1 8798
refl 9623
law 14484
subst 14483 9623 112 9627 14485
subst 14482 0 1 12745 14486
subst 1641 113 17 1639 14487
intro 14488
= 13025 0
= 9287 0
imp 14491 191
spec 218 64 1639
spec 14492 1 14493
+ 2841 5
= 14495 1
= 1 13173
mulS 1 5
law 14498
refl 12427
law 14500
subst 14497 12427 13025 14499 14501
subst 14496 12427 0 1639 14502
mp 14490 14494 14503
mp 191 14489 14504
intro 14505
+ 14447 12427
+ 14447 0
= 14507 14508
+ 1 13173
= 14510 11233
= 13173 0
imp 14511 14512
+ 1 13178
= 14514 13
= 13178 5
imp 14515 14516
all 14517
spec 46 12427 1639
spec 14518 0 14519
spec 14513 14447 14520
* 127 168
+ 14522 13173
= 14523 1
* 113 6
* 6908 168
= 14526 1
* 17 6
* 112 168
= 14529 1
+ 14522 0
= 1 14531
add0 14447
law 14533
refl 14508
law 14535
subst 14532 14508 14447 14534 14536
= 1 14522
refl 14447
law 14539
subst 14538 14447 14528 1639 14540
subst 14530 14447 14508 14537 14541
* 1 168
= 14526 14543
refl 14525
law 14545
subst 14544 113 17 1639 14546
subst 14527 14528 14508 14542 14547
+ 9246 112
+ 64 14549
+ 1 14550
= 1 14526
* 7091 8780
+ 5 127
* 14554 11180
= 14555 1
+ 1 64
+ 14557 14549
+ 11460 1
+ 5 9287
= 14559 14560
spec 22 64 8563
spec 14561 14549 14562
* 1 8780
* 112 8780
+ 14564 14565
* 5 11180
* 127 11180
+ 14567 14568
= 14569 1
+ 14557 14565
+ 11460 14568
= 14572 14559
= 14568 1
+ 112 9246
spec 9017 9246 9018
+ 9458 148
* 127 51
+ 14578 146
= 14579 1
+ 112 148
+ 127 146
= 14582 128
refl 14581
law 14584
subst 14583 148 9246 10000 14585
= 14579 11770
spec 53 112 1639
refl 14577
law 14589
subst 14587 9458 112 14588 14590
subst 14580 14581 14575 14586 14591
* 127 416
+ 14578 9120
= 14593 14594
spec 11538 51 11539
spec 14595 5 14596
subst 14574 14577 14575 14592 14597
subst 14574 14575 14549 14576 14598
refl 14571
law 14600
subst 14573 14565 14549 14599 14601
+ 1 14568
= 14569 14603
= 14567 1
+ 52 64
+ 8614 2841
+ 1 2841
= 14607 14608
refl 14606
law 14610
subst 14609 52 1 2411 14611
spec 8682 5 8683
subst 14605 14606 14557 14612 14613
refl 14566
law 14615
subst 14604 14564 14557 14614 14616
subst 14570 14571 14558 14602 14617
* 14554 1
+ 59 9120
= 14619 14620
spec 79 112 8693
spec 14621 8780 14622
subst 14556 14566 14558 14618 14623
subst 14556 14558 14551 14563 14624
* 7091 6
* 14554 168
= 14627 14619
refl 14626
law 14629
subst 14628 6 8780 11217 14630
spec 9017 1 9018
subst 14544 113 7091 14632 14546
subst 14527 14626 14553 14631 14633
subst 14527 14553 14551 14625 14634
subst 14552 14525 14551 14635 14546
+ 14549 14557
+ 9269 127
+ 14638 11460
= 14639 1
+ 64 112
+ 1 14641
+ 9246 14642
+ 2841 127
+ 5 14644
+ 9269 14645
= 14646 1
+ 9246 14641
+ 1 14648
+ 9269 14644
+ 5 14650
= 14651 8
+ 9269 9287
+ 2841 10631
= 14653 14654
spec 11662 64 11663
spec 14655 112 14656
refl 14649
law 14658
subst 14652 14648 14550 14657 14659
spec 11662 1 11663
spec 10633 14641 14661
subst 14647 14649 14551 14660 14662
+ 112 14557
+ 9246 14664
+ 127 11460
+ 9269 14666
= 14667 10631
= 14666 1
+ 112 64
+ 1 14670
+ 127 2841
+ 5 14672
= 14673 8
spec 9017 64 9018
refl 14671
law 14676
subst 14674 14670 14641 14675 14677
spec 9039 64 9040
subst 14669 14671 14642 14678 14679
refl 14665
law 14681
subst 14668 14664 14642 14680 14682
+ 14638 1
+ 9269 128
= 14684 14685
+ 9384 5
+ 14687 1
= 14688 11658
all 14689
spec 23 9246 1639
spec 14690 112 14691
spec 14686 14557 14692
subst 14640 14665 14643 14683 14693
subst 14640 14643 14551 14663 14694
+ 14549 12427
+ 14638 13173
= 14697 14684
= 13173 1
= 13173 59
subst 14700 6 8780 11217 14501
subst 14699 14564 14557 14614 14701
refl 14696
law 14703
subst 14698 12427 14557 14702 14704
= 14523 14510
= 14522 1
= 14522 9120
subst 14708 6 8780 11217 14540
subst 14707 14565 14549 14599 14709
refl 14507
law 14711
subst 14706 14447 14549 14710 14712
subst 14524 14696 14637 14705 14713
subst 14524 14637 14551 14695 14714
subst 14524 14551 14525 14636 14715
subst 14524 14525 14508 14548 14716
mp 14509 14521 14717
mp 14481 14506 14718
mp 1640 1639 14719
intro 14720
gen 14721
mp 116 1639 14722
intro 14723
dne 14724
intro 14725
intro 14726
gen 14727
gen 14728
gen 14729
mp 227 14480 14730
intro 14731
+ 5 193
= 14733 0
= 193 0
imp 14734 14735
imp 217 14736
all 14737
= 11233 0
= 0 0
imp 14739 14740
ind 217
refl 0
law 14743
intro 14744
mp 14741 14742 14745
= 9 0
nz 8
law 14748
s 18
= 14750 1
+ 17 6
= 1 14752
addS 5 1
law 14754
refl 14733
law 14756
subst 14753 14733 9 14755 14757
subst 14751 14733 0 1639 14758
mp 14747 14749 14759
intro 14760
dne 14761
intro 14762
intro 14763
gen 14764
mp 14738 14746 14765
gen 14766
mp 219 14732 14767
intro 14768
spec 5214 1 5215
spec 10239 5 14770
spec 6231 1 6232
mp 108 14772 1639
mp 187 14773 1639
mp 186 14771 14774
mp 204 14775 1639
mp 7316 7317 14776
intro 14777
dne 14778
intro 14779
intro 14780
gen 14781
gen 14782
mp 215 14769 14783
intro 14784
mp 192 12742 1639
spec 1303 1 1639
+ 238 5
= 14788 1
= 1 133
refl 135
law 14791
subst 14790 135 17 1639 14792
subst 4851 17 135 14793 4859
= 14788 128
+ 51 7091
+ 112 193
+ 127 6
= 1 14798
= 14798 1
+ 112 416
+ 127 8780
= 14802 1
+ 51 113
+ 51 6908
= 14805 416
refl 14804
law 14807
subst 14806 113 7091 14632 14808
+ 127 416
+ 51 128
= 14810 14811
spec 9029 51 9030
spec 14812 1 14813
subst 14803 14804 14796 14809 14814
= 14798 128
refl 14797
law 14817
subst 14816 193 416 11247 14818
subst 14800 14801 14796 14815 14819
subst 14799 14797 14796 14820 14818
+ 9413 1
+ 8762 5
= 14823 1
+ 8762 1
= 14825 14811
spec 10646 112 10647
spec 14826 1 14827
subst 14824 14804 14796 14809 14828
= 14788 13
refl 740
law 14831
subst 14830 261 9413 9637 14832
subst 14789 14822 14796 14829 14833
subst 14789 14796 14797 14821 14834
subst 14795 193 5 11981 14835
subst 14789 135 17 14794 14836
mp 1264 14787 14837
intro 14838
mp 1305 1639 14839
intro 14840
gen 14841
mp 196 14786 14842
intro 14843
dne 14844
mp 1267 1639 14845
intro 14846
= 112 113
= 1 9623
refl 11203
law 14850
subst 14849 11203 17 11608 14851
subst 14848 0 1 12745 14852
subst 5498 25 5 1639 14853
mp 37 1639 14854
intro 14855
dne 14856
mp 1267 1639 14857
intro 14858
mp 192 14847 14859
intro 14860
dne 14861
mp 1267 1639 14862
intro 14863
gen 14864
mp 107 1639 14865
intro 14866
dne 14867
intro 14868
intro 14869
gen 14870
gen 14871
mp 211 14785 14872
intro 14873
= 8 168
imp 14875 89
all 14876
imp 14877 89
imp 356 14878
all 14879
imp 206 14880
all 14881
imp 97 89
imp 14883 13103
all 14884
ind 206
mp 97 1639 10245
intro 14887
dne 14888
intro 14889
gen 14890
mp 14885 14886 14891
= 25 261
imp 14893 89
all 14894
imp 14895 89
spec 175 1 1639
spec 174 17 14897
spec 14442 1 1639
= 239 6
imp 14900 89
all 14901
imp 14902 89
imp 710 14903
spec 175 17 1639
spec 14904 1 14905
mp 121 14906 1639
subst 5211 193 5 11981 14907
mp 1267 1639 14908
intro 14909
mp 472 14899 14910
mp 464 14898 14911
subst 13160 193 5 11981 14912
mp 14896 1639 14913
intro 14914
gen 14915
mp 196 14786 14916
intro 14917
dne 14918
mp 14878 1639 14919
intro 14920
spec 97 6 1639
subst 13087 0 1 12745 14922
mp 14878 1639 14923
intro 14924
mp 192 14921 14925
intro 14926
dne 14927
intro 14928
gen 14929
intro 14930
gen 14931
mp 14882 14892 14932
mp 207 14874 14933
intro 14934
imp 14735 89
= 6 193
imp 14937 89
all 14938
imp 14939 89
imp 14936 14940
imp 198 14941
all 14942
imp 14740 89
= 0 193
imp 14945 89
all 14946
imp 14947 89
imp 14944 14948
ind 198
mp 14740 1639 14744
intro 14951
dne 14952
intro 14953
mp 14949 14950 14954
= 193 193
spec 14938 1 1639
refl 193
law 14958
mp 14956 14957 14959
intro 14960
intro 14961
intro 14962
gen 14963
mp 14943 14955 14964
mp 199 14935 14965
intro 14966
mp 186 14771 1639
spec 110 1 1639
spec 109 5 14969
subst 1643 5 1 1639 1774
mp 1777 14970 14971
mp 204 14968 14972
mp 7316 7317 14973
intro 14974
intro 14975
gen 14976
gen 14977
mp 190 14967 14978
intro 14979
nz 1
law 14981
= 14733 11201
+ 1 6
= 14984 11233
= 6 0
imp 14985 14986
+ 1 168
= 14988 13
= 168 5
imp 14989 14990
all 14991
spec 46 193 1639
spec 14992 0 14993
spec 14987 5 14994
= 14752 1
= 1 11203
refl 11201
law 14998
subst 14997 11201 5 11207 14999
subst 11179 5 11201 15000 1639
+ 17 8780
= 15002 1
+ 17 416
= 15004 11189
spec 8870 51 8871
spec 15005 1 15006
subst 15003 10101 11176 11187 15007
= 14752 25
subst 15009 193 416 11247 14757
subst 14996 10100 11176 15008 15010
subst 14996 11176 7 11222 15011
subst 14996 7 11201 15001 15012
mp 14983 14995 15013
mp 14735 14982 15014
mp 89 1639 15015
intro 15016
gen 15017
mp 179 1639 15018
intro 15019
dne 15020
intro 15021
gen 15022
mp 182 14980 15023
intro 15024
spec 13444 1 1639
+ 261 5
= 15027 193
= 1 135
refl 25
law 15030
subst 15029 25 5 1639 15031
subst 1643 5 25 15032 1774
= 15027 1
+ 51 42
s 25
s 135
= 1 15037
= 15037 1
+ 42 51
+ 5 112
+ 15041 51
= 15042 1
+ 1 11180
spec 10102 17 10104
+ 1 11198
+ 5 9619
= 15047 8
refl 15046
law 15049
subst 15048 11198 11180 11603 15050
+ 15041 1
= 15052 8868
spec 22 17 8563
spec 15053 51 15054
subst 15043 15046 15044 15051 15055
subst 15043 15044 15035 15045 15056
s 42
= 1 15042
+ 42 0
s 15060
+ 15041 0
s 15062
= 15063 193
add0 42
law 15065
refl 15061
law 15067
subst 15064 15060 42 15066 15068
addS 42 0
law 15070
subst 15043 15061 15058 15069 15071
refl 15040
law 15073
subst 15059 15040 15058 15072 15074
= 15037 193
spec 7092 1 7093
refl 15036
law 15078
subst 15076 25 42 15077 15079
subst 15039 15058 15040 15075 15080
subst 15039 15040 15035 15057 15081
subst 15038 15036 15035 15082 15079
+ 9413 5
= 15084 1
+ 51 135
= 15086 416
refl 11189
law 15088
subst 15087 25 42 15077 15089
= 14822 14804
spec 10646 17 10647
spec 15091 1 15092
subst 15085 11189 15035 15090 15093
= 15027 13
refl 169
law 15096
subst 15095 168 11180 11618 15097
subst 15034 11188 15035 15094 15098
subst 15034 15035 15036 15083 15099
subst 15028 25 5 15033 15100
mp 170 15026 15101
intro 15102
mp 13446 1639 15103
intro 15104
gen 15105
mp 107 1639 15106
intro 15107
dne 15108
intro 15109
gen 15110
gen 15111
mp 176 15025 15112
intro 15113
spec 130 1 1639
+ 113 5
= 15116 18
= 9336 113
= 6908 112
imp 15118 15119
= 6785 8
= 6784 5
imp 15121 15122
all 15123
spec 40 113 1639
spec 15124 17 15125
spec 15120 5 15126
+ 6908 17
= 15128 1
+ 1 15041
+ 133 5
= 1 15131
= 15131 1
+ 17 127
+ 15134 5
= 15135 1
+ 5 7091
spec 32 112 8886
+ 17 6908
= 15139 25
refl 8868
law 15141
subst 15140 113 7091 14632 15142
+ 15134 1
+ 17 128
= 15144 15145
spec 8521 112 8522
spec 15146 1 15147
subst 15136 8868 15137 15143 15148
subst 15136 15137 15130 15138 15149
= 15131 13
spec 9017 5 9018
refl 159
law 15153
subst 15151 135 15041 15152 15154
subst 15133 15052 15130 15150 15155
subst 15132 159 15130 15156 15154
+ 7091 5
+ 14554 17
= 15159 1
+ 1 135
+ 5 133
= 15162 8
refl 15161
law 15164
subst 15163 135 15041 15152 15165
+ 14554 1
= 15167 9038
spec 22 112 8563
spec 15168 5 15169
subst 15160 15161 15130 15166 15170
= 15128 42
refl 15116
law 15173
subst 15172 113 7091 14632 15174
subst 15129 15158 15130 15171 15175
subst 15129 15130 159 15157 15176
subst 15129 159 18 1639 15177
mp 15117 15127 15178
mp 114 15115 15179
intro 15180
mp 132 1639 15181
intro 15182
gen 15183
mp 162 1639 15184
intro 15185
dne 15186
intro 15187
gen 15188
gen 15189
gen 15190
mp 167 15114 15191
intro 15192
* 240 112
+ 15194 1
= 15195 146
imp 15196 89
all 15197
imp 15198 89
* 661 127
+ 15200 1
= 15201 15194
imp 15202 89
all 15203
imp 15204 89
+ 9246 9120
+ 15194 15206
= 15207 146
spec 15203 15206 1639
+ 9269 64
+ 15200 15210
= 15211 2875
= 1 8412
refl 624
law 15214
subst 15213 624 127 1639 15215
subst 4367 127 624 15216 4531
* 8412 5
+ 9269 15218
+ 15200 15219
* 8412 1
= 15220 15221
= 1 6908
refl 113
law 15224
subst 15223 113 17 1639 15225
subst 4851 17 113 15226 4859
= 15220 1
+ 9246 9384
+ 4299 15229
+ 64 15230
* 624 113
* 8412 6908
= 1 15233
= 15233 1
+ 5 240
* 15236 7091
+ 17 661
* 15238 14554
= 15239 1
+ 64 9246
+ 4299 9384
+ 15241 15242
+ 2841 9269
* 127 661
+ 3987 15245
+ 15244 15246
= 15247 1
+ 9246 15242
+ 64 15249
+ 9269 15246
+ 2841 15251
= 15252 9287
+ 9269 8491
+ 3987 10631
= 15254 15255
spec 11662 4299 11663
spec 15256 9384 15257
refl 15250
law 15259
subst 15253 15249 15230 15258 15260
+ 15244 1
= 15262 14654
spec 9404 9246 9405
spec 15263 15242 15264
subst 15248 15250 15231 15261 15265
* 5 7091
* 240 7091
+ 15267 15268
* 17 14554
* 661 14554
+ 15270 15271
= 15272 1
+ 15241 15268
+ 15244 15271
= 15275 15262
= 15271 1
+ 8777 15194
+ 3995 15200
= 15279 1
+ 4299 15194
+ 3987 15200
= 15282 8491
spec 2852 112 2853
refl 15281
law 15285
subst 15283 15194 9384 15284 15286
+ 1 15200
= 15279 15288
refl 15278
law 15290
subst 15289 8777 4299 9102 15291
subst 15280 15281 15242 15287 15292
* 661 8
+ 3995 2825
= 15294 15295
* 668 8
+ 2885 2824
= 15297 15298
all 15299
spec 74 240 1639
spec 15300 1 15301
spec 15296 112 15302
subst 15277 15278 15242 15293 15303
refl 15274
law 15305
subst 15276 15268 15242 15304 15306
+ 1 15271
= 15272 15308
= 15270 1
+ 59 9246
+ 69 9269
= 15312 11482
refl 15311
law 15314
subst 15313 59 64 10691 15315
spec 8631 1 8632
spec 72 112 15317
subst 15310 15311 15241 15316 15318
refl 15269
law 15320
subst 15309 15267 15241 15319 15321
subst 15273 15274 15243 15307 15322
* 15238 1
+ 70 2825
= 15324 15325
* 135 1
+ 438 59
= 15327 15328
all 15329
spec 80 5 1639
spec 15330 240 15331
spec 15326 7091 15332
subst 15240 15269 15243 15323 15333
subst 15240 15243 15231 15266 15334
* 15236 113
* 15238 6908
= 15337 15324
refl 15336
law 15339
subst 15338 113 7091 14632 15340
* 1 6908
= 15233 15342
spec 8724 5 8725
refl 15232
law 15345
subst 15343 624 15236 15344 15346
subst 15235 15336 15237 15341 15347
subst 15235 15237 15231 15335 15348
subst 15234 15232 15231 15349 15346
+ 4299 9246
+ 64 15351
+ 9384 15352
+ 3987 9269
+ 2841 15354
+ 15245 15355
= 15356 1
+ 9384 15351
+ 64 15358
+ 15245 15354
+ 2841 15360
= 15361 9287
= 15360 1
+ 9384 9246
+ 4299 15364
+ 15245 9269
+ 3987 15366
= 15367 8491
+ 15245 1
+ 1 15245
= 15369 15370
spec 15 9384 1639
spec 15371 9246 15372
refl 15365
law 15374
subst 15368 15364 15229 15373 15375
+ 15245 8491
+ 3987 15369
= 15377 15378
* 240 668
+ 15380 8
+ 15380 1
+ 5 15382
= 15381 15383
all 15384
spec 34 9384 1639
spec 15385 4299 15386
spec 15379 9246 15387
subst 15363 15365 15230 15376 15388
refl 15359
law 15390
subst 15362 15358 15230 15389 15391
+ 15245 9287
+ 2841 15369
= 15393 15394
spec 15385 64 15386
spec 15395 15351 15396
subst 15357 15359 15231 15392 15397
* 624 1
+ 9246 15399
+ 9384 15400
+ 15245 15219
= 15402 15369
= 15219 1
+ 64 4299
+ 9246 15405
+ 2841 3987
+ 9269 15407
= 15408 1
+ 9246 4299
+ 64 15410
+ 9269 3987
+ 2841 15412
= 15413 9287
spec 11483 4299 11484
refl 15411
law 15416
subst 15414 15410 15351 15415 15417
spec 14655 4299 14656
subst 15409 15411 15352 15418 15419
= 15219 10631
= 15218 1
* 15236 1
* 15238 5
= 15424 1
+ 59 8777
+ 69 3995
= 15427 1
+ 64 8777
+ 2841 3995
= 15430 9287
refl 15429
law 15432
subst 15431 8777 4299 9102 15433
= 15427 9106
refl 15426
law 15436
subst 15435 59 64 10691 15437
subst 15428 15429 15405 15434 15438
spec 15326 1 15332
subst 15425 15426 15405 15439 15440
= 15218 64
refl 15399
law 15443
subst 15442 624 15236 15344 15444
subst 15422 15423 15405 15441 15445
refl 15400
law 15447
subst 15421 15399 15405 15446 15448
subst 15404 15406 15352 15420 15449
refl 15401
law 15451
subst 15403 15400 15352 15450 15452
+ 1 15219
= 15220 15454
+ 15194 15400
refl 15456
law 15457
subst 15455 15194 9384 15284 15458
subst 15228 15401 15353 15453 15459
subst 15228 15353 15231 15398 15460
subst 15228 15231 15232 15350 15461
subst 15222 113 17 15227 15462
subst 15212 624 127 15217 15463
mp 15208 15209 15464
intro 15465
mp 15205 1639 15466
intro 15467
gen 15468
mp 116 1639 15469
intro 15470
dne 15471
mp 15199 1639 15472
intro 15473
gen 15474
mp 131 1639 15475
intro 15476
dne 15477
intro 15478
intro 15479
gen 15480
gen 15481
gen 15482
gen 15483
mp 158 15193 15484
intro 15485
+ 1177 1
= 15487 133
imp 15488 89
all 15489
imp 15490 89
+ 2642 1
= 15492 1177
imp 15493 89
all 15494
imp 15495 89
+ 1177 8
= 15497 133
spec 15494 8 1639
+ 2642 18
= 15500 7091
+ 8412 1
= 15500 15502
= 15500 1
+ 112 240
+ 5 15505
+ 1 15506
+ 624 113
+ 8412 6908
= 1 15509
= 15509 1
+ 15236 7091
+ 15238 14554
= 15513 1
+ 1 15505
+ 5 15515
spec 32 15505 8886
+ 240 7091
+ 5 15518
+ 661 14554
+ 17 15520
= 15521 25
= 15520 1
+ 1 1177
+ 5 2642
= 15525 8
spec 8724 112 8725
refl 15524
law 15528
subst 15526 1177 15505 15527 15529
+ 661 8
+ 5 1030
= 15531 15532
+ 668 8
+ 5 2437
= 15534 15535
all 15536
spec 34 240 1639
spec 15537 1 15538
spec 15533 112 15539
subst 15523 15524 15515 15530 15540
refl 15519
law 15542
subst 15522 15518 15515 15541 15543
+ 15238 1
+ 17 1030
= 15545 15546
spec 8521 240 8522
spec 15547 7091 15548
subst 15514 15519 15516 15544 15549
subst 15514 15516 15507 15517 15550
+ 15236 113
+ 15238 6908
= 15553 15545
refl 15552
law 15555
subst 15554 113 7091 14632 15556
+ 1 6908
= 15509 15558
refl 15508
law 15560
subst 15559 624 15236 15344 15561
subst 15511 15552 15512 15557 15562
subst 15511 15512 15507 15551 15563
subst 15510 15508 15507 15564 15561
+ 15505 13
+ 127 661
+ 15567 8572
= 15568 1
+ 1 15236
+ 112 15570
+ 5 15238
+ 127 15572
= 15573 1
+ 112 15236
+ 1 15575
+ 127 15238
+ 5 15577
= 15578 8
+ 127 25
= 15580 15145
spec 9029 5 9030
spec 15581 240 15582
refl 15576
law 15584
subst 15579 15575 15506 15583 15585
spec 9039 15236 9040
subst 15574 15576 15507 15586 15587
+ 240 13
+ 112 15589
+ 661 8572
+ 127 15591
= 15592 128
= 15591 1
+ 1 624
+ 5 8412
= 15596 8
refl 15595
law 15598
subst 15597 624 15236 15344 15599
spec 15533 5 15539
subst 15594 15595 15570 15600 15601
refl 15590
law 15603
subst 15593 15589 15570 15602 15604
+ 15567 1
+ 127 1030
= 15606 15607
+ 624 1
= 15609 9026
all 15610
spec 23 112 1639
spec 15611 240 15612
spec 15608 13 15613
subst 15569 15590 15571 15605 15614
subst 15569 15571 15507 15588 15615
+ 15505 8
+ 15567 18
= 15618 15606
refl 15617
law 15620
subst 15619 8 13 8828 15621
+ 1 18
= 15500 15623
refl 15497
law 15625
subst 15624 1177 15505 15527 15626
subst 15504 15617 15566 15622 15627
subst 15504 15566 15507 15616 15628
subst 15504 15507 15508 15565 15629
subst 15503 113 17 15227 15630
subst 15501 624 127 15217 15631
mp 15498 15499 15632
intro 15633
mp 15496 1639 15634
intro 15635
gen 15636
mp 116 1639 15637
intro 15638
dne 15639
mp 15491 1639 15640
intro 15641
gen 15642
mp 131 1639 15643
intro 15644
dne 15645
intro 15646
intro 15647
gen 15648
gen 15649
gen 15650
gen 15651
mp 145 15486 15652
intro 15653
= 9037 17
spec 13359 8 1639
+ 240 18
= 15657 1
= 15657 13
= 1 6784
subst 15660 6908 112 1639 6915
refl 112
law 15662
subst 10432 112 6908 15661 15663
+ 1 14554
+ 6784 5
= 1 15666
= 15666 1
+ 7088 5
= 15669 1
+ 5 4506
spec 32 127 8886
+ 17 624
= 15673 25
spec 8793 1 8794
refl 9038
law 15676
subst 15674 128 4506 15675 15677
+ 7088 1
+ 17 6833
= 15679 15680
spec 8521 127 8522
spec 15681 1 15682
subst 15670 9038 15671 15678 15683
subst 15670 15671 15665 15672 15684
= 15666 13
spec 8793 5 8794
refl 9336
law 15688
subst 15686 6908 14554 15687 15689
subst 15668 15167 15665 15685 15690
subst 15667 9336 15665 15691 15689
+ 127 13
+ 240 8572
= 15694 1
+ 5 6784
= 15696 8
refl 15558
law 15698
subst 15697 6908 14554 15687 15699
all 15533
spec 34 127 1639
spec 15701 1 15702
spec 9028 5 15703
subst 15695 15558 15665 15700 15704
= 15657 6833
refl 9037
law 15707
subst 15706 8 13 8828 15708
subst 15658 15693 15665 15705 15709
subst 15658 15665 9336 15692 15710
subst 15659 6908 112 15664 15711
subst 15658 113 17 15227 15712
mp 15655 15656 15713
intro 15714
mp 13361 1639 15715
intro 15716
gen 15717
mp 116 1639 15718
intro 15719
dne 15720
mp 8104 1639 15721
intro 15722
gen 15723
mp 116 1639 15724
intro 15725
dne 15726
intro 15727
intro 15728
gen 15729
gen 15730
gen 15731
mp 126 15654 15732
intro 15733
= 11201 1
spec 106 0 1639
= 11203 1
subst 15737 5 1 1639 11207
mp 15735 15736 15738
intro 15739
intro 15740
gen 15741
gen 15742
mp 111 15734 15743
intro 15744
= 11228 193
spec 100 51 1639
= 1 6
subst 15748 193 416 11247 14959
subst 11232 416 193 15749 11230
mp 15746 15747 15750
intro 15751
gen 15752
mp 103 15745 15753
intro 15754
spec 95 1 1639
spec 3 1 1639
mp 3 15756 15757
intro 15758
gen 15759
mp 98 15755 15760
intro 15761
= 11233 1
spec 90 0 1639
mp 15763 15764 11237
intro 15765
gen 15766
mp 93 15762 15767
intro 15768
* 69 193
* 17 221
= 15770 15771
imp 84 15772
all 15773
* 59 0
* 1 0
* 5 15776
= 15775 15777
ind 84
* 69 0
= 15780 1
* 5 0
* 17 0
= 15783 70
= 1 15782
mul0 1
law 15786
refl 15776
law 15788
subst 15785 15776 0 15787 15789
refl 15782
law 15791
subst 15784 0 15776 15790 15792
= 1 15783
mul0 5
law 15795
subst 15794 15782 0 15796 15792
subst 2753 15782 15777 15793 15797
mul0 59
law 15799
subst 15781 0 15777 15798 15800
mp 15778 15779 15801
* 517 6
= 15803 1
+ 82 69
* 517 5
+ 15806 517
= 15807 1
+ 83 69
+ 11904 517
= 15810 1
+ 59 5
* 17 15812
+ 69 17
* 112 15814
= 15815 438
= 1 14528
mulS 5 1
law 15818
refl 221
law 15820
subst 15817 221 15812 15819 15821
refl 15813
law 15823
subst 15816 15812 221 15822 15824
= 1 15815
+ 69 1
* 112 15827
+ 11904 438
= 15828 15829
spec 9471 59 9472
spec 15830 5 15831
subst 15826 15813 15809 15832 15824
subst 15811 15813 15771 15825 15833
= 15807 10985
refl 15805
law 15836
subst 15835 82 83 1639 15837
subst 15808 15809 15771 15834 15838
mulS 69 1
law 15840
subst 15804 15805 15771 15839 15841
intro 15842
gen 15843
mp 15774 15802 15844
gen 15845
gen 15846
mp 87 15769 15847
intro 15848
+ 112 17
* 15850 5
= 15851 1
* 1 18
* 5 15850
= 15854 1
+ 10599 64
+ 9246 2841
= 15857 1
+ 70 64
+ 148 2841
+ 148 1
= 15860 15861
spec 66 1 1639
spec 65 5 15863
refl 15859
law 15865
subst 15862 64 59 15864 15866
= 15857 14608
spec 65 17 15863
refl 15856
law 15870
subst 15868 10599 70 15869 15871
subst 15858 15859 77 15867 15872
* 5 113
+ 9246 59
= 15874 15875
spec 73 17 8668
spec 15876 5 15877
subst 15855 15856 77 15873 15878
* 15850 1
* 1 15850
= 15880 15881
spec 66 18 1639
spec 15882 1 15883
subst 15852 15853 77 15879 15884
gen 15885
gen 15886
gen 15887
mp 81 15849 15888
intro 15889
* 17 14733
+ 69 220
= 15891 15892
imp 72 15893
all 15894
* 5 11233
+ 59 15782
= 15896 15897
ind 72
* 17 11201
= 15900 1
= 69 1
+ 59 0
+ 69 0
= 15904 15827
refl 15903
law 15906
subst 15905 0 15782 15797 15907
= 1 15904
add0 59
law 15910
subst 15909 15903 59 15911 15907
subst 15902 15903 15897 15908 15912
= 15900 70
refl 15896
law 15915
subst 15914 11233 1 11237 15916
subst 15901 59 15897 15913 15917
mp 15898 15899 15918
* 112 14752
= 15920 1
* 17 9
* 112 14750
= 15923 1
+ 68 17
* 112 18
+ 15926 112
= 15927 1
+ 71 17
+ 517 148
+ 15930 112
= 15931 1
+ 70 17
+ 69 15933
+ 148 112
+ 517 15935
+ 517 1
= 15936 15937
mulS 17 1
law 15939
subst 14448 220 15933 15940 14450
refl 15934
law 15942
subst 15938 15933 220 15941 15943
+ 15930 1
+ 517 15861
= 15945 15946
+ 4179 5
+ 15948 1
+ 4179 8
= 15949 15950
all 15951
spec 23 69 1639
spec 15952 70 15953
spec 15947 17 15954
subst 15932 15934 15892 15944 15955
= 15927 7091
refl 15925
law 15958
subst 15957 68 71 1639 15959
subst 15928 15929 15892 15956 15960
mulS 17 8
law 15962
subst 15924 15925 15892 15961 15963
= 15920 438
refl 15891
law 15966
subst 15965 14733 9 14755 15967
subst 15921 15922 15892 15964 15968
intro 15969
gen 15970
mp 15895 15919 15971
gen 15972
gen 15973
mp 75 15890 15974
intro 15975
= 221 12766
imp 65 15977
all 15978
= 15776 48
ind 65
= 15782 1
* 0 5
= 1 15983
spec 49 1 1639
refl 48
law 15986
subst 15984 48 0 15985 15987
subst 15982 0 48 15988 15787
mp 15980 15981 15989
= 14528 1
= 15814 1
+ 64 5
= 1 6247
spec 62 1 1639
spec 61 5 15995
refl 12766
law 15997
subst 15994 12766 15993 15996 15998
= 15814 42
refl 15812
law 16001
subst 16000 59 64 1639 16002
subst 15992 15993 12766 15999 16003
subst 15991 15812 12766 16004 15819
intro 16005
gen 16006
mp 15979 15990 16007
gen 16008
mp 67 15976 16009
intro 16010
* 6 193
+ 221 193
= 16012 16013
imp 61 16014
all 16015
+ 15776 0
= 12907 16017
ind 61
= 12911 1
+ 15782 0
= 1 16021
add0 15776
law 16023
refl 16017
law 16025
subst 16022 16017 15776 16024 16026
subst 2753 15776 16017 16027 15790
subst 16020 0 16017 16028 12915
mp 16018 16019 16029
* 168 6
= 16031 1
+ 381 168
= 16033 1
+ 60 6
+ 69 5
+ 16036 168
= 16037 1
+ 60 5
s 16039
+ 16036 17
s 16041
= 16042 1
+ 15812 1
s 16044
+ 15814 5
s 16046
= 16047 1
+ 15812 193
+ 15814 6
= 16050 14984
refl 16049
law 16052
subst 16051 15812 221 15822 16053
= 1 16050
addS 15812 1
law 16056
subst 16055 16049 16045 16057 16053
subst 16048 16049 16013 16054 16058
= 16042 193
+ 16036 1
+ 15827 5
= 16061 16062
+ 607 1
+ 15937 5
= 16064 16065
all 16066
spec 29 59 1639
spec 16067 1 16068
spec 16063 5 16069
refl 16040
law 16071
subst 16060 16039 16044 16070 16072
subst 16043 16045 16013 16059 16073
addS 60 5
law 16075
subst 16038 16040 16013 16074 16076
= 16033 14988
subst 16078 58 60 1639 13038
subst 16034 16035 16013 16077 16079
mulS 6 1
law 16081
subst 16032 13036 16013 16080 16082
intro 16083
gen 16084
mp 16016 16030 16085
gen 16086
mp 63 16011 16087
intro 16088
* 51 193
= 16090 193
imp 56 16091
all 16092
* 51 0
= 16094 0
ind 56
mul0 51
law 16097
mp 16095 16096 16098
* 51 6
= 16100 1
+ 55 51
+ 362 51
= 16103 1
+ 55 0
s 16105
+ 362 0
s 16107
= 16108 1
s 55
= 363 193
refl 16110
law 16112
subst 16111 55 1 1639 16113
= 16108 193
add0 55
law 16116
refl 16106
law 16118
subst 16115 16105 55 16117 16119
subst 16109 16110 193 16114 16120
addS 55 0
law 16122
subst 16104 16106 193 16121 16123
mulS 51 1
law 16125
subst 16101 16102 193 16124 16126
intro 16127
gen 16128
mp 16093 16099 16129
mp 57 16089 16130
intro 16131
= 8614 1
+ 15776 1
+ 15782 5
= 16135 1
= 16135 13
refl 16134
law 16138
subst 16137 15776 0 15787 16139
subst 16136 2 1 15757 16140
mulS 1 0
law 16142
subst 16133 16134 1 16141 16143
gen 16144
mp 54 16132 16145
intro 16146
* 0 193
= 16148 0
imp 49 16149
all 16150
* 0 0
= 16152 0
ind 49
mul0 0
law 16155
mp 16153 16154 16156
* 0 6
= 16158 1
+ 48 0
+ 15983 0
= 16161 1
add0 48
law 16163
subst 16162 48 0 1639 16164
mulS 0 1
law 16166
subst 16159 16160 0 16165 16167
intro 16168
gen 16169
mp 16151 16157 16170
mp 50 16147 16171
intro 16172
= 113 25
imp 16174 1640
= 128 8
imp 16176 14461
all 16177
spec 40 17 1639
spec 16178 5 16179
spec 16175 1 16180
= 135 1
= 15041 1
spec 14 5 11229
subst 16183 13 8 16184 1639
subst 16182 42 8 16185 15077
mp 36 16181 16186
intro 16187
gen 16188
gen 16189
gen 16190
mp 47 16173 16191
intro 16192
+ 17 193
= 16194 14733
imp 16195 37
imp 38 16196
all 16197
= 11201 11233
imp 16199 104
ind 38
subst 15737 11233 1 11237 1639
subst 1683 11201 1 16202 15000
intro 16203
mp 16200 16201 16204
= 15036 9
inj 25 8
law 16207
+ 112 6
= 16209 1
subst 16210 14733 9 14755 1639
= 1 16209
addS 17 1
law 16213
refl 16194
law 16215
subst 16212 16194 15036 16214 16216
subst 15039 16194 9 16211 16217
mp 16206 16208 16218
mp 36 1639 16219
intro 16220
intro 16221
gen 16222
mp 16198 16205 16223
gen 16224
gen 16225
mp 41 16193 16226
intro 16227
+ 112 18
= 16229 1
+ 15850 5
= 16231 1
+ 8572 1
+ 17 112
+ 16234 1
= 16235 9314
spec 8521 17 8522
spec 16236 1 16237
= 16231 13
spec 7092 5 7093
refl 19
law 16241
subst 16239 18 8572 16240 16242
subst 16232 16233 31 16238 16243
= 1 16231
+ 15850 1
= 16246 9313
spec 9338 5 9339
spec 16247 1 16248
subst 16245 19 20 16249 16242
subst 16230 19 31 16244 16250
gen 16251
gen 16252
gen 16253
mp 35 16228 16254
intro 16255
+ 17 13
+ 135 17
= 1 16258
spec 9338 1 9339
spec 8520 5 16260
refl 26
law 16262
subst 16259 26 16257 16261 16263
= 16229 113
refl 20
law 16266
subst 16265 8 13 8828 16267
subst 16230 16257 26 16264 16268
subst 16232 20 26 16269 16249
gen 16270
gen 16271
gen 16272
mp 30 16256 16273
intro 16274
+ 18 193
+ 17 14733
= 16276 16277
imp 21 16278
all 16279
+ 8 0
+ 5 11233
= 16281 16282
ind 21
+ 18 0
= 16285 1
= 18 25
= 1 11201
refl 11233
law 16289
subst 16288 11233 1 11237 16290
refl 8
law 16292
subst 16287 1 11233 16291 16293
add0 8
law 16295
subst 16286 8 16282 16294 16296
mp 16283 16284 16297
+ 15850 6
= 16299 1
s 19
s 16231
= 16302 1
s 20
s 16229
= 16305 1
+ 17 9
+ 112 14750
= 16308 113
refl 16307
law 16310
subst 16309 9 14733 14758 16311
= 1 16308
addS 17 8
law 16314
subst 16313 16307 16304 16315 16311
subst 16306 16307 16277 16312 16316
= 16302 193
refl 16301
law 16319
subst 16318 19 20 1639 16320
subst 16303 16304 16277 16317 16321
addS 18 1
law 16323
subst 16300 16301 16277 16322 16324
intro 16325
gen 16326
mp 16280 16298 16327
gen 16328
gen 16329
mp 24 16275 16330
intro 16331
= 14733 11171
imp 14 16333
all 16334
= 11233 2
ind 14
= 1 2155
refl 2
law 16339
subst 16338 2 1 15757 16340
subst 15735 1 2 16341 11237
mp 16336 16337 16342
s 13
= 1 11174
spec 11 1 1639
spec 10 5 16346
subst 16345 11171 16344 16347 11249
= 14750 193
refl 9
law 16350
subst 16349 8 13 1639 16351
subst 14751 16344 11171 16348 16352
subst 14996 9 11171 16353 14755
intro 16354
gen 16355
mp 16335 16343 16356
gen 16357
mp 16 16332 16358
intro 16359
+ 6 193
s 14733
= 16361 16362
imp 10 16363
all 16364
+ 193 0
= 16366 11234
ind 10
+ 6 0
= 16369 1
subst 14937 1 11233 16291 14959
add0 193
law 16372
subst 16370 193 11234 16371 16373
mp 16367 16368 16374
+ 168 6
= 16376 1
s 7
s 11177
= 16379 1
s 9
s 14750
= 16382 193
refl 16381
law 16384
subst 16383 9 14733 14758 16385
= 16379 193
refl 16378
law 16388
subst 16387 7 9 1639 16389
subst 16380 16381 16362 16386 16390
addS 6 1
law 16392
subst 16377 16378 16362 16391 16393
intro 16394
gen 16395
mp 16365 16375 16396
gen 16397
mp 12 16360 16398
intro 16399
+ 0 193
= 16401 193
imp 3 16402
all 16403
+ 0 0
= 16405 0
ind 3
add0 0
law 16408
mp 16406 16407 16409
+ 0 6
= 16411 1
s 2
s 2155
= 16414 193
refl 16413
law 16416
subst 16415 2 1 1639 16417
addS 0 1
law 16419
subst 16412 16413 193 16418 16420
intro 16421
gen 16422
mp 16404 16410 16423
mp 4 16400 16424"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + n5)) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = 0) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((0 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((0 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = 0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n4)) → False)) → False) → False)) → False) → (n3 = n4)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + n5)))) ∧ ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = 0)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((0 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((0 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = 0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n3 = (n5 * n6)))))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n4)))) → (n3 = n4)))))))) :=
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
