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
v n4
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
s 4
+ 42 2
v n5
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
* 23 25
s 51
= 50 52
imp 53 8
all 54
imp 55 8
* 2 52
+ 57 12
= 44 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 56 63
imp 64 8
s 44
v n11
* 66 67
s 68
= 50 69
imp 70 8
all 71
imp 72 8
v n12
* 2 69
+ 75 12
= 74 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 73 81
imp 82 8
v n10
s 84
+ 85 2
= 86 44
imp 87 8
all 88
imp 89 8
= 2 0
imp 90 91
+ 44 2
= 93 84
imp 94 8
all 95
imp 96 8
v n8
+ 98 22
v n13
= 99 100
s 1
+ 102 2
= 103 6
imp 104 8
all 105
imp 106 8
+ 13 1
= 12 108
imp 109 8
all 110
imp 111 8
imp 112 8
imp 107 113
imp 114 8
v n18
= 50 116
imp 117 8
all 118
imp 119 8
* 49 22
s 121
= 43 122
imp 123 8
all 124
imp 125 8
* 2 122
+ 127 4
= 25 128
imp 129 8
all 130
imp 131 8
imp 132 8
imp 126 133
imp 134 8
* 49 4
s 136
+ 137 2
s 49
* 139 22
s 140
= 138 141
imp 142 8
all 143
imp 144 8
* 2 141
+ 146 136
= 25 147
imp 148 8
all 149
imp 150 8
imp 151 8
imp 145 152
imp 153 8
imp 135 154
imp 120 155
all 156
all 157
+ 66 2
v n16
s 160
* 161 4
s 162
= 159 163
imp 164 8
all 165
imp 166 8
* 2 163
+ 168 44
= 12 169
imp 170 8
all 171
imp 172 8
imp 173 8
imp 167 174
imp 175 8
imp 176 8
imp 158 177
imp 178 8
imp 179 8
imp 115 180
imp 181 8
imp 182 8
all 183
imp 184 8
imp 185 8
all 186
imp 187 8
= 50 100
imp 189 8
all 190
imp 191 8
imp 192 155
all 193
all 194
+ 26 2
s 67
* 197 4
s 198
= 196 199
imp 200 8
all 201
imp 202 8
* 2 199
+ 204 25
= 12 205
imp 206 8
all 207
imp 208 8
imp 209 8
imp 203 210
imp 211 8
imp 212 8
imp 195 213
imp 214 8
imp 215 8
imp 115 216
imp 217 8
imp 218 8
all 219
imp 220 8
imp 221 8
all 222
imp 223 8
= 50 98
imp 225 8
all 226
imp 227 8
imp 228 155
all 229
all 230
v n6
s 232
* 233 4
s 234
= 24 235
imp 236 8
all 237
imp 238 8
* 2 235
+ 240 22
= 12 241
imp 242 8
all 243
imp 244 8
imp 245 8
imp 239 246
imp 247 8
imp 248 8
imp 231 249
imp 250 8
imp 251 8
imp 115 252
imp 253 8
imp 254 8
all 255
imp 256 8
imp 257 8
all 258
imp 259 8
* 4 2
* 261 25
= 262 12
imp 263 8
imp 260 264
imp 265 8
imp 266 8
imp 224 267
imp 268 8
imp 269 8
imp 188 270
imp 271 8
imp 272 8
imp 101 273
imp 274 8
imp 275 8
all 276
imp 277 8
imp 278 8
all 279
imp 280 8
imp 281 8
all 282
imp 283 8
imp 284 8
all 285
imp 286 8
imp 97 287
imp 288 8
imp 92 289
imp 290 8
= 12 261
imp 292 8
imp 291 293
imp 294 8
imp 295 8
imp 83 296
imp 297 8
imp 298 8
all 299
imp 300 8
imp 301 8
all 302
imp 303 8
+ 12 4
s 305
+ 306 2
s 23
* 308 25
s 309
= 307 310
imp 311 8
all 312
imp 313 8
* 2 310
+ 315 305
= 44 316
imp 317 8
all 318
imp 319 8
imp 320 8
imp 314 321
imp 322 8
imp 323 8
imp 304 324
imp 325 8
imp 326 8
imp 65 327
imp 328 8
imp 329 8
all 330
imp 331 8
imp 332 8
all 333
imp 334 8
imp 48 335
all 336
imp 337 8
imp 41 338
imp 339 8
imp 340 8
imp 21 341
imp 342 8
imp 343 8
all 344
imp 345 8
imp 346 8
all 347
imp 348 8
imp 349 8
all 350
imp 351 8
all 352
all 353
all 354
all 355
* 102 4
s 357
= 196 358
imp 359 8
all 360
imp 361 8
* 2 358
+ 363 25
= 12 364
imp 365 8
all 366
imp 367 8
imp 368 8
imp 362 369
imp 370 8
= 43 1
imp 372 8
all 373
imp 374 8
imp 375 335
all 376
imp 377 8
imp 371 378
imp 379 8
imp 380 8
imp 21 381
imp 382 8
imp 383 8
all 384
imp 385 8
imp 386 8
all 387
imp 388 8
* 1 25
s 390
= 43 391
imp 392 8
all 393
imp 394 8
* 2 391
+ 396 4
= 44 397
imp 398 8
all 399
imp 400 8
imp 401 8
imp 395 402
imp 403 8
= 4 2
imp 404 405
imp 389 406
all 407
all 408
all 409
all 410
all 411
s 102
* 413 4
s 414
= 159 415
imp 416 8
all 417
imp 418 8
* 2 415
+ 420 44
= 12 421
imp 422 8
all 423
imp 424 8
imp 425 8
imp 419 426
imp 427 8
= 43 102
imp 429 8
all 430
imp 431 8
* 66 74
s 433
= 50 434
imp 435 8
all 436
imp 437 8
* 2 434
+ 439 12
= 100 440
imp 441 8
all 442
imp 443 8
imp 444 8
imp 438 445
imp 446 8
+ 197 2
= 448 44
imp 449 8
all 450
imp 451 8
imp 452 91
= 93 67
imp 454 8
all 455
imp 456 8
v n14
= 99 458
v n19
= 50 460
imp 461 8
all 462
imp 463 8
imp 464 155
all 465
all 466
v n17
s 468
* 469 4
s 470
= 159 471
imp 472 8
all 473
imp 474 8
* 2 471
+ 476 44
= 12 477
imp 478 8
all 479
imp 480 8
imp 481 8
imp 475 482
imp 483 8
imp 484 8
imp 467 485
imp 486 8
imp 487 8
imp 115 488
imp 489 8
imp 490 8
all 491
imp 492 8
imp 493 8
all 494
imp 495 8
imp 496 270
imp 497 8
imp 498 8
imp 459 499
imp 500 8
imp 501 8
all 502
imp 503 8
imp 504 8
all 505
imp 506 8
imp 507 8
all 508
imp 509 8
imp 510 8
all 511
imp 512 8
imp 457 513
imp 514 8
imp 453 515
imp 516 8
imp 517 293
imp 518 8
imp 519 8
imp 447 520
imp 521 8
imp 522 8
all 523
imp 524 8
imp 525 8
all 526
imp 527 8
imp 528 324
imp 529 8
imp 530 8
imp 65 531
imp 532 8
imp 533 8
all 534
imp 535 8
imp 536 8
all 537
imp 538 8
imp 432 539
all 540
imp 541 8
imp 428 542
imp 543 8
imp 544 8
imp 21 545
imp 546 8
imp 547 8
all 548
imp 549 8
imp 550 8
all 551
imp 552 8
* 1 44
s 554
= 50 555
imp 556 8
all 557
imp 558 8
* 2 555
+ 560 12
= 232 561
imp 562 8
all 563
imp 564 8
imp 565 8
imp 559 566
imp 567 8
* 102 44
s 569
= 43 570
imp 571 8
all 572
imp 573 8
* 2 570
+ 575 4
= 232 576
imp 577 8
all 578
imp 579 8
imp 580 8
imp 574 581
imp 582 8
* 22 2
+ 4 584
= 12 585
imp 583 586
imp 568 587
imp 553 588
all 589
all 590
all 591
all 592
all 593
all 594
+ 22 2
v n9
= 596 597
imp 598 8
all 599
imp 600 8
* 66 4
s 602
= 196 603
imp 604 8
all 605
imp 606 8
* 2 603
+ 608 25
= 12 609
imp 610 8
all 611
imp 612 8
imp 613 8
imp 607 614
imp 615 8
= 43 232
imp 617 8
all 618
imp 619 8
* 66 460
s 621
= 50 622
imp 623 8
all 624
imp 625 8
v n20
* 2 622
+ 628 12
= 627 629
imp 630 8
all 631
imp 632 8
imp 633 8
imp 626 634
imp 635 8
imp 636 296
imp 637 8
imp 638 8
all 639
imp 640 8
imp 641 8
all 642
imp 643 8
imp 644 324
imp 645 8
imp 646 8
imp 65 647
imp 648 8
imp 649 8
all 650
imp 651 8
imp 652 8
all 653
imp 654 8
imp 620 655
all 656
imp 657 8
imp 616 658
imp 659 8
imp 660 8
imp 21 661
imp 662 8
imp 663 8
all 664
imp 665 8
imp 666 8
all 667
imp 668 8
= 24 603
imp 670 8
all 671
imp 672 8
+ 608 22
= 12 674
imp 675 8
all 676
imp 677 8
imp 678 8
imp 673 679
imp 680 8
* 66 468
s 682
= 50 683
imp 684 8
all 685
imp 686 8
* 2 683
+ 688 12
= 116 689
imp 690 8
all 691
imp 692 8
imp 693 8
imp 687 694
imp 695 8
imp 696 296
imp 697 8
imp 698 8
all 699
imp 700 8
imp 701 8
all 702
imp 703 8
imp 704 324
imp 705 8
imp 706 8
imp 65 707
imp 708 8
imp 709 8
all 710
imp 711 8
imp 712 8
all 713
imp 714 8
imp 620 715
all 716
imp 717 8
imp 681 718
imp 719 8
imp 720 8
imp 21 721
imp 722 8
imp 723 8
all 724
imp 725 8
imp 726 8
all 727
imp 728 8
v n7
* 12 730
+ 2 731
= 4 732
imp 729 733
imp 669 734
imp 601 735
all 736
all 737
all 738
= 3 232
imp 740 8
all 741
imp 742 8
= 103 232
imp 744 8
all 745
imp 746 8
* 1 597
s 748
= 196 749
imp 750 8
all 751
imp 752 8
* 2 749
+ 754 25
= 84 755
imp 756 8
all 757
imp 758 8
imp 759 8
imp 753 760
imp 761 8
* 1 730
s 763
= 24 764
imp 765 8
all 766
imp 767 8
* 2 764
+ 769 22
= 98 770
imp 771 8
all 772
imp 773 8
imp 774 8
imp 768 775
imp 776 8
* 102 597
s 778
= 50 779
imp 780 8
all 781
imp 782 8
* 2 779
+ 784 12
= 84 785
imp 786 8
all 787
imp 788 8
imp 789 8
imp 783 790
imp 791 8
* 102 730
s 793
= 43 794
imp 795 8
all 796
imp 797 8
* 2 794
+ 799 4
= 98 800
imp 801 8
all 802
imp 803 8
imp 804 8
imp 798 805
imp 806 8
* 102 2
+ 808 25
= 357 809
imp 807 810
imp 792 811
imp 777 812
imp 762 813
imp 747 814
imp 743 815
imp 739 816
all 817
all 818
all 819
all 820
all 821
all 822
all 823
all 824
all 825
all 826
imp 595 827
imp 412 828
imp 356 829"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
+ 51 1
* 51 5
s 80
= 79 81
bot
imp 82 83
all 84
imp 85 83
* 1 81
+ 87 0
= 17 88
imp 89 83
all 90
imp 91 83
imp 92 83
imp 86 93
imp 94 83
v n3
s 96
+ 97 1
v n4
s 99
* 100 5
s 101
= 98 102
imp 103 83
all 104
imp 105 83
* 1 102
+ 107 96
= 17 108
imp 109 83
all 110
imp 111 83
imp 112 83
imp 106 113
imp 114 83
v n5
= 7 116
imp 117 83
all 118
imp 119 83
s 17
+ 121 1
* 97 99
s 123
= 122 124
imp 125 83
all 126
imp 127 83
* 1 124
+ 129 17
= 116 130
imp 131 83
all 132
imp 133 83
imp 134 83
imp 128 135
imp 136 83
s 116
v n11
* 138 139
s 140
= 122 141
imp 142 83
all 143
imp 144 83
v n12
* 1 141
+ 147 17
= 146 148
imp 149 83
all 150
imp 151 83
imp 152 83
imp 145 153
imp 154 83
v n10
s 156
+ 157 1
= 158 116
imp 159 83
all 160
imp 161 83
= 1 0
imp 162 163
+ 116 1
= 165 156
imp 166 83
all 167
imp 168 83
v n8
+ 170 96
v n13
= 171 172
s 51
+ 174 1
= 175 81
imp 176 83
all 177
imp 178 83
+ 87 51
= 17 180
imp 181 83
all 182
imp 183 83
imp 184 83
imp 179 185
imp 186 83
v n18
= 122 188
imp 189 83
all 190
imp 191 83
* 121 96
s 193
= 7 194
imp 195 83
all 196
imp 197 83
* 1 194
+ 199 5
= 99 200
imp 201 83
all 202
imp 203 83
imp 204 83
imp 198 205
imp 206 83
* 121 5
s 208
+ 209 1
s 121
* 211 96
s 212
= 210 213
imp 214 83
all 215
imp 216 83
* 1 213
+ 218 208
= 99 219
imp 220 83
all 221
imp 222 83
imp 223 83
imp 217 224
imp 225 83
imp 207 226
imp 192 227
all 228
all 229
+ 138 1
v n16
s 232
* 233 5
s 234
= 231 235
imp 236 83
all 237
imp 238 83
* 1 235
+ 240 116
= 17 241
imp 242 83
all 243
imp 244 83
imp 245 83
imp 239 246
imp 247 83
imp 248 83
imp 230 249
imp 250 83
imp 251 83
imp 187 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
= 122 172
imp 261 83
all 262
imp 263 83
imp 264 227
all 265
all 266
+ 100 1
s 139
* 269 5
s 270
= 268 271
imp 272 83
all 273
imp 274 83
* 1 271
+ 276 99
= 17 277
imp 278 83
all 279
imp 280 83
imp 281 83
imp 275 282
imp 283 83
imp 284 83
imp 267 285
imp 286 83
imp 287 83
imp 187 288
imp 289 83
imp 290 83
all 291
imp 292 83
imp 293 83
all 294
imp 295 83
= 122 170
imp 297 83
all 298
imp 299 83
imp 300 227
all 301
all 302
v n6
s 304
* 305 5
s 306
= 98 307
imp 308 83
all 309
imp 310 83
* 1 307
+ 312 96
= 17 313
imp 314 83
all 315
imp 316 83
imp 317 83
imp 311 318
imp 319 83
imp 320 83
imp 303 321
imp 322 83
imp 323 83
imp 187 324
imp 325 83
imp 326 83
all 327
imp 328 83
imp 329 83
all 330
imp 331 83
* 56 99
= 333 17
imp 334 83
imp 332 335
imp 336 83
imp 337 83
imp 296 338
imp 339 83
imp 340 83
imp 260 341
imp 342 83
imp 343 83
imp 173 344
imp 345 83
imp 346 83
all 347
imp 348 83
imp 349 83
all 350
imp 351 83
imp 352 83
all 353
imp 354 83
imp 355 83
all 356
imp 357 83
imp 169 358
imp 359 83
imp 164 360
imp 361 83
= 17 56
imp 363 83
imp 362 364
imp 365 83
imp 366 83
imp 155 367
imp 368 83
imp 369 83
all 370
imp 371 83
imp 372 83
all 373
imp 374 83
s 18
+ 376 1
s 97
* 378 99
s 379
= 377 380
imp 381 83
all 382
imp 383 83
* 1 380
+ 385 18
= 116 386
imp 387 83
all 388
imp 389 83
imp 390 83
imp 384 391
imp 392 83
imp 393 83
imp 375 394
imp 395 83
imp 396 83
imp 137 397
imp 398 83
imp 399 83
all 400
imp 401 83
imp 402 83
all 403
imp 404 83
imp 120 405
all 406
imp 407 83
imp 115 408
imp 409 83
imp 410 83
imp 95 411
imp 412 83
imp 413 83
all 414
imp 415 83
imp 416 83
all 417
imp 418 83
imp 419 83
all 420
imp 421 83
all 422
all 423
all 424
all 425
imp 426 426
* 174 5
s 428
= 268 429
imp 430 83
all 431
imp 432 83
* 1 429
+ 434 99
= 17 435
imp 436 83
all 437
imp 438 83
imp 439 83
imp 433 440
imp 441 83
= 7 51
imp 443 83
all 444
imp 445 83
imp 446 405
all 447
imp 448 83
imp 442 449
imp 450 83
imp 451 83
imp 95 452
imp 453 83
imp 454 83
all 455
imp 456 83
imp 457 83
all 458
imp 459 83
* 51 99
s 461
= 7 462
imp 463 83
all 464
imp 465 83
* 1 462
+ 467 5
= 116 468
imp 469 83
all 470
imp 471 83
imp 472 83
imp 466 473
imp 474 83
= 5 1
imp 475 476
imp 460 477
all 478
all 479
all 480
all 481
all 482
imp 483 483
s 174
* 485 5
s 486
= 231 487
imp 488 83
all 489
imp 490 83
* 1 487
+ 492 116
= 17 493
imp 494 83
all 495
imp 496 83
imp 497 83
imp 491 498
imp 499 83
= 7 174
imp 501 83
all 502
imp 503 83
* 138 146
s 505
= 122 506
imp 507 83
all 508
imp 509 83
* 1 506
+ 511 17
= 172 512
imp 513 83
all 514
imp 515 83
imp 516 83
imp 510 517
imp 518 83
+ 269 1
= 520 116
imp 521 83
all 522
imp 523 83
imp 524 163
= 165 139
imp 526 83
all 527
imp 528 83
v n14
= 171 530
v n19
= 122 532
imp 533 83
all 534
imp 535 83
imp 536 227
all 537
all 538
v n17
s 540
* 541 5
s 542
= 231 543
imp 544 83
all 545
imp 546 83
* 1 543
+ 548 116
= 17 549
imp 550 83
all 551
imp 552 83
imp 553 83
imp 547 554
imp 555 83
imp 556 83
imp 539 557
imp 558 83
imp 559 83
imp 187 560
imp 561 83
imp 562 83
all 563
imp 564 83
imp 565 83
all 566
imp 567 83
imp 568 341
imp 569 83
imp 570 83
imp 531 571
imp 572 83
imp 573 83
all 574
imp 575 83
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 582 83
all 583
imp 584 83
imp 529 585
imp 586 83
imp 525 587
imp 588 83
imp 589 364
imp 590 83
imp 591 83
imp 519 592
imp 593 83
imp 594 83
all 595
imp 596 83
imp 597 83
all 598
imp 599 83
imp 600 394
imp 601 83
imp 602 83
imp 137 603
imp 604 83
imp 605 83
all 606
imp 607 83
imp 608 83
all 609
imp 610 83
imp 504 611
all 612
imp 613 83
imp 500 614
imp 615 83
imp 616 83
imp 95 617
imp 618 83
imp 619 83
all 620
imp 621 83
imp 622 83
all 623
imp 624 83
* 51 116
s 626
= 122 627
imp 628 83
all 629
imp 630 83
* 1 627
+ 632 17
= 304 633
imp 634 83
all 635
imp 636 83
imp 637 83
imp 631 638
imp 639 83
* 174 116
s 641
= 7 642
imp 643 83
all 644
imp 645 83
* 1 642
+ 647 5
= 304 648
imp 649 83
all 650
imp 651 83
imp 652 83
imp 646 653
imp 654 83
* 96 1
+ 5 656
= 17 657
imp 655 658
imp 640 659
imp 625 660
all 661
all 662
all 663
all 664
all 665
all 666
imp 667 667
= 98 429
imp 669 83
all 670
imp 671 83
+ 434 96
= 17 673
imp 674 83
all 675
imp 676 83
imp 677 83
imp 672 678
imp 679 83
* 138 540
s 681
= 122 682
imp 683 83
all 684
imp 685 83
* 1 682
+ 687 17
= 188 688
imp 689 83
all 690
imp 691 83
imp 692 83
imp 686 693
imp 694 83
= 175 116
imp 696 83
all 697
imp 698 83
imp 699 163
= 165 51
imp 701 83
all 702
imp 703 83
= 171 51
= 122 51
imp 706 83
all 707
imp 708 83
imp 709 227
all 710
all 711
= 231 429
imp 713 83
all 714
imp 715 83
+ 434 116
= 17 717
imp 718 83
all 719
imp 720 83
imp 721 83
imp 716 722
imp 723 83
imp 724 83
imp 712 725
imp 726 83
imp 727 83
imp 187 728
imp 729 83
imp 730 83
all 731
imp 732 83
imp 733 83
all 734
imp 735 83
imp 736 341
imp 737 83
imp 738 83
imp 705 739
imp 740 83
imp 741 83
all 742
imp 743 83
imp 744 83
all 745
imp 746 83
imp 747 83
all 748
imp 749 83
imp 750 83
all 751
imp 752 83
imp 704 753
imp 754 83
imp 700 755
imp 756 83
imp 757 364
imp 758 83
imp 759 83
imp 695 760
imp 761 83
imp 762 83
all 763
imp 764 83
imp 765 83
all 766
imp 767 83
imp 768 394
imp 769 83
imp 770 83
imp 137 771
imp 772 83
imp 773 83
all 774
imp 775 83
imp 776 83
all 777
imp 778 83
imp 446 779
all 780
imp 781 83
imp 680 782
imp 783 83
imp 784 83
imp 95 785
imp 786 83
imp 787 83
all 788
imp 789 83
imp 790 83
all 791
imp 792 83
imp 793 83
all 794
* 138 188
s 796
= 122 797
imp 798 83
all 799
imp 800 83
* 1 797
+ 802 17
= 532 803
imp 804 83
all 805
imp 806 83
imp 807 83
imp 801 808
imp 809 83
imp 810 760
imp 811 83
imp 812 83
all 813
imp 814 83
imp 815 83
all 816
imp 817 83
imp 818 394
imp 819 83
imp 820 83
imp 137 821
imp 822 83
imp 823 83
all 824
imp 825 83
imp 826 83
all 827
imp 828 83
imp 120 829
all 830
imp 831 83
imp 115 832
imp 833 83
imp 834 83
imp 95 835
imp 836 83
imp 837 83
all 838
imp 839 83
imp 840 83
all 841
imp 842 83
imp 843 83
all 844
imp 845 83
* 138 532
s 847
= 122 848
imp 849 83
all 850
imp 851 83
v n20
* 1 848
+ 854 17
= 853 855
imp 856 83
all 857
imp 858 83
imp 859 83
imp 852 860
imp 861 83
imp 862 367
imp 863 83
imp 864 83
all 865
imp 866 83
imp 867 83
all 868
imp 869 83
imp 870 394
imp 871 83
imp 872 83
imp 137 873
imp 874 83
imp 875 83
all 876
imp 877 83
imp 878 83
all 879
imp 880 83
imp 120 881
all 882
imp 883 83
imp 115 884
imp 885 83
imp 886 83
imp 95 887
imp 888 83
imp 889 83
all 890
imp 891 83
imp 892 83
all 893
imp 894 83
imp 895 83
all 896
imp 897 83
all 898
v n21
= 900 148
imp 901 83
all 902
imp 903 83
imp 904 83
imp 145 905
imp 906 83
imp 907 367
imp 908 83
imp 909 83
all 910
imp 911 83
imp 912 83
all 913
imp 914 83
imp 915 394
imp 916 83
imp 917 83
imp 137 918
imp 919 83
imp 920 83
all 921
imp 922 83
imp 923 83
all 924
imp 925 83
imp 120 926
all 927
imp 928 83
imp 115 929
imp 930 83
imp 931 83
imp 95 932
imp 933 83
imp 934 83
all 935
imp 936 83
imp 937 83
all 938
imp 939 83
imp 940 83
all 941
imp 942 83
all 943
all 944
v n9
hyp
mp 426 947 947
spec 425 946 948
spec 945 170 949
spec 899 51 950
spec 846 51 951
* 174 17
+ 428 116
= 953 954
* 138 232
s 956
= 122 957
imp 958 83
all 959
imp 960 83
* 1 957
+ 962 17
= 540 963
imp 964 83
all 965
imp 966 83
imp 967 83
imp 961 968
imp 969 83
imp 970 760
imp 971 83
imp 972 83
all 973
imp 974 83
imp 975 83
all 976
imp 977 83
imp 978 394
imp 979 83
imp 980 83
imp 137 981
imp 982 83
imp 983 83
all 984
imp 985 83
imp 986 83
all 987
imp 988 83
imp 446 989
all 990
imp 991 83
imp 680 992
imp 993 83
imp 994 83
imp 95 995
imp 996 83
imp 997 83
all 998
imp 999 83
imp 1000 83
all 1001
imp 1002 83
imp 1003 83
all 1004
imp 120 779
all 1006
imp 1007 83
imp 115 1008
imp 1009 83
imp 1010 83
imp 95 1011
imp 1012 83
imp 1013 83
all 1014
imp 1015 83
imp 1016 83
all 1017
imp 1018 83
imp 1019 83
all 1020
imp 1021 83
imp 810 367
imp 1023 83
imp 1024 83
all 1025
imp 1026 83
imp 1027 83
all 1028
imp 1029 83
imp 1030 394
imp 1031 83
imp 1032 83
imp 137 1033
imp 1034 83
imp 1035 83
all 1036
imp 1037 83
imp 1038 83
all 1039
imp 1040 83
imp 120 1041
all 1042
imp 1043 83
imp 115 1044
imp 1045 83
imp 1046 83
imp 95 1047
imp 1048 83
imp 1049 83
all 1050
imp 1051 83
imp 1052 83
all 1053
imp 1054 83
imp 1055 83
all 1056
imp 1057 83
all 1058
= 853 148
imp 1060 83
all 1061
imp 1062 83
imp 1063 83
imp 145 1064
imp 1065 83
imp 1066 367
imp 1067 83
imp 1068 83
all 1069
imp 1070 83
imp 1071 83
all 1072
imp 1073 83
imp 1074 394
imp 1075 83
imp 1076 83
imp 137 1077
imp 1078 83
imp 1079 83
all 1080
imp 1081 83
imp 1082 83
all 1083
imp 1084 83
imp 120 1085
all 1086
imp 1087 83
imp 115 1088
imp 1089 83
imp 1090 83
imp 95 1091
imp 1092 83
imp 1093 83
all 1094
imp 1095 83
imp 1096 83
all 1097
imp 1098 83
imp 1099 83
all 1100
imp 1101 83
all 1102
all 1103
v n7
spec 425 170 948
spec 1104 1105 1106
spec 1059 51 1107
spec 1022 51 1108
* 174 96
+ 953 304
= 1110 1111
+ 99 304
= 116 1113
= 98 487
imp 1115 83
all 1116
imp 1117 83
+ 492 96
= 17 1119
imp 1120 83
all 1121
imp 1122 83
imp 1123 83
imp 1118 1124
imp 1125 83
+ 485 1
= 1127 116
imp 1128 83
all 1129
imp 1130 83
imp 1131 163
= 165 174
imp 1133 83
all 1134
imp 1135 83
= 171 174
= 122 174
imp 1138 83
all 1139
imp 1140 83
imp 1141 227
all 1142
all 1143
imp 500 83
imp 1144 1145
imp 1146 83
imp 1147 83
imp 187 1148
imp 1149 83
imp 1150 83
all 1151
imp 1152 83
imp 1153 83
all 1154
imp 1155 83
imp 1156 341
imp 1157 83
imp 1158 83
imp 1137 1159
imp 1160 83
imp 1161 83
all 1162
imp 1163 83
imp 1164 83
all 1165
imp 1166 83
imp 1167 83
all 1168
imp 1169 83
imp 1170 83
all 1171
imp 1172 83
imp 1136 1173
imp 1174 83
imp 1132 1175
imp 1176 83
imp 1177 364
imp 1178 83
imp 1179 83
imp 862 1180
imp 1181 83
imp 1182 83
all 1183
imp 1184 83
imp 1185 83
all 1186
imp 1187 83
imp 1188 394
imp 1189 83
imp 1190 83
imp 137 1191
imp 1192 83
imp 1193 83
all 1194
imp 1195 83
imp 1196 83
all 1197
imp 1198 83
imp 504 1199
all 1200
imp 1201 83
imp 1126 1202
imp 1203 83
imp 1204 83
imp 95 1205
imp 1206 83
imp 1207 83
all 1208
imp 1209 83
imp 1210 83
all 1211
imp 1212 83
imp 1213 83
all 1214
* 138 853
s 1216
= 122 1217
imp 1218 83
all 1219
imp 1220 83
* 1 1217
+ 1222 17
= 900 1223
imp 1224 83
all 1225
imp 1226 83
imp 1227 83
imp 1221 1228
imp 1229 83
imp 1230 1180
imp 1231 83
imp 1232 83
all 1233
imp 1234 83
imp 1235 83
all 1236
imp 1237 83
imp 1238 394
imp 1239 83
imp 1240 83
imp 137 1241
imp 1242 83
imp 1243 83
all 1244
imp 1245 83
imp 1246 83
all 1247
imp 1248 83
imp 120 1249
all 1250
imp 1251 83
imp 115 1252
imp 1253 83
imp 1254 83
imp 95 1255
imp 1256 83
imp 1257 83
all 1258
imp 1259 83
imp 1260 83
all 1261
imp 1262 83
imp 1263 83
all 1264
imp 1265 83
* 138 900
s 1267
= 122 1268
imp 1269 83
all 1270
imp 1271 83
v n22
* 1 1268
+ 1274 17
= 1273 1275
imp 1276 83
all 1277
imp 1278 83
imp 1279 83
imp 1272 1280
imp 1281 83
imp 1282 367
imp 1283 83
imp 1284 83
all 1285
imp 1286 83
imp 1287 83
all 1288
imp 1289 83
imp 1290 394
imp 1291 83
imp 1292 83
imp 137 1293
imp 1294 83
imp 1295 83
all 1296
imp 1297 83
imp 1298 83
all 1299
imp 1300 83
imp 120 1301
all 1302
imp 1303 83
imp 115 1304
imp 1305 83
imp 1306 83
imp 95 1307
imp 1308 83
imp 1309 83
all 1310
imp 1311 83
imp 1312 83
all 1313
imp 1314 83
imp 1315 83
all 1316
imp 1317 83
all 1318
v n23
= 1320 148
imp 1321 83
all 1322
imp 1323 83
imp 1324 83
imp 145 1325
imp 1326 83
imp 1327 367
imp 1328 83
imp 1329 83
all 1330
imp 1331 83
imp 1332 83
all 1333
imp 1334 83
imp 1335 394
imp 1336 83
imp 1337 83
imp 137 1338
imp 1339 83
imp 1340 83
all 1341
imp 1342 83
imp 1343 83
all 1344
imp 1345 83
imp 120 1346
all 1347
imp 1348 83
imp 115 1349
imp 1350 83
imp 1351 83
imp 95 1352
imp 1353 83
imp 1354 83
all 1355
imp 1356 83
imp 1357 83
all 1358
imp 1359 83
imp 1360 83
all 1361
imp 1362 83
all 1363
all 1364
spec 425 139 948
spec 1365 156 1366
spec 1319 174 1367
spec 1266 174 1368
* 174 99
+ 1110 1105
= 1370 1371
imp 810 1180
imp 1373 83
imp 1374 83
all 1375
imp 1376 83
imp 1377 83
all 1378
imp 1379 83
imp 1380 394
imp 1381 83
imp 1382 83
imp 137 1383
imp 1384 83
imp 1385 83
all 1386
imp 1387 83
imp 1388 83
all 1389
imp 1390 83
imp 504 1391
all 1392
imp 1393 83
imp 1126 1394
imp 1395 83
imp 1396 83
imp 95 1397
imp 1398 83
imp 1399 83
all 1400
imp 1401 83
imp 1402 83
all 1403
imp 1404 83
imp 1405 83
all 1406
imp 120 1199
all 1408
imp 1409 83
imp 115 1410
imp 1411 83
imp 1412 83
imp 95 1413
imp 1414 83
imp 1415 83
all 1416
imp 1417 83
imp 1418 83
all 1419
imp 1420 83
imp 1421 83
all 1422
imp 1423 83
imp 1230 367
imp 1425 83
imp 1426 83
all 1427
imp 1428 83
imp 1429 83
all 1430
imp 1431 83
imp 1432 394
imp 1433 83
imp 1434 83
imp 137 1435
imp 1436 83
imp 1437 83
all 1438
imp 1439 83
imp 1440 83
all 1441
imp 1442 83
imp 120 1443
all 1444
imp 1445 83
imp 115 1446
imp 1447 83
imp 1448 83
imp 95 1449
imp 1450 83
imp 1451 83
all 1452
imp 1453 83
imp 1454 83
all 1455
imp 1456 83
imp 1457 83
all 1458
imp 1459 83
all 1460
= 1273 148
imp 1462 83
all 1463
imp 1464 83
imp 1465 83
imp 145 1466
imp 1467 83
imp 1468 367
imp 1469 83
imp 1470 83
all 1471
imp 1472 83
imp 1473 83
all 1474
imp 1475 83
imp 1476 394
imp 1477 83
imp 1478 83
imp 137 1479
imp 1480 83
imp 1481 83
all 1482
imp 1483 83
imp 1484 83
all 1485
imp 1486 83
imp 120 1487
all 1488
imp 1489 83
imp 115 1490
imp 1491 83
imp 1492 83
imp 95 1493
imp 1494 83
imp 1495 83
all 1496
imp 1497 83
imp 1498 83
all 1499
imp 1500 83
imp 1501 83
all 1502
imp 1503 83
all 1504
all 1505
spec 425 156 948
spec 1506 946 1507
spec 1461 174 1508
spec 1424 174 1509
+ 1370 170
= 641 1511
+ 304 170
+ 1513 641
+ 1513 1511
= 1514 1515
* 174 304
+ 1 1517
+ 641 946
+ 1 1519
= 1518 1520
= 1517 1519
imp 1521 1522
* 174 1105
+ 1 1524
= 1525 13
= 1524 5
imp 1526 1527
all 1528
spec 46 641 947
spec 1529 1511 1530
spec 1523 1513 1531
+ 1105 946
+ 1533 1517
= 1534 1
+ 1105 641
+ 170 1517
= 1537 1
= 17 1
* 174 170
+ 1 1540
* 174 946
+ 1 1542
+ 1533 1519
= 1543 1544
+ 304 1370
= 1 5
* 174 139
s 1548
= 231 1549
imp 1550 83
all 1551
imp 1552 83
* 1 1549
+ 1554 116
= 146 1555
imp 1556 83
all 1557
imp 1558 83
imp 1559 83
imp 1553 1560
imp 1561 83
s 1105
+ 1563 1
* 51 139
s 1565
= 1564 1566
imp 1567 83
all 1568
imp 1569 83
* 1 1566
+ 1571 1105
= 146 1572
imp 1573 83
all 1574
imp 1575 83
imp 1576 83
imp 1570 1577
imp 1578 83
= 268 487
imp 1580 83
all 1581
imp 1582 83
+ 492 99
= 17 1584
imp 1585 83
all 1586
imp 1587 83
imp 1588 83
imp 1583 1589
imp 1590 83
imp 1591 1202
imp 1592 83
imp 1593 83
imp 95 1594
imp 1595 83
imp 1596 83
all 1597
imp 1598 83
imp 1599 83
all 1600
imp 1601 83
s 170
+ 1603 1
* 51 146
s 1605
= 1604 1606
imp 1607 83
all 1608
imp 1609 83
* 1 1606
+ 1611 170
= 172 1612
imp 1613 83
all 1614
imp 1615 83
imp 1616 83
imp 1610 1617
imp 1618 83
* 174 146
s 1620
= 7 1621
imp 1622 83
all 1623
imp 1624 83
* 1 1621
+ 1626 5
= 172 1627
imp 1628 83
all 1629
imp 1630 83
imp 1631 83
imp 1625 1632
imp 1633 83
* 174 1
+ 1105 1635
= 5 1636
imp 1634 1637
imp 1619 1638
imp 1602 1639
imp 504 1249
all 1641
imp 1642 83
imp 500 1643
imp 1644 83
imp 1645 83
imp 95 1646
imp 1647 83
imp 1648 83
all 1649
imp 1650 83
imp 1651 83
all 1652
imp 1653 83
* 51 172
s 1655
= 122 1656
imp 1657 83
all 1658
imp 1659 83
* 1 1656
+ 1661 17
= 530 1662
imp 1663 83
all 1664
imp 1665 83
imp 1666 83
imp 1660 1667
imp 1668 83
* 174 172
s 1670
= 7 1671
imp 1672 83
all 1673
imp 1674 83
* 1 1671
+ 1676 5
= 530 1677
imp 1678 83
all 1679
imp 1680 83
imp 1681 83
imp 1675 1682
imp 1683 83
+ 5 1635
= 17 1685
imp 1684 1686
imp 1669 1687
imp 1654 1688
all 1689
imp 1282 1180
imp 1691 83
imp 1692 83
all 1693
imp 1694 83
imp 1695 83
all 1696
imp 1697 83
imp 1698 394
imp 1699 83
imp 1700 83
imp 137 1701
imp 1702 83
imp 1703 83
all 1704
imp 1705 83
imp 1706 83
all 1707
imp 1708 83
imp 504 1709
all 1710
imp 1711 83
imp 500 1712
imp 1713 83
imp 1714 83
imp 95 1715
imp 1716 83
imp 1717 83
all 1718
imp 1719 83
imp 1720 83
all 1721
imp 1722 83
* 51 530
s 1724
= 122 1725
imp 1726 83
all 1727
imp 1728 83
v n15
* 1 1725
+ 1731 17
= 1730 1732
imp 1733 83
all 1734
imp 1735 83
imp 1736 83
imp 1729 1737
imp 1738 83
* 174 530
s 1740
= 7 1741
imp 1742 83
all 1743
imp 1744 83
* 1 1741
+ 1746 5
= 1730 1747
imp 1748 83
all 1749
imp 1750 83
imp 1751 83
imp 1745 1752
imp 1753 83
imp 1754 1686
imp 1739 1755
imp 1723 1756
all 1757
all 1758
* 138 1273
s 1760
= 122 1761
imp 1762 83
all 1763
imp 1764 83
* 1 1761
+ 1766 17
= 1320 1767
imp 1768 83
all 1769
imp 1770 83
imp 1771 83
imp 1765 1772
imp 1773 83
imp 1774 592
imp 1775 83
imp 1776 83
all 1777
imp 1778 83
imp 1779 83
all 1780
imp 1781 83
imp 1782 394
imp 1783 83
imp 1784 83
imp 137 1785
imp 1786 83
imp 1787 83
all 1788
imp 1789 83
imp 1790 83
all 1791
imp 1792 83
imp 504 1793
all 1794
imp 1795 83
imp 500 1796
imp 1797 83
imp 1798 83
imp 95 1799
imp 1800 83
imp 1801 83
all 1802
imp 1803 83
imp 1804 83
all 1805
imp 1806 83
* 51 1730
s 1808
= 122 1809
imp 1810 83
all 1811
imp 1812 83
* 1 1809
+ 1814 17
= 232 1815
imp 1816 83
all 1817
imp 1818 83
imp 1819 83
imp 1813 1820
imp 1821 83
* 174 1730
s 1823
= 7 1824
imp 1825 83
all 1826
imp 1827 83
* 1 1824
+ 1829 5
= 232 1830
imp 1831 83
all 1832
imp 1833 83
imp 1834 83
imp 1828 1835
imp 1836 83
imp 1837 658
imp 1822 1838
imp 1807 1839
all 1840
all 1841
all 1842
v n24
= 1844 512
imp 1845 83
all 1846
imp 1847 83
imp 1848 83
imp 510 1849
imp 1850 83
imp 1851 592
imp 1852 83
imp 1853 83
all 1854
imp 1855 83
imp 1856 83
all 1857
imp 1858 83
imp 1859 394
imp 1860 83
imp 1861 83
imp 137 1862
imp 1863 83
imp 1864 83
all 1865
imp 1866 83
imp 1867 83
all 1868
imp 1869 83
imp 504 1870
all 1871
imp 1872 83
imp 500 1873
imp 1874 83
imp 1875 83
imp 95 1876
imp 1877 83
imp 1878 83
all 1879
imp 1880 83
imp 1881 83
all 1882
imp 1883 83
= 540 633
imp 1885 83
all 1886
imp 1887 83
imp 1888 83
imp 631 1889
imp 1890 83
= 540 648
imp 1892 83
all 1893
imp 1894 83
imp 1895 83
imp 646 1896
imp 1897 83
imp 1898 658
imp 1891 1899
imp 1884 1900
all 1901
all 1902
all 1903
all 1904
mp 667 947 947
spec 666 139 1906
spec 1905 156 1907
spec 1843 174 1908
spec 1759 1 1909
spec 1690 304 1910
spec 1640 99 1911
mp 1405 1912 947
mp 1579 1913 947
mp 1562 1914 947
refl 1
law 1916
subst 1547 1 1546 1915 1917
+ 1536 1542
= 1919 1
+ 170 170
+ 304 1921
+ 99 1922
+ 99 1923
= 1 1544
= 1544 1
+ 99 170
+ 99 1927
+ 1513 1928
+ 116 946
+ 116 1930
+ 1533 1931
= 1932 1
+ 99 1921
+ 99 1934
+ 304 1935
+ 946 946
+ 116 1937
+ 116 1938
+ 1105 1939
= 1940 1
+ 304 1934
+ 99 1942
+ 1105 1938
+ 116 1944
= 1945 165
+ 1105 165
+ 1105 1
+ 116 1948
= 1947 1949
+ 170 8
+ 170 1
+ 5 1952
= 1951 1953
all 1954
spec 34 304 947
spec 1955 99 1956
spec 1950 1921 1957
refl 1943
law 1959
subst 1946 1942 1923 1958 1960
spec 1950 1934 1957
subst 1941 1943 1924 1961 1962
+ 170 1928
+ 304 1964
+ 946 1931
+ 1105 1966
= 1967 1948
= 1966 1
+ 170 1927
+ 99 1970
+ 946 1930
+ 116 1972
= 1973 165
+ 946 165
+ 946 1
+ 116 1976
= 1975 1977
+ 156 8
+ 156 1
+ 5 1980
= 1979 1981
all 1982
spec 34 170 947
spec 1983 99 1984
spec 1978 170 1985
refl 1971
law 1987
subst 1974 1970 1934 1986 1988
spec 1978 1927 1985
subst 1969 1971 1935 1989 1990
refl 1965
law 1992
subst 1968 1964 1935 1991 1993
+ 1533 1
+ 1105 1976
= 1995 1996
+ 170 5
+ 1998 1
= 1999 1951
all 2000
spec 23 304 947
spec 2001 170 2002
spec 1997 1928 2003
subst 1933 1965 1936 1994 2004
subst 1933 1936 1924 1963 2005
= 1544 1995
= 1519 1
+ 99 99
+ 2009 170
+ 116 116
+ 2011 1
+ 116 165
= 2012 2013
+ 304 5
+ 2015 1
+ 304 8
= 2016 2017
all 2018
spec 23 99 947
spec 2019 99 2020
spec 2014 170 2021
+ 1 946
= 1519 2023
= 641 1
+ 51 51
* 2026 99
* 2026 116
= 2028 1
+ 461 461
+ 626 626
= 2031 1
+ 99 461
+ 116 626
= 2034 165
spec 53 99 947
refl 2033
law 2037
subst 2035 461 99 2036 2038
+ 1 626
= 2031 2040
refl 2030
law 2042
subst 2041 461 99 2036 2043
subst 2032 2033 2009 2039 2044
* 2026 1
+ 52 52
= 2046 2047
+ 51 5
* 2049 1
+ 52 56
= 2050 2051
all 2052
spec 77 51 947
spec 2053 51 2054
spec 2048 99 2055
subst 2029 2030 2009 2045 2056
* 1 116
= 641 2058
= 1 2026
= 2026 1
+ 51 0
s 2062
s 1
= 2063 2064
add0 51
law 2066
refl 2063
law 2068
subst 2065 2062 51 2067 2069
addS 51 0
law 2071
subst 2061 2063 174 2070 2072
refl 2026
law 2074
subst 2060 2026 174 2073 2075
refl 1370
law 2077
subst 2059 174 2026 2076 2078
subst 2025 2027 2009 2057 2079
refl 1511
law 2081
subst 2024 1370 2009 2080 2082
subst 2008 2010 1928 2022 2083
refl 1515
law 2085
subst 2007 1511 1928 2084 2086
subst 1926 1929 1924 2006 2087
subst 1925 1515 1924 2088 2086
+ 99 1113
+ 2090 1921
+ 116 1105
+ 116 2092
+ 2093 1937
= 2094 1
+ 1113 1921
+ 99 2096
+ 2092 1937
+ 116 2098
= 2099 165
+ 2092 1
= 2101 1949
spec 2019 304 2020
spec 2102 1921 2103
refl 2097
law 2105
subst 2100 2096 1923 2104 2106
+ 2093 1
+ 116 2101
= 2108 2109
spec 2019 1113 2020
spec 2110 1921 2111
subst 2095 2097 1924 2107 2112
+ 2090 1540
+ 2093 1542
= 2115 2108
= 1542 1
* 2026 170
* 2026 946
= 2119 1
* 51 170
+ 2121 2121
* 51 946
+ 2123 2123
= 2124 1
+ 170 2121
+ 946 2123
= 2127 1976
spec 53 170 947
refl 2126
law 2130
subst 2128 2121 170 2129 2131
+ 1 2123
= 2124 2133
refl 2122
law 2135
subst 2134 2121 170 2129 2136
subst 2125 2126 1921 2132 2137
spec 2048 170 2055
subst 2120 2122 1921 2138 2139
* 1 946
= 1542 2141
refl 1540
law 2143
subst 2142 174 2026 2076 2144
subst 2117 2118 1921 2140 2145
refl 2114
law 2147
subst 2116 1540 1921 2146 2148
= 1919 1543
= 1536 1
+ 304 2009
+ 1105 2011
= 2153 1
+ 304 99
+ 99 2155
+ 1105 116
+ 116 2157
= 2158 165
+ 1 1105
= 1948 2160
spec 15 304 947
spec 2161 99 2162
refl 2156
law 2164
subst 2159 2155 1113 2163 2165
spec 1950 99 1957
subst 2154 2156 2090 2166 2167
= 1536 1948
refl 1546
law 2170
subst 2169 1370 2009 2080 2171
subst 2151 2152 2090 2168 2172
+ 1546 1540
refl 2174
law 2175
subst 2150 1546 2090 2173 2176
subst 1920 2114 2091 2149 2177
subst 1920 2091 1924 2113 2178
subst 1920 1924 1515 2089 2179
subst 1545 1546 1 1918 2180
imp 1591 1643
imp 2182 83
imp 2183 83
imp 95 2184
imp 2185 83
imp 2186 83
all 2187
imp 2188 83
imp 2189 83
all 2190
imp 2191 83
= 175 156
imp 2193 83
all 2194
imp 2195 83
= 175 139
imp 2197 83
all 2198
imp 2199 83
= 17 1543
imp 1213 2201
imp 1723 2202
imp 2200 2203
= 175 146
imp 2205 83
all 2206
imp 2207 83
imp 1774 1180
imp 2209 83
imp 2210 83
all 2211
imp 2212 83
imp 2213 83
all 2214
imp 2215 83
imp 2216 394
imp 2217 83
imp 2218 83
imp 137 2219
imp 2220 83
imp 2221 83
all 2222
imp 2223 83
imp 2224 83
all 2225
imp 2226 83
imp 504 2227
all 2228
imp 2229 83
imp 1591 2230
imp 2231 83
imp 2232 83
imp 95 2233
imp 2234 83
imp 2235 83
all 2236
imp 2237 83
imp 2238 83
all 2239
imp 2240 83
imp 1126 1643
imp 2242 83
imp 2243 83
imp 95 2244
imp 2245 83
imp 2246 83
all 2247
imp 2248 83
imp 2249 83
all 2250
imp 2251 83
* 174 156
+ 1 2253
= 5 2254
imp 2252 2255
imp 2241 2256
imp 2208 2257
all 2258
+ 96 1
= 2260 172
imp 2261 83
all 2262
imp 2263 83
* 138 5
s 2265
= 268 2266
imp 2267 83
all 2268
imp 2269 83
* 1 2266
+ 2271 99
= 17 2272
imp 2273 83
all 2274
imp 2275 83
imp 2276 83
imp 2270 2277
imp 2278 83
= 7 304
imp 2280 83
all 2281
imp 2282 83
* 138 1320
s 2284
= 122 2285
imp 2286 83
all 2287
imp 2288 83
* 1 2285
+ 2290 17
= 1844 2291
imp 2292 83
all 2293
imp 2294 83
imp 2295 83
imp 2289 2296
imp 2297 83
imp 2298 367
imp 2299 83
imp 2300 83
all 2301
imp 2302 83
imp 2303 83
all 2304
imp 2305 83
imp 2306 394
imp 2307 83
imp 2308 83
imp 137 2309
imp 2310 83
imp 2311 83
all 2312
imp 2313 83
imp 2314 83
all 2315
imp 2316 83
imp 2283 2317
all 2318
imp 2319 83
imp 2279 2320
imp 2321 83
imp 2322 83
imp 95 2323
imp 2324 83
imp 2325 83
all 2326
imp 2327 83
imp 2328 83
all 2329
imp 2330 83
= 98 2266
imp 2332 83
all 2333
imp 2334 83
+ 2271 96
= 17 2336
imp 2337 83
all 2338
imp 2339 83
imp 2340 83
imp 2335 2341
imp 2342 83
imp 2283 1301
all 2344
imp 2345 83
imp 2343 2346
imp 2347 83
imp 2348 83
imp 95 2349
imp 2350 83
imp 2351 83
all 2352
imp 2353 83
imp 2354 83
all 2355
imp 2356 83
* 17 139
+ 1 2358
= 5 2359
imp 2357 2360
imp 2331 2361
imp 2264 2362
all 2363
all 2364
spec 2365 174 947
spec 2259 5 2366
spec 2204 1 2367
mp 2196 2368 947
mp 2192 2369 947
mp 1405 2370 947
subst 1539 1541 1515 2181 2371
= 1 17
+ 305 1
= 2374 1671
imp 2375 83
all 2376
imp 2377 83
+ 1676 304
= 530 2379
imp 2380 83
all 2381
imp 2382 83
imp 2383 83
imp 2378 2384
imp 2385 83
= 1604 1656
imp 2387 83
all 2388
imp 2389 83
+ 1661 170
= 530 2391
imp 2392 83
all 2393
imp 2394 83
imp 2395 83
imp 2390 2396
imp 2397 83
s 946
+ 2399 1
= 2400 1725
imp 2401 83
all 2402
imp 2403 83
+ 1731 946
= 1730 2405
imp 2406 83
all 2407
imp 2408 83
imp 2409 83
imp 2404 2410
imp 2411 83
+ 170 1635
= 17 2413
imp 1754 2414
imp 2412 2415
imp 1723 2416
= 2374 487
imp 2418 83
all 2419
imp 2420 83
+ 492 304
= 17 2422
imp 2423 83
all 2424
imp 2425 83
imp 2426 83
imp 2421 2427
imp 2428 83
imp 2429 2230
imp 2430 83
imp 2431 83
imp 95 2432
imp 2433 83
imp 2434 83
all 2435
imp 2436 83
imp 2437 83
all 2438
imp 2439 83
= 96 1685
imp 1837 2441
imp 1822 2442
imp 2440 2443
all 2444
imp 2298 1180
imp 2446 83
imp 2447 83
all 2448
imp 2449 83
imp 2450 83
all 2451
imp 2452 83
imp 2453 394
imp 2454 83
imp 2455 83
imp 137 2456
imp 2457 83
imp 2458 83
all 2459
imp 2460 83
imp 2461 83
all 2462
imp 2463 83
imp 504 2464
all 2465
imp 2466 83
imp 500 2467
imp 2468 83
imp 2469 83
imp 95 2470
imp 2471 83
imp 2472 83
all 2473
imp 2474 83
imp 2475 83
all 2476
imp 2477 83
* 51 232
s 2479
= 122 2480
imp 2481 83
all 2482
imp 2483 83
* 1 2480
+ 2485 17
= 540 2486
imp 2487 83
all 2488
imp 2489 83
imp 2490 83
imp 2484 2491
imp 2492 83
* 174 232
s 2494
= 7 2495
imp 2496 83
all 2497
imp 2498 83
* 1 2495
+ 2500 5
= 540 2501
imp 2502 83
all 2503
imp 2504 83
imp 2505 83
imp 2499 2506
imp 2507 83
imp 2508 1686
imp 2493 2509
imp 2478 2510
all 2511
all 2512
* 138 1844
s 2514
= 122 2515
imp 2516 83
all 2517
imp 2518 83
v n25
* 1 2515
+ 2521 17
= 2520 2522
imp 2523 83
all 2524
imp 2525 83
imp 2526 83
imp 2519 2527
imp 2528 83
imp 2529 592
imp 2530 83
imp 2531 83
all 2532
imp 2533 83
imp 2534 83
all 2535
imp 2536 83
imp 2537 394
imp 2538 83
imp 2539 83
imp 137 2540
imp 2541 83
imp 2542 83
all 2543
imp 2544 83
imp 2545 83
all 2546
imp 2547 83
imp 504 2548
all 2549
imp 2550 83
imp 500 2551
imp 2552 83
imp 2553 83
imp 95 2554
imp 2555 83
imp 2556 83
all 2557
imp 2558 83
imp 2559 83
all 2560
imp 2561 83
* 51 540
s 2563
= 122 2564
imp 2565 83
all 2566
imp 2567 83
* 1 2564
+ 2569 17
= 188 2570
imp 2571 83
all 2572
imp 2573 83
imp 2574 83
imp 2568 2575
imp 2576 83
* 174 540
s 2578
= 7 2579
imp 2580 83
all 2581
imp 2582 83
* 1 2579
+ 2584 5
= 188 2585
imp 2586 83
all 2587
imp 2588 83
imp 2589 83
imp 2583 2590
imp 2591 83
imp 2592 658
imp 2577 2593
imp 2562 2594
all 2595
all 2596
all 2597
v n26
= 2599 512
imp 2600 83
all 2601
imp 2602 83
imp 2603 83
imp 510 2604
imp 2605 83
imp 2606 592
imp 2607 83
imp 2608 83
all 2609
imp 2610 83
imp 2611 83
all 2612
imp 2613 83
imp 2614 394
imp 2615 83
imp 2616 83
imp 137 2617
imp 2618 83
imp 2619 83
all 2620
imp 2621 83
imp 2622 83
all 2623
imp 2624 83
imp 504 2625
all 2626
imp 2627 83
imp 500 2628
imp 2629 83
imp 2630 83
imp 95 2631
imp 2632 83
imp 2633 83
all 2634
imp 2635 83
imp 2636 83
all 2637
imp 2638 83
= 532 633
imp 2640 83
all 2641
imp 2642 83
imp 2643 83
imp 631 2644
imp 2645 83
= 532 648
imp 2647 83
all 2648
imp 2649 83
imp 2650 83
imp 646 2651
imp 2652 83
imp 2653 658
imp 2646 2654
imp 2639 2655
all 2656
all 2657
all 2658
all 2659
spec 666 172 1906
spec 2660 146 2661
spec 2598 174 2662
spec 2513 5 2663
spec 2445 1105 2664
spec 2417 116 2665
mp 2192 2666 947
mp 2398 2667 947
mp 2386 2668 947
refl 5
law 2670
subst 2373 5 1536 2669 2671
subst 1538 5 1515 2372 2672
= 1534 1518
= 1 170
refl 1105
law 2676
subst 2675 1105 1513 947 2677
refl 1514
law 2679
subst 2674 1513 1105 2678 2680
subst 1535 1536 1515 2673 2681
mp 1516 1532 2682
mp 1512 947 2683
intro 2684
gen 2685
mp 1407 1510 2686
intro 2687
dne 2688
mp 1372 947 2689
intro 2690
gen 2691
mp 1215 1369 2692
intro 2693
dne 2694
intro 2695
= 304 1
* 51 304
+ 1 2698
* 51 1105
+ 1 2700
= 2701 2092
s 2123
= 231 2703
imp 2704 83
all 2705
imp 2706 83
* 1 2703
+ 2708 116
= 156 2709
imp 2710 83
all 2711
imp 2712 83
imp 2713 83
imp 2707 2714
imp 2715 83
imp 442 782
imp 2717 83
imp 2718 83
imp 95 2719
imp 2720 83
imp 2721 83
all 2722
imp 2723 83
imp 2724 83
all 2725
imp 2726 83
* 51 156
s 2728
= 7 2729
imp 2730 83
all 2731
imp 2732 83
* 1 2729
+ 2734 5
= 139 2735
imp 2736 83
all 2737
imp 2738 83
imp 2739 83
imp 2733 2740
imp 2741 83
imp 2742 476
imp 2727 2743
imp 446 829
all 2745
imp 2746 83
imp 442 2747
imp 2748 83
imp 2749 83
imp 95 2750
imp 2751 83
imp 2752 83
all 2753
imp 2754 83
imp 2755 83
all 2756
imp 2757 83
= 7 1566
imp 2759 83
all 2760
imp 2761 83
+ 1571 5
= 146 2763
imp 2764 83
all 2765
imp 2766 83
imp 2767 83
imp 2762 2768
imp 2769 83
imp 2770 476
imp 2758 2771
all 2772
imp 446 881
all 2774
imp 2775 83
imp 442 2776
imp 2777 83
imp 2778 83
imp 95 2779
imp 2780 83
imp 2781 83
all 2782
imp 2783 83
imp 2784 83
all 2785
imp 2786 83
= 7 1606
imp 2788 83
all 2789
imp 2790 83
+ 1611 5
= 172 2792
imp 2793 83
all 2794
imp 2795 83
imp 2796 83
imp 2791 2797
imp 2798 83
imp 2799 476
imp 2787 2800
all 2801
all 2802
imp 446 926
all 2804
imp 2805 83
imp 442 2806
imp 2807 83
imp 2808 83
imp 95 2809
imp 2810 83
imp 2811 83
all 2812
imp 2813 83
imp 2814 83
all 2815
imp 2816 83
= 530 468
imp 2818 83
all 2819
imp 2820 83
imp 2821 83
imp 466 2822
imp 2823 83
imp 2824 476
imp 2817 2825
all 2826
all 2827
all 2828
mp 483 947 947
spec 482 946 2830
spec 2829 170 2831
spec 2803 51 2832
spec 2773 1 2833
spec 2744 99 2834
mp 1003 2835 947
mp 2716 2836 947
subst 1547 1 99 2837 1917
+ 116 2700
= 2839 165
spec 53 304 947
+ 99 2698
refl 2842
law 2843
subst 2840 2698 304 2841 2844
subst 2702 99 1 2838 2845
= 79 170
imp 2847 83
all 2848
imp 2849 83
= 79 946
imp 2851 83
all 2852
imp 2853 83
imp 862 760
imp 2855 83
imp 2856 83
all 2857
imp 2858 83
imp 2859 83
all 2860
imp 2861 83
imp 2862 394
imp 2863 83
imp 2864 83
imp 137 2865
imp 2866 83
imp 2867 83
all 2868
imp 2869 83
imp 2870 83
all 2871
imp 2872 83
imp 446 2873
all 2874
imp 2875 83
imp 724 2876
imp 2877 83
imp 2878 83
imp 95 2879
imp 2880 83
imp 2881 83
all 2882
imp 2883 83
imp 2884 83
all 2885
imp 2886 83
= 17 2701
imp 793 2888
imp 2887 2889
imp 2854 2890
= 79 156
imp 2892 83
all 2893
imp 2894 83
imp 1230 760
imp 2896 83
imp 2897 83
all 2898
imp 2899 83
imp 2900 83
all 2901
imp 2902 83
imp 2903 394
imp 2904 83
imp 2905 83
imp 137 2906
imp 2907 83
imp 2908 83
all 2909
imp 2910 83
imp 2911 83
all 2912
imp 2913 83
imp 446 2914
all 2915
imp 2916 83
imp 442 2917
imp 2918 83
imp 2919 83
imp 95 2920
imp 2921 83
imp 2922 83
all 2923
imp 2924 83
imp 2925 83
all 2926
imp 2927 83
imp 680 2747
imp 2929 83
imp 2930 83
imp 95 2931
imp 2932 83
imp 2933 83
all 2934
imp 2935 83
imp 2936 83
all 2937
imp 2938 83
+ 1 2121
= 5 2940
imp 2939 2941
imp 2928 2942
imp 2895 2943
all 2944
= 2260 139
imp 2946 83
all 2947
imp 2948 83
imp 2279 2346
imp 2950 83
imp 2951 83
imp 95 2952
imp 2953 83
imp 2954 83
all 2955
imp 2956 83
imp 2957 83
all 2958
imp 2959 83
imp 2283 881
all 2961
imp 2962 83
imp 2343 2963
imp 2964 83
imp 2965 83
imp 95 2966
imp 2967 83
imp 2968 83
all 2969
imp 2970 83
imp 2971 83
all 2972
imp 2973 83
* 17 946
+ 1 2975
= 5 2976
imp 2974 2977
imp 2960 2978
imp 2949 2979
all 2980
all 2981
spec 2982 51 947
spec 2945 5 2983
spec 2891 1 2984
mp 2850 2985 947
mp 2758 2986 947
mp 1003 2987 947
subst 1539 2699 1113 2846 2988
= 2374 1566
imp 2990 83
all 2991
imp 2992 83
+ 1571 304
= 146 2994
imp 2995 83
all 2996
imp 2997 83
imp 2998 83
imp 2993 2999
imp 3000 83
imp 2799 1539
imp 2887 3002
= 7 1656
imp 3004 83
all 3005
imp 3006 83
+ 1661 5
= 530 3008
imp 3009 83
all 3010
imp 3011 83
imp 3012 83
imp 3007 3013
imp 3014 83
imp 3015 476
imp 2928 3016
all 3017
imp 446 1301
all 3019
imp 3020 83
imp 442 3021
imp 3022 83
imp 3023 83
imp 95 3024
imp 3025 83
imp 3026 83
all 3027
imp 3028 83
imp 3029 83
all 3030
imp 3031 83
= 7 1725
imp 3033 83
all 3034
imp 3035 83
+ 1731 5
= 1730 3037
imp 3038 83
all 3039
imp 3040 83
imp 3041 83
imp 3036 3042
imp 3043 83
imp 3044 476
imp 3032 3045
all 3046
all 3047
imp 446 1346
all 3049
imp 3050 83
imp 442 3051
imp 3052 83
imp 3053 83
imp 95 3054
imp 3055 83
imp 3056 83
all 3057
imp 3058 83
imp 3059 83
all 3060
imp 3061 83
= 232 468
imp 3063 83
all 3064
imp 3065 83
imp 3066 83
imp 466 3067
imp 3068 83
imp 3069 476
imp 3062 3070
all 3071
all 3072
all 3073
spec 482 139 2830
spec 3074 156 3075
spec 3048 51 3076
spec 3018 5 3077
spec 3003 116 3078
mp 2758 3079 947
mp 3001 3080 947
subst 2373 5 116 3081 2671
subst 2697 5 1113 2989 3082
mp 1114 2696 3083
mp 1112 947 3084
intro 3085
gen 3086
mp 1005 1109 3087
intro 3088
dne 3089
mp 955 947 3090
intro 3091
gen 3092
mp 795 952 3093
intro 3094
dne 3095
intro 3096
intro 3097
intro 3098
intro 3099
intro 3100
intro 3101
intro 3102
gen 3103
gen 3104
gen 3105
gen 3106
gen 3107
gen 3108
gen 3109
gen 3110
gen 3111
gen 3112
intro 3113
intro 3114
intro 3115
intro 3116
intro 947
mp 668 3117 3118
intro 3119
mp 484 3120 3118
intro 3121
mp 427 3122 3118
intro 3123
+ 96 17
* 3125 5
= 3126 1
* 1 18
* 5 3125
= 3129 1
* 1 17
+ 3131 61
* 5 96
* 5 17
+ 3133 3134
= 3135 1
+ 67 61
* 96 5
+ 3138 3134
+ 3138 1
= 3139 3140
spec 63 1 947
spec 62 5 3142
refl 3137
law 3144
subst 3141 61 56 3143 3145
+ 1 3134
= 3135 3147
spec 62 17 3142
refl 3132
law 3150
subst 3148 3131 67 3149 3151
subst 3136 3137 74 3146 3152
* 5 2260
+ 3133 56
= 3154 3155
spec 71 1 947
spec 70 17 3157
spec 3156 5 3158
subst 3130 3132 74 3153 3159
* 3125 1
* 1 3125
= 3161 3162
spec 63 18 947
spec 3163 1 3164
subst 3127 3128 74 3160 3165
gen 3166
gen 3167
gen 3168
mp 78 3124 3169
intro 3170
+ 5 2064
* 17 3172
* 17 2064
+ 66 3174
= 3173 3175
imp 69 3176
all 3177
+ 1 0
* 5 3179
* 5 0
+ 56 3181
= 3180 3182
ind 69
+ 5 0
* 17 3185
= 3186 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 3190 3191
* 17 0
= 1 3193
mul0 5
law 3195
refl 3181
law 3197
subst 3194 3181 0 3196 3198
refl 3189
law 3200
subst 3192 0 3181 3199 3201
= 1 3190
add0 56
law 3204
subst 3203 3189 56 3205 3201
subst 3188 3189 3182 3202 3206
= 3186 67
add0 1
law 3209
refl 3180
law 3211
subst 3208 3179 1 3210 3212
subst 3187 56 3182 3207 3213
mp 3183 3184 3214
+ 17 6
* 96 3216
= 3217 1
* 17 9
* 96 376
= 3220 1
+ 65 17
* 96 18
+ 3223 96
= 3224 1
+ 68 17
* 96 17
+ 3227 3138
+ 3228 96
= 3229 1
+ 67 17
+ 66 3231
+ 3138 96
+ 3227 3233
+ 3227 1
= 3234 3235
* 96 6
= 1 3237
mulS 17 1
law 3239
refl 3174
law 3241
subst 3238 3174 3231 3240 3242
refl 3232
law 3244
subst 3236 3231 3174 3243 3245
+ 3228 1
+ 3227 3140
= 3247 3248
* 99 96
+ 3250 5
+ 3251 1
+ 3250 8
= 3252 3253
all 3254
spec 23 66 947
spec 3255 67 3256
spec 3249 17 3257
subst 3230 3232 3175 3246 3258
+ 1 96
= 3224 3260
refl 3222
law 3262
subst 3261 65 68 947 3263
subst 3225 3226 3175 3259 3264
mulS 17 8
law 3266
subst 3221 3222 3175 3265 3267
= 3217 656
addS 5 1
law 3270
refl 3173
law 3272
subst 3269 3172 9 3271 3273
subst 3218 3219 3175 3268 3274
intro 3275
gen 3276
mp 3178 3215 3277
gen 3278
gen 3279
mp 72 3171 3280
intro 3281
* 5 2064
* 2064 5
= 3283 3284
imp 62 3285
all 3286
* 1 0
= 3288 48
ind 62
= 3181 1
* 0 5
= 1 3292
spec 49 1 947
refl 48
law 3295
subst 3293 48 0 3294 3296
mul0 1
law 3298
subst 3291 0 48 3297 3299
mp 3289 3290 3300
* 17 6
= 3302 1
+ 56 5
+ 66 17
= 3305 1
+ 61 5
* 6 17
= 1 3308
spec 59 1 947
spec 58 5 3310
refl 3284
law 3312
subst 3309 3284 3307 3311 3313
= 3305 42
refl 3304
law 3316
subst 3315 56 61 947 3317
subst 3306 3307 3284 3314 3318
mulS 5 1
law 3320
subst 3303 3304 3284 3319 3321
intro 3322
gen 3323
mp 3287 3301 3324
gen 3325
mp 64 3282 3326
intro 3327
* 6 2064
+ 3283 2064
= 3329 3330
imp 58 3331
all 3332
* 2064 0
+ 3288 0
= 3334 3335
ind 58
* 6 0
= 3338 1
= 0 1
+ 3181 0
= 1 3341
add0 3288
law 3343
refl 3335
law 3345
subst 3342 3335 3288 3344 3346
= 1 3181
refl 3288
law 3349
subst 3348 3288 0 3299 3350
subst 3340 3288 3335 3347 3351
mul0 2064
law 3353
subst 3339 0 3335 3352 3354
mp 3336 3337 3355
* 121 6
= 3357 1
+ 55 6
+ 208 121
= 3360 1
+ 57 6
+ 66 5
+ 3363 121
= 3364 1
+ 57 5
s 3366
+ 3363 17
s 3368
= 3369 1
+ 3304 1
s 3371
+ 3305 5
s 3373
= 3374 1
+ 3304 2064
+ 3305 6
+ 1 6
= 3377 3378
= 1 3302
refl 3283
law 3381
subst 3380 3283 3304 3321 3382
refl 3376
law 3384
subst 3379 3304 3283 3383 3385
= 1 3377
addS 3304 1
law 3388
subst 3387 3376 3372 3389 3385
subst 3375 3376 3330 3386 3390
= 3369 2064
+ 3363 1
+ 3191 5
= 3393 3394
+ 3227 5
+ 3396 1
+ 3235 5
= 3397 3398
all 3399
spec 29 56 947
spec 3400 1 3401
spec 3395 5 3402
refl 3367
law 3404
subst 3392 3366 3371 3403 3405
subst 3370 3372 3330 3391 3406
addS 57 5
law 3408
subst 3365 3367 3330 3407 3409
+ 1 121
= 3360 3411
refl 3359
law 3413
subst 3412 55 57 947 3414
subst 3361 3362 3330 3410 3415
mulS 6 1
law 3417
subst 3358 3359 3330 3416 3418
intro 3419
gen 3420
mp 3333 3356 3421
gen 3422
mp 60 3328 3423
intro 3424
* 51 2064
= 3426 2064
imp 53 3427
all 3428
* 51 0
= 3430 0
ind 53
mul0 51
law 3433
mp 3431 3432 3434
* 51 6
= 3436 1
+ 52 51
+ 80 51
= 3439 1
+ 52 0
s 3441
+ 80 0
s 3443
= 3444 1
s 52
= 81 2064
refl 3446
law 3448
subst 3447 52 1 947 3449
= 3444 2064
add0 52
law 3452
refl 3442
law 3454
subst 3451 3441 52 3453 3455
subst 3445 3446 2064 3450 3456
addS 52 0
law 3458
subst 3440 3442 2064 3457 3459
mulS 51 1
law 3461
subst 3437 3438 2064 3460 3462
intro 3463
gen 3464
mp 3429 3435 3465
mp 54 3425 3466
intro 3467
* 0 2064
= 3469 0
imp 49 3470
all 3471
* 0 0
= 3473 0
ind 49
mul0 0
law 3476
mp 3474 3475 3477
* 0 6
= 3479 1
+ 48 0
+ 3292 0
= 3482 1
add0 48
law 3484
subst 3483 48 0 947 3485
mulS 0 1
law 3487
subst 3480 3481 0 3486 3488
intro 3489
gen 3490
mp 3472 3478 3491
mp 50 3468 3492
intro 3493
= 2260 25
= 96 17
imp 3495 3496
+ 99 1
= 3498 8
= 99 5
imp 3499 3500
all 3501
spec 40 17 947
spec 3502 5 3503
spec 3497 1 3504
+ 96 5
= 3506 1
+ 5 96
= 3508 1
spec 15 1 947
spec 14 5 3510
subst 3509 13 8 3511 947
= 2260 3260
spec 15 17 947
spec 3513 1 3514
subst 3507 42 8 3512 3515
mp 36 3505 3516
intro 3517
gen 3518
gen 3519
gen 3520
mp 47 3494 3521
intro 3522
+ 17 2064
= 3524 3172
imp 3525 37
imp 38 3526
all 3527
= 3185 3179
imp 3529 476
ind 38
+ 17 0
= 3532 1
subst 3533 3179 1 3210 947
= 1 3532
add0 5
law 3536
refl 3185
law 3538
subst 3535 3185 5 3537 3539
subst 1539 3185 1 3534 3540
intro 3541
mp 3530 3531 3542
s 25
= 3544 9
inj 25 8
law 3546
s 3506
= 3548 1
+ 96 6
= 3550 1
subst 3551 3172 9 3271 947
= 1 3550
addS 17 1
law 3554
refl 3524
law 3556
subst 3553 3524 3544 3555 3557
subst 3549 3524 9 3552 3558
mp 3545 3547 3559
mp 36 947 3560
intro 3561
intro 3562
gen 3563
mp 3528 3543 3564
gen 3565
gen 3566
mp 41 3523 3567
intro 3568
+ 96 18
= 3570 1
+ 3125 5
= 3572 1
+ 5 17
+ 3574 1
+ 17 96
+ 3576 1
+ 17 2260
= 3577 3578
+ 3506 1
+ 96 8
= 3580 3581
all 3582
spec 23 5 947
spec 3583 17 3584
spec 3579 1 3585
= 3572 13
spec 3513 5 3514
refl 19
law 3589
subst 3587 18 3574 3588 3590
subst 3573 3575 31 3586 3591
= 1 3572
+ 3125 1
+ 96 25
= 3594 3595
+ 99 5
+ 3597 1
+ 99 8
= 3598 3599
all 3600
spec 23 17 947
spec 3601 5 3602
spec 3596 1 3603
subst 3593 19 20 3604 3590
subst 3571 19 31 3592 3605
gen 3606
gen 3607
gen 3608
mp 35 3569 3609
intro 3610
+ 17 13
+ 3506 17
= 1 3613
spec 3601 1 3602
spec 3582 5 3615
refl 26
law 3617
subst 3614 26 3612 3616 3618
= 3570 2260
= 25 42
spec 15 5 947
spec 3621 1 3622
refl 20
law 3624
subst 3620 8 13 3623 3625
subst 3571 3612 26 3619 3626
subst 3573 20 26 3627 3604
gen 3628
gen 3629
gen 3630
mp 30 3611 3631
intro 3632
+ 18 2064
+ 17 3172
= 3634 3635
imp 21 3636
all 3637
+ 8 0
+ 5 3179
= 3639 3640
ind 21
+ 18 0
= 3643 1
= 18 25
= 1 3185
refl 3179
law 3647
subst 3646 3179 1 3210 3648
refl 8
law 3650
subst 3645 1 3179 3649 3651
add0 8
law 3653
subst 3644 8 3640 3652 3654
mp 3641 3642 3655
+ 3125 6
= 3657 1
s 19
s 3572
= 3660 1
s 20
s 3570
= 3663 1
+ 17 9
+ 96 376
= 3666 2260
= 1 3216
refl 3172
law 3669
subst 3668 3172 9 3271 3670
refl 3665
law 3672
subst 3667 9 3172 3671 3673
= 1 3666
addS 17 8
law 3676
subst 3675 3665 3662 3677 3673
subst 3664 3665 3635 3674 3678
= 3660 2064
refl 3659
law 3681
subst 3680 19 20 947 3682
subst 3661 3662 3635 3679 3683
addS 18 1
law 3685
subst 3658 3659 3635 3684 3686
intro 3687
gen 3688
mp 3638 3656 3689
gen 3690
gen 3691
mp 24 3633 3692
intro 3693
+ 2064 5
= 3172 3695
imp 14 3696
all 3697
= 3179 2
ind 14
= 3185 1
+ 0 5
= 1 3702
spec 3 1 947
refl 2
law 3705
subst 3703 2 1 3704 3706
subst 3701 1 2 3707 3210
mp 3699 3700 3708
= 3216 1
= 376 1
s 13
+ 6 17
= 1 3713
spec 11 1 947
spec 10 5 3715
refl 3695
law 3717
subst 3714 3695 3712 3716 3718
= 376 2064
refl 9
law 3721
subst 3720 8 13 947 3722
subst 3711 3712 3695 3719 3723
subst 3710 9 3695 3724 3271
intro 3725
gen 3726
mp 3698 3709 3727
gen 3728
mp 16 3694 3729
intro 3730
+ 6 2064
s 3172
= 3732 3733
imp 10 3734
all 3735
+ 2064 0
s 3179
= 3737 3738
ind 10
+ 6 0
= 3741 1
= 6 2064
refl 2064
law 3744
subst 3743 1 3179 3649 3745
add0 2064
law 3747
subst 3742 2064 3738 3746 3748
mp 3739 3740 3749
+ 121 6
= 3751 1
s 7
+ 121 5
s 3754
= 3755 1
s 9
s 376
= 3758 2064
refl 3757
law 3760
subst 3759 9 3172 3671 3761
= 3755 2064
refl 3753
law 3764
subst 3763 7 9 947 3765
subst 3756 3757 3733 3762 3766
addS 6 1
law 3768
subst 3752 3753 3733 3767 3769
intro 3770
gen 3771
mp 3736 3750 3772
gen 3773
mp 12 3731 3774
intro 3775
+ 0 2064
= 3777 2064
imp 3 3778
all 3779
+ 0 0
= 3781 0
ind 3
add0 0
law 3784
mp 3782 3783 3785
+ 0 6
= 3787 1
s 2
s 3702
= 3790 2064
refl 3789
law 3792
subst 3791 2 1 947 3793
addS 0 1
law 3795
subst 3788 3789 2064 3794 3796
intro 3797
gen 3798
mp 3780 3786 3799
mp 4 3776 3800"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + n3)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ 0)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n4)) → False)) → False) → False)) → False) → (n3 = n4)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n3)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ n2) + n13) = n8) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = n2) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n2) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n5)) → False)) → False) → False)) → False) → (n3 = (n4 + (n2 * n5)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((n10 + n13) = n4) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n11)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n10) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n1))) → False)) → False) → (((∀ n20 : Nat, ((n0 = ((n20 * (Nat.succ ((Nat.succ n15) * n1))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ n10) + n20) = n15) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n15 + n20) = n10) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n15 + n20) = n10) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n10) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n15) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n18 * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n12)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n10) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n3))) → False)) → False) → (((∀ n20 : Nat, ((n2 = ((n20 * (Nat.succ ((Nat.succ n15) * n3))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ n10) + n20) = n15) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n15 + n20) = n10) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n15 + n20) = n10) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n10) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n15) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n18 * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n11 = (n12 + (n10 * n5))))))))) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n9)) → False)) → False) → False)) → False) → (((Nat.succ (Nat.succ 0)) * n8) = (((Nat.succ (Nat.succ 0)) * n9) + n5)))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9)))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + n3)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ 0))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n4)))) → (n3 = n4)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n7))) + n3)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ (Nat.succ 0)))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ ((((∃ n13 : Nat, (((Nat.succ n2) + n13) = n8)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = n2) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n2)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n5)))) → (n3 = (n4 + (n2 * n5)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, ((n10 + n13) = n4)) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n11)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n10)) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n1)))) ∧ (∃ n20 : Nat, (n0 = ((n20 * (Nat.succ ((Nat.succ n15) * n1))) + n18)))) ∧ ((((∃ n20 : Nat, (((Nat.succ n10) + n20) = n15)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n15 + n20) = n10)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n15 + n20) = n10) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n10)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n15)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ (n17 = (n18 * n19)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n12)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n10)) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n3)))) ∧ (∃ n20 : Nat, (n2 = ((n20 * (Nat.succ ((Nat.succ n15) * n3))) + n18)))) ∧ ((((∃ n20 : Nat, (((Nat.succ n10) + n20) = n15)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n15 + n20) = n10)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n15 + n20) = n10) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n10)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n15)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ (n17 = (n18 * n19)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) → (n11 = (n12 + (n10 * n5))))))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + n6)))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + n7)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n9)))) → (((Nat.succ (Nat.succ 0)) * n8) = (((Nat.succ (Nat.succ 0)) * n9) + n5)))))))))))))))))))))) :=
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
