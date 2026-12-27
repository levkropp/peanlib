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
s 26
* 357 4
s 358
= 24 359
imp 360 8
all 361
imp 362 8
* 2 359
+ 364 22
= 12 365
imp 366 8
all 367
imp 368 8
imp 369 8
imp 363 370
imp 371 8
= 43 66
imp 373 8
all 374
imp 375 8
imp 376 335
all 377
imp 378 8
imp 372 379
imp 380 8
imp 381 8
imp 21 382
imp 383 8
imp 384 8
all 385
imp 386 8
imp 387 8
all 388
imp 389 8
= 196 235
imp 391 8
all 392
imp 393 8
+ 240 25
= 12 395
imp 396 8
all 397
imp 398 8
imp 399 8
imp 394 400
imp 401 8
v n7
= 43 403
imp 404 8
all 405
imp 406 8
* 66 100
s 408
= 50 409
imp 410 8
all 411
imp 412 8
v n14
* 2 409
+ 415 12
= 414 416
imp 417 8
all 418
imp 419 8
imp 420 8
imp 413 421
imp 422 8
s 74
+ 424 2
= 425 44
imp 426 8
all 427
imp 428 8
imp 429 91
= 93 74
imp 431 8
all 432
imp 433 8
v n15
= 99 435
v n20
= 50 437
imp 438 8
all 439
imp 440 8
imp 441 155
all 442
all 443
s 116
* 445 4
s 446
= 159 447
imp 448 8
all 449
imp 450 8
* 2 447
+ 452 44
= 12 453
imp 454 8
all 455
imp 456 8
imp 457 8
imp 451 458
imp 459 8
imp 460 8
imp 444 461
imp 462 8
imp 463 8
imp 115 464
imp 465 8
imp 466 8
all 467
imp 468 8
imp 469 8
all 470
imp 471 8
imp 472 270
imp 473 8
imp 474 8
imp 436 475
imp 476 8
imp 477 8
all 478
imp 479 8
imp 480 8
all 481
imp 482 8
imp 483 8
all 484
imp 485 8
imp 486 8
all 487
imp 488 8
imp 434 489
imp 490 8
imp 430 491
imp 492 8
imp 493 293
imp 494 8
imp 495 8
imp 423 496
imp 497 8
imp 498 8
all 499
imp 500 8
imp 501 8
all 502
imp 503 8
imp 504 324
imp 505 8
imp 506 8
imp 65 507
imp 508 8
imp 509 8
all 510
imp 511 8
imp 512 8
all 513
imp 514 8
imp 407 515
all 516
imp 517 8
imp 402 518
imp 519 8
imp 520 8
imp 21 521
imp 522 8
imp 523 8
all 524
imp 525 8
imp 526 8
all 527
imp 528 8
* 233 98
s 530
= 50 531
imp 532 8
all 533
imp 534 8
v n9
* 2 531
+ 537 12
= 536 538
imp 539 8
all 540
imp 541 8
imp 542 8
imp 535 543
imp 544 8
s 403
+ 546 2
= 547 232
imp 548 8
all 549
imp 550 8
imp 551 91
+ 232 2
= 553 403
imp 554 8
all 555
imp 556 8
+ 536 22
= 558 84
= 50 435
imp 560 8
all 561
imp 562 8
imp 563 155
all 564
all 565
s 100
* 567 4
s 568
= 159 569
imp 570 8
all 571
imp 572 8
* 2 569
+ 574 44
= 12 575
imp 576 8
all 577
imp 578 8
imp 579 8
imp 573 580
imp 581 8
imp 582 8
imp 566 583
imp 584 8
imp 585 8
imp 115 586
imp 587 8
imp 588 8
all 589
imp 590 8
imp 591 8
all 592
imp 593 8
= 50 414
imp 595 8
all 596
imp 597 8
imp 598 155
all 599
all 600
* 424 4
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
imp 616 8
imp 601 617
imp 618 8
imp 619 8
imp 115 620
imp 621 8
imp 622 8
all 623
imp 624 8
imp 625 8
all 626
imp 627 8
imp 628 267
imp 629 8
imp 630 8
imp 594 631
imp 632 8
imp 633 8
imp 559 634
imp 635 8
imp 636 8
all 637
imp 638 8
imp 639 8
all 640
imp 641 8
imp 642 8
all 643
imp 644 8
imp 645 8
all 646
imp 647 8
imp 557 648
imp 649 8
imp 552 650
imp 651 8
imp 652 293
imp 653 8
imp 654 8
imp 545 655
imp 656 8
imp 657 8
all 658
imp 659 8
imp 660 8
all 661
imp 662 8
+ 4 2
= 12 664
imp 665 8
imp 663 666
imp 667 8
imp 668 8
imp 529 669
imp 670 8
imp 671 8
all 672
imp 673 8
imp 674 8
all 675
imp 676 8
imp 390 677
all 678
all 679
all 680
all 681
all 682
= 3 25
imp 684 8
all 685
imp 686 8
= 103 25
imp 688 8
all 689
imp 690 8
= 664 25
imp 692 8
all 693
imp 694 8
+ 22 2
= 696 403
imp 697 8
all 698
imp 699 8
* 66 4
s 701
= 196 702
imp 703 8
all 704
imp 705 8
* 2 702
+ 707 25
= 12 708
imp 709 8
all 710
imp 711 8
imp 712 8
imp 706 713
imp 714 8
= 43 232
imp 716 8
all 717
imp 718 8
v n21
* 66 720
s 721
= 50 722
imp 723 8
all 724
imp 725 8
v n22
* 2 722
+ 728 12
= 727 729
imp 730 8
all 731
imp 732 8
imp 733 8
imp 726 734
imp 735 8
imp 736 296
imp 737 8
imp 738 8
all 739
imp 740 8
imp 741 8
all 742
imp 743 8
imp 744 324
imp 745 8
imp 746 8
imp 65 747
imp 748 8
imp 749 8
all 750
imp 751 8
imp 752 8
all 753
imp 754 8
imp 719 755
all 756
imp 757 8
imp 715 758
imp 759 8
imp 760 8
imp 21 761
imp 762 8
imp 763 8
all 764
imp 765 8
imp 766 8
all 767
imp 768 8
= 24 702
imp 770 8
all 771
imp 772 8
+ 707 22
= 12 774
imp 775 8
all 776
imp 777 8
imp 778 8
imp 773 779
imp 780 8
v n19
* 66 782
s 783
= 50 784
imp 785 8
all 786
imp 787 8
* 2 784
+ 789 12
= 437 790
imp 791 8
all 792
imp 793 8
imp 794 8
imp 788 795
imp 796 8
imp 797 296
imp 798 8
imp 799 8
all 800
imp 801 8
imp 802 8
all 803
imp 804 8
imp 805 324
imp 806 8
imp 807 8
imp 65 808
imp 809 8
imp 810 8
all 811
imp 812 8
imp 813 8
all 814
imp 815 8
imp 719 816
all 817
imp 818 8
imp 781 819
imp 820 8
imp 821 8
imp 21 822
imp 823 8
imp 824 8
all 825
imp 826 8
imp 827 8
all 828
imp 829 8
* 12 44
+ 2 831
= 4 832
imp 830 833
imp 769 834
imp 700 835
all 836
all 837
all 838
= 50 232
imp 840 8
all 841
imp 842 8
* 49 536
s 844
= 43 845
imp 846 8
all 847
imp 848 8
* 2 845
+ 850 4
= 84 851
imp 852 8
all 853
imp 854 8
imp 855 8
imp 849 856
imp 857 8
* 26 435
s 859
= 50 860
imp 861 8
all 862
imp 863 8
* 2 860
+ 865 12
= 160 866
imp 867 8
all 868
imp 869 8
imp 870 8
imp 864 871
imp 872 8
* 26 100
s 874
= 43 875
imp 876 8
all 877
imp 878 8
* 2 875
+ 880 4
= 414 881
imp 882 8
all 883
imp 884 8
imp 885 8
imp 879 886
imp 887 8
+ 2 2
= 25 889
imp 890 8
all 891
imp 892 8
= 12 4
imp 893 894
imp 893 8
= 12 2
imp 896 897
imp 898 8
imp 895 899
imp 900 8
imp 901 8
imp 888 902
imp 903 8
imp 904 8
imp 873 905
imp 906 8
imp 907 8
all 908
imp 909 8
imp 910 8
all 911
imp 912 8
imp 858 913
imp 843 914
all 915
all 916
* 49 403
s 918
= 43 919
imp 920 8
all 921
imp 922 8
* 2 919
+ 924 4
= 98 925
imp 926 8
all 927
imp 928 8
imp 929 8
imp 923 930
imp 931 8
= 50 875
imp 933 8
all 934
imp 935 8
+ 880 12
= 414 937
imp 938 8
all 939
imp 940 8
imp 941 8
imp 936 942
imp 943 8
= 43 860
imp 945 8
all 946
imp 947 8
+ 865 4
= 160 949
imp 950 8
all 951
imp 952 8
imp 953 8
imp 948 954
imp 955 8
imp 956 902
imp 957 8
imp 958 8
imp 944 959
imp 960 8
imp 961 8
all 962
imp 963 8
imp 964 8
all 965
imp 966 8
imp 932 967
imp 843 968
all 969
all 970
= 24 25
imp 972 8
all 973
imp 974 8
= 103 22
imp 976 8
all 977
imp 978 8
= 22 889
imp 980 8
all 981
imp 982 8
imp 983 8
* 23 414
s 985
= 50 986
imp 987 8
all 988
imp 989 8
* 2 986
+ 991 12
= 435 992
imp 993 8
all 994
imp 995 8
imp 996 8
imp 990 997
imp 998 8
* 23 74
s 1000
= 43 1001
imp 1002 8
all 1003
imp 1004 8
* 2 1001
+ 1006 4
= 100 1007
imp 1008 8
all 1009
imp 1010 8
imp 1011 8
imp 1005 1012
imp 1013 8
= 4 2
imp 1014 1015
imp 999 1016
imp 984 1017
imp 979 1018
imp 975 1019
all 1020
all 1021
all 1022
+ 102 4
+ 1024 2
= 1025 12
imp 1026 8
all 1027
imp 1028 8
+ 233 2
+ 102 403
s 1031
* 1032 4
s 1033
= 1030 1034
imp 1035 8
all 1036
imp 1037 8
* 2 1034
+ 1039 232
= 12 1040
imp 1041 8
all 1042
imp 1043 8
imp 1044 8
imp 1038 1045
imp 1046 8
+ 102 98
= 43 1048
imp 1049 8
all 1050
imp 1051 8
v n23
* 66 1053
s 1054
= 50 1055
imp 1056 8
all 1057
imp 1058 8
v n24
* 2 1055
+ 1061 12
= 1060 1062
imp 1063 8
all 1064
imp 1065 8
imp 1066 8
imp 1059 1067
imp 1068 8
s 414
+ 1070 2
= 1071 44
imp 1072 8
all 1073
imp 1074 8
imp 1075 91
= 93 414
imp 1077 8
all 1078
imp 1079 8
v n17
= 99 1081
= 50 727
imp 1083 8
all 1084
imp 1085 8
imp 1086 155
all 1087
all 1088
s 437
* 1090 4
s 1091
= 159 1092
imp 1093 8
all 1094
imp 1095 8
* 2 1092
+ 1097 44
= 12 1098
imp 1099 8
all 1100
imp 1101 8
imp 1102 8
imp 1096 1103
imp 1104 8
imp 1105 8
imp 1089 1106
imp 1107 8
imp 1108 8
imp 115 1109
imp 1110 8
imp 1111 8
all 1112
imp 1113 8
imp 1114 8
all 1115
imp 1116 8
imp 1117 270
imp 1118 8
imp 1119 8
imp 1082 1120
imp 1121 8
imp 1122 8
all 1123
imp 1124 8
imp 1125 8
all 1126
imp 1127 8
imp 1128 8
all 1129
imp 1130 8
imp 1131 8
all 1132
imp 1133 8
imp 1080 1134
imp 1135 8
imp 1076 1136
imp 1137 8
imp 1138 293
imp 1139 8
imp 1140 8
imp 1069 1141
imp 1142 8
imp 1143 8
all 1144
imp 1145 8
imp 1146 8
all 1147
imp 1148 8
imp 1149 324
imp 1150 8
imp 1151 8
imp 65 1152
imp 1153 8
imp 1154 8
all 1155
imp 1156 8
imp 1157 8
all 1158
imp 1159 8
imp 1052 1160
all 1161
imp 1162 8
imp 1047 1163
imp 1164 8
imp 1165 8
imp 21 1166
imp 1167 8
imp 1168 8
all 1169
imp 1170 8
imp 1171 8
all 1172
imp 1173 8
= 159 1034
imp 1175 8
all 1176
imp 1177 8
+ 1039 44
= 12 1179
imp 1180 8
all 1181
imp 1182 8
imp 1183 8
imp 1178 1184
imp 1185 8
imp 736 1141
imp 1187 8
imp 1188 8
all 1189
imp 1190 8
imp 1191 8
all 1192
imp 1193 8
imp 1194 324
imp 1195 8
imp 1196 8
imp 65 1197
imp 1198 8
imp 1199 8
all 1200
imp 1201 8
imp 1202 8
all 1203
imp 1204 8
imp 1052 1205
all 1206
imp 1207 8
imp 1186 1208
imp 1209 8
imp 1210 8
imp 21 1211
imp 1212 8
imp 1213 8
all 1214
imp 1215 8
imp 1216 8
all 1217
imp 1218 8
= 196 1034
imp 1220 8
all 1221
imp 1222 8
+ 1039 25
= 12 1224
imp 1225 8
all 1226
imp 1227 8
imp 1228 8
imp 1223 1229
imp 1230 8
imp 797 1141
imp 1232 8
imp 1233 8
all 1234
imp 1235 8
imp 1236 8
all 1237
imp 1238 8
imp 1239 324
imp 1240 8
imp 1241 8
imp 65 1242
imp 1243 8
imp 1244 8
all 1245
imp 1246 8
imp 1247 8
all 1248
imp 1249 8
imp 1052 1250
all 1251
imp 1252 8
imp 1231 1253
imp 1254 8
imp 1255 8
imp 21 1256
imp 1257 8
imp 1258 8
all 1259
imp 1260 8
imp 1261 8
all 1262
imp 1263 8
= 24 1034
imp 1265 8
all 1266
imp 1267 8
+ 1039 22
= 12 1269
imp 1270 8
all 1271
imp 1272 8
imp 1273 8
imp 1268 1274
imp 1275 8
* 66 1081
s 1277
= 50 1278
imp 1279 8
all 1280
imp 1281 8
* 2 1278
+ 1283 12
= 116 1284
imp 1285 8
all 1286
imp 1287 8
imp 1288 8
imp 1282 1289
imp 1290 8
imp 1291 1141
imp 1292 8
imp 1293 8
all 1294
imp 1295 8
imp 1296 8
all 1297
imp 1298 8
imp 1299 324
imp 1300 8
imp 1301 8
imp 65 1302
imp 1303 8
imp 1304 8
all 1305
imp 1306 8
imp 1307 8
all 1308
imp 1309 8
imp 1052 1310
all 1311
imp 1312 8
imp 1276 1313
imp 1314 8
imp 1315 8
imp 21 1316
imp 1317 8
imp 1318 8
all 1319
imp 1320 8
imp 1321 8
all 1322
imp 1323 8
* 232 403
+ 305 1325
= 696 1326
imp 1324 1327
imp 1264 1328
imp 1219 1329
imp 1174 1330
all 1331
all 1332
all 1333
all 1334
imp 1029 1335
all 1336
imp 1023 1337
imp 971 1338
imp 917 1339
imp 839 1340
imp 695 1341
imp 691 1342
imp 687 1343
all 1344
all 1345
all 1346
all 1347
all 1348
all 1349
all 1350
all 1351
all 1352
all 1353
all 1354
all 1355
= 547 536
imp 1357 8
all 1358
imp 1359 8
= 50 67
imp 1361 8
all 1362
imp 1363 8
* 49 414
s 1365
= 43 1366
imp 1367 8
all 1368
imp 1369 8
* 2 1366
+ 1371 4
= 435 1372
imp 1373 8
all 1374
imp 1375 8
imp 1376 8
imp 1370 1377
imp 1378 8
* 26 437
s 1380
= 50 1381
imp 1382 8
all 1383
imp 1384 8
* 2 1381
+ 1386 12
= 720 1387
imp 1388 8
all 1389
imp 1390 8
imp 1391 8
imp 1385 1392
imp 1393 8
* 26 116
s 1395
= 43 1396
imp 1397 8
all 1398
imp 1399 8
* 2 1396
+ 1401 4
= 782 1402
imp 1403 8
all 1404
imp 1405 8
imp 1406 8
imp 1400 1407
imp 1408 8
imp 1409 902
imp 1410 8
imp 1411 8
imp 1394 1412
imp 1413 8
imp 1414 8
all 1415
imp 1416 8
imp 1417 8
all 1418
imp 1419 8
imp 1379 1420
imp 1364 1421
all 1422
all 1423
* 49 74
s 1425
= 43 1426
imp 1427 8
all 1428
imp 1429 8
* 2 1426
+ 1431 4
= 100 1432
imp 1433 8
all 1434
imp 1435 8
imp 1436 8
imp 1430 1437
imp 1438 8
= 50 1396
imp 1440 8
all 1441
imp 1442 8
+ 1401 12
= 782 1444
imp 1445 8
all 1446
imp 1447 8
imp 1448 8
imp 1443 1449
imp 1450 8
= 43 1381
imp 1452 8
all 1453
imp 1454 8
+ 1386 4
= 720 1456
imp 1457 8
all 1458
imp 1459 8
imp 1460 8
imp 1455 1461
imp 1462 8
imp 1463 902
imp 1464 8
imp 1465 8
imp 1451 1466
imp 1467 8
imp 1468 8
all 1469
imp 1470 8
imp 1471 8
all 1472
imp 1473 8
imp 1439 1474
imp 1364 1475
all 1476
all 1477
s 536
* 1479 116
s 1480
= 50 1481
imp 1482 8
all 1483
imp 1484 8
* 2 1481
+ 1486 12
= 782 1487
imp 1488 8
all 1489
imp 1490 8
imp 1491 8
imp 1485 1492
imp 1493 8
= 86 536
imp 1495 8
all 1496
imp 1497 8
imp 1498 91
+ 536 2
= 1500 84
imp 1501 8
all 1502
imp 1503 8
+ 74 22
= 1505 100
= 50 1081
imp 1507 8
all 1508
imp 1509 8
imp 1510 155
all 1511
all 1512
s 435
* 1514 4
s 1515
= 196 1516
imp 1517 8
all 1518
imp 1519 8
* 2 1516
+ 1521 25
= 12 1522
imp 1523 8
all 1524
imp 1525 8
imp 1526 8
imp 1520 1527
imp 1528 8
imp 1529 8
imp 1513 1530
imp 1531 8
imp 1532 8
imp 115 1533
imp 1534 8
imp 1535 8
all 1536
imp 1537 8
imp 1538 8
all 1539
imp 1540 8
imp 1541 267
imp 1542 8
imp 1543 8
imp 188 1544
imp 1545 8
imp 1546 8
imp 1506 1547
imp 1548 8
imp 1549 8
all 1550
imp 1551 8
imp 1552 8
all 1553
imp 1554 8
imp 1555 8
all 1556
imp 1557 8
imp 1558 8
all 1559
imp 1560 8
imp 1504 1561
imp 1562 8
imp 1499 1563
imp 1564 8
= 403 261
imp 1566 8
imp 1565 1567
imp 1568 8
imp 1569 8
imp 1494 1570
imp 1571 8
imp 1572 8
all 1573
imp 1574 8
imp 1575 8
all 1576
imp 1577 8
* 1479 160
s 1579
= 50 1580
imp 1581 8
all 1582
imp 1583 8
* 2 1580
+ 1585 12
= 1081 1586
imp 1587 8
all 1588
imp 1589 8
imp 1590 8
imp 1584 1591
imp 1592 8
= 232 261
imp 1594 8
imp 1565 1595
imp 1596 8
imp 1597 8
imp 1593 1598
imp 1599 8
imp 1600 8
all 1601
imp 1602 8
imp 1603 8
all 1604
imp 1605 8
* 1479 414
s 1607
= 50 1608
imp 1609 8
all 1610
imp 1611 8
* 2 1608
+ 1613 12
= 435 1614
imp 1615 8
all 1616
imp 1617 8
imp 1618 8
imp 1612 1619
imp 1620 8
= 44 261
imp 1622 8
imp 1565 1623
imp 1624 8
imp 1625 8
imp 1621 1626
imp 1627 8
imp 1628 8
all 1629
imp 1630 8
imp 1631 8
all 1632
imp 1633 8
* 1479 74
s 1635
= 50 1636
imp 1637 8
all 1638
imp 1639 8
* 2 1636
+ 1641 12
= 100 1642
imp 1643 8
all 1644
imp 1645 8
imp 1646 8
imp 1640 1647
imp 1648 8
= 25 261
imp 1650 8
imp 1565 1651
imp 1652 8
imp 1653 8
imp 1649 1654
imp 1655 8
imp 1656 8
all 1657
imp 1658 8
imp 1659 8
all 1660
imp 1661 8
+ 403 2
= 1663 98
imp 1664 8
all 1665
imp 1666 8
= 403 889
imp 1668 8
all 1669
imp 1670 8
imp 1671 8
* 546 160
s 1673
= 50 1674
imp 1675 8
all 1676
imp 1677 8
* 2 1674
+ 1679 12
= 1081 1680
imp 1681 8
all 1682
imp 1683 8
imp 1684 8
imp 1678 1685
imp 1686 8
* 546 414
s 1688
= 43 1689
imp 1690 8
all 1691
imp 1692 8
* 2 1689
+ 1694 4
= 435 1695
imp 1696 8
all 1697
imp 1698 8
imp 1699 8
imp 1693 1700
imp 1701 8
+ 44 12
+ 25 22
+ 1704 0
= 1703 1705
imp 1706 1015
imp 1702 1707
imp 1687 1708
imp 1672 1709
imp 1667 1710
imp 1662 1711
imp 1634 1712
imp 1606 1713
imp 1578 1714
imp 1478 1715
imp 1424 1716
imp 1360 1717
all 1718
all 1719
all 1720
all 1721
all 1722
all 1723
all 1724
all 1725
all 1726
all 1727
all 1728
all 1729
all 1730
all 1731
all 1732
all 1733
all 1734
= 696 98
imp 1736 8
all 1737
imp 1738 8
* 66 727
s 1740
= 50 1741
imp 1742 8
all 1743
imp 1744 8
* 2 1741
+ 1746 12
= 1053 1747
imp 1748 8
all 1749
imp 1750 8
imp 1751 8
imp 1745 1752
imp 1753 8
imp 1754 296
imp 1755 8
imp 1756 8
all 1757
imp 1758 8
imp 1759 8
all 1760
imp 1761 8
imp 1762 324
imp 1763 8
imp 1764 8
imp 65 1765
imp 1766 8
imp 1767 8
all 1768
imp 1769 8
imp 1770 8
all 1771
imp 1772 8
imp 719 1773
all 1774
imp 1775 8
imp 715 1776
imp 1777 8
imp 1778 8
imp 21 1779
imp 1780 8
imp 1781 8
all 1782
imp 1783 8
imp 1784 8
all 1785
imp 1786 8
* 66 437
s 1788
= 50 1789
imp 1790 8
all 1791
imp 1792 8
* 2 1789
+ 1794 12
= 720 1795
imp 1796 8
all 1797
imp 1798 8
imp 1799 8
imp 1793 1800
imp 1801 8
imp 1802 296
imp 1803 8
imp 1804 8
all 1805
imp 1806 8
imp 1807 8
all 1808
imp 1809 8
imp 1810 324
imp 1811 8
imp 1812 8
imp 65 1813
imp 1814 8
imp 1815 8
all 1816
imp 1817 8
imp 1818 8
all 1819
imp 1820 8
imp 719 1821
all 1822
imp 1823 8
imp 781 1824
imp 1825 8
imp 1826 8
imp 21 1827
imp 1828 8
imp 1829 8
all 1830
imp 1831 8
imp 1832 8
all 1833
imp 1834 8
* 12 232
+ 2 1836
= 4 1837
imp 1835 1838
imp 1787 1839
imp 1739 1840
all 1841
all 1842
all 1843
* 66 116
s 1845
= 50 1846
imp 1847 8
all 1848
imp 1849 8
* 2 1846
+ 1851 12
= 782 1852
imp 1853 8
all 1854
imp 1855 8
imp 1856 8
imp 1850 1857
imp 1858 8
imp 1859 296
imp 1860 8
imp 1861 8
all 1862
imp 1863 8
imp 1864 8
all 1865
imp 1866 8
imp 1867 324
imp 1868 8
imp 1869 8
imp 65 1870
imp 1871 8
imp 1872 8
all 1873
imp 1874 8
imp 1875 8
all 1876
imp 1877 8
imp 719 1878
all 1879
imp 1880 8
imp 715 1881
imp 1882 8
imp 1883 8
imp 21 1884
imp 1885 8
imp 1886 8
all 1887
imp 1888 8
imp 1889 8
all 1890
imp 1891 8
* 66 160
s 1893
= 50 1894
imp 1895 8
all 1896
imp 1897 8
* 2 1894
+ 1899 12
= 1081 1900
imp 1901 8
all 1902
imp 1903 8
imp 1904 8
imp 1898 1905
imp 1906 8
imp 1907 296
imp 1908 8
imp 1909 8
all 1910
imp 1911 8
imp 1912 8
all 1913
imp 1914 8
imp 1915 324
imp 1916 8
imp 1917 8
imp 65 1918
imp 1919 8
imp 1920 8
all 1921
imp 1922 8
imp 1923 8
all 1924
imp 1925 8
imp 719 1926
all 1927
imp 1928 8
imp 781 1929
imp 1930 8
imp 1931 8
imp 21 1932
imp 1933 8
imp 1934 8
all 1935
imp 1936 8
imp 1937 8
all 1938
imp 1939 8
= 12 1
+ 2 232
= 4 1942
imp 1941 1943
imp 1941 8
imp 1945 1015
imp 1946 8
imp 1944 1947
imp 1948 8
imp 1940 1949
imp 1892 1950
imp 1739 1951
all 1952
all 1953
all 1954
= 50 403
imp 1956 8
all 1957
imp 1958 8
* 49 84
s 1960
= 43 1961
imp 1962 8
all 1963
imp 1964 8
* 2 1961
+ 1966 4
= 67 1967
imp 1968 8
all 1969
imp 1970 8
imp 1971 8
imp 1965 1972
imp 1973 8
* 26 160
s 1975
= 50 1976
imp 1977 8
all 1978
imp 1979 8
* 2 1976
+ 1981 12
= 1081 1982
imp 1983 8
all 1984
imp 1985 8
imp 1986 8
imp 1980 1987
imp 1988 8
* 26 414
s 1990
= 43 1991
imp 1992 8
all 1993
imp 1994 8
* 2 1991
+ 1996 4
= 435 1997
imp 1998 8
all 1999
imp 2000 8
imp 2001 8
imp 1995 2002
imp 2003 8
imp 2004 902
imp 2005 8
imp 2006 8
imp 1989 2007
imp 2008 8
imp 2009 8
all 2010
imp 2011 8
imp 2012 8
all 2013
imp 2014 8
imp 1974 2015
imp 1959 2016
all 2017
all 2018
* 49 98
s 2020
= 43 2021
imp 2022 8
all 2023
imp 2024 8
* 2 2021
+ 2026 4
= 536 2027
imp 2028 8
all 2029
imp 2030 8
imp 2031 8
imp 2025 2032
imp 2033 8
= 50 1991
imp 2035 8
all 2036
imp 2037 8
+ 1996 12
= 435 2039
imp 2040 8
all 2041
imp 2042 8
imp 2043 8
imp 2038 2044
imp 2045 8
= 43 1976
imp 2047 8
all 2048
imp 2049 8
+ 1981 4
= 1081 2051
imp 2052 8
all 2053
imp 2054 8
imp 2055 8
imp 2050 2056
imp 2057 8
imp 2058 902
imp 2059 8
imp 2060 8
imp 2046 2061
imp 2062 8
imp 2063 8
all 2064
imp 2065 8
imp 2066 8
all 2067
imp 2068 8
imp 2034 2069
imp 1959 2070
all 2071
all 2072
= 24 44
imp 2074 8
all 2075
imp 2076 8
= 696 44
imp 2078 8
all 2079
imp 2080 8
= 3 44
imp 2082 8
all 2083
imp 2084 8
= 103 44
imp 2086 8
all 2087
imp 2088 8
= 24 232
imp 2090 8
all 2091
imp 2092 8
* 23 435
s 2094
= 50 2095
imp 2096 8
all 2097
imp 2098 8
* 2 2095
+ 2100 12
= 160 2101
imp 2102 8
all 2103
imp 2104 8
imp 2105 8
imp 2099 2106
imp 2107 8
* 23 100
s 2109
= 43 2110
imp 2111 8
all 2112
imp 2113 8
* 2 2110
+ 2115 4
= 414 2116
imp 2117 8
all 2118
imp 2119 8
imp 2120 8
imp 2114 2121
imp 2122 8
imp 2123 1015
imp 2108 2124
imp 984 2125
imp 979 2126
imp 2093 2127
all 2128
all 2129
all 2130
= 50 1001
imp 2132 8
all 2133
imp 2134 8
+ 1006 12
= 100 2136
imp 2137 8
all 2138
imp 2139 8
imp 2140 8
imp 2135 2141
imp 2142 8
* 23 84
s 2144
= 43 2145
imp 2146 8
all 2147
imp 2148 8
* 2 2145
+ 2150 4
= 67 2151
imp 2152 8
all 2153
imp 2154 8
imp 2155 8
imp 2149 2156
imp 2157 8
imp 2158 1015
imp 2143 2159
imp 2131 2160
imp 984 2161
imp 979 2162
imp 2089 2163
imp 2085 2164
imp 2081 2165
imp 2077 2166
imp 2073 2167
imp 2019 2168
imp 1955 2169
imp 1844 2170
all 2171
all 2172
all 2173
all 2174
all 2175
all 2176
all 2177
all 2178
all 2179
all 2180
all 2181
all 2182
all 2183
imp 1735 2184
imp 1356 2185
imp 683 2186
imp 356 2187"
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
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 6
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
= 7 5
imp 113 80
all 114
imp 115 80
imp 116 80
all 117
s 17
+ 119 1
= 120 5
imp 121 80
all 122
imp 123 80
imp 90 80
imp 124 125
all 126
all 127
+ 51 1
* 51 5
s 130
= 129 131
imp 132 80
all 133
imp 134 80
* 1 131
+ 136 0
= 17 137
imp 138 80
all 139
imp 140 80
imp 141 80
imp 135 142
imp 143 80
s 98
+ 145 1
v n4
s 147
* 148 5
s 149
= 146 150
imp 151 80
all 152
imp 153 80
* 1 150
+ 155 98
= 17 156
imp 157 80
all 158
imp 159 80
imp 160 80
imp 154 161
imp 162 80
v n5
= 7 164
imp 165 80
all 166
imp 167 80
* 145 147
s 169
= 120 170
imp 171 80
all 172
imp 173 80
* 1 170
+ 175 17
= 164 176
imp 177 80
all 178
imp 179 80
imp 180 80
imp 174 181
imp 182 80
s 164
v n11
* 184 185
s 186
= 120 187
imp 188 80
all 189
imp 190 80
v n12
* 1 187
+ 193 17
= 192 194
imp 195 80
all 196
imp 197 80
imp 198 80
imp 191 199
imp 200 80
v n10
s 202
+ 203 1
= 204 164
imp 205 80
all 206
imp 207 80
= 1 0
imp 208 209
+ 164 1
= 211 202
imp 212 80
all 213
imp 214 80
v n8
+ 216 98
v n13
= 217 218
s 51
+ 220 1
= 221 131
imp 222 80
all 223
imp 224 80
+ 136 51
= 17 226
imp 227 80
all 228
imp 229 80
imp 230 80
imp 225 231
imp 232 80
v n18
= 120 234
imp 235 80
all 236
imp 237 80
* 119 98
s 239
= 7 240
imp 241 80
all 242
imp 243 80
* 1 240
+ 245 5
= 147 246
imp 247 80
all 248
imp 249 80
imp 250 80
imp 244 251
imp 252 80
* 119 5
s 254
+ 255 1
s 119
* 257 98
s 258
= 256 259
imp 260 80
all 261
imp 262 80
* 1 259
+ 264 254
= 147 265
imp 266 80
all 267
imp 268 80
imp 269 80
imp 263 270
imp 271 80
imp 253 272
imp 238 273
all 274
all 275
+ 184 1
v n16
s 278
* 279 5
s 280
= 277 281
imp 282 80
all 283
imp 284 80
* 1 281
+ 286 164
= 17 287
imp 288 80
all 289
imp 290 80
imp 291 80
imp 285 292
imp 293 80
imp 294 80
imp 276 295
imp 296 80
imp 297 80
imp 233 298
imp 299 80
imp 300 80
all 301
imp 302 80
imp 303 80
all 304
imp 305 80
= 120 218
imp 307 80
all 308
imp 309 80
imp 310 273
all 311
all 312
+ 148 1
s 185
* 315 5
s 316
= 314 317
imp 318 80
all 319
imp 320 80
* 1 317
+ 322 147
= 17 323
imp 324 80
all 325
imp 326 80
imp 327 80
imp 321 328
imp 329 80
imp 330 80
imp 313 331
imp 332 80
imp 333 80
imp 233 334
imp 335 80
imp 336 80
all 337
imp 338 80
imp 339 80
all 340
imp 341 80
= 120 216
imp 343 80
all 344
imp 345 80
imp 346 273
all 347
all 348
v n6
s 350
* 351 5
s 352
= 146 353
imp 354 80
all 355
imp 356 80
* 1 353
+ 358 98
= 17 359
imp 360 80
all 361
imp 362 80
imp 363 80
imp 357 364
imp 365 80
imp 366 80
imp 349 367
imp 368 80
imp 369 80
imp 233 370
imp 371 80
imp 372 80
all 373
imp 374 80
imp 375 80
all 376
imp 377 80
* 56 147
= 379 17
imp 380 80
imp 378 381
imp 382 80
imp 383 80
imp 342 384
imp 385 80
imp 386 80
imp 306 387
imp 388 80
imp 389 80
imp 219 390
imp 391 80
imp 392 80
all 393
imp 394 80
imp 395 80
all 396
imp 397 80
imp 398 80
all 399
imp 400 80
imp 401 80
all 402
imp 403 80
imp 215 404
imp 405 80
imp 210 406
imp 407 80
= 17 56
imp 409 80
imp 408 410
imp 411 80
imp 412 80
imp 201 413
imp 414 80
imp 415 80
all 416
imp 417 80
imp 418 80
all 419
imp 420 80
s 18
+ 422 1
s 145
* 424 147
s 425
= 423 426
imp 427 80
all 428
imp 429 80
* 1 426
+ 431 18
= 164 432
imp 433 80
all 434
imp 435 80
imp 436 80
imp 430 437
imp 438 80
imp 439 80
imp 421 440
imp 441 80
imp 442 80
imp 183 443
imp 444 80
imp 445 80
all 446
imp 447 80
imp 448 80
all 449
imp 450 80
imp 168 451
all 452
imp 453 80
imp 163 454
imp 455 80
imp 456 80
imp 144 457
imp 458 80
imp 459 80
all 460
imp 461 80
imp 462 80
all 463
imp 464 80
imp 465 80
all 466
imp 467 80
all 468
all 469
all 470
all 471
imp 472 472
s 148
* 474 5
s 475
= 146 476
imp 477 80
all 478
imp 479 80
* 1 476
+ 481 98
= 17 482
imp 483 80
all 484
imp 485 80
imp 486 80
imp 480 487
imp 488 80
= 7 184
imp 490 80
all 491
imp 492 80
imp 493 451
all 494
imp 495 80
imp 489 496
imp 497 80
imp 498 80
imp 144 499
imp 500 80
imp 501 80
all 502
imp 503 80
imp 504 80
all 505
imp 506 80
= 314 353
imp 508 80
all 509
imp 510 80
+ 358 147
= 17 512
imp 513 80
all 514
imp 515 80
imp 516 80
imp 511 517
imp 518 80
v n7
= 7 520
imp 521 80
all 522
imp 523 80
* 184 218
s 525
= 120 526
imp 527 80
all 528
imp 529 80
v n14
* 1 526
+ 532 17
= 531 533
imp 534 80
all 535
imp 536 80
imp 537 80
imp 530 538
imp 539 80
s 192
+ 541 1
= 542 164
imp 543 80
all 544
imp 545 80
imp 546 209
= 211 192
imp 548 80
all 549
imp 550 80
v n15
= 217 552
v n20
= 120 554
imp 555 80
all 556
imp 557 80
imp 558 273
all 559
all 560
s 234
* 562 5
s 563
= 277 564
imp 565 80
all 566
imp 567 80
* 1 564
+ 569 164
= 17 570
imp 571 80
all 572
imp 573 80
imp 574 80
imp 568 575
imp 576 80
imp 577 80
imp 561 578
imp 579 80
imp 580 80
imp 233 581
imp 582 80
imp 583 80
all 584
imp 585 80
imp 586 80
all 587
imp 588 80
imp 589 387
imp 590 80
imp 591 80
imp 553 592
imp 593 80
imp 594 80
all 595
imp 596 80
imp 597 80
all 598
imp 599 80
imp 600 80
all 601
imp 602 80
imp 603 80
all 604
imp 605 80
imp 551 606
imp 607 80
imp 547 608
imp 609 80
imp 610 410
imp 611 80
imp 612 80
imp 540 613
imp 614 80
imp 615 80
all 616
imp 617 80
imp 618 80
all 619
imp 620 80
imp 621 440
imp 622 80
imp 623 80
imp 183 624
imp 625 80
imp 626 80
all 627
imp 628 80
imp 629 80
all 630
imp 631 80
imp 524 632
all 633
imp 634 80
imp 519 635
imp 636 80
imp 637 80
imp 144 638
imp 639 80
imp 640 80
all 641
imp 642 80
imp 643 80
all 644
imp 645 80
* 351 216
s 647
= 120 648
imp 649 80
all 650
imp 651 80
v n9
* 1 648
+ 654 17
= 653 655
imp 656 80
all 657
imp 658 80
imp 659 80
imp 652 660
imp 661 80
s 520
+ 663 1
= 664 350
imp 665 80
all 666
imp 667 80
imp 668 209
+ 350 1
= 670 520
imp 671 80
all 672
imp 673 80
+ 653 98
= 675 202
= 120 552
imp 677 80
all 678
imp 679 80
imp 680 273
all 681
all 682
s 218
* 684 5
s 685
= 277 686
imp 687 80
all 688
imp 689 80
* 1 686
+ 691 164
= 17 692
imp 693 80
all 694
imp 695 80
imp 696 80
imp 690 697
imp 698 80
imp 699 80
imp 683 700
imp 701 80
imp 702 80
imp 233 703
imp 704 80
imp 705 80
all 706
imp 707 80
imp 708 80
all 709
imp 710 80
= 120 531
imp 712 80
all 713
imp 714 80
imp 715 273
all 716
all 717
* 541 5
s 719
= 314 720
imp 721 80
all 722
imp 723 80
* 1 720
+ 725 147
= 17 726
imp 727 80
all 728
imp 729 80
imp 730 80
imp 724 731
imp 732 80
imp 733 80
imp 718 734
imp 735 80
imp 736 80
imp 233 737
imp 738 80
imp 739 80
all 740
imp 741 80
imp 742 80
all 743
imp 744 80
imp 745 384
imp 746 80
imp 747 80
imp 711 748
imp 749 80
imp 750 80
imp 676 751
imp 752 80
imp 753 80
all 754
imp 755 80
imp 756 80
all 757
imp 758 80
imp 759 80
all 760
imp 761 80
imp 762 80
all 763
imp 764 80
imp 674 765
imp 766 80
imp 669 767
imp 768 80
imp 769 410
imp 770 80
imp 771 80
imp 662 772
imp 773 80
imp 774 80
all 775
imp 776 80
imp 777 80
all 778
imp 779 80
= 17 8
imp 781 80
imp 780 782
imp 783 80
imp 784 80
imp 646 785
imp 786 80
imp 787 80
all 788
imp 789 80
imp 790 80
all 791
imp 792 80
imp 507 793
all 794
all 795
all 796
all 797
all 798
imp 799 799
= 129 147
imp 801 80
all 802
imp 803 80
= 221 147
imp 805 80
all 806
imp 807 80
= 8 147
imp 809 80
all 810
imp 811 80
= 99 520
imp 813 80
all 814
imp 815 80
* 184 5
s 817
= 314 818
imp 819 80
all 820
imp 821 80
* 1 818
+ 823 147
= 17 824
imp 825 80
all 826
imp 827 80
imp 828 80
imp 822 829
imp 830 80
= 7 350
imp 832 80
all 833
imp 834 80
v n21
* 184 836
s 837
= 120 838
imp 839 80
all 840
imp 841 80
v n22
* 1 838
+ 844 17
= 843 845
imp 846 80
all 847
imp 848 80
imp 849 80
imp 842 850
imp 851 80
imp 852 413
imp 853 80
imp 854 80
all 855
imp 856 80
imp 857 80
all 858
imp 859 80
imp 860 440
imp 861 80
imp 862 80
imp 183 863
imp 864 80
imp 865 80
all 866
imp 867 80
imp 868 80
all 869
imp 870 80
imp 835 871
all 872
imp 873 80
imp 831 874
imp 875 80
imp 876 80
imp 144 877
imp 878 80
imp 879 80
all 880
imp 881 80
imp 882 80
all 883
imp 884 80
= 146 818
imp 886 80
all 887
imp 888 80
+ 823 98
= 17 890
imp 891 80
all 892
imp 893 80
imp 894 80
imp 889 895
imp 896 80
v n19
* 184 898
s 899
= 120 900
imp 901 80
all 902
imp 903 80
* 1 900
+ 905 17
= 554 906
imp 907 80
all 908
imp 909 80
imp 910 80
imp 904 911
imp 912 80
imp 913 413
imp 914 80
imp 915 80
all 916
imp 917 80
imp 918 80
all 919
imp 920 80
imp 921 440
imp 922 80
imp 923 80
imp 183 924
imp 925 80
imp 926 80
all 927
imp 928 80
imp 929 80
all 930
imp 931 80
imp 835 932
all 933
imp 934 80
imp 897 935
imp 936 80
imp 937 80
imp 144 938
imp 939 80
imp 940 80
all 941
imp 942 80
imp 943 80
all 944
imp 945 80
* 17 164
+ 1 947
= 5 948
imp 946 949
imp 885 950
imp 816 951
all 952
all 953
all 954
= 120 350
imp 956 80
all 957
imp 958 80
* 119 653
s 960
= 7 961
imp 962 80
all 963
imp 964 80
* 1 961
+ 966 5
= 202 967
imp 968 80
all 969
imp 970 80
imp 971 80
imp 965 972
imp 973 80
* 148 552
s 975
= 120 976
imp 977 80
all 978
imp 979 80
* 1 976
+ 981 17
= 278 982
imp 983 80
all 984
imp 985 80
imp 986 80
imp 980 987
imp 988 80
* 148 218
s 990
= 7 991
imp 992 80
all 993
imp 994 80
* 1 991
+ 996 5
= 531 997
imp 998 80
all 999
imp 1000 80
imp 1001 80
imp 995 1002
imp 1003 80
+ 1 1
= 147 1005
imp 1006 80
all 1007
imp 1008 80
imp 1009 37
imp 1009 80
= 17 1
imp 1011 1012
imp 1013 80
imp 1010 1014
imp 1015 80
imp 1016 80
imp 1004 1017
imp 1018 80
imp 1019 80
imp 989 1020
imp 1021 80
imp 1022 80
all 1023
imp 1024 80
imp 1025 80
all 1026
imp 1027 80
imp 974 1028
imp 959 1029
all 1030
all 1031
* 119 520
s 1033
= 7 1034
imp 1035 80
all 1036
imp 1037 80
* 1 1034
+ 1039 5
= 216 1040
imp 1041 80
all 1042
imp 1043 80
imp 1044 80
imp 1038 1045
imp 1046 80
= 120 991
imp 1048 80
all 1049
imp 1050 80
+ 996 17
= 531 1052
imp 1053 80
all 1054
imp 1055 80
imp 1056 80
imp 1051 1057
imp 1058 80
= 7 976
imp 1060 80
all 1061
imp 1062 80
+ 981 5
= 278 1064
imp 1065 80
all 1066
imp 1067 80
imp 1068 80
imp 1063 1069
imp 1070 80
imp 1071 1017
imp 1072 80
imp 1073 80
imp 1059 1074
imp 1075 80
imp 1076 80
all 1077
imp 1078 80
imp 1079 80
all 1080
imp 1081 80
imp 1047 1082
imp 959 1083
all 1084
all 1085
= 146 147
imp 1087 80
all 1088
imp 1089 80
= 221 98
imp 1091 80
all 1092
imp 1093 80
= 98 1005
imp 1095 80
all 1096
imp 1097 80
imp 1098 80
* 145 531
s 1100
= 120 1101
imp 1102 80
all 1103
imp 1104 80
* 1 1101
+ 1106 17
= 552 1107
imp 1108 80
all 1109
imp 1110 80
imp 1111 80
imp 1105 1112
imp 1113 80
* 145 192
s 1115
= 7 1116
imp 1117 80
all 1118
imp 1119 80
* 1 1116
+ 1121 5
= 218 1122
imp 1123 80
all 1124
imp 1125 80
imp 1126 80
imp 1120 1127
imp 1128 80
imp 1129 90
imp 1114 1130
imp 1099 1131
imp 1094 1132
imp 1090 1133
all 1134
all 1135
all 1136
+ 220 5
+ 1138 1
= 1139 17
imp 1140 80
all 1141
imp 1142 80
+ 351 1
+ 220 520
s 1145
* 1146 5
s 1147
= 1144 1148
imp 1149 80
all 1150
imp 1151 80
* 1 1148
+ 1153 350
= 17 1154
imp 1155 80
all 1156
imp 1157 80
imp 1158 80
imp 1152 1159
imp 1160 80
+ 220 216
= 7 1162
imp 1163 80
all 1164
imp 1165 80
v n23
* 184 1167
s 1168
= 120 1169
imp 1170 80
all 1171
imp 1172 80
v n24
* 1 1169
+ 1175 17
= 1174 1176
imp 1177 80
all 1178
imp 1179 80
imp 1180 80
imp 1173 1181
imp 1182 80
s 531
+ 1184 1
= 1185 164
imp 1186 80
all 1187
imp 1188 80
imp 1189 209
= 211 531
imp 1191 80
all 1192
imp 1193 80
v n17
= 217 1195
= 120 843
imp 1197 80
all 1198
imp 1199 80
imp 1200 273
all 1201
all 1202
s 554
* 1204 5
s 1205
= 277 1206
imp 1207 80
all 1208
imp 1209 80
* 1 1206
+ 1211 164
= 17 1212
imp 1213 80
all 1214
imp 1215 80
imp 1216 80
imp 1210 1217
imp 1218 80
imp 1219 80
imp 1203 1220
imp 1221 80
imp 1222 80
imp 233 1223
imp 1224 80
imp 1225 80
all 1226
imp 1227 80
imp 1228 80
all 1229
imp 1230 80
imp 1231 387
imp 1232 80
imp 1233 80
imp 1196 1234
imp 1235 80
imp 1236 80
all 1237
imp 1238 80
imp 1239 80
all 1240
imp 1241 80
imp 1242 80
all 1243
imp 1244 80
imp 1245 80
all 1246
imp 1247 80
imp 1194 1248
imp 1249 80
imp 1190 1250
imp 1251 80
imp 1252 410
imp 1253 80
imp 1254 80
imp 1183 1255
imp 1256 80
imp 1257 80
all 1258
imp 1259 80
imp 1260 80
all 1261
imp 1262 80
imp 1263 440
imp 1264 80
imp 1265 80
imp 183 1266
imp 1267 80
imp 1268 80
all 1269
imp 1270 80
imp 1271 80
all 1272
imp 1273 80
imp 1166 1274
all 1275
imp 1276 80
imp 1161 1277
imp 1278 80
imp 1279 80
imp 144 1280
imp 1281 80
imp 1282 80
all 1283
imp 1284 80
imp 1285 80
all 1286
imp 1287 80
= 277 1148
imp 1289 80
all 1290
imp 1291 80
+ 1153 164
= 17 1293
imp 1294 80
all 1295
imp 1296 80
imp 1297 80
imp 1292 1298
imp 1299 80
imp 852 1255
imp 1301 80
imp 1302 80
all 1303
imp 1304 80
imp 1305 80
all 1306
imp 1307 80
imp 1308 440
imp 1309 80
imp 1310 80
imp 183 1311
imp 1312 80
imp 1313 80
all 1314
imp 1315 80
imp 1316 80
all 1317
imp 1318 80
imp 1166 1319
all 1320
imp 1321 80
imp 1300 1322
imp 1323 80
imp 1324 80
imp 144 1325
imp 1326 80
imp 1327 80
all 1328
imp 1329 80
imp 1330 80
all 1331
imp 1332 80
= 314 1148
imp 1334 80
all 1335
imp 1336 80
+ 1153 147
= 17 1338
imp 1339 80
all 1340
imp 1341 80
imp 1342 80
imp 1337 1343
imp 1344 80
imp 913 1255
imp 1346 80
imp 1347 80
all 1348
imp 1349 80
imp 1350 80
all 1351
imp 1352 80
imp 1353 440
imp 1354 80
imp 1355 80
imp 183 1356
imp 1357 80
imp 1358 80
all 1359
imp 1360 80
imp 1361 80
all 1362
imp 1363 80
imp 1166 1364
all 1365
imp 1366 80
imp 1345 1367
imp 1368 80
imp 1369 80
imp 144 1370
imp 1371 80
imp 1372 80
all 1373
imp 1374 80
imp 1375 80
all 1376
imp 1377 80
= 146 1148
imp 1379 80
all 1380
imp 1381 80
+ 1153 98
= 17 1383
imp 1384 80
all 1385
imp 1386 80
imp 1387 80
imp 1382 1388
imp 1389 80
* 184 1195
s 1391
= 120 1392
imp 1393 80
all 1394
imp 1395 80
* 1 1392
+ 1397 17
= 234 1398
imp 1399 80
all 1400
imp 1401 80
imp 1402 80
imp 1396 1403
imp 1404 80
imp 1405 1255
imp 1406 80
imp 1407 80
all 1408
imp 1409 80
imp 1410 80
all 1411
imp 1412 80
imp 1413 440
imp 1414 80
imp 1415 80
imp 183 1416
imp 1417 80
imp 1418 80
all 1419
imp 1420 80
imp 1421 80
all 1422
imp 1423 80
imp 1166 1424
all 1425
imp 1426 80
imp 1390 1427
imp 1428 80
imp 1429 80
imp 144 1430
imp 1431 80
imp 1432 80
all 1433
imp 1434 80
imp 1435 80
all 1436
imp 1437 80
* 350 520
+ 18 1439
= 99 1440
imp 1438 1441
imp 1378 1442
imp 1333 1443
imp 1288 1444
all 1445
all 1446
all 1447
all 1448
imp 1143 1449
all 1450
imp 1137 1451
imp 1086 1452
imp 1032 1453
imp 955 1454
imp 812 1455
imp 808 1456
imp 804 1457
all 1458
all 1459
all 1460
all 1461
all 1462
all 1463
all 1464
all 1465
all 1466
all 1467
all 1468
all 1469
imp 1470 1470
= 664 653
imp 1472 80
all 1473
imp 1474 80
= 120 185
imp 1476 80
all 1477
imp 1478 80
* 119 531
s 1480
= 7 1481
imp 1482 80
all 1483
imp 1484 80
* 1 1481
+ 1486 5
= 552 1487
imp 1488 80
all 1489
imp 1490 80
imp 1491 80
imp 1485 1492
imp 1493 80
* 148 554
s 1495
= 120 1496
imp 1497 80
all 1498
imp 1499 80
* 1 1496
+ 1501 17
= 836 1502
imp 1503 80
all 1504
imp 1505 80
imp 1506 80
imp 1500 1507
imp 1508 80
* 148 234
s 1510
= 7 1511
imp 1512 80
all 1513
imp 1514 80
* 1 1511
+ 1516 5
= 898 1517
imp 1518 80
all 1519
imp 1520 80
imp 1521 80
imp 1515 1522
imp 1523 80
imp 1524 1017
imp 1525 80
imp 1526 80
imp 1509 1527
imp 1528 80
imp 1529 80
all 1530
imp 1531 80
imp 1532 80
all 1533
imp 1534 80
imp 1494 1535
imp 1479 1536
all 1537
all 1538
* 119 192
s 1540
= 7 1541
imp 1542 80
all 1543
imp 1544 80
* 1 1541
+ 1546 5
= 218 1547
imp 1548 80
all 1549
imp 1550 80
imp 1551 80
imp 1545 1552
imp 1553 80
= 120 1511
imp 1555 80
all 1556
imp 1557 80
+ 1516 17
= 898 1559
imp 1560 80
all 1561
imp 1562 80
imp 1563 80
imp 1558 1564
imp 1565 80
= 7 1496
imp 1567 80
all 1568
imp 1569 80
+ 1501 5
= 836 1571
imp 1572 80
all 1573
imp 1574 80
imp 1575 80
imp 1570 1576
imp 1577 80
imp 1578 1017
imp 1579 80
imp 1580 80
imp 1566 1581
imp 1582 80
imp 1583 80
all 1584
imp 1585 80
imp 1586 80
all 1587
imp 1588 80
imp 1554 1589
imp 1479 1590
all 1591
all 1592
s 653
* 1594 234
s 1595
= 120 1596
imp 1597 80
all 1598
imp 1599 80
* 1 1596
+ 1601 17
= 898 1602
imp 1603 80
all 1604
imp 1605 80
imp 1606 80
imp 1600 1607
imp 1608 80
= 204 653
imp 1610 80
all 1611
imp 1612 80
imp 1613 209
+ 653 1
= 1615 202
imp 1616 80
all 1617
imp 1618 80
+ 192 98
= 1620 218
= 120 1195
imp 1622 80
all 1623
imp 1624 80
imp 1625 273
all 1626
all 1627
s 552
* 1629 5
s 1630
= 314 1631
imp 1632 80
all 1633
imp 1634 80
* 1 1631
+ 1636 147
= 17 1637
imp 1638 80
all 1639
imp 1640 80
imp 1641 80
imp 1635 1642
imp 1643 80
imp 1644 80
imp 1628 1645
imp 1646 80
imp 1647 80
imp 233 1648
imp 1649 80
imp 1650 80
all 1651
imp 1652 80
imp 1653 80
all 1654
imp 1655 80
imp 1656 384
imp 1657 80
imp 1658 80
imp 306 1659
imp 1660 80
imp 1661 80
imp 1621 1662
imp 1663 80
imp 1664 80
all 1665
imp 1666 80
imp 1667 80
all 1668
imp 1669 80
imp 1670 80
all 1671
imp 1672 80
imp 1673 80
all 1674
imp 1675 80
imp 1619 1676
imp 1677 80
imp 1614 1678
imp 1679 80
= 520 56
imp 1681 80
imp 1680 1682
imp 1683 80
imp 1684 80
imp 1609 1685
imp 1686 80
imp 1687 80
all 1688
imp 1689 80
imp 1690 80
all 1691
imp 1692 80
* 1594 278
s 1694
= 120 1695
imp 1696 80
all 1697
imp 1698 80
* 1 1695
+ 1700 17
= 1195 1701
imp 1702 80
all 1703
imp 1704 80
imp 1705 80
imp 1699 1706
imp 1707 80
= 350 56
imp 1709 80
imp 1680 1710
imp 1711 80
imp 1712 80
imp 1708 1713
imp 1714 80
imp 1715 80
all 1716
imp 1717 80
imp 1718 80
all 1719
imp 1720 80
* 1594 531
s 1722
= 120 1723
imp 1724 80
all 1725
imp 1726 80
* 1 1723
+ 1728 17
= 552 1729
imp 1730 80
all 1731
imp 1732 80
imp 1733 80
imp 1727 1734
imp 1735 80
= 164 56
imp 1737 80
imp 1680 1738
imp 1739 80
imp 1740 80
imp 1736 1741
imp 1742 80
imp 1743 80
all 1744
imp 1745 80
imp 1746 80
all 1747
imp 1748 80
* 1594 192
s 1750
= 120 1751
imp 1752 80
all 1753
imp 1754 80
* 1 1751
+ 1756 17
= 218 1757
imp 1758 80
all 1759
imp 1760 80
imp 1761 80
imp 1755 1762
imp 1763 80
= 147 56
imp 1765 80
imp 1680 1766
imp 1767 80
imp 1768 80
imp 1764 1769
imp 1770 80
imp 1771 80
all 1772
imp 1773 80
imp 1774 80
all 1775
imp 1776 80
+ 520 1
= 1778 216
imp 1779 80
all 1780
imp 1781 80
= 520 1005
imp 1783 80
all 1784
imp 1785 80
imp 1786 80
* 663 278
s 1788
= 120 1789
imp 1790 80
all 1791
imp 1792 80
* 1 1789
+ 1794 17
= 1195 1795
imp 1796 80
all 1797
imp 1798 80
imp 1799 80
imp 1793 1800
imp 1801 80
* 663 531
s 1803
= 7 1804
imp 1805 80
all 1806
imp 1807 80
* 1 1804
+ 1809 5
= 552 1810
imp 1811 80
all 1812
imp 1813 80
imp 1814 80
imp 1808 1815
imp 1816 80
+ 164 17
+ 147 98
+ 1819 0
= 1818 1820
imp 1821 90
imp 1817 1822
imp 1802 1823
imp 1787 1824
imp 1782 1825
imp 1777 1826
imp 1749 1827
imp 1721 1828
imp 1693 1829
imp 1593 1830
imp 1539 1831
imp 1475 1832
all 1833
all 1834
all 1835
all 1836
all 1837
all 1838
all 1839
all 1840
all 1841
all 1842
all 1843
all 1844
all 1845
all 1846
all 1847
all 1848
all 1849
imp 1850 1850
s 351
* 1852 5
s 1853
= 146 1854
imp 1855 80
all 1856
imp 1857 80
* 1 1854
+ 1859 98
= 17 1860
imp 1861 80
all 1862
imp 1863 80
imp 1864 80
imp 1858 1865
imp 1866 80
= 7 663
imp 1868 80
all 1869
imp 1870 80
* 184 554
s 1872
= 120 1873
imp 1874 80
all 1875
imp 1876 80
* 1 1873
+ 1878 17
= 836 1879
imp 1880 80
all 1881
imp 1882 80
imp 1883 80
imp 1877 1884
imp 1885 80
s 315
+ 1887 1
= 1888 164
imp 1889 80
all 1890
imp 1891 80
imp 1892 209
= 211 315
imp 1894 80
all 1895
imp 1896 80
= 217 1184
s 898
= 120 1899
imp 1900 80
all 1901
imp 1902 80
imp 1903 273
all 1904
all 1905
s 1195
s 1907
* 1908 5
s 1909
= 277 1910
imp 1911 80
all 1912
imp 1913 80
* 1 1910
+ 1915 164
= 17 1916
imp 1917 80
all 1918
imp 1919 80
imp 1920 80
imp 1914 1921
imp 1922 80
imp 1923 80
imp 1906 1924
imp 1925 80
imp 1926 80
imp 233 1927
imp 1928 80
imp 1929 80
all 1930
imp 1931 80
imp 1932 80
all 1933
imp 1934 80
imp 1935 387
imp 1936 80
imp 1937 80
imp 1898 1938
imp 1939 80
imp 1940 80
all 1941
imp 1942 80
imp 1943 80
all 1944
imp 1945 80
imp 1946 80
all 1947
imp 1948 80
imp 1949 80
all 1950
imp 1951 80
imp 1897 1952
imp 1953 80
imp 1893 1954
imp 1955 80
imp 1956 410
imp 1957 80
imp 1958 80
imp 1886 1959
imp 1960 80
imp 1961 80
all 1962
imp 1963 80
imp 1964 80
all 1965
imp 1966 80
imp 1967 440
imp 1968 80
imp 1969 80
imp 183 1970
imp 1971 80
imp 1972 80
all 1973
imp 1974 80
imp 1975 80
all 1976
imp 1977 80
imp 1871 1978
all 1979
imp 1980 80
imp 1867 1981
imp 1982 80
imp 1983 80
imp 144 1984
imp 1985 80
imp 1986 80
all 1987
imp 1988 80
imp 1989 80
all 1990
imp 1991 80
imp 1992 80
all 1993
s 541
+ 1995 1
= 1996 164
imp 1997 80
all 1998
imp 1999 80
imp 2000 209
= 211 541
imp 2002 80
all 2003
imp 2004 80
= 217 1629
= 120 1204
imp 2007 80
all 2008
imp 2009 80
imp 2010 273
all 2011
all 2012
s 562
* 2014 5
s 2015
= 277 2016
imp 2017 80
all 2018
imp 2019 80
* 1 2016
+ 2021 164
= 17 2022
imp 2023 80
all 2024
imp 2025 80
imp 2026 80
imp 2020 2027
imp 2028 80
imp 2029 80
imp 2013 2030
imp 2031 80
imp 2032 80
imp 233 2033
imp 2034 80
imp 2035 80
all 2036
imp 2037 80
imp 2038 80
all 2039
imp 2040 80
imp 2041 387
imp 2042 80
imp 2043 80
imp 2006 2044
imp 2045 80
imp 2046 80
all 2047
imp 2048 80
imp 2049 80
all 2050
imp 2051 80
imp 2052 80
all 2053
imp 2054 80
imp 2055 80
all 2056
imp 2057 80
imp 2005 2058
imp 2059 80
imp 2001 2060
imp 2061 80
imp 2062 410
imp 2063 80
imp 2064 80
imp 852 2065
imp 2066 80
imp 2067 80
all 2068
imp 2069 80
imp 2070 80
all 2071
imp 2072 80
imp 2073 440
imp 2074 80
imp 2075 80
imp 183 2076
imp 2077 80
imp 2078 80
all 2079
imp 2080 80
imp 2081 80
all 2082
imp 2083 80
imp 168 2084
all 2085
imp 2086 80
imp 163 2087
imp 2088 80
imp 2089 80
imp 144 2090
imp 2091 80
imp 2092 80
all 2093
imp 2094 80
imp 2095 80
all 2096
imp 2097 80
imp 2098 80
all 2099
imp 2100 80
* 184 843
s 2102
= 120 2103
imp 2104 80
all 2105
imp 2106 80
* 1 2103
+ 2108 17
= 1167 2109
imp 2110 80
all 2111
imp 2112 80
imp 2113 80
imp 2107 2114
imp 2115 80
imp 2116 413
imp 2117 80
imp 2118 80
all 2119
imp 2120 80
imp 2121 80
all 2122
imp 2123 80
imp 2124 440
imp 2125 80
imp 2126 80
imp 183 2127
imp 2128 80
imp 2129 80
all 2130
imp 2131 80
imp 2132 80
all 2133
imp 2134 80
imp 168 2135
all 2136
imp 2137 80
imp 163 2138
imp 2139 80
imp 2140 80
imp 144 2141
imp 2142 80
imp 2143 80
all 2144
imp 2145 80
imp 2146 80
all 2147
imp 2148 80
imp 2149 80
all 2150
imp 2151 80
all 2152
= 1174 194
imp 2154 80
all 2155
imp 2156 80
imp 2157 80
imp 191 2158
imp 2159 80
imp 2160 413
imp 2161 80
imp 2162 80
all 2163
imp 2164 80
imp 2165 80
all 2166
imp 2167 80
imp 2168 440
imp 2169 80
imp 2170 80
imp 183 2171
imp 2172 80
imp 2173 80
all 2174
imp 2175 80
imp 2176 80
all 2177
imp 2178 80
imp 168 2179
all 2180
imp 2181 80
imp 163 2182
imp 2183 80
imp 2184 80
imp 144 2185
imp 2186 80
imp 2187 80
all 2188
imp 2189 80
imp 2190 80
all 2191
imp 2192 80
imp 2193 80
all 2194
imp 2195 80
all 2196
all 2197
hyp
mp 472 2199 2199
spec 471 192 2200
spec 2198 185 2201
spec 2153 119 2202
spec 2101 119 2203
s 663
* 2205 5
s 2206
= 146 2207
imp 2208 80
all 2209
imp 2210 80
* 1 2207
+ 2212 98
= 17 2213
imp 2214 80
all 2215
imp 2216 80
imp 2217 80
imp 2211 2218
imp 2219 80
s 216
= 7 2221
imp 2222 80
all 2223
imp 2224 80
imp 913 2065
imp 2226 80
imp 2227 80
all 2228
imp 2229 80
imp 2230 80
all 2231
imp 2232 80
imp 2233 440
imp 2234 80
imp 2235 80
imp 183 2236
imp 2237 80
imp 2238 80
all 2239
imp 2240 80
imp 2241 80
all 2242
imp 2243 80
imp 2225 2244
all 2245
imp 2246 80
imp 2220 2247
imp 2248 80
imp 2249 80
imp 144 2250
imp 2251 80
imp 2252 80
all 2253
imp 2254 80
imp 2255 80
all 2256
imp 2257 80
imp 2258 80
all 2259
s 684
+ 2261 1
= 2262 164
imp 2263 80
all 2264
imp 2265 80
imp 2266 209
= 211 684
imp 2268 80
all 2269
imp 2270 80
= 217 279
s 836
= 120 2273
imp 2274 80
all 2275
imp 2276 80
imp 2277 273
all 2278
all 2279
s 1899
* 2281 5
s 2282
= 277 2283
imp 2284 80
all 2285
imp 2286 80
* 1 2283
+ 2288 164
= 17 2289
imp 2290 80
all 2291
imp 2292 80
imp 2293 80
imp 2287 2294
imp 2295 80
imp 2296 80
imp 2280 2297
imp 2298 80
imp 2299 80
imp 233 2300
imp 2301 80
imp 2302 80
all 2303
imp 2304 80
imp 2305 80
all 2306
imp 2307 80
imp 2308 387
imp 2309 80
imp 2310 80
imp 2272 2311
imp 2312 80
imp 2313 80
all 2314
imp 2315 80
imp 2316 80
all 2317
imp 2318 80
imp 2319 80
all 2320
imp 2321 80
imp 2322 80
all 2323
imp 2324 80
imp 2271 2325
imp 2326 80
imp 2267 2327
imp 2328 80
imp 2329 410
imp 2330 80
imp 2331 80
imp 1886 2332
imp 2333 80
imp 2334 80
all 2335
imp 2336 80
imp 2337 80
all 2338
imp 2339 80
imp 2340 440
imp 2341 80
imp 2342 80
imp 183 2343
imp 2344 80
imp 2345 80
all 2346
imp 2347 80
imp 2348 80
all 2349
imp 2350 80
imp 168 2351
all 2352
imp 2353 80
imp 163 2354
imp 2355 80
imp 2356 80
imp 144 2357
imp 2358 80
imp 2359 80
all 2360
imp 2361 80
imp 2362 80
all 2363
imp 2364 80
imp 2365 80
all 2366
imp 2367 80
imp 168 871
all 2369
imp 2370 80
imp 163 2371
imp 2372 80
imp 2373 80
imp 144 2374
imp 2375 80
imp 2376 80
all 2377
imp 2378 80
imp 2379 80
all 2380
imp 2381 80
imp 2382 80
all 2383
imp 2384 80
all 2385
= 1167 194
imp 2387 80
all 2388
imp 2389 80
imp 2390 80
imp 191 2391
imp 2392 80
imp 2393 413
imp 2394 80
imp 2395 80
all 2396
imp 2397 80
imp 2398 80
all 2399
imp 2400 80
imp 2401 440
imp 2402 80
imp 2403 80
imp 183 2404
imp 2405 80
imp 2406 80
all 2407
imp 2408 80
imp 2409 80
all 2410
imp 2411 80
imp 168 2412
all 2413
imp 2414 80
imp 163 2415
imp 2416 80
imp 2417 80
imp 144 2418
imp 2419 80
imp 2420 80
all 2421
imp 2422 80
imp 2423 80
all 2424
imp 2425 80
imp 2426 80
all 2427
imp 2428 80
all 2429
all 2430
spec 471 185 2200
spec 2431 202 2432
spec 2386 145 2433
spec 2368 145 2434
= 98 17
s 2221
* 2437 5
s 2438
= 146 2439
imp 2440 80
all 2441
imp 2442 80
* 1 2439
+ 2444 98
= 17 2445
imp 2446 80
all 2447
imp 2448 80
imp 2449 80
imp 2443 2450
imp 2451 80
= 7 1594
imp 2453 80
all 2454
imp 2455 80
* 184 234
s 2457
= 120 2458
imp 2459 80
all 2460
imp 2461 80
* 1 2458
+ 2463 17
= 898 2464
imp 2465 80
all 2466
imp 2467 80
imp 2468 80
imp 2462 2469
imp 2470 80
imp 2471 2332
imp 2472 80
imp 2473 80
all 2474
imp 2475 80
imp 2476 80
all 2477
imp 2478 80
imp 2479 440
imp 2480 80
imp 2481 80
imp 183 2482
imp 2483 80
imp 2484 80
all 2485
imp 2486 80
imp 2487 80
all 2488
imp 2489 80
imp 2456 2490
all 2491
imp 2492 80
imp 2452 2493
imp 2494 80
imp 2495 80
imp 144 2496
imp 2497 80
imp 2498 80
all 2499
imp 2500 80
imp 2501 80
all 2502
imp 2503 80
imp 2504 80
all 2505
s 1184
+ 2507 1
= 2508 164
imp 2509 80
all 2510
imp 2511 80
imp 2512 209
= 211 1184
imp 2514 80
all 2515
imp 2516 80
= 217 1907
s 843
= 120 2519
imp 2520 80
all 2521
imp 2522 80
imp 2523 273
all 2524
all 2525
s 1204
* 2527 5
s 2528
= 277 2529
imp 2530 80
all 2531
imp 2532 80
* 1 2529
+ 2534 164
= 17 2535
imp 2536 80
all 2537
imp 2538 80
imp 2539 80
imp 2533 2540
imp 2541 80
imp 2542 80
imp 2526 2543
imp 2544 80
imp 2545 80
imp 233 2546
imp 2547 80
imp 2548 80
all 2549
imp 2550 80
imp 2551 80
all 2552
imp 2553 80
imp 2554 387
imp 2555 80
imp 2556 80
imp 2518 2557
imp 2558 80
imp 2559 80
all 2560
imp 2561 80
imp 2562 80
all 2563
imp 2564 80
imp 2565 80
all 2566
imp 2567 80
imp 2568 80
all 2569
imp 2570 80
imp 2517 2571
imp 2572 80
imp 2513 2573
imp 2574 80
imp 2575 410
imp 2576 80
imp 2577 80
imp 913 2578
imp 2579 80
imp 2580 80
all 2581
imp 2582 80
imp 2583 80
all 2584
imp 2585 80
imp 2586 440
imp 2587 80
imp 2588 80
imp 183 2589
imp 2590 80
imp 2591 80
all 2592
imp 2593 80
imp 2594 80
all 2595
imp 2596 80
imp 168 2597
all 2598
imp 2599 80
imp 163 2600
imp 2601 80
imp 2602 80
imp 144 2603
imp 2604 80
imp 2605 80
all 2606
imp 2607 80
imp 2608 80
all 2609
imp 2610 80
imp 2611 80
all 2612
imp 2613 80
imp 1886 413
imp 2615 80
imp 2616 80
all 2617
imp 2618 80
imp 2619 80
all 2620
imp 2621 80
imp 2622 440
imp 2623 80
imp 2624 80
imp 183 2625
imp 2626 80
imp 2627 80
all 2628
imp 2629 80
imp 2630 80
all 2631
imp 2632 80
imp 168 2633
all 2634
imp 2635 80
imp 163 2636
imp 2637 80
imp 2638 80
imp 144 2639
imp 2640 80
imp 2641 80
all 2642
imp 2643 80
imp 2644 80
all 2645
imp 2646 80
imp 2647 80
all 2648
imp 2649 80
all 2650
= 843 194
imp 2652 80
all 2653
imp 2654 80
imp 2655 80
imp 191 2656
imp 2657 80
imp 2658 413
imp 2659 80
imp 2660 80
all 2661
imp 2662 80
imp 2663 80
all 2664
imp 2665 80
imp 2666 440
imp 2667 80
imp 2668 80
imp 183 2669
imp 2670 80
imp 2671 80
all 2672
imp 2673 80
imp 2674 80
all 2675
imp 2676 80
imp 168 2677
all 2678
imp 2679 80
imp 163 2680
imp 2681 80
imp 2682 80
imp 144 2683
imp 2684 80
imp 2685 80
all 2686
imp 2687 80
imp 2688 80
all 2689
imp 2690 80
imp 2691 80
all 2692
imp 2693 80
all 2694
all 2695
spec 471 202 2200
spec 2696 653 2697
spec 2651 148 2698
spec 2614 148 2699
= 147 98
s 1594
* 2702 5
s 2703
= 146 2704
imp 2705 80
all 2706
imp 2707 80
* 1 2704
+ 2709 98
= 17 2710
imp 2711 80
all 2712
imp 2713 80
imp 2714 80
imp 2708 2715
imp 2716 80
= 7 203
imp 2718 80
all 2719
imp 2720 80
imp 1405 2578
imp 2722 80
imp 2723 80
all 2724
imp 2725 80
imp 2726 80
all 2727
imp 2728 80
imp 2729 440
imp 2730 80
imp 2731 80
imp 183 2732
imp 2733 80
imp 2734 80
all 2735
imp 2736 80
imp 2737 80
all 2738
imp 2739 80
imp 2721 2740
all 2741
imp 2742 80
imp 2717 2743
imp 2744 80
imp 2745 80
imp 144 2746
imp 2747 80
imp 2748 80
all 2749
imp 2750 80
imp 2751 80
all 2752
imp 2753 80
imp 2754 80
all 2755
s 1629
+ 2757 1
= 2758 164
imp 2759 80
all 2760
imp 2761 80
imp 2762 209
= 211 1629
imp 2764 80
all 2765
imp 2766 80
= 217 562
s 1167
= 120 2769
imp 2770 80
all 2771
imp 2772 80
imp 2773 273
all 2774
all 2775
s 2273
* 2777 5
s 2778
= 277 2779
imp 2780 80
all 2781
imp 2782 80
* 1 2779
+ 2784 164
= 17 2785
imp 2786 80
all 2787
imp 2788 80
imp 2789 80
imp 2783 2790
imp 2791 80
imp 2792 80
imp 2776 2793
imp 2794 80
imp 2795 80
imp 233 2796
imp 2797 80
imp 2798 80
all 2799
imp 2800 80
imp 2801 80
all 2802
imp 2803 80
imp 2804 387
imp 2805 80
imp 2806 80
imp 2768 2807
imp 2808 80
imp 2809 80
all 2810
imp 2811 80
imp 2812 80
all 2813
imp 2814 80
imp 2815 80
all 2816
imp 2817 80
imp 2818 80
all 2819
imp 2820 80
imp 2767 2821
imp 2822 80
imp 2763 2823
imp 2824 80
imp 2825 410
imp 2826 80
imp 2827 80
imp 2471 2828
imp 2829 80
imp 2830 80
all 2831
imp 2832 80
imp 2833 80
all 2834
imp 2835 80
imp 2836 440
imp 2837 80
imp 2838 80
imp 183 2839
imp 2840 80
imp 2841 80
all 2842
imp 2843 80
imp 2844 80
all 2845
imp 2846 80
imp 168 2847
all 2848
imp 2849 80
imp 163 2850
imp 2851 80
imp 2852 80
imp 144 2853
imp 2854 80
imp 2855 80
all 2856
imp 2857 80
imp 2858 80
all 2859
imp 2860 80
imp 2861 80
all 2862
imp 2863 80
imp 168 932
all 2865
imp 2866 80
imp 163 2867
imp 2868 80
imp 2869 80
imp 144 2870
imp 2871 80
imp 2872 80
all 2873
imp 2874 80
imp 2875 80
all 2876
imp 2877 80
imp 2878 80
all 2879
imp 2880 80
all 2881
= 836 194
imp 2883 80
all 2884
imp 2885 80
imp 2886 80
imp 191 2887
imp 2888 80
imp 2889 413
imp 2890 80
imp 2891 80
all 2892
imp 2893 80
imp 2894 80
all 2895
imp 2896 80
imp 2897 440
imp 2898 80
imp 2899 80
imp 183 2900
imp 2901 80
imp 2902 80
all 2903
imp 2904 80
imp 2905 80
all 2906
imp 2907 80
imp 168 2908
all 2909
imp 2910 80
imp 163 2911
imp 2912 80
imp 2913 80
imp 144 2914
imp 2915 80
imp 2916 80
all 2917
imp 2918 80
imp 2919 80
all 2920
imp 2921 80
imp 2922 80
all 2923
imp 2924 80
all 2925
all 2926
spec 471 653 2200
spec 2927 216 2928
spec 2882 184 2929
spec 2864 184 2930
= 164 147
* 351 520
+ 18 2933
= 99 2934
= 7 192
imp 2936 80
all 2937
imp 2938 80
v n25
* 184 2940
s 2941
= 120 2942
imp 2943 80
all 2944
imp 2945 80
v n26
* 1 2942
+ 2948 17
= 2947 2949
imp 2950 80
all 2951
imp 2952 80
imp 2953 80
imp 2946 2954
imp 2955 80
s 279
+ 2957 1
= 2958 164
imp 2959 80
all 2960
imp 2961 80
imp 2962 209
= 211 279
imp 2964 80
all 2965
imp 2966 80
= 217 1899
s 1174
= 120 2969
imp 2970 80
all 2971
imp 2972 80
imp 2973 273
all 2974
all 2975
s 2519
* 2977 5
s 2978
= 277 2979
imp 2980 80
all 2981
imp 2982 80
* 1 2979
+ 2984 164
= 17 2985
imp 2986 80
all 2987
imp 2988 80
imp 2989 80
imp 2983 2990
imp 2991 80
imp 2992 80
imp 2976 2993
imp 2994 80
imp 2995 80
imp 233 2996
imp 2997 80
imp 2998 80
all 2999
imp 3000 80
imp 3001 80
all 3002
imp 3003 80
imp 3004 387
imp 3005 80
imp 3006 80
imp 2968 3007
imp 3008 80
imp 3009 80
all 3010
imp 3011 80
imp 3012 80
all 3013
imp 3014 80
imp 3015 80
all 3016
imp 3017 80
imp 3018 80
all 3019
imp 3020 80
imp 2967 3021
imp 3022 80
imp 2963 3023
imp 3024 80
imp 3025 410
imp 3026 80
imp 3027 80
imp 2956 3028
imp 3029 80
imp 3030 80
all 3031
imp 3032 80
imp 3033 80
all 3034
imp 3035 80
imp 3036 440
imp 3037 80
imp 3038 80
imp 183 3039
imp 3040 80
imp 3041 80
all 3042
imp 3043 80
imp 3044 80
all 3045
imp 3046 80
imp 2939 3047
all 3048
imp 3049 80
imp 330 3050
imp 3051 80
imp 3052 80
imp 144 3053
imp 3054 80
imp 3055 80
all 3056
imp 3057 80
imp 3058 80
all 3059
imp 3060 80
* 315 554
s 3062
= 120 3063
imp 3064 80
all 3065
imp 3066 80
* 1 3063
+ 3068 17
= 836 3069
imp 3070 80
all 3071
imp 3072 80
imp 3073 80
imp 3067 3074
imp 3075 80
= 1888 185
imp 3077 80
all 3078
imp 3079 80
imp 3080 209
+ 185 1
= 3082 315
imp 3083 80
all 3084
imp 3085 80
+ 531 98
= 3087 1184
= 120 898
imp 3089 80
all 3090
imp 3091 80
imp 3092 273
all 3093
all 3094
* 1907 5
s 3096
= 314 3097
imp 3098 80
all 3099
imp 3100 80
* 1 3097
+ 3102 147
= 17 3103
imp 3104 80
all 3105
imp 3106 80
imp 3107 80
imp 3101 3108
imp 3109 80
imp 3110 80
imp 3095 3111
imp 3112 80
imp 3113 80
imp 233 3114
imp 3115 80
imp 3116 80
all 3117
imp 3118 80
imp 3119 80
all 3120
imp 3121 80
imp 3122 384
imp 3123 80
imp 3124 80
imp 1935 3125
imp 3126 80
imp 3127 80
imp 3088 3128
imp 3129 80
imp 3130 80
all 3131
imp 3132 80
imp 3133 80
all 3134
imp 3135 80
imp 3136 80
all 3137
imp 3138 80
imp 3139 80
all 3140
imp 3141 80
imp 3086 3142
imp 3143 80
imp 3081 3144
imp 3145 80
imp 3146 410
imp 3147 80
imp 3148 80
imp 3076 3149
imp 3150 80
imp 3151 80
all 3152
imp 3153 80
imp 3154 80
all 3155
imp 3156 80
= 164 8
imp 3158 80
imp 3157 3159
imp 3160 80
imp 3161 80
imp 3061 3162
imp 3163 80
imp 3164 80
all 3165
imp 3166 80
imp 3167 80
all 3168
= 1144 2704
imp 3170 80
all 3171
imp 3172 80
+ 2709 350
= 17 3174
imp 3175 80
all 3176
imp 3177 80
imp 3178 80
imp 3173 3179
imp 3180 80
imp 1183 2578
imp 3182 80
imp 3183 80
all 3184
imp 3185 80
imp 3186 80
all 3187
imp 3188 80
imp 3189 440
imp 3190 80
imp 3191 80
imp 183 3192
imp 3193 80
imp 3194 80
all 3195
imp 3196 80
imp 3197 80
all 3198
imp 3199 80
imp 2721 3200
all 3201
imp 3202 80
imp 3181 3203
imp 3204 80
imp 3205 80
imp 144 3206
imp 3207 80
imp 3208 80
all 3209
imp 3210 80
imp 3211 80
all 3212
imp 3213 80
s 203
* 3215 5
s 3216
= 146 3217
imp 3218 80
all 3219
imp 3220 80
* 1 3217
+ 3222 98
= 17 3223
imp 3224 80
all 3225
imp 3226 80
imp 3227 80
imp 3221 3228
imp 3229 80
= 7 315
imp 3231 80
all 3232
imp 3233 80
* 184 1174
s 3235
= 120 3236
imp 3237 80
all 3238
imp 3239 80
* 1 3236
+ 3241 17
= 2940 3242
imp 3243 80
all 3244
imp 3245 80
imp 3246 80
imp 3240 3247
imp 3248 80
imp 3249 2828
imp 3250 80
imp 3251 80
all 3252
imp 3253 80
imp 3254 80
all 3255
imp 3256 80
imp 3257 440
imp 3258 80
imp 3259 80
imp 183 3260
imp 3261 80
imp 3262 80
all 3263
imp 3264 80
imp 3265 80
all 3266
imp 3267 80
imp 3234 3268
all 3269
imp 3270 80
imp 3230 3271
imp 3272 80
imp 3273 80
imp 144 3274
imp 3275 80
imp 3276 80
all 3277
imp 3278 80
imp 3279 80
all 3280
imp 3281 80
= 7 218
imp 3283 80
all 3284
imp 3285 80
* 184 2947
s 3287
= 120 3288
imp 3289 80
all 3290
imp 3291 80
v n27
* 1 3288
+ 3294 17
= 3293 3295
imp 3296 80
all 3297
imp 3298 80
imp 3299 80
imp 3292 3300
imp 3301 80
+ 1908 1
= 3303 164
imp 3304 80
all 3305
imp 3306 80
imp 3307 209
= 211 1907
imp 3309 80
all 3310
imp 3311 80
= 217 1204
s 2940
= 120 3314
imp 3315 80
all 3316
imp 3317 80
imp 3318 273
all 3319
all 3320
s 2769
* 3322 5
s 3323
= 277 3324
imp 3325 80
all 3326
imp 3327 80
* 1 3324
+ 3329 164
= 17 3330
imp 3331 80
all 3332
imp 3333 80
imp 3334 80
imp 3328 3335
imp 3336 80
imp 3337 80
imp 3321 3338
imp 3339 80
imp 3340 80
imp 233 3341
imp 3342 80
imp 3343 80
all 3344
imp 3345 80
imp 3346 80
all 3347
imp 3348 80
imp 3349 387
imp 3350 80
imp 3351 80
imp 3313 3352
imp 3353 80
imp 3354 80
all 3355
imp 3356 80
imp 3357 80
all 3358
imp 3359 80
imp 3360 80
all 3361
imp 3362 80
imp 3363 80
all 3364
imp 3365 80
imp 3312 3366
imp 3367 80
imp 3308 3368
imp 3369 80
imp 3370 410
imp 3371 80
imp 3372 80
imp 3302 3373
imp 3374 80
imp 3375 80
all 3376
imp 3377 80
imp 3378 80
all 3379
imp 3380 80
imp 3381 440
imp 3382 80
imp 3383 80
imp 183 3384
imp 3385 80
imp 3386 80
all 3387
imp 3388 80
imp 3389 80
all 3390
imp 3391 80
imp 3286 3392
all 3393
imp 3394 80
imp 733 3395
imp 3396 80
imp 3397 80
imp 144 3398
imp 3399 80
imp 3400 80
all 3401
imp 3402 80
imp 3403 80
all 3404
imp 3405 80
* 541 836
s 3407
= 120 3408
imp 3409 80
all 3410
imp 3411 80
* 1 3408
+ 3413 17
= 843 3414
imp 3415 80
all 3416
imp 3417 80
imp 3418 80
imp 3412 3419
imp 3420 80
= 1996 192
imp 3422 80
all 3423
imp 3424 80
imp 3425 209
+ 192 1
= 3427 541
imp 3428 80
all 3429
imp 3430 80
+ 552 98
= 3432 1629
= 314 564
imp 3434 80
all 3435
imp 3436 80
+ 569 147
= 17 3438
imp 3439 80
all 3440
imp 3441 80
imp 3442 80
imp 3437 3443
imp 3444 80
imp 3445 80
imp 561 3446
imp 3447 80
imp 3448 80
imp 233 3449
imp 3450 80
imp 3451 80
all 3452
imp 3453 80
imp 3454 80
all 3455
imp 3456 80
imp 3457 384
imp 3458 80
imp 3459 80
imp 2041 3460
imp 3461 80
imp 3462 80
imp 3433 3463
imp 3464 80
imp 3465 80
all 3466
imp 3467 80
imp 3468 80
all 3469
imp 3470 80
imp 3471 80
all 3472
imp 3473 80
imp 3474 80
all 3475
imp 3476 80
imp 3431 3477
imp 3478 80
imp 3426 3479
imp 3480 80
imp 3481 410
imp 3482 80
imp 3483 80
imp 3421 3484
imp 3485 80
imp 3486 80
all 3487
imp 3488 80
imp 3489 80
all 3490
imp 3491 80
imp 3492 782
imp 3493 80
imp 3494 80
imp 3406 3495
imp 3496 80
imp 3497 80
all 3498
imp 3499 80
imp 3500 80
all 3501
imp 3502 80
imp 3282 3503
imp 493 3047
all 3505
imp 3506 80
imp 489 3507
imp 3508 80
imp 3509 80
imp 144 3510
imp 3511 80
imp 3512 80
all 3513
imp 3514 80
imp 3515 80
all 3516
imp 3517 80
* 184 3293
s 3519
= 120 3520
imp 3521 80
all 3522
imp 3523 80
v n28
* 1 3520
+ 3526 17
= 3525 3527
imp 3528 80
all 3529
imp 3530 80
imp 3531 80
imp 3524 3532
imp 3533 80
+ 2014 1
= 3535 164
imp 3536 80
all 3537
imp 3538 80
imp 3539 209
= 211 562
imp 3541 80
all 3542
imp 3543 80
= 217 2273
s 2947
= 120 3546
imp 3547 80
all 3548
imp 3549 80
imp 3550 273
all 3551
all 3552
s 2969
* 3554 5
s 3555
= 277 3556
imp 3557 80
all 3558
imp 3559 80
* 1 3556
+ 3561 164
= 17 3562
imp 3563 80
all 3564
imp 3565 80
imp 3566 80
imp 3560 3567
imp 3568 80
imp 3569 80
imp 3553 3570
imp 3571 80
imp 3572 80
imp 233 3573
imp 3574 80
imp 3575 80
all 3576
imp 3577 80
imp 3578 80
all 3579
imp 3580 80
imp 3581 387
imp 3582 80
imp 3583 80
imp 3545 3584
imp 3585 80
imp 3586 80
all 3587
imp 3588 80
imp 3589 80
all 3590
imp 3591 80
imp 3592 80
all 3593
imp 3594 80
imp 3595 80
all 3596
imp 3597 80
imp 3544 3598
imp 3599 80
imp 3540 3600
imp 3601 80
imp 3602 410
imp 3603 80
imp 3604 80
imp 3534 3605
imp 3606 80
imp 3607 80
all 3608
imp 3609 80
imp 3610 80
all 3611
imp 3612 80
imp 3613 440
imp 3614 80
imp 3615 80
imp 183 3616
imp 3617 80
imp 3618 80
all 3619
imp 3620 80
imp 3621 80
all 3622
imp 3623 80
imp 524 3624
all 3625
imp 3626 80
imp 519 3627
imp 3628 80
imp 3629 80
imp 144 3630
imp 3631 80
imp 3632 80
all 3633
imp 3634 80
imp 3635 80
all 3636
imp 3637 80
* 351 843
s 3639
= 120 3640
imp 3641 80
all 3642
imp 3643 80
* 1 3640
+ 3645 17
= 1167 3646
imp 3647 80
all 3648
imp 3649 80
imp 3650 80
imp 3644 3651
imp 3652 80
= 2262 350
imp 3654 80
all 3655
imp 3656 80
imp 3657 209
= 670 684
imp 3659 80
all 3660
imp 3661 80
= 675 279
imp 2308 748
imp 3664 80
imp 3665 80
imp 3663 3666
imp 3667 80
imp 3668 80
all 3669
imp 3670 80
imp 3671 80
all 3672
imp 3673 80
imp 3674 80
all 3675
imp 3676 80
imp 3677 80
all 3678
imp 3679 80
imp 3662 3680
imp 3681 80
imp 3658 3682
imp 3683 80
imp 3684 410
imp 3685 80
imp 3686 80
imp 3653 3687
imp 3688 80
imp 3689 80
all 3690
imp 3691 80
imp 3692 80
all 3693
imp 3694 80
imp 3695 782
imp 3696 80
imp 3697 80
imp 3638 3698
imp 3699 80
imp 3700 80
all 3701
imp 3702 80
imp 3703 80
all 3704
imp 3705 80
imp 3518 3706
all 3707
imp 3302 413
imp 3709 80
imp 3710 80
all 3711
imp 3712 80
imp 3713 80
all 3714
imp 3715 80
imp 3716 440
imp 3717 80
imp 3718 80
imp 183 3719
imp 3720 80
imp 3721 80
all 3722
imp 3723 80
imp 3724 80
all 3725
imp 3726 80
imp 493 3727
all 3728
imp 3729 80
imp 489 3730
imp 3731 80
imp 3732 80
imp 144 3733
imp 3734 80
imp 3735 80
all 3736
imp 3737 80
imp 3738 80
all 3739
imp 3740 80
* 184 3525
s 3742
= 120 3743
imp 3744 80
all 3745
imp 3746 80
v n29
* 1 3743
+ 3749 17
= 3748 3750
imp 3751 80
all 3752
imp 3753 80
imp 3754 80
imp 3747 3755
imp 3756 80
imp 3757 613
imp 3758 80
imp 3759 80
all 3760
imp 3761 80
imp 3762 80
all 3763
imp 3764 80
imp 3765 440
imp 3766 80
imp 3767 80
imp 183 3768
imp 3769 80
imp 3770 80
all 3771
imp 3772 80
imp 3773 80
all 3774
imp 3775 80
imp 524 3776
all 3777
imp 3778 80
imp 519 3779
imp 3780 80
imp 3781 80
imp 144 3782
imp 3783 80
imp 3784 80
all 3785
imp 3786 80
imp 3787 80
all 3788
imp 3789 80
* 351 1167
s 3791
= 120 3792
imp 3793 80
all 3794
imp 3795 80
* 1 3792
+ 3797 17
= 1174 3798
imp 3799 80
all 3800
imp 3801 80
imp 3802 80
imp 3796 3803
imp 3804 80
imp 3805 772
imp 3806 80
imp 3807 80
all 3808
imp 3809 80
imp 3810 80
all 3811
imp 3812 80
imp 3813 782
imp 3814 80
imp 3815 80
imp 3790 3816
imp 3817 80
imp 3818 80
all 3819
imp 3820 80
imp 3821 80
all 3822
imp 3823 80
imp 3741 3824
all 3825
all 3826
= 3525 194
imp 3828 80
all 3829
imp 3830 80
imp 3831 80
imp 191 3832
imp 3833 80
imp 3834 413
imp 3835 80
imp 3836 80
all 3837
imp 3838 80
imp 3839 80
all 3840
imp 3841 80
imp 3842 440
imp 3843 80
imp 3844 80
imp 183 3845
imp 3846 80
imp 3847 80
all 3848
imp 3849 80
imp 3850 80
all 3851
imp 3852 80
imp 493 3853
all 3854
imp 3855 80
imp 489 3856
imp 3857 80
imp 3858 80
imp 144 3859
imp 3860 80
imp 3861 80
all 3862
imp 3863 80
imp 3864 80
all 3865
imp 3866 80
v n30
= 3868 533
imp 3869 80
all 3870
imp 3871 80
imp 3872 80
imp 530 3873
imp 3874 80
imp 3875 613
imp 3876 80
imp 3877 80
all 3878
imp 3879 80
imp 3880 80
all 3881
imp 3882 80
imp 3883 440
imp 3884 80
imp 3885 80
imp 183 3886
imp 3887 80
imp 3888 80
all 3889
imp 3890 80
imp 3891 80
all 3892
imp 3893 80
imp 524 3894
all 3895
imp 3896 80
imp 519 3897
imp 3898 80
imp 3899 80
imp 144 3900
imp 3901 80
imp 3902 80
all 3903
imp 3904 80
imp 3905 80
all 3906
imp 3907 80
= 2940 655
imp 3909 80
all 3910
imp 3911 80
imp 3912 80
imp 652 3913
imp 3914 80
imp 3915 772
imp 3916 80
imp 3917 80
all 3918
imp 3919 80
imp 3920 80
all 3921
imp 3922 80
imp 3923 782
imp 3924 80
imp 3925 80
imp 3908 3926
imp 3927 80
imp 3928 80
all 3929
imp 3930 80
imp 3931 80
all 3932
imp 3933 80
imp 3867 3934
all 3935
all 3936
all 3937
mp 799 2199 2199
spec 798 278 3939
spec 3938 552 3940
spec 3827 351 3941
spec 3708 350 3942
spec 3504 98 3943
mp 3214 3944 2199
= 350 164
= 520 350
= 314 686
imp 3948 80
all 3949
imp 3950 80
+ 691 147
= 17 3952
imp 3953 80
all 3954
imp 3955 80
imp 3956 80
imp 3951 3957
imp 3958 80
= 7 531
imp 3960 80
all 3961
imp 3962 80
imp 2956 3605
imp 3964 80
imp 3965 80
all 3966
imp 3967 80
imp 3968 80
all 3969
imp 3970 80
imp 3971 440
imp 3972 80
imp 3973 80
imp 183 3974
imp 3975 80
imp 3976 80
all 3977
imp 3978 80
imp 3979 80
all 3980
imp 3981 80
imp 3963 3982
all 3983
imp 3984 80
imp 3959 3985
imp 3986 80
imp 3987 80
imp 144 3988
imp 3989 80
imp 3990 80
all 3991
imp 3992 80
imp 3993 80
all 3994
imp 3995 80
* 684 554
s 3997
= 120 3998
imp 3999 80
all 4000
imp 4001 80
* 1 3998
+ 4003 17
= 836 4004
imp 4005 80
all 4006
imp 4007 80
imp 4008 80
imp 4002 4009
imp 4010 80
= 2262 218
imp 4012 80
all 4013
imp 4014 80
imp 4015 209
+ 218 1
= 4017 684
imp 4018 80
all 4019
imp 4020 80
+ 278 98
= 4022 279
= 120 836
imp 4024 80
all 4025
imp 4026 80
imp 4027 273
all 4028
all 4029
* 1899 5
s 4031
= 314 4032
imp 4033 80
all 4034
imp 4035 80
* 1 4032
+ 4037 147
= 17 4038
imp 4039 80
all 4040
imp 4041 80
imp 4042 80
imp 4036 4043
imp 4044 80
imp 4045 80
imp 4030 4046
imp 4047 80
imp 4048 80
imp 233 4049
imp 4050 80
imp 4051 80
all 4052
imp 4053 80
imp 4054 80
all 4055
imp 4056 80
imp 4057 384
imp 4058 80
imp 4059 80
imp 2308 4060
imp 4061 80
imp 4062 80
imp 4023 4063
imp 4064 80
imp 4065 80
all 4066
imp 4067 80
imp 4068 80
all 4069
imp 4070 80
imp 4071 80
all 4072
imp 4073 80
imp 4074 80
all 4075
imp 4076 80
imp 4021 4077
imp 4078 80
imp 4016 4079
imp 4080 80
imp 4081 410
imp 4082 80
imp 4083 80
imp 4011 4084
imp 4085 80
imp 4086 80
all 4087
imp 4088 80
imp 4089 80
all 4090
imp 4091 80
= 350 8
imp 4093 80
imp 4092 4094
imp 4095 80
imp 4096 80
imp 3996 4097
imp 4098 80
imp 4099 80
all 4100
imp 4101 80
imp 4102 80
all 4103
* 1887 5
s 4105
= 664 4106
imp 4107 80
all 4108
imp 4109 80
* 1 4106
+ 4111 520
= 17 4112
imp 4113 80
all 4114
imp 4115 80
imp 4116 80
imp 4110 4117
imp 4118 80
= 7 541
imp 4120 80
all 4121
imp 4122 80
imp 1183 3028
imp 4124 80
imp 4125 80
all 4126
imp 4127 80
imp 4128 80
all 4129
imp 4130 80
imp 4131 440
imp 4132 80
imp 4133 80
imp 183 4134
imp 4135 80
imp 4136 80
all 4137
imp 4138 80
imp 4139 80
all 4140
imp 4141 80
imp 4123 4142
all 4143
imp 4144 80
imp 4119 4145
imp 4146 80
imp 4147 80
imp 144 4148
imp 4149 80
imp 4150 80
all 4151
imp 4152 80
imp 4153 80
all 4154
imp 4155 80
* 1995 5
s 4157
= 146 4158
imp 4159 80
all 4160
imp 4161 80
* 1 4158
+ 4163 98
= 17 4164
imp 4165 80
all 4166
imp 4167 80
imp 4168 80
imp 4162 4169
imp 4170 80
= 7 684
imp 4172 80
all 4173
imp 4174 80
imp 3249 3373
imp 4176 80
imp 4177 80
all 4178
imp 4179 80
imp 4180 80
all 4181
imp 4182 80
imp 4183 440
imp 4184 80
imp 4185 80
imp 183 4186
imp 4187 80
imp 4188 80
all 4189
imp 4190 80
imp 4191 80
all 4192
imp 4193 80
imp 4175 4194
all 4195
imp 4196 80
imp 4171 4197
imp 4198 80
imp 4199 80
imp 144 4200
imp 4201 80
imp 4202 80
all 4203
imp 4204 80
imp 4205 80
all 4206
imp 4207 80
* 1184 5
s 4209
= 314 4210
imp 4211 80
all 4212
imp 4213 80
* 1 4210
+ 4215 147
= 17 4216
imp 4217 80
all 4218
imp 4219 80
imp 4220 80
imp 4214 4221
imp 4222 80
= 7 552
imp 4224 80
all 4225
imp 4226 80
+ 2281 1
= 4228 164
imp 4229 80
all 4230
imp 4231 80
imp 4232 209
= 211 1899
imp 4234 80
all 4235
imp 4236 80
= 217 2519
s 3293
= 120 4239
imp 4240 80
all 4241
imp 4242 80
imp 4243 273
all 4244
all 4245
s 3314
* 4247 5
s 4248
= 277 4249
imp 4250 80
all 4251
imp 4252 80
* 1 4249
+ 4254 164
= 17 4255
imp 4256 80
all 4257
imp 4258 80
imp 4259 80
imp 4253 4260
imp 4261 80
imp 4262 80
imp 4246 4263
imp 4264 80
imp 4265 80
imp 233 4266
imp 4267 80
imp 4268 80
all 4269
imp 4270 80
imp 4271 80
all 4272
imp 4273 80
imp 4274 387
imp 4275 80
imp 4276 80
imp 4238 4277
imp 4278 80
imp 4279 80
all 4280
imp 4281 80
imp 4282 80
all 4283
imp 4284 80
imp 4285 80
all 4286
imp 4287 80
imp 4288 80
all 4289
imp 4290 80
imp 4237 4291
imp 4292 80
imp 4233 4293
imp 4294 80
imp 4295 410
imp 4296 80
imp 4297 80
imp 3302 4298
imp 4299 80
imp 4300 80
all 4301
imp 4302 80
imp 4303 80
all 4304
imp 4305 80
imp 4306 440
imp 4307 80
imp 4308 80
imp 183 4309
imp 4310 80
imp 4311 80
all 4312
imp 4313 80
imp 4314 80
all 4315
imp 4316 80
imp 4227 4317
all 4318
imp 4319 80
imp 4223 4320
imp 4321 80
imp 4322 80
imp 144 4323
imp 4324 80
imp 4325 80
all 4326
imp 4327 80
imp 4328 80
all 4329
imp 4330 80
* 1184 836
s 4332
= 120 4333
imp 4334 80
all 4335
imp 4336 80
* 1 4333
+ 4338 17
= 843 4339
imp 4340 80
all 4341
imp 4342 80
imp 4343 80
imp 4337 4344
imp 4345 80
= 2508 531
imp 4347 80
all 4348
imp 4349 80
imp 4350 209
+ 531 1
= 4352 1184
imp 4353 80
all 4354
imp 4355 80
+ 1195 98
= 4357 1907
= 314 1206
imp 4359 80
all 4360
imp 4361 80
+ 1211 147
= 17 4363
imp 4364 80
all 4365
imp 4366 80
imp 4367 80
imp 4362 4368
imp 4369 80
imp 4370 80
imp 1203 4371
imp 4372 80
imp 4373 80
imp 233 4374
imp 4375 80
imp 4376 80
all 4377
imp 4378 80
imp 4379 80
all 4380
imp 4381 80
imp 4382 384
imp 4383 80
imp 4384 80
imp 2554 4385
imp 4386 80
imp 4387 80
imp 4358 4388
imp 4389 80
imp 4390 80
all 4391
imp 4392 80
imp 4393 80
all 4394
imp 4395 80
imp 4396 80
all 4397
imp 4398 80
imp 4399 80
all 4400
imp 4401 80
imp 4356 4402
imp 4403 80
imp 4351 4404
imp 4405 80
imp 4406 410
imp 4407 80
imp 4408 80
imp 4346 4409
imp 4410 80
imp 4411 80
all 4412
imp 4413 80
imp 4414 80
all 4415
imp 4416 80
imp 4417 782
imp 4418 80
imp 4419 80
imp 4331 4420
imp 4421 80
imp 4422 80
all 4423
imp 4424 80
imp 4425 80
all 4426
imp 4427 80
imp 4208 4428
imp 493 3982
all 4430
imp 4431 80
imp 489 4432
imp 4433 80
imp 4434 80
imp 144 4435
imp 4436 80
imp 4437 80
all 4438
imp 4439 80
imp 4440 80
all 4441
imp 4442 80
+ 2527 1
= 4444 164
imp 4445 80
all 4446
imp 4447 80
imp 4448 209
= 211 1204
imp 4450 80
all 4451
imp 4452 80
= 217 2769
s 3525
= 120 4455
imp 4456 80
all 4457
imp 4458 80
imp 4459 273
all 4460
all 4461
s 3546
* 4463 5
s 4464
= 277 4465
imp 4466 80
all 4467
imp 4468 80
* 1 4465
+ 4470 164
= 17 4471
imp 4472 80
all 4473
imp 4474 80
imp 4475 80
imp 4469 4476
imp 4477 80
imp 4478 80
imp 4462 4479
imp 4480 80
imp 4481 80
imp 233 4482
imp 4483 80
imp 4484 80
all 4485
imp 4486 80
imp 4487 80
all 4488
imp 4489 80
imp 4490 387
imp 4491 80
imp 4492 80
imp 4454 4493
imp 4494 80
imp 4495 80
all 4496
imp 4497 80
imp 4498 80
all 4499
imp 4500 80
imp 4501 80
all 4502
imp 4503 80
imp 4504 80
all 4505
imp 4506 80
imp 4453 4507
imp 4508 80
imp 4449 4509
imp 4510 80
imp 4511 410
imp 4512 80
imp 4513 80
imp 3534 4514
imp 4515 80
imp 4516 80
all 4517
imp 4518 80
imp 4519 80
all 4520
imp 4521 80
imp 4522 440
imp 4523 80
imp 4524 80
imp 183 4525
imp 4526 80
imp 4527 80
all 4528
imp 4529 80
imp 4530 80
all 4531
imp 4532 80
imp 524 4533
all 4534
imp 4535 80
imp 519 4536
imp 4537 80
imp 4538 80
imp 144 4539
imp 4540 80
imp 4541 80
all 4542
imp 4543 80
imp 4544 80
all 4545
imp 4546 80
= 2758 350
imp 4548 80
all 4549
imp 4550 80
imp 4551 209
= 670 1629
imp 4553 80
all 4554
imp 4555 80
= 675 562
imp 2804 748
imp 4558 80
imp 4559 80
imp 4557 4560
imp 4561 80
imp 4562 80
all 4563
imp 4564 80
imp 4565 80
all 4566
imp 4567 80
imp 4568 80
all 4569
imp 4570 80
imp 4571 80
all 4572
imp 4573 80
imp 4556 4574
imp 4575 80
imp 4552 4576
imp 4577 80
imp 4578 410
imp 4579 80
imp 4580 80
imp 3653 4581
imp 4582 80
imp 4583 80
all 4584
imp 4585 80
imp 4586 80
all 4587
imp 4588 80
imp 4589 782
imp 4590 80
imp 4591 80
imp 4547 4592
imp 4593 80
imp 4594 80
all 4595
imp 4596 80
imp 4597 80
all 4598
imp 4599 80
imp 4443 4600
all 4601
spec 3827 2221 3941
spec 4602 216 4603
spec 4429 147 4604
mp 4156 4605 2199
= 216 520
= 653 216
= 7 278
imp 4609 80
all 4610
imp 4611 80
imp 2956 4514
imp 4613 80
imp 4614 80
all 4615
imp 4616 80
imp 4617 80
all 4618
imp 4619 80
imp 4620 440
imp 4621 80
imp 4622 80
imp 183 4623
imp 4624 80
imp 4625 80
all 4626
imp 4627 80
imp 4628 80
all 4629
imp 4630 80
imp 4612 4631
all 4632
imp 4633 80
imp 1644 4634
imp 4635 80
imp 4636 80
imp 144 4637
imp 4638 80
imp 4639 80
all 4640
imp 4641 80
imp 4642 80
all 4643
imp 4644 80
* 1629 554
s 4646
= 120 4647
imp 4648 80
all 4649
imp 4650 80
* 1 4647
+ 4652 17
= 836 4653
imp 4654 80
all 4655
imp 4656 80
imp 4657 80
imp 4651 4658
imp 4659 80
= 2758 552
imp 4661 80
all 4662
imp 4663 80
imp 4664 209
+ 552 1
= 4666 1629
imp 4667 80
all 4668
imp 4669 80
+ 234 98
= 4671 562
= 120 1167
imp 4673 80
all 4674
imp 4675 80
imp 4676 273
all 4677
all 4678
* 2273 5
s 4680
= 314 4681
imp 4682 80
all 4683
imp 4684 80
* 1 4681
+ 4686 147
= 17 4687
imp 4688 80
all 4689
imp 4690 80
imp 4691 80
imp 4685 4692
imp 4693 80
imp 4694 80
imp 4679 4695
imp 4696 80
imp 4697 80
imp 233 4698
imp 4699 80
imp 4700 80
all 4701
imp 4702 80
imp 4703 80
all 4704
imp 4705 80
imp 4706 384
imp 4707 80
imp 4708 80
imp 2804 4709
imp 4710 80
imp 4711 80
imp 4672 4712
imp 4713 80
imp 4714 80
all 4715
imp 4716 80
imp 4717 80
all 4718
imp 4719 80
imp 4720 80
all 4721
imp 4722 80
imp 4723 80
all 4724
imp 4725 80
imp 4670 4726
imp 4727 80
imp 4665 4728
imp 4729 80
imp 4730 410
imp 4731 80
imp 4732 80
imp 4660 4733
imp 4734 80
imp 4735 80
all 4736
imp 4737 80
imp 4738 80
all 4739
imp 4740 80
= 520 8
imp 4742 80
imp 4741 4743
imp 4744 80
imp 4745 80
imp 4645 4746
imp 4747 80
imp 4748 80
all 4749
imp 4750 80
imp 4751 80
all 4752
+ 2221 1
* 2261 5
s 4755
= 4754 4756
imp 4757 80
all 4758
imp 4759 80
* 1 4756
+ 4761 216
= 17 4762
imp 4763 80
all 4764
imp 4765 80
imp 4766 80
imp 4760 4767
imp 4768 80
= 7 1184
imp 4770 80
all 4771
imp 4772 80
imp 1183 3605
imp 4774 80
imp 4775 80
all 4776
imp 4777 80
imp 4778 80
all 4779
imp 4780 80
imp 4781 440
imp 4782 80
imp 4783 80
imp 183 4784
imp 4785 80
imp 4786 80
all 4787
imp 4788 80
imp 4789 80
all 4790
imp 4791 80
imp 4773 4792
all 4793
imp 4794 80
imp 4769 4795
imp 4796 80
imp 4797 80
imp 144 4798
imp 4799 80
imp 4800 80
all 4801
imp 4802 80
imp 4803 80
all 4804
imp 4805 80
* 2507 5
s 4807
= 146 4808
imp 4809 80
all 4810
imp 4811 80
* 1 4808
+ 4813 98
= 17 4814
imp 4815 80
all 4816
imp 4817 80
imp 4818 80
imp 4812 4819
imp 4820 80
= 7 1629
imp 4822 80
all 4823
imp 4824 80
imp 3249 4298
imp 4826 80
imp 4827 80
all 4828
imp 4829 80
imp 4830 80
all 4831
imp 4832 80
imp 4833 440
imp 4834 80
imp 4835 80
imp 183 4836
imp 4837 80
imp 4838 80
all 4839
imp 4840 80
imp 4841 80
all 4842
imp 4843 80
imp 4825 4844
all 4845
imp 4846 80
imp 4821 4847
imp 4848 80
imp 4849 80
imp 144 4850
imp 4851 80
imp 4852 80
all 4853
imp 4854 80
imp 4855 80
all 4856
imp 4857 80
= 314 281
imp 4859 80
all 4860
imp 4861 80
+ 286 147
= 17 4863
imp 4864 80
all 4865
imp 4866 80
imp 4867 80
imp 4862 4868
imp 4869 80
= 7 1195
imp 4871 80
all 4872
imp 4873 80
+ 2777 1
= 4875 164
imp 4876 80
all 4877
imp 4878 80
imp 4879 209
= 211 2273
imp 4881 80
all 4882
imp 4883 80
= 217 2969
s 3748
= 120 4886
imp 4887 80
all 4888
imp 4889 80
imp 4890 273
all 4891
all 4892
s 4239
* 4894 5
s 4895
= 277 4896
imp 4897 80
all 4898
imp 4899 80
* 1 4896
+ 4901 164
= 17 4902
imp 4903 80
all 4904
imp 4905 80
imp 4906 80
imp 4900 4907
imp 4908 80
imp 4909 80
imp 4893 4910
imp 4911 80
imp 4912 80
imp 233 4913
imp 4914 80
imp 4915 80
all 4916
imp 4917 80
imp 4918 80
all 4919
imp 4920 80
imp 4921 387
imp 4922 80
imp 4923 80
imp 4885 4924
imp 4925 80
imp 4926 80
all 4927
imp 4928 80
imp 4929 80
all 4930
imp 4931 80
imp 4932 80
all 4933
imp 4934 80
imp 4935 80
all 4936
imp 4937 80
imp 4884 4938
imp 4939 80
imp 4880 4940
imp 4941 80
imp 4942 410
imp 4943 80
imp 4944 80
imp 3302 4945
imp 4946 80
imp 4947 80
all 4948
imp 4949 80
imp 4950 80
all 4951
imp 4952 80
imp 4953 440
imp 4954 80
imp 4955 80
imp 183 4956
imp 4957 80
imp 4958 80
all 4959
imp 4960 80
imp 4961 80
all 4962
imp 4963 80
imp 4874 4964
all 4965
imp 4966 80
imp 4870 4967
imp 4968 80
imp 4969 80
imp 144 4970
imp 4971 80
imp 4972 80
all 4973
imp 4974 80
imp 4975 80
all 4976
imp 4977 80
* 279 836
s 4979
= 120 4980
imp 4981 80
all 4982
imp 4983 80
* 1 4980
+ 4985 17
= 843 4986
imp 4987 80
all 4988
imp 4989 80
imp 4990 80
imp 4984 4991
imp 4992 80
= 2958 278
imp 4994 80
all 4995
imp 4996 80
imp 4997 209
+ 278 1
= 4999 279
imp 5000 80
all 5001
imp 5002 80
+ 898 98
= 5004 1899
= 120 1174
imp 5006 80
all 5007
imp 5008 80
imp 5009 273
all 5010
all 5011
* 2519 5
s 5013
= 314 5014
imp 5015 80
all 5016
imp 5017 80
* 1 5014
+ 5019 147
= 17 5020
imp 5021 80
all 5022
imp 5023 80
imp 5024 80
imp 5018 5025
imp 5026 80
imp 5027 80
imp 5012 5028
imp 5029 80
imp 5030 80
imp 233 5031
imp 5032 80
imp 5033 80
all 5034
imp 5035 80
imp 5036 80
all 5037
imp 5038 80
imp 5039 384
imp 5040 80
imp 5041 80
imp 3004 5042
imp 5043 80
imp 5044 80
imp 5005 5045
imp 5046 80
imp 5047 80
all 5048
imp 5049 80
imp 5050 80
all 5051
imp 5052 80
imp 5053 80
all 5054
imp 5055 80
imp 5056 80
all 5057
imp 5058 80
imp 5003 5059
imp 5060 80
imp 4998 5061
imp 5062 80
imp 5063 410
imp 5064 80
imp 5065 80
imp 4993 5066
imp 5067 80
imp 5068 80
all 5069
imp 5070 80
imp 5071 80
all 5072
imp 5073 80
imp 5074 782
imp 5075 80
imp 5076 80
imp 4978 5077
imp 5078 80
imp 5079 80
all 5080
imp 5081 80
imp 5082 80
all 5083
imp 5084 80
imp 4858 5085
imp 493 4631
all 5087
imp 5088 80
imp 489 5089
imp 5090 80
imp 5091 80
imp 144 5092
imp 5093 80
imp 5094 80
all 5095
imp 5096 80
imp 5097 80
all 5098
imp 5099 80
+ 2977 1
= 5101 164
imp 5102 80
all 5103
imp 5104 80
imp 5105 209
= 211 2519
imp 5107 80
all 5108
imp 5109 80
= 217 3314
s 3868
= 120 5112
imp 5113 80
all 5114
imp 5115 80
imp 5116 273
all 5117
all 5118
s 4455
* 5120 5
s 5121
= 277 5122
imp 5123 80
all 5124
imp 5125 80
* 1 5122
+ 5127 164
= 17 5128
imp 5129 80
all 5130
imp 5131 80
imp 5132 80
imp 5126 5133
imp 5134 80
imp 5135 80
imp 5119 5136
imp 5137 80
imp 5138 80
imp 233 5139
imp 5140 80
imp 5141 80
all 5142
imp 5143 80
imp 5144 80
all 5145
imp 5146 80
imp 5147 387
imp 5148 80
imp 5149 80
imp 5111 5150
imp 5151 80
imp 5152 80
all 5153
imp 5154 80
imp 5155 80
all 5156
imp 5157 80
imp 5158 80
all 5159
imp 5160 80
imp 5161 80
all 5162
imp 5163 80
imp 5110 5164
imp 5165 80
imp 5106 5166
imp 5167 80
imp 5168 410
imp 5169 80
imp 5170 80
imp 3534 5171
imp 5172 80
imp 5173 80
all 5174
imp 5175 80
imp 5176 80
all 5177
imp 5178 80
imp 5179 440
imp 5180 80
imp 5181 80
imp 183 5182
imp 5183 80
imp 5184 80
all 5185
imp 5186 80
imp 5187 80
all 5188
imp 5189 80
imp 524 5190
all 5191
imp 5192 80
imp 519 5193
imp 5194 80
imp 5195 80
imp 144 5196
imp 5197 80
imp 5198 80
all 5199
imp 5200 80
imp 5201 80
all 5202
imp 5203 80
= 3303 350
imp 5205 80
all 5206
imp 5207 80
imp 5208 209
= 670 1907
imp 5210 80
all 5211
imp 5212 80
= 675 1204
imp 3349 748
imp 5215 80
imp 5216 80
imp 5214 5217
imp 5218 80
imp 5219 80
all 5220
imp 5221 80
imp 5222 80
all 5223
imp 5224 80
imp 5225 80
all 5226
imp 5227 80
imp 5228 80
all 5229
imp 5230 80
imp 5213 5231
imp 5232 80
imp 5209 5233
imp 5234 80
imp 5235 410
imp 5236 80
imp 5237 80
imp 3653 5238
imp 5239 80
imp 5240 80
all 5241
imp 5242 80
imp 5243 80
all 5244
imp 5245 80
imp 5246 782
imp 5247 80
imp 5248 80
imp 5204 5249
imp 5250 80
imp 5251 80
all 5252
imp 5253 80
imp 5254 80
all 5255
imp 5256 80
imp 5100 5257
all 5258
spec 3827 203 3941
spec 5259 202 5260
spec 5086 164 5261
mp 4806 5262 2199
= 202 653
= 185 202
= 7 234
imp 5266 80
all 5267
imp 5268 80
imp 2956 5171
imp 5270 80
imp 5271 80
all 5272
imp 5273 80
imp 5274 80
all 5275
imp 5276 80
imp 5277 440
imp 5278 80
imp 5279 80
imp 183 5280
imp 5281 80
imp 5282 80
all 5283
imp 5284 80
imp 5285 80
all 5286
imp 5287 80
imp 5269 5288
all 5289
imp 5290 80
imp 3110 5291
imp 5292 80
imp 5293 80
imp 144 5294
imp 5295 80
imp 5296 80
all 5297
imp 5298 80
imp 5299 80
all 5300
imp 5301 80
* 1907 554
s 5303
= 120 5304
imp 5305 80
all 5306
imp 5307 80
* 1 5304
+ 5309 17
= 836 5310
imp 5311 80
all 5312
imp 5313 80
imp 5314 80
imp 5308 5315
imp 5316 80
= 3303 1195
imp 5318 80
all 5319
imp 5320 80
imp 5321 209
+ 1195 1
= 5323 1907
imp 5324 80
all 5325
imp 5326 80
+ 554 98
= 5328 1204
= 120 2940
imp 5330 80
all 5331
imp 5332 80
imp 5333 273
all 5334
all 5335
* 2769 5
s 5337
= 314 5338
imp 5339 80
all 5340
imp 5341 80
* 1 5338
+ 5343 147
= 17 5344
imp 5345 80
all 5346
imp 5347 80
imp 5348 80
imp 5342 5349
imp 5350 80
imp 5351 80
imp 5336 5352
imp 5353 80
imp 5354 80
imp 233 5355
imp 5356 80
imp 5357 80
all 5358
imp 5359 80
imp 5360 80
all 5361
imp 5362 80
imp 5363 384
imp 5364 80
imp 5365 80
imp 3349 5366
imp 5367 80
imp 5368 80
imp 5329 5369
imp 5370 80
imp 5371 80
all 5372
imp 5373 80
imp 5374 80
all 5375
imp 5376 80
imp 5377 80
all 5378
imp 5379 80
imp 5380 80
all 5381
imp 5382 80
imp 5327 5383
imp 5384 80
imp 5322 5385
imp 5386 80
imp 5387 410
imp 5388 80
imp 5389 80
imp 5317 5390
imp 5391 80
imp 5392 80
all 5393
imp 5394 80
imp 5395 80
all 5396
imp 5397 80
= 216 8
imp 5399 80
imp 5398 5400
imp 5401 80
imp 5402 80
imp 5302 5403
imp 5404 80
imp 5405 80
all 5406
imp 5407 80
imp 5408 80
all 5409
+ 1594 1
* 2757 5
s 5412
= 5411 5413
imp 5414 80
all 5415
imp 5416 80
* 1 5413
+ 5418 653
= 17 5419
imp 5420 80
all 5421
imp 5422 80
imp 5423 80
imp 5417 5424
imp 5425 80
= 7 279
imp 5427 80
all 5428
imp 5429 80
imp 1183 4514
imp 5431 80
imp 5432 80
all 5433
imp 5434 80
imp 5435 80
all 5436
imp 5437 80
imp 5438 440
imp 5439 80
imp 5440 80
imp 183 5441
imp 5442 80
imp 5443 80
all 5444
imp 5445 80
imp 5446 80
all 5447
imp 5448 80
imp 5430 5449
all 5450
imp 5451 80
imp 5426 5452
imp 5453 80
imp 5454 80
imp 144 5455
imp 5456 80
imp 5457 80
all 5458
imp 5459 80
imp 5460 80
all 5461
imp 5462 80
* 2957 5
s 5464
= 146 5465
imp 5466 80
all 5467
imp 5468 80
* 1 5465
+ 5470 98
= 17 5471
imp 5472 80
all 5473
imp 5474 80
imp 5475 80
imp 5469 5476
imp 5477 80
= 7 1907
imp 5479 80
all 5480
imp 5481 80
imp 3249 4945
imp 5483 80
imp 5484 80
all 5485
imp 5486 80
imp 5487 80
all 5488
imp 5489 80
imp 5490 440
imp 5491 80
imp 5492 80
imp 183 5493
imp 5494 80
imp 5495 80
all 5496
imp 5497 80
imp 5498 80
all 5499
imp 5500 80
imp 5482 5501
all 5502
imp 5503 80
imp 5478 5504
imp 5505 80
imp 5506 80
imp 144 5507
imp 5508 80
imp 5509 80
all 5510
imp 5511 80
imp 5512 80
all 5513
imp 5514 80
= 7 898
imp 5516 80
all 5517
imp 5518 80
+ 3322 1
= 5520 164
imp 5521 80
all 5522
imp 5523 80
imp 5524 209
= 211 2769
imp 5526 80
all 5527
imp 5528 80
= 217 3546
v n31
s 5531
= 120 5532
imp 5533 80
all 5534
imp 5535 80
imp 5536 273
all 5537
all 5538
s 4886
* 5540 5
s 5541
= 277 5542
imp 5543 80
all 5544
imp 5545 80
* 1 5542
+ 5547 164
= 17 5548
imp 5549 80
all 5550
imp 5551 80
imp 5552 80
imp 5546 5553
imp 5554 80
imp 5555 80
imp 5539 5556
imp 5557 80
imp 5558 80
imp 233 5559
imp 5560 80
imp 5561 80
all 5562
imp 5563 80
imp 5564 80
all 5565
imp 5566 80
imp 5567 387
imp 5568 80
imp 5569 80
imp 5530 5570
imp 5571 80
imp 5572 80
all 5573
imp 5574 80
imp 5575 80
all 5576
imp 5577 80
imp 5578 80
all 5579
imp 5580 80
imp 5581 80
all 5582
imp 5583 80
imp 5529 5584
imp 5585 80
imp 5525 5586
imp 5587 80
imp 5588 410
imp 5589 80
imp 5590 80
imp 3302 5591
imp 5592 80
imp 5593 80
all 5594
imp 5595 80
imp 5596 80
all 5597
imp 5598 80
imp 5599 440
imp 5600 80
imp 5601 80
imp 183 5602
imp 5603 80
imp 5604 80
all 5605
imp 5606 80
imp 5607 80
all 5608
imp 5609 80
imp 5519 5610
all 5611
imp 5612 80
imp 3445 5613
imp 5614 80
imp 5615 80
imp 144 5616
imp 5617 80
imp 5618 80
all 5619
imp 5620 80
imp 5621 80
all 5622
imp 5623 80
* 562 836
s 5625
= 120 5626
imp 5627 80
all 5628
imp 5629 80
* 1 5626
+ 5631 17
= 843 5632
imp 5633 80
all 5634
imp 5635 80
imp 5636 80
imp 5630 5637
imp 5638 80
= 3535 234
imp 5640 80
all 5641
imp 5642 80
imp 5643 209
+ 234 1
= 5645 562
imp 5646 80
all 5647
imp 5648 80
+ 836 98
= 5650 2273
= 120 2947
imp 5652 80
all 5653
imp 5654 80
imp 5655 273
all 5656
all 5657
* 2969 5
s 5659
= 314 5660
imp 5661 80
all 5662
imp 5663 80
* 1 5660
+ 5665 147
= 17 5666
imp 5667 80
all 5668
imp 5669 80
imp 5670 80
imp 5664 5671
imp 5672 80
imp 5673 80
imp 5658 5674
imp 5675 80
imp 5676 80
imp 233 5677
imp 5678 80
imp 5679 80
all 5680
imp 5681 80
imp 5682 80
all 5683
imp 5684 80
imp 5685 384
imp 5686 80
imp 5687 80
imp 3581 5688
imp 5689 80
imp 5690 80
imp 5651 5691
imp 5692 80
imp 5693 80
all 5694
imp 5695 80
imp 5696 80
all 5697
imp 5698 80
imp 5699 80
all 5700
imp 5701 80
imp 5702 80
all 5703
imp 5704 80
imp 5649 5705
imp 5706 80
imp 5644 5707
imp 5708 80
imp 5709 410
imp 5710 80
imp 5711 80
imp 5639 5712
imp 5713 80
imp 5714 80
all 5715
imp 5716 80
imp 5717 80
all 5718
imp 5719 80
imp 5720 782
imp 5721 80
imp 5722 80
imp 5624 5723
imp 5724 80
imp 5725 80
all 5726
imp 5727 80
imp 5728 80
all 5729
imp 5730 80
imp 5515 5731
imp 493 5288
all 5733
imp 5734 80
imp 489 5735
imp 5736 80
imp 5737 80
imp 144 5738
imp 5739 80
imp 5740 80
all 5741
imp 5742 80
imp 5743 80
all 5744
imp 5745 80
+ 3554 1
= 5747 164
imp 5748 80
all 5749
imp 5750 80
imp 5751 209
= 211 2969
imp 5753 80
all 5754
imp 5755 80
= 217 4239
v n32
s 5758
= 120 5759
imp 5760 80
all 5761
imp 5762 80
imp 5763 273
all 5764
all 5765
s 5112
* 5767 5
s 5768
= 277 5769
imp 5770 80
all 5771
imp 5772 80
* 1 5769
+ 5774 164
= 17 5775
imp 5776 80
all 5777
imp 5778 80
imp 5779 80
imp 5773 5780
imp 5781 80
imp 5782 80
imp 5766 5783
imp 5784 80
imp 5785 80
imp 233 5786
imp 5787 80
imp 5788 80
all 5789
imp 5790 80
imp 5791 80
all 5792
imp 5793 80
imp 5794 387
imp 5795 80
imp 5796 80
imp 5757 5797
imp 5798 80
imp 5799 80
all 5800
imp 5801 80
imp 5802 80
all 5803
imp 5804 80
imp 5805 80
all 5806
imp 5807 80
imp 5808 80
all 5809
imp 5810 80
imp 5756 5811
imp 5812 80
imp 5752 5813
imp 5814 80
imp 5815 410
imp 5816 80
imp 5817 80
imp 3534 5818
imp 5819 80
imp 5820 80
all 5821
imp 5822 80
imp 5823 80
all 5824
imp 5825 80
imp 5826 440
imp 5827 80
imp 5828 80
imp 183 5829
imp 5830 80
imp 5831 80
all 5832
imp 5833 80
imp 5834 80
all 5835
imp 5836 80
imp 524 5837
all 5838
imp 5839 80
imp 519 5840
imp 5841 80
imp 5842 80
imp 144 5843
imp 5844 80
imp 5845 80
all 5846
imp 5847 80
imp 5848 80
all 5849
imp 5850 80
= 4228 350
imp 5852 80
all 5853
imp 5854 80
imp 5855 209
= 670 1899
imp 5857 80
all 5858
imp 5859 80
= 675 2519
imp 4274 748
imp 5862 80
imp 5863 80
imp 5861 5864
imp 5865 80
imp 5866 80
all 5867
imp 5868 80
imp 5869 80
all 5870
imp 5871 80
imp 5872 80
all 5873
imp 5874 80
imp 5875 80
all 5876
imp 5877 80
imp 5860 5878
imp 5879 80
imp 5856 5880
imp 5881 80
imp 5882 410
imp 5883 80
imp 5884 80
imp 3653 5885
imp 5886 80
imp 5887 80
all 5888
imp 5889 80
imp 5890 80
all 5891
imp 5892 80
imp 5893 782
imp 5894 80
imp 5895 80
imp 5851 5896
imp 5897 80
imp 5898 80
all 5899
imp 5900 80
imp 5901 80
all 5902
imp 5903 80
imp 5746 5904
all 5905
spec 3827 541 3941
spec 5906 192 5907
spec 5732 350 5908
mp 5463 5909 2199
= 192 185
= 218 192
+ 520 5
+ 164 98
* 1184 552
+ 5914 5915
= 5913 5916
+ 147 17
+ 5918 0
= 670 5919
+ 684 1
* 1629 843
s 5922
= 5921 5923
imp 5924 80
all 5925
imp 5926 80
* 1 5923
+ 5928 218
= 1167 5929
imp 5930 80
all 5931
imp 5932 80
imp 5933 80
imp 5927 5934
imp 5935 80
* 1629 1174
s 5937
= 1185 5938
imp 5939 80
all 5940
imp 5941 80
* 1 5938
+ 5943 531
= 2940 5944
imp 5945 80
all 5946
imp 5947 80
imp 5948 80
imp 5942 5949
imp 5950 80
= 552 1005
imp 5952 80
all 5953
imp 5954 80
imp 5955 80
* 1907 843
s 5957
= 120 5958
imp 5959 80
all 5960
imp 5961 80
* 1 5958
+ 5963 17
= 1167 5964
imp 5965 80
all 5966
imp 5967 80
imp 5968 80
imp 5962 5969
imp 5970 80
imp 5387 1766
imp 5972 80
imp 5973 80
imp 5971 5974
imp 5975 80
imp 5976 80
all 5977
imp 5978 80
imp 5979 80
all 5980
imp 5981 80
* 1907 1174
s 5983
= 120 5984
imp 5985 80
all 5986
imp 5987 80
* 1 5984
+ 5989 17
= 2940 5990
imp 5991 80
all 5992
imp 5993 80
imp 5994 80
imp 5988 5995
imp 5996 80
imp 5387 1710
imp 5998 80
imp 5999 80
imp 5997 6000
imp 6001 80
imp 6002 80
all 6003
imp 6004 80
imp 6005 80
all 6006
imp 6007 80
* 1907 2947
s 6009
= 120 6010
imp 6011 80
all 6012
imp 6013 80
* 1 6010
+ 6015 17
= 3293 6016
imp 6017 80
all 6018
imp 6019 80
imp 6020 80
imp 6014 6021
imp 6022 80
= 216 56
imp 6024 80
imp 5387 6025
imp 6026 80
imp 6027 80
imp 6023 6028
imp 6029 80
imp 6030 80
all 6031
imp 6032 80
imp 6033 80
all 6034
imp 6035 80
* 119 554
s 6037
= 7 6038
imp 6039 80
all 6040
imp 6041 80
* 1 6038
+ 6043 5
= 836 6044
imp 6045 80
all 6046
imp 6047 80
imp 6048 80
imp 6042 6049
imp 6050 80
* 148 2947
s 6052
= 120 6053
imp 6054 80
all 6055
imp 6056 80
* 1 6053
+ 6058 17
= 3293 6059
imp 6060 80
all 6061
imp 6062 80
imp 6063 80
imp 6057 6064
imp 6065 80
* 148 3525
s 6067
= 7 6068
imp 6069 80
all 6070
imp 6071 80
* 1 6068
+ 6073 5
= 3748 6074
imp 6075 80
all 6076
imp 6077 80
imp 6078 80
imp 6072 6079
imp 6080 80
imp 6081 1017
imp 6082 80
imp 6083 80
imp 6066 6084
imp 6085 80
imp 6086 80
all 6087
imp 6088 80
imp 6089 80
all 6090
imp 6091 80
imp 6051 6092
imp 3092 6093
all 6094
all 6095
* 119 843
s 6097
= 7 6098
imp 6099 80
all 6100
imp 6101 80
* 1 6098
+ 6103 5
= 1167 6104
imp 6105 80
all 6106
imp 6107 80
imp 6108 80
imp 6102 6109
imp 6110 80
= 120 6068
imp 6112 80
all 6113
imp 6114 80
+ 6073 17
= 3748 6116
imp 6117 80
all 6118
imp 6119 80
imp 6120 80
imp 6115 6121
imp 6122 80
= 7 6053
imp 6124 80
all 6125
imp 6126 80
+ 6058 5
= 3293 6128
imp 6129 80
all 6130
imp 6131 80
imp 6132 80
imp 6127 6133
imp 6134 80
imp 6135 1017
imp 6136 80
imp 6137 80
imp 6123 6138
imp 6139 80
imp 6140 80
all 6141
imp 6142 80
imp 6143 80
all 6144
imp 6145 80
imp 6111 6146
imp 3092 6147
all 6148
all 6149
+ 1629 1
= 6151 1195
imp 6152 80
all 6153
imp 6154 80
+ 279 1
= 6156 234
imp 6157 80
all 6158
imp 6159 80
* 119 1167
s 6161
= 7 6162
imp 6163 80
all 6164
imp 6165 80
* 1 6162
+ 6167 5
= 1174 6168
imp 6169 80
all 6170
imp 6171 80
imp 6172 80
imp 6166 6173
imp 6174 80
* 148 3748
s 6176
= 120 6177
imp 6178 80
all 6179
imp 6180 80
* 1 6177
+ 6182 17
= 3868 6183
imp 6184 80
all 6185
imp 6186 80
imp 6187 80
imp 6181 6188
imp 6189 80
* 148 3293
s 6191
= 7 6192
imp 6193 80
all 6194
imp 6195 80
* 1 6192
+ 6197 5
= 3525 6198
imp 6199 80
all 6200
imp 6201 80
imp 6202 80
imp 6196 6203
imp 6204 80
imp 6205 1017
imp 6206 80
imp 6207 80
imp 6190 6208
imp 6209 80
imp 6210 80
all 6211
imp 6212 80
imp 6213 80
all 6214
imp 6215 80
imp 6175 6216
imp 558 6217
all 6218
all 6219
* 119 836
s 6221
= 7 6222
imp 6223 80
all 6224
imp 6225 80
* 1 6222
+ 6227 5
= 843 6228
imp 6229 80
all 6230
imp 6231 80
imp 6232 80
imp 6226 6233
imp 6234 80
= 120 6192
imp 6236 80
all 6237
imp 6238 80
+ 6197 17
= 3525 6240
imp 6241 80
all 6242
imp 6243 80
imp 6244 80
imp 6239 6245
imp 6246 80
= 7 6177
imp 6248 80
all 6249
imp 6250 80
+ 6182 5
= 3868 6252
imp 6253 80
all 6254
imp 6255 80
imp 6256 80
imp 6251 6257
imp 6258 80
imp 6259 1017
imp 6260 80
imp 6261 80
imp 6247 6262
imp 6263 80
imp 6264 80
all 6265
imp 6266 80
imp 6267 80
all 6268
imp 6269 80
imp 6235 6270
imp 558 6271
all 6272
all 6273
* 562 3293
s 6275
= 120 6276
imp 6277 80
all 6278
imp 6279 80
* 1 6276
+ 6281 17
= 3525 6282
imp 6283 80
all 6284
imp 6285 80
imp 6286 80
imp 6280 6287
imp 6288 80
= 653 56
imp 6290 80
imp 5709 6291
imp 6292 80
imp 6293 80
imp 6289 6294
imp 6295 80
imp 6296 80
all 6297
imp 6298 80
imp 6299 80
all 6300
imp 6301 80
* 562 2940
s 6303
= 120 6304
imp 6305 80
all 6306
imp 6307 80
* 1 6304
+ 6309 17
= 2947 6310
imp 6311 80
all 6312
imp 6313 80
imp 6314 80
imp 6308 6315
imp 6316 80
imp 5709 1682
imp 6318 80
imp 6319 80
imp 6317 6320
imp 6321 80
imp 6322 80
all 6323
imp 6324 80
imp 6325 80
all 6326
imp 6327 80
* 562 1167
s 6329
= 120 6330
imp 6331 80
all 6332
imp 6333 80
* 1 6330
+ 6335 17
= 1174 6336
imp 6337 80
all 6338
imp 6339 80
imp 6340 80
imp 6334 6341
imp 6342 80
imp 5709 1738
imp 6344 80
imp 6345 80
imp 6343 6346
imp 6347 80
imp 6348 80
all 6349
imp 6350 80
imp 6351 80
all 6352
imp 6353 80
= 98 56
imp 6355 80
imp 5709 6356
imp 6357 80
imp 6358 80
imp 5639 6359
imp 6360 80
imp 6361 80
all 6362
imp 6363 80
imp 6364 80
all 6365
imp 6366 80
= 278 1005
imp 6368 80
all 6369
imp 6370 80
imp 6371 80
* 279 2940
s 6373
= 6151 6374
imp 6375 80
all 6376
imp 6377 80
* 1 6374
+ 6379 552
= 2947 6380
imp 6381 80
all 6382
imp 6383 80
imp 6384 80
imp 6378 6385
imp 6386 80
* 279 1167
s 6388
= 7 6389
imp 6390 80
all 6391
imp 6392 80
* 1 6389
+ 6394 5
= 1174 6395
imp 6396 80
all 6397
imp 6398 80
imp 6399 80
imp 6393 6400
imp 6401 80
+ 5914 0
= 5913 6403
= 531 1
imp 6404 6405
imp 6402 6406
imp 6387 6407
imp 6372 6408
imp 5003 6409
imp 6367 6410
imp 6354 6411
imp 6328 6412
imp 6302 6413
imp 6274 6414
imp 6220 6415
imp 6160 6416
+ 1907 1
= 6418 898
imp 6419 80
all 6420
imp 6421 80
* 119 1174
s 6423
= 7 6424
imp 6425 80
all 6426
imp 6427 80
* 1 6424
+ 6429 5
= 2940 6430
imp 6431 80
all 6432
imp 6433 80
imp 6434 80
imp 6428 6435
imp 6436 80
* 148 3868
s 6438
= 120 6439
imp 6440 80
all 6441
imp 6442 80
* 1 6439
+ 6444 17
= 5531 6445
imp 6446 80
all 6447
imp 6448 80
imp 6449 80
imp 6443 6450
imp 6451 80
imp 6452 6084
imp 6453 80
imp 6454 80
all 6455
imp 6456 80
imp 6457 80
all 6458
imp 6459 80
imp 6437 6460
imp 4027 6461
all 6462
all 6463
= 7 6439
imp 6465 80
all 6466
imp 6467 80
+ 6444 5
= 5531 6469
imp 6470 80
all 6471
imp 6472 80
imp 6473 80
imp 6468 6474
imp 6475 80
imp 6476 1017
imp 6477 80
imp 6478 80
imp 6123 6479
imp 6480 80
imp 6481 80
all 6482
imp 6483 80
imp 6484 80
all 6485
imp 6486 80
imp 6111 6487
imp 4027 6488
all 6489
all 6490
* 1899 3525
s 6492
= 120 6493
imp 6494 80
all 6495
imp 6496 80
* 1 6493
+ 6498 17
= 3748 6499
imp 6500 80
all 6501
imp 6502 80
imp 6503 80
imp 6497 6504
imp 6505 80
= 4228 898
imp 6507 80
all 6508
imp 6509 80
imp 6510 209
+ 898 1
= 6512 1899
imp 6513 80
all 6514
imp 6515 80
+ 843 98
= 6517 2519
= 120 3293
imp 6519 80
all 6520
imp 6521 80
imp 6522 273
all 6523
all 6524
* 3314 5
s 6526
= 314 6527
imp 6528 80
all 6529
imp 6530 80
* 1 6527
+ 6532 147
= 17 6533
imp 6534 80
all 6535
imp 6536 80
imp 6537 80
imp 6531 6538
imp 6539 80
imp 6540 80
imp 6525 6541
imp 6542 80
imp 6543 80
imp 233 6544
imp 6545 80
imp 6546 80
all 6547
imp 6548 80
imp 6549 80
all 6550
imp 6551 80
imp 6552 384
imp 6553 80
imp 6554 80
imp 4274 6555
imp 6556 80
imp 6557 80
imp 6518 6558
imp 6559 80
imp 6560 80
all 6561
imp 6562 80
imp 6563 80
all 6564
imp 6565 80
imp 6566 80
all 6567
imp 6568 80
imp 6569 80
all 6570
imp 6571 80
imp 6516 6572
imp 6573 80
imp 6511 6574
imp 6575 80
= 202 56
imp 6577 80
imp 6576 6578
imp 6579 80
imp 6580 80
imp 6506 6581
imp 6582 80
imp 6583 80
all 6584
imp 6585 80
imp 6586 80
all 6587
imp 6588 80
* 1899 2947
s 6590
= 120 6591
imp 6592 80
all 6593
imp 6594 80
* 1 6591
+ 6596 17
= 3293 6597
imp 6598 80
all 6599
imp 6600 80
imp 6601 80
imp 6595 6602
imp 6603 80
imp 6576 6025
imp 6605 80
imp 6606 80
imp 6604 6607
imp 6608 80
imp 6609 80
all 6610
imp 6611 80
imp 6612 80
all 6613
imp 6614 80
* 1899 1174
s 6616
= 120 6617
imp 6618 80
all 6619
imp 6620 80
* 1 6617
+ 6622 17
= 2940 6623
imp 6624 80
all 6625
imp 6626 80
imp 6627 80
imp 6621 6628
imp 6629 80
imp 6576 1710
imp 6631 80
imp 6632 80
imp 6630 6633
imp 6634 80
imp 6635 80
all 6636
imp 6637 80
imp 6638 80
all 6639
imp 6640 80
* 1899 843
s 6642
= 120 6643
imp 6644 80
all 6645
imp 6646 80
* 1 6643
+ 6648 17
= 1167 6649
imp 6650 80
all 6651
imp 6652 80
imp 6653 80
imp 6647 6654
imp 6655 80
imp 6576 1766
imp 6657 80
imp 6658 80
imp 6656 6659
imp 6660 80
imp 6661 80
all 6662
imp 6663 80
imp 6664 80
all 6665
imp 6666 80
= 1195 1005
imp 6668 80
all 6669
imp 6670 80
imp 6671 80
= 7 5984
imp 6673 80
all 6674
imp 6675 80
+ 5989 5
= 2940 6677
imp 6678 80
all 6679
imp 6680 80
imp 6681 80
imp 6676 6682
imp 6683 80
+ 216 17
+ 350 147
+ 6686 0
= 6685 6687
imp 6688 90
imp 6684 6689
imp 6023 6690
imp 6672 6691
imp 5327 6692
imp 6667 6693
imp 6641 6694
imp 6615 6695
imp 6589 6696
imp 6491 6697
imp 6464 6698
imp 6422 6699
all 6700
+ 562 1
= 6702 554
imp 6703 80
all 6704
imp 6705 80
* 119 2940
s 6707
= 7 6708
imp 6709 80
all 6710
imp 6711 80
* 1 6708
+ 6713 5
= 2947 6714
imp 6715 80
all 6716
imp 6717 80
imp 6718 80
imp 6712 6719
imp 6720 80
* 148 5531
s 6722
= 120 6723
imp 6724 80
all 6725
imp 6726 80
* 1 6723
+ 6728 17
= 5758 6729
imp 6730 80
all 6731
imp 6732 80
imp 6733 80
imp 6727 6734
imp 6735 80
imp 6736 6262
imp 6737 80
imp 6738 80
all 6739
imp 6740 80
imp 6741 80
all 6742
imp 6743 80
imp 6721 6744
imp 1200 6745
all 6746
all 6747
= 7 6723
imp 6749 80
all 6750
imp 6751 80
+ 6728 5
= 5758 6753
imp 6754 80
all 6755
imp 6756 80
imp 6757 80
imp 6752 6758
imp 6759 80
imp 6760 1017
imp 6761 80
imp 6762 80
imp 6190 6763
imp 6764 80
imp 6765 80
all 6766
imp 6767 80
imp 6768 80
all 6769
imp 6770 80
imp 6175 6771
imp 1200 6772
all 6773
all 6774
* 1204 3748
s 6776
= 120 6777
imp 6778 80
all 6779
imp 6780 80
* 1 6777
+ 6782 17
= 3868 6783
imp 6784 80
all 6785
imp 6786 80
imp 6787 80
imp 6781 6788
imp 6789 80
= 4444 554
imp 6791 80
all 6792
imp 6793 80
imp 6794 209
+ 554 1
= 6796 1204
imp 6797 80
all 6798
imp 6799 80
+ 1167 98
= 6801 2769
= 120 3525
imp 6803 80
all 6804
imp 6805 80
imp 6806 273
all 6807
all 6808
* 3546 5
s 6810
= 314 6811
imp 6812 80
all 6813
imp 6814 80
* 1 6811
+ 6816 147
= 17 6817
imp 6818 80
all 6819
imp 6820 80
imp 6821 80
imp 6815 6822
imp 6823 80
imp 6824 80
imp 6809 6825
imp 6826 80
imp 6827 80
imp 233 6828
imp 6829 80
imp 6830 80
all 6831
imp 6832 80
imp 6833 80
all 6834
imp 6835 80
imp 6836 384
imp 6837 80
imp 6838 80
imp 4490 6839
imp 6840 80
imp 6841 80
imp 6802 6842
imp 6843 80
imp 6844 80
all 6845
imp 6846 80
imp 6847 80
all 6848
imp 6849 80
imp 6850 80
all 6851
imp 6852 80
imp 6853 80
all 6854
imp 6855 80
imp 6800 6856
imp 6857 80
imp 6795 6858
imp 6859 80
= 185 56
imp 6861 80
imp 6860 6862
imp 6863 80
imp 6864 80
imp 6790 6865
imp 6866 80
imp 6867 80
all 6868
imp 6869 80
imp 6870 80
all 6871
imp 6872 80
* 1204 3293
s 6874
= 120 6875
imp 6876 80
all 6877
imp 6878 80
* 1 6875
+ 6880 17
= 3525 6881
imp 6882 80
all 6883
imp 6884 80
imp 6885 80
imp 6879 6886
imp 6887 80
imp 6860 6291
imp 6889 80
imp 6890 80
imp 6888 6891
imp 6892 80
imp 6893 80
all 6894
imp 6895 80
imp 6896 80
all 6897
imp 6898 80
* 1204 2940
s 6900
= 120 6901
imp 6902 80
all 6903
imp 6904 80
* 1 6901
+ 6906 17
= 2947 6907
imp 6908 80
all 6909
imp 6910 80
imp 6911 80
imp 6905 6912
imp 6913 80
imp 6860 1682
imp 6915 80
imp 6916 80
imp 6914 6917
imp 6918 80
imp 6919 80
all 6920
imp 6921 80
imp 6922 80
all 6923
imp 6924 80
* 1204 1167
s 6926
= 120 6927
imp 6928 80
all 6929
imp 6930 80
* 1 6927
+ 6932 17
= 1174 6933
imp 6934 80
all 6935
imp 6936 80
imp 6937 80
imp 6931 6938
imp 6939 80
imp 6860 1766
imp 6941 80
imp 6942 80
imp 6940 6943
imp 6944 80
imp 6945 80
all 6946
imp 6947 80
imp 6948 80
all 6949
imp 6950 80
= 234 1005
imp 6952 80
all 6953
imp 6954 80
imp 6955 80
= 7 6304
imp 6957 80
all 6958
imp 6959 80
+ 6309 5
= 2947 6961
imp 6962 80
all 6963
imp 6964 80
imp 6965 80
imp 6960 6966
imp 6967 80
+ 653 17
+ 520 164
+ 6970 0
= 6969 6971
imp 6972 90
imp 6968 6973
imp 6289 6974
imp 6956 6975
imp 5649 6976
imp 6951 6977
imp 6925 6978
imp 6899 6979
imp 6873 6980
imp 6775 6981
imp 6748 6982
imp 6706 6983
all 6984
all 6985
+ 1899 1
= 6987 836
imp 6988 80
all 6989
imp 6990 80
* 119 2947
s 6992
= 7 6993
imp 6994 80
all 6995
imp 6996 80
* 1 6993
+ 6998 5
= 3293 6999
imp 7000 80
all 7001
imp 7002 80
imp 7003 80
imp 6997 7004
imp 7005 80
* 148 5758
s 7007
= 120 7008
imp 7009 80
all 7010
imp 7011 80
v n33
* 1 7008
+ 7014 17
= 7013 7015
imp 7016 80
all 7017
imp 7018 80
imp 7019 80
imp 7012 7020
imp 7021 80
imp 7022 6479
imp 7023 80
imp 7024 80
all 7025
imp 7026 80
imp 7027 80
all 7028
imp 7029 80
imp 7006 7030
imp 4676 7031
all 7032
all 7033
= 7 7008
imp 7035 80
all 7036
imp 7037 80
+ 7014 5
= 7013 7039
imp 7040 80
all 7041
imp 7042 80
imp 7043 80
imp 7038 7044
imp 7045 80
imp 7046 1017
imp 7047 80
imp 7048 80
imp 6452 7049
imp 7050 80
imp 7051 80
all 7052
imp 7053 80
imp 7054 80
all 7055
imp 7056 80
imp 6437 7057
imp 4676 7058
all 7059
all 7060
* 2273 3868
s 7062
= 120 7063
imp 7064 80
all 7065
imp 7066 80
* 1 7063
+ 7068 17
= 5531 7069
imp 7070 80
all 7071
imp 7072 80
imp 7073 80
imp 7067 7074
imp 7075 80
= 4875 836
imp 7077 80
all 7078
imp 7079 80
imp 7080 209
+ 836 1
= 7082 2273
imp 7083 80
all 7084
imp 7085 80
+ 1174 98
= 7087 2969
= 120 3748
imp 7089 80
all 7090
imp 7091 80
imp 7092 273
all 7093
all 7094
* 4239 5
s 7096
= 314 7097
imp 7098 80
all 7099
imp 7100 80
* 1 7097
+ 7102 147
= 17 7103
imp 7104 80
all 7105
imp 7106 80
imp 7107 80
imp 7101 7108
imp 7109 80
imp 7110 80
imp 7095 7111
imp 7112 80
imp 7113 80
imp 233 7114
imp 7115 80
imp 7116 80
all 7117
imp 7118 80
imp 7119 80
all 7120
imp 7121 80
imp 7122 384
imp 7123 80
imp 7124 80
imp 4921 7125
imp 7126 80
imp 7127 80
imp 7088 7128
imp 7129 80
imp 7130 80
all 7131
imp 7132 80
imp 7133 80
all 7134
imp 7135 80
imp 7136 80
all 7137
imp 7138 80
imp 7139 80
all 7140
imp 7141 80
imp 7086 7142
imp 7143 80
imp 7081 7144
imp 7145 80
= 192 56
imp 7147 80
imp 7146 7148
imp 7149 80
imp 7150 80
imp 7076 7151
imp 7152 80
imp 7153 80
all 7154
imp 7155 80
imp 7156 80
all 7157
imp 7158 80
* 2273 3525
s 7160
= 120 7161
imp 7162 80
all 7163
imp 7164 80
* 1 7161
+ 7166 17
= 3748 7167
imp 7168 80
all 7169
imp 7170 80
imp 7171 80
imp 7165 7172
imp 7173 80
imp 7146 6578
imp 7175 80
imp 7176 80
imp 7174 7177
imp 7178 80
imp 7179 80
all 7180
imp 7181 80
imp 7182 80
all 7183
imp 7184 80
* 2273 2947
s 7186
= 120 7187
imp 7188 80
all 7189
imp 7190 80
* 1 7187
+ 7192 17
= 3293 7193
imp 7194 80
all 7195
imp 7196 80
imp 7197 80
imp 7191 7198
imp 7199 80
imp 7146 1738
imp 7201 80
imp 7202 80
imp 7200 7203
imp 7204 80
imp 7205 80
all 7206
imp 7207 80
imp 7208 80
all 7209
imp 7210 80
* 2273 1174
s 7212
= 120 7213
imp 7214 80
all 7215
imp 7216 80
* 1 7213
+ 7218 17
= 2940 7219
imp 7220 80
all 7221
imp 7222 80
imp 7223 80
imp 7217 7224
imp 7225 80
imp 7146 1766
imp 7227 80
imp 7228 80
imp 7226 7229
imp 7230 80
imp 7231 80
all 7232
imp 7233 80
imp 7234 80
all 7235
imp 7236 80
= 898 1005
imp 7238 80
all 7239
imp 7240 80
imp 7241 80
= 7 6591
imp 7243 80
all 7244
imp 7245 80
+ 6596 5
= 3293 7247
imp 7248 80
all 7249
imp 7250 80
imp 7251 80
imp 7246 7252
imp 7253 80
+ 202 17
+ 217 0
= 7255 7256
imp 7257 90
imp 7254 7258
imp 6506 7259
imp 7242 7260
imp 6516 7261
imp 7237 7262
imp 7211 7263
imp 7185 7264
imp 7159 7265
imp 7061 7266
imp 7034 7267
imp 6991 7268
all 7269
all 7270
all 7271
+ 1204 1
= 7273 843
imp 7274 80
all 7275
imp 7276 80
* 119 3293
s 7278
= 7 7279
imp 7280 80
all 7281
imp 7282 80
* 1 7279
+ 7284 5
= 3525 7285
imp 7286 80
all 7287
imp 7288 80
imp 7289 80
imp 7283 7290
imp 7291 80
* 148 7013
s 7293
= 120 7294
imp 7295 80
all 7296
imp 7297 80
v n34
* 1 7294
+ 7300 17
= 7299 7301
imp 7302 80
all 7303
imp 7304 80
imp 7305 80
imp 7298 7306
imp 7307 80
imp 7308 6763
imp 7309 80
imp 7310 80
all 7311
imp 7312 80
imp 7313 80
all 7314
imp 7315 80
imp 7292 7316
imp 5009 7317
all 7318
all 7319
= 7 7294
imp 7321 80
all 7322
imp 7323 80
+ 7300 5
= 7299 7325
imp 7326 80
all 7327
imp 7328 80
imp 7329 80
imp 7324 7330
imp 7331 80
imp 7332 1017
imp 7333 80
imp 7334 80
imp 6736 7335
imp 7336 80
imp 7337 80
all 7338
imp 7339 80
imp 7340 80
all 7341
imp 7342 80
imp 6721 7343
imp 5009 7344
all 7345
all 7346
* 2519 5531
s 7348
= 120 7349
imp 7350 80
all 7351
imp 7352 80
* 1 7349
+ 7354 17
= 5758 7355
imp 7356 80
all 7357
imp 7358 80
imp 7359 80
imp 7353 7360
imp 7361 80
= 5101 843
imp 7363 80
all 7364
imp 7365 80
imp 7366 209
+ 843 1
= 7368 2519
imp 7369 80
all 7370
imp 7371 80
+ 2940 98
= 7373 3314
= 120 3868
imp 7375 80
all 7376
imp 7377 80
imp 7378 273
all 7379
all 7380
* 4455 5
s 7382
= 314 7383
imp 7384 80
all 7385
imp 7386 80
* 1 7383
+ 7388 147
= 17 7389
imp 7390 80
all 7391
imp 7392 80
imp 7393 80
imp 7387 7394
imp 7395 80
imp 7396 80
imp 7381 7397
imp 7398 80
imp 7399 80
imp 233 7400
imp 7401 80
imp 7402 80
all 7403
imp 7404 80
imp 7405 80
all 7406
imp 7407 80
imp 7408 384
imp 7409 80
imp 7410 80
imp 5147 7411
imp 7412 80
imp 7413 80
imp 7374 7414
imp 7415 80
imp 7416 80
all 7417
imp 7418 80
imp 7419 80
all 7420
imp 7421 80
imp 7422 80
all 7423
imp 7424 80
imp 7425 80
all 7426
imp 7427 80
imp 7372 7428
imp 7429 80
imp 7367 7430
imp 7431 80
= 218 56
imp 7433 80
imp 7432 7434
imp 7435 80
imp 7436 80
imp 7362 7437
imp 7438 80
imp 7439 80
all 7440
imp 7441 80
imp 7442 80
all 7443
imp 7444 80
* 2519 3748
s 7446
= 120 7447
imp 7448 80
all 7449
imp 7450 80
* 1 7447
+ 7452 17
= 3868 7453
imp 7454 80
all 7455
imp 7456 80
imp 7457 80
imp 7451 7458
imp 7459 80
imp 7432 1710
imp 7461 80
imp 7462 80
imp 7460 7463
imp 7464 80
imp 7465 80
all 7466
imp 7467 80
imp 7468 80
all 7469
imp 7470 80
* 2519 3293
s 7472
= 120 7473
imp 7474 80
all 7475
imp 7476 80
* 1 7473
+ 7478 17
= 3525 7479
imp 7480 80
all 7481
imp 7482 80
imp 7483 80
imp 7477 7484
imp 7485 80
imp 7432 1738
imp 7487 80
imp 7488 80
imp 7486 7489
imp 7490 80
imp 7491 80
all 7492
imp 7493 80
imp 7494 80
all 7495
imp 7496 80
* 2519 2940
s 7498
= 120 7499
imp 7500 80
all 7501
imp 7502 80
* 1 7499
+ 7504 17
= 2947 7505
imp 7506 80
all 7507
imp 7508 80
imp 7509 80
imp 7503 7510
imp 7511 80
imp 7432 1766
imp 7513 80
imp 7514 80
imp 7512 7515
imp 7516 80
imp 7517 80
all 7518
imp 7519 80
imp 7520 80
all 7521
imp 7522 80
= 554 1005
imp 7524 80
all 7525
imp 7526 80
imp 7527 80
= 7 6875
imp 7529 80
all 7530
imp 7531 80
+ 6880 5
= 3525 7533
imp 7534 80
all 7535
imp 7536 80
imp 7537 80
imp 7532 7538
imp 7539 80
+ 185 17
= 7541 1820
imp 7542 90
imp 7540 7543
imp 6790 7544
imp 7528 7545
imp 6800 7546
imp 7523 7547
imp 7497 7548
imp 7471 7549
imp 7445 7550
imp 7347 7551
imp 7320 7552
imp 7277 7553
all 7554
all 7555
all 7556
all 7557
+ 2273 1
= 7559 1167
imp 7560 80
all 7561
imp 7562 80
* 119 3525
s 7564
= 7 7565
imp 7566 80
all 7567
imp 7568 80
* 1 7565
+ 7570 5
= 3748 7571
imp 7572 80
all 7573
imp 7574 80
imp 7575 80
imp 7569 7576
imp 7577 80
* 148 7299
s 7579
= 120 7580
imp 7581 80
all 7582
imp 7583 80
v n35
* 1 7580
+ 7586 17
= 7585 7587
imp 7588 80
all 7589
imp 7590 80
imp 7591 80
imp 7584 7592
imp 7593 80
imp 7594 7049
imp 7595 80
imp 7596 80
all 7597
imp 7598 80
imp 7599 80
all 7600
imp 7601 80
imp 7578 7602
imp 5333 7603
all 7604
all 7605
= 7 7580
imp 7607 80
all 7608
imp 7609 80
+ 7586 5
= 7585 7611
imp 7612 80
all 7613
imp 7614 80
imp 7615 80
imp 7610 7616
imp 7617 80
imp 7618 1017
imp 7619 80
imp 7620 80
imp 7022 7621
imp 7622 80
imp 7623 80
all 7624
imp 7625 80
imp 7626 80
all 7627
imp 7628 80
imp 7006 7629
imp 5333 7630
all 7631
all 7632
* 2769 5758
s 7634
= 120 7635
imp 7636 80
all 7637
imp 7638 80
* 1 7635
+ 7640 17
= 7013 7641
imp 7642 80
all 7643
imp 7644 80
imp 7645 80
imp 7639 7646
imp 7647 80
= 5520 1167
imp 7649 80
all 7650
imp 7651 80
imp 7652 209
+ 1167 1
= 7654 2769
imp 7655 80
all 7656
imp 7657 80
+ 2947 98
= 7659 3546
= 120 5531
imp 7661 80
all 7662
imp 7663 80
imp 7664 273
all 7665
all 7666
* 4886 5
s 7668
= 314 7669
imp 7670 80
all 7671
imp 7672 80
* 1 7669
+ 7674 147
= 17 7675
imp 7676 80
all 7677
imp 7678 80
imp 7679 80
imp 7673 7680
imp 7681 80
imp 7682 80
imp 7667 7683
imp 7684 80
imp 7685 80
imp 233 7686
imp 7687 80
imp 7688 80
all 7689
imp 7690 80
imp 7691 80
all 7692
imp 7693 80
imp 7694 384
imp 7695 80
imp 7696 80
imp 5567 7697
imp 7698 80
imp 7699 80
imp 7660 7700
imp 7701 80
imp 7702 80
all 7703
imp 7704 80
imp 7705 80
all 7706
imp 7707 80
imp 7708 80
all 7709
imp 7710 80
imp 7711 80
all 7712
imp 7713 80
imp 7658 7714
imp 7715 80
imp 7653 7716
imp 7717 80
imp 7718 1682
imp 7719 80
imp 7720 80
imp 7648 7721
imp 7722 80
imp 7723 80
all 7724
imp 7725 80
imp 7726 80
all 7727
imp 7728 80
* 2769 3868
s 7730
= 120 7731
imp 7732 80
all 7733
imp 7734 80
* 1 7731
+ 7736 17
= 5531 7737
imp 7738 80
all 7739
imp 7740 80
imp 7741 80
imp 7735 7742
imp 7743 80
imp 7718 1710
imp 7745 80
imp 7746 80
imp 7744 7747
imp 7748 80
imp 7749 80
all 7750
imp 7751 80
imp 7752 80
all 7753
imp 7754 80
* 2769 3525
s 7756
= 120 7757
imp 7758 80
all 7759
imp 7760 80
* 1 7757
+ 7762 17
= 3748 7763
imp 7764 80
all 7765
imp 7766 80
imp 7767 80
imp 7761 7768
imp 7769 80
imp 7718 1738
imp 7771 80
imp 7772 80
imp 7770 7773
imp 7774 80
imp 7775 80
all 7776
imp 7777 80
imp 7778 80
all 7779
imp 7780 80
* 2769 2947
s 7782
= 120 7783
imp 7784 80
all 7785
imp 7786 80
* 1 7783
+ 7788 17
= 3293 7789
imp 7790 80
all 7791
imp 7792 80
imp 7793 80
imp 7787 7794
imp 7795 80
imp 7718 1766
imp 7797 80
imp 7798 80
imp 7796 7799
imp 7800 80
imp 7801 80
all 7802
imp 7803 80
imp 7804 80
all 7805
imp 7806 80
= 836 1005
imp 7808 80
all 7809
imp 7810 80
imp 7811 80
= 7 7161
imp 7813 80
all 7814
imp 7815 80
+ 7166 5
= 3748 7817
imp 7818 80
all 7819
imp 7820 80
imp 7821 80
imp 7816 7822
imp 7823 80
imp 7824 1822
imp 7076 7825
imp 7812 7826
imp 7086 7827
imp 7807 7828
imp 7781 7829
imp 7755 7830
imp 7729 7831
imp 7633 7832
imp 7606 7833
imp 7563 7834
all 7835
all 7836
all 7837
all 7838
all 7839
= 664 1174
imp 7841 80
all 7842
imp 7843 80
* 119 3748
s 7845
= 7 7846
imp 7847 80
all 7848
imp 7849 80
* 1 7846
+ 7851 5
= 3868 7852
imp 7853 80
all 7854
imp 7855 80
imp 7856 80
imp 7850 7857
imp 7858 80
* 148 7585
s 7860
= 120 7861
imp 7862 80
all 7863
imp 7864 80
v n36
* 1 7861
+ 7867 17
= 7866 7868
imp 7869 80
all 7870
imp 7871 80
imp 7872 80
imp 7865 7873
imp 7874 80
imp 7875 7335
imp 7876 80
imp 7877 80
all 7878
imp 7879 80
imp 7880 80
all 7881
imp 7882 80
imp 7859 7883
imp 5655 7884
all 7885
all 7886
= 7 7861
imp 7888 80
all 7889
imp 7890 80
+ 7867 5
= 7866 7892
imp 7893 80
all 7894
imp 7895 80
imp 7896 80
imp 7891 7897
imp 7898 80
imp 7899 1017
imp 7900 80
imp 7901 80
imp 7308 7902
imp 7903 80
imp 7904 80
all 7905
imp 7906 80
imp 7907 80
all 7908
imp 7909 80
imp 7292 7910
imp 5655 7911
all 7912
all 7913
* 1594 7013
s 7915
= 120 7916
imp 7917 80
all 7918
imp 7919 80
* 1 7916
+ 7921 17
= 7299 7922
imp 7923 80
all 7924
imp 7925 80
imp 7926 80
imp 7920 7927
imp 7928 80
= 5747 653
imp 7930 80
all 7931
imp 7932 80
imp 7933 209
= 1615 2969
imp 7935 80
all 7936
imp 7937 80
= 1620 4239
imp 5794 1659
imp 7940 80
imp 7941 80
imp 7939 7942
imp 7943 80
imp 7944 80
all 7945
imp 7946 80
imp 7947 80
all 7948
imp 7949 80
imp 7950 80
all 7951
imp 7952 80
imp 7953 80
all 7954
imp 7955 80
imp 7938 7956
imp 7957 80
imp 7934 7958
imp 7959 80
imp 7960 1682
imp 7961 80
imp 7962 80
imp 7929 7963
imp 7964 80
imp 7965 80
all 7966
imp 7967 80
imp 7968 80
all 7969
imp 7970 80
* 1594 5531
s 7972
= 120 7973
imp 7974 80
all 7975
imp 7976 80
* 1 7973
+ 7978 17
= 5758 7979
imp 7980 80
all 7981
imp 7982 80
imp 7983 80
imp 7977 7984
imp 7985 80
imp 7960 1710
imp 7987 80
imp 7988 80
imp 7986 7989
imp 7990 80
imp 7991 80
all 7992
imp 7993 80
imp 7994 80
all 7995
imp 7996 80
* 1594 3748
s 7998
= 120 7999
imp 8000 80
all 8001
imp 8002 80
* 1 7999
+ 8004 17
= 3868 8005
imp 8006 80
all 8007
imp 8008 80
imp 8009 80
imp 8003 8010
imp 8011 80
imp 7960 1738
imp 8013 80
imp 8014 80
imp 8012 8015
imp 8016 80
imp 8017 80
all 8018
imp 8019 80
imp 8020 80
all 8021
imp 8022 80
* 1594 3293
s 8024
= 120 8025
imp 8026 80
all 8027
imp 8028 80
* 1 8025
+ 8030 17
= 3525 8031
imp 8032 80
all 8033
imp 8034 80
imp 8035 80
imp 8029 8036
imp 8037 80
imp 7960 1766
imp 8039 80
imp 8040 80
imp 8038 8041
imp 8042 80
imp 8043 80
all 8044
imp 8045 80
imp 8046 80
all 8047
imp 8048 80
= 1778 2519
imp 8050 80
all 8051
imp 8052 80
* 663 5531
s 8054
= 120 8055
imp 8056 80
all 8057
imp 8058 80
* 1 8055
+ 8060 17
= 5758 8061
imp 8062 80
all 8063
imp 8064 80
imp 8065 80
imp 8059 8066
imp 8067 80
* 663 3748
s 8069
= 7 8070
imp 8071 80
all 8072
imp 8073 80
* 1 8070
+ 8075 5
= 3868 8076
imp 8077 80
all 8078
imp 8079 80
imp 8080 80
imp 8074 8081
imp 8082 80
imp 8083 1822
imp 8068 8084
imp 1787 8085
imp 8053 8086
imp 8049 8087
imp 8023 8088
imp 7997 8089
imp 7971 8090
imp 7914 8091
imp 7887 8092
imp 7844 8093
all 8094
all 8095
all 8096
all 8097
all 8098
all 8099
= 664 2940
imp 8101 80
all 8102
imp 8103 80
* 119 3868
s 8105
= 7 8106
imp 8107 80
all 8108
imp 8109 80
* 1 8106
+ 8111 5
= 5531 8112
imp 8113 80
all 8114
imp 8115 80
imp 8116 80
imp 8110 8117
imp 8118 80
* 148 7866
s 8120
= 120 8121
imp 8122 80
all 8123
imp 8124 80
v n37
* 1 8121
+ 8127 17
= 8126 8128
imp 8129 80
all 8130
imp 8131 80
imp 8132 80
imp 8125 8133
imp 8134 80
imp 8135 7621
imp 8136 80
imp 8137 80
all 8138
imp 8139 80
imp 8140 80
all 8141
imp 8142 80
imp 8119 8143
imp 6522 8144
all 8145
all 8146
= 7 8121
imp 8148 80
all 8149
imp 8150 80
+ 8127 5
= 8126 8152
imp 8153 80
all 8154
imp 8155 80
imp 8156 80
imp 8151 8157
imp 8158 80
imp 8159 1017
imp 8160 80
imp 8161 80
imp 7594 8162
imp 8163 80
imp 8164 80
all 8165
imp 8166 80
imp 8167 80
all 8168
imp 8169 80
imp 7578 8170
imp 6522 8171
all 8172
all 8173
* 1594 7299
s 8175
= 120 8176
imp 8177 80
all 8178
imp 8179 80
* 1 8176
+ 8181 17
= 7585 8182
imp 8183 80
all 8184
imp 8185 80
imp 8186 80
imp 8180 8187
imp 8188 80
imp 8189 1685
imp 8190 80
imp 8191 80
all 8192
imp 8193 80
imp 8194 80
all 8195
imp 8196 80
* 1594 5758
s 8198
= 120 8199
imp 8200 80
all 8201
imp 8202 80
* 1 8199
+ 8204 17
= 7013 8205
imp 8206 80
all 8207
imp 8208 80
imp 8209 80
imp 8203 8210
imp 8211 80
imp 8212 1713
imp 8213 80
imp 8214 80
all 8215
imp 8216 80
imp 8217 80
all 8218
imp 8219 80
* 1594 3868
s 8221
= 120 8222
imp 8223 80
all 8224
imp 8225 80
* 1 8222
+ 8227 17
= 5531 8228
imp 8229 80
all 8230
imp 8231 80
imp 8232 80
imp 8226 8233
imp 8234 80
imp 8235 1741
imp 8236 80
imp 8237 80
all 8238
imp 8239 80
imp 8240 80
all 8241
imp 8242 80
* 1594 3525
s 8244
= 120 8245
imp 8246 80
all 8247
imp 8248 80
* 1 8245
+ 8250 17
= 3748 8251
imp 8252 80
all 8253
imp 8254 80
imp 8255 80
imp 8249 8256
imp 8257 80
imp 8258 1769
imp 8259 80
imp 8260 80
all 8261
imp 8262 80
imp 8263 80
all 8264
imp 8265 80
* 663 5758
s 8267
= 120 8268
imp 8269 80
all 8270
imp 8271 80
* 1 8268
+ 8273 17
= 7013 8274
imp 8275 80
all 8276
imp 8277 80
imp 8278 80
imp 8272 8279
imp 8280 80
* 663 3868
s 8282
= 7 8283
imp 8284 80
all 8285
imp 8286 80
* 1 8283
+ 8288 5
= 5531 8289
imp 8290 80
all 8291
imp 8292 80
imp 8293 80
imp 8287 8294
imp 8295 80
imp 8296 1822
imp 8281 8297
imp 1787 8298
imp 1782 8299
imp 8266 8300
imp 8243 8301
imp 8220 8302
imp 8197 8303
imp 8174 8304
imp 8147 8305
imp 8104 8306
all 8307
all 8308
all 8309
all 8310
all 8311
all 8312
all 8313
* 119 5531
s 8315
= 7 8316
imp 8317 80
all 8318
imp 8319 80
* 1 8316
+ 8321 5
= 5758 8322
imp 8323 80
all 8324
imp 8325 80
imp 8326 80
imp 8320 8327
imp 8328 80
* 148 8126
s 8330
= 120 8331
imp 8332 80
all 8333
imp 8334 80
v n38
* 1 8331
+ 8337 17
= 8336 8338
imp 8339 80
all 8340
imp 8341 80
imp 8342 80
imp 8335 8343
imp 8344 80
imp 8345 7902
imp 8346 80
imp 8347 80
all 8348
imp 8349 80
imp 8350 80
all 8351
imp 8352 80
imp 8329 8353
imp 1479 8354
all 8355
all 8356
= 7 8331
imp 8358 80
all 8359
imp 8360 80
+ 8337 5
= 8336 8362
imp 8363 80
all 8364
imp 8365 80
imp 8366 80
imp 8361 8367
imp 8368 80
imp 8369 1017
imp 8370 80
imp 8371 80
imp 7875 8372
imp 8373 80
imp 8374 80
all 8375
imp 8376 80
imp 8377 80
all 8378
imp 8379 80
imp 7859 8380
imp 1479 8381
all 8382
all 8383
* 1594 7585
s 8385
= 120 8386
imp 8387 80
all 8388
imp 8389 80
* 1 8386
+ 8391 17
= 7866 8392
imp 8393 80
all 8394
imp 8395 80
imp 8396 80
imp 8390 8397
imp 8398 80
imp 8399 1685
imp 8400 80
imp 8401 80
all 8402
imp 8403 80
imp 8404 80
all 8405
imp 8406 80
imp 7929 1713
imp 8408 80
imp 8409 80
all 8410
imp 8411 80
imp 8412 80
all 8413
imp 8414 80
imp 7986 1741
imp 8416 80
imp 8417 80
all 8418
imp 8419 80
imp 8420 80
all 8421
imp 8422 80
imp 8012 1769
imp 8424 80
imp 8425 80
all 8426
imp 8427 80
imp 8428 80
all 8429
imp 8430 80
* 663 7013
s 8432
= 120 8433
imp 8434 80
all 8435
imp 8436 80
* 1 8433
+ 8438 17
= 7299 8439
imp 8440 80
all 8441
imp 8442 80
imp 8443 80
imp 8437 8444
imp 8445 80
= 7 8055
imp 8447 80
all 8448
imp 8449 80
+ 8060 5
= 5758 8451
imp 8452 80
all 8453
imp 8454 80
imp 8455 80
imp 8450 8456
imp 8457 80
imp 8458 1822
imp 8446 8459
imp 1787 8460
imp 1782 8461
imp 8431 8462
imp 8423 8463
imp 8415 8464
imp 8407 8465
imp 8384 8466
imp 8357 8467
imp 1475 8468
all 8469
all 8470
all 8471
all 8472
all 8473
all 8474
all 8475
all 8476
* 119 5758
s 8478
= 7 8479
imp 8480 80
all 8481
imp 8482 80
* 1 8479
+ 8484 5
= 7013 8485
imp 8486 80
all 8487
imp 8488 80
imp 8489 80
imp 8483 8490
imp 8491 80
* 148 8336
s 8493
= 120 8494
imp 8495 80
all 8496
imp 8497 80
v n39
* 1 8494
+ 8500 17
= 8499 8501
imp 8502 80
all 8503
imp 8504 80
imp 8505 80
imp 8498 8506
imp 8507 80
imp 8508 8162
imp 8509 80
imp 8510 80
all 8511
imp 8512 80
imp 8513 80
all 8514
imp 8515 80
imp 8492 8516
imp 1479 8517
all 8518
all 8519
= 5531 1547
imp 8521 80
all 8522
imp 8523 80
imp 8524 80
imp 1545 8525
imp 8526 80
= 7 8494
imp 8528 80
all 8529
imp 8530 80
+ 8500 5
= 8499 8532
imp 8533 80
all 8534
imp 8535 80
imp 8536 80
imp 8531 8537
imp 8538 80
imp 8539 1017
imp 8540 80
imp 8541 80
imp 8135 8542
imp 8543 80
imp 8544 80
all 8545
imp 8546 80
imp 8547 80
all 8548
imp 8549 80
imp 8527 8550
imp 1479 8551
all 8552
all 8553
* 1594 7866
s 8555
= 120 8556
imp 8557 80
all 8558
imp 8559 80
* 1 8556
+ 8561 17
= 8126 8562
imp 8563 80
all 8564
imp 8565 80
imp 8566 80
imp 8560 8567
imp 8568 80
imp 8569 1685
imp 8570 80
imp 8571 80
all 8572
imp 8573 80
imp 8574 80
all 8575
imp 8576 80
imp 8189 1713
imp 8578 80
imp 8579 80
all 8580
imp 8581 80
imp 8582 80
all 8583
imp 8584 80
imp 8212 1741
imp 8586 80
imp 8587 80
all 8588
imp 8589 80
imp 8590 80
all 8591
imp 8592 80
= 5531 1757
imp 8594 80
all 8595
imp 8596 80
imp 8597 80
imp 1755 8598
imp 8599 80
imp 8600 1769
imp 8601 80
imp 8602 80
all 8603
imp 8604 80
imp 8605 80
all 8606
imp 8607 80
* 663 7299
s 8609
= 120 8610
imp 8611 80
all 8612
imp 8613 80
* 1 8610
+ 8615 17
= 7585 8616
imp 8617 80
all 8618
imp 8619 80
imp 8620 80
imp 8614 8621
imp 8622 80
= 7 8268
imp 8624 80
all 8625
imp 8626 80
+ 8273 5
= 7013 8628
imp 8629 80
all 8630
imp 8631 80
imp 8632 80
imp 8627 8633
imp 8634 80
imp 8635 1822
imp 8623 8636
imp 1787 8637
imp 1782 8638
imp 8608 8639
imp 8593 8640
imp 8585 8641
imp 8577 8642
imp 8554 8643
imp 8520 8644
imp 1475 8645
all 8646
all 8647
all 8648
all 8649
all 8650
all 8651
all 8652
all 8653
all 8654
* 119 7013
s 8656
= 7 8657
imp 8658 80
all 8659
imp 8660 80
* 1 8657
+ 8662 5
= 7299 8663
imp 8664 80
all 8665
imp 8666 80
imp 8667 80
imp 8661 8668
imp 8669 80
* 148 8499
s 8671
= 120 8672
imp 8673 80
all 8674
imp 8675 80
v n40
* 1 8672
+ 8678 17
= 8677 8679
imp 8680 80
all 8681
imp 8682 80
imp 8683 80
imp 8676 8684
imp 8685 80
imp 8686 8372
imp 8687 80
imp 8688 80
all 8689
imp 8690 80
imp 8691 80
all 8692
imp 8693 80
imp 8670 8694
imp 1479 8695
all 8696
all 8697
= 7 8672
imp 8699 80
all 8700
imp 8701 80
+ 8678 5
= 8677 8703
imp 8704 80
all 8705
imp 8706 80
imp 8707 80
imp 8702 8708
imp 8709 80
imp 8710 1017
imp 8711 80
imp 8712 80
imp 8345 8713
imp 8714 80
imp 8715 80
all 8716
imp 8717 80
imp 8718 80
all 8719
imp 8720 80
imp 1554 8721
imp 1479 8722
all 8723
all 8724
* 1594 8126
s 8726
= 120 8727
imp 8728 80
all 8729
imp 8730 80
* 1 8727
+ 8732 17
= 8336 8733
imp 8734 80
all 8735
imp 8736 80
imp 8737 80
imp 8731 8738
imp 8739 80
imp 8740 1685
imp 8741 80
imp 8742 80
all 8743
imp 8744 80
imp 8745 80
all 8746
imp 8747 80
imp 8399 1713
imp 8749 80
imp 8750 80
all 8751
imp 8752 80
imp 8753 80
all 8754
imp 8755 80
imp 7929 1741
imp 8757 80
imp 8758 80
all 8759
imp 8760 80
imp 8761 80
all 8762
imp 8763 80
* 663 7585
s 8765
= 120 8766
imp 8767 80
all 8768
imp 8769 80
* 1 8766
+ 8771 17
= 7866 8772
imp 8773 80
all 8774
imp 8775 80
imp 8776 80
imp 8770 8777
imp 8778 80
= 7 8433
imp 8780 80
all 8781
imp 8782 80
+ 8438 5
= 7299 8784
imp 8785 80
all 8786
imp 8787 80
imp 8788 80
imp 8783 8789
imp 8790 80
imp 8791 1822
imp 8779 8792
imp 1787 8793
imp 1782 8794
imp 1777 8795
imp 8764 8796
imp 8756 8797
imp 8748 8798
imp 8725 8799
imp 8698 8800
imp 1475 8801
all 8802
all 8803
all 8804
all 8805
all 8806
all 8807
all 8808
all 8809
all 8810
all 8811
= 7585 1487
imp 8813 80
all 8814
imp 8815 80
imp 8816 80
imp 1485 8817
imp 8818 80
* 148 8677
s 8820
= 120 8821
imp 8822 80
all 8823
imp 8824 80
v n41
* 1 8821
+ 8827 17
= 8826 8828
imp 8829 80
all 8830
imp 8831 80
imp 8832 80
imp 8825 8833
imp 8834 80
imp 8835 8542
imp 8836 80
imp 8837 80
all 8838
imp 8839 80
imp 8840 80
all 8841
imp 8842 80
imp 8819 8843
imp 1479 8844
all 8845
all 8846
= 7 8821
imp 8848 80
all 8849
imp 8850 80
+ 8827 5
= 8826 8852
imp 8853 80
all 8854
imp 8855 80
imp 8856 80
imp 8851 8857
imp 8858 80
imp 8859 1017
imp 8860 80
imp 8861 80
imp 8508 8862
imp 8863 80
imp 8864 80
all 8865
imp 8866 80
imp 8867 80
all 8868
imp 8869 80
imp 1554 8870
imp 1479 8871
all 8872
all 8873
* 1594 8336
s 8875
= 120 8876
imp 8877 80
all 8878
imp 8879 80
* 1 8876
+ 8881 17
= 8499 8882
imp 8883 80
all 8884
imp 8885 80
imp 8886 80
imp 8880 8887
imp 8888 80
imp 8889 1685
imp 8890 80
imp 8891 80
all 8892
imp 8893 80
imp 8894 80
all 8895
imp 8896 80
imp 8569 1713
imp 8898 80
imp 8899 80
all 8900
imp 8901 80
imp 8902 80
all 8903
imp 8904 80
= 7585 1729
imp 8906 80
all 8907
imp 8908 80
imp 8909 80
imp 1727 8910
imp 8911 80
imp 8912 1741
imp 8913 80
imp 8914 80
all 8915
imp 8916 80
imp 8917 80
all 8918
imp 8919 80
* 663 7866
s 8921
= 120 8922
imp 8923 80
all 8924
imp 8925 80
* 1 8922
+ 8927 17
= 8126 8928
imp 8929 80
all 8930
imp 8931 80
imp 8932 80
imp 8926 8933
imp 8934 80
= 7 8610
imp 8936 80
all 8937
imp 8938 80
+ 8615 5
= 7585 8940
imp 8941 80
all 8942
imp 8943 80
imp 8944 80
imp 8939 8945
imp 8946 80
imp 8947 1822
imp 8935 8948
imp 1787 8949
imp 1782 8950
imp 1777 8951
imp 8920 8952
imp 8905 8953
imp 8897 8954
imp 8874 8955
imp 8847 8956
imp 1475 8957
all 8958
all 8959
all 8960
all 8961
all 8962
all 8963
all 8964
all 8965
all 8966
all 8967
all 8968
* 148 8826
s 8970
= 120 8971
imp 8972 80
all 8973
imp 8974 80
v n42
* 1 8971
+ 8977 17
= 8976 8978
imp 8979 80
all 8980
imp 8981 80
imp 8982 80
imp 8975 8983
imp 8984 80
imp 8985 8713
imp 8986 80
imp 8987 80
all 8988
imp 8989 80
imp 8990 80
all 8991
imp 8992 80
imp 1494 8993
imp 1479 8994
all 8995
all 8996
= 7 8971
imp 8998 80
all 8999
imp 9000 80
+ 8977 5
= 8976 9002
imp 9003 80
all 9004
imp 9005 80
imp 9006 80
imp 9001 9007
imp 9008 80
imp 9009 1017
imp 9010 80
imp 9011 80
imp 8686 9012
imp 9013 80
imp 9014 80
all 9015
imp 9016 80
imp 9017 80
all 9018
imp 9019 80
imp 1554 9020
imp 1479 9021
all 9022
all 9023
* 1594 8499
s 9025
= 120 9026
imp 9027 80
all 9028
imp 9029 80
* 1 9026
+ 9031 17
= 8677 9032
imp 9033 80
all 9034
imp 9035 80
imp 9036 80
imp 9030 9037
imp 9038 80
imp 9039 1685
imp 9040 80
imp 9041 80
all 9042
imp 9043 80
imp 9044 80
all 9045
imp 9046 80
imp 8740 1713
imp 9048 80
imp 9049 80
all 9050
imp 9051 80
imp 9052 80
all 9053
imp 9054 80
* 663 8126
s 9056
= 120 9057
imp 9058 80
all 9059
imp 9060 80
* 1 9057
+ 9062 17
= 8336 9063
imp 9064 80
all 9065
imp 9066 80
imp 9067 80
imp 9061 9068
imp 9069 80
= 7 8766
imp 9071 80
all 9072
imp 9073 80
+ 8771 5
= 7866 9075
imp 9076 80
all 9077
imp 9078 80
imp 9079 80
imp 9074 9080
imp 9081 80
imp 9082 1822
imp 9070 9083
imp 1787 9084
imp 1782 9085
imp 1777 9086
imp 1749 9087
imp 9055 9088
imp 9047 9089
imp 9024 9090
imp 8997 9091
imp 1475 9092
all 9093
all 9094
all 9095
all 9096
all 9097
all 9098
all 9099
all 9100
all 9101
all 9102
all 9103
all 9104
* 148 8976
s 9106
= 120 9107
imp 9108 80
all 9109
imp 9110 80
v n43
* 1 9107
+ 9113 17
= 9112 9114
imp 9115 80
all 9116
imp 9117 80
imp 9118 80
imp 9111 9119
imp 9120 80
= 8826 1517
imp 9122 80
all 9123
imp 9124 80
imp 9125 80
imp 1515 9126
imp 9127 80
imp 9128 1017
imp 9129 80
imp 9130 80
imp 9121 9131
imp 9132 80
imp 9133 80
all 9134
imp 9135 80
imp 9136 80
all 9137
imp 9138 80
imp 1494 9139
imp 1479 9140
all 9141
all 9142
= 8826 1559
imp 9144 80
all 9145
imp 9146 80
imp 9147 80
imp 1558 9148
imp 9149 80
= 7 9107
imp 9151 80
all 9152
imp 9153 80
+ 9113 5
= 9112 9155
imp 9156 80
all 9157
imp 9158 80
imp 9159 80
imp 9154 9160
imp 9161 80
imp 9162 1017
imp 9163 80
imp 9164 80
imp 9150 9165
imp 9166 80
imp 9167 80
all 9168
imp 9169 80
imp 9170 80
all 9171
imp 9172 80
imp 1554 9173
imp 1479 9174
all 9175
all 9176
* 1594 8677
s 9178
= 120 9179
imp 9180 80
all 9181
imp 9182 80
* 1 9179
+ 9184 17
= 8826 9185
imp 9186 80
all 9187
imp 9188 80
imp 9189 80
imp 9183 9190
imp 9191 80
imp 9192 1685
imp 9193 80
imp 9194 80
all 9195
imp 9196 80
imp 9197 80
all 9198
imp 9199 80
= 8499 1701
imp 9201 80
all 9202
imp 9203 80
imp 9204 80
imp 1699 9205
imp 9206 80
imp 9207 1713
imp 9208 80
imp 9209 80
all 9210
imp 9211 80
imp 9212 80
all 9213
imp 9214 80
* 663 8336
s 9216
= 120 9217
imp 9218 80
all 9219
imp 9220 80
* 1 9217
+ 9222 17
= 8499 9223
imp 9224 80
all 9225
imp 9226 80
imp 9227 80
imp 9221 9228
imp 9229 80
= 8126 1810
imp 9231 80
all 9232
imp 9233 80
imp 9234 80
imp 1808 9235
imp 9236 80
imp 9237 1822
imp 9230 9238
imp 1787 9239
imp 1782 9240
imp 1777 9241
imp 1749 9242
imp 9215 9243
imp 9200 9244
imp 9177 9245
imp 9143 9246
imp 1475 9247
all 9248
all 9249
all 9250
all 9251
all 9252
all 9253
all 9254
all 9255
all 9256
all 9257
all 9258
all 9259
all 9260
* 148 9112
s 9262
= 120 9263
imp 9264 80
all 9265
imp 9266 80
v n44
* 1 9263
+ 9269 17
= 9268 9270
imp 9271 80
all 9272
imp 9273 80
imp 9274 80
imp 9267 9275
imp 9276 80
imp 9277 1527
imp 9278 80
imp 9279 80
all 9280
imp 9281 80
imp 9282 80
all 9283
imp 9284 80
imp 1494 9285
imp 1479 9286
all 9287
all 9288
= 7 9263
imp 9290 80
all 9291
imp 9292 80
+ 9269 5
= 9268 9294
imp 9295 80
all 9296
imp 9297 80
imp 9298 80
imp 9293 9299
imp 9300 80
imp 9301 1017
imp 9302 80
imp 9303 80
imp 1566 9304
imp 9305 80
imp 9306 80
all 9307
imp 9308 80
imp 9309 80
all 9310
imp 9311 80
imp 1554 9312
imp 1479 9313
all 9314
all 9315
* 1594 8826
s 9317
= 120 9318
imp 9319 80
all 9320
imp 9321 80
* 1 9318
+ 9323 17
= 8976 9324
imp 9325 80
all 9326
imp 9327 80
imp 9328 80
imp 9322 9329
imp 9330 80
imp 9331 1685
imp 9332 80
imp 9333 80
all 9334
imp 9335 80
imp 9336 80
all 9337
imp 9338 80
* 663 8499
s 9340
= 120 9341
imp 9342 80
all 9343
imp 9344 80
* 1 9341
+ 9346 17
= 8677 9347
imp 9348 80
all 9349
imp 9350 80
imp 9351 80
imp 9345 9352
imp 9353 80
imp 9354 1823
imp 1787 9355
imp 1782 9356
imp 1777 9357
imp 1749 9358
imp 1721 9359
imp 9339 9360
imp 9316 9361
imp 9289 9362
imp 1475 9363
all 9364
all 9365
all 9366
all 9367
all 9368
all 9369
all 9370
all 9371
all 9372
all 9373
all 9374
all 9375
all 9376
all 9377
v n45
= 9379 1502
imp 9380 80
all 9381
imp 9382 80
imp 9383 80
imp 1500 9384
imp 9385 80
imp 9386 1527
imp 9387 80
imp 9388 80
all 9389
imp 9390 80
imp 9391 80
all 9392
imp 9393 80
imp 1494 9394
imp 1479 9395
all 9396
all 9397
= 9379 1571
imp 9399 80
all 9400
imp 9401 80
imp 9402 80
imp 1570 9403
imp 9404 80
imp 9405 1017
imp 9406 80
imp 9407 80
imp 1566 9408
imp 9409 80
imp 9410 80
all 9411
imp 9412 80
imp 9413 80
all 9414
imp 9415 80
imp 1554 9416
imp 1479 9417
all 9418
all 9419
= 9112 1602
imp 9421 80
all 9422
imp 9423 80
imp 9424 80
imp 1600 9425
imp 9426 80
imp 9427 1685
imp 9428 80
imp 9429 80
all 9430
imp 9431 80
imp 9432 80
all 9433
imp 9434 80
= 8826 1795
imp 9436 80
all 9437
imp 9438 80
imp 9439 80
imp 1793 9440
imp 9441 80
imp 9442 1823
imp 1787 9443
imp 1782 9444
imp 1777 9445
imp 1749 9446
imp 1721 9447
imp 9435 9448
imp 9420 9449
imp 9398 9450
imp 1475 9451
all 9452
all 9453
all 9454
all 9455
all 9456
all 9457
all 9458
all 9459
all 9460
all 9461
all 9462
all 9463
all 9464
all 9465
all 9466
mp 1850 2199 2199
spec 1849 1174 9468
spec 9467 1167 9469
spec 9378 843 9470
spec 9261 836 9471
spec 9105 554 9472
spec 8969 898 9473
spec 8812 234 9474
spec 8655 1195 9475
spec 8477 278 9476
spec 8314 1184 9477
spec 8100 531 9478
spec 7840 350 9479
spec 7558 147 9480
spec 7272 17 9481
spec 6986 1 9482
spec 6701 218 9483
spec 6417 192 9484
= 6151 1629
imp 9486 80
all 9487
imp 9488 80
= 6156 279
imp 9490 80
all 9491
imp 9492 80
= 6156 5
imp 9494 80
all 9495
imp 9496 80
imp 9497 9497
imp 9493 9498
= 6418 17
imp 9500 80
all 9501
imp 9502 80
= 6418 5
imp 9504 80
all 9505
imp 9506 80
imp 94 9507
imp 9503 9508
all 9509
spec 111 1184 2199
spec 9510 1184 9511
spec 9499 278 9512
spec 83 1184 2199
mp 9489 9513 9514
mp 6155 9515 2199
mp 6155 9485 9516
mp 6150 9517 2199
mp 6096 9518 2199
mp 6036 9519 2199
mp 6008 9520 2199
mp 5982 9521 2199
mp 5398 9522 2199
spec 88 531 2199
mp 4670 9523 9524
mp 5956 9525 2199
mp 5951 9526 2199
mp 5936 9527 2199
mp 5920 9528 2199
intro 9529
= 5913 1
= 5914 1
+ 17 147
= 1 6403
= 6403 1
+ 9533 0
add0 9533
law 9537
+ 1 0
= 6403 9539
+ 1 164
= 211 9541
spec 15 147 2199
spec 9542 17 9543
refl 5919
law 9545
subst 9540 5918 9533 9544 9546
subst 9535 9536 9533 9538 9547
subst 9534 5919 9533 9548 9546
subst 9532 9533 5919 9549 9544
+ 5916 670
+ 5916 5918
= 9551 9552
+ 1 5913
+ 1 5914
= 9554 9555
= 5913 5914
imp 9556 9557
+ 1 6685
= 9559 13
= 6685 5
imp 9560 9561
all 9562
spec 46 670 2199
spec 9563 5918 9564
spec 9558 5916 9565
* 1629 278
+ 6686 9567
+ 9568 5913
= 9569 1
+ 5913 670
+ 6685 5913
= 9572 1
+ 185 216
+ 192 653
= 9575 1
+ 202 653
+ 9577 5915
+ 185 202
+ 9579 9567
= 9580 1
refl 9552
law 9582
+ 1 202
+ 9584 9567
+ 9568 5914
= 9585 9586
+ 164 147
= 1 185
refl 202
law 9590
subst 9589 202 9588 2199 9591
+ 350 164
+ 9593 1
+ 9594 9567
= 9595 9586
+ 98 17
= 1 202
refl 653
law 9599
subst 9598 653 9597 2199 9600
+ 9593 1819
+ 9602 9567
= 9603 1
* 531 552
+ 9605 552
+ 164 9606
+ 147 9607
+ 98 9608
+ 17 9609
= 1 9586
= 9586 1
+ 98 9607
+ 9613 9533
* 552 278
+ 9615 278
+ 350 9616
+ 147 9617
+ 98 164
+ 9618 9619
= 9620 1
+ 17 9608
+ 98 9622
+ 147 99
+ 147 1
+ 98 9625
= 9624 9626
+ 164 8
+ 5 211
= 9628 9629
all 9630
spec 34 98 2199
spec 9631 17 9632
spec 9627 9608 9633
+ 9607 9533
+ 98 9635
+ 9617 9619
+ 147 9637
= 9638 9625
= 9637 1
+ 147 9606
+ 17 9641
+ 164 9642
+ 164 9616
+ 98 9644
+ 350 9645
= 9646 1
+ 164 9641
+ 17 9648
+ 350 9644
+ 98 9650
= 9651 99
+ 350 211
+ 164 670
= 9653 9654
+ 520 8
+ 5 1778
= 9656 9657
all 9658
spec 34 164 2199
spec 9659 147 9660
spec 9655 9606 9661
refl 9649
law 9663
subst 9652 9648 9608 9662 9664
+ 350 99
+ 98 670
= 9666 9667
spec 9659 17 9660
spec 9668 9641 9669
subst 9647 9649 9622 9665 9670
+ 9606 9533
+ 164 9672
+ 9616 9619
+ 350 9674
= 9675 670
= 9674 1
+ 147 552
+ 17 9678
+ 9605 9679
+ 164 278
+ 98 9681
+ 9615 9682
= 9683 1
+ 9605 9678
+ 17 9685
+ 9615 9681
+ 98 9687
= 9688 99
+ 9615 211
+ 9615 1
+ 164 9691
= 9690 9692
* 278 1195
+ 9694 8
+ 9694 1
+ 5 9696
= 9695 9697
all 9698
spec 34 9605 2199
spec 9699 147 9700
spec 9693 552 9701
refl 9686
law 9703
subst 9689 9685 9641 9702 9704
+ 9615 99
+ 98 9691
= 9706 9707
spec 9699 17 9700
spec 9708 9678 9709
subst 9684 9686 9642 9705 9710
+ 552 9533
+ 9605 9712
+ 278 9619
+ 9615 9714
= 9715 9691
= 9714 1
+ 552 147
+ 17 9718
+ 278 164
+ 98 9720
= 9721 99
+ 1 278
= 4999 9723
spec 15 552 2199
spec 9724 147 9725
refl 9719
law 9727
subst 9722 9718 9678 9726 9728
+ 278 99
+ 98 4999
= 9730 9731
+ 1195 8
+ 5 5323
= 9733 9734
all 9735
spec 34 552 2199
spec 9736 17 9737
spec 9732 147 9738
subst 9717 9719 9679 9729 9739
refl 9713
law 9741
subst 9716 9712 9679 9740 9742
+ 9616 1
+ 9615 4999
= 9744 9745
+ 9694 5
+ 9747 1
= 9748 9695
all 9749
spec 23 9605 2199
spec 9750 552 9751
spec 9746 9533 9752
subst 9677 9713 9680 9743 9753
subst 9677 9680 9642 9711 9754
refl 9673
law 9756
subst 9676 9672 9642 9755 9757
+ 9617 1
+ 350 9744
= 9759 9760
+ 5913 1
= 9762 9656
all 9763
spec 23 164 2199
spec 9764 9606 9765
spec 9761 9533 9766
subst 9640 9673 9643 9758 9767
subst 9640 9643 9622 9671 9768
refl 9636
law 9770
subst 9639 9635 9622 9769 9771
+ 9618 1
+ 147 9759
= 9773 9774
+ 164 5
+ 9776 1
= 9777 9628
all 9778
spec 23 98 2199
spec 9779 9607 9780
spec 9775 9533 9781
subst 9621 9636 9623 9772 9782
subst 9621 9623 9610 9634 9783
+ 9613 5918
+ 9618 5914
= 9786 9773
refl 9785
law 9788
subst 9787 5918 9533 9544 9789
= 9586 9555
= 9568 1
+ 9619 9606
+ 147 350
+ 9794 1
+ 147 670
= 9795 9796
spec 9779 164 9780
spec 9797 9606 9798
+ 9619 5915
+ 9794 9567
= 9801 9795
= 9567 1
+ 51 531
* 9804 552
+ 51 552
* 9806 278
= 9807 1
+ 552 9605
spec 9724 9605 9725
* 51 552
+ 9811 9605
* 51 278
+ 9813 9615
+ 1 9615
= 9814 9815
spec 53 552 2199
refl 9812
law 9818
subst 9816 9811 552 9817 9819
* 9806 1
* 552 1
+ 52 9822
= 9821 9823
+ 51 5
* 9825 1
+ 52 56
= 9826 9827
all 9828
spec 77 51 2199
spec 9829 531 9830
spec 9824 552 9831
subst 9808 9812 9809 9820 9832
subst 9808 9809 9606 9810 9833
* 1 278
= 9567 9835
= 1629 1
+ 531 51
+ 1 552
= 4666 9839
spec 15 531 2199
spec 9840 51 9841
+ 552 51
= 1 9843
= 9843 1
+ 531 0
s 9846
+ 552 0
s 9848
s 1
= 9849 9850
add0 531
law 9852
refl 9847
law 9854
subst 9851 9846 531 9853 9855
addS 531 0
law 9857
subst 9845 9847 1184 9856 9858
refl 9838
law 9860
subst 9844 9838 1184 9859 9861
subst 9837 9838 9804 9842 9862
refl 5915
law 9864
subst 9836 1184 9804 9863 9865
subst 9803 9805 9606 9834 9866
refl 9800
law 9868
subst 9802 5915 9606 9867 9869
+ 1 9567
= 9568 9871
+ 1 350
= 670 9873
spec 15 164 2199
spec 9874 98 9875
refl 5916
law 9877
subst 9872 5914 9619 9876 9878
subst 9792 9800 9793 9870 9879
subst 9792 9793 9613 9799 9880
subst 9791 5916 9613 9881 9583
subst 9612 9785 9614 9790 9882
subst 9612 9614 9610 9784 9883
subst 9611 9552 9610 9884 9583
+ 147 164
+ 98 9886
+ 17 9887
+ 9888 9606
+ 164 350
+ 147 9890
+ 98 9891
+ 9892 9616
= 9893 1
+ 9887 9606
+ 17 9895
+ 9891 9616
+ 98 9897
= 9898 99
= 9897 1
+ 9886 9606
+ 98 9901
+ 9890 9616
+ 147 9903
= 9904 9625
+ 9890 1
= 9906 9654
+ 350 5
+ 9908 1
+ 350 8
= 9909 9910
all 9911
spec 23 147 2199
spec 9912 164 9913
spec 9907 9606 9914
refl 9902
law 9916
subst 9905 9901 9608 9915 9917
+ 9891 1
+ 147 9906
= 9919 9920
spec 9779 9886 9780
spec 9921 9606 9922
subst 9900 9902 9609 9918 9923
refl 9896
law 9925
subst 9899 9895 9609 9924 9926
+ 9892 1
+ 98 9919
= 9928 9929
+ 147 5
+ 9931 1
+ 147 8
= 9932 9933
all 9934
spec 23 17 2199
spec 9935 9887 9936
spec 9930 9606 9937
subst 9894 9896 9610 9927 9938
+ 9888 5915
+ 9892 9567
= 9941 9928
refl 9940
law 9943
subst 9942 5915 9606 9867 9944
= 9603 9871
+ 9588 9597
= 9602 1
+ 17 98
+ 9886 9949
+ 98 147
+ 9890 9951
= 9952 1
+ 17 9619
+ 147 9954
+ 98 9794
+ 164 9956
= 9957 1
+ 147 9619
+ 17 9959
+ 164 9794
+ 98 9961
= 9962 99
+ 164 9625
+ 147 211
= 9964 9965
+ 5 670
= 9910 9967
all 9968
spec 34 147 2199
spec 9969 98 9970
spec 9966 164 9971
refl 9960
law 9973
subst 9963 9959 9887 9972 9974
+ 164 99
+ 98 211
= 9976 9977
spec 9969 17 9970
spec 9978 9619 9979
subst 9958 9960 9888 9975 9980
+ 164 9949
+ 147 9982
+ 350 9951
+ 164 9984
= 9985 211
= 9984 1
+ 17 5914
+ 98 6686
= 9989 99
refl 9988
law 9991
subst 9990 5914 9619 9876 9992
spec 9668 98 9669
subst 9987 9988 9954 9993 9994
refl 9983
law 9996
subst 9986 9982 9954 9995 9997
spec 9907 9949 9914
subst 9953 9983 9955 9998 9999
subst 9953 9955 9888 9981 10000
+ 9886 9597
+ 9890 1819
= 10003 9906
+ 1 147
= 9625 10005
spec 15 98 2199
spec 10006 17 10007
refl 10002
law 10009
subst 10004 9597 9949 10008 10010
+ 1 1819
= 9602 10012
spec 9874 147 9875
refl 9947
law 10015
subst 10013 9588 9886 10014 10016
subst 9948 10002 9950 10011 10017
subst 9948 9950 9888 10001 10018
+ 9947 5915
refl 10020
law 10021
subst 9946 9947 9888 10019 10022
subst 9604 9940 9889 9945 10023
subst 9604 9889 9610 9939 10024
subst 9604 9610 9552 9885 10025
subst 9596 9597 653 9601 10026
subst 9587 9588 202 9592 10027
subst 9581 9552 9552 9583 10028
subst 9576 9578 9552 10029 2199
+ 1 653
= 9572 10031
+ 520 350
= 1 192
refl 185
law 10035
subst 10034 185 10033 2199 10036
+ 216 520
+ 10038 1
= 9572 10039
= 1 653
refl 216
law 10042
subst 10041 216 8 2199 10043
+ 350 520
+ 5 10045
+ 1 10046
+ 10033 8
+ 10038 18
= 1 10049
= 10049 1
+ 10045 13
+ 520 216
+ 5 17
+ 10053 10054
= 10055 1
+ 5 520
+ 1 10057
+ 350 10058
+ 17 216
+ 5 10060
+ 520 10061
= 10062 1
+ 350 10057
+ 1 10064
+ 520 10060
+ 5 10066
= 10067 8
+ 520 25
+ 17 1778
= 10069 10070
+ 216 8
+ 216 1
+ 5 10073
= 10072 10074
all 10075
spec 34 350 2199
spec 10076 5 10077
spec 10071 520 10078
refl 10065
law 10080
subst 10068 10064 10046 10079 10081
spec 10076 1 10077
spec 9658 10057 10083
subst 10063 10065 10047 10082 10084
+ 520 13
+ 350 10086
+ 216 10054
+ 520 10088
= 10089 1778
= 10088 1
+ 5 6685
= 10092 8
+ 1 216
= 10073 10094
spec 15 520 2199
spec 10095 5 10096
refl 9554
law 10098
subst 10093 5913 10057 10097 10099
+ 653 8
+ 5 1615
= 10101 10102
all 10103
spec 34 520 2199
spec 10104 1 10105
spec 10075 5 10106
subst 10091 9554 10058 10100 10107
refl 10087
law 10109
subst 10090 10086 10058 10108 10110
+ 10053 1
+ 520 10073
= 10112 10113
+ 216 5
+ 10115 1
= 10116 10072
all 10117
spec 23 350 2199
spec 10118 520 10119
spec 10114 13 10120
subst 10056 10087 10059 10111 10121
subst 10056 10059 10047 10085 10122
+ 10045 8
+ 10053 18
= 10125 10112
= 25 42
spec 15 5 2199
spec 10127 1 10128
refl 10124
law 10130
subst 10126 8 13 10129 10131
+ 1 18
= 10049 10133
spec 10095 350 10096
refl 10048
law 10136
subst 10134 10033 10045 10135 10137
subst 10051 10124 10052 10132 10138
subst 10051 10052 10047 10123 10139
subst 10050 10048 10047 10140 10137
+ 10057 9873
+ 10060 10057
= 10143 1
+ 1 10045
+ 5 10145
+ 98 8
+ 5 99
= 10147 10148
all 10149
spec 34 5 2199
spec 10150 1 10151
spec 32 10045 10152
+ 520 9873
+ 5 10154
+ 216 10057
+ 17 10156
= 10157 25
= 10156 1
+ 1 10033
+ 5 10038
= 10161 8
refl 10160
law 10163
subst 10162 10033 10045 10135 10164
spec 10075 350 10106
subst 10159 10160 10145 10165 10166
refl 10155
law 10168
subst 10158 10154 10145 10167 10169
+ 10060 1
+ 17 10073
= 10171 10172
+ 98 5
+ 10174 1
= 10175 10147
all 10176
spec 23 5 2199
spec 10177 520 10178
spec 10173 9873 10179
subst 10144 10155 10146 10170 10180
subst 10144 10146 10047 10153 10181
+ 10057 670
+ 10060 5913
= 10184 10171
+ 1 520
= 1778 10186
spec 15 350 2199
spec 10187 1 10188
refl 10183
law 10190
subst 10185 670 9873 10189 10191
= 9572 9554
refl 9571
law 10194
subst 10193 5913 10057 10097 10195
subst 9573 10183 10142 10192 10196
subst 9573 10142 10047 10182 10197
subst 9573 10047 10048 10141 10198
subst 10040 8 216 10044 10199
subst 10032 10033 185 10037 10200
subst 9573 9574 9552 10030 10201
= 9554 9572
= 1 9568
= 1 6685
refl 5913
law 10206
subst 10205 5913 5916 2199 10207
subst 10204 5916 5913 10208 9878
subst 10203 5913 5916 10209 10195
subst 9570 9571 9552 10202 10210
mp 9553 9566 10211
subst 9531 5918 5919 9550 10212
mp 5920 9530 10213
intro 10214
= 221 552
imp 10216 80
all 10217
= 6685 9568
= 1139 278
imp 10220 80
all 10221
imp 10222 80
+ 220 98
s 10224
* 10225 5
s 10226
= 277 10227
imp 10228 80
all 10229
imp 10230 80
* 1 10227
+ 10232 164
= 17 10233
imp 10234 80
all 10235
imp 10236 80
imp 10237 80
imp 10231 10238
imp 10239 80
+ 220 147
= 7 10241
imp 10242 80
all 10243
imp 10244 80
imp 10245 5610
all 10246
imp 10247 80
imp 10240 10248
imp 10249 80
imp 10250 80
imp 144 10251
imp 10252 80
imp 10253 80
all 10254
imp 10255 80
imp 10256 80
all 10257
imp 10258 80
= 664 10227
imp 10260 80
all 10261
imp 10262 80
+ 10232 520
= 17 10264
imp 10265 80
all 10266
imp 10267 80
imp 10268 80
imp 10263 10269
imp 10270 80
imp 3757 5591
imp 10272 80
imp 10273 80
all 10274
imp 10275 80
imp 10276 80
all 10277
imp 10278 80
imp 10279 440
imp 10280 80
imp 10281 80
imp 183 10282
imp 10283 80
imp 10284 80
all 10285
imp 10286 80
imp 10287 80
all 10288
imp 10289 80
imp 10245 10290
all 10291
imp 10292 80
imp 10271 10293
imp 10294 80
imp 10295 80
imp 144 10296
imp 10297 80
imp 10298 80
all 10299
imp 10300 80
imp 10301 80
all 10302
imp 10303 80
= 5411 10227
imp 10305 80
all 10306
imp 10307 80
+ 10232 653
= 17 10309
imp 10310 80
all 10311
imp 10312 80
imp 10313 80
imp 10308 10314
imp 10315 80
* 184 3868
s 10317
= 120 10318
imp 10319 80
all 10320
imp 10321 80
* 1 10318
+ 10323 17
= 5531 10324
imp 10325 80
all 10326
imp 10327 80
imp 10328 80
imp 10322 10329
imp 10330 80
imp 10331 5591
imp 10332 80
imp 10333 80
all 10334
imp 10335 80
imp 10336 80
all 10337
imp 10338 80
imp 10339 440
imp 10340 80
imp 10341 80
imp 183 10342
imp 10343 80
imp 10344 80
all 10345
imp 10346 80
imp 10347 80
all 10348
imp 10349 80
imp 10245 10350
all 10351
imp 10352 80
imp 10316 10353
imp 10354 80
imp 10355 80
imp 144 10356
imp 10357 80
imp 10358 80
all 10359
imp 10360 80
imp 10361 80
all 10362
imp 10363 80
+ 315 1
= 10365 10227
imp 10366 80
all 10367
imp 10368 80
+ 10232 185
= 17 10370
imp 10371 80
all 10372
imp 10373 80
imp 10374 80
imp 10369 10375
imp 10376 80
* 184 5758
s 10378
= 120 10379
imp 10380 80
all 10381
imp 10382 80
* 1 10379
+ 10384 17
= 7013 10385
imp 10386 80
all 10387
imp 10388 80
imp 10389 80
imp 10383 10390
imp 10391 80
imp 10392 5591
imp 10393 80
imp 10394 80
all 10395
imp 10396 80
imp 10397 80
all 10398
imp 10399 80
imp 10400 440
imp 10401 80
imp 10402 80
imp 183 10403
imp 10404 80
imp 10405 80
all 10406
imp 10407 80
imp 10408 80
all 10409
imp 10410 80
imp 10245 10411
all 10412
imp 10413 80
imp 10377 10414
imp 10415 80
imp 10416 80
imp 144 10417
imp 10418 80
imp 10419 80
all 10420
imp 10421 80
imp 10422 80
all 10423
imp 10424 80
s 10241
* 10426 5
s 10427
= 542 10428
imp 10429 80
all 10430
imp 10431 80
* 1 10428
+ 10433 192
= 17 10434
imp 10435 80
all 10436
imp 10437 80
imp 10438 80
imp 10432 10439
imp 10440 80
+ 220 164
= 7 10442
imp 10443 80
all 10444
imp 10445 80
* 184 7013
s 10447
= 120 10448
imp 10449 80
all 10450
imp 10451 80
* 1 10448
+ 10453 17
= 7299 10454
imp 10455 80
all 10456
imp 10457 80
imp 10458 80
imp 10452 10459
imp 10460 80
imp 10461 5818
imp 10462 80
imp 10463 80
all 10464
imp 10465 80
imp 10466 80
all 10467
imp 10468 80
imp 10469 440
imp 10470 80
imp 10471 80
imp 183 10472
imp 10473 80
imp 10474 80
all 10475
imp 10476 80
imp 10477 80
all 10478
imp 10479 80
imp 10446 10480
all 10481
imp 10482 80
imp 10441 10483
imp 10484 80
imp 10485 80
imp 144 10486
imp 10487 80
imp 10488 80
all 10489
imp 10490 80
imp 10491 80
all 10492
imp 10493 80
= 204 10428
imp 10495 80
all 10496
imp 10497 80
+ 10433 202
= 17 10499
imp 10500 80
all 10501
imp 10502 80
imp 10503 80
imp 10498 10504
imp 10505 80
* 184 5531
s 10507
= 120 10508
imp 10509 80
all 10510
imp 10511 80
* 1 10508
+ 10513 17
= 5758 10514
imp 10515 80
all 10516
imp 10517 80
imp 10518 80
imp 10512 10519
imp 10520 80
imp 10521 5818
imp 10522 80
imp 10523 80
all 10524
imp 10525 80
imp 10526 80
all 10527
imp 10528 80
imp 10529 440
imp 10530 80
imp 10531 80
imp 183 10532
imp 10533 80
imp 10534 80
all 10535
imp 10536 80
imp 10537 80
all 10538
imp 10539 80
imp 10446 10540
all 10541
imp 10542 80
imp 10506 10543
imp 10544 80
imp 10545 80
imp 144 10546
imp 10547 80
imp 10548 80
all 10549
imp 10550 80
imp 10551 80
all 10552
imp 10553 80
= 4754 10428
imp 10555 80
all 10556
imp 10557 80
+ 10433 216
= 17 10559
imp 10560 80
all 10561
imp 10562 80
imp 10563 80
imp 10558 10564
imp 10565 80
* 184 3748
s 10567
= 120 10568
imp 10569 80
all 10570
imp 10571 80
* 1 10568
+ 10573 17
= 3868 10574
imp 10575 80
all 10576
imp 10577 80
imp 10578 80
imp 10572 10579
imp 10580 80
imp 10581 5818
imp 10582 80
imp 10583 80
all 10584
imp 10585 80
imp 10586 80
all 10587
imp 10588 80
imp 10589 440
imp 10590 80
imp 10591 80
imp 183 10592
imp 10593 80
imp 10594 80
all 10595
imp 10596 80
imp 10597 80
all 10598
imp 10599 80
imp 10446 10600
all 10601
imp 10602 80
imp 10566 10603
imp 10604 80
imp 10605 80
imp 144 10606
imp 10607 80
imp 10608 80
all 10609
imp 10610 80
imp 10611 80
all 10612
imp 10613 80
= 146 10428
imp 10615 80
all 10616
imp 10617 80
+ 10433 98
= 17 10619
imp 10620 80
all 10621
imp 10622 80
imp 10623 80
imp 10618 10624
imp 10625 80
imp 10446 5837
all 10627
imp 10628 80
imp 10626 10629
imp 10630 80
imp 10631 80
imp 144 10632
imp 10633 80
imp 10634 80
all 10635
imp 10636 80
imp 10637 80
all 10638
imp 10639 80
* 279 1195
+ 6970 10641
= 1615 10642
imp 10640 10643
imp 10614 10644
imp 10554 10645
imp 10494 10646
s 10442
* 10648 5
s 10649
= 5921 10650
imp 10651 80
all 10652
imp 10653 80
* 1 10650
+ 10655 218
= 17 10656
imp 10657 80
all 10658
imp 10659 80
imp 10660 80
imp 10654 10661
imp 10662 80
+ 220 350
= 7 10664
imp 10665 80
all 10666
imp 10667 80
* 184 7299
s 10669
= 120 10670
imp 10671 80
all 10672
imp 10673 80
* 1 10670
+ 10675 17
= 7585 10676
imp 10677 80
all 10678
imp 10679 80
imp 10680 80
imp 10674 10681
imp 10682 80
+ 4247 1
= 10684 164
imp 10685 80
all 10686
imp 10687 80
imp 10688 209
= 211 3314
imp 10690 80
all 10691
imp 10692 80
= 217 4455
s 7013
= 120 10695
imp 10696 80
all 10697
imp 10698 80
imp 10699 273
all 10700
all 10701
s 5532
* 10703 5
s 10704
= 277 10705
imp 10706 80
all 10707
imp 10708 80
* 1 10705
+ 10710 164
= 17 10711
imp 10712 80
all 10713
imp 10714 80
imp 10715 80
imp 10709 10716
imp 10717 80
imp 10718 80
imp 10702 10719
imp 10720 80
imp 10721 80
imp 233 10722
imp 10723 80
imp 10724 80
all 10725
imp 10726 80
imp 10727 80
all 10728
imp 10729 80
imp 10730 387
imp 10731 80
imp 10732 80
imp 10694 10733
imp 10734 80
imp 10735 80
all 10736
imp 10737 80
imp 10738 80
all 10739
imp 10740 80
imp 10741 80
all 10742
imp 10743 80
imp 10744 80
all 10745
imp 10746 80
imp 10693 10747
imp 10748 80
imp 10689 10749
imp 10750 80
imp 10751 410
imp 10752 80
imp 10753 80
imp 10683 10754
imp 10755 80
imp 10756 80
all 10757
imp 10758 80
imp 10759 80
all 10760
imp 10761 80
imp 10762 440
imp 10763 80
imp 10764 80
imp 183 10765
imp 10766 80
imp 10767 80
all 10768
imp 10769 80
imp 10770 80
all 10771
imp 10772 80
imp 10668 10773
all 10774
imp 10775 80
imp 10663 10776
imp 10777 80
imp 10778 80
imp 144 10779
imp 10780 80
imp 10781 80
all 10782
imp 10783 80
imp 10784 80
all 10785
imp 10786 80
= 10365 10650
imp 10788 80
all 10789
imp 10790 80
+ 10655 185
= 17 10792
imp 10793 80
all 10794
imp 10795 80
imp 10796 80
imp 10791 10797
imp 10798 80
imp 10392 10754
imp 10800 80
imp 10801 80
all 10802
imp 10803 80
imp 10804 80
all 10805
imp 10806 80
imp 10807 440
imp 10808 80
imp 10809 80
imp 183 10810
imp 10811 80
imp 10812 80
all 10813
imp 10814 80
imp 10815 80
all 10816
imp 10817 80
imp 10668 10818
all 10819
imp 10820 80
imp 10799 10821
imp 10822 80
imp 10823 80
imp 144 10824
imp 10825 80
imp 10826 80
all 10827
imp 10828 80
imp 10829 80
all 10830
imp 10831 80
= 314 10650
imp 10833 80
all 10834
imp 10835 80
+ 10655 147
= 17 10837
imp 10838 80
all 10839
imp 10840 80
imp 10841 80
imp 10836 10842
imp 10843 80
imp 10331 10754
imp 10845 80
imp 10846 80
all 10847
imp 10848 80
imp 10849 80
all 10850
imp 10851 80
imp 10852 440
imp 10853 80
imp 10854 80
imp 183 10855
imp 10856 80
imp 10857 80
all 10858
imp 10859 80
imp 10860 80
all 10861
imp 10862 80
imp 10668 10863
all 10864
imp 10865 80
imp 10844 10866
imp 10867 80
imp 10868 80
imp 144 10869
imp 10870 80
imp 10871 80
all 10872
imp 10873 80
imp 10874 80
all 10875
imp 10876 80
= 146 10650
imp 10878 80
all 10879
imp 10880 80
+ 10655 98
= 17 10882
imp 10883 80
all 10884
imp 10885 80
imp 10886 80
imp 10881 10887
imp 10888 80
imp 3757 10754
imp 10890 80
imp 10891 80
all 10892
imp 10893 80
imp 10894 80
all 10895
imp 10896 80
imp 10897 440
imp 10898 80
imp 10899 80
imp 183 10900
imp 10901 80
imp 10902 80
all 10903
imp 10904 80
imp 10905 80
all 10906
imp 10907 80
imp 10668 10908
all 10909
imp 10910 80
imp 10889 10911
imp 10912 80
imp 10913 80
imp 144 10914
imp 10915 80
imp 10916 80
all 10917
imp 10918 80
imp 10919 80
all 10920
imp 10921 80
+ 202 1
* 1907 234
+ 10115 10924
= 10923 10925
imp 10922 10926
imp 10877 10927
imp 10832 10928
imp 10787 10929
all 10930
s 10664
* 10932 5
s 10933
= 1185 10934
imp 10935 80
all 10936
imp 10937 80
* 1 10934
+ 10939 531
= 17 10940
imp 10941 80
all 10942
imp 10943 80
imp 10944 80
imp 10938 10945
imp 10946 80
= 7 1145
imp 10948 80
all 10949
imp 10950 80
* 184 7585
s 10952
= 120 10953
imp 10954 80
all 10955
imp 10956 80
* 1 10953
+ 10958 17
= 7866 10959
imp 10960 80
all 10961
imp 10962 80
imp 10963 80
imp 10957 10964
imp 10965 80
+ 4463 1
= 10967 164
imp 10968 80
all 10969
imp 10970 80
imp 10971 209
= 211 3546
imp 10973 80
all 10974
imp 10975 80
= 217 4886
s 7299
= 120 10978
imp 10979 80
all 10980
imp 10981 80
imp 10982 273
all 10983
all 10984
s 5759
* 10986 5
s 10987
= 277 10988
imp 10989 80
all 10990
imp 10991 80
* 1 10988
+ 10993 164
= 17 10994
imp 10995 80
all 10996
imp 10997 80
imp 10998 80
imp 10992 10999
imp 11000 80
imp 11001 80
imp 10985 11002
imp 11003 80
imp 11004 80
imp 233 11005
imp 11006 80
imp 11007 80
all 11008
imp 11009 80
imp 11010 80
all 11011
imp 11012 80
imp 11013 387
imp 11014 80
imp 11015 80
imp 10977 11016
imp 11017 80
imp 11018 80
all 11019
imp 11020 80
imp 11021 80
all 11022
imp 11023 80
imp 11024 80
all 11025
imp 11026 80
imp 11027 80
all 11028
imp 11029 80
imp 10976 11030
imp 11031 80
imp 10972 11032
imp 11033 80
imp 11034 410
imp 11035 80
imp 11036 80
imp 10966 11037
imp 11038 80
imp 11039 80
all 11040
imp 11041 80
imp 11042 80
all 11043
imp 11044 80
imp 11045 440
imp 11046 80
imp 11047 80
imp 183 11048
imp 11049 80
imp 11050 80
all 11051
imp 11052 80
imp 11053 80
all 11054
imp 11055 80
imp 10951 11056
all 11057
imp 11058 80
imp 10947 11059
imp 11060 80
imp 11061 80
imp 144 11062
imp 11063 80
imp 11064 80
all 11065
imp 11066 80
imp 11067 80
all 11068
imp 11069 80
= 277 10934
imp 11071 80
all 11072
imp 11073 80
+ 10939 164
= 17 11075
imp 11076 80
all 11077
imp 11078 80
imp 11079 80
imp 11074 11080
imp 11081 80
imp 10461 11037
imp 11083 80
imp 11084 80
all 11085
imp 11086 80
imp 11087 80
all 11088
imp 11089 80
imp 11090 440
imp 11091 80
imp 11092 80
imp 183 11093
imp 11094 80
imp 11095 80
all 11096
imp 11097 80
imp 11098 80
all 11099
imp 11100 80
imp 10951 11101
all 11102
imp 11103 80
imp 11082 11104
imp 11105 80
imp 11106 80
imp 144 11107
imp 11108 80
imp 11109 80
all 11110
imp 11111 80
imp 11112 80
all 11113
imp 11114 80
= 314 10934
imp 11116 80
all 11117
imp 11118 80
+ 10939 147
= 17 11120
imp 11121 80
all 11122
imp 11123 80
imp 11124 80
imp 11119 11125
imp 11126 80
imp 10521 11037
imp 11128 80
imp 11129 80
all 11130
imp 11131 80
imp 11132 80
all 11133
imp 11134 80
imp 11135 440
imp 11136 80
imp 11137 80
imp 183 11138
imp 11139 80
imp 11140 80
all 11141
imp 11142 80
imp 11143 80
all 11144
imp 11145 80
imp 10951 11146
all 11147
imp 11148 80
imp 11127 11149
imp 11150 80
imp 11151 80
imp 144 11152
imp 11153 80
imp 11154 80
all 11155
imp 11156 80
imp 11157 80
all 11158
imp 11159 80
= 146 10934
imp 11161 80
all 11162
imp 11163 80
+ 10939 98
= 17 11165
imp 11166 80
all 11167
imp 11168 80
imp 11169 80
imp 11164 11170
imp 11171 80
imp 10581 11037
imp 11173 80
imp 11174 80
all 11175
imp 11176 80
imp 11177 80
all 11178
imp 11179 80
imp 11180 440
imp 11181 80
imp 11182 80
imp 183 11183
imp 11184 80
imp 11185 80
all 11186
imp 11187 80
imp 11188 80
all 11189
imp 11190 80
imp 10951 11191
all 11192
imp 11193 80
imp 11172 11194
imp 11195 80
imp 11196 80
imp 144 11197
imp 11198 80
imp 11199 80
all 11200
imp 11201 80
imp 11202 80
all 11203
imp 11204 80
* 562 898
+ 18 11206
= 3082 11207
imp 11205 11208
imp 11160 11209
imp 11115 11210
imp 11070 11211
all 11212
all 11213
* 184 7866
s 11215
= 120 11216
imp 11217 80
all 11218
imp 11219 80
* 1 11216
+ 11221 17
= 8126 11222
imp 11223 80
all 11224
imp 11225 80
imp 11226 80
imp 11220 11227
imp 11228 80
+ 4894 1
= 11230 164
imp 11231 80
all 11232
imp 11233 80
imp 11234 209
= 211 4239
imp 11236 80
all 11237
imp 11238 80
= 217 5112
s 7585
= 120 11241
imp 11242 80
all 11243
imp 11244 80
imp 11245 273
all 11246
all 11247
s 10695
* 11249 5
s 11250
= 277 11251
imp 11252 80
all 11253
imp 11254 80
* 1 11251
+ 11256 164
= 17 11257
imp 11258 80
all 11259
imp 11260 80
imp 11261 80
imp 11255 11262
imp 11263 80
imp 11264 80
imp 11248 11265
imp 11266 80
imp 11267 80
imp 233 11268
imp 11269 80
imp 11270 80
all 11271
imp 11272 80
imp 11273 80
all 11274
imp 11275 80
imp 11276 387
imp 11277 80
imp 11278 80
imp 11240 11279
imp 11280 80
imp 11281 80
all 11282
imp 11283 80
imp 11284 80
all 11285
imp 11286 80
imp 11287 80
all 11288
imp 11289 80
imp 11290 80
all 11291
imp 11292 80
imp 11239 11293
imp 11294 80
imp 11235 11295
imp 11296 80
imp 11297 410
imp 11298 80
imp 11299 80
imp 11229 11300
imp 11301 80
imp 11302 80
all 11303
imp 11304 80
imp 11305 80
all 11306
imp 11307 80
imp 11308 440
imp 11309 80
imp 11310 80
imp 183 11311
imp 11312 80
imp 11313 80
all 11314
imp 11315 80
imp 11316 80
all 11317
imp 11318 80
imp 1166 11319
all 11320
imp 11321 80
imp 1161 11322
imp 11323 80
imp 11324 80
imp 144 11325
imp 11326 80
imp 11327 80
all 11328
imp 11329 80
imp 11330 80
all 11331
imp 11332 80
imp 10683 11300
imp 11334 80
imp 11335 80
all 11336
imp 11337 80
imp 11338 80
all 11339
imp 11340 80
imp 11341 440
imp 11342 80
imp 11343 80
imp 183 11344
imp 11345 80
imp 11346 80
all 11347
imp 11348 80
imp 11349 80
all 11350
imp 11351 80
imp 1166 11352
all 11353
imp 11354 80
imp 1300 11355
imp 11356 80
imp 11357 80
imp 144 11358
imp 11359 80
imp 11360 80
all 11361
imp 11362 80
imp 11363 80
all 11364
imp 11365 80
imp 10392 11300
imp 11367 80
imp 11368 80
all 11369
imp 11370 80
imp 11371 80
all 11372
imp 11373 80
imp 11374 440
imp 11375 80
imp 11376 80
imp 183 11377
imp 11378 80
imp 11379 80
all 11380
imp 11381 80
imp 11382 80
all 11383
imp 11384 80
imp 1166 11385
all 11386
imp 11387 80
imp 1345 11388
imp 11389 80
imp 11390 80
imp 144 11391
imp 11392 80
imp 11393 80
all 11394
imp 11395 80
imp 11396 80
all 11397
imp 11398 80
imp 10331 11300
imp 11400 80
imp 11401 80
all 11402
imp 11403 80
imp 11404 80
all 11405
imp 11406 80
imp 11407 440
imp 11408 80
imp 11409 80
imp 183 11410
imp 11411 80
imp 11412 80
all 11413
imp 11414 80
imp 11415 80
all 11416
imp 11417 80
imp 1166 11418
all 11419
imp 11420 80
imp 1390 11421
imp 11422 80
imp 11423 80
imp 144 11424
imp 11425 80
imp 11426 80
all 11427
imp 11428 80
imp 11429 80
all 11430
imp 11431 80
* 1899 554
+ 18 11433
= 99 11434
imp 11432 11435
imp 11399 11436
imp 11366 11437
imp 11333 11438
all 11439
all 11440
all 11441
= 1139 1195
imp 11443 80
all 11444
imp 11445 80
* 184 8126
s 11447
= 120 11448
imp 11449 80
all 11450
imp 11451 80
* 1 11448
+ 11453 17
= 8336 11454
imp 11455 80
all 11456
imp 11457 80
imp 11458 80
imp 11452 11459
imp 11460 80
+ 5120 1
= 11462 164
imp 11463 80
all 11464
imp 11465 80
imp 11466 209
= 211 4455
imp 11468 80
all 11469
imp 11470 80
= 217 5532
s 7866
= 120 11473
imp 11474 80
all 11475
imp 11476 80
imp 11477 273
all 11478
all 11479
s 10978
* 11481 5
s 11482
= 277 11483
imp 11484 80
all 11485
imp 11486 80
* 1 11483
+ 11488 164
= 17 11489
imp 11490 80
all 11491
imp 11492 80
imp 11493 80
imp 11487 11494
imp 11495 80
imp 11496 80
imp 11480 11497
imp 11498 80
imp 11499 80
imp 233 11500
imp 11501 80
imp 11502 80
all 11503
imp 11504 80
imp 11505 80
all 11506
imp 11507 80
imp 11508 387
imp 11509 80
imp 11510 80
imp 11472 11511
imp 11512 80
imp 11513 80
all 11514
imp 11515 80
imp 11516 80
all 11517
imp 11518 80
imp 11519 80
all 11520
imp 11521 80
imp 11522 80
all 11523
imp 11524 80
imp 11471 11525
imp 11526 80
imp 11467 11527
imp 11528 80
imp 11529 410
imp 11530 80
imp 11531 80
imp 11461 11532
imp 11533 80
imp 11534 80
all 11535
imp 11536 80
imp 11537 80
all 11538
imp 11539 80
imp 11540 440
imp 11541 80
imp 11542 80
imp 183 11543
imp 11544 80
imp 11545 80
all 11546
imp 11547 80
imp 11548 80
all 11549
imp 11550 80
imp 1166 11551
all 11552
imp 11553 80
imp 1161 11554
imp 11555 80
imp 11556 80
imp 144 11557
imp 11558 80
imp 11559 80
all 11560
imp 11561 80
imp 11562 80
all 11563
imp 11564 80
imp 10966 11532
imp 11566 80
imp 11567 80
all 11568
imp 11569 80
imp 11570 80
all 11571
imp 11572 80
imp 11573 440
imp 11574 80
imp 11575 80
imp 183 11576
imp 11577 80
imp 11578 80
all 11579
imp 11580 80
imp 11581 80
all 11582
imp 11583 80
imp 1166 11584
all 11585
imp 11586 80
imp 1300 11587
imp 11588 80
imp 11589 80
imp 144 11590
imp 11591 80
imp 11592 80
all 11593
imp 11594 80
imp 11595 80
all 11596
imp 11597 80
imp 10461 11532
imp 11599 80
imp 11600 80
all 11601
imp 11602 80
imp 11603 80
all 11604
imp 11605 80
imp 11606 440
imp 11607 80
imp 11608 80
imp 183 11609
imp 11610 80
imp 11611 80
all 11612
imp 11613 80
imp 11614 80
all 11615
imp 11616 80
imp 1166 11617
all 11618
imp 11619 80
imp 1345 11620
imp 11621 80
imp 11622 80
imp 144 11623
imp 11624 80
imp 11625 80
all 11626
imp 11627 80
imp 11628 80
all 11629
imp 11630 80
imp 10521 11532
imp 11632 80
imp 11633 80
all 11634
imp 11635 80
imp 11636 80
all 11637
imp 11638 80
imp 11639 440
imp 11640 80
imp 11641 80
imp 183 11642
imp 11643 80
imp 11644 80
all 11645
imp 11646 80
imp 11647 80
all 11648
imp 11649 80
imp 1166 11650
all 11651
imp 11652 80
imp 1390 11653
imp 11654 80
imp 11655 80
imp 144 11656
imp 11657 80
imp 11658 80
all 11659
imp 11660 80
imp 11661 80
all 11662
imp 11663 80
* 1204 836
+ 18 11665
= 99 11666
imp 11664 11667
imp 11631 11668
imp 11598 11669
imp 11565 11670
all 11671
all 11672
all 11673
all 11674
imp 11446 11675
= 146 898
imp 11677 80
all 11678
imp 11679 80
* 145 3525
s 11681
= 120 11682
imp 11683 80
all 11684
imp 11685 80
* 1 11682
+ 11687 17
= 3748 11688
imp 11689 80
all 11690
imp 11691 80
imp 11692 80
imp 11686 11693
imp 11694 80
* 145 2947
s 11696
= 7 11697
imp 11698 80
all 11699
imp 11700 80
* 1 11697
+ 11702 5
= 3293 11703
imp 11704 80
all 11705
imp 11706 80
imp 11707 80
imp 11701 11708
imp 11709 80
imp 11710 90
imp 11695 11711
imp 1099 11712
imp 1094 11713
imp 11680 11714
all 11715
all 11716
all 11717
= 99 836
imp 11719 80
all 11720
imp 11721 80
imp 10966 413
imp 11723 80
imp 11724 80
all 11725
imp 11726 80
imp 11727 80
all 11728
imp 11729 80
imp 11730 440
imp 11731 80
imp 11732 80
imp 183 11733
imp 11734 80
imp 11735 80
all 11736
imp 11737 80
imp 11738 80
all 11739
imp 11740 80
imp 835 11741
all 11742
imp 11743 80
imp 831 11744
imp 11745 80
imp 11746 80
imp 144 11747
imp 11748 80
imp 11749 80
all 11750
imp 11751 80
imp 11752 80
all 11753
imp 11754 80
imp 10461 413
imp 11756 80
imp 11757 80
all 11758
imp 11759 80
imp 11760 80
all 11761
imp 11762 80
imp 11763 440
imp 11764 80
imp 11765 80
imp 183 11766
imp 11767 80
imp 11768 80
all 11769
imp 11770 80
imp 11771 80
all 11772
imp 11773 80
imp 835 11774
all 11775
imp 11776 80
imp 897 11777
imp 11778 80
imp 11779 80
imp 144 11780
imp 11781 80
imp 11782 80
all 11783
imp 11784 80
imp 11785 80
all 11786
imp 11787 80
* 17 898
+ 1 11789
= 5 11790
imp 11788 11791
imp 11755 11792
imp 11722 11793
all 11794
all 11795
all 11796
= 4999 234
imp 11798 80
all 11799
imp 11800 80
= 221 234
imp 11802 80
all 11803
imp 11804 80
= 129 234
imp 11806 80
all 11807
imp 11808 80
= 129 898
imp 11810 80
all 11811
imp 11812 80
= 221 898
imp 11814 80
all 11815
imp 11816 80
= 8 898
imp 11818 80
all 11819
imp 11820 80
= 99 843
imp 11822 80
all 11823
imp 11824 80
imp 11229 413
imp 11826 80
imp 11827 80
all 11828
imp 11829 80
imp 11830 80
all 11831
imp 11832 80
imp 11833 440
imp 11834 80
imp 11835 80
imp 183 11836
imp 11837 80
imp 11838 80
all 11839
imp 11840 80
imp 11841 80
all 11842
imp 11843 80
imp 835 11844
all 11845
imp 11846 80
imp 831 11847
imp 11848 80
imp 11849 80
imp 144 11850
imp 11851 80
imp 11852 80
all 11853
imp 11854 80
imp 11855 80
all 11856
imp 11857 80
imp 10683 413
imp 11859 80
imp 11860 80
all 11861
imp 11862 80
imp 11863 80
all 11864
imp 11865 80
imp 11866 440
imp 11867 80
imp 11868 80
imp 183 11869
imp 11870 80
imp 11871 80
all 11872
imp 11873 80
imp 11874 80
all 11875
imp 11876 80
imp 835 11877
all 11878
imp 11879 80
imp 897 11880
imp 11881 80
imp 11882 80
imp 144 11883
imp 11884 80
imp 11885 80
all 11886
imp 11887 80
imp 11888 80
all 11889
imp 11890 80
* 17 554
+ 1 11892
= 5 11893
imp 11891 11894
imp 11858 11895
imp 11825 11896
all 11897
all 11898
all 11899
* 145 3748
s 11901
= 120 11902
imp 11903 80
all 11904
imp 11905 80
* 1 11902
+ 11907 17
= 3868 11908
imp 11909 80
all 11910
imp 11911 80
imp 11912 80
imp 11906 11913
imp 11914 80
* 145 3293
s 11916
= 7 11917
imp 11918 80
all 11919
imp 11920 80
* 1 11917
+ 11922 5
= 3525 11923
imp 11924 80
all 11925
imp 11926 80
imp 11927 80
imp 11921 11928
imp 11929 80
imp 11930 90
imp 11915 11931
imp 1099 11932
imp 1094 11933
imp 1090 11934
all 11935
all 11936
all 11937
* 184 8336
s 11939
= 120 11940
imp 11941 80
all 11942
imp 11943 80
* 1 11940
+ 11945 17
= 8499 11946
imp 11947 80
all 11948
imp 11949 80
imp 11950 80
imp 11944 11951
imp 11952 80
+ 5540 1
= 11954 164
imp 11955 80
all 11956
imp 11957 80
imp 11958 209
= 211 4886
imp 11960 80
all 11961
imp 11962 80
= 217 5759
s 8126
= 120 11965
imp 11966 80
all 11967
imp 11968 80
imp 11969 273
all 11970
all 11971
s 11241
* 11973 5
s 11974
= 277 11975
imp 11976 80
all 11977
imp 11978 80
* 1 11975
+ 11980 164
= 17 11981
imp 11982 80
all 11983
imp 11984 80
imp 11985 80
imp 11979 11986
imp 11987 80
imp 11988 80
imp 11972 11989
imp 11990 80
imp 11991 80
imp 233 11992
imp 11993 80
imp 11994 80
all 11995
imp 11996 80
imp 11997 80
all 11998
imp 11999 80
imp 12000 387
imp 12001 80
imp 12002 80
imp 11964 12003
imp 12004 80
imp 12005 80
all 12006
imp 12007 80
imp 12008 80
all 12009
imp 12010 80
imp 12011 80
all 12012
imp 12013 80
imp 12014 80
all 12015
imp 12016 80
imp 11963 12017
imp 12018 80
imp 11959 12019
imp 12020 80
imp 12021 410
imp 12022 80
imp 12023 80
imp 11953 12024
imp 12025 80
imp 12026 80
all 12027
imp 12028 80
imp 12029 80
all 12030
imp 12031 80
imp 12032 440
imp 12033 80
imp 12034 80
imp 183 12035
imp 12036 80
imp 12037 80
all 12038
imp 12039 80
imp 12040 80
all 12041
imp 12042 80
imp 1166 12043
all 12044
imp 12045 80
imp 1161 12046
imp 12047 80
imp 12048 80
imp 144 12049
imp 12050 80
imp 12051 80
all 12052
imp 12053 80
imp 12054 80
all 12055
imp 12056 80
imp 11229 12024
imp 12058 80
imp 12059 80
all 12060
imp 12061 80
imp 12062 80
all 12063
imp 12064 80
imp 12065 440
imp 12066 80
imp 12067 80
imp 183 12068
imp 12069 80
imp 12070 80
all 12071
imp 12072 80
imp 12073 80
all 12074
imp 12075 80
imp 1166 12076
all 12077
imp 12078 80
imp 1300 12079
imp 12080 80
imp 12081 80
imp 144 12082
imp 12083 80
imp 12084 80
all 12085
imp 12086 80
imp 12087 80
all 12088
imp 12089 80
imp 10683 12024
imp 12091 80
imp 12092 80
all 12093
imp 12094 80
imp 12095 80
all 12096
imp 12097 80
imp 12098 440
imp 12099 80
imp 12100 80
imp 183 12101
imp 12102 80
imp 12103 80
all 12104
imp 12105 80
imp 12106 80
all 12107
imp 12108 80
imp 1166 12109
all 12110
imp 12111 80
imp 1345 12112
imp 12113 80
imp 12114 80
imp 144 12115
imp 12116 80
imp 12117 80
all 12118
imp 12119 80
imp 12120 80
all 12121
imp 12122 80
imp 10392 12024
imp 12124 80
imp 12125 80
all 12126
imp 12127 80
imp 12128 80
all 12129
imp 12130 80
imp 12131 440
imp 12132 80
imp 12133 80
imp 183 12134
imp 12135 80
imp 12136 80
all 12137
imp 12138 80
imp 12139 80
all 12140
imp 12141 80
imp 1166 12142
all 12143
imp 12144 80
imp 1390 12145
imp 12146 80
imp 12147 80
imp 144 12148
imp 12149 80
imp 12150 80
all 12151
imp 12152 80
imp 12153 80
all 12154
imp 12155 80
* 2273 843
+ 18 12157
= 99 12158
imp 12156 12159
imp 12123 12160
imp 12090 12161
imp 12057 12162
all 12163
all 12164
all 12165
all 12166
imp 1143 12167
all 12168
imp 11938 12169
imp 6491 12170
imp 6464 12171
imp 11900 12172
imp 11821 12173
imp 11817 12174
imp 11813 12175
= 129 554
imp 12177 80
all 12178
imp 12179 80
= 221 554
imp 12181 80
all 12182
imp 12183 80
= 8 554
imp 12185 80
all 12186
imp 12187 80
= 99 1167
imp 12189 80
all 12190
imp 12191 80
imp 11461 413
imp 12193 80
imp 12194 80
all 12195
imp 12196 80
imp 12197 80
all 12198
imp 12199 80
imp 12200 440
imp 12201 80
imp 12202 80
imp 183 12203
imp 12204 80
imp 12205 80
all 12206
imp 12207 80
imp 12208 80
all 12209
imp 12210 80
imp 835 12211
all 12212
imp 12213 80
imp 831 12214
imp 12215 80
imp 12216 80
imp 144 12217
imp 12218 80
imp 12219 80
all 12220
imp 12221 80
imp 12222 80
all 12223
imp 12224 80
imp 897 11744
imp 12226 80
imp 12227 80
imp 144 12228
imp 12229 80
imp 12230 80
all 12231
imp 12232 80
imp 12233 80
all 12234
imp 12235 80
* 17 836
+ 1 12237
= 5 12238
imp 12236 12239
imp 12225 12240
imp 12192 12241
all 12242
all 12243
all 12244
* 145 3868
s 12246
= 120 12247
imp 12248 80
all 12249
imp 12250 80
* 1 12247
+ 12252 17
= 5531 12253
imp 12254 80
all 12255
imp 12256 80
imp 12257 80
imp 12251 12258
imp 12259 80
= 7 11682
imp 12261 80
all 12262
imp 12263 80
+ 11687 5
= 3748 12265
imp 12266 80
all 12267
imp 12268 80
imp 12269 80
imp 12264 12270
imp 12271 80
imp 12272 90
imp 12260 12273
imp 1099 12274
imp 1094 12275
imp 1090 12276
all 12277
all 12278
all 12279
* 184 8499
s 12281
= 120 12282
imp 12283 80
all 12284
imp 12285 80
* 1 12282
+ 12287 17
= 8677 12288
imp 12289 80
all 12290
imp 12291 80
imp 12292 80
imp 12286 12293
imp 12294 80
imp 12295 1255
imp 12296 80
imp 12297 80
all 12298
imp 12299 80
imp 12300 80
all 12301
imp 12302 80
imp 12303 440
imp 12304 80
imp 12305 80
imp 183 12306
imp 12307 80
imp 12308 80
all 12309
imp 12310 80
imp 12311 80
all 12312
imp 12313 80
imp 1166 12314
all 12315
imp 12316 80
imp 1161 12317
imp 12318 80
imp 12319 80
imp 144 12320
imp 12321 80
imp 12322 80
all 12323
imp 12324 80
imp 12325 80
all 12326
imp 12327 80
imp 11461 1255
imp 12329 80
imp 12330 80
all 12331
imp 12332 80
imp 12333 80
all 12334
imp 12335 80
imp 12336 440
imp 12337 80
imp 12338 80
imp 183 12339
imp 12340 80
imp 12341 80
all 12342
imp 12343 80
imp 12344 80
all 12345
imp 12346 80
imp 1166 12347
all 12348
imp 12349 80
imp 1300 12350
imp 12351 80
imp 12352 80
imp 144 12353
imp 12354 80
imp 12355 80
all 12356
imp 12357 80
imp 12358 80
all 12359
imp 12360 80
imp 10966 1255
imp 12362 80
imp 12363 80
all 12364
imp 12365 80
imp 12366 80
all 12367
imp 12368 80
imp 12369 440
imp 12370 80
imp 12371 80
imp 183 12372
imp 12373 80
imp 12374 80
all 12375
imp 12376 80
imp 12377 80
all 12378
imp 12379 80
imp 1166 12380
all 12381
imp 12382 80
imp 1345 12383
imp 12384 80
imp 12385 80
imp 144 12386
imp 12387 80
imp 12388 80
all 12389
imp 12390 80
imp 12391 80
all 12392
imp 12393 80
imp 10461 1255
imp 12395 80
imp 12396 80
all 12397
imp 12398 80
imp 12399 80
all 12400
imp 12401 80
imp 12402 440
imp 12403 80
imp 12404 80
imp 183 12405
imp 12406 80
imp 12407 80
all 12408
imp 12409 80
imp 12410 80
all 12411
imp 12412 80
imp 1166 12413
all 12414
imp 12415 80
imp 1390 12416
imp 12417 80
imp 12418 80
imp 144 12419
imp 12420 80
imp 12421 80
all 12422
imp 12423 80
imp 12424 80
all 12425
imp 12426 80
* 350 1167
+ 18 12428
= 99 12429
imp 12427 12430
imp 12394 12431
imp 12361 12432
imp 12328 12433
all 12434
all 12435
all 12436
all 12437
imp 1143 12438
all 12439
imp 12280 12440
imp 6775 12441
imp 6748 12442
imp 12245 12443
imp 12188 12444
imp 12184 12445
imp 12180 12446
all 12447
= 129 836
imp 12449 80
all 12450
imp 12451 80
= 221 836
imp 12453 80
all 12454
imp 12455 80
= 8 836
imp 12457 80
all 12458
imp 12459 80
= 99 1174
imp 12461 80
all 12462
imp 12463 80
imp 11953 413
imp 12465 80
imp 12466 80
all 12467
imp 12468 80
imp 12469 80
all 12470
imp 12471 80
imp 12472 440
imp 12473 80
imp 12474 80
imp 183 12475
imp 12476 80
imp 12477 80
all 12478
imp 12479 80
imp 12480 80
all 12481
imp 12482 80
imp 835 12483
all 12484
imp 12485 80
imp 831 12486
imp 12487 80
imp 12488 80
imp 144 12489
imp 12490 80
imp 12491 80
all 12492
imp 12493 80
imp 12494 80
all 12495
imp 12496 80
imp 897 11847
imp 12498 80
imp 12499 80
imp 144 12500
imp 12501 80
imp 12502 80
all 12503
imp 12504 80
imp 12505 80
all 12506
imp 12507 80
imp 12508 949
imp 12497 12509
imp 12464 12510
all 12511
all 12512
all 12513
* 145 5531
s 12515
= 120 12516
imp 12517 80
all 12518
imp 12519 80
* 1 12516
+ 12521 17
= 5758 12522
imp 12523 80
all 12524
imp 12525 80
imp 12526 80
imp 12520 12527
imp 12528 80
= 7 11902
imp 12530 80
all 12531
imp 12532 80
+ 11907 5
= 3868 12534
imp 12535 80
all 12536
imp 12537 80
imp 12538 80
imp 12533 12539
imp 12540 80
imp 12541 90
imp 12529 12542
imp 1099 12543
imp 1094 12544
imp 1090 12545
all 12546
all 12547
all 12548
* 184 8677
s 12550
= 120 12551
imp 12552 80
all 12553
imp 12554 80
* 1 12551
+ 12556 17
= 8826 12557
imp 12558 80
all 12559
imp 12560 80
imp 12561 80
imp 12555 12562
imp 12563 80
imp 12564 1255
imp 12565 80
imp 12566 80
all 12567
imp 12568 80
imp 12569 80
all 12570
imp 12571 80
imp 12572 440
imp 12573 80
imp 12574 80
imp 183 12575
imp 12576 80
imp 12577 80
all 12578
imp 12579 80
imp 12580 80
all 12581
imp 12582 80
imp 1166 12583
all 12584
imp 12585 80
imp 1161 12586
imp 12587 80
imp 12588 80
imp 144 12589
imp 12590 80
imp 12591 80
all 12592
imp 12593 80
imp 12594 80
all 12595
imp 12596 80
imp 11953 1255
imp 12598 80
imp 12599 80
all 12600
imp 12601 80
imp 12602 80
all 12603
imp 12604 80
imp 12605 440
imp 12606 80
imp 12607 80
imp 183 12608
imp 12609 80
imp 12610 80
all 12611
imp 12612 80
imp 12613 80
all 12614
imp 12615 80
imp 1166 12616
all 12617
imp 12618 80
imp 1300 12619
imp 12620 80
imp 12621 80
imp 144 12622
imp 12623 80
imp 12624 80
all 12625
imp 12626 80
imp 12627 80
all 12628
imp 12629 80
imp 11229 1255
imp 12631 80
imp 12632 80
all 12633
imp 12634 80
imp 12635 80
all 12636
imp 12637 80
imp 12638 440
imp 12639 80
imp 12640 80
imp 183 12641
imp 12642 80
imp 12643 80
all 12644
imp 12645 80
imp 12646 80
all 12647
imp 12648 80
imp 1166 12649
all 12650
imp 12651 80
imp 1345 12652
imp 12653 80
imp 12654 80
imp 144 12655
imp 12656 80
imp 12657 80
all 12658
imp 12659 80
imp 12660 80
all 12661
imp 12662 80
imp 10683 1255
imp 12664 80
imp 12665 80
all 12666
imp 12667 80
imp 12668 80
all 12669
imp 12670 80
imp 12671 440
imp 12672 80
imp 12673 80
imp 183 12674
imp 12675 80
imp 12676 80
all 12677
imp 12678 80
imp 12679 80
all 12680
imp 12681 80
imp 1166 12682
all 12683
imp 12684 80
imp 1390 12685
imp 12686 80
imp 12687 80
imp 144 12688
imp 12689 80
imp 12690 80
all 12691
imp 12692 80
imp 12693 80
all 12694
imp 12695 80
imp 12696 1441
imp 12663 12697
imp 12630 12698
imp 12597 12699
all 12700
all 12701
all 12702
all 12703
imp 1143 12704
all 12705
imp 12549 12706
imp 7061 12707
imp 7034 12708
imp 12514 12709
imp 12460 12710
imp 12456 12711
imp 12452 12712
all 12713
all 12714
imp 12295 413
imp 12716 80
imp 12717 80
all 12718
imp 12719 80
imp 12720 80
all 12721
imp 12722 80
imp 12723 440
imp 12724 80
imp 12725 80
imp 183 12726
imp 12727 80
imp 12728 80
all 12729
imp 12730 80
imp 12731 80
all 12732
imp 12733 80
imp 835 12734
all 12735
imp 12736 80
imp 831 12737
imp 12738 80
imp 12739 80
imp 144 12740
imp 12741 80
imp 12742 80
all 12743
imp 12744 80
imp 12745 80
all 12746
imp 12747 80
imp 897 12214
imp 12749 80
imp 12750 80
imp 144 12751
imp 12752 80
imp 12753 80
all 12754
imp 12755 80
imp 12756 80
all 12757
imp 12758 80
imp 12759 949
imp 12748 12760
imp 816 12761
all 12762
all 12763
all 12764
imp 959 7317
all 12766
all 12767
imp 959 7344
all 12769
all 12770
* 145 5758
s 12772
= 120 12773
imp 12774 80
all 12775
imp 12776 80
* 1 12773
+ 12778 17
= 7013 12779
imp 12780 80
all 12781
imp 12782 80
imp 12783 80
imp 12777 12784
imp 12785 80
= 7 12247
imp 12787 80
all 12788
imp 12789 80
+ 12252 5
= 5531 12791
imp 12792 80
all 12793
imp 12794 80
imp 12795 80
imp 12790 12796
imp 12797 80
imp 12798 90
imp 12786 12799
imp 1099 12800
imp 1094 12801
imp 1090 12802
all 12803
all 12804
all 12805
* 184 8826
s 12807
= 120 12808
imp 12809 80
all 12810
imp 12811 80
* 1 12808
+ 12813 17
= 8976 12814
imp 12815 80
all 12816
imp 12817 80
imp 12818 80
imp 12812 12819
imp 12820 80
imp 12821 1255
imp 12822 80
imp 12823 80
all 12824
imp 12825 80
imp 12826 80
all 12827
imp 12828 80
imp 12829 440
imp 12830 80
imp 12831 80
imp 183 12832
imp 12833 80
imp 12834 80
all 12835
imp 12836 80
imp 12837 80
all 12838
imp 12839 80
imp 1166 12840
all 12841
imp 12842 80
imp 1161 12843
imp 12844 80
imp 12845 80
imp 144 12846
imp 12847 80
imp 12848 80
all 12849
imp 12850 80
imp 12851 80
all 12852
imp 12853 80
imp 1300 12317
imp 12855 80
imp 12856 80
imp 144 12857
imp 12858 80
imp 12859 80
all 12860
imp 12861 80
imp 12862 80
all 12863
imp 12864 80
imp 1345 12350
imp 12866 80
imp 12867 80
imp 144 12868
imp 12869 80
imp 12870 80
all 12871
imp 12872 80
imp 12873 80
all 12874
imp 12875 80
imp 1390 12383
imp 12877 80
imp 12878 80
imp 144 12879
imp 12880 80
imp 12881 80
all 12882
imp 12883 80
imp 12884 80
all 12885
imp 12886 80
imp 12887 1441
imp 12876 12888
imp 12865 12889
imp 12854 12890
all 12891
all 12892
all 12893
all 12894
imp 1143 12895
all 12896
imp 12806 12897
imp 12771 12898
imp 12768 12899
imp 12765 12900
imp 812 12901
imp 808 12902
imp 804 12903
all 12904
all 12905
all 12906
imp 12564 413
imp 12908 80
imp 12909 80
all 12910
imp 12911 80
imp 12912 80
all 12913
imp 12914 80
imp 12915 440
imp 12916 80
imp 12917 80
imp 183 12918
imp 12919 80
imp 12920 80
all 12921
imp 12922 80
imp 12923 80
all 12924
imp 12925 80
imp 835 12926
all 12927
imp 12928 80
imp 831 12929
imp 12930 80
imp 12931 80
imp 144 12932
imp 12933 80
imp 12934 80
all 12935
imp 12936 80
imp 12937 80
all 12938
imp 12939 80
imp 897 12486
imp 12941 80
imp 12942 80
imp 144 12943
imp 12944 80
imp 12945 80
all 12946
imp 12947 80
imp 12948 80
all 12949
imp 12950 80
imp 12951 949
imp 12940 12952
imp 816 12953
all 12954
all 12955
all 12956
imp 959 7603
all 12958
all 12959
= 3293 1040
imp 12961 80
all 12962
imp 12963 80
imp 12964 80
imp 1038 12965
imp 12966 80
imp 12967 7629
imp 959 12968
all 12969
all 12970
* 145 7013
s 12972
= 120 12973
imp 12974 80
all 12975
imp 12976 80
* 1 12973
+ 12978 17
= 7299 12979
imp 12980 80
all 12981
imp 12982 80
imp 12983 80
imp 12977 12984
imp 12985 80
= 7 12516
imp 12987 80
all 12988
imp 12989 80
+ 12521 5
= 5758 12991
imp 12992 80
all 12993
imp 12994 80
imp 12995 80
imp 12990 12996
imp 12997 80
imp 12998 90
imp 12986 12999
imp 1099 13000
imp 1094 13001
imp 1090 13002
all 13003
all 13004
all 13005
* 184 8976
s 13007
= 120 13008
imp 13009 80
all 13010
imp 13011 80
* 1 13008
+ 13013 17
= 9112 13014
imp 13015 80
all 13016
imp 13017 80
imp 13018 80
imp 13012 13019
imp 13020 80
imp 13021 1255
imp 13022 80
imp 13023 80
all 13024
imp 13025 80
imp 13026 80
all 13027
imp 13028 80
imp 13029 440
imp 13030 80
imp 13031 80
imp 183 13032
imp 13033 80
imp 13034 80
all 13035
imp 13036 80
imp 13037 80
all 13038
imp 13039 80
imp 1166 13040
all 13041
imp 13042 80
imp 1161 13043
imp 13044 80
imp 13045 80
imp 144 13046
imp 13047 80
imp 13048 80
all 13049
imp 13050 80
imp 13051 80
all 13052
imp 13053 80
imp 1300 12586
imp 13055 80
imp 13056 80
imp 144 13057
imp 13058 80
imp 13059 80
all 13060
imp 13061 80
imp 13062 80
all 13063
imp 13064 80
imp 1345 12619
imp 13066 80
imp 13067 80
imp 144 13068
imp 13069 80
imp 13070 80
all 13071
imp 13072 80
imp 13073 80
all 13074
imp 13075 80
= 8126 1398
imp 13077 80
all 13078
imp 13079 80
imp 13080 80
imp 1396 13081
imp 13082 80
imp 13083 1255
imp 13084 80
imp 13085 80
all 13086
imp 13087 80
imp 13088 80
all 13089
imp 13090 80
imp 13091 440
imp 13092 80
imp 13093 80
imp 183 13094
imp 13095 80
imp 13096 80
all 13097
imp 13098 80
imp 13099 80
all 13100
imp 13101 80
imp 1166 13102
all 13103
imp 13104 80
imp 1390 13105
imp 13106 80
imp 13107 80
imp 144 13108
imp 13109 80
imp 13110 80
all 13111
imp 13112 80
imp 13113 80
all 13114
imp 13115 80
imp 13116 1441
imp 13076 13117
imp 13065 13118
imp 13054 13119
all 13120
all 13121
all 13122
all 13123
imp 1143 13124
all 13125
imp 13006 13126
imp 12971 13127
imp 12960 13128
imp 12957 13129
imp 812 13130
imp 808 13131
imp 804 13132
all 13133
all 13134
all 13135
all 13136
imp 12821 413
imp 13138 80
imp 13139 80
all 13140
imp 13141 80
imp 13142 80
all 13143
imp 13144 80
imp 13145 440
imp 13146 80
imp 13147 80
imp 183 13148
imp 13149 80
imp 13150 80
all 13151
imp 13152 80
imp 13153 80
all 13154
imp 13155 80
imp 835 13156
all 13157
imp 13158 80
imp 831 13159
imp 13160 80
imp 13161 80
imp 144 13162
imp 13163 80
imp 13164 80
all 13165
imp 13166 80
imp 13167 80
all 13168
imp 13169 80
imp 897 12737
imp 13171 80
imp 13172 80
imp 144 13173
imp 13174 80
imp 13175 80
all 13176
imp 13177 80
imp 13178 80
all 13179
imp 13180 80
imp 13181 949
imp 13170 13182
imp 816 13183
all 13184
all 13185
all 13186
imp 959 7884
all 13188
all 13189
imp 1047 7910
imp 959 13191
all 13192
all 13193
* 145 7299
s 13195
= 120 13196
imp 13197 80
all 13198
imp 13199 80
* 1 13196
+ 13201 17
= 7585 13202
imp 13203 80
all 13204
imp 13205 80
imp 13206 80
imp 13200 13207
imp 13208 80
= 7 12773
imp 13210 80
all 13211
imp 13212 80
+ 12778 5
= 7013 13214
imp 13215 80
all 13216
imp 13217 80
imp 13218 80
imp 13213 13219
imp 13220 80
imp 13221 90
imp 13209 13222
imp 1099 13223
imp 1094 13224
imp 1090 13225
all 13226
all 13227
all 13228
* 184 9112
s 13230
= 120 13231
imp 13232 80
all 13233
imp 13234 80
* 1 13231
+ 13236 17
= 9268 13237
imp 13238 80
all 13239
imp 13240 80
imp 13241 80
imp 13235 13242
imp 13243 80
imp 13244 1255
imp 13245 80
imp 13246 80
all 13247
imp 13248 80
imp 13249 80
all 13250
imp 13251 80
imp 13252 440
imp 13253 80
imp 13254 80
imp 183 13255
imp 13256 80
imp 13257 80
all 13258
imp 13259 80
imp 13260 80
all 13261
imp 13262 80
imp 1166 13263
all 13264
imp 13265 80
imp 1161 13266
imp 13267 80
imp 13268 80
imp 144 13269
imp 13270 80
imp 13271 80
all 13272
imp 13273 80
imp 13274 80
all 13275
imp 13276 80
imp 1300 12843
imp 13278 80
imp 13279 80
imp 144 13280
imp 13281 80
imp 13282 80
all 13283
imp 13284 80
imp 13285 80
all 13286
imp 13287 80
imp 1345 12317
imp 13289 80
imp 13290 80
imp 144 13291
imp 13292 80
imp 13293 80
all 13294
imp 13295 80
imp 13296 80
all 13297
imp 13298 80
imp 13299 1442
imp 13288 13300
imp 13277 13301
all 13302
all 13303
all 13304
all 13305
imp 1143 13306
all 13307
imp 13229 13308
imp 13194 13309
imp 13190 13310
imp 13187 13311
imp 812 13312
imp 808 13313
imp 804 13314
all 13315
all 13316
all 13317
all 13318
all 13319
imp 13021 413
imp 13321 80
imp 13322 80
all 13323
imp 13324 80
imp 13325 80
all 13326
imp 13327 80
imp 13328 440
imp 13329 80
imp 13330 80
imp 183 13331
imp 13332 80
imp 13333 80
all 13334
imp 13335 80
imp 13336 80
all 13337
imp 13338 80
imp 835 13339
all 13340
imp 13341 80
imp 831 13342
imp 13343 80
imp 13344 80
imp 144 13345
imp 13346 80
imp 13347 80
all 13348
imp 13349 80
imp 13350 80
all 13351
imp 13352 80
imp 897 12929
imp 13354 80
imp 13355 80
imp 144 13356
imp 13357 80
imp 13358 80
all 13359
imp 13360 80
imp 13361 80
all 13362
imp 13363 80
imp 13364 949
imp 13353 13365
imp 816 13366
all 13367
all 13368
all 13369
= 5531 967
imp 13371 80
all 13372
imp 13373 80
imp 13374 80
imp 965 13375
imp 13376 80
imp 13377 8143
imp 959 13378
all 13379
all 13380
imp 1047 8170
imp 959 13382
all 13383
all 13384
* 145 7585
s 13386
= 120 13387
imp 13388 80
all 13389
imp 13390 80
* 1 13387
+ 13392 17
= 7866 13393
imp 13394 80
all 13395
imp 13396 80
imp 13397 80
imp 13391 13398
imp 13399 80
= 7 12973
imp 13401 80
all 13402
imp 13403 80
+ 12978 5
= 7299 13405
imp 13406 80
all 13407
imp 13408 80
imp 13409 80
imp 13404 13410
imp 13411 80
imp 13412 90
imp 13400 13413
imp 1099 13414
imp 1094 13415
imp 1090 13416
all 13417
all 13418
all 13419
* 184 9268
s 13421
= 120 13422
imp 13423 80
all 13424
imp 13425 80
* 1 13422
+ 13427 17
= 9379 13428
imp 13429 80
all 13430
imp 13431 80
imp 13432 80
imp 13426 13433
imp 13434 80
imp 13435 1255
imp 13436 80
imp 13437 80
all 13438
imp 13439 80
imp 13440 80
all 13441
imp 13442 80
imp 13443 440
imp 13444 80
imp 13445 80
imp 183 13446
imp 13447 80
imp 13448 80
all 13449
imp 13450 80
imp 13451 80
all 13452
imp 13453 80
imp 1166 13454
all 13455
imp 13456 80
imp 1161 13457
imp 13458 80
imp 13459 80
imp 144 13460
imp 13461 80
imp 13462 80
all 13463
imp 13464 80
imp 13465 80
all 13466
imp 13467 80
imp 1300 13043
imp 13469 80
imp 13470 80
imp 144 13471
imp 13472 80
imp 13473 80
all 13474
imp 13475 80
imp 13476 80
all 13477
imp 13478 80
= 8826 906
imp 13480 80
all 13481
imp 13482 80
imp 13483 80
imp 904 13484
imp 13485 80
imp 13486 1255
imp 13487 80
imp 13488 80
all 13489
imp 13490 80
imp 13491 80
all 13492
imp 13493 80
imp 13494 440
imp 13495 80
imp 13496 80
imp 183 13497
imp 13498 80
imp 13499 80
all 13500
imp 13501 80
imp 13502 80
all 13503
imp 13504 80
imp 1166 13505
all 13506
imp 13507 80
imp 1345 13508
imp 13509 80
imp 13510 80
imp 144 13511
imp 13512 80
imp 13513 80
all 13514
imp 13515 80
imp 13516 80
all 13517
imp 13518 80
imp 13519 1442
imp 13479 13520
imp 13468 13521
all 13522
all 13523
all 13524
all 13525
imp 1143 13526
all 13527
imp 13420 13528
imp 13385 13529
imp 13381 13530
imp 13370 13531
imp 812 13532
imp 808 13533
imp 804 13534
all 13535
all 13536
all 13537
all 13538
all 13539
all 13540
imp 13244 413
imp 13542 80
imp 13543 80
all 13544
imp 13545 80
imp 13546 80
all 13547
imp 13548 80
imp 13549 440
imp 13550 80
imp 13551 80
imp 183 13552
imp 13553 80
imp 13554 80
all 13555
imp 13556 80
imp 13557 80
all 13558
imp 13559 80
imp 835 13560
all 13561
imp 13562 80
imp 831 13563
imp 13564 80
imp 13565 80
imp 144 13566
imp 13567 80
imp 13568 80
all 13569
imp 13570 80
imp 13571 80
all 13572
imp 13573 80
imp 897 13159
imp 13575 80
imp 13576 80
imp 144 13577
imp 13578 80
imp 13579 80
all 13580
imp 13581 80
imp 13582 80
all 13583
imp 13584 80
imp 13585 949
imp 13574 13586
imp 816 13587
all 13588
all 13589
all 13590
imp 974 8353
imp 959 13592
all 13593
all 13594
imp 1047 8380
imp 959 13596
all 13597
all 13598
* 145 7866
s 13600
= 120 13601
imp 13602 80
all 13603
imp 13604 80
* 1 13601
+ 13606 17
= 8126 13607
imp 13608 80
all 13609
imp 13610 80
imp 13611 80
imp 13605 13612
imp 13613 80
= 7 13196
imp 13615 80
all 13616
imp 13617 80
+ 13201 5
= 7585 13619
imp 13620 80
all 13621
imp 13622 80
imp 13623 80
imp 13618 13624
imp 13625 80
imp 13626 90
imp 13614 13627
imp 1099 13628
imp 1094 13629
imp 1090 13630
all 13631
all 13632
all 13633
* 184 9379
s 13635
= 120 13636
imp 13637 80
all 13638
imp 13639 80
v n46
* 1 13636
+ 13642 17
= 13641 13643
imp 13644 80
all 13645
imp 13646 80
imp 13647 80
imp 13640 13648
imp 13649 80
imp 13650 1255
imp 13651 80
imp 13652 80
all 13653
imp 13654 80
imp 13655 80
all 13656
imp 13657 80
imp 13658 440
imp 13659 80
imp 13660 80
imp 183 13661
imp 13662 80
imp 13663 80
all 13664
imp 13665 80
imp 13666 80
all 13667
imp 13668 80
imp 1166 13669
all 13670
imp 13671 80
imp 1161 13672
imp 13673 80
imp 13674 80
imp 144 13675
imp 13676 80
imp 13677 80
all 13678
imp 13679 80
imp 13680 80
all 13681
imp 13682 80
imp 1300 13266
imp 13684 80
imp 13685 80
imp 144 13686
imp 13687 80
imp 13688 80
all 13689
imp 13690 80
imp 13691 80
all 13692
imp 13693 80
imp 13694 1443
imp 13683 13695
all 13696
all 13697
all 13698
all 13699
imp 1143 13700
all 13701
imp 13634 13702
imp 13599 13703
imp 13595 13704
imp 13591 13705
imp 812 13706
imp 808 13707
imp 804 13708
all 13709
all 13710
all 13711
all 13712
all 13713
all 13714
all 13715
imp 13435 413
imp 13717 80
imp 13718 80
all 13719
imp 13720 80
imp 13721 80
all 13722
imp 13723 80
imp 13724 440
imp 13725 80
imp 13726 80
imp 183 13727
imp 13728 80
imp 13729 80
all 13730
imp 13731 80
imp 13732 80
all 13733
imp 13734 80
imp 835 13735
all 13736
imp 13737 80
imp 831 13738
imp 13739 80
imp 13740 80
imp 144 13741
imp 13742 80
imp 13743 80
all 13744
imp 13745 80
imp 13746 80
all 13747
imp 13748 80
= 9112 906
imp 13750 80
all 13751
imp 13752 80
imp 13753 80
imp 904 13754
imp 13755 80
imp 13756 413
imp 13757 80
imp 13758 80
all 13759
imp 13760 80
imp 13761 80
all 13762
imp 13763 80
imp 13764 440
imp 13765 80
imp 13766 80
imp 183 13767
imp 13768 80
imp 13769 80
all 13770
imp 13771 80
imp 13772 80
all 13773
imp 13774 80
imp 835 13775
all 13776
imp 13777 80
imp 897 13778
imp 13779 80
imp 13780 80
imp 144 13781
imp 13782 80
imp 13783 80
all 13784
imp 13785 80
imp 13786 80
all 13787
imp 13788 80
imp 13789 949
imp 13749 13790
imp 816 13791
all 13792
all 13793
all 13794
= 8126 997
imp 13796 80
all 13797
imp 13798 80
imp 13799 80
imp 995 13800
imp 13801 80
imp 13802 1017
imp 13803 80
imp 13804 80
imp 8508 13805
imp 13806 80
imp 13807 80
all 13808
imp 13809 80
imp 13810 80
all 13811
imp 13812 80
imp 974 13813
imp 959 13814
all 13815
all 13816
= 8126 1052
imp 13818 80
all 13819
imp 13820 80
imp 13821 80
imp 1051 13822
imp 13823 80
imp 13824 8542
imp 13825 80
imp 13826 80
all 13827
imp 13828 80
imp 13829 80
all 13830
imp 13831 80
imp 1047 13832
imp 959 13833
all 13834
all 13835
* 145 8126
s 13837
= 120 13838
imp 13839 80
all 13840
imp 13841 80
* 1 13838
+ 13843 17
= 8336 13844
imp 13845 80
all 13846
imp 13847 80
imp 13848 80
imp 13842 13849
imp 13850 80
= 7866 1122
imp 13852 80
all 13853
imp 13854 80
imp 13855 80
imp 1120 13856
imp 13857 80
imp 13858 90
imp 13851 13859
imp 1099 13860
imp 1094 13861
imp 1090 13862
all 13863
all 13864
all 13865
* 184 13641
s 13867
= 120 13868
imp 13869 80
all 13870
imp 13871 80
v n47
* 1 13868
+ 13874 17
= 13873 13875
imp 13876 80
all 13877
imp 13878 80
imp 13879 80
imp 13872 13880
imp 13881 80
imp 13882 1255
imp 13883 80
imp 13884 80
all 13885
imp 13886 80
imp 13887 80
all 13888
imp 13889 80
imp 13890 440
imp 13891 80
imp 13892 80
imp 183 13893
imp 13894 80
imp 13895 80
all 13896
imp 13897 80
imp 13898 80
all 13899
imp 13900 80
imp 1166 13901
all 13902
imp 13903 80
imp 1161 13904
imp 13905 80
imp 13906 80
imp 144 13907
imp 13908 80
imp 13909 80
all 13910
imp 13911 80
imp 13912 80
all 13913
imp 13914 80
= 9379 845
imp 13916 80
all 13917
imp 13918 80
imp 13919 80
imp 842 13920
imp 13921 80
imp 13922 1255
imp 13923 80
imp 13924 80
all 13925
imp 13926 80
imp 13927 80
all 13928
imp 13929 80
imp 13930 440
imp 13931 80
imp 13932 80
imp 183 13933
imp 13934 80
imp 13935 80
all 13936
imp 13937 80
imp 13938 80
all 13939
imp 13940 80
imp 1166 13941
all 13942
imp 13943 80
imp 1300 13944
imp 13945 80
imp 13946 80
imp 144 13947
imp 13948 80
imp 13949 80
all 13950
imp 13951 80
imp 13952 80
all 13953
imp 13954 80
imp 13955 1443
imp 13915 13956
all 13957
all 13958
all 13959
all 13960
imp 1143 13961
all 13962
imp 13866 13963
imp 13836 13964
imp 13817 13965
imp 13795 13966
imp 812 13967
imp 808 13968
imp 804 13969
all 13970
all 13971
all 13972
all 13973
all 13974
all 13975
all 13976
all 13977
imp 13650 413
imp 13979 80
imp 13980 80
all 13981
imp 13982 80
imp 13983 80
all 13984
imp 13985 80
imp 13986 440
imp 13987 80
imp 13988 80
imp 183 13989
imp 13990 80
imp 13991 80
all 13992
imp 13993 80
imp 13994 80
all 13995
imp 13996 80
imp 835 13997
all 13998
imp 13999 80
imp 831 14000
imp 14001 80
imp 14002 80
imp 144 14003
imp 14004 80
imp 14005 80
all 14006
imp 14007 80
imp 14008 80
all 14009
imp 14010 80
imp 14011 950
imp 816 14012
all 14013
all 14014
all 14015
imp 8686 1020
imp 14017 80
imp 14018 80
all 14019
imp 14020 80
imp 14021 80
all 14022
imp 14023 80
imp 974 14024
imp 959 14025
all 14026
all 14027
imp 1059 8713
imp 14029 80
imp 14030 80
all 14031
imp 14032 80
imp 14033 80
all 14034
imp 14035 80
imp 1047 14036
imp 959 14037
all 14038
all 14039
* 145 8336
s 14041
= 120 14042
imp 14043 80
all 14044
imp 14045 80
* 1 14042
+ 14047 17
= 8499 14048
imp 14049 80
all 14050
imp 14051 80
imp 14052 80
imp 14046 14053
imp 14054 80
imp 14055 1130
imp 1099 14056
imp 1094 14057
imp 1090 14058
all 14059
all 14060
all 14061
* 184 13873
s 14063
= 120 14064
imp 14065 80
all 14066
imp 14067 80
v n48
* 1 14064
+ 14070 17
= 14069 14071
imp 14072 80
all 14073
imp 14074 80
imp 14075 80
imp 14068 14076
imp 14077 80
imp 14078 1255
imp 14079 80
imp 14080 80
all 14081
imp 14082 80
imp 14083 80
all 14084
imp 14085 80
imp 14086 440
imp 14087 80
imp 14088 80
imp 183 14089
imp 14090 80
imp 14091 80
all 14092
imp 14093 80
imp 14094 80
all 14095
imp 14096 80
imp 1166 14097
all 14098
imp 14099 80
imp 1161 14100
imp 14101 80
imp 14102 80
imp 144 14103
imp 14104 80
imp 14105 80
all 14106
imp 14107 80
imp 14108 80
all 14109
imp 14110 80
imp 14111 1444
all 14112
all 14113
all 14114
all 14115
imp 1143 14116
all 14117
imp 14062 14118
imp 14040 14119
imp 14028 14120
imp 14016 14121
imp 812 14122
imp 808 14123
imp 804 14124
all 14125
all 14126
all 14127
all 14128
all 14129
all 14130
all 14131
all 14132
all 14133
= 13873 845
imp 14135 80
all 14136
imp 14137 80
imp 14138 80
imp 842 14139
imp 14140 80
imp 14141 413
imp 14142 80
imp 14143 80
all 14144
imp 14145 80
imp 14146 80
all 14147
imp 14148 80
imp 14149 440
imp 14150 80
imp 14151 80
imp 183 14152
imp 14153 80
imp 14154 80
all 14155
imp 14156 80
imp 14157 80
all 14158
imp 14159 80
imp 835 14160
all 14161
imp 14162 80
imp 831 14163
imp 14164 80
imp 14165 80
imp 144 14166
imp 14167 80
imp 14168 80
all 14169
imp 14170 80
imp 14171 80
all 14172
imp 14173 80
imp 14174 950
imp 816 14175
all 14176
all 14177
all 14178
= 8826 982
imp 14180 80
all 14181
imp 14182 80
imp 14183 80
imp 980 14184
imp 14185 80
imp 14186 1020
imp 14187 80
imp 14188 80
all 14189
imp 14190 80
imp 14191 80
all 14192
imp 14193 80
imp 974 14194
imp 959 14195
all 14196
all 14197
= 8826 1064
imp 14199 80
all 14200
imp 14201 80
imp 14202 80
imp 1063 14203
imp 14204 80
imp 14205 1017
imp 14206 80
imp 14207 80
imp 1059 14208
imp 14209 80
imp 14210 80
all 14211
imp 14212 80
imp 14213 80
all 14214
imp 14215 80
imp 1047 14216
imp 959 14217
all 14218
all 14219
= 8677 1107
imp 14221 80
all 14222
imp 14223 80
imp 14224 80
imp 1105 14225
imp 14226 80
imp 14227 1130
imp 1099 14228
imp 1094 14229
imp 1090 14230
all 14231
all 14232
all 14233
v n49
= 14235 1176
imp 14236 80
all 14237
imp 14238 80
imp 14239 80
imp 1173 14240
imp 14241 80
imp 14242 1255
imp 14243 80
imp 14244 80
all 14245
imp 14246 80
imp 14247 80
all 14248
imp 14249 80
imp 14250 440
imp 14251 80
imp 14252 80
imp 183 14253
imp 14254 80
imp 14255 80
all 14256
imp 14257 80
imp 14258 80
all 14259
imp 14260 80
imp 1166 14261
all 14262
imp 14263 80
imp 1161 14264
imp 14265 80
imp 14266 80
imp 144 14267
imp 14268 80
imp 14269 80
all 14270
imp 14271 80
imp 14272 80
all 14273
imp 14274 80
imp 14275 1444
all 14276
all 14277
all 14278
all 14279
imp 1143 14280
all 14281
imp 14234 14282
imp 14220 14283
imp 14198 14284
imp 14179 14285
imp 812 14286
imp 808 14287
imp 804 14288
all 14289
all 14290
all 14291
all 14292
all 14293
all 14294
all 14295
all 14296
all 14297
all 14298
mp 1470 2199 2199
spec 1469 2940 14300
spec 14299 1174 14301
spec 14134 1167 14302
spec 13978 843 14303
spec 13716 836 14304
spec 13541 554 14305
spec 13320 898 14306
spec 13137 234 14307
spec 12907 1195 14308
spec 12715 278 14309
spec 12448 1629 14310
spec 12176 552 14311
mp 11809 14312 2199
mp 11805 14313 2199
mp 11801 14314 2199
mp 11797 14315 2199
mp 6220 14316 2199
mp 6274 14317 2199
mp 11718 14318 2199
spec 11676 1 14319
mp 10223 14320 2199
spec 11442 216 14321
spec 11214 350 14322
spec 10931 147 14323
spec 10647 17 14324
* 145 5
s 14326
= 542 14327
imp 14328 80
all 14329
imp 14330 80
* 1 14327
+ 14332 192
= 17 14333
imp 14334 80
all 14335
imp 14336 80
imp 14337 80
imp 14331 14338
imp 14339 80
= 7 147
imp 14341 80
all 14342
imp 14343 80
imp 14344 10480
all 14345
imp 14346 80
imp 14340 14347
imp 14348 80
imp 14349 80
imp 144 14350
imp 14351 80
imp 14352 80
all 14353
imp 14354 80
imp 14355 80
all 14356
imp 14357 80
= 1 1138
refl 221
law 14360
subst 14359 221 552 2199 14361
subst 14358 552 221 14362 2199
mp 10425 14325 14363
= 204 14327
imp 14365 80
all 14366
imp 14367 80
+ 14332 202
= 17 14369
imp 14370 80
all 14371
imp 14372 80
imp 14373 80
imp 14368 14374
imp 14375 80
imp 14344 10540
all 14377
imp 14378 80
imp 14376 14379
imp 14380 80
imp 14381 80
imp 144 14382
imp 14383 80
imp 14384 80
all 14385
imp 14386 80
imp 14387 80
all 14388
imp 14389 80
subst 14390 552 221 14362 2199
mp 10364 14364 14391
= 4754 14327
imp 14393 80
all 14394
imp 14395 80
+ 14332 216
= 17 14397
imp 14398 80
all 14399
imp 14400 80
imp 14401 80
imp 14396 14402
imp 14403 80
imp 14344 10600
all 14405
imp 14406 80
imp 14404 14407
imp 14408 80
imp 14409 80
imp 144 14410
imp 14411 80
imp 14412 80
all 14413
imp 14414 80
imp 14415 80
all 14416
imp 14417 80
subst 14418 552 221 14362 2199
mp 10304 14392 14419
= 1144 14327
imp 14421 80
all 14422
imp 14423 80
+ 14332 350
= 17 14425
imp 14426 80
all 14427
imp 14428 80
imp 14429 80
imp 14424 14430
imp 14431 80
imp 14344 5837
all 14433
imp 14434 80
imp 14432 14435
imp 14436 80
imp 14437 80
imp 144 14438
imp 14439 80
imp 14440 80
all 14441
imp 14442 80
imp 14443 80
all 14444
imp 14445 80
subst 14446 552 221 14362 2199
mp 10259 14420 14447
intro 14448
= 1138 1
+ 220 17
+ 14451 1
= 14452 5
imp 14453 80
all 14454
imp 14455 80
imp 14450 14456
spec 96 221 2199
spec 14457 552 14458
mp 10216 14459 2199
mp 10223 14449 14460
mp 10219 2199 14461
intro 14462
gen 14463
mp 10218 2199 14464
intro 14465
dne 14466
mp 5917 10215 14467
intro 14468
mp 5399 2199 2199
intro 14470
intro 14471
mp 5401 2199 14472
intro 14473
dne 14474
mp 5399 14469 14475
intro 14476
mp 5398 2199 2199
intro 14478
intro 14479
mp 5401 2199 14480
intro 14481
dne 14482
mp 5398 14477 14483
intro 14484
mp 5402 2199 2199
intro 14486
intro 14487
mp 5404 2199 14488
intro 14489
dne 14490
mp 5402 14485 14491
intro 14492
mp 5302 2199 2199
intro 14494
intro 14495
mp 5404 2199 14496
intro 14497
dne 14498
mp 5302 14493 14499
intro 14500
mp 5405 14501 2199
mp 5912 2199 14502
intro 14503
gen 14504
mp 5407 2199 14505
intro 14506
dne 14507
mp 5911 2199 14508
intro 14509
gen 14510
mp 5410 5910 14511
intro 14512
dne 14513
intro 14514
mp 4742 2199 2199
intro 14516
intro 14517
mp 4744 2199 14518
intro 14519
dne 14520
mp 4742 14515 14521
intro 14522
mp 4741 2199 2199
intro 14524
intro 14525
mp 4744 2199 14526
intro 14527
dne 14528
mp 4741 14523 14529
intro 14530
mp 4745 2199 2199
intro 14532
intro 14533
mp 4747 2199 14534
intro 14535
dne 14536
mp 4745 14531 14537
intro 14538
mp 4645 2199 2199
intro 14540
intro 14541
mp 4747 2199 14542
intro 14543
dne 14544
mp 4645 14539 14545
intro 14546
mp 4748 14547 2199
mp 5265 2199 14548
intro 14549
gen 14550
mp 4750 2199 14551
intro 14552
dne 14553
mp 5264 2199 14554
intro 14555
gen 14556
mp 4753 5263 14557
intro 14558
dne 14559
intro 14560
mp 4093 2199 2199
intro 14562
intro 14563
mp 4095 2199 14564
intro 14565
dne 14566
mp 4093 14561 14567
intro 14568
mp 4092 2199 2199
intro 14570
intro 14571
mp 4095 2199 14572
intro 14573
dne 14574
mp 4092 14569 14575
intro 14576
mp 4096 2199 2199
intro 14578
intro 14579
mp 4098 2199 14580
intro 14581
dne 14582
mp 4096 14577 14583
intro 14584
mp 3996 2199 2199
intro 14586
intro 14587
mp 4098 2199 14588
intro 14589
dne 14590
mp 3996 14585 14591
intro 14592
mp 4099 14593 2199
mp 4608 2199 14594
intro 14595
gen 14596
mp 4101 2199 14597
intro 14598
dne 14599
mp 4607 2199 14600
intro 14601
gen 14602
mp 4104 4606 14603
intro 14604
dne 14605
intro 14606
mp 3158 2199 2199
intro 14608
intro 14609
mp 3160 2199 14610
intro 14611
dne 14612
mp 3158 14607 14613
intro 14614
mp 3157 2199 2199
intro 14616
intro 14617
mp 3160 2199 14618
intro 14619
dne 14620
mp 3157 14615 14621
intro 14622
mp 3161 2199 2199
intro 14624
intro 14625
mp 3163 2199 14626
intro 14627
dne 14628
mp 3161 14623 14629
intro 14630
mp 3061 2199 2199
intro 14632
intro 14633
mp 3163 2199 14634
intro 14635
dne 14636
mp 3061 14631 14637
intro 14638
mp 3164 14639 2199
mp 3947 2199 14640
intro 14641
gen 14642
mp 3166 2199 14643
intro 14644
dne 14645
mp 3946 2199 14646
intro 14647
gen 14648
mp 3169 3945 14649
intro 14650
dne 14651
intro 14652
* 663 216
+ 9597 14654
= 13 14655
+ 17 2933
= 1 147
= 277 2704
imp 14659 80
all 14660
imp 14661 80
+ 2709 164
= 17 14663
imp 14664 80
all 14665
imp 14666 80
imp 14667 80
imp 14662 14668
imp 14669 80
imp 852 2578
imp 14671 80
imp 14672 80
all 14673
imp 14674 80
imp 14675 80
all 14676
imp 14677 80
imp 14678 440
imp 14679 80
imp 14680 80
imp 183 14681
imp 14682 80
imp 14683 80
all 14684
imp 14685 80
imp 14686 80
all 14687
imp 14688 80
imp 2721 14689
all 14690
imp 14691 80
imp 14670 14692
imp 14693 80
imp 14694 80
imp 144 14695
imp 14696 80
imp 14697 80
all 14698
imp 14699 80
imp 14700 80
all 14701
imp 14702 80
= 4754 202
imp 14704 80
all 14705
imp 14706 80
= 664 3217
imp 14708 80
all 14709
imp 14710 80
+ 3222 520
= 17 14712
imp 14713 80
all 14714
imp 14715 80
imp 14716 80
imp 14711 14717
imp 14718 80
imp 14719 3271
imp 14720 80
imp 14721 80
imp 144 14722
imp 14723 80
imp 14724 80
all 14725
imp 14726 80
imp 14727 80
all 14728
imp 14729 80
imp 2116 2828
imp 14731 80
imp 14732 80
all 14733
imp 14734 80
imp 14735 80
all 14736
imp 14737 80
imp 14738 440
imp 14739 80
imp 14740 80
imp 183 14741
imp 14742 80
imp 14743 80
all 14744
imp 14745 80
imp 14746 80
all 14747
imp 14748 80
imp 3234 14749
all 14750
imp 14751 80
imp 3230 14752
imp 14753 80
imp 14754 80
imp 144 14755
imp 14756 80
imp 14757 80
all 14758
imp 14759 80
imp 14760 80
all 14761
imp 14762 80
+ 1 14654
= 147 14764
imp 14763 14765
imp 14730 14766
imp 14707 14767
= 5411 185
imp 14769 80
all 14770
imp 14771 80
= 314 4106
imp 14773 80
all 14774
imp 14775 80
+ 4111 147
= 17 14777
imp 14778 80
all 14779
imp 14780 80
imp 14781 80
imp 14776 14782
imp 14783 80
imp 4123 3047
all 14785
imp 14786 80
imp 14784 14787
imp 14788 80
imp 14789 80
imp 144 14790
imp 14791 80
imp 14792 80
all 14793
imp 14794 80
imp 14795 80
all 14796
imp 14797 80
= 146 4106
imp 14799 80
all 14800
imp 14801 80
+ 4111 98
= 17 14803
imp 14804 80
all 14805
imp 14806 80
imp 14807 80
imp 14802 14808
imp 14809 80
imp 14810 4145
imp 14811 80
imp 14812 80
imp 144 14813
imp 14814 80
imp 14815 80
all 14816
imp 14817 80
imp 14818 80
all 14819
imp 14820 80
* 2221 653
+ 1 14822
= 5 14823
imp 14821 14824
imp 14798 14825
imp 14772 14826
all 14827
= 99 192
imp 14829 80
all 14830
imp 14831 80
imp 835 3727
all 14833
imp 14834 80
imp 831 14835
imp 14836 80
imp 14837 80
imp 144 14838
imp 14839 80
imp 14840 80
all 14841
imp 14842 80
imp 14843 80
all 14844
imp 14845 80
imp 3249 413
imp 14847 80
imp 14848 80
all 14849
imp 14850 80
imp 14851 80
all 14852
imp 14853 80
imp 14854 440
imp 14855 80
imp 14856 80
imp 183 14857
imp 14858 80
imp 14859 80
all 14860
imp 14861 80
imp 14862 80
all 14863
imp 14864 80
imp 835 14865
all 14866
imp 14867 80
imp 897 14868
imp 14869 80
imp 14870 80
imp 144 14871
imp 14872 80
imp 14873 80
all 14874
imp 14875 80
imp 14876 80
all 14877
imp 14878 80
* 17 202
+ 1 14880
= 5 14881
imp 14879 14882
imp 14846 14883
imp 14832 14884
all 14885
all 14886
spec 14887 351 2199
spec 14828 98 14888
spec 14768 17 14889
mp 1475 14890 2199
mp 3214 14891 2199
mp 14703 14892 2199
refl 98
law 14894
subst 14658 98 14657 14893 14895
+ 98 14654
+ 14897 1
= 14898 14655
= 1 5
= 1 17
= 351 51
imp 14902 80
= 5 10186
imp 14902 14904
imp 14903 90
imp 14906 80
imp 14905 14907
= 314 2704
imp 14909 80
all 14910
imp 14911 80
+ 2709 147
= 17 14913
imp 14914 80
all 14915
imp 14916 80
imp 14917 80
imp 14912 14918
imp 14919 80
imp 2721 2597
all 14921
imp 14922 80
imp 14920 14923
imp 14924 80
imp 14925 80
imp 144 14926
imp 14927 80
imp 14928 80
all 14929
imp 14930 80
imp 14931 80
all 14932
imp 14933 80
= 277 3217
imp 14935 80
all 14936
imp 14937 80
+ 3222 164
= 17 14939
imp 14940 80
all 14941
imp 14942 80
imp 14943 80
imp 14938 14944
imp 14945 80
imp 1886 2828
imp 14947 80
imp 14948 80
all 14949
imp 14950 80
imp 14951 80
all 14952
imp 14953 80
imp 14954 440
imp 14955 80
imp 14956 80
imp 183 14957
imp 14958 80
imp 14959 80
all 14960
imp 14961 80
imp 14962 80
all 14963
imp 14964 80
imp 3234 14965
all 14966
imp 14967 80
imp 14946 14968
imp 14969 80
imp 14970 80
imp 144 14971
imp 14972 80
imp 14973 80
all 14974
imp 14975 80
imp 14976 80
all 14977
imp 14978 80
imp 3234 2847
all 14980
imp 14981 80
imp 3230 14982
imp 14983 80
imp 14984 80
imp 144 14985
imp 14986 80
imp 14987 80
all 14988
imp 14989 80
imp 14990 80
all 14991
imp 14992 80
= 663 51
= 17 10094
imp 14994 14995
imp 14994 80
imp 14997 1012
imp 14998 80
imp 14996 14999
imp 15000 80
imp 14993 15001
imp 14979 15002
imp 14707 15003
imp 852 3028
imp 15005 80
imp 15006 80
all 15007
imp 15008 80
imp 15009 80
all 15010
imp 15011 80
imp 15012 440
imp 15013 80
imp 15014 80
imp 183 15015
imp 15016 80
imp 15017 80
all 15018
imp 15019 80
imp 15020 80
all 15021
imp 15022 80
imp 4123 15023
all 15024
imp 15025 80
imp 14784 15026
imp 15027 80
imp 15028 80
imp 144 15029
imp 15030 80
imp 15031 80
all 15032
imp 15033 80
imp 15034 80
all 15035
imp 15036 80
imp 913 3028
imp 15038 80
imp 15039 80
all 15040
imp 15041 80
imp 15042 80
all 15043
imp 15044 80
imp 15045 440
imp 15046 80
imp 15047 80
imp 183 15048
imp 15049 80
imp 15050 80
all 15051
imp 15052 80
imp 15053 80
all 15054
imp 15055 80
imp 4123 15056
all 15057
imp 15058 80
imp 14810 15059
imp 15060 80
imp 15061 80
imp 144 15062
imp 15063 80
imp 15064 80
all 15065
imp 15066 80
imp 15067 80
all 15068
imp 15069 80
= 2221 51
= 5 10031
imp 15071 15072
imp 15071 80
imp 15074 90
imp 15075 80
imp 15073 15076
imp 15077 80
imp 15070 15078
imp 15037 15079
imp 14772 15080
all 15081
imp 835 2135
all 15083
imp 15084 80
imp 831 15085
imp 15086 80
imp 15087 80
imp 144 15088
imp 15089 80
imp 15090 80
all 15091
imp 15092 80
imp 15093 80
all 15094
imp 15095 80
imp 835 2633
all 15097
imp 15098 80
imp 897 15099
imp 15100 80
imp 15101 80
imp 144 15102
imp 15103 80
imp 15104 80
all 15105
imp 15106 80
imp 15107 80
all 15108
imp 15109 80
= 17 51
= 5 9584
imp 15111 15112
imp 15111 80
imp 15114 90
imp 15115 80
imp 15113 15116
imp 15117 80
imp 15110 15118
imp 15096 15119
imp 14832 15120
all 15121
all 15122
spec 15123 351 2199
spec 15082 5 15124
spec 15004 1 15125
mp 1475 15126 2199
mp 14934 15127 2199
mp 2754 15128 2199
mp 14906 2199 2199
intro 15130
intro 15131
mp 14908 15129 15132
intro 15133
dne 15134
= 51 351
= 221 663
imp 15137 80
all 15138
imp 15139 80
= 221 5
imp 15141 80
all 15142
imp 15143 80
= 51 1
imp 15145 80
imp 15144 15146
spec 127 51 2199
spec 15147 351 15148
= 1778 663
imp 15150 80
all 15151
imp 15152 80
= 221 520
imp 15154 80
all 15155
imp 15156 80
= 221 216
imp 15158 80
all 15159
imp 15160 80
= 10073 5
imp 15162 80
all 15163
imp 15164 80
imp 15165 15144
imp 15161 15166
= 221 17
imp 15168 80
all 15169
imp 15170 80
imp 94 15144
imp 15171 15172
all 15173
spec 111 220 2199
spec 15174 350 15175
spec 15167 351 15176
mp 15157 15177 2199
spec 88 350 2199
mp 15153 15178 15179
mp 15140 15149 15180
= 1 663
refl 351
law 15183
subst 15182 351 51 2199 15184
mp 15136 15181 15185
intro 15186
mp 14903 15135 15187
refl 5
law 15189
subst 14901 5 1 15188 15190
refl 1
law 15192
subst 14900 1 5 15191 15193
+ 14897 17
= 15195 1
+ 1439 520
+ 17 15197
+ 5 15198
= 1 14655
= 14655 1
+ 10054 15197
+ 9949 1
+ 17 99
= 15203 15204
spec 10177 17 10178
spec 15205 15197 15206
+ 10054 2933
+ 9949 14654
= 15209 15203
= 14654 1
+ 51 350
* 15212 520
+ 51 520
* 15214 216
= 15215 1
+ 520 1439
spec 10095 1439 10096
* 51 520
+ 15219 1439
* 51 216
* 520 216
+ 15221 15222
+ 1 15222
= 15223 15224
spec 53 520 2199
refl 15220
law 15227
subst 15225 15219 520 15226 15228
* 15214 1
* 520 1
+ 52 15231
= 15230 15232
spec 9829 350 9830
spec 15233 520 15234
subst 15216 15220 15217 15229 15235
subst 15216 15217 15197 15218 15236
* 1 216
= 14654 15238
= 663 1
+ 350 51
spec 10187 51 10188
+ 520 51
= 1 15243
= 15243 1
+ 350 0
s 15246
+ 520 0
s 15248
= 15249 9850
add0 350
law 15251
refl 15247
law 15253
subst 15250 15246 350 15252 15254
addS 350 0
law 15256
subst 15245 15247 351 15255 15257
refl 15241
law 15259
subst 15244 15241 351 15258 15260
subst 15240 15241 15212 15242 15261
refl 2933
law 15263
subst 15239 351 15212 15262 15264
subst 15211 15213 15197 15237 15265
refl 15208
law 15267
subst 15210 2933 15197 15266 15268
= 14655 14764
+ 1 98
= 99 15271
spec 15 17 2199
spec 15272 5 15273
refl 2934
law 15275
subst 15270 18 10054 15274 15276
subst 15201 15208 15202 15269 15277
subst 15201 15202 15199 15207 15278
subst 15200 2934 15199 15279 15276
+ 15198 5
+ 15222 216
+ 98 15282
+ 15283 17
= 15284 1
+ 5 15197
+ 17 15286
+ 98 25
= 15288 15204
+ 5 9625
= 9933 15290
all 15291
spec 34 17 2199
spec 15292 5 15293
spec 15289 15197 15294
+ 15197 5
+ 17 15296
+ 15282 17
+ 98 15298
= 15299 99
= 15298 1
+ 1439 10057
+ 15222 25
+ 15222 1
+ 17 15304
= 15303 15305
* 216 653
+ 15307 8
+ 15307 1
+ 5 15309
= 15308 15310
all 15311
spec 34 1439 2199
spec 15312 5 15313
spec 15306 520 15314
+ 1439 5913
+ 15222 6685
= 15317 15304
refl 15316
law 15319
subst 15318 5913 10057 10097 15320
+ 15282 1
+ 15222 10073
= 15322 15323
+ 15307 5
+ 15325 1
= 15326 15308
all 15327
spec 23 1439 2199
spec 15328 520 15329
spec 15324 5 15330
subst 15301 15316 15302 15321 15331
subst 15301 15302 15286 15315 15332
refl 15297
law 15334
subst 15300 15296 15286 15333 15335
+ 15283 1
+ 98 15322
= 15337 15338
spec 9935 15197 9936
spec 15339 5 15340
subst 15285 15297 15287 15336 15341
subst 15285 15287 15199 15295 15342
= 15195 42
= 14897 99
refl 14657
law 15346
subst 15345 2933 15197 15266 15347
+ 14657 5
refl 15349
law 15350
subst 15344 14657 15198 15348 15351
subst 15196 15281 15199 15343 15352
subst 15196 15199 2934 15280 15353
subst 14899 5 1 15194 15354
subst 14656 14657 98 14896 15355
mp 2935 14653 15356
mp 2932 2199 15357
intro 15358
gen 15359
mp 2756 2931 15360
intro 15361
dne 15362
mp 2701 2199 15363
intro 15364
gen 15365
mp 2506 2700 15366
intro 15367
dne 15368
mp 2436 2199 15369
intro 15370
gen 15371
mp 2260 2435 15372
intro 15373
dne 15374
mp 37 2199 15375
intro 15376
gen 15377
mp 1994 2204 15378
intro 15379
dne 15380
intro 15381
intro 15382
intro 15383
intro 15384
intro 15385
intro 15386
intro 15387
intro 15388
intro 15389
intro 15390
intro 15391
intro 15392
intro 15393
gen 15394
gen 15395
gen 15396
gen 15397
gen 15398
gen 15399
gen 15400
gen 15401
gen 15402
gen 15403
gen 15404
gen 15405
gen 15406
intro 15407
intro 15408
intro 15409
intro 15410
intro 15411
intro 2199
mp 1851 15412 15413
intro 15414
mp 1471 15415 15413
intro 15416
mp 800 15417 15413
intro 15418
mp 473 15419 15413
intro 15420
= 120 17
imp 15422 80
all 15423
imp 15424 80
spec 117 5 2199
= 8 17
imp 15427 80
all 15428
imp 15429 80
= 146 17
imp 15431 80
all 15432
imp 15433 80
= 146 5
imp 15435 80
all 15436
imp 15437 80
imp 94 15438
imp 15434 15439
= 314 17
imp 15441 80
all 15442
imp 15443 80
= 314 5
imp 15445 80
all 15446
imp 15447 80
imp 94 15448
imp 15444 15449
all 15450
spec 111 6 2199
spec 15451 1 15452
spec 15440 5 15453
mp 124 15454 2199
spec 96 1 2199
spec 95 5 15456
subst 14901 5 1 2199 15190
mp 14900 15457 15458
mp 15430 15455 15459
mp 15425 15426 15460
intro 15461
intro 15462
gen 15463
gen 15464
mp 128 15421 15465
intro 15466
= 9850 0
nz 1
law 15469
+ 5 9850
+ 5 0
= 15471 15472
+ 1 6
= 15474 9539
= 6 0
imp 15475 15476
+ 1 119
= 15478 13
= 119 5
imp 15479 15480
all 15481
spec 46 9850 2199
spec 15482 0 15483
spec 15477 5 15484
+ 17 6
= 15486 1
+ 119 5
= 15488 1
+ 17 0
= 1 15490
add0 5
law 15492
refl 15472
law 15494
subst 15491 15472 5 15493 15495
subst 15489 5 15472 15496 2199
+ 51 13
= 1 15488
+ 9825 1
+ 51 17
+ 15501 5
= 15502 1
+ 51 8
+ 51 18
= 15505 129
refl 15504
law 15507
subst 15506 8 13 10129 15508
+ 15501 1
+ 51 25
= 15510 15511
= 15500 15504
all 15513
spec 23 51 2199
spec 15514 5 15515
spec 15512 1 15516
subst 15503 15504 15498 15509 15517
= 15488 13
= 119 1
+ 5 51
spec 10127 51 10128
+ 17 51
= 1 15523
= 15523 1
s 15472
s 15490
= 15527 9850
refl 15526
law 15529
subst 15528 15472 5 15493 15530
addS 5 0
law 15532
subst 15525 15526 6 15531 15533
refl 15521
law 15535
subst 15524 15521 6 15534 15536
subst 15520 15521 9825 15522 15537
refl 7
law 15539
subst 15519 6 9825 15538 15540
subst 15489 15500 15498 15518 15541
subst 15499 7 15498 15542 15540
+ 5 129
+ 17 9825
= 15545 1
+ 17 129
= 15547 15511
spec 10150 51 10151
spec 15548 1 15549
subst 15546 15504 15498 15509 15550
= 15486 25
= 6 1
+ 1 51
spec 15 1 2199
spec 14 51 15555
= 1 15521
= 15521 1
s 9539
= 15526 9850
add0 1
law 15561
refl 15559
law 15563
subst 15560 9539 1 15562 15564
addS 1 0
law 15566
subst 15558 15559 9850 15565 15567
refl 15554
law 15569
subst 15557 15554 9850 15568 15570
subst 15553 15554 129 15556 15571
refl 15471
law 15573
subst 15552 9850 129 15572 15574
subst 15487 15544 15498 15551 15575
subst 15487 15498 7 15543 15576
subst 15487 7 15472 15497 15577
mp 15473 15485 15578
mp 15468 15470 15579
mp 80 2199 15580
intro 15581
gen 15582
mp 115 2199 15583
intro 15584
dne 15585
intro 15586
gen 15587
mp 118 15467 15588
intro 15589
= 9625 17
imp 15591 80
all 15592
imp 15593 80
= 211 98
imp 15595 80
all 15596
imp 15597 80
= 9933 17
spec 15596 8 2199
+ 164 18
= 15601 1
= 1 98
= 1 9931
refl 99
law 15605
subst 15604 99 17 2199 15606
refl 17
law 15608
subst 15603 17 99 15607 15609
= 15601 13
= 1 1818
refl 9931
law 15613
subst 15612 9931 98 2199 15614
subst 14658 98 9931 15615 14895
+ 5 147
+ 1 15617
+ 1818 5
= 1 15619
= 15619 1
+ 15617 1
+ 17 164
+ 15623 5
= 15624 1
+ 5 10005
spec 32 147 10152
+ 17 9776
= 15628 25
spec 9542 1 9543
refl 15290
law 15631
subst 15629 9625 10005 15630 15632
+ 15623 1
+ 17 211
= 15634 15635
spec 10177 147 10178
spec 15636 1 15637
subst 15625 15290 15626 15633 15638
subst 15625 15626 15618 15627 15639
= 15619 13
spec 9542 5 9543
refl 9932
law 15643
subst 15641 9931 15617 15642 15644
subst 15621 15622 15618 15640 15645
subst 15620 9932 15618 15646 15644
+ 147 13
+ 164 10054
= 15649 1
+ 1 9931
+ 5 1818
= 15652 8
refl 15651
law 15654
subst 15653 9931 15617 15642 15655
spec 9969 1 9970
spec 9630 5 15657
subst 15650 15651 15618 15656 15658
= 15601 211
refl 9933
law 15661
subst 15660 8 13 10129 15662
subst 15602 15648 15618 15659 15663
subst 15602 15618 9932 15647 15664
subst 15611 9931 98 15616 15665
subst 15602 99 17 15610 15666
mp 15599 15600 15667
intro 15668
mp 15598 2199 15669
intro 15670
gen 15671
mp 102 2199 15672
intro 15673
dne 15674
mp 15594 2199 15675
intro 15676
gen 15677
mp 102 2199 15678
intro 15679
dne 15680
intro 15681
intro 15682
gen 15683
gen 15684
gen 15685
mp 112 15590 15686
intro 15687
= 15472 1
spec 92 0 2199
= 15490 1
subst 15691 5 1 2199 15493
mp 15689 15690 15692
intro 15693
intro 15694
gen 15695
gen 15696
mp 97 15688 15697
intro 15698
= 15554 9850
spec 86 51 2199
= 1 6
refl 9850
law 15703
subst 15702 9850 129 15572 15704
subst 15558 129 9850 15705 15556
mp 15700 15701 15706
intro 15707
gen 15708
mp 89 15699 15709
intro 15710
= 9539 1
spec 81 0 2199
mp 15712 15713 15562
intro 15714
gen 15715
mp 84 15711 15716
intro 15717
* 9597 5
= 15719 1
* 1 18
* 5 9597
= 15722 1
* 1 17
+ 15724 61
* 5 98
* 5 17
+ 15726 15727
= 15728 1
+ 67 61
* 98 5
+ 15731 15727
+ 15731 1
= 15732 15733
spec 63 1 2199
spec 62 5 15735
refl 15730
law 15737
subst 15734 61 56 15736 15738
+ 1 15727
= 15728 15740
spec 62 17 15735
refl 15725
law 15743
subst 15741 15724 67 15742 15744
subst 15729 15730 74 15739 15745
* 5 99
+ 15726 56
= 15747 15748
spec 71 1 2199
spec 70 17 15750
spec 15749 5 15751
subst 15723 15725 74 15746 15752
* 9597 1
* 1 9597
= 15754 15755
spec 63 18 2199
spec 15756 1 15757
subst 15720 15721 74 15753 15758
gen 15759
gen 15760
gen 15761
mp 78 15718 15762
intro 15763
* 17 15471
* 17 9850
+ 66 15766
= 15765 15767
imp 69 15768
all 15769
* 5 9539
* 5 0
+ 56 15772
= 15771 15773
ind 69
* 17 15472
= 15776 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 15780 15781
* 17 0
= 1 15783
mul0 5
law 15785
refl 15772
law 15787
subst 15784 15772 0 15786 15788
refl 15779
law 15790
subst 15782 0 15772 15789 15791
= 1 15780
add0 56
law 15794
subst 15793 15779 56 15795 15791
subst 15778 15779 15773 15792 15796
= 15776 67
refl 15771
law 15799
subst 15798 9539 1 15562 15800
subst 15777 56 15773 15797 15801
mp 15774 15775 15802
* 98 15486
= 15804 1
* 17 9
* 98 422
= 15807 1
+ 65 17
* 98 18
+ 15810 98
= 15811 1
+ 68 17
* 98 17
+ 15814 15731
+ 15815 98
= 15816 1
+ 67 17
+ 66 15818
+ 15731 98
+ 15814 15820
+ 15814 1
= 15821 15822
* 98 6
= 1 15824
mulS 17 1
law 15826
refl 15766
law 15828
subst 15825 15766 15818 15827 15829
refl 15819
law 15831
subst 15823 15818 15766 15830 15832
+ 15815 1
+ 15814 15733
= 15834 15835
* 147 98
+ 15837 5
+ 15838 1
+ 15837 8
= 15839 15840
all 15841
spec 23 66 2199
spec 15842 67 15843
spec 15836 17 15844
subst 15817 15819 15767 15833 15845
= 15811 15271
refl 15809
law 15848
subst 15847 65 68 2199 15849
subst 15812 15813 15767 15846 15850
mulS 17 8
law 15852
subst 15808 15809 15767 15851 15853
* 98 1
= 15804 15855
addS 5 1
law 15857
refl 15765
law 15859
subst 15856 15471 9 15858 15860
subst 15805 15806 15767 15854 15861
intro 15862
gen 15863
mp 15770 15803 15864
gen 15865
gen 15866
mp 72 15764 15867
intro 15868
* 5 9850
* 9850 5
= 15870 15871
imp 62 15872
all 15873
* 1 0
= 15875 48
ind 62
= 15772 1
* 0 5
= 1 15879
spec 49 1 2199
refl 48
law 15882
subst 15880 48 0 15881 15883
mul0 1
law 15885
subst 15878 0 48 15884 15886
mp 15876 15877 15887
* 17 6
= 15889 1
+ 56 5
+ 66 17
= 15892 1
+ 61 5
* 6 17
= 1 15895
spec 59 1 2199
spec 58 5 15897
refl 15871
law 15899
subst 15896 15871 15894 15898 15900
= 15892 42
refl 15891
law 15903
subst 15902 56 61 2199 15904
subst 15893 15894 15871 15901 15905
mulS 5 1
law 15907
subst 15890 15891 15871 15906 15908
intro 15909
gen 15910
mp 15874 15888 15911
gen 15912
mp 64 15869 15913
intro 15914
* 6 9850
+ 15870 9850
= 15916 15917
imp 58 15918
all 15919
* 9850 0
+ 15875 0
= 15921 15922
ind 58
* 6 0
= 15925 1
= 0 1
+ 15772 0
= 1 15928
add0 15875
law 15930
refl 15922
law 15932
subst 15929 15922 15875 15931 15933
= 1 15772
refl 15875
law 15936
subst 15935 15875 0 15886 15937
subst 15927 15875 15922 15934 15938
mul0 9850
law 15940
subst 15926 0 15922 15939 15941
mp 15923 15924 15942
* 119 6
= 15944 1
+ 55 6
+ 254 119
= 15947 1
+ 57 6
+ 66 5
+ 15950 119
= 15951 1
+ 57 5
s 15953
+ 15950 17
s 15955
= 15956 1
+ 15891 1
s 15958
+ 15892 5
s 15960
= 15961 1
+ 15891 9850
+ 15892 6
= 15964 15474
= 1 15889
refl 15870
law 15967
subst 15966 15870 15891 15908 15968
refl 15963
law 15970
subst 15965 15891 15870 15969 15971
= 1 15964
addS 15891 1
law 15974
subst 15973 15963 15959 15975 15971
subst 15962 15963 15917 15972 15976
= 15956 9850
+ 15950 1
+ 15781 5
= 15979 15980
+ 15814 5
+ 15982 1
+ 15822 5
= 15983 15984
all 15985
spec 29 56 2199
spec 15986 1 15987
spec 15981 5 15988
refl 15954
law 15990
subst 15978 15953 15958 15989 15991
subst 15957 15959 15917 15977 15992
addS 57 5
law 15994
subst 15952 15954 15917 15993 15995
= 15947 15478
refl 15946
law 15998
subst 15997 55 57 2199 15999
subst 15948 15949 15917 15996 16000
mulS 6 1
law 16002
subst 15945 15946 15917 16001 16003
intro 16004
gen 16005
mp 15920 15943 16006
gen 16007
mp 60 15915 16008
intro 16009
* 51 9850
= 16011 9850
imp 53 16012
all 16013
* 51 0
= 16015 0
ind 53
mul0 51
law 16018
mp 16016 16017 16019
* 51 6
= 16021 1
+ 52 51
+ 130 51
= 16024 1
+ 52 0
s 16026
+ 130 0
s 16028
= 16029 1
s 52
= 131 9850
refl 16031
law 16033
subst 16032 52 1 2199 16034
= 16029 9850
add0 52
law 16037
refl 16027
law 16039
subst 16036 16026 52 16038 16040
subst 16030 16031 9850 16035 16041
addS 52 0
law 16043
subst 16025 16027 9850 16042 16044
mulS 51 1
law 16046
subst 16022 16023 9850 16045 16047
intro 16048
gen 16049
mp 16014 16020 16050
mp 54 16010 16051
intro 16052
* 0 9850
= 16054 0
imp 49 16055
all 16056
* 0 0
= 16058 0
ind 49
mul0 0
law 16061
mp 16059 16060 16062
* 0 6
= 16064 1
+ 48 0
+ 15879 0
= 16067 1
add0 48
law 16069
subst 16068 48 0 2199 16070
mulS 0 1
law 16072
subst 16065 16066 0 16071 16073
intro 16074
gen 16075
mp 16057 16063 16076
mp 50 16053 16077
intro 16078
= 99 25
imp 16080 2436
= 9625 8
= 147 5
imp 16082 16083
all 16084
spec 40 17 2199
spec 16085 5 16086
spec 16081 1 16087
= 10174 1
+ 5 98
= 16090 1
spec 14 5 15555
subst 16091 13 8 16092 2199
spec 15272 1 15273
subst 16089 42 8 16093 16094
mp 36 16088 16095
intro 16096
gen 16097
gen 16098
gen 16099
mp 47 16079 16100
intro 16101
+ 17 9850
= 16103 15471
imp 16104 37
imp 38 16105
all 16106
= 15472 9539
imp 16108 90
ind 38
subst 15691 9539 1 15562 2199
subst 1012 15472 1 16111 15496
intro 16112
mp 16109 16110 16113
s 25
= 16115 9
inj 25 8
law 16117
s 10174
= 16119 1
+ 98 6
= 16121 1
subst 16122 15471 9 15858 2199
= 1 16121
addS 17 1
law 16125
refl 16103
law 16127
subst 16124 16103 16115 16126 16128
subst 16120 16103 9 16123 16129
mp 16116 16118 16130
mp 36 2199 16131
intro 16132
intro 16133
gen 16134
mp 16107 16114 16135
gen 16136
gen 16137
mp 41 16102 16138
intro 16139
+ 98 18
= 16141 1
+ 9597 5
= 16143 1
+ 10054 1
spec 15205 1 15206
= 16143 13
refl 19
law 16148
subst 16147 18 10054 15274 16149
subst 16144 16145 31 16146 16150
= 1 16143
+ 9597 1
= 16153 15288
spec 9935 5 9936
spec 16154 1 16155
subst 16152 19 20 16156 16149
subst 16142 19 31 16151 16157
gen 16158
gen 16159
gen 16160
mp 35 16140 16161
intro 16162
+ 17 13
+ 10174 17
= 1 16165
spec 9935 1 9936
spec 10176 5 16167
refl 26
law 16169
subst 16166 26 16164 16168 16170
= 16141 99
refl 20
law 16173
subst 16172 8 13 10129 16174
subst 16142 16164 26 16171 16175
subst 16144 20 26 16176 16156
gen 16177
gen 16178
gen 16179
mp 30 16163 16180
intro 16181
+ 18 9850
+ 17 15471
= 16183 16184
imp 21 16185
all 16186
+ 8 0
+ 5 9539
= 16188 16189
ind 21
+ 18 0
= 16192 1
= 18 25
= 1 15472
refl 9539
law 16196
subst 16195 9539 1 15562 16197
refl 8
law 16199
subst 16194 1 9539 16198 16200
add0 8
law 16202
subst 16193 8 16189 16201 16203
mp 16190 16191 16204
+ 9597 6
= 16206 1
s 19
s 16143
= 16209 1
s 20
s 16141
= 16212 1
+ 17 9
+ 98 422
= 16215 99
= 1 15486
subst 16217 15471 9 15858 15574
refl 16214
law 16219
subst 16216 9 15471 16218 16220
= 1 16215
addS 17 8
law 16223
subst 16222 16214 16211 16224 16220
subst 16213 16214 16184 16221 16225
= 16209 9850
refl 16208
law 16228
subst 16227 19 20 2199 16229
subst 16210 16211 16184 16226 16230
addS 18 1
law 16232
subst 16207 16208 16184 16231 16233
intro 16234
gen 16235
mp 16187 16205 16236
gen 16237
gen 16238
mp 24 16182 16239
intro 16240
+ 9850 5
= 15471 16242
imp 14 16243
all 16244
= 9539 2
ind 14
+ 0 5
= 1 16248
spec 3 1 2199
refl 2
law 16251
subst 16249 2 1 16250 16252
subst 15689 1 2 16253 15562
mp 16246 16247 16254
= 422 1
s 13
+ 6 17
= 1 16258
spec 11 1 2199
spec 10 5 16260
refl 16242
law 16262
subst 16259 16242 16257 16261 16263
= 422 9850
refl 9
law 16266
subst 16265 8 13 2199 16267
subst 16256 16257 16242 16264 16268
subst 15487 9 16242 16269 15858
intro 16270
gen 16271
mp 16245 16255 16272
gen 16273
mp 16 16241 16274
intro 16275
+ 6 9850
s 15471
= 16277 16278
imp 10 16279
all 16280
+ 9850 0
= 16282 15559
ind 10
+ 6 0
= 16285 1
= 6 9850
subst 16287 1 9539 16198 15704
add0 9850
law 16289
subst 16286 9850 15559 16288 16290
mp 16283 16284 16291
+ 119 6
= 16293 1
s 7
s 15488
= 16296 1
s 9
s 422
= 16299 9850
refl 16298
law 16301
subst 16300 9 15471 16218 16302
= 16296 9850
refl 16295
law 16305
subst 16304 7 9 2199 16306
subst 16297 16298 16278 16303 16307
addS 6 1
law 16309
subst 16294 16295 16278 16308 16310
intro 16311
gen 16312
mp 16281 16292 16313
gen 16314
mp 12 16276 16315
intro 16316
+ 0 9850
= 16318 9850
imp 3 16319
all 16320
+ 0 0
= 16322 0
ind 3
add0 0
law 16325
mp 16323 16324 16326
+ 0 6
= 16328 1
s 2
s 16248
= 16331 9850
refl 16330
law 16333
subst 16332 2 1 2199 16334
addS 0 1
law 16336
subst 16329 16330 9850 16335 16337
intro 16338
gen 16339
mp 16321 16327 16340
mp 4 16317 16341"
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
