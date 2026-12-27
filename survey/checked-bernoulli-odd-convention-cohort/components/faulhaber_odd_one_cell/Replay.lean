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
v n0
+ 0 1
v n9
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 5
all 16
imp 17 5
v n2
* 1 14
+ 20 9
= 19 21
imp 22 5
all 23
imp 24 5
imp 25 5
imp 18 26
imp 27 5
v n4
s 29
+ 30 1
v n5
s 32
* 33 12
s 34
= 31 35
imp 36 5
all 37
imp 38 5
* 1 35
+ 40 29
= 19 41
imp 42 5
all 43
imp 44 5
imp 45 5
imp 39 46
imp 47 5
s 12
+ 49 1
v n6
= 50 51
imp 52 5
all 53
imp 54 5
s 19
+ 56 1
s 0
* 58 29
s 59
= 57 60
imp 61 5
all 62
imp 63 5
* 1 60
+ 65 19
= 32 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 64 71
imp 72 5
v n19
* 33 74
s 75
= 57 76
imp 77 5
all 78
imp 79 5
v n20
* 1 76
+ 82 19
= 81 83
imp 84 5
all 85
imp 86 5
imp 87 5
imp 80 88
imp 89 5
v n10
s 91
+ 92 1
= 93 32
imp 94 5
all 95
imp 96 5
= 1 9
imp 97 98
+ 32 1
= 100 91
imp 101 5
all 102
imp 103 5
v n8
+ 105 0
v n13
= 106 107
s 10
+ 109 1
= 110 14
imp 111 5
all 112
imp 113 5
+ 20 10
= 19 115
imp 116 5
all 117
imp 118 5
imp 119 5
imp 114 120
imp 121 5
v n18
= 57 123
imp 124 5
all 125
imp 126 5
* 56 0
s 128
= 50 129
imp 130 5
all 131
imp 132 5
* 1 129
+ 134 12
= 29 135
imp 136 5
all 137
imp 138 5
imp 139 5
imp 133 140
imp 141 5
* 56 12
s 143
+ 144 1
s 56
* 146 0
s 147
= 145 148
imp 149 5
all 150
imp 151 5
* 1 148
+ 153 143
= 29 154
imp 155 5
all 156
imp 157 5
imp 158 5
imp 152 159
imp 160 5
imp 142 161
imp 127 162
all 163
all 164
+ 33 1
v n16
s 167
* 168 12
s 169
= 166 170
imp 171 5
all 172
imp 173 5
* 1 170
+ 175 32
= 19 176
imp 177 5
all 178
imp 179 5
imp 180 5
imp 174 181
imp 182 5
imp 183 5
imp 165 184
imp 185 5
imp 186 5
imp 122 187
imp 188 5
imp 189 5
all 190
imp 191 5
imp 192 5
all 193
imp 194 5
= 57 107
imp 196 5
all 197
imp 198 5
imp 199 162
all 200
all 201
v n11
s 203
* 204 12
s 205
= 31 206
imp 207 5
all 208
imp 209 5
* 1 206
+ 211 29
= 19 212
imp 213 5
all 214
imp 215 5
imp 216 5
imp 210 217
imp 218 5
imp 219 5
imp 202 220
imp 221 5
imp 222 5
imp 122 223
imp 224 5
imp 225 5
all 226
imp 227 5
imp 228 5
all 229
imp 230 5
= 57 105
imp 232 5
all 233
imp 234 5
imp 235 162
all 236
all 237
+ 58 1
s 51
* 240 12
s 241
= 239 242
imp 243 5
all 244
imp 245 5
* 1 242
+ 247 0
= 19 248
imp 249 5
all 250
imp 251 5
imp 252 5
imp 246 253
imp 254 5
imp 255 5
imp 238 256
imp 257 5
imp 258 5
imp 122 259
imp 260 5
imp 261 5
all 262
imp 263 5
imp 264 5
all 265
imp 266 5
* 12 1
* 268 29
= 269 19
imp 270 5
imp 267 271
imp 272 5
imp 273 5
imp 231 274
imp 275 5
imp 276 5
imp 195 277
imp 278 5
imp 279 5
imp 108 280
imp 281 5
imp 282 5
all 283
imp 284 5
imp 285 5
all 286
imp 287 5
imp 288 5
all 289
imp 290 5
imp 291 5
all 292
imp 293 5
imp 104 294
imp 295 5
imp 99 296
imp 297 5
= 19 268
imp 299 5
imp 298 300
imp 301 5
imp 302 5
imp 90 303
imp 304 5
imp 305 5
all 306
imp 307 5
imp 308 5
all 309
imp 310 5
+ 19 12
s 312
+ 313 1
s 58
* 315 29
s 316
= 314 317
imp 318 5
all 319
imp 320 5
* 1 317
+ 322 312
= 32 323
imp 324 5
all 325
imp 326 5
imp 327 5
imp 321 328
imp 329 5
imp 330 5
imp 311 331
imp 332 5
imp 333 5
imp 73 334
imp 335 5
imp 336 5
all 337
imp 338 5
imp 339 5
all 340
imp 341 5
imp 55 342
all 343
imp 344 5
imp 48 345
imp 346 5
imp 347 5
imp 28 348
imp 349 5
imp 350 5
all 351
imp 352 5
imp 353 5
all 354
imp 355 5
= 239 35
imp 357 5
all 358
imp 359 5
+ 40 0
= 19 361
imp 362 5
all 363
imp 364 5
imp 365 5
imp 360 366
imp 367 5
v n17
* 33 369
s 370
= 57 371
imp 372 5
all 373
imp 374 5
* 1 371
+ 376 19
= 123 377
imp 378 5
all 379
imp 380 5
imp 381 5
imp 375 382
imp 383 5
imp 384 303
imp 385 5
imp 386 5
all 387
imp 388 5
imp 389 5
all 390
imp 391 5
imp 392 331
imp 393 5
imp 394 5
imp 73 395
imp 396 5
imp 397 5
all 398
imp 399 5
imp 400 5
all 401
imp 402 5
imp 55 403
all 404
imp 405 5
imp 368 406
imp 407 5
imp 408 5
imp 28 409
imp 410 5
imp 411 5
all 412
imp 413 5
imp 414 5
all 415
imp 416 5
v n7
* 19 418
+ 1 419
= 12 420
imp 417 421
imp 356 422
imp 8 423
all 424
all 425
all 426
= 11 51
imp 428 5
all 429
imp 430 5
= 110 51
imp 432 5
all 433
imp 434 5
* 10 3
s 436
= 31 437
imp 438 5
all 439
imp 440 5
* 1 437
+ 442 29
= 91 443
imp 444 5
all 445
imp 446 5
imp 447 5
imp 441 448
imp 449 5
* 10 418
s 451
= 239 452
imp 453 5
all 454
imp 455 5
* 1 452
+ 457 0
= 105 458
imp 459 5
all 460
imp 461 5
imp 462 5
imp 456 463
imp 464 5
* 109 3
s 466
= 57 467
imp 468 5
all 469
imp 470 5
* 1 467
+ 472 19
= 91 473
imp 474 5
all 475
imp 476 5
imp 477 5
imp 471 478
imp 479 5
* 109 418
s 481
= 50 482
imp 483 5
all 484
imp 485 5
* 1 482
+ 487 12
= 105 488
imp 489 5
all 490
imp 491 5
imp 492 5
imp 486 493
imp 494 5
* 109 12
* 109 1
+ 497 29
= 496 498
imp 495 499
imp 480 500
imp 465 501
imp 450 502
imp 435 503
imp 431 504
imp 427 505
all 506
all 507
all 508
all 509
all 510
all 511
all 512
all 513
all 514
all 515
= 31 0
imp 517 5
all 518
imp 519 5
= 12 9
imp 520 521
= 2 29
imp 523 5
all 524
imp 525 5
+ 51 0
= 527 418
v n12
= 57 529
imp 530 5
all 531
imp 532 5
imp 533 162
all 534
all 535
* 92 12
s 537
= 166 538
imp 539 5
all 540
imp 541 5
* 1 538
+ 543 32
= 19 544
imp 545 5
all 546
imp 547 5
imp 548 5
imp 542 549
imp 550 5
imp 551 5
imp 536 552
imp 553 5
imp 554 5
imp 122 555
imp 556 5
imp 557 5
all 558
imp 559 5
imp 560 5
all 561
imp 562 5
= 57 203
imp 564 5
all 565
imp 566 5
imp 567 162
all 568
all 569
s 3
* 571 12
s 572
= 31 573
imp 574 5
all 575
imp 576 5
* 1 573
+ 578 29
= 19 579
imp 580 5
all 581
imp 582 5
imp 583 5
imp 577 584
imp 585 5
imp 586 5
imp 570 587
imp 588 5
imp 589 5
imp 122 590
imp 591 5
imp 592 5
all 593
imp 594 5
imp 595 5
all 596
imp 597 5
* 268 32
= 599 19
imp 600 5
imp 267 601
imp 602 5
imp 603 5
imp 598 604
imp 605 5
imp 606 5
imp 563 607
imp 608 5
imp 609 5
imp 528 610
imp 611 5
imp 612 5
all 613
imp 614 5
imp 615 5
all 616
imp 617 5
imp 618 5
all 619
imp 620 5
imp 621 5
all 622
imp 623 5
imp 526 624
imp 625 5
imp 522 626
imp 627 5
imp 520 98
imp 598 274
imp 630 5
imp 631 5
imp 563 632
imp 633 5
imp 634 5
imp 528 635
imp 636 5
imp 637 5
all 638
imp 639 5
imp 640 5
all 641
imp 642 5
imp 643 5
all 644
imp 645 5
imp 646 5
all 647
imp 648 5
imp 526 649
imp 650 5
imp 629 651
imp 652 5
= 12 1
imp 653 654
imp 628 655
all 656
all 657
all 658
all 659
= 239 51
imp 661 5
all 662
imp 663 5
* 56 51
s 665
= 50 666
imp 667 5
all 668
imp 669 5
* 1 666
+ 671 12
= 418 672
imp 673 5
all 674
imp 675 5
imp 676 5
imp 670 677
imp 678 5
* 30 107
s 680
= 57 681
imp 682 5
all 683
imp 684 5
v n14
* 1 681
+ 687 19
= 686 688
imp 689 5
all 690
imp 691 5
imp 692 5
imp 685 693
imp 694 5
* 30 203
s 696
= 50 697
imp 698 5
all 699
imp 700 5
* 1 697
+ 702 12
= 529 703
imp 704 5
all 705
imp 706 5
imp 707 5
imp 701 708
imp 709 5
+ 1 1
= 29 711
imp 712 5
all 713
imp 714 5
= 19 12
imp 715 716
imp 715 5
= 19 1
imp 718 719
imp 720 5
imp 717 721
imp 722 5
imp 723 5
imp 710 724
imp 725 5
imp 726 5
imp 695 727
imp 728 5
imp 729 5
all 730
imp 731 5
imp 732 5
all 733
imp 734 5
imp 679 735
imp 235 736
all 737
all 738
* 58 418
s 740
= 50 741
imp 742 5
all 743
imp 744 5
* 1 741
+ 746 12
= 105 747
imp 748 5
all 749
imp 750 5
imp 751 5
imp 745 752
imp 753 5
= 0 711
imp 755 5
all 756
imp 757 5
imp 758 5
imp 759 654
imp 754 760
imp 73 761
imp 739 762
imp 664 763
all 764
all 765
all 766
all 767
all 768
all 769
all 770
all 771
all 772
all 773
= 57 10
imp 775 5
all 776
imp 777 5
imp 778 98
= 11 19
imp 780 5
all 781
imp 782 5
+ 10 0
= 784 32
= 57 91
imp 786 5
all 787
imp 788 5
imp 789 162
all 790
all 791
s 105
* 793 12
s 794
= 166 795
imp 796 5
all 797
imp 798 5
* 1 795
+ 800 32
= 19 801
imp 802 5
all 803
imp 804 5
imp 805 5
imp 799 806
imp 807 5
imp 808 5
imp 792 809
imp 810 5
imp 811 5
imp 122 812
imp 813 5
imp 814 5
all 815
imp 816 5
imp 817 5
all 818
imp 819 5
imp 778 162
all 821
all 822
s 496
= 31 824
imp 825 5
all 826
imp 827 5
* 1 824
+ 829 29
= 19 830
imp 831 5
all 832
imp 833 5
imp 834 5
imp 828 835
imp 836 5
imp 837 5
imp 823 838
imp 839 5
imp 840 5
imp 122 841
imp 842 5
imp 843 5
all 844
imp 845 5
imp 846 5
all 847
imp 848 5
imp 849 274
imp 850 5
imp 851 5
imp 820 852
imp 853 5
imp 854 5
imp 785 855
imp 856 5
imp 857 5
all 858
imp 859 5
imp 860 5
all 861
imp 862 5
imp 863 5
all 864
imp 865 5
imp 866 5
all 867
imp 868 5
imp 783 869
imp 870 5
imp 779 871
imp 872 5
= 1 12
imp 873 874
all 875
all 876
= 166 105
imp 878 5
all 879
imp 880 5
* 56 107
s 882
= 50 883
imp 884 5
all 885
imp 886 5
* 1 883
+ 888 12
= 686 889
imp 890 5
all 891
imp 892 5
imp 893 5
imp 887 894
imp 895 5
* 30 74
s 897
= 57 898
imp 899 5
all 900
imp 901 5
* 1 898
+ 903 19
= 81 904
imp 905 5
all 906
imp 907 5
imp 908 5
imp 902 909
imp 910 5
* 30 369
s 912
= 50 913
imp 914 5
all 915
imp 916 5
* 1 913
+ 918 12
= 123 919
imp 920 5
all 921
imp 922 5
imp 923 5
imp 917 924
imp 925 5
imp 926 724
imp 927 5
imp 928 5
imp 911 929
imp 930 5
imp 931 5
all 932
imp 933 5
imp 934 5
all 935
imp 936 5
imp 896 937
imp 789 938
all 939
all 940
* 56 203
s 942
= 50 943
imp 944 5
all 945
imp 946 5
* 1 943
+ 948 12
= 529 949
imp 950 5
all 951
imp 952 5
imp 953 5
imp 947 954
imp 955 5
= 57 913
imp 957 5
all 958
imp 959 5
+ 918 19
= 123 961
imp 962 5
all 963
imp 964 5
imp 965 5
imp 960 966
imp 967 5
= 50 898
imp 969 5
all 970
imp 971 5
+ 903 12
= 81 973
imp 974 5
all 975
imp 976 5
imp 977 5
imp 972 978
imp 979 5
imp 980 724
imp 981 5
imp 982 5
imp 968 983
imp 984 5
imp 985 5
all 986
imp 987 5
imp 988 5
all 989
imp 990 5
imp 956 991
imp 789 992
all 993
all 994
s 418
* 996 369
s 997
= 57 998
imp 999 5
all 1000
imp 1001 5
* 1 998
+ 1003 19
= 123 1004
imp 1005 5
all 1006
imp 1007 5
imp 1008 5
imp 1002 1009
imp 1010 5
+ 793 1
= 1012 418
imp 1013 5
all 1014
imp 1015 5
imp 1016 98
+ 418 1
= 1018 105
imp 1019 5
all 1020
imp 1021 5
+ 91 0
= 1023 203
= 57 167
imp 1025 5
all 1026
imp 1027 5
imp 1028 162
all 1029
all 1030
s 686
* 1032 12
s 1033
= 166 1034
imp 1035 5
all 1036
imp 1037 5
* 1 1034
+ 1039 32
= 19 1040
imp 1041 5
all 1042
imp 1043 5
imp 1044 5
imp 1038 1045
imp 1046 5
imp 1047 5
imp 1031 1048
imp 1049 5
imp 1050 5
imp 122 1051
imp 1052 5
imp 1053 5
all 1054
imp 1055 5
imp 1056 5
all 1057
imp 1058 5
v n15
= 57 1060
imp 1061 5
all 1062
imp 1063 5
imp 1064 162
all 1065
all 1066
s 107
* 1068 12
s 1069
= 31 1070
imp 1071 5
all 1072
imp 1073 5
* 1 1070
+ 1075 29
= 19 1076
imp 1077 5
all 1078
imp 1079 5
imp 1080 5
imp 1074 1081
imp 1082 5
imp 1083 5
imp 1067 1084
imp 1085 5
imp 1086 5
imp 122 1087
imp 1088 5
imp 1089 5
all 1090
imp 1091 5
imp 1092 5
all 1093
imp 1094 5
imp 1095 274
imp 1096 5
imp 1097 5
imp 1059 1098
imp 1099 5
imp 1100 5
imp 1024 1101
imp 1102 5
imp 1103 5
all 1104
imp 1105 5
imp 1106 5
all 1107
imp 1108 5
imp 1109 5
all 1110
imp 1111 5
imp 1112 5
all 1113
imp 1114 5
imp 1022 1115
imp 1116 5
imp 1017 1117
imp 1118 5
= 32 268
imp 1120 5
imp 1119 1121
imp 1122 5
imp 1123 5
imp 1011 1124
imp 1125 5
imp 1126 5
all 1127
imp 1128 5
imp 1129 5
all 1130
imp 1131 5
* 996 1060
s 1133
= 57 1134
imp 1135 5
all 1136
imp 1137 5
* 1 1134
+ 1139 19
= 167 1140
imp 1141 5
all 1142
imp 1143 5
imp 1144 5
imp 1138 1145
imp 1146 5
= 29 268
imp 1148 5
imp 1119 1149
imp 1150 5
imp 1151 5
imp 1147 1152
imp 1153 5
imp 1154 5
all 1155
imp 1156 5
imp 1157 5
all 1158
imp 1159 5
* 996 107
s 1161
= 57 1162
imp 1163 5
all 1164
imp 1165 5
* 1 1162
+ 1167 19
= 686 1168
imp 1169 5
all 1170
imp 1171 5
imp 1172 5
imp 1166 1173
imp 1174 5
= 0 268
imp 1176 5
imp 1119 1177
imp 1178 5
imp 1179 5
imp 1175 1180
imp 1181 5
imp 1182 5
all 1183
imp 1184 5
imp 1185 5
all 1186
imp 1187 5
* 996 203
s 1189
= 57 1190
imp 1191 5
all 1192
imp 1193 5
* 1 1190
+ 1195 19
= 529 1196
imp 1197 5
all 1198
imp 1199 5
imp 1200 5
imp 1194 1201
imp 1202 5
imp 1119 300
imp 1204 5
imp 1205 5
imp 1203 1206
imp 1207 5
imp 1208 5
all 1209
imp 1210 5
imp 1211 5
all 1212
imp 1213 5
= 29 10
= 2 203
imp 1216 5
all 1217
imp 1218 5
v n25
* 33 1220
s 1221
= 57 1222
imp 1223 5
all 1224
imp 1225 5
v n26
* 1 1222
+ 1228 19
= 1227 1229
imp 1230 5
all 1231
imp 1232 5
imp 1233 5
imp 1226 1234
imp 1235 5
imp 1236 303
imp 1237 5
imp 1238 5
all 1239
imp 1240 5
imp 1241 5
all 1242
imp 1243 5
imp 1244 331
imp 1245 5
imp 1246 5
imp 73 1247
imp 1248 5
imp 1249 5
all 1250
imp 1251 5
imp 1252 5
all 1253
imp 1254 5
imp 55 1255
all 1256
imp 1257 5
imp 48 1258
imp 1259 5
imp 1260 5
imp 28 1261
imp 1262 5
imp 1263 5
all 1264
imp 1265 5
imp 1266 5
all 1267
imp 1268 5
v n23
* 33 1270
s 1271
= 57 1272
imp 1273 5
all 1274
imp 1275 5
v n24
* 1 1272
+ 1278 19
= 1277 1279
imp 1280 5
all 1281
imp 1282 5
imp 1283 5
imp 1276 1284
imp 1285 5
imp 1286 303
imp 1287 5
imp 1288 5
all 1289
imp 1290 5
imp 1291 5
all 1292
imp 1293 5
imp 1294 331
imp 1295 5
imp 1296 5
imp 73 1297
imp 1298 5
imp 1299 5
all 1300
imp 1301 5
imp 1302 5
all 1303
imp 1304 5
imp 55 1305
all 1306
imp 1307 5
imp 368 1308
imp 1309 5
imp 1310 5
imp 28 1311
imp 1312 5
imp 1313 5
all 1314
imp 1315 5
imp 1316 5
all 1317
imp 1318 5
* 19 3
+ 1 1320
= 12 1321
imp 1319 1322
imp 1269 1323
imp 1219 1324
all 1325
all 1326
all 1327
= 11 105
imp 1329 5
all 1330
imp 1331 5
= 110 105
imp 1333 5
all 1334
imp 1335 5
* 32 51
+ 312 1337
= 2 1338
imp 1336 1339
imp 1332 1340
imp 1328 1341
imp 1215 1342
imp 1214 1343
imp 1188 1344
imp 1160 1345
imp 1132 1346
imp 995 1347
imp 941 1348
imp 881 1349
all 1350
all 1351
all 1352
all 1353
all 1354
all 1355
all 1356
all 1357
all 1358
all 1359
all 1360
all 1361
all 1362
all 1363
all 1364
all 1365
imp 877 1366
imp 774 1367
imp 660 1368
imp 516 1369"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
imp 172 107
all 215
all 216
+ 51 1
= 218 6
imp 219 83
all 220
imp 221 83
all 222
s 51
= 224 0
= 1 5
imp 225 226
= 218 224
imp 228 83
all 229
imp 230 83
= 7 224
imp 232 83
all 233
imp 234 83
* 224 1
+ 236 5
= 237 17
imp 238 83
all 239
imp 240 83
imp 241 83
imp 235 242
imp 243 83
imp 231 244
imp 245 83
imp 227 246
imp 247 83
= 1 51
imp 191 249
imp 248 250
all 251
all 252
+ 1 1
= 5 254
imp 255 83
all 256
imp 257 83
= 236 5
imp 259 83
all 260
imp 261 83
imp 258 262
imp 262 258
imp 264 83
imp 263 265
imp 266 83
all 267
= 8 0
imp 269 83
all 270
imp 271 83
imp 272 190
all 273
* 111 1
= 275 17
imp 276 83
all 277
imp 278 83
= 275 18
imp 280 83
all 281
imp 282 83
= 275 5
imp 284 83
all 285
imp 286 83
imp 283 287
imp 279 288
all 289
all 290
all 291
imp 283 279
imp 287 293
all 294
all 295
all 296
+ 17 147
+ 0 275
= 298 299
imp 300 83
all 301
imp 302 83
imp 303 83
all 304
imp 305 83
= 70 5
imp 307 83
all 308
imp 309 83
imp 306 310
all 311
all 312
* 126 5
+ 111 314
* 126 1
+ 17 316
= 315 317
imp 318 83
all 319
imp 320 83
imp 321 83
all 322
imp 323 83
+ 17 314
+ 111 316
= 325 326
imp 327 83
all 328
imp 329 83
imp 330 83
all 331
imp 332 83
imp 324 333
all 334
all 335
all 336
= 218 5
imp 338 83
all 339
imp 340 83
imp 341 196
all 342
s 111
= 7 344
imp 345 83
all 346
imp 347 83
* 344 1
+ 349 5
= 350 17
imp 351 83
all 352
imp 353 83
imp 354 83
imp 348 355
imp 356 83
imp 357 83
all 358
imp 359 83
all 360
all 361
= 7 111
imp 363 83
all 364
imp 365 83
+ 69 1
= 367 111
imp 368 83
imp 366 369
imp 370 83
imp 371 83
all 372
imp 373 83
imp 374 83
all 375
imp 376 83
imp 341 377
all 378
all 379
= 17 0
= 5 0
imp 381 382
= 218 111
imp 384 83
all 385
imp 386 83
= 7 126
imp 388 83
all 389
imp 390 83
* 111 17
+ 392 1
= 393 126
imp 394 83
imp 391 395
imp 396 83
imp 397 83
all 398
imp 399 83
imp 387 400
imp 401 83
imp 383 402
imp 403 83
imp 371 404
all 405
all 406
all 407
all 408
imp 382 190
= 218 17
imp 411 83
all 412
imp 413 83
imp 414 374
imp 415 83
imp 410 416
imp 417 83
imp 418 83
all 419
imp 420 83
all 421
all 422
= 7 17
imp 424 83
all 425
imp 426 83
imp 199 427
all 428
all 429
s 126
+ 431 1
v n5
s 433
= 432 434
imp 435 83
all 436
imp 437 83
* 431 5
+ 439 111
= 440 433
* 431 1
+ 442 17
= 443 433
imp 444 203
imp 441 445
imp 438 446
all 447
all 448
all 449
all 450
all 451
all 452
+ 344 1
= 454 433
imp 455 83
all 456
imp 457 83
* 126 111
+ 459 17
= 460 433
imp 461 83
imp 458 462
imp 463 83
= 7 433
imp 465 83
all 466
imp 467 83
+ 314 1
= 469 433
imp 470 83
imp 468 471
imp 472 83
= 111 5
= 17 1
imp 475 83
imp 474 476
imp 477 83
imp 473 478
imp 464 479
all 480
all 481
all 482
all 483
all 484
all 485
= 1 111
imp 381 487
+ 275 5
= 489 126
imp 490 83
all 491
imp 492 83
imp 493 83
imp 366 494
imp 495 83
imp 387 496
imp 497 83
imp 488 498
imp 499 83
imp 500 371
imp 404 501
imp 387 502
all 503
all 504
all 505
all 506
imp 500 368
imp 404 508
all 509
all 510
all 511
all 512
= 1 17
imp 382 514
+ 70 5
= 516 111
imp 517 83
all 518
imp 519 83
imp 520 83
imp 427 521
imp 522 83
imp 414 523
imp 524 83
imp 515 525
imp 526 83
+ 126 275
= 298 528
imp 529 83
all 530
imp 531 83
imp 532 83
all 533
imp 534 83
imp 527 535
all 536
all 537
all 538
imp 371 500
all 540
all 541
all 542
all 543
imp 527 83
all 545
imp 546 83
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 341 553
all 554
all 555
imp 191 107
imp 310 557
all 558
all 559
+ 17 126
* 433 5
+ 561 562
+ 17 111
* 433 1
+ 564 565
= 563 566
imp 567 83
all 568
imp 569 83
imp 570 83
all 571
imp 572 83
+ 126 562
+ 111 565
= 574 575
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 573 582
all 583
all 584
all 585
all 586
imp 582 573
all 588
all 589
all 590
all 591
imp 310 306
all 593
all 594
+ 111 17
+ 596 316
= 315 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 287
imp 287 604
imp 606 83
imp 605 607
imp 608 83
all 609
all 610
all 611
+ 564 1
= 613 5
imp 614 83
all 615
imp 616 83
imp 185 617
imp 324 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 324 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 366 103
imp 636 637
imp 324 638
all 639
all 640
all 641
+ 111 562
+ 17 565
= 643 644
imp 645 83
all 646
imp 647 83
imp 648 83
all 649
imp 650 83
= 574 644
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
imp 651 658
imp 582 659
all 660
all 661
all 662
all 663
+ 17 275
= 298 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 218 433
imp 695 83
all 696
imp 697 83
= 168 433
imp 699 83
all 700
imp 701 83
+ 565 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 514
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 468 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 433 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 381 693
+ 275 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 387 760
imp 761 83
imp 752 762
imp 763 83
imp 500 103
imp 764 765
all 766
all 767
all 768
all 769
= 516 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 427 775
imp 776 83
imp 414 777
imp 778 83
imp 410 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 527 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 382 487
= 516 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 427 812
imp 813 83
imp 414 814
imp 815 83
imp 807 816
imp 817 83
imp 818 514
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 248 190
all 826
imp 258 827
imp 827 258
imp 829 83
imp 828 830
imp 831 83
all 832
imp 258 83
imp 248 249
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
= 51 254
imp 843 83
all 844
imp 845 83
imp 846 83
* 224 5
+ 111 848
+ 17 236
= 849 850
imp 851 83
all 852
imp 853 83
imp 854 83
all 855
imp 856 83
= 17 254
imp 858 83
all 859
imp 860 83
imp 861 258
imp 258 861
imp 863 83
imp 862 864
imp 865 83
imp 857 866
imp 866 857
imp 868 83
imp 867 869
imp 870 83
all 871
all 872
+ 132 562
+ 596 565
= 874 875
imp 876 83
all 877
imp 878 83
imp 879 83
all 880
imp 881 83
imp 882 582
all 883
all 884
all 885
all 886
imp 582 882
all 888
all 889
all 890
all 891
= 18 254
imp 893 83
all 894
imp 895 83
imp 896 866
imp 866 896
imp 898 83
imp 897 899
imp 900 83
all 901
all 902
+ 5 51
= 904 254
imp 905 83
all 906
imp 907 83
imp 908 834
imp 834 908
imp 910 83
imp 909 911
imp 912 83
all 913
* 167 111
s 915
= 7 916
imp 917 83
all 918
imp 919 83
* 916 1
+ 921 5
= 922 126
imp 923 83
all 924
imp 925 83
imp 926 83
imp 920 927
imp 928 83
* 1 916
+ 930 5
= 126 931
imp 932 83
all 933
imp 934 83
imp 935 83
imp 920 936
imp 937 83
imp 929 938
all 939
all 940
all 941
all 942
imp 938 83
all 944
imp 945 83
all 946
all 947
all 948
v n9
= 112 950
imp 951 83
all 952
imp 953 83
* 51 5
s 955
= 218 956
imp 957 83
all 958
imp 959 83
* 1 956
+ 961 0
= 17 962
imp 963 83
all 964
imp 965 83
imp 966 83
imp 960 967
imp 968 83
* 434 5
s 970
= 432 971
imp 972 83
all 973
imp 974 83
* 1 971
+ 976 126
= 17 977
imp 978 83
all 979
imp 980 83
imp 981 83
imp 975 982
imp 983 83
= 7 728
imp 985 83
all 986
imp 987 83
* 344 126
s 989
= 168 990
imp 991 83
all 992
imp 993 83
* 1 990
+ 995 17
= 433 996
imp 997 83
all 998
imp 999 83
imp 1000 83
imp 994 1001
imp 1002 83
v n19
* 434 1004
s 1005
= 168 1006
imp 1007 83
all 1008
imp 1009 83
v n20
* 1 1006
+ 1012 17
= 1011 1013
imp 1014 83
all 1015
imp 1016 83
imp 1017 83
imp 1010 1018
imp 1019 83
v n10
s 1021
+ 1022 1
= 1023 433
imp 1024 83
all 1025
imp 1026 83
imp 1027 190
+ 433 1
= 1029 1021
imp 1030 83
all 1031
imp 1032 83
v n8
+ 1034 111
v n13
= 1035 1036
+ 224 1
= 1038 956
imp 1039 83
all 1040
imp 1041 83
+ 961 51
= 17 1043
imp 1044 83
all 1045
imp 1046 83
imp 1047 83
imp 1042 1048
imp 1049 83
v n18
= 168 1051
imp 1052 83
all 1053
imp 1054 83
* 167 5
s 1056
+ 1057 1
s 167
* 1059 111
s 1060
= 1058 1061
imp 1062 83
all 1063
imp 1064 83
* 1 1061
+ 1066 1056
= 126 1067
imp 1068 83
all 1069
imp 1070 83
imp 1071 83
imp 1065 1072
imp 1073 83
imp 938 1074
imp 1055 1075
all 1076
all 1077
+ 434 1
v n16
s 1080
* 1081 5
s 1082
= 1079 1083
imp 1084 83
all 1085
imp 1086 83
* 1 1083
+ 1088 433
= 17 1089
imp 1090 83
all 1091
imp 1092 83
imp 1093 83
imp 1087 1094
imp 1095 83
imp 1096 83
imp 1078 1097
imp 1098 83
imp 1099 83
imp 1050 1100
imp 1101 83
imp 1102 83
all 1103
imp 1104 83
imp 1105 83
all 1106
imp 1107 83
= 168 1036
imp 1109 83
all 1110
imp 1111 83
imp 1112 1075
all 1113
all 1114
v n11
s 1116
* 1117 5
s 1118
= 432 1119
imp 1120 83
all 1121
imp 1122 83
* 1 1119
+ 1124 126
= 17 1125
imp 1126 83
all 1127
imp 1128 83
imp 1129 83
imp 1123 1130
imp 1131 83
imp 1132 83
imp 1115 1133
imp 1134 83
imp 1135 83
imp 1050 1136
imp 1137 83
imp 1138 83
all 1139
imp 1140 83
imp 1141 83
all 1142
imp 1143 83
= 168 1034
imp 1145 83
all 1146
imp 1147 83
imp 1148 1075
all 1149
all 1150
s 728
* 1152 5
s 1153
= 454 1154
imp 1155 83
all 1156
imp 1157 83
* 1 1154
+ 1159 111
= 17 1160
imp 1161 83
all 1162
imp 1163 83
imp 1164 83
imp 1158 1165
imp 1166 83
imp 1167 83
imp 1151 1168
imp 1169 83
imp 1170 83
imp 1050 1171
imp 1172 83
imp 1173 83
all 1174
imp 1175 83
imp 1176 83
all 1177
imp 1178 83
* 59 126
= 1180 17
imp 1181 83
imp 1179 1182
imp 1183 83
imp 1184 83
imp 1144 1185
imp 1186 83
imp 1187 83
imp 1108 1188
imp 1189 83
imp 1190 83
imp 1037 1191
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
imp 1033 1205
imp 1206 83
imp 1028 1207
imp 1208 83
= 17 59
imp 1210 83
imp 1209 1211
imp 1212 83
imp 1213 83
imp 1020 1214
imp 1215 83
imp 1216 83
all 1217
imp 1218 83
imp 1219 83
all 1220
imp 1221 83
s 18
+ 1223 1
s 344
* 1225 126
s 1226
= 1224 1227
imp 1228 83
all 1229
imp 1230 83
* 1 1227
+ 1232 18
= 433 1233
imp 1234 83
all 1235
imp 1236 83
imp 1237 83
imp 1231 1238
imp 1239 83
imp 1240 83
imp 1222 1241
imp 1242 83
imp 1243 83
imp 1003 1244
imp 1245 83
imp 1246 83
all 1247
imp 1248 83
imp 1249 83
all 1250
imp 1251 83
imp 988 1252
all 1253
imp 1254 83
imp 984 1255
imp 1256 83
imp 1257 83
imp 969 1258
imp 1259 83
imp 1260 83
all 1261
imp 1262 83
imp 1263 83
all 1264
imp 1265 83
= 454 971
imp 1267 83
all 1268
imp 1269 83
+ 976 111
= 17 1271
imp 1272 83
all 1273
imp 1274 83
imp 1275 83
imp 1270 1276
imp 1277 83
v n17
* 434 1279
s 1280
= 168 1281
imp 1282 83
all 1283
imp 1284 83
* 1 1281
+ 1286 17
= 1051 1287
imp 1288 83
all 1289
imp 1290 83
imp 1291 83
imp 1285 1292
imp 1293 83
imp 1294 1214
imp 1295 83
imp 1296 83
all 1297
imp 1298 83
imp 1299 83
all 1300
imp 1301 83
imp 1302 1241
imp 1303 83
imp 1304 83
imp 1003 1305
imp 1306 83
imp 1307 83
all 1308
imp 1309 83
imp 1310 83
all 1311
imp 1312 83
imp 988 1313
all 1314
imp 1315 83
imp 1278 1316
imp 1317 83
imp 1318 83
imp 969 1319
imp 1320 83
imp 1321 83
all 1322
imp 1323 83
imp 1324 83
all 1325
imp 1326 83
v n7
* 17 1328
+ 1 1329
= 5 1330
imp 1327 1331
imp 1266 1332
imp 954 1333
all 1334
all 1335
all 1336
= 218 728
imp 1338 83
all 1339
imp 1340 83
= 1038 728
imp 1342 83
all 1343
imp 1344 83
* 51 950
s 1346
= 432 1347
imp 1348 83
all 1349
imp 1350 83
* 1 1347
+ 1352 126
= 1021 1353
imp 1354 83
all 1355
imp 1356 83
imp 1357 83
imp 1351 1358
imp 1359 83
* 51 1328
s 1361
= 454 1362
imp 1363 83
all 1364
imp 1365 83
* 1 1362
+ 1367 111
= 1034 1368
imp 1369 83
all 1370
imp 1371 83
imp 1372 83
imp 1366 1373
imp 1374 83
* 224 950
s 1376
= 168 1377
imp 1378 83
all 1379
imp 1380 83
* 1 1377
+ 1382 17
= 1021 1383
imp 1384 83
all 1385
imp 1386 83
imp 1387 83
imp 1381 1388
imp 1389 83
* 224 1328
s 1391
= 7 1392
imp 1393 83
all 1394
imp 1395 83
* 1 1392
+ 1397 5
= 1034 1398
imp 1399 83
all 1400
imp 1401 83
imp 1402 83
imp 1396 1403
imp 1404 83
+ 236 126
= 848 1406
imp 1405 1407
imp 1390 1408
imp 1375 1409
imp 1360 1410
imp 1345 1411
imp 1341 1412
imp 1337 1413
all 1414
all 1415
all 1416
all 1417
all 1418
all 1419
all 1420
all 1421
all 1422
all 1423
imp 1424 1424
= 432 111
imp 1426 83
all 1427
imp 1428 83
imp 1429 382
= 112 126
imp 1431 83
all 1432
imp 1433 83
+ 728 111
= 1435 1328
v n12
= 168 1437
imp 1438 83
all 1439
imp 1440 83
imp 1441 1075
all 1442
all 1443
* 1022 5
s 1445
= 1079 1446
imp 1447 83
all 1448
imp 1449 83
* 1 1446
+ 1451 433
= 17 1452
imp 1453 83
all 1454
imp 1455 83
imp 1456 83
imp 1450 1457
imp 1458 83
imp 1459 83
imp 1444 1460
imp 1461 83
imp 1462 83
imp 1050 1463
imp 1464 83
imp 1465 83
all 1466
imp 1467 83
imp 1468 83
all 1469
imp 1470 83
= 168 1116
imp 1472 83
all 1473
imp 1474 83
imp 1475 1075
all 1476
all 1477
s 950
* 1479 5
s 1480
= 432 1481
imp 1482 83
all 1483
imp 1484 83
* 1 1481
+ 1486 126
= 17 1487
imp 1488 83
all 1489
imp 1490 83
imp 1491 83
imp 1485 1492
imp 1493 83
imp 1494 83
imp 1478 1495
imp 1496 83
imp 1497 83
imp 1050 1498
imp 1499 83
imp 1500 83
all 1501
imp 1502 83
imp 1503 83
all 1504
imp 1505 83
* 59 433
= 1507 17
imp 1508 83
imp 1179 1509
imp 1510 83
imp 1511 83
imp 1506 1512
imp 1513 83
imp 1514 83
imp 1471 1515
imp 1516 83
imp 1517 83
imp 1436 1518
imp 1519 83
imp 1520 83
all 1521
imp 1522 83
imp 1523 83
all 1524
imp 1525 83
imp 1526 83
all 1527
imp 1528 83
imp 1529 83
all 1530
imp 1531 83
imp 1434 1532
imp 1533 83
imp 1430 1534
imp 1535 83
imp 1429 190
imp 1506 1185
imp 1538 83
imp 1539 83
imp 1471 1540
imp 1541 83
imp 1542 83
imp 1436 1543
imp 1544 83
imp 1545 83
all 1546
imp 1547 83
imp 1548 83
all 1549
imp 1550 83
imp 1551 83
all 1552
imp 1553 83
imp 1554 83
all 1555
imp 1556 83
imp 1434 1557
imp 1558 83
imp 1537 1559
imp 1560 83
imp 1561 103
imp 1536 1562
all 1563
all 1564
all 1565
all 1566
imp 1567 1567
= 454 728
imp 1569 83
all 1570
imp 1571 83
* 167 728
s 1573
= 7 1574
imp 1575 83
all 1576
imp 1577 83
* 1 1574
+ 1579 5
= 1328 1580
imp 1581 83
all 1582
imp 1583 83
imp 1584 83
imp 1578 1585
imp 1586 83
* 431 1036
s 1588
= 168 1589
imp 1590 83
all 1591
imp 1592 83
v n14
* 1 1589
+ 1595 17
= 1594 1596
imp 1597 83
all 1598
imp 1599 83
imp 1600 83
imp 1593 1601
imp 1602 83
* 431 1116
s 1604
= 7 1605
imp 1606 83
all 1607
imp 1608 83
* 1 1605
+ 1610 5
= 1437 1611
imp 1612 83
all 1613
imp 1614 83
imp 1615 83
imp 1609 1616
imp 1617 83
= 126 254
imp 1619 83
all 1620
imp 1621 83
imp 1622 37
imp 1622 83
imp 1624 475
imp 1625 83
imp 1623 1626
imp 1627 83
imp 1628 83
imp 1618 1629
imp 1630 83
imp 1631 83
imp 1603 1632
imp 1633 83
imp 1634 83
all 1635
imp 1636 83
imp 1637 83
all 1638
imp 1639 83
imp 1587 1640
imp 1148 1641
all 1642
all 1643
* 344 1328
s 1645
= 7 1646
imp 1647 83
all 1648
imp 1649 83
* 1 1646
+ 1651 5
= 1034 1652
imp 1653 83
all 1654
imp 1655 83
imp 1656 83
imp 1650 1657
imp 1658 83
= 111 254
imp 1660 83
all 1661
imp 1662 83
imp 1663 83
imp 1664 103
imp 1659 1665
imp 1003 1666
imp 1644 1667
imp 1572 1668
all 1669
all 1670
all 1671
all 1672
all 1673
all 1674
all 1675
all 1676
all 1677
all 1678
imp 1679 1679
= 168 51
imp 1681 83
all 1682
imp 1683 83
imp 1684 190
+ 51 111
= 1686 433
= 168 1021
imp 1688 83
all 1689
imp 1690 83
imp 1691 1075
all 1692
all 1693
s 1034
* 1695 5
s 1696
= 1079 1697
imp 1698 83
all 1699
imp 1700 83
* 1 1697
+ 1702 433
= 17 1703
imp 1704 83
all 1705
imp 1706 83
imp 1707 83
imp 1701 1708
imp 1709 83
imp 1710 83
imp 1694 1711
imp 1712 83
imp 1713 83
imp 1050 1714
imp 1715 83
imp 1716 83
all 1717
imp 1718 83
imp 1719 83
all 1720
imp 1721 83
imp 1684 1075
all 1723
all 1724
s 848
= 432 1726
imp 1727 83
all 1728
imp 1729 83
* 1 1726
+ 1731 126
= 17 1732
imp 1733 83
all 1734
imp 1735 83
imp 1736 83
imp 1730 1737
imp 1738 83
imp 1739 83
imp 1725 1740
imp 1741 83
imp 1742 83
imp 1050 1743
imp 1744 83
imp 1745 83
all 1746
imp 1747 83
imp 1748 83
all 1749
imp 1750 83
imp 1751 1185
imp 1752 83
imp 1753 83
imp 1722 1754
imp 1755 83
imp 1756 83
imp 1687 1757
imp 1758 83
imp 1759 83
all 1760
imp 1761 83
imp 1762 83
all 1763
imp 1764 83
imp 1765 83
all 1766
imp 1767 83
imp 1768 83
all 1769
imp 1770 83
imp 414 1771
imp 1772 83
imp 1685 1773
imp 1774 83
imp 1775 226
all 1776
all 1777
imp 1778 1778
s 1328
* 1780 1279
s 1781
= 168 1782
imp 1783 83
all 1784
imp 1785 83
* 1 1782
+ 1787 17
= 1051 1788
imp 1789 83
all 1790
imp 1791 83
imp 1792 83
imp 1786 1793
imp 1794 83
+ 1695 1
= 1796 1328
imp 1797 83
all 1798
imp 1799 83
imp 1800 190
+ 1328 1
= 1802 1034
imp 1803 83
all 1804
imp 1805 83
+ 1021 111
= 1807 1116
= 168 1080
imp 1809 83
all 1810
imp 1811 83
imp 1812 1075
all 1813
all 1814
s 1594
* 1816 5
s 1817
= 1079 1818
imp 1819 83
all 1820
imp 1821 83
* 1 1818
+ 1823 433
= 17 1824
imp 1825 83
all 1826
imp 1827 83
imp 1828 83
imp 1822 1829
imp 1830 83
imp 1831 83
imp 1815 1832
imp 1833 83
imp 1834 83
imp 1050 1835
imp 1836 83
imp 1837 83
all 1838
imp 1839 83
imp 1840 83
all 1841
imp 1842 83
v n15
= 168 1844
imp 1845 83
all 1846
imp 1847 83
imp 1848 1075
all 1849
all 1850
s 1036
* 1852 5
s 1853
= 432 1854
imp 1855 83
all 1856
imp 1857 83
* 1 1854
+ 1859 126
= 17 1860
imp 1861 83
all 1862
imp 1863 83
imp 1864 83
imp 1858 1865
imp 1866 83
imp 1867 83
imp 1851 1868
imp 1869 83
imp 1870 83
imp 1050 1871
imp 1872 83
imp 1873 83
all 1874
imp 1875 83
imp 1876 83
all 1877
imp 1878 83
imp 1879 1185
imp 1880 83
imp 1881 83
imp 1843 1882
imp 1883 83
imp 1884 83
imp 1808 1885
imp 1886 83
imp 1887 83
all 1888
imp 1889 83
imp 1890 83
all 1891
imp 1892 83
imp 1893 83
all 1894
imp 1895 83
imp 1896 83
all 1897
imp 1898 83
imp 1806 1899
imp 1900 83
imp 1801 1901
imp 1902 83
= 433 59
imp 1904 83
imp 1903 1905
imp 1906 83
imp 1907 83
imp 1795 1908
imp 1909 83
imp 1910 83
all 1911
imp 1912 83
imp 1913 83
all 1914
hyp
+ 126 5
* 728 1328
+ 596 1918
= 1917 1919
+ 433 17
+ 126 111
* 1328 1034
+ 1922 1923
= 1921 1924
* 1479 1279
s 1926
= 168 1927
imp 1928 83
all 1929
imp 1930 83
* 1 1927
+ 1932 17
= 1051 1933
imp 1934 83
all 1935
imp 1936 83
imp 1937 83
imp 1931 1938
imp 1939 83
= 1023 950
imp 1941 83
all 1942
imp 1943 83
imp 1944 190
+ 950 1
= 1946 1021
imp 1947 83
all 1948
imp 1949 83
+ 1437 111
= 1951 1036
= 168 1279
imp 1953 83
all 1954
imp 1955 83
imp 1956 1075
all 1957
all 1958
s 1844
* 1960 5
s 1961
= 432 1962
imp 1963 83
all 1964
imp 1965 83
* 1 1962
+ 1967 126
= 17 1968
imp 1969 83
all 1970
imp 1971 83
imp 1972 83
imp 1966 1973
imp 1974 83
imp 1975 83
imp 1959 1976
imp 1977 83
imp 1978 83
imp 1050 1979
imp 1980 83
imp 1981 83
all 1982
imp 1983 83
imp 1984 83
all 1985
imp 1986 83
imp 1987 1185
imp 1988 83
imp 1989 83
imp 1108 1990
imp 1991 83
imp 1992 83
imp 1952 1993
imp 1994 83
imp 1995 83
all 1996
imp 1997 83
imp 1998 83
all 1999
imp 2000 83
imp 2001 83
all 2002
imp 2003 83
imp 2004 83
all 2005
imp 2006 83
imp 1950 2007
imp 2008 83
imp 1945 2009
imp 2010 83
= 728 59
imp 2012 83
imp 2011 2013
imp 2014 83
imp 2015 83
imp 1940 2016
imp 2017 83
imp 2018 83
all 2019
imp 2020 83
imp 2021 83
all 2022
+ 433 126
* 1034 950
+ 2024 2025
= 1435 2026
+ 1328 126
+ 728 433
* 950 1021
+ 2029 2030
= 2028 2031
* 1117 1279
s 2033
= 168 2034
imp 2035 83
all 2036
imp 2037 83
* 1 2034
+ 2039 17
= 1051 2040
imp 2041 83
all 2042
imp 2043 83
imp 2044 83
imp 2038 2045
imp 2046 83
s 1437
+ 2048 1
= 2049 1116
imp 2050 83
all 2051
imp 2052 83
imp 2053 190
+ 1116 1
= 2055 1437
imp 2056 83
all 2057
imp 2058 83
+ 1594 111
= 2060 1844
= 168 1011
imp 2062 83
all 2063
imp 2064 83
imp 2065 1075
all 2066
all 2067
s 1051
* 2069 5
s 2070
= 1079 2071
imp 2072 83
all 2073
imp 2074 83
* 1 2071
+ 2076 433
= 17 2077
imp 2078 83
all 2079
imp 2080 83
imp 2081 83
imp 2075 2082
imp 2083 83
imp 2084 83
imp 2068 2085
imp 2086 83
imp 2087 83
imp 1050 2088
imp 2089 83
imp 2090 83
all 2091
imp 2092 83
imp 2093 83
all 2094
imp 2095 83
= 168 1004
imp 2097 83
all 2098
imp 2099 83
imp 2100 1075
all 2101
all 2102
s 1279
* 2104 5
s 2105
= 432 2106
imp 2107 83
all 2108
imp 2109 83
* 1 2106
+ 2111 126
= 17 2112
imp 2113 83
all 2114
imp 2115 83
imp 2116 83
imp 2110 2117
imp 2118 83
imp 2119 83
imp 2103 2120
imp 2121 83
imp 2122 83
imp 1050 2123
imp 2124 83
imp 2125 83
all 2126
imp 2127 83
imp 2128 83
all 2129
imp 2130 83
imp 2131 1185
imp 2132 83
imp 2133 83
imp 2096 2134
imp 2135 83
imp 2136 83
imp 2061 2137
imp 2138 83
imp 2139 83
all 2140
imp 2141 83
imp 2142 83
all 2143
imp 2144 83
imp 2145 83
all 2146
imp 2147 83
imp 2148 83
all 2149
imp 2150 83
imp 2059 2151
imp 2152 83
imp 2054 2153
imp 2154 83
= 1328 59
imp 2156 83
imp 2155 2157
imp 2158 83
imp 2159 83
imp 2047 2160
imp 2161 83
imp 2162 83
all 2163
imp 2164 83
imp 2165 83
all 2166
+ 1034 433
+ 1328 728
* 1021 1116
+ 2169 2170
= 2168 2171
+ 950 728
+ 1034 1328
* 1116 1437
+ 2174 2175
= 2173 2176
* 1852 1279
s 2178
= 168 2179
imp 2180 83
all 2181
imp 2182 83
* 1 2179
+ 2184 17
= 1051 2185
imp 2186 83
all 2187
imp 2188 83
imp 2189 83
imp 2183 2190
imp 2191 83
+ 1816 1
= 2193 1036
imp 2194 83
all 2195
imp 2196 83
imp 2197 190
+ 1036 1
= 2199 1594
imp 2200 83
all 2201
imp 2202 83
+ 1080 111
= 2204 1279
v n22
= 168 2206
imp 2207 83
all 2208
imp 2209 83
imp 2210 1075
all 2211
all 2212
s 1011
* 2214 5
s 2215
= 1079 2216
imp 2217 83
all 2218
imp 2219 83
* 1 2216
+ 2221 433
= 17 2222
imp 2223 83
all 2224
imp 2225 83
imp 2226 83
imp 2220 2227
imp 2228 83
imp 2229 83
imp 2213 2230
imp 2231 83
imp 2232 83
imp 1050 2233
imp 2234 83
imp 2235 83
all 2236
imp 2237 83
imp 2238 83
all 2239
imp 2240 83
v n21
= 168 2242
imp 2243 83
all 2244
imp 2245 83
imp 2246 1075
all 2247
all 2248
s 1004
* 2250 5
s 2251
= 432 2252
imp 2253 83
all 2254
imp 2255 83
* 1 2252
+ 2257 126
= 17 2258
imp 2259 83
all 2260
imp 2261 83
imp 2262 83
imp 2256 2263
imp 2264 83
imp 2265 83
imp 2249 2266
imp 2267 83
imp 2268 83
imp 1050 2269
imp 2270 83
imp 2271 83
all 2272
imp 2273 83
imp 2274 83
all 2275
imp 2276 83
imp 2277 1185
imp 2278 83
imp 2279 83
imp 2241 2280
imp 2281 83
imp 2282 83
imp 2205 2283
imp 2284 83
imp 2285 83
all 2286
imp 2287 83
imp 2288 83
all 2289
imp 2290 83
imp 2291 83
all 2292
imp 2293 83
imp 2294 83
all 2295
imp 2296 83
imp 2203 2297
imp 2298 83
imp 2198 2299
imp 2300 83
= 1034 59
imp 2302 83
imp 2301 2303
imp 2304 83
imp 2305 83
imp 2192 2306
imp 2307 83
imp 2308 83
all 2309
imp 2310 83
imp 2311 83
all 2312
+ 1021 1328
+ 950 1034
* 1437 1036
+ 2315 2316
= 2314 2317
+ 1116 1034
+ 1021 950
* 1036 1594
+ 2320 2321
= 2319 2322
= 1036 254
imp 2324 83
all 2325
imp 2326 83
imp 2327 83
v n24
* 51 2329
s 2330
= 7 2331
imp 2332 83
all 2333
imp 2334 83
v n25
* 1 2331
+ 2337 5
= 2336 2338
imp 2339 83
all 2340
imp 2341 83
imp 2342 83
imp 2335 2343
imp 2344 83
imp 2345 83
all 2346
* 167 2336
s 2348
= 7 2349
imp 2350 83
all 2351
imp 2352 83
v n26
* 1 2349
+ 2355 5
= 2354 2356
imp 2357 83
all 2358
imp 2359 83
imp 2360 83
imp 2353 2361
imp 2362 83
imp 2363 83
all 2364
imp 2365 83
v n27
= 2367 931
imp 2368 83
all 2369
imp 2370 83
imp 2371 83
imp 920 2372
imp 2373 83
imp 2374 83
all 2375
imp 2376 83
all 2377
v n23
spec 948 2379 1916
spec 2378 2206 2380
spec 2366 0 2381
+ 1437 950
+ 1116 1021
* 1594 1844
+ 2384 2385
= 2383 2386
* 51 2379
s 2388
= 7 2389
imp 2390 83
all 2391
imp 2392 83
* 1 2389
+ 2394 5
= 2329 2395
imp 2396 83
all 2397
imp 2398 83
imp 2399 83
imp 2393 2400
imp 2401 83
imp 2402 83
all 2403
* 167 2329
s 2405
= 7 2406
imp 2407 83
all 2408
imp 2409 83
* 1 2406
+ 2411 5
= 2336 2412
imp 2413 83
all 2414
imp 2415 83
imp 2416 83
imp 2410 2417
imp 2418 83
imp 2419 83
all 2420
imp 2421 83
= 2354 931
imp 2423 83
all 2424
imp 2425 83
imp 2426 83
imp 920 2427
imp 2428 83
imp 2429 83
all 2430
imp 2431 83
all 2432
spec 948 2206 1916
spec 2433 2242 2434
spec 2422 0 2435
+ 1036 1021
+ 1437 1116
* 1844 1080
+ 2438 2439
= 2437 2440
* 224 2336
s 2442
= 1023 2443
imp 2444 83
all 2445
imp 2446 83
* 1 2443
+ 2448 1021
= 2354 2449
imp 2450 83
all 2451
imp 2452 83
imp 2453 83
imp 2447 2454
imp 2455 83
* 224 2379
s 2457
= 1796 2458
imp 2459 83
all 2460
imp 2461 83
* 1 2458
+ 2463 1034
= 2329 2464
imp 2465 83
all 2466
imp 2467 83
imp 2468 83
imp 2462 2469
imp 2470 83
+ 1391 1080
= 1376 2472
+ 1 1116
+ 1036 1437
* 1080 1279
+ 2475 2476
= 2474 2477
* 950 1034
= 1 1594
refl 1036
law 2481
subst 2480 1036 2479 1916 2482
* 1021 950
+ 2484 1116
+ 1 1437
+ 2486 2476
= 2485 2487
* 1328 728
= 1 1036
refl 1437
law 2491
subst 2490 1437 2489 1916 2492
* 1034 1328
+ 2494 1
+ 2495 2476
= 2485 2496
* 433 126
= 1 1437
refl 1116
law 2500
subst 2499 1116 2498 1916 2501
+ 2484 1
* 728 433
+ 2494 2504
+ 2505 2476
= 2503 2506
= 1 1116
refl 1021
law 2509
subst 2508 1021 392 1916 2510
+ 2484 459
* 1034 1
+ 2513 2504
+ 2514 2476
= 2512 2515
= 1 1328
+ 1081 1
= 2518 1844
imp 2519 83
all 2520
imp 2521 83
= 1034 0
imp 2522 2523
+ 1844 1
= 2525 1080
imp 2526 83
all 2527
imp 2528 83
+ 1051 111
= 2530 1004
= 168 2329
imp 2532 83
all 2533
imp 2534 83
imp 2535 1075
all 2536
all 2537
s 2206
* 2539 5
s 2540
= 1079 2541
imp 2542 83
all 2543
imp 2544 83
* 1 2541
+ 2546 433
= 17 2547
imp 2548 83
all 2549
imp 2550 83
imp 2551 83
imp 2545 2552
imp 2553 83
imp 2554 83
imp 2538 2555
imp 2556 83
imp 2557 83
imp 1050 2558
imp 2559 83
imp 2560 83
all 2561
imp 2562 83
imp 2563 83
all 2564
imp 2565 83
= 168 2379
imp 2567 83
all 2568
imp 2569 83
imp 2570 1075
all 2571
all 2572
s 2242
* 2574 5
s 2575
= 432 2576
imp 2577 83
all 2578
imp 2579 83
* 1 2576
+ 2581 126
= 17 2582
imp 2583 83
all 2584
imp 2585 83
imp 2586 83
imp 2580 2587
imp 2588 83
imp 2589 83
imp 2573 2590
imp 2591 83
imp 2592 83
imp 1050 2593
imp 2594 83
imp 2595 83
all 2596
imp 2597 83
imp 2598 83
all 2599
imp 2600 83
* 59 1437
= 2602 17
imp 2603 83
imp 1179 2604
imp 2605 83
imp 2606 83
imp 2601 2607
imp 2608 83
imp 2609 83
imp 2566 2610
imp 2611 83
imp 2612 83
imp 2531 2613
imp 2614 83
imp 2615 83
all 2616
imp 2617 83
imp 2618 83
all 2619
imp 2620 83
imp 2621 83
all 2622
imp 2623 83
imp 2624 83
all 2625
imp 2626 83
imp 2529 2627
imp 2628 83
imp 2524 2629
imp 2630 83
= 728 0
imp 2522 2632
* 59 1021
= 2634 17
imp 2635 83
imp 1179 2636
imp 2637 83
imp 2638 83
imp 2601 2639
imp 2640 83
imp 2641 83
imp 2566 2642
imp 2643 83
imp 2644 83
imp 2531 2645
imp 2646 83
imp 2647 83
all 2648
imp 2649 83
imp 2650 83
all 2651
imp 2652 83
imp 2653 83
all 2654
imp 2655 83
imp 2656 83
all 2657
imp 2658 83
imp 2529 2659
imp 2660 83
imp 2633 2661
imp 2662 83
+ 2104 1
= 2664 1080
imp 2665 83
all 2666
imp 2667 83
= 1328 0
imp 2668 2669
+ 1080 1
= 2671 1279
imp 2672 83
all 2673
imp 2674 83
+ 1004 111
= 2676 1011
= 168 2336
imp 2678 83
all 2679
imp 2680 83
imp 2681 1075
all 2682
all 2683
s 2379
* 2685 5
s 2686
= 1079 2687
imp 2688 83
all 2689
imp 2690 83
* 1 2687
+ 2692 433
= 17 2693
imp 2694 83
all 2695
imp 2696 83
imp 2697 83
imp 2691 2698
imp 2699 83
imp 2700 83
imp 2684 2701
imp 2702 83
imp 2703 83
imp 1050 2704
imp 2705 83
imp 2706 83
all 2707
imp 2708 83
imp 2709 83
all 2710
imp 2711 83
= 432 2541
imp 2713 83
all 2714
imp 2715 83
+ 2546 126
= 17 2717
imp 2718 83
all 2719
imp 2720 83
imp 2721 83
imp 2716 2722
imp 2723 83
imp 2724 83
imp 2538 2725
imp 2726 83
imp 2727 83
imp 1050 2728
imp 2729 83
imp 2730 83
all 2731
imp 2732 83
imp 2733 83
all 2734
imp 2735 83
* 59 1116
= 2737 17
imp 2738 83
imp 1179 2739
imp 2740 83
imp 2741 83
imp 2736 2742
imp 2743 83
imp 2744 83
imp 2712 2745
imp 2746 83
imp 2747 83
imp 2677 2748
imp 2749 83
imp 2750 83
all 2751
imp 2752 83
imp 2753 83
all 2754
imp 2755 83
imp 2756 83
all 2757
imp 2758 83
imp 2759 83
all 2760
imp 2761 83
imp 2675 2762
imp 2763 83
imp 2670 2764
imp 2765 83
imp 2668 190
imp 2736 1185
imp 2768 83
imp 2769 83
imp 2712 2770
imp 2771 83
imp 2772 83
imp 2677 2773
imp 2774 83
imp 2775 83
all 2776
imp 2777 83
imp 2778 83
all 2779
imp 2780 83
imp 2781 83
all 2782
imp 2783 83
imp 2784 83
all 2785
imp 2786 83
imp 2675 2787
imp 2788 83
imp 2767 2789
imp 2790 83
= 1328 1
imp 2791 2792
imp 2766 2793
+ 2069 1
= 2795 1279
imp 2796 83
all 2797
imp 2798 83
imp 2799 382
+ 1279 1
= 2801 1051
imp 2802 83
all 2803
imp 2804 83
+ 1011 111
= 2806 2242
= 168 2354
imp 2808 83
all 2809
imp 2810 83
imp 2811 1075
all 2812
all 2813
s 2329
* 2815 5
s 2816
= 1079 2817
imp 2818 83
all 2819
imp 2820 83
* 1 2817
+ 2822 433
= 17 2823
imp 2824 83
all 2825
imp 2826 83
imp 2827 83
imp 2821 2828
imp 2829 83
imp 2830 83
imp 2814 2831
imp 2832 83
imp 2833 83
imp 1050 2834
imp 2835 83
imp 2836 83
all 2837
imp 2838 83
imp 2839 83
all 2840
imp 2841 83
= 432 2687
imp 2843 83
all 2844
imp 2845 83
+ 2692 126
= 17 2847
imp 2848 83
all 2849
imp 2850 83
imp 2851 83
imp 2846 2852
imp 2853 83
imp 2854 83
imp 2684 2855
imp 2856 83
imp 2857 83
imp 1050 2858
imp 2859 83
imp 2860 83
all 2861
imp 2862 83
imp 2863 83
all 2864
imp 2865 83
imp 2866 1512
imp 2867 83
imp 2868 83
imp 2842 2869
imp 2870 83
imp 2871 83
imp 2807 2872
imp 2873 83
imp 2874 83
all 2875
imp 2876 83
imp 2877 83
all 2878
imp 2879 83
imp 2880 83
all 2881
imp 2882 83
imp 2883 83
all 2884
imp 2885 83
imp 2805 2886
imp 2887 83
imp 2800 2888
imp 2889 83
imp 2799 190
imp 2866 1185
imp 2892 83
imp 2893 83
imp 2842 2894
imp 2895 83
imp 2896 83
imp 2807 2897
imp 2898 83
imp 2899 83
all 2900
imp 2901 83
imp 2902 83
all 2903
imp 2904 83
imp 2905 83
all 2906
imp 2907 83
imp 2908 83
all 2909
imp 2910 83
imp 2805 2911
imp 2912 83
imp 2891 2913
imp 2914 83
imp 2915 103
imp 2890 2916
all 2917
+ 2250 1
= 2919 111
imp 2920 83
all 2921
imp 2922 83
imp 2923 382
= 112 1004
imp 2925 83
all 2926
imp 2927 83
= 1435 2206
= 168 2367
imp 2930 83
all 2931
imp 2932 83
imp 2933 1075
all 2934
all 2935
s 2336
* 2937 5
s 2938
= 1079 2939
imp 2940 83
all 2941
imp 2942 83
* 1 2939
+ 2944 433
= 17 2945
imp 2946 83
all 2947
imp 2948 83
imp 2949 83
imp 2943 2950
imp 2951 83
imp 2952 83
imp 2936 2953
imp 2954 83
imp 2955 83
imp 1050 2956
imp 2957 83
imp 2958 83
all 2959
imp 2960 83
imp 2961 83
all 2962
imp 2963 83
imp 2964 1515
imp 2965 83
imp 2966 83
imp 2929 2967
imp 2968 83
imp 2969 83
all 2970
imp 2971 83
imp 2972 83
all 2973
imp 2974 83
imp 2975 83
all 2976
imp 2977 83
imp 2978 83
all 2979
imp 2980 83
imp 2928 2981
imp 2982 83
imp 2924 2983
imp 2984 83
imp 2923 190
imp 2964 1540
imp 2987 83
imp 2988 83
imp 2929 2989
imp 2990 83
imp 2991 83
all 2992
imp 2993 83
imp 2994 83
all 2995
imp 2996 83
imp 2997 83
all 2998
imp 2999 83
imp 3000 83
all 3001
imp 3002 83
imp 2928 3003
imp 3004 83
imp 2986 3005
imp 3006 83
imp 3007 103
imp 2985 3008
all 3009
all 3010
mp 1567 1916 1916
spec 1566 1844 3012
spec 3011 1594 3013
spec 2918 728 3014
spec 2794 1034 3015
mp 2663 3016 1916
mp 2631 3017 1916
refl 728
law 3019
subst 2517 728 1034 3018 3020
+ 2025 731
+ 3022 2476
= 2512 3023
= 1 433
imp 2522 692
* 59 1034
= 3027 17
imp 3028 83
imp 1179 3029
imp 3030 83
imp 3031 83
imp 2601 3032
imp 3033 83
imp 3034 83
imp 2566 3035
imp 3036 83
imp 3037 83
imp 2531 3038
imp 3039 83
imp 3040 83
all 3041
imp 3042 83
imp 3043 83
all 3044
imp 3045 83
imp 3046 83
all 3047
imp 3048 83
imp 3049 83
all 3050
imp 3051 83
imp 2529 3052
imp 3053 83
imp 3026 3054
imp 3055 83
= 433 0
imp 2668 3057
* 59 950
= 3059 17
imp 3060 83
imp 1179 3061
imp 3062 83
imp 3063 83
imp 2736 3064
imp 3065 83
imp 3066 83
imp 2712 3067
imp 3068 83
imp 3069 83
imp 2677 3070
imp 3071 83
imp 3072 83
all 3073
imp 3074 83
imp 3075 83
all 3076
imp 3077 83
imp 3078 83
all 3079
imp 3080 83
imp 3081 83
all 3082
imp 3083 83
imp 2675 3084
imp 3085 83
imp 3058 3086
imp 3087 83
= 433 1
imp 2791 3089
imp 3088 3090
spec 2918 126 3014
spec 3091 1034 3092
mp 3056 3093 1916
mp 2631 3094 1916
refl 126
law 3096
subst 3025 126 1034 3095 3097
+ 2484 316
* 728 950
+ 2025 3100
+ 3101 2476
= 3099 3102
imp 2522 381
* 59 728
= 3105 17
imp 3106 83
imp 1179 3107
imp 3108 83
imp 3109 83
imp 2601 3110
imp 3111 83
imp 3112 83
imp 2566 3113
imp 3114 83
imp 3115 83
imp 2531 3116
imp 3117 83
imp 3118 83
all 3119
imp 3120 83
imp 3121 83
all 3122
imp 3123 83
imp 3124 83
all 3125
imp 3126 83
imp 3127 83
all 3128
imp 3129 83
imp 2529 3130
imp 3131 83
imp 3104 3132
imp 3133 83
= 111 0
imp 2668 3135
* 59 1328
= 3137 17
imp 3138 83
imp 1179 3139
imp 3140 83
imp 3141 83
imp 2736 3142
imp 3143 83
imp 3144 83
imp 2712 3145
imp 3146 83
imp 3147 83
imp 2677 3148
imp 3149 83
imp 3150 83
all 3151
imp 3152 83
imp 3153 83
all 3154
imp 3155 83
imp 3156 83
all 3157
imp 3158 83
imp 3159 83
all 3160
imp 3161 83
imp 2675 3162
imp 3163 83
imp 3136 3164
imp 3165 83
= 111 1
imp 2791 3167
imp 3166 3168
spec 2918 17 3014
spec 3169 1034 3170
mp 3134 3171 1916
mp 2631 3172 1916
refl 17
law 3174
subst 487 17 1034 3173 3175
* 126 950
+ 2484 3177
* 1 950
+ 2025 3179
+ 3180 2476
= 3178 3181
= 1 728
= 1844 254
imp 3184 83
all 3185
imp 3186 83
imp 3187 83
* 1960 2379
s 3189
= 1796 3190
imp 3191 83
all 3192
imp 3193 83
* 1 3190
+ 3195 1034
= 2329 3196
imp 3197 83
all 3198
imp 3199 83
imp 3200 83
imp 3194 3201
imp 3202 83
+ 1152 1
* 1960 2242
s 3205
= 3204 3206
imp 3207 83
all 3208
imp 3209 83
* 1 3206
+ 3211 728
= 2206 3212
imp 3213 83
all 3214
imp 3215 83
imp 3216 83
imp 3210 3217
imp 3218 83
* 167 2379
s 3220
= 7 3221
imp 3222 83
all 3223
imp 3224 83
* 1 3221
+ 3226 5
= 2329 3227
imp 3228 83
all 3229
imp 3230 83
imp 3231 83
imp 3225 3232
imp 3233 83
v n29
* 431 3235
s 3236
= 168 3237
imp 3238 83
all 3239
imp 3240 83
v n30
* 1 3237
+ 3243 17
= 3242 3244
imp 3245 83
all 3246
imp 3247 83
imp 3248 83
imp 3241 3249
imp 3250 83
* 431 2367
s 3252
= 7 3253
imp 3254 83
all 3255
imp 3256 83
v n28
* 1 3253
+ 3259 5
= 3258 3260
imp 3261 83
all 3262
imp 3263 83
imp 3264 83
imp 3257 3265
imp 3266 83
imp 3267 1629
imp 3268 83
imp 3269 83
imp 3251 3270
imp 3271 83
imp 3272 83
all 3273
imp 3274 83
imp 3275 83
all 3276
imp 3277 83
imp 3234 3278
imp 2065 3279
all 3280
all 3281
+ 1960 1
= 3283 1051
imp 3284 83
all 3285
imp 3286 83
= 2518 1004
imp 3288 83
all 3289
imp 3290 83
* 431 3242
s 3292
= 168 3293
imp 3294 83
all 3295
imp 3296 83
v n31
* 1 3293
+ 3299 17
= 3298 3300
imp 3301 83
all 3302
imp 3303 83
imp 3304 83
imp 3297 3305
imp 3306 83
* 431 3258
s 3308
= 7 3309
imp 3310 83
all 3311
imp 3312 83
* 1 3309
+ 3314 5
= 3235 3315
imp 3316 83
all 3317
imp 3318 83
imp 3319 83
imp 3313 3320
imp 3321 83
imp 3322 1629
imp 3323 83
imp 3324 83
imp 3307 3325
imp 3326 83
imp 3327 83
all 3328
imp 3329 83
imp 3330 83
all 3331
imp 3332 83
imp 2419 3333
imp 2246 3334
all 3335
all 3336
+ 1780 1
* 1081 2206
s 3339
= 3338 3340
imp 3341 83
all 3342
imp 3343 83
* 1 3340
+ 3345 1328
= 2379 3346
imp 3347 83
all 3348
imp 3349 83
imp 3350 83
imp 3344 3351
imp 3352 83
* 1081 2329
s 3354
= 7 3355
imp 3356 83
all 3357
imp 3358 83
* 1 3355
+ 3360 5
= 2336 3361
imp 3362 83
all 3363
imp 3364 83
imp 3365 83
imp 3359 3366
imp 3367 83
= 1080 254
imp 3369 83
all 3370
imp 3371 83
imp 3372 83
= 728 1
imp 3373 3374
imp 3368 3375
imp 3353 3376
imp 3337 3377
imp 3291 3378
= 2664 1011
imp 3380 83
all 3381
imp 3382 83
* 431 3298
s 3384
= 168 3385
imp 3386 83
all 3387
imp 3388 83
v n32
* 1 3385
+ 3391 17
= 3390 3392
imp 3393 83
all 3394
imp 3395 83
imp 3396 83
imp 3389 3397
imp 3398 83
= 7 3237
imp 3400 83
all 3401
imp 3402 83
+ 3243 5
= 3242 3404
imp 3405 83
all 3406
imp 3407 83
imp 3408 83
imp 3403 3409
imp 3410 83
imp 3411 1629
imp 3412 83
imp 3413 83
imp 3399 3414
imp 3415 83
imp 3416 83
all 3417
imp 3418 83
imp 3419 83
all 3420
imp 3421 83
imp 2363 3422
imp 2210 3423
all 3424
all 3425
* 2104 2379
s 3427
= 168 3428
imp 3429 83
all 3430
imp 3431 83
* 1 3428
+ 3433 17
= 2329 3434
imp 3435 83
all 3436
imp 3437 83
imp 3438 83
imp 3432 3439
imp 3440 83
* 2104 2336
s 3442
= 7 3443
imp 3444 83
all 3445
imp 3446 83
* 1 3443
+ 3448 5
= 2354 3449
imp 3450 83
all 3451
imp 3452 83
imp 3453 83
imp 3447 3454
imp 3455 83
= 1279 254
imp 3457 83
all 3458
imp 3459 83
imp 3460 83
imp 3461 103
imp 3456 3462
imp 3441 3463
imp 3426 3464
imp 3383 3465
all 3466
= 454 2242
imp 3468 83
all 3469
imp 3470 83
* 167 2354
s 3472
= 7 3473
imp 3474 83
all 3475
imp 3476 83
* 1 3473
+ 3478 5
= 2367 3479
imp 3480 83
all 3481
imp 3482 83
imp 3483 83
imp 3477 3484
imp 3485 83
* 431 3390
s 3487
= 168 3488
imp 3489 83
all 3490
imp 3491 83
v n33
* 1 3488
+ 3494 17
= 3493 3495
imp 3496 83
all 3497
imp 3498 83
imp 3499 83
imp 3492 3500
imp 3501 83
= 7 3293
imp 3503 83
all 3504
imp 3505 83
+ 3299 5
= 3298 3507
imp 3508 83
all 3509
imp 3510 83
imp 3511 83
imp 3506 3512
imp 3513 83
imp 3514 1629
imp 3515 83
imp 3516 83
imp 3502 3517
imp 3518 83
imp 3519 83
all 3520
imp 3521 83
imp 3522 83
all 3523
imp 3524 83
imp 3486 3525
imp 2570 3526
all 3527
all 3528
* 344 2329
s 3530
= 168 3531
imp 3532 83
all 3533
imp 3534 83
* 1 3531
+ 3536 17
= 2336 3537
imp 3538 83
all 3539
imp 3540 83
imp 3541 83
imp 3535 3542
imp 3543 83
* 344 2354
s 3545
= 7 3546
imp 3547 83
all 3548
imp 3549 83
* 1 3546
+ 3551 5
= 2367 3552
imp 3553 83
all 3554
imp 3555 83
imp 3556 83
imp 3550 3557
imp 3558 83
imp 3559 1665
imp 3544 3560
imp 3529 3561
imp 3471 3562
all 3563
all 3564
= 454 2206
imp 3566 83
all 3567
imp 3568 83
= 3258 1580
imp 3570 83
all 3571
imp 3572 83
imp 3573 83
imp 1578 3574
imp 3575 83
* 431 3493
s 3577
= 168 3578
imp 3579 83
all 3580
imp 3581 83
v n34
* 1 3578
+ 3584 17
= 3583 3585
imp 3586 83
all 3587
imp 3588 83
imp 3589 83
imp 3582 3590
imp 3591 83
= 7 3385
imp 3593 83
all 3594
imp 3595 83
+ 3391 5
= 3390 3597
imp 3598 83
all 3599
imp 3600 83
imp 3601 83
imp 3596 3602
imp 3603 83
imp 3604 1629
imp 3605 83
imp 3606 83
imp 3592 3607
imp 3608 83
imp 3609 83
all 3610
imp 3611 83
imp 3612 83
all 3613
imp 3614 83
imp 3576 3615
imp 2535 3616
all 3617
all 3618
= 2354 996
imp 3620 83
all 3621
imp 3622 83
imp 3623 83
imp 994 3624
imp 3625 83
* 344 2367
s 3627
= 7 3628
imp 3629 83
all 3630
imp 3631 83
* 1 3628
+ 3633 5
= 3258 3634
imp 3635 83
all 3636
imp 3637 83
imp 3638 83
imp 3632 3639
imp 3640 83
imp 3641 1665
imp 3626 3642
imp 3619 3643
imp 3569 3644
all 3645
all 3646
all 3647
= 454 2379
imp 3649 83
all 3650
imp 3651 83
* 431 3583
s 3653
= 168 3654
imp 3655 83
all 3656
imp 3657 83
v n35
* 1 3654
+ 3660 17
= 3659 3661
imp 3662 83
all 3663
imp 3664 83
imp 3665 83
imp 3658 3666
imp 3667 83
= 7 3488
imp 3669 83
all 3670
imp 3671 83
+ 3494 5
= 3493 3673
imp 3674 83
all 3675
imp 3676 83
imp 3677 83
imp 3672 3678
imp 3679 83
imp 3680 1629
imp 3681 83
imp 3682 83
imp 3668 3683
imp 3684 83
imp 3685 83
all 3686
imp 3687 83
imp 3688 83
all 3689
imp 3690 83
imp 1587 3691
imp 2681 3692
all 3693
all 3694
* 344 3258
s 3696
= 7 3697
imp 3698 83
all 3699
imp 3700 83
* 1 3697
+ 3702 5
= 3235 3703
imp 3704 83
all 3705
imp 3706 83
imp 3707 83
imp 3701 3708
imp 3709 83
imp 3710 1665
imp 1003 3711
imp 3695 3712
imp 3652 3713
all 3714
all 3715
all 3716
all 3717
* 431 3659
s 3719
= 168 3720
imp 3721 83
all 3722
imp 3723 83
v n36
* 1 3720
+ 3726 17
= 3725 3727
imp 3728 83
all 3729
imp 3730 83
imp 3731 83
imp 3724 3732
imp 3733 83
= 7 3578
imp 3735 83
all 3736
imp 3737 83
+ 3584 5
= 3583 3739
imp 3740 83
all 3741
imp 3742 83
imp 3743 83
imp 3738 3744
imp 3745 83
imp 3746 1629
imp 3747 83
imp 3748 83
imp 3734 3749
imp 3750 83
imp 3751 83
all 3752
imp 3753 83
imp 3754 83
all 3755
imp 3756 83
imp 1587 3757
imp 1148 3758
all 3759
all 3760
* 344 3235
s 3762
= 7 3763
imp 3764 83
all 3765
imp 3766 83
* 1 3763
+ 3768 5
= 3242 3769
imp 3770 83
all 3771
imp 3772 83
imp 3773 83
imp 3767 3774
imp 3775 83
imp 3776 1665
imp 1003 3777
imp 3761 3778
imp 1572 3779
all 3780
all 3781
all 3782
all 3783
all 3784
* 431 3725
s 3786
= 168 3787
imp 3788 83
all 3789
imp 3790 83
v n37
* 1 3787
+ 3793 17
= 3792 3794
imp 3795 83
all 3796
imp 3797 83
imp 3798 83
imp 3791 3799
imp 3800 83
= 3659 1611
imp 3802 83
all 3803
imp 3804 83
imp 3805 83
imp 1609 3806
imp 3807 83
imp 3808 1629
imp 3809 83
imp 3810 83
imp 3801 3811
imp 3812 83
imp 3813 83
all 3814
imp 3815 83
imp 3816 83
all 3817
imp 3818 83
imp 1587 3819
imp 1148 3820
all 3821
all 3822
= 3298 1652
imp 3824 83
all 3825
imp 3826 83
imp 3827 83
imp 1650 3828
imp 3829 83
imp 3830 1665
imp 1003 3831
imp 3823 3832
imp 1572 3833
all 3834
all 3835
all 3836
all 3837
all 3838
all 3839
* 431 3792
s 3841
= 168 3842
imp 3843 83
all 3844
imp 3845 83
v n38
* 1 3842
+ 3848 17
= 3847 3849
imp 3850 83
all 3851
imp 3852 83
imp 3853 83
imp 3846 3854
imp 3855 83
imp 3856 1632
imp 3857 83
imp 3858 83
all 3859
imp 3860 83
imp 3861 83
all 3862
imp 3863 83
imp 1587 3864
imp 1148 3865
all 3866
all 3867
imp 3868 1667
imp 1572 3869
all 3870
all 3871
all 3872
all 3873
all 3874
all 3875
all 3876
v n39
= 3878 1596
imp 3879 83
all 3880
imp 3881 83
imp 3882 83
imp 1593 3883
imp 3884 83
imp 3885 1632
imp 3886 83
imp 3887 83
all 3888
imp 3889 83
imp 3890 83
all 3891
imp 3892 83
imp 1587 3893
imp 1148 3894
all 3895
all 3896
imp 3897 1667
imp 1572 3898
all 3899
all 3900
all 3901
all 3902
all 3903
all 3904
all 3905
all 3906
mp 1679 1916 1916
spec 1678 2336 3908
spec 3907 2329 3909
spec 3877 2379 3910
spec 3840 2206 3911
spec 3785 1279 3912
spec 3718 2242 3913
spec 3648 1011 3914
spec 3565 1594 3915
spec 3467 433 3916
spec 3379 1328 3917
mp 3287 3918 1916
mp 3282 3919 1916
mp 3219 3920 1916
mp 3203 3921 1916
mp 3188 3922 1916
refl 433
law 3924
subst 3183 433 1328 3923 3925
+ 2484 3179
+ 2025 2025
+ 3928 2476
= 3927 3929
= 1 126
* 1960 2336
s 3932
= 1023 3933
imp 3934 83
all 3935
imp 3936 83
* 1 3933
+ 3938 1021
= 2354 3939
imp 3940 83
all 3941
imp 3942 83
imp 3943 83
imp 3937 3944
imp 3945 83
* 1960 1004
s 3947
= 432 3948
imp 3949 83
all 3950
imp 3951 83
* 1 3948
+ 3953 126
= 1011 3954
imp 3955 83
all 3956
imp 3957 83
imp 3958 83
imp 3952 3959
imp 3960 83
* 167 2242
s 3962
= 7 3963
imp 3964 83
all 3965
imp 3966 83
* 1 3963
+ 3968 5
= 2206 3969
imp 3970 83
all 3971
imp 3972 83
imp 3973 83
imp 3967 3974
imp 3975 83
= 168 3253
imp 3977 83
all 3978
imp 3979 83
+ 3259 17
= 3258 3981
imp 3982 83
all 3983
imp 3984 83
imp 3985 83
imp 3980 3986
imp 3987 83
imp 3988 3414
imp 3989 83
imp 3990 83
all 3991
imp 3992 83
imp 3993 83
all 3994
imp 3995 83
imp 3976 3996
imp 2065 3997
all 3998
all 3999
* 167 2206
s 4001
= 7 4002
imp 4003 83
all 4004
imp 4005 83
* 1 4002
+ 4007 5
= 2379 4008
imp 4009 83
all 4010
imp 4011 83
imp 4012 83
imp 4006 4013
imp 4014 83
= 168 3309
imp 4016 83
all 4017
imp 4018 83
+ 3314 17
= 3235 4020
imp 4021 83
all 4022
imp 4023 83
imp 4024 83
imp 4019 4025
imp 4026 83
imp 4027 3517
imp 4028 83
imp 4029 83
all 4030
imp 4031 83
imp 4032 83
all 4033
imp 4034 83
imp 4015 4035
imp 2246 4036
all 4037
all 4038
* 1081 1011
s 4040
= 1079 4041
imp 4042 83
all 4043
imp 4044 83
* 1 4041
+ 4046 433
= 2242 4047
imp 4048 83
all 4049
imp 4050 83
imp 4051 83
imp 4045 4052
imp 4053 83
* 1081 2354
s 4055
= 7 4056
imp 4057 83
all 4058
imp 4059 83
* 1 4056
+ 4061 5
= 2367 4062
imp 4063 83
all 4064
imp 4065 83
imp 4066 83
imp 4060 4067
imp 4068 83
= 126 1
imp 3373 4070
imp 4069 4071
imp 4054 4072
imp 4039 4073
imp 3291 4074
imp 3251 3607
imp 4076 83
imp 4077 83
all 4078
imp 4079 83
imp 4080 83
all 4081
imp 4082 83
imp 3234 4083
imp 2210 4084
all 4085
all 4086
* 2104 2242
s 4088
= 168 4089
imp 4090 83
all 4091
imp 4092 83
* 1 4089
+ 4094 17
= 2206 4095
imp 4096 83
all 4097
imp 4098 83
imp 4099 83
imp 4093 4100
imp 4101 83
* 2104 2367
s 4103
= 7 4104
imp 4105 83
all 4106
imp 4107 83
* 1 4104
+ 4109 5
= 3258 4110
imp 4111 83
all 4112
imp 4113 83
imp 4114 83
imp 4108 4115
imp 4116 83
imp 4117 3462
imp 4102 4118
imp 4087 4119
imp 3383 4120
all 4121
imp 3307 3683
imp 4123 83
imp 4124 83
all 4125
imp 4126 83
imp 4127 83
all 4128
imp 4129 83
imp 2419 4130
imp 2570 4131
all 4132
all 4133
* 344 2206
s 4135
= 168 4136
imp 4137 83
all 4138
imp 4139 83
* 1 4136
+ 4141 17
= 2379 4142
imp 4143 83
all 4144
imp 4145 83
imp 4146 83
imp 4140 4147
imp 4148 83
imp 4149 3711
imp 4134 4150
imp 3471 4151
all 4152
all 4153
= 2354 1580
imp 4155 83
all 4156
imp 4157 83
imp 4158 83
imp 1578 4159
imp 4160 83
imp 3399 3749
imp 4162 83
imp 4163 83
all 4164
imp 4165 83
imp 4166 83
all 4167
imp 4168 83
imp 4161 4169
imp 2535 4170
all 4171
all 4172
= 2329 996
imp 4174 83
all 4175
imp 4176 83
imp 4177 83
imp 994 4178
imp 4179 83
imp 4180 3777
imp 4173 4181
imp 3569 4182
all 4183
all 4184
all 4185
= 7 3654
imp 4187 83
all 4188
imp 4189 83
+ 3660 5
= 3659 4191
imp 4192 83
all 4193
imp 4194 83
imp 4195 83
imp 4190 4196
imp 4197 83
imp 4198 1629
imp 4199 83
imp 4200 83
imp 3502 4201
imp 4202 83
imp 4203 83
all 4204
imp 4205 83
imp 4206 83
all 4207
imp 4208 83
imp 1587 4209
imp 2681 4210
all 4211
all 4212
* 344 3242
s 4214
= 7 4215
imp 4216 83
all 4217
imp 4218 83
* 1 4215
+ 4220 5
= 3298 4221
imp 4222 83
all 4223
imp 4224 83
imp 4225 83
imp 4219 4226
imp 4227 83
imp 4228 1665
imp 1003 4229
imp 4213 4230
imp 3652 4231
all 4232
all 4233
all 4234
all 4235
= 7 3720
imp 4237 83
all 4238
imp 4239 83
+ 3726 5
= 3725 4241
imp 4242 83
all 4243
imp 4244 83
imp 4245 83
imp 4240 4246
imp 4247 83
imp 4248 1629
imp 4249 83
imp 4250 83
imp 3592 4251
imp 4252 83
imp 4253 83
all 4254
imp 4255 83
imp 4256 83
all 4257
imp 4258 83
imp 1587 4259
imp 1148 4260
all 4261
all 4262
* 344 3298
s 4264
= 7 4265
imp 4266 83
all 4267
imp 4268 83
* 1 4265
+ 4270 5
= 3390 4271
imp 4272 83
all 4273
imp 4274 83
imp 4275 83
imp 4269 4276
imp 4277 83
imp 4278 1665
imp 1003 4279
imp 4263 4280
imp 1572 4281
all 4282
all 4283
all 4284
all 4285
all 4286
= 3792 1611
imp 4288 83
all 4289
imp 4290 83
imp 4291 83
imp 1609 4292
imp 4293 83
imp 4294 1629
imp 4295 83
imp 4296 83
imp 3668 4297
imp 4298 83
imp 4299 83
all 4300
imp 4301 83
imp 4302 83
all 4303
imp 4304 83
imp 1587 4305
imp 1148 4306
all 4307
all 4308
= 3493 1652
imp 4310 83
all 4311
imp 4312 83
imp 4313 83
imp 1650 4314
imp 4315 83
imp 4316 1665
imp 1003 4317
imp 4309 4318
imp 1572 4319
all 4320
all 4321
all 4322
all 4323
all 4324
all 4325
imp 3734 1632
imp 4327 83
imp 4328 83
all 4329
imp 4330 83
imp 4331 83
all 4332
imp 4333 83
imp 1587 4334
imp 1148 4335
all 4336
all 4337
imp 4338 1667
imp 1572 4339
all 4340
all 4341
all 4342
all 4343
all 4344
all 4345
all 4346
= 3792 1596
imp 4348 83
all 4349
imp 4350 83
imp 4351 83
imp 1593 4352
imp 4353 83
imp 4354 1632
imp 4355 83
imp 4356 83
all 4357
imp 4358 83
imp 4359 83
all 4360
imp 4361 83
imp 1587 4362
imp 1148 4363
all 4364
all 4365
imp 4366 1667
imp 1572 4367
all 4368
all 4369
all 4370
all 4371
all 4372
all 4373
all 4374
all 4375
spec 1678 2379 3908
spec 4376 2206 4377
spec 4347 2336 4378
spec 4326 2329 4379
spec 4287 1279 4380
spec 4236 1004 4381
spec 4186 1051 4382
spec 4154 1594 4383
spec 4122 111 4384
spec 4075 950 4385
mp 3287 4386 1916
mp 4000 4387 1916
mp 3961 4388 1916
mp 3946 4389 1916
mp 3188 4390 1916
refl 111
law 4392
subst 3931 111 950 4391 4393
+ 2484 2484
= 4395 1
* 1034 1376
+ 1923 1923
+ 4398 2439
* 224 1021
* 950 4400
= 4401 1
* 1034 2472
* 224 1034
+ 4404 1279
* 1 4405
+ 2513 2513
+ 4407 2476
= 4406 4408
= 1 950
= 2518 51
imp 4411 83
all 4412
imp 4413 83
imp 4414 2523
= 218 1080
imp 4416 83
all 4417
imp 4418 83
= 1686 1004
imp 1751 2607
imp 4421 83
imp 4422 83
imp 2566 4423
imp 4424 83
imp 4425 83
imp 4420 4426
imp 4427 83
imp 4428 83
all 4429
imp 4430 83
imp 4431 83
all 4432
imp 4433 83
imp 4434 83
all 4435
imp 4436 83
imp 4437 83
all 4438
imp 4439 83
imp 4419 4440
imp 4441 83
imp 4415 4442
imp 4443 83
= 2664 51
imp 4445 83
all 4446
imp 4447 83
imp 4448 190
= 218 1279
imp 4450 83
all 4451
imp 4452 83
= 1686 1011
imp 2712 1754
imp 4455 83
imp 4456 83
imp 4454 4457
imp 4458 83
imp 4459 83
all 4460
imp 4461 83
imp 4462 83
all 4463
imp 4464 83
imp 4465 83
all 4466
imp 4467 83
imp 4468 83
all 4469
imp 4470 83
imp 4453 4471
imp 4472 83
imp 4449 4473
imp 4474 83
= 1 1080
imp 4475 4476
mp 1778 1916 1916
spec 1777 1844 4478
spec 4477 1034 4479
= 2664 5
imp 4481 83
all 4482
imp 4483 83
= 950 0
imp 4484 4485
= 8 1279
imp 4487 83
all 4488
imp 4489 83
= 1922 1011
= 168 950
imp 4492 83
all 4493
imp 4494 83
imp 4495 1075
all 4496
all 4497
* 1780 5
s 4499
= 432 4500
imp 4501 83
all 4502
imp 4503 83
* 1 4500
+ 4505 126
= 17 4506
imp 4507 83
all 4508
imp 4509 83
imp 4510 83
imp 4504 4511
imp 4512 83
imp 4513 83
imp 4498 4514
imp 4515 83
imp 4516 83
imp 1050 4517
imp 4518 83
imp 4519 83
all 4520
imp 4521 83
imp 4522 83
all 4523
imp 4524 83
* 59 1036
= 4526 17
imp 4527 83
imp 1179 4528
imp 4529 83
imp 4530 83
imp 4525 4531
imp 4532 83
imp 4533 83
imp 2712 4534
imp 4535 83
imp 4536 83
imp 4491 4537
imp 4538 83
imp 4539 83
all 4540
imp 4541 83
imp 4542 83
all 4543
imp 4544 83
imp 4545 83
all 4546
imp 4547 83
imp 4548 83
all 4549
imp 4550 83
imp 4490 4551
imp 4552 83
imp 4486 4553
imp 4554 83
subst 4555 1594 51 1916 1916
mp 4444 4480 4556
refl 1034
law 4558
subst 4410 1034 1844 4557 4559
* 1080 4405
= 4561 1
* 1328 1844
+ 4563 2439
+ 4563 4564
+ 4563 4563
+ 4566 2439
* 1034 1080
+ 4568 4568
+ 4569 2476
= 1 4570
+ 4569 1
+ 4568 1
+ 4568 4573
= 4572 4574
* 950 1279
+ 4576 5
+ 4577 1
+ 4576 8
= 4578 4579
all 4580
spec 23 4563 1916
spec 4581 4563 4582
spec 4575 2439 4583
refl 4567
law 4585
subst 4571 4567 4565 4584 4586
+ 1328 1080
+ 1328 4588
* 1844 4589
+ 1034 1279
+ 1034 4591
* 1080 4592
= 4593 1
* 1844 1328
* 1844 4588
+ 4595 4596
* 1080 1034
* 1080 4591
+ 4598 4599
= 4600 1
+ 4563 4596
+ 4568 4599
= 4603 4573
= 4599 1
+ 4595 2439
+ 4598 2476
+ 1 2476
= 4607 4608
* 1080 1
* 1 1080
= 4610 4611
spec 66 1844 1916
spec 4612 1328 4613
refl 4606
law 4615
subst 4609 4595 4563 4614 4616
+ 1034 1
* 1080 4618
+ 4598 4610
= 4619 4620
* 1279 8
* 1279 5
* 1279 1
+ 4623 4624
= 4622 4625
all 4626
spec 74 1844 1916
spec 4627 1328 4628
spec 4621 1080 4629
subst 4605 4606 4564 4617 4630
refl 4602
law 4632
subst 4604 4596 4564 4631 4633
+ 1 4599
= 4600 4635
refl 4597
law 4637
subst 4636 4595 4563 4614 4638
subst 4601 4602 4565 4634 4639
spec 4621 4588 4629
subst 4594 4597 4565 4640 4641
= 4561 4610
= 4405 1
+ 1328 1328
+ 4645 1080
+ 1034 1034
+ 4647 1
+ 1034 4618
= 4648 4649
+ 950 5
+ 4651 1
+ 950 8
= 4652 4653
all 4654
spec 23 1328 1916
spec 4655 1328 4656
spec 4650 1080 4657
+ 1 1279
= 4405 4659
= 4404 1
+ 51 51
* 4662 1328
* 4662 1034
= 4664 1
+ 1361 1361
* 51 1034
+ 4667 4667
= 4668 1
+ 1328 1361
+ 1034 4667
= 4671 4618
spec 56 1328 1916
refl 4670
law 4674
subst 4672 1361 1328 4673 4675
+ 1 4667
= 4668 4677
refl 4666
law 4679
subst 4678 1361 1328 4673 4680
subst 4669 4670 4645 4676 4681
* 4662 1
+ 55 55
= 4683 4684
+ 51 5
* 4686 1
+ 55 59
= 4687 4688
all 4689
spec 80 51 1916
spec 4690 51 4691
spec 4685 1328 4692
subst 4665 4666 4645 4682 4693
* 1 1034
= 4404 4695
= 1 4662
= 4662 1
+ 51 0
s 4699
= 4700 192
add0 51
law 4702
refl 4700
law 4704
subst 4701 4699 51 4703 4705
addS 51 0
law 4707
subst 4698 4700 224 4706 4708
refl 4662
law 4710
subst 4697 4662 224 4709 4711
refl 1391
law 4713
subst 4696 224 4662 4712 4714
subst 4661 4663 4645 4694 4715
refl 2472
law 4717
subst 4660 1391 4645 4716 4718
subst 4644 4646 4589 4658 4719
* 1844 2472
refl 4721
law 4722
subst 4643 2472 4589 4720 4723
subst 4562 4590 4565 4642 4724
subst 4562 4565 4567 4587 4725
subst 4409 1844 1034 4560 4726
* 950 1
= 4401 4728
refl 4397
law 4730
subst 4729 1376 2472 1916 4731
subst 4402 4403 4399 4727 4732
= 1 4401
+ 950 950
* 1034 4735
+ 1021 1
* 950 4737
+ 2030 4728
= 4738 4739
* 1021 8
* 1021 5
* 1021 1
+ 4742 4743
= 4741 4744
all 4745
spec 74 1034 1916
spec 4746 950 4747
spec 4740 950 4748
= 4400 1
* 4662 950
* 4662 1021
= 4752 1
+ 1346 1346
* 51 1021
+ 4755 4755
= 4756 1
+ 950 1346
+ 1021 4755
= 4759 4737
spec 56 950 1916
refl 4758
law 4762
subst 4760 1346 950 4761 4763
+ 1 4755
= 4756 4765
refl 4754
law 4767
subst 4766 1346 950 4761 4768
subst 4757 4758 4735 4764 4769
spec 4685 950 4692
subst 4753 4754 4735 4770 4771
* 1 1021
= 4400 4773
refl 1376
law 4775
subst 4774 224 4662 4712 4776
subst 4750 4751 4735 4772 4777
subst 4729 1376 4735 4778 4731
subst 4402 4736 3928 4749 4779
subst 4734 4397 3928 4780 4731
+ 2025 2479
+ 2030 2484
+ 2030 1
= 4783 4784
= 4743 4773
spec 66 950 1916
spec 4786 1034 4787
refl 4782
law 4789
subst 4785 2479 2025 4788 4790
+ 1 2484
= 4395 4792
+ 2479 2479
refl 4794
law 4795
subst 4793 2479 2025 4788 4796
subst 4396 4782 3928 4791 4797
subst 4396 3928 4397 4781 4798
subst 4396 4397 4399 4733 4799
subst 3930 950 111 4394 4800
subst 3182 1328 433 3926 4801
subst 3103 1034 17 3176 4802
subst 3024 1034 126 3098 4803
subst 2516 1034 728 3021 4804
subst 2507 392 1021 2511 4805
subst 2497 2498 1116 2502 4806
subst 2488 2489 1437 2493 4807
subst 2478 2479 1036 2483 4808
intro 4809
* 51 2336
s 4811
= 168 4812
imp 4813 83
all 4814
imp 4815 83
* 1 4812
+ 4817 17
= 2354 4818
imp 4819 83
all 4820
imp 4821 83
imp 4822 83
imp 4816 4823
imp 4824 83
= 1038 1051
imp 4826 83
all 4827
imp 4828 83
= 218 1051
imp 4830 83
all 4831
imp 4832 83
= 112 2242
imp 4834 83
all 4835
imp 4836 83
* 434 3659
s 4838
= 168 4839
imp 4840 83
all 4841
imp 4842 83
* 1 4839
+ 4844 17
= 3725 4845
imp 4846 83
all 4847
imp 4848 83
imp 4849 83
imp 4843 4850
imp 4851 83
imp 4852 1214
imp 4853 83
imp 4854 83
all 4855
imp 4856 83
imp 4857 83
all 4858
imp 4859 83
imp 4860 1241
imp 4861 83
imp 4862 83
imp 1003 4863
imp 4864 83
imp 4865 83
all 4866
imp 4867 83
imp 4868 83
all 4869
imp 4870 83
imp 988 4871
all 4872
imp 4873 83
imp 984 4874
imp 4875 83
imp 4876 83
imp 969 4877
imp 4878 83
imp 4879 83
all 4880
imp 4881 83
imp 4882 83
all 4883
imp 4884 83
* 434 3493
s 4886
= 168 4887
imp 4888 83
all 4889
imp 4890 83
* 1 4887
+ 4892 17
= 3583 4893
imp 4894 83
all 4895
imp 4896 83
imp 4897 83
imp 4891 4898
imp 4899 83
imp 4900 1214
imp 4901 83
imp 4902 83
all 4903
imp 4904 83
imp 4905 83
all 4906
imp 4907 83
imp 4908 1241
imp 4909 83
imp 4910 83
imp 1003 4911
imp 4912 83
imp 4913 83
all 4914
imp 4915 83
imp 4916 83
all 4917
imp 4918 83
imp 988 4919
all 4920
imp 4921 83
imp 1278 4922
imp 4923 83
imp 4924 83
imp 969 4925
imp 4926 83
imp 4927 83
all 4928
imp 4929 83
imp 4930 83
all 4931
imp 4932 83
* 17 1004
+ 1 4934
= 5 4935
imp 4933 4936
imp 4885 4937
imp 4837 4938
all 4939
all 4940
all 4941
= 112 2206
imp 4943 83
all 4944
imp 4945 83
* 434 3725
s 4947
= 168 4948
imp 4949 83
all 4950
imp 4951 83
* 1 4948
+ 4953 17
= 3792 4954
imp 4955 83
all 4956
imp 4957 83
imp 4958 83
imp 4952 4959
imp 4960 83
imp 4961 1214
imp 4962 83
imp 4963 83
all 4964
imp 4965 83
imp 4966 83
all 4967
imp 4968 83
imp 4969 1241
imp 4970 83
imp 4971 83
imp 1003 4972
imp 4973 83
imp 4974 83
all 4975
imp 4976 83
imp 4977 83
all 4978
imp 4979 83
imp 988 4980
all 4981
imp 4982 83
imp 984 4983
imp 4984 83
imp 4985 83
imp 969 4986
imp 4987 83
imp 4988 83
all 4989
imp 4990 83
imp 4991 83
all 4992
imp 4993 83
* 434 3583
s 4995
= 168 4996
imp 4997 83
all 4998
imp 4999 83
* 1 4996
+ 5001 17
= 3659 5002
imp 5003 83
all 5004
imp 5005 83
imp 5006 83
imp 5000 5007
imp 5008 83
imp 5009 1214
imp 5010 83
imp 5011 83
all 5012
imp 5013 83
imp 5014 83
all 5015
imp 5016 83
imp 5017 1241
imp 5018 83
imp 5019 83
imp 1003 5020
imp 5021 83
imp 5022 83
all 5023
imp 5024 83
imp 5025 83
all 5026
imp 5027 83
imp 988 5028
all 5029
imp 5030 83
imp 1278 5031
imp 5032 83
imp 5033 83
imp 969 5034
imp 5035 83
imp 5036 83
all 5037
imp 5038 83
imp 5039 83
all 5040
imp 5041 83
* 17 1011
+ 1 5043
= 5 5044
imp 5042 5045
imp 4994 5046
imp 4946 5047
all 5048
all 5049
all 5050
= 218 1004
imp 5052 83
all 5053
imp 5054 83
= 1038 1004
imp 5056 83
all 5057
imp 5058 83
* 51 2354
s 5060
= 454 5061
imp 5062 83
all 5063
imp 5064 83
* 1 5061
+ 5066 111
= 2367 5067
imp 5068 83
all 5069
imp 5070 83
imp 5071 83
imp 5065 5072
imp 5073 83
= 168 2331
imp 5075 83
all 5076
imp 5077 83
+ 2337 17
= 2336 5079
imp 5080 83
all 5081
imp 5082 83
imp 5083 83
imp 5078 5084
imp 5085 83
+ 1117 1
* 224 2354
s 5088
= 5087 5089
imp 5090 83
all 5091
imp 5092 83
* 1 5089
+ 5094 1116
= 2367 5095
imp 5096 83
all 5097
imp 5098 83
imp 5099 83
imp 5093 5100
imp 5101 83
* 224 2329
s 5103
= 7 5104
imp 5105 83
all 5106
imp 5107 83
* 1 5104
+ 5109 5
= 2336 5110
imp 5111 83
all 5112
imp 5113 83
imp 5114 83
imp 5108 5115
imp 5116 83
+ 236 1279
= 4400 5118
imp 5117 5119
imp 5102 5120
imp 5086 5121
imp 5074 5122
imp 5059 5123
imp 5055 5124
imp 5051 5125
= 112 2379
imp 5127 83
all 5128
imp 5129 83
* 434 3792
s 5131
= 168 5132
imp 5133 83
all 5134
imp 5135 83
* 1 5132
+ 5137 17
= 3847 5138
imp 5139 83
all 5140
imp 5141 83
imp 5142 83
imp 5136 5143
imp 5144 83
imp 5145 1214
imp 5146 83
imp 5147 83
all 5148
imp 5149 83
imp 5150 83
all 5151
imp 5152 83
imp 5153 1241
imp 5154 83
imp 5155 83
imp 1003 5156
imp 5157 83
imp 5158 83
all 5159
imp 5160 83
imp 5161 83
all 5162
imp 5163 83
imp 988 5164
all 5165
imp 5166 83
imp 984 5167
imp 5168 83
imp 5169 83
imp 969 5170
imp 5171 83
imp 5172 83
all 5173
imp 5174 83
imp 5175 83
all 5176
imp 5177 83
imp 1278 4874
imp 5179 83
imp 5180 83
imp 969 5181
imp 5182 83
imp 5183 83
all 5184
imp 5185 83
imp 5186 83
all 5187
imp 5188 83
* 17 2242
+ 1 5190
= 5 5191
imp 5189 5192
imp 5178 5193
imp 5130 5194
all 5195
all 5196
all 5197
= 218 1011
imp 5199 83
all 5200
imp 5201 83
= 1038 1011
imp 5203 83
all 5204
imp 5205 83
* 51 2367
s 5207
= 432 5208
imp 5209 83
all 5210
imp 5211 83
* 1 5208
+ 5213 126
= 3258 5214
imp 5215 83
all 5216
imp 5217 83
imp 5218 83
imp 5212 5219
imp 5220 83
= 454 4812
imp 5222 83
all 5223
imp 5224 83
+ 4817 111
= 2354 5226
imp 5227 83
all 5228
imp 5229 83
imp 5230 83
imp 5225 5231
imp 5232 83
* 224 2367
s 5234
= 168 5235
imp 5236 83
all 5237
imp 5238 83
* 1 5235
+ 5240 17
= 3258 5241
imp 5242 83
all 5243
imp 5244 83
imp 5245 83
imp 5239 5246
imp 5247 83
= 7 2443
imp 5249 83
all 5250
imp 5251 83
+ 2448 5
= 2354 5253
imp 5254 83
all 5255
imp 5256 83
imp 5257 83
imp 5252 5258
imp 5259 83
+ 236 1051
= 848 5261
imp 5260 5262
imp 5248 5263
imp 5233 5264
imp 5221 5265
imp 5206 5266
imp 5202 5267
imp 5198 5268
all 5269
= 112 2329
imp 5271 83
all 5272
imp 5273 83
* 434 3847
s 5275
= 168 5276
imp 5277 83
all 5278
imp 5279 83
* 1 5276
+ 5281 17
= 3878 5282
imp 5283 83
all 5284
imp 5285 83
imp 5286 83
imp 5280 5287
imp 5288 83
imp 5289 1214
imp 5290 83
imp 5291 83
all 5292
imp 5293 83
imp 5294 83
all 5295
imp 5296 83
imp 5297 1241
imp 5298 83
imp 5299 83
imp 1003 5300
imp 5301 83
imp 5302 83
all 5303
imp 5304 83
imp 5305 83
all 5306
imp 5307 83
imp 988 5308
all 5309
imp 5310 83
imp 984 5311
imp 5312 83
imp 5313 83
imp 969 5314
imp 5315 83
imp 5316 83
all 5317
imp 5318 83
imp 5319 83
all 5320
imp 5321 83
imp 1278 4983
imp 5323 83
imp 5324 83
imp 969 5325
imp 5326 83
imp 5327 83
all 5328
imp 5329 83
imp 5330 83
all 5331
imp 5332 83
* 17 2206
+ 1 5334
= 5 5335
imp 5333 5336
imp 5322 5337
imp 5274 5338
all 5339
all 5340
all 5341
= 218 2242
imp 5343 83
all 5344
imp 5345 83
= 1038 2242
imp 5347 83
all 5348
imp 5349 83
* 51 3258
s 5351
= 1079 5352
imp 5353 83
all 5354
imp 5355 83
* 1 5352
+ 5357 433
= 3235 5358
imp 5359 83
all 5360
imp 5361 83
imp 5362 83
imp 5356 5363
imp 5364 83
* 224 3258
s 5366
= 168 5367
imp 5368 83
all 5369
imp 5370 83
* 1 5367
+ 5372 17
= 3235 5373
imp 5374 83
all 5375
imp 5376 83
imp 5377 83
imp 5371 5378
imp 5379 83
= 7 5089
imp 5381 83
all 5382
imp 5383 83
+ 5094 5
= 2367 5385
imp 5386 83
all 5387
imp 5388 83
imp 5389 83
imp 5384 5390
imp 5391 83
+ 236 1004
= 848 5393
imp 5392 5394
imp 5380 5395
imp 5074 5396
imp 5365 5397
imp 5350 5398
imp 5346 5399
imp 5342 5400
all 5401
all 5402
= 112 2336
imp 5404 83
all 5405
imp 5406 83
* 434 3878
s 5408
= 168 5409
imp 5410 83
all 5411
imp 5412 83
v n40
* 1 5409
+ 5415 17
= 5414 5416
imp 5417 83
all 5418
imp 5419 83
imp 5420 83
imp 5413 5421
imp 5422 83
imp 5423 1214
imp 5424 83
imp 5425 83
all 5426
imp 5427 83
imp 5428 83
all 5429
imp 5430 83
imp 5431 1241
imp 5432 83
imp 5433 83
imp 1003 5434
imp 5435 83
imp 5436 83
all 5437
imp 5438 83
imp 5439 83
all 5440
imp 5441 83
imp 988 5442
all 5443
imp 5444 83
imp 984 5445
imp 5446 83
imp 5447 83
imp 969 5448
imp 5449 83
imp 5450 83
all 5451
imp 5452 83
imp 5453 83
all 5454
imp 5455 83
imp 1278 5167
imp 5457 83
imp 5458 83
imp 969 5459
imp 5460 83
imp 5461 83
all 5462
imp 5463 83
imp 5464 83
all 5465
imp 5466 83
* 17 2379
+ 1 5468
= 5 5469
imp 5467 5470
imp 5456 5471
imp 5407 5472
all 5473
all 5474
all 5475
= 218 2206
imp 5477 83
all 5478
imp 5479 83
= 1038 2206
imp 5481 83
all 5482
imp 5483 83
* 51 3235
s 5485
= 432 5486
imp 5487 83
all 5488
imp 5489 83
* 1 5486
+ 5491 126
= 3242 5492
imp 5493 83
all 5494
imp 5495 83
imp 5496 83
imp 5490 5497
imp 5498 83
= 454 5208
imp 5500 83
all 5501
imp 5502 83
+ 5213 111
= 3258 5504
imp 5505 83
all 5506
imp 5507 83
imp 5508 83
imp 5503 5509
imp 5510 83
* 224 3235
s 5512
= 168 5513
imp 5514 83
all 5515
imp 5516 83
* 1 5513
+ 5518 17
= 3242 5519
imp 5520 83
all 5521
imp 5522 83
imp 5523 83
imp 5517 5524
imp 5525 83
= 7 5235
imp 5527 83
all 5528
imp 5529 83
+ 5240 5
= 3258 5531
imp 5532 83
all 5533
imp 5534 83
imp 5535 83
imp 5530 5536
imp 5537 83
+ 236 1011
= 848 5539
imp 5538 5540
imp 5526 5541
imp 5511 5542
imp 5499 5543
imp 5484 5544
imp 5480 5545
imp 5476 5546
all 5547
all 5548
all 5549
= 112 2354
imp 5551 83
all 5552
imp 5553 83
* 434 5414
s 5555
= 168 5556
imp 5557 83
all 5558
imp 5559 83
v n41
* 1 5556
+ 5562 17
= 5561 5563
imp 5564 83
all 5565
imp 5566 83
imp 5567 83
imp 5560 5568
imp 5569 83
imp 5570 1214
imp 5571 83
imp 5572 83
all 5573
imp 5574 83
imp 5575 83
all 5576
imp 5577 83
imp 5578 1241
imp 5579 83
imp 5580 83
imp 1003 5581
imp 5582 83
imp 5583 83
all 5584
imp 5585 83
imp 5586 83
all 5587
imp 5588 83
imp 988 5589
all 5590
imp 5591 83
imp 984 5592
imp 5593 83
imp 5594 83
imp 969 5595
imp 5596 83
imp 5597 83
all 5598
imp 5599 83
imp 5600 83
all 5601
imp 5602 83
imp 1278 5311
imp 5604 83
imp 5605 83
imp 969 5606
imp 5607 83
imp 5608 83
all 5609
imp 5610 83
imp 5611 83
all 5612
imp 5613 83
imp 5614 1331
imp 5603 5615
imp 5554 5616
all 5617
all 5618
all 5619
= 218 2379
imp 5621 83
all 5622
imp 5623 83
= 1038 2379
imp 5625 83
all 5626
imp 5627 83
* 51 3242
s 5629
= 432 5630
imp 5631 83
all 5632
imp 5633 83
* 1 5630
+ 5635 126
= 3298 5636
imp 5637 83
all 5638
imp 5639 83
imp 5640 83
imp 5634 5641
imp 5642 83
= 454 5352
imp 5644 83
all 5645
imp 5646 83
+ 5357 111
= 3235 5648
imp 5649 83
all 5650
imp 5651 83
imp 5652 83
imp 5647 5653
imp 5654 83
* 224 3242
s 5656
= 168 5657
imp 5658 83
all 5659
imp 5660 83
* 1 5657
+ 5662 17
= 3298 5663
imp 5664 83
all 5665
imp 5666 83
imp 5667 83
imp 5661 5668
imp 5669 83
= 7 5367
imp 5671 83
all 5672
imp 5673 83
+ 5372 5
= 3235 5675
imp 5676 83
all 5677
imp 5678 83
imp 5679 83
imp 5674 5680
imp 5681 83
imp 5682 1407
imp 5670 5683
imp 5655 5684
imp 5643 5685
imp 5628 5686
imp 5624 5687
imp 5620 5688
all 5689
all 5690
all 5691
all 5692
* 434 5561
s 5694
= 168 5695
imp 5696 83
all 5697
imp 5698 83
v n42
* 1 5695
+ 5701 17
= 5700 5702
imp 5703 83
all 5704
imp 5705 83
imp 5706 83
imp 5699 5707
imp 5708 83
imp 5709 1214
imp 5710 83
imp 5711 83
all 5712
imp 5713 83
imp 5714 83
all 5715
imp 5716 83
imp 5717 1241
imp 5718 83
imp 5719 83
imp 1003 5720
imp 5721 83
imp 5722 83
all 5723
imp 5724 83
imp 5725 83
all 5726
imp 5727 83
imp 988 5728
all 5729
imp 5730 83
imp 984 5731
imp 5732 83
imp 5733 83
imp 969 5734
imp 5735 83
imp 5736 83
all 5737
imp 5738 83
imp 5739 83
all 5740
imp 5741 83
imp 1278 5445
imp 5743 83
imp 5744 83
imp 969 5745
imp 5746 83
imp 5747 83
all 5748
imp 5749 83
imp 5750 83
all 5751
imp 5752 83
imp 5753 1331
imp 5742 5754
imp 954 5755
all 5756
all 5757
all 5758
* 51 3298
s 5760
= 432 5761
imp 5762 83
all 5763
imp 5764 83
* 1 5761
+ 5766 126
= 3390 5767
imp 5768 83
all 5769
imp 5770 83
imp 5771 83
imp 5765 5772
imp 5773 83
= 454 5486
imp 5775 83
all 5776
imp 5777 83
+ 5491 111
= 3242 5779
imp 5780 83
all 5781
imp 5782 83
imp 5783 83
imp 5778 5784
imp 5785 83
* 224 3298
s 5787
= 168 5788
imp 5789 83
all 5790
imp 5791 83
* 1 5788
+ 5793 17
= 3390 5794
imp 5795 83
all 5796
imp 5797 83
imp 5798 83
imp 5792 5799
imp 5800 83
= 7 5513
imp 5802 83
all 5803
imp 5804 83
+ 5518 5
= 3242 5806
imp 5807 83
all 5808
imp 5809 83
imp 5810 83
imp 5805 5811
imp 5812 83
imp 5813 1407
imp 5801 5814
imp 5786 5815
imp 5774 5816
imp 1345 5817
imp 1341 5818
imp 5759 5819
all 5820
all 5821
all 5822
all 5823
all 5824
* 434 5700
s 5826
= 168 5827
imp 5828 83
all 5829
imp 5830 83
v n43
* 1 5827
+ 5833 17
= 5832 5834
imp 5835 83
all 5836
imp 5837 83
imp 5838 83
imp 5831 5839
imp 5840 83
imp 5841 1214
imp 5842 83
imp 5843 83
all 5844
imp 5845 83
imp 5846 83
all 5847
imp 5848 83
imp 5849 1241
imp 5850 83
imp 5851 83
imp 1003 5852
imp 5853 83
imp 5854 83
all 5855
imp 5856 83
imp 5857 83
all 5858
imp 5859 83
imp 988 5860
all 5861
imp 5862 83
imp 984 5863
imp 5864 83
imp 5865 83
imp 969 5866
imp 5867 83
imp 5868 83
all 5869
imp 5870 83
imp 5871 83
all 5872
imp 5873 83
= 5561 1287
imp 5875 83
all 5876
imp 5877 83
imp 5878 83
imp 1285 5879
imp 5880 83
imp 5881 1214
imp 5882 83
imp 5883 83
all 5884
imp 5885 83
imp 5886 83
all 5887
imp 5888 83
imp 5889 1241
imp 5890 83
imp 5891 83
imp 1003 5892
imp 5893 83
imp 5894 83
all 5895
imp 5896 83
imp 5897 83
all 5898
imp 5899 83
imp 988 5900
all 5901
imp 5902 83
imp 1278 5903
imp 5904 83
imp 5905 83
imp 969 5906
imp 5907 83
imp 5908 83
all 5909
imp 5910 83
imp 5911 83
all 5912
imp 5913 83
imp 5914 1331
imp 5874 5915
imp 954 5916
all 5917
all 5918
all 5919
* 51 3390
s 5921
= 432 5922
imp 5923 83
all 5924
imp 5925 83
* 1 5922
+ 5927 126
= 3493 5928
imp 5929 83
all 5930
imp 5931 83
imp 5932 83
imp 5926 5933
imp 5934 83
= 3298 1368
imp 5936 83
all 5937
imp 5938 83
imp 5939 83
imp 1366 5940
imp 5941 83
* 224 3390
s 5943
= 168 5944
imp 5945 83
all 5946
imp 5947 83
* 1 5944
+ 5949 17
= 3493 5950
imp 5951 83
all 5952
imp 5953 83
imp 5954 83
imp 5948 5955
imp 5956 83
= 3298 1398
imp 5958 83
all 5959
imp 5960 83
imp 5961 83
imp 1396 5962
imp 5963 83
imp 5964 1407
imp 5957 5965
imp 5942 5966
imp 5935 5967
imp 1345 5968
imp 1341 5969
imp 5920 5970
all 5971
all 5972
all 5973
all 5974
all 5975
all 5976
* 434 5832
s 5978
= 168 5979
imp 5980 83
all 5981
imp 5982 83
v n44
* 1 5979
+ 5985 17
= 5984 5986
imp 5987 83
all 5988
imp 5989 83
imp 5990 83
imp 5983 5991
imp 5992 83
imp 5993 1214
imp 5994 83
imp 5995 83
all 5996
imp 5997 83
imp 5998 83
all 5999
imp 6000 83
imp 6001 1241
imp 6002 83
imp 6003 83
imp 1003 6004
imp 6005 83
imp 6006 83
all 6007
imp 6008 83
imp 6009 83
all 6010
imp 6011 83
imp 988 6012
all 6013
imp 6014 83
imp 984 6015
imp 6016 83
imp 6017 83
imp 969 6018
imp 6019 83
imp 6020 83
all 6021
imp 6022 83
imp 6023 83
all 6024
imp 6025 83
imp 6026 1332
imp 954 6027
all 6028
all 6029
all 6030
* 51 3493
s 6032
= 432 6033
imp 6034 83
all 6035
imp 6036 83
* 1 6033
+ 6038 126
= 3583 6039
imp 6040 83
all 6041
imp 6042 83
imp 6043 83
imp 6037 6044
imp 6045 83
* 224 3493
s 6047
= 168 6048
imp 6049 83
all 6050
imp 6051 83
* 1 6048
+ 6053 17
= 3583 6054
imp 6055 83
all 6056
imp 6057 83
imp 6058 83
imp 6052 6059
imp 6060 83
imp 6061 1408
imp 1375 6062
imp 6046 6063
imp 1345 6064
imp 1341 6065
imp 6031 6066
all 6067
all 6068
all 6069
all 6070
all 6071
all 6072
all 6073
v n45
= 6075 1013
imp 6076 83
all 6077
imp 6078 83
imp 6079 83
imp 1010 6080
imp 6081 83
imp 6082 1214
imp 6083 83
imp 6084 83
all 6085
imp 6086 83
imp 6087 83
all 6088
imp 6089 83
imp 6090 1241
imp 6091 83
imp 6092 83
imp 1003 6093
imp 6094 83
imp 6095 83
all 6096
imp 6097 83
imp 6098 83
all 6099
imp 6100 83
imp 988 6101
all 6102
imp 6103 83
imp 984 6104
imp 6105 83
imp 6106 83
imp 969 6107
imp 6108 83
imp 6109 83
all 6110
imp 6111 83
imp 6112 83
all 6113
imp 6114 83
imp 6115 1332
imp 954 6116
all 6117
all 6118
all 6119
= 3659 1353
imp 6121 83
all 6122
imp 6123 83
imp 6124 83
imp 1351 6125
imp 6126 83
= 3659 1383
imp 6128 83
all 6129
imp 6130 83
imp 6131 83
imp 1381 6132
imp 6133 83
imp 6134 1408
imp 1375 6135
imp 6127 6136
imp 1345 6137
imp 1341 6138
imp 6120 6139
all 6140
all 6141
all 6142
all 6143
all 6144
all 6145
all 6146
all 6147
mp 1424 1916 1916
spec 1423 2336 6149
spec 6148 2329 6150
spec 6074 2379 6151
spec 5977 2206 6152
spec 5825 1279 6153
spec 5693 1080 6154
spec 5550 5 6155
spec 5403 1 6156
spec 5270 950 6157
spec 5126 1328 6158
mp 4942 6159 1916
mp 4833 6160 1916
mp 4829 6161 1916
mp 4825 6162 1916
mp 2402 6163 1916
mp 2456 6164 1916
mp 2471 6165 1916
mp 2473 4810 6166
intro 6167
+ 1479 1
* 6 2329
s 6170
= 6169 6171
imp 6172 83
all 6173
imp 6174 83
* 1 6171
+ 6176 950
= 2336 6177
imp 6178 83
all 6179
imp 6180 83
imp 6181 83
imp 6175 6182
imp 6183 83
subst 6184 1594 51 1916 1916
mp 2471 6168 6185
intro 6186
* 6 2354
s 6188
= 5087 6189
imp 6190 83
all 6191
imp 6192 83
* 1 6189
+ 6194 1116
= 2367 6195
imp 6196 83
all 6197
imp 6198 83
imp 6199 83
imp 6193 6200
imp 6201 83
subst 6202 1594 51 1916 1916
mp 2456 6187 6203
mp 2441 1916 6204
intro 6205
gen 6206
mp 2404 2436 6207
intro 6208
dne 6209
mp 2387 1916 6210
intro 6211
gen 6212
mp 2347 2382 6213
intro 6214
dne 6215
intro 6216
subst 2490 1437 51 1916 2492
= 0 254
imp 6219 83
all 6220
imp 6221 83
+ 0 51
= 6223 254
imp 6224 83
all 6225
imp 6226 83
imp 6222 83
imp 6227 6228
imp 6228 6227
imp 6230 83
imp 6229 6231
spec 913 0 1916
mp 6229 1916 1916
intro 6234
intro 6235
mp 6232 6233 6236
intro 6237
dne 6238
= 1 6223
spec 3 51 1916
refl 6223
law 6242
subst 6240 6223 51 6241 6243
subst 258 51 6223 6244 1916
mp 6227 6239 6245
+ 0 0
= 0 6247
spec 6220 0 1916
= 1 6247
add0 0
law 6251
refl 6247
law 6253
subst 6250 6247 0 6252 6254
mp 6248 6249 6255
intro 6256
mp 6222 6246 6257
intro 6258
subst 834 51 1437 6218 6259
mp 2328 6217 6260
intro 6261
mp 2302 1916 1916
intro 6263
intro 6264
mp 2304 1916 6265
intro 6266
dne 6267
mp 2302 6262 6268
intro 6269
mp 2301 1916 1916
intro 6271
intro 6272
mp 2304 1916 6273
intro 6274
dne 6275
mp 2301 6270 6276
intro 6277
mp 2305 1916 1916
intro 6279
intro 6280
mp 2307 1916 6281
intro 6282
dne 6283
mp 2305 6278 6284
intro 6285
mp 2192 1916 1916
intro 6287
intro 6288
mp 2307 1916 6289
intro 6290
dne 6291
mp 2192 6286 6292
intro 6293
mp 2308 6294 1916
mp 2323 1916 6295
intro 6296
gen 6297
mp 2310 1916 6298
intro 6299
dne 6300
mp 2318 1916 6301
intro 6302
gen 6303
mp 2313 1916 6304
intro 6305
dne 6306
intro 6307
mp 2156 1916 1916
intro 6309
intro 6310
mp 2158 1916 6311
intro 6312
dne 6313
mp 2156 6308 6314
intro 6315
mp 2155 1916 1916
intro 6317
intro 6318
mp 2158 1916 6319
intro 6320
dne 6321
mp 2155 6316 6322
intro 6323
mp 2159 1916 1916
intro 6325
intro 6326
mp 2161 1916 6327
intro 6328
dne 6329
mp 2159 6324 6330
intro 6331
mp 2047 1916 1916
intro 6333
intro 6334
mp 2161 1916 6335
intro 6336
dne 6337
mp 2047 6332 6338
intro 6339
mp 2162 6340 1916
mp 2177 1916 6341
intro 6342
gen 6343
mp 2164 1916 6344
intro 6345
dne 6346
mp 2172 1916 6347
intro 6348
gen 6349
mp 2167 1916 6350
intro 6351
dne 6352
intro 6353
mp 2012 1916 1916
intro 6355
intro 6356
mp 2014 1916 6357
intro 6358
dne 6359
mp 2012 6354 6360
intro 6361
mp 2011 1916 1916
intro 6363
intro 6364
mp 2014 1916 6365
intro 6366
dne 6367
mp 2011 6362 6368
intro 6369
mp 2015 1916 1916
intro 6371
intro 6372
mp 2017 1916 6373
intro 6374
dne 6375
mp 2015 6370 6376
intro 6377
mp 1940 1916 1916
intro 6379
intro 6380
mp 2017 1916 6381
intro 6382
dne 6383
mp 1940 6378 6384
intro 6385
mp 2018 6386 1916
mp 2032 1916 6387
intro 6388
gen 6389
mp 2020 1916 6390
intro 6391
dne 6392
mp 2027 1916 6393
intro 6394
gen 6395
mp 2023 1916 6396
intro 6397
dne 6398
intro 6399
mp 1904 1916 1916
intro 6401
intro 6402
mp 1906 1916 6403
intro 6404
dne 6405
mp 1904 6400 6406
intro 6407
mp 1903 1916 1916
intro 6409
intro 6410
mp 1906 1916 6411
intro 6412
dne 6413
mp 1903 6408 6414
intro 6415
mp 1907 1916 1916
intro 6417
intro 6418
mp 1909 1916 6419
intro 6420
dne 6421
mp 1907 6416 6422
intro 6423
mp 1795 1916 1916
intro 6425
intro 6426
mp 1909 1916 6427
intro 6428
dne 6429
mp 1795 6424 6430
intro 6431
mp 1910 6432 1916
mp 1925 1916 6433
intro 6434
gen 6435
mp 1912 1916 6436
intro 6437
dne 6438
mp 1920 1916 6439
intro 6440
gen 6441
mp 1915 1916 6442
intro 6443
dne 6444
intro 6445
intro 6446
intro 6447
intro 6448
intro 6449
intro 6450
intro 6451
intro 6452
intro 6453
intro 6454
intro 6455
gen 6456
gen 6457
gen 6458
gen 6459
gen 6460
gen 6461
gen 6462
gen 6463
gen 6464
gen 6465
gen 6466
gen 6467
gen 6468
gen 6469
gen 6470
gen 6471
intro 6472
intro 6473
intro 6474
intro 6475
intro 6476
intro 1916
mp 1779 6477 6478
intro 6479
mp 1680 6480 6478
intro 6481
mp 1568 6482 6478
intro 6483
mp 1425 6484 6478
intro 6485
imp 929 83
all 6487
= 7 990
imp 6489 83
all 6490
imp 6491 83
* 990 1
+ 6493 5
= 6494 17
imp 6495 83
all 6496
imp 6497 83
imp 6498 83
imp 6492 6499
imp 6500 83
imp 6501 83
all 6502
imp 6503 83
* 192 5
spec 361 6505 1916
spec 6504 17 6506
+ 995 5
= 433 6508
imp 6509 83
all 6510
imp 6511 83
imp 6512 83
imp 6492 6513
imp 6514 83
imp 6515 83
all 6516
imp 6517 83
spec 6516 1 1916
= 6494 433
imp 6520 83
all 6521
imp 6522 83
imp 6523 83
imp 6492 6524
imp 6525 83
imp 6526 6515
* 167 433
s 6528
= 7 6529
imp 6530 83
all 6531
imp 6532 83
* 6529 1
+ 6534 5
= 6535 728
imp 6536 83
all 6537
imp 6538 83
imp 6539 83
imp 6533 6540
imp 6541 83
* 1 6529
+ 6543 5
= 728 6544
imp 6545 83
all 6546
imp 6547 83
imp 6548 83
imp 6533 6549
imp 6550 83
imp 6542 6551
all 6552
= 922 1328
imp 6554 83
all 6555
imp 6556 83
imp 6557 83
imp 920 6558
imp 6559 83
= 1328 931
imp 6561 83
all 6562
imp 6563 83
imp 6564 83
imp 920 6565
imp 6566 83
imp 6560 6567
all 6568
all 6569
spec 942 111 1916
spec 6570 17 6571
spec 6553 5 6572
spec 6527 1 6573
mp 929 6574 1916
mp 938 6519 6575
intro 6576
mp 6518 1916 6577
intro 6578
gen 6579
mp 6488 6507 6580
intro 6581
dne 6582
gen 6583
gen 6584
gen 6585
mp 949 6486 6586
intro 6587
mp 920 1916 1916
intro 6589
intro 6590
mp 928 1916 6591
intro 6592
dne 6593
mp 920 1916 6594
mp 926 1916 1916
intro 6596
intro 6597
mp 928 1916 6598
intro 6599
dne 6600
spec 998 1 1916
* 990 5
+ 6603 17
= 6604 42
= 6493 995
spec 66 916 1916
spec 6606 1 6607
refl 922
law 6609
subst 6605 921 930 6608 6610
= 1 6604
subst 6612 922 126 1916 6610
subst 3089 922 931 6611 6613
mp 932 6602 6614
intro 6615
mp 1000 1916 6616
intro 6617
gen 6618
mp 925 6601 6619
intro 6620
dne 6621
mp 935 6595 6622
intro 6623
intro 6624
gen 6625
gen 6626
gen 6627
gen 6628
mp 943 6588 6629
intro 6630
imp 258 846
imp 846 258
imp 6633 83
imp 6632 6634
imp 6635 83
imp 908 6636
imp 6636 908
imp 6638 83
imp 6637 6639
spec 902 1 1916
spec 901 51 6641
mp 6637 1916 1916
intro 6643
intro 6644
mp 6640 6642 6645
intro 6646
dne 6647
mp 908 6648 1916
mp 6632 1916 1916
intro 6650
intro 6651
mp 6635 6649 6652
intro 6653
dne 6654
mp 258 6655 1916
mp 846 1916 6656
intro 6657
intro 6658
mp 909 1916 6659
mp 6638 1916 1916
intro 6661
intro 6662
mp 6640 6642 6663
intro 6664
dne 6665
mp 258 1916 1916
intro 6667
dne 6668
intro 6669
mp 6632 1916 6670
mp 846 1916 1916
intro 6672
dne 6673
intro 6674
mp 6633 6671 6675
intro 6676
mp 6636 6666 6677
intro 6678
mp 910 6660 6679
intro 6680
gen 6681
mp 914 6631 6682
intro 6683
+ 126 848
= 6685 850
imp 6686 83
all 6687
imp 6688 83
imp 6689 83
all 6690
imp 6691 83
imp 1663 258
imp 258 1663
imp 6694 83
imp 6693 6695
imp 6696 83
imp 6692 6697
imp 6697 6692
imp 6699 83
imp 6698 6700
imp 6701 83
spec 872 5 1916
spec 6702 1 6703
mp 867 1916 1916
intro 6705
intro 6706
mp 870 6704 6707
intro 6708
dne 6709
+ 596 848
+ 17 17
+ 6712 236
= 6711 6713
imp 6714 83
all 6715
imp 6716 83
imp 6717 83
all 6718
imp 6719 83
+ 132 848
+ 596 236
= 6721 6722
imp 6723 83
all 6724
imp 6725 83
imp 6726 83
all 6727
imp 6728 83
+ 111 236
= 6685 6730
imp 6731 83
all 6732
imp 6733 83
imp 6734 83
all 6735
imp 6736 83
imp 6729 6737
+ 1921 848
= 6739 6722
imp 6740 83
all 6741
imp 6742 83
imp 6743 83
all 6744
imp 6745 83
+ 433 848
= 6747 6730
imp 6748 83
all 6749
imp 6750 83
imp 6751 83
all 6752
imp 6753 83
imp 6746 6754
all 6755
all 6738
all 6757
spec 886 224 1916
spec 6758 5 6759
spec 6756 1 6760
spec 6738 1 6761
+ 0 848
= 6763 6713
imp 6764 83
all 6765
imp 6766 83
imp 6767 83
all 6768
imp 6769 83
+ 0 236
= 6711 6771
imp 6772 83
all 6773
imp 6774 83
imp 6775 83
all 6776
imp 6777 83
+ 1922 848
= 6779 6771
imp 6780 83
all 6781
imp 6782 83
imp 6783 83
all 6784
imp 6785 83
= 6763 850
imp 6787 83
all 6788
imp 6789 83
imp 6790 83
all 6791
imp 6792 83
= 6779 850
imp 6794 83
all 6795
imp 6796 83
imp 6797 83
all 6798
imp 6799 83
imp 6793 6800
imp 6786 6801
+ 2024 848
= 6803 6730
imp 6804 83
all 6805
imp 6806 83
imp 6807 83
all 6808
imp 6809 83
= 6803 850
imp 6811 83
all 6812
imp 6813 83
imp 6814 83
all 6815
imp 6816 83
imp 857 6817
imp 6810 6818
all 6819
imp 857 6692
imp 6737 6821
all 6822
all 6823
spec 663 224 1916
spec 6824 8 6825
spec 6820 0 6826
spec 6802 254 6827
= 236 18
imp 6829 83
all 6830
imp 6831 83
+ 17 848
= 6833 6771
imp 6834 83
all 6835
imp 6836 83
imp 6837 83
all 6838
imp 6839 83
imp 262 6840
spec 594 224 1916
spec 6841 8 6842
imp 896 6832
imp 6832 896
imp 6845 83
imp 6844 6846
spec 267 8 1916
mp 6844 1916 1916
intro 6849
intro 6850
mp 6847 6848 6851
intro 6852
dne 6853
mp 896 6854 1916
mp 6832 6843 6855
mp 6778 6828 6856
+ 6712 848
= 6858 6771
imp 6859 83
all 6860
imp 6861 83
imp 6862 83
all 6863
imp 6864 83
+ 111 111
+ 6866 848
= 6867 850
imp 6868 83
all 6869
imp 6870 83
imp 6871 83
all 6872
imp 6873 83
+ 6866 236
= 6833 6875
imp 6876 83
all 6877
imp 6878 83
imp 6879 83
all 6880
imp 6881 83
imp 6874 6882
= 6833 6730
imp 6884 83
all 6885
imp 6886 83
imp 6887 83
all 6888
imp 6889 83
imp 857 6890
all 6891
spec 336 224 1916
spec 6892 254 6893
spec 6883 0 6894
+ 5 5
= 236 6896
imp 6897 83
all 6898
imp 6899 83
spec 6841 254 6842
= 6896 254
imp 6902 83
all 6903
imp 6904 83
imp 6905 6900
imp 6900 6905
imp 6907 83
imp 6906 6908
spec 267 254 1916
mp 6906 1916 1916
intro 6911
intro 6912
mp 6909 6910 6913
intro 6914
dne 6915
= 254 254
spec 6903 1 1916
refl 254
law 6919
mp 6917 6918 6920
intro 6921
mp 6905 6916 6922
mp 6900 6901 6923
mp 6865 6895 6924
mp 6770 6857 6925
mp 6720 6762 6926
mp 857 6710 6927
intro 6928
mp 897 1916 6929
mp 6845 1916 1916
intro 6931
intro 6932
mp 6847 6848 6933
intro 6934
dne 6935
imp 6840 262
spec 312 224 1916
spec 6937 8 6938
= 6779 6875
imp 6940 83
all 6941
imp 6942 83
imp 6943 83
all 6944
imp 6945 83
imp 6874 6800
imp 6946 6947
spec 6820 254 6826
spec 6948 0 6949
imp 6737 6729
imp 6754 6746
all 6952
all 6951
all 6954
spec 891 224 1916
spec 6955 5 6956
spec 6953 1 6957
spec 6951 1 6958
mp 868 1916 1916
intro 6960
intro 6961
mp 870 6704 6962
intro 6963
dne 6964
mp 866 6965 1916
mp 857 6959 6966
mp 6720 6950 6967
mp 6865 6968 6924
mp 6778 6939 6969
mp 6832 6936 6970
intro 6971
mp 898 6930 6972
intro 6973
gen 6974
gen 6975
mp 903 6684 6976
intro 6977
+ 433 111
+ 6979 729
+ 1922 731
= 6980 6981
imp 6982 83
all 6983
imp 6984 83
imp 6985 83
all 6986
imp 6987 83
+ 728 126
* 1328 5
+ 6989 6990
* 1328 1
+ 2024 6992
= 6991 6993
imp 6994 83
all 6995
imp 6996 83
imp 6997 83
all 6998
imp 6999 83
* 728 17
+ 6979 7001
= 7002 6981
imp 7003 83
all 7004
imp 7005 83
spec 6998 5 1916
spec 7004 1 1916
= 7002 1
+ 574 17
+ 433 7001
+ 7011 111
= 7012 1
+ 575 17
+ 126 729
+ 7015 111
= 7016 1
* 1 433
+ 7018 564
+ 1922 729
= 1 7020
= 7020 1
+ 564 7018
+ 111 126
* 5 728
+ 7024 7025
= 7026 1
+ 7018 111
+ 17 7028
+ 7025 1
+ 111 7030
+ 7025 112
= 7031 7032
+ 126 8
+ 5 127
= 7034 7035
all 7036
spec 34 17 1916
spec 7037 7018 7038
spec 7033 111 7039
+ 111 7018
+ 17 7041
+ 126 7025
+ 111 7043
= 7044 112
+ 1 126
= 127 7046
spec 15 111 1916
spec 7047 7018 7048
refl 7042
law 7050
subst 7045 7041 7028 7049 7051
+ 7024 1
+ 111 127
= 7053 7054
+ 1917 1
= 7056 7034
all 7057
spec 23 17 1916
spec 7058 111 7059
spec 7055 7018 7060
subst 7027 7042 7029 7052 7061
subst 7027 7029 7019 7040 7062
+ 7024 729
= 7064 7053
* 1 728
= 731 7066
spec 66 433 1916
spec 7067 1 7068
refl 566
law 7070
subst 7065 565 7018 7069 7071
+ 1 729
= 7020 7073
spec 7047 17 7048
refl 875
law 7076
subst 7074 596 564 7075 7077
subst 7022 566 7023 7072 7078
subst 7022 7023 7019 7063 7079
subst 7021 875 7019 7080 7077
+ 7028 17
+ 7025 126
+ 7083 111
= 7084 1
+ 7018 596
+ 7025 1922
= 7087 7030
refl 7086
law 7089
subst 7088 596 564 7075 7090
+ 7083 1
+ 7025 127
= 7092 7093
+ 1329 5
+ 7095 1
+ 1329 8
= 7096 7097
all 7098
spec 23 7018 1916
spec 7099 111 7100
spec 7094 17 7101
subst 7085 7086 7019 7091 7102
+ 1 111
= 7016 7104
= 7015 1
= 7015 127
refl 575
law 7108
subst 7107 565 7018 7069 7109
subst 7106 7041 7028 7049 7110
refl 7014
law 7112
subst 7105 575 7028 7111 7113
subst 7017 7082 7019 7103 7114
subst 7017 7019 875 7081 7115
= 7012 7104
refl 7010
law 7118
subst 7117 574 575 1916 7119
subst 7013 7014 875 7116 7120
* 5 433
+ 7122 561
= 1 7012
+ 7122 126
+ 7125 17
* 17 728
+ 7127 433
+ 7128 111
= 7129 1
+ 7122 132
+ 7127 6979
+ 7127 1
= 7132 7133
+ 1 433
= 1029 7135
spec 15 126 1916
spec 7136 17 7137
refl 7131
law 7139
subst 7134 132 561 7138 7140
+ 7128 1
+ 7127 1029
= 7142 7143
* 111 1328
+ 7145 5
+ 7146 1
+ 7145 8
= 7147 7148
all 7149
spec 23 7122 1916
spec 7150 126 7151
spec 7144 17 7152
subst 7130 7131 7123 7141 7153
= 7011 1
+ 126 7122
spec 7136 7122 7137
= 7011 1029
spec 7067 5 7068
refl 574
law 7160
subst 7158 562 7122 7159 7161
subst 7155 7156 7125 7157 7162
subst 7117 574 7125 7163 7119
subst 7013 7126 7123 7154 7164
subst 7124 7010 7123 7165 7119
+ 561 7122
+ 111 433
+ 7168 7127
= 7169 1
+ 17 7125
+ 111 7133
+ 7127 112
= 7172 7173
spec 7037 7122 7038
spec 7174 126 7175
+ 17 7156
+ 433 7127
+ 111 7178
= 7179 112
refl 7177
law 7181
subst 7180 7156 7125 7157 7182
+ 7168 1
+ 111 1029
= 7184 7185
spec 7058 126 7059
spec 7186 7122 7187
subst 7170 7177 7171 7183 7188
subst 7170 7171 7123 7176 7189
+ 7168 7001
= 7191 7184
refl 563
law 7193
subst 7192 562 7122 7159 7194
+ 1 7001
= 7002 7196
refl 874
law 7198
subst 7197 132 561 7138 7199
subst 7009 563 7167 7195 7200
subst 7009 7167 7123 7190 7201
subst 7009 7123 7010 7166 7202
subst 7009 7010 875 7121 7203
mp 876 7008 7204
intro 7205
mp 7006 7007 7206
intro 7207
mp 7000 1916 7208
intro 7209
gen 7210
mp 578 1916 7211
intro 7212
dne 7213
mp 6988 1916 7214
intro 7215
gen 7216
mp 581 1916 7217
intro 7218
dne 7219
intro 7220
gen 7221
gen 7222
gen 7223
gen 7224
mp 892 6978 7225
intro 7226
+ 728 6990
+ 433 6992
= 7228 7229
imp 7230 83
all 7231
imp 7232 83
imp 7233 83
all 7234
imp 7235 83
= 7011 732
imp 7237 83
all 7238
imp 7239 83
spec 7234 5 1916
spec 7238 1 1916
+ 17 574
+ 17 575
= 7243 7244
+ 1 7011
+ 1 7015
= 7246 7247
= 7011 7015
imp 7248 7249
* 1328 111
+ 728 7251
+ 1 7252
= 7253 13
= 7252 5
imp 7254 7255
all 7256
spec 46 574 1916
spec 7257 575 7258
spec 7250 17 7259
+ 111 7011
= 7261 1
+ 111 7015
= 1 7263
= 7263 1
= 7263 112
refl 7244
law 7267
subst 7266 575 7028 7111 7268
subst 7265 7029 7019 7040 7269
subst 7264 7244 7019 7270 7268
subst 7022 7019 7244 7271 7080
subst 7009 875 7244 7272 1916
= 1 7002
subst 7274 874 7123 7202 7199
= 7261 112
refl 7243
law 7277
subst 7276 574 7125 7163 7278
subst 7262 7171 7123 7176 7279
subst 7262 7123 874 7275 7280
subst 7262 874 7244 7273 7281
mp 7245 7260 7282
mp 576 7242 7283
intro 7284
mp 7240 7241 7285
intro 7286
mp 7236 1916 7287
intro 7288
gen 7289
mp 878 1916 7290
intro 7291
dne 7292
mp 739 1916 7293
intro 7294
gen 7295
mp 881 1916 7296
intro 7297
dne 7298
intro 7299
gen 7300
gen 7301
gen 7302
gen 7303
mp 887 7227 7304
intro 7305
spec 267 1 1916
mp 264 1916 1916
intro 7308
intro 7309
mp 266 7307 7310
intro 7311
dne 7312
spec 6937 1 6938
= 849 6771
imp 7315 83
all 7316
imp 7317 83
imp 7318 83
all 7319
imp 7320 83
+ 126 236
= 849 7322
imp 7323 83
all 7324
imp 7325 83
imp 7326 83
all 7327
imp 7328 83
imp 6692 857
imp 7329 7330
spec 6824 1 6825
spec 6823 5 7332
spec 7331 0 7333
= 6833 7322
imp 7335 83
all 7336
imp 7337 83
imp 7338 83
all 7339
imp 7340 83
imp 6692 7341
spec 6892 5 6893
spec 7342 1 7343
mp 857 7344 1916
mp 6890 7334 7345
= 236 17
imp 7347 83
all 7348
imp 7349 83
spec 6841 5 6842
imp 861 7350
imp 7350 861
imp 7353 83
imp 7352 7354
spec 267 5 1916
mp 7352 1916 1916
intro 7357
intro 7358
mp 7355 7356 7359
intro 7360
dne 7361
mp 861 7362 1916
mp 7350 7351 7363
mp 7321 7346 7364
mp 6840 7314 7365
mp 262 7313 7366
intro 7367
mp 862 1916 7368
mp 7353 1916 1916
intro 7370
intro 7371
mp 7355 7356 7372
intro 7373
dne 7374
spec 6937 5 6938
= 6747 850
imp 7377 83
all 7378
imp 7379 83
imp 7380 83
all 7381
imp 7382 83
imp 857 7383
imp 6754 7384
all 7385
spec 6824 5 6825
spec 7386 1 7387
spec 6822 0 7388
spec 6892 1 6893
spec 6891 5 7390
mp 6890 7391 7345
mp 857 7389 7392
spec 6841 1 6842
mp 263 1916 1916
intro 7395
intro 7396
mp 266 7307 7397
intro 7398
dne 7399
mp 258 7400 1916
mp 262 7394 7401
mp 6840 7393 7402
mp 7321 7376 7403
mp 7350 7375 7404
intro 7405
mp 863 7369 7406
intro 7407
intro 7408
mp 867 1916 7409
imp 861 83
+ 51 848
= 7412 850
imp 7413 83
all 7414
imp 7415 83
imp 7416 83
all 7417
imp 7418 83
+ 51 236
= 849 7420
imp 7421 83
all 7422
imp 7423 83
imp 7424 83
all 7425
imp 7426 83
= 6685 7420
imp 7428 83
all 7429
imp 7430 83
imp 7431 83
all 7432
imp 7433 83
imp 7419 6692
imp 7434 7435
spec 7386 51 7387
spec 7436 1 7437
imp 225 514
= 237 111
imp 7440 83
all 7441
imp 7442 83
imp 7443 83
imp 235 7444
imp 7445 83
imp 231 7446
imp 7447 83
imp 7439 7448
imp 7449 83
imp 7450 83
all 7451
imp 818 83
all 7453
imp 7454 83
spec 548 5 1916
spec 7455 224 7456
imp 225 487
= 237 126
imp 7459 83
all 7460
imp 7461 83
imp 7462 83
imp 235 7463
imp 7464 83
imp 231 7465
imp 7466 83
imp 7458 7467
imp 7468 83
imp 7469 249
all 7470
imp 1664 7471
imp 7471 1664
imp 7473 83
imp 7472 7474
spec 841 17 1916
mp 7472 1916 1916
intro 7477
intro 7478
mp 7475 7476 7479
intro 7480
dne 7481
mp 1664 7482 1916
spec 7470 1 7483
mp 7450 7484 1916
spec 6891 17 7390
+ 433 236
= 6833 7487
imp 7488 83
all 7489
imp 7490 83
imp 7491 83
all 7492
imp 7493 83
imp 7469 7494
imp 382 3931
= 516 433
imp 7497 83
all 7498
imp 7499 83
imp 7500 83
imp 427 7501
imp 7502 83
imp 414 7503
imp 7504 83
imp 7496 7505
imp 7506 83
+ 728 275
= 298 7508
imp 7509 83
all 7510
imp 7511 83
imp 7512 83
all 7513
imp 7514 83
imp 7507 7515
all 7516
spec 538 17 1916
spec 7517 224 7518
spec 7495 1 7519
mp 7450 7520 1916
mp 7341 7486 7521
subst 7383 1 51 7485 7522
mp 7434 1916 7523
intro 7524
gen 7525
mp 7452 7457 7526
intro 7527
dne 7528
mp 7427 7438 7529
= 6833 7420
imp 7531 83
all 7532
imp 7533 83
imp 7534 83
all 7535
imp 7536 83
spec 6891 51 7390
imp 248 83
all 7539
spec 548 1 1916
spec 547 224 7541
imp 7450 249
all 7543
imp 7411 7544
imp 7544 7411
imp 7546 83
imp 7545 7547
spec 841 5 1916
mp 7545 1916 1916
intro 7550
intro 7551
mp 7548 7549 7552
intro 7553
dne 7554
imp 1663 861
imp 861 1663
imp 7557 83
imp 7556 7558
mp 7557 1916 1916
intro 7560
intro 7561
mp 7559 1916 7562
intro 7563
dne 7564
mp 861 7565 1916
mp 1663 1916 7566
intro 7567
mp 7411 7555 7568
spec 7543 1 7569
mp 248 7570 1916
imp 7450 7341
+ 433 275
= 298 7573
imp 7574 83
all 7575
imp 7576 83
imp 7577 83
all 7578
imp 7579 83
imp 818 7580
all 7581
spec 538 5 1916
spec 7582 224 7583
spec 7572 1 7584
mp 248 7585 1916
mp 6890 7391 7586
subst 6692 1 51 7571 7587
mp 7427 1916 7588
intro 7589
gen 7590
mp 7540 7542 7591
intro 7592
dne 7593
mp 7537 7538 7594
mp 7419 7530 7595
mp 857 1916 7596
intro 7597
= 6685 6771
imp 7599 83
all 7600
imp 7601 83
imp 7602 83
all 7603
imp 7604 83
imp 6793 6692
imp 7605 7606
spec 7386 0 7387
spec 7607 1 7608
mp 7321 7609 7364
spec 6891 0 7390
mp 862 1916 1916
intro 7612
intro 7613
mp 865 1916 7614
intro 7615
dne 7616
mp 861 7617 1916
mp 258 7400 7618
mp 262 7394 7619
mp 6840 7611 7620
mp 6793 7610 7621
mp 857 1916 7622
intro 7623
mp 7411 7598 7624
intro 7625
dne 7626
intro 7627
mp 868 7410 7628
intro 7629
gen 7630
gen 7631
mp 873 7306 7632
intro 7633
imp 225 249
= 237 51
imp 7636 83
all 7637
imp 7638 83
imp 7639 83
imp 235 7640
imp 7641 83
imp 231 7642
imp 7643 83
imp 7635 7644
imp 7645 83
imp 7646 249
all 7647
imp 847 7648
imp 7648 847
imp 7650 83
imp 7649 7651
spec 841 51 1916
mp 7650 1916 1916
intro 7654
intro 7655
mp 7652 7653 7656
intro 7657
dne 7658
= 1038 224
imp 7660 83
all 7661
imp 7662 83
= 7412 7420
imp 7664 83
all 7665
imp 7666 83
imp 7667 83
all 7668
imp 7669 83
+ 51 69
+ 51 70
= 7671 7672
imp 7673 83
all 7674
imp 7675 83
imp 7676 83
all 7677
imp 7678 83
= 1038 5
imp 7680 83
all 7681
imp 7682 83
imp 382 249
= 516 51
imp 7685 83
all 7686
imp 7687 83
imp 7688 83
imp 427 7689
imp 7690 83
imp 414 7691
imp 7692 83
imp 7684 7693
imp 7694 83
imp 7695 249
all 7696
imp 7683 7697
imp 7679 7698
= 7671 799
imp 7700 83
all 7701
imp 7702 83
imp 7703 83
all 7704
imp 7705 83
imp 7695 514
all 7707
imp 185 7708
imp 7706 7709
all 7710
spec 824 51 1916
spec 7711 51 7712
spec 7699 224 7713
= 6833 850
imp 7715 83
all 7716
imp 7717 83
imp 7718 83
all 7719
imp 7720 83
spec 673 224 1916
spec 7721 51 7722
mp 7670 7714 7723
+ 224 0
= 7725 224
spec 7661 0 1916
= 7725 1
= 1 224
refl 224
law 7730
subst 7729 224 4662 4712 7731
+ 4662 0
add0 4662
law 7734
+ 1 0
= 7725 7736
refl 7725
law 7738
subst 7737 224 4662 4712 7739
subst 7728 7733 4662 7735 7740
subst 7728 4662 224 7732 7741
mp 7726 7727 7742
intro 7743
mp 7663 7724 7744
mp 7648 7659 7745
mp 847 7634 7746
intro 7747
imp 7450 250
spec 252 5 1916
spec 7749 1 7750
mp 248 7751 1916
imp 190 7350
imp 7350 190
imp 7754 83
imp 7753 7755
= 236 111
imp 7757 83
all 7758
imp 7759 83
imp 190 7760
imp 7760 190
imp 7762 83
imp 7761 7763
imp 7764 83
imp 7450 7765
= 70 126
imp 7767 83
all 7768
imp 7769 83
imp 190 7770
imp 7770 190
imp 7772 83
imp 7771 7773
imp 7774 83
imp 818 7775
all 7776
spec 796 5 1916
spec 7777 224 7778
spec 7766 1 7779
mp 248 7780 1916
mp 7753 1916 1916
intro 7782
intro 7783
mp 7756 7781 7784
intro 7785
dne 7786
mp 190 7787 1916
mp 7350 7375 7788
mp 861 1916 7789
intro 7790
mp 191 7752 7791
intro 7792
gen 7793
intro 7794
mp 837 1916 7795
= 0 51
= 218 51
imp 7798 83
all 7799
imp 7800 83
= 0 1
imp 7802 83
imp 341 7803
spec 188 0 1916
spec 7804 51 7805
spec 222 0 1916
mp 7801 7806 7807
spec 7543 1 1916
mp 248 7809 1916
imp 7450 190
all 7811
imp 861 7812
imp 7812 861
imp 7814 83
imp 7813 7815
spec 832 5 1916
mp 7813 1916 1916
intro 7818
intro 7819
mp 7816 7817 7820
intro 7821
dne 7822
mp 861 7823 1916
spec 7811 1 7824
mp 248 7825 1916
refl 1
law 7827
subst 226 1 0 7826 7828
subst 7802 1 51 7810 7829
mp 7797 7808 7830
mp 83 1916 7831
intro 7832
gen 7833
mp 7540 7542 7834
intro 7835
dne 7836
intro 7837
intro 7838
mp 838 7796 7839
intro 7840
gen 7841
mp 842 7748 7842
intro 7843
+ 111 69
+ 0 70
= 7845 7846
imp 7847 83
all 7848
imp 7849 83
imp 7850 83
all 7851
imp 7852 83
imp 527 190
all 7854
imp 341 7855
imp 7853 7856
spec 824 1 1916
spec 823 0 7858
spec 7857 224 7859
mp 6840 7860 7402
= 4662 224
spec 229 51 1916
mp 7862 7863 7732
intro 7864
mp 231 7861 7865
intro 7866
mp 828 1916 7867
spec 7811 1 1916
mp 248 7869 1916
subst 6692 1 0 7870 7587
mp 7321 1916 7871
intro 7872
gen 7873
mp 7540 7542 7874
intro 7875
dne 7876
mp 6840 7314 7877
mp 262 7313 7878
intro 7879
mp 829 7868 7880
intro 7881
gen 7882
mp 833 7844 7883
intro 7884
= 454 17
imp 7886 83
all 7887
imp 7888 83
= 168 126
imp 7890 83
all 7891
imp 7892 83
imp 391 103
imp 7893 7894
imp 651 7895
all 7896
spec 641 5 1916
spec 7897 1 7898
spec 639 17 7899
+ 433 147
= 7901 528
imp 7902 83
all 7903
imp 7904 83
imp 7905 83
all 7906
imp 7907 83
+ 728 316
= 315 7909
imp 7910 83
all 7911
imp 7912 83
imp 7913 83
all 7914
imp 7915 83
+ 728 314
= 7917 317
imp 7918 83
all 7919
imp 7920 83
imp 7921 83
all 7922
imp 7923 83
imp 7924 324
imp 7916 7925
+ 111 731
= 7015 7927
imp 7928 83
all 7929
imp 7930 83
imp 7931 83
all 7932
imp 7933 83
+ 111 729
+ 17 731
= 7935 7936
imp 7937 83
all 7938
imp 7939 83
imp 7940 83
all 7941
imp 7942 83
= 7015 7936
imp 7944 83
all 7945
imp 7946 83
imp 7947 83
all 7948
imp 7949 83
imp 7943 7950
imp 7934 7951
all 7952
all 7953
spec 663 5 1916
spec 7954 1 7955
spec 661 111 7956
spec 7926 17 7957
imp 381 3931
= 489 433
imp 7960 83
all 7961
imp 7962 83
imp 7963 83
imp 366 7964
imp 7965 83
imp 387 7966
imp 7967 83
imp 7959 7968
imp 7969 83
= 325 7909
imp 7971 83
all 7972
imp 7973 83
imp 7974 83
all 7975
imp 7976 83
imp 7970 7977
imp 382 3025
= 516 728
imp 7980 83
all 7981
imp 7982 83
imp 7983 83
imp 427 7984
imp 7985 83
imp 414 7986
imp 7987 83
imp 7979 7988
imp 7989 83
+ 1328 275
= 298 7991
imp 7992 83
all 7993
imp 7994 83
imp 7995 83
all 7996
imp 7997 83
imp 7990 7998
all 7999
spec 538 111 1916
spec 8000 5 8001
spec 7978 1 8002
mp 818 8003 1916
mp 7580 7958 8004
mp 7908 8005 1916
mp 535 7900 8006
mp 815 1916 1916
intro 8008
intro 8009
mp 817 1916 8010
intro 8011
dne 8012
= 218 344
imp 8014 83
all 8015
imp 8016 83
= 218 431
imp 8018 83
all 8019
imp 8020 83
= 432 5
imp 8022 83
all 8023
imp 8024 83
imp 8025 341
imp 8021 8026
imp 107 341
imp 414 8028
all 8029
spec 124 51 1916
spec 8030 167 8031
spec 8027 5 8032
= 2 111
imp 8034 83
all 8035
imp 8036 83
imp 96 222
spec 174 0 1916
spec 8038 17 8039
spec 96 17 1916
mp 8037 8040 8041
mp 8017 8033 8042
mp 7889 8043 1916
mp 414 8013 8044
mp 427 1916 1916
intro 8046
intro 8047
mp 813 8045 8048
intro 8049
dne 8050
mp 427 8007 8051
mp 7889 8052 1916
intro 8053
gen 8054
intro 8055
intro 8056
gen 8057
gen 8058
gen 8059
mp 825 7885 8060
intro 8061
+ 126 147
= 8063 299
imp 8064 83
all 8065
imp 8066 83
imp 8067 83
all 8068
imp 8069 83
+ 0 316
= 325 8071
imp 8072 83
all 8073
imp 8074 83
imp 8075 83
all 8076
imp 8077 83
imp 8078 287
spec 312 5 1916
spec 8079 17 8080
+ 433 314
= 8082 317
imp 8083 83
all 8084
imp 8085 83
imp 8086 83
all 8087
imp 8088 83
+ 17 562
= 8090 575
imp 8091 83
all 8092
imp 8093 83
imp 8094 83
all 8095
imp 8096 83
imp 651 8097
all 8098
spec 336 5 1916
spec 8099 1 8100
spec 334 17 8101
+ 433 316
= 325 8103
imp 8104 83
all 8105
imp 8106 83
imp 8107 83
all 8108
imp 8109 83
imp 500 8110
spec 7517 5 7518
spec 8111 1 8112
mp 527 8113 1916
mp 535 8102 8114
subst 8089 1 0 1916 8115
mp 8070 8081 8116
intro 8117
mp 789 1916 8118
imp 381 190
= 489 0
imp 8121 83
all 8122
imp 8123 83
imp 8124 83
imp 366 8125
imp 8126 83
imp 387 8127
imp 8128 83
imp 8120 8129
imp 8130 83
imp 8131 83
all 8132
imp 781 83
all 8134
imp 8135 83
spec 548 0 1916
spec 8136 5 8137
imp 3135 190
= 218 126
imp 8140 83
all 8141
imp 8142 83
+ 316 5
= 8144 0
imp 8145 83
all 8146
imp 8147 83
imp 8148 83
imp 391 8149
imp 8150 83
imp 8143 8151
imp 8152 83
imp 8139 8153
imp 8154 83
imp 8155 190
spec 783 17 1916
spec 8156 1 8157
mp 8131 8158 1916
= 8082 8071
imp 8160 83
all 8161
imp 8162 83
imp 8163 83
all 8164
imp 8165 83
imp 8166 103
imp 103 8166
imp 8168 83
imp 8167 8169
= 17 126
imp 3135 8171
= 454 126
imp 8173 83
all 8174
imp 8175 83
+ 316 111
= 8177 433
imp 8178 83
all 8179
imp 8180 83
imp 8181 83
imp 8176 8182
imp 8183 83
imp 8143 8184
imp 8185 83
imp 8172 8186
imp 8187 83
+ 728 562
+ 0 565
= 8189 8190
imp 8191 83
all 8192
imp 8193 83
imp 8194 83
all 8195
imp 8196 83
imp 8197 475
imp 475 8197
imp 8199 83
imp 8198 8200
imp 8201 83
imp 8155 8202
imp 8188 8203
= 5 433
imp 692 8205
= 703 728
imp 8207 83
all 8208
imp 8209 83
imp 8210 83
imp 702 8211
imp 8212 83
imp 698 8213
imp 8214 83
imp 8206 8215
imp 8216 83
imp 692 190
= 716 0
imp 8219 83
all 8220
imp 8221 83
imp 8222 83
imp 468 8223
imp 8224 83
imp 698 8225
imp 8226 83
imp 8218 8227
imp 8228 83
+ 1328 729
+ 0 731
= 8230 8231
imp 8232 83
all 8233
imp 8234 83
imp 8235 83
all 8236
imp 8237 83
imp 8238 103
imp 103 8238
imp 8240 83
imp 8239 8241
imp 8242 83
imp 8229 8243
imp 8217 8244
all 8245
= 5 728
imp 3057 8247
= 168 728
imp 8249 83
all 8250
imp 8251 83
+ 731 17
= 8253 1328
imp 8254 83
all 8255
imp 8256 83
imp 8257 83
imp 8252 8258
imp 8259 83
imp 1341 8260
imp 8261 83
imp 8248 8262
imp 8263 83
imp 3057 514
+ 731 5
= 8266 111
imp 8267 83
all 8268
imp 8269 83
imp 8270 83
imp 988 8271
imp 8272 83
imp 1341 8273
imp 8274 83
imp 8265 8275
imp 8276 83
+ 1034 6990
+ 126 6992
= 8278 8279
imp 8280 83
all 8281
imp 8282 83
imp 8283 83
all 8284
imp 8285 83
imp 8286 103
imp 103 8286
imp 8288 83
imp 8287 8289
imp 8290 83
imp 8277 8291
imp 8264 8292
all 8293
all 8294
imp 2632 693
= 218 1328
imp 8297 83
all 8298
imp 8299 83
= 168 1328
imp 8301 83
all 8302
imp 8303 83
+ 6992 17
= 8305 126
imp 8306 83
all 8307
imp 8308 83
imp 8309 83
imp 8304 8310
imp 8311 83
imp 8300 8312
imp 8313 83
imp 8296 8314
imp 8315 83
imp 2632 514
= 7 1328
imp 8318 83
all 8319
imp 8320 83
+ 6992 5
= 8322 111
imp 8323 83
all 8324
imp 8325 83
imp 8326 83
imp 8321 8327
imp 8328 83
imp 8300 8329
imp 8330 83
imp 8317 8331
imp 8332 83
* 1034 5
+ 433 8334
+ 126 2513
= 8335 8336
imp 8337 83
all 8338
imp 8339 83
imp 8340 83
all 8341
imp 8342 83
imp 8343 103
imp 103 8343
imp 8345 83
imp 8344 8346
imp 8347 83
imp 8333 8348
imp 8316 8349
all 8350
all 8351
all 8352
spec 750 17 1916
spec 8353 111 8354
spec 8295 0 8355
spec 8246 5 8356
spec 8204 1 8357
mp 764 8358 1916
mp 8131 8359 1916
mp 8167 1916 1916
intro 8361
intro 8362
mp 8170 8360 8363
intro 8364
dne 8365
= 275 126
imp 8367 83
all 8368
imp 8369 83
= 316 5
imp 8371 83
all 8372
imp 8373 83
= 8090 8190
imp 8375 83
all 8376
imp 8377 83
imp 8378 83
all 8379
imp 8380 83
imp 8374 8381
spec 594 17 1916
spec 8382 111 8383
mp 8370 8384 1916
mp 8166 8366 8385
subst 475 1 0 8159 8386
mp 382 1916 8387
intro 8388
gen 8389
mp 8133 8138 8390
intro 8391
dne 8392
intro 8393
mp 790 8119 8394
intro 8395
intro 8396
gen 8397
gen 8398
gen 8399
mp 797 8062 8400
intro 8401
= 0 0
imp 382 8403
+ 70 0
= 8405 0
imp 8406 83
all 8407
imp 8408 83
imp 8409 83
imp 414 8410
imp 8411 83
imp 414 8412
imp 8413 83
imp 8404 8414
imp 8415 83
= 753 0
imp 8417 83
all 8418
imp 8419 83
imp 8420 83
imp 636 8421
imp 8422 83
imp 387 8423
imp 8424 83
imp 383 8425
imp 8426 83
imp 8131 103
imp 8427 8428
imp 3135 382
+ 316 17
= 8431 0
imp 8432 83
all 8433
imp 8434 83
imp 8435 83
imp 7893 8436
imp 8437 83
imp 8143 8438
imp 8439 83
imp 8430 8440
imp 8441 83
imp 8155 103
imp 8442 8443
all 8444
all 8429
all 8446
spec 769 0 1916
spec 8447 5 8448
spec 8445 1 8449
spec 8429 0 8450
mp 781 8451 1916
refl 0
law 8453
intro 8454
mp 8404 1916 8455
mp 414 1916 1916
* 5 0
+ 8458 0
= 8459 0
spec 8407 0 1916
* 17 0
+ 8462 0
= 8463 1
= 8463 7736
mul0 5
law 8466
refl 8459
law 8468
subst 8465 8458 0 8467 8469
subst 8464 6247 0 6252 8470
mp 8460 8461 8471
intro 8472
mp 8409 8457 8473
intro 8474
intro 8475
mp 8413 8456 8476
intro 8477
mp 8416 8452 8478
intro 8479
gen 8480
gen 8481
mp 784 8402 8482
intro 8483
imp 381 83
imp 8176 755
imp 8486 83
= 8431 433
imp 8488 83
all 8489
imp 8490 83
imp 8491 83
imp 7893 8492
imp 8493 83
= 111 17
imp 458 8489
imp 8496 83
imp 8495 83
imp 103 8498
= 432 433
imp 8500 83
all 8501
imp 8502 83
+ 314 111
= 8504 433
imp 8505 83
imp 8503 8506
imp 8507 83
= 1079 728
imp 8509 83
all 8510
imp 8511 83
* 433 17
+ 8513 126
= 8514 728
imp 8515 83
imp 8512 8516
imp 8517 83
+ 562 1
= 8519 728
imp 8520 83
imp 988 8521
imp 8522 83
imp 4070 83
imp 37 8524
imp 8525 83
imp 8523 8526
imp 8518 8527
= 3204 1328
imp 8529 83
all 8530
imp 8531 83
* 728 111
+ 8533 433
= 8534 1328
imp 8535 83
imp 8532 8536
imp 8537 83
+ 729 1
= 8539 1328
imp 8540 83
imp 8321 8541
imp 8542 83
imp 3089 83
imp 474 8544
imp 8545 83
imp 8543 8546
imp 8538 8547
all 8548
= 454 1034
imp 8550 83
all 8551
imp 8552 83
* 1328 126
+ 8554 17
= 8555 1034
imp 8556 83
imp 8553 8557
imp 8558 83
= 7 1034
imp 8560 83
all 8561
imp 8562 83
+ 6990 1
= 8564 1034
imp 8565 83
imp 8563 8566
imp 8567 83
= 126 5
imp 8569 476
imp 8570 83
imp 8568 8571
imp 8559 8572
all 8573
all 8574
= 454 950
imp 8576 83
all 8577
imp 8578 83
* 1034 111
+ 8580 17
= 8581 950
imp 8582 83
imp 8579 8583
imp 8584 83
= 7 950
imp 8586 83
all 8587
imp 8588 83
+ 8334 1
= 8590 950
imp 8591 83
imp 8589 8592
imp 8593 83
imp 8594 478
imp 8585 8595
all 8596
all 8597
all 8598
= 460 1021
imp 8600 83
imp 458 8601
imp 8602 83
= 469 1021
imp 8604 83
imp 468 8605
imp 8606 83
imp 8607 478
imp 8603 8608
all 8609
all 8610
all 8611
all 8612
spec 485 433 1916
spec 8613 126 8614
spec 8599 5 8615
spec 8575 111 8616
spec 8549 1 8617
spec 8528 17 8618
mp 8508 8619 1916
mp 8497 8620 1916
mp 8495 1916 1916
intro 8622
intro 8623
mp 8499 8621 8624
intro 8625
dne 8626
intro 8627
mp 458 1916 1916
mp 8488 8629 1916
intro 8630
mp 8497 8628 8631
mp 8495 1916 8632
intro 8633
gen 8634
mp 8490 1916 8635
intro 8636
dne 8637
intro 8638
mp 8491 1916 1916
intro 8640
intro 8641
mp 8493 1916 8642
intro 8643
dne 8644
mp 8491 8639 8645
intro 8646
mp 7893 1916 1916
intro 8648
intro 8649
mp 8493 1916 8650
intro 8651
dne 8652
mp 7893 8647 8653
intro 8654
= 5 126
imp 3135 8656
imp 8143 8494
imp 8658 83
imp 8657 8659
mp 8658 1916 1916
intro 8661
intro 8662
mp 8660 1916 8663
intro 8664
dne 8665
= 0 111
imp 8667 83
= 2 126
imp 8669 83
all 8670
imp 8671 83
imp 7803 341
imp 96 8673
spec 209 0 1916
spec 8674 111 8675
spec 96 111 1916
mp 8672 8676 8677
subst 190 0 111 1916 8454
mp 3135 1916 8679
intro 8680
mp 8668 8678 8681
mp 8143 8666 8682
mp 8494 8655 8683
intro 8684
mp 8176 1916 1916
mp 754 8686 1916
intro 8687
mp 8487 8685 8688
mp 37 1916 8689
intro 8690
gen 8691
mp 756 1916 8692
intro 8693
dne 8694
intro 8695
mp 757 1916 1916
intro 8697
intro 8698
mp 759 1916 8699
intro 8700
dne 8701
mp 757 8696 8702
intro 8703
mp 636 1916 1916
intro 8705
intro 8706
mp 759 1916 8707
intro 8708
dne 8709
mp 636 8704 8710
intro 8711
mp 761 1916 1916
intro 8713
intro 8714
mp 763 1916 8715
intro 8716
dne 8717
= 0 17
imp 8719 83
spec 8674 17 8675
mp 8037 8721 8041
subst 190 0 17 1916 8454
mp 381 1916 8723
intro 8724
mp 8720 8722 8725
mp 387 8718 8726
mp 760 8712 8727
mp 103 1916 8728
intro 8729
mp 488 1916 1916
intro 8731
intro 8732
mp 499 1916 8733
intro 8734
dne 8735
mp 381 8736 1916
subst 226 1 111 8737 7828
mp 752 1916 1916
intro 8739
intro 8740
mp 763 1916 8741
intro 8742
dne 8743
mp 381 8744 1916
subst 475 111 1 8738 8745
mp 103 1916 8746
intro 8747
mp 8485 8730 8748
intro 8749
dne 8750
intro 8751
intro 8752
gen 8753
gen 8754
gen 8755
gen 8756
mp 770 8484 8757
intro 8758
imp 692 83
+ 126 6990
+ 17 6992
= 8761 8762
imp 8763 83
all 8764
imp 8765 83
imp 8766 83
all 8767
imp 8768 83
imp 988 475
imp 1572 8770
imp 8769 8771
+ 111 8334
+ 17 2513
= 8773 8774
imp 8775 83
all 8776
imp 8777 83
imp 8778 83
all 8779
imp 8780 83
imp 8321 103
imp 8304 8782
imp 8781 8783
all 8784
spec 641 126 1916
spec 8785 5 8786
spec 8772 1 8787
= 730 7936
imp 8789 83
all 8790
imp 8791 83
imp 8792 83
all 8793
imp 8794 83
+ 433 731
= 7935 8796
imp 8797 83
all 8798
imp 8799 83
imp 8800 83
all 8801
imp 8802 83
+ 728 6992
= 8761 8804
imp 8805 83
all 8806
imp 8807 83
imp 8808 83
all 8809
imp 8810 83
= 7228 8762
imp 8812 83
all 8813
imp 8814 83
imp 8815 83
all 8816
imp 8817 83
imp 8818 8769
imp 8811 8819
+ 111 2513
= 8335 8821
imp 8822 83
all 8823
imp 8824 83
imp 8825 83
all 8826
imp 8827 83
= 8335 8774
imp 8829 83
all 8830
imp 8831 83
imp 8832 83
all 8833
imp 8834 83
imp 8781 8835
imp 8828 8836
all 8837
* 950 5
+ 126 8839
+ 111 4728
= 8840 8841
imp 8842 83
all 8843
imp 8844 83
imp 8845 83
all 8846
imp 8847 83
+ 111 8839
+ 17 4728
= 8849 8850
imp 8851 83
all 8852
imp 8853 83
imp 8854 83
all 8855
imp 8856 83
= 8840 8850
imp 8858 83
all 8859
imp 8860 83
imp 8861 83
all 8862
imp 8863 83
imp 8857 8864
imp 8848 8865
all 8866
all 8867
spec 663 126 1916
spec 8868 5 8869
spec 8838 111 8870
spec 8820 1 8871
imp 3057 3931
= 8266 433
imp 8874 83
all 8875
imp 8876 83
imp 8877 83
imp 988 8878
imp 8879 83
imp 1341 8880
imp 8881 83
imp 8873 8882
imp 8883 83
+ 17 6990
= 8885 8804
imp 8886 83
all 8887
imp 8888 83
imp 8889 83
all 8890
imp 8891 83
imp 8884 8892
spec 8000 126 8001
spec 8893 5 8894
mp 714 8895 1916
mp 8803 8872 8896
+ 433 6990
= 8898 8762
imp 8899 83
all 8900
imp 8901 83
imp 8902 83
all 8903
imp 8904 83
imp 8905 8818
imp 7236 8906
+ 1328 8334
= 8908 8821
imp 8909 83
all 8910
imp 8911 83
imp 8912 83
all 8913
imp 8914 83
= 8908 8774
imp 8916 83
all 8917
imp 8918 83
imp 8919 83
all 8920
imp 8921 83
imp 8781 8922
imp 8915 8923
all 8924
spec 8868 111 8869
spec 8925 17 8926
spec 8907 1 8927
mp 739 8928 1916
+ 17 729
= 8930 732
imp 8931 83
all 8932
imp 8933 83
imp 8934 83
all 8935
imp 8936 83
+ 111 6990
= 8938 8762
imp 8939 83
all 8940
imp 8941 83
imp 8942 83
all 8943
imp 8944 83
+ 111 6992
= 8885 8946
imp 8947 83
all 8948
imp 8949 83
imp 8950 83
all 8951
imp 8952 83
imp 8945 8953
+ 17 8334
= 8955 8821
imp 8956 83
all 8957
imp 8958 83
imp 8959 83
all 8960
imp 8961 83
imp 8781 8962
all 8963
spec 336 126 1916
spec 8964 1 8965
spec 8954 17 8966
imp 3057 487
= 8266 126
imp 8969 83
all 8970
imp 8971 83
imp 8972 83
imp 988 8973
imp 8974 83
imp 1341 8975
imp 8976 83
imp 8968 8977
imp 8978 83
= 8885 7229
imp 8980 83
all 8981
imp 8982 83
imp 8983 83
all 8984
imp 8985 83
imp 8979 8986
spec 7517 126 7518
spec 8987 1 8988
mp 727 8989 1916
mp 8937 8967 8990
mp 7950 8929 8991
mp 8795 8897 8992
mp 7943 8788 8993
mp 711 1916 1916
intro 8995
intro 8996
mp 713 1916 8997
intro 8998
dne 8999
= 0 126
imp 9001 83
= 2 433
imp 9003 83
all 9004
imp 9005 83
spec 8674 126 8675
spec 96 126 1916
mp 9006 9007 9008
subst 190 0 126 1916 8454
mp 692 1916 9010
intro 9011
mp 9002 9009 9012
mp 698 9000 9013
mp 702 1916 1916
intro 9015
intro 9016
mp 709 9014 9017
intro 9018
dne 9019
mp 702 8994 9020
mp 724 1916 1916
intro 9022
intro 9023
mp 726 1916 9024
intro 9025
dne 9026
mp 698 9027 9013
mp 468 1916 1916
intro 9029
intro 9030
mp 722 9028 9031
intro 9032
dne 9033
mp 468 9021 9034
mp 103 1916 9035
intro 9036
mp 715 1916 1916
intro 9038
intro 9039
mp 726 1916 9040
intro 9041
dne 9042
mp 692 9043 1916
subst 226 1 17 9044 7828
+ 433 675
+ 126 48
= 9046 9047
imp 9048 83
all 9049
imp 9050 83
imp 9051 83
all 9052
imp 9053 83
imp 9054 8495
imp 8495 9054
imp 9056 83
imp 9055 9057
+ 728 675
= 9059 677
imp 9060 83
all 9061
imp 9062 83
imp 9063 83
all 9064
imp 9065 83
imp 9066 4070
imp 4070 9066
imp 9068 83
imp 9067 9069
imp 9070 83
spec 690 111 1916
spec 9071 17 9072
mp 9055 1916 1916
intro 9074
intro 9075
mp 9058 9073 9076
intro 9077
dne 9078
+ 728 69
+ 433 70
= 9080 9081
imp 9082 83
all 9083
imp 9084 83
imp 9085 83
all 9086
imp 9087 83
subst 9088 126 0 1916 1916
mp 9054 9079 9089
subst 4070 17 1 9045 9090
mp 694 1916 1916
intro 9092
intro 9093
mp 713 1916 9094
intro 9095
dne 9096
mp 692 9097 1916
subst 475 111 1 9091 9098
mp 103 1916 9099
intro 9100
mp 8760 9037 9101
intro 9102
dne 9103
intro 9104
mp 740 1916 9105
= 7935 732
imp 9107 83
all 9108
imp 9109 83
imp 9110 83
all 9111
imp 9112 83
= 730 7927
imp 9114 83
all 9115
imp 9116 83
imp 9117 83
all 9118
imp 9119 83
= 7228 8279
imp 9121 83
all 9122
imp 9123 83
imp 9124 83
all 9125
imp 9126 83
imp 8769 8818
imp 9127 9128
spec 8925 5 8926
spec 9129 17 9130
= 8885 8279
imp 9132 83
all 9133
imp 9134 83
imp 9135 83
all 9136
imp 9137 83
imp 8769 9138
spec 8964 5 8965
spec 9139 111 9140
mp 8803 9141 8896
mp 9120 9131 9142
refl 5
law 9144
subst 514 5 1 1916 9145
subst 8986 1 5 9146 8990
mp 9113 9143 9147
intro 9148
mp 741 9106 9149
intro 9150
intro 9151
intro 9152
gen 9153
gen 9154
gen 9155
gen 9156
gen 9157
mp 751 8759 9158
intro 9159
* 0 17
+ 126 9161
= 9162 1
= 676 1
+ 17 0
add0 17
law 9166
= 676 112
spec 49 1 1916
refl 677
law 9170
subst 9168 48 0 9169 9171
subst 9164 9165 17 9167 9172
subst 9163 677 17 9173 1916
= 1 9162
+ 111 0
add0 111
law 9177
= 9162 127
spec 49 5 1916
refl 676
law 9181
subst 9179 675 0 9180 9182
subst 9163 9176 111 9178 9183
subst 9175 676 111 9184 9182
subst 4070 676 17 9174 9185
mp 8495 1916 9186
intro 9187
gen 9188
mp 680 1916 9189
intro 9190
dne 9191
mp 37 1916 9192
intro 9193
gen 9194
mp 683 1916 9195
intro 9196
dne 9197
intro 9198
mp 685 1916 9199
+ 126 675
= 9201 677
imp 9202 83
all 9203
imp 9204 83
imp 9205 83
all 9206
imp 9207 83
+ 17 675
= 9209 677
imp 9210 83
all 9211
imp 9212 83
imp 9213 83
all 9214
imp 9215 83
spec 673 0 1916
spec 9216 5 9217
subst 9208 5 1 1916 9218
intro 9219
mp 686 9200 9220
intro 9221
gen 9222
gen 9223
mp 691 9160 9224
intro 9225
+ 5 8462
+ 5 70
= 9227 9228
imp 9229 83
all 9230
imp 9231 83
spec 670 0 1916
+ 1 8458
= 9234 9234
spec 9230 0 1916
refl 9234
law 9237
mp 9235 9236 9238
intro 9239
mp 9232 9233 9240
intro 9241
gen 9242
gen 9243
mp 674 9226 9244
intro 9245
= 8898 8279
imp 9247 83
all 9248
imp 9249 83
imp 9250 83
all 9251
+ 433 2513
= 8908 9253
imp 9254 83
all 9255
imp 9256 83
imp 9257 83
all 9258
imp 9259 83
+ 1034 8839
+ 728 4728
= 9261 9262
imp 9263 83
all 9264
imp 9265 83
imp 9266 83
all 9267
imp 9268 83
* 1034 132
+ 1328 9270
= 9271 9253
imp 9272 83
all 9273
imp 9274 83
spec 9267 134 1916
* 1328 134
+ 728 9277
* 1328 25
+ 126 9279
= 9278 9280
spec 9273 25 1916
= 9271 1
+ 7252 6990
* 1034 126
+ 1328 9285
* 1034 17
+ 9286 9287
= 9288 1
* 1328 17
+ 433 9290
+ 9291 6990
+ 728 8580
+ 9293 9287
= 9294 1
+ 8898 9290
+ 728 9287
+ 9297 8580
= 9298 1
+ 8279 9290
+ 8335 8580
= 9301 1
* 1 1328
+ 1329 126
+ 9303 9304
* 1034 134
+ 433 9306
= 1 9307
= 9307 1
+ 9303 1329
+ 126 9310
* 5 1034
* 111 1034
+ 9312 9313
+ 433 9314
= 9315 1
+ 126 1329
+ 9303 9317
+ 433 9313
+ 9312 9319
+ 9312 1
= 9320 9321
spec 7136 1329 7137
refl 9318
law 9324
subst 9322 9317 9304 9323 9325
+ 433 9321
+ 9312 1029
= 9327 9328
+ 728 8
+ 728 1
+ 5 9331
= 9330 9332
all 9333
spec 34 126 1916
spec 9334 9303 9335
spec 9329 1329 9336
subst 9316 9318 9305 9326 9337
= 9307 1029
= 9306 1
* 1328 42
* 1034 623
= 9342 1
+ 6992 9290
+ 8334 8580
= 9345 1
+ 9303 9290
+ 9312 8580
= 9348 9321
= 2513 4695
spec 66 1328 1916
spec 9350 17 9351
refl 9347
law 9353
subst 9349 9290 1329 9352 9354
+ 1 8580
= 9345 9356
spec 9350 1 9351
refl 9344
law 9359
subst 9357 6992 9303 9358 9360
subst 9346 9347 9310 9355 9361
* 1034 8
+ 8334 2513
= 9363 9364
* 950 8
+ 8839 4728
= 9366 9367
all 9368
spec 74 1328 1916
spec 9369 1 9370
spec 9365 17 9371
subst 9343 9344 9310 9362 9372
= 9306 2513
= 112 7104
spec 15 17 1916
spec 9375 1 9376
refl 9279
law 9378
subst 9374 25 42 9377 9379
subst 9340 9341 9310 9373 9380
refl 9280
law 9382
subst 9339 9279 9310 9381 9383
subst 9309 9311 9305 9338 9384
subst 9308 9280 9305 9385 9383
+ 9303 126
+ 9387 1329
+ 9312 433
+ 9389 9313
= 9390 1
+ 9389 1
= 9392 9328
* 17 950
+ 9394 5
+ 9395 1
+ 9394 8
= 9396 9397
all 9398
spec 23 9303 1916
spec 9399 126 9400
spec 9393 1329 9401
subst 9391 9318 9305 9326 9402
+ 9387 9290
+ 9389 8580
= 9405 9392
refl 9404
law 9407
subst 9406 9290 1329 9352 9408
= 9301 9356
= 8335 1
+ 126 9303
spec 7136 9303 7137
= 8335 1029
refl 8279
law 9415
subst 9414 6992 9303 9358 9416
subst 9411 9412 9387 9413 9417
refl 9300
law 9419
subst 9410 8279 9387 9418 9420
subst 9302 9404 9388 9409 9421
subst 9302 9388 9305 9403 9422
subst 9302 9305 9280 9386 9423
= 9298 9356
refl 9296
law 9426
subst 9425 8898 8279 1916 9427
subst 9299 9300 9280 9424 9428
* 5 1328
+ 1329 433
+ 9430 9431
= 1 9298
+ 9430 433
+ 9434 1329
* 17 1034
+ 9436 728
+ 9437 9313
= 9438 1
+ 433 1329
+ 9430 9440
+ 728 9313
+ 9436 9442
+ 9436 1
= 9443 9444
+ 1 728
= 9331 9446
spec 15 433 1916
spec 9447 1329 9448
refl 9441
law 9450
subst 9445 9440 9431 9449 9451
+ 9437 1
+ 9436 9331
= 9453 9454
* 111 950
+ 9456 5
+ 9457 1
+ 9456 8
= 9458 9459
all 9460
spec 23 9430 1916
spec 9461 433 9462
spec 9455 1329 9463
subst 9439 9441 9432 9452 9464
+ 9434 9290
+ 9437 8580
= 9467 9453
refl 9466
law 9469
subst 9468 9290 1329 9352 9470
= 9297 1
+ 433 9430
spec 9447 9430 9448
= 9297 9331
spec 9350 5 9351
refl 8898
law 9477
subst 9475 6990 9430 9476 9478
subst 9472 9473 9434 9474 9479
subst 9425 8898 9434 9480 9427
subst 9299 9466 9435 9471 9481
subst 9299 9435 9432 9465 9482
subst 9433 9296 9432 9483 9427
+ 9431 9430
+ 9313 728
+ 9486 9436
= 9487 1
+ 1329 9434
+ 9313 9444
+ 9313 1
+ 9436 9491
= 9490 9492
+ 3177 8
+ 3177 1
+ 5 9495
= 9494 9496
all 9497
spec 34 1329 1916
spec 9498 9430 9499
spec 9493 433 9500
+ 1329 9473
+ 728 9436
+ 9313 9503
= 9504 9491
refl 9502
law 9506
subst 9505 9473 9434 9474 9507
+ 9486 1
+ 9313 9331
= 9509 9510
+ 3177 5
+ 9512 1
= 9513 9494
all 9514
spec 23 1329 1916
spec 9515 433 9516
spec 9511 9430 9517
subst 9488 9502 9489 9508 9518
subst 9488 9489 9432 9501 9519
+ 9431 6990
+ 9486 9287
= 9522 9509
refl 9521
law 9524
subst 9523 6990 9430 9476 9525
+ 1 9287
= 9294 9527
= 9293 1
= 9293 9331
refl 9291
law 9531
subst 9530 9290 1329 9352 9532
subst 9529 9440 9431 9449 9533
refl 9292
law 9535
subst 9528 9291 9431 9534 9536
subst 9295 9521 9485 9526 9537
subst 9295 9485 9432 9520 9538
subst 9295 9432 9296 9484 9539
subst 9295 9296 9280 9429 9540
= 9288 9527
refl 9284
law 9543
subst 9542 7252 9291 1916 9544
subst 9289 9292 9280 9541 9545
+ 7145 728
+ 9430 9547
= 1 9288
+ 9547 9430
* 126 1034
+ 9551 1328
+ 9552 9436
= 9553 1
+ 9430 728
+ 7145 9555
+ 9551 9444
+ 9551 1
+ 9436 9558
= 9557 9559
* 433 950
+ 9561 8
+ 9561 1
+ 5 9563
= 9562 9564
all 9565
spec 34 7145 1916
spec 9566 9430 9567
spec 9560 728 9568
+ 728 9430
+ 7145 9570
+ 1328 9436
+ 9551 9572
= 9573 9558
+ 1 1328
= 1802 9575
spec 15 728 1916
spec 9576 9430 9577
refl 9571
law 9579
subst 9574 9570 9555 9578 9580
+ 9552 1
+ 9551 1802
= 9582 9583
+ 9561 5
+ 9585 1
= 9586 9562
all 9587
spec 23 7145 1916
spec 9588 728 9589
spec 9584 9430 9590
subst 9554 9571 9556 9581 9591
subst 9554 9556 9548 9569 9592
+ 9547 6990
+ 9552 9287
= 9595 9582
refl 9594
law 9597
subst 9596 6990 9430 9476 9598
= 9286 1
+ 728 7145
spec 9576 7145 9577
= 9286 1802
spec 9350 111 9351
refl 7252
law 9605
subst 9603 7251 7145 9604 9606
subst 9600 9601 9547 9602 9607
subst 9542 7252 9547 9608 9544
subst 9289 9594 9550 9599 9609
subst 9289 9550 9548 9593 9610
subst 9549 9284 9548 9611 9544
+ 9430 7145
+ 728 9613
+ 9436 9551
+ 1328 9615
= 9616 1
+ 9430 9601
+ 1328 9551
+ 9436 9619
= 9620 9444
refl 9618
law 9622
subst 9621 9601 9547 9602 9623
+ 1328 9444
+ 9436 1802
= 9625 9626
+ 1034 8
+ 5 4618
= 9628 9629
all 9630
spec 34 728 1916
spec 9631 9430 9632
spec 9627 7145 9633
subst 9617 9618 9548 9624 9634
= 9271 1802
= 9270 1
* 1328 623
* 1034 561
= 9639 1
+ 6990 7251
+ 9287 9285
= 9642 1
+ 9430 7251
+ 9436 9285
= 9645 9444
refl 9644
law 9647
subst 9646 7251 7145 9604 9648
+ 1 9285
= 9642 9650
refl 9641
law 9652
subst 9651 6990 9430 9476 9653
subst 9643 9644 9613 9649 9654
* 1034 25
+ 9287 2513
= 9656 9657
spec 9369 5 9370
spec 9658 111 9659
subst 9640 9641 9613 9655 9660
= 9270 2513
spec 7047 5 7048
refl 9277
law 9664
subst 9662 134 623 9663 9665
subst 9637 9638 9613 9661 9666
refl 9278
law 9668
subst 9636 9277 9613 9667 9669
subst 9283 9614 9548 9635 9670
subst 9283 9548 9284 9612 9671
subst 9283 9284 9280 9546 9672
mp 9281 9282 9673
intro 9674
mp 9275 9276 9675
intro 9676
mp 9269 1916 9677
intro 9678
gen 9679
mp 9249 1916 9680
intro 9681
dne 9682
mp 9260 1916 9683
intro 9684
gen 9685
mp 9252 1916 9686
intro 9687
dne 9688
mp 9127 1916 9689
intro 9690
gen 9691
mp 578 1916 9692
intro 9693
dne 9694
mp 9120 1916 9695
intro 9696
gen 9697
mp 581 1916 9698
intro 9699
dne 9700
intro 9701
intro 9702
gen 9703
gen 9704
gen 9705
gen 9706
mp 664 9246 9707
intro 9708
= 8 111
imp 9710 83
all 9711
imp 9712 83
imp 9713 475
imp 120 9714
spec 213 5 1916
spec 9715 1 9716
+ 5 126
= 454 9718
imp 9719 83
all 9720
imp 9721 83
imp 9722 120
imp 658 9723
+ 5 433
= 168 9725
imp 9726 83
all 9727
imp 9728 83
imp 9729 107
imp 7943 9730
all 9731
spec 631 17 1916
spec 9732 5 9733
spec 9724 1 9734
mp 324 9735 1916
= 112 623
imp 9737 83
all 9738
imp 9739 83
= 127 5
imp 9741 83
all 9742
imp 9743 83
= 454 5
imp 9745 83
all 9746
imp 9747 83
imp 9744 9748
imp 8176 9749
= 432 17
imp 9751 83
all 9752
imp 9753 83
imp 107 8025
imp 9754 9755
all 9756
spec 124 6 1916
spec 9757 17 9758
spec 9750 42 9759
mp 636 9760 1916
= 25 42
spec 9738 1 1916
mp 9762 9763 9377
intro 9764
mp 9740 9761 9765
mp 627 9736 9766
mp 107 9717 9767
= 7 564
imp 9769 83
all 9770
imp 9771 83
= 168 9718
imp 9773 83
all 9774
imp 9775 83
imp 9776 107
imp 651 9777
spec 9732 1 9733
spec 9778 5 9779
+ 126 565
= 8090 9781
imp 9782 83
all 9783
imp 9784 83
imp 9785 83
all 9786
imp 9787 83
imp 658 9788
= 8930 7927
imp 9790 83
all 9791
imp 9792 83
imp 9793 83
all 9794
imp 9795 83
imp 7943 9796
all 9797
spec 336 17 1916
spec 9798 5 9799
spec 9789 1 9800
mp 324 9801 1916
mp 333 9780 9802
= 112 564
imp 9804 83
all 9805
imp 9806 83
imp 9744 185
imp 7893 9808
+ 5 17
imp 107 9748
imp 7889 9811
all 9812
spec 124 192 1916
spec 9813 17 9814
spec 9809 9810 9815
mp 366 9816 1916
= 18 9810
spec 9805 5 1916
spec 9375 5 9376
mp 9818 9819 9820
intro 9821
mp 9807 9817 9822
mp 9772 9803 9823
mp 203 9768 9824
intro 9825
intro 9826
intro 9827
gen 9828
gen 9829
gen 9830
mp 642 9709 9831
intro 9832
= 168 17
imp 9834 83
all 9835
imp 9836 83
spec 180 5 1916
+ 623 1
= 9839 17
imp 9840 83
all 9841
imp 9842 83
= 454 561
imp 9844 83
all 9845
imp 9846 83
+ 561 1
= 9848 5
imp 9849 83
all 9850
imp 9851 83
imp 9852 9748
imp 9847 9853
spec 9757 42 9758
spec 9854 5 9855
mp 627 9856 1916
imp 185 9852
imp 651 9858
+ 17 433
+ 9860 1
= 9861 5
imp 9862 83
all 9863
imp 9864 83
imp 185 9865
imp 7943 9866
all 9867
spec 621 17 1916
spec 9868 1 9869
spec 9859 5 9870
mp 333 9871 9802
imp 120 83
imp 9873 366
spec 429 5 1916
spec 9874 1 9875
mp 199 9876 1916
mp 427 9872 9877
mp 9843 9857 9878
mp 9837 9838 9879
intro 9880
dne 9881
intro 9882
intro 9883
gen 9884
gen 9885
gen 9886
mp 632 9833 9887
intro 9888
= 25 167
imp 9890 83
all 9891
imp 9892 83
= 112 344
imp 9894 83
all 9895
imp 9896 83
imp 9748 120
imp 9897 9898
= 127 17
imp 9900 83
all 9901
imp 9902 83
imp 107 9744
imp 9903 9904
all 9905
spec 124 5 1916
spec 9906 6 9907
spec 9899 1 9908
spec 101 5 1916
mp 9893 9909 9910
mp 185 9911 1916
= 7053 17
imp 9913 83
all 9914
imp 9915 83
= 158 17
imp 9917 83
all 9918
imp 9919 83
= 7053 134
imp 9921 83
all 9922
imp 9923 83
+ 126 433
+ 9925 1
= 9926 132
imp 9927 83
all 9928
imp 9929 83
= 133 5
imp 9931 83
all 9932
imp 9933 83
= 9926 5
imp 9935 83
all 9936
imp 9937 83
imp 9934 9938
imp 9930 9939
+ 433 728
+ 9941 1
= 9942 17
imp 9943 83
all 9944
imp 9945 83
= 9942 5
imp 9947 83
all 9948
imp 9949 83
imp 107 9950
imp 9946 9951
all 9952
spec 124 564 1916
spec 9953 25 9954
spec 9940 5 9955
= 112 111
imp 9957 83
all 9958
imp 9959 83
= 127 126
imp 9961 83
all 9962
imp 9963 83
= 1029 5
imp 9965 83
all 9966
imp 9967 83
= 9926 1917
imp 9969 83
all 9970
imp 9971 83
imp 9968 9972
imp 9964 9973
= 1029 433
imp 9975 83
all 9976
imp 9977 83
+ 1921 1
+ 433 5
= 9979 9980
imp 9981 83
all 9982
imp 9983 83
imp 107 9984
imp 9978 9985
all 9986
= 9331 111
imp 9988 83
all 9989
imp 9990 83
+ 728 17
+ 9992 1
= 9993 134
imp 9994 83
all 9995
imp 9996 83
imp 107 9997
imp 9991 9998
all 9999
all 10000
spec 143 17 1916
spec 10001 17 10002
spec 9987 111 10003
spec 9974 1 10004
spec 91 17 1916
mp 9960 10005 10006
= 565 5
imp 10008 83
all 10009
imp 10010 83
imp 191 9968
imp 10011 10012
spec 559 111 1916
spec 10013 1 10014
+ 132 565
= 574 10016
imp 10017 83
all 10018
imp 10019 83
imp 10020 83
all 10021
imp 10022 83
imp 10023 8374
imp 8374 10023
imp 10025 83
imp 10024 10026
+ 1921 731
= 730 10028
imp 10029 83
all 10030
imp 10031 83
imp 10032 83
all 10033
imp 10034 83
imp 10035 10011
imp 10011 10035
imp 10037 83
imp 10036 10038
imp 10039 83
+ 596 6992
= 8938 10041
imp 10042 83
all 10043
imp 10044 83
imp 10045 83
all 10046
imp 10047 83
= 731 5
imp 10049 83
all 10050
imp 10051 83
imp 10048 10052
imp 10052 10048
imp 10054 83
imp 10053 10055
imp 10056 83
all 10057
spec 611 111 1916
spec 10058 17 10059
spec 10040 1 10060
mp 10024 1916 1916
intro 10062
intro 10063
mp 10027 10061 10064
intro 10065
dne 10066
= 1 134
refl 25
law 10069
subst 10068 25 5 1916 10070
subst 8795 5 25 10071 1916
mp 10023 10067 10072
mp 8374 10015 10073
mp 191 10074 1916
mp 9744 10007 10075
mp 9924 9956 10076
= 134 1
imp 10078 9934
spec 109 25 1916
spec 10079 5 10080
mp 104 10081 1916
mp 9920 10077 10082
intro 10083
imp 3167 83
imp 8025 10085
spec 188 17 1916
spec 10086 5 10087
mp 7889 10088 1916
= 9176 1
= 9176 112
subst 226 1 0 1916 7828
refl 9165
law 10093
subst 10091 0 1 10092 10094
subst 10090 25 5 1916 10095
= 1 9176
subst 10097 9165 17 9167 10094
subst 3167 9165 5 10096 10098
mp 37 10089 10099
intro 10100
mp 191 10084 10101
mp 9916 1916 10102
intro 10103
gen 10104
mp 106 9912 10105
intro 10106
dne 10107
intro 10108
intro 10109
gen 10110
gen 10111
gen 10112
mp 622 9889 10113
intro 10114
imp 8381 8374
spec 312 17 1916
spec 10116 1 10117
+ 596 314
+ 9176 316
= 10119 10120
imp 10121 83
all 10122
imp 10123 83
imp 10124 83
all 10125
imp 10126 83
+ 564 562
+ 9165 565
= 10128 10129
imp 10130 83
all 10131
imp 10132 83
imp 10133 83
all 10134
imp 10135 83
= 643 8190
imp 10137 83
all 10138
imp 10139 83
imp 10140 83
all 10141
imp 10142 83
imp 10136 10143
+ 561 729
+ 564 731
= 10145 10146
imp 10147 83
all 10148
imp 10149 83
imp 10150 83
all 10151
imp 10152 83
imp 10153 7934
all 10154
+ 561 6990
+ 564 6992
= 10156 10157
imp 10158 83
all 10159
imp 10160 83
imp 10161 83
all 10162
imp 10163 83
= 8761 8946
imp 10165 83
all 10166
imp 10167 83
imp 10168 83
all 10169
imp 10170 83
imp 10164 10171
all 10172
all 10173
spec 586 17 1916
spec 10174 1 10175
spec 10155 0 10176
spec 10144 5 10177
+ 1922 562
= 10179 644
imp 10180 83
all 10181
imp 10182 83
imp 10183 83
all 10184
imp 10185 83
+ 5 0
= 1 9165
add0 5
law 10189
refl 10187
law 10191
subst 10188 10187 5 10190 10192
refl 8
law 10194
spec 9789 8 9800
mp 604 10196 1916
subst 9788 8 8 10195 10197
subst 10186 5 10187 10193 10198
mp 10127 10178 10199
mp 8078 10118 10200
intro 10201
mp 605 1916 10202
= 10119 326
imp 10204 83
all 10205
imp 10206 83
imp 10207 83
all 10208
imp 10209 83
+ 1922 565
= 8090 10211
imp 10212 83
all 10213
imp 10214 83
imp 10215 83
all 10216
imp 10217 83
imp 10186 10218
spec 9798 8 9799
spec 10219 5 10220
+ 126 0
+ 10222 565
= 8090 10223
imp 10224 83
all 10225
imp 10226 83
imp 10227 83
all 10228
imp 10229 83
imp 10143 10136
imp 7934 10153
all 10232
imp 10171 10164
all 10234
all 10235
spec 591 17 1916
spec 10236 1 10237
spec 10233 0 10238
spec 10231 5 10239
spec 8382 1 8383
mp 287 10241 1916
mp 8078 10240 10242
subst 10230 8 8 10195 10243
subst 10186 10187 5 10190 10244
mp 10210 10221 10245
intro 10246
mp 606 10203 10247
intro 10248
gen 10249
gen 10250
gen 10251
mp 612 10115 10252
intro 10253
= 315 8071
imp 10255 83
all 10256
imp 10257 83
imp 10258 83
all 10259
imp 10260 83
* 111 0
+ 17 10262
= 10263 299
imp 10264 83
all 10265
imp 10266 83
spec 10259 0 1916
= 9227 7846
spec 10265 1 1916
= 10263 1
= 147 1
* 1 17
+ 0 147
= 1 10274
= 10274 1
+ 0 10273
spec 3 10273 1916
= 10274 2
* 1 111
= 275 10280
spec 66 17 1916
spec 10281 1 10282
refl 7846
law 10284
subst 10279 70 10273 10283 10285
subst 10276 10277 10273 10278 10286
subst 10275 7846 10273 10287 10285
subst 10272 10273 7846 10288 10283
= 1 147
refl 70
law 10291
subst 10290 70 5 1916 10292
subst 475 70 7846 10289 10293
= 10263 25
mul0 17
law 10296
refl 9227
law 10298
subst 10295 8462 0 10297 10299
subst 10271 10187 5 10190 10300
subst 10271 5 7846 10294 10301
mp 10269 10270 10302
intro 10303
mp 10267 10268 10304
intro 10305
mp 10261 1916 10306
intro 10307
gen 10308
mp 309 1916 10309
intro 10310
dne 10311
intro 10312
gen 10313
gen 10314
mp 595 10254 10315
intro 10316
+ 7168 729
+ 7024 731
= 10318 10319
imp 10320 83
all 10321
imp 10322 83
imp 10323 83
all 10324
imp 10325 83
+ 126 728
+ 10327 6990
+ 9925 6992
= 10328 10329
imp 10330 83
all 10331
imp 10332 83
imp 10333 83
all 10334
imp 10335 83
= 7191 10319
imp 10337 83
all 10338
imp 10339 83
spec 10334 5 1916
spec 10338 1 1916
= 7191 1
= 1 7064
= 7064 1
subst 10345 7023 7019 7063 7072
subst 10344 566 7019 10346 7071
subst 7265 7019 566 10347 7270
subst 7276 574 575 1916 7278
subst 7262 7244 566 10348 10349
= 1 7261
subst 10351 7243 7123 7280 7278
subst 10343 7167 7123 7190 7195
subst 10343 7123 7243 10352 10353
subst 10343 7243 566 10350 10354
mp 567 10342 10355
intro 10356
mp 10340 10341 10357
intro 10358
mp 10336 1916 10359
intro 10360
gen 10361
mp 578 1916 10362
intro 10363
dne 10364
mp 10326 1916 10365
intro 10366
gen 10367
mp 581 1916 10368
intro 10369
dne 10370
intro 10371
gen 10372
gen 10373
gen 10374
gen 10375
mp 592 10317 10376
intro 10377
subst 10345 7019 7244 7271 10346
subst 10343 566 7244 10379 1916
= 1 7191
subst 10381 563 7123 10353 7194
subst 7262 7123 563 10382 7280
subst 7262 563 7244 10380 10383
mp 7245 7260 10384
mp 576 7242 10385
intro 10386
mp 7240 7241 10387
intro 10388
mp 7236 1916 10389
intro 10390
gen 10391
mp 569 1916 10392
intro 10393
dne 10394
mp 739 1916 10395
intro 10396
gen 10397
mp 572 1916 10398
intro 10399
dne 10400
intro 10401
gen 10402
gen 10403
gen 10404
gen 10405
mp 587 10378 10406
intro 10407
+ 147 1
= 10409 17
imp 10410 83
all 10411
imp 10412 83
= 112 147
imp 10414 83
all 10415
imp 10416 83
= 127 145
imp 10418 83
all 10419
imp 10420 83
= 146 5
imp 10422 83
all 10423
imp 10424 83
imp 10425 9744
imp 10421 10426
= 1029 17
imp 10428 83
all 10429
imp 10430 83
imp 107 9968
imp 10431 10432
all 10433
spec 124 17 1916
spec 10434 70 10435
spec 10427 5 10436
= 127 314
imp 10438 83
all 10439
imp 10440 83
imp 341 10441
spec 555 17 1916
spec 10442 1 10443
spec 8674 1 8675
spec 96 1 1916
mp 96 10445 10446
subst 190 0 1 1916 8454
mp 190 1916 10448
intro 10449
mp 7803 10447 10450
mp 341 10444 10451
mp 10417 10437 10452
imp 10272 10425
spec 109 70 1916
spec 10454 5 10455
mp 307 10456 1916
mp 10413 10453 10457
intro 10458
= 147 275
subst 10460 1 0 1916 10292
subst 10272 8462 0 10297 10461
subst 475 70 0 10462 10293
mp 382 1916 10463
intro 10464
mp 191 10459 10465
mp 116 1916 10466
intro 10467
gen 10468
mp 309 1916 10469
intro 10470
dne 10471
intro 10472
intro 10473
gen 10474
gen 10475
mp 560 10408 10476
intro 10477
* 17 51
+ 10479 1
= 10480 69
imp 10481 83
all 10482
imp 10483 83
= 25 10479
imp 10485 83
all 10486
imp 10487 83
* 111 51
= 112 10489
imp 10490 83
all 10491
imp 10492 83
+ 10489 1
= 10494 5
imp 10495 83
all 10496
imp 10497 83
imp 10498 120
imp 10493 10499
* 5 51
spec 9906 10501 9907
spec 10500 59 10502
= 5 10501
imp 475 120
spec 109 5 1916
spec 10505 10501 10506
= 1 10479
spec 53 5 1916
refl 10501
law 10510
subst 10508 10501 5 10509 10511
mp 10504 10507 10512
mp 10488 10503 10513
= 25 17
imp 10515 83
all 10516
imp 10517 83
= 10494 147
imp 10519 83
all 10520
imp 10521 83
imp 341 10522
imp 9960 10523
= 146 314
imp 10525 83
all 10526
imp 10527 83
imp 107 10528
imp 9964 10529
all 10530
= 1029 111
imp 10532 83
all 10533
imp 10534 83
+ 8513 1
= 10536 147
imp 10537 83
all 10538
imp 10539 83
imp 107 10540
imp 10535 10541
all 10542
all 10543
spec 156 5 1916
spec 10544 5 10545
spec 10531 51 10546
spec 10524 1 10547
spec 91 5 1916
mp 10518 10548 10549
mp 341 10550 1916
mp 10484 10514 10551
intro 10552
gen 10553
gen 10554
mp 556 10478 10555
intro 10556
= 367 126
imp 10558 83
imp 366 10559
imp 10560 83
imp 10561 83
all 10562
imp 10563 83
imp 10564 83
all 10565
imp 10566 83
imp 341 10567
spec 379 5 1916
spec 10568 1 10569
mp 341 10570 10451
imp 500 83
all 10572
imp 10573 83
imp 3135 3931
= 8144 433
imp 10576 83
all 10577
imp 10578 83
imp 10579 83
imp 391 10580
imp 10581 83
imp 8143 10582
imp 10583 83
imp 10575 10584
imp 10585 83
imp 10586 83
all 10587
imp 10588 83
spec 10587 1 1916
imp 397 10586
imp 692 3025
= 716 728
imp 10593 83
all 10594
imp 10595 83
imp 10596 83
imp 468 10597
imp 10598 83
imp 698 10599
imp 10600 83
imp 10592 10601
imp 10602 83
imp 473 10603
all 10604
= 367 728
imp 10606 83
imp 366 10607
imp 10608 83
imp 381 3183
= 489 1328
imp 10611 83
all 10612
imp 10613 83
imp 10614 83
imp 366 10615
imp 10616 83
imp 387 10617
imp 10618 83
imp 10610 10619
imp 10620 83
imp 10609 10621
all 10622
all 10623
spec 543 111 1916
spec 10624 17 10625
spec 10605 5 10626
spec 10591 1 10627
mp 371 10628 1916
mp 500 10590 10629
intro 10630
mp 10589 1916 10631
intro 10632
gen 10633
mp 373 1916 10634
intro 10635
dne 10636
mp 10574 1916 10637
intro 10638
gen 10639
mp 376 10571 10640
intro 10641
dne 10642
mp 547 1916 10643
intro 10644
= 5 5
imp 190 10646
+ 59 17
= 10648 17
imp 10649 83
all 10650
imp 10651 83
imp 10652 83
imp 185 10653
imp 10654 83
imp 341 10655
imp 10656 83
imp 10647 10657
imp 10658 83
spec 545 5 1916
intro 9145
mp 10647 1916 10661
spec 7804 1 7805
mp 341 10663 1916
mp 7802 10664 10092
intro 10665
dne 10666
intro 10667
mp 10656 10662 10668
intro 10669
mp 10659 10660 10670
intro 10671
mp 547 1916 10672
intro 10673
mp 191 10645 10674
intro 10675
dne 10676
gen 10677
gen 10678
mp 549 10557 10679
intro 10680
spec 7804 17 7805
= 218 167
imp 10683 83
all 10684
imp 10685 83
imp 185 341
imp 10686 10687
spec 8030 192 8031
spec 10688 17 10689
spec 8038 1 8039
mp 96 10691 10446
mp 222 10690 10692
mp 366 1916 1916
intro 10694
intro 10695
mp 370 1916 10696
intro 10697
dne 10698
mp 366 10693 10699
mp 387 10682 10700
subst 487 17 0 1916 3175
mp 8719 10701 10702
intro 10703
dne 10704
intro 10705
mp 488 1916 10706
mp 366 1916 10699
spec 491 5 1916
mp 368 1916 1916
intro 10710
intro 10711
mp 370 1916 10712
intro 10713
dne 10714
mp 368 10709 10715
intro 10716
mp 493 10708 10717
intro 10718
intro 10719
mp 497 10707 10720
intro 10721
intro 10722
gen 10723
gen 10724
gen 10725
gen 10726
mp 544 10681 10727
intro 10728
= 10409 126
imp 10730 83
imp 391 10731
imp 10732 83
imp 10733 83
all 10734
imp 10735 83
imp 387 10736
imp 10737 83
imp 8120 10738
imp 10739 83
imp 10740 83
all 10741
= 367 433
imp 10743 83
imp 366 10744
imp 10745 83
imp 10746 83
all 10747
imp 10748 83
imp 414 10749
imp 10750 83
imp 410 10751
imp 10752 83
imp 10753 83
all 10754
imp 10755 83
spec 422 17 1916
spec 10756 5 10757
= 315 8103
imp 10759 83
all 10760
imp 10761 83
imp 10762 83
all 10763
imp 10764 83
spec 10763 1 1916
+ 111 8462
= 9228 10767
spec 530 0 1916
= 298 1
+ 147 17
= 10771 1
+ 126 10262
= 1 10773
= 10773 1
= 10773 127
refl 10767
law 10777
subst 10776 8462 0 10297 10778
subst 10775 9176 111 9178 10779
subst 10774 10767 111 10780 10778
= 146 433
imp 10782 83
imp 468 10783
imp 10784 83
imp 10785 83
all 10786
imp 10787 83
imp 8143 10788
imp 10789 83
imp 8430 10790
imp 10791 83
imp 10586 10730
imp 10792 10793
imp 692 382
= 10536 728
imp 10796 83
imp 988 10797
imp 10798 83
imp 10799 83
all 10800
imp 10801 83
imp 698 10802
imp 10803 83
imp 10795 10804
imp 10805 83
imp 10603 470
imp 10806 10807
all 10808
= 393 1328
imp 10810 83
imp 391 10811
imp 10812 83
imp 10813 83
all 10814
imp 10815 83
imp 387 10816
imp 10817 83
imp 383 10818
imp 10819 83
imp 10621 10606
imp 10820 10821
all 10822
all 10823
spec 512 111 1916
spec 10824 17 10825
spec 10809 1 10826
spec 10794 5 10827
mp 10740 10828 1916
mp 764 10829 1916
subst 10772 111 10767 10781 10830
+ 10273 5
= 1 10771
= 10771 42
refl 516
law 10835
subst 10834 70 10273 10283 10836
subst 10833 516 10832 10837 10836
+ 5 10273
spec 15 5 1916
spec 9762 10273 10840
= 298 25
refl 9228
law 10843
subst 10842 70 10273 10283 10844
subst 10770 10839 10832 10841 10845
subst 10770 10832 516 10838 10846
subst 10770 516 10767 10831 10847
mp 10768 10769 10848
intro 10849
mp 532 10766 10850
intro 10851
mp 10765 1916 10852
intro 10853
gen 10854
mp 10742 10758 10855
intro 10856
dne 10857
intro 10858
gen 10859
gen 10860
gen 10861
mp 539 10729 10862
intro 10863
imp 3135 381
+ 459 1
= 10866 433
imp 10867 83
imp 468 10868
imp 10869 83
imp 10870 83
all 10871
imp 10872 83
imp 8143 10873
imp 10874 83
imp 10865 10875
imp 10876 83
imp 10586 397
imp 10877 10878
imp 8143 10879
imp 10603 473
imp 10806 10881
imp 698 10882
all 10883
imp 10621 10609
imp 10820 10885
imp 387 10886
all 10887
all 10888
spec 506 111 1916
spec 10889 17 10890
spec 10884 5 10891
spec 10880 1 10892
mp 387 10893 8726
mp 404 10894 1916
mp 500 10895 1916
mp 370 10896 10712
intro 10897
dne 10898
mp 368 1916 10899
intro 10900
+ 392 5
= 10902 1
spec 3 1 1916
= 10902 13
= 392 1
= 392 10273
refl 69
law 10908
subst 10907 17 0 1916 10909
subst 10906 675 0 9180 10910
refl 367
law 10912
subst 10905 69 0 10911 10913
subst 10903 2 1 10904 10914
subst 10903 1 111 8737 10915
mp 368 1916 10916
intro 10917
mp 8485 10901 10918
intro 10919
dne 10920
intro 10921
intro 10922
gen 10923
gen 10924
gen 10925
gen 10926
mp 513 10864 10927
intro 10928
mp 401 1916 1916
intro 10930
intro 10931
mp 403 1916 10932
intro 10933
dne 10934
mp 387 10935 1916
= 10902 126
imp 10937 83
imp 7893 10938
imp 10939 83
+ 2498 1
= 10941 728
imp 10942 83
imp 988 10943
imp 10944 83
= 5 17
imp 10946 83
imp 3167 10947
+ 459 5
= 10949 433
imp 10950 83
imp 702 10951
imp 10952 83
+ 2498 17
= 10954 728
imp 10955 83
imp 1572 10956
imp 10957 83
imp 8523 8571
imp 10958 10959
= 432 1328
imp 10961 83
all 10962
imp 10963 83
+ 2504 111
= 10965 1328
imp 10966 83
imp 10964 10967
imp 10968 83
= 433 5
imp 10970 10085
imp 10971 83
imp 8543 10972
imp 10969 10973
all 10974
+ 2489 17
= 10976 1034
imp 10977 83
imp 8553 10978
imp 10979 83
= 728 5
imp 10981 476
imp 10982 83
imp 8568 10983
imp 10980 10984
all 10985
all 10986
spec 8599 111 8615
spec 10987 5 10988
spec 10975 1 10989
spec 10960 17 10990
mp 10953 10991 1916
mp 8497 10992 1916
mp 10946 1916 1916
intro 10994
intro 10995
mp 10948 10993 10996
intro 10997
dne 10998
subst 10945 5 17 10999 1916
intro 11000
mp 8497 11001 8631
mp 464 1916 11002
intro 11003
gen 11004
mp 8490 1916 11005
intro 11006
dne 11007
intro 11008
mp 8491 11009 8645
intro 11010
mp 7893 11011 8653
intro 11012
mp 8143 8666 1916
mp 8494 11013 11014
intro 11015
mp 394 1916 1916
intro 11017
intro 11018
mp 396 1916 11019
intro 11020
dne 11021
mp 394 11016 11022
intro 11023
mp 391 1916 1916
intro 11025
intro 11026
mp 396 1916 11027
intro 11028
dne 11029
mp 391 11024 11030
intro 11031
mp 397 11032 1916
mp 10940 1916 11033
intro 11034
gen 11035
mp 399 10936 11036
intro 11037
dne 11038
intro 11039
intro 11040
intro 11041
gen 11042
gen 11043
gen 11044
gen 11045
mp 507 10929 11046
intro 11047
= 433 192
imp 11049 83
all 11050
spec 342 126 1916
spec 8027 126 8032
mp 8017 11053 8042
intro 8629
intro 11055
mp 463 1916 11056
intro 11057
dne 11058
mp 458 11054 11059
mp 698 11052 11060
= 126 17
imp 474 83
imp 11062 11063
imp 11064 83
= 432 6
imp 11066 83
all 11067
imp 11068 83
* 192 126
+ 11070 111
= 11071 728
imp 11072 83
imp 11069 11073
imp 11074 83
* 192 17
+ 11076 5
= 11077 728
imp 11078 83
imp 172 11079
imp 11080 83
= 112 433
imp 11082 83
all 11083
imp 11084 83
= 9331 5
imp 11086 83
all 11087
imp 11088 83
= 8 728
imp 11090 83
all 11091
imp 11092 83
imp 11093 3089
imp 11089 11094
spec 213 126 1916
spec 11095 17 11096
= 454 167
imp 11098 83
all 11099
imp 11100 83
* 6 111
+ 11102 17
= 11103 1328
+ 58 126
= 11105 1328
= 8 126
imp 11107 83
all 11108
imp 11109 83
imp 11106 11110
imp 11104 11111
imp 11101 11112
= 432 344
imp 11114 83
all 11115
imp 11116 83
+ 1056 111
= 11118 1034
* 167 1
+ 11120 433
= 11121 1034
imp 11122 203
imp 11119 11123
imp 11117 11124
all 11125
= 1079 431
imp 11127 83
all 11128
imp 11129 83
* 344 5
+ 11131 126
= 11132 950
+ 349 17
= 11134 950
imp 11135 203
imp 11133 11136
imp 11130 11137
all 11138
all 11139
= 440 1021
= 443 1021
imp 11142 203
imp 11141 11143
imp 438 11144
all 11145
all 11146
all 11147
= 440 1116
= 443 1116
imp 11150 203
imp 11149 11151
imp 438 11152
all 11153
all 11154
all 11155
all 11156
spec 452 728 1916
spec 11157 1 11158
spec 11148 5 11159
spec 11140 111 11160
spec 11126 17 11161
spec 11113 126 11162
mp 172 11163 1916
mp 11078 11164 1916
mp 11072 11165 1916
mp 10535 11097 11166
= 1079 167
imp 11168 83
all 11169
imp 11170 83
* 6 433
+ 11172 126
= 11173 1328
+ 58 17
= 11175 1328
imp 11176 11093
imp 11174 11177
imp 11171 11178
= 3204 344
imp 11180 83
all 11181
imp 11182 83
+ 1056 433
= 11184 1034
+ 11120 111
= 11186 1034
imp 11187 203
imp 11185 11188
imp 11183 11189
all 11190
= 3338 431
imp 11192 83
all 11193
imp 11194 83
+ 11131 728
= 11196 950
imp 11197 11136
imp 11195 11198
all 11199
all 11200
spec 11148 111 11159
spec 11201 5 11202
spec 11191 126 11203
spec 11179 17 11204
mp 11069 11205 1916
mp 11072 11206 1916
mp 11078 11207 1916
mp 11085 11167 11208
mp 11062 1916 11209
+ 11070 5
= 11071 11211
= 7046 42
imp 11213 11062
= 7135 13
imp 11215 10970
all 11216
spec 46 111 1916
spec 11217 5 11218
spec 11214 11070 11219
= 11173 1
= 11103 11175
subst 3025 126 17 11209 3097
refl 11077
law 11224
subst 11222 17 126 11223 11225
= 1 11103
subst 11227 11077 728 1916 11225
subst 2792 11077 11211 11226 11228
subst 11221 728 11211 11229 1916
mp 11212 11220 11230
mp 474 11210 11231
intro 11232
intro 11233
mp 11078 1916 1916
intro 11235
intro 11236
mp 11080 1916 11237
intro 11238
dne 11239
mp 11078 11234 11240
intro 11241
mp 172 1916 1916
intro 11243
intro 11244
mp 11080 1916 11245
intro 11246
dne 11247
mp 172 11242 11248
intro 11249
+ 10280 17
= 11251 1328
imp 11252 83
imp 9748 11253
imp 11254 83
subst 11255 433 192 1916 1916
mp 11081 11250 11256
intro 11257
mp 11072 1916 1916
intro 11259
intro 11260
mp 11074 1916 11261
intro 11262
dne 11263
mp 11072 11258 11264
intro 11265
mp 11069 1916 1916
intro 11267
intro 11268
mp 11074 1916 11269
intro 11270
dne 11271
mp 11069 11266 11272
intro 11273
= 1079 5
imp 11275 83
all 11276
imp 11277 83
+ 7018 126
= 11279 1328
imp 11280 83
imp 11278 11281
imp 11282 83
subst 11283 433 192 1916 1916
mp 11075 11274 11284
mp 11065 1916 11285
intro 11286
gen 11287
mp 11051 11061 11288
intro 11289
dne 11290
intro 11291
intro 11292
gen 11293
gen 11294
gen 11295
gen 11296
gen 11297
gen 11298
mp 486 11048 11299
intro 11300
* 434 17
+ 11302 126
s 11303
+ 11304 1
= 11305 11303
imp 11306 83
all 11307
imp 11308 83
spec 180 440 1916
+ 970 111
+ 11311 1
= 11312 11303
imp 11313 83
all 11314
imp 11315 83
= 11305 11311
imp 11317 83
all 11318
imp 11319 83
* 1152 111
+ 11321 433
s 11322
+ 11323 1
* 1152 17
+ 11325 126
= 11324 11326
imp 11327 83
all 11328
imp 11329 83
+ 11326 1
= 11331 5
imp 11332 83
all 11333
imp 11334 83
= 11324 5
imp 11336 83
all 11337
imp 11338 83
imp 11335 11339
imp 11330 11340
* 1780 126
+ 11342 728
s 11343
+ 11344 1
= 11345 17
imp 11346 83
all 11347
imp 11348 83
= 11345 5
imp 11350 83
all 11351
imp 11352 83
imp 107 11353
imp 11349 11354
all 11355
s 440
spec 124 11357 1916
spec 11356 443 11358
spec 11341 440 11359
+ 11302 434
+ 11361 1
= 11362 11311
imp 11363 83
all 11364
imp 11365 83
= 11305 11361
imp 11367 83
all 11368
imp 11369 83
+ 11321 1152
= 11324 11371
imp 11372 83
all 11373
imp 11374 83
+ 11371 1
= 11376 5
imp 11377 83
all 11378
imp 11379 83
imp 11380 11339
imp 11375 11381
+ 439 431
spec 11356 11383 11358
spec 11382 443 11384
+ 11302 431
+ 11386 1
= 11387 11361
imp 11388 83
all 11389
imp 11390 83
= 11305 11386
imp 11392 83
all 11393
imp 11394 83
+ 11321 434
= 11324 11396
imp 11397 83
all 11398
imp 11399 83
+ 11396 1
= 11401 5
imp 11402 83
all 11403
imp 11404 83
imp 11405 11339
imp 11400 11406
+ 439 344
spec 11356 11408 11358
spec 11407 11383 11409
= 11357 11408
= 11304 1
imp 11412 11339
spec 109 11357 1916
spec 11413 11408 11414
= 1 11386
addS 439 111
law 11417
refl 11408
law 11419
subst 11416 11408 11357 11418 11420
mp 11411 11415 11421
mp 11395 11410 11422
+ 11302 1
= 11424 11302
imp 11425 83
all 11426
imp 11427 83
+ 11321 1
= 11429 11321
imp 11430 83
all 11431
imp 11432 83
+ 11321 5
= 11401 11434
imp 11435 83
all 11436
imp 11437 83
imp 11278 11438
imp 11433 11439
+ 11342 1
= 11441 11342
imp 11442 83
all 11443
imp 11444 83
+ 11342 17
+ 11446 1
+ 11342 5
= 11447 11448
imp 11449 83
all 11450
imp 11451 83
imp 107 11452
imp 11445 11453
all 11454
* 1695 433
+ 11456 1
= 11457 111
imp 11458 83
all 11459
imp 11460 83
+ 11456 17
+ 11462 1
= 11463 134
imp 11464 83
all 11465
imp 11466 83
imp 107 11467
imp 11461 11468
all 11469
all 11470
spec 143 439 1916
spec 11471 439 11472
spec 11455 344 11473
spec 11440 431 11474
spec 91 439 1916
mp 11428 11475 11476
mp 438 11477 1916
mp 11391 11423 11478
mp 11370 11385 11479
+ 970 1
= 11481 11311
imp 11482 83
all 11483
imp 11484 83
= 11362 970
imp 11486 83
all 11487
imp 11488 83
= 11376 11325
imp 11490 83
all 11491
imp 11492 83
+ 11325 1
= 11494 5
imp 11495 83
all 11496
imp 11497 83
imp 11498 11380
imp 11493 11499
+ 11342 1780
+ 11501 1
= 11502 17
imp 11503 83
all 11504
imp 11505 83
= 11502 5
imp 11507 83
all 11508
imp 11509 83
imp 107 11510
imp 11506 11511
all 11512
spec 124 11383 1916
spec 11513 442 11514
spec 11500 443 11515
* 434 167
+ 11517 1
= 11518 970
imp 11519 83
all 11520
imp 11521 83
= 11362 11517
imp 11523 83
all 11524
imp 11525 83
* 1152 344
= 11376 11527
imp 11528 83
all 11529
imp 11530 83
+ 11527 1
= 11532 5
imp 11533 83
all 11534
imp 11535 83
imp 11536 11380
imp 11531 11537
* 431 6
spec 11513 11539 11514
spec 11538 442 11540
= 11383 11539
= 11361 1
imp 11543 11380
spec 109 11383 1916
spec 11544 11539 11545
= 1 11517
mulS 431 5
law 11548
refl 11539
law 11550
subst 11547 11539 11383 11549 11551
mp 11542 11546 11552
mp 11526 11541 11553
= 1079 434
imp 11555 83
all 11556
imp 11557 83
= 3204 1152
imp 11559 83
all 11560
imp 11561 83
= 11532 1153
imp 11563 83
all 11564
imp 11565 83
imp 9748 11566
imp 11562 11567
= 3338 1780
imp 11569 83
all 11570
imp 11571 83
* 1780 17
+ 11573 1
= 11574 4499
imp 11575 83
all 11576
imp 11577 83
imp 107 11578
imp 11572 11579
all 11580
= 1796 111
imp 11582 83
all 11583
imp 11584 83
* 1695 17
+ 11586 1
= 11587 147
imp 11588 83
all 11589
imp 11590 83
imp 107 11591
imp 11585 11592
all 11593
all 11594
spec 156 431 1916
spec 11595 431 11596
spec 11581 6 11597
spec 11568 1 11598
spec 91 431 1916
mp 11558 11599 11600
mp 185 11601 1916
mp 11522 11554 11602
mp 11489 11516 11603
= 443 443
spec 11483 17 1916
refl 443
law 11607
mp 11605 11606 11608
intro 11609
mp 11485 11604 11610
mp 11366 11480 11611
mp 11320 11360 11612
= 443 440
= 11311 1
imp 11615 11335
spec 109 443 1916
spec 11616 440 11617
= 1 11303
refl 440
law 11620
subst 11619 440 433 1916 11621
subst 11615 433 440 11622 1916
mp 11614 11618 11623
mp 11316 11613 11624
mp 11309 11310 11625
intro 11626
imp 203 83
spec 429 1 1916
spec 428 5 11629
mp 11628 11630 1916
mp 185 11627 11631
intro 11632
dne 11633
intro 11634
intro 11635
intro 11636
gen 11637
gen 11638
gen 11639
gen 11640
gen 11641
gen 11642
mp 453 11301 11643
intro 11644
imp 226 83
spec 209 1 1916
spec 208 5 11647
imp 9873 9713
spec 205 5 1916
spec 11649 1 11650
mp 199 11651 1916
mp 203 11648 11652
spec 10505 1 10506
subst 226 1 5 1916 7828
mp 103 11654 11655
mp 107 1916 11656
intro 11657
mp 11646 11653 11658
intro 11659
gen 11660
gen 11661
mp 430 11645 11662
intro 11663
imp 10742 83
imp 473 83
all 11666
imp 11667 83
imp 8143 11668
imp 11669 83
imp 8139 11670
imp 11671 83
imp 11672 83
all 11673
imp 11674 83
spec 11673 5 1916
imp 397 10877
imp 473 10806
all 11678
imp 10609 10820
all 11680
all 11681
spec 408 111 1916
spec 11682 17 11683
spec 11679 5 11684
spec 11677 1 11685
mp 371 11686 1916
mp 404 11676 11687
intro 11688
mp 11675 1916 11689
intro 11690
gen 11691
mp 373 1916 11692
intro 11693
dne 11694
mp 11665 1916 11695
intro 11696
gen 11697
mp 376 10571 11698
intro 11699
dne 11700
mp 421 1916 11701
intro 11702
imp 190 8403
+ 8458 1
= 11705 17
imp 11706 83
imp 427 11707
imp 11708 83
imp 11709 83
all 11710
imp 11711 83
imp 341 11712
imp 11713 83
imp 11704 11714
imp 11715 83
spec 419 0 1916
mp 11704 1916 8455
mp 11713 11718 10668
intro 11719
mp 11716 11717 11720
intro 11721
mp 421 1916 11722
intro 11723
mp 191 11703 11724
intro 11725
dne 11726
gen 11727
gen 11728
mp 423 11664 11729
intro 11730
mp 383 1916 10706
spec 398 1 1916
mp 371 11733 1916
intro 11734
intro 11735
mp 401 11732 11736
intro 11737
intro 11738
gen 11739
gen 11740
gen 11741
gen 11742
mp 409 11731 11743
intro 11744
spec 342 1 1916
mp 341 11746 1916
imp 10736 83
all 11748
imp 11749 83
imp 10749 83
all 11751
imp 11752 83
subst 514 5 192 1916 9145
= 7 167
imp 11755 83
all 11756
imp 11757 83
+ 11120 5
= 11759 126
imp 11760 83
all 11761
imp 11762 83
imp 11763 83
imp 11758 11764
imp 11765 83
imp 11766 83
all 11767
spec 361 1 1916
spec 360 17 11769
= 7 431
imp 11771 83
all 11772
imp 11773 83
+ 11131 1
= 11775 433
imp 11776 83
imp 11774 11777
imp 11778 83
imp 11779 83
all 11780
imp 11781 83
imp 11782 83
all 11783
imp 11784 83
= 7 434
imp 11786 83
all 11787
imp 11788 83
+ 439 1
= 11790 728
imp 11791 83
imp 11789 11792
imp 11793 83
imp 11794 83
all 11795
imp 11796 83
imp 11797 83
all 11798
imp 11799 83
spec 11798 1 1916
= 168 344
imp 11802 83
all 11803
imp 11804 83
imp 11805 11761
imp 11806 83
spec 11780 5 1916
mp 11805 1916 1916
mp 11760 11809 1916
intro 11810
mp 11807 11808 11811
intro 11812
mp 11782 11801 11813
intro 11814
mp 11800 1916 11815
intro 11816
gen 11817
mp 11762 1916 11818
intro 11819
dne 11820
intro 11821
mp 11763 1916 1916
intro 11823
intro 11824
mp 11765 1916 11825
intro 11826
dne 11827
mp 11763 11822 11828
intro 11829
mp 11758 1916 1916
intro 11831
intro 11832
mp 11765 1916 11833
intro 11834
dne 11835
mp 11758 11830 11836
intro 11837
mp 11766 11838 1916
mp 11785 1916 11839
intro 11840
gen 11841
mp 11768 11770 11842
intro 11843
dne 11844
subst 11753 192 5 11754 11845
mp 11750 1916 11846
intro 11847
gen 11848
mp 195 11747 11849
intro 11850
dne 11851
intro 11852
gen 11853
gen 11854
mp 380 11745 11855
intro 11856
= 350 167
imp 11858 83
all 11859
imp 11860 83
imp 11861 83
imp 348 11862
imp 11863 83
imp 11864 83
all 11865
imp 11866 83
imp 360 11867
all 11868
= 11759 0
imp 11870 83
all 11871
imp 11872 83
imp 11873 83
imp 11758 11874
imp 11875 83
imp 11876 83
all 11877
imp 11878 83
ind 360
+ 58 0
= 11881 0
imp 11882 83
all 11883
imp 11884 83
imp 11885 83
imp 222 11886
imp 11887 83
spec 11877 0 1916
spec 222 1 1916
mp 222 1916 11890
* 192 0
+ 11892 0
= 11893 0
spec 11883 0 1916
* 6 0
+ 11896 0
= 11897 1
mul0 192
law 11899
add0 11892
law 11901
subst 11898 11892 0 11900 11902
mp 11894 11895 11903
intro 11904
mp 11885 11891 11905
intro 11906
mp 11888 11889 11907
intro 11908
mp 11879 11880 11909
+ 442 5
= 11911 344
imp 11912 83
all 11913
imp 11914 83
imp 11915 83
imp 11774 11916
imp 11917 83
imp 11918 83
all 11919
imp 11920 83
mp 354 1916 1916
intro 11922
intro 11923
mp 356 1916 11924
intro 11925
dne 11926
* 434 1
+ 11928 5
= 11929 431
imp 11930 83
all 11931
imp 11932 83
imp 11933 83
imp 11789 11934
imp 11935 83
imp 11936 83
all 11937
imp 11938 83
= 6 344
imp 11940 83
+ 1059 1
= 11942 431
imp 11943 83
all 11944
imp 11945 83
+ 442 167
= 11947 344
imp 11948 83
all 11949
imp 11950 83
imp 11951 83
imp 11946 11952
imp 11953 83
spec 11937 6 1916
= 168 431
imp 11956 83
all 11957
imp 11958 83
= 167 1
imp 11960 83
+ 1225 1
= 11962 5
imp 11963 83
all 11964
imp 11965 83
imp 11961 11966
imp 9748 11967
spec 209 6 1916
spec 11968 344 11969
mp 11959 11970 1916
mp 11941 11971 1916
mp 11946 1916 11972
+ 349 6
= 11974 167
spec 11949 1 1916
+ 439 167
= 11977 1
s 350
+ 439 17
s 11980
= 11981 192
refl 11979
law 11983
subst 11982 350 17 1916 11984
addS 349 5
law 11986
subst 11978 11979 167 11985 11987
mp 11975 11976 11988
intro 11989
mp 11951 11973 11990
intro 11991
mp 11954 11955 11992
intro 11993
mp 11939 1916 11994
intro 11995
+ 442 0
= 11997 344
imp 11998 83
all 11999
imp 12000 83
imp 12001 83
imp 8021 12002
imp 12003 83
spec 11937 0 1916
spec 222 111 1916
mp 8021 1916 12006
* 344 192
+ 12008 0
= 12009 167
spec 11999 192 1916
+ 11539 0
= 12012 1
+ 349 344
= 11383 1
+ 64 1
+ 64 167
= 12016 12017
= 1 431
= 1 167
refl 6
law 12021
subst 12020 6 344 1916 12022
refl 344
law 12024
subst 12019 344 6 12023 12025
+ 58 6
refl 12027
law 12028
subst 12018 6 344 12026 12029
subst 12015 11974 167 11988 12030
mulS 344 1
law 12032
add0 12008
law 12034
subst 12013 12008 12014 12033 12035
subst 12013 12014 167 12031 12036
mp 12010 12011 12037
intro 12038
mp 12001 12007 12039
intro 12040
mp 12004 12005 12041
intro 12042
mp 11939 1916 12043
intro 12044
mp 11941 11996 12045
intro 12046
dne 12047
mp 11939 1916 12048
intro 12049
gen 12050
mp 353 11927 12051
intro 12052
dne 12053
intro 12054
mp 348 1916 1916
intro 12056
intro 12057
mp 356 1916 12058
intro 12059
dne 12060
mp 348 12055 12061
mp 11921 1916 12062
intro 12063
gen 12064
mp 359 1916 12065
intro 12066
dne 12067
intro 12068
gen 12069
mp 11869 11910 12070
gen 12071
mp 362 11857 12072
intro 12073
spec 197 1 1916
mp 191 12075 10666
intro 12076
gen 12077
mp 343 12074 12078
intro 12079
= 643 9781
imp 12081 83
all 12082
imp 12083 83
imp 12084 83
all 12085
imp 12086 83
= 7015 8796
imp 12088 83
all 12089
imp 12090 83
imp 12091 83
all 12092
imp 12093 83
spec 12092 1 1916
= 317 315
spec 12082 5 1916
+ 126 8513
= 1 12098
refl 315
law 12100
subst 12099 315 317 1916 12101
mp 12096 12097 12102
intro 12103
mp 12084 12095 12104
intro 12105
mp 12094 1916 12106
intro 12107
gen 12108
mp 320 1916 12109
intro 12110
dne 12111
mp 12087 1916 12112
intro 12113
gen 12114
mp 323 1916 12115
intro 12116
dne 12117
intro 12118
gen 12119
gen 12120
gen 12121
mp 337 12080 12122
intro 12123
= 316 111
imp 12125 83
all 12126
imp 12127 83
+ 111 145
= 316 12129
imp 12130 83
all 12131
imp 12132 83
= 316 145
imp 12134 83
all 12135
imp 12136 83
= 565 1917
imp 12138 83
all 12139
imp 12140 83
= 565 126
imp 12142 83
all 12143
imp 12144 83
imp 12141 12145
imp 10011 12146
= 731 18
imp 12148 83
all 12149
imp 12150 83
= 731 17
imp 12152 83
all 12153
imp 12154 83
imp 12151 12155
imp 10052 12156
all 12157
spec 296 111 1916
spec 12158 17 12159
spec 12147 147 12160
= 147 147
spec 12135 5 1916
refl 147
law 12164
mp 12162 12163 12165
intro 12166
mp 12137 12161 12167
= 275 298
spec 12131 1 1916
= 314 1
= 1 12129
refl 298
law 12173
subst 12172 298 299 1916 12174
+ 0 314
= 1 12176
= 12176 1
+ 0 10280
spec 3 10280 1916
= 12176 2
* 1 126
= 316 12182
spec 66 111 1916
spec 12183 1 12184
refl 299
law 12186
subst 12181 275 10280 12185 12187
subst 12178 12179 10280 12180 12188
subst 12177 299 10280 12189 12187
subst 12171 10280 299 12190 12185
subst 12171 299 298 12175 12191
mp 12169 12170 12192
intro 12193
mp 12133 12168 12194
mp 12128 1916 12195
intro 12196
gen 12197
mp 302 1916 12198
intro 12199
dne 12200
mp 279 1916 12201
intro 12202
gen 12203
mp 305 1916 12204
intro 12205
dne 12206
intro 12207
gen 12208
gen 12209
mp 313 12124 12210
intro 12211
= 275 9810
imp 12213 83
all 12214
imp 12215 83
= 316 17
imp 12217 83
all 12218
imp 12219 83
= 316 18
imp 12221 83
all 12222
imp 12223 83
imp 12224 8374
imp 12220 12225
= 565 17
imp 12227 83
all 12228
imp 12229 83
= 565 18
imp 12231 83
all 12232
imp 12233 83
imp 12234 10011
imp 12230 12235
all 12236
spec 291 17 1916
spec 12237 1 12238
spec 12226 5 12239
mp 287 12240 1916
spec 9762 1 10840
subst 8374 8 13 12242 1916
mp 12216 12241 12243
intro 12244
intro 12245
gen 12246
gen 12247
gen 12248
mp 297 12212 12249
intro 12250
= 316 596
imp 12252 83
all 12253
= 565 111
imp 12255 83
all 12256
imp 12257 83
+ 1922 1
= 12259 126
imp 12260 83
all 12261
imp 12262 83
spec 86 126 1916
subst 10052 0 17 10702 12264
intro 12265
= 112 0
imp 12267 83
all 12268
imp 12269 83
spec 273 17 1916
+ 0 126
= 7053 12272
imp 12273 83
all 12274
imp 12275 83
+ 0 5
= 7056 12277
imp 12278 83
all 12279
imp 12280 83
= 127 0
imp 12282 83
all 12283
imp 12284 83
imp 12281 12285
+ 9980 1
= 12287 18
imp 12288 83
all 12289
imp 12290 83
imp 12291 10431
all 12292
spec 165 17 1916
spec 12293 0 12294
spec 12286 111 12295
= 12259 12272
imp 12297 83
all 12298
imp 12299 83
= 7053 1922
imp 12301 83
all 12302
imp 12303 83
= 9926 2024
imp 12305 83
all 12306
imp 12307 83
+ 2024 1
= 12309 5
imp 12310 83
all 12311
imp 12312 83
imp 12313 9938
imp 12308 12314
+ 0 111
spec 9953 596 9954
spec 12315 12316 12317
= 564 596
= 7024 1
imp 12320 9938
spec 109 564 1916
spec 12321 596 12322
= 1 1922
refl 596
law 12325
subst 12324 596 564 7075 12326
mp 12319 12323 12327
mp 12304 12318 12328
= 127 12272
imp 12330 83
all 12331
imp 12332 83
= 12309 433
imp 12334 83
all 12335
imp 12336 83
imp 9968 12313
imp 12337 12338
+ 2029 1
= 12340 17
imp 12341 83
all 12342
imp 12343 83
= 12340 5
imp 12345 83
all 12346
imp 12347 83
imp 107 12348
imp 12344 12349
all 12350
spec 124 596 1916
spec 12351 111 12352
spec 12339 12316 12353
mp 12263 12354 1916
= 111 12316
imp 4070 9968
spec 109 111 1916
spec 12357 12316 12358
= 1 12272
spec 3 111 1916
refl 12316
law 12362
subst 12360 12316 111 12361 12363
mp 12356 12359 12364
mp 12333 12355 12365
mp 12300 12329 12366
mp 12276 12296 12367
mp 12270 12271 12368
mp 381 12266 12369
intro 12370
= 8519 126
imp 12372 83
all 12373
imp 12374 83
= 12259 562
imp 12376 83
all 12377
imp 12378 83
= 12309 7001
imp 12380 83
all 12381
imp 12382 83
+ 7001 1
= 12384 5
imp 12385 83
all 12386
imp 12387 83
imp 12388 12313
imp 12383 12389
spec 12351 316 12352
spec 12390 111 12391
= 596 316
= 1922 1
imp 12394 12313
spec 109 596 1916
spec 12395 316 12396
= 1 562
refl 316
law 12399
subst 12398 316 596 1916 12400
mp 12393 12397 12401
mp 12379 12392 12402
= 10536 126
imp 12404 83
all 12405
imp 12406 83
= 8519 8513
imp 12408 83
all 12409
imp 12410 83
= 12384 8533
imp 12412 83
all 12413
imp 12414 83
+ 8533 1
= 12416 5
imp 12417 83
all 12418
imp 12419 83
imp 12420 12388
imp 12415 12421
+ 7251 1
= 12423 17
imp 12424 83
all 12425
imp 12426 83
= 12423 5
imp 12428 83
all 12429
imp 12430 83
imp 107 12431
imp 12427 12432
all 12433
spec 124 316 1916
spec 12434 314 12435
spec 12422 111 12436
= 9331 728
imp 12438 83
all 12439
imp 12440 83
= 12384 729
imp 12442 83
all 12443
imp 12444 83
imp 107 12445
imp 12441 12446
= 1802 1328
imp 12448 83
all 12449
imp 12450 83
+ 9290 1
= 12452 6990
imp 12453 83
all 12454
imp 12455 83
imp 107 12456
imp 12451 12457
all 12458
= 4618 111
imp 12460 83
all 12461
imp 12462 83
+ 9287 1
= 12464 147
imp 12465 83
all 12466
imp 12467 83
imp 107 12468
imp 12463 12469
all 12470
all 12471
spec 156 126 1916
spec 12472 126 12473
spec 12459 1 12474
spec 12447 5 12475
spec 91 126 1916
mp 9978 12476 12477
mp 203 12478 11652
mp 12411 12437 12479
= 314 111
= 8513 1
imp 12482 12420
spec 109 314 1916
spec 12483 111 12484
mp 12481 12485 1916
mp 12407 12480 12486
mp 12375 12403 12487
mp 12263 12371 12488
mp 12258 1916 12489
intro 12490
= 731 126
imp 12492 83
all 12493
imp 12494 83
spec 12493 1 1916
= 9781 1922
= 7073 7046
= 729 126
imp 12498 12499
+ 1 9290
= 12501 13
= 9290 5
imp 12502 12503
all 12504
spec 46 565 1916
spec 12505 111 12506
spec 12500 126 12507
= 730 1
+ 8513 565
+ 8533 729
= 12511 1
* 433 25
* 728 134
= 12514 1
= 12514 731
refl 12513
law 12517
subst 12516 25 5 1916 12518
subst 12515 562 1922 1916 12519
= 1 12514
* 728 112
+ 8533 731
= 12522 12523
* 1328 8
+ 6990 6992
= 12525 12526
all 12527
spec 74 433 1916
spec 12528 17 12529
spec 12524 1 12530
subst 12521 12513 12510 12531 12518
subst 12512 12513 1922 12520 12532
= 730 7073
= 1 8533
refl 8513
law 12536
subst 12535 8513 126 1916 12537
refl 9781
law 12539
subst 12534 126 8513 12538 12540
subst 12509 12510 1922 12533 12541
mp 12497 12508 12542
mp 12255 12496 12543
intro 12544
mp 12495 1916 12545
intro 12546
gen 12547
mp 106 1916 12548
intro 12549
dne 12550
mp 12258 1916 12551
intro 12552
mp 199 12491 12553
intro 12554
dne 12555
mp 12258 1916 12556
intro 12557
gen 12558
mp 12254 1916 12559
intro 12560
dne 12561
mp 12220 1916 12562
intro 12563
gen 12564
mp 278 1916 12565
intro 12566
dne 12567
intro 12568
intro 12569
gen 12570
gen 12571
gen 12572
mp 292 12251 12573
intro 12574
spec 213 1 1916
spec 212 0 12576
mp 272 12577 1916
mp 96 12578 10446
intro 12579
gen 12580
mp 274 12575 12581
intro 12582
spec 7348 1 1916
= 848 1
subst 514 5 254 1916 9145
* 4662 5
= 12587 1
+ 955 955
= 12589 1
+ 1 55
+ 5 955
= 12592 8
spec 56 1 1916
refl 12591
law 12595
subst 12593 55 1 12594 12596
+ 1 955
= 12589 12598
refl 4684
law 12600
subst 12599 55 1 12594 12601
subst 12590 12591 254 12597 12602
spec 4685 1 4692
subst 12588 4684 254 12603 12604
= 848 64
refl 236
law 12607
subst 12606 224 4662 4712 12608
subst 12585 4683 254 12605 12609
subst 12585 254 5 12586 12610
mp 259 12584 12611
intro 12612
mp 7350 1916 12613
intro 12614
gen 12615
mp 257 1916 12616
intro 12617
dne 12618
intro 12619
mp 263 1916 12620
spec 859 1 1916
= 1 848
subst 12623 236 5 1916 12608
subst 475 236 254 12610 12624
mp 255 12622 12625
intro 12626
mp 861 1916 12627
intro 12628
gen 12629
mp 261 1916 12630
intro 12631
dne 12632
intro 12633
mp 264 12621 12634
intro 12635
gen 12636
mp 268 12583 12637
intro 12638
= 8 51
imp 12640 83
all 12641
imp 12642 83
spec 212 51 12576
spec 216 1 1916
spec 215 51 12645
mp 245 1916 1916
intro 12647
intro 12648
mp 247 1916 12649
intro 12650
dne 12651
spec 222 51 1916
mp 231 12652 12653
mp 235 1916 1916
intro 12655
intro 12656
mp 243 12654 12657
intro 12658
dne 12659
mp 235 12646 12660
mp 12643 12644 12661
mp 341 12662 10451
intro 12663
intro 12664
gen 12665
gen 12666
mp 253 12639 12667
intro 12668
gen 10692
mp 223 12669 12670
intro 12671
+ 17 51
+ 12673 1
= 12674 904
imp 12675 83
all 12676
imp 12677 83
= 7056 18
imp 12679 83
all 12680
imp 12681 83
imp 12682 9903
all 12683
spec 165 5 1916
spec 12684 1 12685
spec 163 51 12686
= 168 904
imp 12688 83
all 12689
imp 12690 83
= 12674 167
imp 12692 83
all 12693
imp 12694 83
+ 111 51
+ 12696 1
= 12697 344
imp 12698 83
all 12699
imp 12700 83
= 12697 5
imp 12702 83
all 12703
imp 12704 83
imp 9748 12705
imp 12701 12706
+ 1 51
+ 126 51
+ 12709 1
= 12710 17
imp 12711 83
all 12712
imp 12713 83
= 12710 5
imp 12715 83
all 12716
imp 12717 83
imp 107 12718
imp 12714 12719
all 12720
spec 124 904 1916
spec 12721 6 12722
spec 12707 12708 12723
= 904 6
= 12673 1
imp 12726 12705
spec 109 904 1916
spec 12727 6 12728
spec 9762 51 10840
= 1 12673
s 10187
s 9165
= 12733 192
refl 12732
law 12735
subst 12734 10187 5 10190 12736
addS 5 0
law 12738
subst 12726 12732 6 12737 12739
refl 904
law 12741
subst 12731 904 6 12740 12742
subst 11960 904 4686 12730 12743
subst 12020 6 4686 12744 12022
subst 12726 4686 6 12745 12730
mp 12725 12729 12746
mp 12695 12724 12747
= 7 904
imp 12749 83
all 12750
imp 12751 83
imp 185 9748
imp 11101 12753
spec 9757 192 9758
spec 12754 12708 12755
mp 172 12756 1916
= 192 12708
= 6 1
imp 12759 185
spec 109 192 1916
spec 12760 12708 12761
= 1 904
spec 15 1 1916
spec 14 51 12764
refl 12708
law 12766
subst 12763 12708 218 12765 12767
= 904 1
s 7736
= 12732 192
add0 1
law 12772
refl 12770
law 12774
subst 12771 7736 1 12773 12775
addS 1 0
law 12777
subst 12769 12770 192 12776 12778
subst 12763 12708 192 12779 12767
subst 12759 12708 218 12765 12780
subst 12759 218 12708 12768 12781
mp 12758 12762 12782
mp 12752 12757 12783
mp 12691 12748 12784
mp 12678 12687 12785
intro 12786
gen 12787
gen 12788
mp 217 12672 12789
intro 12790
spec 9757 1 9758
spec 9812 5 12792
imp 476 9748
imp 120 12794
spec 209 5 1916
spec 12795 1 12796
mp 107 12797 1916
mp 186 12798 1916
mp 185 12793 12799
mp 203 12800 1916
mp 9837 9838 12801
intro 12802
dne 12803
intro 12804
intro 12805
gen 12806
gen 12807
mp 214 12791 12808
intro 12809
mp 191 12075 1916
spec 1427 1 1916
+ 431 5
= 12813 1
= 1 132
refl 134
law 12816
subst 12815 134 17 1916 12817
subst 487 17 134 12818 3175
= 12813 127
+ 51 7104
+ 111 192
+ 126 6
= 1 12823
= 12823 1
+ 111 218
+ 126 4686
= 12827 1
+ 51 112
+ 51 1917
= 12830 218
spec 7047 1 7048
refl 12829
law 12833
subst 12831 112 7104 12832 12834
+ 126 218
+ 51 127
= 12836 12837
+ 433 8
+ 5 1029
= 12839 12840
all 12841
spec 34 111 1916
spec 12842 51 12843
spec 12838 1 12844
subst 12828 12829 12821 12835 12845
= 12823 127
refl 12822
law 12848
subst 12847 192 218 12781 12849
subst 12825 12826 12821 12846 12850
subst 12824 12822 12821 12851 12849
+ 1686 1
+ 51 126
+ 12854 5
= 12855 1
+ 12854 1
= 12857 12837
+ 4686 1
+ 51 8
= 12859 12860
all 12861
spec 23 51 1916
spec 12862 111 12863
spec 12858 1 12864
subst 12856 12829 12821 12835 12865
= 12813 13
= 431 1
spec 7047 51 7048
= 1 12709
= 12709 1
s 9176
s 10222
= 12873 192
refl 12872
law 12875
subst 12874 9176 111 9178 12876
addS 111 0
law 12878
subst 12871 12872 344 12877 12879
refl 12696
law 12881
subst 12870 12696 344 12880 12882
subst 12868 12696 1686 12869 12883
refl 454
law 12885
subst 12867 344 1686 12884 12886
subst 12814 12853 12821 12866 12887
subst 12814 12821 12822 12852 12888
subst 12820 192 5 11754 12889
subst 12814 134 17 12819 12890
mp 7886 12812 12891
intro 12892
mp 1429 1916 12893
intro 12894
gen 12895
mp 195 12811 12896
intro 12897
dne 12898
mp 7889 1916 12899
intro 12900
= 111 112
subst 12902 0 1 10092 10098
subst 3167 25 5 1916 12903
mp 37 1916 12904
intro 12905
dne 12906
mp 7889 1916 12907
intro 12908
mp 191 12901 12909
intro 12910
dne 12911
mp 7889 1916 12912
intro 12913
gen 12914
mp 106 1916 12915
intro 12916
dne 12917
intro 12918
intro 12919
gen 12920
gen 12921
mp 210 12810 12922
intro 12923
imp 185 83
= 8 167
imp 12926 83
all 12927
imp 12928 83
imp 12925 12929
all 12930
imp 205 12931
all 12932
imp 96 83
imp 12934 272
all 12935
ind 205
mp 96 1916 10446
intro 12938
dne 12939
intro 12940
gen 12941
mp 12936 12937 12942
= 25 344
imp 12944 83
all 12945
imp 12946 83
= 8 431
imp 12948 83
all 12949
imp 12950 83
spec 174 1 1916
spec 173 17 12952
imp 9744 83
imp 12954 11110
spec 12955 1 1916
imp 9744 11069
spec 174 17 1916
spec 12957 1 12958
mp 120 12959 1916
subst 8025 192 5 11754 12960
mp 7889 1916 12961
intro 12962
mp 9873 12956 12963
mp 9713 12953 12964
subst 12951 192 5 11754 12965
mp 12947 1916 12966
intro 12967
gen 12968
mp 195 12811 12969
intro 12970
dne 12971
mp 12929 1916 12972
intro 12973
= 8 344
imp 12975 83
all 12976
imp 12977 83
spec 96 6 1916
subst 12978 0 1 10092 12979
mp 12929 1916 12980
intro 12981
mp 191 12974 12982
intro 12983
dne 12984
intro 12985
gen 12986
intro 12987
gen 12988
mp 12933 12943 12989
mp 206 12924 12990
intro 12991
= 192 0
imp 12993 83
= 6 192
imp 12995 83
all 12996
imp 12997 83
imp 12994 12998
imp 197 12999
all 13000
imp 8403 83
= 0 192
imp 13003 83
all 13004
imp 13005 83
imp 13002 13006
ind 197
mp 8403 1916 8454
intro 13009
dne 13010
intro 13011
mp 13007 13008 13012
= 192 192
spec 12996 1 1916
refl 192
law 13016
mp 13014 13015 13017
intro 13018
intro 13019
intro 13020
gen 13021
mp 13001 13013 13022
mp 198 12992 13023
intro 13024
mp 185 12793 1916
spec 109 1 1916
spec 108 5 13027
mp 226 13028 9146
mp 203 13026 13029
mp 9837 9838 13030
intro 13031
intro 13032
gen 13033
gen 13034
mp 189 13025 13035
intro 13036
nz 1
law 13038
+ 5 192
= 13040 10187
+ 1 6
= 13042 7736
= 6 0
imp 13043 13044
+ 1 167
= 13046 13
= 167 5
imp 13047 13048
all 13049
spec 46 192 1916
spec 13050 0 13051
spec 13045 5 13052
+ 17 6
= 13054 1
+ 167 5
= 13056 1
subst 13057 5 10187 10193 1916
+ 51 13
= 1 13056
+ 51 17
+ 13061 5
= 13062 1
+ 51 18
= 13064 218
refl 12860
law 13066
subst 13065 8 13 12242 13067
+ 13061 1
+ 51 25
= 13069 13070
spec 12862 5 12863
spec 13071 1 13072
subst 13063 12860 13059 13068 13073
= 13056 13
refl 7
law 13076
subst 13075 6 4686 12744 13077
subst 13057 12859 13059 13074 13078
subst 13060 7 13059 13079 13077
+ 5 218
+ 17 4686
= 13082 1
+ 17 218
= 13084 13070
+ 111 8
+ 5 112
= 13086 13087
all 13088
spec 34 5 1916
spec 13089 51 13090
spec 13085 1 13091
subst 13083 12860 13059 13068 13092
= 13054 25
refl 13040
law 13095
subst 13094 192 218 12781 13096
subst 13055 13081 13059 13093 13097
subst 13055 13059 7 13080 13098
subst 13055 7 10187 13058 13099
mp 13041 13053 13100
mp 12993 13039 13101
mp 83 1916 13102
intro 13103
gen 13104
mp 178 1916 13105
intro 13106
dne 13107
intro 13108
gen 13109
mp 181 13037 13110
intro 13111
spec 11099 1 1916
+ 344 5
= 13114 192
subst 514 5 25 10071 9145
= 13114 1
+ 51 42
s 25
s 134
= 1 13120
= 13120 1
+ 42 51
+ 623 51
= 13124 1
+ 1 13061
= 13081 12860
spec 34 1 1916
spec 33 51 13128
spec 13127 17 13129
+ 1 12673
+ 5 12696
= 13132 8
spec 9375 51 9376
refl 13131
law 13135
subst 13133 12673 13061 13134 13136
= 9839 13087
spec 23 1 1916
spec 22 17 13139
spec 13138 51 13140
subst 13125 13131 13126 13137 13141
subst 13125 13126 13118 13130 13142
s 42
= 1 13124
+ 42 0
s 13146
+ 623 0
s 13148
= 13149 192
add0 42
law 13151
refl 13147
law 13153
subst 13150 13146 42 13152 13154
addS 42 0
law 13156
subst 13125 13147 13144 13155 13157
refl 13123
law 13159
subst 13145 13123 13144 13158 13160
= 13120 192
refl 13119
law 13163
subst 13162 25 42 9377 13164
subst 13122 13144 13123 13161 13165
subst 13122 13123 13118 13143 13166
subst 13121 13119 13118 13167 13164
+ 1686 5
= 13169 1
+ 51 134
= 13171 218
refl 13070
law 13173
subst 13172 25 42 9377 13174
= 12853 12829
spec 12862 17 12863
spec 13176 1 13177
subst 13170 13070 13118 13175 13178
= 13114 13
= 344 1
= 1 12696
= 12696 1
= 12872 192
refl 12733
law 13185
subst 13184 9165 17 9167 13186
addS 17 0
law 13188
subst 13183 12733 167 13187 13189
refl 12673
law 13191
subst 13182 12673 167 13190 13192
subst 13181 12673 13061 13134 13193
refl 168
law 13195
subst 13180 167 13061 13194 13196
subst 13117 13069 13118 13179 13197
subst 13117 13118 13119 13168 13198
subst 13115 25 5 13116 13199
mp 169 13113 13200
intro 13201
mp 11101 1916 13202
intro 13203
gen 13204
mp 106 1916 13205
intro 13206
dne 13207
intro 13208
gen 13209
gen 13210
mp 175 13112 13211
intro 13212
spec 129 1 1916
+ 112 5
= 13215 18
= 7056 112
= 1917 111
imp 13217 13218
= 9979 8
= 1921 5
imp 13220 13221
all 13222
spec 40 112 1916
spec 13223 17 13224
spec 13219 5 13225
+ 1917 17
= 13227 1
+ 1 623
+ 132 5
= 1 13230
= 13230 1
+ 561 5
= 13233 1
+ 5 7104
spec 13089 1 13090
spec 32 111 13236
+ 17 1917
= 13238 25
refl 13087
law 13240
subst 13239 112 7104 12832 13241
+ 17 127
= 9848 13243
= 158 13086
all 13245
spec 23 5 1916
spec 13246 111 13247
spec 13244 1 13248
subst 13234 13087 13235 13242 13249
subst 13234 13235 13229 13237 13250
= 13230 13
refl 158
law 13253
subst 13252 134 623 9663 13254
subst 13232 9839 13229 13251 13255
subst 13231 158 13229 13256 13254
+ 7104 5
+ 9718 17
= 13259 1
+ 1 134
+ 5 132
= 13262 8
refl 13261
law 13264
subst 13263 134 623 9663 13265
+ 9718 1
= 13267 7035
spec 22 111 13139
spec 13268 5 13269
subst 13260 13261 13229 13266 13270
= 13227 42
refl 13215
law 13273
subst 13272 112 7104 12832 13274
subst 13228 13258 13229 13271 13275
subst 13228 13229 158 13257 13276
subst 13228 158 18 1916 13277
mp 13216 13226 13278
mp 113 13214 13279
intro 13280
mp 131 1916 13281
intro 13282
gen 13283
mp 161 1916 13284
intro 13285
dne 13286
intro 13287
gen 13288
gen 13289
gen 13290
mp 166 13213 13291
intro 13292
* 433 111
+ 13294 1
= 13295 145
imp 13296 83
all 13297
imp 13298 83
* 728 126
+ 13300 1
= 13301 13294
imp 13302 83
all 13303
imp 13304 83
* 5 111
+ 13306 316
+ 13294 13307
= 13308 145
spec 13303 13307 1916
* 17 126
+ 13311 64
+ 13300 13312
= 13313 10280
= 1 9992
refl 9980
law 13316
subst 13315 9980 126 1916 13317
subst 3025 126 9980 13318 3097
* 9992 5
+ 13311 13320
+ 13300 13321
* 9992 1
= 13322 13323
= 1 1917
refl 112
law 13326
subst 13325 112 17 1916 13327
subst 487 17 112 13328 3175
= 13322 1
* 111 433
+ 13306 13331
+ 7018 13332
+ 64 13333
* 9980 112
* 9992 1917
= 1 13336
= 13336 1
* 9725 7104
+ 17 728
* 13340 9718
= 13341 1
+ 64 13306
+ 7018 13331
+ 13343 13344
* 5 17
+ 13346 13311
* 126 728
+ 7025 13348
+ 13347 13349
= 13350 1
+ 13306 13344
+ 64 13352
+ 13311 13349
+ 13346 13354
+ 13346 1
= 13355 13356
+ 13311 7030
+ 13311 1
+ 7025 13359
= 13358 13360
+ 13331 8
+ 13331 1
+ 5 13363
= 13362 13364
all 13365
spec 34 13306 1916
spec 13366 7018 13367
spec 13361 13331 13368
refl 13353
law 13370
subst 13357 13352 13333 13369 13371
+ 13347 1
+ 13346 13359
= 13373 13374
* 17 111
+ 13376 5
+ 13377 1
+ 13376 8
= 13378 13379
all 13380
spec 23 64 1916
spec 13381 13306 13382
spec 13375 13344 13383
subst 13351 13353 13334 13372 13384
* 5 7104
* 433 7104
+ 13386 13387
* 17 9718
* 728 9718
+ 13389 13390
= 13391 1
+ 13343 13387
+ 13347 13390
= 13394 13373
= 13390 1
+ 565 13294
+ 729 13300
= 13398 1
+ 7018 13294
+ 7025 13300
= 13401 7030
spec 7067 111 7068
refl 13400
law 13404
subst 13402 13294 13331 13403 13405
+ 1 13300
= 13398 13407
refl 13397
law 13409
subst 13408 565 7018 7069 13410
subst 13399 13400 13344 13406 13411
* 728 8
+ 729 731
= 13413 13414
spec 12528 1 12529
spec 13415 111 13416
subst 13396 13397 13344 13412 13417
refl 13393
law 13419
subst 13395 13387 13344 13418 13420
+ 1 13390
= 13391 13422
= 13389 1
+ 59 13306
+ 69 13311
+ 1 13311
= 13426 13427
= 70 10273
spec 66 5 1916
spec 13429 1 13430
refl 13425
law 13432
subst 13428 59 64 13431 13433
* 111 8
+ 147 275
= 13435 13436
all 13437
spec 74 5 1916
spec 13438 1 13439
spec 72 111 13440
subst 13424 13425 13343 13434 13441
refl 13388
law 13443
subst 13423 13386 13343 13442 13444
subst 13392 13393 13345 13421 13445
* 13340 1
+ 70 731
= 13447 13448
* 134 1
+ 275 59
= 13450 13451
all 13452
spec 80 5 1916
spec 13453 433 13454
spec 13449 7104 13455
subst 13342 13388 13345 13446 13456
subst 13342 13345 13334 13385 13457
* 9725 112
* 13340 1917
= 13460 13447
refl 13459
law 13462
subst 13461 112 7104 12832 13463
* 1 1917
= 13336 13465
spec 9447 5 9448
refl 13335
law 13468
subst 13466 9980 9725 13467 13469
subst 13338 13459 13339 13464 13470
subst 13338 13339 13334 13458 13471
subst 13337 13335 13334 13472 13469
+ 7018 13306
+ 64 13474
+ 13331 13475
+ 7025 13311
+ 13346 13477
+ 13348 13478
= 13479 1
+ 13331 13474
+ 64 13481
+ 13348 13477
+ 13346 13483
= 13484 13356
= 13483 1
+ 13331 13306
+ 7018 13487
+ 13348 13311
+ 7025 13489
= 13490 7030
+ 13348 1
+ 1 13348
= 13492 13493
spec 15 13331 1916
spec 13494 13306 13495
refl 13488
law 13497
subst 13491 13487 13332 13496 13498
+ 13348 7030
+ 7025 13492
= 13500 13501
* 433 1328
+ 13503 8
+ 13503 1
+ 5 13505
= 13504 13506
all 13507
spec 34 13331 1916
spec 13508 7018 13509
spec 13502 13306 13510
subst 13486 13488 13333 13499 13511
refl 13482
law 13513
subst 13485 13481 13333 13512 13514
+ 13348 13356
+ 13346 13492
= 13516 13517
spec 13508 64 13509
spec 13518 13474 13519
subst 13480 13482 13334 13515 13520
* 9980 1
+ 13306 13522
+ 13331 13523
+ 13348 13321
= 13525 13492
= 13321 1
+ 64 7018
+ 13306 13528
+ 13346 7025
+ 13311 13530
= 13531 1
+ 13306 7018
+ 64 13533
+ 13311 7025
+ 13346 13535
= 13536 13356
= 13359 13427
spec 15 13306 1916
spec 13538 7018 13539
refl 13534
law 13541
subst 13537 13533 13474 13540 13542
+ 13311 13356
= 13544 13374
spec 13366 64 13367
spec 13545 7018 13546
subst 13532 13534 13475 13543 13547
= 13321 13359
= 13320 1
* 9725 1
* 13340 5
= 13552 1
+ 59 565
+ 69 729
= 13555 1
+ 64 565
+ 13346 729
= 13558 13356
refl 13557
law 13560
subst 13559 565 7018 7069 13561
= 13555 7073
refl 13554
law 13564
subst 13563 59 64 13431 13565
subst 13556 13557 13528 13562 13566
spec 13449 1 13455
subst 13553 13554 13528 13567 13568
= 13320 64
refl 13522
law 13571
subst 13570 9980 9725 13467 13572
subst 13550 13551 13528 13569 13573
refl 13523
law 13575
subst 13549 13522 13528 13574 13576
subst 13527 13529 13475 13548 13577
refl 13524
law 13579
subst 13526 13523 13475 13578 13580
+ 1 13321
= 13322 13582
+ 13294 13523
refl 13584
law 13585
subst 13583 13294 13331 13403 13586
subst 13330 13524 13476 13581 13587
subst 13330 13476 13334 13521 13588
subst 13330 13334 13335 13473 13589
subst 13324 112 17 13329 13590
subst 13314 9980 126 13319 13591
mp 13309 13310 13592
intro 13593
mp 13305 1916 13594
intro 13595
gen 13596
mp 115 1916 13597
intro 13598
dne 13599
mp 13299 1916 13600
intro 13601
gen 13602
mp 130 1916 13603
intro 13604
dne 13605
intro 13606
intro 13607
gen 13608
gen 13609
gen 13610
gen 13611
mp 157 13293 13612
intro 13613
+ 6979 1
= 13615 132
imp 13616 83
all 13617
imp 13618 83
+ 6989 1
= 13620 6979
imp 13621 83
all 13622
imp 13623 83
+ 6979 8
= 13625 132
spec 13622 8 1916
+ 6989 18
= 13628 7104
= 13628 9993
= 13628 1
+ 5 7168
+ 1 13632
+ 9980 112
+ 9992 1917
= 1 13635
= 13635 1
+ 9725 7104
+ 13340 9718
= 13639 1
+ 1 7168
+ 5 13641
spec 32 7168 13236
+ 433 7104
+ 5 13644
+ 728 9718
+ 17 13646
= 13647 25
= 13646 1
+ 1 6979
+ 5 6989
= 13651 8
spec 9447 111 9448
refl 13650
law 13654
subst 13652 6979 7168 13653 13655
+ 1328 8
+ 5 1802
= 13657 13658
all 13659
spec 34 433 1916
spec 13660 1 13661
spec 9333 111 13662
subst 13649 13650 13641 13656 13663
refl 13645
law 13665
subst 13648 13644 13641 13664 13666
+ 13340 1
+ 17 9331
= 13668 13669
spec 13246 433 13247
spec 13670 7104 13671
subst 13640 13645 13642 13667 13672
subst 13640 13642 13633 13643 13673
+ 9725 112
+ 13340 1917
= 13676 13668
refl 13675
law 13678
subst 13677 112 7104 12832 13679
+ 1 1917
= 13635 13681
refl 13634
law 13683
subst 13682 9980 9725 13467 13684
subst 13637 13675 13638 13680 13685
subst 13637 13638 13633 13674 13686
subst 13636 13634 13633 13687 13684
+ 7168 13
+ 10327 9810
= 13690 1
+ 1 9725
+ 111 13692
+ 5 13340
+ 126 13694
= 13695 1
+ 111 9725
+ 1 13697
+ 126 13340
+ 5 13699
= 13700 8
+ 126 25
= 13702 13243
spec 12842 5 12843
spec 13703 433 13704
refl 13698
law 13706
subst 13701 13697 13632 13705 13707
spec 12842 1 12843
spec 7036 9725 13709
subst 13696 13698 13633 13708 13710
+ 433 13
+ 111 13712
+ 728 9810
+ 126 13714
= 13715 127
= 13714 1
+ 1 9980
+ 5 9992
= 13719 8
refl 13718
law 13721
subst 13720 9980 9725 13467 13722
spec 9333 5 13662
subst 13717 13718 13692 13723 13724
refl 13713
law 13726
subst 13716 13712 13692 13725 13727
+ 10327 1
+ 126 9331
= 13729 13730
= 12287 12839
all 13732
spec 23 111 1916
spec 13733 433 13734
spec 13731 13 13735
subst 13691 13713 13693 13728 13736
subst 13691 13693 13633 13711 13737
+ 7168 8
+ 10327 18
= 13740 13729
refl 13739
law 13742
subst 13741 8 13 12242 13743
+ 1 18
= 13628 13745
refl 13625
law 13747
subst 13746 6979 7168 13653 13748
subst 13631 13739 13689 13744 13749
subst 13631 13689 13633 13738 13750
subst 13631 13633 13634 13688 13751
subst 13630 112 17 13329 13752
subst 13629 9980 126 13319 13753
mp 13626 13627 13754
intro 13755
mp 13624 1916 13756
intro 13757
gen 13758
mp 115 1916 13759
intro 13760
dne 13761
mp 13619 1916 13762
intro 13763
gen 13764
mp 130 1916 13765
intro 13766
dne 13767
intro 13768
intro 13769
gen 13770
gen 13771
gen 13772
gen 13773
mp 144 13614 13774
intro 13775
= 7034 17
spec 10533 8 1916
+ 433 18
= 13779 1
= 13779 13
= 1 1921
refl 1917
law 13783
subst 13782 1917 111 1916 13784
subst 3931 111 1917 13785 4393
+ 1 9718
+ 1921 5
= 1 13788
= 13788 1
+ 9860 5
= 13791 1
+ 5 7046
spec 32 126 13236
+ 17 9980
= 13795 25
spec 7136 1 7137
refl 7035
law 13798
subst 13796 127 7046 13797 13799
+ 17 1029
= 9861 13801
spec 13246 126 13247
spec 13802 1 13803
subst 13792 7035 13793 13800 13804
subst 13792 13793 13787 13794 13805
= 13788 13
spec 7136 5 7137
refl 7056
law 13809
subst 13807 1917 9718 13808 13810
subst 13790 13267 13787 13806 13811
subst 13789 7056 13787 13812 13810
+ 126 13
+ 433 9810
= 13815 1
+ 5 1921
= 13817 8
refl 13681
law 13819
subst 13818 1917 9718 13808 13820
spec 9334 1 9335
spec 12841 5 13822
subst 13816 13681 13787 13821 13823
= 13779 1029
refl 7034
law 13826
subst 13825 8 13 12242 13827
subst 13780 13814 13787 13824 13828
subst 13780 13787 7056 13813 13829
subst 13781 1917 111 13786 13830
subst 13780 112 17 13329 13831
mp 13777 13778 13832
intro 13833
mp 10535 1916 13834
intro 13835
gen 13836
mp 115 1916 13837
intro 13838
dne 13839
mp 9903 1916 13840
intro 13841
gen 13842
mp 115 1916 13843
intro 13844
dne 13845
intro 13846
intro 13847
gen 13848
gen 13849
gen 13850
mp 125 13776 13851
intro 13852
= 10187 1
spec 105 0 1916
= 9165 1
subst 13856 5 1 1916 10190
mp 13854 13855 13857
intro 13858
intro 13859
gen 13860
gen 13861
mp 110 13853 13862
intro 13863
= 12708 192
spec 99 51 1916
= 1 6
subst 13867 192 218 12781 13017
subst 12769 218 192 13868 12765
mp 13865 13866 13869
intro 13870
gen 13871
mp 102 13864 13872
intro 13873
spec 94 1 1916
mp 3 13875 10904
intro 13876
gen 13877
mp 97 13874 13878
intro 13879
= 7736 1
spec 89 0 1916
mp 13881 13882 12773
intro 13883
gen 13884
mp 92 13880 13885
intro 13886
* 1 0
= 13888 0
spec 84 0 1916
mul0 1
law 13891
mp 13889 13890 13892
intro 13893
gen 13894
mp 87 13887 13895
intro 13896
* 596 5
= 13898 1
* 1 18
* 5 596
= 13901 1
+ 10273 64
+ 13306 13346
= 13904 1
+ 70 64
+ 147 13346
= 13907 10409
spec 66 1 1916
spec 65 5 13909
refl 13906
law 13911
subst 13908 64 59 13910 13912
+ 1 13346
= 13904 13914
spec 65 17 13909
refl 13903
law 13917
subst 13915 10273 70 13916 13918
subst 13905 13906 77 13913 13919
* 5 112
+ 13306 59
= 13921 13922
spec 74 1 1916
spec 73 17 13924
spec 13923 5 13925
subst 13902 13903 77 13920 13926
* 596 1
* 1 596
= 13928 13929
spec 66 18 1916
spec 13930 1 13931
subst 13899 13900 77 13927 13932
gen 13933
gen 13934
gen 13935
mp 81 13897 13936
intro 13937
* 17 13040
* 17 192
+ 69 13940
= 13939 13941
imp 72 13942
all 13943
* 5 7736
+ 59 8458
= 13945 13946
ind 72
* 17 10187
= 13949 1
= 69 1
+ 59 0
+ 69 0
= 13953 367
= 1 8462
refl 8458
law 13956
subst 13955 8458 0 8467 13957
refl 13952
law 13959
subst 13954 0 8458 13958 13960
= 1 13953
add0 59
law 13963
subst 13962 13952 59 13964 13960
subst 13951 13952 13946 13961 13965
= 13949 70
refl 13945
law 13968
subst 13967 7736 1 12773 13969
subst 13950 59 13946 13966 13970
mp 13947 13948 13971
* 111 13054
= 13973 1
* 17 9
* 111 1223
= 13976 1
+ 68 17
* 111 18
+ 13979 111
= 13980 1
+ 71 17
+ 392 147
+ 13983 111
= 13984 1
+ 70 17
+ 69 13986
+ 147 111
+ 392 13988
= 13989 393
* 111 6
= 1 13991
mulS 17 1
law 13993
refl 13940
law 13995
subst 13992 13940 13986 13994 13996
refl 13987
law 13998
subst 13990 13986 13940 13997 13999
+ 13983 1
+ 392 10409
= 14001 14002
+ 10949 1
+ 459 8
= 14004 14005
all 14006
spec 23 69 1916
spec 14007 70 14008
spec 14003 17 14009
subst 13985 13987 13941 14000 14010
= 13980 7104
refl 13978
law 14013
subst 14012 68 71 1916 14014
subst 13981 13982 13941 14011 14015
mulS 17 8
law 14017
subst 13977 13978 13941 14016 14018
= 13973 275
addS 5 1
law 14021
refl 13939
law 14023
subst 14020 13040 9 14022 14024
subst 13974 13975 13941 14019 14025
intro 14026
gen 14027
mp 13944 13972 14028
gen 14029
gen 14030
mp 75 13938 14031
intro 14032
* 5 192
= 14034 6505
imp 65 14035
all 14036
= 13888 48
ind 65
= 8458 1
= 1 675
refl 48
law 14042
subst 14041 48 0 9169 14043
subst 14040 0 48 14044 13892
mp 14038 14039 14045
* 17 6
= 14047 1
+ 59 5
+ 69 17
= 14050 1
+ 64 5
* 6 17
= 1 14053
spec 62 1 1916
spec 61 5 14055
refl 6505
law 14057
subst 14054 6505 14052 14056 14058
= 14050 42
refl 14049
law 14061
subst 14060 59 64 1916 14062
subst 14051 14052 6505 14059 14063
mulS 5 1
law 14065
subst 14048 14049 6505 14064 14066
intro 14067
gen 14068
mp 14037 14046 14069
gen 14070
mp 67 14033 14071
intro 14072
* 6 192
+ 14034 192
= 14074 14075
imp 61 14076
all 14077
+ 13888 0
= 11892 14079
ind 61
= 11896 1
= 1 8459
add0 13888
law 14084
refl 14079
law 14086
subst 14083 14079 13888 14085 14087
= 1 8458
refl 13888
law 14090
subst 14089 13888 0 13892 14091
subst 7802 13888 14079 14088 14092
subst 14082 0 14079 14093 11900
mp 14080 14081 14094
* 167 6
= 14096 1
+ 1056 167
= 14098 1
+ 60 6
+ 69 5
+ 14101 167
= 14102 1
+ 60 5
s 14104
+ 14101 17
s 14106
= 14107 1
+ 14049 1
s 14109
+ 14050 5
s 14111
= 14112 1
+ 14049 192
+ 14050 6
= 14115 13042
= 1 14047
refl 14034
law 14118
subst 14117 14034 14049 14066 14119
refl 14114
law 14121
subst 14116 14049 14034 14120 14122
= 1 14115
addS 14049 1
law 14125
subst 14124 14114 14110 14126 14122
subst 14113 14114 14075 14123 14127
= 14107 192
+ 14101 1
+ 367 5
= 14130 14131
+ 10902 1
+ 393 5
= 14133 14134
all 14135
spec 29 59 1916
spec 14136 1 14137
spec 14132 5 14138
refl 14105
law 14140
subst 14129 14104 14109 14139 14141
subst 14108 14110 14075 14128 14142
addS 60 5
law 14144
subst 14103 14105 14075 14143 14145
= 14098 13046
subst 14147 58 60 1916 12029
subst 14099 14100 14075 14146 14148
mulS 6 1
law 14150
subst 14097 12027 14075 14149 14151
intro 14152
gen 14153
mp 14078 14095 14154
gen 14155
mp 63 14073 14156
intro 14157
* 51 192
= 14159 192
imp 56 14160
all 14161
* 51 0
= 14163 0
ind 56
mul0 51
law 14166
mp 14164 14165 14167
* 51 6
= 14169 1
+ 55 51
+ 955 51
= 14172 1
+ 55 0
s 14174
+ 955 0
s 14176
= 14177 1
s 55
= 956 192
refl 14179
law 14181
subst 14180 55 1 1916 14182
= 14177 192
add0 55
law 14185
refl 14175
law 14187
subst 14184 14174 55 14186 14188
subst 14178 14179 192 14183 14189
addS 55 0
law 14191
subst 14173 14175 192 14190 14192
mulS 51 1
law 14194
subst 14170 14171 192 14193 14195
intro 14196
gen 14197
mp 14162 14168 14198
mp 57 14158 14199
intro 14200
= 10501 1
+ 13888 1
+ 8458 5
= 14204 1
= 14204 13
refl 14203
law 14207
subst 14206 13888 0 13892 14208
subst 14205 2 1 10904 14209
mulS 1 0
law 14211
subst 14202 14203 1 14210 14212
gen 14213
mp 54 14201 14214
intro 14215
* 0 192
= 14217 0
imp 49 14218
all 14219
* 0 0
= 14221 0
ind 49
mul0 0
law 14224
mp 14222 14223 14225
* 0 6
= 14227 1
+ 48 0
+ 675 0
= 14230 1
add0 48
law 14232
subst 14231 48 0 1916 14233
mulS 0 1
law 14235
subst 14228 14229 0 14234 14236
intro 14237
gen 14238
mp 14220 14226 14239
mp 50 14216 14240
intro 14241
= 112 25
imp 14243 8495
= 127 8
imp 14245 8569
all 14246
spec 40 17 1916
spec 14247 5 14248
spec 14244 1 14249
= 623 1
spec 14 5 12764
subst 14251 13 8 14252 1916
subst 10078 42 8 14253 9377
mp 36 14250 14254
intro 14255
gen 14256
gen 14257
gen 14258
mp 47 14242 14259
intro 14260
+ 17 192
= 14262 13040
imp 14263 37
imp 38 14264
all 14265
= 10187 7736
imp 14267 103
ind 38
subst 13856 7736 1 12773 1916
subst 475 10187 1 14270 10193
intro 14271
mp 14268 14269 14272
= 13119 9
inj 25 8
law 14275
+ 111 6
= 14277 1
subst 14278 13040 9 14022 1916
= 1 14277
addS 17 1
law 14281
refl 14262
law 14283
subst 14280 14262 13119 14282 14284
subst 13122 14262 9 14279 14285
mp 14274 14276 14286
mp 36 1916 14287
intro 14288
intro 14289
gen 14290
mp 14266 14273 14291
gen 14292
gen 14293
mp 41 14261 14294
intro 14295
+ 111 18
= 14297 1
+ 596 5
= 14299 1
+ 9810 1
+ 17 112
= 613 14302
spec 13246 17 13247
spec 14303 1 14304
= 14299 13
refl 19
law 14307
subst 14306 18 9810 9820 14308
subst 14300 14301 31 14305 14309
= 1 14299
+ 596 1
+ 111 25
= 14312 14313
spec 7058 5 7059
spec 14314 1 14315
subst 14311 19 20 14316 14308
subst 14298 19 31 14310 14317
gen 14318
gen 14319
gen 14320
mp 35 14296 14321
intro 14322
+ 17 13
+ 134 17
= 1 14325
spec 7058 1 7059
spec 13245 5 14327
refl 26
law 14329
subst 14326 26 14324 14328 14330
= 14297 112
refl 20
law 14333
subst 14332 8 13 12242 14334
subst 14298 14324 26 14331 14335
subst 14300 20 26 14336 14316
gen 14337
gen 14338
gen 14339
mp 30 14323 14340
intro 14341
+ 18 192
+ 17 13040
= 14343 14344
imp 21 14345
all 14346
+ 8 0
+ 5 7736
= 14348 14349
ind 21
+ 18 0
= 14352 1
= 18 25
= 1 10187
refl 7736
law 14356
subst 14355 7736 1 12773 14357
subst 14354 1 7736 14358 10195
add0 8
law 14360
subst 14353 8 14349 14359 14361
mp 14350 14351 14362
+ 596 6
= 14364 1
s 19
s 14299
= 14367 1
s 20
s 14297
= 14370 1
+ 17 9
+ 111 1223
= 14373 112
= 1 13054
subst 14375 13040 9 14022 13096
refl 14372
law 14377
subst 14374 9 13040 14376 14378
= 1 14373
addS 17 8
law 14381
subst 14380 14372 14369 14382 14378
subst 14371 14372 14344 14379 14383
= 14367 192
refl 14366
law 14386
subst 14385 19 20 1916 14387
subst 14368 14369 14344 14384 14388
addS 18 1
law 14390
subst 14365 14366 14344 14389 14391
intro 14392
gen 14393
mp 14347 14363 14394
gen 14395
gen 14396
mp 24 14342 14397
intro 14398
+ 192 5
= 13040 14400
imp 14 14401
all 14402
= 7736 2
ind 14
= 1 12277
refl 2
law 14407
subst 14406 2 1 10904 14408
subst 13854 1 2 14409 12773
mp 14404 14405 14410
= 1223 1
s 13
+ 6 17
= 1 14414
spec 11 1 1916
spec 10 5 14416
refl 14400
law 14418
subst 14415 14400 14413 14417 14419
= 1223 192
refl 9
law 14422
subst 14421 8 13 1916 14423
subst 14412 14413 14400 14420 14424
subst 13055 9 14400 14425 14022
intro 14426
gen 14427
mp 14403 14411 14428
gen 14429
mp 16 14399 14430
intro 14431
+ 6 192
s 13040
= 14433 14434
imp 10 14435
all 14436
+ 192 0
= 14438 12770
ind 10
+ 6 0
= 14441 1
subst 12995 1 7736 14358 13017
add0 192
law 14444
subst 14442 192 12770 14443 14445
mp 14439 14440 14446
+ 167 6
= 14448 1
s 7
s 13056
= 14451 1
s 9
s 1223
= 14454 192
refl 14453
law 14456
subst 14455 9 13040 14376 14457
= 14451 192
refl 14450
law 14460
subst 14459 7 9 1916 14461
subst 14452 14453 14434 14458 14462
addS 6 1
law 14464
subst 14449 14450 14434 14463 14465
intro 14466
gen 14467
mp 14437 14447 14468
gen 14469
mp 12 14432 14470
intro 14471
+ 0 192
= 14473 192
imp 3 14474
all 14475
= 6247 0
ind 3
mp 14477 14478 6252
+ 0 6
= 14480 1
s 2
s 12277
= 14483 192
refl 14482
law 14485
subst 14484 2 1 1916 14486
addS 0 1
law 14488
subst 14481 14482 192 14487 14489
intro 14490
gen 14491
mp 14476 14479 14492
mp 4 14472 14493"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((n10 + n13) = n4) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n11)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n10) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n1))) → False)) → False) → (((∀ n20 : Nat, ((n0 = ((n20 * (Nat.succ ((Nat.succ n15) * n1))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ n10) + n20) = n15) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n15 + n20) = n10) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n15 + n20) = n10) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n10) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n15) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n18 * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n12)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n10) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n3))) → False)) → False) → (((∀ n20 : Nat, ((n2 = ((n20 * (Nat.succ ((Nat.succ n15) * n3))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ n10) + n20) = n15) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n15 + n20) = n10) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n15 + n20) = n10) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n10) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n15) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n18 * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n11 = (n12 + (n10 * n5))))))))) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n9)) → False)) → False) → False)) → False) → (((Nat.succ (Nat.succ 0)) * n8) = (((Nat.succ (Nat.succ 0)) * n9) + n5))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → (n11 = n12)) → (((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → False) → (n11 = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((n7 = (n10 + n10)) → False)) → False) → False) → (n8 = n9)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((((Nat.succ 0) + n2) = n0) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ 0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * n1) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n0)))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n11) + n16) = n8) → False)) → False) → ((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n8) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n5))) → False)) → False) → (((∀ n18 : Nat, ((n4 = ((n18 * (Nat.succ ((Nat.succ n16) * n5))) + n17)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n16) * n1))) → False)) → False) → (((∀ n20 : Nat, ((n0 = ((n20 * (Nat.succ ((Nat.succ n16) * n1))) + n18)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n16) * n3))) → False)) → False) → (((∀ n20 : Nat, ((n2 = ((n20 * (Nat.succ ((Nat.succ n16) * n3))) + n19)) → False)) → False) → False)) → False) → ((((((∀ n20 : Nat, ((n16 = (n20 + n20)) → False)) → False) → (n17 = n18)) → (((((∀ n20 : Nat, ((n16 = (n20 + n20)) → False)) → False) → False) → (n17 = n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n8) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n7))) → False)) → False) → (((∀ n18 : Nat, ((n6 = ((n18 * (Nat.succ ((Nat.succ n16) * n7))) + n17)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n16) * n3))) → False)) → False) → (((∀ n20 : Nat, ((n2 = ((n20 * (Nat.succ ((Nat.succ n16) * n3))) + n18)) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n16) * n1))) → False)) → False) → (((∀ n20 : Nat, ((n0 = ((n20 * (Nat.succ ((Nat.succ n16) * n1))) + n19)) → False)) → False) → False)) → False) → ((((((∀ n20 : Nat, ((n16 = (n20 + n20)) → False)) → False) → (n17 = n18)) → (((((∀ n20 : Nat, ((n16 = (n20 + n20)) → False)) → False) → False) → (n17 = n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n18 : Nat, ((n0 = ((n18 * (Nat.succ ((Nat.succ n11) * n1))) + n16)) → False)) → False) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ n10) + n18) = n11) → False)) → False) → (n17 = 0)) → ((((∀ n18 : Nat, (((n11 + n18) = n10) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n11 + n18) = n10) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n10) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n10) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n11) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n11) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n11) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n17) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n12 = (n16 * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n18 : Nat, ((n2 = ((n18 * (Nat.succ ((Nat.succ n11) * n3))) + n16)) → False)) → False) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ n10) + n18) = n11) → False)) → False) → (n17 = 0)) → ((((∀ n18 : Nat, (((n11 + n18) = n10) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n11 + n18) = n10) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n10) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n10) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n11) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n11) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n11) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n17) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n13 = (n16 * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n18 : Nat, ((n4 = ((n18 * (Nat.succ ((Nat.succ n11) * n5))) + n16)) → False)) → False) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ n10) + n18) = n11) → False)) → False) → (n17 = 0)) → ((((∀ n18 : Nat, (((n11 + n18) = n10) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n11 + n18) = n10) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n10) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n10) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n11) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n11) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n11) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n17) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n14 = (n16 * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n18 : Nat, ((n6 = ((n18 * (Nat.succ ((Nat.succ n11) * n7))) + n16)) → False)) → False) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ n10) + n18) = n11) → False)) → False) → (n17 = 0)) → ((((∀ n18 : Nat, (((n11 + n18) = n10) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n11 + n18) = n10) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n10) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n10) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n11) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n11) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n11) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n17) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n15 = (n16 * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n11 = (Nat.succ 0)) → ((∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, (((n16 + n19) = n8) → False)) → False) → (((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ 0) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n16) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n16) * n20))) + n17)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n21) + n22) = n16) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n24 : Nat, ((n19 = ((n24 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n21) * n1))) → False)) → False) → (((∀ n26 : Nat, ((n0 = ((n26 * (Nat.succ ((Nat.succ n21) * n1))) + n24)) → False)) → False) → False)) → False) → ((((((((∀ n26 : Nat, ((((Nat.succ n16) + n26) = n21) → False)) → False) → (n25 = 0)) → ((((∀ n26 : Nat, (((n21 + n26) = n16) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((n21 + n26) = n16) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n16) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ n16) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n16) * n31))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n21) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n21) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n21) * n31))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n26) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n28 * n29) * n25) = n27) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n23 = (n24 * n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ (n22 + n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n24 : Nat, ((n19 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 + n23))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ 0) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n16) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n16) * n20))) + n18)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n21) + n22) = n16) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n24 : Nat, ((n19 = ((n24 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n21) * n3))) → False)) → False) → (((∀ n26 : Nat, ((n2 = ((n26 * (Nat.succ ((Nat.succ n21) * n3))) + n24)) → False)) → False) → False)) → False) → ((((((((∀ n26 : Nat, ((((Nat.succ n16) + n26) = n21) → False)) → False) → (n25 = 0)) → ((((∀ n26 : Nat, (((n21 + n26) = n16) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((n21 + n26) = n16) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n16) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ n16) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n16) * n31))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n21) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n21) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n21) * n31))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n26) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n28 * n29) * n25) = n27) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n23 = (n24 * n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ (n22 + n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n24 : Nat, ((n19 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 + n23))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n17 = (n18 + (n16 * n9))))))))) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n8) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = n8) → False)) → False) → ((n12 + n15) = ((n13 + n14) + (n10 * n9)))))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, ((n10 + n13) = n4)) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n11)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n10)) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n1)))) ∧ (∃ n20 : Nat, (n0 = ((n20 * (Nat.succ ((Nat.succ n15) * n1))) + n18)))) ∧ ((((∃ n20 : Nat, (((Nat.succ n10) + n20) = n15)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n15 + n20) = n10)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n15 + n20) = n10) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n10)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n15)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ (n17 = (n18 * n19)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n12)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n10)) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n3)))) ∧ (∃ n20 : Nat, (n2 = ((n20 * (Nat.succ ((Nat.succ n15) * n3))) + n18)))) ∧ ((((∃ n20 : Nat, (((Nat.succ n10) + n20) = n15)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n15 + n20) = n10)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n15 + n20) = n10) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n10)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n15)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ (n17 = (n18 * n19)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) → (n11 = (n12 + (n10 * n5))))))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + n6)))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + n7)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n9)))) → (((Nat.succ (Nat.succ 0)) * n8) = (((Nat.succ (Nat.succ 0)) * n9) + n5))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (n2 = n3))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → (n11 = n12)) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → False) → (n11 = n13))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n10 : Nat, (n7 = (n10 + n10))) → False) → (n8 = n9)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ 0))) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((((Nat.succ 0) + n2) = n0) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * n1) = n3))))))))))) → (n1 = n0)))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n11) + n16) = n8)) → ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n8)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n5)))) ∧ (∃ n18 : Nat, (n4 = ((n18 * (Nat.succ ((Nat.succ n16) * n5))) + n17)))) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n16) * n1)))) ∧ (∃ n20 : Nat, (n0 = ((n20 * (Nat.succ ((Nat.succ n16) * n1))) + n18)))) ∧ (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n16) * n3)))) ∧ (∃ n20 : Nat, (n2 = ((n20 * (Nat.succ ((Nat.succ n16) * n3))) + n19)))) ∧ (((∃ n20 : Nat, (n16 = (n20 + n20))) → (n17 = n18)) ∧ (((∃ n20 : Nat, (n16 = (n20 + n20))) → False) → (n17 = n19))))))))))) → ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n8)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n7)))) ∧ (∃ n18 : Nat, (n6 = ((n18 * (Nat.succ ((Nat.succ n16) * n7))) + n17)))) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n16) * n3)))) ∧ (∃ n20 : Nat, (n2 = ((n20 * (Nat.succ ((Nat.succ n16) * n3))) + n18)))) ∧ (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n16) * n1)))) ∧ (∃ n20 : Nat, (n0 = ((n20 * (Nat.succ ((Nat.succ n16) * n1))) + n19)))) ∧ (((∃ n20 : Nat, (n16 = (n20 + n20))) → (n17 = n18)) ∧ (((∃ n20 : Nat, (n16 = (n20 + n20))) → False) → (n17 = n19))))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n18 : Nat, (n0 = ((n18 * (Nat.succ ((Nat.succ n11) * n1))) + n16)))) ∧ ((((∃ n18 : Nat, (((Nat.succ n10) + n18) = n11)) → (n17 = 0)) ∧ ((∃ n18 : Nat, ((n11 + n18) = n10)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n11 + n18) = n10) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n10)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n10) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n11)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n11) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n11) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n17) = n19))))))))))) ∧ (n12 = (n16 * n17)))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n18 : Nat, (n2 = ((n18 * (Nat.succ ((Nat.succ n11) * n3))) + n16)))) ∧ ((((∃ n18 : Nat, (((Nat.succ n10) + n18) = n11)) → (n17 = 0)) ∧ ((∃ n18 : Nat, ((n11 + n18) = n10)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n11 + n18) = n10) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n10)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n10) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n11)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n11) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n11) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n17) = n19))))))))))) ∧ (n13 = (n16 * n17)))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n18 : Nat, (n4 = ((n18 * (Nat.succ ((Nat.succ n11) * n5))) + n16)))) ∧ ((((∃ n18 : Nat, (((Nat.succ n10) + n18) = n11)) → (n17 = 0)) ∧ ((∃ n18 : Nat, ((n11 + n18) = n10)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n11 + n18) = n10) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n10)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n10) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n11)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n11) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n11) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n17) = n19))))))))))) ∧ (n14 = (n16 * n17)))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n18 : Nat, (n6 = ((n18 * (Nat.succ ((Nat.succ n11) * n7))) + n16)))) ∧ ((((∃ n18 : Nat, (((Nat.succ n10) + n18) = n11)) → (n17 = 0)) ∧ ((∃ n18 : Nat, ((n11 + n18) = n10)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n11 + n18) = n10) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n10)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n10) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n11)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n11) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n11) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n17) = n19))))))))))) ∧ (n15 = (n16 * n17)))))) → ((n11 = (Nat.succ 0)) → ((∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, ((n16 + n19) = n8)) → ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ 0) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + 0)))) ∧ (((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n16) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n16) * n20))) + n17)))) ∧ (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n21) + n22) = n16)) → (∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n24 : Nat, (n19 = ((n24 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n21) * n1)))) ∧ (∃ n26 : Nat, (n0 = ((n26 * (Nat.succ ((Nat.succ n21) * n1))) + n24)))) ∧ ((((∃ n26 : Nat, (((Nat.succ n16) + n26) = n21)) → (n25 = 0)) ∧ ((∃ n26 : Nat, ((n21 + n26) = n16)) → (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((n21 + n26) = n16) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n16)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ n16) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n16) * n31))) + n27)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n21)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n21) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n21) * n31))) + n28)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n26)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)))))))) ∧ (((n28 * n29) * n25) = n27))))))))))) ∧ (n23 = (n24 * n25)))))) ∧ ((∃ n24 : Nat, (((Nat.succ (n22 + n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n24 : Nat, (n19 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 + n23))))))))))))))) → ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ 0) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + 0)))) ∧ (((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n16) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n16) * n20))) + n18)))) ∧ (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n21) + n22) = n16)) → (∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ n22) + n24) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n24 : Nat, (n19 = ((n24 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ n24) + n26) = (Nat.succ ((Nat.succ n21) * n3)))) ∧ (∃ n26 : Nat, (n2 = ((n26 * (Nat.succ ((Nat.succ n21) * n3))) + n24)))) ∧ ((((∃ n26 : Nat, (((Nat.succ n16) + n26) = n21)) → (n25 = 0)) ∧ ((∃ n26 : Nat, ((n21 + n26) = n16)) → (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((n21 + n26) = n16) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n16)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ n16) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n16) * n31))) + n27)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n21)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n21) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n21) * n31))) + n28)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n26)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)))))))) ∧ (((n28 * n29) * n25) = n27))))))))))) ∧ (n23 = (n24 * n25)))))) ∧ ((∃ n24 : Nat, (((Nat.succ (n22 + n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n24 : Nat, (n19 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 + n23))))))))))))))) → (n17 = (n18 + (n16 * n9))))))))) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n8)) → ((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = n8)) → ((n12 + n15) = ((n13 + n14) + (n10 * n9)))))))))))))))))))))))))))))))))) :=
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
