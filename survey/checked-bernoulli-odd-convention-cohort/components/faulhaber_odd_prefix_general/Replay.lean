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
v n7
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
= 11 4
imp 12 6
all 13
imp 14 6
v n3
+ 16 2
v n10
= 17 18
imp 19 6
all 20
imp 21 6
v n1
* 1 23
s 24
= 3 25
imp 26 6
all 27
imp 28 6
v n2
* 2 25
+ 31 0
= 30 32
imp 33 6
all 34
imp 35 6
imp 36 6
imp 29 37
imp 38 6
v n4
s 40
+ 41 2
v n5
s 43
* 44 23
s 45
= 42 46
imp 47 6
all 48
imp 49 6
* 2 46
+ 51 40
= 30 52
imp 53 6
all 54
imp 55 6
imp 56 6
imp 50 57
imp 58 6
s 23
+ 60 2
v n6
= 61 62
imp 63 6
all 64
imp 65 6
s 30
+ 67 2
s 16
* 69 40
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 30
= 43 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
v n24
* 44 85
s 86
= 68 87
imp 88 6
all 89
imp 90 6
v n25
* 2 87
+ 93 30
= 92 94
imp 95 6
all 96
imp 97 6
imp 98 6
imp 91 99
imp 100 6
s 18
+ 102 2
= 103 43
imp 104 6
all 105
imp 106 6
= 2 0
imp 107 108
+ 43 2
= 110 18
imp 111 6
all 112
imp 113 6
v n8
+ 115 16
v n13
= 116 117
= 11 25
imp 119 6
all 120
imp 121 6
+ 31 1
= 30 123
imp 124 6
all 125
imp 126 6
imp 127 6
imp 122 128
imp 129 6
v n18
= 68 131
imp 132 6
all 133
imp 134 6
* 67 16
s 136
= 61 137
imp 138 6
all 139
imp 140 6
* 2 137
+ 142 23
= 40 143
imp 144 6
all 145
imp 146 6
imp 147 6
imp 141 148
imp 149 6
* 67 23
s 151
+ 152 2
s 67
* 154 16
s 155
= 153 156
imp 157 6
all 158
imp 159 6
* 2 156
+ 161 151
= 40 162
imp 163 6
all 164
imp 165 6
imp 166 6
imp 160 167
imp 168 6
imp 150 169
imp 135 170
all 171
all 172
+ 44 2
v n16
s 175
* 176 23
s 177
= 174 178
imp 179 6
all 180
imp 181 6
* 2 178
+ 183 43
= 30 184
imp 185 6
all 186
imp 187 6
imp 188 6
imp 182 189
imp 190 6
imp 191 6
imp 173 192
imp 193 6
imp 194 6
imp 130 195
imp 196 6
imp 197 6
all 198
imp 199 6
imp 200 6
all 201
imp 202 6
= 68 117
imp 204 6
all 205
imp 206 6
imp 207 170
all 208
all 209
v n11
s 211
* 212 23
s 213
= 42 214
imp 215 6
all 216
imp 217 6
* 2 214
+ 219 40
= 30 220
imp 221 6
all 222
imp 223 6
imp 224 6
imp 218 225
imp 226 6
imp 227 6
imp 210 228
imp 229 6
imp 230 6
imp 130 231
imp 232 6
imp 233 6
all 234
imp 235 6
imp 236 6
all 237
imp 238 6
= 68 115
imp 240 6
all 241
imp 242 6
imp 243 170
all 244
all 245
+ 69 2
s 62
* 248 23
s 249
= 247 250
imp 251 6
all 252
imp 253 6
* 2 250
+ 255 16
= 30 256
imp 257 6
all 258
imp 259 6
imp 260 6
imp 254 261
imp 262 6
imp 263 6
imp 246 264
imp 265 6
imp 266 6
imp 130 267
imp 268 6
imp 269 6
all 270
imp 271 6
imp 272 6
all 273
imp 274 6
* 23 2
* 276 40
= 277 30
imp 278 6
imp 275 279
imp 280 6
imp 281 6
imp 239 282
imp 283 6
imp 284 6
imp 203 285
imp 286 6
imp 287 6
imp 118 288
imp 289 6
imp 290 6
all 291
imp 292 6
imp 293 6
all 294
imp 295 6
imp 296 6
all 297
imp 298 6
imp 299 6
all 300
imp 301 6
imp 114 302
imp 303 6
imp 109 304
imp 305 6
= 30 276
imp 307 6
imp 306 308
imp 309 6
imp 310 6
imp 101 311
imp 312 6
imp 313 6
all 314
imp 315 6
imp 316 6
all 317
imp 318 6
+ 30 23
s 320
+ 321 2
s 69
* 323 40
s 324
= 322 325
imp 326 6
all 327
imp 328 6
* 2 325
+ 330 320
= 43 331
imp 332 6
all 333
imp 334 6
imp 335 6
imp 329 336
imp 337 6
imp 338 6
imp 319 339
imp 340 6
imp 341 6
imp 84 342
imp 343 6
imp 344 6
all 345
imp 346 6
imp 347 6
all 348
imp 349 6
imp 66 350
all 351
imp 352 6
imp 59 353
imp 354 6
imp 355 6
imp 39 356
imp 357 6
imp 358 6
all 359
imp 360 6
imp 361 6
all 362
imp 363 6
= 247 46
imp 365 6
all 366
imp 367 6
+ 51 16
= 30 369
imp 370 6
all 371
imp 372 6
imp 373 6
imp 368 374
imp 375 6
v n22
* 44 377
s 378
= 68 379
imp 380 6
all 381
imp 382 6
v n23
* 2 379
+ 385 30
= 384 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 383 391
imp 392 6
imp 393 311
imp 394 6
imp 395 6
all 396
imp 397 6
imp 398 6
all 399
imp 400 6
imp 401 339
imp 402 6
imp 403 6
imp 84 404
imp 405 6
imp 406 6
all 407
imp 408 6
imp 409 6
all 410
imp 411 6
imp 66 412
all 413
imp 414 6
imp 376 415
imp 416 6
imp 417 6
imp 39 418
imp 419 6
imp 420 6
all 421
imp 422 6
imp 423 6
all 424
imp 425 6
* 30 115
+ 2 427
= 23 428
imp 426 429
imp 364 430
imp 22 431
all 432
all 433
all 434
v n9
= 68 436
imp 437 6
all 438
imp 439 6
v n12
* 67 441
s 442
= 61 443
imp 444 6
all 445
imp 446 6
* 2 443
+ 448 23
= 117 449
imp 450 6
all 451
imp 452 6
imp 453 6
imp 447 454
imp 455 6
* 41 131
s 457
= 68 458
imp 459 6
all 460
imp 461 6
v n19
* 2 458
+ 464 30
= 463 465
imp 466 6
all 467
imp 468 6
imp 469 6
imp 462 470
imp 471 6
* 41 175
s 473
= 61 474
imp 475 6
all 476
imp 477 6
v n17
* 2 474
+ 480 23
= 479 481
imp 482 6
all 483
imp 484 6
imp 485 6
imp 478 486
imp 487 6
+ 2 2
= 40 489
imp 490 6
all 491
imp 492 6
= 30 23
imp 493 494
imp 493 6
= 30 2
imp 496 497
imp 498 6
imp 495 499
imp 500 6
imp 501 6
imp 488 502
imp 503 6
imp 504 6
imp 472 505
imp 506 6
imp 507 6
all 508
imp 509 6
imp 510 6
all 511
imp 512 6
imp 456 513
imp 440 514
all 515
all 516
* 67 18
s 518
= 61 519
imp 520 6
all 521
imp 522 6
* 2 519
+ 524 23
= 211 525
imp 526 6
all 527
imp 528 6
imp 529 6
imp 523 530
imp 531 6
= 68 474
imp 533 6
all 534
imp 535 6
+ 480 30
= 479 537
imp 538 6
all 539
imp 540 6
imp 541 6
imp 536 542
imp 543 6
= 61 458
imp 545 6
all 546
imp 547 6
+ 464 23
= 463 549
imp 550 6
all 551
imp 552 6
imp 553 6
imp 548 554
imp 555 6
imp 556 502
imp 557 6
imp 558 6
imp 544 559
imp 560 6
imp 561 6
all 562
imp 563 6
imp 564 6
all 565
imp 566 6
imp 532 567
imp 440 568
all 569
all 570
+ 248 2
s 10
* 573 23
s 574
= 572 575
imp 576 6
all 577
imp 578 6
* 2 575
+ 580 62
= 30 581
imp 582 6
all 583
imp 584 6
imp 585 6
imp 579 586
imp 587 6
= 61 10
imp 589 6
all 590
imp 591 6
v n21
* 44 593
s 594
= 68 595
imp 596 6
all 597
imp 598 6
* 2 595
+ 600 30
= 377 601
imp 602 6
all 603
imp 604 6
imp 605 6
imp 599 606
imp 607 6
s 441
+ 609 2
= 610 43
imp 611 6
all 612
imp 613 6
imp 614 108
= 110 441
imp 616 6
all 617
imp 618 6
v n15
= 116 620
v n20
= 68 622
imp 623 6
all 624
imp 625 6
imp 626 170
all 627
all 628
s 131
* 630 23
s 631
= 174 632
imp 633 6
all 634
imp 635 6
* 2 632
+ 637 43
= 30 638
imp 639 6
all 640
imp 641 6
imp 642 6
imp 636 643
imp 644 6
imp 645 6
imp 629 646
imp 647 6
imp 648 6
imp 130 649
imp 650 6
imp 651 6
all 652
imp 653 6
imp 654 6
all 655
imp 656 6
imp 657 285
imp 658 6
imp 659 6
imp 621 660
imp 661 6
imp 662 6
all 663
imp 664 6
imp 665 6
all 666
imp 667 6
imp 668 6
all 669
imp 670 6
imp 671 6
all 672
imp 673 6
imp 619 674
imp 675 6
imp 615 676
imp 677 6
imp 678 308
imp 679 6
imp 680 6
imp 608 681
imp 682 6
imp 683 6
all 684
imp 685 6
imp 686 6
all 687
imp 688 6
imp 689 339
imp 690 6
imp 691 6
imp 84 692
imp 693 6
imp 694 6
all 695
imp 696 6
imp 697 6
all 698
imp 699 6
imp 592 700
all 701
imp 702 6
imp 588 703
imp 704 6
imp 705 6
imp 39 706
imp 707 6
imp 708 6
all 709
imp 710 6
imp 711 6
all 712
imp 713 6
= 174 575
imp 715 6
all 716
imp 717 6
+ 580 43
= 30 719
imp 720 6
all 721
imp 722 6
imp 723 6
imp 718 724
imp 725 6
* 44 463
s 727
= 68 728
imp 729 6
all 730
imp 731 6
* 2 728
+ 733 30
= 622 734
imp 735 6
all 736
imp 737 6
imp 738 6
imp 732 739
imp 740 6
imp 741 681
imp 742 6
imp 743 6
all 744
imp 745 6
imp 746 6
all 747
imp 748 6
imp 749 339
imp 750 6
imp 751 6
imp 84 752
imp 753 6
imp 754 6
all 755
imp 756 6
imp 757 6
all 758
imp 759 6
imp 592 760
all 761
imp 762 6
imp 726 763
imp 764 6
imp 765 6
imp 39 766
imp 767 6
imp 768 6
all 769
imp 770 6
imp 771 6
all 772
imp 773 6
= 42 575
imp 775 6
all 776
imp 777 6
+ 580 40
= 30 779
imp 780 6
all 781
imp 782 6
imp 783 6
imp 778 784
imp 785 6
* 44 479
s 787
= 68 788
imp 789 6
all 790
imp 791 6
* 2 788
+ 793 30
= 131 794
imp 795 6
all 796
imp 797 6
imp 798 6
imp 792 799
imp 800 6
imp 801 681
imp 802 6
imp 803 6
all 804
imp 805 6
imp 806 6
all 807
imp 808 6
imp 809 339
imp 810 6
imp 811 6
imp 84 812
imp 813 6
imp 814 6
all 815
imp 816 6
imp 817 6
all 818
imp 819 6
imp 592 820
all 821
imp 822 6
imp 786 823
imp 824 6
imp 825 6
imp 39 826
imp 827 6
imp 828 6
all 829
imp 830 6
imp 831 6
all 832
imp 833 6
= 247 575
imp 835 6
all 836
imp 837 6
+ 580 16
= 30 839
imp 840 6
all 841
imp 842 6
imp 843 6
imp 838 844
imp 845 6
* 44 620
s 847
= 68 848
imp 849 6
all 850
imp 851 6
* 2 848
+ 853 30
= 175 854
imp 855 6
all 856
imp 857 6
imp 858 6
imp 852 859
imp 860 6
imp 861 681
imp 862 6
imp 863 6
all 864
imp 865 6
imp 866 6
all 867
imp 868 6
imp 869 339
imp 870 6
imp 871 6
imp 84 872
imp 873 6
imp 874 6
all 875
imp 876 6
imp 877 6
all 878
imp 879 6
imp 592 880
all 881
imp 882 6
imp 846 883
imp 884 6
imp 885 6
imp 39 886
imp 887 6
imp 888 6
all 889
imp 890 6
imp 891 6
all 892
imp 893 6
* 40 43
+ 320 895
= 17 896
imp 894 897
imp 834 898
imp 774 899
imp 714 900
imp 571 901
imp 517 902
imp 435 903
imp 15 904
imp 9 905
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
all 919
all 920
s 41
* 922 23
s 923
= 247 924
imp 925 6
all 926
imp 927 6
* 2 924
+ 929 16
= 30 930
imp 931 6
all 932
imp 933 6
imp 934 6
imp 928 935
imp 936 6
= 61 44
imp 938 6
all 939
imp 940 6
* 44 211
s 942
= 68 943
imp 944 6
all 945
imp 946 6
* 2 943
+ 948 30
= 441 949
imp 950 6
all 951
imp 952 6
imp 953 6
imp 947 954
imp 955 6
imp 956 311
imp 957 6
imp 958 6
all 959
imp 960 6
imp 961 6
all 962
imp 963 6
imp 964 339
imp 965 6
imp 966 6
imp 84 967
imp 968 6
imp 969 6
all 970
imp 971 6
imp 972 6
all 973
imp 974 6
imp 941 975
all 976
imp 977 6
imp 937 978
imp 979 6
imp 980 6
imp 39 981
imp 982 6
imp 983 6
all 984
imp 985 6
imp 986 6
all 987
imp 988 6
= 42 250
imp 990 6
all 991
imp 992 6
+ 255 40
= 30 994
imp 995 6
all 996
imp 997 6
imp 998 6
imp 993 999
imp 1000 6
= 61 4
imp 1002 6
all 1003
imp 1004 6
* 44 117
s 1006
= 68 1007
imp 1008 6
all 1009
imp 1010 6
v n14
* 2 1007
+ 1013 30
= 1012 1014
imp 1015 6
all 1016
imp 1017 6
imp 1018 6
imp 1011 1019
imp 1020 6
imp 1021 681
imp 1022 6
imp 1023 6
all 1024
imp 1025 6
imp 1026 6
all 1027
imp 1028 6
imp 1029 339
imp 1030 6
imp 1031 6
imp 84 1032
imp 1033 6
imp 1034 6
all 1035
imp 1036 6
imp 1037 6
all 1038
imp 1039 6
imp 1005 1040
all 1041
imp 1042 6
imp 1001 1043
imp 1044 6
imp 1045 6
imp 39 1046
imp 1047 6
imp 1048 6
all 1049
imp 1050 6
imp 1051 6
all 1052
imp 1053 6
* 248 115
s 1055
= 68 1056
imp 1057 6
all 1058
imp 1059 6
* 2 1056
+ 1061 30
= 436 1062
imp 1063 6
all 1064
imp 1065 6
imp 1066 6
imp 1060 1067
imp 1068 6
s 4
+ 1070 2
= 1071 62
imp 1072 6
all 1073
imp 1074 6
imp 1075 108
+ 62 2
= 1077 4
imp 1078 6
all 1079
imp 1080 6
+ 436 16
= 1082 18
= 68 620
imp 1084 6
all 1085
imp 1086 6
imp 1087 170
all 1088
all 1089
s 117
* 1091 23
s 1092
= 174 1093
imp 1094 6
all 1095
imp 1096 6
* 2 1093
+ 1098 43
= 30 1099
imp 1100 6
all 1101
imp 1102 6
imp 1103 6
imp 1097 1104
imp 1105 6
imp 1106 6
imp 1090 1107
imp 1108 6
imp 1109 6
imp 130 1110
imp 1111 6
imp 1112 6
all 1113
imp 1114 6
imp 1115 6
all 1116
imp 1117 6
= 68 1012
imp 1119 6
all 1120
imp 1121 6
imp 1122 170
all 1123
all 1124
* 609 23
s 1126
= 42 1127
imp 1128 6
all 1129
imp 1130 6
* 2 1127
+ 1132 40
= 30 1133
imp 1134 6
all 1135
imp 1136 6
imp 1137 6
imp 1131 1138
imp 1139 6
imp 1140 6
imp 1125 1141
imp 1142 6
imp 1143 6
imp 130 1144
imp 1145 6
imp 1146 6
all 1147
imp 1148 6
imp 1149 6
all 1150
imp 1151 6
imp 1152 282
imp 1153 6
imp 1154 6
imp 1118 1155
imp 1156 6
imp 1157 6
imp 1083 1158
imp 1159 6
imp 1160 6
all 1161
imp 1162 6
imp 1163 6
all 1164
imp 1165 6
imp 1166 6
all 1167
imp 1168 6
imp 1169 6
all 1170
imp 1171 6
imp 1081 1172
imp 1173 6
imp 1076 1174
imp 1175 6
imp 1176 308
imp 1177 6
imp 1178 6
imp 1069 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
imp 1184 6
all 1185
imp 1186 6
+ 23 2
= 30 1188
imp 1189 6
imp 1187 1190
imp 1191 6
imp 1192 6
imp 1054 1193
imp 1194 6
imp 1195 6
all 1196
imp 1197 6
imp 1198 6
all 1199
imp 1200 6
imp 989 1201
all 1202
all 1203
all 1204
all 1205
all 1206
= 174 4
imp 1208 6
all 1209
imp 1210 6
* 1070 175
s 1212
= 68 1213
imp 1214 6
all 1215
imp 1216 6
* 2 1213
+ 1218 30
= 479 1219
imp 1220 6
all 1221
imp 1222 6
imp 1223 6
imp 1217 1224
imp 1225 6
s 115
+ 1227 2
= 1228 4
imp 1229 6
all 1230
imp 1231 6
imp 1232 108
+ 4 2
= 1234 115
imp 1235 6
all 1236
imp 1237 6
+ 18 16
= 1239 211
= 68 175
imp 1241 6
all 1242
imp 1243 6
imp 1244 170
all 1245
all 1246
s 1012
* 1248 23
s 1249
= 174 1250
imp 1251 6
all 1252
imp 1253 6
* 2 1250
+ 1255 43
= 30 1256
imp 1257 6
all 1258
imp 1259 6
imp 1260 6
imp 1254 1261
imp 1262 6
imp 1263 6
imp 1247 1264
imp 1265 6
imp 1266 6
imp 130 1267
imp 1268 6
imp 1269 6
all 1270
imp 1271 6
imp 1272 6
all 1273
imp 1274 6
= 42 1093
imp 1276 6
all 1277
imp 1278 6
+ 1098 40
= 30 1280
imp 1281 6
all 1282
imp 1283 6
imp 1284 6
imp 1279 1285
imp 1286 6
imp 1287 6
imp 1090 1288
imp 1289 6
imp 1290 6
imp 130 1291
imp 1292 6
imp 1293 6
all 1294
imp 1295 6
imp 1296 6
all 1297
imp 1298 6
imp 1299 282
imp 1300 6
imp 1301 6
imp 1275 1302
imp 1303 6
imp 1304 6
imp 1240 1305
imp 1306 6
imp 1307 6
all 1308
imp 1309 6
imp 1310 6
all 1311
imp 1312 6
imp 1313 6
all 1314
imp 1315 6
imp 1316 6
all 1317
imp 1318 6
imp 1238 1319
imp 1320 6
imp 1233 1321
imp 1322 6
= 43 276
imp 1324 6
imp 1323 1325
imp 1326 6
imp 1327 6
imp 1226 1328
imp 1329 6
imp 1330 6
all 1331
imp 1332 6
imp 1333 6
all 1334
imp 1335 6
* 1070 1012
s 1337
= 68 1338
imp 1339 6
all 1340
imp 1341 6
* 2 1338
+ 1343 30
= 620 1344
imp 1345 6
all 1346
imp 1347 6
imp 1348 6
imp 1342 1349
imp 1350 6
= 40 276
imp 1352 6
imp 1323 1353
imp 1354 6
imp 1355 6
imp 1351 1356
imp 1357 6
imp 1358 6
all 1359
imp 1360 6
imp 1361 6
all 1362
imp 1363 6
* 1070 441
s 1365
= 68 1366
imp 1367 6
all 1368
imp 1369 6
* 2 1366
+ 1371 30
= 117 1372
imp 1373 6
all 1374
imp 1375 6
imp 1376 6
imp 1370 1377
imp 1378 6
= 16 276
imp 1380 6
imp 1323 1381
imp 1382 6
imp 1383 6
imp 1379 1384
imp 1385 6
imp 1386 6
all 1387
imp 1388 6
imp 1389 6
all 1390
imp 1391 6
* 1070 18
s 1393
= 68 1394
imp 1395 6
all 1396
imp 1397 6
* 2 1394
+ 1399 30
= 211 1400
imp 1401 6
all 1402
imp 1403 6
imp 1404 6
imp 1398 1405
imp 1406 6
imp 1323 308
imp 1408 6
imp 1409 6
imp 1407 1410
imp 1411 6
imp 1412 6
all 1413
imp 1414 6
imp 1415 6
all 1416
imp 1417 6
= 43 489
imp 1419 6
all 1420
imp 1421 6
imp 1422 6
= 61 1338
imp 1424 6
all 1425
imp 1426 6
+ 1343 23
= 620 1428
imp 1429 6
all 1430
imp 1431 6
imp 1432 6
imp 1427 1433
imp 1434 6
= 23 2
imp 1435 1436
imp 1226 1437
all 1438
all 1439
imp 1423 1440
+ 320 0
= 17 1442
imp 1441 1443
imp 1418 1444
imp 1392 1445
imp 1364 1446
imp 1336 1447
imp 571 1448
imp 517 1449
imp 1211 1450
all 1451
all 1452
all 1453
all 1454
all 1455
all 1456
all 1457
all 1458
all 1459
all 1460
all 1461
all 1462
all 1463
all 1464
all 1465
= 3 40
imp 1467 6
all 1468
imp 1469 6
= 11 40
imp 1471 6
all 1472
imp 1473 6
= 1188 40
imp 1475 6
all 1476
imp 1477 6
= 17 4
imp 1479 6
all 1480
imp 1481 6
imp 608 311
imp 1483 6
imp 1484 6
all 1485
imp 1486 6
imp 1487 6
all 1488
imp 1489 6
imp 1490 339
imp 1491 6
imp 1492 6
imp 84 1493
imp 1494 6
imp 1495 6
all 1496
imp 1497 6
imp 1498 6
all 1499
imp 1500 6
imp 66 1501
all 1502
imp 1503 6
imp 59 1504
imp 1505 6
imp 1506 6
imp 39 1507
imp 1508 6
imp 1509 6
all 1510
imp 1511 6
imp 1512 6
all 1513
imp 1514 6
imp 741 311
imp 1516 6
imp 1517 6
all 1518
imp 1519 6
imp 1520 6
all 1521
imp 1522 6
imp 1523 339
imp 1524 6
imp 1525 6
imp 84 1526
imp 1527 6
imp 1528 6
all 1529
imp 1530 6
imp 1531 6
all 1532
imp 1533 6
imp 66 1534
all 1535
imp 1536 6
imp 376 1537
imp 1538 6
imp 1539 6
imp 39 1540
imp 1541 6
imp 1542 6
all 1543
imp 1544 6
imp 1545 6
all 1546
imp 1547 6
* 30 43
+ 2 1549
= 23 1550
imp 1548 1551
imp 1515 1552
imp 1482 1553
all 1554
all 1555
all 1556
= 68 62
imp 1558 6
all 1559
imp 1560 6
* 67 436
s 1562
= 61 1563
imp 1564 6
all 1565
imp 1566 6
* 2 1563
+ 1568 23
= 18 1569
imp 1570 6
all 1571
imp 1572 6
imp 1573 6
imp 1567 1574
imp 1575 6
* 41 620
s 1577
= 68 1578
imp 1579 6
all 1580
imp 1581 6
* 2 1578
+ 1583 30
= 175 1584
imp 1585 6
all 1586
imp 1587 6
imp 1588 6
imp 1582 1589
imp 1590 6
* 41 117
s 1592
= 61 1593
imp 1594 6
all 1595
imp 1596 6
* 2 1593
+ 1598 23
= 1012 1599
imp 1600 6
all 1601
imp 1602 6
imp 1603 6
imp 1597 1604
imp 1605 6
imp 1606 502
imp 1607 6
imp 1608 6
imp 1591 1609
imp 1610 6
imp 1611 6
all 1612
imp 1613 6
imp 1614 6
all 1615
imp 1616 6
imp 1576 1617
imp 1561 1618
all 1619
all 1620
* 67 4
s 1622
= 61 1623
imp 1624 6
all 1625
imp 1626 6
* 2 1623
+ 1628 23
= 115 1629
imp 1630 6
all 1631
imp 1632 6
imp 1633 6
imp 1627 1634
imp 1635 6
= 68 1593
imp 1637 6
all 1638
imp 1639 6
+ 1598 30
= 1012 1641
imp 1642 6
all 1643
imp 1644 6
imp 1645 6
imp 1640 1646
imp 1647 6
= 61 1578
imp 1649 6
all 1650
imp 1651 6
+ 1583 23
= 175 1653
imp 1654 6
all 1655
imp 1656 6
imp 1657 6
imp 1652 1658
imp 1659 6
imp 1660 502
imp 1661 6
imp 1662 6
imp 1648 1663
imp 1664 6
imp 1665 6
all 1666
imp 1667 6
imp 1668 6
all 1669
imp 1670 6
imp 1636 1671
imp 1561 1672
all 1673
all 1674
= 247 40
imp 1676 6
all 1677
imp 1678 6
= 11 16
imp 1680 6
all 1681
imp 1682 6
= 16 489
imp 1684 6
all 1685
imp 1686 6
imp 1687 6
* 69 1012
s 1689
= 68 1690
imp 1691 6
all 1692
imp 1693 6
* 2 1690
+ 1695 30
= 620 1696
imp 1697 6
all 1698
imp 1699 6
imp 1700 6
imp 1694 1701
imp 1702 6
* 69 441
s 1704
= 61 1705
imp 1706 6
all 1707
imp 1708 6
* 2 1705
+ 1710 23
= 117 1711
imp 1712 6
all 1713
imp 1714 6
imp 1715 6
imp 1709 1716
imp 1717 6
imp 1718 1436
imp 1703 1719
imp 1688 1720
imp 1683 1721
imp 1679 1722
all 1723
all 1724
all 1725
+ 10 23
+ 1727 2
= 1728 30
imp 1729 6
all 1730
imp 1731 6
+ 10 4
s 1733
* 1734 23
s 1735
= 572 1736
imp 1737 6
all 1738
imp 1739 6
* 2 1736
+ 1741 62
= 30 1742
imp 1743 6
all 1744
imp 1745 6
imp 1746 6
imp 1740 1747
imp 1748 6
+ 10 115
= 61 1750
imp 1751 6
all 1752
imp 1753 6
* 44 384
s 1755
= 68 1756
imp 1757 6
all 1758
imp 1759 6
* 2 1756
+ 1761 30
= 85 1762
imp 1763 6
all 1764
imp 1765 6
imp 1766 6
imp 1760 1767
imp 1768 6
+ 1248 2
= 1770 43
imp 1771 6
all 1772
imp 1773 6
imp 1774 108
= 110 1012
imp 1776 6
all 1777
imp 1778 6
= 116 479
= 68 377
imp 1781 6
all 1782
imp 1783 6
imp 1784 170
all 1785
all 1786
s 622
* 1788 23
s 1789
= 174 1790
imp 1791 6
all 1792
imp 1793 6
* 2 1790
+ 1795 43
= 30 1796
imp 1797 6
all 1798
imp 1799 6
imp 1800 6
imp 1794 1801
imp 1802 6
imp 1803 6
imp 1787 1804
imp 1805 6
imp 1806 6
imp 130 1807
imp 1808 6
imp 1809 6
all 1810
imp 1811 6
imp 1812 6
all 1813
imp 1814 6
imp 1815 285
imp 1816 6
imp 1817 6
imp 1780 1818
imp 1819 6
imp 1820 6
all 1821
imp 1822 6
imp 1823 6
all 1824
imp 1825 6
imp 1826 6
all 1827
imp 1828 6
imp 1829 6
all 1830
imp 1831 6
imp 1779 1832
imp 1833 6
imp 1775 1834
imp 1835 6
imp 1836 308
imp 1837 6
imp 1838 6
imp 1769 1839
imp 1840 6
imp 1841 6
all 1842
imp 1843 6
imp 1844 6
all 1845
imp 1846 6
imp 1847 339
imp 1848 6
imp 1849 6
imp 84 1850
imp 1851 6
imp 1852 6
all 1853
imp 1854 6
imp 1855 6
all 1856
imp 1857 6
imp 1754 1858
all 1859
imp 1860 6
imp 1749 1861
imp 1862 6
imp 1863 6
imp 39 1864
imp 1865 6
imp 1866 6
all 1867
imp 1868 6
imp 1869 6
all 1870
imp 1871 6
= 174 1736
imp 1873 6
all 1874
imp 1875 6
+ 1741 43
= 30 1877
imp 1878 6
all 1879
imp 1880 6
imp 1881 6
imp 1876 1882
imp 1883 6
imp 608 1839
imp 1885 6
imp 1886 6
all 1887
imp 1888 6
imp 1889 6
all 1890
imp 1891 6
imp 1892 339
imp 1893 6
imp 1894 6
imp 84 1895
imp 1896 6
imp 1897 6
all 1898
imp 1899 6
imp 1900 6
all 1901
imp 1902 6
imp 1754 1903
all 1904
imp 1905 6
imp 1884 1906
imp 1907 6
imp 1908 6
imp 39 1909
imp 1910 6
imp 1911 6
all 1912
imp 1913 6
imp 1914 6
all 1915
imp 1916 6
= 42 1736
imp 1918 6
all 1919
imp 1920 6
+ 1741 40
= 30 1922
imp 1923 6
all 1924
imp 1925 6
imp 1926 6
imp 1921 1927
imp 1928 6
imp 741 1839
imp 1930 6
imp 1931 6
all 1932
imp 1933 6
imp 1934 6
all 1935
imp 1936 6
imp 1937 339
imp 1938 6
imp 1939 6
imp 84 1940
imp 1941 6
imp 1942 6
all 1943
imp 1944 6
imp 1945 6
all 1946
imp 1947 6
imp 1754 1948
all 1949
imp 1950 6
imp 1929 1951
imp 1952 6
imp 1953 6
imp 39 1954
imp 1955 6
imp 1956 6
all 1957
imp 1958 6
imp 1959 6
all 1960
imp 1961 6
= 247 1736
imp 1963 6
all 1964
imp 1965 6
+ 1741 16
= 30 1967
imp 1968 6
all 1969
imp 1970 6
imp 1971 6
imp 1966 1972
imp 1973 6
imp 801 1839
imp 1975 6
imp 1976 6
all 1977
imp 1978 6
imp 1979 6
all 1980
imp 1981 6
imp 1982 339
imp 1983 6
imp 1984 6
imp 84 1985
imp 1986 6
imp 1987 6
all 1988
imp 1989 6
imp 1990 6
all 1991
imp 1992 6
imp 1754 1993
all 1994
imp 1995 6
imp 1974 1996
imp 1997 6
imp 1998 6
imp 39 1999
imp 2000 6
imp 2001 6
all 2002
imp 2003 6
imp 2004 6
all 2005
imp 2006 6
* 62 4
+ 320 2008
= 17 2009
imp 2007 2010
imp 1962 2011
imp 1917 2012
imp 1872 2013
all 2014
all 2015
all 2016
all 2017
imp 1732 2018
all 2019
imp 1726 2020
imp 1675 2021
imp 1621 2022
imp 1557 2023
imp 1478 2024
imp 1474 2025
imp 1470 2026
all 2027
all 2028
all 2029
all 2030
all 2031
all 2032
all 2033
all 2034
all 2035
all 2036
all 2037
all 2038
imp 1466 2039
imp 1207 2040
imp 921 2041"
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
= 8 5
bot
imp 31 32
all 33
imp 34 32
all 35
= 8 6
imp 37 32
all 38
imp 39 32
all 40
v n3
+ 42 1
= 43 17
imp 44 32
all 45
imp 46 32
= 25 5
imp 48 32
all 49
imp 50 32
= 43 5
imp 52 32
all 53
imp 54 32
imp 51 55
imp 47 56
all 57
all 58
all 59
s 0
+ 61 1
v n7
= 62 63
imp 64 32
all 65
imp 66 32
s 61
+ 68 1
= 69 63
imp 70 32
all 71
imp 72 32
v n10
= 43 74
imp 75 32
all 76
imp 77 32
* 61 5
s 79
= 62 80
imp 81 32
all 82
imp 83 32
* 1 80
+ 85 0
= 17 86
imp 87 32
all 88
imp 89 32
imp 90 32
imp 84 91
imp 92 32
v n4
s 94
+ 95 1
v n5
s 97
* 98 5
s 99
= 96 100
imp 101 32
all 102
imp 103 32
* 1 100
+ 105 94
= 17 106
imp 107 32
all 108
imp 109 32
imp 110 32
imp 104 111
imp 112 32
v n6
= 7 114
imp 115 32
all 116
imp 117 32
s 17
+ 119 1
s 42
* 121 94
s 122
= 120 123
imp 124 32
all 125
imp 126 32
* 1 123
+ 128 17
= 97 129
imp 130 32
all 131
imp 132 32
imp 133 32
imp 127 134
imp 135 32
v n24
* 98 137
s 138
= 120 139
imp 140 32
all 141
imp 142 32
v n25
* 1 139
+ 145 17
= 144 146
imp 147 32
all 148
imp 149 32
imp 150 32
imp 143 151
imp 152 32
s 74
+ 154 1
= 155 97
imp 156 32
all 157
imp 158 32
= 1 0
imp 159 160
+ 97 1
= 162 74
imp 163 32
all 164
imp 165 32
v n8
+ 167 42
v n13
= 168 169
= 69 80
imp 171 32
all 172
imp 173 32
+ 85 61
= 17 175
imp 176 32
all 177
imp 178 32
imp 179 32
imp 174 180
imp 181 32
v n18
= 120 183
imp 184 32
all 185
imp 186 32
* 119 42
s 188
= 7 189
imp 190 32
all 191
imp 192 32
* 1 189
+ 194 5
= 94 195
imp 196 32
all 197
imp 198 32
imp 199 32
imp 193 200
imp 201 32
* 119 5
s 203
+ 204 1
s 119
* 206 42
s 207
= 205 208
imp 209 32
all 210
imp 211 32
* 1 208
+ 213 203
= 94 214
imp 215 32
all 216
imp 217 32
imp 218 32
imp 212 219
imp 220 32
imp 202 221
imp 187 222
all 223
all 224
+ 98 1
v n16
s 227
* 228 5
s 229
= 226 230
imp 231 32
all 232
imp 233 32
* 1 230
+ 235 97
= 17 236
imp 237 32
all 238
imp 239 32
imp 240 32
imp 234 241
imp 242 32
imp 243 32
imp 225 244
imp 245 32
imp 246 32
imp 182 247
imp 248 32
imp 249 32
all 250
imp 251 32
imp 252 32
all 253
imp 254 32
= 120 169
imp 256 32
all 257
imp 258 32
imp 259 222
all 260
all 261
v n11
s 263
* 264 5
s 265
= 96 266
imp 267 32
all 268
imp 269 32
* 1 266
+ 271 94
= 17 272
imp 273 32
all 274
imp 275 32
imp 276 32
imp 270 277
imp 278 32
imp 279 32
imp 262 280
imp 281 32
imp 282 32
imp 182 283
imp 284 32
imp 285 32
all 286
imp 287 32
imp 288 32
all 289
imp 290 32
= 120 167
imp 292 32
all 293
imp 294 32
imp 295 222
all 296
all 297
+ 121 1
s 114
* 300 5
s 301
= 299 302
imp 303 32
all 304
imp 305 32
* 1 302
+ 307 42
= 17 308
imp 309 32
all 310
imp 311 32
imp 312 32
imp 306 313
imp 314 32
imp 315 32
imp 298 316
imp 317 32
imp 318 32
imp 182 319
imp 320 32
imp 321 32
all 322
imp 323 32
imp 324 32
all 325
imp 326 32
* 5 1
* 328 94
= 329 17
imp 330 32
imp 327 331
imp 332 32
imp 333 32
imp 291 334
imp 335 32
imp 336 32
imp 255 337
imp 338 32
imp 339 32
imp 170 340
imp 341 32
imp 342 32
all 343
imp 344 32
imp 345 32
all 346
imp 347 32
imp 348 32
all 349
imp 350 32
imp 351 32
all 352
imp 353 32
imp 166 354
imp 355 32
imp 161 356
imp 357 32
= 17 328
imp 359 32
imp 358 360
imp 361 32
imp 362 32
imp 153 363
imp 364 32
imp 365 32
all 366
imp 367 32
imp 368 32
all 369
imp 370 32
s 18
+ 372 1
s 121
* 374 94
s 375
= 373 376
imp 377 32
all 378
imp 379 32
* 1 376
+ 381 18
= 97 382
imp 383 32
all 384
imp 385 32
imp 386 32
imp 380 387
imp 388 32
imp 389 32
imp 371 390
imp 391 32
imp 392 32
imp 136 393
imp 394 32
imp 395 32
all 396
imp 397 32
imp 398 32
all 399
imp 400 32
imp 118 401
all 402
imp 403 32
imp 113 404
imp 405 32
imp 406 32
imp 93 407
imp 408 32
imp 409 32
all 410
imp 411 32
imp 412 32
all 413
imp 414 32
= 299 100
imp 416 32
all 417
imp 418 32
+ 105 42
= 17 420
imp 421 32
all 422
imp 423 32
imp 424 32
imp 419 425
imp 426 32
v n22
* 98 428
s 429
= 120 430
imp 431 32
all 432
imp 433 32
v n23
* 1 430
+ 436 17
= 435 437
imp 438 32
all 439
imp 440 32
imp 441 32
imp 434 442
imp 443 32
imp 444 363
imp 445 32
imp 446 32
all 447
imp 448 32
imp 449 32
all 450
imp 451 32
imp 452 390
imp 453 32
imp 454 32
imp 136 455
imp 456 32
imp 457 32
all 458
imp 459 32
imp 460 32
all 461
imp 462 32
imp 118 463
all 464
imp 465 32
imp 427 466
imp 467 32
imp 468 32
imp 93 469
imp 470 32
imp 471 32
all 472
imp 473 32
imp 474 32
all 475
imp 476 32
* 17 167
+ 1 478
= 5 479
imp 477 480
imp 415 481
imp 78 482
all 483
all 484
all 485
v n9
= 120 487
imp 488 32
all 489
imp 490 32
v n12
* 119 492
s 493
= 7 494
imp 495 32
all 496
imp 497 32
* 1 494
+ 499 5
= 169 500
imp 501 32
all 502
imp 503 32
imp 504 32
imp 498 505
imp 506 32
* 95 183
s 508
= 120 509
imp 510 32
all 511
imp 512 32
v n19
* 1 509
+ 515 17
= 514 516
imp 517 32
all 518
imp 519 32
imp 520 32
imp 513 521
imp 522 32
* 95 227
s 524
= 7 525
imp 526 32
all 527
imp 528 32
v n17
* 1 525
+ 531 5
= 530 532
imp 533 32
all 534
imp 535 32
imp 536 32
imp 529 537
imp 538 32
+ 1 1
= 94 540
imp 541 32
all 542
imp 543 32
= 17 5
imp 544 545
imp 544 32
= 17 1
imp 547 548
imp 549 32
imp 546 550
imp 551 32
imp 552 32
imp 539 553
imp 554 32
imp 555 32
imp 523 556
imp 557 32
imp 558 32
all 559
imp 560 32
imp 561 32
all 562
imp 563 32
imp 507 564
imp 491 565
all 566
all 567
* 119 74
s 569
= 7 570
imp 571 32
all 572
imp 573 32
* 1 570
+ 575 5
= 263 576
imp 577 32
all 578
imp 579 32
imp 580 32
imp 574 581
imp 582 32
= 120 525
imp 584 32
all 585
imp 586 32
+ 531 17
= 530 588
imp 589 32
all 590
imp 591 32
imp 592 32
imp 587 593
imp 594 32
= 7 509
imp 596 32
all 597
imp 598 32
+ 515 5
= 514 600
imp 601 32
all 602
imp 603 32
imp 604 32
imp 599 605
imp 606 32
imp 607 553
imp 608 32
imp 609 32
imp 595 610
imp 611 32
imp 612 32
all 613
imp 614 32
imp 615 32
all 616
imp 617 32
imp 583 618
imp 491 619
all 620
all 621
+ 300 1
s 68
* 624 5
s 625
= 623 626
imp 627 32
all 628
imp 629 32
* 1 626
+ 631 114
= 17 632
imp 633 32
all 634
imp 635 32
imp 636 32
imp 630 637
imp 638 32
= 7 68
imp 640 32
all 641
imp 642 32
v n21
* 98 644
s 645
= 120 646
imp 647 32
all 648
imp 649 32
* 1 646
+ 651 17
= 428 652
imp 653 32
all 654
imp 655 32
imp 656 32
imp 650 657
imp 658 32
s 492
+ 660 1
= 661 97
imp 662 32
all 663
imp 664 32
imp 665 160
= 162 492
imp 667 32
all 668
imp 669 32
v n15
= 168 671
v n20
= 120 673
imp 674 32
all 675
imp 676 32
imp 677 222
all 678
all 679
s 183
* 681 5
s 682
= 226 683
imp 684 32
all 685
imp 686 32
* 1 683
+ 688 97
= 17 689
imp 690 32
all 691
imp 692 32
imp 693 32
imp 687 694
imp 695 32
imp 696 32
imp 680 697
imp 698 32
imp 699 32
imp 182 700
imp 701 32
imp 702 32
all 703
imp 704 32
imp 705 32
all 706
imp 707 32
imp 708 337
imp 709 32
imp 710 32
imp 672 711
imp 712 32
imp 713 32
all 714
imp 715 32
imp 716 32
all 717
imp 718 32
imp 719 32
all 720
imp 721 32
imp 722 32
all 723
imp 724 32
imp 670 725
imp 726 32
imp 666 727
imp 728 32
imp 729 360
imp 730 32
imp 731 32
imp 659 732
imp 733 32
imp 734 32
all 735
imp 736 32
imp 737 32
all 738
imp 739 32
imp 740 390
imp 741 32
imp 742 32
imp 136 743
imp 744 32
imp 745 32
all 746
imp 747 32
imp 748 32
all 749
imp 750 32
imp 643 751
all 752
imp 753 32
imp 639 754
imp 755 32
imp 756 32
imp 93 757
imp 758 32
imp 759 32
all 760
imp 761 32
imp 762 32
all 763
imp 764 32
= 226 626
imp 766 32
all 767
imp 768 32
+ 631 97
= 17 770
imp 771 32
all 772
imp 773 32
imp 774 32
imp 769 775
imp 776 32
* 98 514
s 778
= 120 779
imp 780 32
all 781
imp 782 32
* 1 779
+ 784 17
= 673 785
imp 786 32
all 787
imp 788 32
imp 789 32
imp 783 790
imp 791 32
imp 792 732
imp 793 32
imp 794 32
all 795
imp 796 32
imp 797 32
all 798
imp 799 32
imp 800 390
imp 801 32
imp 802 32
imp 136 803
imp 804 32
imp 805 32
all 806
imp 807 32
imp 808 32
all 809
imp 810 32
imp 643 811
all 812
imp 813 32
imp 777 814
imp 815 32
imp 816 32
imp 93 817
imp 818 32
imp 819 32
all 820
imp 821 32
imp 822 32
all 823
imp 824 32
= 96 626
imp 826 32
all 827
imp 828 32
+ 631 94
= 17 830
imp 831 32
all 832
imp 833 32
imp 834 32
imp 829 835
imp 836 32
* 98 530
s 838
= 120 839
imp 840 32
all 841
imp 842 32
* 1 839
+ 844 17
= 183 845
imp 846 32
all 847
imp 848 32
imp 849 32
imp 843 850
imp 851 32
imp 852 732
imp 853 32
imp 854 32
all 855
imp 856 32
imp 857 32
all 858
imp 859 32
imp 860 390
imp 861 32
imp 862 32
imp 136 863
imp 864 32
imp 865 32
all 866
imp 867 32
imp 868 32
all 869
imp 870 32
imp 643 871
all 872
imp 873 32
imp 837 874
imp 875 32
imp 876 32
imp 93 877
imp 878 32
imp 879 32
all 880
imp 881 32
imp 882 32
all 883
imp 884 32
= 299 626
imp 886 32
all 887
imp 888 32
+ 631 42
= 17 890
imp 891 32
all 892
imp 893 32
imp 894 32
imp 889 895
imp 896 32
* 98 671
s 898
= 120 899
imp 900 32
all 901
imp 902 32
* 1 899
+ 904 17
= 227 905
imp 906 32
all 907
imp 908 32
imp 909 32
imp 903 910
imp 911 32
imp 912 732
imp 913 32
imp 914 32
all 915
imp 916 32
imp 917 32
all 918
imp 919 32
imp 920 390
imp 921 32
imp 922 32
imp 136 923
imp 924 32
imp 925 32
all 926
imp 927 32
imp 928 32
all 929
imp 930 32
imp 643 931
all 932
imp 933 32
imp 897 934
imp 935 32
imp 936 32
imp 93 937
imp 938 32
imp 939 32
all 940
imp 941 32
imp 942 32
all 943
imp 944 32
* 94 97
+ 18 946
= 43 947
imp 945 948
imp 885 949
imp 825 950
imp 765 951
imp 622 952
imp 568 953
imp 486 954
imp 73 955
imp 67 956
all 957
all 958
all 959
all 960
all 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
imp 972 972
s 95
* 974 5
s 975
= 299 976
imp 977 32
all 978
imp 979 32
* 1 976
+ 981 42
= 17 982
imp 983 32
all 984
imp 985 32
imp 986 32
imp 980 987
imp 988 32
= 7 98
imp 990 32
all 991
imp 992 32
* 98 263
s 994
= 120 995
imp 996 32
all 997
imp 998 32
* 1 995
+ 1000 17
= 492 1001
imp 1002 32
all 1003
imp 1004 32
imp 1005 32
imp 999 1006
imp 1007 32
imp 1008 363
imp 1009 32
imp 1010 32
all 1011
imp 1012 32
imp 1013 32
all 1014
imp 1015 32
imp 1016 390
imp 1017 32
imp 1018 32
imp 136 1019
imp 1020 32
imp 1021 32
all 1022
imp 1023 32
imp 1024 32
all 1025
imp 1026 32
imp 993 1027
all 1028
imp 1029 32
imp 989 1030
imp 1031 32
imp 1032 32
imp 93 1033
imp 1034 32
imp 1035 32
all 1036
imp 1037 32
imp 1038 32
all 1039
imp 1040 32
= 96 302
imp 1042 32
all 1043
imp 1044 32
+ 307 94
= 17 1046
imp 1047 32
all 1048
imp 1049 32
imp 1050 32
imp 1045 1051
imp 1052 32
= 7 63
imp 1054 32
all 1055
imp 1056 32
* 98 169
s 1058
= 120 1059
imp 1060 32
all 1061
imp 1062 32
v n14
* 1 1059
+ 1065 17
= 1064 1066
imp 1067 32
all 1068
imp 1069 32
imp 1070 32
imp 1063 1071
imp 1072 32
imp 1073 732
imp 1074 32
imp 1075 32
all 1076
imp 1077 32
imp 1078 32
all 1079
imp 1080 32
imp 1081 390
imp 1082 32
imp 1083 32
imp 136 1084
imp 1085 32
imp 1086 32
all 1087
imp 1088 32
imp 1089 32
all 1090
imp 1091 32
imp 1057 1092
all 1093
imp 1094 32
imp 1053 1095
imp 1096 32
imp 1097 32
imp 93 1098
imp 1099 32
imp 1100 32
all 1101
imp 1102 32
imp 1103 32
all 1104
imp 1105 32
* 300 167
s 1107
= 120 1108
imp 1109 32
all 1110
imp 1111 32
* 1 1108
+ 1113 17
= 487 1114
imp 1115 32
all 1116
imp 1117 32
imp 1118 32
imp 1112 1119
imp 1120 32
s 63
+ 1122 1
= 1123 114
imp 1124 32
all 1125
imp 1126 32
imp 1127 160
+ 114 1
= 1129 63
imp 1130 32
all 1131
imp 1132 32
+ 487 42
= 1134 74
= 120 671
imp 1136 32
all 1137
imp 1138 32
imp 1139 222
all 1140
all 1141
s 169
* 1143 5
s 1144
= 226 1145
imp 1146 32
all 1147
imp 1148 32
* 1 1145
+ 1150 97
= 17 1151
imp 1152 32
all 1153
imp 1154 32
imp 1155 32
imp 1149 1156
imp 1157 32
imp 1158 32
imp 1142 1159
imp 1160 32
imp 1161 32
imp 182 1162
imp 1163 32
imp 1164 32
all 1165
imp 1166 32
imp 1167 32
all 1168
imp 1169 32
= 120 1064
imp 1171 32
all 1172
imp 1173 32
imp 1174 222
all 1175
all 1176
* 660 5
s 1178
= 96 1179
imp 1180 32
all 1181
imp 1182 32
* 1 1179
+ 1184 94
= 17 1185
imp 1186 32
all 1187
imp 1188 32
imp 1189 32
imp 1183 1190
imp 1191 32
imp 1192 32
imp 1177 1193
imp 1194 32
imp 1195 32
imp 182 1196
imp 1197 32
imp 1198 32
all 1199
imp 1200 32
imp 1201 32
all 1202
imp 1203 32
imp 1204 334
imp 1205 32
imp 1206 32
imp 1170 1207
imp 1208 32
imp 1209 32
imp 1135 1210
imp 1211 32
imp 1212 32
all 1213
imp 1214 32
imp 1215 32
all 1216
imp 1217 32
imp 1218 32
all 1219
imp 1220 32
imp 1221 32
all 1222
imp 1223 32
imp 1133 1224
imp 1225 32
imp 1128 1226
imp 1227 32
imp 1228 360
imp 1229 32
imp 1230 32
imp 1121 1231
imp 1232 32
imp 1233 32
all 1234
imp 1235 32
imp 1236 32
all 1237
imp 1238 32
= 17 8
imp 1240 32
imp 1239 1241
imp 1242 32
imp 1243 32
imp 1106 1244
imp 1245 32
imp 1246 32
all 1247
imp 1248 32
imp 1249 32
all 1250
imp 1251 32
imp 1041 1252
all 1253
all 1254
all 1255
all 1256
all 1257
imp 1258 1258
= 226 63
imp 1260 32
all 1261
imp 1262 32
* 1122 227
s 1264
= 120 1265
imp 1266 32
all 1267
imp 1268 32
* 1 1265
+ 1270 17
= 530 1271
imp 1272 32
all 1273
imp 1274 32
imp 1275 32
imp 1269 1276
imp 1277 32
s 167
+ 1279 1
= 1280 63
imp 1281 32
all 1282
imp 1283 32
imp 1284 160
+ 63 1
= 1286 167
imp 1287 32
all 1288
imp 1289 32
+ 74 42
= 1291 263
= 120 227
imp 1293 32
all 1294
imp 1295 32
imp 1296 222
all 1297
all 1298
s 1064
* 1300 5
s 1301
= 226 1302
imp 1303 32
all 1304
imp 1305 32
* 1 1302
+ 1307 97
= 17 1308
imp 1309 32
all 1310
imp 1311 32
imp 1312 32
imp 1306 1313
imp 1314 32
imp 1315 32
imp 1299 1316
imp 1317 32
imp 1318 32
imp 182 1319
imp 1320 32
imp 1321 32
all 1322
imp 1323 32
imp 1324 32
all 1325
imp 1326 32
= 96 1145
imp 1328 32
all 1329
imp 1330 32
+ 1150 94
= 17 1332
imp 1333 32
all 1334
imp 1335 32
imp 1336 32
imp 1331 1337
imp 1338 32
imp 1339 32
imp 1142 1340
imp 1341 32
imp 1342 32
imp 182 1343
imp 1344 32
imp 1345 32
all 1346
imp 1347 32
imp 1348 32
all 1349
imp 1350 32
imp 1351 334
imp 1352 32
imp 1353 32
imp 1327 1354
imp 1355 32
imp 1356 32
imp 1292 1357
imp 1358 32
imp 1359 32
all 1360
imp 1361 32
imp 1362 32
all 1363
imp 1364 32
imp 1365 32
all 1366
imp 1367 32
imp 1368 32
all 1369
imp 1370 32
imp 1290 1371
imp 1372 32
imp 1285 1373
imp 1374 32
= 97 328
imp 1376 32
imp 1375 1377
imp 1378 32
imp 1379 32
imp 1278 1380
imp 1381 32
imp 1382 32
all 1383
imp 1384 32
imp 1385 32
all 1386
imp 1387 32
* 1122 1064
s 1389
= 120 1390
imp 1391 32
all 1392
imp 1393 32
* 1 1390
+ 1395 17
= 671 1396
imp 1397 32
all 1398
imp 1399 32
imp 1400 32
imp 1394 1401
imp 1402 32
= 94 328
imp 1404 32
imp 1375 1405
imp 1406 32
imp 1407 32
imp 1403 1408
imp 1409 32
imp 1410 32
all 1411
imp 1412 32
imp 1413 32
all 1414
imp 1415 32
* 1122 492
s 1417
= 120 1418
imp 1419 32
all 1420
imp 1421 32
* 1 1418
+ 1423 17
= 169 1424
imp 1425 32
all 1426
imp 1427 32
imp 1428 32
imp 1422 1429
imp 1430 32
= 42 328
imp 1432 32
imp 1375 1433
imp 1434 32
imp 1435 32
imp 1431 1436
imp 1437 32
imp 1438 32
all 1439
imp 1440 32
imp 1441 32
all 1442
imp 1443 32
* 1122 74
s 1445
= 120 1446
imp 1447 32
all 1448
imp 1449 32
* 1 1446
+ 1451 17
= 263 1452
imp 1453 32
all 1454
imp 1455 32
imp 1456 32
imp 1450 1457
imp 1458 32
imp 1375 360
imp 1460 32
imp 1461 32
imp 1459 1462
imp 1463 32
imp 1464 32
all 1465
imp 1466 32
imp 1467 32
all 1468
imp 1469 32
= 97 540
imp 1471 32
all 1472
imp 1473 32
imp 1474 32
= 7 1390
imp 1476 32
all 1477
imp 1478 32
+ 1395 5
= 671 1480
imp 1481 32
all 1482
imp 1483 32
imp 1484 32
imp 1479 1485
imp 1486 32
= 5 1
imp 1487 1488
imp 1278 1489
all 1490
all 1491
imp 1475 1492
+ 18 0
= 43 1494
imp 1493 1495
imp 1470 1496
imp 1444 1497
imp 1416 1498
imp 1388 1499
imp 622 1500
imp 568 1501
imp 1263 1502
all 1503
all 1504
all 1505
all 1506
all 1507
all 1508
all 1509
all 1510
all 1511
all 1512
all 1513
all 1514
all 1515
all 1516
all 1517
imp 1518 1518
+ 68 5
+ 1520 1
= 1521 17
imp 1522 32
all 1523
imp 1524 32
+ 68 63
s 1526
* 1527 5
s 1528
= 623 1529
imp 1530 32
all 1531
imp 1532 32
* 1 1529
+ 1534 114
= 17 1535
imp 1536 32
all 1537
imp 1538 32
imp 1539 32
imp 1533 1540
imp 1541 32
+ 68 167
= 7 1543
imp 1544 32
all 1545
imp 1546 32
* 98 435
s 1548
= 120 1549
imp 1550 32
all 1551
imp 1552 32
* 1 1549
+ 1554 17
= 137 1555
imp 1556 32
all 1557
imp 1558 32
imp 1559 32
imp 1553 1560
imp 1561 32
+ 1300 1
= 1563 97
imp 1564 32
all 1565
imp 1566 32
imp 1567 160
= 162 1064
imp 1569 32
all 1570
imp 1571 32
= 168 530
= 120 428
imp 1574 32
all 1575
imp 1576 32
imp 1577 222
all 1578
all 1579
s 673
* 1581 5
s 1582
= 226 1583
imp 1584 32
all 1585
imp 1586 32
* 1 1583
+ 1588 97
= 17 1589
imp 1590 32
all 1591
imp 1592 32
imp 1593 32
imp 1587 1594
imp 1595 32
imp 1596 32
imp 1580 1597
imp 1598 32
imp 1599 32
imp 182 1600
imp 1601 32
imp 1602 32
all 1603
imp 1604 32
imp 1605 32
all 1606
imp 1607 32
imp 1608 337
imp 1609 32
imp 1610 32
imp 1573 1611
imp 1612 32
imp 1613 32
all 1614
imp 1615 32
imp 1616 32
all 1617
imp 1618 32
imp 1619 32
all 1620
imp 1621 32
imp 1622 32
all 1623
imp 1624 32
imp 1572 1625
imp 1626 32
imp 1568 1627
imp 1628 32
imp 1629 360
imp 1630 32
imp 1631 32
imp 1562 1632
imp 1633 32
imp 1634 32
all 1635
imp 1636 32
imp 1637 32
all 1638
imp 1639 32
imp 1640 390
imp 1641 32
imp 1642 32
imp 136 1643
imp 1644 32
imp 1645 32
all 1646
imp 1647 32
imp 1648 32
all 1649
imp 1650 32
imp 1547 1651
all 1652
imp 1653 32
imp 1542 1654
imp 1655 32
imp 1656 32
imp 93 1657
imp 1658 32
imp 1659 32
all 1660
imp 1661 32
imp 1662 32
all 1663
imp 1664 32
= 226 1529
imp 1666 32
all 1667
imp 1668 32
+ 1534 97
= 17 1670
imp 1671 32
all 1672
imp 1673 32
imp 1674 32
imp 1669 1675
imp 1676 32
imp 659 1632
imp 1678 32
imp 1679 32
all 1680
imp 1681 32
imp 1682 32
all 1683
imp 1684 32
imp 1685 390
imp 1686 32
imp 1687 32
imp 136 1688
imp 1689 32
imp 1690 32
all 1691
imp 1692 32
imp 1693 32
all 1694
imp 1695 32
imp 1547 1696
all 1697
imp 1698 32
imp 1677 1699
imp 1700 32
imp 1701 32
imp 93 1702
imp 1703 32
imp 1704 32
all 1705
imp 1706 32
imp 1707 32
all 1708
imp 1709 32
= 96 1529
imp 1711 32
all 1712
imp 1713 32
+ 1534 94
= 17 1715
imp 1716 32
all 1717
imp 1718 32
imp 1719 32
imp 1714 1720
imp 1721 32
imp 792 1632
imp 1723 32
imp 1724 32
all 1725
imp 1726 32
imp 1727 32
all 1728
imp 1729 32
imp 1730 390
imp 1731 32
imp 1732 32
imp 136 1733
imp 1734 32
imp 1735 32
all 1736
imp 1737 32
imp 1738 32
all 1739
imp 1740 32
imp 1547 1741
all 1742
imp 1743 32
imp 1722 1744
imp 1745 32
imp 1746 32
imp 93 1747
imp 1748 32
imp 1749 32
all 1750
imp 1751 32
imp 1752 32
all 1753
imp 1754 32
= 299 1529
imp 1756 32
all 1757
imp 1758 32
+ 1534 42
= 17 1760
imp 1761 32
all 1762
imp 1763 32
imp 1764 32
imp 1759 1765
imp 1766 32
imp 852 1632
imp 1768 32
imp 1769 32
all 1770
imp 1771 32
imp 1772 32
all 1773
imp 1774 32
imp 1775 390
imp 1776 32
imp 1777 32
imp 136 1778
imp 1779 32
imp 1780 32
all 1781
imp 1782 32
imp 1783 32
all 1784
imp 1785 32
imp 1547 1786
all 1787
imp 1788 32
imp 1767 1789
imp 1790 32
imp 1791 32
imp 93 1792
imp 1793 32
imp 1794 32
all 1795
imp 1796 32
imp 1797 32
all 1798
imp 1799 32
* 114 63
+ 18 1801
= 43 1802
imp 1800 1803
imp 1755 1804
imp 1710 1805
imp 1665 1806
all 1807
all 1808
all 1809
all 1810
imp 1525 1811
+ 68 6
+ 1813 1
= 1814 17
imp 1815 32
all 1816
imp 1817 32
+ 68 1122
s 1819
* 1820 5
s 1821
= 623 1822
imp 1823 32
all 1824
imp 1825 32
* 1 1822
+ 1827 114
= 17 1828
imp 1829 32
all 1830
imp 1831 32
imp 1832 32
imp 1826 1833
imp 1834 32
+ 68 1279
= 7 1836
imp 1837 32
all 1838
imp 1839 32
imp 1840 1651
all 1841
imp 1842 32
imp 1835 1843
imp 1844 32
imp 1845 32
imp 93 1846
imp 1847 32
imp 1848 32
all 1849
imp 1850 32
imp 1851 32
all 1852
imp 1853 32
= 226 1822
imp 1855 32
all 1856
imp 1857 32
+ 1827 97
= 17 1859
imp 1860 32
all 1861
imp 1862 32
imp 1863 32
imp 1858 1864
imp 1865 32
imp 1840 1696
all 1867
imp 1868 32
imp 1866 1869
imp 1870 32
imp 1871 32
imp 93 1872
imp 1873 32
imp 1874 32
all 1875
imp 1876 32
imp 1877 32
all 1878
imp 1879 32
= 96 1822
imp 1881 32
all 1882
imp 1883 32
+ 1827 94
= 17 1885
imp 1886 32
all 1887
imp 1888 32
imp 1889 32
imp 1884 1890
imp 1891 32
imp 1840 1741
all 1893
imp 1894 32
imp 1892 1895
imp 1896 32
imp 1897 32
imp 93 1898
imp 1899 32
imp 1900 32
all 1901
imp 1902 32
imp 1903 32
all 1904
imp 1905 32
= 299 1822
imp 1907 32
all 1908
imp 1909 32
+ 1827 42
= 17 1911
imp 1912 32
all 1913
imp 1914 32
imp 1915 32
imp 1910 1916
imp 1917 32
imp 1840 1786
all 1919
imp 1920 32
imp 1918 1921
imp 1922 32
imp 1923 32
imp 93 1924
imp 1925 32
imp 1926 32
all 1927
imp 1928 32
imp 1929 32
all 1930
imp 1931 32
imp 1932 1803
imp 1906 1933
imp 1880 1934
imp 1854 1935
all 1936
all 1937
all 1938
all 1939
imp 1818 1940
imp 1812 1941
all 1942
+ 68 0
+ 1944 1
= 1945 5
imp 1946 32
all 1947
imp 1948 32
s 1944
* 1950 5
s 1951
= 623 1952
imp 1953 32
all 1954
imp 1955 32
* 1 1952
+ 1957 114
= 17 1958
imp 1959 32
all 1960
imp 1961 32
imp 1962 32
imp 1956 1963
imp 1964 32
= 7 1944
imp 1966 32
all 1967
imp 1968 32
+ 1143 1
= 1970 97
imp 1971 32
all 1972
imp 1973 32
imp 1974 160
= 162 169
imp 1976 32
all 1977
imp 1978 32
= 168 227
= 120 644
imp 1981 32
all 1982
imp 1983 32
imp 1984 222
all 1985
all 1986
s 514
* 1988 5
s 1989
= 226 1990
imp 1991 32
all 1992
imp 1993 32
* 1 1990
+ 1995 97
= 17 1996
imp 1997 32
all 1998
imp 1999 32
imp 2000 32
imp 1994 2001
imp 2002 32
imp 2003 32
imp 1987 2004
imp 2005 32
imp 2006 32
imp 182 2007
imp 2008 32
imp 2009 32
all 2010
imp 2011 32
imp 2012 32
all 2013
imp 2014 32
imp 2015 337
imp 2016 32
imp 2017 32
imp 1980 2018
imp 2019 32
imp 2020 32
all 2021
imp 2022 32
imp 2023 32
all 2024
imp 2025 32
imp 2026 32
all 2027
imp 2028 32
imp 2029 32
all 2030
imp 2031 32
imp 1979 2032
imp 2033 32
imp 1975 2034
imp 2035 32
imp 2036 360
imp 2037 32
imp 2038 32
imp 444 2039
imp 2040 32
imp 2041 32
all 2042
imp 2043 32
imp 2044 32
all 2045
imp 2046 32
imp 2047 390
imp 2048 32
imp 2049 32
imp 136 2050
imp 2051 32
imp 2052 32
all 2053
imp 2054 32
imp 2055 32
all 2056
imp 2057 32
imp 1969 2058
all 2059
imp 2060 32
imp 1965 2061
imp 2062 32
imp 2063 32
imp 93 2064
imp 2065 32
imp 2066 32
all 2067
imp 2068 32
imp 2069 32
all 2070
imp 2071 32
= 226 1952
imp 2073 32
all 2074
imp 2075 32
+ 1957 97
= 17 2077
imp 2078 32
all 2079
imp 2080 32
imp 2081 32
imp 2076 2082
imp 2083 32
* 98 673
s 2085
= 120 2086
imp 2087 32
all 2088
imp 2089 32
* 1 2086
+ 2091 17
= 644 2092
imp 2093 32
all 2094
imp 2095 32
imp 2096 32
imp 2090 2097
imp 2098 32
imp 2099 2039
imp 2100 32
imp 2101 32
all 2102
imp 2103 32
imp 2104 32
all 2105
imp 2106 32
imp 2107 390
imp 2108 32
imp 2109 32
imp 136 2110
imp 2111 32
imp 2112 32
all 2113
imp 2114 32
imp 2115 32
all 2116
imp 2117 32
imp 1969 2118
all 2119
imp 2120 32
imp 2084 2121
imp 2122 32
imp 2123 32
imp 93 2124
imp 2125 32
imp 2126 32
all 2127
imp 2128 32
imp 2129 32
all 2130
imp 2131 32
= 96 1952
imp 2133 32
all 2134
imp 2135 32
+ 1957 94
= 17 2137
imp 2138 32
all 2139
imp 2140 32
imp 2141 32
imp 2136 2142
imp 2143 32
* 98 183
s 2145
= 120 2146
imp 2147 32
all 2148
imp 2149 32
* 1 2146
+ 2151 17
= 514 2152
imp 2153 32
all 2154
imp 2155 32
imp 2156 32
imp 2150 2157
imp 2158 32
imp 2159 2039
imp 2160 32
imp 2161 32
all 2162
imp 2163 32
imp 2164 32
all 2165
imp 2166 32
imp 2167 390
imp 2168 32
imp 2169 32
imp 136 2170
imp 2171 32
imp 2172 32
all 2173
imp 2174 32
imp 2175 32
all 2176
imp 2177 32
imp 1969 2178
all 2179
imp 2180 32
imp 2144 2181
imp 2182 32
imp 2183 32
imp 93 2184
imp 2185 32
imp 2186 32
all 2187
imp 2188 32
imp 2189 32
all 2190
imp 2191 32
= 299 1952
imp 2193 32
all 2194
imp 2195 32
+ 1957 42
= 17 2197
imp 2198 32
all 2199
imp 2200 32
imp 2201 32
imp 2196 2202
imp 2203 32
* 98 227
s 2205
= 120 2206
imp 2207 32
all 2208
imp 2209 32
* 1 2206
+ 2211 17
= 530 2212
imp 2213 32
all 2214
imp 2215 32
imp 2216 32
imp 2210 2217
imp 2218 32
imp 2219 2039
imp 2220 32
imp 2221 32
all 2222
imp 2223 32
imp 2224 32
all 2225
imp 2226 32
imp 2227 390
imp 2228 32
imp 2229 32
imp 136 2230
imp 2231 32
imp 2232 32
all 2233
imp 2234 32
imp 2235 32
all 2236
imp 2237 32
imp 1969 2238
all 2239
imp 2240 32
imp 2204 2241
imp 2242 32
imp 2243 32
imp 93 2244
imp 2245 32
imp 2246 32
all 2247
imp 2248 32
imp 2249 32
all 2250
imp 2251 32
* 97 114
+ 18 2253
= 43 2254
imp 2252 2255
imp 2192 2256
imp 2132 2257
imp 2072 2258
all 2259
all 2260
all 2261
all 2262
imp 1949 2263
ind 1812
imp 643 2238
all 2266
imp 2267 32
imp 897 2268
imp 2269 32
imp 2270 32
imp 93 2271
imp 2272 32
imp 2273 32
all 2274
imp 2275 32
imp 2276 32
all 2277
imp 2278 32
imp 643 2178
all 2280
imp 2281 32
imp 837 2282
imp 2283 32
imp 2284 32
imp 93 2285
imp 2286 32
imp 2287 32
all 2288
imp 2289 32
imp 2290 32
all 2291
imp 2292 32
imp 643 2118
all 2294
imp 2295 32
imp 777 2296
imp 2297 32
imp 2298 32
imp 93 2299
imp 2300 32
imp 2301 32
all 2302
imp 2303 32
imp 2304 32
all 2305
imp 2306 32
imp 643 2058
all 2308
imp 2309 32
imp 639 2310
imp 2311 32
imp 2312 32
imp 93 2313
imp 2314 32
imp 2315 32
all 2316
imp 2317 32
imp 2318 32
all 2319
imp 2320 32
= 120 74
imp 2322 32
all 2323
imp 2324 32
* 119 263
s 2326
= 7 2327
imp 2328 32
all 2329
imp 2330 32
* 1 2327
+ 2332 5
= 492 2333
imp 2334 32
all 2335
imp 2336 32
imp 2337 32
imp 2331 2338
imp 2339 32
* 95 530
s 2341
= 120 2342
imp 2343 32
all 2344
imp 2345 32
* 1 2342
+ 2347 17
= 183 2348
imp 2349 32
all 2350
imp 2351 32
imp 2352 32
imp 2346 2353
imp 2354 32
* 95 514
s 2356
= 7 2357
imp 2358 32
all 2359
imp 2360 32
* 1 2357
+ 2362 5
= 673 2363
imp 2364 32
all 2365
imp 2366 32
imp 2367 32
imp 2361 2368
imp 2369 32
imp 2370 553
imp 2371 32
imp 2372 32
imp 2355 2373
imp 2374 32
imp 2375 32
all 2376
imp 2377 32
imp 2378 32
all 2379
imp 2380 32
imp 2340 2381
imp 2325 2382
all 2383
all 2384
* 119 169
s 2386
= 7 2387
imp 2388 32
all 2389
imp 2390 32
* 1 2387
+ 2392 5
= 1064 2393
imp 2394 32
all 2395
imp 2396 32
imp 2397 32
imp 2391 2398
imp 2399 32
= 120 2357
imp 2401 32
all 2402
imp 2403 32
+ 2362 17
= 673 2405
imp 2406 32
all 2407
imp 2408 32
imp 2409 32
imp 2404 2410
imp 2411 32
= 7 2342
imp 2413 32
all 2414
imp 2415 32
+ 2347 5
= 183 2417
imp 2418 32
all 2419
imp 2420 32
imp 2421 32
imp 2416 2422
imp 2423 32
imp 2424 553
imp 2425 32
imp 2426 32
imp 2412 2427
imp 2428 32
imp 2429 32
all 2430
imp 2431 32
imp 2432 32
all 2433
imp 2434 32
imp 2400 2435
imp 2325 2436
all 2437
all 2438
= 43 263
imp 2440 32
all 2441
imp 2442 32
* 98 144
s 2444
= 120 2445
imp 2446 32
all 2447
imp 2448 32
v n26
* 1 2445
+ 2451 17
= 2450 2452
imp 2453 32
all 2454
imp 2455 32
imp 2456 32
imp 2449 2457
imp 2458 32
imp 2459 363
imp 2460 32
imp 2461 32
all 2462
imp 2463 32
imp 2464 32
all 2465
imp 2466 32
imp 2467 390
imp 2468 32
imp 2469 32
imp 136 2470
imp 2471 32
imp 2472 32
all 2473
imp 2474 32
imp 2475 32
all 2476
imp 2477 32
imp 118 2478
all 2479
imp 2480 32
imp 113 2481
imp 2482 32
imp 2483 32
imp 93 2484
imp 2485 32
imp 2486 32
all 2487
imp 2488 32
imp 2489 32
all 2490
imp 2491 32
imp 1562 363
imp 2493 32
imp 2494 32
all 2495
imp 2496 32
imp 2497 32
all 2498
imp 2499 32
imp 2500 390
imp 2501 32
imp 2502 32
imp 136 2503
imp 2504 32
imp 2505 32
all 2506
imp 2507 32
imp 2508 32
all 2509
imp 2510 32
imp 118 2511
all 2512
imp 2513 32
imp 427 2514
imp 2515 32
imp 2516 32
imp 93 2517
imp 2518 32
imp 2519 32
all 2520
imp 2521 32
imp 2522 32
all 2523
imp 2524 32
* 17 487
+ 1 2526
= 5 2527
imp 2525 2528
imp 2492 2529
imp 2443 2530
all 2531
all 2532
all 2533
= 69 167
imp 2535 32
all 2536
imp 2537 32
= 62 167
imp 2539 32
all 2540
imp 2541 32
= 62 487
imp 2543 32
all 2544
imp 2545 32
= 69 487
imp 2547 32
all 2548
imp 2549 32
= 43 492
imp 2551 32
all 2552
imp 2553 32
* 98 2450
s 2555
= 120 2556
imp 2557 32
all 2558
imp 2559 32
v n27
* 1 2556
+ 2562 17
= 2561 2563
imp 2564 32
all 2565
imp 2566 32
imp 2567 32
imp 2560 2568
imp 2569 32
imp 2570 363
imp 2571 32
imp 2572 32
all 2573
imp 2574 32
imp 2575 32
all 2576
imp 2577 32
imp 2578 390
imp 2579 32
imp 2580 32
imp 136 2581
imp 2582 32
imp 2583 32
all 2584
imp 2585 32
imp 2586 32
all 2587
imp 2588 32
imp 118 2589
all 2590
imp 2591 32
imp 113 2592
imp 2593 32
imp 2594 32
imp 93 2595
imp 2596 32
imp 2597 32
all 2598
imp 2599 32
imp 2600 32
all 2601
imp 2602 32
imp 427 404
imp 2604 32
imp 2605 32
imp 93 2606
imp 2607 32
imp 2608 32
all 2609
imp 2610 32
imp 2611 32
all 2612
imp 2613 32
* 17 74
+ 1 2615
= 5 2616
imp 2614 2617
imp 2603 2618
imp 2554 2619
all 2620
all 2621
all 2622
= 120 263
imp 2624 32
all 2625
imp 2626 32
* 119 1064
s 2628
= 7 2629
imp 2630 32
all 2631
imp 2632 32
* 1 2629
+ 2634 5
= 671 2635
imp 2636 32
all 2637
imp 2638 32
imp 2639 32
imp 2633 2640
imp 2641 32
* 95 673
s 2643
= 120 2644
imp 2645 32
all 2646
imp 2647 32
* 1 2644
+ 2649 17
= 644 2650
imp 2651 32
all 2652
imp 2653 32
imp 2654 32
imp 2648 2655
imp 2656 32
imp 2657 610
imp 2658 32
imp 2659 32
all 2660
imp 2661 32
imp 2662 32
all 2663
imp 2664 32
imp 2642 2665
imp 2627 2666
all 2667
all 2668
= 7 2644
imp 2670 32
all 2671
imp 2672 32
+ 2649 5
= 644 2674
imp 2675 32
all 2676
imp 2677 32
imp 2678 32
imp 2673 2679
imp 2680 32
imp 2681 553
imp 2682 32
imp 2683 32
imp 523 2684
imp 2685 32
imp 2686 32
all 2687
imp 2688 32
imp 2689 32
all 2690
imp 2691 32
imp 507 2692
imp 2627 2693
all 2694
all 2695
= 1123 626
imp 2697 32
all 2698
imp 2699 32
+ 631 63
= 17 2701
imp 2702 32
all 2703
imp 2704 32
imp 2705 32
imp 2700 2706
imp 2707 32
imp 643 1651
all 2709
imp 2710 32
imp 2708 2711
imp 2712 32
imp 2713 32
imp 93 2714
imp 2715 32
imp 2716 32
all 2717
imp 2718 32
imp 2719 32
all 2720
imp 2721 32
imp 643 1696
all 2723
imp 2724 32
imp 639 2725
imp 2726 32
imp 2727 32
imp 93 2728
imp 2729 32
imp 2730 32
all 2731
imp 2732 32
imp 2733 32
all 2734
imp 2735 32
imp 643 1741
all 2737
imp 2738 32
imp 777 2739
imp 2740 32
imp 2741 32
imp 93 2742
imp 2743 32
imp 2744 32
all 2745
imp 2746 32
imp 2747 32
all 2748
imp 2749 32
imp 643 1786
all 2751
imp 2752 32
imp 897 2753
imp 2754 32
imp 2755 32
imp 93 2756
imp 2757 32
imp 2758 32
all 2759
imp 2760 32
imp 2761 32
all 2762
imp 2763 32
+ 94 1
+ 42 17
+ 2766 1801
= 2765 2767
imp 2764 2768
imp 2750 2769
imp 2736 2770
imp 2722 2771
imp 2696 2772
imp 2669 2773
imp 2623 2774
imp 2550 2775
imp 2546 2776
= 62 74
imp 2778 32
all 2779
imp 2780 32
= 69 74
imp 2782 32
all 2783
imp 2784 32
= 43 169
imp 2786 32
all 2787
imp 2788 32
* 98 2561
s 2790
= 120 2791
imp 2792 32
all 2793
imp 2794 32
v n28
* 1 2791
+ 2797 17
= 2796 2798
imp 2799 32
all 2800
imp 2801 32
imp 2802 32
imp 2795 2803
imp 2804 32
imp 2805 363
imp 2806 32
imp 2807 32
all 2808
imp 2809 32
imp 2810 32
all 2811
imp 2812 32
imp 2813 390
imp 2814 32
imp 2815 32
imp 136 2816
imp 2817 32
imp 2818 32
all 2819
imp 2820 32
imp 2821 32
all 2822
imp 2823 32
imp 118 2824
all 2825
imp 2826 32
imp 113 2827
imp 2828 32
imp 2829 32
imp 93 2830
imp 2831 32
imp 2832 32
all 2833
imp 2834 32
imp 2835 32
all 2836
imp 2837 32
imp 427 2481
imp 2839 32
imp 2840 32
imp 93 2841
imp 2842 32
imp 2843 32
all 2844
imp 2845 32
imp 2846 32
all 2847
imp 2848 32
* 17 263
+ 1 2850
= 5 2851
imp 2849 2852
imp 2838 2853
imp 2789 2854
all 2855
all 2856
all 2857
= 120 492
imp 2859 32
all 2860
imp 2861 32
* 119 671
s 2863
= 7 2864
imp 2865 32
all 2866
imp 2867 32
* 1 2864
+ 2869 5
= 227 2870
imp 2871 32
all 2872
imp 2873 32
imp 2874 32
imp 2868 2875
imp 2876 32
* 95 644
s 2878
= 120 2879
imp 2880 32
all 2881
imp 2882 32
* 1 2879
+ 2884 17
= 428 2885
imp 2886 32
all 2887
imp 2888 32
imp 2889 32
imp 2883 2890
imp 2891 32
imp 2892 2373
imp 2893 32
imp 2894 32
all 2895
imp 2896 32
imp 2897 32
all 2898
imp 2899 32
imp 2877 2900
imp 2862 2901
all 2902
all 2903
= 7 2879
imp 2905 32
all 2906
imp 2907 32
+ 2884 5
= 428 2909
imp 2910 32
all 2911
imp 2912 32
imp 2913 32
imp 2908 2914
imp 2915 32
imp 2916 553
imp 2917 32
imp 2918 32
imp 2412 2919
imp 2920 32
imp 2921 32
all 2922
imp 2923 32
imp 2924 32
all 2925
imp 2926 32
imp 2400 2927
imp 2862 2928
all 2929
all 2930
= 1280 626
imp 2932 32
all 2933
imp 2934 32
+ 631 167
= 17 2936
imp 2937 32
all 2938
imp 2939 32
imp 2940 32
imp 2935 2941
imp 2942 32
s 671
+ 2944 1
= 2945 97
imp 2946 32
all 2947
imp 2948 32
imp 2949 160
= 162 671
imp 2951 32
all 2952
imp 2953 32
= 168 183
= 120 435
imp 2956 32
all 2957
imp 2958 32
imp 2959 222
all 2960
all 2961
s 644
* 2963 5
s 2964
= 226 2965
imp 2966 32
all 2967
imp 2968 32
* 1 2965
+ 2970 97
= 17 2971
imp 2972 32
all 2973
imp 2974 32
imp 2975 32
imp 2969 2976
imp 2977 32
imp 2978 32
imp 2962 2979
imp 2980 32
imp 2981 32
imp 182 2982
imp 2983 32
imp 2984 32
all 2985
imp 2986 32
imp 2987 32
all 2988
imp 2989 32
imp 2990 337
imp 2991 32
imp 2992 32
imp 2955 2993
imp 2994 32
imp 2995 32
all 2996
imp 2997 32
imp 2998 32
all 2999
imp 3000 32
imp 3001 32
all 3002
imp 3003 32
imp 3004 32
all 3005
imp 3006 32
imp 2954 3007
imp 3008 32
imp 2950 3009
imp 3010 32
imp 3011 360
imp 3012 32
imp 3013 32
imp 153 3014
imp 3015 32
imp 3016 32
all 3017
imp 3018 32
imp 3019 32
all 3020
imp 3021 32
imp 3022 390
imp 3023 32
imp 3024 32
imp 136 3025
imp 3026 32
imp 3027 32
all 3028
imp 3029 32
imp 3030 32
all 3031
imp 3032 32
imp 643 3033
all 3034
imp 3035 32
imp 2943 3036
imp 3037 32
imp 3038 32
imp 93 3039
imp 3040 32
imp 3041 32
all 3042
imp 3043 32
imp 3044 32
all 3045
imp 3046 32
imp 444 3014
imp 3048 32
imp 3049 32
all 3050
imp 3051 32
imp 3052 32
all 3053
imp 3054 32
imp 3055 390
imp 3056 32
imp 3057 32
imp 136 3058
imp 3059 32
imp 3060 32
all 3061
imp 3062 32
imp 3063 32
all 3064
imp 3065 32
imp 643 3066
all 3067
imp 3068 32
imp 2708 3069
imp 3070 32
imp 3071 32
imp 93 3072
imp 3073 32
imp 3074 32
all 3075
imp 3076 32
imp 3077 32
all 3078
imp 3079 32
imp 2099 3014
imp 3081 32
imp 3082 32
all 3083
imp 3084 32
imp 3085 32
all 3086
imp 3087 32
imp 3088 390
imp 3089 32
imp 3090 32
imp 136 3091
imp 3092 32
imp 3093 32
all 3094
imp 3095 32
imp 3096 32
all 3097
imp 3098 32
imp 643 3099
all 3100
imp 3101 32
imp 837 3102
imp 3103 32
imp 3104 32
imp 93 3105
imp 3106 32
imp 3107 32
all 3108
imp 3109 32
imp 3110 32
all 3111
imp 3112 32
imp 2159 3014
imp 3114 32
imp 3115 32
all 3116
imp 3117 32
imp 3118 32
all 3119
imp 3120 32
imp 3121 390
imp 3122 32
imp 3123 32
imp 136 3124
imp 3125 32
imp 3126 32
all 3127
imp 3128 32
imp 3129 32
all 3130
imp 3131 32
imp 643 3132
all 3133
imp 3134 32
imp 897 3135
imp 3136 32
imp 3137 32
imp 93 3138
imp 3139 32
imp 3140 32
all 3141
imp 3142 32
imp 3143 32
all 3144
imp 3145 32
+ 94 5
* 63 167
+ 3147 3148
= 162 3149
imp 3146 3150
imp 3113 3151
imp 3080 3152
imp 3047 3153
imp 2931 3154
imp 2904 3155
imp 2858 3156
imp 2785 3157
imp 2781 3158
all 3159
= 62 263
imp 3161 32
all 3162
imp 3163 32
= 69 263
imp 3165 32
all 3166
imp 3167 32
= 43 1064
imp 3169 32
all 3170
imp 3171 32
* 98 2796
s 3173
= 120 3174
imp 3175 32
all 3176
imp 3177 32
v n29
* 1 3174
+ 3180 17
= 3179 3181
imp 3182 32
all 3183
imp 3184 32
imp 3185 32
imp 3178 3186
imp 3187 32
imp 3188 363
imp 3189 32
imp 3190 32
all 3191
imp 3192 32
imp 3193 32
all 3194
imp 3195 32
imp 3196 390
imp 3197 32
imp 3198 32
imp 136 3199
imp 3200 32
imp 3201 32
all 3202
imp 3203 32
imp 3204 32
all 3205
imp 3206 32
imp 118 3207
all 3208
imp 3209 32
imp 113 3210
imp 3211 32
imp 3212 32
imp 93 3213
imp 3214 32
imp 3215 32
all 3216
imp 3217 32
imp 3218 32
all 3219
imp 3220 32
imp 427 2592
imp 3222 32
imp 3223 32
imp 93 3224
imp 3225 32
imp 3226 32
all 3227
imp 3228 32
imp 3229 32
all 3230
imp 3231 32
* 17 492
+ 1 3233
= 5 3234
imp 3232 3235
imp 3221 3236
imp 3172 3237
all 3238
all 3239
all 3240
* 119 227
s 3242
= 7 3243
imp 3244 32
all 3245
imp 3246 32
* 1 3243
+ 3248 5
= 530 3249
imp 3250 32
all 3251
imp 3252 32
imp 3253 32
imp 3247 3254
imp 3255 32
* 95 428
s 3257
= 120 3258
imp 3259 32
all 3260
imp 3261 32
* 1 3258
+ 3263 17
= 435 3264
imp 3265 32
all 3266
imp 3267 32
imp 3268 32
imp 3262 3269
imp 3270 32
imp 3271 2684
imp 3272 32
imp 3273 32
all 3274
imp 3275 32
imp 3276 32
all 3277
imp 3278 32
imp 3256 3279
imp 259 3280
all 3281
all 3282
= 7 3258
imp 3284 32
all 3285
imp 3286 32
+ 3263 5
= 435 3288
imp 3289 32
all 3290
imp 3291 32
imp 3292 32
imp 3287 3293
imp 3294 32
imp 3295 553
imp 3296 32
imp 3297 32
imp 2657 3298
imp 3299 32
imp 3300 32
all 3301
imp 3302 32
imp 3303 32
all 3304
imp 3305 32
imp 2642 3306
imp 259 3307
all 3308
all 3309
s 487
+ 3311 1
= 3312 626
imp 3313 32
all 3314
imp 3315 32
+ 631 487
= 17 3317
imp 3318 32
all 3319
imp 3320 32
imp 3321 32
imp 3316 3322
imp 3323 32
+ 228 1
= 3325 97
imp 3326 32
all 3327
imp 3328 32
imp 3329 160
= 162 227
imp 3331 32
all 3332
imp 3333 32
= 168 514
= 120 137
imp 3336 32
all 3337
imp 3338 32
imp 3339 222
all 3340
all 3341
s 428
* 3343 5
s 3344
= 226 3345
imp 3346 32
all 3347
imp 3348 32
* 1 3345
+ 3350 97
= 17 3351
imp 3352 32
all 3353
imp 3354 32
imp 3355 32
imp 3349 3356
imp 3357 32
imp 3358 32
imp 3342 3359
imp 3360 32
imp 3361 32
imp 182 3362
imp 3363 32
imp 3364 32
all 3365
imp 3366 32
imp 3367 32
all 3368
imp 3369 32
imp 3370 337
imp 3371 32
imp 3372 32
imp 3335 3373
imp 3374 32
imp 3375 32
all 3376
imp 3377 32
imp 3378 32
all 3379
imp 3380 32
imp 3381 32
all 3382
imp 3383 32
imp 3384 32
all 3385
imp 3386 32
imp 3334 3387
imp 3388 32
imp 3330 3389
imp 3390 32
imp 3391 360
imp 3392 32
imp 3393 32
imp 2459 3394
imp 3395 32
imp 3396 32
all 3397
imp 3398 32
imp 3399 32
all 3400
imp 3401 32
imp 3402 390
imp 3403 32
imp 3404 32
imp 136 3405
imp 3406 32
imp 3407 32
all 3408
imp 3409 32
imp 3410 32
all 3411
imp 3412 32
imp 643 3413
all 3414
imp 3415 32
imp 3324 3416
imp 3417 32
imp 3418 32
imp 93 3419
imp 3420 32
imp 3421 32
all 3422
imp 3423 32
imp 3424 32
all 3425
imp 3426 32
imp 1562 3394
imp 3428 32
imp 3429 32
all 3430
imp 3431 32
imp 3432 32
all 3433
imp 3434 32
imp 3435 390
imp 3436 32
imp 3437 32
imp 136 3438
imp 3439 32
imp 3440 32
all 3441
imp 3442 32
imp 3443 32
all 3444
imp 3445 32
imp 643 3446
all 3447
imp 3448 32
imp 777 3449
imp 3450 32
imp 3451 32
imp 93 3452
imp 3453 32
imp 3454 32
all 3455
imp 3456 32
imp 3457 32
all 3458
imp 3459 32
imp 659 3394
imp 3461 32
imp 3462 32
all 3463
imp 3464 32
imp 3465 32
all 3466
imp 3467 32
imp 3468 390
imp 3469 32
imp 3470 32
imp 136 3471
imp 3472 32
imp 3473 32
all 3474
imp 3475 32
imp 3476 32
all 3477
imp 3478 32
imp 643 3479
all 3480
imp 3481 32
imp 837 3482
imp 3483 32
imp 3484 32
imp 93 3485
imp 3486 32
imp 3487 32
all 3488
imp 3489 32
imp 3490 32
all 3491
imp 3492 32
imp 792 3394
imp 3494 32
imp 3495 32
all 3496
imp 3497 32
imp 3498 32
all 3499
imp 3500 32
imp 3501 390
imp 3502 32
imp 3503 32
imp 136 3504
imp 3505 32
imp 3506 32
all 3507
imp 3508 32
imp 3509 32
all 3510
imp 3511 32
imp 643 3512
all 3513
imp 3514 32
imp 897 3515
imp 3516 32
imp 3517 32
imp 93 3518
imp 3519 32
imp 3520 32
all 3521
imp 3522 32
imp 3523 32
all 3524
imp 3525 32
* 167 487
+ 18 3527
= 1129 3528
imp 3526 3529
imp 3493 3530
imp 3460 3531
imp 3427 3532
imp 3310 3533
imp 3283 3534
imp 3241 3535
imp 3168 3536
imp 3164 3537
all 3538
all 3539
= 62 492
imp 3541 32
all 3542
imp 3543 32
= 69 492
imp 3545 32
all 3546
imp 3547 32
= 43 671
imp 3549 32
all 3550
imp 3551 32
* 98 3179
s 3553
= 120 3554
imp 3555 32
all 3556
imp 3557 32
v n30
* 1 3554
+ 3560 17
= 3559 3561
imp 3562 32
all 3563
imp 3564 32
imp 3565 32
imp 3558 3566
imp 3567 32
imp 3568 363
imp 3569 32
imp 3570 32
all 3571
imp 3572 32
imp 3573 32
all 3574
imp 3575 32
imp 3576 390
imp 3577 32
imp 3578 32
imp 136 3579
imp 3580 32
imp 3581 32
all 3582
imp 3583 32
imp 3584 32
all 3585
imp 3586 32
imp 118 3587
all 3588
imp 3589 32
imp 113 3590
imp 3591 32
imp 3592 32
imp 93 3593
imp 3594 32
imp 3595 32
all 3596
imp 3597 32
imp 3598 32
all 3599
imp 3600 32
imp 427 2827
imp 3602 32
imp 3603 32
imp 93 3604
imp 3605 32
imp 3606 32
all 3607
imp 3608 32
imp 3609 32
all 3610
imp 3611 32
* 17 169
+ 1 3613
= 5 3614
imp 3612 3615
imp 3601 3616
imp 3552 3617
all 3618
all 3619
all 3620
* 119 530
s 3622
= 7 3623
imp 3624 32
all 3625
imp 3626 32
* 1 3623
+ 3628 5
= 183 3629
imp 3630 32
all 3631
imp 3632 32
imp 3633 32
imp 3627 3634
imp 3635 32
* 95 435
s 3637
= 120 3638
imp 3639 32
all 3640
imp 3641 32
* 1 3638
+ 3643 17
= 137 3644
imp 3645 32
all 3646
imp 3647 32
imp 3648 32
imp 3642 3649
imp 3650 32
imp 3651 2919
imp 3652 32
imp 3653 32
all 3654
imp 3655 32
imp 3656 32
all 3657
imp 3658 32
imp 3636 3659
imp 1174 3660
all 3661
all 3662
= 7 3638
imp 3664 32
all 3665
imp 3666 32
+ 3643 5
= 137 3668
imp 3669 32
all 3670
imp 3671 32
imp 3672 32
imp 3667 3673
imp 3674 32
imp 3675 553
imp 3676 32
imp 3677 32
imp 2892 3678
imp 3679 32
imp 3680 32
all 3681
imp 3682 32
imp 3683 32
all 3684
imp 3685 32
imp 2877 3686
imp 1174 3687
all 3688
all 3689
s 530
+ 3691 1
= 3692 97
imp 3693 32
all 3694
imp 3695 32
imp 3696 160
= 162 530
imp 3698 32
all 3699
imp 3700 32
= 168 673
= 120 144
imp 3703 32
all 3704
imp 3705 32
imp 3706 222
all 3707
all 3708
s 435
* 3710 5
s 3711
= 226 3712
imp 3713 32
all 3714
imp 3715 32
* 1 3712
+ 3717 97
= 17 3718
imp 3719 32
all 3720
imp 3721 32
imp 3722 32
imp 3716 3723
imp 3724 32
imp 3725 32
imp 3709 3726
imp 3727 32
imp 3728 32
imp 182 3729
imp 3730 32
imp 3731 32
all 3732
imp 3733 32
imp 3734 32
all 3735
imp 3736 32
imp 3737 337
imp 3738 32
imp 3739 32
imp 3702 3740
imp 3741 32
imp 3742 32
all 3743
imp 3744 32
imp 3745 32
all 3746
imp 3747 32
imp 3748 32
all 3749
imp 3750 32
imp 3751 32
all 3752
imp 3753 32
imp 3701 3754
imp 3755 32
imp 3697 3756
imp 3757 32
imp 3758 360
imp 3759 32
imp 3760 32
imp 2570 3761
imp 3762 32
imp 3763 32
all 3764
imp 3765 32
imp 3766 32
all 3767
imp 3768 32
imp 3769 390
imp 3770 32
imp 3771 32
imp 136 3772
imp 3773 32
imp 3774 32
all 3775
imp 3776 32
imp 3777 32
all 3778
imp 3779 32
imp 643 3780
all 3781
imp 3782 32
imp 639 3783
imp 3784 32
imp 3785 32
imp 93 3786
imp 3787 32
imp 3788 32
all 3789
imp 3790 32
imp 3791 32
all 3792
imp 3793 32
imp 153 3761
imp 3795 32
imp 3796 32
all 3797
imp 3798 32
imp 3799 32
all 3800
imp 3801 32
imp 3802 390
imp 3803 32
imp 3804 32
imp 136 3805
imp 3806 32
imp 3807 32
all 3808
imp 3809 32
imp 3810 32
all 3811
imp 3812 32
imp 643 3813
all 3814
imp 3815 32
imp 777 3816
imp 3817 32
imp 3818 32
imp 93 3819
imp 3820 32
imp 3821 32
all 3822
imp 3823 32
imp 3824 32
all 3825
imp 3826 32
imp 444 3761
imp 3828 32
imp 3829 32
all 3830
imp 3831 32
imp 3832 32
all 3833
imp 3834 32
imp 3835 390
imp 3836 32
imp 3837 32
imp 136 3838
imp 3839 32
imp 3840 32
all 3841
imp 3842 32
imp 3843 32
all 3844
imp 3845 32
imp 643 3846
all 3847
imp 3848 32
imp 837 3849
imp 3850 32
imp 3851 32
imp 93 3852
imp 3853 32
imp 3854 32
all 3855
imp 3856 32
imp 3857 32
all 3858
imp 3859 32
imp 2099 3761
imp 3861 32
imp 3862 32
all 3863
imp 3864 32
imp 3865 32
all 3866
imp 3867 32
imp 3868 390
imp 3869 32
imp 3870 32
imp 136 3871
imp 3872 32
imp 3873 32
all 3874
imp 3875 32
imp 3876 32
all 3877
imp 3878 32
imp 643 3879
all 3880
imp 3881 32
imp 897 3882
imp 3883 32
imp 3884 32
imp 93 3885
imp 3886 32
imp 3887 32
all 3888
imp 3889 32
imp 3890 32
all 3891
imp 3892 32
* 487 74
+ 18 3894
= 43 3895
imp 3893 3896
imp 3860 3897
imp 3827 3898
imp 3794 3899
imp 3690 3900
imp 3663 3901
imp 3621 3902
imp 3548 3903
imp 3544 3904
all 3905
all 3906
all 3907
= 62 169
imp 3909 32
all 3910
imp 3911 32
= 69 169
imp 3913 32
all 3914
imp 3915 32
= 43 227
imp 3917 32
all 3918
imp 3919 32
* 98 3559
s 3921
= 120 3922
imp 3923 32
all 3924
imp 3925 32
v n31
* 1 3922
+ 3928 17
= 3927 3929
imp 3930 32
all 3931
imp 3932 32
imp 3933 32
imp 3926 3934
imp 3935 32
imp 3936 363
imp 3937 32
imp 3938 32
all 3939
imp 3940 32
imp 3941 32
all 3942
imp 3943 32
imp 3944 390
imp 3945 32
imp 3946 32
imp 136 3947
imp 3948 32
imp 3949 32
all 3950
imp 3951 32
imp 3952 32
all 3953
imp 3954 32
imp 118 3955
all 3956
imp 3957 32
imp 113 3958
imp 3959 32
imp 3960 32
imp 93 3961
imp 3962 32
imp 3963 32
all 3964
imp 3965 32
imp 3966 32
all 3967
imp 3968 32
imp 427 3210
imp 3970 32
imp 3971 32
imp 93 3972
imp 3973 32
imp 3974 32
all 3975
imp 3976 32
imp 3977 32
all 3978
imp 3979 32
* 17 1064
+ 1 3981
= 5 3982
imp 3980 3983
imp 3969 3984
imp 3920 3985
all 3986
all 3987
all 3988
* 119 183
s 3990
= 7 3991
imp 3992 32
all 3993
imp 3994 32
* 1 3991
+ 3996 5
= 514 3997
imp 3998 32
all 3999
imp 4000 32
imp 4001 32
imp 3995 4002
imp 4003 32
* 95 137
s 4005
= 120 4006
imp 4007 32
all 4008
imp 4009 32
* 1 4006
+ 4011 17
= 144 4012
imp 4013 32
all 4014
imp 4015 32
imp 4016 32
imp 4010 4017
imp 4018 32
imp 4019 3298
imp 4020 32
imp 4021 32
all 4022
imp 4023 32
imp 4024 32
all 4025
imp 4026 32
imp 4004 4027
imp 1139 4028
all 4029
all 4030
= 7 4006
imp 4032 32
all 4033
imp 4034 32
+ 4011 5
= 144 4036
imp 4037 32
all 4038
imp 4039 32
imp 4040 32
imp 4035 4041
imp 4042 32
imp 4043 553
imp 4044 32
imp 4045 32
imp 3271 4046
imp 4047 32
imp 4048 32
all 4049
imp 4050 32
imp 4051 32
all 4052
imp 4053 32
imp 3256 4054
imp 1139 4055
all 4056
all 4057
imp 2805 732
imp 4059 32
imp 4060 32
all 4061
imp 4062 32
imp 4063 32
all 4064
imp 4065 32
imp 4066 390
imp 4067 32
imp 4068 32
imp 136 4069
imp 4070 32
imp 4071 32
all 4072
imp 4073 32
imp 4074 32
all 4075
imp 4076 32
imp 643 4077
all 4078
imp 4079 32
imp 639 4080
imp 4081 32
imp 4082 32
imp 93 4083
imp 4084 32
imp 4085 32
all 4086
imp 4087 32
imp 4088 32
all 4089
imp 4090 32
imp 2459 732
imp 4092 32
imp 4093 32
all 4094
imp 4095 32
imp 4096 32
all 4097
imp 4098 32
imp 4099 390
imp 4100 32
imp 4101 32
imp 136 4102
imp 4103 32
imp 4104 32
all 4105
imp 4106 32
imp 4107 32
all 4108
imp 4109 32
imp 643 4110
all 4111
imp 4112 32
imp 777 4113
imp 4114 32
imp 4115 32
imp 93 4116
imp 4117 32
imp 4118 32
all 4119
imp 4120 32
imp 4121 32
all 4122
imp 4123 32
imp 1562 732
imp 4125 32
imp 4126 32
all 4127
imp 4128 32
imp 4129 32
all 4130
imp 4131 32
imp 4132 390
imp 4133 32
imp 4134 32
imp 136 4135
imp 4136 32
imp 4137 32
all 4138
imp 4139 32
imp 4140 32
all 4141
imp 4142 32
imp 643 4143
all 4144
imp 4145 32
imp 837 4146
imp 4147 32
imp 4148 32
imp 93 4149
imp 4150 32
imp 4151 32
all 4152
imp 4153 32
imp 4154 32
all 4155
imp 4156 32
imp 897 754
imp 4158 32
imp 4159 32
imp 93 4160
imp 4161 32
imp 4162 32
all 4163
imp 4164 32
imp 4165 32
all 4166
imp 4167 32
* 94 263
+ 18 4169
= 43 4170
imp 4168 4171
imp 4157 4172
imp 4124 4173
imp 4091 4174
imp 4058 4175
imp 4031 4176
imp 3989 4177
imp 3916 4178
imp 3912 4179
all 4180
all 4181
all 4182
all 4183
= 62 1064
imp 4185 32
all 4186
imp 4187 32
= 69 1064
imp 4189 32
all 4190
imp 4191 32
= 43 530
imp 4193 32
all 4194
imp 4195 32
* 98 3927
s 4197
= 120 4198
imp 4199 32
all 4200
imp 4201 32
v n32
* 1 4198
+ 4204 17
= 4203 4205
imp 4206 32
all 4207
imp 4208 32
imp 4209 32
imp 4202 4210
imp 4211 32
imp 4212 363
imp 4213 32
imp 4214 32
all 4215
imp 4216 32
imp 4217 32
all 4218
imp 4219 32
imp 4220 390
imp 4221 32
imp 4222 32
imp 136 4223
imp 4224 32
imp 4225 32
all 4226
imp 4227 32
imp 4228 32
all 4229
imp 4230 32
imp 118 4231
all 4232
imp 4233 32
imp 113 4234
imp 4235 32
imp 4236 32
imp 93 4237
imp 4238 32
imp 4239 32
all 4240
imp 4241 32
imp 4242 32
all 4243
imp 4244 32
imp 427 3590
imp 4246 32
imp 4247 32
imp 93 4248
imp 4249 32
imp 4250 32
all 4251
imp 4252 32
imp 4253 32
all 4254
imp 4255 32
imp 4256 480
imp 4245 4257
imp 4196 4258
all 4259
all 4260
all 4261
* 119 514
s 4263
= 7 4264
imp 4265 32
all 4266
imp 4267 32
* 1 4264
+ 4269 5
= 673 4270
imp 4271 32
all 4272
imp 4273 32
imp 4274 32
imp 4268 4275
imp 4276 32
* 95 144
s 4278
= 120 4279
imp 4280 32
all 4281
imp 4282 32
* 1 4279
+ 4284 17
= 2450 4285
imp 4286 32
all 4287
imp 4288 32
imp 4289 32
imp 4283 4290
imp 4291 32
imp 4292 3678
imp 4293 32
imp 4294 32
all 4295
imp 4296 32
imp 4297 32
all 4298
imp 4299 32
imp 4277 4300
imp 1296 4301
all 4302
all 4303
= 7 4279
imp 4305 32
all 4306
imp 4307 32
+ 4284 5
= 2450 4309
imp 4310 32
all 4311
imp 4312 32
imp 4313 32
imp 4308 4314
imp 4315 32
imp 4316 553
imp 4317 32
imp 4318 32
imp 3651 4319
imp 4320 32
imp 4321 32
all 4322
imp 4323 32
imp 4324 32
all 4325
imp 4326 32
imp 3636 4327
imp 1296 4328
all 4329
all 4330
imp 3188 732
imp 4332 32
imp 4333 32
all 4334
imp 4335 32
imp 4336 32
all 4337
imp 4338 32
imp 4339 390
imp 4340 32
imp 4341 32
imp 136 4342
imp 4343 32
imp 4344 32
all 4345
imp 4346 32
imp 4347 32
all 4348
imp 4349 32
imp 643 4350
all 4351
imp 4352 32
imp 639 4353
imp 4354 32
imp 4355 32
imp 93 4356
imp 4357 32
imp 4358 32
all 4359
imp 4360 32
imp 4361 32
all 4362
imp 4363 32
imp 2570 732
imp 4365 32
imp 4366 32
all 4367
imp 4368 32
imp 4369 32
all 4370
imp 4371 32
imp 4372 390
imp 4373 32
imp 4374 32
imp 136 4375
imp 4376 32
imp 4377 32
all 4378
imp 4379 32
imp 4380 32
all 4381
imp 4382 32
imp 643 4383
all 4384
imp 4385 32
imp 777 4386
imp 4387 32
imp 4388 32
imp 93 4389
imp 4390 32
imp 4391 32
all 4392
imp 4393 32
imp 4394 32
all 4395
imp 4396 32
imp 153 732
imp 4398 32
imp 4399 32
all 4400
imp 4401 32
imp 4402 32
all 4403
imp 4404 32
imp 4405 390
imp 4406 32
imp 4407 32
imp 136 4408
imp 4409 32
imp 4410 32
all 4411
imp 4412 32
imp 4413 32
all 4414
imp 4415 32
imp 643 4416
all 4417
imp 4418 32
imp 837 4419
imp 4420 32
imp 4421 32
imp 93 4422
imp 4423 32
imp 4424 32
all 4425
imp 4426 32
imp 4427 32
all 4428
imp 4429 32
imp 444 732
imp 4431 32
imp 4432 32
all 4433
imp 4434 32
imp 4435 32
all 4436
imp 4437 32
imp 4438 390
imp 4439 32
imp 4440 32
imp 136 4441
imp 4442 32
imp 4443 32
all 4444
imp 4445 32
imp 4446 32
all 4447
imp 4448 32
imp 643 4449
all 4450
imp 4451 32
imp 897 4452
imp 4453 32
imp 4454 32
imp 93 4455
imp 4456 32
imp 4457 32
all 4458
imp 4459 32
imp 4460 32
all 4461
imp 4462 32
imp 4463 948
imp 4430 4464
imp 4397 4465
imp 4364 4466
imp 4331 4467
imp 4304 4468
imp 4262 4469
imp 4192 4470
imp 4188 4471
all 4472
all 4473
all 4474
all 4475
all 4476
* 98 4203
s 4478
= 120 4479
imp 4480 32
all 4481
imp 4482 32
v n33
* 1 4479
+ 4485 17
= 4484 4486
imp 4487 32
all 4488
imp 4489 32
imp 4490 32
imp 4483 4491
imp 4492 32
imp 4493 363
imp 4494 32
imp 4495 32
all 4496
imp 4497 32
imp 4498 32
all 4499
imp 4500 32
imp 4501 390
imp 4502 32
imp 4503 32
imp 136 4504
imp 4505 32
imp 4506 32
all 4507
imp 4508 32
imp 4509 32
all 4510
imp 4511 32
imp 118 4512
all 4513
imp 4514 32
imp 113 4515
imp 4516 32
imp 4517 32
imp 93 4518
imp 4519 32
imp 4520 32
all 4521
imp 4522 32
imp 4523 32
all 4524
imp 4525 32
imp 427 3958
imp 4527 32
imp 4528 32
imp 93 4529
imp 4530 32
imp 4531 32
all 4532
imp 4533 32
imp 4534 32
all 4535
imp 4536 32
imp 4537 480
imp 4526 4538
imp 78 4539
all 4540
all 4541
all 4542
* 119 673
s 4544
= 7 4545
imp 4546 32
all 4547
imp 4548 32
* 1 4545
+ 4550 5
= 644 4551
imp 4552 32
all 4553
imp 4554 32
imp 4555 32
imp 4549 4556
imp 4557 32
* 95 2450
s 4559
= 120 4560
imp 4561 32
all 4562
imp 4563 32
* 1 4560
+ 4565 17
= 2561 4566
imp 4567 32
all 4568
imp 4569 32
imp 4570 32
imp 4564 4571
imp 4572 32
imp 4573 4046
imp 4574 32
imp 4575 32
all 4576
imp 4577 32
imp 4578 32
all 4579
imp 4580 32
imp 4558 4581
imp 491 4582
all 4583
all 4584
= 7 4560
imp 4586 32
all 4587
imp 4588 32
+ 4565 5
= 2561 4590
imp 4591 32
all 4592
imp 4593 32
imp 4594 32
imp 4589 4595
imp 4596 32
imp 4597 553
imp 4598 32
imp 4599 32
imp 4019 4600
imp 4601 32
imp 4602 32
all 4603
imp 4604 32
imp 4605 32
all 4606
imp 4607 32
imp 4004 4608
imp 491 4609
all 4610
all 4611
imp 3568 732
imp 4613 32
imp 4614 32
all 4615
imp 4616 32
imp 4617 32
all 4618
imp 4619 32
imp 4620 390
imp 4621 32
imp 4622 32
imp 136 4623
imp 4624 32
imp 4625 32
all 4626
imp 4627 32
imp 4628 32
all 4629
imp 4630 32
imp 643 4631
all 4632
imp 4633 32
imp 639 4634
imp 4635 32
imp 4636 32
imp 93 4637
imp 4638 32
imp 4639 32
all 4640
imp 4641 32
imp 4642 32
all 4643
imp 4644 32
imp 777 4080
imp 4646 32
imp 4647 32
imp 93 4648
imp 4649 32
imp 4650 32
all 4651
imp 4652 32
imp 4653 32
all 4654
imp 4655 32
imp 837 4113
imp 4657 32
imp 4658 32
imp 93 4659
imp 4660 32
imp 4661 32
all 4662
imp 4663 32
imp 4664 32
all 4665
imp 4666 32
imp 897 4146
imp 4668 32
imp 4669 32
imp 93 4670
imp 4671 32
imp 4672 32
all 4673
imp 4674 32
imp 4675 32
all 4676
imp 4677 32
imp 4678 948
imp 4667 4679
imp 4656 4680
imp 4645 4681
imp 4612 4682
imp 4585 4683
imp 4543 4684
imp 73 4685
imp 67 4686
all 4687
all 4688
all 4689
all 4690
all 4691
all 4692
* 98 4484
s 4694
= 120 4695
imp 4696 32
all 4697
imp 4698 32
v n34
* 1 4695
+ 4701 17
= 4700 4702
imp 4703 32
all 4704
imp 4705 32
imp 4706 32
imp 4699 4707
imp 4708 32
imp 4709 363
imp 4710 32
imp 4711 32
all 4712
imp 4713 32
imp 4714 32
all 4715
imp 4716 32
imp 4717 390
imp 4718 32
imp 4719 32
imp 136 4720
imp 4721 32
imp 4722 32
all 4723
imp 4724 32
imp 4725 32
all 4726
imp 4727 32
imp 118 4728
all 4729
imp 4730 32
imp 113 4731
imp 4732 32
imp 4733 32
imp 93 4734
imp 4735 32
imp 4736 32
all 4737
imp 4738 32
imp 4739 32
all 4740
imp 4741 32
imp 427 4234
imp 4743 32
imp 4744 32
imp 93 4745
imp 4746 32
imp 4747 32
all 4748
imp 4749 32
imp 4750 32
all 4751
imp 4752 32
imp 4753 480
imp 4742 4754
imp 78 4755
all 4756
all 4757
all 4758
* 119 644
s 4760
= 7 4761
imp 4762 32
all 4763
imp 4764 32
* 1 4761
+ 4766 5
= 428 4767
imp 4768 32
all 4769
imp 4770 32
imp 4771 32
imp 4765 4772
imp 4773 32
* 95 2561
s 4775
= 120 4776
imp 4777 32
all 4778
imp 4779 32
* 1 4776
+ 4781 17
= 2796 4782
imp 4783 32
all 4784
imp 4785 32
imp 4786 32
imp 4780 4787
imp 4788 32
imp 4789 4319
imp 4790 32
imp 4791 32
all 4792
imp 4793 32
imp 4794 32
all 4795
imp 4796 32
imp 4774 4797
imp 491 4798
all 4799
all 4800
= 673 576
imp 4802 32
all 4803
imp 4804 32
imp 4805 32
imp 574 4806
imp 4807 32
= 7 4776
imp 4809 32
all 4810
imp 4811 32
+ 4781 5
= 2796 4813
imp 4814 32
all 4815
imp 4816 32
imp 4817 32
imp 4812 4818
imp 4819 32
imp 4820 553
imp 4821 32
imp 4822 32
imp 4292 4823
imp 4824 32
imp 4825 32
all 4826
imp 4827 32
imp 4828 32
all 4829
imp 4830 32
imp 4808 4831
imp 491 4832
all 4833
all 4834
imp 3936 732
imp 4836 32
imp 4837 32
all 4838
imp 4839 32
imp 4840 32
all 4841
imp 4842 32
imp 4843 390
imp 4844 32
imp 4845 32
imp 136 4846
imp 4847 32
imp 4848 32
all 4849
imp 4850 32
imp 4851 32
all 4852
imp 4853 32
imp 643 4854
all 4855
imp 4856 32
imp 639 4857
imp 4858 32
imp 4859 32
imp 93 4860
imp 4861 32
imp 4862 32
all 4863
imp 4864 32
imp 4865 32
all 4866
imp 4867 32
imp 777 4353
imp 4869 32
imp 4870 32
imp 93 4871
imp 4872 32
imp 4873 32
all 4874
imp 4875 32
imp 4876 32
all 4877
imp 4878 32
imp 837 4386
imp 4880 32
imp 4881 32
imp 93 4882
imp 4883 32
imp 4884 32
all 4885
imp 4886 32
imp 4887 32
all 4888
imp 4889 32
= 144 905
imp 4891 32
all 4892
imp 4893 32
imp 4894 32
imp 903 4895
imp 4896 32
imp 4897 732
imp 4898 32
imp 4899 32
all 4900
imp 4901 32
imp 4902 32
all 4903
imp 4904 32
imp 4905 390
imp 4906 32
imp 4907 32
imp 136 4908
imp 4909 32
imp 4910 32
all 4911
imp 4912 32
imp 4913 32
all 4914
imp 4915 32
imp 643 4916
all 4917
imp 4918 32
imp 897 4919
imp 4920 32
imp 4921 32
imp 93 4922
imp 4923 32
imp 4924 32
all 4925
imp 4926 32
imp 4927 32
all 4928
imp 4929 32
imp 4930 948
imp 4890 4931
imp 4879 4932
imp 4868 4933
imp 4835 4934
imp 4801 4935
imp 4759 4936
imp 73 4937
imp 67 4938
all 4939
all 4940
all 4941
all 4942
all 4943
all 4944
all 4945
* 98 4700
s 4947
= 120 4948
imp 4949 32
all 4950
imp 4951 32
v n35
* 1 4948
+ 4954 17
= 4953 4955
imp 4956 32
all 4957
imp 4958 32
imp 4959 32
imp 4952 4960
imp 4961 32
imp 4962 363
imp 4963 32
imp 4964 32
all 4965
imp 4966 32
imp 4967 32
all 4968
imp 4969 32
imp 4970 390
imp 4971 32
imp 4972 32
imp 136 4973
imp 4974 32
imp 4975 32
all 4976
imp 4977 32
imp 4978 32
all 4979
imp 4980 32
imp 118 4981
all 4982
imp 4983 32
imp 113 4984
imp 4985 32
imp 4986 32
imp 93 4987
imp 4988 32
imp 4989 32
all 4990
imp 4991 32
imp 4992 32
all 4993
imp 4994 32
imp 427 4515
imp 4996 32
imp 4997 32
imp 93 4998
imp 4999 32
imp 5000 32
all 5001
imp 5002 32
imp 5003 32
all 5004
imp 5005 32
imp 5006 480
imp 4995 5007
imp 78 5008
all 5009
all 5010
all 5011
* 119 428
s 5013
= 7 5014
imp 5015 32
all 5016
imp 5017 32
* 1 5014
+ 5019 5
= 435 5020
imp 5021 32
all 5022
imp 5023 32
imp 5024 32
imp 5018 5025
imp 5026 32
* 95 2796
s 5028
= 120 5029
imp 5030 32
all 5031
imp 5032 32
* 1 5029
+ 5034 17
= 3179 5035
imp 5036 32
all 5037
imp 5038 32
imp 5039 32
imp 5033 5040
imp 5041 32
imp 5042 4600
imp 5043 32
imp 5044 32
all 5045
imp 5046 32
imp 5047 32
all 5048
imp 5049 32
imp 5027 5050
imp 491 5051
all 5052
all 5053
= 7 5029
imp 5055 32
all 5056
imp 5057 32
+ 5034 5
= 3179 5059
imp 5060 32
all 5061
imp 5062 32
imp 5063 32
imp 5058 5064
imp 5065 32
imp 5066 553
imp 5067 32
imp 5068 32
imp 4573 5069
imp 5070 32
imp 5071 32
all 5072
imp 5073 32
imp 5074 32
all 5075
imp 5076 32
imp 583 5077
imp 491 5078
all 5079
all 5080
imp 4212 732
imp 5082 32
imp 5083 32
all 5084
imp 5085 32
imp 5086 32
all 5087
imp 5088 32
imp 5089 390
imp 5090 32
imp 5091 32
imp 136 5092
imp 5093 32
imp 5094 32
all 5095
imp 5096 32
imp 5097 32
all 5098
imp 5099 32
imp 643 5100
all 5101
imp 5102 32
imp 639 5103
imp 5104 32
imp 5105 32
imp 93 5106
imp 5107 32
imp 5108 32
all 5109
imp 5110 32
imp 5111 32
all 5112
imp 5113 32
imp 777 4634
imp 5115 32
imp 5116 32
imp 93 5117
imp 5118 32
imp 5119 32
all 5120
imp 5121 32
imp 5122 32
all 5123
imp 5124 32
imp 837 4080
imp 5126 32
imp 5127 32
imp 93 5128
imp 5129 32
imp 5130 32
all 5131
imp 5132 32
imp 5133 32
all 5134
imp 5135 32
imp 5136 949
imp 5125 5137
imp 5114 5138
imp 5081 5139
imp 5054 5140
imp 5012 5141
imp 73 5142
imp 67 5143
all 5144
all 5145
all 5146
all 5147
all 5148
all 5149
all 5150
all 5151
* 98 4953
s 5153
= 120 5154
imp 5155 32
all 5156
imp 5157 32
v n36
* 1 5154
+ 5160 17
= 5159 5161
imp 5162 32
all 5163
imp 5164 32
imp 5165 32
imp 5158 5166
imp 5167 32
imp 5168 363
imp 5169 32
imp 5170 32
all 5171
imp 5172 32
imp 5173 32
all 5174
imp 5175 32
imp 5176 390
imp 5177 32
imp 5178 32
imp 136 5179
imp 5180 32
imp 5181 32
all 5182
imp 5183 32
imp 5184 32
all 5185
imp 5186 32
imp 118 5187
all 5188
imp 5189 32
imp 113 5190
imp 5191 32
imp 5192 32
imp 93 5193
imp 5194 32
imp 5195 32
all 5196
imp 5197 32
imp 5198 32
all 5199
imp 5200 32
imp 427 4731
imp 5202 32
imp 5203 32
imp 93 5204
imp 5205 32
imp 5206 32
all 5207
imp 5208 32
imp 5209 32
all 5210
imp 5211 32
imp 5212 480
imp 5201 5213
imp 78 5214
all 5215
all 5216
all 5217
= 137 500
imp 5219 32
all 5220
imp 5221 32
imp 5222 32
imp 498 5223
imp 5224 32
* 95 3179
s 5226
= 120 5227
imp 5228 32
all 5229
imp 5230 32
* 1 5227
+ 5232 17
= 3559 5233
imp 5234 32
all 5235
imp 5236 32
imp 5237 32
imp 5231 5238
imp 5239 32
imp 5240 4823
imp 5241 32
imp 5242 32
all 5243
imp 5244 32
imp 5245 32
all 5246
imp 5247 32
imp 5225 5248
imp 491 5249
all 5250
all 5251
= 7 5227
imp 5253 32
all 5254
imp 5255 32
+ 5232 5
= 3559 5257
imp 5258 32
all 5259
imp 5260 32
imp 5261 32
imp 5256 5262
imp 5263 32
imp 5264 553
imp 5265 32
imp 5266 32
imp 4789 5267
imp 5268 32
imp 5269 32
all 5270
imp 5271 32
imp 5272 32
all 5273
imp 5274 32
imp 583 5275
imp 491 5276
all 5277
all 5278
imp 4493 732
imp 5280 32
imp 5281 32
all 5282
imp 5283 32
imp 5284 32
all 5285
imp 5286 32
imp 5287 390
imp 5288 32
imp 5289 32
imp 136 5290
imp 5291 32
imp 5292 32
all 5293
imp 5294 32
imp 5295 32
all 5296
imp 5297 32
imp 643 5298
all 5299
imp 5300 32
imp 639 5301
imp 5302 32
imp 5303 32
imp 93 5304
imp 5305 32
imp 5306 32
all 5307
imp 5308 32
imp 5309 32
all 5310
imp 5311 32
imp 777 4857
imp 5313 32
imp 5314 32
imp 93 5315
imp 5316 32
imp 5317 32
all 5318
imp 5319 32
imp 5320 32
all 5321
imp 5322 32
= 3179 845
imp 5324 32
all 5325
imp 5326 32
imp 5327 32
imp 843 5328
imp 5329 32
imp 5330 732
imp 5331 32
imp 5332 32
all 5333
imp 5334 32
imp 5335 32
all 5336
imp 5337 32
imp 5338 390
imp 5339 32
imp 5340 32
imp 136 5341
imp 5342 32
imp 5343 32
all 5344
imp 5345 32
imp 5346 32
all 5347
imp 5348 32
imp 643 5349
all 5350
imp 5351 32
imp 837 5352
imp 5353 32
imp 5354 32
imp 93 5355
imp 5356 32
imp 5357 32
all 5358
imp 5359 32
imp 5360 32
all 5361
imp 5362 32
imp 5363 949
imp 5323 5364
imp 5312 5365
imp 5279 5366
imp 5252 5367
imp 5218 5368
imp 73 5369
imp 67 5370
all 5371
all 5372
all 5373
all 5374
all 5375
all 5376
all 5377
all 5378
all 5379
* 98 5159
s 5381
= 120 5382
imp 5383 32
all 5384
imp 5385 32
v n37
* 1 5382
+ 5388 17
= 5387 5389
imp 5390 32
all 5391
imp 5392 32
imp 5393 32
imp 5386 5394
imp 5395 32
imp 5396 363
imp 5397 32
imp 5398 32
all 5399
imp 5400 32
imp 5401 32
all 5402
imp 5403 32
imp 5404 390
imp 5405 32
imp 5406 32
imp 136 5407
imp 5408 32
imp 5409 32
all 5410
imp 5411 32
imp 5412 32
all 5413
imp 5414 32
imp 118 5415
all 5416
imp 5417 32
imp 113 5418
imp 5419 32
imp 5420 32
imp 93 5421
imp 5422 32
imp 5423 32
all 5424
imp 5425 32
imp 5426 32
all 5427
imp 5428 32
imp 427 4984
imp 5430 32
imp 5431 32
imp 93 5432
imp 5433 32
imp 5434 32
all 5435
imp 5436 32
imp 5437 32
all 5438
imp 5439 32
imp 5440 480
imp 5429 5441
imp 78 5442
all 5443
all 5444
all 5445
* 95 3559
s 5447
= 120 5448
imp 5449 32
all 5450
imp 5451 32
* 1 5448
+ 5453 17
= 3927 5454
imp 5455 32
all 5456
imp 5457 32
imp 5458 32
imp 5452 5459
imp 5460 32
imp 5461 5069
imp 5462 32
imp 5463 32
all 5464
imp 5465 32
imp 5466 32
all 5467
imp 5468 32
imp 507 5469
imp 491 5470
all 5471
all 5472
= 7 5448
imp 5474 32
all 5475
imp 5476 32
+ 5453 5
= 3927 5478
imp 5479 32
all 5480
imp 5481 32
imp 5482 32
imp 5477 5483
imp 5484 32
imp 5485 553
imp 5486 32
imp 5487 32
imp 5042 5488
imp 5489 32
imp 5490 32
all 5491
imp 5492 32
imp 5493 32
all 5494
imp 5495 32
imp 583 5496
imp 491 5497
all 5498
all 5499
imp 4709 732
imp 5501 32
imp 5502 32
all 5503
imp 5504 32
imp 5505 32
all 5506
imp 5507 32
imp 5508 390
imp 5509 32
imp 5510 32
imp 136 5511
imp 5512 32
imp 5513 32
all 5514
imp 5515 32
imp 5516 32
all 5517
imp 5518 32
imp 643 5519
all 5520
imp 5521 32
imp 639 5522
imp 5523 32
imp 5524 32
imp 93 5525
imp 5526 32
imp 5527 32
all 5528
imp 5529 32
imp 5530 32
all 5531
imp 5532 32
imp 777 5103
imp 5534 32
imp 5535 32
imp 93 5536
imp 5537 32
imp 5538 32
all 5539
imp 5540 32
imp 5541 32
all 5542
imp 5543 32
imp 5544 950
imp 5533 5545
imp 5500 5546
imp 5473 5547
imp 5446 5548
imp 73 5549
imp 67 5550
all 5551
all 5552
all 5553
all 5554
all 5555
all 5556
all 5557
all 5558
all 5559
all 5560
* 98 5387
s 5562
= 120 5563
imp 5564 32
all 5565
imp 5566 32
v n38
* 1 5563
+ 5569 17
= 5568 5570
imp 5571 32
all 5572
imp 5573 32
imp 5574 32
imp 5567 5575
imp 5576 32
imp 5577 363
imp 5578 32
imp 5579 32
all 5580
imp 5581 32
imp 5582 32
all 5583
imp 5584 32
imp 5585 390
imp 5586 32
imp 5587 32
imp 136 5588
imp 5589 32
imp 5590 32
all 5591
imp 5592 32
imp 5593 32
all 5594
imp 5595 32
imp 118 5596
all 5597
imp 5598 32
imp 113 5599
imp 5600 32
imp 5601 32
imp 93 5602
imp 5603 32
imp 5604 32
all 5605
imp 5606 32
imp 5607 32
all 5608
imp 5609 32
= 5159 437
imp 5611 32
all 5612
imp 5613 32
imp 5614 32
imp 434 5615
imp 5616 32
imp 5617 363
imp 5618 32
imp 5619 32
all 5620
imp 5621 32
imp 5622 32
all 5623
imp 5624 32
imp 5625 390
imp 5626 32
imp 5627 32
imp 136 5628
imp 5629 32
imp 5630 32
all 5631
imp 5632 32
imp 5633 32
all 5634
imp 5635 32
imp 118 5636
all 5637
imp 5638 32
imp 427 5639
imp 5640 32
imp 5641 32
imp 93 5642
imp 5643 32
imp 5644 32
all 5645
imp 5646 32
imp 5647 32
all 5648
imp 5649 32
imp 5650 480
imp 5610 5651
imp 78 5652
all 5653
all 5654
all 5655
* 95 3927
s 5657
= 120 5658
imp 5659 32
all 5660
imp 5661 32
* 1 5658
+ 5663 17
= 4203 5664
imp 5665 32
all 5666
imp 5667 32
imp 5668 32
imp 5662 5669
imp 5670 32
= 3559 532
imp 5672 32
all 5673
imp 5674 32
imp 5675 32
imp 529 5676
imp 5677 32
imp 5678 553
imp 5679 32
imp 5680 32
imp 5671 5681
imp 5682 32
imp 5683 32
all 5684
imp 5685 32
imp 5686 32
all 5687
imp 5688 32
imp 507 5689
imp 491 5690
all 5691
all 5692
= 3559 588
imp 5694 32
all 5695
imp 5696 32
imp 5697 32
imp 587 5698
imp 5699 32
= 7 5658
imp 5701 32
all 5702
imp 5703 32
+ 5663 5
= 4203 5705
imp 5706 32
all 5707
imp 5708 32
imp 5709 32
imp 5704 5710
imp 5711 32
imp 5712 553
imp 5713 32
imp 5714 32
imp 5700 5715
imp 5716 32
imp 5717 32
all 5718
imp 5719 32
imp 5720 32
all 5721
imp 5722 32
imp 583 5723
imp 491 5724
all 5725
all 5726
imp 4962 732
imp 5728 32
imp 5729 32
all 5730
imp 5731 32
imp 5732 32
all 5733
imp 5734 32
imp 5735 390
imp 5736 32
imp 5737 32
imp 136 5738
imp 5739 32
imp 5740 32
all 5741
imp 5742 32
imp 5743 32
all 5744
imp 5745 32
imp 643 5746
all 5747
imp 5748 32
imp 639 5749
imp 5750 32
imp 5751 32
imp 93 5752
imp 5753 32
imp 5754 32
all 5755
imp 5756 32
imp 5757 32
all 5758
imp 5759 32
= 4484 785
imp 5761 32
all 5762
imp 5763 32
imp 5764 32
imp 783 5765
imp 5766 32
imp 5767 732
imp 5768 32
imp 5769 32
all 5770
imp 5771 32
imp 5772 32
all 5773
imp 5774 32
imp 5775 390
imp 5776 32
imp 5777 32
imp 136 5778
imp 5779 32
imp 5780 32
all 5781
imp 5782 32
imp 5783 32
all 5784
imp 5785 32
imp 643 5786
all 5787
imp 5788 32
imp 777 5789
imp 5790 32
imp 5791 32
imp 93 5792
imp 5793 32
imp 5794 32
all 5795
imp 5796 32
imp 5797 32
all 5798
imp 5799 32
imp 5800 950
imp 5760 5801
imp 5727 5802
imp 5693 5803
imp 5656 5804
imp 73 5805
imp 67 5806
all 5807
all 5808
all 5809
all 5810
all 5811
all 5812
all 5813
all 5814
all 5815
all 5816
all 5817
* 98 5568
s 5819
= 120 5820
imp 5821 32
all 5822
imp 5823 32
v n39
* 1 5820
+ 5826 17
= 5825 5827
imp 5828 32
all 5829
imp 5830 32
imp 5831 32
imp 5824 5832
imp 5833 32
imp 5834 363
imp 5835 32
imp 5836 32
all 5837
imp 5838 32
imp 5839 32
all 5840
imp 5841 32
imp 5842 390
imp 5843 32
imp 5844 32
imp 136 5845
imp 5846 32
imp 5847 32
all 5848
imp 5849 32
imp 5850 32
all 5851
imp 5852 32
imp 118 5853
all 5854
imp 5855 32
imp 113 5856
imp 5857 32
imp 5858 32
imp 93 5859
imp 5860 32
imp 5861 32
all 5862
imp 5863 32
imp 5864 32
all 5865
imp 5866 32
imp 5867 481
imp 78 5868
all 5869
all 5870
all 5871
* 95 4203
s 5873
= 120 5874
imp 5875 32
all 5876
imp 5877 32
* 1 5874
+ 5879 17
= 4484 5880
imp 5881 32
all 5882
imp 5883 32
imp 5884 32
imp 5878 5885
imp 5886 32
imp 5887 556
imp 5888 32
imp 5889 32
all 5890
imp 5891 32
imp 5892 32
all 5893
imp 5894 32
imp 507 5895
imp 491 5896
all 5897
all 5898
= 7 5874
imp 5900 32
all 5901
imp 5902 32
+ 5879 5
= 4484 5904
imp 5905 32
all 5906
imp 5907 32
imp 5908 32
imp 5903 5909
imp 5910 32
imp 5911 553
imp 5912 32
imp 5913 32
imp 595 5914
imp 5915 32
imp 5916 32
all 5917
imp 5918 32
imp 5919 32
all 5920
imp 5921 32
imp 583 5922
imp 491 5923
all 5924
all 5925
imp 5168 732
imp 5927 32
imp 5928 32
all 5929
imp 5930 32
imp 5931 32
all 5932
imp 5933 32
imp 5934 390
imp 5935 32
imp 5936 32
imp 136 5937
imp 5938 32
imp 5939 32
all 5940
imp 5941 32
imp 5942 32
all 5943
imp 5944 32
imp 643 5945
all 5946
imp 5947 32
imp 639 5948
imp 5949 32
imp 5950 32
imp 93 5951
imp 5952 32
imp 5953 32
all 5954
imp 5955 32
imp 5956 32
all 5957
imp 5958 32
imp 5959 951
imp 5926 5960
imp 5899 5961
imp 5872 5962
imp 73 5963
imp 67 5964
all 5965
all 5966
all 5967
all 5968
all 5969
all 5970
all 5971
all 5972
all 5973
all 5974
all 5975
all 5976
v n40
= 5978 146
imp 5979 32
all 5980
imp 5981 32
imp 5982 32
imp 143 5983
imp 5984 32
imp 5985 363
imp 5986 32
imp 5987 32
all 5988
imp 5989 32
imp 5990 32
all 5991
imp 5992 32
imp 5993 390
imp 5994 32
imp 5995 32
imp 136 5996
imp 5997 32
imp 5998 32
all 5999
imp 6000 32
imp 6001 32
all 6002
imp 6003 32
imp 118 6004
all 6005
imp 6006 32
imp 113 6007
imp 6008 32
imp 6009 32
imp 93 6010
imp 6011 32
imp 6012 32
all 6013
imp 6014 32
imp 6015 32
all 6016
imp 6017 32
imp 6018 481
imp 78 6019
all 6020
all 6021
all 6022
= 4700 516
imp 6024 32
all 6025
imp 6026 32
imp 6027 32
imp 513 6028
imp 6029 32
imp 6030 556
imp 6031 32
imp 6032 32
all 6033
imp 6034 32
imp 6035 32
all 6036
imp 6037 32
imp 507 6038
imp 491 6039
all 6040
all 6041
= 4700 600
imp 6043 32
all 6044
imp 6045 32
imp 6046 32
imp 599 6047
imp 6048 32
imp 6049 553
imp 6050 32
imp 6051 32
imp 595 6052
imp 6053 32
imp 6054 32
all 6055
imp 6056 32
imp 6057 32
all 6058
imp 6059 32
imp 583 6060
imp 491 6061
all 6062
all 6063
= 5387 652
imp 6065 32
all 6066
imp 6067 32
imp 6068 32
imp 650 6069
imp 6070 32
imp 6071 732
imp 6072 32
imp 6073 32
all 6074
imp 6075 32
imp 6076 32
all 6077
imp 6078 32
imp 6079 390
imp 6080 32
imp 6081 32
imp 136 6082
imp 6083 32
imp 6084 32
all 6085
imp 6086 32
imp 6087 32
all 6088
imp 6089 32
imp 643 6090
all 6091
imp 6092 32
imp 639 6093
imp 6094 32
imp 6095 32
imp 93 6096
imp 6097 32
imp 6098 32
all 6099
imp 6100 32
imp 6101 32
all 6102
imp 6103 32
imp 6104 951
imp 6064 6105
imp 6042 6106
imp 6023 6107
imp 73 6108
imp 67 6109
all 6110
all 6111
all 6112
all 6113
all 6114
all 6115
all 6116
all 6117
all 6118
all 6119
all 6120
all 6121
all 6122
hyp
mp 972 6124 6124
spec 971 671 6125
spec 6123 1064 6126
spec 5977 169 6127
spec 5818 492 6128
spec 5561 263 6129
spec 5380 74 6130
spec 5152 487 6131
spec 4946 167 6132
spec 4693 63 6133
spec 4477 114 6134
spec 4184 97 6135
spec 3908 42 6136
spec 3540 17 6137
spec 3160 5 6138
spec 2777 1 6139
mp 2542 6140 6124
mp 2538 6141 6124
mp 2534 6142 6124
mp 2439 6143 6124
mp 2385 6144 6124
* 121 5
s 6146
= 1123 6147
imp 6148 32
all 6149
imp 6150 32
* 1 6147
+ 6152 63
= 17 6153
imp 6154 32
all 6155
imp 6156 32
imp 6157 32
imp 6151 6158
imp 6159 32
= 7 94
imp 6161 32
all 6162
imp 6163 32
imp 6164 1651
all 6165
imp 6166 32
imp 6160 6167
imp 6168 32
imp 6169 32
imp 93 6170
imp 6171 32
imp 6172 32
all 6173
imp 6174 32
imp 6175 32
all 6176
imp 6177 32
= 1944 1
+ 61 61
= 1 68
= 1 6180
= 6180 1
+ 61 0
s 6184
s 1
= 6185 6186
add0 61
law 6188
refl 6185
law 6190
subst 6187 6184 61 6189 6191
addS 61 0
law 6193
subst 6183 6185 68 6192 6194
refl 6180
law 6196
subst 6182 6180 68 6195 6197
refl 68
law 6199
subst 6181 68 6180 6198 6200
+ 6180 0
add0 6180
law 6203
+ 1 0
= 1944 6205
refl 1944
law 6207
subst 6206 68 6180 6198 6208
subst 6179 6202 6180 6204 6209
subst 6179 6180 68 6201 6210
subst 6178 1944 68 6211 6124
mp 2321 6145 6212
= 623 6147
imp 6214 32
all 6215
imp 6216 32
+ 6152 114
= 17 6218
imp 6219 32
all 6220
imp 6221 32
imp 6222 32
imp 6217 6223
imp 6224 32
imp 6164 1696
all 6226
imp 6227 32
imp 6225 6228
imp 6229 32
imp 6230 32
imp 93 6231
imp 6232 32
imp 6233 32
all 6234
imp 6235 32
imp 6236 32
all 6237
imp 6238 32
subst 6239 1944 68 6211 6124
mp 2307 6213 6240
= 226 6147
imp 6242 32
all 6243
imp 6244 32
+ 6152 97
= 17 6246
imp 6247 32
all 6248
imp 6249 32
imp 6250 32
imp 6245 6251
imp 6252 32
imp 6164 1741
all 6254
imp 6255 32
imp 6253 6256
imp 6257 32
imp 6258 32
imp 93 6259
imp 6260 32
imp 6261 32
all 6262
imp 6263 32
imp 6264 32
all 6265
imp 6266 32
subst 6267 1944 68 6211 6124
mp 2293 6241 6268
= 96 6147
imp 6270 32
all 6271
imp 6272 32
+ 6152 94
= 17 6274
imp 6275 32
all 6276
imp 6277 32
imp 6278 32
imp 6273 6279
imp 6280 32
imp 6164 1786
all 6282
imp 6283 32
imp 6281 6284
imp 6285 32
imp 6286 32
imp 93 6287
imp 6288 32
imp 6289 32
all 6290
imp 6291 32
imp 6292 32
all 6293
imp 6294 32
subst 6295 1944 68 6211 6124
mp 2279 6269 6296
intro 6297
intro 6298
intro 6299
intro 6300
gen 6301
gen 6302
gen 6303
gen 6304
intro 6305
mp 2264 2265 6306
s 1527
* 6308 5
s 6309
= 623 6310
imp 6311 32
all 6312
imp 6313 32
* 1 6310
+ 6315 114
= 17 6316
imp 6317 32
all 6318
imp 6319 32
imp 6320 32
imp 6314 6321
imp 6322 32
s 1543
= 7 6324
imp 6325 32
all 6326
imp 6327 32
imp 6328 1651
all 6329
imp 6330 32
imp 6323 6331
imp 6332 32
imp 6333 32
imp 93 6334
imp 6335 32
imp 6336 32
all 6337
imp 6338 32
imp 6339 32
all 6340
imp 6341 32
= 226 6310
imp 6343 32
all 6344
imp 6345 32
+ 6315 97
= 17 6347
imp 6348 32
all 6349
imp 6350 32
imp 6351 32
imp 6346 6352
imp 6353 32
imp 6328 1696
all 6355
imp 6356 32
imp 6354 6357
imp 6358 32
imp 6359 32
imp 93 6360
imp 6361 32
imp 6362 32
all 6363
imp 6364 32
imp 6365 32
all 6366
imp 6367 32
= 96 6310
imp 6369 32
all 6370
imp 6371 32
+ 6315 94
= 17 6373
imp 6374 32
all 6375
imp 6376 32
imp 6377 32
imp 6372 6378
imp 6379 32
imp 6328 1741
all 6381
imp 6382 32
imp 6380 6383
imp 6384 32
imp 6385 32
imp 93 6386
imp 6387 32
imp 6388 32
all 6389
imp 6390 32
imp 6391 32
all 6392
imp 6393 32
= 299 6310
imp 6395 32
all 6396
imp 6397 32
+ 6315 42
= 17 6399
imp 6400 32
all 6401
imp 6402 32
imp 6403 32
imp 6398 6404
imp 6405 32
imp 6328 1786
all 6407
imp 6408 32
imp 6406 6409
imp 6410 32
imp 6411 32
imp 93 6412
imp 6413 32
imp 6414 32
all 6415
imp 6416 32
imp 6417 32
all 6418
imp 6419 32
+ 68 487
s 6421
* 6422 5
s 6423
= 96 6424
imp 6425 32
all 6426
imp 6427 32
* 1 6424
+ 6429 94
= 17 6430
imp 6431 32
all 6432
imp 6433 32
imp 6434 32
imp 6428 6435
imp 6436 32
+ 68 74
= 7 6438
imp 6439 32
all 6440
imp 6441 32
imp 6442 3413
all 6443
imp 6444 32
imp 6437 6445
imp 6446 32
imp 6447 32
imp 93 6448
imp 6449 32
imp 6450 32
all 6451
imp 6452 32
imp 6453 32
all 6454
imp 6455 32
* 6422 673
s 6457
= 120 6458
imp 6459 32
all 6460
imp 6461 32
* 1 6458
+ 6463 17
= 644 6464
imp 6465 32
all 6466
imp 6467 32
imp 6468 32
imp 6462 6469
imp 6470 32
+ 264 1
= 6472 6421
imp 6473 32
all 6474
imp 6475 32
imp 6476 160
+ 6421 1
= 6478 263
imp 6479 32
all 6480
imp 6481 32
+ 68 492
+ 6483 42
= 6484 1064
= 120 514
imp 6486 32
all 6487
imp 6488 32
imp 6489 222
all 6490
all 6491
* 3691 5
s 6493
= 226 6494
imp 6495 32
all 6496
imp 6497 32
* 1 6494
+ 6499 97
= 17 6500
imp 6501 32
all 6502
imp 6503 32
imp 6504 32
imp 6498 6505
imp 6506 32
imp 6507 32
imp 6492 6508
imp 6509 32
imp 6510 32
imp 182 6511
imp 6512 32
imp 6513 32
all 6514
imp 6515 32
imp 6516 32
all 6517
imp 6518 32
+ 68 530
= 120 6520
imp 6521 32
all 6522
imp 6523 32
imp 6524 222
all 6525
all 6526
+ 68 671
s 6528
* 6529 5
s 6530
= 96 6531
imp 6532 32
all 6533
imp 6534 32
* 1 6531
+ 6536 94
= 17 6537
imp 6538 32
all 6539
imp 6540 32
imp 6541 32
imp 6535 6542
imp 6543 32
imp 6544 32
imp 6527 6545
imp 6546 32
imp 6547 32
imp 182 6548
imp 6549 32
imp 6550 32
all 6551
imp 6552 32
imp 6553 32
all 6554
imp 6555 32
imp 6556 334
imp 6557 32
imp 6558 32
imp 6519 6559
imp 6560 32
imp 6561 32
imp 6485 6562
imp 6563 32
imp 6564 32
all 6565
imp 6566 32
imp 6567 32
all 6568
imp 6569 32
imp 6570 32
all 6571
imp 6572 32
imp 6573 32
all 6574
imp 6575 32
imp 6482 6576
imp 6577 32
imp 6477 6578
imp 6579 32
imp 6580 360
imp 6581 32
imp 6582 32
imp 6471 6583
imp 6584 32
imp 6585 32
all 6586
imp 6587 32
imp 6588 32
all 6589
imp 6590 32
= 97 8
imp 6592 32
imp 6591 6593
imp 6594 32
imp 6595 32
imp 6456 6596
imp 6597 32
imp 6598 32
all 6599
imp 6600 32
imp 6601 32
all 6602
s 6324
* 6604 5
s 6605
= 299 6606
imp 6607 32
all 6608
imp 6609 32
* 1 6606
+ 6611 42
= 17 6612
imp 6613 32
all 6614
imp 6615 32
imp 6616 32
imp 6610 6617
imp 6618 32
= 7 6422
imp 6620 32
all 6621
imp 6622 32
imp 6623 3033
all 6624
imp 6625 32
imp 6619 6626
imp 6627 32
imp 6628 32
imp 93 6629
imp 6630 32
imp 6631 32
all 6632
imp 6633 32
imp 6634 32
all 6635
imp 6636 32
s 6438
* 6638 5
s 6639
= 96 6640
imp 6641 32
all 6642
imp 6643 32
* 1 6640
+ 6645 94
= 17 6646
imp 6647 32
all 6648
imp 6649 32
imp 6650 32
imp 6644 6651
imp 6652 32
+ 68 263
= 7 6654
imp 6655 32
all 6656
imp 6657 32
imp 6658 3780
all 6659
imp 6660 32
imp 6653 6661
imp 6662 32
imp 6663 32
imp 93 6664
imp 6665 32
imp 6666 32
all 6667
imp 6668 32
imp 6669 32
all 6670
imp 6671 32
* 6638 644
s 6673
= 120 6674
imp 6675 32
all 6676
imp 6677 32
* 1 6674
+ 6679 17
= 428 6680
imp 6681 32
all 6682
imp 6683 32
imp 6684 32
imp 6678 6685
imp 6686 32
= 661 6438
imp 6688 32
all 6689
imp 6690 32
imp 6691 160
+ 6438 1
= 6693 492
imp 6694 32
all 6695
imp 6696 32
+ 68 169
+ 6698 42
= 6699 671
+ 68 183
= 120 6701
imp 6702 32
all 6703
imp 6704 32
imp 6705 222
all 6706
all 6707
+ 68 227
s 6709
* 6710 5
s 6711
= 96 6712
imp 6713 32
all 6714
imp 6715 32
* 1 6712
+ 6717 94
= 17 6718
imp 6719 32
all 6720
imp 6721 32
imp 6722 32
imp 6716 6723
imp 6724 32
imp 6725 32
imp 6708 6726
imp 6727 32
imp 6728 32
imp 182 6729
imp 6730 32
imp 6731 32
all 6732
imp 6733 32
imp 6734 32
all 6735
imp 6736 32
imp 6737 334
imp 6738 32
imp 6739 32
imp 708 6740
imp 6741 32
imp 6742 32
imp 6700 6743
imp 6744 32
imp 6745 32
all 6746
imp 6747 32
imp 6748 32
all 6749
imp 6750 32
imp 6751 32
all 6752
imp 6753 32
imp 6754 32
all 6755
imp 6756 32
imp 6697 6757
imp 6758 32
imp 6692 6759
imp 6760 32
imp 6761 360
imp 6762 32
imp 6763 32
imp 6687 6764
imp 6765 32
imp 6766 32
all 6767
imp 6768 32
imp 6769 32
all 6770
imp 6771 32
imp 6772 1241
imp 6773 32
imp 6774 32
imp 6672 6775
imp 6776 32
imp 6777 32
all 6778
imp 6779 32
imp 6780 32
all 6781
imp 6782 32
imp 6637 6783
imp 993 3413
all 6785
imp 6786 32
imp 989 6787
imp 6788 32
imp 6789 32
imp 93 6790
imp 6791 32
imp 6792 32
all 6793
imp 6794 32
imp 6795 32
all 6796
imp 6797 32
+ 681 1
= 6799 97
imp 6800 32
all 6801
imp 6802 32
imp 6803 160
= 162 183
imp 6805 32
all 6806
imp 6807 32
= 168 644
= 120 2450
imp 6810 32
all 6811
imp 6812 32
imp 6813 222
all 6814
all 6815
s 137
* 6817 5
s 6818
= 226 6819
imp 6820 32
all 6821
imp 6822 32
* 1 6819
+ 6824 97
= 17 6825
imp 6826 32
all 6827
imp 6828 32
imp 6829 32
imp 6823 6830
imp 6831 32
imp 6832 32
imp 6816 6833
imp 6834 32
imp 6835 32
imp 182 6836
imp 6837 32
imp 6838 32
all 6839
imp 6840 32
imp 6841 32
all 6842
imp 6843 32
imp 6844 337
imp 6845 32
imp 6846 32
imp 6809 6847
imp 6848 32
imp 6849 32
all 6850
imp 6851 32
imp 6852 32
all 6853
imp 6854 32
imp 6855 32
all 6856
imp 6857 32
imp 6858 32
all 6859
imp 6860 32
imp 6808 6861
imp 6862 32
imp 6804 6863
imp 6864 32
imp 6865 360
imp 6866 32
imp 6867 32
imp 2805 6868
imp 6869 32
imp 6870 32
all 6871
imp 6872 32
imp 6873 32
all 6874
imp 6875 32
imp 6876 390
imp 6877 32
imp 6878 32
imp 136 6879
imp 6880 32
imp 6881 32
all 6882
imp 6883 32
imp 6884 32
all 6885
imp 6886 32
imp 1057 6887
all 6888
imp 6889 32
imp 1053 6890
imp 6891 32
imp 6892 32
imp 93 6893
imp 6894 32
imp 6895 32
all 6896
imp 6897 32
imp 6898 32
all 6899
imp 6900 32
* 300 428
s 6902
= 120 6903
imp 6904 32
all 6905
imp 6906 32
* 1 6903
+ 6908 17
= 435 6909
imp 6910 32
all 6911
imp 6912 32
imp 6913 32
imp 6907 6914
imp 6915 32
= 1970 114
imp 6917 32
all 6918
imp 6919 32
imp 6920 160
= 1129 169
imp 6922 32
all 6923
imp 6924 32
= 1134 227
imp 2015 1207
imp 6927 32
imp 6928 32
imp 6926 6929
imp 6930 32
imp 6931 32
all 6932
imp 6933 32
imp 6934 32
all 6935
imp 6936 32
imp 6937 32
all 6938
imp 6939 32
imp 6940 32
all 6941
imp 6942 32
imp 6925 6943
imp 6944 32
imp 6921 6945
imp 6946 32
imp 6947 360
imp 6948 32
imp 6949 32
imp 6916 6950
imp 6951 32
imp 6952 32
all 6953
imp 6954 32
imp 6955 32
all 6956
imp 6957 32
imp 6958 1241
imp 6959 32
imp 6960 32
imp 6901 6961
imp 6962 32
imp 6963 32
all 6964
imp 6965 32
imp 6966 32
all 6967
imp 6968 32
imp 6798 6969
all 6970
+ 68 94
imp 993 2589
all 6973
imp 6974 32
imp 989 6975
imp 6976 32
imp 6977 32
imp 93 6978
imp 6979 32
imp 6980 32
all 6981
imp 6982 32
imp 6983 32
all 6984
imp 6985 32
imp 1057 4350
all 6987
imp 6988 32
imp 1053 6989
imp 6990 32
imp 6991 32
imp 93 6992
imp 6993 32
imp 6994 32
all 6995
imp 6996 32
imp 6997 32
all 6998
imp 6999 32
* 300 435
s 7001
= 120 7002
imp 7003 32
all 7004
imp 7005 32
* 1 7002
+ 7007 17
= 137 7008
imp 7009 32
all 7010
imp 7011 32
imp 7012 32
imp 7006 7013
imp 7014 32
imp 7015 1231
imp 7016 32
imp 7017 32
all 7018
imp 7019 32
imp 7020 32
all 7021
imp 7022 32
imp 7023 1241
imp 7024 32
imp 7025 32
imp 7000 7026
imp 7027 32
imp 7028 32
all 7029
imp 7030 32
imp 7031 32
all 7032
imp 7033 32
imp 6986 7034
all 7035
all 7036
= 2796 1001
imp 7038 32
all 7039
imp 7040 32
imp 7041 32
imp 999 7042
imp 7043 32
imp 7044 363
imp 7045 32
imp 7046 32
all 7047
imp 7048 32
imp 7049 32
all 7050
imp 7051 32
imp 7052 390
imp 7053 32
imp 7054 32
imp 136 7055
imp 7056 32
imp 7057 32
all 7058
imp 7059 32
imp 7060 32
all 7061
imp 7062 32
imp 993 7063
all 7064
imp 7065 32
imp 989 7066
imp 7067 32
imp 7068 32
imp 93 7069
imp 7070 32
imp 7071 32
all 7072
imp 7073 32
imp 7074 32
all 7075
imp 7076 32
= 3559 1066
imp 7078 32
all 7079
imp 7080 32
imp 7081 32
imp 1063 7082
imp 7083 32
imp 7084 732
imp 7085 32
imp 7086 32
all 7087
imp 7088 32
imp 7089 32
all 7090
imp 7091 32
imp 7092 390
imp 7093 32
imp 7094 32
imp 136 7095
imp 7096 32
imp 7097 32
all 7098
imp 7099 32
imp 7100 32
all 7101
imp 7102 32
imp 1057 7103
all 7104
imp 7105 32
imp 1053 7106
imp 7107 32
imp 7108 32
imp 93 7109
imp 7110 32
imp 7111 32
all 7112
imp 7113 32
imp 7114 32
all 7115
imp 7116 32
= 144 1114
imp 7118 32
all 7119
imp 7120 32
imp 7121 32
imp 1112 7122
imp 7123 32
imp 7124 1231
imp 7125 32
imp 7126 32
all 7127
imp 7128 32
imp 7129 32
all 7130
imp 7131 32
imp 7132 1241
imp 7133 32
imp 7134 32
imp 7117 7135
imp 7136 32
imp 7137 32
all 7138
imp 7139 32
imp 7140 32
all 7141
imp 7142 32
imp 7077 7143
all 7144
all 7145
all 7146
mp 1258 6124 6124
spec 1257 227 7148
spec 7147 671 7149
spec 7037 114 7150
spec 6971 6972 7151
spec 6784 42 7152
mp 6342 7153 6124
+ 2766 3148
= 3147 7155
+ 97 17
+ 94 42
+ 7158 3527
= 7157 7159
s 6654
* 7161 5
s 7162
= 96 7163
imp 7164 32
all 7165
imp 7166 32
* 1 7163
+ 7168 94
= 17 7169
imp 7170 32
all 7171
imp 7172 32
imp 7173 32
imp 7167 7174
imp 7175 32
= 7 6483
imp 7177 32
all 7178
imp 7179 32
imp 2459 6868
imp 7181 32
imp 7182 32
all 7183
imp 7184 32
imp 7185 32
all 7186
imp 7187 32
imp 7188 390
imp 7189 32
imp 7190 32
imp 136 7191
imp 7192 32
imp 7193 32
all 7194
imp 7195 32
imp 7196 32
all 7197
imp 7198 32
imp 7180 7199
all 7200
imp 7201 32
imp 7176 7202
imp 7203 32
imp 7204 32
imp 93 7205
imp 7206 32
imp 7207 32
all 7208
imp 7209 32
imp 7210 32
all 7211
imp 7212 32
* 7161 673
s 7214
= 120 7215
imp 7216 32
all 7217
imp 7218 32
* 1 7215
+ 7220 17
= 644 7221
imp 7222 32
all 7223
imp 7224 32
imp 7225 32
imp 7219 7226
imp 7227 32
= 1970 6654
imp 7229 32
all 7230
imp 7231 32
imp 7232 160
+ 6654 1
= 7234 169
imp 7235 32
all 7236
imp 7237 32
+ 68 1064
+ 7239 42
= 7240 227
+ 68 514
= 120 7242
imp 7243 32
all 7244
imp 7245 32
imp 7246 222
all 7247
all 7248
s 6520
* 7250 5
s 7251
= 96 7252
imp 7253 32
all 7254
imp 7255 32
* 1 7252
+ 7257 94
= 17 7258
imp 7259 32
all 7260
imp 7261 32
imp 7262 32
imp 7256 7263
imp 7264 32
imp 7265 32
imp 7249 7266
imp 7267 32
imp 7268 32
imp 182 7269
imp 7270 32
imp 7271 32
all 7272
imp 7273 32
imp 7274 32
all 7275
imp 7276 32
imp 7277 334
imp 7278 32
imp 7279 32
imp 2015 7280
imp 7281 32
imp 7282 32
imp 7241 7283
imp 7284 32
imp 7285 32
all 7286
imp 7287 32
imp 7288 32
all 7289
imp 7290 32
imp 7291 32
all 7292
imp 7293 32
imp 7294 32
all 7295
imp 7296 32
imp 7238 7297
imp 7298 32
imp 7233 7299
imp 7300 32
imp 7301 360
imp 7302 32
imp 7303 32
imp 7228 7304
imp 7305 32
imp 7306 32
all 7307
imp 7308 32
imp 7309 32
all 7310
imp 7311 32
= 114 8
imp 7313 32
imp 7312 7314
imp 7315 32
imp 7316 32
imp 7213 7317
imp 7318 32
imp 7319 32
all 7320
imp 7321 32
imp 7322 32
all 7323
s 6422
* 7325 5
s 7326
= 1123 7327
imp 7328 32
all 7329
imp 7330 32
* 1 7327
+ 7332 63
= 17 7333
imp 7334 32
all 7335
imp 7336 32
imp 7337 32
imp 7331 7338
imp 7339 32
= 7 6638
imp 7341 32
all 7342
imp 7343 32
imp 7344 3446
all 7345
imp 7346 32
imp 7340 7347
imp 7348 32
imp 7349 32
imp 93 7350
imp 7351 32
imp 7352 32
all 7353
imp 7354 32
imp 7355 32
all 7356
imp 7357 32
s 6638
* 7359 5
s 7360
= 299 7361
imp 7362 32
all 7363
imp 7364 32
* 1 7361
+ 7366 42
= 17 7367
imp 7368 32
all 7369
imp 7370 32
imp 7371 32
imp 7365 7372
imp 7373 32
= 7 7161
imp 7375 32
all 7376
imp 7377 32
imp 7378 3813
all 7379
imp 7380 32
imp 7374 7381
imp 7382 32
imp 7383 32
imp 93 7384
imp 7385 32
imp 7386 32
all 7387
imp 7388 32
imp 7389 32
all 7390
imp 7391 32
s 6483
* 7393 5
s 7394
= 96 7395
imp 7396 32
all 7397
imp 7398 32
* 1 7395
+ 7400 94
= 17 7401
imp 7402 32
all 7403
imp 7404 32
imp 7405 32
imp 7399 7406
imp 7407 32
= 7 6698
imp 7409 32
all 7410
imp 7411 32
+ 1988 1
= 7413 97
imp 7414 32
all 7415
imp 7416 32
imp 7417 160
= 162 514
imp 7419 32
all 7420
imp 7421 32
= 168 428
= 120 2561
imp 7424 32
all 7425
imp 7426 32
imp 7427 222
all 7428
all 7429
s 144
* 7431 5
s 7432
= 226 7433
imp 7434 32
all 7435
imp 7436 32
* 1 7433
+ 7438 97
= 17 7439
imp 7440 32
all 7441
imp 7442 32
imp 7443 32
imp 7437 7444
imp 7445 32
imp 7446 32
imp 7430 7447
imp 7448 32
imp 7449 32
imp 182 7450
imp 7451 32
imp 7452 32
all 7453
imp 7454 32
imp 7455 32
all 7456
imp 7457 32
imp 7458 337
imp 7459 32
imp 7460 32
imp 7423 7461
imp 7462 32
imp 7463 32
all 7464
imp 7465 32
imp 7466 32
all 7467
imp 7468 32
imp 7469 32
all 7470
imp 7471 32
imp 7472 32
all 7473
imp 7474 32
imp 7422 7475
imp 7476 32
imp 7418 7477
imp 7478 32
imp 7479 360
imp 7480 32
imp 7481 32
imp 2570 7482
imp 7483 32
imp 7484 32
all 7485
imp 7486 32
imp 7487 32
all 7488
imp 7489 32
imp 7490 390
imp 7491 32
imp 7492 32
imp 136 7493
imp 7494 32
imp 7495 32
all 7496
imp 7497 32
imp 7498 32
all 7499
imp 7500 32
imp 7412 7501
all 7502
imp 7503 32
imp 7408 7504
imp 7505 32
imp 7506 32
imp 93 7507
imp 7508 32
imp 7509 32
all 7510
imp 7511 32
imp 7512 32
all 7513
imp 7514 32
* 7393 644
s 7516
= 120 7517
imp 7518 32
all 7519
imp 7520 32
* 1 7517
+ 7522 17
= 428 7523
imp 7524 32
all 7525
imp 7526 32
imp 7527 32
imp 7521 7528
imp 7529 32
= 1563 6483
imp 7531 32
all 7532
imp 7533 32
imp 7534 160
+ 6483 1
= 7536 1064
imp 7537 32
all 7538
imp 7539 32
+ 6528 42
= 7541 530
+ 68 673
= 120 7543
imp 7544 32
all 7545
imp 7546 32
imp 7547 222
all 7548
all 7549
s 6701
* 7551 5
s 7552
= 96 7553
imp 7554 32
all 7555
imp 7556 32
* 1 7553
+ 7558 94
= 17 7559
imp 7560 32
all 7561
imp 7562 32
imp 7563 32
imp 7557 7564
imp 7565 32
imp 7566 32
imp 7550 7567
imp 7568 32
imp 7569 32
imp 182 7570
imp 7571 32
imp 7572 32
all 7573
imp 7574 32
imp 7575 32
all 7576
imp 7577 32
imp 7578 334
imp 7579 32
imp 7580 32
imp 1608 7581
imp 7582 32
imp 7583 32
imp 7542 7584
imp 7585 32
imp 7586 32
all 7587
imp 7588 32
imp 7589 32
all 7590
imp 7591 32
imp 7592 32
all 7593
imp 7594 32
imp 7595 32
all 7596
imp 7597 32
imp 7540 7598
imp 7599 32
imp 7535 7600
imp 7601 32
imp 7602 360
imp 7603 32
imp 7604 32
imp 7530 7605
imp 7606 32
imp 7607 32
all 7608
imp 7609 32
imp 7610 32
all 7611
imp 7612 32
imp 7613 1241
imp 7614 32
imp 7615 32
imp 7515 7616
imp 7617 32
imp 7618 32
all 7619
imp 7620 32
imp 7621 32
all 7622
imp 7623 32
imp 7392 7624
imp 993 7199
all 7626
imp 7627 32
imp 989 7628
imp 7629 32
imp 7630 32
imp 93 7631
imp 7632 32
imp 7633 32
all 7634
imp 7635 32
imp 7636 32
all 7637
imp 7638 32
+ 1581 1
= 7640 97
imp 7641 32
all 7642
imp 7643 32
imp 7644 160
= 162 673
imp 7646 32
all 7647
imp 7648 32
= 168 435
= 120 2796
imp 7651 32
all 7652
imp 7653 32
imp 7654 222
all 7655
all 7656
s 2450
* 7658 5
s 7659
= 226 7660
imp 7661 32
all 7662
imp 7663 32
* 1 7660
+ 7665 97
= 17 7666
imp 7667 32
all 7668
imp 7669 32
imp 7670 32
imp 7664 7671
imp 7672 32
imp 7673 32
imp 7657 7674
imp 7675 32
imp 7676 32
imp 182 7677
imp 7678 32
imp 7679 32
all 7680
imp 7681 32
imp 7682 32
all 7683
imp 7684 32
imp 7685 337
imp 7686 32
imp 7687 32
imp 7650 7688
imp 7689 32
imp 7690 32
all 7691
imp 7692 32
imp 7693 32
all 7694
imp 7695 32
imp 7696 32
all 7697
imp 7698 32
imp 7699 32
all 7700
imp 7701 32
imp 7649 7702
imp 7703 32
imp 7645 7704
imp 7705 32
imp 7706 360
imp 7707 32
imp 7708 32
imp 2805 7709
imp 7710 32
imp 7711 32
all 7712
imp 7713 32
imp 7714 32
all 7715
imp 7716 32
imp 7717 390
imp 7718 32
imp 7719 32
imp 136 7720
imp 7721 32
imp 7722 32
all 7723
imp 7724 32
imp 7725 32
all 7726
imp 7727 32
imp 1057 7728
all 7729
imp 7730 32
imp 1053 7731
imp 7732 32
imp 7733 32
imp 93 7734
imp 7735 32
imp 7736 32
all 7737
imp 7738 32
imp 7739 32
all 7740
imp 7741 32
= 2945 114
imp 7743 32
all 7744
imp 7745 32
imp 7746 160
= 1129 671
imp 7748 32
all 7749
imp 7750 32
= 1134 183
imp 2990 1207
imp 7753 32
imp 7754 32
imp 7752 7755
imp 7756 32
imp 7757 32
all 7758
imp 7759 32
imp 7760 32
all 7761
imp 7762 32
imp 7763 32
all 7764
imp 7765 32
imp 7766 32
all 7767
imp 7768 32
imp 7751 7769
imp 7770 32
imp 7747 7771
imp 7772 32
imp 7773 360
imp 7774 32
imp 7775 32
imp 6916 7776
imp 7777 32
imp 7778 32
all 7779
imp 7780 32
imp 7781 32
all 7782
imp 7783 32
imp 7784 1241
imp 7785 32
imp 7786 32
imp 7742 7787
imp 7788 32
imp 7789 32
all 7790
imp 7791 32
imp 7792 32
all 7793
imp 7794 32
imp 7639 7795
all 7796
+ 68 114
spec 7037 167 7150
spec 7797 7798 7799
spec 7625 94 7800
mp 7358 7801 6124
+ 114 42
+ 97 94
+ 7804 3894
= 7803 7805
+ 63 94
+ 114 97
* 74 263
+ 7808 7809
= 7807 7810
s 6698
* 7812 5
s 7813
= 96 7814
imp 7815 32
all 7816
imp 7817 32
* 1 7814
+ 7819 94
= 17 7820
imp 7821 32
all 7822
imp 7823 32
imp 7824 32
imp 7818 7825
imp 7826 32
= 7 7239
imp 7828 32
all 7829
imp 7830 32
imp 2459 7709
imp 7832 32
imp 7833 32
all 7834
imp 7835 32
imp 7836 32
all 7837
imp 7838 32
imp 7839 390
imp 7840 32
imp 7841 32
imp 136 7842
imp 7843 32
imp 7844 32
all 7845
imp 7846 32
imp 7847 32
all 7848
imp 7849 32
imp 7831 7850
all 7851
imp 7852 32
imp 7827 7853
imp 7854 32
imp 7855 32
imp 93 7856
imp 7857 32
imp 7858 32
all 7859
imp 7860 32
imp 7861 32
all 7862
imp 7863 32
* 7812 673
s 7865
= 120 7866
imp 7867 32
all 7868
imp 7869 32
* 1 7866
+ 7871 17
= 644 7872
imp 7873 32
all 7874
imp 7875 32
imp 7876 32
imp 7870 7877
imp 7878 32
= 2945 6698
imp 7880 32
all 7881
imp 7882 32
imp 7883 160
+ 6698 1
= 7885 671
imp 7886 32
all 7887
imp 7888 32
+ 6709 42
= 7890 183
+ 68 644
= 120 7892
imp 7893 32
all 7894
imp 7895 32
imp 7896 222
all 7897
all 7898
s 7242
* 7900 5
s 7901
= 96 7902
imp 7903 32
all 7904
imp 7905 32
* 1 7902
+ 7907 94
= 17 7908
imp 7909 32
all 7910
imp 7911 32
imp 7912 32
imp 7906 7913
imp 7914 32
imp 7915 32
imp 7899 7916
imp 7917 32
imp 7918 32
imp 182 7919
imp 7920 32
imp 7921 32
all 7922
imp 7923 32
imp 7924 32
all 7925
imp 7926 32
imp 7927 334
imp 7928 32
imp 7929 32
imp 2990 7930
imp 7931 32
imp 7932 32
imp 7891 7933
imp 7934 32
imp 7935 32
all 7936
imp 7937 32
imp 7938 32
all 7939
imp 7940 32
imp 7941 32
all 7942
imp 7943 32
imp 7944 32
all 7945
imp 7946 32
imp 7889 7947
imp 7948 32
imp 7884 7949
imp 7950 32
imp 7951 360
imp 7952 32
imp 7953 32
imp 7879 7954
imp 7955 32
imp 7956 32
all 7957
imp 7958 32
imp 7959 32
all 7960
imp 7961 32
= 63 8
imp 7963 32
imp 7962 7964
imp 7965 32
imp 7966 32
imp 7864 7967
imp 7968 32
imp 7969 32
all 7970
imp 7971 32
imp 7972 32
all 7973
s 7161
* 7975 5
s 7976
= 1280 7977
imp 7978 32
all 7979
imp 7980 32
* 1 7977
+ 7982 167
= 17 7983
imp 7984 32
all 7985
imp 7986 32
imp 7987 32
imp 7981 7988
imp 7989 32
= 7 7393
imp 7991 32
all 7992
imp 7993 32
imp 1562 6868
imp 7995 32
imp 7996 32
all 7997
imp 7998 32
imp 7999 32
all 8000
imp 8001 32
imp 8002 390
imp 8003 32
imp 8004 32
imp 136 8005
imp 8006 32
imp 8007 32
all 8008
imp 8009 32
imp 8010 32
all 8011
imp 8012 32
imp 7994 8013
all 8014
imp 8015 32
imp 7990 8016
imp 8017 32
imp 8018 32
imp 93 8019
imp 8020 32
imp 8021 32
all 8022
imp 8023 32
imp 8024 32
all 8025
imp 8026 32
s 7393
* 8028 5
s 8029
= 299 8030
imp 8031 32
all 8032
imp 8033 32
* 1 8030
+ 8035 42
= 17 8036
imp 8037 32
all 8038
imp 8039 32
imp 8040 32
imp 8034 8041
imp 8042 32
= 7 7812
imp 8044 32
all 8045
imp 8046 32
imp 153 7482
imp 8048 32
imp 8049 32
all 8050
imp 8051 32
imp 8052 32
all 8053
imp 8054 32
imp 8055 390
imp 8056 32
imp 8057 32
imp 136 8058
imp 8059 32
imp 8060 32
all 8061
imp 8062 32
imp 8063 32
all 8064
imp 8065 32
imp 8047 8066
all 8067
imp 8068 32
imp 8043 8069
imp 8070 32
imp 8071 32
imp 93 8072
imp 8073 32
imp 8074 32
all 8075
imp 8076 32
imp 8077 32
all 8078
imp 8079 32
s 7239
* 8081 5
s 8082
= 96 8083
imp 8084 32
all 8085
imp 8086 32
* 1 8083
+ 8088 94
= 17 8089
imp 8090 32
all 8091
imp 8092 32
imp 8093 32
imp 8087 8094
imp 8095 32
= 7 6528
imp 8097 32
all 8098
imp 8099 32
+ 2963 1
= 8101 97
imp 8102 32
all 8103
imp 8104 32
imp 8105 160
= 162 644
imp 8107 32
all 8108
imp 8109 32
= 168 137
= 120 3179
imp 8112 32
all 8113
imp 8114 32
imp 8115 222
all 8116
all 8117
s 2561
* 8119 5
s 8120
= 226 8121
imp 8122 32
all 8123
imp 8124 32
* 1 8121
+ 8126 97
= 17 8127
imp 8128 32
all 8129
imp 8130 32
imp 8131 32
imp 8125 8132
imp 8133 32
imp 8134 32
imp 8118 8135
imp 8136 32
imp 8137 32
imp 182 8138
imp 8139 32
imp 8140 32
all 8141
imp 8142 32
imp 8143 32
all 8144
imp 8145 32
imp 8146 337
imp 8147 32
imp 8148 32
imp 8111 8149
imp 8150 32
imp 8151 32
all 8152
imp 8153 32
imp 8154 32
all 8155
imp 8156 32
imp 8157 32
all 8158
imp 8159 32
imp 8160 32
all 8161
imp 8162 32
imp 8110 8163
imp 8164 32
imp 8106 8165
imp 8166 32
imp 8167 360
imp 8168 32
imp 8169 32
imp 2570 8170
imp 8171 32
imp 8172 32
all 8173
imp 8174 32
imp 8175 32
all 8176
imp 8177 32
imp 8178 390
imp 8179 32
imp 8180 32
imp 136 8181
imp 8182 32
imp 8183 32
all 8184
imp 8185 32
imp 8186 32
all 8187
imp 8188 32
imp 8100 8189
all 8190
imp 8191 32
imp 8096 8192
imp 8193 32
imp 8194 32
imp 93 8195
imp 8196 32
imp 8197 32
all 8198
imp 8199 32
imp 8200 32
all 8201
imp 8202 32
* 8081 644
s 8204
= 120 8205
imp 8206 32
all 8207
imp 8208 32
* 1 8205
+ 8210 17
= 428 8211
imp 8212 32
all 8213
imp 8214 32
imp 8215 32
imp 8209 8216
imp 8217 32
= 3325 7239
imp 8219 32
all 8220
imp 8221 32
imp 8222 160
+ 7239 1
= 8224 227
imp 8225 32
all 8226
imp 8227 32
+ 6520 42
= 8229 514
+ 68 428
= 120 8231
imp 8232 32
all 8233
imp 8234 32
imp 8235 222
all 8236
all 8237
s 7543
* 8239 5
s 8240
= 96 8241
imp 8242 32
all 8243
imp 8244 32
* 1 8241
+ 8246 94
= 17 8247
imp 8248 32
all 8249
imp 8250 32
imp 8251 32
imp 8245 8252
imp 8253 32
imp 8254 32
imp 8238 8255
imp 8256 32
imp 8257 32
imp 182 8258
imp 8259 32
imp 8260 32
all 8261
imp 8262 32
imp 8263 32
all 8264
imp 8265 32
imp 8266 334
imp 8267 32
imp 8268 32
imp 3370 8269
imp 8270 32
imp 8271 32
imp 8230 8272
imp 8273 32
imp 8274 32
all 8275
imp 8276 32
imp 8277 32
all 8278
imp 8279 32
imp 8280 32
all 8281
imp 8282 32
imp 8283 32
all 8284
imp 8285 32
imp 8228 8286
imp 8287 32
imp 8223 8288
imp 8289 32
imp 8290 360
imp 8291 32
imp 8292 32
imp 8218 8293
imp 8294 32
imp 8295 32
all 8296
imp 8297 32
imp 8298 32
all 8299
imp 8300 32
imp 8301 1241
imp 8302 32
imp 8303 32
imp 8203 8304
imp 8305 32
imp 8306 32
all 8307
imp 8308 32
imp 8309 32
all 8310
imp 8311 32
imp 8080 8312
imp 993 7850
all 8314
imp 8315 32
imp 989 8316
imp 8317 32
imp 8318 32
imp 93 8319
imp 8320 32
imp 8321 32
all 8322
imp 8323 32
imp 8324 32
all 8325
imp 8326 32
+ 3343 1
= 8328 97
imp 8329 32
all 8330
imp 8331 32
imp 8332 160
= 162 428
imp 8334 32
all 8335
imp 8336 32
= 168 144
= 120 3559
imp 8339 32
all 8340
imp 8341 32
imp 8342 222
all 8343
all 8344
s 2796
* 8346 5
s 8347
= 226 8348
imp 8349 32
all 8350
imp 8351 32
* 1 8348
+ 8353 97
= 17 8354
imp 8355 32
all 8356
imp 8357 32
imp 8358 32
imp 8352 8359
imp 8360 32
imp 8361 32
imp 8345 8362
imp 8363 32
imp 8364 32
imp 182 8365
imp 8366 32
imp 8367 32
all 8368
imp 8369 32
imp 8370 32
all 8371
imp 8372 32
imp 8373 337
imp 8374 32
imp 8375 32
imp 8338 8376
imp 8377 32
imp 8378 32
all 8379
imp 8380 32
imp 8381 32
all 8382
imp 8383 32
imp 8384 32
all 8385
imp 8386 32
imp 8387 32
all 8388
imp 8389 32
imp 8337 8390
imp 8391 32
imp 8333 8392
imp 8393 32
imp 8394 360
imp 8395 32
imp 8396 32
imp 2805 8397
imp 8398 32
imp 8399 32
all 8400
imp 8401 32
imp 8402 32
all 8403
imp 8404 32
imp 8405 390
imp 8406 32
imp 8407 32
imp 136 8408
imp 8409 32
imp 8410 32
all 8411
imp 8412 32
imp 8413 32
all 8414
imp 8415 32
imp 1057 8416
all 8417
imp 8418 32
imp 1053 8419
imp 8420 32
imp 8421 32
imp 93 8422
imp 8423 32
imp 8424 32
all 8425
imp 8426 32
imp 8427 32
all 8428
imp 8429 32
= 3692 114
imp 8431 32
all 8432
imp 8433 32
imp 8434 160
= 1129 530
imp 8436 32
all 8437
imp 8438 32
= 1134 673
imp 3737 1207
imp 8441 32
imp 8442 32
imp 8440 8443
imp 8444 32
imp 8445 32
all 8446
imp 8447 32
imp 8448 32
all 8449
imp 8450 32
imp 8451 32
all 8452
imp 8453 32
imp 8454 32
all 8455
imp 8456 32
imp 8439 8457
imp 8458 32
imp 8435 8459
imp 8460 32
imp 8461 360
imp 8462 32
imp 8463 32
imp 6916 8464
imp 8465 32
imp 8466 32
all 8467
imp 8468 32
imp 8469 32
all 8470
imp 8471 32
imp 8472 1241
imp 8473 32
imp 8474 32
imp 8430 8475
imp 8476 32
imp 8477 32
all 8478
imp 8479 32
imp 8480 32
all 8481
imp 8482 32
imp 8327 8483
all 8484
spec 7037 74 7150
spec 8485 1543 8486
spec 8313 97 8487
mp 8027 8488 6124
+ 167 97
+ 63 114
* 263 492
+ 8491 8492
= 8490 8493
+ 487 114
+ 167 63
* 492 169
+ 8496 8497
= 8495 8498
= 7 6709
imp 8500 32
all 8501
imp 8502 32
imp 2459 8397
imp 8504 32
imp 8505 32
all 8506
imp 8507 32
imp 8508 32
all 8509
imp 8510 32
imp 8511 390
imp 8512 32
imp 8513 32
imp 136 8514
imp 8515 32
imp 8516 32
all 8517
imp 8518 32
imp 8519 32
all 8520
imp 8521 32
imp 8503 8522
all 8523
imp 8524 32
imp 6544 8525
imp 8526 32
imp 8527 32
imp 93 8528
imp 8529 32
imp 8530 32
all 8531
imp 8532 32
imp 8533 32
all 8534
imp 8535 32
* 6529 673
s 8537
= 120 8538
imp 8539 32
all 8540
imp 8541 32
* 1 8538
+ 8543 17
= 644 8544
imp 8545 32
all 8546
imp 8547 32
imp 8548 32
imp 8542 8549
imp 8550 32
= 3692 6528
imp 8552 32
all 8553
imp 8554 32
imp 8555 160
+ 6528 1
= 8557 530
imp 8558 32
all 8559
imp 8560 32
+ 6701 42
= 8562 673
+ 68 435
= 120 8564
imp 8565 32
all 8566
imp 8567 32
imp 8568 222
all 8569
all 8570
s 7892
* 8572 5
s 8573
= 96 8574
imp 8575 32
all 8576
imp 8577 32
* 1 8574
+ 8579 94
= 17 8580
imp 8581 32
all 8582
imp 8583 32
imp 8584 32
imp 8578 8585
imp 8586 32
imp 8587 32
imp 8571 8588
imp 8589 32
imp 8590 32
imp 182 8591
imp 8592 32
imp 8593 32
all 8594
imp 8595 32
imp 8596 32
all 8597
imp 8598 32
imp 8599 334
imp 8600 32
imp 8601 32
imp 3737 8602
imp 8603 32
imp 8604 32
imp 8563 8605
imp 8606 32
imp 8607 32
all 8608
imp 8609 32
imp 8610 32
all 8611
imp 8612 32
imp 8613 32
all 8614
imp 8615 32
imp 8616 32
all 8617
imp 8618 32
imp 8561 8619
imp 8620 32
imp 8556 8621
imp 8622 32
imp 8623 360
imp 8624 32
imp 8625 32
imp 8551 8626
imp 8627 32
imp 8628 32
all 8629
imp 8630 32
imp 8631 32
all 8632
imp 8633 32
= 167 8
imp 8635 32
imp 8634 8636
imp 8637 32
imp 8638 32
imp 8536 8639
imp 8640 32
imp 8641 32
all 8642
imp 8643 32
imp 8644 32
all 8645
s 7812
* 8647 5
s 8648
= 3312 8649
imp 8650 32
all 8651
imp 8652 32
* 1 8649
+ 8654 487
= 17 8655
imp 8656 32
all 8657
imp 8658 32
imp 8659 32
imp 8653 8660
imp 8661 32
= 7 8081
imp 8663 32
all 8664
imp 8665 32
imp 1562 7709
imp 8667 32
imp 8668 32
all 8669
imp 8670 32
imp 8671 32
all 8672
imp 8673 32
imp 8674 390
imp 8675 32
imp 8676 32
imp 136 8677
imp 8678 32
imp 8679 32
all 8680
imp 8681 32
imp 8682 32
all 8683
imp 8684 32
imp 8666 8685
all 8686
imp 8687 32
imp 8662 8688
imp 8689 32
imp 8690 32
imp 93 8691
imp 8692 32
imp 8693 32
all 8694
imp 8695 32
imp 8696 32
all 8697
imp 8698 32
s 8081
* 8700 5
s 8701
= 299 8702
imp 8703 32
all 8704
imp 8705 32
* 1 8702
+ 8707 42
= 17 8708
imp 8709 32
all 8710
imp 8711 32
imp 8712 32
imp 8706 8713
imp 8714 32
= 7 6529
imp 8716 32
all 8717
imp 8718 32
imp 153 8170
imp 8720 32
imp 8721 32
all 8722
imp 8723 32
imp 8724 32
all 8725
imp 8726 32
imp 8727 390
imp 8728 32
imp 8729 32
imp 136 8730
imp 8731 32
imp 8732 32
all 8733
imp 8734 32
imp 8735 32
all 8736
imp 8737 32
imp 8719 8738
all 8739
imp 8740 32
imp 8715 8741
imp 8742 32
imp 8743 32
imp 93 8744
imp 8745 32
imp 8746 32
all 8747
imp 8748 32
imp 8749 32
all 8750
imp 8751 32
= 7 6520
imp 8753 32
all 8754
imp 8755 32
+ 3710 1
= 8757 97
imp 8758 32
all 8759
imp 8760 32
imp 8761 160
= 162 435
imp 8763 32
all 8764
imp 8765 32
= 168 2450
= 120 3927
imp 8768 32
all 8769
imp 8770 32
imp 8771 222
all 8772
all 8773
s 3179
* 8775 5
s 8776
= 226 8777
imp 8778 32
all 8779
imp 8780 32
* 1 8777
+ 8782 97
= 17 8783
imp 8784 32
all 8785
imp 8786 32
imp 8787 32
imp 8781 8788
imp 8789 32
imp 8790 32
imp 8774 8791
imp 8792 32
imp 8793 32
imp 182 8794
imp 8795 32
imp 8796 32
all 8797
imp 8798 32
imp 8799 32
all 8800
imp 8801 32
imp 8802 337
imp 8803 32
imp 8804 32
imp 8767 8805
imp 8806 32
imp 8807 32
all 8808
imp 8809 32
imp 8810 32
all 8811
imp 8812 32
imp 8813 32
all 8814
imp 8815 32
imp 8816 32
all 8817
imp 8818 32
imp 8766 8819
imp 8820 32
imp 8762 8821
imp 8822 32
imp 8823 360
imp 8824 32
imp 8825 32
imp 2570 8826
imp 8827 32
imp 8828 32
all 8829
imp 8830 32
imp 8831 32
all 8832
imp 8833 32
imp 8834 390
imp 8835 32
imp 8836 32
imp 136 8837
imp 8838 32
imp 8839 32
all 8840
imp 8841 32
imp 8842 32
all 8843
imp 8844 32
imp 8756 8845
all 8846
imp 8847 32
imp 6725 8848
imp 8849 32
imp 8850 32
imp 93 8851
imp 8852 32
imp 8853 32
all 8854
imp 8855 32
imp 8856 32
all 8857
imp 8858 32
* 6710 644
s 8860
= 120 8861
imp 8862 32
all 8863
imp 8864 32
* 1 8861
+ 8866 17
= 428 8867
imp 8868 32
all 8869
imp 8870 32
imp 8871 32
imp 8865 8872
imp 8873 32
= 6799 6709
imp 8875 32
all 8876
imp 8877 32
imp 8878 160
+ 6709 1
= 8880 183
imp 8881 32
all 8882
imp 8883 32
+ 7242 42
= 8885 644
+ 68 137
= 120 8887
imp 8888 32
all 8889
imp 8890 32
imp 8891 222
all 8892
all 8893
s 8231
* 8895 5
s 8896
= 96 8897
imp 8898 32
all 8899
imp 8900 32
* 1 8897
+ 8902 94
= 17 8903
imp 8904 32
all 8905
imp 8906 32
imp 8907 32
imp 8901 8908
imp 8909 32
imp 8910 32
imp 8894 8911
imp 8912 32
imp 8913 32
imp 182 8914
imp 8915 32
imp 8916 32
all 8917
imp 8918 32
imp 8919 32
all 8920
imp 8921 32
imp 8922 334
imp 8923 32
imp 8924 32
imp 6844 8925
imp 8926 32
imp 8927 32
imp 8886 8928
imp 8929 32
imp 8930 32
all 8931
imp 8932 32
imp 8933 32
all 8934
imp 8935 32
imp 8936 32
all 8937
imp 8938 32
imp 8939 32
all 8940
imp 8941 32
imp 8884 8942
imp 8943 32
imp 8879 8944
imp 8945 32
imp 8946 360
imp 8947 32
imp 8948 32
imp 8874 8949
imp 8950 32
imp 8951 32
all 8952
imp 8953 32
imp 8954 32
all 8955
imp 8956 32
imp 8957 1241
imp 8958 32
imp 8959 32
imp 8859 8960
imp 8961 32
imp 8962 32
all 8963
imp 8964 32
imp 8965 32
all 8966
imp 8967 32
imp 8752 8968
imp 993 8522
all 8970
imp 8971 32
imp 989 8972
imp 8973 32
imp 8974 32
imp 93 8975
imp 8976 32
imp 8977 32
all 8978
imp 8979 32
imp 8980 32
all 8981
imp 8982 32
+ 6817 1
= 8984 97
imp 8985 32
all 8986
imp 8987 32
imp 8988 160
= 162 137
imp 8990 32
all 8991
imp 8992 32
= 168 2561
= 120 4203
imp 8995 32
all 8996
imp 8997 32
imp 8998 222
all 8999
all 9000
s 3559
* 9002 5
s 9003
= 226 9004
imp 9005 32
all 9006
imp 9007 32
* 1 9004
+ 9009 97
= 17 9010
imp 9011 32
all 9012
imp 9013 32
imp 9014 32
imp 9008 9015
imp 9016 32
imp 9017 32
imp 9001 9018
imp 9019 32
imp 9020 32
imp 182 9021
imp 9022 32
imp 9023 32
all 9024
imp 9025 32
imp 9026 32
all 9027
imp 9028 32
imp 9029 337
imp 9030 32
imp 9031 32
imp 8994 9032
imp 9033 32
imp 9034 32
all 9035
imp 9036 32
imp 9037 32
all 9038
imp 9039 32
imp 9040 32
all 9041
imp 9042 32
imp 9043 32
all 9044
imp 9045 32
imp 8993 9046
imp 9047 32
imp 8989 9048
imp 9049 32
imp 9050 360
imp 9051 32
imp 9052 32
imp 2805 9053
imp 9054 32
imp 9055 32
all 9056
imp 9057 32
imp 9058 32
all 9059
imp 9060 32
imp 9061 390
imp 9062 32
imp 9063 32
imp 136 9064
imp 9065 32
imp 9066 32
all 9067
imp 9068 32
imp 9069 32
all 9070
imp 9071 32
imp 1057 9072
all 9073
imp 9074 32
imp 1053 9075
imp 9076 32
imp 9077 32
imp 93 9078
imp 9079 32
imp 9080 32
all 9081
imp 9082 32
imp 9083 32
all 9084
imp 9085 32
= 7413 114
imp 9087 32
all 9088
imp 9089 32
imp 9090 160
= 1129 514
imp 9092 32
all 9093
imp 9094 32
= 1134 428
imp 7458 1207
imp 9097 32
imp 9098 32
imp 9096 9099
imp 9100 32
imp 9101 32
all 9102
imp 9103 32
imp 9104 32
all 9105
imp 9106 32
imp 9107 32
all 9108
imp 9109 32
imp 9110 32
all 9111
imp 9112 32
imp 9095 9113
imp 9114 32
imp 9091 9115
imp 9116 32
imp 9117 360
imp 9118 32
imp 9119 32
imp 6916 9120
imp 9121 32
imp 9122 32
all 9123
imp 9124 32
imp 9125 32
all 9126
imp 9127 32
imp 9128 1241
imp 9129 32
imp 9130 32
imp 9086 9131
imp 9132 32
imp 9133 32
all 9134
imp 9135 32
imp 9136 32
all 9137
imp 9138 32
imp 8983 9139
all 9140
spec 7037 492 7150
spec 9141 6438 9142
spec 8969 114 9143
mp 8699 9144 6124
+ 74 63
+ 487 167
* 169 1064
+ 9147 9148
= 9146 9149
+ 263 167
+ 74 487
* 1064 671
+ 9152 9153
= 9151 9154
+ 63 5
+ 97 42
+ 9157 9153
= 9156 9158
+ 94 17
+ 9160 0
= 1129 9161
+ 1 487
+ 263 74
* 671 227
+ 9164 9165
= 9163 9166
= 1 492
refl 263
law 9169
subst 9168 263 8491 6124 9170
+ 8496 487
+ 1 74
+ 9173 9165
= 9172 9174
= 1 263
refl 74
law 9177
subst 9176 74 7804 6124 9178
+ 7808 1
+ 9180 9165
= 9172 9181
= 1 74
refl 487
law 9184
subst 9183 487 2766 6124 9185
+ 8496 1
+ 7808 7158
+ 9188 9165
= 9187 9189
= 1 487
refl 167
law 9192
subst 9191 167 8 6124 9193
+ 8496 18
= 9195 1
+ 9156 1129
+ 7804 2766
+ 9198 9153
+ 167 17
+ 9200 9156
= 9201 1
+ 9158 9161
+ 114 94
+ 9204 9165
+ 9157 0
+ 9205 9206
= 9207 1
+ 97 9153
+ 94 9209
+ 42 9210
+ 17 9211
= 1 9189
= 9189 1
+ 94 97
+ 42 9215
+ 17 9216
+ 9217 9153
+ 97 114
+ 94 9219
+ 42 9220
+ 9221 9165
= 9222 1
+ 9216 9153
+ 17 9224
+ 9220 9165
+ 42 9226
= 9227 43
= 9226 1
+ 9215 9153
+ 42 9230
+ 9219 9165
+ 94 9232
= 9233 2765
+ 9219 1
+ 97 1129
= 9235 9236
+ 114 5
+ 9238 1
+ 114 8
= 9239 9240
all 9241
spec 23 94 6124
spec 9242 97 9243
spec 9237 9153 9244
refl 9231
law 9246
subst 9234 9230 9210 9245 9247
+ 9220 1
+ 94 9235
= 9249 9250
+ 97 5
+ 9252 1
+ 97 8
= 9253 9254
all 9255
spec 23 42 6124
spec 9256 9215 9257
spec 9251 9153 9258
subst 9229 9231 9211 9248 9259
refl 9225
law 9261
subst 9228 9224 9211 9260 9262
+ 9221 1
+ 42 9249
= 9264 9265
+ 3147 1
+ 94 8
= 9267 9268
all 9269
spec 23 17 6124
spec 9270 9216 9271
spec 9266 9153 9272
subst 9223 9225 9212 9263 9273
+ 1 9165
= 9189 9275
= 9188 1
+ 17 42
+ 9215 9278
+ 42 94
+ 9219 9280
= 9281 1
+ 42 97
+ 17 9283
+ 94 9284
+ 94 114
+ 42 9286
+ 97 9287
= 9288 1
+ 94 9283
+ 17 9290
+ 97 9286
+ 42 9292
= 9293 43
+ 97 2765
+ 94 162
= 9295 9296
+ 5 1129
= 9240 9298
all 9299
spec 29 94 6124
spec 9300 42 9301
spec 9297 97 9302
refl 9291
law 9304
subst 9294 9290 9216 9303 9305
+ 97 43
+ 42 162
= 9307 9308
spec 9300 17 9301
spec 9309 9283 9310
subst 9289 9291 9217 9306 9311
+ 97 9278
+ 94 9313
+ 114 9280
+ 97 9315
= 9316 162
= 9315 1
+ 17 9157
+ 42 9204
= 9320 43
+ 1 114
= 1129 9322
spec 15 97 6124
spec 9323 42 9324
refl 9319
law 9326
subst 9321 9157 9283 9325 9327
+ 114 43
+ 42 1129
= 9329 9330
+ 63 8
+ 5 1286
= 9332 9333
all 9334
spec 29 97 6124
spec 9335 17 9336
spec 9331 42 9337
subst 9318 9319 9284 9328 9338
refl 9314
law 9340
subst 9317 9313 9284 9339 9341
spec 9237 9278 9244
subst 9282 9314 9285 9342 9343
subst 9282 9285 9217 9312 9344
+ 9215 2766
+ 9219 7158
= 9347 9235
+ 1 94
= 2765 9349
spec 15 42 6124
spec 9350 17 9351
refl 9346
law 9353
subst 9348 2766 9278 9352 9354
+ 1 7158
= 9188 9356
spec 9323 94 9324
refl 9198
law 9359
subst 9357 7804 9215 9358 9360
subst 9277 9346 9279 9355 9361
subst 9277 9279 9217 9345 9362
refl 9199
law 9364
subst 9276 9198 9217 9363 9365
subst 9214 9218 9212 9274 9366
subst 9213 9199 9212 9367 9365
+ 42 9209
+ 17 94
+ 9369 9370
+ 114 9165
+ 94 9372
+ 9373 9283
= 9374 1
+ 17 9210
+ 42 9376
+ 94 43
+ 42 2765
= 9378 9379
+ 5 162
= 9254 9381
all 9382
spec 29 42 6124
spec 9383 17 9384
spec 9380 9210 9385
+ 9209 9370
+ 42 9387
+ 9372 9283
+ 94 9389
= 9390 2765
= 9389 1
+ 94 9153
+ 17 9393
+ 97 9394
+ 97 9165
+ 42 9396
+ 114 9397
= 9398 1
+ 97 9393
+ 17 9400
+ 114 9396
+ 42 9402
= 9403 43
+ 114 162
= 9405 9236
spec 9335 94 9336
spec 9406 9153 9407
refl 9401
law 9409
subst 9404 9400 9210 9408 9410
spec 9331 9393 9337
subst 9399 9401 9376 9411 9412
+ 9153 9370
+ 97 9414
+ 9165 9283
+ 114 9416
= 9417 1129
= 9416 1
+ 9153 94
+ 17 9420
+ 9165 97
+ 42 9422
= 9423 43
+ 9165 1
= 9425 9275
spec 15 9153 6124
spec 9426 94 9427
refl 9421
law 9429
subst 9424 9420 9393 9428 9430
+ 9165 43
+ 42 9425
= 9432 9433
* 227 530
+ 9435 8
+ 9435 1
+ 5 9437
= 9436 9438
all 9439
spec 29 9153 6124
spec 9440 17 9441
spec 9434 94 9442
subst 9419 9421 9394 9431 9443
refl 9415
law 9445
subst 9418 9414 9394 9444 9446
+ 9372 1
+ 114 9425
= 9448 9449
+ 9156 1
= 9451 9332
all 9452
spec 23 97 6124
spec 9453 9153 9454
spec 9450 9370 9455
subst 9392 9415 9395 9447 9456
subst 9392 9395 9376 9413 9457
refl 9388
law 9459
subst 9391 9387 9376 9458 9460
+ 9373 1
+ 94 9448
= 9462 9463
spec 9256 9209 9257
spec 9464 9370 9465
subst 9375 9388 9377 9461 9466
subst 9375 9377 9212 9386 9467
+ 9369 9161
+ 9373 9206
= 9470 9462
= 9206 1
+ 9370 0
add0 9370
law 9474
= 9206 6205
+ 1 97
= 162 9477
spec 15 94 6124
spec 9478 17 9479
refl 9161
law 9481
subst 9476 9160 9370 9480 9482
subst 9472 9473 9370 9475 9483
refl 9469
law 9485
subst 9471 9161 9370 9484 9486
+ 1 9206
= 9207 9488
= 9205 1
+ 9283 9153
+ 9286 1
+ 94 1129
= 9492 9493
spec 9256 97 9257
spec 9494 9153 9495
= 9205 9275
refl 9158
law 9498
subst 9497 9157 9283 9325 9499
subst 9490 9491 9369 9496 9500
refl 9203
law 9502
subst 9489 9158 9369 9501 9503
subst 9208 9469 9371 9487 9504
subst 9208 9371 9212 9468 9505
subst 9208 9212 9199 9368 9506
+ 1 9156
= 9508 9207
= 1 9200
refl 9156
law 9511
subst 9510 9156 9158 6124 9512
+ 9205 1
= 9514 9207
= 1 9156
refl 1129
law 9517
subst 9516 1129 9161 6124 9518
subst 9515 9161 1129 9519 9503
subst 9509 9158 9156 9513 9520
subst 9202 9203 9199 9507 9521
+ 114 63
+ 5 9523
+ 1 9524
= 1 9201
+ 5 63
+ 9527 9322
+ 17 167
+ 9529 9527
= 9530 1
+ 1 9523
+ 5 9532
+ 42 8
+ 5 43
= 9534 9535
all 9536
spec 29 5 6124
spec 9537 1 9538
spec 27 9523 9539
+ 63 9322
+ 5 9541
+ 167 9527
+ 17 9543
= 9544 25
= 9543 1
+ 1 8491
+ 5 8496
= 9548 8
+ 167 1
+ 1 167
= 9550 9551
spec 15 63 6124
spec 9552 114 9553
refl 9547
law 9555
subst 9549 8491 9523 9554 9556
+ 167 8
+ 5 9550
= 9558 9559
+ 487 8
+ 487 1
+ 5 9562
= 9561 9563
all 9564
spec 29 63 6124
spec 9565 1 9566
spec 9560 114 9567
subst 9546 9547 9532 9557 9568
refl 9542
law 9570
subst 9545 9541 9532 9569 9571
+ 9529 1
+ 17 9550
= 9573 9574
+ 42 5
+ 9576 1
= 9577 9534
all 9578
spec 23 5 6124
spec 9579 63 9580
spec 9575 9322 9581
subst 9531 9542 9533 9572 9582
subst 9531 9533 9525 9540 9583
+ 9527 1129
+ 9529 9156
= 9586 9573
+ 1 63
= 1286 9588
spec 15 114 6124
spec 9589 1 9590
refl 9585
law 9592
subst 9587 1129 9322 9591 9593
= 9201 9508
spec 9552 5 9553
refl 9197
law 9597
subst 9595 9156 9527 9596 9598
subst 9202 9585 9528 9594 9599
subst 9202 9528 9525 9584 9600
subst 9526 9197 9525 9601 9598
+ 9523 13
+ 63 167
+ 5 17
+ 9604 9605
= 9606 1
+ 1 9527
+ 114 9608
+ 5 9529
+ 63 9610
= 9611 1
+ 114 9527
+ 1 9613
+ 63 9529
+ 5 9615
= 9616 8
+ 63 25
+ 17 1286
= 9618 9619
all 9560
spec 29 114 6124
spec 9621 5 9622
spec 9620 63 9623
refl 9614
law 9625
subst 9617 9613 9524 9624 9626
spec 9621 1 9622
spec 9334 9527 9628
subst 9612 9614 9525 9627 9629
+ 63 13
+ 114 9631
+ 167 9605
+ 63 9633
= 9634 1286
= 9633 1
+ 5 9200
= 9637 8
refl 9508
law 9639
subst 9638 9156 9527 9596 9640
spec 9560 5 9567
subst 9636 9508 9608 9641 9642
refl 9632
law 9644
subst 9635 9631 9608 9643 9645
+ 9604 1
+ 63 9550
= 9647 9648
+ 167 5
+ 9650 1
= 9651 9558
all 9652
spec 23 114 6124
spec 9653 63 9654
spec 9649 13 9655
subst 9607 9632 9609 9646 9656
subst 9607 9609 9525 9630 9657
+ 9523 8
+ 9604 18
= 9660 9647
+ 1 17
= 25 9662
spec 15 5 6124
spec 9663 1 9664
refl 9659
law 9666
subst 9661 8 13 9665 9667
+ 1 18
= 9195 9669
+ 8491 8
refl 9671
law 9672
subst 9670 8491 9523 9554 9673
subst 9196 9659 9603 9668 9674
subst 9196 9603 9525 9658 9675
subst 9196 9525 9197 9602 9676
subst 9196 9197 9199 9522 9677
subst 9190 8 167 9194 9678
subst 9182 2766 487 9186 9679
subst 9175 7804 74 9179 9680
subst 9167 8491 263 9171 9681
intro 9682
= 69 6698
imp 9684 32
all 9685
imp 9686 32
+ 7812 1
= 9688 1064
imp 9689 32
all 9690
imp 9691 32
= 9688 530
imp 9693 32
all 9694
imp 9695 32
= 6698 540
imp 9697 32
all 9698
imp 9699 32
imp 9700 32
* 6529 2450
s 9702
= 120 9703
imp 9704 32
all 9705
imp 9706 32
* 1 9703
+ 9708 17
= 2561 9709
imp 9710 32
all 9711
imp 9712 32
imp 9713 32
imp 9707 9714
imp 9715 32
* 6529 137
s 9717
= 7 9718
imp 9719 32
all 9720
imp 9721 32
* 1 9718
+ 9723 5
= 144 9724
imp 9725 32
all 9726
imp 9727 32
imp 9728 32
imp 9722 9729
imp 9730 32
imp 9731 1488
imp 9716 9732
all 9733
all 9734
imp 9701 9735
* 6529 428
s 9737
= 120 9738
imp 9739 32
all 9740
imp 9741 32
* 1 9738
+ 9743 17
= 435 9744
imp 9745 32
all 9746
imp 9747 32
imp 9748 32
imp 9742 9749
imp 9750 32
imp 8623 1405
imp 9752 32
imp 9753 32
imp 9751 9754
imp 9755 32
imp 9756 32
all 9757
imp 9758 32
imp 9759 32
all 9760
imp 9761 32
= 120 9718
imp 9763 32
all 9764
imp 9765 32
+ 9723 17
= 144 9767
imp 9768 32
all 9769
imp 9770 32
imp 9771 32
imp 9766 9772
imp 9773 32
= 114 328
imp 9775 32
imp 8623 9776
imp 9777 32
imp 9778 32
imp 9774 9779
imp 9780 32
imp 9781 32
all 9782
imp 9783 32
imp 9784 32
all 9785
imp 9786 32
= 167 328
imp 9788 32
imp 8623 9789
imp 9790 32
imp 9791 32
imp 9716 9792
imp 9793 32
imp 9794 32
all 9795
imp 9796 32
imp 9797 32
all 9798
imp 9799 32
imp 4558 5077
imp 6489 9801
all 9802
all 9803
imp 6489 5051
all 9805
all 9806
+ 8081 1
= 9808 183
imp 9809 32
all 9810
imp 9811 32
* 119 435
s 9813
= 7 9814
imp 9815 32
all 9816
imp 9817 32
* 1 9814
+ 9819 5
= 137 9820
imp 9821 32
all 9822
imp 9823 32
imp 9824 32
imp 9818 9825
imp 9826 32
imp 9827 5248
imp 677 9828
all 9829
all 9830
imp 4774 5275
imp 677 9832
all 9833
all 9834
* 6710 2561
s 9836
= 120 9837
imp 9838 32
all 9839
imp 9840 32
* 1 9837
+ 9842 17
= 2796 9843
imp 9844 32
all 9845
imp 9846 32
imp 9847 32
imp 9841 9848
imp 9849 32
= 487 328
imp 9851 32
imp 8946 9852
imp 9853 32
imp 9854 32
imp 9850 9855
imp 9856 32
imp 9857 32
all 9858
imp 9859 32
imp 9860 32
all 9861
imp 9862 32
* 6710 144
s 9864
= 120 9865
imp 9866 32
all 9867
imp 9868 32
* 1 9865
+ 9870 17
= 2450 9871
imp 9872 32
all 9873
imp 9874 32
imp 9875 32
imp 9869 9876
imp 9877 32
= 63 328
imp 9879 32
imp 8946 9880
imp 9881 32
imp 9882 32
imp 9878 9883
imp 9884 32
imp 9885 32
all 9886
imp 9887 32
imp 9888 32
all 9889
imp 9890 32
* 6710 435
s 9892
= 120 9893
imp 9894 32
all 9895
imp 9896 32
* 1 9893
+ 9898 17
= 137 9899
imp 9900 32
all 9901
imp 9902 32
imp 9903 32
imp 9897 9904
imp 9905 32
imp 8946 1377
imp 9907 32
imp 9908 32
imp 9906 9909
imp 9910 32
imp 9911 32
all 9912
imp 9913 32
imp 9914 32
all 9915
imp 9916 32
= 7239 540
imp 9918 32
all 9919
imp 9920 32
imp 9921 32
= 7 9865
imp 9923 32
all 9924
imp 9925 32
+ 9870 5
= 2450 9927
imp 9928 32
all 9929
imp 9930 32
imp 9931 32
imp 9926 9932
imp 9933 32
imp 9934 1488
imp 9850 9935
all 9936
all 9937
imp 9922 9938
= 1286 9206
imp 9939 9940
imp 8957 9941
imp 9917 9942
imp 9891 9943
imp 9863 9944
imp 9835 9945
imp 9831 9946
imp 9812 9947
+ 6529 1
= 9949 514
imp 9950 32
all 9951
imp 9952 32
* 119 137
s 9954
= 7 9955
imp 9956 32
all 9957
imp 9958 32
* 1 9955
+ 9960 5
= 144 9961
imp 9962 32
all 9963
imp 9964 32
imp 9965 32
imp 9959 9966
imp 9967 32
imp 9968 5469
imp 1984 9969
all 9970
all 9971
imp 5027 5496
imp 1984 9973
all 9974
all 9975
* 7250 2796
s 9977
= 120 9978
imp 9979 32
all 9980
imp 9981 32
* 1 9978
+ 9983 17
= 3179 9984
imp 9985 32
all 9986
imp 9987 32
imp 9988 32
imp 9982 9989
imp 9990 32
= 7413 6520
imp 9992 32
all 9993
imp 9994 32
imp 9995 160
+ 6520 1
= 9997 514
imp 9998 32
all 9999
imp 10000 32
+ 7543 42
= 10002 428
+ 68 144
= 120 10004
imp 10005 32
all 10006
imp 10007 32
imp 10008 222
all 10009
all 10010
s 8564
* 10012 5
s 10013
= 96 10014
imp 10015 32
all 10016
imp 10017 32
* 1 10014
+ 10019 94
= 17 10020
imp 10021 32
all 10022
imp 10023 32
imp 10024 32
imp 10018 10025
imp 10026 32
imp 10027 32
imp 10011 10028
imp 10029 32
imp 10030 32
imp 182 10031
imp 10032 32
imp 10033 32
all 10034
imp 10035 32
imp 10036 32
all 10037
imp 10038 32
imp 10039 334
imp 10040 32
imp 10041 32
imp 7458 10042
imp 10043 32
imp 10044 32
imp 10003 10045
imp 10046 32
imp 10047 32
all 10048
imp 10049 32
imp 10050 32
all 10051
imp 10052 32
imp 10053 32
all 10054
imp 10055 32
imp 10056 32
all 10057
imp 10058 32
imp 10001 10059
imp 10060 32
imp 9996 10061
imp 10062 32
= 74 328
imp 10064 32
imp 10063 10065
imp 10066 32
imp 10067 32
imp 9991 10068
imp 10069 32
imp 10070 32
all 10071
imp 10072 32
imp 10073 32
all 10074
imp 10075 32
* 7250 2450
s 10077
= 120 10078
imp 10079 32
all 10080
imp 10081 32
* 1 10078
+ 10083 17
= 2561 10084
imp 10085 32
all 10086
imp 10087 32
imp 10088 32
imp 10082 10089
imp 10090 32
imp 10063 9789
imp 10092 32
imp 10093 32
imp 10091 10094
imp 10095 32
imp 10096 32
all 10097
imp 10098 32
imp 10099 32
all 10100
imp 10101 32
* 7250 137
s 10103
= 120 10104
imp 10105 32
all 10106
imp 10107 32
* 1 10104
+ 10109 17
= 144 10110
imp 10111 32
all 10112
imp 10113 32
imp 10114 32
imp 10108 10115
imp 10116 32
imp 10063 1433
imp 10118 32
imp 10119 32
imp 10117 10120
imp 10121 32
imp 10122 32
all 10123
imp 10124 32
imp 10125 32
all 10126
imp 10127 32
* 7250 428
s 10129
= 120 10130
imp 10131 32
all 10132
imp 10133 32
* 1 10130
+ 10135 17
= 435 10136
imp 10137 32
all 10138
imp 10139 32
imp 10140 32
imp 10134 10141
imp 10142 32
imp 10063 360
imp 10144 32
imp 10145 32
imp 10143 10146
imp 10147 32
imp 10148 32
all 10149
imp 10150 32
imp 10151 32
all 10152
imp 10153 32
= 6528 540
imp 10155 32
all 10156
imp 10157 32
imp 10158 32
= 7 10078
imp 10160 32
all 10161
imp 10162 32
+ 10083 5
= 2561 10164
imp 10165 32
all 10166
imp 10167 32
imp 10168 32
imp 10163 10169
imp 10170 32
imp 10171 1488
imp 9991 10172
all 10173
all 10174
imp 10159 10175
+ 9238 0
= 9550 10177
imp 10176 10178
imp 10154 10179
imp 10128 10180
imp 10102 10181
imp 10076 10182
imp 9976 10183
imp 9972 10184
imp 9953 10185
all 10186
+ 6710 1
= 10188 673
imp 10189 32
all 10190
imp 10191 32
* 119 144
s 10193
= 7 10194
imp 10195 32
all 10196
imp 10197 32
* 1 10194
+ 10199 5
= 2450 10200
imp 10201 32
all 10202
imp 10203 32
imp 10204 32
imp 10198 10205
imp 10206 32
imp 5671 5267
imp 10208 32
imp 10209 32
all 10210
imp 10211 32
imp 10212 32
all 10213
imp 10214 32
imp 10207 10215
imp 1577 10216
all 10217
all 10218
imp 5240 5715
imp 10220 32
imp 10221 32
all 10222
imp 10223 32
imp 10224 32
all 10225
imp 10226 32
imp 9827 10227
imp 1577 10228
all 10229
all 10230
* 7551 3179
s 10232
= 120 10233
imp 10234 32
all 10235
imp 10236 32
* 1 10233
+ 10238 17
= 3559 10239
imp 10240 32
all 10241
imp 10242 32
imp 10243 32
imp 10237 10244
imp 10245 32
= 7640 6701
imp 10247 32
all 10248
imp 10249 32
imp 10250 160
+ 6701 1
= 10252 673
imp 10253 32
all 10254
imp 10255 32
+ 7892 42
= 10257 435
+ 68 2450
= 120 10259
imp 10260 32
all 10261
imp 10262 32
imp 10263 222
all 10264
all 10265
s 8887
* 10267 5
s 10268
= 96 10269
imp 10270 32
all 10271
imp 10272 32
* 1 10269
+ 10274 94
= 17 10275
imp 10276 32
all 10277
imp 10278 32
imp 10279 32
imp 10273 10280
imp 10281 32
imp 10282 32
imp 10266 10283
imp 10284 32
imp 10285 32
imp 182 10286
imp 10287 32
imp 10288 32
all 10289
imp 10290 32
imp 10291 32
all 10292
imp 10293 32
imp 10294 334
imp 10295 32
imp 10296 32
imp 7685 10297
imp 10298 32
imp 10299 32
imp 10258 10300
imp 10301 32
imp 10302 32
all 10303
imp 10304 32
imp 10305 32
all 10306
imp 10307 32
imp 10308 32
all 10309
imp 10310 32
imp 10311 32
all 10312
imp 10313 32
imp 10256 10314
imp 10315 32
imp 10251 10316
imp 10317 32
= 263 328
imp 10319 32
imp 10318 10320
imp 10321 32
imp 10322 32
imp 10246 10323
imp 10324 32
imp 10325 32
all 10326
imp 10327 32
imp 10328 32
all 10329
imp 10330 32
* 7551 2561
s 10332
= 120 10333
imp 10334 32
all 10335
imp 10336 32
* 1 10333
+ 10338 17
= 2796 10339
imp 10340 32
all 10341
imp 10342 32
imp 10343 32
imp 10337 10344
imp 10345 32
imp 10318 1405
imp 10347 32
imp 10348 32
imp 10346 10349
imp 10350 32
imp 10351 32
all 10352
imp 10353 32
imp 10354 32
all 10355
imp 10356 32
* 7551 144
s 10358
= 120 10359
imp 10360 32
all 10361
imp 10362 32
* 1 10359
+ 10364 17
= 2450 10365
imp 10366 32
all 10367
imp 10368 32
imp 10369 32
imp 10363 10370
imp 10371 32
imp 10318 1433
imp 10373 32
imp 10374 32
imp 10372 10375
imp 10376 32
imp 10377 32
all 10378
imp 10379 32
imp 10380 32
all 10381
imp 10382 32
* 7551 435
s 10384
= 120 10385
imp 10386 32
all 10387
imp 10388 32
* 1 10385
+ 10390 17
= 137 10391
imp 10392 32
all 10393
imp 10394 32
imp 10395 32
imp 10389 10396
imp 10397 32
imp 10318 360
imp 10399 32
imp 10400 32
imp 10398 10401
imp 10402 32
imp 10403 32
all 10404
imp 10405 32
imp 10406 32
all 10407
imp 10408 32
= 6709 540
imp 10410 32
all 10411
imp 10412 32
imp 10413 32
= 7 10333
imp 10415 32
all 10416
imp 10417 32
+ 10338 5
= 2796 10419
imp 10420 32
all 10421
imp 10422 32
imp 10423 32
imp 10418 10424
imp 10425 32
imp 10426 1488
imp 10246 10427
all 10428
all 10429
imp 10414 10430
= 9562 1494
imp 10431 10432
imp 10409 10433
imp 10383 10434
imp 10357 10435
imp 10331 10436
imp 10231 10437
imp 10219 10438
imp 10192 10439
all 10440
all 10441
+ 7250 1
= 10443 644
imp 10444 32
all 10445
imp 10446 32
* 119 2450
s 10448
= 7 10449
imp 10450 32
all 10451
imp 10452 32
* 1 10449
+ 10454 5
= 2561 10455
imp 10456 32
all 10457
imp 10458 32
imp 10459 32
imp 10453 10460
imp 10461 32
imp 5887 5488
imp 10463 32
imp 10464 32
all 10465
imp 10466 32
imp 10467 32
all 10468
imp 10469 32
imp 10462 10470
imp 2959 10471
all 10472
all 10473
imp 5461 5914
imp 10475 32
imp 10476 32
all 10477
imp 10478 32
imp 10479 32
all 10480
imp 10481 32
imp 9968 10482
imp 2959 10483
all 10484
all 10485
* 7900 3559
s 10487
= 120 10488
imp 10489 32
all 10490
imp 10491 32
* 1 10488
+ 10493 17
= 3927 10494
imp 10495 32
all 10496
imp 10497 32
imp 10498 32
imp 10492 10499
imp 10500 32
= 8101 7242
imp 10502 32
all 10503
imp 10504 32
imp 10505 160
+ 7242 1
= 10507 644
imp 10508 32
all 10509
imp 10510 32
+ 8231 42
= 10512 137
+ 68 2561
= 120 10514
imp 10515 32
all 10516
imp 10517 32
imp 10518 222
all 10519
all 10520
s 10004
* 10522 5
s 10523
= 96 10524
imp 10525 32
all 10526
imp 10527 32
* 1 10524
+ 10529 94
= 17 10530
imp 10531 32
all 10532
imp 10533 32
imp 10534 32
imp 10528 10535
imp 10536 32
imp 10537 32
imp 10521 10538
imp 10539 32
imp 10540 32
imp 182 10541
imp 10542 32
imp 10543 32
all 10544
imp 10545 32
imp 10546 32
all 10547
imp 10548 32
imp 10549 334
imp 10550 32
imp 10551 32
imp 8146 10552
imp 10553 32
imp 10554 32
imp 10513 10555
imp 10556 32
imp 10557 32
all 10558
imp 10559 32
imp 10560 32
all 10561
imp 10562 32
imp 10563 32
all 10564
imp 10565 32
imp 10566 32
all 10567
imp 10568 32
imp 10511 10569
imp 10570 32
imp 10506 10571
imp 10572 32
imp 10573 1377
imp 10574 32
imp 10575 32
imp 10501 10576
imp 10577 32
imp 10578 32
all 10579
imp 10580 32
imp 10581 32
all 10582
imp 10583 32
* 7900 2796
s 10585
= 120 10586
imp 10587 32
all 10588
imp 10589 32
* 1 10586
+ 10591 17
= 3179 10592
imp 10593 32
all 10594
imp 10595 32
imp 10596 32
imp 10590 10597
imp 10598 32
imp 10573 1405
imp 10600 32
imp 10601 32
imp 10599 10602
imp 10603 32
imp 10604 32
all 10605
imp 10606 32
imp 10607 32
all 10608
imp 10609 32
* 7900 2450
s 10611
= 120 10612
imp 10613 32
all 10614
imp 10615 32
* 1 10612
+ 10617 17
= 2561 10618
imp 10619 32
all 10620
imp 10621 32
imp 10622 32
imp 10616 10623
imp 10624 32
imp 10573 1433
imp 10626 32
imp 10627 32
imp 10625 10628
imp 10629 32
imp 10630 32
all 10631
imp 10632 32
imp 10633 32
all 10634
imp 10635 32
* 7900 137
s 10637
= 120 10638
imp 10639 32
all 10640
imp 10641 32
* 1 10638
+ 10643 17
= 144 10644
imp 10645 32
all 10646
imp 10647 32
imp 10648 32
imp 10642 10649
imp 10650 32
imp 10573 360
imp 10652 32
imp 10653 32
imp 10651 10654
imp 10655 32
imp 10656 32
all 10657
imp 10658 32
imp 10659 32
all 10660
imp 10661 32
= 6520 540
imp 10663 32
all 10664
imp 10665 32
imp 10666 32
= 7 10586
imp 10668 32
all 10669
imp 10670 32
+ 10591 5
= 3179 10672
imp 10673 32
all 10674
imp 10675 32
imp 10676 32
imp 10671 10677
imp 10678 32
imp 10679 1488
imp 10501 10680
all 10681
all 10682
imp 10667 10683
imp 10684 1495
imp 10662 10685
imp 10636 10686
imp 10610 10687
imp 10584 10688
imp 10486 10689
imp 10474 10690
imp 10447 10691
all 10692
all 10693
all 10694
= 226 428
imp 10696 32
all 10697
imp 10698 32
* 119 2561
s 10700
= 7 10701
imp 10702 32
all 10703
imp 10704 32
* 1 10701
+ 10706 5
= 2796 10707
imp 10708 32
all 10709
imp 10710 32
imp 10711 32
imp 10705 10712
imp 10713 32
* 95 4484
s 10715
= 120 10716
imp 10717 32
all 10718
imp 10719 32
* 1 10716
+ 10721 17
= 4700 10722
imp 10723 32
all 10724
imp 10725 32
imp 10726 32
imp 10720 10727
imp 10728 32
imp 10729 5715
imp 10730 32
imp 10731 32
all 10732
imp 10733 32
imp 10734 32
all 10735
imp 10736 32
imp 10714 10737
imp 3339 10738
all 10739
all 10740
= 7 10716
imp 10742 32
all 10743
imp 10744 32
+ 10721 5
= 4700 10746
imp 10747 32
all 10748
imp 10749 32
imp 10750 32
imp 10745 10751
imp 10752 32
imp 10753 553
imp 10754 32
imp 10755 32
imp 5671 10756
imp 10757 32
imp 10758 32
all 10759
imp 10760 32
imp 10761 32
all 10762
imp 10763 32
imp 10207 10764
imp 3339 10765
all 10766
all 10767
* 1122 3927
s 10769
= 120 10770
imp 10771 32
all 10772
imp 10773 32
* 1 10770
+ 10775 17
= 4203 10776
imp 10777 32
all 10778
imp 10779 32
imp 10780 32
imp 10774 10781
imp 10782 32
= 8328 63
imp 10784 32
all 10785
imp 10786 32
imp 10787 160
= 1286 428
imp 10789 32
all 10790
imp 10791 32
= 1291 144
imp 8373 1354
imp 10794 32
imp 10795 32
imp 10793 10796
imp 10797 32
imp 10798 32
all 10799
imp 10800 32
imp 10801 32
all 10802
imp 10803 32
imp 10804 32
all 10805
imp 10806 32
imp 10807 32
all 10808
imp 10809 32
imp 10792 10810
imp 10811 32
imp 10788 10812
imp 10813 32
imp 10814 1377
imp 10815 32
imp 10816 32
imp 10783 10817
imp 10818 32
imp 10819 32
all 10820
imp 10821 32
imp 10822 32
all 10823
imp 10824 32
* 1122 3179
s 10826
= 120 10827
imp 10828 32
all 10829
imp 10830 32
* 1 10827
+ 10832 17
= 3559 10833
imp 10834 32
all 10835
imp 10836 32
imp 10837 32
imp 10831 10838
imp 10839 32
imp 10814 1405
imp 10841 32
imp 10842 32
imp 10840 10843
imp 10844 32
imp 10845 32
all 10846
imp 10847 32
imp 10848 32
all 10849
imp 10850 32
* 1122 2561
s 10852
= 120 10853
imp 10854 32
all 10855
imp 10856 32
* 1 10853
+ 10858 17
= 2796 10859
imp 10860 32
all 10861
imp 10862 32
imp 10863 32
imp 10857 10864
imp 10865 32
imp 10814 1433
imp 10867 32
imp 10868 32
imp 10866 10869
imp 10870 32
imp 10871 32
all 10872
imp 10873 32
imp 10874 32
all 10875
imp 10876 32
* 1122 144
s 10878
= 120 10879
imp 10880 32
all 10881
imp 10882 32
* 1 10879
+ 10884 17
= 2450 10885
imp 10886 32
all 10887
imp 10888 32
imp 10889 32
imp 10883 10890
imp 10891 32
imp 10814 360
imp 10893 32
imp 10894 32
imp 10892 10895
imp 10896 32
imp 10897 32
all 10898
imp 10899 32
imp 10900 32
all 10901
imp 10902 32
= 7 10827
imp 10904 32
all 10905
imp 10906 32
+ 10832 5
= 3559 10908
imp 10909 32
all 10910
imp 10911 32
imp 10912 32
imp 10907 10913
imp 10914 32
imp 10915 1488
imp 10783 10916
all 10917
all 10918
imp 1475 10919
imp 10920 1495
imp 10903 10921
imp 10877 10922
imp 10851 10923
imp 10825 10924
imp 10768 10925
imp 10741 10926
imp 10699 10927
all 10928
all 10929
all 10930
all 10931
= 226 435
imp 10933 32
all 10934
imp 10935 32
* 119 2796
s 10937
= 7 10938
imp 10939 32
all 10940
imp 10941 32
* 1 10938
+ 10943 5
= 3179 10944
imp 10945 32
all 10946
imp 10947 32
imp 10948 32
imp 10942 10949
imp 10950 32
* 95 4700
s 10952
= 120 10953
imp 10954 32
all 10955
imp 10956 32
* 1 10953
+ 10958 17
= 4953 10959
imp 10960 32
all 10961
imp 10962 32
imp 10963 32
imp 10957 10964
imp 10965 32
imp 10966 5914
imp 10967 32
imp 10968 32
all 10969
imp 10970 32
imp 10971 32
all 10972
imp 10973 32
imp 10951 10974
imp 3706 10975
all 10976
all 10977
= 7 10953
imp 10979 32
all 10980
imp 10981 32
+ 10958 5
= 4953 10983
imp 10984 32
all 10985
imp 10986 32
imp 10987 32
imp 10982 10988
imp 10989 32
imp 10990 553
imp 10991 32
imp 10992 32
imp 5887 10993
imp 10994 32
imp 10995 32
all 10996
imp 10997 32
imp 10998 32
all 10999
imp 11000 32
imp 10462 11001
imp 3706 11002
all 11003
all 11004
* 1122 4203
s 11006
= 120 11007
imp 11008 32
all 11009
imp 11010 32
* 1 11007
+ 11012 17
= 4484 11013
imp 11014 32
all 11015
imp 11016 32
imp 11017 32
imp 11011 11018
imp 11019 32
imp 11020 1380
imp 11021 32
imp 11022 32
all 11023
imp 11024 32
imp 11025 32
all 11026
imp 11027 32
* 1122 3559
s 11029
= 120 11030
imp 11031 32
all 11032
imp 11033 32
* 1 11030
+ 11035 17
= 3927 11036
imp 11037 32
all 11038
imp 11039 32
imp 11040 32
imp 11034 11041
imp 11042 32
imp 11043 1408
imp 11044 32
imp 11045 32
all 11046
imp 11047 32
imp 11048 32
all 11049
imp 11050 32
* 1122 2796
s 11052
= 120 11053
imp 11054 32
all 11055
imp 11056 32
* 1 11053
+ 11058 17
= 3179 11059
imp 11060 32
all 11061
imp 11062 32
imp 11063 32
imp 11057 11064
imp 11065 32
imp 11066 1436
imp 11067 32
imp 11068 32
all 11069
imp 11070 32
imp 11071 32
all 11072
imp 11073 32
* 1122 2450
s 11075
= 120 11076
imp 11077 32
all 11078
imp 11079 32
* 1 11076
+ 11081 17
= 2561 11082
imp 11083 32
all 11084
imp 11085 32
imp 11086 32
imp 11080 11087
imp 11088 32
imp 11089 1462
imp 11090 32
imp 11091 32
all 11092
imp 11093 32
imp 11094 32
all 11095
imp 11096 32
= 7 11030
imp 11098 32
all 11099
imp 11100 32
+ 11035 5
= 3927 11102
imp 11103 32
all 11104
imp 11105 32
imp 11106 32
imp 11101 11107
imp 11108 32
imp 11109 1488
imp 11020 11110
all 11111
all 11112
imp 1475 11113
imp 11114 1495
imp 11097 11115
imp 11074 11116
imp 11051 11117
imp 11028 11118
imp 11005 11119
imp 10978 11120
imp 10936 11121
all 11122
all 11123
all 11124
all 11125
all 11126
* 119 3179
s 11128
= 7 11129
imp 11130 32
all 11131
imp 11132 32
* 1 11129
+ 11134 5
= 3559 11135
imp 11136 32
all 11137
imp 11138 32
imp 11139 32
imp 11133 11140
imp 11141 32
* 95 4953
s 11143
= 120 11144
imp 11145 32
all 11146
imp 11147 32
* 1 11144
+ 11149 17
= 5159 11150
imp 11151 32
all 11152
imp 11153 32
imp 11154 32
imp 11148 11155
imp 11156 32
imp 11157 10756
imp 11158 32
imp 11159 32
all 11160
imp 11161 32
imp 11162 32
all 11163
imp 11164 32
imp 11142 11165
imp 491 11166
all 11167
all 11168
= 7 11144
imp 11170 32
all 11171
imp 11172 32
+ 11149 5
= 5159 11174
imp 11175 32
all 11176
imp 11177 32
imp 11178 32
imp 11173 11179
imp 11180 32
imp 11181 553
imp 11182 32
imp 11183 32
imp 10729 11184
imp 11185 32
imp 11186 32
all 11187
imp 11188 32
imp 11189 32
all 11190
imp 11191 32
imp 10714 11192
imp 491 11193
all 11194
all 11195
* 1122 4484
s 11197
= 120 11198
imp 11199 32
all 11200
imp 11201 32
* 1 11198
+ 11203 17
= 4700 11204
imp 11205 32
all 11206
imp 11207 32
imp 11208 32
imp 11202 11209
imp 11210 32
imp 11211 1380
imp 11212 32
imp 11213 32
all 11214
imp 11215 32
imp 11216 32
all 11217
imp 11218 32
imp 10783 1408
imp 11220 32
imp 11221 32
all 11222
imp 11223 32
imp 11224 32
all 11225
imp 11226 32
imp 10840 1436
imp 11228 32
imp 11229 32
all 11230
imp 11231 32
imp 11232 32
all 11233
imp 11234 32
imp 10866 1462
imp 11236 32
imp 11237 32
all 11238
imp 11239 32
imp 11240 32
all 11241
imp 11242 32
= 7 10770
imp 11244 32
all 11245
imp 11246 32
+ 10775 5
= 4203 11248
imp 11249 32
all 11250
imp 11251 32
imp 11252 32
imp 11247 11253
imp 11254 32
imp 11255 1488
imp 11211 11256
all 11257
all 11258
imp 1475 11259
imp 11260 1495
imp 11243 11261
imp 11235 11262
imp 11227 11263
imp 11219 11264
imp 11196 11265
imp 11169 11266
imp 1263 11267
all 11268
all 11269
all 11270
all 11271
all 11272
all 11273
* 119 3559
s 11275
= 7 11276
imp 11277 32
all 11278
imp 11279 32
* 1 11276
+ 11281 5
= 3927 11282
imp 11283 32
all 11284
imp 11285 32
imp 11286 32
imp 11280 11287
imp 11288 32
* 95 5159
s 11290
= 120 11291
imp 11292 32
all 11293
imp 11294 32
* 1 11291
+ 11296 17
= 5387 11297
imp 11298 32
all 11299
imp 11300 32
imp 11301 32
imp 11295 11302
imp 11303 32
imp 11304 10993
imp 11305 32
imp 11306 32
all 11307
imp 11308 32
imp 11309 32
all 11310
imp 11311 32
imp 11289 11312
imp 491 11313
all 11314
all 11315
= 3179 576
imp 11317 32
all 11318
imp 11319 32
imp 11320 32
imp 574 11321
imp 11322 32
= 7 11291
imp 11324 32
all 11325
imp 11326 32
+ 11296 5
= 5387 11328
imp 11329 32
all 11330
imp 11331 32
imp 11332 32
imp 11327 11333
imp 11334 32
imp 11335 553
imp 11336 32
imp 11337 32
imp 10966 11338
imp 11339 32
imp 11340 32
all 11341
imp 11342 32
imp 11343 32
all 11344
imp 11345 32
imp 11323 11346
imp 491 11347
all 11348
all 11349
* 1122 4700
s 11351
= 120 11352
imp 11353 32
all 11354
imp 11355 32
* 1 11352
+ 11357 17
= 4953 11358
imp 11359 32
all 11360
imp 11361 32
imp 11362 32
imp 11356 11363
imp 11364 32
imp 11365 1380
imp 11366 32
imp 11367 32
all 11368
imp 11369 32
imp 11370 32
all 11371
imp 11372 32
imp 11020 1408
imp 11374 32
imp 11375 32
all 11376
imp 11377 32
imp 11378 32
all 11379
imp 11380 32
imp 11043 1436
imp 11382 32
imp 11383 32
all 11384
imp 11385 32
imp 11386 32
all 11387
imp 11388 32
= 3179 1452
imp 11390 32
all 11391
imp 11392 32
imp 11393 32
imp 1450 11394
imp 11395 32
imp 11396 1462
imp 11397 32
imp 11398 32
all 11399
imp 11400 32
imp 11401 32
all 11402
imp 11403 32
= 7 11007
imp 11405 32
all 11406
imp 11407 32
+ 11012 5
= 4484 11409
imp 11410 32
all 11411
imp 11412 32
imp 11413 32
imp 11408 11414
imp 11415 32
imp 11416 1488
imp 11365 11417
all 11418
all 11419
imp 1475 11420
imp 11421 1495
imp 11404 11422
imp 11389 11423
imp 11381 11424
imp 11373 11425
imp 11350 11426
imp 11316 11427
imp 1263 11428
all 11429
all 11430
all 11431
all 11432
all 11433
all 11434
all 11435
* 119 3927
s 11437
= 7 11438
imp 11439 32
all 11440
imp 11441 32
* 1 11438
+ 11443 5
= 4203 11444
imp 11445 32
all 11446
imp 11447 32
imp 11448 32
imp 11442 11449
imp 11450 32
* 95 5387
s 11452
= 120 11453
imp 11454 32
all 11455
imp 11456 32
* 1 11453
+ 11458 17
= 5568 11459
imp 11460 32
all 11461
imp 11462 32
imp 11463 32
imp 11457 11464
imp 11465 32
imp 11466 11184
imp 11467 32
imp 11468 32
all 11469
imp 11470 32
imp 11471 32
all 11472
imp 11473 32
imp 11451 11474
imp 491 11475
all 11476
all 11477
= 7 11453
imp 11479 32
all 11480
imp 11481 32
+ 11458 5
= 5568 11483
imp 11484 32
all 11485
imp 11486 32
imp 11487 32
imp 11482 11488
imp 11489 32
imp 11490 553
imp 11491 32
imp 11492 32
imp 11157 11493
imp 11494 32
imp 11495 32
all 11496
imp 11497 32
imp 11498 32
all 11499
imp 11500 32
imp 583 11501
imp 491 11502
all 11503
all 11504
* 1122 4953
s 11506
= 120 11507
imp 11508 32
all 11509
imp 11510 32
* 1 11507
+ 11512 17
= 5159 11513
imp 11514 32
all 11515
imp 11516 32
imp 11517 32
imp 11511 11518
imp 11519 32
imp 11520 1380
imp 11521 32
imp 11522 32
all 11523
imp 11524 32
imp 11525 32
all 11526
imp 11527 32
imp 11211 1408
imp 11529 32
imp 11530 32
all 11531
imp 11532 32
imp 11533 32
all 11534
imp 11535 32
imp 10783 1436
imp 11537 32
imp 11538 32
all 11539
imp 11540 32
imp 11541 32
all 11542
imp 11543 32
= 7 11198
imp 11545 32
all 11546
imp 11547 32
+ 11203 5
= 4700 11549
imp 11550 32
all 11551
imp 11552 32
imp 11553 32
imp 11548 11554
imp 11555 32
imp 11556 1488
imp 11520 11557
all 11558
all 11559
imp 1475 11560
imp 11561 1495
imp 1470 11562
imp 11544 11563
imp 11536 11564
imp 11528 11565
imp 11505 11566
imp 11478 11567
imp 1263 11568
all 11569
all 11570
all 11571
all 11572
all 11573
all 11574
all 11575
all 11576
= 4484 500
imp 11578 32
all 11579
imp 11580 32
imp 11581 32
imp 498 11582
imp 11583 32
* 95 5568
s 11585
= 120 11586
imp 11587 32
all 11588
imp 11589 32
* 1 11586
+ 11591 17
= 5825 11592
imp 11593 32
all 11594
imp 11595 32
imp 11596 32
imp 11590 11597
imp 11598 32
imp 11599 11338
imp 11600 32
imp 11601 32
all 11602
imp 11603 32
imp 11604 32
all 11605
imp 11606 32
imp 11584 11607
imp 491 11608
all 11609
all 11610
= 7 11586
imp 11612 32
all 11613
imp 11614 32
+ 11591 5
= 5825 11616
imp 11617 32
all 11618
imp 11619 32
imp 11620 32
imp 11615 11621
imp 11622 32
imp 11623 553
imp 11624 32
imp 11625 32
imp 11304 11626
imp 11627 32
imp 11628 32
all 11629
imp 11630 32
imp 11631 32
all 11632
imp 11633 32
imp 583 11634
imp 491 11635
all 11636
all 11637
* 1122 5159
s 11639
= 120 11640
imp 11641 32
all 11642
imp 11643 32
* 1 11640
+ 11645 17
= 5387 11646
imp 11647 32
all 11648
imp 11649 32
imp 11650 32
imp 11644 11651
imp 11652 32
imp 11653 1380
imp 11654 32
imp 11655 32
all 11656
imp 11657 32
imp 11658 32
all 11659
imp 11660 32
imp 11365 1408
imp 11662 32
imp 11663 32
all 11664
imp 11665 32
imp 11666 32
all 11667
imp 11668 32
= 4484 1424
imp 11670 32
all 11671
imp 11672 32
imp 11673 32
imp 1422 11674
imp 11675 32
imp 11676 1436
imp 11677 32
imp 11678 32
all 11679
imp 11680 32
imp 11681 32
all 11682
imp 11683 32
= 7 11352
imp 11685 32
all 11686
imp 11687 32
+ 11357 5
= 4953 11689
imp 11690 32
all 11691
imp 11692 32
imp 11693 32
imp 11688 11694
imp 11695 32
imp 11696 1488
imp 11653 11697
all 11698
all 11699
imp 1475 11700
imp 11701 1495
imp 1470 11702
imp 11684 11703
imp 11669 11704
imp 11661 11705
imp 11638 11706
imp 11611 11707
imp 1263 11708
all 11709
all 11710
all 11711
all 11712
all 11713
all 11714
all 11715
all 11716
all 11717
* 95 5825
s 11719
= 120 11720
imp 11721 32
all 11722
imp 11723 32
* 1 11720
+ 11725 17
= 5978 11726
imp 11727 32
all 11728
imp 11729 32
imp 11730 32
imp 11724 11731
imp 11732 32
imp 11733 11493
imp 11734 32
imp 11735 32
all 11736
imp 11737 32
imp 11738 32
all 11739
imp 11740 32
imp 507 11741
imp 491 11742
all 11743
all 11744
= 7 11720
imp 11746 32
all 11747
imp 11748 32
+ 11725 5
= 5978 11750
imp 11751 32
all 11752
imp 11753 32
imp 11754 32
imp 11749 11755
imp 11756 32
imp 11757 553
imp 11758 32
imp 11759 32
imp 11466 11760
imp 11761 32
imp 11762 32
all 11763
imp 11764 32
imp 11765 32
all 11766
imp 11767 32
imp 583 11768
imp 491 11769
all 11770
all 11771
* 1122 5387
s 11773
= 120 11774
imp 11775 32
all 11776
imp 11777 32
* 1 11774
+ 11779 17
= 5568 11780
imp 11781 32
all 11782
imp 11783 32
imp 11784 32
imp 11778 11785
imp 11786 32
imp 11787 1380
imp 11788 32
imp 11789 32
all 11790
imp 11791 32
imp 11792 32
all 11793
imp 11794 32
imp 11520 1408
imp 11796 32
imp 11797 32
all 11798
imp 11799 32
imp 11800 32
all 11801
imp 11802 32
= 7 11507
imp 11804 32
all 11805
imp 11806 32
+ 11512 5
= 5159 11808
imp 11809 32
all 11810
imp 11811 32
imp 11812 32
imp 11807 11813
imp 11814 32
imp 11815 1488
imp 11787 11816
all 11817
all 11818
imp 1475 11819
imp 11820 1495
imp 1470 11821
imp 1444 11822
imp 11803 11823
imp 11795 11824
imp 11772 11825
imp 11745 11826
imp 1263 11827
all 11828
all 11829
all 11830
all 11831
all 11832
all 11833
all 11834
all 11835
all 11836
all 11837
* 95 5978
s 11839
= 120 11840
imp 11841 32
all 11842
imp 11843 32
v n41
* 1 11840
+ 11846 17
= 11845 11847
imp 11848 32
all 11849
imp 11850 32
imp 11851 32
imp 11844 11852
imp 11853 32
= 5825 532
imp 11855 32
all 11856
imp 11857 32
imp 11858 32
imp 529 11859
imp 11860 32
imp 11861 553
imp 11862 32
imp 11863 32
imp 11854 11864
imp 11865 32
imp 11866 32
all 11867
imp 11868 32
imp 11869 32
all 11870
imp 11871 32
imp 507 11872
imp 491 11873
all 11874
all 11875
= 5825 588
imp 11877 32
all 11878
imp 11879 32
imp 11880 32
imp 587 11881
imp 11882 32
= 7 11840
imp 11884 32
all 11885
imp 11886 32
+ 11846 5
= 11845 11888
imp 11889 32
all 11890
imp 11891 32
imp 11892 32
imp 11887 11893
imp 11894 32
imp 11895 553
imp 11896 32
imp 11897 32
imp 11883 11898
imp 11899 32
imp 11900 32
all 11901
imp 11902 32
imp 11903 32
all 11904
imp 11905 32
imp 583 11906
imp 491 11907
all 11908
all 11909
* 1122 5568
s 11911
= 120 11912
imp 11913 32
all 11914
imp 11915 32
* 1 11912
+ 11917 17
= 5825 11918
imp 11919 32
all 11920
imp 11921 32
imp 11922 32
imp 11916 11923
imp 11924 32
imp 11925 1380
imp 11926 32
imp 11927 32
all 11928
imp 11929 32
imp 11930 32
all 11931
imp 11932 32
= 5387 1396
imp 11934 32
all 11935
imp 11936 32
imp 11937 32
imp 1394 11938
imp 11939 32
imp 11940 1408
imp 11941 32
imp 11942 32
all 11943
imp 11944 32
imp 11945 32
all 11946
imp 11947 32
= 5387 1480
imp 11949 32
all 11950
imp 11951 32
imp 11952 32
imp 1479 11953
imp 11954 32
imp 11955 1488
imp 11925 11956
all 11957
all 11958
imp 1475 11959
imp 11960 1495
imp 1470 11961
imp 1444 11962
imp 11948 11963
imp 11933 11964
imp 11910 11965
imp 11876 11966
imp 1263 11967
all 11968
all 11969
all 11970
all 11971
all 11972
all 11973
all 11974
all 11975
all 11976
all 11977
all 11978
* 95 11845
s 11980
= 120 11981
imp 11982 32
all 11983
imp 11984 32
v n42
* 1 11981
+ 11987 17
= 11986 11988
imp 11989 32
all 11990
imp 11991 32
imp 11992 32
imp 11985 11993
imp 11994 32
imp 11995 556
imp 11996 32
imp 11997 32
all 11998
imp 11999 32
imp 12000 32
all 12001
imp 12002 32
imp 507 12003
imp 491 12004
all 12005
all 12006
= 7 11981
imp 12008 32
all 12009
imp 12010 32
+ 11987 5
= 11986 12012
imp 12013 32
all 12014
imp 12015 32
imp 12016 32
imp 12011 12017
imp 12018 32
imp 12019 553
imp 12020 32
imp 12021 32
imp 595 12022
imp 12023 32
imp 12024 32
all 12025
imp 12026 32
imp 12027 32
all 12028
imp 12029 32
imp 583 12030
imp 491 12031
all 12032
all 12033
* 1122 5825
s 12035
= 120 12036
imp 12037 32
all 12038
imp 12039 32
* 1 12036
+ 12041 17
= 5978 12042
imp 12043 32
all 12044
imp 12045 32
imp 12046 32
imp 12040 12047
imp 12048 32
imp 12049 1380
imp 12050 32
imp 12051 32
all 12052
imp 12053 32
imp 12054 32
all 12055
imp 12056 32
imp 12049 1489
all 12058
all 12059
imp 1475 12060
imp 12061 1495
imp 1470 12062
imp 1444 12063
imp 1416 12064
imp 12057 12065
imp 12034 12066
imp 12007 12067
imp 1263 12068
all 12069
all 12070
all 12071
all 12072
all 12073
all 12074
all 12075
all 12076
all 12077
all 12078
all 12079
all 12080
v n43
= 12082 516
imp 12083 32
all 12084
imp 12085 32
imp 12086 32
imp 513 12087
imp 12088 32
imp 12089 556
imp 12090 32
imp 12091 32
all 12092
imp 12093 32
imp 12094 32
all 12095
imp 12096 32
imp 507 12097
imp 491 12098
all 12099
all 12100
= 12082 600
imp 12102 32
all 12103
imp 12104 32
imp 12105 32
imp 599 12106
imp 12107 32
imp 12108 553
imp 12109 32
imp 12110 32
imp 595 12111
imp 12112 32
imp 12113 32
all 12114
imp 12115 32
imp 12116 32
all 12117
imp 12118 32
imp 583 12119
imp 491 12120
all 12121
all 12122
= 11845 1271
imp 12124 32
all 12125
imp 12126 32
imp 12127 32
imp 1269 12128
imp 12129 32
imp 12130 1380
imp 12131 32
imp 12132 32
all 12133
imp 12134 32
imp 12135 32
all 12136
imp 12137 32
imp 12130 1489
all 12139
all 12140
imp 1475 12141
imp 12142 1495
imp 1470 12143
imp 1444 12144
imp 1416 12145
imp 12138 12146
imp 12123 12147
imp 12101 12148
imp 1263 12149
all 12150
all 12151
all 12152
all 12153
all 12154
all 12155
all 12156
all 12157
all 12158
all 12159
all 12160
all 12161
all 12162
mp 1518 6124 6124
spec 1517 137 12164
spec 12163 435 12165
spec 12081 428 12166
spec 11979 644 12167
spec 11838 673 12168
spec 11718 514 12169
spec 11577 183 12170
spec 11436 530 12171
spec 11274 227 12172
spec 11127 1064 12173
spec 10932 6483 12174
spec 10695 114 12175
spec 10442 94 12176
spec 10187 17 12177
spec 9948 1 12178
mp 9696 12179 6124
mp 9807 12180 6124
mp 9804 12181 6124
mp 9800 12182 6124
mp 9787 12183 6124
mp 9762 12184 6124
mp 8634 12185 6124
mp 9736 12186 6124
intro 12187
= 69 6528
imp 12189 32
all 12190
imp 12191 32
= 9949 227
imp 12193 32
all 12194
imp 12195 32
= 10188 530
imp 12197 32
all 12198
imp 12199 32
= 69 6709
imp 12201 32
all 12202
imp 12203 32
= 299 9837
imp 12205 32
all 12206
imp 12207 32
+ 9842 42
= 2796 12209
imp 12210 32
all 12211
imp 12212 32
imp 12213 32
imp 12208 12214
imp 12215 32
imp 9934 548
imp 12216 12217
imp 10414 12218
imp 12204 12219
imp 12200 12220
= 10443 183
imp 12222 32
all 12223
imp 12224 32
= 69 6520
imp 12226 32
all 12227
imp 12228 32
imp 10667 10173
imp 12229 12230
imp 12225 12231
all 12232
= 299 514
imp 12234 32
all 12235
imp 12236 32
= 69 42
imp 12238 32
all 12239
imp 12240 32
= 42 540
imp 12242 32
all 12243
imp 12244 32
imp 12245 32
* 121 3179
s 12247
= 120 12248
imp 12249 32
all 12250
imp 12251 32
* 1 12248
+ 12253 17
= 3559 12254
imp 12255 32
all 12256
imp 12257 32
imp 12258 32
imp 12252 12259
imp 12260 32
* 121 2561
s 12262
= 7 12263
imp 12264 32
all 12265
imp 12266 32
* 1 12263
+ 12268 5
= 2796 12269
imp 12270 32
all 12271
imp 12272 32
imp 12273 32
imp 12267 12274
imp 12275 32
imp 12276 1488
imp 12261 12277
imp 12246 12278
imp 12241 12279
imp 12237 12280
all 12281
all 12282
spec 12283 7239 6124
spec 12233 5 12284
spec 12221 1 12285
mp 12196 12286 6124
mp 12192 12287 6124
mp 10159 12288 6124
mp 9716 12289 6124
mp 9731 12290 6124
intro 12291
intro 12292
gen 12293
gen 12294
intro 12295
mp 9736 12188 12296
intro 12297
+ 1064 1
= 12299 530
imp 12300 32
all 12301
imp 12302 32
= 9808 671
imp 12304 32
all 12305
imp 12306 32
+ 671 1
= 12308 5
imp 12309 32
all 12310
imp 12311 32
= 9808 5
imp 12313 32
all 12314
imp 12315 32
imp 12312 12316
imp 12307 12317
= 9949 17
imp 12319 32
all 12320
imp 12321 32
= 9949 5
imp 12323 32
all 12324
imp 12325 32
imp 51 12326
imp 12322 12327
all 12328
spec 59 7393 6124
spec 12329 169 12330
spec 12318 227 12331
mp 9692 12332 6124
mp 12303 12333 6124
mp 9696 12298 12334
intro 12335
= 9688 7812
imp 12337 32
all 12338
imp 12339 32
= 9808 8081
imp 12341 32
all 12342
imp 12343 32
imp 12316 12316
imp 12344 12345
spec 12329 7393 12330
spec 12346 169 12347
spec 35 7393 6124
mp 12340 12348 12349
= 8 671
imp 12351 32
all 12352
imp 12353 32
+ 68 660
+ 68 1143
= 12356 1
+ 61 492
+ 61 12358
+ 61 12359
= 1 7812
= 7812 1
+ 12359 61
+ 61 169
+ 61 12364
+ 12365 61
= 12366 1
+ 12358 61
+ 61 12368
+ 12364 61
+ 61 12370
= 12371 62
= 12370 1
+ 492 61
+ 61 12374
+ 169 61
+ 61 12376
= 12377 62
+ 169 1
+ 1 169
= 12379 12380
spec 15 492 6124
spec 12381 61 12382
refl 12375
law 12384
subst 12378 12374 12358 12383 12385
+ 12364 1
+ 61 12379
= 12387 12388
+ 61 5
+ 12390 1
+ 61 8
= 12391 12392
all 12393
spec 23 61 6124
spec 12394 492 12395
spec 12389 61 12396
subst 12373 12375 12359 12386 12397
refl 12369
law 12399
subst 12372 12368 12359 12398 12400
+ 12365 1
+ 61 12387
= 12402 12403
spec 12394 12358 12395
spec 12404 61 12405
subst 12367 12369 12360 12401 12406
s 12359
= 1 12366
+ 12359 0
s 12410
+ 12365 0
s 12412
= 12413 6186
add0 12359
law 12415
refl 12411
law 12417
subst 12414 12410 12359 12416 12418
addS 12359 0
law 12420
subst 12367 12411 12408 12419 12421
refl 12363
law 12423
subst 12409 12363 12408 12422 12424
= 7812 6186
= 6698 1
+ 6180 492
+ 6180 1
+ 61 62
= 12429 12430
spec 12394 61 12395
spec 12431 492 12432
= 6698 12380
refl 6483
law 12435
subst 12434 68 6180 6198 12436
subst 12427 12428 12359 12433 12437
refl 7393
law 12439
subst 12426 6483 12359 12438 12440
subst 12362 12408 12363 12425 12441
subst 12362 12363 12360 12407 12442
subst 12361 7393 12360 12443 12440
+ 6180 12358
spec 12431 12358 12432
+ 6180 660
+ 6180 1143
= 12448 12429
= 1143 1
= 1 12376
= 12376 1
+ 492 0
s 12453
+ 169 0
s 12455
= 12456 6186
add0 492
law 12458
refl 12454
law 12460
subst 12457 12453 492 12459 12461
addS 492 0
law 12463
subst 12452 12454 660 12462 12464
refl 12374
law 12466
subst 12451 12374 660 12465 12467
subst 12450 12374 12358 12383 12468
refl 12447
law 12470
subst 12449 660 12358 12469 12471
+ 1 1143
= 12356 12473
refl 12355
law 12475
subst 12474 68 6180 6198 12476
subst 12357 12447 12445 12472 12477
subst 12357 12445 12360 12446 12478
subst 12357 12360 7393 12444 12479
subst 12354 12355 7393 12480 6124
mp 9692 12350 12481
mp 9692 12336 12482
intro 12483
= 6483 6483
spec 9685 492 6124
mp 12485 12486 12436
intro 12487
mp 9687 12484 12488
mp 9162 9683 12489
intro 12490
= 623 6531
imp 12492 32
all 12493
imp 12494 32
+ 6536 114
= 17 12496
imp 12497 32
all 12498
imp 12499 32
imp 12500 32
imp 12495 12501
imp 12502 32
imp 8503 8416
all 12504
imp 12505 32
imp 12503 12506
imp 12507 32
imp 12508 32
imp 93 12509
imp 12510 32
imp 12511 32
all 12512
imp 12513 32
imp 12514 32
all 12515
imp 12516 32
= 1280 6531
imp 12518 32
all 12519
imp 12520 32
+ 6536 167
= 17 12522
imp 12523 32
all 12524
imp 12525 32
imp 12526 32
imp 12521 12527
imp 12528 32
imp 3568 8397
imp 12530 32
imp 12531 32
all 12532
imp 12533 32
imp 12534 32
all 12535
imp 12536 32
imp 12537 390
imp 12538 32
imp 12539 32
imp 136 12540
imp 12541 32
imp 12542 32
all 12543
imp 12544 32
imp 12545 32
all 12546
imp 12547 32
imp 8503 12548
all 12549
imp 12550 32
imp 12529 12551
imp 12552 32
imp 12553 32
imp 93 12554
imp 12555 32
imp 12556 32
all 12557
imp 12558 32
imp 12559 32
all 12560
imp 12561 32
= 155 6531
imp 12563 32
all 12564
imp 12565 32
+ 6536 74
= 17 12567
imp 12568 32
all 12569
imp 12570 32
imp 12571 32
imp 12566 12572
imp 12573 32
imp 4212 8397
imp 12575 32
imp 12576 32
all 12577
imp 12578 32
imp 12579 32
all 12580
imp 12581 32
imp 12582 390
imp 12583 32
imp 12584 32
imp 136 12585
imp 12586 32
imp 12587 32
all 12588
imp 12589 32
imp 12590 32
all 12591
imp 12592 32
imp 8503 12593
all 12594
imp 12595 32
imp 12574 12596
imp 12597 32
imp 12598 32
imp 93 12599
imp 12600 32
imp 12601 32
all 12602
imp 12603 32
imp 12604 32
all 12605
imp 12606 32
= 6472 6712
imp 12608 32
all 12609
imp 12610 32
+ 6717 263
= 17 12612
imp 12613 32
all 12614
imp 12615 32
imp 12616 32
imp 12611 12617
imp 12618 32
imp 4493 8826
imp 12620 32
imp 12621 32
all 12622
imp 12623 32
imp 12624 32
all 12625
imp 12626 32
imp 12627 390
imp 12628 32
imp 12629 32
imp 136 12630
imp 12631 32
imp 12632 32
all 12633
imp 12634 32
imp 12635 32
all 12636
imp 12637 32
imp 8756 12638
all 12639
imp 12640 32
imp 12619 12641
imp 12642 32
imp 12643 32
imp 93 12644
imp 12645 32
imp 12646 32
all 12647
imp 12648 32
imp 12649 32
all 12650
imp 12651 32
= 3312 6712
imp 12653 32
all 12654
imp 12655 32
+ 6717 487
= 17 12657
imp 12658 32
all 12659
imp 12660 32
imp 12661 32
imp 12656 12662
imp 12663 32
imp 3936 8826
imp 12665 32
imp 12666 32
all 12667
imp 12668 32
imp 12669 32
all 12670
imp 12671 32
imp 12672 390
imp 12673 32
imp 12674 32
imp 136 12675
imp 12676 32
imp 12677 32
all 12678
imp 12679 32
imp 12680 32
all 12681
imp 12682 32
imp 8756 12683
all 12684
imp 12685 32
imp 12664 12686
imp 12687 32
imp 12688 32
imp 93 12689
imp 12690 32
imp 12691 32
all 12692
imp 12693 32
imp 12694 32
all 12695
imp 12696 32
= 1123 6712
imp 12698 32
all 12699
imp 12700 32
+ 6717 63
= 17 12702
imp 12703 32
all 12704
imp 12705 32
imp 12706 32
imp 12701 12707
imp 12708 32
imp 3188 8826
imp 12710 32
imp 12711 32
all 12712
imp 12713 32
imp 12714 32
all 12715
imp 12716 32
imp 12717 390
imp 12718 32
imp 12719 32
imp 136 12720
imp 12721 32
imp 12722 32
all 12723
imp 12724 32
imp 12725 32
all 12726
imp 12727 32
imp 8756 12728
all 12729
imp 12730 32
imp 12709 12731
imp 12732 32
imp 12733 32
imp 93 12734
imp 12735 32
imp 12736 32
all 12737
imp 12738 32
imp 12739 32
all 12740
imp 12741 32
= 299 6712
imp 12743 32
all 12744
imp 12745 32
+ 6717 42
= 17 12747
imp 12748 32
all 12749
imp 12750 32
imp 12751 32
imp 12746 12752
imp 12753 32
imp 12754 8848
imp 12755 32
imp 12756 32
imp 93 12757
imp 12758 32
imp 12759 32
all 12760
imp 12761 32
imp 12762 32
all 12763
imp 12764 32
= 9550 9205
imp 12765 12766
imp 12742 12767
imp 12697 12768
imp 12652 12769
= 661 7252
imp 12771 32
all 12772
imp 12773 32
+ 7257 492
= 17 12775
imp 12776 32
all 12777
imp 12778 32
imp 12779 32
imp 12774 12780
imp 12781 32
= 7 6701
imp 12783 32
all 12784
imp 12785 32
imp 4709 9053
imp 12787 32
imp 12788 32
all 12789
imp 12790 32
imp 12791 32
all 12792
imp 12793 32
imp 12794 390
imp 12795 32
imp 12796 32
imp 136 12797
imp 12798 32
imp 12799 32
all 12800
imp 12801 32
imp 12802 32
all 12803
imp 12804 32
imp 12786 12805
all 12806
imp 12807 32
imp 12782 12808
imp 12809 32
imp 12810 32
imp 93 12811
imp 12812 32
imp 12813 32
all 12814
imp 12815 32
imp 12816 32
all 12817
imp 12818 32
= 155 7252
imp 12820 32
all 12821
imp 12822 32
+ 7257 74
= 17 12824
imp 12825 32
all 12826
imp 12827 32
imp 12828 32
imp 12823 12829
imp 12830 32
imp 4212 9053
imp 12832 32
imp 12833 32
all 12834
imp 12835 32
imp 12836 32
all 12837
imp 12838 32
imp 12839 390
imp 12840 32
imp 12841 32
imp 136 12842
imp 12843 32
imp 12844 32
all 12845
imp 12846 32
imp 12847 32
all 12848
imp 12849 32
imp 12786 12850
all 12851
imp 12852 32
imp 12831 12853
imp 12854 32
imp 12855 32
imp 93 12856
imp 12857 32
imp 12858 32
all 12859
imp 12860 32
imp 12861 32
all 12862
imp 12863 32
imp 3568 9053
imp 12865 32
imp 12866 32
all 12867
imp 12868 32
imp 12869 32
all 12870
imp 12871 32
imp 12872 390
imp 12873 32
imp 12874 32
imp 136 12875
imp 12876 32
imp 12877 32
all 12878
imp 12879 32
imp 12880 32
all 12881
imp 12882 32
imp 12786 12883
all 12884
imp 12885 32
imp 7265 12886
imp 12887 32
imp 12888 32
imp 93 12889
imp 12890 32
imp 12891 32
all 12892
imp 12893 32
imp 12894 32
all 12895
imp 12896 32
= 299 7252
imp 12898 32
all 12899
imp 12900 32
+ 7257 42
= 17 12902
imp 12903 32
all 12904
imp 12905 32
imp 12906 32
imp 12901 12907
imp 12908 32
imp 12786 9072
all 12910
imp 12911 32
imp 12909 12912
imp 12913 32
imp 12914 32
imp 93 12915
imp 12916 32
imp 12917 32
all 12918
imp 12919 32
imp 12920 32
all 12921
imp 12922 32
+ 9156 9435
= 9562 12924
imp 12923 12925
imp 12897 12926
imp 12864 12927
imp 12819 12928
all 12929
= 1970 7553
imp 12931 32
all 12932
imp 12933 32
+ 7558 169
= 17 12935
imp 12936 32
all 12937
imp 12938 32
imp 12939 32
imp 12934 12940
imp 12941 32
= 7 7242
imp 12943 32
all 12944
imp 12945 32
+ 7431 1
= 12947 97
imp 12948 32
all 12949
imp 12950 32
imp 12951 160
= 162 144
imp 12953 32
all 12954
imp 12955 32
= 168 2796
= 120 4484
imp 12958 32
all 12959
imp 12960 32
imp 12961 222
all 12962
all 12963
s 3927
* 12965 5
s 12966
= 226 12967
imp 12968 32
all 12969
imp 12970 32
* 1 12967
+ 12972 97
= 17 12973
imp 12974 32
all 12975
imp 12976 32
imp 12977 32
imp 12971 12978
imp 12979 32
imp 12980 32
imp 12964 12981
imp 12982 32
imp 12983 32
imp 182 12984
imp 12985 32
imp 12986 32
all 12987
imp 12988 32
imp 12989 32
all 12990
imp 12991 32
imp 12992 337
imp 12993 32
imp 12994 32
imp 12957 12995
imp 12996 32
imp 12997 32
all 12998
imp 12999 32
imp 13000 32
all 13001
imp 13002 32
imp 13003 32
all 13004
imp 13005 32
imp 13006 32
all 13007
imp 13008 32
imp 12956 13009
imp 13010 32
imp 12952 13011
imp 13012 32
imp 13013 360
imp 13014 32
imp 13015 32
imp 4962 13016
imp 13017 32
imp 13018 32
all 13019
imp 13020 32
imp 13021 32
all 13022
imp 13023 32
imp 13024 390
imp 13025 32
imp 13026 32
imp 136 13027
imp 13028 32
imp 13029 32
all 13030
imp 13031 32
imp 13032 32
all 13033
imp 13034 32
imp 12946 13035
all 13036
imp 13037 32
imp 12942 13038
imp 13039 32
imp 13040 32
imp 93 13041
imp 13042 32
imp 13043 32
all 13044
imp 13045 32
imp 13046 32
all 13047
imp 13048 32
= 226 7553
imp 13050 32
all 13051
imp 13052 32
+ 7558 97
= 17 13054
imp 13055 32
all 13056
imp 13057 32
imp 13058 32
imp 13053 13059
imp 13060 32
imp 4493 13016
imp 13062 32
imp 13063 32
all 13064
imp 13065 32
imp 13066 32
all 13067
imp 13068 32
imp 13069 390
imp 13070 32
imp 13071 32
imp 136 13072
imp 13073 32
imp 13074 32
all 13075
imp 13076 32
imp 13077 32
all 13078
imp 13079 32
imp 12946 13080
all 13081
imp 13082 32
imp 13061 13083
imp 13084 32
imp 13085 32
imp 93 13086
imp 13087 32
imp 13088 32
all 13089
imp 13090 32
imp 13091 32
all 13092
imp 13093 32
imp 3936 13016
imp 13095 32
imp 13096 32
all 13097
imp 13098 32
imp 13099 32
all 13100
imp 13101 32
imp 13102 390
imp 13103 32
imp 13104 32
imp 136 13105
imp 13106 32
imp 13107 32
all 13108
imp 13109 32
imp 13110 32
all 13111
imp 13112 32
imp 12946 13113
all 13114
imp 13115 32
imp 7566 13116
imp 13117 32
imp 13118 32
imp 93 13119
imp 13120 32
imp 13121 32
all 13122
imp 13123 32
imp 13124 32
all 13125
imp 13126 32
= 299 7553
imp 13128 32
all 13129
imp 13130 32
+ 7558 42
= 17 13132
imp 13133 32
all 13134
imp 13135 32
imp 13136 32
imp 13131 13137
imp 13138 32
imp 3188 13016
imp 13140 32
imp 13141 32
all 13142
imp 13143 32
imp 13144 32
all 13145
imp 13146 32
imp 13147 390
imp 13148 32
imp 13149 32
imp 136 13150
imp 13151 32
imp 13152 32
all 13153
imp 13154 32
imp 13155 32
all 13156
imp 13157 32
imp 12946 13158
all 13159
imp 13160 32
imp 13139 13161
imp 13162 32
imp 13163 32
imp 93 13164
imp 13165 32
imp 13166 32
all 13167
imp 13168 32
imp 13169 32
all 13170
imp 13171 32
+ 74 1
* 530 183
+ 18 13174
= 13173 13175
imp 13172 13176
imp 13127 13177
imp 13094 13178
imp 13049 13179
all 13180
all 13181
= 623 7902
imp 13183 32
all 13184
imp 13185 32
+ 7907 114
= 17 13187
imp 13188 32
all 13189
imp 13190 32
imp 13191 32
imp 13186 13192
imp 13193 32
= 7 7543
imp 13195 32
all 13196
imp 13197 32
+ 7658 1
= 13199 97
imp 13200 32
all 13201
imp 13202 32
imp 13203 160
= 162 2450
imp 13205 32
all 13206
imp 13207 32
= 168 3179
= 120 4700
imp 13210 32
all 13211
imp 13212 32
imp 13213 222
all 13214
all 13215
s 4203
* 13217 5
s 13218
= 226 13219
imp 13220 32
all 13221
imp 13222 32
* 1 13219
+ 13224 97
= 17 13225
imp 13226 32
all 13227
imp 13228 32
imp 13229 32
imp 13223 13230
imp 13231 32
imp 13232 32
imp 13216 13233
imp 13234 32
imp 13235 32
imp 182 13236
imp 13237 32
imp 13238 32
all 13239
imp 13240 32
imp 13241 32
all 13242
imp 13243 32
imp 13244 337
imp 13245 32
imp 13246 32
imp 13209 13247
imp 13248 32
imp 13249 32
all 13250
imp 13251 32
imp 13252 32
all 13253
imp 13254 32
imp 13255 32
all 13256
imp 13257 32
imp 13258 32
all 13259
imp 13260 32
imp 13208 13261
imp 13262 32
imp 13204 13263
imp 13264 32
imp 13265 360
imp 13266 32
imp 13267 32
imp 5168 13268
imp 13269 32
imp 13270 32
all 13271
imp 13272 32
imp 13273 32
all 13274
imp 13275 32
imp 13276 390
imp 13277 32
imp 13278 32
imp 136 13279
imp 13280 32
imp 13281 32
all 13282
imp 13283 32
imp 13284 32
all 13285
imp 13286 32
imp 13198 13287
all 13288
imp 13289 32
imp 13194 13290
imp 13291 32
imp 13292 32
imp 93 13293
imp 13294 32
imp 13295 32
all 13296
imp 13297 32
imp 13298 32
all 13299
imp 13300 32
= 226 7902
imp 13302 32
all 13303
imp 13304 32
+ 7907 97
= 17 13306
imp 13307 32
all 13308
imp 13309 32
imp 13310 32
imp 13305 13311
imp 13312 32
imp 4709 13268
imp 13314 32
imp 13315 32
all 13316
imp 13317 32
imp 13318 32
all 13319
imp 13320 32
imp 13321 390
imp 13322 32
imp 13323 32
imp 136 13324
imp 13325 32
imp 13326 32
all 13327
imp 13328 32
imp 13329 32
all 13330
imp 13331 32
imp 13198 13332
all 13333
imp 13334 32
imp 13313 13335
imp 13336 32
imp 13337 32
imp 93 13338
imp 13339 32
imp 13340 32
all 13341
imp 13342 32
imp 13343 32
all 13344
imp 13345 32
imp 4212 13268
imp 13347 32
imp 13348 32
all 13349
imp 13350 32
imp 13351 32
all 13352
imp 13353 32
imp 13354 390
imp 13355 32
imp 13356 32
imp 136 13357
imp 13358 32
imp 13359 32
all 13360
imp 13361 32
imp 13362 32
all 13363
imp 13364 32
imp 13198 13365
all 13366
imp 13367 32
imp 7915 13368
imp 13369 32
imp 13370 32
imp 93 13371
imp 13372 32
imp 13373 32
all 13374
imp 13375 32
imp 13376 32
all 13377
imp 13378 32
= 299 7902
imp 13380 32
all 13381
imp 13382 32
+ 7907 42
= 17 13384
imp 13385 32
all 13386
imp 13387 32
imp 13388 32
imp 13383 13389
imp 13390 32
imp 3568 13268
imp 13392 32
imp 13393 32
all 13394
imp 13395 32
imp 13396 32
all 13397
imp 13398 32
imp 13399 390
imp 13400 32
imp 13401 32
imp 136 13402
imp 13403 32
imp 13404 32
all 13405
imp 13406 32
imp 13407 32
all 13408
imp 13409 32
imp 13198 13410
all 13411
imp 13412 32
imp 13391 13413
imp 13414 32
imp 13415 32
imp 93 13416
imp 13417 32
imp 13418 32
all 13419
imp 13420 32
imp 13421 32
all 13422
imp 13423 32
* 183 514
+ 18 13425
= 43 13426
imp 13424 13427
imp 13379 13428
imp 13346 13429
imp 13301 13430
all 13431
all 13432
all 13433
= 7885 1064
imp 13435 32
all 13436
imp 13437 32
= 7885 7812
imp 13439 32
all 13440
imp 13441 32
= 8224 8081
imp 13443 32
all 13444
imp 13445 32
= 8224 5
imp 13447 32
all 13448
imp 13449 32
imp 12316 13450
imp 13446 13451
= 8557 17
imp 13453 32
all 13454
imp 13455 32
= 8557 5
imp 13457 32
all 13458
imp 13459 32
imp 51 13460
imp 13456 13461
all 13462
spec 59 6483 6124
spec 13463 7393 13464
spec 13452 169 13465
spec 40 6483 6124
mp 13442 13466 13467
mp 9692 13468 12481
mp 13438 6124 13469
spec 13434 63 13470
spec 13182 97 13471
spec 12930 42 13472
spec 12770 5 13473
mp 12607 13474 6124
mp 12562 13475 6124
mp 12517 13476 6124
mp 8536 13477 6124
mp 9159 12491 13478
intro 13479
mp 8635 6124 6124
intro 13481
intro 13482
mp 8637 6124 13483
intro 13484
dne 13485
mp 8635 13480 13486
intro 13487
mp 8634 6124 6124
intro 13489
intro 13490
mp 8637 6124 13491
intro 13492
dne 13493
mp 8634 13488 13494
intro 13495
mp 8638 6124 6124
intro 13497
intro 13498
mp 8640 6124 13499
intro 13500
dne 13501
mp 8638 13496 13502
intro 13503
mp 8536 6124 6124
intro 13505
intro 13506
mp 8640 6124 13507
intro 13508
dne 13509
mp 8536 13504 13510
intro 13511
mp 8641 13512 6124
mp 9155 6124 13513
intro 13514
gen 13515
mp 8643 6124 13516
intro 13517
dne 13518
mp 9150 6124 13519
intro 13520
gen 13521
mp 8646 9145 13522
intro 13523
dne 13524
intro 13525
mp 7963 6124 6124
intro 13527
intro 13528
mp 7965 6124 13529
intro 13530
dne 13531
mp 7963 13526 13532
intro 13533
mp 7962 6124 6124
intro 13535
intro 13536
mp 7965 6124 13537
intro 13538
dne 13539
mp 7962 13534 13540
intro 13541
mp 7966 6124 6124
intro 13543
intro 13544
mp 7968 6124 13545
intro 13546
dne 13547
mp 7966 13542 13548
intro 13549
mp 7864 6124 6124
intro 13551
intro 13552
mp 7968 6124 13553
intro 13554
dne 13555
mp 7864 13550 13556
intro 13557
mp 7969 13558 6124
mp 8499 6124 13559
intro 13560
gen 13561
mp 7971 6124 13562
intro 13563
dne 13564
mp 8494 6124 13565
intro 13566
gen 13567
mp 7974 8489 13568
intro 13569
dne 13570
intro 13571
mp 7313 6124 6124
intro 13573
intro 13574
mp 7315 6124 13575
intro 13576
dne 13577
mp 7313 13572 13578
intro 13579
mp 7312 6124 6124
intro 13581
intro 13582
mp 7315 6124 13583
intro 13584
dne 13585
mp 7312 13580 13586
intro 13587
mp 7316 6124 6124
intro 13589
intro 13590
mp 7318 6124 13591
intro 13592
dne 13593
mp 7316 13588 13594
intro 13595
mp 7213 6124 6124
intro 13597
intro 13598
mp 7318 6124 13599
intro 13600
dne 13601
mp 7213 13596 13602
intro 13603
mp 7319 13604 6124
mp 7811 6124 13605
intro 13606
gen 13607
mp 7321 6124 13608
intro 13609
dne 13610
mp 7806 6124 13611
intro 13612
gen 13613
mp 7324 7802 13614
intro 13615
dne 13616
intro 13617
mp 6592 6124 6124
intro 13619
intro 13620
mp 6594 6124 13621
intro 13622
dne 13623
mp 6592 13618 13624
intro 13625
mp 6591 6124 6124
intro 13627
intro 13628
mp 6594 6124 13629
intro 13630
dne 13631
mp 6591 13626 13632
intro 13633
mp 6595 6124 6124
intro 13635
intro 13636
mp 6597 6124 13637
intro 13638
dne 13639
mp 6595 13634 13640
intro 13641
mp 6456 6124 6124
intro 13643
intro 13644
mp 6597 6124 13645
intro 13646
dne 13647
mp 6456 13642 13648
intro 13649
mp 6598 13650 6124
mp 7160 6124 13651
intro 13652
gen 13653
mp 6600 6124 13654
intro 13655
dne 13656
mp 7156 6124 13657
intro 13658
gen 13659
mp 6603 7154 13660
intro 13661
dne 13662
intro 13663
imp 6164 3132
all 13665
imp 13666 32
imp 6281 13667
imp 13668 32
imp 13669 32
imp 93 13670
imp 13671 32
imp 13672 32
all 13673
imp 13674 32
imp 13675 32
all 13676
imp 13677 32
+ 68 95
s 6972
+ 68 98
= 13681 1
+ 61 94
+ 61 13683
+ 61 13684
+ 68 97
s 13686
= 1 13687
= 13687 1
+ 13684 61
+ 61 97
+ 61 13691
+ 13692 61
= 13693 1
+ 13683 61
+ 61 13695
+ 13691 61
+ 61 13697
= 13698 62
= 13697 1
+ 94 61
+ 61 13701
+ 97 61
+ 61 13703
= 13704 62
spec 9478 61 9479
refl 13702
law 13707
subst 13705 13701 13683 13706 13708
+ 13691 1
+ 61 162
= 13710 13711
spec 12394 94 12395
spec 13712 61 13713
subst 13700 13702 13684 13709 13714
refl 13696
law 13716
subst 13699 13695 13684 13715 13717
+ 13692 1
+ 61 13710
= 13719 13720
spec 12394 13683 12395
spec 13721 61 13722
subst 13694 13696 13685 13718 13723
s 13684
= 1 13693
+ 13684 0
s 13727
+ 13692 0
s 13729
= 13730 6186
add0 13684
law 13732
refl 13728
law 13734
subst 13731 13727 13684 13733 13735
addS 13684 0
law 13737
subst 13694 13728 13725 13736 13738
refl 13690
law 13740
subst 13726 13690 13725 13739 13741
= 13687 6186
= 13686 1
+ 6180 94
spec 12431 94 12432
= 13686 9477
refl 6972
law 13748
subst 13747 68 6180 6198 13749
subst 13744 13745 13684 13746 13750
refl 13680
law 13752
subst 13743 6972 13684 13751 13753
subst 13689 13725 13690 13742 13754
subst 13689 13690 13685 13724 13755
subst 13688 13680 13685 13756 13753
+ 6180 13683
spec 12431 13683 12432
+ 6180 95
+ 6180 98
= 13761 12429
= 98 1
= 1 13703
= 13703 1
+ 94 0
s 13766
+ 97 0
s 13768
= 13769 6186
add0 94
law 13771
refl 13767
law 13773
subst 13770 13766 94 13772 13774
addS 94 0
law 13776
subst 13765 13767 95 13775 13777
refl 13701
law 13779
subst 13764 13701 95 13778 13780
subst 13763 13701 13683 13706 13781
refl 13760
law 13783
subst 13762 95 13683 13782 13784
+ 1 98
= 13681 13786
refl 13679
law 13788
subst 13787 68 6180 6198 13789
subst 13682 13760 13758 13785 13790
subst 13682 13758 13685 13759 13791
subst 13682 13685 13680 13757 13792
subst 13678 13679 13680 13793 6124
mp 6420 13664 13794
intro 13795
imp 6164 3099
all 13797
imp 13798 32
imp 6253 13799
imp 13800 32
imp 13801 32
imp 93 13802
imp 13803 32
imp 13804 32
all 13805
imp 13806 32
imp 13807 32
all 13808
imp 13809 32
subst 13810 13679 13680 13793 6124
mp 6394 13796 13811
intro 13812
imp 6164 3066
all 13814
imp 13815 32
imp 6225 13816
imp 13817 32
imp 13818 32
imp 93 13819
imp 13820 32
imp 13821 32
all 13822
imp 13823 32
imp 13824 32
all 13825
imp 13826 32
subst 13827 13679 13680 13793 6124
mp 6368 13813 13828
intro 13829
imp 6164 3033
all 13831
imp 13832 32
imp 6160 13833
imp 13834 32
imp 13835 32
imp 93 13836
imp 13837 32
imp 13838 32
all 13839
imp 13840 32
imp 13841 32
all 13842
imp 13843 32
subst 13844 13679 13680 13793 6124
mp 6342 13830 13845
intro 13846
intro 13847
intro 13848
intro 13849
gen 13850
gen 13851
gen 13852
gen 13853
intro 13854
intro 13855
gen 13856
mp 1943 6307 13857
intro 13858
intro 13859
intro 13860
intro 13861
intro 13862
intro 13863
intro 13864
gen 13865
gen 13866
gen 13867
gen 13868
gen 13869
gen 13870
gen 13871
gen 13872
gen 13873
gen 13874
gen 13875
gen 13876
intro 13877
intro 13878
intro 13879
intro 13880
intro 6124
mp 1519 13881 13882
intro 13883
mp 1259 13884 13882
intro 13885
mp 973 13886 13882
intro 13887
= 2765 17
imp 13889 32
all 13890
imp 13891 32
= 162 42
imp 13893 32
all 13894
imp 13895 32
= 9268 17
spec 13894 8 6124
+ 97 18
= 13899 1
= 1 42
= 1 3147
refl 43
law 13903
subst 13902 43 17 6124 13904
refl 17
law 13906
subst 13901 17 43 13905 13907
= 13899 13
= 1 94
= 1 7157
refl 3147
law 13912
subst 13911 3147 42 6124 13913
refl 42
law 13915
subst 13910 42 3147 13914 13916
+ 5 94
+ 1 13918
+ 7157 5
= 1 13920
= 13920 1
+ 13918 1
+ 17 97
+ 13924 5
= 13925 1
+ 5 9349
spec 27 94 9539
+ 5 2765
+ 17 9252
= 13930 25
spec 9478 1 9479
refl 13929
law 13933
subst 13931 2765 9349 13932 13934
+ 13924 1
+ 17 162
= 13936 13937
spec 9579 94 9580
spec 13938 1 13939
subst 13926 13929 13927 13935 13940
subst 13926 13927 13919 13928 13941
= 13920 13
spec 9478 5 9479
refl 9267
law 13945
subst 13943 3147 13918 13944 13946
subst 13922 13923 13919 13942 13947
subst 13921 9267 13919 13948 13946
+ 94 13
+ 97 9605
= 13951 1
+ 1 3147
+ 5 7157
= 13954 8
refl 13953
law 13956
subst 13955 3147 13918 13944 13957
spec 9300 1 9301
spec 9382 5 13959
subst 13952 13953 13919 13958 13960
= 13899 162
refl 9268
law 13963
subst 13962 8 13 9665 13964
subst 13900 13950 13919 13961 13965
subst 13900 13919 9267 13949 13966
subst 13909 3147 42 13917 13967
subst 13900 43 17 13908 13968
mp 13897 13898 13969
intro 13970
mp 13896 6124 13971
intro 13972
gen 13973
mp 46 6124 13974
intro 13975
dne 13976
mp 13892 6124 13977
intro 13978
gen 13979
mp 46 6124 13980
intro 13981
dne 13982
intro 13983
intro 13984
gen 13985
gen 13986
gen 13987
mp 60 13888 13988
intro 13989
+ 1 61
= 13991 6186
spec 38 61 6124
+ 5 61
= 13994 1
= 1 6
= 6 1
spec 15 1 6124
spec 14 61 13998
= 1 13994
s 6205
+ 5 0
s 14002
= 14003 6186
add0 1
law 14005
refl 14001
law 14007
subst 14004 6205 1 14006 14008
addS 1 0
law 14010
subst 13995 14001 6186 14009 14011
refl 13991
law 14013
subst 14000 13991 6186 14012 14014
subst 13997 13991 62 13999 14015
refl 6186
law 14017
subst 13996 6186 62 14016 14018
subst 13995 62 6186 14019 13999
mp 13992 13993 14020
intro 14021
gen 14022
mp 41 13990 14023
intro 14024
= 6205 1
spec 33 0 6124
mp 14026 14027 14006
intro 14028
gen 14029
mp 36 14025 14030
intro 14031
+ 42 18
= 14033 1
+ 2766 5
= 14035 1
+ 9605 1
+ 9278 1
+ 17 43
= 14038 14039
spec 9579 17 9580
spec 14040 1 14041
= 14035 13
+ 1 42
= 43 14044
spec 15 17 6124
spec 14045 5 14046
refl 19
law 14048
subst 14043 18 9605 14047 14049
subst 14036 14037 26 14042 14050
= 1 14035
+ 2766 1
+ 42 25
= 14053 14054
spec 9270 5 9271
spec 14055 1 14056
subst 14052 19 20 14057 14049
subst 14034 19 26 14051 14058
gen 14059
gen 14060
gen 14061
mp 30 14032 14062
intro 14063
+ 18 6186
+ 5 6186
+ 17 14066
= 14065 14067
imp 21 14068
all 14069
+ 8 0
+ 5 6205
= 14071 14072
ind 21
= 1494 1
= 18 25
= 1 14002
refl 6205
law 14078
subst 14077 6205 1 14006 14079
refl 8
law 14081
subst 14076 1 6205 14080 14082
add0 8
law 14084
subst 14075 8 14072 14083 14085
mp 14073 14074 14086
+ 2766 6
= 14088 1
s 19
s 14035
= 14091 1
s 20
s 14033
= 14094 1
+ 17 9
+ 42 372
= 14097 43
+ 17 6
= 1 14099
addS 5 1
law 14101
refl 14066
law 14103
subst 14100 14066 9 14102 14104
refl 14096
law 14106
subst 14098 9 14066 14105 14107
= 1 14097
addS 17 8
law 14110
subst 14109 14096 14093 14111 14107
subst 14095 14096 14067 14108 14112
= 14091 6186
refl 14090
law 14115
subst 14114 19 20 6124 14116
subst 14092 14093 14067 14113 14117
addS 18 1
law 14119
subst 14089 14090 14067 14118 14120
intro 14121
gen 14122
mp 14070 14087 14123
gen 14124
gen 14125
mp 24 14064 14126
intro 14127
+ 6186 5
= 14066 14129
imp 14 14130
all 14131
= 6205 2
ind 14
= 14002 1
+ 0 5
= 1 14136
spec 3 1 6124
refl 2
law 14139
subst 14137 2 1 14138 14140
subst 14135 1 2 14141 14006
mp 14133 14134 14142
= 14099 1
= 372 1
s 13
+ 6 17
= 1 14147
spec 11 1 6124
spec 10 5 14149
refl 14129
law 14151
subst 14148 14129 14146 14150 14152
= 372 6186
refl 9
law 14155
subst 14154 8 13 6124 14156
subst 14145 14146 14129 14153 14157
subst 14144 9 14129 14158 14102
intro 14159
gen 14160
mp 14132 14143 14161
gen 14162
mp 16 14128 14163
intro 14164
+ 6 6186
s 14066
= 14166 14167
imp 10 14168
all 14169
+ 6186 0
= 14171 14001
ind 10
+ 6 0
= 14174 1
= 6 6186
subst 14176 1 6205 14080 14018
add0 6186
law 14178
subst 14175 6186 14001 14177 14179
mp 14172 14173 14180
+ 119 6
= 14182 1
s 7
+ 119 5
s 14185
= 14186 1
s 9
s 372
= 14189 6186
refl 14188
law 14191
subst 14190 9 14066 14105 14192
= 14186 6186
refl 14184
law 14195
subst 14194 7 9 6124 14196
subst 14187 14188 14167 14193 14197
addS 6 1
law 14199
subst 14183 14184 14167 14198 14200
intro 14201
gen 14202
mp 14170 14181 14203
gen 14204
mp 12 14165 14205
intro 14206
+ 0 6186
= 14208 6186
imp 3 14209
all 14210
+ 0 0
= 14212 0
ind 3
add0 0
law 14215
mp 14213 14214 14216
+ 0 6
= 14218 1
s 2
s 14136
= 14221 6186
refl 14220
law 14223
subst 14222 2 1 6124 14224
addS 0 1
law 14226
subst 14219 14220 6186 14225 14227
intro 14228
gen 14229
mp 14211 14217 14230
mp 4 14207 14231"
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
