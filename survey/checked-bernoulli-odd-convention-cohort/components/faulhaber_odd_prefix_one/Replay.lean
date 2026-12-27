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
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 4
+ 43 2
v n5
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
* 23 25
s 53
= 52 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 45 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
v n11
* 46 68
s 69
= 52 70
imp 71 8
all 72
imp 73 8
v n12
* 2 70
+ 76 12
= 75 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 74 82
imp 83 8
v n10
s 85
+ 86 2
= 87 45
imp 88 8
all 89
imp 90 8
= 2 0
imp 91 92
+ 45 2
= 94 85
imp 95 8
all 96
imp 97 8
v n8
+ 99 22
v n13
= 100 101
s 1
+ 103 2
= 104 6
imp 105 8
all 106
imp 107 8
+ 13 1
= 12 109
imp 110 8
all 111
imp 112 8
imp 113 8
imp 108 114
imp 115 8
v n18
= 52 117
imp 118 8
all 119
imp 120 8
* 51 22
s 122
= 44 123
imp 124 8
all 125
imp 126 8
* 2 123
+ 128 4
= 25 129
imp 130 8
all 131
imp 132 8
imp 133 8
imp 127 134
imp 135 8
* 51 4
s 137
+ 138 2
s 51
* 140 22
s 141
= 139 142
imp 143 8
all 144
imp 145 8
* 2 142
+ 147 137
= 25 148
imp 149 8
all 150
imp 151 8
imp 152 8
imp 146 153
imp 154 8
imp 136 155
imp 121 156
all 157
all 158
+ 46 2
v n16
s 161
* 162 4
s 163
= 160 164
imp 165 8
all 166
imp 167 8
* 2 164
+ 169 45
= 12 170
imp 171 8
all 172
imp 173 8
imp 174 8
imp 168 175
imp 176 8
imp 177 8
imp 159 178
imp 179 8
imp 180 8
imp 116 181
imp 182 8
imp 183 8
all 184
imp 185 8
imp 186 8
all 187
imp 188 8
= 52 101
imp 190 8
all 191
imp 192 8
imp 193 156
all 194
all 195
+ 26 2
s 68
* 198 4
s 199
= 197 200
imp 201 8
all 202
imp 203 8
* 2 200
+ 205 25
= 12 206
imp 207 8
all 208
imp 209 8
imp 210 8
imp 204 211
imp 212 8
imp 213 8
imp 196 214
imp 215 8
imp 216 8
imp 116 217
imp 218 8
imp 219 8
all 220
imp 221 8
imp 222 8
all 223
imp 224 8
= 52 99
imp 226 8
all 227
imp 228 8
imp 229 156
all 230
all 231
v n6
s 233
* 234 4
s 235
= 24 236
imp 237 8
all 238
imp 239 8
* 2 236
+ 241 22
= 12 242
imp 243 8
all 244
imp 245 8
imp 246 8
imp 240 247
imp 248 8
imp 249 8
imp 232 250
imp 251 8
imp 252 8
imp 116 253
imp 254 8
imp 255 8
all 256
imp 257 8
imp 258 8
all 259
imp 260 8
* 4 2
* 262 25
= 263 12
imp 264 8
imp 261 265
imp 266 8
imp 267 8
imp 225 268
imp 269 8
imp 270 8
imp 189 271
imp 272 8
imp 273 8
imp 102 274
imp 275 8
imp 276 8
all 277
imp 278 8
imp 279 8
all 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 98 288
imp 289 8
imp 93 290
imp 291 8
= 12 262
imp 293 8
imp 292 294
imp 295 8
imp 296 8
imp 84 297
imp 298 8
imp 299 8
all 300
imp 301 8
imp 302 8
all 303
imp 304 8
+ 12 4
s 306
+ 307 2
s 23
* 309 25
s 310
= 308 311
imp 312 8
all 313
imp 314 8
* 2 311
+ 316 306
= 45 317
imp 318 8
all 319
imp 320 8
imp 321 8
imp 315 322
imp 323 8
imp 324 8
imp 305 325
imp 326 8
imp 327 8
imp 67 328
imp 329 8
imp 330 8
all 331
imp 332 8
imp 333 8
all 334
imp 335 8
imp 50 336
all 337
imp 338 8
imp 42 339
imp 340 8
imp 341 8
imp 21 342
imp 343 8
imp 344 8
all 345
imp 346 8
imp 347 8
all 348
imp 349 8
= 197 236
imp 351 8
all 352
imp 353 8
+ 241 25
= 12 355
imp 356 8
all 357
imp 358 8
imp 359 8
imp 354 360
imp 361 8
v n7
= 44 363
imp 364 8
all 365
imp 366 8
* 46 101
s 368
= 52 369
imp 370 8
all 371
imp 372 8
v n14
* 2 369
+ 375 12
= 374 376
imp 377 8
all 378
imp 379 8
imp 380 8
imp 373 381
imp 382 8
s 75
+ 384 2
= 385 45
imp 386 8
all 387
imp 388 8
imp 389 92
= 94 75
imp 391 8
all 392
imp 393 8
v n15
= 100 395
v n20
= 52 397
imp 398 8
all 399
imp 400 8
imp 401 156
all 402
all 403
s 117
* 405 4
s 406
= 160 407
imp 408 8
all 409
imp 410 8
* 2 407
+ 412 45
= 12 413
imp 414 8
all 415
imp 416 8
imp 417 8
imp 411 418
imp 419 8
imp 420 8
imp 404 421
imp 422 8
imp 423 8
imp 116 424
imp 425 8
imp 426 8
all 427
imp 428 8
imp 429 8
all 430
imp 431 8
imp 432 271
imp 433 8
imp 434 8
imp 396 435
imp 436 8
imp 437 8
all 438
imp 439 8
imp 440 8
all 441
imp 442 8
imp 443 8
all 444
imp 445 8
imp 446 8
all 447
imp 448 8
imp 394 449
imp 450 8
imp 390 451
imp 452 8
imp 453 294
imp 454 8
imp 455 8
imp 383 456
imp 457 8
imp 458 8
all 459
imp 460 8
imp 461 8
all 462
imp 463 8
imp 464 325
imp 465 8
imp 466 8
imp 67 467
imp 468 8
imp 469 8
all 470
imp 471 8
imp 472 8
all 473
imp 474 8
imp 367 475
all 476
imp 477 8
imp 362 478
imp 479 8
imp 480 8
imp 21 481
imp 482 8
imp 483 8
all 484
imp 485 8
imp 486 8
all 487
imp 488 8
* 234 99
s 490
= 52 491
imp 492 8
all 493
imp 494 8
v n9
* 2 491
+ 497 12
= 496 498
imp 499 8
all 500
imp 501 8
imp 502 8
imp 495 503
imp 504 8
s 363
+ 506 2
= 507 233
imp 508 8
all 509
imp 510 8
imp 511 92
+ 233 2
= 513 363
imp 514 8
all 515
imp 516 8
+ 496 22
= 518 85
= 52 395
imp 520 8
all 521
imp 522 8
imp 523 156
all 524
all 525
s 101
* 527 4
s 528
= 160 529
imp 530 8
all 531
imp 532 8
* 2 529
+ 534 45
= 12 535
imp 536 8
all 537
imp 538 8
imp 539 8
imp 533 540
imp 541 8
imp 542 8
imp 526 543
imp 544 8
imp 545 8
imp 116 546
imp 547 8
imp 548 8
all 549
imp 550 8
imp 551 8
all 552
imp 553 8
= 52 374
imp 555 8
all 556
imp 557 8
imp 558 156
all 559
all 560
* 384 4
s 562
= 197 563
imp 564 8
all 565
imp 566 8
* 2 563
+ 568 25
= 12 569
imp 570 8
all 571
imp 572 8
imp 573 8
imp 567 574
imp 575 8
imp 576 8
imp 561 577
imp 578 8
imp 579 8
imp 116 580
imp 581 8
imp 582 8
all 583
imp 584 8
imp 585 8
all 586
imp 587 8
imp 588 268
imp 589 8
imp 590 8
imp 554 591
imp 592 8
imp 593 8
imp 519 594
imp 595 8
imp 596 8
all 597
imp 598 8
imp 599 8
all 600
imp 601 8
imp 602 8
all 603
imp 604 8
imp 605 8
all 606
imp 607 8
imp 517 608
imp 609 8
imp 512 610
imp 611 8
imp 612 294
imp 613 8
imp 614 8
imp 505 615
imp 616 8
imp 617 8
all 618
imp 619 8
imp 620 8
all 621
imp 622 8
+ 4 2
= 12 624
imp 625 8
imp 623 626
imp 627 8
imp 628 8
imp 489 629
imp 630 8
imp 631 8
all 632
imp 633 8
imp 634 8
all 635
imp 636 8
imp 350 637
all 638
all 639
all 640
all 641
all 642
= 24 6
imp 644 8
all 645
imp 646 8
+ 13 22
= 12 648
imp 649 8
all 650
imp 651 8
imp 652 8
imp 647 653
imp 654 8
= 44 0
imp 656 8
all 657
imp 658 8
* 46 85
s 660
= 52 661
imp 662 8
all 663
imp 664 8
* 2 661
+ 666 12
= 68 667
imp 668 8
all 669
imp 670 8
imp 671 8
imp 665 672
imp 673 8
s 496
+ 675 2
= 676 45
imp 677 8
all 678
imp 679 8
imp 680 92
= 94 496
imp 682 8
all 683
imp 684 8
= 100 75
v n17
= 52 687
imp 688 8
all 689
imp 690 8
imp 691 156
all 692
all 693
s 395
* 695 4
s 696
= 160 697
imp 698 8
all 699
imp 700 8
* 2 697
+ 702 45
= 12 703
imp 704 8
all 705
imp 706 8
imp 707 8
imp 701 708
imp 709 8
imp 710 8
imp 694 711
imp 712 8
imp 713 8
imp 116 714
imp 715 8
imp 716 8
all 717
imp 718 8
imp 719 8
all 720
imp 721 8
imp 722 271
imp 723 8
imp 724 8
imp 686 725
imp 726 8
imp 727 8
all 728
imp 729 8
imp 730 8
all 731
imp 732 8
imp 733 8
all 734
imp 735 8
imp 736 8
all 737
imp 738 8
imp 685 739
imp 740 8
imp 681 741
imp 742 8
imp 743 294
imp 744 8
imp 745 8
imp 674 746
imp 747 8
imp 748 8
all 749
imp 750 8
imp 751 8
all 752
imp 753 8
imp 754 325
imp 755 8
imp 756 8
imp 67 757
imp 758 8
imp 759 8
all 760
imp 761 8
imp 762 8
all 763
imp 764 8
imp 659 765
all 766
imp 767 8
imp 655 768
imp 769 8
imp 770 8
imp 21 771
imp 772 8
imp 773 8
all 774
imp 775 8
imp 776 8
all 777
imp 778 8
imp 779 92
all 780
all 781
all 782
all 783
= 160 363
imp 785 8
all 786
imp 787 8
= 52 496
imp 789 8
all 790
imp 791 8
* 51 75
s 793
= 44 794
imp 795 8
all 796
imp 797 8
* 2 794
+ 799 4
= 101 800
imp 801 8
all 802
imp 803 8
imp 804 8
imp 798 805
imp 806 8
* 26 117
s 808
= 52 809
imp 810 8
all 811
imp 812 8
v n19
* 2 809
+ 815 12
= 814 816
imp 817 8
all 818
imp 819 8
imp 820 8
imp 813 821
imp 822 8
* 26 161
s 824
= 44 825
imp 826 8
all 827
imp 828 8
* 2 825
+ 830 4
= 687 831
imp 832 8
all 833
imp 834 8
imp 835 8
imp 829 836
imp 837 8
+ 2 2
= 25 839
imp 840 8
all 841
imp 842 8
= 12 4
imp 843 844
imp 843 8
= 12 2
imp 846 847
imp 848 8
imp 845 849
imp 850 8
imp 851 8
imp 838 852
imp 853 8
imp 854 8
imp 823 855
imp 856 8
imp 857 8
all 858
imp 859 8
imp 860 8
all 861
imp 862 8
imp 807 863
imp 792 864
all 865
all 866
* 51 85
s 868
= 44 869
imp 870 8
all 871
imp 872 8
* 2 869
+ 874 4
= 68 875
imp 876 8
all 877
imp 878 8
imp 879 8
imp 873 880
imp 881 8
= 52 825
imp 883 8
all 884
imp 885 8
+ 830 12
= 687 887
imp 888 8
all 889
imp 890 8
imp 891 8
imp 886 892
imp 893 8
= 44 809
imp 895 8
all 896
imp 897 8
+ 815 4
= 814 899
imp 900 8
all 901
imp 902 8
imp 903 8
imp 898 904
imp 905 8
imp 906 852
imp 907 8
imp 908 8
imp 894 909
imp 910 8
imp 911 8
all 912
imp 913 8
imp 914 8
all 915
imp 916 8
imp 882 917
imp 792 918
all 919
all 920
* 506 161
s 922
= 52 923
imp 924 8
all 925
imp 926 8
* 2 923
+ 928 12
= 687 929
imp 930 8
all 931
imp 932 8
imp 933 8
imp 927 934
imp 935 8
s 99
+ 937 2
= 938 363
imp 939 8
all 940
imp 941 8
imp 942 92
+ 363 2
= 944 99
imp 945 8
all 946
imp 947 8
+ 85 22
= 949 68
= 52 161
imp 951 8
all 952
imp 953 8
imp 954 156
all 955
all 956
s 374
* 958 4
s 959
= 160 960
imp 961 8
all 962
imp 963 8
* 2 960
+ 965 45
= 12 966
imp 967 8
all 968
imp 969 8
imp 970 8
imp 964 971
imp 972 8
imp 973 8
imp 957 974
imp 975 8
imp 976 8
imp 116 977
imp 978 8
imp 979 8
all 980
imp 981 8
imp 982 8
all 983
imp 984 8
= 197 529
imp 986 8
all 987
imp 988 8
+ 534 25
= 12 990
imp 991 8
all 992
imp 993 8
imp 994 8
imp 989 995
imp 996 8
imp 997 8
imp 526 998
imp 999 8
imp 1000 8
imp 116 1001
imp 1002 8
imp 1003 8
all 1004
imp 1005 8
imp 1006 8
all 1007
imp 1008 8
imp 1009 268
imp 1010 8
imp 1011 8
imp 985 1012
imp 1013 8
imp 1014 8
imp 950 1015
imp 1016 8
imp 1017 8
all 1018
imp 1019 8
imp 1020 8
all 1021
imp 1022 8
imp 1023 8
all 1024
imp 1025 8
imp 1026 8
all 1027
imp 1028 8
imp 948 1029
imp 1030 8
imp 943 1031
imp 1032 8
= 45 262
imp 1034 8
imp 1033 1035
imp 1036 8
imp 1037 8
imp 936 1038
imp 1039 8
imp 1040 8
all 1041
imp 1042 8
imp 1043 8
all 1044
imp 1045 8
* 506 374
s 1047
= 52 1048
imp 1049 8
all 1050
imp 1051 8
* 2 1048
+ 1053 12
= 395 1054
imp 1055 8
all 1056
imp 1057 8
imp 1058 8
imp 1052 1059
imp 1060 8
= 25 262
imp 1062 8
imp 1033 1063
imp 1064 8
imp 1065 8
imp 1061 1066
imp 1067 8
imp 1068 8
all 1069
imp 1070 8
imp 1071 8
all 1072
imp 1073 8
* 506 75
s 1075
= 52 1076
imp 1077 8
all 1078
imp 1079 8
* 2 1076
+ 1081 12
= 101 1082
imp 1083 8
all 1084
imp 1085 8
imp 1086 8
imp 1080 1087
imp 1088 8
= 22 262
imp 1090 8
imp 1033 1091
imp 1092 8
imp 1093 8
imp 1089 1094
imp 1095 8
imp 1096 8
all 1097
imp 1098 8
imp 1099 8
all 1100
imp 1101 8
* 506 85
s 1103
= 52 1104
imp 1105 8
all 1106
imp 1107 8
* 2 1104
+ 1109 12
= 68 1110
imp 1111 8
all 1112
imp 1113 8
imp 1114 8
imp 1108 1115
imp 1116 8
imp 1033 294
imp 1118 8
imp 1119 8
imp 1117 1120
imp 1121 8
imp 1122 8
all 1123
imp 1124 8
imp 1125 8
all 1126
imp 1127 8
= 45 839
imp 1129 8
all 1130
imp 1131 8
imp 1132 8
= 44 1048
imp 1134 8
all 1135
imp 1136 8
+ 1053 4
= 395 1138
imp 1139 8
all 1140
imp 1141 8
imp 1142 8
imp 1137 1143
imp 1144 8
= 4 2
imp 1145 1146
imp 936 1147
all 1148
all 1149
imp 1133 1150
+ 22 2
+ 306 0
= 1152 1153
imp 1151 1154
imp 1128 1155
imp 1102 1156
imp 1074 1157
imp 1046 1158
imp 921 1159
imp 867 1160
imp 788 1161
all 1162
all 1163
all 1164
all 1165
all 1166
all 1167
all 1168
all 1169
all 1170
all 1171
all 1172
all 1173
all 1174
all 1175
all 1176
= 3 233
imp 1178 8
all 1179
imp 1180 8
* 51 68
s 1182
= 44 1183
imp 1184 8
all 1185
imp 1186 8
* 2 1183
+ 1188 4
= 75 1189
imp 1190 8
all 1191
imp 1192 8
imp 1193 8
imp 1187 1194
imp 1195 8
* 26 687
s 1197
= 52 1198
imp 1199 8
all 1200
imp 1201 8
* 2 1198
+ 1203 12
= 117 1204
imp 1205 8
all 1206
imp 1207 8
imp 1208 8
imp 1202 1209
imp 1210 8
* 26 395
s 1212
= 44 1213
imp 1214 8
all 1215
imp 1216 8
* 2 1213
+ 1218 4
= 161 1219
imp 1220 8
all 1221
imp 1222 8
imp 1223 8
imp 1217 1224
imp 1225 8
imp 1226 852
imp 1227 8
imp 1228 8
imp 1211 1229
imp 1230 8
imp 1231 8
all 1232
imp 1233 8
imp 1234 8
all 1235
imp 1236 8
imp 1196 1237
imp 229 1238
all 1239
all 1240
* 51 496
s 1242
= 44 1243
imp 1244 8
all 1245
imp 1246 8
* 2 1243
+ 1248 4
= 85 1249
imp 1250 8
all 1251
imp 1252 8
imp 1253 8
imp 1247 1254
imp 1255 8
= 52 1213
imp 1257 8
all 1258
imp 1259 8
+ 1218 12
= 161 1261
imp 1262 8
all 1263
imp 1264 8
imp 1265 8
imp 1260 1266
imp 1267 8
= 44 1198
imp 1269 8
all 1270
imp 1271 8
+ 1203 4
= 117 1273
imp 1274 8
all 1275
imp 1276 8
imp 1277 8
imp 1272 1278
imp 1279 8
imp 1280 852
imp 1281 8
imp 1282 8
imp 1268 1283
imp 1284 8
imp 1285 8
all 1286
imp 1287 8
imp 1288 8
all 1289
imp 1290 8
imp 1256 1291
imp 229 1292
all 1293
all 1294
+ 234 2
* 103 4
s 1297
= 1296 1298
imp 1299 8
all 1300
imp 1301 8
* 2 1298
+ 1303 233
= 12 1304
imp 1305 8
all 1306
imp 1307 8
imp 1308 8
imp 1302 1309
imp 1310 8
= 44 1
imp 1312 8
all 1313
imp 1314 8
* 46 397
s 1316
= 52 1317
imp 1318 8
all 1319
imp 1320 8
v n21
* 2 1317
+ 1323 12
= 1322 1324
imp 1325 8
all 1326
imp 1327 8
imp 1328 8
imp 1321 1329
imp 1330 8
imp 1331 456
imp 1332 8
imp 1333 8
all 1334
imp 1335 8
imp 1336 8
all 1337
imp 1338 8
imp 1339 325
imp 1340 8
imp 1341 8
imp 67 1342
imp 1343 8
imp 1344 8
all 1345
imp 1346 8
imp 1347 8
all 1348
imp 1349 8
imp 1315 1350
all 1351
imp 1352 8
imp 1311 1353
imp 1354 8
imp 1355 8
imp 21 1356
imp 1357 8
imp 1358 8
all 1359
imp 1360 8
imp 1361 8
all 1362
imp 1363 8
= 160 1298
imp 1365 8
all 1366
imp 1367 8
+ 1303 45
= 12 1369
imp 1370 8
all 1371
imp 1372 8
imp 1373 8
imp 1368 1374
imp 1375 8
* 46 117
s 1377
= 52 1378
imp 1379 8
all 1380
imp 1381 8
* 2 1378
+ 1383 12
= 814 1384
imp 1385 8
all 1386
imp 1387 8
imp 1388 8
imp 1382 1389
imp 1390 8
imp 1391 456
imp 1392 8
imp 1393 8
all 1394
imp 1395 8
imp 1396 8
all 1397
imp 1398 8
imp 1399 325
imp 1400 8
imp 1401 8
imp 67 1402
imp 1403 8
imp 1404 8
all 1405
imp 1406 8
imp 1407 8
all 1408
imp 1409 8
imp 1315 1410
all 1411
imp 1412 8
imp 1376 1413
imp 1414 8
imp 1415 8
imp 21 1416
imp 1417 8
imp 1418 8
all 1419
imp 1420 8
imp 1421 8
all 1422
imp 1423 8
= 197 1298
imp 1425 8
all 1426
imp 1427 8
+ 1303 25
= 12 1429
imp 1430 8
all 1431
imp 1432 8
imp 1433 8
imp 1428 1434
imp 1435 8
* 46 161
s 1437
= 52 1438
imp 1439 8
all 1440
imp 1441 8
* 2 1438
+ 1443 12
= 687 1444
imp 1445 8
all 1446
imp 1447 8
imp 1448 8
imp 1442 1449
imp 1450 8
imp 1451 456
imp 1452 8
imp 1453 8
all 1454
imp 1455 8
imp 1456 8
all 1457
imp 1458 8
imp 1459 325
imp 1460 8
imp 1461 8
imp 67 1462
imp 1463 8
imp 1464 8
all 1465
imp 1466 8
imp 1467 8
all 1468
imp 1469 8
imp 1315 1470
all 1471
imp 1472 8
imp 1436 1473
imp 1474 8
imp 1475 8
imp 21 1476
imp 1477 8
imp 1478 8
all 1479
imp 1480 8
imp 1481 8
all 1482
imp 1483 8
= 24 1298
imp 1485 8
all 1486
imp 1487 8
+ 1303 22
= 12 1489
imp 1490 8
all 1491
imp 1492 8
imp 1493 8
imp 1488 1494
imp 1495 8
* 46 374
s 1497
= 52 1498
imp 1499 8
all 1500
imp 1501 8
* 2 1498
+ 1503 12
= 395 1504
imp 1505 8
all 1506
imp 1507 8
imp 1508 8
imp 1502 1509
imp 1510 8
imp 1511 456
imp 1512 8
imp 1513 8
all 1514
imp 1515 8
imp 1516 8
all 1517
imp 1518 8
imp 1519 325
imp 1520 8
imp 1521 8
imp 67 1522
imp 1523 8
imp 1524 8
all 1525
imp 1526 8
imp 1527 8
all 1528
imp 1529 8
imp 1315 1530
all 1531
imp 1532 8
imp 1496 1533
imp 1534 8
imp 1535 8
imp 21 1536
imp 1537 8
imp 1538 8
all 1539
imp 1540 8
imp 1541 8
all 1542
imp 1543 8
imp 1544 1154
imp 1484 1545
imp 1424 1546
imp 1364 1547
imp 1295 1548
imp 1241 1549
imp 1181 1550
all 1551
all 1552
all 1553
all 1554
all 1555
all 1556
all 1557
all 1558
all 1559
all 1560
all 1561
all 1562
all 1563
all 1564
imp 1177 1565
imp 784 1566
imp 643 1567"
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
= 2 5
bot
imp 31 32
all 33
imp 34 32
all 35
v n3
+ 37 1
= 38 17
imp 39 32
all 40
imp 41 32
= 25 5
imp 43 32
all 44
imp 45 32
= 38 5
imp 47 32
all 48
imp 49 32
imp 46 50
imp 42 51
all 52
all 53
all 54
s 17
+ 56 1
= 57 6
imp 58 32
all 59
imp 60 32
imp 46 61
all 62
all 63
s 0
+ 65 1
* 65 5
s 67
= 66 68
imp 69 32
all 70
imp 71 32
* 1 68
+ 73 0
= 17 74
imp 75 32
all 76
imp 77 32
imp 78 32
imp 72 79
imp 80 32
s 37
+ 82 1
v n4
s 84
s 85
* 86 5
s 87
= 83 88
imp 89 32
all 90
imp 91 32
* 1 88
+ 93 37
= 17 94
imp 95 32
all 96
imp 97 32
imp 98 32
imp 92 99
imp 100 32
v n5
s 102
= 7 103
imp 104 32
all 105
imp 106 32
* 82 84
s 108
= 57 109
imp 110 32
all 111
imp 112 32
* 1 109
+ 114 17
= 102 115
imp 116 32
all 117
imp 118 32
imp 119 32
imp 113 120
imp 121 32
v n11
* 103 123
s 124
= 57 125
imp 126 32
all 127
imp 128 32
v n12
* 1 125
+ 131 17
= 130 132
imp 133 32
all 134
imp 135 32
imp 136 32
imp 129 137
imp 138 32
v n10
s 140
+ 141 1
= 142 102
imp 143 32
all 144
imp 145 32
= 1 0
imp 146 147
+ 102 1
= 149 140
imp 150 32
all 151
imp 152 32
v n8
+ 154 37
v n13
= 155 156
s 65
+ 158 1
= 159 68
imp 160 32
all 161
imp 162 32
+ 73 65
= 17 164
imp 165 32
all 166
imp 167 32
imp 168 32
imp 163 169
imp 170 32
v n18
= 57 172
imp 173 32
all 174
imp 175 32
* 56 37
s 177
= 7 178
imp 179 32
all 180
imp 181 32
* 1 178
+ 183 5
= 84 184
imp 185 32
all 186
imp 187 32
imp 188 32
imp 182 189
imp 190 32
* 56 5
s 192
+ 193 1
s 56
* 195 37
s 196
= 194 197
imp 198 32
all 199
imp 200 32
* 1 197
+ 202 192
= 84 203
imp 204 32
all 205
imp 206 32
imp 207 32
imp 201 208
imp 209 32
imp 191 210
imp 176 211
all 212
all 213
+ 103 1
v n16
s 216
* 217 5
s 218
= 215 219
imp 220 32
all 221
imp 222 32
* 1 219
+ 224 102
= 17 225
imp 226 32
all 227
imp 228 32
imp 229 32
imp 223 230
imp 231 32
imp 232 32
imp 214 233
imp 234 32
imp 235 32
imp 171 236
imp 237 32
imp 238 32
all 239
imp 240 32
imp 241 32
all 242
imp 243 32
= 57 156
imp 245 32
all 246
imp 247 32
imp 248 211
all 249
all 250
+ 85 1
s 123
* 253 5
s 254
= 252 255
imp 256 32
all 257
imp 258 32
* 1 255
+ 260 84
= 17 261
imp 262 32
all 263
imp 264 32
imp 265 32
imp 259 266
imp 267 32
imp 268 32
imp 251 269
imp 270 32
imp 271 32
imp 171 272
imp 273 32
imp 274 32
all 275
imp 276 32
imp 277 32
all 278
imp 279 32
= 57 154
imp 281 32
all 282
imp 283 32
imp 284 211
all 285
all 286
v n6
s 288
* 289 5
s 290
= 83 291
imp 292 32
all 293
imp 294 32
* 1 291
+ 296 37
= 17 297
imp 298 32
all 299
imp 300 32
imp 301 32
imp 295 302
imp 303 32
imp 304 32
imp 287 305
imp 306 32
imp 307 32
imp 171 308
imp 309 32
imp 310 32
all 311
imp 312 32
imp 313 32
all 314
imp 315 32
* 5 1
* 317 84
= 318 17
imp 319 32
imp 316 320
imp 321 32
imp 322 32
imp 280 323
imp 324 32
imp 325 32
imp 244 326
imp 327 32
imp 328 32
imp 157 329
imp 330 32
imp 331 32
all 332
imp 333 32
imp 334 32
all 335
imp 336 32
imp 337 32
all 338
imp 339 32
imp 340 32
all 341
imp 342 32
imp 153 343
imp 344 32
imp 148 345
imp 346 32
= 17 317
imp 348 32
imp 347 349
imp 350 32
imp 351 32
imp 139 352
imp 353 32
imp 354 32
all 355
imp 356 32
imp 357 32
all 358
imp 359 32
s 18
+ 361 1
s 82
* 363 84
s 364
= 362 365
imp 366 32
all 367
imp 368 32
* 1 365
+ 370 18
= 102 371
imp 372 32
all 373
imp 374 32
imp 375 32
imp 369 376
imp 377 32
imp 378 32
imp 360 379
imp 380 32
imp 381 32
imp 122 382
imp 383 32
imp 384 32
all 385
imp 386 32
imp 387 32
all 388
imp 389 32
imp 107 390
all 391
imp 392 32
imp 101 393
imp 394 32
imp 395 32
imp 81 396
imp 397 32
imp 398 32
all 399
imp 400 32
imp 401 32
all 402
imp 403 32
= 252 291
imp 405 32
all 406
imp 407 32
+ 296 84
= 17 409
imp 410 32
all 411
imp 412 32
imp 413 32
imp 408 414
imp 415 32
v n7
= 7 417
imp 418 32
all 419
imp 420 32
* 103 156
s 422
= 57 423
imp 424 32
all 425
imp 426 32
v n14
* 1 423
+ 429 17
= 428 430
imp 431 32
all 432
imp 433 32
imp 434 32
imp 427 435
imp 436 32
s 130
+ 438 1
= 439 102
imp 440 32
all 441
imp 442 32
imp 443 147
= 149 130
imp 445 32
all 446
imp 447 32
v n15
= 155 449
v n20
= 57 451
imp 452 32
all 453
imp 454 32
imp 455 211
all 456
all 457
s 172
* 459 5
s 460
= 215 461
imp 462 32
all 463
imp 464 32
* 1 461
+ 466 102
= 17 467
imp 468 32
all 469
imp 470 32
imp 471 32
imp 465 472
imp 473 32
imp 474 32
imp 458 475
imp 476 32
imp 477 32
imp 171 478
imp 479 32
imp 480 32
all 481
imp 482 32
imp 483 32
all 484
imp 485 32
imp 486 326
imp 487 32
imp 488 32
imp 450 489
imp 490 32
imp 491 32
all 492
imp 493 32
imp 494 32
all 495
imp 496 32
imp 497 32
all 498
imp 499 32
imp 500 32
all 501
imp 502 32
imp 448 503
imp 504 32
imp 444 505
imp 506 32
imp 507 349
imp 508 32
imp 509 32
imp 437 510
imp 511 32
imp 512 32
all 513
imp 514 32
imp 515 32
all 516
imp 517 32
imp 518 379
imp 519 32
imp 520 32
imp 122 521
imp 522 32
imp 523 32
all 524
imp 525 32
imp 526 32
all 527
imp 528 32
imp 421 529
all 530
imp 531 32
imp 416 532
imp 533 32
imp 534 32
imp 81 535
imp 536 32
imp 537 32
all 538
imp 539 32
imp 540 32
all 541
imp 542 32
* 289 154
s 544
= 57 545
imp 546 32
all 547
imp 548 32
v n9
* 1 545
+ 551 17
= 550 552
imp 553 32
all 554
imp 555 32
imp 556 32
imp 549 557
imp 558 32
s 417
+ 560 1
= 561 288
imp 562 32
all 563
imp 564 32
imp 565 147
+ 288 1
= 567 417
imp 568 32
all 569
imp 570 32
+ 550 37
= 572 140
= 57 449
imp 574 32
all 575
imp 576 32
imp 577 211
all 578
all 579
s 156
* 581 5
s 582
= 215 583
imp 584 32
all 585
imp 586 32
* 1 583
+ 588 102
= 17 589
imp 590 32
all 591
imp 592 32
imp 593 32
imp 587 594
imp 595 32
imp 596 32
imp 580 597
imp 598 32
imp 599 32
imp 171 600
imp 601 32
imp 602 32
all 603
imp 604 32
imp 605 32
all 606
imp 607 32
= 57 428
imp 609 32
all 610
imp 611 32
imp 612 211
all 613
all 614
* 438 5
s 616
= 252 617
imp 618 32
all 619
imp 620 32
* 1 617
+ 622 84
= 17 623
imp 624 32
all 625
imp 626 32
imp 627 32
imp 621 628
imp 629 32
imp 630 32
imp 615 631
imp 632 32
imp 633 32
imp 171 634
imp 635 32
imp 636 32
all 637
imp 638 32
imp 639 32
all 640
imp 641 32
imp 642 323
imp 643 32
imp 644 32
imp 608 645
imp 646 32
imp 647 32
imp 573 648
imp 649 32
imp 650 32
all 651
imp 652 32
imp 653 32
all 654
imp 655 32
imp 656 32
all 657
imp 658 32
imp 659 32
all 660
imp 661 32
imp 571 662
imp 663 32
imp 566 664
imp 665 32
imp 666 349
imp 667 32
imp 668 32
imp 559 669
imp 670 32
imp 671 32
all 672
imp 673 32
imp 674 32
all 675
imp 676 32
= 17 8
imp 678 32
imp 677 679
imp 680 32
imp 681 32
imp 543 682
imp 683 32
imp 684 32
all 685
imp 686 32
imp 687 32
all 688
imp 689 32
imp 404 690
all 691
all 692
all 693
all 694
all 695
imp 696 696
= 83 68
imp 698 32
all 699
imp 700 32
+ 73 37
= 17 702
imp 703 32
all 704
imp 705 32
imp 706 32
imp 701 707
imp 708 32
= 7 0
imp 710 32
all 711
imp 712 32
* 103 140
s 714
= 57 715
imp 716 32
all 717
imp 718 32
* 1 715
+ 720 17
= 123 721
imp 722 32
all 723
imp 724 32
imp 725 32
imp 719 726
imp 727 32
s 550
+ 729 1
= 730 102
imp 731 32
all 732
imp 733 32
imp 734 147
= 149 550
imp 736 32
all 737
imp 738 32
= 155 130
v n17
= 57 741
imp 742 32
all 743
imp 744 32
imp 745 211
all 746
all 747
s 449
* 749 5
s 750
= 215 751
imp 752 32
all 753
imp 754 32
* 1 751
+ 756 102
= 17 757
imp 758 32
all 759
imp 760 32
imp 761 32
imp 755 762
imp 763 32
imp 764 32
imp 748 765
imp 766 32
imp 767 32
imp 171 768
imp 769 32
imp 770 32
all 771
imp 772 32
imp 773 32
all 774
imp 775 32
imp 776 326
imp 777 32
imp 778 32
imp 740 779
imp 780 32
imp 781 32
all 782
imp 783 32
imp 784 32
all 785
imp 786 32
imp 787 32
all 788
imp 789 32
imp 790 32
all 791
imp 792 32
imp 739 793
imp 794 32
imp 735 795
imp 796 32
imp 797 349
imp 798 32
imp 799 32
imp 728 800
imp 801 32
imp 802 32
all 803
imp 804 32
imp 805 32
all 806
imp 807 32
imp 808 379
imp 809 32
imp 810 32
imp 122 811
imp 812 32
imp 813 32
all 814
imp 815 32
imp 816 32
all 817
imp 818 32
imp 713 819
all 820
imp 821 32
imp 709 822
imp 823 32
imp 824 32
imp 81 825
imp 826 32
imp 827 32
all 828
imp 829 32
imp 830 32
all 831
imp 832 32
imp 833 147
all 834
all 835
all 836
all 837
imp 838 838
= 215 417
imp 840 32
all 841
imp 842 32
= 57 550
imp 844 32
all 845
imp 846 32
* 56 130
s 848
= 7 849
imp 850 32
all 851
imp 852 32
* 1 849
+ 854 5
= 156 855
imp 856 32
all 857
imp 858 32
imp 859 32
imp 853 860
imp 861 32
* 85 172
s 863
= 57 864
imp 865 32
all 866
imp 867 32
v n19
* 1 864
+ 870 17
= 869 871
imp 872 32
all 873
imp 874 32
imp 875 32
imp 868 876
imp 877 32
* 85 216
s 879
= 7 880
imp 881 32
all 882
imp 883 32
* 1 880
+ 885 5
= 741 886
imp 887 32
all 888
imp 889 32
imp 890 32
imp 884 891
imp 892 32
+ 1 1
= 84 894
imp 895 32
all 896
imp 897 32
= 17 5
imp 898 899
imp 898 32
= 17 1
imp 901 902
imp 903 32
imp 900 904
imp 905 32
imp 906 32
imp 893 907
imp 908 32
imp 909 32
imp 878 910
imp 911 32
imp 912 32
all 913
imp 914 32
imp 915 32
all 916
imp 917 32
imp 862 918
imp 847 919
all 920
all 921
* 56 140
s 923
= 7 924
imp 925 32
all 926
imp 927 32
* 1 924
+ 929 5
= 123 930
imp 931 32
all 932
imp 933 32
imp 934 32
imp 928 935
imp 936 32
= 57 880
imp 938 32
all 939
imp 940 32
+ 885 17
= 741 942
imp 943 32
all 944
imp 945 32
imp 946 32
imp 941 947
imp 948 32
= 7 864
imp 950 32
all 951
imp 952 32
+ 870 5
= 869 954
imp 955 32
all 956
imp 957 32
imp 958 32
imp 953 959
imp 960 32
imp 961 907
imp 962 32
imp 963 32
imp 949 964
imp 965 32
imp 966 32
all 967
imp 968 32
imp 969 32
all 970
imp 971 32
imp 937 972
imp 847 973
all 974
all 975
* 560 216
s 977
= 57 978
imp 979 32
all 980
imp 981 32
* 1 978
+ 983 17
= 741 984
imp 985 32
all 986
imp 987 32
imp 988 32
imp 982 989
imp 990 32
s 154
+ 992 1
= 993 417
imp 994 32
all 995
imp 996 32
imp 997 147
+ 417 1
= 999 154
imp 1000 32
all 1001
imp 1002 32
+ 140 37
= 1004 123
= 57 216
imp 1006 32
all 1007
imp 1008 32
imp 1009 211
all 1010
all 1011
s 428
* 1013 5
s 1014
= 215 1015
imp 1016 32
all 1017
imp 1018 32
* 1 1015
+ 1020 102
= 17 1021
imp 1022 32
all 1023
imp 1024 32
imp 1025 32
imp 1019 1026
imp 1027 32
imp 1028 32
imp 1012 1029
imp 1030 32
imp 1031 32
imp 171 1032
imp 1033 32
imp 1034 32
all 1035
imp 1036 32
imp 1037 32
all 1038
imp 1039 32
= 252 583
imp 1041 32
all 1042
imp 1043 32
+ 588 84
= 17 1045
imp 1046 32
all 1047
imp 1048 32
imp 1049 32
imp 1044 1050
imp 1051 32
imp 1052 32
imp 580 1053
imp 1054 32
imp 1055 32
imp 171 1056
imp 1057 32
imp 1058 32
all 1059
imp 1060 32
imp 1061 32
all 1062
imp 1063 32
imp 1064 323
imp 1065 32
imp 1066 32
imp 1040 1067
imp 1068 32
imp 1069 32
imp 1005 1070
imp 1071 32
imp 1072 32
all 1073
imp 1074 32
imp 1075 32
all 1076
imp 1077 32
imp 1078 32
all 1079
imp 1080 32
imp 1081 32
all 1082
imp 1083 32
imp 1003 1084
imp 1085 32
imp 998 1086
imp 1087 32
= 102 317
imp 1089 32
imp 1088 1090
imp 1091 32
imp 1092 32
imp 991 1093
imp 1094 32
imp 1095 32
all 1096
imp 1097 32
imp 1098 32
all 1099
imp 1100 32
* 560 428
s 1102
= 57 1103
imp 1104 32
all 1105
imp 1106 32
* 1 1103
+ 1108 17
= 449 1109
imp 1110 32
all 1111
imp 1112 32
imp 1113 32
imp 1107 1114
imp 1115 32
= 84 317
imp 1117 32
imp 1088 1118
imp 1119 32
imp 1120 32
imp 1116 1121
imp 1122 32
imp 1123 32
all 1124
imp 1125 32
imp 1126 32
all 1127
imp 1128 32
* 560 130
s 1130
= 57 1131
imp 1132 32
all 1133
imp 1134 32
* 1 1131
+ 1136 17
= 156 1137
imp 1138 32
all 1139
imp 1140 32
imp 1141 32
imp 1135 1142
imp 1143 32
= 37 317
imp 1145 32
imp 1088 1146
imp 1147 32
imp 1148 32
imp 1144 1149
imp 1150 32
imp 1151 32
all 1152
imp 1153 32
imp 1154 32
all 1155
imp 1156 32
* 560 140
s 1158
= 57 1159
imp 1160 32
all 1161
imp 1162 32
* 1 1159
+ 1164 17
= 123 1165
imp 1166 32
all 1167
imp 1168 32
imp 1169 32
imp 1163 1170
imp 1171 32
imp 1088 349
imp 1173 32
imp 1174 32
imp 1172 1175
imp 1176 32
imp 1177 32
all 1178
imp 1179 32
imp 1180 32
all 1181
imp 1182 32
= 102 894
imp 1184 32
all 1185
imp 1186 32
imp 1187 32
= 7 1103
imp 1189 32
all 1190
imp 1191 32
+ 1108 5
= 449 1193
imp 1194 32
all 1195
imp 1196 32
imp 1197 32
imp 1192 1198
imp 1199 32
= 5 1
imp 1200 1201
imp 991 1202
all 1203
all 1204
imp 1188 1205
+ 18 0
= 38 1207
imp 1206 1208
imp 1183 1209
imp 1157 1210
imp 1129 1211
imp 1101 1212
imp 976 1213
imp 922 1214
imp 843 1215
all 1216
all 1217
all 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
all 1226
all 1227
all 1228
all 1229
all 1230
imp 1231 1231
= 66 6
imp 1233 32
all 1234
imp 1235 32
all 1236
= 252 68
imp 1238 32
all 1239
imp 1240 32
+ 73 84
= 17 1242
imp 1243 32
all 1244
imp 1245 32
imp 1246 32
imp 1241 1247
imp 1248 32
v n22
* 103 1250
s 1251
= 57 1252
imp 1253 32
all 1254
imp 1255 32
v n23
* 1 1252
+ 1258 17
= 1257 1259
imp 1260 32
all 1261
imp 1262 32
imp 1263 32
imp 1256 1264
imp 1265 32
+ 1013 1
= 1267 102
imp 1268 32
all 1269
imp 1270 32
imp 1271 147
= 149 428
imp 1273 32
all 1274
imp 1275 32
= 155 741
= 57 1250
imp 1278 32
all 1279
imp 1280 32
imp 1281 211
all 1282
all 1283
s 451
* 1285 5
s 1286
= 215 1287
imp 1288 32
all 1289
imp 1290 32
* 1 1287
+ 1292 102
= 17 1293
imp 1294 32
all 1295
imp 1296 32
imp 1297 32
imp 1291 1298
imp 1299 32
imp 1300 32
imp 1284 1301
imp 1302 32
imp 1303 32
imp 171 1304
imp 1305 32
imp 1306 32
all 1307
imp 1308 32
imp 1309 32
all 1310
imp 1311 32
imp 1312 326
imp 1313 32
imp 1314 32
imp 1277 1315
imp 1316 32
imp 1317 32
all 1318
imp 1319 32
imp 1320 32
all 1321
imp 1322 32
imp 1323 32
all 1324
imp 1325 32
imp 1326 32
all 1327
imp 1328 32
imp 1276 1329
imp 1330 32
imp 1272 1331
imp 1332 32
imp 1333 349
imp 1334 32
imp 1335 32
imp 1266 1336
imp 1337 32
imp 1338 32
all 1339
imp 1340 32
imp 1341 32
all 1342
imp 1343 32
imp 1344 379
imp 1345 32
imp 1346 32
imp 122 1347
imp 1348 32
imp 1349 32
all 1350
imp 1351 32
imp 1352 32
all 1353
imp 1354 32
imp 713 1355
all 1356
imp 1357 32
imp 1249 1358
imp 1359 32
imp 1360 32
imp 81 1361
imp 1362 32
imp 1363 32
all 1364
imp 1365 32
imp 1366 32
all 1367
imp 1368 32
* 65 741
s 1370
= 57 1371
imp 1372 32
all 1373
imp 1374 32
* 1 1371
+ 1376 17
= 172 1377
imp 1378 32
all 1379
imp 1380 32
imp 1381 32
imp 1375 1382
imp 1383 32
= 730 0
imp 1385 32
all 1386
imp 1387 32
imp 1388 147
= 2 550
imp 1390 32
all 1391
imp 1392 32
+ 0 37
= 1394 130
= 57 0
imp 1396 32
all 1397
imp 1398 32
imp 1399 211
all 1400
all 1401
imp 1249 32
imp 1402 1403
imp 1404 32
imp 1405 32
imp 171 1406
imp 1407 32
imp 1408 32
all 1409
imp 1410 32
imp 1411 32
all 1412
imp 1413 32
imp 1414 323
imp 1415 32
imp 1416 32
imp 776 1417
imp 1418 32
imp 1419 32
imp 1395 1420
imp 1421 32
imp 1422 32
all 1423
imp 1424 32
imp 1425 32
all 1426
imp 1427 32
imp 1428 32
all 1429
imp 1430 32
imp 1431 32
all 1432
imp 1433 32
imp 1393 1434
imp 1435 32
imp 1389 1436
imp 1437 32
imp 1438 349
imp 1439 32
imp 1440 32
imp 1384 1441
imp 1442 32
imp 1443 32
all 1444
imp 1445 32
imp 1446 32
all 1447
imp 1448 32
= 102 8
imp 1450 32
imp 1449 1451
imp 1452 32
imp 1453 32
imp 1369 1454
imp 1455 32
imp 1456 32
all 1457
imp 1458 32
imp 1459 32
all 1460
+ 289 1
* 158 5
s 1463
= 1462 1464
imp 1465 32
all 1466
imp 1467 32
* 1 1464
+ 1469 288
= 17 1470
imp 1471 32
all 1472
imp 1473 32
imp 1474 32
imp 1468 1475
imp 1476 32
= 7 65
imp 1478 32
all 1479
imp 1480 32
* 103 451
s 1482
= 57 1483
imp 1484 32
all 1485
imp 1486 32
v n21
* 1 1483
+ 1489 17
= 1488 1490
imp 1491 32
all 1492
imp 1493 32
imp 1494 32
imp 1487 1495
imp 1496 32
imp 1497 510
imp 1498 32
imp 1499 32
all 1500
imp 1501 32
imp 1502 32
all 1503
imp 1504 32
imp 1505 379
imp 1506 32
imp 1507 32
imp 122 1508
imp 1509 32
imp 1510 32
all 1511
imp 1512 32
imp 1513 32
all 1514
imp 1515 32
imp 1481 1516
all 1517
imp 1518 32
imp 1477 1519
imp 1520 32
imp 1521 32
imp 81 1522
imp 1523 32
imp 1524 32
all 1525
imp 1526 32
imp 1527 32
all 1528
imp 1529 32
= 83 1464
imp 1531 32
all 1532
imp 1533 32
+ 1469 37
= 17 1535
imp 1536 32
all 1537
imp 1538 32
imp 1539 32
imp 1534 1540
imp 1541 32
* 103 1488
s 1543
= 57 1544
imp 1545 32
all 1546
imp 1547 32
* 1 1544
+ 1549 17
= 1250 1550
imp 1551 32
all 1552
imp 1553 32
imp 1554 32
imp 1548 1555
imp 1556 32
+ 581 1
= 1558 102
imp 1559 32
all 1560
imp 1561 32
imp 1562 147
= 149 156
imp 1564 32
all 1565
imp 1566 32
= 155 216
= 57 1488
imp 1569 32
all 1570
imp 1571 32
imp 1572 211
all 1573
all 1574
s 869
* 1576 5
s 1577
= 215 1578
imp 1579 32
all 1580
imp 1581 32
* 1 1578
+ 1583 102
= 17 1584
imp 1585 32
all 1586
imp 1587 32
imp 1588 32
imp 1582 1589
imp 1590 32
imp 1591 32
imp 1575 1592
imp 1593 32
imp 1594 32
imp 171 1595
imp 1596 32
imp 1597 32
all 1598
imp 1599 32
imp 1600 32
all 1601
imp 1602 32
imp 1603 326
imp 1604 32
imp 1605 32
imp 1568 1606
imp 1607 32
imp 1608 32
all 1609
imp 1610 32
imp 1611 32
all 1612
imp 1613 32
imp 1614 32
all 1615
imp 1616 32
imp 1617 32
all 1618
imp 1619 32
imp 1567 1620
imp 1621 32
imp 1563 1622
imp 1623 32
imp 1624 349
imp 1625 32
imp 1626 32
imp 1557 1627
imp 1628 32
imp 1629 32
all 1630
imp 1631 32
imp 1632 32
all 1633
imp 1634 32
imp 1635 379
imp 1636 32
imp 1637 32
imp 122 1638
imp 1639 32
imp 1640 32
all 1641
imp 1642 32
imp 1643 32
all 1644
imp 1645 32
imp 1481 1646
all 1647
imp 1648 32
imp 1542 1649
imp 1650 32
imp 1651 32
imp 81 1652
imp 1653 32
imp 1654 32
all 1655
imp 1656 32
imp 1657 32
all 1658
imp 1659 32
* 103 1257
s 1661
= 57 1662
imp 1663 32
all 1664
imp 1665 32
v n24
* 1 1662
+ 1668 17
= 1667 1669
imp 1670 32
all 1671
imp 1672 32
imp 1673 32
imp 1666 1674
imp 1675 32
+ 749 1
= 1677 102
imp 1678 32
all 1679
imp 1680 32
imp 1681 147
= 149 449
imp 1683 32
all 1684
imp 1685 32
= 155 172
= 57 1257
imp 1688 32
all 1689
imp 1690 32
imp 1691 211
all 1692
all 1693
s 1488
* 1695 5
s 1696
= 215 1697
imp 1698 32
all 1699
imp 1700 32
* 1 1697
+ 1702 102
= 17 1703
imp 1704 32
all 1705
imp 1706 32
imp 1707 32
imp 1701 1708
imp 1709 32
imp 1710 32
imp 1694 1711
imp 1712 32
imp 1713 32
imp 171 1714
imp 1715 32
imp 1716 32
all 1717
imp 1718 32
imp 1719 32
all 1720
imp 1721 32
imp 1722 326
imp 1723 32
imp 1724 32
imp 1687 1725
imp 1726 32
imp 1727 32
all 1728
imp 1729 32
imp 1730 32
all 1731
imp 1732 32
imp 1733 32
all 1734
imp 1735 32
imp 1736 32
all 1737
imp 1738 32
imp 1686 1739
imp 1740 32
imp 1682 1741
imp 1742 32
imp 1743 349
imp 1744 32
imp 1745 32
imp 1676 1746
imp 1747 32
imp 1748 32
all 1749
imp 1750 32
imp 1751 32
all 1752
imp 1753 32
imp 1754 379
imp 1755 32
imp 1756 32
imp 122 1757
imp 1758 32
imp 1759 32
all 1760
imp 1761 32
imp 1762 32
all 1763
imp 1764 32
imp 713 1765
all 1766
imp 1767 32
imp 1249 1768
imp 1769 32
imp 1770 32
imp 81 1771
imp 1772 32
imp 1773 32
all 1774
imp 1775 32
imp 1776 32
all 1777
imp 1778 32
* 65 172
s 1780
= 57 1781
imp 1782 32
all 1783
imp 1784 32
* 1 1781
+ 1786 17
= 869 1787
imp 1788 32
all 1789
imp 1790 32
imp 1791 32
imp 1785 1792
imp 1793 32
= 142 0
imp 1795 32
all 1796
imp 1797 32
imp 1798 147
= 2 140
imp 1800 32
all 1801
imp 1802 32
= 1394 156
imp 244 1417
imp 1805 32
imp 1806 32
imp 1804 1807
imp 1808 32
imp 1809 32
all 1810
imp 1811 32
imp 1812 32
all 1813
imp 1814 32
imp 1815 32
all 1816
imp 1817 32
imp 1818 32
all 1819
imp 1820 32
imp 1803 1821
imp 1822 32
imp 1799 1823
imp 1824 32
imp 1825 349
imp 1826 32
imp 1827 32
imp 1794 1828
imp 1829 32
imp 1830 32
all 1831
imp 1832 32
imp 1833 32
all 1834
imp 1835 32
imp 1836 679
imp 1837 32
imp 1838 32
imp 1779 1839
imp 1840 32
imp 1841 32
all 1842
imp 1843 32
imp 1844 32
all 1845
imp 1846 32
imp 1660 1847
imp 107 1355
all 1849
imp 1850 32
imp 101 1851
imp 1852 32
imp 1853 32
imp 81 1854
imp 1855 32
imp 1856 32
all 1857
imp 1858 32
imp 1859 32
all 1860
imp 1861 32
* 103 1667
s 1863
= 57 1864
imp 1865 32
all 1866
imp 1867 32
v n25
* 1 1864
+ 1870 17
= 1869 1871
imp 1872 32
all 1873
imp 1874 32
imp 1875 32
imp 1868 1876
imp 1877 32
+ 217 1
= 1879 102
imp 1880 32
all 1881
imp 1882 32
imp 1883 147
= 149 216
imp 1885 32
all 1886
imp 1887 32
= 155 869
= 57 1667
imp 1890 32
all 1891
imp 1892 32
imp 1893 211
all 1894
all 1895
s 1250
* 1897 5
s 1898
= 215 1899
imp 1900 32
all 1901
imp 1902 32
* 1 1899
+ 1904 102
= 17 1905
imp 1906 32
all 1907
imp 1908 32
imp 1909 32
imp 1903 1910
imp 1911 32
imp 1912 32
imp 1896 1913
imp 1914 32
imp 1915 32
imp 171 1916
imp 1917 32
imp 1918 32
all 1919
imp 1920 32
imp 1921 32
all 1922
imp 1923 32
imp 1924 326
imp 1925 32
imp 1926 32
imp 1889 1927
imp 1928 32
imp 1929 32
all 1930
imp 1931 32
imp 1932 32
all 1933
imp 1934 32
imp 1935 32
all 1936
imp 1937 32
imp 1938 32
all 1939
imp 1940 32
imp 1888 1941
imp 1942 32
imp 1884 1943
imp 1944 32
imp 1945 349
imp 1946 32
imp 1947 32
imp 1878 1948
imp 1949 32
imp 1950 32
all 1951
imp 1952 32
imp 1953 32
all 1954
imp 1955 32
imp 1956 379
imp 1957 32
imp 1958 32
imp 122 1959
imp 1960 32
imp 1961 32
all 1962
imp 1963 32
imp 1964 32
all 1965
imp 1966 32
imp 421 1967
all 1968
imp 1969 32
imp 416 1970
imp 1971 32
imp 1972 32
imp 81 1973
imp 1974 32
imp 1975 32
all 1976
imp 1977 32
imp 1978 32
all 1979
imp 1980 32
* 289 869
s 1982
= 57 1983
imp 1984 32
all 1985
imp 1986 32
* 1 1983
+ 1988 17
= 451 1989
imp 1990 32
all 1991
imp 1992 32
imp 1993 32
imp 1987 1994
imp 1995 32
+ 253 1
= 1997 288
imp 1998 32
all 1999
imp 2000 32
imp 2001 147
= 567 123
imp 2003 32
all 2004
imp 2005 32
= 572 428
= 57 869
imp 2008 32
all 2009
imp 2010 32
imp 2011 211
all 2012
all 2013
s 741
* 2015 5
s 2016
= 215 2017
imp 2018 32
all 2019
imp 2020 32
* 1 2017
+ 2022 102
= 17 2023
imp 2024 32
all 2025
imp 2026 32
imp 2027 32
imp 2021 2028
imp 2029 32
imp 2030 32
imp 2014 2031
imp 2032 32
imp 2033 32
imp 171 2034
imp 2035 32
imp 2036 32
all 2037
imp 2038 32
imp 2039 32
all 2040
imp 2041 32
imp 2042 645
imp 2043 32
imp 2044 32
imp 2007 2045
imp 2046 32
imp 2047 32
all 2048
imp 2049 32
imp 2050 32
all 2051
imp 2052 32
imp 2053 32
all 2054
imp 2055 32
imp 2056 32
all 2057
imp 2058 32
imp 2006 2059
imp 2060 32
imp 2002 2061
imp 2062 32
imp 2063 349
imp 2064 32
imp 2065 32
imp 1996 2066
imp 2067 32
imp 2068 32
all 2069
imp 2070 32
imp 2071 32
all 2072
imp 2073 32
imp 2074 679
imp 2075 32
imp 2076 32
imp 1981 2077
imp 2078 32
imp 2079 32
all 2080
imp 2081 32
imp 2082 32
all 2083
imp 2084 32
imp 1862 2085
all 2086
imp 1676 352
imp 2088 32
imp 2089 32
all 2090
imp 2091 32
imp 2092 32
all 2093
imp 2094 32
imp 2095 379
imp 2096 32
imp 2097 32
imp 122 2098
imp 2099 32
imp 2100 32
all 2101
imp 2102 32
imp 2103 32
all 2104
imp 2105 32
imp 107 2106
all 2107
imp 2108 32
imp 101 2109
imp 2110 32
imp 2111 32
imp 81 2112
imp 2113 32
imp 2114 32
all 2115
imp 2116 32
imp 2117 32
all 2118
imp 2119 32
* 103 1869
s 2121
= 57 2122
imp 2123 32
all 2124
imp 2125 32
v n26
* 1 2122
+ 2128 17
= 2127 2129
imp 2130 32
all 2131
imp 2132 32
imp 2133 32
imp 2126 2134
imp 2135 32
imp 2136 510
imp 2137 32
imp 2138 32
all 2139
imp 2140 32
imp 2141 32
all 2142
imp 2143 32
imp 2144 379
imp 2145 32
imp 2146 32
imp 122 2147
imp 2148 32
imp 2149 32
all 2150
imp 2151 32
imp 2152 32
all 2153
imp 2154 32
imp 421 2155
all 2156
imp 2157 32
imp 416 2158
imp 2159 32
imp 2160 32
imp 81 2161
imp 2162 32
imp 2163 32
all 2164
imp 2165 32
imp 2166 32
all 2167
imp 2168 32
* 289 451
s 2170
= 57 2171
imp 2172 32
all 2173
imp 2174 32
* 1 2171
+ 2176 17
= 1488 2177
imp 2178 32
all 2179
imp 2180 32
imp 2181 32
imp 2175 2182
imp 2183 32
imp 2184 669
imp 2185 32
imp 2186 32
all 2187
imp 2188 32
imp 2189 32
all 2190
imp 2191 32
imp 2192 679
imp 2193 32
imp 2194 32
imp 2169 2195
imp 2196 32
imp 2197 32
all 2198
imp 2199 32
imp 2200 32
all 2201
imp 2202 32
imp 2120 2203
all 2204
all 2205
= 1869 132
imp 2207 32
all 2208
imp 2209 32
imp 2210 32
imp 129 2211
imp 2212 32
imp 2213 352
imp 2214 32
imp 2215 32
all 2216
imp 2217 32
imp 2218 32
all 2219
imp 2220 32
imp 2221 379
imp 2222 32
imp 2223 32
imp 122 2224
imp 2225 32
imp 2226 32
all 2227
imp 2228 32
imp 2229 32
all 2230
imp 2231 32
imp 107 2232
all 2233
imp 2234 32
imp 101 2235
imp 2236 32
imp 2237 32
imp 81 2238
imp 2239 32
imp 2240 32
all 2241
imp 2242 32
imp 2243 32
all 2244
imp 2245 32
v n27
= 2247 430
imp 2248 32
all 2249
imp 2250 32
imp 2251 32
imp 427 2252
imp 2253 32
imp 2254 510
imp 2255 32
imp 2256 32
all 2257
imp 2258 32
imp 2259 32
all 2260
imp 2261 32
imp 2262 379
imp 2263 32
imp 2264 32
imp 122 2265
imp 2266 32
imp 2267 32
all 2268
imp 2269 32
imp 2270 32
all 2271
imp 2272 32
imp 421 2273
all 2274
imp 2275 32
imp 416 2276
imp 2277 32
imp 2278 32
imp 81 2279
imp 2280 32
imp 2281 32
all 2282
imp 2283 32
imp 2284 32
all 2285
imp 2286 32
= 1250 552
imp 2288 32
all 2289
imp 2290 32
imp 2291 32
imp 549 2292
imp 2293 32
imp 2294 669
imp 2295 32
imp 2296 32
all 2297
imp 2298 32
imp 2299 32
all 2300
imp 2301 32
imp 2302 679
imp 2303 32
imp 2304 32
imp 2287 2305
imp 2306 32
imp 2307 32
all 2308
imp 2309 32
imp 2310 32
all 2311
imp 2312 32
imp 2246 2313
all 2314
all 2315
all 2316
hyp
mp 696 2318 2318
spec 695 156 2319
spec 2317 130 2320
spec 2206 84 2321
spec 2087 0 2322
spec 1848 37 2323
mp 1530 2324 2318
+ 84 5
+ 37 17
+ 2327 0
= 2326 2328
+ 102 17
+ 84 37
+ 2331 0
= 2330 2332
imp 1266 1948
imp 2334 32
imp 2335 32
all 2336
imp 2337 32
imp 2338 32
all 2339
imp 2340 32
imp 2341 379
imp 2342 32
imp 2343 32
imp 122 2344
imp 2345 32
imp 2346 32
all 2347
imp 2348 32
imp 2349 32
all 2350
imp 2351 32
imp 713 2352
all 2353
imp 2354 32
imp 1249 2355
imp 2356 32
imp 2357 32
imp 81 2358
imp 2359 32
imp 2360 32
all 2361
imp 2362 32
imp 2363 32
all 2364
imp 2365 32
= 1997 0
imp 2367 32
all 2368
imp 2369 32
imp 2370 147
= 2 123
imp 2372 32
all 2373
imp 2374 32
= 1394 428
imp 2042 1417
imp 2377 32
imp 2378 32
imp 2376 2379
imp 2380 32
imp 2381 32
all 2382
imp 2383 32
imp 2384 32
all 2385
imp 2386 32
imp 2387 32
all 2388
imp 2389 32
imp 2390 32
all 2391
imp 2392 32
imp 2375 2393
imp 2394 32
imp 2371 2395
imp 2396 32
imp 2397 349
imp 2398 32
imp 2399 32
imp 1384 2400
imp 2401 32
imp 2402 32
all 2403
imp 2404 32
imp 2405 32
all 2406
imp 2407 32
= 288 8
imp 2409 32
imp 2408 2410
imp 2411 32
imp 2412 32
imp 2366 2413
imp 2414 32
imp 2415 32
all 2416
imp 2417 32
imp 2418 32
all 2419
= 561 1464
imp 2421 32
all 2422
imp 2423 32
+ 1469 417
= 17 2425
imp 2426 32
all 2427
imp 2428 32
imp 2429 32
imp 2424 2430
imp 2431 32
imp 1497 1336
imp 2433 32
imp 2434 32
all 2435
imp 2436 32
imp 2437 32
all 2438
imp 2439 32
imp 2440 379
imp 2441 32
imp 2442 32
imp 122 2443
imp 2444 32
imp 2445 32
all 2446
imp 2447 32
imp 2448 32
all 2449
imp 2450 32
imp 1481 2451
all 2452
imp 2453 32
imp 2432 2454
imp 2455 32
imp 2456 32
imp 81 2457
imp 2458 32
imp 2459 32
all 2460
imp 2461 32
imp 2462 32
all 2463
imp 2464 32
imp 1557 1746
imp 2466 32
imp 2467 32
all 2468
imp 2469 32
imp 2470 32
all 2471
imp 2472 32
imp 2473 379
imp 2474 32
imp 2475 32
imp 122 2476
imp 2477 32
imp 2478 32
all 2479
imp 2480 32
imp 2481 32
all 2482
imp 2483 32
imp 1481 2484
all 2485
imp 2486 32
imp 1542 2487
imp 2488 32
imp 2489 32
imp 81 2490
imp 2491 32
imp 2492 32
all 2493
imp 2494 32
imp 2495 32
all 2496
imp 2497 32
+ 2015 1
= 2499 102
imp 2500 32
all 2501
imp 2502 32
imp 2503 147
= 149 741
imp 2505 32
all 2506
imp 2507 32
= 155 451
= 57 1869
imp 2510 32
all 2511
imp 2512 32
imp 2513 211
all 2514
all 2515
s 1257
* 2517 5
s 2518
= 215 2519
imp 2520 32
all 2521
imp 2522 32
* 1 2519
+ 2524 102
= 17 2525
imp 2526 32
all 2527
imp 2528 32
imp 2529 32
imp 2523 2530
imp 2531 32
imp 2532 32
imp 2516 2533
imp 2534 32
imp 2535 32
imp 171 2536
imp 2537 32
imp 2538 32
all 2539
imp 2540 32
imp 2541 32
all 2542
imp 2543 32
imp 2544 326
imp 2545 32
imp 2546 32
imp 2509 2547
imp 2548 32
imp 2549 32
all 2550
imp 2551 32
imp 2552 32
all 2553
imp 2554 32
imp 2555 32
all 2556
imp 2557 32
imp 2558 32
all 2559
imp 2560 32
imp 2508 2561
imp 2562 32
imp 2504 2563
imp 2564 32
imp 2565 349
imp 2566 32
imp 2567 32
imp 1676 2568
imp 2569 32
imp 2570 32
all 2571
imp 2572 32
imp 2573 32
all 2574
imp 2575 32
imp 2576 379
imp 2577 32
imp 2578 32
imp 122 2579
imp 2580 32
imp 2581 32
all 2582
imp 2583 32
imp 2584 32
all 2585
imp 2586 32
imp 713 2587
all 2588
imp 2589 32
imp 1249 2590
imp 2591 32
imp 2592 32
imp 81 2593
imp 2594 32
imp 2595 32
all 2596
imp 2597 32
imp 2598 32
all 2599
imp 2600 32
= 439 0
imp 2602 32
all 2603
imp 2604 32
imp 2605 147
= 2 130
imp 2607 32
all 2608
imp 2609 32
= 1394 449
imp 486 1417
imp 2612 32
imp 2613 32
imp 2611 2614
imp 2615 32
imp 2616 32
all 2617
imp 2618 32
imp 2619 32
all 2620
imp 2621 32
imp 2622 32
all 2623
imp 2624 32
imp 2625 32
all 2626
imp 2627 32
imp 2610 2628
imp 2629 32
imp 2606 2630
imp 2631 32
imp 2632 349
imp 2633 32
imp 2634 32
imp 1794 2635
imp 2636 32
imp 2637 32
all 2638
imp 2639 32
imp 2640 32
all 2641
imp 2642 32
imp 2643 679
imp 2644 32
imp 2645 32
imp 2601 2646
imp 2647 32
imp 2648 32
all 2649
imp 2650 32
imp 2651 32
all 2652
imp 2653 32
imp 2498 2654
imp 107 2352
all 2656
imp 2657 32
imp 101 2658
imp 2659 32
imp 2660 32
imp 81 2661
imp 2662 32
imp 2663 32
all 2664
imp 2665 32
imp 2666 32
all 2667
imp 2668 32
+ 459 1
= 2670 102
imp 2671 32
all 2672
imp 2673 32
imp 2674 147
= 149 172
imp 2676 32
all 2677
imp 2678 32
= 155 1488
= 57 2127
imp 2681 32
all 2682
imp 2683 32
imp 2684 211
all 2685
all 2686
s 1667
* 2688 5
s 2689
= 215 2690
imp 2691 32
all 2692
imp 2693 32
* 1 2690
+ 2695 102
= 17 2696
imp 2697 32
all 2698
imp 2699 32
imp 2700 32
imp 2694 2701
imp 2702 32
imp 2703 32
imp 2687 2704
imp 2705 32
imp 2706 32
imp 171 2707
imp 2708 32
imp 2709 32
all 2710
imp 2711 32
imp 2712 32
all 2713
imp 2714 32
imp 2715 326
imp 2716 32
imp 2717 32
imp 2680 2718
imp 2719 32
imp 2720 32
all 2721
imp 2722 32
imp 2723 32
all 2724
imp 2725 32
imp 2726 32
all 2727
imp 2728 32
imp 2729 32
all 2730
imp 2731 32
imp 2679 2732
imp 2733 32
imp 2675 2734
imp 2735 32
imp 2736 349
imp 2737 32
imp 2738 32
imp 1878 2739
imp 2740 32
imp 2741 32
all 2742
imp 2743 32
imp 2744 32
all 2745
imp 2746 32
imp 2747 379
imp 2748 32
imp 2749 32
imp 122 2750
imp 2751 32
imp 2752 32
all 2753
imp 2754 32
imp 2755 32
all 2756
imp 2757 32
imp 421 2758
all 2759
imp 2760 32
imp 416 2761
imp 2762 32
imp 2763 32
imp 81 2764
imp 2765 32
imp 2766 32
all 2767
imp 2768 32
imp 2769 32
all 2770
imp 2771 32
= 1558 288
imp 2773 32
all 2774
imp 2775 32
imp 2776 147
= 567 156
imp 2778 32
all 2779
imp 2780 32
= 572 216
imp 1603 645
imp 2783 32
imp 2784 32
imp 2782 2785
imp 2786 32
imp 2787 32
all 2788
imp 2789 32
imp 2790 32
all 2791
imp 2792 32
imp 2793 32
all 2794
imp 2795 32
imp 2796 32
all 2797
imp 2798 32
imp 2781 2799
imp 2800 32
imp 2777 2801
imp 2802 32
imp 2803 349
imp 2804 32
imp 2805 32
imp 1996 2806
imp 2807 32
imp 2808 32
all 2809
imp 2810 32
imp 2811 32
all 2812
imp 2813 32
imp 2814 679
imp 2815 32
imp 2816 32
imp 2772 2817
imp 2818 32
imp 2819 32
all 2820
imp 2821 32
imp 2822 32
all 2823
imp 2824 32
imp 2669 2825
all 2826
spec 2206 288 2321
spec 2827 0 2828
spec 2655 84 2829
mp 2465 2830 2318
+ 288 37
+ 102 84
+ 2833 0
= 2832 2834
+ 417 84
+ 288 102
+ 2837 0
= 2836 2838
imp 1266 2739
imp 2840 32
imp 2841 32
all 2842
imp 2843 32
imp 2844 32
all 2845
imp 2846 32
imp 2847 379
imp 2848 32
imp 2849 32
imp 122 2850
imp 2851 32
imp 2852 32
all 2853
imp 2854 32
imp 2855 32
all 2856
imp 2857 32
imp 713 2858
all 2859
imp 2860 32
imp 1249 2861
imp 2862 32
imp 2863 32
imp 81 2864
imp 2865 32
imp 2866 32
all 2867
imp 2868 32
imp 2869 32
all 2870
imp 2871 32
= 1558 0
imp 2873 32
all 2874
imp 2875 32
imp 2876 147
= 2 156
imp 2878 32
all 2879
imp 2880 32
= 1394 216
imp 1603 1417
imp 2883 32
imp 2884 32
imp 2882 2885
imp 2886 32
imp 2887 32
all 2888
imp 2889 32
imp 2890 32
all 2891
imp 2892 32
imp 2893 32
all 2894
imp 2895 32
imp 2896 32
all 2897
imp 2898 32
imp 2881 2899
imp 2900 32
imp 2877 2901
imp 2902 32
imp 2903 349
imp 2904 32
imp 2905 32
imp 1384 2906
imp 2907 32
imp 2908 32
all 2909
imp 2910 32
imp 2911 32
all 2912
imp 2913 32
= 417 8
imp 2915 32
imp 2914 2916
imp 2917 32
imp 2918 32
imp 2872 2919
imp 2920 32
imp 2921 32
all 2922
imp 2923 32
imp 2924 32
all 2925
= 993 1464
imp 2927 32
all 2928
imp 2929 32
+ 1469 154
= 17 2931
imp 2932 32
all 2933
imp 2934 32
imp 2935 32
imp 2930 2936
imp 2937 32
imp 1497 1948
imp 2939 32
imp 2940 32
all 2941
imp 2942 32
imp 2943 32
all 2944
imp 2945 32
imp 2946 379
imp 2947 32
imp 2948 32
imp 122 2949
imp 2950 32
imp 2951 32
all 2952
imp 2953 32
imp 2954 32
all 2955
imp 2956 32
imp 1481 2957
all 2958
imp 2959 32
imp 2938 2960
imp 2961 32
imp 2962 32
imp 81 2963
imp 2964 32
imp 2965 32
all 2966
imp 2967 32
imp 2968 32
all 2969
imp 2970 32
imp 1557 2568
imp 2972 32
imp 2973 32
all 2974
imp 2975 32
imp 2976 32
all 2977
imp 2978 32
imp 2979 379
imp 2980 32
imp 2981 32
imp 122 2982
imp 2983 32
imp 2984 32
all 2985
imp 2986 32
imp 2987 32
all 2988
imp 2989 32
imp 1481 2990
all 2991
imp 2992 32
imp 1542 2993
imp 2994 32
imp 2995 32
imp 81 2996
imp 2997 32
imp 2998 32
all 2999
imp 3000 32
imp 3001 32
all 3002
imp 3003 32
+ 1576 1
= 3005 102
imp 3006 32
all 3007
imp 3008 32
imp 3009 147
= 149 869
imp 3011 32
all 3012
imp 3013 32
= 155 1250
= 57 2247
imp 3016 32
all 3017
imp 3018 32
imp 3019 211
all 3020
all 3021
s 1869
* 3023 5
s 3024
= 215 3025
imp 3026 32
all 3027
imp 3028 32
* 1 3025
+ 3030 102
= 17 3031
imp 3032 32
all 3033
imp 3034 32
imp 3035 32
imp 3029 3036
imp 3037 32
imp 3038 32
imp 3022 3039
imp 3040 32
imp 3041 32
imp 171 3042
imp 3043 32
imp 3044 32
all 3045
imp 3046 32
imp 3047 32
all 3048
imp 3049 32
imp 3050 326
imp 3051 32
imp 3052 32
imp 3015 3053
imp 3054 32
imp 3055 32
all 3056
imp 3057 32
imp 3058 32
all 3059
imp 3060 32
imp 3061 32
all 3062
imp 3063 32
imp 3064 32
all 3065
imp 3066 32
imp 3014 3067
imp 3068 32
imp 3010 3069
imp 3070 32
imp 3071 349
imp 3072 32
imp 3073 32
imp 1676 3074
imp 3075 32
imp 3076 32
all 3077
imp 3078 32
imp 3079 32
all 3080
imp 3081 32
imp 3082 379
imp 3083 32
imp 3084 32
imp 122 3085
imp 3086 32
imp 3087 32
all 3088
imp 3089 32
imp 3090 32
all 3091
imp 3092 32
imp 713 3093
all 3094
imp 3095 32
imp 1249 3096
imp 3097 32
imp 3098 32
imp 81 3099
imp 3100 32
imp 3101 32
all 3102
imp 3103 32
imp 3104 32
all 3105
imp 3106 32
= 1267 0
imp 3108 32
all 3109
imp 3110 32
imp 3111 147
= 2 428
imp 3113 32
all 3114
imp 3115 32
= 1394 741
imp 1312 1417
imp 3118 32
imp 3119 32
imp 3117 3120
imp 3121 32
imp 3122 32
all 3123
imp 3124 32
imp 3125 32
all 3126
imp 3127 32
imp 3128 32
all 3129
imp 3130 32
imp 3131 32
all 3132
imp 3133 32
imp 3116 3134
imp 3135 32
imp 3112 3136
imp 3137 32
imp 3138 349
imp 3139 32
imp 3140 32
imp 1794 3141
imp 3142 32
imp 3143 32
all 3144
imp 3145 32
imp 3146 32
all 3147
imp 3148 32
imp 3149 679
imp 3150 32
imp 3151 32
imp 3107 3152
imp 3153 32
imp 3154 32
all 3155
imp 3156 32
imp 3157 32
all 3158
imp 3159 32
imp 3004 3160
imp 107 2858
all 3162
imp 3163 32
imp 101 3164
imp 3165 32
imp 3166 32
imp 81 3167
imp 3168 32
imp 3169 32
all 3170
imp 3171 32
imp 3172 32
all 3173
imp 3174 32
+ 1285 1
= 3176 102
imp 3177 32
all 3178
imp 3179 32
imp 3180 147
= 149 451
imp 3182 32
all 3183
imp 3184 32
= 155 1257
v n28
= 57 3187
imp 3188 32
all 3189
imp 3190 32
imp 3191 211
all 3192
all 3193
s 2127
* 3195 5
s 3196
= 215 3197
imp 3198 32
all 3199
imp 3200 32
* 1 3197
+ 3202 102
= 17 3203
imp 3204 32
all 3205
imp 3206 32
imp 3207 32
imp 3201 3208
imp 3209 32
imp 3210 32
imp 3194 3211
imp 3212 32
imp 3213 32
imp 171 3214
imp 3215 32
imp 3216 32
all 3217
imp 3218 32
imp 3219 32
all 3220
imp 3221 32
imp 3222 326
imp 3223 32
imp 3224 32
imp 3186 3225
imp 3226 32
imp 3227 32
all 3228
imp 3229 32
imp 3230 32
all 3231
imp 3232 32
imp 3233 32
all 3234
imp 3235 32
imp 3236 32
all 3237
imp 3238 32
imp 3185 3239
imp 3240 32
imp 3181 3241
imp 3242 32
imp 3243 349
imp 3244 32
imp 3245 32
imp 1878 3246
imp 3247 32
imp 3248 32
all 3249
imp 3250 32
imp 3251 32
all 3252
imp 3253 32
imp 3254 379
imp 3255 32
imp 3256 32
imp 122 3257
imp 3258 32
imp 3259 32
all 3260
imp 3261 32
imp 3262 32
all 3263
imp 3264 32
imp 421 3265
all 3266
imp 3267 32
imp 416 3268
imp 3269 32
imp 3270 32
imp 81 3271
imp 3272 32
imp 3273 32
all 3274
imp 3275 32
imp 3276 32
all 3277
imp 3278 32
= 1677 288
imp 3280 32
all 3281
imp 3282 32
imp 3283 147
= 567 449
imp 3285 32
all 3286
imp 3287 32
= 572 172
imp 1722 645
imp 3290 32
imp 3291 32
imp 3289 3292
imp 3293 32
imp 3294 32
all 3295
imp 3296 32
imp 3297 32
all 3298
imp 3299 32
imp 3300 32
all 3301
imp 3302 32
imp 3303 32
all 3304
imp 3305 32
imp 3288 3306
imp 3307 32
imp 3284 3308
imp 3309 32
imp 3310 349
imp 3311 32
imp 3312 32
imp 1996 3313
imp 3314 32
imp 3315 32
all 3316
imp 3317 32
imp 3318 32
all 3319
imp 3320 32
imp 3321 679
imp 3322 32
imp 3323 32
imp 3279 3324
imp 3325 32
imp 3326 32
all 3327
imp 3328 32
imp 3329 32
all 3330
imp 3331 32
imp 3175 3332
all 3333
spec 2206 154 2321
spec 3334 0 3335
spec 3161 102 3336
mp 2971 3337 2318
+ 154 102
+ 417 288
+ 3340 0
= 3339 3341
+ 550 288
+ 154 417
+ 3344 0
= 3343 3345
imp 1266 3246
imp 3347 32
imp 3348 32
all 3349
imp 3350 32
imp 3351 32
all 3352
imp 3353 32
imp 3354 379
imp 3355 32
imp 3356 32
imp 122 3357
imp 3358 32
imp 3359 32
all 3360
imp 3361 32
imp 3362 32
all 3363
imp 3364 32
imp 713 3365
all 3366
imp 3367 32
imp 1249 3368
imp 3369 32
imp 3370 32
imp 81 3371
imp 3372 32
imp 3373 32
all 3374
imp 3375 32
imp 3376 32
all 3377
imp 3378 32
= 1677 0
imp 3380 32
all 3381
imp 3382 32
imp 3383 147
= 2 449
imp 3385 32
all 3386
imp 3387 32
= 1394 172
imp 1722 1417
imp 3390 32
imp 3391 32
imp 3389 3392
imp 3393 32
imp 3394 32
all 3395
imp 3396 32
imp 3397 32
all 3398
imp 3399 32
imp 3400 32
all 3401
imp 3402 32
imp 3403 32
all 3404
imp 3405 32
imp 3388 3406
imp 3407 32
imp 3384 3408
imp 3409 32
imp 3410 349
imp 3411 32
imp 3412 32
imp 1384 3413
imp 3414 32
imp 3415 32
all 3416
imp 3417 32
imp 3418 32
all 3419
imp 3420 32
= 154 8
imp 3422 32
imp 3421 3423
imp 3424 32
imp 3425 32
imp 3379 3426
imp 3427 32
imp 3428 32
all 3429
imp 3430 32
imp 3431 32
all 3432
= 730 1464
imp 3434 32
all 3435
imp 3436 32
+ 1469 550
= 17 3438
imp 3439 32
all 3440
imp 3441 32
imp 3442 32
imp 3437 3443
imp 3444 32
imp 1497 2739
imp 3446 32
imp 3447 32
all 3448
imp 3449 32
imp 3450 32
all 3451
imp 3452 32
imp 3453 379
imp 3454 32
imp 3455 32
imp 122 3456
imp 3457 32
imp 3458 32
all 3459
imp 3460 32
imp 3461 32
all 3462
imp 3463 32
imp 1481 3464
all 3465
imp 3466 32
imp 3445 3467
imp 3468 32
imp 3469 32
imp 81 3470
imp 3471 32
imp 3472 32
all 3473
imp 3474 32
imp 3475 32
all 3476
imp 3477 32
imp 1557 3074
imp 3479 32
imp 3480 32
all 3481
imp 3482 32
imp 3483 32
all 3484
imp 3485 32
imp 3486 379
imp 3487 32
imp 3488 32
imp 122 3489
imp 3490 32
imp 3491 32
all 3492
imp 3493 32
imp 3494 32
all 3495
imp 3496 32
imp 1481 3497
all 3498
imp 3499 32
imp 1542 3500
imp 3501 32
imp 3502 32
imp 81 3503
imp 3504 32
imp 3505 32
all 3506
imp 3507 32
imp 3508 32
all 3509
imp 3510 32
+ 1695 1
= 3512 102
imp 3513 32
all 3514
imp 3515 32
imp 3516 147
= 149 1488
imp 3518 32
all 3519
imp 3520 32
= 155 1667
v n29
= 57 3523
imp 3524 32
all 3525
imp 3526 32
imp 3527 211
all 3528
all 3529
s 2247
* 3531 5
s 3532
= 215 3533
imp 3534 32
all 3535
imp 3536 32
* 1 3533
+ 3538 102
= 17 3539
imp 3540 32
all 3541
imp 3542 32
imp 3543 32
imp 3537 3544
imp 3545 32
imp 3546 32
imp 3530 3547
imp 3548 32
imp 3549 32
imp 171 3550
imp 3551 32
imp 3552 32
all 3553
imp 3554 32
imp 3555 32
all 3556
imp 3557 32
imp 3558 326
imp 3559 32
imp 3560 32
imp 3522 3561
imp 3562 32
imp 3563 32
all 3564
imp 3565 32
imp 3566 32
all 3567
imp 3568 32
imp 3569 32
all 3570
imp 3571 32
imp 3572 32
all 3573
imp 3574 32
imp 3521 3575
imp 3576 32
imp 3517 3577
imp 3578 32
imp 3579 349
imp 3580 32
imp 3581 32
imp 1676 3582
imp 3583 32
imp 3584 32
all 3585
imp 3586 32
imp 3587 32
all 3588
imp 3589 32
imp 3590 379
imp 3591 32
imp 3592 32
imp 122 3593
imp 3594 32
imp 3595 32
all 3596
imp 3597 32
imp 3598 32
all 3599
imp 3600 32
imp 713 3601
all 3602
imp 3603 32
imp 1249 3604
imp 3605 32
imp 3606 32
imp 81 3607
imp 3608 32
imp 3609 32
all 3610
imp 3611 32
imp 3612 32
all 3613
imp 3614 32
= 1879 0
imp 3616 32
all 3617
imp 3618 32
imp 3619 147
= 2 216
imp 3621 32
all 3622
imp 3623 32
= 1394 869
imp 1924 1417
imp 3626 32
imp 3627 32
imp 3625 3628
imp 3629 32
imp 3630 32
all 3631
imp 3632 32
imp 3633 32
all 3634
imp 3635 32
imp 3636 32
all 3637
imp 3638 32
imp 3639 32
all 3640
imp 3641 32
imp 3624 3642
imp 3643 32
imp 3620 3644
imp 3645 32
imp 3646 349
imp 3647 32
imp 3648 32
imp 1794 3649
imp 3650 32
imp 3651 32
all 3652
imp 3653 32
imp 3654 32
all 3655
imp 3656 32
imp 3657 679
imp 3658 32
imp 3659 32
imp 3615 3660
imp 3661 32
imp 3662 32
all 3663
imp 3664 32
imp 3665 32
all 3666
imp 3667 32
imp 3511 3668
imp 107 3365
all 3670
imp 3671 32
imp 101 3672
imp 3673 32
imp 3674 32
imp 81 3675
imp 3676 32
imp 3677 32
all 3678
imp 3679 32
imp 3680 32
all 3681
imp 3682 32
+ 1897 1
= 3684 102
imp 3685 32
all 3686
imp 3687 32
imp 3688 147
= 149 1250
imp 3690 32
all 3691
imp 3692 32
= 155 1869
v n30
= 57 3695
imp 3696 32
all 3697
imp 3698 32
imp 3699 211
all 3700
all 3701
s 3187
* 3703 5
s 3704
= 215 3705
imp 3706 32
all 3707
imp 3708 32
* 1 3705
+ 3710 102
= 17 3711
imp 3712 32
all 3713
imp 3714 32
imp 3715 32
imp 3709 3716
imp 3717 32
imp 3718 32
imp 3702 3719
imp 3720 32
imp 3721 32
imp 171 3722
imp 3723 32
imp 3724 32
all 3725
imp 3726 32
imp 3727 32
all 3728
imp 3729 32
imp 3730 326
imp 3731 32
imp 3732 32
imp 3694 3733
imp 3734 32
imp 3735 32
all 3736
imp 3737 32
imp 3738 32
all 3739
imp 3740 32
imp 3741 32
all 3742
imp 3743 32
imp 3744 32
all 3745
imp 3746 32
imp 3693 3747
imp 3748 32
imp 3689 3749
imp 3750 32
imp 3751 349
imp 3752 32
imp 3753 32
imp 1878 3754
imp 3755 32
imp 3756 32
all 3757
imp 3758 32
imp 3759 32
all 3760
imp 3761 32
imp 3762 379
imp 3763 32
imp 3764 32
imp 122 3765
imp 3766 32
imp 3767 32
all 3768
imp 3769 32
imp 3770 32
all 3771
imp 3772 32
imp 421 3773
all 3774
imp 3775 32
imp 416 3776
imp 3777 32
imp 3778 32
imp 81 3779
imp 3780 32
imp 3781 32
all 3782
imp 3783 32
imp 3784 32
all 3785
imp 3786 32
= 2499 288
imp 3788 32
all 3789
imp 3790 32
imp 3791 147
= 567 741
imp 3793 32
all 3794
imp 3795 32
= 572 451
imp 2544 645
imp 3798 32
imp 3799 32
imp 3797 3800
imp 3801 32
imp 3802 32
all 3803
imp 3804 32
imp 3805 32
all 3806
imp 3807 32
imp 3808 32
all 3809
imp 3810 32
imp 3811 32
all 3812
imp 3813 32
imp 3796 3814
imp 3815 32
imp 3792 3816
imp 3817 32
imp 3818 349
imp 3819 32
imp 3820 32
imp 1996 3821
imp 3822 32
imp 3823 32
all 3824
imp 3825 32
imp 3826 32
all 3827
imp 3828 32
imp 3829 679
imp 3830 32
imp 3831 32
imp 3787 3832
imp 3833 32
imp 3834 32
all 3835
imp 3836 32
imp 3837 32
all 3838
imp 3839 32
imp 3683 3840
all 3841
spec 2206 140 2321
spec 3842 0 3843
spec 3669 288 3844
mp 3478 3845 2318
+ 140 417
+ 550 154
+ 3848 0
= 3847 3849
+ 123 154
+ 140 550
+ 3852 0
= 3851 3853
+ 417 5
+ 102 37
+ 3856 0
= 3855 3857
+ 84 17
+ 3859 0
= 567 3860
+ 1 550
+ 123 140
+ 3863 0
= 3862 3864
= 1 130
refl 123
law 3867
subst 3866 123 3340 2318 3868
+ 3344 550
+ 1 140
+ 3871 0
= 3870 3872
= 1 123
refl 140
law 3875
subst 3874 140 2833 2318 3876
+ 2837 1
+ 3878 0
= 3870 3879
= 1 140
refl 550
law 3882
subst 3881 550 2327 2318 3883
+ 3344 1
+ 2837 2331
+ 3886 0
= 3885 3887
= 1 550
refl 154
law 3890
subst 3889 154 8 2318 3891
+ 3344 18
= 3893 1
+ 3855 567
+ 2833 2327
+ 3896 0
+ 154 17
+ 3898 3855
= 3899 1
+ 3857 3860
+ 288 84
+ 3902 0
+ 3903 3857
= 3904 1
+ 84 102
+ 37 3906
+ 17 3907
= 1 3887
= 3887 1
+ 3908 0
add0 3908
law 3912
+ 1 0
= 3887 3914
= 3886 1
+ 17 37
+ 3906 3917
+ 102 288
+ 37 84
+ 3919 3920
= 3921 1
+ 37 102
+ 17 3923
+ 84 3924
+ 84 288
+ 37 3926
+ 102 3927
= 3928 1
+ 84 3923
+ 17 3930
+ 102 3926
+ 37 3932
= 3933 38
+ 84 1
+ 102 3935
+ 84 149
= 3936 3937
+ 288 8
+ 5 567
= 3939 3940
all 3941
spec 29 84 2318
spec 3942 37 3943
spec 3938 102 3944
refl 3931
law 3946
subst 3934 3930 3907 3945 3947
+ 102 38
+ 37 149
= 3949 3950
spec 3942 17 3943
spec 3951 3923 3952
subst 3929 3931 3908 3948 3953
+ 102 3917
+ 84 3955
+ 288 3920
+ 102 3957
= 3958 149
= 3957 1
+ 17 3856
+ 37 3902
= 3962 38
+ 1 288
= 567 3964
spec 15 102 2318
spec 3965 37 3966
refl 3961
law 3968
subst 3963 3856 3923 3967 3969
+ 288 38
+ 37 567
= 3971 3972
+ 417 8
+ 5 999
= 3974 3975
all 3976
spec 29 102 2318
spec 3977 17 3978
spec 3973 37 3979
subst 3960 3961 3924 3970 3980
refl 3956
law 3982
subst 3959 3955 3924 3981 3983
+ 3919 1
+ 102 567
= 3985 3986
+ 288 5
+ 3988 1
= 3989 3939
all 3990
spec 23 84 2318
spec 3991 102 3992
spec 3987 3917 3993
subst 3922 3956 3925 3984 3994
subst 3922 3925 3908 3954 3995
+ 3906 2327
+ 3919 2331
= 3998 3985
+ 1 84
= 3935 4000
spec 15 37 2318
spec 4001 17 4002
refl 3997
law 4004
subst 3999 2327 3917 4003 4005
+ 1 2331
= 3886 4007
spec 3965 84 3966
refl 3896
law 4010
subst 4008 2833 3906 4009 4011
subst 3916 3997 3918 4006 4012
subst 3916 3918 3908 3996 4013
refl 3897
law 4015
subst 3915 3896 3908 4014 4016
subst 3910 3911 3908 3913 4017
subst 3909 3897 3908 4018 4016
+ 17 84
+ 3923 4020
+ 3926 3923
= 4022 1
+ 17 3906
+ 37 4024
+ 84 38
+ 37 3935
= 4026 4027
+ 102 8
+ 5 149
= 4029 4030
all 4031
spec 29 37 2318
spec 4032 17 4033
spec 4028 3906 4034
+ 102 4020
+ 37 4036
+ 288 3923
+ 84 4038
= 4039 3935
= 4038 1
+ 17 2833
+ 37 2837
= 4043 38
refl 4042
law 4045
subst 4044 2833 3906 4009 4046
spec 3973 84 3979
subst 4041 4042 4024 4047 4048
refl 4037
law 4050
subst 4040 4036 4024 4049 4051
+ 3926 1
+ 84 567
= 4053 4054
+ 102 5
+ 4056 1
= 4057 4029
all 4058
spec 23 37 2318
spec 4059 102 4060
spec 4055 4020 4061
subst 4023 4037 4025 4052 4062
subst 4023 4025 3908 4035 4063
+ 3923 3860
+ 3926 3857
= 4066 4053
= 3857 1
+ 4020 0
add0 4020
law 4070
= 3857 3914
+ 1 102
= 149 4073
spec 15 84 2318
spec 4074 17 4075
refl 3860
law 4077
subst 4072 3859 4020 4076 4078
subst 4068 4069 4020 4071 4079
refl 4065
law 4081
subst 4067 3860 4020 4080 4082
+ 1 3857
= 3904 4084
= 3903 1
+ 3923 0
add0 3923
law 4088
= 3903 3914
refl 3857
law 4091
subst 4090 3856 3923 3967 4092
subst 4086 4087 3923 4089 4093
refl 3901
law 4095
subst 4085 3857 3923 4094 4096
subst 3905 4065 4021 4083 4097
subst 3905 4021 3908 4064 4098
subst 3905 3908 3897 4019 4099
+ 1 3855
= 4101 3904
= 1 3898
refl 3855
law 4104
subst 4103 3855 3857 2318 4105
+ 3903 1
= 4107 3904
= 1 3855
refl 567
law 4110
subst 4109 567 3860 2318 4111
subst 4108 3860 567 4112 4096
subst 4102 3857 3855 4106 4113
subst 3900 3901 3897 4100 4114
+ 288 417
+ 5 4116
+ 1 4117
= 1 3899
+ 5 417
+ 4120 3964
+ 17 154
+ 4122 4120
= 4123 1
+ 1 4116
+ 5 4125
+ 37 8
+ 5 38
= 4127 4128
all 4129
spec 29 5 2318
spec 4130 1 4131
spec 27 4116 4132
+ 417 3964
+ 5 4134
+ 154 4120
+ 17 4136
= 4137 25
= 4136 1
+ 1 3340
+ 5 3344
= 4141 8
+ 154 1
+ 1 154
= 4143 4144
spec 15 417 2318
spec 4145 288 4146
refl 4140
law 4148
subst 4142 3340 4116 4147 4149
+ 154 8
+ 5 4143
= 4151 4152
+ 550 8
+ 550 1
+ 5 4155
= 4154 4156
all 4157
spec 29 417 2318
spec 4158 1 4159
spec 4153 288 4160
subst 4139 4140 4125 4150 4161
refl 4135
law 4163
subst 4138 4134 4125 4162 4164
+ 4122 1
+ 17 4143
= 4166 4167
+ 37 5
+ 4169 1
= 4170 4127
all 4171
spec 23 5 2318
spec 4172 417 4173
spec 4168 3964 4174
subst 4124 4135 4126 4165 4175
subst 4124 4126 4118 4133 4176
+ 4120 567
+ 4122 3855
= 4179 4166
+ 1 417
= 999 4181
spec 15 288 2318
spec 4182 1 4183
refl 4178
law 4185
subst 4180 567 3964 4184 4186
= 3899 4101
spec 4145 5 4146
refl 3895
law 4190
subst 4188 3855 4120 4189 4191
subst 3900 4178 4121 4187 4192
subst 3900 4121 4118 4177 4193
subst 4119 3895 4118 4194 4191
+ 4116 13
+ 417 154
+ 5 17
+ 4197 4198
= 4199 1
+ 1 4120
+ 288 4201
+ 5 4122
+ 417 4203
= 4204 1
+ 288 4120
+ 1 4206
+ 417 4122
+ 5 4208
= 4209 8
+ 417 25
+ 17 999
= 4211 4212
all 4153
spec 29 288 2318
spec 4214 5 4215
spec 4213 417 4216
refl 4207
law 4218
subst 4210 4206 4117 4217 4219
spec 4214 1 4215
spec 3976 4120 4221
subst 4205 4207 4118 4220 4222
+ 417 13
+ 288 4224
+ 154 4198
+ 417 4226
= 4227 999
= 4226 1
+ 5 3898
= 4230 8
refl 4101
law 4232
subst 4231 3855 4120 4189 4233
spec 4153 5 4160
subst 4229 4101 4201 4234 4235
refl 4225
law 4237
subst 4228 4224 4201 4236 4238
+ 4197 1
+ 417 4143
= 4240 4241
+ 154 5
+ 4243 1
= 4244 4151
all 4245
spec 23 288 2318
spec 4246 417 4247
spec 4242 13 4248
subst 4200 4225 4202 4239 4249
subst 4200 4202 4118 4223 4250
+ 4116 8
+ 4197 18
= 4253 4240
+ 1 17
= 25 4255
spec 15 5 2318
spec 4256 1 4257
refl 4252
law 4259
subst 4254 8 13 4258 4260
+ 1 18
= 3893 4262
+ 3340 8
refl 4264
law 4265
subst 4263 3340 4116 4147 4266
subst 3894 4252 4196 4261 4267
subst 3894 4196 4118 4251 4268
subst 3894 4118 3895 4195 4269
subst 3894 3895 3897 4115 4270
subst 3888 8 154 3892 4271
subst 3880 2327 550 3884 4272
subst 3873 2833 140 3877 4273
subst 3865 3340 123 3869 4274
intro 4275
= 0 894
imp 4277 32
all 4278
imp 4279 32
imp 4280 32
* 65 1257
s 4282
= 57 4283
imp 4284 32
all 4285
imp 4286 32
* 1 4283
+ 4288 17
= 1667 4289
imp 4290 32
all 4291
imp 4292 32
imp 4293 32
imp 4287 4294
imp 4295 32
* 65 1488
s 4297
= 7 4298
imp 4299 32
all 4300
imp 4301 32
* 1 4298
+ 4303 5
= 1250 4304
imp 4305 32
all 4306
imp 4307 32
imp 4308 32
imp 4302 4309
imp 4310 32
imp 4311 1201
imp 4296 4312
all 4313
all 4314
imp 4281 4315
* 65 869
s 4317
= 57 4318
imp 4319 32
all 4320
imp 4321 32
* 1 4318
+ 4323 17
= 451 4324
imp 4325 32
all 4326
imp 4327 32
imp 4328 32
imp 4322 4329
imp 4330 32
imp 3410 1118
imp 4332 32
imp 4333 32
imp 4331 4334
imp 4335 32
imp 4336 32
all 4337
imp 4338 32
imp 4339 32
all 4340
imp 4341 32
= 57 4298
imp 4343 32
all 4344
imp 4345 32
+ 4303 17
= 1250 4347
imp 4348 32
all 4349
imp 4350 32
imp 4351 32
imp 4346 4352
imp 4353 32
= 288 317
imp 4355 32
imp 3410 4356
imp 4357 32
imp 4358 32
imp 4354 4359
imp 4360 32
imp 4361 32
all 4362
imp 4363 32
imp 4364 32
all 4365
imp 4366 32
= 154 317
imp 4368 32
imp 3410 4369
imp 4370 32
imp 4371 32
imp 4296 4372
imp 4373 32
imp 4374 32
all 4375
imp 4376 32
imp 4377 32
all 4378
imp 4379 32
* 56 741
s 4381
= 7 4382
imp 4383 32
all 4384
imp 4385 32
* 1 4382
+ 4387 5
= 172 4388
imp 4389 32
all 4390
imp 4391 32
imp 4392 32
imp 4386 4393
imp 4394 32
* 85 1257
s 4396
= 57 4397
imp 4398 32
all 4399
imp 4400 32
* 1 4397
+ 4402 17
= 1667 4403
imp 4404 32
all 4405
imp 4406 32
imp 4407 32
imp 4401 4408
imp 4409 32
* 85 1869
s 4411
= 7 4412
imp 4413 32
all 4414
imp 4415 32
* 1 4412
+ 4417 5
= 2127 4418
imp 4419 32
all 4420
imp 4421 32
imp 4422 32
imp 4416 4423
imp 4424 32
imp 4425 907
imp 4426 32
imp 4427 32
imp 4410 4428
imp 4429 32
imp 4430 32
all 4431
imp 4432 32
imp 4433 32
all 4434
imp 4435 32
imp 4395 4436
imp 1009 4437
all 4438
all 4439
* 56 869
s 4441
= 7 4442
imp 4443 32
all 4444
imp 4445 32
* 1 4442
+ 4447 5
= 451 4448
imp 4449 32
all 4450
imp 4451 32
imp 4452 32
imp 4446 4453
imp 4454 32
= 57 4412
imp 4456 32
all 4457
imp 4458 32
+ 4417 17
= 2127 4460
imp 4461 32
all 4462
imp 4463 32
imp 4464 32
imp 4459 4465
imp 4466 32
= 7 4397
imp 4468 32
all 4469
imp 4470 32
+ 4402 5
= 1667 4472
imp 4473 32
all 4474
imp 4475 32
imp 4476 32
imp 4471 4477
imp 4478 32
imp 4479 907
imp 4480 32
imp 4481 32
imp 4467 4482
imp 4483 32
imp 4484 32
all 4485
imp 4486 32
imp 4487 32
all 4488
imp 4489 32
imp 4455 4490
imp 1009 4491
all 4492
all 4493
= 66 428
imp 4495 32
all 4496
imp 4497 32
= 66 449
imp 4499 32
all 4500
imp 4501 32
* 56 451
s 4503
= 7 4504
imp 4505 32
all 4506
imp 4507 32
* 1 4504
+ 4509 5
= 1488 4510
imp 4511 32
all 4512
imp 4513 32
imp 4514 32
imp 4508 4515
imp 4516 32
* 85 2127
s 4518
= 57 4519
imp 4520 32
all 4521
imp 4522 32
* 1 4519
+ 4524 17
= 2247 4525
imp 4526 32
all 4527
imp 4528 32
imp 4529 32
imp 4523 4530
imp 4531 32
* 85 1667
s 4533
= 7 4534
imp 4535 32
all 4536
imp 4537 32
* 1 4534
+ 4539 5
= 1869 4540
imp 4541 32
all 4542
imp 4543 32
imp 4544 32
imp 4538 4545
imp 4546 32
imp 4547 907
imp 4548 32
imp 4549 32
imp 4532 4550
imp 4551 32
imp 4552 32
all 4553
imp 4554 32
imp 4555 32
all 4556
imp 4557 32
imp 4517 4558
imp 745 4559
all 4560
all 4561
* 56 172
s 4563
= 7 4564
imp 4565 32
all 4566
imp 4567 32
* 1 4564
+ 4569 5
= 869 4570
imp 4571 32
all 4572
imp 4573 32
imp 4574 32
imp 4568 4575
imp 4576 32
= 57 4534
imp 4578 32
all 4579
imp 4580 32
+ 4539 17
= 1869 4582
imp 4583 32
all 4584
imp 4585 32
imp 4586 32
imp 4581 4587
imp 4588 32
= 7 4519
imp 4590 32
all 4591
imp 4592 32
+ 4524 5
= 2247 4594
imp 4595 32
all 4596
imp 4597 32
imp 4598 32
imp 4593 4599
imp 4600 32
imp 4601 907
imp 4602 32
imp 4603 32
imp 4589 4604
imp 4605 32
imp 4606 32
all 4607
imp 4608 32
imp 4609 32
all 4610
imp 4611 32
imp 4577 4612
imp 745 4613
all 4614
all 4615
* 65 1667
s 4617
= 57 4618
imp 4619 32
all 4620
imp 4621 32
* 1 4618
+ 4623 17
= 1869 4624
imp 4625 32
all 4626
imp 4627 32
imp 4628 32
imp 4622 4629
imp 4630 32
= 550 317
imp 4632 32
imp 3646 4633
imp 4634 32
imp 4635 32
imp 4631 4636
imp 4637 32
imp 4638 32
all 4639
imp 4640 32
imp 4641 32
all 4642
imp 4643 32
* 65 1250
s 4645
= 57 4646
imp 4647 32
all 4648
imp 4649 32
* 1 4646
+ 4651 17
= 1257 4652
imp 4653 32
all 4654
imp 4655 32
imp 4656 32
imp 4650 4657
imp 4658 32
= 417 317
imp 4660 32
imp 3646 4661
imp 4662 32
imp 4663 32
imp 4659 4664
imp 4665 32
imp 4666 32
all 4667
imp 4668 32
imp 4669 32
all 4670
imp 4671 32
* 65 451
s 4673
= 57 4674
imp 4675 32
all 4676
imp 4677 32
* 1 4674
+ 4679 17
= 1488 4680
imp 4681 32
all 4682
imp 4683 32
imp 4684 32
imp 4678 4685
imp 4686 32
imp 3646 1090
imp 4688 32
imp 4689 32
imp 4687 4690
imp 4691 32
imp 4692 32
all 4693
imp 4694 32
imp 4695 32
all 4696
imp 4697 32
= 7 4646
imp 4699 32
all 4700
imp 4701 32
+ 4651 5
= 1257 4703
imp 4704 32
all 4705
imp 4706 32
imp 4707 32
imp 4702 4708
imp 4709 32
imp 4710 1201
imp 4631 4711
all 4712
all 4713
imp 4281 4714
= 999 3857
imp 4715 4716
imp 3657 4717
imp 4698 4718
imp 4672 4719
imp 4644 4720
imp 4616 4721
imp 4562 4722
imp 4502 4723
= 66 216
imp 4725 32
all 4726
imp 4727 32
* 56 1488
s 4729
= 7 4730
imp 4731 32
all 4732
imp 4733 32
* 1 4730
+ 4735 5
= 1250 4736
imp 4737 32
all 4738
imp 4739 32
imp 4740 32
imp 4734 4741
imp 4742 32
* 85 2247
s 4744
= 57 4745
imp 4746 32
all 4747
imp 4748 32
* 1 4745
+ 4750 17
= 3187 4751
imp 4752 32
all 4753
imp 4754 32
imp 4755 32
imp 4749 4756
imp 4757 32
imp 4758 4428
imp 4759 32
imp 4760 32
all 4761
imp 4762 32
imp 4763 32
all 4764
imp 4765 32
imp 4743 4766
imp 176 4767
all 4768
all 4769
= 7 4745
imp 4771 32
all 4772
imp 4773 32
+ 4750 5
= 3187 4775
imp 4776 32
all 4777
imp 4778 32
imp 4779 32
imp 4774 4780
imp 4781 32
imp 4782 907
imp 4783 32
imp 4784 32
imp 4467 4785
imp 4786 32
imp 4787 32
all 4788
imp 4789 32
imp 4790 32
all 4791
imp 4792 32
imp 4455 4793
imp 176 4794
all 4795
all 4796
* 65 1869
s 4798
= 57 4799
imp 4800 32
all 4801
imp 4802 32
* 1 4799
+ 4804 17
= 2127 4805
imp 4806 32
all 4807
imp 4808 32
imp 4809 32
imp 4803 4810
imp 4811 32
= 2499 0
imp 4813 32
all 4814
imp 4815 32
imp 4816 147
= 2 741
imp 4818 32
all 4819
imp 4820 32
= 1394 451
imp 2544 1417
imp 4823 32
imp 4824 32
imp 4822 4825
imp 4826 32
imp 4827 32
all 4828
imp 4829 32
imp 4830 32
all 4831
imp 4832 32
imp 4833 32
all 4834
imp 4835 32
imp 4836 32
all 4837
imp 4838 32
imp 4821 4839
imp 4840 32
imp 4817 4841
imp 4842 32
= 140 317
imp 4844 32
imp 4843 4845
imp 4846 32
imp 4847 32
imp 4812 4848
imp 4849 32
imp 4850 32
all 4851
imp 4852 32
imp 4853 32
all 4854
imp 4855 32
imp 4843 4369
imp 4857 32
imp 4858 32
imp 4296 4859
imp 4860 32
imp 4861 32
all 4862
imp 4863 32
imp 4864 32
all 4865
imp 4866 32
imp 4843 1146
imp 4868 32
imp 4869 32
imp 4354 4870
imp 4871 32
imp 4872 32
all 4873
imp 4874 32
imp 4875 32
all 4876
imp 4877 32
imp 4843 349
imp 4879 32
imp 4880 32
imp 4331 4881
imp 4882 32
imp 4883 32
all 4884
imp 4885 32
imp 4886 32
all 4887
imp 4888 32
= 7 4283
imp 4890 32
all 4891
imp 4892 32
+ 4288 5
= 1667 4894
imp 4895 32
all 4896
imp 4897 32
imp 4898 32
imp 4893 4899
imp 4900 32
imp 4901 1201
imp 4812 4902
all 4903
all 4904
imp 4281 4905
+ 3988 0
= 4143 4907
imp 4906 4908
imp 4889 4909
imp 4878 4910
imp 4867 4911
imp 4856 4912
imp 4797 4913
imp 4770 4914
imp 4728 4915
all 4916
= 66 741
imp 4918 32
all 4919
imp 4920 32
* 56 1250
s 4922
= 7 4923
imp 4924 32
all 4925
imp 4926 32
* 1 4923
+ 4928 5
= 1257 4929
imp 4930 32
all 4931
imp 4932 32
imp 4933 32
imp 4927 4934
imp 4935 32
* 85 3187
s 4937
= 57 4938
imp 4939 32
all 4940
imp 4941 32
* 1 4938
+ 4943 17
= 3523 4944
imp 4945 32
all 4946
imp 4947 32
imp 4948 32
imp 4942 4949
imp 4950 32
imp 4951 4604
imp 4952 32
imp 4953 32
all 4954
imp 4955 32
imp 4956 32
all 4957
imp 4958 32
imp 4936 4959
imp 2011 4960
all 4961
all 4962
= 7 4938
imp 4964 32
all 4965
imp 4966 32
+ 4943 5
= 3523 4968
imp 4969 32
all 4970
imp 4971 32
imp 4972 32
imp 4967 4973
imp 4974 32
imp 4975 907
imp 4976 32
imp 4977 32
imp 4532 4978
imp 4979 32
imp 4980 32
all 4981
imp 4982 32
imp 4983 32
all 4984
imp 4985 32
imp 4517 4986
imp 2011 4987
all 4988
all 4989
* 65 2127
s 4991
= 57 4992
imp 4993 32
all 4994
imp 4995 32
* 1 4992
+ 4997 17
= 2247 4998
imp 4999 32
all 5000
imp 5001 32
imp 5002 32
imp 4996 5003
imp 5004 32
= 2670 0
imp 5006 32
all 5007
imp 5008 32
imp 5009 147
= 2 172
imp 5011 32
all 5012
imp 5013 32
= 1394 1488
imp 2715 1417
imp 5016 32
imp 5017 32
imp 5015 5018
imp 5019 32
imp 5020 32
all 5021
imp 5022 32
imp 5023 32
all 5024
imp 5025 32
imp 5026 32
all 5027
imp 5028 32
imp 5029 32
all 5030
imp 5031 32
imp 5014 5032
imp 5033 32
imp 5010 5034
imp 5035 32
= 123 317
imp 5037 32
imp 5036 5038
imp 5039 32
imp 5040 32
imp 5005 5041
imp 5042 32
imp 5043 32
all 5044
imp 5045 32
imp 5046 32
all 5047
imp 5048 32
imp 5036 1118
imp 5050 32
imp 5051 32
imp 4631 5052
imp 5053 32
imp 5054 32
all 5055
imp 5056 32
imp 5057 32
all 5058
imp 5059 32
imp 5036 1146
imp 5061 32
imp 5062 32
imp 4659 5063
imp 5064 32
imp 5065 32
all 5066
imp 5067 32
imp 5068 32
all 5069
imp 5070 32
imp 5036 349
imp 5072 32
imp 5073 32
imp 4687 5074
imp 5075 32
imp 5076 32
all 5077
imp 5078 32
imp 5079 32
all 5080
imp 5081 32
= 7 4618
imp 5083 32
all 5084
imp 5085 32
+ 4623 5
= 1869 5087
imp 5088 32
all 5089
imp 5090 32
imp 5091 32
imp 5086 5092
imp 5093 32
imp 5094 1201
imp 5005 5095
all 5096
all 5097
imp 4281 5098
= 4155 1207
imp 5099 5100
imp 5082 5101
imp 5071 5102
imp 5060 5103
imp 5049 5104
imp 4990 5105
imp 4963 5106
imp 4921 5107
all 5108
all 5109
= 66 172
imp 5111 32
all 5112
imp 5113 32
* 56 1257
s 5115
= 7 5116
imp 5117 32
all 5118
imp 5119 32
* 1 5116
+ 5121 5
= 1667 5122
imp 5123 32
all 5124
imp 5125 32
imp 5126 32
imp 5120 5127
imp 5128 32
* 85 3523
s 5130
= 57 5131
imp 5132 32
all 5133
imp 5134 32
* 1 5131
+ 5136 17
= 3695 5137
imp 5138 32
all 5139
imp 5140 32
imp 5141 32
imp 5135 5142
imp 5143 32
imp 5144 4785
imp 5145 32
imp 5146 32
all 5147
imp 5148 32
imp 5149 32
all 5150
imp 5151 32
imp 5129 5152
imp 455 5153
all 5154
all 5155
= 7 5131
imp 5157 32
all 5158
imp 5159 32
+ 5136 5
= 3695 5161
imp 5162 32
all 5163
imp 5164 32
imp 5165 32
imp 5160 5166
imp 5167 32
imp 5168 907
imp 5169 32
imp 5170 32
imp 4758 5171
imp 5172 32
imp 5173 32
all 5174
imp 5175 32
imp 5176 32
all 5177
imp 5178 32
imp 4743 5179
imp 455 5180
all 5181
all 5182
* 65 2247
s 5184
= 57 5185
imp 5186 32
all 5187
imp 5188 32
* 1 5185
+ 5190 17
= 3187 5191
imp 5192 32
all 5193
imp 5194 32
imp 5195 32
imp 5189 5196
imp 5197 32
= 3005 0
imp 5199 32
all 5200
imp 5201 32
imp 5202 147
= 2 869
imp 5204 32
all 5205
imp 5206 32
= 1394 1250
imp 3050 1417
imp 5209 32
imp 5210 32
imp 5208 5211
imp 5212 32
imp 5213 32
all 5214
imp 5215 32
imp 5216 32
all 5217
imp 5218 32
imp 5219 32
all 5220
imp 5221 32
imp 5222 32
all 5223
imp 5224 32
imp 5207 5225
imp 5226 32
imp 5203 5227
imp 5228 32
imp 5229 1090
imp 5230 32
imp 5231 32
imp 5198 5232
imp 5233 32
imp 5234 32
all 5235
imp 5236 32
imp 5237 32
all 5238
imp 5239 32
imp 5229 1118
imp 5241 32
imp 5242 32
imp 4812 5243
imp 5244 32
imp 5245 32
all 5246
imp 5247 32
imp 5248 32
all 5249
imp 5250 32
imp 5229 1146
imp 5252 32
imp 5253 32
imp 4296 5254
imp 5255 32
imp 5256 32
all 5257
imp 5258 32
imp 5259 32
all 5260
imp 5261 32
imp 5229 349
imp 5263 32
imp 5264 32
imp 4354 5265
imp 5266 32
imp 5267 32
all 5268
imp 5269 32
imp 5270 32
all 5271
imp 5272 32
= 7 4799
imp 5274 32
all 5275
imp 5276 32
+ 4804 5
= 2127 5278
imp 5279 32
all 5280
imp 5281 32
imp 5282 32
imp 5277 5283
imp 5284 32
imp 5285 1201
imp 5198 5286
all 5287
all 5288
imp 4281 5289
imp 5290 1208
imp 5273 5291
imp 5262 5292
imp 5251 5293
imp 5240 5294
imp 5183 5295
imp 5156 5296
imp 5114 5297
all 5298
all 5299
all 5300
= 215 869
imp 5302 32
all 5303
imp 5304 32
* 56 1667
s 5306
= 7 5307
imp 5308 32
all 5309
imp 5310 32
* 1 5307
+ 5312 5
= 1869 5313
imp 5314 32
all 5315
imp 5316 32
imp 5317 32
imp 5311 5318
imp 5319 32
* 85 3695
s 5321
= 57 5322
imp 5323 32
all 5324
imp 5325 32
v n31
* 1 5322
+ 5328 17
= 5327 5329
imp 5330 32
all 5331
imp 5332 32
imp 5333 32
imp 5326 5334
imp 5335 32
imp 5336 4978
imp 5337 32
imp 5338 32
all 5339
imp 5340 32
imp 5341 32
all 5342
imp 5343 32
imp 5320 5344
imp 1572 5345
all 5346
all 5347
= 7 5322
imp 5349 32
all 5350
imp 5351 32
+ 5328 5
= 5327 5353
imp 5354 32
all 5355
imp 5356 32
imp 5357 32
imp 5352 5358
imp 5359 32
imp 5360 907
imp 5361 32
imp 5362 32
imp 4951 5363
imp 5364 32
imp 5365 32
all 5366
imp 5367 32
imp 5368 32
all 5369
imp 5370 32
imp 4936 5371
imp 1572 5372
all 5373
all 5374
* 560 3187
s 5376
= 57 5377
imp 5378 32
all 5379
imp 5380 32
* 1 5377
+ 5382 17
= 3523 5383
imp 5384 32
all 5385
imp 5386 32
imp 5387 32
imp 5381 5388
imp 5389 32
= 3176 417
imp 5391 32
all 5392
imp 5393 32
imp 5394 147
= 999 451
imp 5396 32
all 5397
imp 5398 32
= 1004 1257
imp 3222 1067
imp 5401 32
imp 5402 32
imp 5400 5403
imp 5404 32
imp 5405 32
all 5406
imp 5407 32
imp 5408 32
all 5409
imp 5410 32
imp 5411 32
all 5412
imp 5413 32
imp 5414 32
all 5415
imp 5416 32
imp 5399 5417
imp 5418 32
imp 5395 5419
imp 5420 32
imp 5421 1090
imp 5422 32
imp 5423 32
imp 5390 5424
imp 5425 32
imp 5426 32
all 5427
imp 5428 32
imp 5429 32
all 5430
imp 5431 32
* 560 2127
s 5433
= 57 5434
imp 5435 32
all 5436
imp 5437 32
* 1 5434
+ 5439 17
= 2247 5440
imp 5441 32
all 5442
imp 5443 32
imp 5444 32
imp 5438 5445
imp 5446 32
imp 5421 1118
imp 5448 32
imp 5449 32
imp 5447 5450
imp 5451 32
imp 5452 32
all 5453
imp 5454 32
imp 5455 32
all 5456
imp 5457 32
* 560 1667
s 5459
= 57 5460
imp 5461 32
all 5462
imp 5463 32
* 1 5460
+ 5465 17
= 1869 5466
imp 5467 32
all 5468
imp 5469 32
imp 5470 32
imp 5464 5471
imp 5472 32
imp 5421 1146
imp 5474 32
imp 5475 32
imp 5473 5476
imp 5477 32
imp 5478 32
all 5479
imp 5480 32
imp 5481 32
all 5482
imp 5483 32
* 560 1250
s 5485
= 57 5486
imp 5487 32
all 5488
imp 5489 32
* 1 5486
+ 5491 17
= 1257 5492
imp 5493 32
all 5494
imp 5495 32
imp 5496 32
imp 5490 5497
imp 5498 32
imp 5421 349
imp 5500 32
imp 5501 32
imp 5499 5502
imp 5503 32
imp 5504 32
all 5505
imp 5506 32
imp 5507 32
all 5508
imp 5509 32
= 7 5434
imp 5511 32
all 5512
imp 5513 32
+ 5439 5
= 2247 5515
imp 5516 32
all 5517
imp 5518 32
imp 5519 32
imp 5514 5520
imp 5521 32
imp 5522 1201
imp 5390 5523
all 5524
all 5525
imp 1188 5526
imp 5527 1208
imp 5510 5528
imp 5484 5529
imp 5458 5530
imp 5432 5531
imp 5375 5532
imp 5348 5533
imp 5305 5534
all 5535
all 5536
all 5537
all 5538
= 215 451
imp 5540 32
all 5541
imp 5542 32
* 56 1869
s 5544
= 7 5545
imp 5546 32
all 5547
imp 5548 32
* 1 5545
+ 5550 5
= 2127 5551
imp 5552 32
all 5553
imp 5554 32
imp 5555 32
imp 5549 5556
imp 5557 32
* 85 5327
s 5559
= 57 5560
imp 5561 32
all 5562
imp 5563 32
v n32
* 1 5560
+ 5566 17
= 5565 5567
imp 5568 32
all 5569
imp 5570 32
imp 5571 32
imp 5564 5572
imp 5573 32
imp 5574 5171
imp 5575 32
imp 5576 32
all 5577
imp 5578 32
imp 5579 32
all 5580
imp 5581 32
imp 5558 5582
imp 1281 5583
all 5584
all 5585
= 7 5560
imp 5587 32
all 5588
imp 5589 32
+ 5566 5
= 5565 5591
imp 5592 32
all 5593
imp 5594 32
imp 5595 32
imp 5590 5596
imp 5597 32
imp 5598 907
imp 5599 32
imp 5600 32
imp 5144 5601
imp 5602 32
imp 5603 32
all 5604
imp 5605 32
imp 5606 32
all 5607
imp 5608 32
imp 5129 5609
imp 1281 5610
all 5611
all 5612
* 560 3523
s 5614
= 57 5615
imp 5616 32
all 5617
imp 5618 32
* 1 5615
+ 5620 17
= 3695 5621
imp 5622 32
all 5623
imp 5624 32
imp 5625 32
imp 5619 5626
imp 5627 32
imp 5628 1093
imp 5629 32
imp 5630 32
all 5631
imp 5632 32
imp 5633 32
all 5634
imp 5635 32
* 560 2247
s 5637
= 57 5638
imp 5639 32
all 5640
imp 5641 32
* 1 5638
+ 5643 17
= 3187 5644
imp 5645 32
all 5646
imp 5647 32
imp 5648 32
imp 5642 5649
imp 5650 32
imp 5651 1121
imp 5652 32
imp 5653 32
all 5654
imp 5655 32
imp 5656 32
all 5657
imp 5658 32
* 560 1869
s 5660
= 57 5661
imp 5662 32
all 5663
imp 5664 32
* 1 5661
+ 5666 17
= 2127 5667
imp 5668 32
all 5669
imp 5670 32
imp 5671 32
imp 5665 5672
imp 5673 32
imp 5674 1149
imp 5675 32
imp 5676 32
all 5677
imp 5678 32
imp 5679 32
all 5680
imp 5681 32
* 560 1257
s 5683
= 57 5684
imp 5685 32
all 5686
imp 5687 32
* 1 5684
+ 5689 17
= 1667 5690
imp 5691 32
all 5692
imp 5693 32
imp 5694 32
imp 5688 5695
imp 5696 32
imp 5697 1175
imp 5698 32
imp 5699 32
all 5700
imp 5701 32
imp 5702 32
all 5703
imp 5704 32
= 7 5638
imp 5706 32
all 5707
imp 5708 32
+ 5643 5
= 3187 5710
imp 5711 32
all 5712
imp 5713 32
imp 5714 32
imp 5709 5715
imp 5716 32
imp 5717 1201
imp 5628 5718
all 5719
all 5720
imp 1188 5721
imp 5722 1208
imp 5705 5723
imp 5682 5724
imp 5659 5725
imp 5636 5726
imp 5613 5727
imp 5586 5728
imp 5543 5729
all 5730
all 5731
all 5732
all 5733
all 5734
* 56 2127
s 5736
= 7 5737
imp 5738 32
all 5739
imp 5740 32
* 1 5737
+ 5742 5
= 2247 5743
imp 5744 32
all 5745
imp 5746 32
imp 5747 32
imp 5741 5748
imp 5749 32
* 85 5565
s 5751
= 57 5752
imp 5753 32
all 5754
imp 5755 32
v n33
* 1 5752
+ 5758 17
= 5757 5759
imp 5760 32
all 5761
imp 5762 32
imp 5763 32
imp 5756 5764
imp 5765 32
imp 5766 5363
imp 5767 32
imp 5768 32
all 5769
imp 5770 32
imp 5771 32
all 5772
imp 5773 32
imp 5750 5774
imp 847 5775
all 5776
all 5777
= 7 5752
imp 5779 32
all 5780
imp 5781 32
+ 5758 5
= 5757 5783
imp 5784 32
all 5785
imp 5786 32
imp 5787 32
imp 5782 5788
imp 5789 32
imp 5790 907
imp 5791 32
imp 5792 32
imp 5336 5793
imp 5794 32
imp 5795 32
all 5796
imp 5797 32
imp 5798 32
all 5799
imp 5800 32
imp 5320 5801
imp 847 5802
all 5803
all 5804
* 560 3695
s 5806
= 57 5807
imp 5808 32
all 5809
imp 5810 32
* 1 5807
+ 5812 17
= 5327 5813
imp 5814 32
all 5815
imp 5816 32
imp 5817 32
imp 5811 5818
imp 5819 32
imp 5820 1093
imp 5821 32
imp 5822 32
all 5823
imp 5824 32
imp 5825 32
all 5826
imp 5827 32
imp 5390 1121
imp 5829 32
imp 5830 32
all 5831
imp 5832 32
imp 5833 32
all 5834
imp 5835 32
imp 5447 1149
imp 5837 32
imp 5838 32
all 5839
imp 5840 32
imp 5841 32
all 5842
imp 5843 32
imp 5473 1175
imp 5845 32
imp 5846 32
all 5847
imp 5848 32
imp 5849 32
all 5850
imp 5851 32
= 7 5377
imp 5853 32
all 5854
imp 5855 32
+ 5382 5
= 3523 5857
imp 5858 32
all 5859
imp 5860 32
imp 5861 32
imp 5856 5862
imp 5863 32
imp 5864 1201
imp 5820 5865
all 5866
all 5867
imp 1188 5868
imp 5869 1208
imp 5852 5870
imp 5844 5871
imp 5836 5872
imp 5828 5873
imp 5805 5874
imp 5778 5875
imp 843 5876
all 5877
all 5878
all 5879
all 5880
all 5881
all 5882
* 56 2247
s 5884
= 7 5885
imp 5886 32
all 5887
imp 5888 32
* 1 5885
+ 5890 5
= 3187 5891
imp 5892 32
all 5893
imp 5894 32
imp 5895 32
imp 5889 5896
imp 5897 32
* 85 5757
s 5899
= 57 5900
imp 5901 32
all 5902
imp 5903 32
v n34
* 1 5900
+ 5906 17
= 5905 5907
imp 5908 32
all 5909
imp 5910 32
imp 5911 32
imp 5904 5912
imp 5913 32
imp 5914 5601
imp 5915 32
imp 5916 32
all 5917
imp 5918 32
imp 5919 32
all 5920
imp 5921 32
imp 5898 5922
imp 847 5923
all 5924
all 5925
= 2127 930
imp 5927 32
all 5928
imp 5929 32
imp 5930 32
imp 928 5931
imp 5932 32
= 7 5900
imp 5934 32
all 5935
imp 5936 32
+ 5906 5
= 5905 5938
imp 5939 32
all 5940
imp 5941 32
imp 5942 32
imp 5937 5943
imp 5944 32
imp 5945 907
imp 5946 32
imp 5947 32
imp 5574 5948
imp 5949 32
imp 5950 32
all 5951
imp 5952 32
imp 5953 32
all 5954
imp 5955 32
imp 5933 5956
imp 847 5957
all 5958
all 5959
* 560 5327
s 5961
= 57 5962
imp 5963 32
all 5964
imp 5965 32
* 1 5962
+ 5967 17
= 5565 5968
imp 5969 32
all 5970
imp 5971 32
imp 5972 32
imp 5966 5973
imp 5974 32
imp 5975 1093
imp 5976 32
imp 5977 32
all 5978
imp 5979 32
imp 5980 32
all 5981
imp 5982 32
imp 5628 1121
imp 5984 32
imp 5985 32
all 5986
imp 5987 32
imp 5988 32
all 5989
imp 5990 32
imp 5651 1149
imp 5992 32
imp 5993 32
all 5994
imp 5995 32
imp 5996 32
all 5997
imp 5998 32
= 2127 1165
imp 6000 32
all 6001
imp 6002 32
imp 6003 32
imp 1163 6004
imp 6005 32
imp 6006 1175
imp 6007 32
imp 6008 32
all 6009
imp 6010 32
imp 6011 32
all 6012
imp 6013 32
= 7 5615
imp 6015 32
all 6016
imp 6017 32
+ 5620 5
= 3695 6019
imp 6020 32
all 6021
imp 6022 32
imp 6023 32
imp 6018 6024
imp 6025 32
imp 6026 1201
imp 5975 6027
all 6028
all 6029
imp 1188 6030
imp 6031 1208
imp 6014 6032
imp 5999 6033
imp 5991 6034
imp 5983 6035
imp 5960 6036
imp 5926 6037
imp 843 6038
all 6039
all 6040
all 6041
all 6042
all 6043
all 6044
all 6045
* 56 3187
s 6047
= 7 6048
imp 6049 32
all 6050
imp 6051 32
* 1 6048
+ 6053 5
= 3523 6054
imp 6055 32
all 6056
imp 6057 32
imp 6058 32
imp 6052 6059
imp 6060 32
* 85 5905
s 6062
= 57 6063
imp 6064 32
all 6065
imp 6066 32
v n35
* 1 6063
+ 6069 17
= 6068 6070
imp 6071 32
all 6072
imp 6073 32
imp 6074 32
imp 6067 6075
imp 6076 32
imp 6077 5793
imp 6078 32
imp 6079 32
all 6080
imp 6081 32
imp 6082 32
all 6083
imp 6084 32
imp 6061 6085
imp 847 6086
all 6087
all 6088
= 7 6063
imp 6090 32
all 6091
imp 6092 32
+ 6069 5
= 6068 6094
imp 6095 32
all 6096
imp 6097 32
imp 6098 32
imp 6093 6099
imp 6100 32
imp 6101 907
imp 6102 32
imp 6103 32
imp 5766 6104
imp 6105 32
imp 6106 32
all 6107
imp 6108 32
imp 6109 32
all 6110
imp 6111 32
imp 937 6112
imp 847 6113
all 6114
all 6115
* 560 5565
s 6117
= 57 6118
imp 6119 32
all 6120
imp 6121 32
* 1 6118
+ 6123 17
= 5757 6124
imp 6125 32
all 6126
imp 6127 32
imp 6128 32
imp 6122 6129
imp 6130 32
imp 6131 1093
imp 6132 32
imp 6133 32
all 6134
imp 6135 32
imp 6136 32
all 6137
imp 6138 32
imp 5820 1121
imp 6140 32
imp 6141 32
all 6142
imp 6143 32
imp 6144 32
all 6145
imp 6146 32
imp 5390 1149
imp 6148 32
imp 6149 32
all 6150
imp 6151 32
imp 6152 32
all 6153
imp 6154 32
= 7 5807
imp 6156 32
all 6157
imp 6158 32
+ 5812 5
= 5327 6160
imp 6161 32
all 6162
imp 6163 32
imp 6164 32
imp 6159 6165
imp 6166 32
imp 6167 1201
imp 6131 6168
all 6169
all 6170
imp 1188 6171
imp 6172 1208
imp 1183 6173
imp 6155 6174
imp 6147 6175
imp 6139 6176
imp 6116 6177
imp 6089 6178
imp 843 6179
all 6180
all 6181
all 6182
all 6183
all 6184
all 6185
all 6186
all 6187
= 3695 855
imp 6189 32
all 6190
imp 6191 32
imp 6192 32
imp 853 6193
imp 6194 32
* 85 6068
s 6196
= 57 6197
imp 6198 32
all 6199
imp 6200 32
v n36
* 1 6197
+ 6203 17
= 6202 6204
imp 6205 32
all 6206
imp 6207 32
imp 6208 32
imp 6201 6209
imp 6210 32
imp 6211 5948
imp 6212 32
imp 6213 32
all 6214
imp 6215 32
imp 6216 32
all 6217
imp 6218 32
imp 6195 6219
imp 847 6220
all 6221
all 6222
= 7 6197
imp 6224 32
all 6225
imp 6226 32
+ 6203 5
= 6202 6228
imp 6229 32
all 6230
imp 6231 32
imp 6232 32
imp 6227 6233
imp 6234 32
imp 6235 907
imp 6236 32
imp 6237 32
imp 5914 6238
imp 6239 32
imp 6240 32
all 6241
imp 6242 32
imp 6243 32
all 6244
imp 6245 32
imp 937 6246
imp 847 6247
all 6248
all 6249
* 560 5757
s 6251
= 57 6252
imp 6253 32
all 6254
imp 6255 32
* 1 6252
+ 6257 17
= 5905 6258
imp 6259 32
all 6260
imp 6261 32
imp 6262 32
imp 6256 6263
imp 6264 32
imp 6265 1093
imp 6266 32
imp 6267 32
all 6268
imp 6269 32
imp 6270 32
all 6271
imp 6272 32
imp 5975 1121
imp 6274 32
imp 6275 32
all 6276
imp 6277 32
imp 6278 32
all 6279
imp 6280 32
= 3695 1137
imp 6282 32
all 6283
imp 6284 32
imp 6285 32
imp 1135 6286
imp 6287 32
imp 6288 1149
imp 6289 32
imp 6290 32
all 6291
imp 6292 32
imp 6293 32
all 6294
imp 6295 32
= 7 5962
imp 6297 32
all 6298
imp 6299 32
+ 5967 5
= 5565 6301
imp 6302 32
all 6303
imp 6304 32
imp 6305 32
imp 6300 6306
imp 6307 32
imp 6308 1201
imp 6265 6309
all 6310
all 6311
imp 1188 6312
imp 6313 1208
imp 1183 6314
imp 6296 6315
imp 6281 6316
imp 6273 6317
imp 6250 6318
imp 6223 6319
imp 843 6320
all 6321
all 6322
all 6323
all 6324
all 6325
all 6326
all 6327
all 6328
all 6329
* 85 6202
s 6331
= 57 6332
imp 6333 32
all 6334
imp 6335 32
v n37
* 1 6332
+ 6338 17
= 6337 6339
imp 6340 32
all 6341
imp 6342 32
imp 6343 32
imp 6336 6344
imp 6345 32
imp 6346 6104
imp 6347 32
imp 6348 32
all 6349
imp 6350 32
imp 6351 32
all 6352
imp 6353 32
imp 862 6354
imp 847 6355
all 6356
all 6357
= 7 6332
imp 6359 32
all 6360
imp 6361 32
+ 6338 5
= 6337 6363
imp 6364 32
all 6365
imp 6366 32
imp 6367 32
imp 6362 6368
imp 6369 32
imp 6370 907
imp 6371 32
imp 6372 32
imp 6077 6373
imp 6374 32
imp 6375 32
all 6376
imp 6377 32
imp 6378 32
all 6379
imp 6380 32
imp 937 6381
imp 847 6382
all 6383
all 6384
* 560 5905
s 6386
= 57 6387
imp 6388 32
all 6389
imp 6390 32
* 1 6387
+ 6392 17
= 6068 6393
imp 6394 32
all 6395
imp 6396 32
imp 6397 32
imp 6391 6398
imp 6399 32
imp 6400 1093
imp 6401 32
imp 6402 32
all 6403
imp 6404 32
imp 6405 32
all 6406
imp 6407 32
imp 6131 1121
imp 6409 32
imp 6410 32
all 6411
imp 6412 32
imp 6413 32
all 6414
imp 6415 32
= 7 6118
imp 6417 32
all 6418
imp 6419 32
+ 6123 5
= 5757 6421
imp 6422 32
all 6423
imp 6424 32
imp 6425 32
imp 6420 6426
imp 6427 32
imp 6428 1201
imp 6400 6429
all 6430
all 6431
imp 1188 6432
imp 6433 1208
imp 1183 6434
imp 1157 6435
imp 6416 6436
imp 6408 6437
imp 6385 6438
imp 6358 6439
imp 843 6440
all 6441
all 6442
all 6443
all 6444
all 6445
all 6446
all 6447
all 6448
all 6449
all 6450
* 85 6337
s 6452
= 57 6453
imp 6454 32
all 6455
imp 6456 32
v n38
* 1 6453
+ 6459 17
= 6458 6460
imp 6461 32
all 6462
imp 6463 32
imp 6464 32
imp 6457 6465
imp 6466 32
= 6202 886
imp 6468 32
all 6469
imp 6470 32
imp 6471 32
imp 884 6472
imp 6473 32
imp 6474 907
imp 6475 32
imp 6476 32
imp 6467 6477
imp 6478 32
imp 6479 32
all 6480
imp 6481 32
imp 6482 32
all 6483
imp 6484 32
imp 862 6485
imp 847 6486
all 6487
all 6488
= 6202 942
imp 6490 32
all 6491
imp 6492 32
imp 6493 32
imp 941 6494
imp 6495 32
= 7 6453
imp 6497 32
all 6498
imp 6499 32
+ 6459 5
= 6458 6501
imp 6502 32
all 6503
imp 6504 32
imp 6505 32
imp 6500 6506
imp 6507 32
imp 6508 907
imp 6509 32
imp 6510 32
imp 6496 6511
imp 6512 32
imp 6513 32
all 6514
imp 6515 32
imp 6516 32
all 6517
imp 6518 32
imp 937 6519
imp 847 6520
all 6521
all 6522
* 560 6068
s 6524
= 57 6525
imp 6526 32
all 6527
imp 6528 32
* 1 6525
+ 6530 17
= 6202 6531
imp 6532 32
all 6533
imp 6534 32
imp 6535 32
imp 6529 6536
imp 6537 32
imp 6538 1093
imp 6539 32
imp 6540 32
all 6541
imp 6542 32
imp 6543 32
all 6544
imp 6545 32
= 5905 1109
imp 6547 32
all 6548
imp 6549 32
imp 6550 32
imp 1107 6551
imp 6552 32
imp 6553 1121
imp 6554 32
imp 6555 32
all 6556
imp 6557 32
imp 6558 32
all 6559
imp 6560 32
= 5905 1193
imp 6562 32
all 6563
imp 6564 32
imp 6565 32
imp 1192 6566
imp 6567 32
imp 6568 1201
imp 6538 6569
all 6570
all 6571
imp 1188 6572
imp 6573 1208
imp 1183 6574
imp 1157 6575
imp 6561 6576
imp 6546 6577
imp 6523 6578
imp 6489 6579
imp 843 6580
all 6581
all 6582
all 6583
all 6584
all 6585
all 6586
all 6587
all 6588
all 6589
all 6590
all 6591
* 85 6458
s 6593
= 57 6594
imp 6595 32
all 6596
imp 6597 32
v n39
* 1 6594
+ 6600 17
= 6599 6601
imp 6602 32
all 6603
imp 6604 32
imp 6605 32
imp 6598 6606
imp 6607 32
imp 6608 910
imp 6609 32
imp 6610 32
all 6611
imp 6612 32
imp 6613 32
all 6614
imp 6615 32
imp 862 6616
imp 847 6617
all 6618
all 6619
= 7 6594
imp 6621 32
all 6622
imp 6623 32
+ 6600 5
= 6599 6625
imp 6626 32
all 6627
imp 6628 32
imp 6629 32
imp 6624 6630
imp 6631 32
imp 6632 907
imp 6633 32
imp 6634 32
imp 949 6635
imp 6636 32
imp 6637 32
all 6638
imp 6639 32
imp 6640 32
all 6641
imp 6642 32
imp 937 6643
imp 847 6644
all 6645
all 6646
* 560 6202
s 6648
= 57 6649
imp 6650 32
all 6651
imp 6652 32
* 1 6649
+ 6654 17
= 6337 6655
imp 6656 32
all 6657
imp 6658 32
imp 6659 32
imp 6653 6660
imp 6661 32
imp 6662 1093
imp 6663 32
imp 6664 32
all 6665
imp 6666 32
imp 6667 32
all 6668
imp 6669 32
imp 6662 1202
all 6671
all 6672
imp 1188 6673
imp 6674 1208
imp 1183 6675
imp 1157 6676
imp 1129 6677
imp 6670 6678
imp 6647 6679
imp 6620 6680
imp 843 6681
all 6682
all 6683
all 6684
all 6685
all 6686
all 6687
all 6688
all 6689
all 6690
all 6691
all 6692
all 6693
v n40
= 6695 871
imp 6696 32
all 6697
imp 6698 32
imp 6699 32
imp 868 6700
imp 6701 32
imp 6702 910
imp 6703 32
imp 6704 32
all 6705
imp 6706 32
imp 6707 32
all 6708
imp 6709 32
imp 862 6710
imp 847 6711
all 6712
all 6713
= 6695 954
imp 6715 32
all 6716
imp 6717 32
imp 6718 32
imp 953 6719
imp 6720 32
imp 6721 907
imp 6722 32
imp 6723 32
imp 949 6724
imp 6725 32
imp 6726 32
all 6727
imp 6728 32
imp 6729 32
all 6730
imp 6731 32
imp 937 6732
imp 847 6733
all 6734
all 6735
= 6458 984
imp 6737 32
all 6738
imp 6739 32
imp 6740 32
imp 982 6741
imp 6742 32
imp 6743 1093
imp 6744 32
imp 6745 32
all 6746
imp 6747 32
imp 6748 32
all 6749
imp 6750 32
imp 6743 1202
all 6752
all 6753
imp 1188 6754
imp 6755 1208
imp 1183 6756
imp 1157 6757
imp 1129 6758
imp 6751 6759
imp 6736 6760
imp 6714 6761
imp 843 6762
all 6763
all 6764
all 6765
all 6766
all 6767
all 6768
all 6769
all 6770
all 6771
all 6772
all 6773
all 6774
all 6775
mp 1231 2318 2318
spec 1230 1488 6777
spec 6776 451 6778
spec 6694 869 6779
spec 6592 172 6780
spec 6451 741 6781
spec 6330 216 6782
spec 6188 449 6783
spec 6046 428 6784
spec 5883 156 6785
spec 5735 130 6786
spec 5539 0 6787
spec 5301 288 6788
spec 5110 84 6789
spec 4917 17 6790
spec 4724 1 6791
= 66 65
imp 6793 32
all 6794
imp 6795 32
= 66 5
imp 6797 32
all 6798
imp 6799 32
imp 6800 6800
imp 6796 6801
= 66 17
imp 6803 32
all 6804
imp 6805 32
imp 46 6800
imp 6806 6807
all 6808
spec 54 65 2318
spec 6809 65 6810
spec 6802 156 6811
spec 1236 0 2318
mp 6796 6812 6813
mp 4498 6814 2318
mp 4498 6792 6815
mp 4494 6816 2318
mp 4440 6817 2318
mp 4380 6818 2318
mp 4367 6819 2318
mp 4342 6820 2318
mp 3421 6821 2318
mp 4316 6822 2318
intro 6823
+ 0 0
= 0 6825
spec 4278 0 2318
= 1 6825
add0 0
law 6829
refl 6825
law 6831
subst 6828 6825 0 6830 6832
mp 6826 6827 6833
intro 6834
mp 4280 2318 6835
intro 6836
dne 6837
intro 6838
mp 4316 6824 6839
mp 3861 4276 6840
intro 6841
= 4255 3903
= 1 154
= 142 68
imp 6845 32
all 6846
imp 6847 32
+ 73 140
= 17 6849
imp 6850 32
all 6851
imp 6852 32
imp 6853 32
imp 6848 6854
imp 6855 32
* 103 3187
s 6857
= 57 6858
imp 6859 32
all 6860
imp 6861 32
* 1 6858
+ 6863 17
= 3523 6864
imp 6865 32
all 6866
imp 6867 32
imp 6868 32
imp 6862 6869
imp 6870 32
imp 6871 3246
imp 6872 32
imp 6873 32
all 6874
imp 6875 32
imp 6876 32
all 6877
imp 6878 32
imp 6879 379
imp 6880 32
imp 6881 32
imp 122 6882
imp 6883 32
imp 6884 32
all 6885
imp 6886 32
imp 6887 32
all 6888
imp 6889 32
imp 713 6890
all 6891
imp 6892 32
imp 6856 6893
imp 6894 32
imp 6895 32
imp 81 6896
imp 6897 32
imp 6898 32
all 6899
imp 6900 32
imp 6901 32
all 6902
imp 6903 32
* 103 3523
s 6905
= 57 6906
imp 6907 32
all 6908
imp 6909 32
* 1 6906
+ 6911 17
= 3695 6912
imp 6913 32
all 6914
imp 6915 32
imp 6916 32
imp 6910 6917
imp 6918 32
imp 6919 3582
imp 6920 32
imp 6921 32
all 6922
imp 6923 32
imp 6924 32
all 6925
imp 6926 32
imp 6927 379
imp 6928 32
imp 6929 32
imp 122 6930
imp 6931 32
imp 6932 32
all 6933
imp 6934 32
imp 6935 32
all 6936
imp 6937 32
imp 713 6938
all 6939
imp 6940 32
imp 709 6941
imp 6942 32
imp 6943 32
imp 81 6944
imp 6945 32
imp 6946 32
all 6947
imp 6948 32
imp 6949 32
all 6950
imp 6951 32
imp 6952 147
* 103 3695
s 6954
= 57 6955
imp 6956 32
all 6957
imp 6958 32
* 1 6955
+ 6960 17
= 5327 6961
imp 6962 32
all 6963
imp 6964 32
imp 6965 32
imp 6959 6966
imp 6967 32
imp 6968 800
imp 6969 32
imp 6970 32
all 6971
imp 6972 32
imp 6973 32
all 6974
imp 6975 32
imp 6976 379
imp 6977 32
imp 6978 32
imp 122 6979
imp 6980 32
imp 6981 32
all 6982
imp 6983 32
imp 6984 32
all 6985
imp 6986 32
imp 713 6987
all 6988
imp 6989 32
imp 709 6990
imp 6991 32
imp 6992 32
imp 81 6993
imp 6994 32
imp 6995 32
all 6996
imp 6997 32
imp 6998 32
all 6999
imp 7000 32
imp 7001 147
all 7002
= 5565 721
imp 7004 32
all 7005
imp 7006 32
imp 7007 32
imp 719 7008
imp 7009 32
imp 7010 800
imp 7011 32
imp 7012 32
all 7013
imp 7014 32
imp 7015 32
all 7016
imp 7017 32
imp 7018 379
imp 7019 32
imp 7020 32
imp 122 7021
imp 7022 32
imp 7023 32
all 7024
imp 7025 32
imp 7026 32
all 7027
imp 7028 32
imp 713 7029
all 7030
imp 7031 32
imp 709 7032
imp 7033 32
imp 7034 32
imp 81 7035
imp 7036 32
imp 7037 32
all 7038
imp 7039 32
imp 7040 32
all 7041
imp 7042 32
imp 7043 147
all 7044
all 7045
mp 838 2318 2318
spec 837 1488 7047
spec 7046 451 7048
spec 7003 130 7049
spec 6953 417 7050
mp 6904 7051 2318
refl 417
law 7053
subst 6844 417 0 7052 7054
+ 0 17
+ 4000 0
= 7056 7057
= 1 288
= 993 68
imp 7060 32
all 7061
imp 7062 32
+ 73 154
= 17 7064
imp 7065 32
all 7066
imp 7067 32
imp 7068 32
imp 7063 7069
imp 7070 32
* 103 2127
s 7072
= 57 7073
imp 7074 32
all 7075
imp 7076 32
* 1 7073
+ 7078 17
= 2247 7079
imp 7080 32
all 7081
imp 7082 32
imp 7083 32
imp 7077 7084
imp 7085 32
imp 7086 3246
imp 7087 32
imp 7088 32
all 7089
imp 7090 32
imp 7091 32
all 7092
imp 7093 32
imp 7094 379
imp 7095 32
imp 7096 32
imp 122 7097
imp 7098 32
imp 7099 32
all 7100
imp 7101 32
imp 7102 32
all 7103
imp 7104 32
imp 713 7105
all 7106
imp 7107 32
imp 7071 7108
imp 7109 32
imp 7110 32
imp 81 7111
imp 7112 32
imp 7113 32
all 7114
imp 7115 32
imp 7116 32
all 7117
imp 7118 32
* 103 2247
s 7120
= 57 7121
imp 7122 32
all 7123
imp 7124 32
* 1 7121
+ 7126 17
= 3187 7127
imp 7128 32
all 7129
imp 7130 32
imp 7131 32
imp 7125 7132
imp 7133 32
imp 7134 3582
imp 7135 32
imp 7136 32
all 7137
imp 7138 32
imp 7139 32
all 7140
imp 7141 32
imp 7142 379
imp 7143 32
imp 7144 32
imp 122 7145
imp 7146 32
imp 7147 32
all 7148
imp 7149 32
imp 7150 32
all 7151
imp 7152 32
imp 713 7153
all 7154
imp 7155 32
imp 709 7156
imp 7157 32
imp 7158 32
imp 81 7159
imp 7160 32
imp 7161 32
all 7162
imp 7163 32
imp 7164 32
all 7165
imp 7166 32
imp 7167 147
imp 6871 800
imp 7169 32
imp 7170 32
all 7171
imp 7172 32
imp 7173 32
all 7174
imp 7175 32
imp 7176 379
imp 7177 32
imp 7178 32
imp 122 7179
imp 7180 32
imp 7181 32
all 7182
imp 7183 32
imp 7184 32
all 7185
imp 7186 32
imp 713 7187
all 7188
imp 7189 32
imp 709 7190
imp 7191 32
imp 7192 32
imp 81 7193
imp 7194 32
imp 7195 32
all 7196
imp 7197 32
imp 7198 32
all 7199
imp 7200 32
imp 7201 147
all 7202
= 3695 721
imp 7204 32
all 7205
imp 7206 32
imp 7207 32
imp 719 7208
imp 7209 32
imp 7210 800
imp 7211 32
imp 7212 32
all 7213
imp 7214 32
imp 7215 32
all 7216
imp 7217 32
imp 7218 379
imp 7219 32
imp 7220 32
imp 122 7221
imp 7222 32
imp 7223 32
all 7224
imp 7225 32
imp 7226 32
all 7227
imp 7228 32
imp 713 7229
all 7230
imp 7231 32
imp 709 7232
imp 7233 32
imp 7234 32
imp 81 7235
imp 7236 32
imp 7237 32
all 7238
imp 7239 32
imp 7240 32
all 7241
imp 7242 32
imp 7243 147
all 7244
all 7245
spec 837 869 7047
spec 7246 172 7247
spec 7203 130 7248
spec 7168 102 7249
mp 7119 7250 2318
refl 102
law 7252
subst 7059 102 0 7251 7253
+ 2 0
= 7056 7255
= 1 84
= 1462 68
imp 7258 32
all 7259
imp 7260 32
+ 73 288
= 17 7262
imp 7263 32
all 7264
imp 7265 32
imp 7266 32
imp 7261 7267
imp 7268 32
imp 713 3265
all 7270
imp 7271 32
imp 7269 7272
imp 7273 32
imp 7274 32
imp 81 7275
imp 7276 32
imp 7277 32
all 7278
imp 7279 32
imp 7280 32
all 7281
imp 7282 32
imp 2136 3582
imp 7284 32
imp 7285 32
all 7286
imp 7287 32
imp 7288 32
all 7289
imp 7290 32
imp 7291 379
imp 7292 32
imp 7293 32
imp 122 7294
imp 7295 32
imp 7296 32
all 7297
imp 7298 32
imp 7299 32
all 7300
imp 7301 32
imp 713 7302
all 7303
imp 7304 32
imp 709 7305
imp 7306 32
imp 7307 32
imp 81 7308
imp 7309 32
imp 7310 32
all 7311
imp 7312 32
imp 7313 32
all 7314
imp 7315 32
imp 7316 147
imp 7086 800
imp 7318 32
imp 7319 32
all 7320
imp 7321 32
imp 7322 32
all 7323
imp 7324 32
imp 7325 379
imp 7326 32
imp 7327 32
imp 122 7328
imp 7329 32
imp 7330 32
all 7331
imp 7332 32
imp 7333 32
all 7334
imp 7335 32
imp 713 7336
all 7337
imp 7338 32
imp 709 7339
imp 7340 32
imp 7341 32
imp 81 7342
imp 7343 32
imp 7344 32
all 7345
imp 7346 32
imp 7347 32
all 7348
imp 7349 32
imp 7350 147
all 7351
= 3187 721
imp 7353 32
all 7354
imp 7355 32
imp 7356 32
imp 719 7357
imp 7358 32
imp 7359 800
imp 7360 32
imp 7361 32
all 7362
imp 7363 32
imp 7364 32
all 7365
imp 7366 32
imp 7367 379
imp 7368 32
imp 7369 32
imp 122 7370
imp 7371 32
imp 7372 32
all 7373
imp 7374 32
imp 7375 32
all 7376
imp 7377 32
imp 713 7378
all 7379
imp 7380 32
imp 709 7381
imp 7382 32
imp 7383 32
imp 81 7384
imp 7385 32
imp 7386 32
all 7387
imp 7388 32
imp 7389 32
all 7390
imp 7391 32
imp 7392 147
all 7393
all 7394
spec 837 741 7047
spec 7395 216 7396
spec 7352 130 7397
spec 7317 37 7398
mp 7283 7399 2318
refl 37
law 7401
subst 7257 37 0 7400 7402
+ 6825 0
= 2 7404
= 1 17
imp 709 3604
imp 7407 32
imp 7408 32
imp 81 7409
imp 7410 32
imp 7411 32
all 7412
imp 7413 32
imp 7414 32
all 7415
imp 7416 32
imp 7417 147
imp 1878 800
imp 7419 32
imp 7420 32
all 7421
imp 7422 32
imp 7423 32
all 7424
imp 7425 32
imp 7426 379
imp 7427 32
imp 7428 32
imp 122 7429
imp 7430 32
imp 7431 32
all 7432
imp 7433 32
imp 7434 32
all 7435
imp 7436 32
imp 713 7437
all 7438
imp 7439 32
imp 709 7440
imp 7441 32
imp 7442 32
imp 81 7443
imp 7444 32
imp 7445 32
all 7446
imp 7447 32
imp 7448 32
all 7449
imp 7450 32
imp 7451 147
all 7452
= 2127 721
imp 7454 32
all 7455
imp 7456 32
imp 7457 32
imp 719 7458
imp 7459 32
imp 7460 800
imp 7461 32
imp 7462 32
all 7463
imp 7464 32
imp 7465 32
all 7466
imp 7467 32
imp 7468 379
imp 7469 32
imp 7470 32
imp 122 7471
imp 7472 32
imp 7473 32
all 7474
imp 7475 32
imp 7476 32
all 7477
imp 7478 32
imp 713 7479
all 7480
imp 7481 32
imp 709 7482
imp 7483 32
imp 7484 32
imp 81 7485
imp 7486 32
imp 7487 32
all 7488
imp 7489 32
imp 7490 32
all 7491
imp 7492 32
imp 7493 147
all 7494
all 7495
spec 837 449 7047
spec 7496 428 7497
spec 7453 130 7498
spec 7418 5 7499
mp 3379 7500 2318
refl 5
law 7502
subst 7406 5 0 7501 7503
= 6825 1
= 1 7404
= 7404 1
= 7404 3914
refl 7404
law 7509
subst 7508 6825 0 6830 7510
subst 7507 6825 0 6830 7511
subst 7506 7404 0 7512 7510
subst 7505 0 7404 7513 6830
subst 7405 0 5 7504 7514
subst 7256 0 37 7403 7515
subst 7058 0 102 7254 7516
subst 6843 0 417 7055 7517
mp 3858 6842 7518
intro 7519
mp 3422 2318 2318
intro 7521
intro 7522
mp 3424 2318 7523
intro 7524
dne 7525
mp 3422 7520 7526
intro 7527
mp 3421 2318 2318
intro 7529
intro 7530
mp 3424 2318 7531
intro 7532
dne 7533
mp 3421 7528 7534
intro 7535
mp 3425 2318 2318
intro 7537
intro 7538
mp 3427 2318 7539
intro 7540
dne 7541
mp 3425 7536 7542
intro 7543
mp 3379 2318 2318
intro 7545
intro 7546
mp 3427 2318 7547
intro 7548
dne 7549
mp 3379 7544 7550
intro 7551
mp 3428 7552 2318
mp 3854 2318 7553
intro 7554
gen 7555
mp 3430 2318 7556
intro 7557
dne 7558
mp 3850 2318 7559
intro 7560
gen 7561
mp 3433 3846 7562
intro 7563
dne 7564
intro 7565
mp 2915 2318 2318
intro 7567
intro 7568
mp 2917 2318 7569
intro 7570
dne 7571
mp 2915 7566 7572
intro 7573
mp 2914 2318 2318
intro 7575
intro 7576
mp 2917 2318 7577
intro 7578
dne 7579
mp 2914 7574 7580
intro 7581
mp 2918 2318 2318
intro 7583
intro 7584
mp 2920 2318 7585
intro 7586
dne 7587
mp 2918 7582 7588
intro 7589
mp 2872 2318 2318
intro 7591
intro 7592
mp 2920 2318 7593
intro 7594
dne 7595
mp 2872 7590 7596
intro 7597
mp 2921 7598 2318
mp 3346 2318 7599
intro 7600
gen 7601
mp 2923 2318 7602
intro 7603
dne 7604
mp 3342 2318 7605
intro 7606
gen 7607
mp 2926 3338 7608
intro 7609
dne 7610
intro 7611
mp 2409 2318 2318
intro 7613
intro 7614
mp 2411 2318 7615
intro 7616
dne 7617
mp 2409 7612 7618
intro 7619
mp 2408 2318 2318
intro 7621
intro 7622
mp 2411 2318 7623
intro 7624
dne 7625
mp 2408 7620 7626
intro 7627
mp 2412 2318 2318
intro 7629
intro 7630
mp 2414 2318 7631
intro 7632
dne 7633
mp 2412 7628 7634
intro 7635
mp 2366 2318 2318
intro 7637
intro 7638
mp 2414 2318 7639
intro 7640
dne 7641
mp 2366 7636 7642
intro 7643
mp 2415 7644 2318
mp 2839 2318 7645
intro 7646
gen 7647
mp 2417 2318 7648
intro 7649
dne 7650
mp 2835 2318 7651
intro 7652
gen 7653
mp 2420 2831 7654
intro 7655
dne 7656
intro 7657
mp 1450 2318 2318
intro 7659
intro 7660
mp 1452 2318 7661
intro 7662
dne 7663
mp 1450 7658 7664
intro 7665
mp 1449 2318 2318
intro 7667
intro 7668
mp 1452 2318 7669
intro 7670
dne 7671
mp 1449 7666 7672
intro 7673
mp 1453 2318 2318
intro 7675
intro 7676
mp 1455 2318 7677
intro 7678
dne 7679
mp 1453 7674 7680
intro 7681
mp 1369 2318 2318
intro 7683
intro 7684
mp 1455 2318 7685
intro 7686
dne 7687
mp 1369 7682 7688
intro 7689
mp 1456 7690 2318
mp 2333 2318 7691
intro 7692
gen 7693
mp 1458 2318 7694
intro 7695
dne 7696
mp 2329 2318 7697
intro 7698
gen 7699
mp 1461 2325 7700
intro 7701
dne 7702
intro 7703
intro 7704
intro 7705
intro 7706
intro 7707
intro 7708
intro 7709
gen 7710
gen 7711
gen 7712
gen 7713
gen 7714
gen 7715
gen 7716
gen 7717
gen 7718
gen 7719
gen 7720
gen 7721
gen 7722
gen 7723
intro 7724
intro 7725
intro 7726
intro 7727
imp 35 1236
spec 63 0 2318
spec 7729 1 7730
spec 35 1 2318
mp 35 7731 7732
gen 7733
mp 1237 7728 7734
intro 7735
intro 2318
mp 1232 7736 7737
intro 7738
mp 839 7739 7737
intro 7740
mp 697 7741 7737
intro 7742
= 83 56
imp 7744 32
all 7745
imp 7746 32
spec 7745 1 2318
+ 82 5
s 1
= 7749 7750
= 1 4169
refl 25
law 7753
subst 7752 25 5 2318 7754
subst 7406 5 25 7755 7503
= 7749 1
+ 65 4255
s 25
s 4169
= 1 7760
= 7760 1
+ 4255 65
+ 5 37
+ 7764 65
= 7765 1
+ 65 17
+ 1 7767
+ 5 66
+ 65 8
= 7769 7770
spec 29 1 2318
spec 28 65 7772
spec 7771 17 7773
+ 17 65
+ 1 7775
+ 37 65
+ 5 7777
= 7778 8
+ 1 37
= 38 7780
spec 15 17 2318
spec 7781 65 7782
refl 7776
law 7784
subst 7779 7775 7767 7783 7785
+ 7764 1
= 7787 4128
spec 23 1 2318
spec 22 17 7789
spec 7788 65 7790
subst 7766 7776 7768 7786 7791
subst 7766 7768 7758 7774 7792
s 4255
= 1 7765
+ 4255 0
s 7796
+ 7764 0
s 7798
= 7799 7750
add0 4255
law 7801
refl 7797
law 7803
subst 7800 7796 4255 7802 7804
addS 4255 0
law 7806
subst 7766 7797 7794 7805 7807
refl 7763
law 7809
subst 7795 7763 7794 7808 7810
= 7760 7750
spec 7781 1 7782
refl 7759
law 7814
subst 7812 25 4255 7813 7815
subst 7762 7794 7763 7811 7816
subst 7762 7763 7758 7793 7817
subst 7761 7759 7758 7818 7815
+ 7767 1
+ 65 37
+ 7821 5
= 7822 1
+ 65 25
+ 65 4169
= 7825 66
refl 7824
law 7827
subst 7826 25 4255 7813 7828
+ 7821 1
+ 65 38
= 7830 7831
+ 65 5
+ 7833 1
= 7834 7770
all 7835
spec 23 65 2318
spec 7836 17 7837
spec 7832 1 7838
subst 7823 7824 7758 7829 7839
= 7749 13
= 82 1
= 1 7777
= 7777 1
+ 17 0
s 7845
+ 37 0
s 7847
= 7848 7750
add0 17
law 7850
refl 7846
law 7852
subst 7849 7845 17 7851 7853
addS 17 0
law 7855
subst 7844 7846 56 7854 7856
refl 7775
law 7858
subst 7843 7775 56 7857 7859
subst 7842 7775 7767 7783 7860
refl 57
law 7862
subst 7841 56 7767 7861 7863
subst 7757 7820 7758 7840 7864
subst 7757 7758 7759 7819 7865
subst 7751 25 5 7756 7866
mp 58 7748 7867
intro 7868
mp 7747 2318 7869
intro 7870
gen 7871
mp 45 2318 7872
intro 7873
dne 7874
intro 7875
gen 7876
gen 7877
mp 64 7743 7878
intro 7879
= 3935 17
imp 7881 32
all 7882
imp 7883 32
= 149 37
imp 7885 32
all 7886
imp 7887 32
+ 84 8
= 7889 17
spec 7886 8 2318
+ 102 18
= 7892 1
= 1 37
= 1 2326
refl 38
law 7896
subst 7895 38 17 2318 7897
refl 17
law 7899
subst 7894 17 38 7898 7900
= 7892 13
= 1 2330
refl 2326
law 7904
subst 7903 2326 37 2318 7905
subst 7257 37 2326 7906 7402
+ 5 84
+ 1 7908
+ 2326 1
+ 2330 5
= 1 7911
= 7911 1
+ 7908 1
+ 17 102
+ 7915 5
= 7916 1
+ 5 4000
spec 27 84 4132
+ 5 3935
+ 17 4056
= 7921 25
spec 4074 1 4075
refl 7920
law 7924
subst 7922 3935 4000 7923 7925
+ 7915 1
+ 17 149
= 7927 7928
spec 4172 84 4173
spec 7929 1 7930
subst 7917 7920 7918 7926 7931
subst 7917 7918 7909 7919 7932
= 7911 13
spec 4074 5 4075
refl 7910
law 7936
subst 7934 2326 7908 7935 7937
subst 7913 7914 7909 7933 7938
subst 7912 7910 7909 7939 7937
+ 84 13
+ 102 4198
= 7942 1
+ 1 2326
+ 5 2330
= 7945 8
refl 7944
law 7947
subst 7946 2326 7908 7935 7948
spec 3942 1 3943
spec 4031 5 7950
subst 7943 7944 7909 7949 7951
= 7892 149
refl 7889
law 7954
subst 7953 8 13 4258 7955
subst 7893 7941 7909 7952 7956
subst 7893 7909 7910 7940 7957
subst 7902 2326 37 7907 7958
subst 7893 38 17 7901 7959
mp 7890 7891 7960
intro 7961
mp 7888 2318 7962
intro 7963
gen 7964
mp 41 2318 7965
intro 7966
dne 7967
mp 7884 2318 7968
intro 7969
gen 7970
mp 41 2318 7971
intro 7972
dne 7973
intro 7974
intro 7975
gen 7976
gen 7977
gen 7978
mp 55 7880 7979
intro 7980
spec 33 1 2318
spec 3 1 2318
mp 3 7982 7983
intro 7984
gen 7985
mp 36 7981 7986
intro 7987
+ 37 18
= 7989 1
+ 2327 5
= 7991 1
+ 4198 1
+ 3917 1
+ 17 38
= 7994 7995
spec 4172 17 4173
spec 7996 1 7997
= 7991 13
spec 7781 5 7782
refl 19
law 8001
subst 7999 18 4198 8000 8002
subst 7992 7993 26 7998 8003
= 1 7991
+ 2327 1
+ 37 25
= 8006 8007
= 7910 7889
all 8009
spec 23 17 2318
spec 8010 5 8011
spec 8008 1 8012
subst 8005 19 20 8013 8002
subst 7990 19 26 8004 8014
gen 8015
gen 8016
gen 8017
mp 30 7988 8018
intro 8019
+ 18 7750
+ 5 7750
+ 17 8022
= 8021 8023
imp 21 8024
all 8025
+ 8 0
+ 5 3914
= 8027 8028
ind 21
= 1207 1
= 18 25
+ 5 0
= 1 8033
add0 1
law 8035
refl 3914
law 8037
subst 8034 3914 1 8036 8038
refl 8
law 8040
subst 8032 1 3914 8039 8041
add0 8
law 8043
subst 8031 8 8028 8042 8044
mp 8029 8030 8045
+ 2327 6
= 8047 1
s 19
s 7991
= 8050 1
s 20
s 7989
= 8053 1
+ 17 9
+ 37 361
= 8056 38
+ 17 6
= 1 8058
addS 5 1
law 8060
refl 8022
law 8062
subst 8059 8022 9 8061 8063
refl 8055
law 8065
subst 8057 9 8022 8064 8066
= 1 8056
addS 17 8
law 8069
subst 8068 8055 8052 8070 8066
subst 8054 8055 8023 8067 8071
= 8050 7750
refl 8049
law 8074
subst 8073 19 20 2318 8075
subst 8051 8052 8023 8072 8076
addS 18 1
law 8078
subst 8048 8049 8023 8077 8079
intro 8080
gen 8081
mp 8026 8046 8082
gen 8083
gen 8084
mp 24 8020 8085
intro 8086
+ 7750 5
= 8022 8088
imp 14 8089
all 8090
= 3914 2
ind 14
= 8033 1
+ 0 5
= 1 8095
refl 2
law 8097
subst 8096 2 1 7983 8098
subst 8094 1 2 8099 8036
mp 8092 8093 8100
= 8058 1
= 361 1
s 13
+ 6 17
= 1 8105
spec 11 1 2318
spec 10 5 8107
refl 8088
law 8109
subst 8106 8088 8104 8108 8110
= 361 7750
refl 9
law 8113
subst 8112 8 13 2318 8114
subst 8103 8104 8088 8111 8115
subst 8102 9 8088 8116 8061
intro 8117
gen 8118
mp 8091 8101 8119
gen 8120
mp 16 8087 8121
intro 8122
+ 6 7750
s 8022
= 8124 8125
imp 10 8126
all 8127
+ 7750 0
s 3914
= 8129 8130
ind 10
+ 6 0
= 8133 1
= 6 7750
refl 7750
law 8136
subst 8135 1 3914 8039 8137
add0 7750
law 8139
subst 8134 7750 8130 8138 8140
mp 8131 8132 8141
+ 56 6
= 8143 1
s 7
+ 56 5
s 8146
= 8147 1
s 9
s 361
= 8150 7750
refl 8149
law 8152
subst 8151 9 8022 8064 8153
= 8147 7750
refl 8145
law 8156
subst 8155 7 9 2318 8157
subst 8148 8149 8125 8154 8158
addS 6 1
law 8160
subst 8144 8145 8125 8159 8161
intro 8162
gen 8163
mp 8128 8142 8164
gen 8165
mp 12 8123 8166
intro 8167
+ 0 7750
= 8169 7750
imp 3 8170
all 8171
= 6825 0
ind 3
mp 8173 8174 6830
+ 0 6
= 8176 1
s 2
s 8095
= 8179 7750
refl 8178
law 8181
subst 8180 2 1 2318 8182
addS 0 1
law 8184
subst 8177 8178 7750 8183 8185
intro 8186
gen 8187
mp 8172 8175 8188
mp 4 8168 8189"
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
