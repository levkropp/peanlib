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
= 3 233
imp 644 8
all 645
imp 646 8
* 51 68
s 648
= 44 649
imp 650 8
all 651
imp 652 8
* 2 649
+ 654 4
= 75 655
imp 656 8
all 657
imp 658 8
imp 659 8
imp 653 660
imp 661 8
v n17
* 26 663
s 664
= 52 665
imp 666 8
all 667
imp 668 8
* 2 665
+ 670 12
= 117 671
imp 672 8
all 673
imp 674 8
imp 675 8
imp 669 676
imp 677 8
* 26 395
s 679
= 44 680
imp 681 8
all 682
imp 683 8
* 2 680
+ 685 4
= 161 686
imp 687 8
all 688
imp 689 8
imp 690 8
imp 684 691
imp 692 8
+ 2 2
= 25 694
imp 695 8
all 696
imp 697 8
= 12 4
imp 698 699
imp 698 8
= 12 2
imp 701 702
imp 703 8
imp 700 704
imp 705 8
imp 706 8
imp 693 707
imp 708 8
imp 709 8
imp 678 710
imp 711 8
imp 712 8
all 713
imp 714 8
imp 715 8
all 716
imp 717 8
imp 662 718
imp 229 719
all 720
all 721
* 51 496
s 723
= 44 724
imp 725 8
all 726
imp 727 8
* 2 724
+ 729 4
= 85 730
imp 731 8
all 732
imp 733 8
imp 734 8
imp 728 735
imp 736 8
= 52 680
imp 738 8
all 739
imp 740 8
+ 685 12
= 161 742
imp 743 8
all 744
imp 745 8
imp 746 8
imp 741 747
imp 748 8
= 44 665
imp 750 8
all 751
imp 752 8
+ 670 4
= 117 754
imp 755 8
all 756
imp 757 8
imp 758 8
imp 753 759
imp 760 8
imp 761 707
imp 762 8
imp 763 8
imp 749 764
imp 765 8
imp 766 8
all 767
imp 768 8
imp 769 8
all 770
imp 771 8
imp 737 772
imp 229 773
all 774
all 775
+ 234 2
* 103 4
s 778
= 777 779
imp 780 8
all 781
imp 782 8
* 2 779
+ 784 233
= 12 785
imp 786 8
all 787
imp 788 8
imp 789 8
imp 783 790
imp 791 8
= 44 1
imp 793 8
all 794
imp 795 8
* 46 397
s 797
= 52 798
imp 799 8
all 800
imp 801 8
v n21
* 2 798
+ 804 12
= 803 805
imp 806 8
all 807
imp 808 8
imp 809 8
imp 802 810
imp 811 8
imp 812 456
imp 813 8
imp 814 8
all 815
imp 816 8
imp 817 8
all 818
imp 819 8
imp 820 325
imp 821 8
imp 822 8
imp 67 823
imp 824 8
imp 825 8
all 826
imp 827 8
imp 828 8
all 829
imp 830 8
imp 796 831
all 832
imp 833 8
imp 792 834
imp 835 8
imp 836 8
imp 21 837
imp 838 8
imp 839 8
all 840
imp 841 8
imp 842 8
all 843
imp 844 8
= 160 779
imp 846 8
all 847
imp 848 8
+ 784 45
= 12 850
imp 851 8
all 852
imp 853 8
imp 854 8
imp 849 855
imp 856 8
* 46 117
s 858
= 52 859
imp 860 8
all 861
imp 862 8
v n19
* 2 859
+ 865 12
= 864 866
imp 867 8
all 868
imp 869 8
imp 870 8
imp 863 871
imp 872 8
imp 873 456
imp 874 8
imp 875 8
all 876
imp 877 8
imp 878 8
all 879
imp 880 8
imp 881 325
imp 882 8
imp 883 8
imp 67 884
imp 885 8
imp 886 8
all 887
imp 888 8
imp 889 8
all 890
imp 891 8
imp 796 892
all 893
imp 894 8
imp 857 895
imp 896 8
imp 897 8
imp 21 898
imp 899 8
imp 900 8
all 901
imp 902 8
imp 903 8
all 904
imp 905 8
= 197 779
imp 907 8
all 908
imp 909 8
+ 784 25
= 12 911
imp 912 8
all 913
imp 914 8
imp 915 8
imp 910 916
imp 917 8
* 46 161
s 919
= 52 920
imp 921 8
all 922
imp 923 8
* 2 920
+ 925 12
= 663 926
imp 927 8
all 928
imp 929 8
imp 930 8
imp 924 931
imp 932 8
imp 933 456
imp 934 8
imp 935 8
all 936
imp 937 8
imp 938 8
all 939
imp 940 8
imp 941 325
imp 942 8
imp 943 8
imp 67 944
imp 945 8
imp 946 8
all 947
imp 948 8
imp 949 8
all 950
imp 951 8
imp 796 952
all 953
imp 954 8
imp 918 955
imp 956 8
imp 957 8
imp 21 958
imp 959 8
imp 960 8
all 961
imp 962 8
imp 963 8
all 964
imp 965 8
= 24 779
imp 967 8
all 968
imp 969 8
+ 784 22
= 12 971
imp 972 8
all 973
imp 974 8
imp 975 8
imp 970 976
imp 977 8
* 46 374
s 979
= 52 980
imp 981 8
all 982
imp 983 8
* 2 980
+ 985 12
= 395 986
imp 987 8
all 988
imp 989 8
imp 990 8
imp 984 991
imp 992 8
imp 993 456
imp 994 8
imp 995 8
all 996
imp 997 8
imp 998 8
all 999
imp 1000 8
imp 1001 325
imp 1002 8
imp 1003 8
imp 67 1004
imp 1005 8
imp 1006 8
all 1007
imp 1008 8
imp 1009 8
all 1010
imp 1011 8
imp 796 1012
all 1013
imp 1014 8
imp 978 1015
imp 1016 8
imp 1017 8
imp 21 1018
imp 1019 8
imp 1020 8
all 1021
imp 1022 8
imp 1023 8
all 1024
imp 1025 8
+ 22 2
+ 306 0
= 1027 1028
imp 1026 1029
imp 966 1030
imp 906 1031
imp 845 1032
imp 776 1033
imp 722 1034
imp 647 1035
all 1036
all 1037
all 1038
all 1039
all 1040
all 1041
all 1042
all 1043
all 1044
all 1045
all 1046
all 1047
all 1048
all 1049
= 160 99
imp 1051 8
all 1052
imp 1053 8
= 52 85
imp 1055 8
all 1056
imp 1057 8
* 51 101
s 1059
= 44 1060
imp 1061 8
all 1062
imp 1063 8
* 2 1060
+ 1065 4
= 374 1066
imp 1067 8
all 1068
imp 1069 8
imp 1070 8
imp 1064 1071
imp 1072 8
* 26 864
s 1074
= 52 1075
imp 1076 8
all 1077
imp 1078 8
* 2 1075
+ 1080 12
= 397 1081
imp 1082 8
all 1083
imp 1084 8
imp 1085 8
imp 1079 1086
imp 1087 8
imp 1088 764
imp 1089 8
imp 1090 8
all 1091
imp 1092 8
imp 1093 8
all 1094
imp 1095 8
imp 1073 1096
imp 1058 1097
all 1098
all 1099
= 44 1075
imp 1101 8
all 1102
imp 1103 8
+ 1080 4
= 397 1105
imp 1106 8
all 1107
imp 1108 8
imp 1109 8
imp 1104 1110
imp 1111 8
imp 1112 707
imp 1113 8
imp 1114 8
imp 678 1115
imp 1116 8
imp 1117 8
all 1118
imp 1119 8
imp 1120 8
all 1121
imp 1122 8
imp 662 1123
imp 1058 1124
all 1125
all 1126
* 506 663
s 1128
= 52 1129
imp 1130 8
all 1131
imp 1132 8
* 2 1129
+ 1134 12
= 117 1135
imp 1136 8
all 1137
imp 1138 8
imp 1139 8
imp 1133 1140
imp 1141 8
s 99
+ 1143 2
= 1144 363
imp 1145 8
all 1146
imp 1147 8
imp 1148 92
+ 363 2
= 1150 99
imp 1151 8
all 1152
imp 1153 8
+ 85 22
= 1155 68
= 52 161
imp 1157 8
all 1158
imp 1159 8
imp 1160 156
all 1161
all 1162
s 374
* 1164 4
s 1165
= 160 1166
imp 1167 8
all 1168
imp 1169 8
* 2 1166
+ 1171 45
= 12 1172
imp 1173 8
all 1174
imp 1175 8
imp 1176 8
imp 1170 1177
imp 1178 8
imp 1179 8
imp 1163 1180
imp 1181 8
imp 1182 8
imp 116 1183
imp 1184 8
imp 1185 8
all 1186
imp 1187 8
imp 1188 8
all 1189
imp 1190 8
= 197 529
imp 1192 8
all 1193
imp 1194 8
+ 534 25
= 12 1196
imp 1197 8
all 1198
imp 1199 8
imp 1200 8
imp 1195 1201
imp 1202 8
imp 1203 8
imp 526 1204
imp 1205 8
imp 1206 8
imp 116 1207
imp 1208 8
imp 1209 8
all 1210
imp 1211 8
imp 1212 8
all 1213
imp 1214 8
imp 1215 268
imp 1216 8
imp 1217 8
imp 1191 1218
imp 1219 8
imp 1220 8
imp 1156 1221
imp 1222 8
imp 1223 8
all 1224
imp 1225 8
imp 1226 8
all 1227
imp 1228 8
imp 1229 8
all 1230
imp 1231 8
imp 1232 8
all 1233
imp 1234 8
imp 1154 1235
imp 1236 8
imp 1149 1237
imp 1238 8
= 45 262
imp 1240 8
imp 1239 1241
imp 1242 8
imp 1243 8
imp 1142 1244
imp 1245 8
imp 1246 8
all 1247
imp 1248 8
imp 1249 8
all 1250
imp 1251 8
* 506 395
s 1253
= 52 1254
imp 1255 8
all 1256
imp 1257 8
* 2 1254
+ 1259 12
= 161 1260
imp 1261 8
all 1262
imp 1263 8
imp 1264 8
imp 1258 1265
imp 1266 8
= 25 262
imp 1268 8
imp 1239 1269
imp 1270 8
imp 1271 8
imp 1267 1272
imp 1273 8
imp 1274 8
all 1275
imp 1276 8
imp 1277 8
all 1278
imp 1279 8
* 506 101
s 1281
= 52 1282
imp 1283 8
all 1284
imp 1285 8
* 2 1282
+ 1287 12
= 374 1288
imp 1289 8
all 1290
imp 1291 8
imp 1292 8
imp 1286 1293
imp 1294 8
= 22 262
imp 1296 8
imp 1239 1297
imp 1298 8
imp 1299 8
imp 1295 1300
imp 1301 8
imp 1302 8
all 1303
imp 1304 8
imp 1305 8
all 1306
imp 1307 8
* 506 68
s 1309
= 52 1310
imp 1311 8
all 1312
imp 1313 8
* 2 1310
+ 1315 12
= 75 1316
imp 1317 8
all 1318
imp 1319 8
imp 1320 8
imp 1314 1321
imp 1322 8
imp 1239 294
imp 1324 8
imp 1325 8
imp 1323 1326
imp 1327 8
imp 1328 8
all 1329
imp 1330 8
imp 1331 8
all 1332
imp 1333 8
= 25 1
= 1027 68
imp 1336 8
all 1337
imp 1338 8
* 46 4
s 1340
= 197 1341
imp 1342 8
all 1343
imp 1344 8
* 2 1341
+ 1346 25
= 12 1347
imp 1348 8
all 1349
imp 1350 8
imp 1351 8
imp 1345 1352
imp 1353 8
= 44 233
imp 1355 8
all 1356
imp 1357 8
v n25
* 46 1359
s 1360
= 52 1361
imp 1362 8
all 1363
imp 1364 8
v n26
* 2 1361
+ 1367 12
= 1366 1368
imp 1369 8
all 1370
imp 1371 8
imp 1372 8
imp 1365 1373
imp 1374 8
imp 1375 297
imp 1376 8
imp 1377 8
all 1378
imp 1379 8
imp 1380 8
all 1381
imp 1382 8
imp 1383 325
imp 1384 8
imp 1385 8
imp 67 1386
imp 1387 8
imp 1388 8
all 1389
imp 1390 8
imp 1391 8
all 1392
imp 1393 8
imp 1358 1394
all 1395
imp 1396 8
imp 1354 1397
imp 1398 8
imp 1399 8
imp 21 1400
imp 1401 8
imp 1402 8
all 1403
imp 1404 8
imp 1405 8
all 1406
imp 1407 8
= 24 1341
imp 1409 8
all 1410
imp 1411 8
+ 1346 22
= 12 1413
imp 1414 8
all 1415
imp 1416 8
imp 1417 8
imp 1412 1418
imp 1419 8
v n23
* 46 1421
s 1422
= 52 1423
imp 1424 8
all 1425
imp 1426 8
v n24
* 2 1423
+ 1429 12
= 1428 1430
imp 1431 8
all 1432
imp 1433 8
imp 1434 8
imp 1427 1435
imp 1436 8
imp 1437 297
imp 1438 8
imp 1439 8
all 1440
imp 1441 8
imp 1442 8
all 1443
imp 1444 8
imp 1445 325
imp 1446 8
imp 1447 8
imp 67 1448
imp 1449 8
imp 1450 8
all 1451
imp 1452 8
imp 1453 8
all 1454
imp 1455 8
imp 1358 1456
all 1457
imp 1458 8
imp 1420 1459
imp 1460 8
imp 1461 8
imp 21 1462
imp 1463 8
imp 1464 8
all 1465
imp 1466 8
imp 1467 8
all 1468
imp 1469 8
* 12 496
+ 2 1471
= 4 1472
imp 1470 1473
imp 1408 1474
imp 1339 1475
all 1476
all 1477
all 1478
= 3 99
imp 1480 8
all 1481
imp 1482 8
= 104 99
imp 1484 8
all 1485
imp 1486 8
* 45 233
+ 306 1488
= 1027 1489
imp 1487 1490
imp 1483 1491
imp 1479 1492
imp 1335 1493
imp 1334 1494
imp 1308 1495
imp 1280 1496
imp 1252 1497
imp 1127 1498
imp 1100 1499
imp 1054 1500
all 1501
all 1502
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
= 3 363
imp 1518 8
all 1519
imp 1520 8
= 104 363
imp 1522 8
all 1523
imp 1524 8
= 1027 85
imp 1526 8
all 1527
imp 1528 8
* 46 1428
s 1530
= 52 1531
imp 1532 8
all 1533
imp 1534 8
* 2 1531
+ 1536 12
= 1359 1537
imp 1538 8
all 1539
imp 1540 8
imp 1541 8
imp 1535 1542
imp 1543 8
imp 1544 297
imp 1545 8
imp 1546 8
all 1547
imp 1548 8
imp 1549 8
all 1550
imp 1551 8
imp 1552 325
imp 1553 8
imp 1554 8
imp 67 1555
imp 1556 8
imp 1557 8
all 1558
imp 1559 8
imp 1560 8
all 1561
imp 1562 8
imp 1358 1563
all 1564
imp 1565 8
imp 1354 1566
imp 1567 8
imp 1568 8
imp 21 1569
imp 1570 8
imp 1571 8
all 1572
imp 1573 8
imp 1574 8
all 1575
imp 1576 8
v n22
* 46 1578
s 1579
= 52 1580
imp 1581 8
all 1582
imp 1583 8
* 2 1580
+ 1585 12
= 1421 1586
imp 1587 8
all 1588
imp 1589 8
imp 1590 8
imp 1584 1591
imp 1592 8
imp 1593 297
imp 1594 8
imp 1595 8
all 1596
imp 1597 8
imp 1598 8
all 1599
imp 1600 8
imp 1601 325
imp 1602 8
imp 1603 8
imp 67 1604
imp 1605 8
imp 1606 8
all 1607
imp 1608 8
imp 1609 8
all 1610
imp 1611 8
imp 1358 1612
all 1613
imp 1614 8
imp 1420 1615
imp 1616 8
imp 1617 8
imp 21 1618
imp 1619 8
imp 1620 8
all 1621
imp 1622 8
imp 1623 8
all 1624
imp 1625 8
* 12 99
+ 2 1627
= 4 1628
imp 1626 1629
imp 1577 1630
imp 1529 1631
all 1632
all 1633
all 1634
= 52 496
imp 1636 8
all 1637
imp 1638 8
* 51 75
s 1640
= 44 1641
imp 1642 8
all 1643
imp 1644 8
* 2 1641
+ 1646 4
= 101 1647
imp 1648 8
all 1649
imp 1650 8
imp 1651 8
imp 1645 1652
imp 1653 8
* 26 117
s 1655
= 52 1656
imp 1657 8
all 1658
imp 1659 8
* 2 1656
+ 1661 12
= 864 1662
imp 1663 8
all 1664
imp 1665 8
imp 1666 8
imp 1660 1667
imp 1668 8
* 26 161
s 1670
= 44 1671
imp 1672 8
all 1673
imp 1674 8
* 2 1671
+ 1676 4
= 663 1677
imp 1678 8
all 1679
imp 1680 8
imp 1681 8
imp 1675 1682
imp 1683 8
imp 1684 707
imp 1685 8
imp 1686 8
imp 1669 1687
imp 1688 8
imp 1689 8
all 1690
imp 1691 8
imp 1692 8
all 1693
imp 1694 8
imp 1654 1695
imp 1639 1696
all 1697
all 1698
* 51 85
s 1700
= 44 1701
imp 1702 8
all 1703
imp 1704 8
* 2 1701
+ 1706 4
= 68 1707
imp 1708 8
all 1709
imp 1710 8
imp 1711 8
imp 1705 1712
imp 1713 8
= 52 1671
imp 1715 8
all 1716
imp 1717 8
+ 1676 12
= 663 1719
imp 1720 8
all 1721
imp 1722 8
imp 1723 8
imp 1718 1724
imp 1725 8
= 44 1656
imp 1727 8
all 1728
imp 1729 8
+ 1661 4
= 864 1731
imp 1732 8
all 1733
imp 1734 8
imp 1735 8
imp 1730 1736
imp 1737 8
imp 1738 707
imp 1739 8
imp 1740 8
imp 1726 1741
imp 1742 8
imp 1743 8
all 1744
imp 1745 8
imp 1746 8
all 1747
imp 1748 8
imp 1714 1749
imp 1639 1750
all 1751
all 1752
s 103
* 1754 4
s 1755
= 777 1756
imp 1757 8
all 1758
imp 1759 8
* 2 1756
+ 1761 233
= 12 1762
imp 1763 8
all 1764
imp 1765 8
imp 1766 8
imp 1760 1767
imp 1768 8
= 44 103
imp 1770 8
all 1771
imp 1772 8
* 46 803
s 1774
= 52 1775
imp 1776 8
all 1777
imp 1778 8
* 2 1775
+ 1780 12
= 1578 1781
imp 1782 8
all 1783
imp 1784 8
imp 1785 8
imp 1779 1786
imp 1787 8
imp 1788 456
imp 1789 8
imp 1790 8
all 1791
imp 1792 8
imp 1793 8
all 1794
imp 1795 8
imp 1796 325
imp 1797 8
imp 1798 8
imp 67 1799
imp 1800 8
imp 1801 8
all 1802
imp 1803 8
imp 1804 8
all 1805
imp 1806 8
imp 1773 1807
all 1808
imp 1809 8
imp 1769 1810
imp 1811 8
imp 1812 8
imp 21 1813
imp 1814 8
imp 1815 8
all 1816
imp 1817 8
imp 1818 8
all 1819
imp 1820 8
= 160 1756
imp 1822 8
all 1823
imp 1824 8
+ 1761 45
= 12 1826
imp 1827 8
all 1828
imp 1829 8
imp 1830 8
imp 1825 1831
imp 1832 8
* 46 864
s 1834
= 52 1835
imp 1836 8
all 1837
imp 1838 8
* 2 1835
+ 1840 12
= 397 1841
imp 1842 8
all 1843
imp 1844 8
imp 1845 8
imp 1839 1846
imp 1847 8
imp 1848 456
imp 1849 8
imp 1850 8
all 1851
imp 1852 8
imp 1853 8
all 1854
imp 1855 8
imp 1856 325
imp 1857 8
imp 1858 8
imp 67 1859
imp 1860 8
imp 1861 8
all 1862
imp 1863 8
imp 1864 8
all 1865
imp 1866 8
imp 1773 1867
all 1868
imp 1869 8
imp 1833 1870
imp 1871 8
imp 1872 8
imp 21 1873
imp 1874 8
imp 1875 8
all 1876
imp 1877 8
imp 1878 8
all 1879
imp 1880 8
= 197 1756
imp 1882 8
all 1883
imp 1884 8
+ 1761 25
= 12 1886
imp 1887 8
all 1888
imp 1889 8
imp 1890 8
imp 1885 1891
imp 1892 8
* 46 663
s 1894
= 52 1895
imp 1896 8
all 1897
imp 1898 8
* 2 1895
+ 1900 12
= 117 1901
imp 1902 8
all 1903
imp 1904 8
imp 1905 8
imp 1899 1906
imp 1907 8
imp 1908 456
imp 1909 8
imp 1910 8
all 1911
imp 1912 8
imp 1913 8
all 1914
imp 1915 8
imp 1916 325
imp 1917 8
imp 1918 8
imp 67 1919
imp 1920 8
imp 1921 8
all 1922
imp 1923 8
imp 1924 8
all 1925
imp 1926 8
imp 1773 1927
all 1928
imp 1929 8
imp 1893 1930
imp 1931 8
imp 1932 8
imp 21 1933
imp 1934 8
imp 1935 8
all 1936
imp 1937 8
imp 1938 8
all 1939
imp 1940 8
= 24 1756
imp 1942 8
all 1943
imp 1944 8
+ 1761 22
= 12 1946
imp 1947 8
all 1948
imp 1949 8
imp 1950 8
imp 1945 1951
imp 1952 8
* 46 395
s 1954
= 52 1955
imp 1956 8
all 1957
imp 1958 8
* 2 1955
+ 1960 12
= 161 1961
imp 1962 8
all 1963
imp 1964 8
imp 1965 8
imp 1959 1966
imp 1967 8
imp 1968 456
imp 1969 8
imp 1970 8
all 1971
imp 1972 8
imp 1973 8
all 1974
imp 1975 8
imp 1976 325
imp 1977 8
imp 1978 8
imp 67 1979
imp 1980 8
imp 1981 8
all 1982
imp 1983 8
imp 1984 8
all 1985
imp 1986 8
imp 1773 1987
all 1988
imp 1989 8
imp 1953 1990
imp 1991 8
imp 1992 8
imp 21 1993
imp 1994 8
imp 1995 8
all 1996
imp 1997 8
imp 1998 8
all 1999
imp 2000 8
* 25 45
+ 306 2002
= 1027 2003
imp 2001 2004
imp 1941 2005
imp 1881 2006
imp 1821 2007
imp 1753 2008
imp 1699 2009
imp 1635 2010
imp 1525 2011
imp 1521 2012
all 2013
all 2014
all 2015
all 2016
all 2017
all 2018
all 2019
all 2020
all 2021
all 2022
all 2023
all 2024
all 2025
all 2026
all 2027
imp 1517 2028
imp 1050 2029
imp 643 2030"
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
s 0
+ 56 1
* 56 5
s 58
= 57 59
imp 60 32
all 61
imp 62 32
* 1 59
+ 64 0
= 17 65
imp 66 32
all 67
imp 68 32
imp 69 32
imp 63 70
imp 71 32
s 37
+ 73 1
v n4
s 75
s 76
* 77 5
s 78
= 74 79
imp 80 32
all 81
imp 82 32
* 1 79
+ 84 37
= 17 85
imp 86 32
all 87
imp 88 32
imp 89 32
imp 83 90
imp 91 32
v n5
s 93
= 7 94
imp 95 32
all 96
imp 97 32
s 17
+ 99 1
* 73 75
s 101
= 100 102
imp 103 32
all 104
imp 105 32
* 1 102
+ 107 17
= 93 108
imp 109 32
all 110
imp 111 32
imp 112 32
imp 106 113
imp 114 32
v n11
* 94 116
s 117
= 100 118
imp 119 32
all 120
imp 121 32
v n12
* 1 118
+ 124 17
= 123 125
imp 126 32
all 127
imp 128 32
imp 129 32
imp 122 130
imp 131 32
v n10
s 133
+ 134 1
= 135 93
imp 136 32
all 137
imp 138 32
= 1 0
imp 139 140
+ 93 1
= 142 133
imp 143 32
all 144
imp 145 32
v n8
+ 147 37
v n13
= 148 149
s 56
+ 151 1
= 152 59
imp 153 32
all 154
imp 155 32
+ 64 56
= 17 157
imp 158 32
all 159
imp 160 32
imp 161 32
imp 156 162
imp 163 32
v n18
= 100 165
imp 166 32
all 167
imp 168 32
* 99 37
s 170
= 7 171
imp 172 32
all 173
imp 174 32
* 1 171
+ 176 5
= 75 177
imp 178 32
all 179
imp 180 32
imp 181 32
imp 175 182
imp 183 32
* 99 5
s 185
+ 186 1
s 99
* 188 37
s 189
= 187 190
imp 191 32
all 192
imp 193 32
* 1 190
+ 195 185
= 75 196
imp 197 32
all 198
imp 199 32
imp 200 32
imp 194 201
imp 202 32
imp 184 203
imp 169 204
all 205
all 206
+ 94 1
v n16
s 209
* 210 5
s 211
= 208 212
imp 213 32
all 214
imp 215 32
* 1 212
+ 217 93
= 17 218
imp 219 32
all 220
imp 221 32
imp 222 32
imp 216 223
imp 224 32
imp 225 32
imp 207 226
imp 227 32
imp 228 32
imp 164 229
imp 230 32
imp 231 32
all 232
imp 233 32
imp 234 32
all 235
imp 236 32
= 100 149
imp 238 32
all 239
imp 240 32
imp 241 204
all 242
all 243
+ 76 1
s 116
* 246 5
s 247
= 245 248
imp 249 32
all 250
imp 251 32
* 1 248
+ 253 75
= 17 254
imp 255 32
all 256
imp 257 32
imp 258 32
imp 252 259
imp 260 32
imp 261 32
imp 244 262
imp 263 32
imp 264 32
imp 164 265
imp 266 32
imp 267 32
all 268
imp 269 32
imp 270 32
all 271
imp 272 32
= 100 147
imp 274 32
all 275
imp 276 32
imp 277 204
all 278
all 279
v n6
s 281
* 282 5
s 283
= 74 284
imp 285 32
all 286
imp 287 32
* 1 284
+ 289 37
= 17 290
imp 291 32
all 292
imp 293 32
imp 294 32
imp 288 295
imp 296 32
imp 297 32
imp 280 298
imp 299 32
imp 300 32
imp 164 301
imp 302 32
imp 303 32
all 304
imp 305 32
imp 306 32
all 307
imp 308 32
* 5 1
* 310 75
= 311 17
imp 312 32
imp 309 313
imp 314 32
imp 315 32
imp 273 316
imp 317 32
imp 318 32
imp 237 319
imp 320 32
imp 321 32
imp 150 322
imp 323 32
imp 324 32
all 325
imp 326 32
imp 327 32
all 328
imp 329 32
imp 330 32
all 331
imp 332 32
imp 333 32
all 334
imp 335 32
imp 146 336
imp 337 32
imp 141 338
imp 339 32
= 17 310
imp 341 32
imp 340 342
imp 343 32
imp 344 32
imp 132 345
imp 346 32
imp 347 32
all 348
imp 349 32
imp 350 32
all 351
imp 352 32
s 18
+ 354 1
s 73
* 356 75
s 357
= 355 358
imp 359 32
all 360
imp 361 32
* 1 358
+ 363 18
= 93 364
imp 365 32
all 366
imp 367 32
imp 368 32
imp 362 369
imp 370 32
imp 371 32
imp 353 372
imp 373 32
imp 374 32
imp 115 375
imp 376 32
imp 377 32
all 378
imp 379 32
imp 380 32
all 381
imp 382 32
imp 98 383
all 384
imp 385 32
imp 92 386
imp 387 32
imp 388 32
imp 72 389
imp 390 32
imp 391 32
all 392
imp 393 32
imp 394 32
all 395
imp 396 32
= 245 284
imp 398 32
all 399
imp 400 32
+ 289 75
= 17 402
imp 403 32
all 404
imp 405 32
imp 406 32
imp 401 407
imp 408 32
v n7
= 7 410
imp 411 32
all 412
imp 413 32
* 94 149
s 415
= 100 416
imp 417 32
all 418
imp 419 32
v n14
* 1 416
+ 422 17
= 421 423
imp 424 32
all 425
imp 426 32
imp 427 32
imp 420 428
imp 429 32
s 123
+ 431 1
= 432 93
imp 433 32
all 434
imp 435 32
imp 436 140
= 142 123
imp 438 32
all 439
imp 440 32
v n15
= 148 442
v n20
= 100 444
imp 445 32
all 446
imp 447 32
imp 448 204
all 449
all 450
s 165
* 452 5
s 453
= 208 454
imp 455 32
all 456
imp 457 32
* 1 454
+ 459 93
= 17 460
imp 461 32
all 462
imp 463 32
imp 464 32
imp 458 465
imp 466 32
imp 467 32
imp 451 468
imp 469 32
imp 470 32
imp 164 471
imp 472 32
imp 473 32
all 474
imp 475 32
imp 476 32
all 477
imp 478 32
imp 479 319
imp 480 32
imp 481 32
imp 443 482
imp 483 32
imp 484 32
all 485
imp 486 32
imp 487 32
all 488
imp 489 32
imp 490 32
all 491
imp 492 32
imp 493 32
all 494
imp 495 32
imp 441 496
imp 497 32
imp 437 498
imp 499 32
imp 500 342
imp 501 32
imp 502 32
imp 430 503
imp 504 32
imp 505 32
all 506
imp 507 32
imp 508 32
all 509
imp 510 32
imp 511 372
imp 512 32
imp 513 32
imp 115 514
imp 515 32
imp 516 32
all 517
imp 518 32
imp 519 32
all 520
imp 521 32
imp 414 522
all 523
imp 524 32
imp 409 525
imp 526 32
imp 527 32
imp 72 528
imp 529 32
imp 530 32
all 531
imp 532 32
imp 533 32
all 534
imp 535 32
* 282 147
s 537
= 100 538
imp 539 32
all 540
imp 541 32
v n9
* 1 538
+ 544 17
= 543 545
imp 546 32
all 547
imp 548 32
imp 549 32
imp 542 550
imp 551 32
s 410
+ 553 1
= 554 281
imp 555 32
all 556
imp 557 32
imp 558 140
+ 281 1
= 560 410
imp 561 32
all 562
imp 563 32
+ 543 37
= 565 133
= 100 442
imp 567 32
all 568
imp 569 32
imp 570 204
all 571
all 572
s 149
* 574 5
s 575
= 208 576
imp 577 32
all 578
imp 579 32
* 1 576
+ 581 93
= 17 582
imp 583 32
all 584
imp 585 32
imp 586 32
imp 580 587
imp 588 32
imp 589 32
imp 573 590
imp 591 32
imp 592 32
imp 164 593
imp 594 32
imp 595 32
all 596
imp 597 32
imp 598 32
all 599
imp 600 32
= 100 421
imp 602 32
all 603
imp 604 32
imp 605 204
all 606
all 607
* 431 5
s 609
= 245 610
imp 611 32
all 612
imp 613 32
* 1 610
+ 615 75
= 17 616
imp 617 32
all 618
imp 619 32
imp 620 32
imp 614 621
imp 622 32
imp 623 32
imp 608 624
imp 625 32
imp 626 32
imp 164 627
imp 628 32
imp 629 32
all 630
imp 631 32
imp 632 32
all 633
imp 634 32
imp 635 316
imp 636 32
imp 637 32
imp 601 638
imp 639 32
imp 640 32
imp 566 641
imp 642 32
imp 643 32
all 644
imp 645 32
imp 646 32
all 647
imp 648 32
imp 649 32
all 650
imp 651 32
imp 652 32
all 653
imp 654 32
imp 564 655
imp 656 32
imp 559 657
imp 658 32
imp 659 342
imp 660 32
imp 661 32
imp 552 662
imp 663 32
imp 664 32
all 665
imp 666 32
imp 667 32
all 668
imp 669 32
= 17 8
imp 671 32
imp 670 672
imp 673 32
imp 674 32
imp 536 675
imp 676 32
imp 677 32
all 678
imp 679 32
imp 680 32
all 681
imp 682 32
imp 397 683
all 684
all 685
all 686
all 687
all 688
imp 689 689
= 57 281
imp 691 32
all 692
imp 693 32
* 99 116
s 695
= 7 696
imp 697 32
all 698
imp 699 32
* 1 696
+ 701 5
= 123 702
imp 703 32
all 704
imp 705 32
imp 706 32
imp 700 707
imp 708 32
v n17
* 76 710
s 711
= 100 712
imp 713 32
all 714
imp 715 32
* 1 712
+ 717 17
= 165 718
imp 719 32
all 720
imp 721 32
imp 722 32
imp 716 723
imp 724 32
* 76 442
s 726
= 7 727
imp 728 32
all 729
imp 730 32
* 1 727
+ 732 5
= 209 733
imp 734 32
all 735
imp 736 32
imp 737 32
imp 731 738
imp 739 32
+ 1 1
= 75 741
imp 742 32
all 743
imp 744 32
= 17 5
imp 745 746
imp 745 32
= 17 1
imp 748 749
imp 750 32
imp 747 751
imp 752 32
imp 753 32
imp 740 754
imp 755 32
imp 756 32
imp 725 757
imp 758 32
imp 759 32
all 760
imp 761 32
imp 762 32
all 763
imp 764 32
imp 709 765
imp 277 766
all 767
all 768
* 99 543
s 770
= 7 771
imp 772 32
all 773
imp 774 32
* 1 771
+ 776 5
= 133 777
imp 778 32
all 779
imp 780 32
imp 781 32
imp 775 782
imp 783 32
= 100 727
imp 785 32
all 786
imp 787 32
+ 732 17
= 209 789
imp 790 32
all 791
imp 792 32
imp 793 32
imp 788 794
imp 795 32
= 7 712
imp 797 32
all 798
imp 799 32
+ 717 5
= 165 801
imp 802 32
all 803
imp 804 32
imp 805 32
imp 800 806
imp 807 32
imp 808 754
imp 809 32
imp 810 32
imp 796 811
imp 812 32
imp 813 32
all 814
imp 815 32
imp 816 32
all 817
imp 818 32
imp 784 819
imp 277 820
all 821
all 822
+ 282 1
* 151 5
s 825
= 824 826
imp 827 32
all 828
imp 829 32
* 1 826
+ 831 281
= 17 832
imp 833 32
all 834
imp 835 32
imp 836 32
imp 830 837
imp 838 32
= 7 56
imp 840 32
all 841
imp 842 32
* 94 444
s 844
= 100 845
imp 846 32
all 847
imp 848 32
v n21
* 1 845
+ 851 17
= 850 852
imp 853 32
all 854
imp 855 32
imp 856 32
imp 849 857
imp 858 32
imp 859 503
imp 860 32
imp 861 32
all 862
imp 863 32
imp 864 32
all 865
imp 866 32
imp 867 372
imp 868 32
imp 869 32
imp 115 870
imp 871 32
imp 872 32
all 873
imp 874 32
imp 875 32
all 876
imp 877 32
imp 843 878
all 879
imp 880 32
imp 839 881
imp 882 32
imp 883 32
imp 72 884
imp 885 32
imp 886 32
all 887
imp 888 32
imp 889 32
all 890
imp 891 32
= 208 826
imp 893 32
all 894
imp 895 32
+ 831 93
= 17 897
imp 898 32
all 899
imp 900 32
imp 901 32
imp 896 902
imp 903 32
* 94 165
s 905
= 100 906
imp 907 32
all 908
imp 909 32
v n19
* 1 906
+ 912 17
= 911 913
imp 914 32
all 915
imp 916 32
imp 917 32
imp 910 918
imp 919 32
imp 920 503
imp 921 32
imp 922 32
all 923
imp 924 32
imp 925 32
all 926
imp 927 32
imp 928 372
imp 929 32
imp 930 32
imp 115 931
imp 932 32
imp 933 32
all 934
imp 935 32
imp 936 32
all 937
imp 938 32
imp 843 939
all 940
imp 941 32
imp 904 942
imp 943 32
imp 944 32
imp 72 945
imp 946 32
imp 947 32
all 948
imp 949 32
imp 950 32
all 951
imp 952 32
= 245 826
imp 954 32
all 955
imp 956 32
+ 831 75
= 17 958
imp 959 32
all 960
imp 961 32
imp 962 32
imp 957 963
imp 964 32
* 94 209
s 966
= 100 967
imp 968 32
all 969
imp 970 32
* 1 967
+ 972 17
= 710 973
imp 974 32
all 975
imp 976 32
imp 977 32
imp 971 978
imp 979 32
imp 980 503
imp 981 32
imp 982 32
all 983
imp 984 32
imp 985 32
all 986
imp 987 32
imp 988 372
imp 989 32
imp 990 32
imp 115 991
imp 992 32
imp 993 32
all 994
imp 995 32
imp 996 32
all 997
imp 998 32
imp 843 999
all 1000
imp 1001 32
imp 965 1002
imp 1003 32
imp 1004 32
imp 72 1005
imp 1006 32
imp 1007 32
all 1008
imp 1009 32
imp 1010 32
all 1011
imp 1012 32
= 74 826
imp 1014 32
all 1015
imp 1016 32
+ 831 37
= 17 1018
imp 1019 32
all 1020
imp 1021 32
imp 1022 32
imp 1017 1023
imp 1024 32
* 94 421
s 1026
= 100 1027
imp 1028 32
all 1029
imp 1030 32
* 1 1027
+ 1032 17
= 442 1033
imp 1034 32
all 1035
imp 1036 32
imp 1037 32
imp 1031 1038
imp 1039 32
imp 1040 503
imp 1041 32
imp 1042 32
all 1043
imp 1044 32
imp 1045 32
all 1046
imp 1047 32
imp 1048 372
imp 1049 32
imp 1050 32
imp 115 1051
imp 1052 32
imp 1053 32
all 1054
imp 1055 32
imp 1056 32
all 1057
imp 1058 32
imp 843 1059
all 1060
imp 1061 32
imp 1025 1062
imp 1063 32
imp 1064 32
imp 72 1065
imp 1066 32
imp 1067 32
all 1068
imp 1069 32
imp 1070 32
all 1071
imp 1072 32
+ 18 0
= 38 1074
imp 1073 1075
imp 1013 1076
imp 953 1077
imp 892 1078
imp 823 1079
imp 769 1080
imp 694 1081
all 1082
all 1083
all 1084
all 1085
all 1086
all 1087
all 1088
all 1089
all 1090
all 1091
all 1092
all 1093
all 1094
all 1095
imp 1096 1096
= 208 147
imp 1098 32
all 1099
imp 1100 32
= 100 133
imp 1102 32
all 1103
imp 1104 32
* 99 149
s 1106
= 7 1107
imp 1108 32
all 1109
imp 1110 32
* 1 1107
+ 1112 5
= 421 1113
imp 1114 32
all 1115
imp 1116 32
imp 1117 32
imp 1111 1118
imp 1119 32
* 76 911
s 1121
= 100 1122
imp 1123 32
all 1124
imp 1125 32
* 1 1122
+ 1127 17
= 444 1128
imp 1129 32
all 1130
imp 1131 32
imp 1132 32
imp 1126 1133
imp 1134 32
imp 1135 811
imp 1136 32
imp 1137 32
all 1138
imp 1139 32
imp 1140 32
all 1141
imp 1142 32
imp 1120 1143
imp 1105 1144
all 1145
all 1146
= 7 1122
imp 1148 32
all 1149
imp 1150 32
+ 1127 5
= 444 1152
imp 1153 32
all 1154
imp 1155 32
imp 1156 32
imp 1151 1157
imp 1158 32
imp 1159 754
imp 1160 32
imp 1161 32
imp 725 1162
imp 1163 32
imp 1164 32
all 1165
imp 1166 32
imp 1167 32
all 1168
imp 1169 32
imp 709 1170
imp 1105 1171
all 1172
all 1173
* 553 710
s 1175
= 100 1176
imp 1177 32
all 1178
imp 1179 32
* 1 1176
+ 1181 17
= 165 1182
imp 1183 32
all 1184
imp 1185 32
imp 1186 32
imp 1180 1187
imp 1188 32
s 147
+ 1190 1
= 1191 410
imp 1192 32
all 1193
imp 1194 32
imp 1195 140
+ 410 1
= 1197 147
imp 1198 32
all 1199
imp 1200 32
+ 133 37
= 1202 116
= 100 209
imp 1204 32
all 1205
imp 1206 32
imp 1207 204
all 1208
all 1209
s 421
* 1211 5
s 1212
= 208 1213
imp 1214 32
all 1215
imp 1216 32
* 1 1213
+ 1218 93
= 17 1219
imp 1220 32
all 1221
imp 1222 32
imp 1223 32
imp 1217 1224
imp 1225 32
imp 1226 32
imp 1210 1227
imp 1228 32
imp 1229 32
imp 164 1230
imp 1231 32
imp 1232 32
all 1233
imp 1234 32
imp 1235 32
all 1236
imp 1237 32
= 245 576
imp 1239 32
all 1240
imp 1241 32
+ 581 75
= 17 1243
imp 1244 32
all 1245
imp 1246 32
imp 1247 32
imp 1242 1248
imp 1249 32
imp 1250 32
imp 573 1251
imp 1252 32
imp 1253 32
imp 164 1254
imp 1255 32
imp 1256 32
all 1257
imp 1258 32
imp 1259 32
all 1260
imp 1261 32
imp 1262 316
imp 1263 32
imp 1264 32
imp 1238 1265
imp 1266 32
imp 1267 32
imp 1203 1268
imp 1269 32
imp 1270 32
all 1271
imp 1272 32
imp 1273 32
all 1274
imp 1275 32
imp 1276 32
all 1277
imp 1278 32
imp 1279 32
all 1280
imp 1281 32
imp 1201 1282
imp 1283 32
imp 1196 1284
imp 1285 32
= 93 310
imp 1287 32
imp 1286 1288
imp 1289 32
imp 1290 32
imp 1189 1291
imp 1292 32
imp 1293 32
all 1294
imp 1295 32
imp 1296 32
all 1297
imp 1298 32
* 553 442
s 1300
= 100 1301
imp 1302 32
all 1303
imp 1304 32
* 1 1301
+ 1306 17
= 209 1307
imp 1308 32
all 1309
imp 1310 32
imp 1311 32
imp 1305 1312
imp 1313 32
= 75 310
imp 1315 32
imp 1286 1316
imp 1317 32
imp 1318 32
imp 1314 1319
imp 1320 32
imp 1321 32
all 1322
imp 1323 32
imp 1324 32
all 1325
imp 1326 32
* 553 149
s 1328
= 100 1329
imp 1330 32
all 1331
imp 1332 32
* 1 1329
+ 1334 17
= 421 1335
imp 1336 32
all 1337
imp 1338 32
imp 1339 32
imp 1333 1340
imp 1341 32
= 37 310
imp 1343 32
imp 1286 1344
imp 1345 32
imp 1346 32
imp 1342 1347
imp 1348 32
imp 1349 32
all 1350
imp 1351 32
imp 1352 32
all 1353
imp 1354 32
* 553 116
s 1356
= 100 1357
imp 1358 32
all 1359
imp 1360 32
* 1 1357
+ 1362 17
= 123 1363
imp 1364 32
all 1365
imp 1366 32
imp 1367 32
imp 1361 1368
imp 1369 32
imp 1286 342
imp 1371 32
imp 1372 32
imp 1370 1373
imp 1374 32
imp 1375 32
all 1376
imp 1377 32
imp 1378 32
all 1379
imp 1380 32
= 75 56
= 38 116
imp 1383 32
all 1384
imp 1385 32
* 94 5
s 1387
= 245 1388
imp 1389 32
all 1390
imp 1391 32
* 1 1388
+ 1393 75
= 17 1394
imp 1395 32
all 1396
imp 1397 32
imp 1398 32
imp 1392 1399
imp 1400 32
= 7 281
imp 1402 32
all 1403
imp 1404 32
v n25
* 94 1406
s 1407
= 100 1408
imp 1409 32
all 1410
imp 1411 32
v n26
* 1 1408
+ 1414 17
= 1413 1415
imp 1416 32
all 1417
imp 1418 32
imp 1419 32
imp 1412 1420
imp 1421 32
imp 1422 345
imp 1423 32
imp 1424 32
all 1425
imp 1426 32
imp 1427 32
all 1428
imp 1429 32
imp 1430 372
imp 1431 32
imp 1432 32
imp 115 1433
imp 1434 32
imp 1435 32
all 1436
imp 1437 32
imp 1438 32
all 1439
imp 1440 32
imp 1405 1441
all 1442
imp 1443 32
imp 1401 1444
imp 1445 32
imp 1446 32
imp 72 1447
imp 1448 32
imp 1449 32
all 1450
imp 1451 32
imp 1452 32
all 1453
imp 1454 32
= 74 1388
imp 1456 32
all 1457
imp 1458 32
+ 1393 37
= 17 1460
imp 1461 32
all 1462
imp 1463 32
imp 1464 32
imp 1459 1465
imp 1466 32
v n23
* 94 1468
s 1469
= 100 1470
imp 1471 32
all 1472
imp 1473 32
v n24
* 1 1470
+ 1476 17
= 1475 1477
imp 1478 32
all 1479
imp 1480 32
imp 1481 32
imp 1474 1482
imp 1483 32
imp 1484 345
imp 1485 32
imp 1486 32
all 1487
imp 1488 32
imp 1489 32
all 1490
imp 1491 32
imp 1492 372
imp 1493 32
imp 1494 32
imp 115 1495
imp 1496 32
imp 1497 32
all 1498
imp 1499 32
imp 1500 32
all 1501
imp 1502 32
imp 1405 1503
all 1504
imp 1505 32
imp 1467 1506
imp 1507 32
imp 1508 32
imp 72 1509
imp 1510 32
imp 1511 32
all 1512
imp 1513 32
imp 1514 32
all 1515
imp 1516 32
* 17 543
+ 1 1518
= 5 1519
imp 1517 1520
imp 1455 1521
imp 1386 1522
all 1523
all 1524
all 1525
= 57 147
imp 1527 32
all 1528
imp 1529 32
= 152 147
imp 1531 32
all 1532
imp 1533 32
* 93 281
+ 18 1535
= 38 1536
imp 1534 1537
imp 1530 1538
imp 1526 1539
imp 1382 1540
imp 1381 1541
imp 1355 1542
imp 1327 1543
imp 1299 1544
imp 1174 1545
imp 1147 1546
imp 1101 1547
all 1548
all 1549
all 1550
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
imp 1564 1564
+ 1211 1
= 1566 93
imp 1567 32
all 1568
imp 1569 32
imp 1570 140
= 142 421
imp 1572 32
all 1573
imp 1574 32
= 148 710
v n22
= 100 1577
imp 1578 32
all 1579
imp 1580 32
imp 1581 204
all 1582
all 1583
s 444
* 1585 5
s 1586
= 208 1587
imp 1588 32
all 1589
imp 1590 32
* 1 1587
+ 1592 93
= 17 1593
imp 1594 32
all 1595
imp 1596 32
imp 1597 32
imp 1591 1598
imp 1599 32
imp 1600 32
imp 1584 1601
imp 1602 32
imp 1603 32
imp 164 1604
imp 1605 32
imp 1606 32
all 1607
imp 1608 32
imp 1609 32
all 1610
imp 1611 32
imp 1612 319
imp 1613 32
imp 1614 32
imp 1576 1615
imp 1616 32
imp 1617 32
all 1618
imp 1619 32
imp 1620 32
all 1621
imp 1622 32
imp 1623 32
all 1624
imp 1625 32
imp 1626 32
all 1627
imp 1628 32
imp 1575 1629
imp 1630 32
imp 1571 1631
imp 1632 32
imp 1633 342
imp 1634 32
imp 1635 32
imp 1484 1636
imp 1637 32
imp 1638 32
all 1639
imp 1640 32
imp 1641 32
all 1642
imp 1643 32
imp 1644 372
imp 1645 32
imp 1646 32
imp 115 1647
imp 1648 32
imp 1649 32
all 1650
imp 1651 32
imp 1652 32
all 1653
imp 1654 32
imp 843 1655
all 1656
imp 1657 32
imp 965 1658
imp 1659 32
imp 1660 32
imp 72 1661
imp 1662 32
imp 1663 32
all 1664
imp 1665 32
imp 1666 32
all 1667
imp 1668 32
* 151 165
s 1670
= 100 1671
imp 1672 32
all 1673
imp 1674 32
* 1 1671
+ 1676 17
= 911 1677
imp 1678 32
all 1679
imp 1680 32
imp 1681 32
imp 1675 1682
imp 1683 32
s 543
+ 1685 1
= 1686 56
imp 1687 32
all 1688
imp 1689 32
imp 1690 140
= 57 543
imp 1692 32
all 1693
imp 1694 32
+ 56 37
= 1696 123
= 100 710
imp 1698 32
all 1699
imp 1700 32
imp 1701 204
all 1702
all 1703
s 442
* 1705 5
s 1706
= 208 1707
imp 1708 32
all 1709
imp 1710 32
* 1 1707
+ 1712 93
= 17 1713
imp 1714 32
all 1715
imp 1716 32
imp 1717 32
imp 1711 1718
imp 1719 32
imp 1720 32
imp 1704 1721
imp 1722 32
imp 1723 32
imp 164 1724
imp 1725 32
imp 1726 32
all 1727
imp 1728 32
imp 1729 32
all 1730
imp 1731 32
= 100 56
imp 1733 32
all 1734
imp 1735 32
imp 1736 204
all 1737
all 1738
imp 965 32
imp 1739 1740
imp 1741 32
imp 1742 32
imp 164 1743
imp 1744 32
imp 1745 32
all 1746
imp 1747 32
imp 1748 32
all 1749
imp 1750 32
imp 1751 316
imp 1752 32
imp 1753 32
imp 1732 1754
imp 1755 32
imp 1756 32
imp 1697 1757
imp 1758 32
imp 1759 32
all 1760
imp 1761 32
imp 1762 32
all 1763
imp 1764 32
imp 1765 32
all 1766
imp 1767 32
imp 1768 32
all 1769
imp 1770 32
imp 1695 1771
imp 1772 32
imp 1691 1773
imp 1774 32
imp 1775 342
imp 1776 32
imp 1777 32
imp 1684 1778
imp 1779 32
imp 1780 32
all 1781
imp 1782 32
imp 1783 32
all 1784
imp 1785 32
= 93 8
imp 1787 32
imp 1786 1788
imp 1789 32
imp 1790 32
imp 1669 1791
imp 1792 32
imp 1793 32
all 1794
imp 1795 32
imp 1796 32
all 1797
s 151
* 1799 5
s 1800
= 824 1801
imp 1802 32
all 1803
imp 1804 32
* 1 1801
+ 1806 281
= 17 1807
imp 1808 32
all 1809
imp 1810 32
imp 1811 32
imp 1805 1812
imp 1813 32
= 7 151
imp 1815 32
all 1816
imp 1817 32
* 94 850
s 1819
= 100 1820
imp 1821 32
all 1822
imp 1823 32
* 1 1820
+ 1825 17
= 1577 1826
imp 1827 32
all 1828
imp 1829 32
imp 1830 32
imp 1824 1831
imp 1832 32
imp 1833 503
imp 1834 32
imp 1835 32
all 1836
imp 1837 32
imp 1838 32
all 1839
imp 1840 32
imp 1841 372
imp 1842 32
imp 1843 32
imp 115 1844
imp 1845 32
imp 1846 32
all 1847
imp 1848 32
imp 1849 32
all 1850
imp 1851 32
imp 1818 1852
all 1853
imp 1854 32
imp 1814 1855
imp 1856 32
imp 1857 32
imp 72 1858
imp 1859 32
imp 1860 32
all 1861
imp 1862 32
imp 1863 32
all 1864
imp 1865 32
= 74 1801
imp 1867 32
all 1868
imp 1869 32
+ 1806 37
= 17 1871
imp 1872 32
all 1873
imp 1874 32
imp 1875 32
imp 1870 1876
imp 1877 32
* 94 1577
s 1879
= 100 1880
imp 1881 32
all 1882
imp 1883 32
* 1 1880
+ 1885 17
= 1468 1886
imp 1887 32
all 1888
imp 1889 32
imp 1890 32
imp 1884 1891
imp 1892 32
+ 574 1
= 1894 93
imp 1895 32
all 1896
imp 1897 32
imp 1898 140
= 142 149
imp 1900 32
all 1901
imp 1902 32
= 148 209
= 100 850
imp 1905 32
all 1906
imp 1907 32
imp 1908 204
all 1909
all 1910
s 911
* 1912 5
s 1913
= 208 1914
imp 1915 32
all 1916
imp 1917 32
* 1 1914
+ 1919 93
= 17 1920
imp 1921 32
all 1922
imp 1923 32
imp 1924 32
imp 1918 1925
imp 1926 32
imp 1927 32
imp 1911 1928
imp 1929 32
imp 1930 32
imp 164 1931
imp 1932 32
imp 1933 32
all 1934
imp 1935 32
imp 1936 32
all 1937
imp 1938 32
imp 1939 319
imp 1940 32
imp 1941 32
imp 1904 1942
imp 1943 32
imp 1944 32
all 1945
imp 1946 32
imp 1947 32
all 1948
imp 1949 32
imp 1950 32
all 1951
imp 1952 32
imp 1953 32
all 1954
imp 1955 32
imp 1903 1956
imp 1957 32
imp 1899 1958
imp 1959 32
imp 1960 342
imp 1961 32
imp 1962 32
imp 1893 1963
imp 1964 32
imp 1965 32
all 1966
imp 1967 32
imp 1968 32
all 1969
imp 1970 32
imp 1971 372
imp 1972 32
imp 1973 32
imp 115 1974
imp 1975 32
imp 1976 32
all 1977
imp 1978 32
imp 1979 32
all 1980
imp 1981 32
imp 1818 1982
all 1983
imp 1984 32
imp 1878 1985
imp 1986 32
imp 1987 32
imp 72 1988
imp 1989 32
imp 1990 32
all 1991
imp 1992 32
imp 1993 32
all 1994
imp 1995 32
* 94 1475
s 1997
= 100 1998
imp 1999 32
all 2000
imp 2001 32
* 1 1998
+ 2003 17
= 1406 2004
imp 2005 32
all 2006
imp 2007 32
imp 2008 32
imp 2002 2009
imp 2010 32
+ 1705 1
= 2012 93
imp 2013 32
all 2014
imp 2015 32
imp 2016 140
= 142 442
imp 2018 32
all 2019
imp 2020 32
= 148 165
= 100 1468
imp 2023 32
all 2024
imp 2025 32
imp 2026 204
all 2027
all 2028
s 850
* 2030 5
s 2031
= 208 2032
imp 2033 32
all 2034
imp 2035 32
* 1 2032
+ 2037 93
= 17 2038
imp 2039 32
all 2040
imp 2041 32
imp 2042 32
imp 2036 2043
imp 2044 32
imp 2045 32
imp 2029 2046
imp 2047 32
imp 2048 32
imp 164 2049
imp 2050 32
imp 2051 32
all 2052
imp 2053 32
imp 2054 32
all 2055
imp 2056 32
imp 2057 319
imp 2058 32
imp 2059 32
imp 2022 2060
imp 2061 32
imp 2062 32
all 2063
imp 2064 32
imp 2065 32
all 2066
imp 2067 32
imp 2068 32
all 2069
imp 2070 32
imp 2071 32
all 2072
imp 2073 32
imp 2021 2074
imp 2075 32
imp 2017 2076
imp 2077 32
imp 2078 342
imp 2079 32
imp 2080 32
imp 2011 2081
imp 2082 32
imp 2083 32
all 2084
imp 2085 32
imp 2086 32
all 2087
imp 2088 32
imp 2089 372
imp 2090 32
imp 2091 32
imp 115 2092
imp 2093 32
imp 2094 32
all 2095
imp 2096 32
imp 2097 32
all 2098
imp 2099 32
imp 843 2100
all 2101
imp 2102 32
imp 965 2103
imp 2104 32
imp 2105 32
imp 72 2106
imp 2107 32
imp 2108 32
all 2109
imp 2110 32
imp 2111 32
all 2112
imp 2113 32
* 151 911
s 2115
= 100 2116
imp 2117 32
all 2118
imp 2119 32
* 1 2116
+ 2121 17
= 444 2122
imp 2123 32
all 2124
imp 2125 32
imp 2126 32
imp 2120 2127
imp 2128 32
= 135 56
imp 2130 32
all 2131
imp 2132 32
imp 2133 140
= 57 133
imp 2135 32
all 2136
imp 2137 32
= 1696 149
imp 237 1754
imp 2140 32
imp 2141 32
imp 2139 2142
imp 2143 32
imp 2144 32
all 2145
imp 2146 32
imp 2147 32
all 2148
imp 2149 32
imp 2150 32
all 2151
imp 2152 32
imp 2153 32
all 2154
imp 2155 32
imp 2138 2156
imp 2157 32
imp 2134 2158
imp 2159 32
imp 2160 342
imp 2161 32
imp 2162 32
imp 2129 2163
imp 2164 32
imp 2165 32
all 2166
imp 2167 32
imp 2168 32
all 2169
imp 2170 32
imp 2171 672
imp 2172 32
imp 2173 32
imp 2114 2174
imp 2175 32
imp 2176 32
all 2177
imp 2178 32
imp 2179 32
all 2180
imp 2181 32
imp 1996 2182
imp 98 1655
all 2184
imp 2185 32
imp 92 2186
imp 2187 32
imp 2188 32
imp 72 2189
imp 2190 32
imp 2191 32
all 2192
imp 2193 32
imp 2194 32
all 2195
imp 2196 32
+ 210 1
= 2198 93
imp 2199 32
all 2200
imp 2201 32
imp 2202 140
= 142 209
imp 2204 32
all 2205
imp 2206 32
= 148 911
= 100 1475
imp 2209 32
all 2210
imp 2211 32
imp 2212 204
all 2213
all 2214
s 1577
* 2216 5
s 2217
= 208 2218
imp 2219 32
all 2220
imp 2221 32
* 1 2218
+ 2223 93
= 17 2224
imp 2225 32
all 2226
imp 2227 32
imp 2228 32
imp 2222 2229
imp 2230 32
imp 2231 32
imp 2215 2232
imp 2233 32
imp 2234 32
imp 164 2235
imp 2236 32
imp 2237 32
all 2238
imp 2239 32
imp 2240 32
all 2241
imp 2242 32
imp 2243 319
imp 2244 32
imp 2245 32
imp 2208 2246
imp 2247 32
imp 2248 32
all 2249
imp 2250 32
imp 2251 32
all 2252
imp 2253 32
imp 2254 32
all 2255
imp 2256 32
imp 2257 32
all 2258
imp 2259 32
imp 2207 2260
imp 2261 32
imp 2203 2262
imp 2263 32
imp 2264 342
imp 2265 32
imp 2266 32
imp 1422 2267
imp 2268 32
imp 2269 32
all 2270
imp 2271 32
imp 2272 32
all 2273
imp 2274 32
imp 2275 372
imp 2276 32
imp 2277 32
imp 115 2278
imp 2279 32
imp 2280 32
all 2281
imp 2282 32
imp 2283 32
all 2284
imp 2285 32
imp 414 2286
all 2287
imp 2288 32
imp 409 2289
imp 2290 32
imp 2291 32
imp 72 2292
imp 2293 32
imp 2294 32
all 2295
imp 2296 32
imp 2297 32
all 2298
imp 2299 32
* 282 444
s 2301
= 100 2302
imp 2303 32
all 2304
imp 2305 32
* 1 2302
+ 2307 17
= 850 2308
imp 2309 32
all 2310
imp 2311 32
imp 2312 32
imp 2306 2313
imp 2314 32
+ 246 1
= 2316 281
imp 2317 32
all 2318
imp 2319 32
imp 2320 140
= 560 116
imp 2322 32
all 2323
imp 2324 32
= 565 421
= 100 911
imp 2327 32
all 2328
imp 2329 32
imp 2330 204
all 2331
all 2332
s 710
* 2334 5
s 2335
= 208 2336
imp 2337 32
all 2338
imp 2339 32
* 1 2336
+ 2341 93
= 17 2342
imp 2343 32
all 2344
imp 2345 32
imp 2346 32
imp 2340 2347
imp 2348 32
imp 2349 32
imp 2333 2350
imp 2351 32
imp 2352 32
imp 164 2353
imp 2354 32
imp 2355 32
all 2356
imp 2357 32
imp 2358 32
all 2359
imp 2360 32
imp 2361 638
imp 2362 32
imp 2363 32
imp 2326 2364
imp 2365 32
imp 2366 32
all 2367
imp 2368 32
imp 2369 32
all 2370
imp 2371 32
imp 2372 32
all 2373
imp 2374 32
imp 2375 32
all 2376
imp 2377 32
imp 2325 2378
imp 2379 32
imp 2321 2380
imp 2381 32
imp 2382 342
imp 2383 32
imp 2384 32
imp 2315 2385
imp 2386 32
imp 2387 32
all 2388
imp 2389 32
imp 2390 32
all 2391
imp 2392 32
imp 2393 672
imp 2394 32
imp 2395 32
imp 2300 2396
imp 2397 32
imp 2398 32
all 2399
imp 2400 32
imp 2401 32
all 2402
imp 2403 32
imp 2197 2404
all 2405
imp 2011 345
imp 2407 32
imp 2408 32
all 2409
imp 2410 32
imp 2411 32
all 2412
imp 2413 32
imp 2414 372
imp 2415 32
imp 2416 32
imp 115 2417
imp 2418 32
imp 2419 32
all 2420
imp 2421 32
imp 2422 32
all 2423
imp 2424 32
imp 98 2425
all 2426
imp 2427 32
imp 92 2428
imp 2429 32
imp 2430 32
imp 72 2431
imp 2432 32
imp 2433 32
all 2434
imp 2435 32
imp 2436 32
all 2437
imp 2438 32
* 94 1413
s 2440
= 100 2441
imp 2442 32
all 2443
imp 2444 32
v n27
* 1 2441
+ 2447 17
= 2446 2448
imp 2449 32
all 2450
imp 2451 32
imp 2452 32
imp 2445 2453
imp 2454 32
imp 2455 503
imp 2456 32
imp 2457 32
all 2458
imp 2459 32
imp 2460 32
all 2461
imp 2462 32
imp 2463 372
imp 2464 32
imp 2465 32
imp 115 2466
imp 2467 32
imp 2468 32
all 2469
imp 2470 32
imp 2471 32
all 2472
imp 2473 32
imp 414 2474
all 2475
imp 2476 32
imp 409 2477
imp 2478 32
imp 2479 32
imp 72 2480
imp 2481 32
imp 2482 32
all 2483
imp 2484 32
imp 2485 32
all 2486
imp 2487 32
* 282 850
s 2489
= 100 2490
imp 2491 32
all 2492
imp 2493 32
* 1 2490
+ 2495 17
= 1577 2496
imp 2497 32
all 2498
imp 2499 32
imp 2500 32
imp 2494 2501
imp 2502 32
imp 2503 662
imp 2504 32
imp 2505 32
all 2506
imp 2507 32
imp 2508 32
all 2509
imp 2510 32
imp 2511 672
imp 2512 32
imp 2513 32
imp 2488 2514
imp 2515 32
imp 2516 32
all 2517
imp 2518 32
imp 2519 32
all 2520
imp 2521 32
imp 2439 2522
all 2523
all 2524
= 1413 125
imp 2526 32
all 2527
imp 2528 32
imp 2529 32
imp 122 2530
imp 2531 32
imp 2532 345
imp 2533 32
imp 2534 32
all 2535
imp 2536 32
imp 2537 32
all 2538
imp 2539 32
imp 2540 372
imp 2541 32
imp 2542 32
imp 115 2543
imp 2544 32
imp 2545 32
all 2546
imp 2547 32
imp 2548 32
all 2549
imp 2550 32
imp 98 2551
all 2552
imp 2553 32
imp 92 2554
imp 2555 32
imp 2556 32
imp 72 2557
imp 2558 32
imp 2559 32
all 2560
imp 2561 32
imp 2562 32
all 2563
imp 2564 32
v n28
= 2566 423
imp 2567 32
all 2568
imp 2569 32
imp 2570 32
imp 420 2571
imp 2572 32
imp 2573 503
imp 2574 32
imp 2575 32
all 2576
imp 2577 32
imp 2578 32
all 2579
imp 2580 32
imp 2581 372
imp 2582 32
imp 2583 32
imp 115 2584
imp 2585 32
imp 2586 32
all 2587
imp 2588 32
imp 2589 32
all 2590
imp 2591 32
imp 414 2592
all 2593
imp 2594 32
imp 409 2595
imp 2596 32
imp 2597 32
imp 72 2598
imp 2599 32
imp 2600 32
all 2601
imp 2602 32
imp 2603 32
all 2604
imp 2605 32
= 1468 545
imp 2607 32
all 2608
imp 2609 32
imp 2610 32
imp 542 2611
imp 2612 32
imp 2613 662
imp 2614 32
imp 2615 32
all 2616
imp 2617 32
imp 2618 32
all 2619
imp 2620 32
imp 2621 672
imp 2622 32
imp 2623 32
imp 2606 2624
imp 2625 32
imp 2626 32
all 2627
imp 2628 32
imp 2629 32
all 2630
imp 2631 32
imp 2565 2632
all 2633
all 2634
all 2635
hyp
mp 689 2637 2637
spec 688 421 2638
spec 2636 149 2639
spec 2525 75 2640
spec 2406 56 2641
spec 2183 37 2642
mp 1866 2643 2637
+ 75 5
+ 37 17
+ 2646 1535
= 2645 2647
+ 93 17
+ 75 37
* 281 410
+ 2650 2651
= 2649 2652
imp 1484 2267
imp 2654 32
imp 2655 32
all 2656
imp 2657 32
imp 2658 32
all 2659
imp 2660 32
imp 2661 372
imp 2662 32
imp 2663 32
imp 115 2664
imp 2665 32
imp 2666 32
all 2667
imp 2668 32
imp 2669 32
all 2670
imp 2671 32
imp 843 2672
all 2673
imp 2674 32
imp 965 2675
imp 2676 32
imp 2677 32
imp 72 2678
imp 2679 32
imp 2680 32
all 2681
imp 2682 32
imp 2683 32
all 2684
imp 2685 32
= 2316 56
imp 2687 32
all 2688
imp 2689 32
imp 2690 140
= 57 116
imp 2692 32
all 2693
imp 2694 32
= 1696 421
imp 2361 1754
imp 2697 32
imp 2698 32
imp 2696 2699
imp 2700 32
imp 2701 32
all 2702
imp 2703 32
imp 2704 32
all 2705
imp 2706 32
imp 2707 32
all 2708
imp 2709 32
imp 2710 32
all 2711
imp 2712 32
imp 2695 2713
imp 2714 32
imp 2691 2715
imp 2716 32
imp 2717 342
imp 2718 32
imp 2719 32
imp 1684 2720
imp 2721 32
imp 2722 32
all 2723
imp 2724 32
imp 2725 32
all 2726
imp 2727 32
= 281 8
imp 2729 32
imp 2728 2730
imp 2731 32
imp 2732 32
imp 2686 2733
imp 2734 32
imp 2735 32
all 2736
imp 2737 32
imp 2738 32
all 2739
= 554 1801
imp 2741 32
all 2742
imp 2743 32
+ 1806 410
= 17 2745
imp 2746 32
all 2747
imp 2748 32
imp 2749 32
imp 2744 2750
imp 2751 32
imp 1833 1636
imp 2753 32
imp 2754 32
all 2755
imp 2756 32
imp 2757 32
all 2758
imp 2759 32
imp 2760 372
imp 2761 32
imp 2762 32
imp 115 2763
imp 2764 32
imp 2765 32
all 2766
imp 2767 32
imp 2768 32
all 2769
imp 2770 32
imp 1818 2771
all 2772
imp 2773 32
imp 2752 2774
imp 2775 32
imp 2776 32
imp 72 2777
imp 2778 32
imp 2779 32
all 2780
imp 2781 32
imp 2782 32
all 2783
imp 2784 32
imp 1893 2081
imp 2786 32
imp 2787 32
all 2788
imp 2789 32
imp 2790 32
all 2791
imp 2792 32
imp 2793 372
imp 2794 32
imp 2795 32
imp 115 2796
imp 2797 32
imp 2798 32
all 2799
imp 2800 32
imp 2801 32
all 2802
imp 2803 32
imp 1818 2804
all 2805
imp 2806 32
imp 1878 2807
imp 2808 32
imp 2809 32
imp 72 2810
imp 2811 32
imp 2812 32
all 2813
imp 2814 32
imp 2815 32
all 2816
imp 2817 32
+ 2334 1
= 2819 93
imp 2820 32
all 2821
imp 2822 32
imp 2823 140
= 142 710
imp 2825 32
all 2826
imp 2827 32
= 148 444
= 100 1406
imp 2830 32
all 2831
imp 2832 32
imp 2833 204
all 2834
all 2835
s 1468
* 2837 5
s 2838
= 208 2839
imp 2840 32
all 2841
imp 2842 32
* 1 2839
+ 2844 93
= 17 2845
imp 2846 32
all 2847
imp 2848 32
imp 2849 32
imp 2843 2850
imp 2851 32
imp 2852 32
imp 2836 2853
imp 2854 32
imp 2855 32
imp 164 2856
imp 2857 32
imp 2858 32
all 2859
imp 2860 32
imp 2861 32
all 2862
imp 2863 32
imp 2864 319
imp 2865 32
imp 2866 32
imp 2829 2867
imp 2868 32
imp 2869 32
all 2870
imp 2871 32
imp 2872 32
all 2873
imp 2874 32
imp 2875 32
all 2876
imp 2877 32
imp 2878 32
all 2879
imp 2880 32
imp 2828 2881
imp 2882 32
imp 2824 2883
imp 2884 32
imp 2885 342
imp 2886 32
imp 2887 32
imp 2011 2888
imp 2889 32
imp 2890 32
all 2891
imp 2892 32
imp 2893 32
all 2894
imp 2895 32
imp 2896 372
imp 2897 32
imp 2898 32
imp 115 2899
imp 2900 32
imp 2901 32
all 2902
imp 2903 32
imp 2904 32
all 2905
imp 2906 32
imp 843 2907
all 2908
imp 2909 32
imp 965 2910
imp 2911 32
imp 2912 32
imp 72 2913
imp 2914 32
imp 2915 32
all 2916
imp 2917 32
imp 2918 32
all 2919
imp 2920 32
= 432 56
imp 2922 32
all 2923
imp 2924 32
imp 2925 140
= 57 123
imp 2927 32
all 2928
imp 2929 32
= 1696 442
imp 479 1754
imp 2932 32
imp 2933 32
imp 2931 2934
imp 2935 32
imp 2936 32
all 2937
imp 2938 32
imp 2939 32
all 2940
imp 2941 32
imp 2942 32
all 2943
imp 2944 32
imp 2945 32
all 2946
imp 2947 32
imp 2930 2948
imp 2949 32
imp 2926 2950
imp 2951 32
imp 2952 342
imp 2953 32
imp 2954 32
imp 2129 2955
imp 2956 32
imp 2957 32
all 2958
imp 2959 32
imp 2960 32
all 2961
imp 2962 32
imp 2963 672
imp 2964 32
imp 2965 32
imp 2921 2966
imp 2967 32
imp 2968 32
all 2969
imp 2970 32
imp 2971 32
all 2972
imp 2973 32
imp 2818 2974
imp 98 2672
all 2976
imp 2977 32
imp 92 2978
imp 2979 32
imp 2980 32
imp 72 2981
imp 2982 32
imp 2983 32
all 2984
imp 2985 32
imp 2986 32
all 2987
imp 2988 32
+ 452 1
= 2990 93
imp 2991 32
all 2992
imp 2993 32
imp 2994 140
= 142 165
imp 2996 32
all 2997
imp 2998 32
= 148 850
= 100 1413
imp 3001 32
all 3002
imp 3003 32
imp 3004 204
all 3005
all 3006
s 1475
* 3008 5
s 3009
= 208 3010
imp 3011 32
all 3012
imp 3013 32
* 1 3010
+ 3015 93
= 17 3016
imp 3017 32
all 3018
imp 3019 32
imp 3020 32
imp 3014 3021
imp 3022 32
imp 3023 32
imp 3007 3024
imp 3025 32
imp 3026 32
imp 164 3027
imp 3028 32
imp 3029 32
all 3030
imp 3031 32
imp 3032 32
all 3033
imp 3034 32
imp 3035 319
imp 3036 32
imp 3037 32
imp 3000 3038
imp 3039 32
imp 3040 32
all 3041
imp 3042 32
imp 3043 32
all 3044
imp 3045 32
imp 3046 32
all 3047
imp 3048 32
imp 3049 32
all 3050
imp 3051 32
imp 2999 3052
imp 3053 32
imp 2995 3054
imp 3055 32
imp 3056 342
imp 3057 32
imp 3058 32
imp 1422 3059
imp 3060 32
imp 3061 32
all 3062
imp 3063 32
imp 3064 32
all 3065
imp 3066 32
imp 3067 372
imp 3068 32
imp 3069 32
imp 115 3070
imp 3071 32
imp 3072 32
all 3073
imp 3074 32
imp 3075 32
all 3076
imp 3077 32
imp 414 3078
all 3079
imp 3080 32
imp 409 3081
imp 3082 32
imp 3083 32
imp 72 3084
imp 3085 32
imp 3086 32
all 3087
imp 3088 32
imp 3089 32
all 3090
imp 3091 32
= 1894 281
imp 3093 32
all 3094
imp 3095 32
imp 3096 140
= 560 149
imp 3098 32
all 3099
imp 3100 32
= 565 209
imp 1939 638
imp 3103 32
imp 3104 32
imp 3102 3105
imp 3106 32
imp 3107 32
all 3108
imp 3109 32
imp 3110 32
all 3111
imp 3112 32
imp 3113 32
all 3114
imp 3115 32
imp 3116 32
all 3117
imp 3118 32
imp 3101 3119
imp 3120 32
imp 3097 3121
imp 3122 32
imp 3123 342
imp 3124 32
imp 3125 32
imp 2315 3126
imp 3127 32
imp 3128 32
all 3129
imp 3130 32
imp 3131 32
all 3132
imp 3133 32
imp 3134 672
imp 3135 32
imp 3136 32
imp 3092 3137
imp 3138 32
imp 3139 32
all 3140
imp 3141 32
imp 3142 32
all 3143
imp 3144 32
imp 2989 3145
all 3146
spec 2525 281 2640
spec 3147 56 3148
spec 2975 75 3149
mp 2785 3150 2637
+ 281 37
+ 93 75
* 410 147
+ 3153 3154
= 3152 3155
+ 410 75
+ 281 93
* 147 543
+ 3158 3159
= 3157 3160
imp 1484 3059
imp 3162 32
imp 3163 32
all 3164
imp 3165 32
imp 3166 32
all 3167
imp 3168 32
imp 3169 372
imp 3170 32
imp 3171 32
imp 115 3172
imp 3173 32
imp 3174 32
all 3175
imp 3176 32
imp 3177 32
all 3178
imp 3179 32
imp 843 3180
all 3181
imp 3182 32
imp 965 3183
imp 3184 32
imp 3185 32
imp 72 3186
imp 3187 32
imp 3188 32
all 3189
imp 3190 32
imp 3191 32
all 3192
imp 3193 32
= 1894 56
imp 3195 32
all 3196
imp 3197 32
imp 3198 140
= 57 149
imp 3200 32
all 3201
imp 3202 32
= 1696 209
imp 1939 1754
imp 3205 32
imp 3206 32
imp 3204 3207
imp 3208 32
imp 3209 32
all 3210
imp 3211 32
imp 3212 32
all 3213
imp 3214 32
imp 3215 32
all 3216
imp 3217 32
imp 3218 32
all 3219
imp 3220 32
imp 3203 3221
imp 3222 32
imp 3199 3223
imp 3224 32
imp 3225 342
imp 3226 32
imp 3227 32
imp 1684 3228
imp 3229 32
imp 3230 32
all 3231
imp 3232 32
imp 3233 32
all 3234
imp 3235 32
= 410 8
imp 3237 32
imp 3236 3238
imp 3239 32
imp 3240 32
imp 3194 3241
imp 3242 32
imp 3243 32
all 3244
imp 3245 32
imp 3246 32
all 3247
= 1191 1801
imp 3249 32
all 3250
imp 3251 32
+ 1806 147
= 17 3253
imp 3254 32
all 3255
imp 3256 32
imp 3257 32
imp 3252 3258
imp 3259 32
imp 1833 2267
imp 3261 32
imp 3262 32
all 3263
imp 3264 32
imp 3265 32
all 3266
imp 3267 32
imp 3268 372
imp 3269 32
imp 3270 32
imp 115 3271
imp 3272 32
imp 3273 32
all 3274
imp 3275 32
imp 3276 32
all 3277
imp 3278 32
imp 1818 3279
all 3280
imp 3281 32
imp 3260 3282
imp 3283 32
imp 3284 32
imp 72 3285
imp 3286 32
imp 3287 32
all 3288
imp 3289 32
imp 3290 32
all 3291
imp 3292 32
imp 1893 2888
imp 3294 32
imp 3295 32
all 3296
imp 3297 32
imp 3298 32
all 3299
imp 3300 32
imp 3301 372
imp 3302 32
imp 3303 32
imp 115 3304
imp 3305 32
imp 3306 32
all 3307
imp 3308 32
imp 3309 32
all 3310
imp 3311 32
imp 1818 3312
all 3313
imp 3314 32
imp 1878 3315
imp 3316 32
imp 3317 32
imp 72 3318
imp 3319 32
imp 3320 32
all 3321
imp 3322 32
imp 3323 32
all 3324
imp 3325 32
+ 1912 1
= 3327 93
imp 3328 32
all 3329
imp 3330 32
imp 3331 140
= 142 911
imp 3333 32
all 3334
imp 3335 32
= 148 1577
= 100 2446
imp 3338 32
all 3339
imp 3340 32
imp 3341 204
all 3342
all 3343
s 1406
* 3345 5
s 3346
= 208 3347
imp 3348 32
all 3349
imp 3350 32
* 1 3347
+ 3352 93
= 17 3353
imp 3354 32
all 3355
imp 3356 32
imp 3357 32
imp 3351 3358
imp 3359 32
imp 3360 32
imp 3344 3361
imp 3362 32
imp 3363 32
imp 164 3364
imp 3365 32
imp 3366 32
all 3367
imp 3368 32
imp 3369 32
all 3370
imp 3371 32
imp 3372 319
imp 3373 32
imp 3374 32
imp 3337 3375
imp 3376 32
imp 3377 32
all 3378
imp 3379 32
imp 3380 32
all 3381
imp 3382 32
imp 3383 32
all 3384
imp 3385 32
imp 3386 32
all 3387
imp 3388 32
imp 3336 3389
imp 3390 32
imp 3332 3391
imp 3392 32
imp 3393 342
imp 3394 32
imp 3395 32
imp 2011 3396
imp 3397 32
imp 3398 32
all 3399
imp 3400 32
imp 3401 32
all 3402
imp 3403 32
imp 3404 372
imp 3405 32
imp 3406 32
imp 115 3407
imp 3408 32
imp 3409 32
all 3410
imp 3411 32
imp 3412 32
all 3413
imp 3414 32
imp 843 3415
all 3416
imp 3417 32
imp 965 3418
imp 3419 32
imp 3420 32
imp 72 3421
imp 3422 32
imp 3423 32
all 3424
imp 3425 32
imp 3426 32
all 3427
imp 3428 32
= 1566 56
imp 3430 32
all 3431
imp 3432 32
imp 3433 140
= 57 421
imp 3435 32
all 3436
imp 3437 32
= 1696 710
imp 1612 1754
imp 3440 32
imp 3441 32
imp 3439 3442
imp 3443 32
imp 3444 32
all 3445
imp 3446 32
imp 3447 32
all 3448
imp 3449 32
imp 3450 32
all 3451
imp 3452 32
imp 3453 32
all 3454
imp 3455 32
imp 3438 3456
imp 3457 32
imp 3434 3458
imp 3459 32
imp 3460 342
imp 3461 32
imp 3462 32
imp 2129 3463
imp 3464 32
imp 3465 32
all 3466
imp 3467 32
imp 3468 32
all 3469
imp 3470 32
imp 3471 672
imp 3472 32
imp 3473 32
imp 3429 3474
imp 3475 32
imp 3476 32
all 3477
imp 3478 32
imp 3479 32
all 3480
imp 3481 32
imp 3326 3482
imp 98 3180
all 3484
imp 3485 32
imp 92 3486
imp 3487 32
imp 3488 32
imp 72 3489
imp 3490 32
imp 3491 32
all 3492
imp 3493 32
imp 3494 32
all 3495
imp 3496 32
+ 1585 1
= 3498 93
imp 3499 32
all 3500
imp 3501 32
imp 3502 140
= 142 444
imp 3504 32
all 3505
imp 3506 32
= 148 1468
= 100 2566
imp 3509 32
all 3510
imp 3511 32
imp 3512 204
all 3513
all 3514
s 1413
* 3516 5
s 3517
= 208 3518
imp 3519 32
all 3520
imp 3521 32
* 1 3518
+ 3523 93
= 17 3524
imp 3525 32
all 3526
imp 3527 32
imp 3528 32
imp 3522 3529
imp 3530 32
imp 3531 32
imp 3515 3532
imp 3533 32
imp 3534 32
imp 164 3535
imp 3536 32
imp 3537 32
all 3538
imp 3539 32
imp 3540 32
all 3541
imp 3542 32
imp 3543 319
imp 3544 32
imp 3545 32
imp 3508 3546
imp 3547 32
imp 3548 32
all 3549
imp 3550 32
imp 3551 32
all 3552
imp 3553 32
imp 3554 32
all 3555
imp 3556 32
imp 3557 32
all 3558
imp 3559 32
imp 3507 3560
imp 3561 32
imp 3503 3562
imp 3563 32
imp 3564 342
imp 3565 32
imp 3566 32
imp 1422 3567
imp 3568 32
imp 3569 32
all 3570
imp 3571 32
imp 3572 32
all 3573
imp 3574 32
imp 3575 372
imp 3576 32
imp 3577 32
imp 115 3578
imp 3579 32
imp 3580 32
all 3581
imp 3582 32
imp 3583 32
all 3584
imp 3585 32
imp 414 3586
all 3587
imp 3588 32
imp 409 3589
imp 3590 32
imp 3591 32
imp 72 3592
imp 3593 32
imp 3594 32
all 3595
imp 3596 32
imp 3597 32
all 3598
imp 3599 32
= 2012 281
imp 3601 32
all 3602
imp 3603 32
imp 3604 140
= 560 442
imp 3606 32
all 3607
imp 3608 32
= 565 165
imp 2057 638
imp 3611 32
imp 3612 32
imp 3610 3613
imp 3614 32
imp 3615 32
all 3616
imp 3617 32
imp 3618 32
all 3619
imp 3620 32
imp 3621 32
all 3622
imp 3623 32
imp 3624 32
all 3625
imp 3626 32
imp 3609 3627
imp 3628 32
imp 3605 3629
imp 3630 32
imp 3631 342
imp 3632 32
imp 3633 32
imp 2315 3634
imp 3635 32
imp 3636 32
all 3637
imp 3638 32
imp 3639 32
all 3640
imp 3641 32
imp 3642 672
imp 3643 32
imp 3644 32
imp 3600 3645
imp 3646 32
imp 3647 32
all 3648
imp 3649 32
imp 3650 32
all 3651
imp 3652 32
imp 3497 3653
all 3654
spec 2525 147 2640
spec 3655 56 3656
spec 3483 93 3657
mp 3293 3658 2637
+ 147 93
+ 410 281
* 543 133
+ 3661 3662
= 3660 3663
+ 543 281
+ 147 410
* 133 116
+ 3666 3667
= 3665 3668
imp 1484 3567
imp 3670 32
imp 3671 32
all 3672
imp 3673 32
imp 3674 32
all 3675
imp 3676 32
imp 3677 372
imp 3678 32
imp 3679 32
imp 115 3680
imp 3681 32
imp 3682 32
all 3683
imp 3684 32
imp 3685 32
all 3686
imp 3687 32
imp 843 3688
all 3689
imp 3690 32
imp 965 3691
imp 3692 32
imp 3693 32
imp 72 3694
imp 3695 32
imp 3696 32
all 3697
imp 3698 32
imp 3699 32
all 3700
imp 3701 32
= 2012 56
imp 3703 32
all 3704
imp 3705 32
imp 3706 140
= 57 442
imp 3708 32
all 3709
imp 3710 32
= 1696 165
imp 2057 1754
imp 3713 32
imp 3714 32
imp 3712 3715
imp 3716 32
imp 3717 32
all 3718
imp 3719 32
imp 3720 32
all 3721
imp 3722 32
imp 3723 32
all 3724
imp 3725 32
imp 3726 32
all 3727
imp 3728 32
imp 3711 3729
imp 3730 32
imp 3707 3731
imp 3732 32
imp 3733 342
imp 3734 32
imp 3735 32
imp 1684 3736
imp 3737 32
imp 3738 32
all 3739
imp 3740 32
imp 3741 32
all 3742
imp 3743 32
= 147 8
imp 3745 32
imp 3744 3746
imp 3747 32
imp 3748 32
imp 3702 3749
imp 3750 32
imp 3751 32
all 3752
imp 3753 32
imp 3754 32
all 3755
= 1686 1801
imp 3757 32
all 3758
imp 3759 32
+ 1806 543
= 17 3761
imp 3762 32
all 3763
imp 3764 32
imp 3765 32
imp 3760 3766
imp 3767 32
imp 1833 3059
imp 3769 32
imp 3770 32
all 3771
imp 3772 32
imp 3773 32
all 3774
imp 3775 32
imp 3776 372
imp 3777 32
imp 3778 32
imp 115 3779
imp 3780 32
imp 3781 32
all 3782
imp 3783 32
imp 3784 32
all 3785
imp 3786 32
imp 1818 3787
all 3788
imp 3789 32
imp 3768 3790
imp 3791 32
imp 3792 32
imp 72 3793
imp 3794 32
imp 3795 32
all 3796
imp 3797 32
imp 3798 32
all 3799
imp 3800 32
imp 1893 3396
imp 3802 32
imp 3803 32
all 3804
imp 3805 32
imp 3806 32
all 3807
imp 3808 32
imp 3809 372
imp 3810 32
imp 3811 32
imp 115 3812
imp 3813 32
imp 3814 32
all 3815
imp 3816 32
imp 3817 32
all 3818
imp 3819 32
imp 1818 3820
all 3821
imp 3822 32
imp 1878 3823
imp 3824 32
imp 3825 32
imp 72 3826
imp 3827 32
imp 3828 32
all 3829
imp 3830 32
imp 3831 32
all 3832
imp 3833 32
+ 2030 1
= 3835 93
imp 3836 32
all 3837
imp 3838 32
imp 3839 140
= 142 850
imp 3841 32
all 3842
imp 3843 32
= 148 1475
v n29
= 100 3846
imp 3847 32
all 3848
imp 3849 32
imp 3850 204
all 3851
all 3852
s 2446
* 3854 5
s 3855
= 208 3856
imp 3857 32
all 3858
imp 3859 32
* 1 3856
+ 3861 93
= 17 3862
imp 3863 32
all 3864
imp 3865 32
imp 3866 32
imp 3860 3867
imp 3868 32
imp 3869 32
imp 3853 3870
imp 3871 32
imp 3872 32
imp 164 3873
imp 3874 32
imp 3875 32
all 3876
imp 3877 32
imp 3878 32
all 3879
imp 3880 32
imp 3881 319
imp 3882 32
imp 3883 32
imp 3845 3884
imp 3885 32
imp 3886 32
all 3887
imp 3888 32
imp 3889 32
all 3890
imp 3891 32
imp 3892 32
all 3893
imp 3894 32
imp 3895 32
all 3896
imp 3897 32
imp 3844 3898
imp 3899 32
imp 3840 3900
imp 3901 32
imp 3902 342
imp 3903 32
imp 3904 32
imp 2011 3905
imp 3906 32
imp 3907 32
all 3908
imp 3909 32
imp 3910 32
all 3911
imp 3912 32
imp 3913 372
imp 3914 32
imp 3915 32
imp 115 3916
imp 3917 32
imp 3918 32
all 3919
imp 3920 32
imp 3921 32
all 3922
imp 3923 32
imp 843 3924
all 3925
imp 3926 32
imp 965 3927
imp 3928 32
imp 3929 32
imp 72 3930
imp 3931 32
imp 3932 32
all 3933
imp 3934 32
imp 3935 32
all 3936
imp 3937 32
= 2198 56
imp 3939 32
all 3940
imp 3941 32
imp 3942 140
= 57 209
imp 3944 32
all 3945
imp 3946 32
= 1696 911
imp 2243 1754
imp 3949 32
imp 3950 32
imp 3948 3951
imp 3952 32
imp 3953 32
all 3954
imp 3955 32
imp 3956 32
all 3957
imp 3958 32
imp 3959 32
all 3960
imp 3961 32
imp 3962 32
all 3963
imp 3964 32
imp 3947 3965
imp 3966 32
imp 3943 3967
imp 3968 32
imp 3969 342
imp 3970 32
imp 3971 32
imp 2129 3972
imp 3973 32
imp 3974 32
all 3975
imp 3976 32
imp 3977 32
all 3978
imp 3979 32
imp 3980 672
imp 3981 32
imp 3982 32
imp 3938 3983
imp 3984 32
imp 3985 32
all 3986
imp 3987 32
imp 3988 32
all 3989
imp 3990 32
imp 3834 3991
imp 98 3688
all 3993
imp 3994 32
imp 92 3995
imp 3996 32
imp 3997 32
imp 72 3998
imp 3999 32
imp 4000 32
all 4001
imp 4002 32
imp 4003 32
all 4004
imp 4005 32
+ 2216 1
= 4007 93
imp 4008 32
all 4009
imp 4010 32
imp 4011 140
= 142 1577
imp 4013 32
all 4014
imp 4015 32
= 148 1406
v n30
= 100 4018
imp 4019 32
all 4020
imp 4021 32
imp 4022 204
all 4023
all 4024
s 2566
* 4026 5
s 4027
= 208 4028
imp 4029 32
all 4030
imp 4031 32
* 1 4028
+ 4033 93
= 17 4034
imp 4035 32
all 4036
imp 4037 32
imp 4038 32
imp 4032 4039
imp 4040 32
imp 4041 32
imp 4025 4042
imp 4043 32
imp 4044 32
imp 164 4045
imp 4046 32
imp 4047 32
all 4048
imp 4049 32
imp 4050 32
all 4051
imp 4052 32
imp 4053 319
imp 4054 32
imp 4055 32
imp 4017 4056
imp 4057 32
imp 4058 32
all 4059
imp 4060 32
imp 4061 32
all 4062
imp 4063 32
imp 4064 32
all 4065
imp 4066 32
imp 4067 32
all 4068
imp 4069 32
imp 4016 4070
imp 4071 32
imp 4012 4072
imp 4073 32
imp 4074 342
imp 4075 32
imp 4076 32
imp 1422 4077
imp 4078 32
imp 4079 32
all 4080
imp 4081 32
imp 4082 32
all 4083
imp 4084 32
imp 4085 372
imp 4086 32
imp 4087 32
imp 115 4088
imp 4089 32
imp 4090 32
all 4091
imp 4092 32
imp 4093 32
all 4094
imp 4095 32
imp 414 4096
all 4097
imp 4098 32
imp 409 4099
imp 4100 32
imp 4101 32
imp 72 4102
imp 4103 32
imp 4104 32
all 4105
imp 4106 32
imp 4107 32
all 4108
imp 4109 32
= 2819 281
imp 4111 32
all 4112
imp 4113 32
imp 4114 140
= 560 710
imp 4116 32
all 4117
imp 4118 32
= 565 444
imp 2864 638
imp 4121 32
imp 4122 32
imp 4120 4123
imp 4124 32
imp 4125 32
all 4126
imp 4127 32
imp 4128 32
all 4129
imp 4130 32
imp 4131 32
all 4132
imp 4133 32
imp 4134 32
all 4135
imp 4136 32
imp 4119 4137
imp 4138 32
imp 4115 4139
imp 4140 32
imp 4141 342
imp 4142 32
imp 4143 32
imp 2315 4144
imp 4145 32
imp 4146 32
all 4147
imp 4148 32
imp 4149 32
all 4150
imp 4151 32
imp 4152 672
imp 4153 32
imp 4154 32
imp 4110 4155
imp 4156 32
imp 4157 32
all 4158
imp 4159 32
imp 4160 32
all 4161
imp 4162 32
imp 4006 4163
all 4164
spec 2525 133 2640
spec 4165 56 4166
spec 3992 281 4167
mp 3801 4168 2637
+ 133 410
+ 543 147
* 116 123
+ 4171 4172
= 4170 4173
+ 116 147
+ 133 543
* 123 149
+ 4176 4177
= 4175 4178
+ 410 5
+ 93 37
+ 4181 0
= 4180 4182
+ 75 17
+ 4184 4177
= 560 4185
+ 1 543
+ 116 133
* 149 421
+ 4188 4189
= 4187 4190
= 1 123
refl 116
law 4193
subst 4192 116 3661 2637 4194
+ 3666 543
+ 1 133
+ 4197 4189
= 4196 4198
= 1 116
refl 133
law 4201
subst 4200 133 3153 2637 4202
+ 3158 1
+ 4204 4189
= 4196 4205
= 1 133
refl 543
law 4208
subst 4207 543 2646 2637 4209
+ 3666 1
+ 3158 2650
+ 4212 4189
= 4211 4213
= 1 543
refl 147
law 4216
subst 4215 147 8 2637 4217
+ 3666 18
= 4219 1
+ 4180 560
+ 3153 2646
+ 4222 4177
+ 147 17
+ 4224 4180
= 4225 1
+ 4182 4185
+ 281 75
+ 4228 0
+ 4181 4189
+ 4229 4230
= 4231 1
+ 93 4177
+ 75 4233
+ 37 4234
+ 17 4235
= 1 4213
= 4213 1
+ 75 93
+ 37 4239
+ 17 4240
+ 4241 4177
+ 93 281
+ 75 4243
+ 37 4244
+ 4245 4189
= 4246 1
+ 4240 4177
+ 17 4248
+ 4244 4189
+ 37 4250
= 4251 38
= 4250 1
+ 4239 4177
+ 37 4254
+ 4243 4189
+ 75 4256
+ 75 1
= 4257 4258
+ 4243 1
+ 93 560
= 4260 4261
+ 281 5
+ 4263 1
+ 281 8
= 4264 4265
all 4266
spec 23 75 2637
spec 4267 93 4268
spec 4262 4177 4269
refl 4255
law 4271
subst 4259 4254 4234 4270 4272
+ 4244 1
+ 75 4260
= 4274 4275
+ 93 5
+ 4277 1
+ 93 8
= 4278 4279
all 4280
spec 23 37 2637
spec 4281 4239 4282
spec 4276 4177 4283
subst 4253 4255 4235 4273 4284
refl 4249
law 4286
subst 4252 4248 4235 4285 4287
+ 4245 1
+ 37 4274
= 4289 4290
+ 2645 1
+ 75 8
= 4292 4293
all 4294
spec 23 17 2637
spec 4295 4240 4296
spec 4291 4177 4297
subst 4247 4249 4236 4288 4298
+ 1 4189
= 4213 4300
= 4212 1
+ 17 37
+ 4239 4303
+ 37 75
+ 4243 4305
= 4306 1
+ 37 93
+ 17 4308
+ 75 4309
+ 75 281
+ 37 4311
+ 93 4312
= 4313 1
+ 75 4308
+ 17 4315
+ 93 4311
+ 37 4317
= 4318 38
+ 93 4258
+ 75 142
= 4320 4321
+ 5 560
= 4265 4323
all 4324
spec 29 75 2637
spec 4325 37 4326
spec 4322 93 4327
refl 4316
law 4329
subst 4319 4315 4240 4328 4330
+ 93 38
+ 37 142
= 4332 4333
spec 4325 17 4326
spec 4334 4308 4335
subst 4314 4316 4241 4331 4336
+ 93 4303
+ 75 4338
+ 281 4305
+ 93 4340
= 4341 142
= 4340 1
+ 17 4181
+ 37 4228
= 4345 38
+ 1 281
= 560 4347
spec 15 93 2637
spec 4348 37 4349
refl 4344
law 4351
subst 4346 4181 4308 4350 4352
+ 281 38
+ 37 560
= 4354 4355
+ 410 8
+ 5 1197
= 4357 4358
all 4359
spec 29 93 2637
spec 4360 17 4361
spec 4356 37 4362
subst 4343 4344 4309 4353 4363
refl 4339
law 4365
subst 4342 4338 4309 4364 4366
spec 4262 4303 4269
subst 4307 4339 4310 4367 4368
subst 4307 4310 4241 4337 4369
+ 4239 2646
+ 4243 2650
= 4372 4260
+ 1 75
= 4258 4374
spec 15 37 2637
spec 4375 17 4376
refl 4371
law 4378
subst 4373 2646 4303 4377 4379
+ 1 2650
= 4212 4381
spec 4348 75 4349
refl 4222
law 4384
subst 4382 3153 4239 4383 4385
subst 4302 4371 4304 4380 4386
subst 4302 4304 4241 4370 4387
refl 4223
law 4389
subst 4301 4222 4241 4388 4390
subst 4238 4242 4236 4299 4391
subst 4237 4223 4236 4392 4390
+ 75 4177
+ 17 4394
+ 4308 4395
+ 93 4189
+ 37 4397
+ 4311 4398
= 4399 1
+ 17 4234
+ 37 4401
+ 75 38
+ 37 4258
= 4403 4404
+ 5 142
= 4279 4406
all 4407
spec 29 37 2637
spec 4408 17 4409
spec 4405 4234 4410
+ 93 4395
+ 37 4412
+ 281 4398
+ 75 4414
= 4415 4258
= 4414 1
+ 93 4394
+ 17 4418
+ 281 4397
+ 37 4420
= 4421 38
+ 281 142
= 4423 4261
spec 4360 75 4361
spec 4424 4177 4425
refl 4419
law 4427
subst 4422 4418 4234 4426 4428
spec 4356 4394 4362
subst 4417 4419 4401 4429 4430
refl 4413
law 4432
subst 4416 4412 4401 4431 4433
+ 4311 1
+ 75 560
= 4435 4436
spec 4281 93 4282
spec 4437 4395 4438
subst 4400 4413 4402 4434 4439
subst 4400 4402 4236 4411 4440
+ 4308 4185
+ 4311 4230
= 4443 4435
= 4230 1
+ 17 75
+ 4446 4177
+ 4308 1
= 4448 4333
spec 4295 75 4296
spec 4449 4177 4450
= 4230 4300
+ 1 93
= 142 4453
spec 15 75 2637
spec 4454 17 4455
refl 4185
law 4457
subst 4452 4184 4446 4456 4458
subst 4445 4447 4395 4451 4459
refl 4442
law 4461
subst 4444 4185 4395 4460 4462
+ 1 4230
= 4231 4464
= 4229 1
+ 4308 0
add0 4308
law 4468
+ 1 0
= 4229 4470
refl 4182
law 4472
subst 4471 4181 4308 4350 4473
subst 4466 4467 4308 4469 4474
refl 4227
law 4476
subst 4465 4182 4308 4475 4477
subst 4232 4442 4396 4463 4478
subst 4232 4396 4236 4441 4479
subst 4232 4236 4223 4393 4480
+ 1 4180
= 4482 4231
= 1 4224
refl 4180
law 4485
subst 4484 4180 4182 2637 4486
+ 4229 1
= 4488 4231
= 1 4180
refl 560
law 4491
subst 4490 560 4185 2637 4492
subst 4489 4185 560 4493 4477
subst 4483 4182 4180 4487 4494
subst 4226 4227 4223 4481 4495
+ 281 410
+ 5 4497
+ 1 4498
= 1 4225
+ 5 410
+ 4501 4347
+ 17 147
+ 4503 4501
= 4504 1
+ 1 4497
+ 5 4506
+ 37 8
+ 5 38
= 4508 4509
all 4510
spec 29 5 2637
spec 4511 1 4512
spec 27 4497 4513
+ 410 4347
+ 5 4515
+ 147 4501
+ 17 4517
= 4518 25
= 4517 1
+ 1 3661
+ 5 3666
= 4522 8
+ 147 1
+ 1 147
= 4524 4525
spec 15 410 2637
spec 4526 281 4527
refl 4521
law 4529
subst 4523 3661 4497 4528 4530
+ 147 8
+ 5 4524
= 4532 4533
+ 543 8
+ 543 1
+ 5 4536
= 4535 4537
all 4538
spec 29 410 2637
spec 4539 1 4540
spec 4534 281 4541
subst 4520 4521 4506 4531 4542
refl 4516
law 4544
subst 4519 4515 4506 4543 4545
+ 4503 1
+ 17 4524
= 4547 4548
+ 37 5
+ 4550 1
= 4551 4508
all 4552
spec 23 5 2637
spec 4553 410 4554
spec 4549 4347 4555
subst 4505 4516 4507 4546 4556
subst 4505 4507 4499 4514 4557
+ 4501 560
+ 4503 4180
= 4560 4547
+ 1 410
= 1197 4562
spec 15 281 2637
spec 4563 1 4564
refl 4559
law 4566
subst 4561 560 4347 4565 4567
= 4225 4482
spec 4526 5 4527
refl 4221
law 4571
subst 4569 4180 4501 4570 4572
subst 4226 4559 4502 4568 4573
subst 4226 4502 4499 4558 4574
subst 4500 4221 4499 4575 4572
+ 4497 13
+ 410 147
+ 5 17
+ 4578 4579
= 4580 1
+ 1 4501
+ 281 4582
+ 5 4503
+ 410 4584
= 4585 1
+ 281 4501
+ 1 4587
+ 410 4503
+ 5 4589
= 4590 8
+ 410 25
+ 17 1197
= 4592 4593
all 4534
spec 29 281 2637
spec 4595 5 4596
spec 4594 410 4597
refl 4588
law 4599
subst 4591 4587 4498 4598 4600
spec 4595 1 4596
spec 4359 4501 4602
subst 4586 4588 4499 4601 4603
+ 410 13
+ 281 4605
+ 147 4579
+ 410 4607
= 4608 1197
= 4607 1
+ 5 4224
= 4611 8
refl 4482
law 4613
subst 4612 4180 4501 4570 4614
spec 4534 5 4541
subst 4610 4482 4582 4615 4616
refl 4606
law 4618
subst 4609 4605 4582 4617 4619
+ 4578 1
+ 410 4524
= 4621 4622
+ 147 5
+ 4624 1
= 4625 4532
all 4626
spec 23 281 2637
spec 4627 410 4628
spec 4623 13 4629
subst 4581 4606 4583 4620 4630
subst 4581 4583 4499 4604 4631
+ 4497 8
+ 4578 18
= 4634 4621
+ 1 17
= 25 4636
spec 15 5 2637
spec 4637 1 4638
refl 4633
law 4640
subst 4635 8 13 4639 4641
+ 1 18
= 4219 4643
+ 3661 8
refl 4645
law 4646
subst 4644 3661 4497 4528 4647
subst 4220 4633 4577 4642 4648
subst 4220 4577 4499 4632 4649
subst 4220 4499 4221 4576 4650
subst 4220 4221 4223 4496 4651
subst 4214 8 147 4218 4652
subst 4206 2646 543 4210 4653
subst 4199 3153 133 4203 4654
subst 4191 3661 116 4195 4655
intro 4656
= 152 442
imp 4658 32
all 4659
imp 4660 32
= 38 165
imp 4662 32
all 4663
imp 4664 32
v n32
* 94 4666
s 4667
= 100 4668
imp 4669 32
all 4670
imp 4671 32
v n33
* 1 4668
+ 4674 17
= 4673 4675
imp 4676 32
all 4677
imp 4678 32
imp 4679 32
imp 4672 4680
imp 4681 32
imp 4682 345
imp 4683 32
imp 4684 32
all 4685
imp 4686 32
imp 4687 32
all 4688
imp 4689 32
imp 4690 372
imp 4691 32
imp 4692 32
imp 115 4693
imp 4694 32
imp 4695 32
all 4696
imp 4697 32
imp 4698 32
all 4699
imp 4700 32
imp 1405 4701
all 4702
imp 4703 32
imp 1401 4704
imp 4705 32
imp 4706 32
imp 72 4707
imp 4708 32
imp 4709 32
all 4710
imp 4711 32
imp 4712 32
all 4713
imp 4714 32
* 94 4018
s 4716
= 100 4717
imp 4718 32
all 4719
imp 4720 32
v n31
* 1 4717
+ 4723 17
= 4722 4724
imp 4725 32
all 4726
imp 4727 32
imp 4728 32
imp 4721 4729
imp 4730 32
imp 4731 345
imp 4732 32
imp 4733 32
all 4734
imp 4735 32
imp 4736 32
all 4737
imp 4738 32
imp 4739 372
imp 4740 32
imp 4741 32
imp 115 4742
imp 4743 32
imp 4744 32
all 4745
imp 4746 32
imp 4747 32
all 4748
imp 4749 32
imp 1405 4750
all 4751
imp 4752 32
imp 1467 4753
imp 4754 32
imp 4755 32
imp 72 4756
imp 4757 32
imp 4758 32
all 4759
imp 4760 32
imp 4761 32
all 4762
imp 4763 32
* 17 209
+ 1 4765
= 5 4766
imp 4764 4767
imp 4715 4768
imp 4665 4769
all 4770
all 4771
all 4772
= 56 56
* 151 444
s 4775
= 100 4776
imp 4777 32
all 4778
imp 4779 32
* 1 4776
+ 4781 17
= 850 4782
imp 4783 32
all 4784
imp 4785 32
imp 4786 32
imp 4780 4787
imp 4788 32
imp 3733 1316
imp 4790 32
imp 4791 32
imp 4789 4792
imp 4793 32
imp 4794 32
all 4795
imp 4796 32
imp 4797 32
all 4798
imp 4799 32
* 151 1577
s 4801
= 100 4802
imp 4803 32
all 4804
imp 4805 32
* 1 4802
+ 4807 17
= 1468 4808
imp 4809 32
all 4810
imp 4811 32
imp 4812 32
imp 4806 4813
imp 4814 32
= 281 310
imp 4816 32
imp 3733 4817
imp 4818 32
imp 4819 32
imp 4815 4820
imp 4821 32
imp 4822 32
all 4823
imp 4824 32
imp 4825 32
all 4826
imp 4827 32
* 151 1475
s 4829
= 100 4830
imp 4831 32
all 4832
imp 4833 32
* 1 4830
+ 4835 17
= 1406 4836
imp 4837 32
all 4838
imp 4839 32
imp 4840 32
imp 4834 4841
imp 4842 32
= 147 310
imp 4844 32
imp 3733 4845
imp 4846 32
imp 4847 32
imp 4843 4848
imp 4849 32
imp 4850 32
all 4851
imp 4852 32
imp 4853 32
all 4854
imp 4855 32
* 99 165
s 4857
= 7 4858
imp 4859 32
all 4860
imp 4861 32
* 1 4858
+ 4863 5
= 911 4864
imp 4865 32
all 4866
imp 4867 32
imp 4868 32
imp 4862 4869
imp 4870 32
* 76 1475
s 4872
= 100 4873
imp 4874 32
all 4875
imp 4876 32
* 1 4873
+ 4878 17
= 1406 4879
imp 4880 32
all 4881
imp 4882 32
imp 4883 32
imp 4877 4884
imp 4885 32
* 76 1413
s 4887
= 7 4888
imp 4889 32
all 4890
imp 4891 32
* 1 4888
+ 4893 5
= 2446 4894
imp 4895 32
all 4896
imp 4897 32
imp 4898 32
imp 4892 4899
imp 4900 32
imp 4901 754
imp 4902 32
imp 4903 32
imp 4886 4904
imp 4905 32
imp 4906 32
all 4907
imp 4908 32
imp 4909 32
all 4910
imp 4911 32
imp 4871 4912
imp 1701 4913
all 4914
all 4915
* 99 444
s 4917
= 7 4918
imp 4919 32
all 4920
imp 4921 32
* 1 4918
+ 4923 5
= 850 4924
imp 4925 32
all 4926
imp 4927 32
imp 4928 32
imp 4922 4929
imp 4930 32
= 100 4888
imp 4932 32
all 4933
imp 4934 32
+ 4893 17
= 2446 4936
imp 4937 32
all 4938
imp 4939 32
imp 4940 32
imp 4935 4941
imp 4942 32
= 7 4873
imp 4944 32
all 4945
imp 4946 32
+ 4878 5
= 1406 4948
imp 4949 32
all 4950
imp 4951 32
imp 4952 32
imp 4947 4953
imp 4954 32
imp 4955 754
imp 4956 32
imp 4957 32
imp 4943 4958
imp 4959 32
imp 4960 32
all 4961
imp 4962 32
imp 4963 32
all 4964
imp 4965 32
imp 4931 4966
imp 1701 4967
all 4968
all 4969
= 152 209
imp 4971 32
all 4972
imp 4973 32
* 99 850
s 4975
= 7 4976
imp 4977 32
all 4978
imp 4979 32
* 1 4976
+ 4981 5
= 1577 4982
imp 4983 32
all 4984
imp 4985 32
imp 4986 32
imp 4980 4987
imp 4988 32
* 76 2446
s 4990
= 100 4991
imp 4992 32
all 4993
imp 4994 32
* 1 4991
+ 4996 17
= 2566 4997
imp 4998 32
all 4999
imp 5000 32
imp 5001 32
imp 4995 5002
imp 5003 32
* 76 1406
s 5005
= 7 5006
imp 5007 32
all 5008
imp 5009 32
* 1 5006
+ 5011 5
= 1413 5012
imp 5013 32
all 5014
imp 5015 32
imp 5016 32
imp 5010 5017
imp 5018 32
imp 5019 754
imp 5020 32
imp 5021 32
imp 5004 5022
imp 5023 32
imp 5024 32
all 5025
imp 5026 32
imp 5027 32
all 5028
imp 5029 32
imp 4989 5030
imp 169 5031
all 5032
all 5033
* 99 911
s 5035
= 7 5036
imp 5037 32
all 5038
imp 5039 32
* 1 5036
+ 5041 5
= 444 5042
imp 5043 32
all 5044
imp 5045 32
imp 5046 32
imp 5040 5047
imp 5048 32
= 100 5006
imp 5050 32
all 5051
imp 5052 32
+ 5011 17
= 1413 5054
imp 5055 32
all 5056
imp 5057 32
imp 5058 32
imp 5053 5059
imp 5060 32
= 7 4991
imp 5062 32
all 5063
imp 5064 32
+ 4996 5
= 2566 5066
imp 5067 32
all 5068
imp 5069 32
imp 5070 32
imp 5065 5071
imp 5072 32
imp 5073 754
imp 5074 32
imp 5075 32
imp 5061 5076
imp 5077 32
imp 5078 32
all 5079
imp 5080 32
imp 5081 32
all 5082
imp 5083 32
imp 5049 5084
imp 169 5085
all 5086
all 5087
* 151 1406
s 5089
= 100 5090
imp 5091 32
all 5092
imp 5093 32
* 1 5090
+ 5095 17
= 1413 5096
imp 5097 32
all 5098
imp 5099 32
imp 5100 32
imp 5094 5101
imp 5102 32
= 543 310
imp 5104 32
imp 3969 5105
imp 5106 32
imp 5107 32
imp 5103 5108
imp 5109 32
imp 5110 32
all 5111
imp 5112 32
imp 5113 32
all 5114
imp 5115 32
* 151 1468
s 5117
= 100 5118
imp 5119 32
all 5120
imp 5121 32
* 1 5118
+ 5123 17
= 1475 5124
imp 5125 32
all 5126
imp 5127 32
imp 5128 32
imp 5122 5129
imp 5130 32
= 410 310
imp 5132 32
imp 3969 5133
imp 5134 32
imp 5135 32
imp 5131 5136
imp 5137 32
imp 5138 32
all 5139
imp 5140 32
imp 5141 32
all 5142
imp 5143 32
* 151 850
s 5145
= 100 5146
imp 5147 32
all 5148
imp 5149 32
* 1 5146
+ 5151 17
= 1577 5152
imp 5153 32
all 5154
imp 5155 32
imp 5156 32
imp 5150 5157
imp 5158 32
imp 3969 1288
imp 5160 32
imp 5161 32
imp 5159 5162
imp 5163 32
imp 5164 32
all 5165
imp 5166 32
imp 5167 32
all 5168
imp 5169 32
= 38 911
imp 5171 32
all 5172
imp 5173 32
* 94 4673
s 5175
= 100 5176
imp 5177 32
all 5178
imp 5179 32
v n34
* 1 5176
+ 5182 17
= 5181 5183
imp 5184 32
all 5185
imp 5186 32
imp 5187 32
imp 5180 5188
imp 5189 32
imp 5190 345
imp 5191 32
imp 5192 32
all 5193
imp 5194 32
imp 5195 32
all 5196
imp 5197 32
imp 5198 372
imp 5199 32
imp 5200 32
imp 115 5201
imp 5202 32
imp 5203 32
all 5204
imp 5205 32
imp 5206 32
all 5207
imp 5208 32
imp 1405 5209
all 5210
imp 5211 32
imp 1401 5212
imp 5213 32
imp 5214 32
imp 72 5215
imp 5216 32
imp 5217 32
all 5218
imp 5219 32
imp 5220 32
all 5221
imp 5222 32
* 94 4722
s 5224
= 100 5225
imp 5226 32
all 5227
imp 5228 32
* 1 5225
+ 5230 17
= 4666 5231
imp 5232 32
all 5233
imp 5234 32
imp 5235 32
imp 5229 5236
imp 5237 32
imp 5238 345
imp 5239 32
imp 5240 32
all 5241
imp 5242 32
imp 5243 32
all 5244
imp 5245 32
imp 5246 372
imp 5247 32
imp 5248 32
imp 115 5249
imp 5250 32
imp 5251 32
all 5252
imp 5253 32
imp 5254 32
all 5255
imp 5256 32
imp 1405 5257
all 5258
imp 5259 32
imp 1467 5260
imp 5261 32
imp 5262 32
imp 72 5263
imp 5264 32
imp 5265 32
all 5266
imp 5267 32
imp 5268 32
all 5269
imp 5270 32
* 17 710
+ 1 5272
= 5 5273
imp 5271 5274
imp 5223 5275
imp 5174 5276
all 5277
all 5278
all 5279
= 1197 4230
imp 4974 5281
imp 3947 5282
imp 5280 5283
imp 4774 5284
imp 3980 5285
imp 5170 5286
imp 5144 5287
imp 5116 5288
imp 5088 5289
imp 5034 5290
imp 4974 5291
= 152 710
imp 5293 32
all 5294
imp 5295 32
* 99 1577
s 5297
= 7 5298
imp 5299 32
all 5300
imp 5301 32
* 1 5298
+ 5303 5
= 1468 5304
imp 5305 32
all 5306
imp 5307 32
imp 5308 32
imp 5302 5309
imp 5310 32
* 76 2566
s 5312
= 100 5313
imp 5314 32
all 5315
imp 5316 32
* 1 5313
+ 5318 17
= 3846 5319
imp 5320 32
all 5321
imp 5322 32
imp 5323 32
imp 5317 5324
imp 5325 32
imp 5326 4904
imp 5327 32
imp 5328 32
all 5329
imp 5330 32
imp 5331 32
all 5332
imp 5333 32
imp 5311 5334
imp 2330 5335
all 5336
all 5337
= 7 5313
imp 5339 32
all 5340
imp 5341 32
+ 5318 5
= 3846 5343
imp 5344 32
all 5345
imp 5346 32
imp 5347 32
imp 5342 5348
imp 5349 32
imp 5350 754
imp 5351 32
imp 5352 32
imp 4943 5353
imp 5354 32
imp 5355 32
all 5356
imp 5357 32
imp 5358 32
all 5359
imp 5360 32
imp 4931 5361
imp 2330 5362
all 5363
all 5364
* 151 1413
s 5366
= 100 5367
imp 5368 32
all 5369
imp 5370 32
* 1 5367
+ 5372 17
= 2446 5373
imp 5374 32
all 5375
imp 5376 32
imp 5377 32
imp 5371 5378
imp 5379 32
= 2819 56
imp 5381 32
all 5382
imp 5383 32
imp 5384 140
= 57 710
imp 5386 32
all 5387
imp 5388 32
= 1696 444
imp 2864 1754
imp 5391 32
imp 5392 32
imp 5390 5393
imp 5394 32
imp 5395 32
all 5396
imp 5397 32
imp 5398 32
all 5399
imp 5400 32
imp 5401 32
all 5402
imp 5403 32
imp 5404 32
all 5405
imp 5406 32
imp 5389 5407
imp 5408 32
imp 5385 5409
imp 5410 32
= 133 310
imp 5412 32
imp 5411 5413
imp 5414 32
imp 5415 32
imp 5380 5416
imp 5417 32
imp 5418 32
all 5419
imp 5420 32
imp 5421 32
all 5422
imp 5423 32
imp 5411 4845
imp 5425 32
imp 5426 32
imp 4843 5427
imp 5428 32
imp 5429 32
all 5430
imp 5431 32
imp 5432 32
all 5433
imp 5434 32
imp 5411 1344
imp 5436 32
imp 5437 32
imp 4815 5438
imp 5439 32
imp 5440 32
all 5441
imp 5442 32
imp 5443 32
all 5444
imp 5445 32
imp 5411 342
imp 5447 32
imp 5448 32
imp 4789 5449
imp 5450 32
imp 5451 32
all 5452
imp 5453 32
imp 5454 32
all 5455
imp 5456 32
= 38 444
imp 5458 32
all 5459
imp 5460 32
* 94 5181
s 5462
= 100 5463
imp 5464 32
all 5465
imp 5466 32
v n35
* 1 5463
+ 5469 17
= 5468 5470
imp 5471 32
all 5472
imp 5473 32
imp 5474 32
imp 5467 5475
imp 5476 32
imp 5477 345
imp 5478 32
imp 5479 32
all 5480
imp 5481 32
imp 5482 32
all 5483
imp 5484 32
imp 5485 372
imp 5486 32
imp 5487 32
imp 115 5488
imp 5489 32
imp 5490 32
all 5491
imp 5492 32
imp 5493 32
all 5494
imp 5495 32
imp 1405 5496
all 5497
imp 5498 32
imp 1401 5499
imp 5500 32
imp 5501 32
imp 72 5502
imp 5503 32
imp 5504 32
all 5505
imp 5506 32
imp 5507 32
all 5508
imp 5509 32
imp 1467 4704
imp 5511 32
imp 5512 32
imp 72 5513
imp 5514 32
imp 5515 32
all 5516
imp 5517 32
imp 5518 32
all 5519
imp 5520 32
* 17 165
+ 1 5522
= 5 5523
imp 5521 5524
imp 5510 5525
imp 5461 5526
all 5527
all 5528
all 5529
* 421 442
+ 4263 5531
= 4524 5532
imp 5296 5533
imp 5389 5534
imp 5530 5535
imp 4774 5536
imp 5457 5537
imp 5446 5538
imp 5435 5539
imp 5424 5540
imp 5365 5541
imp 5338 5542
imp 5296 5543
all 5544
= 152 165
imp 5546 32
all 5547
imp 5548 32
* 99 1468
s 5550
= 7 5551
imp 5552 32
all 5553
imp 5554 32
* 1 5551
+ 5556 5
= 1475 5557
imp 5558 32
all 5559
imp 5560 32
imp 5561 32
imp 5555 5562
imp 5563 32
* 76 3846
s 5565
= 100 5566
imp 5567 32
all 5568
imp 5569 32
* 1 5566
+ 5571 17
= 4018 5572
imp 5573 32
all 5574
imp 5575 32
imp 5576 32
imp 5570 5577
imp 5578 32
imp 5579 5076
imp 5580 32
imp 5581 32
all 5582
imp 5583 32
imp 5584 32
all 5585
imp 5586 32
imp 5564 5587
imp 448 5588
all 5589
all 5590
= 7 5566
imp 5592 32
all 5593
imp 5594 32
+ 5571 5
= 4018 5596
imp 5597 32
all 5598
imp 5599 32
imp 5600 32
imp 5595 5601
imp 5602 32
imp 5603 754
imp 5604 32
imp 5605 32
imp 5004 5606
imp 5607 32
imp 5608 32
all 5609
imp 5610 32
imp 5611 32
all 5612
imp 5613 32
imp 4989 5614
imp 448 5615
all 5616
all 5617
* 151 2446
s 5619
= 100 5620
imp 5621 32
all 5622
imp 5623 32
* 1 5620
+ 5625 17
= 2566 5626
imp 5627 32
all 5628
imp 5629 32
imp 5630 32
imp 5624 5631
imp 5632 32
= 2990 56
imp 5634 32
all 5635
imp 5636 32
imp 5637 140
= 57 165
imp 5639 32
all 5640
imp 5641 32
= 1696 850
imp 3035 1754
imp 5644 32
imp 5645 32
imp 5643 5646
imp 5647 32
imp 5648 32
all 5649
imp 5650 32
imp 5651 32
all 5652
imp 5653 32
imp 5654 32
all 5655
imp 5656 32
imp 5657 32
all 5658
imp 5659 32
imp 5642 5660
imp 5661 32
imp 5638 5662
imp 5663 32
= 116 310
imp 5665 32
imp 5664 5666
imp 5667 32
imp 5668 32
imp 5633 5669
imp 5670 32
imp 5671 32
all 5672
imp 5673 32
imp 5674 32
all 5675
imp 5676 32
imp 5664 1316
imp 5678 32
imp 5679 32
imp 5103 5680
imp 5681 32
imp 5682 32
all 5683
imp 5684 32
imp 5685 32
all 5686
imp 5687 32
imp 5664 1344
imp 5689 32
imp 5690 32
imp 5131 5691
imp 5692 32
imp 5693 32
all 5694
imp 5695 32
imp 5696 32
all 5697
imp 5698 32
imp 5664 342
imp 5700 32
imp 5701 32
imp 5159 5702
imp 5703 32
imp 5704 32
all 5705
imp 5706 32
imp 5707 32
all 5708
imp 5709 32
= 38 850
imp 5711 32
all 5712
imp 5713 32
* 94 5468
s 5715
= 100 5716
imp 5717 32
all 5718
imp 5719 32
v n36
* 1 5716
+ 5722 17
= 5721 5723
imp 5724 32
all 5725
imp 5726 32
imp 5727 32
imp 5720 5728
imp 5729 32
imp 5730 345
imp 5731 32
imp 5732 32
all 5733
imp 5734 32
imp 5735 32
all 5736
imp 5737 32
imp 5738 372
imp 5739 32
imp 5740 32
imp 115 5741
imp 5742 32
imp 5743 32
all 5744
imp 5745 32
imp 5746 32
all 5747
imp 5748 32
imp 1405 5749
all 5750
imp 5751 32
imp 1401 5752
imp 5753 32
imp 5754 32
imp 72 5755
imp 5756 32
imp 5757 32
all 5758
imp 5759 32
imp 5760 32
all 5761
imp 5762 32
imp 1467 5212
imp 5764 32
imp 5765 32
imp 72 5766
imp 5767 32
imp 5768 32
all 5769
imp 5770 32
imp 5771 32
all 5772
imp 5773 32
* 17 911
+ 1 5775
= 5 5776
imp 5774 5777
imp 5763 5778
imp 5714 5779
all 5780
all 5781
all 5782
* 442 209
+ 18 5784
= 4536 5785
imp 5549 5786
imp 5642 5787
imp 5783 5788
imp 4774 5789
imp 5710 5790
imp 5699 5791
imp 5688 5792
imp 5677 5793
imp 5618 5794
imp 5591 5795
imp 5549 5796
all 5797
all 5798
= 152 911
imp 5800 32
all 5801
imp 5802 32
* 99 1475
s 5804
= 7 5805
imp 5806 32
all 5807
imp 5808 32
* 1 5805
+ 5810 5
= 1406 5811
imp 5812 32
all 5813
imp 5814 32
imp 5815 32
imp 5809 5816
imp 5817 32
* 76 4018
s 5819
= 100 5820
imp 5821 32
all 5822
imp 5823 32
* 1 5820
+ 5825 17
= 4722 5826
imp 5827 32
all 5828
imp 5829 32
imp 5830 32
imp 5824 5831
imp 5832 32
imp 5833 5353
imp 5834 32
imp 5835 32
all 5836
imp 5837 32
imp 5838 32
all 5839
imp 5840 32
imp 5818 5841
imp 1908 5842
all 5843
all 5844
= 7 5820
imp 5846 32
all 5847
imp 5848 32
+ 5825 5
= 4722 5850
imp 5851 32
all 5852
imp 5853 32
imp 5854 32
imp 5849 5855
imp 5856 32
imp 5857 754
imp 5858 32
imp 5859 32
imp 5326 5860
imp 5861 32
imp 5862 32
all 5863
imp 5864 32
imp 5865 32
all 5866
imp 5867 32
imp 5311 5868
imp 1908 5869
all 5870
all 5871
* 151 2566
s 5873
= 100 5874
imp 5875 32
all 5876
imp 5877 32
* 1 5874
+ 5879 17
= 3846 5880
imp 5881 32
all 5882
imp 5883 32
imp 5884 32
imp 5878 5885
imp 5886 32
= 3327 56
imp 5888 32
all 5889
imp 5890 32
imp 5891 140
= 57 911
imp 5893 32
all 5894
imp 5895 32
= 1696 1577
imp 3372 1754
imp 5898 32
imp 5899 32
imp 5897 5900
imp 5901 32
imp 5902 32
all 5903
imp 5904 32
imp 5905 32
all 5906
imp 5907 32
imp 5908 32
all 5909
imp 5910 32
imp 5911 32
all 5912
imp 5913 32
imp 5896 5914
imp 5915 32
imp 5892 5916
imp 5917 32
imp 5918 1288
imp 5919 32
imp 5920 32
imp 5887 5921
imp 5922 32
imp 5923 32
all 5924
imp 5925 32
imp 5926 32
all 5927
imp 5928 32
imp 5918 1316
imp 5930 32
imp 5931 32
imp 5380 5932
imp 5933 32
imp 5934 32
all 5935
imp 5936 32
imp 5937 32
all 5938
imp 5939 32
imp 5918 1344
imp 5941 32
imp 5942 32
imp 4843 5943
imp 5944 32
imp 5945 32
all 5946
imp 5947 32
imp 5948 32
all 5949
imp 5950 32
imp 5918 342
imp 5952 32
imp 5953 32
imp 4815 5954
imp 5955 32
imp 5956 32
all 5957
imp 5958 32
imp 5959 32
all 5960
imp 5961 32
= 38 1577
imp 5963 32
all 5964
imp 5965 32
* 94 5721
s 5967
= 100 5968
imp 5969 32
all 5970
imp 5971 32
v n37
* 1 5968
+ 5974 17
= 5973 5975
imp 5976 32
all 5977
imp 5978 32
imp 5979 32
imp 5972 5980
imp 5981 32
imp 5982 345
imp 5983 32
imp 5984 32
all 5985
imp 5986 32
imp 5987 32
all 5988
imp 5989 32
imp 5990 372
imp 5991 32
imp 5992 32
imp 115 5993
imp 5994 32
imp 5995 32
all 5996
imp 5997 32
imp 5998 32
all 5999
imp 6000 32
imp 1405 6001
all 6002
imp 6003 32
imp 1401 6004
imp 6005 32
imp 6006 32
imp 72 6007
imp 6008 32
imp 6009 32
all 6010
imp 6011 32
imp 6012 32
all 6013
imp 6014 32
imp 1467 5499
imp 6016 32
imp 6017 32
imp 72 6018
imp 6019 32
imp 6020 32
all 6021
imp 6022 32
imp 6023 32
all 6024
imp 6025 32
* 17 444
+ 1 6027
= 5 6028
imp 6026 6029
imp 6015 6030
imp 5966 6031
all 6032
all 6033
all 6034
* 209 710
+ 18 6036
= 38 6037
imp 5803 6038
imp 5896 6039
imp 6035 6040
imp 4774 6041
imp 5962 6042
imp 5951 6043
imp 5940 6044
imp 5929 6045
imp 5872 6046
imp 5845 6047
imp 5803 6048
all 6049
all 6050
all 6051
= 208 444
imp 6053 32
all 6054
imp 6055 32
* 99 1406
s 6057
= 7 6058
imp 6059 32
all 6060
imp 6061 32
* 1 6058
+ 6063 5
= 1413 6064
imp 6065 32
all 6066
imp 6067 32
imp 6068 32
imp 6062 6069
imp 6070 32
* 76 4722
s 6072
= 100 6073
imp 6074 32
all 6075
imp 6076 32
* 1 6073
+ 6078 17
= 4666 6079
imp 6080 32
all 6081
imp 6082 32
imp 6083 32
imp 6077 6084
imp 6085 32
imp 6086 5606
imp 6087 32
imp 6088 32
all 6089
imp 6090 32
imp 6091 32
all 6092
imp 6093 32
imp 6071 6094
imp 1581 6095
all 6096
all 6097
= 7 6073
imp 6099 32
all 6100
imp 6101 32
+ 6078 5
= 4666 6103
imp 6104 32
all 6105
imp 6106 32
imp 6107 32
imp 6102 6108
imp 6109 32
imp 6110 754
imp 6111 32
imp 6112 32
imp 5579 6113
imp 6114 32
imp 6115 32
all 6116
imp 6117 32
imp 6118 32
all 6119
imp 6120 32
imp 5564 6121
imp 1581 6122
all 6123
all 6124
* 553 3846
s 6126
= 100 6127
imp 6128 32
all 6129
imp 6130 32
* 1 6127
+ 6132 17
= 4018 6133
imp 6134 32
all 6135
imp 6136 32
imp 6137 32
imp 6131 6138
imp 6139 32
= 3498 410
imp 6141 32
all 6142
imp 6143 32
imp 6144 140
= 1197 444
imp 6146 32
all 6147
imp 6148 32
= 1202 1468
imp 3543 1265
imp 6151 32
imp 6152 32
imp 6150 6153
imp 6154 32
imp 6155 32
all 6156
imp 6157 32
imp 6158 32
all 6159
imp 6160 32
imp 6161 32
all 6162
imp 6163 32
imp 6164 32
all 6165
imp 6166 32
imp 6149 6167
imp 6168 32
imp 6145 6169
imp 6170 32
imp 6171 1288
imp 6172 32
imp 6173 32
imp 6140 6174
imp 6175 32
imp 6176 32
all 6177
imp 6178 32
imp 6179 32
all 6180
imp 6181 32
* 553 2446
s 6183
= 100 6184
imp 6185 32
all 6186
imp 6187 32
* 1 6184
+ 6189 17
= 2566 6190
imp 6191 32
all 6192
imp 6193 32
imp 6194 32
imp 6188 6195
imp 6196 32
imp 6171 1316
imp 6198 32
imp 6199 32
imp 6197 6200
imp 6201 32
imp 6202 32
all 6203
imp 6204 32
imp 6205 32
all 6206
imp 6207 32
* 553 1406
s 6209
= 100 6210
imp 6211 32
all 6212
imp 6213 32
* 1 6210
+ 6215 17
= 1413 6216
imp 6217 32
all 6218
imp 6219 32
imp 6220 32
imp 6214 6221
imp 6222 32
imp 6171 1344
imp 6224 32
imp 6225 32
imp 6223 6226
imp 6227 32
imp 6228 32
all 6229
imp 6230 32
imp 6231 32
all 6232
imp 6233 32
* 553 1468
s 6235
= 100 6236
imp 6237 32
all 6238
imp 6239 32
* 1 6236
+ 6241 17
= 1475 6242
imp 6243 32
all 6244
imp 6245 32
imp 6246 32
imp 6240 6247
imp 6248 32
imp 6171 342
imp 6250 32
imp 6251 32
imp 6249 6252
imp 6253 32
imp 6254 32
all 6255
imp 6256 32
imp 6257 32
all 6258
imp 6259 32
= 38 1468
imp 6261 32
all 6262
imp 6263 32
* 94 5973
s 6265
= 100 6266
imp 6267 32
all 6268
imp 6269 32
v n38
* 1 6266
+ 6272 17
= 6271 6273
imp 6274 32
all 6275
imp 6276 32
imp 6277 32
imp 6270 6278
imp 6279 32
imp 6280 345
imp 6281 32
imp 6282 32
all 6283
imp 6284 32
imp 6285 32
all 6286
imp 6287 32
imp 6288 372
imp 6289 32
imp 6290 32
imp 115 6291
imp 6292 32
imp 6293 32
all 6294
imp 6295 32
imp 6296 32
all 6297
imp 6298 32
imp 1405 6299
all 6300
imp 6301 32
imp 1401 6302
imp 6303 32
imp 6304 32
imp 72 6305
imp 6306 32
imp 6307 32
all 6308
imp 6309 32
imp 6310 32
all 6311
imp 6312 32
imp 1467 5752
imp 6314 32
imp 6315 32
imp 72 6316
imp 6317 32
imp 6318 32
all 6319
imp 6320 32
imp 6321 32
all 6322
imp 6323 32
* 17 850
+ 1 6325
= 5 6326
imp 6324 6327
imp 6313 6328
imp 6264 6329
all 6330
all 6331
all 6332
= 57 444
imp 6334 32
all 6335
imp 6336 32
= 152 444
imp 6338 32
all 6339
imp 6340 32
* 710 165
+ 18 6342
= 38 6343
imp 6341 6344
imp 6337 6345
imp 6333 6346
imp 1382 6347
imp 6260 6348
imp 6234 6349
imp 6208 6350
imp 6182 6351
imp 6125 6352
imp 6098 6353
imp 6056 6354
all 6355
all 6356
all 6357
all 6358
= 208 850
imp 6360 32
all 6361
imp 6362 32
* 99 1413
s 6364
= 7 6365
imp 6366 32
all 6367
imp 6368 32
* 1 6365
+ 6370 5
= 2446 6371
imp 6372 32
all 6373
imp 6374 32
imp 6375 32
imp 6369 6376
imp 6377 32
* 76 4666
s 6379
= 100 6380
imp 6381 32
all 6382
imp 6383 32
* 1 6380
+ 6385 17
= 4673 6386
imp 6387 32
all 6388
imp 6389 32
imp 6390 32
imp 6384 6391
imp 6392 32
imp 6393 5860
imp 6394 32
imp 6395 32
all 6396
imp 6397 32
imp 6398 32
all 6399
imp 6400 32
imp 6378 6401
imp 2026 6402
all 6403
all 6404
= 7 6380
imp 6406 32
all 6407
imp 6408 32
+ 6385 5
= 4673 6410
imp 6411 32
all 6412
imp 6413 32
imp 6414 32
imp 6409 6415
imp 6416 32
imp 6417 754
imp 6418 32
imp 6419 32
imp 5833 6420
imp 6421 32
imp 6422 32
all 6423
imp 6424 32
imp 6425 32
all 6426
imp 6427 32
imp 5818 6428
imp 2026 6429
all 6430
all 6431
* 553 4018
s 6433
= 100 6434
imp 6435 32
all 6436
imp 6437 32
* 1 6434
+ 6439 17
= 4722 6440
imp 6441 32
all 6442
imp 6443 32
imp 6444 32
imp 6438 6445
imp 6446 32
imp 6447 1291
imp 6448 32
imp 6449 32
all 6450
imp 6451 32
imp 6452 32
all 6453
imp 6454 32
* 553 2566
s 6456
= 100 6457
imp 6458 32
all 6459
imp 6460 32
* 1 6457
+ 6462 17
= 3846 6463
imp 6464 32
all 6465
imp 6466 32
imp 6467 32
imp 6461 6468
imp 6469 32
imp 6470 1319
imp 6471 32
imp 6472 32
all 6473
imp 6474 32
imp 6475 32
all 6476
imp 6477 32
* 553 1413
s 6479
= 100 6480
imp 6481 32
all 6482
imp 6483 32
* 1 6480
+ 6485 17
= 2446 6486
imp 6487 32
all 6488
imp 6489 32
imp 6490 32
imp 6484 6491
imp 6492 32
imp 6493 1347
imp 6494 32
imp 6495 32
all 6496
imp 6497 32
imp 6498 32
all 6499
imp 6500 32
* 553 1475
s 6502
= 100 6503
imp 6504 32
all 6505
imp 6506 32
* 1 6503
+ 6508 17
= 1406 6509
imp 6510 32
all 6511
imp 6512 32
imp 6513 32
imp 6507 6514
imp 6515 32
imp 6516 1373
imp 6517 32
imp 6518 32
all 6519
imp 6520 32
imp 6521 32
all 6522
imp 6523 32
= 38 1475
imp 6525 32
all 6526
imp 6527 32
* 94 6271
s 6529
= 100 6530
imp 6531 32
all 6532
imp 6533 32
v n39
* 1 6530
+ 6536 17
= 6535 6537
imp 6538 32
all 6539
imp 6540 32
imp 6541 32
imp 6534 6542
imp 6543 32
imp 6544 345
imp 6545 32
imp 6546 32
all 6547
imp 6548 32
imp 6549 32
all 6550
imp 6551 32
imp 6552 372
imp 6553 32
imp 6554 32
imp 115 6555
imp 6556 32
imp 6557 32
all 6558
imp 6559 32
imp 6560 32
all 6561
imp 6562 32
imp 1405 6563
all 6564
imp 6565 32
imp 1401 6566
imp 6567 32
imp 6568 32
imp 72 6569
imp 6570 32
imp 6571 32
all 6572
imp 6573 32
imp 6574 32
all 6575
imp 6576 32
imp 1467 6004
imp 6578 32
imp 6579 32
imp 72 6580
imp 6581 32
imp 6582 32
all 6583
imp 6584 32
imp 6585 32
all 6586
imp 6587 32
* 17 1577
+ 1 6589
= 5 6590
imp 6588 6591
imp 6577 6592
imp 6528 6593
all 6594
all 6595
all 6596
= 57 850
imp 6598 32
all 6599
imp 6600 32
= 152 850
imp 6602 32
all 6603
imp 6604 32
* 93 911
+ 18 6606
= 38 6607
imp 6605 6608
imp 6601 6609
imp 6597 6610
imp 1382 6611
imp 6524 6612
imp 6501 6613
imp 6478 6614
imp 6455 6615
imp 6432 6616
imp 6405 6617
imp 6363 6618
all 6619
all 6620
all 6621
all 6622
all 6623
= 208 1577
imp 6625 32
all 6626
imp 6627 32
* 99 2446
s 6629
= 7 6630
imp 6631 32
all 6632
imp 6633 32
* 1 6630
+ 6635 5
= 2566 6636
imp 6637 32
all 6638
imp 6639 32
imp 6640 32
imp 6634 6641
imp 6642 32
* 76 4673
s 6644
= 100 6645
imp 6646 32
all 6647
imp 6648 32
* 1 6645
+ 6650 17
= 5181 6651
imp 6652 32
all 6653
imp 6654 32
imp 6655 32
imp 6649 6656
imp 6657 32
imp 6658 6113
imp 6659 32
imp 6660 32
all 6661
imp 6662 32
imp 6663 32
all 6664
imp 6665 32
imp 6643 6666
imp 2212 6667
all 6668
all 6669
= 7 6645
imp 6671 32
all 6672
imp 6673 32
+ 6650 5
= 5181 6675
imp 6676 32
all 6677
imp 6678 32
imp 6679 32
imp 6674 6680
imp 6681 32
imp 6682 754
imp 6683 32
imp 6684 32
imp 6086 6685
imp 6686 32
imp 6687 32
all 6688
imp 6689 32
imp 6690 32
all 6691
imp 6692 32
imp 6071 6693
imp 2212 6694
all 6695
all 6696
* 553 4722
s 6698
= 100 6699
imp 6700 32
all 6701
imp 6702 32
* 1 6699
+ 6704 17
= 4666 6705
imp 6706 32
all 6707
imp 6708 32
imp 6709 32
imp 6703 6710
imp 6711 32
imp 6712 1291
imp 6713 32
imp 6714 32
all 6715
imp 6716 32
imp 6717 32
all 6718
imp 6719 32
imp 6140 1319
imp 6721 32
imp 6722 32
all 6723
imp 6724 32
imp 6725 32
all 6726
imp 6727 32
imp 6197 1347
imp 6729 32
imp 6730 32
all 6731
imp 6732 32
imp 6733 32
all 6734
imp 6735 32
imp 6223 1373
imp 6737 32
imp 6738 32
all 6739
imp 6740 32
imp 6741 32
all 6742
imp 6743 32
= 38 1406
imp 6745 32
all 6746
imp 6747 32
* 94 6535
s 6749
= 100 6750
imp 6751 32
all 6752
imp 6753 32
v n40
* 1 6750
+ 6756 17
= 6755 6757
imp 6758 32
all 6759
imp 6760 32
imp 6761 32
imp 6754 6762
imp 6763 32
imp 6764 345
imp 6765 32
imp 6766 32
all 6767
imp 6768 32
imp 6769 32
all 6770
imp 6771 32
imp 6772 372
imp 6773 32
imp 6774 32
imp 115 6775
imp 6776 32
imp 6777 32
all 6778
imp 6779 32
imp 6780 32
all 6781
imp 6782 32
imp 1405 6783
all 6784
imp 6785 32
imp 1401 6786
imp 6787 32
imp 6788 32
imp 72 6789
imp 6790 32
imp 6791 32
all 6792
imp 6793 32
imp 6794 32
all 6795
imp 6796 32
imp 1467 6302
imp 6798 32
imp 6799 32
imp 72 6800
imp 6801 32
imp 6802 32
all 6803
imp 6804 32
imp 6805 32
all 6806
imp 6807 32
imp 6808 1520
imp 6797 6809
imp 6748 6810
all 6811
all 6812
all 6813
= 57 1577
imp 6815 32
all 6816
imp 6817 32
= 152 1577
imp 6819 32
all 6820
imp 6821 32
imp 6822 1537
imp 6818 6823
imp 6814 6824
imp 1382 6825
imp 6744 6826
imp 6736 6827
imp 6728 6828
imp 6720 6829
imp 6697 6830
imp 6670 6831
imp 6628 6832
all 6833
all 6834
all 6835
all 6836
all 6837
all 6838
* 99 2566
s 6840
= 7 6841
imp 6842 32
all 6843
imp 6844 32
* 1 6841
+ 6846 5
= 3846 6847
imp 6848 32
all 6849
imp 6850 32
imp 6851 32
imp 6845 6852
imp 6853 32
* 76 5181
s 6855
= 100 6856
imp 6857 32
all 6858
imp 6859 32
* 1 6856
+ 6861 17
= 5468 6862
imp 6863 32
all 6864
imp 6865 32
imp 6866 32
imp 6860 6867
imp 6868 32
imp 6869 6420
imp 6870 32
imp 6871 32
all 6872
imp 6873 32
imp 6874 32
all 6875
imp 6876 32
imp 6854 6877
imp 1105 6878
all 6879
all 6880
= 7 6856
imp 6882 32
all 6883
imp 6884 32
+ 6861 5
= 5468 6886
imp 6887 32
all 6888
imp 6889 32
imp 6890 32
imp 6885 6891
imp 6892 32
imp 6893 754
imp 6894 32
imp 6895 32
imp 6393 6896
imp 6897 32
imp 6898 32
all 6899
imp 6900 32
imp 6901 32
all 6902
imp 6903 32
imp 6378 6904
imp 1105 6905
all 6906
all 6907
* 553 4666
s 6909
= 100 6910
imp 6911 32
all 6912
imp 6913 32
* 1 6910
+ 6915 17
= 4673 6916
imp 6917 32
all 6918
imp 6919 32
imp 6920 32
imp 6914 6921
imp 6922 32
imp 6923 1291
imp 6924 32
imp 6925 32
all 6926
imp 6927 32
imp 6928 32
all 6929
imp 6930 32
imp 6447 1319
imp 6932 32
imp 6933 32
all 6934
imp 6935 32
imp 6936 32
all 6937
imp 6938 32
imp 6470 1347
imp 6940 32
imp 6941 32
all 6942
imp 6943 32
imp 6944 32
all 6945
imp 6946 32
imp 6493 1373
imp 6948 32
imp 6949 32
all 6950
imp 6951 32
imp 6952 32
all 6953
imp 6954 32
* 94 6755
s 6956
= 100 6957
imp 6958 32
all 6959
imp 6960 32
v n41
* 1 6957
+ 6963 17
= 6962 6964
imp 6965 32
all 6966
imp 6967 32
imp 6968 32
imp 6961 6969
imp 6970 32
imp 6971 345
imp 6972 32
imp 6973 32
all 6974
imp 6975 32
imp 6976 32
all 6977
imp 6978 32
imp 6979 372
imp 6980 32
imp 6981 32
imp 115 6982
imp 6983 32
imp 6984 32
all 6985
imp 6986 32
imp 6987 32
all 6988
imp 6989 32
imp 1405 6990
all 6991
imp 6992 32
imp 1401 6993
imp 6994 32
imp 6995 32
imp 72 6996
imp 6997 32
imp 6998 32
all 6999
imp 7000 32
imp 7001 32
all 7002
imp 7003 32
imp 1467 6566
imp 7005 32
imp 7006 32
imp 72 7007
imp 7008 32
imp 7009 32
all 7010
imp 7011 32
imp 7012 32
all 7013
imp 7014 32
imp 7015 1520
imp 7004 7016
imp 1386 7017
all 7018
all 7019
all 7020
imp 7021 1539
imp 1382 7022
imp 6955 7023
imp 6947 7024
imp 6939 7025
imp 6931 7026
imp 6908 7027
imp 6881 7028
imp 1101 7029
all 7030
all 7031
all 7032
all 7033
all 7034
all 7035
all 7036
* 99 3846
s 7038
= 7 7039
imp 7040 32
all 7041
imp 7042 32
* 1 7039
+ 7044 5
= 4018 7045
imp 7046 32
all 7047
imp 7048 32
imp 7049 32
imp 7043 7050
imp 7051 32
* 76 5468
s 7053
= 100 7054
imp 7055 32
all 7056
imp 7057 32
* 1 7054
+ 7059 17
= 5721 7060
imp 7061 32
all 7062
imp 7063 32
imp 7064 32
imp 7058 7065
imp 7066 32
imp 7067 6685
imp 7068 32
imp 7069 32
all 7070
imp 7071 32
imp 7072 32
all 7073
imp 7074 32
imp 7052 7075
imp 1105 7076
all 7077
all 7078
= 2566 702
imp 7080 32
all 7081
imp 7082 32
imp 7083 32
imp 700 7084
imp 7085 32
= 7 7054
imp 7087 32
all 7088
imp 7089 32
+ 7059 5
= 5721 7091
imp 7092 32
all 7093
imp 7094 32
imp 7095 32
imp 7090 7096
imp 7097 32
imp 7098 754
imp 7099 32
imp 7100 32
imp 6658 7101
imp 7102 32
imp 7103 32
all 7104
imp 7105 32
imp 7106 32
all 7107
imp 7108 32
imp 7086 7109
imp 1105 7110
all 7111
all 7112
* 553 4673
s 7114
= 100 7115
imp 7116 32
all 7117
imp 7118 32
* 1 7115
+ 7120 17
= 5181 7121
imp 7122 32
all 7123
imp 7124 32
imp 7125 32
imp 7119 7126
imp 7127 32
imp 7128 1291
imp 7129 32
imp 7130 32
all 7131
imp 7132 32
imp 7133 32
all 7134
imp 7135 32
imp 6712 1319
imp 7137 32
imp 7138 32
all 7139
imp 7140 32
imp 7141 32
all 7142
imp 7143 32
imp 6140 1347
imp 7145 32
imp 7146 32
all 7147
imp 7148 32
imp 7149 32
all 7150
imp 7151 32
= 2566 1363
imp 7153 32
all 7154
imp 7155 32
imp 7156 32
imp 1361 7157
imp 7158 32
imp 7159 1373
imp 7160 32
imp 7161 32
all 7162
imp 7163 32
imp 7164 32
all 7165
imp 7166 32
* 94 6962
s 7168
= 100 7169
imp 7170 32
all 7171
imp 7172 32
v n42
* 1 7169
+ 7175 17
= 7174 7176
imp 7177 32
all 7178
imp 7179 32
imp 7180 32
imp 7173 7181
imp 7182 32
imp 7183 345
imp 7184 32
imp 7185 32
all 7186
imp 7187 32
imp 7188 32
all 7189
imp 7190 32
imp 7191 372
imp 7192 32
imp 7193 32
imp 115 7194
imp 7195 32
imp 7196 32
all 7197
imp 7198 32
imp 7199 32
all 7200
imp 7201 32
imp 1405 7202
all 7203
imp 7204 32
imp 1401 7205
imp 7206 32
imp 7207 32
imp 72 7208
imp 7209 32
imp 7210 32
all 7211
imp 7212 32
imp 7213 32
all 7214
imp 7215 32
imp 1467 6786
imp 7217 32
imp 7218 32
imp 72 7219
imp 7220 32
imp 7221 32
all 7222
imp 7223 32
imp 7224 32
all 7225
imp 7226 32
imp 7227 1520
imp 7216 7228
imp 1386 7229
all 7230
all 7231
all 7232
imp 7233 1539
imp 1382 7234
imp 7167 7235
imp 7152 7236
imp 7144 7237
imp 7136 7238
imp 7113 7239
imp 7079 7240
imp 1101 7241
all 7242
all 7243
all 7244
all 7245
all 7246
all 7247
all 7248
all 7249
* 99 4018
s 7251
= 7 7252
imp 7253 32
all 7254
imp 7255 32
* 1 7252
+ 7257 5
= 4722 7258
imp 7259 32
all 7260
imp 7261 32
imp 7262 32
imp 7256 7263
imp 7264 32
* 76 5721
s 7266
= 100 7267
imp 7268 32
all 7269
imp 7270 32
* 1 7267
+ 7272 17
= 5973 7273
imp 7274 32
all 7275
imp 7276 32
imp 7277 32
imp 7271 7278
imp 7279 32
imp 7280 6896
imp 7281 32
imp 7282 32
all 7283
imp 7284 32
imp 7285 32
all 7286
imp 7287 32
imp 7265 7288
imp 1105 7289
all 7290
all 7291
= 7 7267
imp 7293 32
all 7294
imp 7295 32
+ 7272 5
= 5973 7297
imp 7298 32
all 7299
imp 7300 32
imp 7301 32
imp 7296 7302
imp 7303 32
imp 7304 754
imp 7305 32
imp 7306 32
imp 6869 7307
imp 7308 32
imp 7309 32
all 7310
imp 7311 32
imp 7312 32
all 7313
imp 7314 32
imp 709 7315
imp 1105 7316
all 7317
all 7318
* 553 5181
s 7320
= 100 7321
imp 7322 32
all 7323
imp 7324 32
* 1 7321
+ 7326 17
= 5468 7327
imp 7328 32
all 7329
imp 7330 32
imp 7331 32
imp 7325 7332
imp 7333 32
imp 7334 1291
imp 7335 32
imp 7336 32
all 7337
imp 7338 32
imp 7339 32
all 7340
imp 7341 32
imp 6923 1319
imp 7343 32
imp 7344 32
all 7345
imp 7346 32
imp 7347 32
all 7348
imp 7349 32
imp 6447 1347
imp 7351 32
imp 7352 32
all 7353
imp 7354 32
imp 7355 32
all 7356
imp 7357 32
* 94 7174
s 7359
= 100 7360
imp 7361 32
all 7362
imp 7363 32
v n43
* 1 7360
+ 7366 17
= 7365 7367
imp 7368 32
all 7369
imp 7370 32
imp 7371 32
imp 7364 7372
imp 7373 32
imp 7374 345
imp 7375 32
imp 7376 32
all 7377
imp 7378 32
imp 7379 32
all 7380
imp 7381 32
imp 7382 372
imp 7383 32
imp 7384 32
imp 115 7385
imp 7386 32
imp 7387 32
all 7388
imp 7389 32
imp 7390 32
all 7391
imp 7392 32
imp 1405 7393
all 7394
imp 7395 32
imp 1401 7396
imp 7397 32
imp 7398 32
imp 72 7399
imp 7400 32
imp 7401 32
all 7402
imp 7403 32
imp 7404 32
all 7405
imp 7406 32
imp 1467 6993
imp 7408 32
imp 7409 32
imp 72 7410
imp 7411 32
imp 7412 32
all 7413
imp 7414 32
imp 7415 32
all 7416
imp 7417 32
imp 7418 1520
imp 7407 7419
imp 1386 7420
all 7421
all 7422
all 7423
imp 7424 1539
imp 1382 7425
imp 1381 7426
imp 7358 7427
imp 7350 7428
imp 7342 7429
imp 7319 7430
imp 7292 7431
imp 1101 7432
all 7433
all 7434
all 7435
all 7436
all 7437
all 7438
all 7439
all 7440
all 7441
= 4666 1113
imp 7443 32
all 7444
imp 7445 32
imp 7446 32
imp 1111 7447
imp 7448 32
* 76 5973
s 7450
= 100 7451
imp 7452 32
all 7453
imp 7454 32
* 1 7451
+ 7456 17
= 6271 7457
imp 7458 32
all 7459
imp 7460 32
imp 7461 32
imp 7455 7462
imp 7463 32
imp 7464 7101
imp 7465 32
imp 7466 32
all 7467
imp 7468 32
imp 7469 32
all 7470
imp 7471 32
imp 7449 7472
imp 1105 7473
all 7474
all 7475
= 7 7451
imp 7477 32
all 7478
imp 7479 32
+ 7456 5
= 6271 7481
imp 7482 32
all 7483
imp 7484 32
imp 7485 32
imp 7480 7486
imp 7487 32
imp 7488 754
imp 7489 32
imp 7490 32
imp 7067 7491
imp 7492 32
imp 7493 32
all 7494
imp 7495 32
imp 7496 32
all 7497
imp 7498 32
imp 709 7499
imp 1105 7500
all 7501
all 7502
* 553 5468
s 7504
= 100 7505
imp 7506 32
all 7507
imp 7508 32
* 1 7505
+ 7510 17
= 5721 7511
imp 7512 32
all 7513
imp 7514 32
imp 7515 32
imp 7509 7516
imp 7517 32
imp 7518 1291
imp 7519 32
imp 7520 32
all 7521
imp 7522 32
imp 7523 32
all 7524
imp 7525 32
imp 7128 1319
imp 7527 32
imp 7528 32
all 7529
imp 7530 32
imp 7531 32
all 7532
imp 7533 32
= 4666 1335
imp 7535 32
all 7536
imp 7537 32
imp 7538 32
imp 1333 7539
imp 7540 32
imp 7541 1347
imp 7542 32
imp 7543 32
all 7544
imp 7545 32
imp 7546 32
all 7547
imp 7548 32
* 94 7365
s 7550
= 100 7551
imp 7552 32
all 7553
imp 7554 32
v n44
* 1 7551
+ 7557 17
= 7556 7558
imp 7559 32
all 7560
imp 7561 32
imp 7562 32
imp 7555 7563
imp 7564 32
imp 7565 345
imp 7566 32
imp 7567 32
all 7568
imp 7569 32
imp 7570 32
all 7571
imp 7572 32
imp 7573 372
imp 7574 32
imp 7575 32
imp 115 7576
imp 7577 32
imp 7578 32
all 7579
imp 7580 32
imp 7581 32
all 7582
imp 7583 32
imp 1405 7584
all 7585
imp 7586 32
imp 1401 7587
imp 7588 32
imp 7589 32
imp 72 7590
imp 7591 32
imp 7592 32
all 7593
imp 7594 32
imp 7595 32
all 7596
imp 7597 32
imp 1467 7205
imp 7599 32
imp 7600 32
imp 72 7601
imp 7602 32
imp 7603 32
all 7604
imp 7605 32
imp 7606 32
all 7607
imp 7608 32
imp 7609 1520
imp 7598 7610
imp 1386 7611
all 7612
all 7613
all 7614
imp 7615 1539
imp 1382 7616
imp 1381 7617
imp 7549 7618
imp 7534 7619
imp 7526 7620
imp 7503 7621
imp 7476 7622
imp 1101 7623
all 7624
all 7625
all 7626
all 7627
all 7628
all 7629
all 7630
all 7631
all 7632
all 7633
* 76 6271
s 7635
= 100 7636
imp 7637 32
all 7638
imp 7639 32
* 1 7636
+ 7641 17
= 6535 7642
imp 7643 32
all 7644
imp 7645 32
imp 7646 32
imp 7640 7647
imp 7648 32
imp 7649 7307
imp 7650 32
imp 7651 32
all 7652
imp 7653 32
imp 7654 32
all 7655
imp 7656 32
imp 1120 7657
imp 1105 7658
all 7659
all 7660
= 7 7636
imp 7662 32
all 7663
imp 7664 32
+ 7641 5
= 6535 7666
imp 7667 32
all 7668
imp 7669 32
imp 7670 32
imp 7665 7671
imp 7672 32
imp 7673 754
imp 7674 32
imp 7675 32
imp 7280 7676
imp 7677 32
imp 7678 32
all 7679
imp 7680 32
imp 7681 32
all 7682
imp 7683 32
imp 709 7684
imp 1105 7685
all 7686
all 7687
* 553 5721
s 7689
= 100 7690
imp 7691 32
all 7692
imp 7693 32
* 1 7690
+ 7695 17
= 5973 7696
imp 7697 32
all 7698
imp 7699 32
imp 7700 32
imp 7694 7701
imp 7702 32
imp 7703 1291
imp 7704 32
imp 7705 32
all 7706
imp 7707 32
imp 7708 32
all 7709
imp 7710 32
imp 7334 1319
imp 7712 32
imp 7713 32
all 7714
imp 7715 32
imp 7716 32
all 7717
imp 7718 32
* 94 7556
s 7720
= 100 7721
imp 7722 32
all 7723
imp 7724 32
v n45
* 1 7721
+ 7727 17
= 7726 7728
imp 7729 32
all 7730
imp 7731 32
imp 7732 32
imp 7725 7733
imp 7734 32
imp 7735 345
imp 7736 32
imp 7737 32
all 7738
imp 7739 32
imp 7740 32
all 7741
imp 7742 32
imp 7743 372
imp 7744 32
imp 7745 32
imp 115 7746
imp 7747 32
imp 7748 32
all 7749
imp 7750 32
imp 7751 32
all 7752
imp 7753 32
imp 1405 7754
all 7755
imp 7756 32
imp 1401 7757
imp 7758 32
imp 7759 32
imp 72 7760
imp 7761 32
imp 7762 32
all 7763
imp 7764 32
imp 7765 32
all 7766
imp 7767 32
imp 1467 7396
imp 7769 32
imp 7770 32
imp 72 7771
imp 7772 32
imp 7773 32
all 7774
imp 7775 32
imp 7776 32
all 7777
imp 7778 32
imp 7779 1520
imp 7768 7780
imp 1386 7781
all 7782
all 7783
all 7784
imp 7785 1539
imp 1382 7786
imp 1381 7787
imp 1355 7788
imp 7719 7789
imp 7711 7790
imp 7688 7791
imp 7661 7792
imp 1101 7793
all 7794
all 7795
all 7796
all 7797
all 7798
all 7799
all 7800
all 7801
all 7802
all 7803
all 7804
* 76 6535
s 7806
= 100 7807
imp 7808 32
all 7809
imp 7810 32
* 1 7807
+ 7812 17
= 6755 7813
imp 7814 32
all 7815
imp 7816 32
imp 7817 32
imp 7811 7818
imp 7819 32
= 6271 801
imp 7821 32
all 7822
imp 7823 32
imp 7824 32
imp 800 7825
imp 7826 32
imp 7827 754
imp 7828 32
imp 7829 32
imp 7820 7830
imp 7831 32
imp 7832 32
all 7833
imp 7834 32
imp 7835 32
all 7836
imp 7837 32
imp 1120 7838
imp 1105 7839
all 7840
all 7841
= 6271 718
imp 7843 32
all 7844
imp 7845 32
imp 7846 32
imp 716 7847
imp 7848 32
= 7 7807
imp 7850 32
all 7851
imp 7852 32
+ 7812 5
= 6755 7854
imp 7855 32
all 7856
imp 7857 32
imp 7858 32
imp 7853 7859
imp 7860 32
imp 7861 754
imp 7862 32
imp 7863 32
imp 7849 7864
imp 7865 32
imp 7866 32
all 7867
imp 7868 32
imp 7869 32
all 7870
imp 7871 32
imp 709 7872
imp 1105 7873
all 7874
all 7875
* 553 5973
s 7877
= 100 7878
imp 7879 32
all 7880
imp 7881 32
* 1 7878
+ 7883 17
= 6271 7884
imp 7885 32
all 7886
imp 7887 32
imp 7888 32
imp 7882 7889
imp 7890 32
imp 7891 1291
imp 7892 32
imp 7893 32
all 7894
imp 7895 32
imp 7896 32
all 7897
imp 7898 32
= 5721 1307
imp 7900 32
all 7901
imp 7902 32
imp 7903 32
imp 1305 7904
imp 7905 32
imp 7906 1319
imp 7907 32
imp 7908 32
all 7909
imp 7910 32
imp 7911 32
all 7912
imp 7913 32
* 94 7726
s 7915
= 100 7916
imp 7917 32
all 7918
imp 7919 32
v n46
* 1 7916
+ 7922 17
= 7921 7923
imp 7924 32
all 7925
imp 7926 32
imp 7927 32
imp 7920 7928
imp 7929 32
imp 7930 345
imp 7931 32
imp 7932 32
all 7933
imp 7934 32
imp 7935 32
all 7936
imp 7937 32
imp 7938 372
imp 7939 32
imp 7940 32
imp 115 7941
imp 7942 32
imp 7943 32
all 7944
imp 7945 32
imp 7946 32
all 7947
imp 7948 32
imp 1405 7949
all 7950
imp 7951 32
imp 1401 7952
imp 7953 32
imp 7954 32
imp 72 7955
imp 7956 32
imp 7957 32
all 7958
imp 7959 32
imp 7960 32
all 7961
imp 7962 32
= 7556 1477
imp 7964 32
all 7965
imp 7966 32
imp 7967 32
imp 1474 7968
imp 7969 32
imp 7970 345
imp 7971 32
imp 7972 32
all 7973
imp 7974 32
imp 7975 32
all 7976
imp 7977 32
imp 7978 372
imp 7979 32
imp 7980 32
imp 115 7981
imp 7982 32
imp 7983 32
all 7984
imp 7985 32
imp 7986 32
all 7987
imp 7988 32
imp 1405 7989
all 7990
imp 7991 32
imp 1467 7992
imp 7993 32
imp 7994 32
imp 72 7995
imp 7996 32
imp 7997 32
all 7998
imp 7999 32
imp 8000 32
all 8001
imp 8002 32
imp 8003 1520
imp 7963 8004
imp 1386 8005
all 8006
all 8007
all 8008
imp 8009 1539
imp 1382 8010
imp 1381 8011
imp 1355 8012
imp 7914 8013
imp 7899 8014
imp 7876 8015
imp 7842 8016
imp 1101 8017
all 8018
all 8019
all 8020
all 8021
all 8022
all 8023
all 8024
all 8025
all 8026
all 8027
all 8028
all 8029
* 76 6755
s 8031
= 100 8032
imp 8033 32
all 8034
imp 8035 32
* 1 8032
+ 8037 17
= 6962 8038
imp 8039 32
all 8040
imp 8041 32
imp 8042 32
imp 8036 8043
imp 8044 32
imp 8045 811
imp 8046 32
imp 8047 32
all 8048
imp 8049 32
imp 8050 32
all 8051
imp 8052 32
imp 1120 8053
imp 1105 8054
all 8055
all 8056
= 7 8032
imp 8058 32
all 8059
imp 8060 32
+ 8037 5
= 6962 8062
imp 8063 32
all 8064
imp 8065 32
imp 8066 32
imp 8061 8067
imp 8068 32
imp 8069 754
imp 8070 32
imp 8071 32
imp 725 8072
imp 8073 32
imp 8074 32
all 8075
imp 8076 32
imp 8077 32
all 8078
imp 8079 32
imp 709 8080
imp 1105 8081
all 8082
all 8083
* 553 6271
s 8085
= 100 8086
imp 8087 32
all 8088
imp 8089 32
* 1 8086
+ 8091 17
= 6535 8092
imp 8093 32
all 8094
imp 8095 32
imp 8096 32
imp 8090 8097
imp 8098 32
imp 8099 1291
imp 8100 32
imp 8101 32
all 8102
imp 8103 32
imp 8104 32
all 8105
imp 8106 32
* 94 7921
s 8108
= 100 8109
imp 8110 32
all 8111
imp 8112 32
v n47
* 1 8109
+ 8115 17
= 8114 8116
imp 8117 32
all 8118
imp 8119 32
imp 8120 32
imp 8113 8121
imp 8122 32
imp 8123 345
imp 8124 32
imp 8125 32
all 8126
imp 8127 32
imp 8128 32
all 8129
imp 8130 32
imp 8131 372
imp 8132 32
imp 8133 32
imp 115 8134
imp 8135 32
imp 8136 32
all 8137
imp 8138 32
imp 8139 32
all 8140
imp 8141 32
imp 1405 8142
all 8143
imp 8144 32
imp 1401 8145
imp 8146 32
imp 8147 32
imp 72 8148
imp 8149 32
imp 8150 32
all 8151
imp 8152 32
imp 8153 32
all 8154
imp 8155 32
imp 8156 1521
imp 1386 8157
all 8158
all 8159
all 8160
imp 8161 1539
imp 1382 8162
imp 1381 8163
imp 1355 8164
imp 1327 8165
imp 8107 8166
imp 8084 8167
imp 8057 8168
imp 1101 8169
all 8170
all 8171
all 8172
all 8173
all 8174
all 8175
all 8176
all 8177
all 8178
all 8179
all 8180
all 8181
all 8182
= 7174 1128
imp 8184 32
all 8185
imp 8186 32
imp 8187 32
imp 1126 8188
imp 8189 32
imp 8190 811
imp 8191 32
imp 8192 32
all 8193
imp 8194 32
imp 8195 32
all 8196
imp 8197 32
imp 1120 8198
imp 1105 8199
all 8200
all 8201
= 7174 1152
imp 8203 32
all 8204
imp 8205 32
imp 8206 32
imp 1151 8207
imp 8208 32
imp 8209 754
imp 8210 32
imp 8211 32
imp 725 8212
imp 8213 32
imp 8214 32
all 8215
imp 8216 32
imp 8217 32
all 8218
imp 8219 32
imp 709 8220
imp 1105 8221
all 8222
all 8223
= 6755 1182
imp 8225 32
all 8226
imp 8227 32
imp 8228 32
imp 1180 8229
imp 8230 32
imp 8231 1291
imp 8232 32
imp 8233 32
all 8234
imp 8235 32
imp 8236 32
all 8237
imp 8238 32
v n48
= 8240 1415
imp 8241 32
all 8242
imp 8243 32
imp 8244 32
imp 1412 8245
imp 8246 32
imp 8247 345
imp 8248 32
imp 8249 32
all 8250
imp 8251 32
imp 8252 32
all 8253
imp 8254 32
imp 8255 372
imp 8256 32
imp 8257 32
imp 115 8258
imp 8259 32
imp 8260 32
all 8261
imp 8262 32
imp 8263 32
all 8264
imp 8265 32
imp 1405 8266
all 8267
imp 8268 32
imp 1401 8269
imp 8270 32
imp 8271 32
imp 72 8272
imp 8273 32
imp 8274 32
all 8275
imp 8276 32
imp 8277 32
all 8278
imp 8279 32
imp 8280 1521
imp 1386 8281
all 8282
all 8283
all 8284
imp 8285 1539
imp 1382 8286
imp 1381 8287
imp 1355 8288
imp 1327 8289
imp 8239 8290
imp 8224 8291
imp 8202 8292
imp 1101 8293
all 8294
all 8295
all 8296
all 8297
all 8298
all 8299
all 8300
all 8301
all 8302
all 8303
all 8304
all 8305
all 8306
all 8307
mp 1564 2637 2637
spec 1563 1577 8309
spec 8308 850 8310
spec 8183 444 8311
spec 8030 911 8312
spec 7805 165 8313
spec 7634 710 8314
spec 7442 209 8315
spec 7250 442 8316
spec 7037 421 8317
spec 6839 149 8318
spec 6624 123 8319
spec 6359 56 8320
spec 6052 281 8321
spec 5799 75 8322
spec 5545 17 8323
spec 5292 1 8324
= 152 151
imp 8326 32
all 8327
imp 8328 32
= 152 5
imp 8330 32
all 8331
imp 8332 32
imp 8333 8333
imp 8329 8334
= 152 17
imp 8336 32
all 8337
imp 8338 32
imp 46 8333
imp 8339 8340
all 8341
spec 54 151 2637
spec 8342 151 8343
spec 8335 421 8344
spec 35 151 2637
mp 8329 8345 8346
mp 4661 8347 2637
mp 4661 8325 8348
mp 4970 8349 2637
mp 4916 8350 2637
mp 4856 8351 2637
mp 4828 8352 2637
mp 4800 8353 2637
mp 3744 8354 2637
refl 56
law 8356
mp 4774 8355 8357
mp 4773 8358 2637
mp 3711 8359 2637
mp 4661 8360 2637
mp 4186 4657 8361
intro 8362
imp 843 3586
all 8364
imp 8365 32
imp 839 8366
imp 8367 32
imp 8368 32
imp 72 8369
imp 8370 32
imp 8371 32
all 8372
imp 8373 32
imp 8374 32
all 8375
imp 8376 32
= 1191 826
imp 8378 32
all 8379
imp 8380 32
+ 831 147
= 17 8382
imp 8383 32
all 8384
imp 8385 32
imp 8386 32
imp 8381 8387
imp 8388 32
* 94 2446
s 8390
= 100 8391
imp 8392 32
all 8393
imp 8394 32
* 1 8391
+ 8396 17
= 2566 8397
imp 8398 32
all 8399
imp 8400 32
imp 8401 32
imp 8395 8402
imp 8403 32
imp 8404 3567
imp 8405 32
imp 8406 32
all 8407
imp 8408 32
imp 8409 32
all 8410
imp 8411 32
imp 8412 372
imp 8413 32
imp 8414 32
imp 115 8415
imp 8416 32
imp 8417 32
all 8418
imp 8419 32
imp 8420 32
all 8421
imp 8422 32
imp 843 8423
all 8424
imp 8425 32
imp 8389 8426
imp 8427 32
imp 8428 32
imp 72 8429
imp 8430 32
imp 8431 32
all 8432
imp 8433 32
imp 8434 32
all 8435
imp 8436 32
= 135 826
imp 8438 32
all 8439
imp 8440 32
+ 831 133
= 17 8442
imp 8443 32
all 8444
imp 8445 32
imp 8446 32
imp 8441 8447
imp 8448 32
* 94 3846
s 8450
= 100 8451
imp 8452 32
all 8453
imp 8454 32
* 1 8451
+ 8456 17
= 4018 8457
imp 8458 32
all 8459
imp 8460 32
imp 8461 32
imp 8455 8462
imp 8463 32
imp 8464 3567
imp 8465 32
imp 8466 32
all 8467
imp 8468 32
imp 8469 32
all 8470
imp 8471 32
imp 8472 372
imp 8473 32
imp 8474 32
imp 115 8475
imp 8476 32
imp 8477 32
all 8478
imp 8479 32
imp 8480 32
all 8481
imp 8482 32
imp 843 8483
all 8484
imp 8485 32
imp 8449 8486
imp 8487 32
imp 8488 32
imp 72 8489
imp 8490 32
imp 8491 32
all 8492
imp 8493 32
imp 8494 32
all 8495
imp 8496 32
= 2316 826
imp 8498 32
all 8499
imp 8500 32
+ 831 116
= 17 8502
imp 8503 32
all 8504
imp 8505 32
imp 8506 32
imp 8501 8507
imp 8508 32
imp 4731 3905
imp 8510 32
imp 8511 32
all 8512
imp 8513 32
imp 8514 32
all 8515
imp 8516 32
imp 8517 372
imp 8518 32
imp 8519 32
imp 115 8520
imp 8521 32
imp 8522 32
all 8523
imp 8524 32
imp 8525 32
all 8526
imp 8527 32
imp 843 8528
all 8529
imp 8530 32
imp 8509 8531
imp 8532 32
imp 8533 32
imp 72 8534
imp 8535 32
imp 8536 32
all 8537
imp 8538 32
imp 8539 32
all 8540
imp 8541 32
= 1686 826
imp 8543 32
all 8544
imp 8545 32
+ 831 543
= 17 8547
imp 8548 32
all 8549
imp 8550 32
imp 8551 32
imp 8546 8552
imp 8553 32
* 94 2566
s 8555
= 100 8556
imp 8557 32
all 8558
imp 8559 32
* 1 8556
+ 8561 17
= 3846 8562
imp 8563 32
all 8564
imp 8565 32
imp 8566 32
imp 8560 8567
imp 8568 32
imp 8569 3905
imp 8570 32
imp 8571 32
all 8572
imp 8573 32
imp 8574 32
all 8575
imp 8576 32
imp 8577 372
imp 8578 32
imp 8579 32
imp 115 8580
imp 8581 32
imp 8582 32
all 8583
imp 8584 32
imp 8585 32
all 8586
imp 8587 32
imp 843 8588
all 8589
imp 8590 32
imp 8554 8591
imp 8592 32
imp 8593 32
imp 72 8594
imp 8595 32
imp 8596 32
all 8597
imp 8598 32
imp 8599 32
all 8600
imp 8601 32
= 554 826
imp 8603 32
all 8604
imp 8605 32
+ 831 410
= 17 8607
imp 8608 32
all 8609
imp 8610 32
imp 8611 32
imp 8606 8612
imp 8613 32
imp 2455 3905
imp 8615 32
imp 8616 32
all 8617
imp 8618 32
imp 8619 32
all 8620
imp 8621 32
imp 8622 372
imp 8623 32
imp 8624 32
imp 115 8625
imp 8626 32
imp 8627 32
all 8628
imp 8629 32
imp 8630 32
all 8631
imp 8632 32
imp 843 8633
all 8634
imp 8635 32
imp 8614 8636
imp 8637 32
imp 8638 32
imp 72 8639
imp 8640 32
imp 8641 32
all 8642
imp 8643 32
imp 8644 32
all 8645
imp 8646 32
imp 1025 3927
imp 8648 32
imp 8649 32
imp 72 8650
imp 8651 32
imp 8652 32
all 8653
imp 8654 32
imp 8655 32
all 8656
imp 8657 32
= 4524 4229
imp 8658 8659
imp 8647 8660
imp 8602 8661
imp 8542 8662
imp 5088 8663
imp 5034 8664
imp 3947 8665
= 432 826
imp 8667 32
all 8668
imp 8669 32
+ 831 123
= 17 8671
imp 8672 32
all 8673
imp 8674 32
imp 8675 32
imp 8670 8676
imp 8677 32
imp 5238 4077
imp 8679 32
imp 8680 32
all 8681
imp 8682 32
imp 8683 32
all 8684
imp 8685 32
imp 8686 372
imp 8687 32
imp 8688 32
imp 115 8689
imp 8690 32
imp 8691 32
all 8692
imp 8693 32
imp 8694 32
all 8695
imp 8696 32
imp 843 8697
all 8698
imp 8699 32
imp 8678 8700
imp 8701 32
imp 8702 32
imp 72 8703
imp 8704 32
imp 8705 32
all 8706
imp 8707 32
imp 8708 32
all 8709
imp 8710 32
imp 8464 4077
imp 8712 32
imp 8713 32
all 8714
imp 8715 32
imp 8716 32
all 8717
imp 8718 32
imp 8719 372
imp 8720 32
imp 8721 32
imp 115 8722
imp 8723 32
imp 8724 32
all 8725
imp 8726 32
imp 8727 32
all 8728
imp 8729 32
imp 843 8730
all 8731
imp 8732 32
imp 8449 8733
imp 8734 32
imp 8735 32
imp 72 8736
imp 8737 32
imp 8738 32
all 8739
imp 8740 32
imp 8741 32
all 8742
imp 8743 32
imp 8404 4077
imp 8745 32
imp 8746 32
all 8747
imp 8748 32
imp 8749 32
all 8750
imp 8751 32
imp 8752 372
imp 8753 32
imp 8754 32
imp 115 8755
imp 8756 32
imp 8757 32
all 8758
imp 8759 32
imp 8760 32
all 8761
imp 8762 32
imp 843 8763
all 8764
imp 8765 32
imp 965 8766
imp 8767 32
imp 8768 32
imp 72 8769
imp 8770 32
imp 8771 32
all 8772
imp 8773 32
imp 8774 32
all 8775
imp 8776 32
imp 843 4096
all 8778
imp 8779 32
imp 1025 8780
imp 8781 32
imp 8782 32
imp 72 8783
imp 8784 32
imp 8785 32
all 8786
imp 8787 32
imp 8788 32
all 8789
imp 8790 32
+ 4180 0
= 4536 8792
imp 8791 8793
imp 8777 8794
imp 8744 8795
imp 8711 8796
imp 5365 8797
imp 5338 8798
imp 5389 8799
all 8800
= 1894 826
imp 8802 32
all 8803
imp 8804 32
+ 831 149
= 17 8806
imp 8807 32
all 8808
imp 8809 32
imp 8810 32
imp 8805 8811
imp 8812 32
+ 2837 1
= 8814 93
imp 8815 32
all 8816
imp 8817 32
imp 8818 140
= 142 1468
imp 8820 32
all 8821
imp 8822 32
= 148 1413
= 100 4722
imp 8825 32
all 8826
imp 8827 32
imp 8828 204
all 8829
all 8830
s 3846
* 8832 5
s 8833
= 208 8834
imp 8835 32
all 8836
imp 8837 32
* 1 8834
+ 8839 93
= 17 8840
imp 8841 32
all 8842
imp 8843 32
imp 8844 32
imp 8838 8845
imp 8846 32
imp 8847 32
imp 8831 8848
imp 8849 32
imp 8850 32
imp 164 8851
imp 8852 32
imp 8853 32
all 8854
imp 8855 32
imp 8856 32
all 8857
imp 8858 32
imp 8859 319
imp 8860 32
imp 8861 32
imp 8824 8862
imp 8863 32
imp 8864 32
all 8865
imp 8866 32
imp 8867 32
all 8868
imp 8869 32
imp 8870 32
all 8871
imp 8872 32
imp 8873 32
all 8874
imp 8875 32
imp 8823 8876
imp 8877 32
imp 8819 8878
imp 8879 32
imp 8880 342
imp 8881 32
imp 8882 32
imp 4682 8883
imp 8884 32
imp 8885 32
all 8886
imp 8887 32
imp 8888 32
all 8889
imp 8890 32
imp 8891 372
imp 8892 32
imp 8893 32
imp 115 8894
imp 8895 32
imp 8896 32
all 8897
imp 8898 32
imp 8899 32
all 8900
imp 8901 32
imp 843 8902
all 8903
imp 8904 32
imp 8813 8905
imp 8906 32
imp 8907 32
imp 72 8908
imp 8909 32
imp 8910 32
all 8911
imp 8912 32
imp 8913 32
all 8914
imp 8915 32
imp 4731 8883
imp 8917 32
imp 8918 32
all 8919
imp 8920 32
imp 8921 32
all 8922
imp 8923 32
imp 8924 372
imp 8925 32
imp 8926 32
imp 115 8927
imp 8928 32
imp 8929 32
all 8930
imp 8931 32
imp 8932 32
all 8933
imp 8934 32
imp 843 8935
all 8936
imp 8937 32
imp 904 8938
imp 8939 32
imp 8940 32
imp 72 8941
imp 8942 32
imp 8943 32
all 8944
imp 8945 32
imp 8946 32
all 8947
imp 8948 32
imp 8569 8883
imp 8950 32
imp 8951 32
all 8952
imp 8953 32
imp 8954 32
all 8955
imp 8956 32
imp 8957 372
imp 8958 32
imp 8959 32
imp 115 8960
imp 8961 32
imp 8962 32
all 8963
imp 8964 32
imp 8965 32
all 8966
imp 8967 32
imp 843 8968
all 8969
imp 8970 32
imp 965 8971
imp 8972 32
imp 8973 32
imp 72 8974
imp 8975 32
imp 8976 32
all 8977
imp 8978 32
imp 8979 32
all 8980
imp 8981 32
imp 2455 8883
imp 8983 32
imp 8984 32
all 8985
imp 8986 32
imp 8987 32
all 8988
imp 8989 32
imp 8990 372
imp 8991 32
imp 8992 32
imp 115 8993
imp 8994 32
imp 8995 32
all 8996
imp 8997 32
imp 8998 32
all 8999
imp 9000 32
imp 843 9001
all 9002
imp 9003 32
imp 1025 9004
imp 9005 32
imp 9006 32
imp 72 9007
imp 9008 32
imp 9009 32
all 9010
imp 9011 32
imp 9012 32
all 9013
imp 9014 32
+ 133 1
= 9016 1074
imp 9015 9017
imp 8982 9018
imp 8949 9019
imp 8916 9020
imp 5618 9021
imp 5591 9022
imp 5642 9023
all 9024
all 9025
+ 3008 1
= 9027 93
imp 9028 32
all 9029
imp 9030 32
imp 9031 140
= 142 1475
imp 9033 32
all 9034
imp 9035 32
= 148 2446
= 100 4666
imp 9038 32
all 9039
imp 9040 32
imp 9041 204
all 9042
all 9043
s 4018
* 9045 5
s 9046
= 208 9047
imp 9048 32
all 9049
imp 9050 32
* 1 9047
+ 9052 93
= 17 9053
imp 9054 32
all 9055
imp 9056 32
imp 9057 32
imp 9051 9058
imp 9059 32
imp 9060 32
imp 9044 9061
imp 9062 32
imp 9063 32
imp 164 9064
imp 9065 32
imp 9066 32
all 9067
imp 9068 32
imp 9069 32
all 9070
imp 9071 32
imp 9072 319
imp 9073 32
imp 9074 32
imp 9037 9075
imp 9076 32
imp 9077 32
all 9078
imp 9079 32
imp 9080 32
all 9081
imp 9082 32
imp 9083 32
all 9084
imp 9085 32
imp 9086 32
all 9087
imp 9088 32
imp 9036 9089
imp 9090 32
imp 9032 9091
imp 9092 32
imp 9093 342
imp 9094 32
imp 9095 32
imp 5190 9096
imp 9097 32
imp 9098 32
all 9099
imp 9100 32
imp 9101 32
all 9102
imp 9103 32
imp 9104 372
imp 9105 32
imp 9106 32
imp 115 9107
imp 9108 32
imp 9109 32
all 9110
imp 9111 32
imp 9112 32
all 9113
imp 9114 32
imp 843 9115
all 9116
imp 9117 32
imp 839 9118
imp 9119 32
imp 9120 32
imp 72 9121
imp 9122 32
imp 9123 32
all 9124
imp 9125 32
imp 9126 32
all 9127
imp 9128 32
imp 5238 9096
imp 9130 32
imp 9131 32
all 9132
imp 9133 32
imp 9134 32
all 9135
imp 9136 32
imp 9137 372
imp 9138 32
imp 9139 32
imp 115 9140
imp 9141 32
imp 9142 32
all 9143
imp 9144 32
imp 9145 32
all 9146
imp 9147 32
imp 843 9148
all 9149
imp 9150 32
imp 904 9151
imp 9152 32
imp 9153 32
imp 72 9154
imp 9155 32
imp 9156 32
all 9157
imp 9158 32
imp 9159 32
all 9160
imp 9161 32
imp 8464 9096
imp 9163 32
imp 9164 32
all 9165
imp 9166 32
imp 9167 32
all 9168
imp 9169 32
imp 9170 372
imp 9171 32
imp 9172 32
imp 115 9173
imp 9174 32
imp 9175 32
all 9176
imp 9177 32
imp 9178 32
all 9179
imp 9180 32
imp 843 9181
all 9182
imp 9183 32
imp 965 9184
imp 9185 32
imp 9186 32
imp 72 9187
imp 9188 32
imp 9189 32
all 9190
imp 9191 32
imp 9192 32
all 9193
imp 9194 32
imp 8404 9096
imp 9196 32
imp 9197 32
all 9198
imp 9199 32
imp 9200 32
all 9201
imp 9202 32
imp 9203 372
imp 9204 32
imp 9205 32
imp 115 9206
imp 9207 32
imp 9208 32
all 9209
imp 9210 32
imp 9211 32
all 9212
imp 9213 32
imp 843 9214
all 9215
imp 9216 32
imp 1025 9217
imp 9218 32
imp 9219 32
imp 72 9220
imp 9221 32
imp 9222 32
all 9223
imp 9224 32
imp 9225 32
all 9226
imp 9227 32
imp 9228 1075
imp 9195 9229
imp 9162 9230
imp 9129 9231
imp 5872 9232
imp 5845 9233
imp 5896 9234
all 9235
all 9236
all 9237
imp 5477 503
imp 9239 32
imp 9240 32
all 9241
imp 9242 32
imp 9243 32
all 9244
imp 9245 32
imp 9246 372
imp 9247 32
imp 9248 32
imp 115 9249
imp 9250 32
imp 9251 32
all 9252
imp 9253 32
imp 9254 32
all 9255
imp 9256 32
imp 843 9257
all 9258
imp 9259 32
imp 839 9260
imp 9261 32
imp 9262 32
imp 72 9263
imp 9264 32
imp 9265 32
all 9266
imp 9267 32
imp 9268 32
all 9269
imp 9270 32
imp 4682 503
imp 9272 32
imp 9273 32
all 9274
imp 9275 32
imp 9276 32
all 9277
imp 9278 32
imp 9279 372
imp 9280 32
imp 9281 32
imp 115 9282
imp 9283 32
imp 9284 32
all 9285
imp 9286 32
imp 9287 32
all 9288
imp 9289 32
imp 843 9290
all 9291
imp 9292 32
imp 904 9293
imp 9294 32
imp 9295 32
imp 72 9296
imp 9297 32
imp 9298 32
all 9299
imp 9300 32
imp 9301 32
all 9302
imp 9303 32
imp 4731 503
imp 9305 32
imp 9306 32
all 9307
imp 9308 32
imp 9309 32
all 9310
imp 9311 32
imp 9312 372
imp 9313 32
imp 9314 32
imp 115 9315
imp 9316 32
imp 9317 32
all 9318
imp 9319 32
imp 9320 32
all 9321
imp 9322 32
imp 843 9323
all 9324
imp 9325 32
imp 965 9326
imp 9327 32
imp 9328 32
imp 72 9329
imp 9330 32
imp 9331 32
all 9332
imp 9333 32
imp 9334 32
all 9335
imp 9336 32
imp 8569 503
imp 9338 32
imp 9339 32
all 9340
imp 9341 32
imp 9342 32
all 9343
imp 9344 32
imp 9345 372
imp 9346 32
imp 9347 32
imp 115 9348
imp 9349 32
imp 9350 32
all 9351
imp 9352 32
imp 9353 32
all 9354
imp 9355 32
imp 843 9356
all 9357
imp 9358 32
imp 1025 9359
imp 9360 32
imp 9361 32
imp 72 9362
imp 9363 32
imp 9364 32
all 9365
imp 9366 32
imp 9367 32
all 9368
imp 9369 32
imp 9370 1075
imp 9337 9371
imp 9304 9372
imp 9271 9373
imp 6125 9374
imp 6098 9375
imp 6337 9376
all 9377
all 9378
all 9379
all 9380
imp 277 6402
all 9382
all 9383
imp 277 6429
all 9385
all 9386
imp 5730 503
imp 9388 32
imp 9389 32
all 9390
imp 9391 32
imp 9392 32
all 9393
imp 9394 32
imp 9395 372
imp 9396 32
imp 9397 32
imp 115 9398
imp 9399 32
imp 9400 32
all 9401
imp 9402 32
imp 9403 32
all 9404
imp 9405 32
imp 843 9406
all 9407
imp 9408 32
imp 839 9409
imp 9410 32
imp 9411 32
imp 72 9412
imp 9413 32
imp 9414 32
all 9415
imp 9416 32
imp 9417 32
all 9418
imp 9419 32
imp 5190 503
imp 9421 32
imp 9422 32
all 9423
imp 9424 32
imp 9425 32
all 9426
imp 9427 32
imp 9428 372
imp 9429 32
imp 9430 32
imp 115 9431
imp 9432 32
imp 9433 32
all 9434
imp 9435 32
imp 9436 32
all 9437
imp 9438 32
imp 843 9439
all 9440
imp 9441 32
imp 904 9442
imp 9443 32
imp 9444 32
imp 72 9445
imp 9446 32
imp 9447 32
all 9448
imp 9449 32
imp 9450 32
all 9451
imp 9452 32
imp 5238 503
imp 9454 32
imp 9455 32
all 9456
imp 9457 32
imp 9458 32
all 9459
imp 9460 32
imp 9461 372
imp 9462 32
imp 9463 32
imp 115 9464
imp 9465 32
imp 9466 32
all 9467
imp 9468 32
imp 9469 32
all 9470
imp 9471 32
imp 843 9472
all 9473
imp 9474 32
imp 965 9475
imp 9476 32
imp 9477 32
imp 72 9478
imp 9479 32
imp 9480 32
all 9481
imp 9482 32
imp 9483 32
all 9484
imp 9485 32
imp 8464 503
imp 9487 32
imp 9488 32
all 9489
imp 9490 32
imp 9491 32
all 9492
imp 9493 32
imp 9494 372
imp 9495 32
imp 9496 32
imp 115 9497
imp 9498 32
imp 9499 32
all 9500
imp 9501 32
imp 9502 32
all 9503
imp 9504 32
imp 843 9505
all 9506
imp 9507 32
imp 1025 9508
imp 9509 32
imp 9510 32
imp 72 9511
imp 9512 32
imp 9513 32
all 9514
imp 9515 32
imp 9516 32
all 9517
imp 9518 32
imp 9519 1075
imp 9486 9520
imp 9453 9521
imp 9420 9522
imp 9387 9523
imp 9384 9524
imp 694 9525
all 9526
all 9527
all 9528
all 9529
all 9530
imp 277 6667
all 9532
all 9533
= 1413 777
imp 9535 32
all 9536
imp 9537 32
imp 9538 32
imp 775 9539
imp 9540 32
imp 9541 6693
imp 277 9542
all 9543
all 9544
imp 5982 503
imp 9546 32
imp 9547 32
all 9548
imp 9549 32
imp 9550 32
all 9551
imp 9552 32
imp 9553 372
imp 9554 32
imp 9555 32
imp 115 9556
imp 9557 32
imp 9558 32
all 9559
imp 9560 32
imp 9561 32
all 9562
imp 9563 32
imp 843 9564
all 9565
imp 9566 32
imp 839 9567
imp 9568 32
imp 9569 32
imp 72 9570
imp 9571 32
imp 9572 32
all 9573
imp 9574 32
imp 9575 32
all 9576
imp 9577 32
imp 904 9260
imp 9579 32
imp 9580 32
imp 72 9581
imp 9582 32
imp 9583 32
all 9584
imp 9585 32
imp 9586 32
all 9587
imp 9588 32
imp 965 9293
imp 9590 32
imp 9591 32
imp 72 9592
imp 9593 32
imp 9594 32
all 9595
imp 9596 32
imp 9597 32
all 9598
imp 9599 32
= 4722 1033
imp 9601 32
all 9602
imp 9603 32
imp 9604 32
imp 1031 9605
imp 9606 32
imp 9607 503
imp 9608 32
imp 9609 32
all 9610
imp 9611 32
imp 9612 32
all 9613
imp 9614 32
imp 9615 372
imp 9616 32
imp 9617 32
imp 115 9618
imp 9619 32
imp 9620 32
all 9621
imp 9622 32
imp 9623 32
all 9624
imp 9625 32
imp 843 9626
all 9627
imp 9628 32
imp 1025 9629
imp 9630 32
imp 9631 32
imp 72 9632
imp 9633 32
imp 9634 32
all 9635
imp 9636 32
imp 9637 32
all 9638
imp 9639 32
imp 9640 1075
imp 9600 9641
imp 9589 9642
imp 9578 9643
imp 9545 9644
imp 9534 9645
imp 694 9646
all 9647
all 9648
all 9649
all 9650
all 9651
all 9652
imp 277 6878
all 9654
all 9655
imp 784 6904
imp 277 9657
all 9658
all 9659
imp 6280 503
imp 9661 32
imp 9662 32
all 9663
imp 9664 32
imp 9665 32
all 9666
imp 9667 32
imp 9668 372
imp 9669 32
imp 9670 32
imp 115 9671
imp 9672 32
imp 9673 32
all 9674
imp 9675 32
imp 9676 32
all 9677
imp 9678 32
imp 843 9679
all 9680
imp 9681 32
imp 839 9682
imp 9683 32
imp 9684 32
imp 72 9685
imp 9686 32
imp 9687 32
all 9688
imp 9689 32
imp 9690 32
all 9691
imp 9692 32
imp 904 9409
imp 9694 32
imp 9695 32
imp 72 9696
imp 9697 32
imp 9698 32
all 9699
imp 9700 32
imp 9701 32
all 9702
imp 9703 32
imp 965 9442
imp 9705 32
imp 9706 32
imp 72 9707
imp 9708 32
imp 9709 32
all 9710
imp 9711 32
imp 9712 32
all 9713
imp 9714 32
imp 9715 1076
imp 9704 9716
imp 9693 9717
imp 9660 9718
imp 9656 9719
imp 694 9720
all 9721
all 9722
all 9723
all 9724
all 9725
all 9726
all 9727
= 4018 702
imp 9729 32
all 9730
imp 9731 32
imp 9732 32
imp 700 9733
imp 9734 32
imp 9735 7075
imp 277 9736
all 9737
all 9738
imp 784 7109
imp 277 9740
all 9741
all 9742
imp 6544 503
imp 9744 32
imp 9745 32
all 9746
imp 9747 32
imp 9748 32
all 9749
imp 9750 32
imp 9751 372
imp 9752 32
imp 9753 32
imp 115 9754
imp 9755 32
imp 9756 32
all 9757
imp 9758 32
imp 9759 32
all 9760
imp 9761 32
imp 843 9762
all 9763
imp 9764 32
imp 839 9765
imp 9766 32
imp 9767 32
imp 72 9768
imp 9769 32
imp 9770 32
all 9771
imp 9772 32
imp 9773 32
all 9774
imp 9775 32
imp 904 9567
imp 9777 32
imp 9778 32
imp 72 9779
imp 9780 32
imp 9781 32
all 9782
imp 9783 32
imp 9784 32
all 9785
imp 9786 32
= 5468 973
imp 9788 32
all 9789
imp 9790 32
imp 9791 32
imp 971 9792
imp 9793 32
imp 9794 503
imp 9795 32
imp 9796 32
all 9797
imp 9798 32
imp 9799 32
all 9800
imp 9801 32
imp 9802 372
imp 9803 32
imp 9804 32
imp 115 9805
imp 9806 32
imp 9807 32
all 9808
imp 9809 32
imp 9810 32
all 9811
imp 9812 32
imp 843 9813
all 9814
imp 9815 32
imp 965 9816
imp 9817 32
imp 9818 32
imp 72 9819
imp 9820 32
imp 9821 32
all 9822
imp 9823 32
imp 9824 32
all 9825
imp 9826 32
imp 9827 1076
imp 9787 9828
imp 9776 9829
imp 9743 9830
imp 9739 9831
imp 694 9832
all 9833
all 9834
all 9835
all 9836
all 9837
all 9838
all 9839
all 9840
imp 709 7288
imp 277 9842
all 9843
all 9844
imp 784 7315
imp 277 9846
all 9847
all 9848
imp 6764 503
imp 9850 32
imp 9851 32
all 9852
imp 9853 32
imp 9854 32
all 9855
imp 9856 32
imp 9857 372
imp 9858 32
imp 9859 32
imp 115 9860
imp 9861 32
imp 9862 32
all 9863
imp 9864 32
imp 9865 32
all 9866
imp 9867 32
imp 843 9868
all 9869
imp 9870 32
imp 839 9871
imp 9872 32
imp 9873 32
imp 72 9874
imp 9875 32
imp 9876 32
all 9877
imp 9878 32
imp 9879 32
all 9880
imp 9881 32
imp 904 9682
imp 9883 32
imp 9884 32
imp 72 9885
imp 9886 32
imp 9887 32
all 9888
imp 9889 32
imp 9890 32
all 9891
imp 9892 32
imp 9893 1077
imp 9882 9894
imp 9849 9895
imp 9845 9896
imp 694 9897
all 9898
all 9899
all 9900
all 9901
all 9902
all 9903
all 9904
all 9905
all 9906
= 5721 733
imp 9908 32
all 9909
imp 9910 32
imp 9911 32
imp 731 9912
imp 9913 32
imp 9914 754
imp 9915 32
imp 9916 32
imp 7464 9917
imp 9918 32
imp 9919 32
all 9920
imp 9921 32
imp 9922 32
all 9923
imp 9924 32
imp 709 9925
imp 277 9926
all 9927
all 9928
= 5721 789
imp 9930 32
all 9931
imp 9932 32
imp 9933 32
imp 788 9934
imp 9935 32
imp 9936 7491
imp 9937 32
imp 9938 32
all 9939
imp 9940 32
imp 9941 32
all 9942
imp 9943 32
imp 784 9944
imp 277 9945
all 9946
all 9947
imp 6971 503
imp 9949 32
imp 9950 32
all 9951
imp 9952 32
imp 9953 32
all 9954
imp 9955 32
imp 9956 372
imp 9957 32
imp 9958 32
imp 115 9959
imp 9960 32
imp 9961 32
all 9962
imp 9963 32
imp 9964 32
all 9965
imp 9966 32
imp 843 9967
all 9968
imp 9969 32
imp 839 9970
imp 9971 32
imp 9972 32
imp 72 9973
imp 9974 32
imp 9975 32
all 9976
imp 9977 32
imp 9978 32
all 9979
imp 9980 32
= 6535 913
imp 9982 32
all 9983
imp 9984 32
imp 9985 32
imp 910 9986
imp 9987 32
imp 9988 503
imp 9989 32
imp 9990 32
all 9991
imp 9992 32
imp 9993 32
all 9994
imp 9995 32
imp 9996 372
imp 9997 32
imp 9998 32
imp 115 9999
imp 10000 32
imp 10001 32
all 10002
imp 10003 32
imp 10004 32
all 10005
imp 10006 32
imp 843 10007
all 10008
imp 10009 32
imp 904 10010
imp 10011 32
imp 10012 32
imp 72 10013
imp 10014 32
imp 10015 32
all 10016
imp 10017 32
imp 10018 32
all 10019
imp 10020 32
imp 10021 1077
imp 9981 10022
imp 9948 10023
imp 9929 10024
imp 694 10025
all 10026
all 10027
all 10028
all 10029
all 10030
all 10031
all 10032
all 10033
all 10034
all 10035
imp 7649 757
imp 10037 32
imp 10038 32
all 10039
imp 10040 32
imp 10041 32
all 10042
imp 10043 32
imp 709 10044
imp 277 10045
all 10046
all 10047
imp 796 7676
imp 10049 32
imp 10050 32
all 10051
imp 10052 32
imp 10053 32
all 10054
imp 10055 32
imp 784 10056
imp 277 10057
all 10058
all 10059
imp 7183 503
imp 10061 32
imp 10062 32
all 10063
imp 10064 32
imp 10065 32
all 10066
imp 10067 32
imp 10068 372
imp 10069 32
imp 10070 32
imp 115 10071
imp 10072 32
imp 10073 32
all 10074
imp 10075 32
imp 10076 32
all 10077
imp 10078 32
imp 843 10079
all 10080
imp 10081 32
imp 839 10082
imp 10083 32
imp 10084 32
imp 72 10085
imp 10086 32
imp 10087 32
all 10088
imp 10089 32
imp 10090 32
all 10091
imp 10092 32
imp 10093 1078
imp 10060 10094
imp 10048 10095
imp 694 10096
all 10097
all 10098
all 10099
all 10100
all 10101
all 10102
all 10103
all 10104
all 10105
all 10106
all 10107
= 6755 718
imp 10109 32
all 10110
imp 10111 32
imp 10112 32
imp 716 10113
imp 10114 32
imp 10115 757
imp 10116 32
imp 10117 32
all 10118
imp 10119 32
imp 10120 32
all 10121
imp 10122 32
imp 709 10123
imp 277 10124
all 10125
all 10126
= 6755 801
imp 10128 32
all 10129
imp 10130 32
imp 10131 32
imp 800 10132
imp 10133 32
imp 10134 754
imp 10135 32
imp 10136 32
imp 796 10137
imp 10138 32
imp 10139 32
all 10140
imp 10141 32
imp 10142 32
all 10143
imp 10144 32
imp 784 10145
imp 277 10146
all 10147
all 10148
= 7365 852
imp 10150 32
all 10151
imp 10152 32
imp 10153 32
imp 849 10154
imp 10155 32
imp 10156 503
imp 10157 32
imp 10158 32
all 10159
imp 10160 32
imp 10161 32
all 10162
imp 10163 32
imp 10164 372
imp 10165 32
imp 10166 32
imp 115 10167
imp 10168 32
imp 10169 32
all 10170
imp 10171 32
imp 10172 32
all 10173
imp 10174 32
imp 843 10175
all 10176
imp 10177 32
imp 839 10178
imp 10179 32
imp 10180 32
imp 72 10181
imp 10182 32
imp 10183 32
all 10184
imp 10185 32
imp 10186 32
all 10187
imp 10188 32
imp 10189 1078
imp 10149 10190
imp 10127 10191
imp 694 10192
all 10193
all 10194
all 10195
all 10196
all 10197
all 10198
all 10199
all 10200
all 10201
all 10202
all 10203
all 10204
mp 1096 2637 2637
spec 1095 1577 10206
spec 10205 850 10207
spec 10108 444 10208
spec 10036 911 10209
spec 9907 165 10210
spec 9841 710 10211
spec 9728 209 10212
spec 9653 442 10213
spec 9531 421 10214
spec 9381 123 10215
spec 9238 410 10216
spec 9026 93 10217
spec 8801 37 10218
spec 8666 5 10219
mp 3711 10220 2637
mp 4970 10221 2637
mp 4916 10222 2637
mp 8497 10223 2637
mp 8437 10224 2637
mp 8377 10225 2637
mp 3702 10226 2637
mp 4183 8363 10227
intro 10228
mp 3745 2637 2637
intro 10230
intro 10231
mp 3747 2637 10232
intro 10233
dne 10234
mp 3745 10229 10235
intro 10236
mp 3744 2637 2637
intro 10238
intro 10239
mp 3747 2637 10240
intro 10241
dne 10242
mp 3744 10237 10243
intro 10244
mp 3748 2637 2637
intro 10246
intro 10247
mp 3750 2637 10248
intro 10249
dne 10250
mp 3748 10245 10251
intro 10252
mp 3702 2637 2637
intro 10254
intro 10255
mp 3750 2637 10256
intro 10257
dne 10258
mp 3702 10253 10259
intro 10260
mp 3751 10261 2637
mp 4179 2637 10262
intro 10263
gen 10264
mp 3753 2637 10265
intro 10266
dne 10267
mp 4174 2637 10268
intro 10269
gen 10270
mp 3756 4169 10271
intro 10272
dne 10273
intro 10274
mp 3237 2637 2637
intro 10276
intro 10277
mp 3239 2637 10278
intro 10279
dne 10280
mp 3237 10275 10281
intro 10282
mp 3236 2637 2637
intro 10284
intro 10285
mp 3239 2637 10286
intro 10287
dne 10288
mp 3236 10283 10289
intro 10290
mp 3240 2637 2637
intro 10292
intro 10293
mp 3242 2637 10294
intro 10295
dne 10296
mp 3240 10291 10297
intro 10298
mp 3194 2637 2637
intro 10300
intro 10301
mp 3242 2637 10302
intro 10303
dne 10304
mp 3194 10299 10305
intro 10306
mp 3243 10307 2637
mp 3669 2637 10308
intro 10309
gen 10310
mp 3245 2637 10311
intro 10312
dne 10313
mp 3664 2637 10314
intro 10315
gen 10316
mp 3248 3659 10317
intro 10318
dne 10319
intro 10320
mp 2729 2637 2637
intro 10322
intro 10323
mp 2731 2637 10324
intro 10325
dne 10326
mp 2729 10321 10327
intro 10328
mp 2728 2637 2637
intro 10330
intro 10331
mp 2731 2637 10332
intro 10333
dne 10334
mp 2728 10329 10335
intro 10336
mp 2732 2637 2637
intro 10338
intro 10339
mp 2734 2637 10340
intro 10341
dne 10342
mp 2732 10337 10343
intro 10344
mp 2686 2637 2637
intro 10346
intro 10347
mp 2734 2637 10348
intro 10349
dne 10350
mp 2686 10345 10351
intro 10352
mp 2735 10353 2637
mp 3161 2637 10354
intro 10355
gen 10356
mp 2737 2637 10357
intro 10358
dne 10359
mp 3156 2637 10360
intro 10361
gen 10362
mp 2740 3151 10363
intro 10364
dne 10365
intro 10366
mp 1787 2637 2637
intro 10368
intro 10369
mp 1789 2637 10370
intro 10371
dne 10372
mp 1787 10367 10373
intro 10374
mp 1786 2637 2637
intro 10376
intro 10377
mp 1789 2637 10378
intro 10379
dne 10380
mp 1786 10375 10381
intro 10382
mp 1790 2637 2637
intro 10384
intro 10385
mp 1792 2637 10386
intro 10387
dne 10388
mp 1790 10383 10389
intro 10390
mp 1669 2637 2637
intro 10392
intro 10393
mp 1792 2637 10394
intro 10395
dne 10396
mp 1669 10391 10397
intro 10398
mp 1793 10399 2637
mp 2653 2637 10400
intro 10401
gen 10402
mp 1795 2637 10403
intro 10404
dne 10405
mp 2648 2637 10406
intro 10407
gen 10408
mp 1798 2644 10409
intro 10410
dne 10411
intro 10412
intro 10413
intro 10414
intro 10415
intro 10416
intro 10417
intro 10418
intro 10419
intro 10420
gen 10421
gen 10422
gen 10423
gen 10424
gen 10425
gen 10426
gen 10427
gen 10428
gen 10429
gen 10430
gen 10431
gen 10432
gen 10433
gen 10434
gen 10435
intro 10436
intro 10437
intro 10438
intro 10439
intro 2637
mp 1565 10440 10441
intro 10442
mp 1097 10443 10441
intro 10444
mp 690 10445 10441
intro 10446
= 4258 17
imp 10448 32
all 10449
imp 10450 32
= 142 37
imp 10452 32
all 10453
imp 10454 32
= 4293 17
spec 10453 8 2637
+ 93 18
= 10458 1
= 1 37
= 1 2645
refl 38
law 10462
subst 10461 38 17 2637 10463
refl 17
law 10465
subst 10460 17 38 10464 10466
= 10458 13
= 1 75
= 1 2649
refl 2645
law 10471
subst 10470 2645 37 2637 10472
refl 37
law 10474
subst 10469 37 2645 10473 10475
+ 5 75
+ 1 10477
+ 2649 5
= 1 10479
= 10479 1
+ 10477 1
+ 17 93
+ 10483 5
= 10484 1
+ 5 4374
spec 27 75 4513
+ 5 4258
+ 17 4277
= 10489 25
spec 4454 1 4455
refl 10488
law 10492
subst 10490 4258 4374 10491 10493
+ 10483 1
+ 17 142
= 10495 10496
spec 4553 75 4554
spec 10497 1 10498
subst 10485 10488 10486 10494 10499
subst 10485 10486 10478 10487 10500
= 10479 13
spec 4454 5 4455
refl 4292
law 10504
subst 10502 2645 10477 10503 10505
subst 10481 10482 10478 10501 10506
subst 10480 4292 10478 10507 10505
+ 75 13
+ 93 4579
= 10510 1
+ 1 2645
+ 5 2649
= 10513 8
refl 10512
law 10515
subst 10514 2645 10477 10503 10516
spec 4325 1 4326
spec 4407 5 10518
subst 10511 10512 10478 10517 10519
= 10458 142
refl 4293
law 10522
subst 10521 8 13 4639 10523
subst 10459 10509 10478 10520 10524
subst 10459 10478 4292 10508 10525
subst 10468 2645 37 10476 10526
subst 10459 38 17 10467 10527
mp 10456 10457 10528
intro 10529
mp 10455 2637 10530
intro 10531
gen 10532
mp 41 2637 10533
intro 10534
dne 10535
mp 10451 2637 10536
intro 10537
gen 10538
mp 41 2637 10539
intro 10540
dne 10541
intro 10542
intro 10543
gen 10544
gen 10545
gen 10546
mp 55 10447 10547
intro 10548
= 4470 1
spec 33 0 2637
add0 1
law 10552
mp 10550 10551 10553
intro 10554
gen 10555
mp 36 10549 10556
intro 10557
+ 37 18
= 10559 1
+ 2646 5
= 10561 1
+ 4579 1
+ 4303 1
+ 17 38
= 10564 10565
spec 4553 17 4554
spec 10566 1 10567
= 10561 13
+ 1 37
= 38 10570
spec 15 17 2637
spec 10571 5 10572
refl 19
law 10574
subst 10569 18 4579 10573 10575
subst 10562 10563 26 10568 10576
= 1 10561
+ 2646 1
+ 37 25
= 10579 10580
spec 4295 5 4296
spec 10581 1 10582
subst 10578 19 20 10583 10575
subst 10560 19 26 10577 10584
gen 10585
gen 10586
gen 10587
mp 30 10558 10588
intro 10589
s 1
+ 18 10591
+ 5 10591
+ 17 10593
= 10592 10594
imp 21 10595
all 10596
+ 8 0
+ 5 4470
= 10598 10599
ind 21
= 1074 1
= 18 25
+ 5 0
= 1 10604
refl 4470
law 10606
subst 10605 4470 1 10553 10607
refl 8
law 10609
subst 10603 1 4470 10608 10610
add0 8
law 10612
subst 10602 8 10599 10611 10613
mp 10600 10601 10614
+ 2646 6
= 10616 1
s 19
s 10561
= 10619 1
s 20
s 10559
= 10622 1
+ 17 9
+ 37 354
= 10625 38
+ 17 6
= 1 10627
addS 5 1
law 10629
refl 10593
law 10631
subst 10628 10593 9 10630 10632
refl 10624
law 10634
subst 10626 9 10593 10633 10635
= 1 10625
addS 17 8
law 10638
subst 10637 10624 10621 10639 10635
subst 10623 10624 10594 10636 10640
= 10619 10591
refl 10618
law 10643
subst 10642 19 20 2637 10644
subst 10620 10621 10594 10641 10645
addS 18 1
law 10647
subst 10617 10618 10594 10646 10648
intro 10649
gen 10650
mp 10597 10615 10651
gen 10652
gen 10653
mp 24 10590 10654
intro 10655
+ 10591 5
= 10593 10657
imp 14 10658
all 10659
= 4470 2
ind 14
= 10604 1
+ 0 5
= 1 10664
spec 3 1 2637
refl 2
law 10667
subst 10665 2 1 10666 10668
subst 10663 1 2 10669 10553
mp 10661 10662 10670
= 10627 1
= 354 1
s 13
+ 6 17
= 1 10675
spec 11 1 2637
spec 10 5 10677
refl 10657
law 10679
subst 10676 10657 10674 10678 10680
= 354 10591
refl 9
law 10683
subst 10682 8 13 2637 10684
subst 10673 10674 10657 10681 10685
subst 10672 9 10657 10686 10630
intro 10687
gen 10688
mp 10660 10671 10689
gen 10690
mp 16 10656 10691
intro 10692
+ 6 10591
s 10593
= 10694 10695
imp 10 10696
all 10697
+ 10591 0
s 4470
= 10699 10700
ind 10
+ 6 0
= 10703 1
= 6 10591
refl 10591
law 10706
subst 10705 1 4470 10608 10707
add0 10591
law 10709
subst 10704 10591 10700 10708 10710
mp 10701 10702 10711
+ 99 6
= 10713 1
s 7
+ 99 5
s 10716
= 10717 1
s 9
s 354
= 10720 10591
refl 10719
law 10722
subst 10721 9 10593 10633 10723
= 10717 10591
refl 10715
law 10726
subst 10725 7 9 2637 10727
subst 10718 10719 10695 10724 10728
addS 6 1
law 10730
subst 10714 10715 10695 10729 10731
intro 10732
gen 10733
mp 10698 10712 10734
gen 10735
mp 12 10693 10736
intro 10737
+ 0 10591
= 10739 10591
imp 3 10740
all 10741
+ 0 0
= 10743 0
ind 3
add0 0
law 10746
mp 10744 10745 10747
+ 0 6
= 10749 1
s 2
s 10664
= 10752 10591
refl 10751
law 10754
subst 10753 2 1 2637 10755
addS 0 1
law 10757
subst 10750 10751 10591 10756 10758
intro 10759
gen 10760
mp 10742 10748 10761
mp 4 10738 10762"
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
