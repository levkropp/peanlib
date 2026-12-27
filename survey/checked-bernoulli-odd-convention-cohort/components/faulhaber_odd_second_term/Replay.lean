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
= 3 5
bot
imp 6 7
all 8
imp 9 7
= 2 4
imp 10 11
+ 5 2
= 13 0
imp 14 7
all 15
imp 16 7
v n3
+ 5 18
v n5
= 19 20
s 5
+ 22 2
v n1
* 5 24
s 25
= 23 26
imp 27 7
all 28
imp 29 7
* 2 26
+ 31 5
= 0 32
imp 33 7
all 34
imp 35 7
imp 36 7
imp 30 37
imp 38 7
v n10
= 3 40
imp 41 7
all 42
imp 43 7
s 24
+ 45 2
* 1 18
s 47
= 46 48
imp 49 7
all 50
imp 51 7
v n4
* 2 48
+ 54 24
= 53 55
imp 56 7
all 57
imp 58 7
imp 59 7
imp 52 60
imp 61 7
* 1 24
s 63
+ 64 2
s 1
* 66 18
s 67
= 65 68
imp 69 7
all 70
imp 71 7
* 2 68
+ 73 63
= 53 74
imp 75 7
all 76
imp 77 7
imp 78 7
imp 72 79
imp 80 7
imp 62 81
imp 44 82
all 83
all 84
s 20
+ 86 2
v n8
s 88
* 89 24
s 90
= 87 91
imp 92 7
all 93
imp 94 7
* 2 91
+ 96 20
= 0 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 104 7
imp 85 105
imp 106 7
imp 107 7
imp 39 108
imp 109 7
imp 110 7
all 111
imp 112 7
imp 113 7
all 114
imp 115 7
imp 10 82
all 117
all 118
s 53
+ 120 2
* 22 24
s 122
= 121 123
imp 124 7
all 125
imp 126 7
* 2 123
+ 128 53
= 0 129
imp 130 7
all 131
imp 132 7
imp 133 7
imp 127 134
imp 135 7
imp 136 7
imp 119 137
imp 138 7
imp 139 7
imp 39 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 145 7
all 146
imp 147 7
= 3 88
imp 149 7
all 150
imp 151 7
imp 152 82
all 153
all 154
s 18
+ 156 2
v n6
s 158
* 159 24
s 160
= 157 161
imp 162 7
all 163
imp 164 7
* 2 161
+ 166 18
= 0 167
imp 168 7
all 169
imp 170 7
imp 171 7
imp 165 172
imp 173 7
imp 174 7
imp 155 175
imp 176 7
imp 177 7
imp 39 178
imp 179 7
imp 180 7
all 181
imp 182 7
imp 183 7
all 184
imp 185 7
* 24 2
* 187 53
= 188 0
imp 189 7
imp 186 190
imp 191 7
imp 192 7
imp 148 193
imp 194 7
imp 195 7
imp 116 196
imp 197 7
imp 198 7
imp 21 199
imp 200 7
imp 201 7
all 202
imp 203 7
imp 204 7
all 205
imp 206 7
imp 207 7
all 208
imp 209 7
imp 210 7
all 211
imp 212 7
imp 17 213
imp 214 7
imp 12 215
imp 216 7
= 2 24
imp 217 218
all 219
all 220
* 22 158
s 222
= 3 223
imp 224 7
all 225
imp 226 7
v n7
* 2 223
+ 229 0
= 228 230
imp 231 7
all 232
imp 233 7
imp 234 7
imp 227 235
imp 236 7
= 87 5
imp 238 7
all 239
imp 240 7
imp 241 11
= 13 20
imp 243 7
all 244
imp 245 7
= 19 88
v n13
= 3 248
imp 249 7
all 250
imp 251 7
imp 252 82
all 253
all 254
v n11
s 256
* 257 24
s 258
= 87 259
imp 260 7
all 261
imp 262 7
* 2 259
+ 264 20
= 0 265
imp 266 7
all 267
imp 268 7
imp 269 7
imp 263 270
imp 271 7
imp 272 7
imp 255 273
imp 274 7
imp 275 7
imp 39 276
imp 277 7
imp 278 7
all 279
imp 280 7
imp 281 7
all 282
imp 283 7
imp 284 196
imp 285 7
imp 286 7
imp 247 287
imp 288 7
imp 289 7
all 290
imp 291 7
imp 292 7
all 293
imp 294 7
imp 295 7
all 296
imp 297 7
imp 298 7
all 299
imp 300 7
imp 246 301
imp 302 7
imp 242 303
imp 304 7
= 18 187
imp 306 7
imp 305 307
imp 308 7
imp 309 7
imp 237 310
imp 311 7
imp 312 7
all 313
imp 314 7
imp 315 7
all 316
imp 317 7
* 22 53
s 319
= 46 320
imp 321 7
all 322
imp 323 7
* 2 320
+ 325 24
= 20 326
imp 327 7
all 328
imp 329 7
imp 330 7
imp 324 331
imp 332 7
* 0 2
= 24 334
imp 333 335
imp 318 336
all 337
all 338
all 339
all 340
all 341
imp 221 342"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 1 0
imp 156 76
s 1
= 5 158
imp 159 76
all 160
imp 161 76
imp 157 162
all 163
imp 90 76
= 8 17
imp 166 76
all 167
imp 168 76
imp 165 169
all 170
all 171
imp 86 76
= 142 5
imp 174 76
all 175
imp 176 76
imp 173 177
imp 90 178
all 179
all 180
imp 169 86
imp 90 182
all 183
all 184
= 7 17
imp 186 76
all 187
imp 188 76
imp 165 189
all 190
all 191
s 109
+ 193 1
v n5
s 195
= 194 196
imp 197 76
all 198
imp 199 76
* 193 5
+ 201 94
= 202 195
* 193 1
+ 204 17
= 205 195
imp 206 169
imp 203 207
imp 200 208
all 209
all 210
all 211
all 212
all 213
all 214
s 94
= 142 216
imp 217 76
all 218
imp 219 76
* 216 1
+ 221 17
= 222 109
imp 223 76
all 224
imp 225 76
imp 226 76
imp 220 227
imp 228 76
= 7 216
imp 230 76
all 231
imp 232 76
+ 221 5
= 234 109
imp 235 76
all 236
imp 237 76
imp 238 76
imp 233 239
imp 240 76
imp 241 86
imp 229 242
all 243
all 244
all 245
all 246
* 141 94
s 248
= 7 249
imp 250 76
all 251
imp 252 76
* 1 249
+ 254 5
= 109 255
imp 256 76
all 257
imp 258 76
imp 259 76
imp 253 260
imp 261 76
* 249 1
+ 263 5
= 264 109
imp 265 76
all 266
imp 267 76
imp 268 76
imp 253 269
imp 270 76
imp 262 271
all 272
all 273
all 274
all 275
* 216 109
s 277
= 142 278
imp 279 76
all 280
imp 281 76
* 1 278
+ 283 17
= 195 284
imp 285 76
all 286
imp 287 76
imp 288 76
imp 282 289
imp 290 76
= 7 278
imp 292 76
all 293
imp 294 76
+ 283 5
= 195 296
imp 297 76
all 298
imp 299 76
imp 300 76
imp 295 301
imp 302 76
imp 303 86
imp 291 304
all 305
all 306
all 307
all 308
all 309
s 0
= 142 311
imp 312 76
all 313
imp 314 76
imp 315 156
+ 311 1
= 317 17
imp 318 76
all 319
imp 320 76
+ 311 94
= 322 195
s 311
+ 324 1
* 311 5
s 326
= 325 327
imp 328 76
all 329
imp 330 76
* 1 327
+ 332 311
= 17 333
imp 334 76
all 335
imp 336 76
imp 337 76
imp 331 338
imp 339 76
v n10
= 142 341
imp 342 76
all 343
imp 344 76
* 141 5
s 346
+ 347 1
s 141
* 349 94
s 350
= 348 351
imp 352 76
all 353
imp 354 76
* 1 351
+ 356 346
= 109 357
imp 358 76
all 359
imp 360 76
imp 361 76
imp 355 362
imp 363 76
imp 262 364
imp 345 365
all 366
all 367
+ 196 1
v n8
s 370
* 371 5
s 372
= 369 373
imp 374 76
all 375
imp 376 76
* 1 373
+ 378 195
= 17 379
imp 380 76
all 381
imp 382 76
imp 383 76
imp 377 384
imp 385 76
imp 386 76
imp 368 387
imp 388 76
imp 389 76
imp 340 390
imp 391 76
imp 392 76
all 393
imp 394 76
imp 395 76
all 396
imp 397 76
imp 315 365
all 399
all 400
* 324 5
s 402
= 194 403
imp 404 76
all 405
imp 406 76
* 1 403
+ 408 109
= 17 409
imp 410 76
all 411
imp 412 76
imp 413 76
imp 407 414
imp 415 76
imp 416 76
imp 401 417
imp 418 76
imp 419 76
imp 340 420
imp 421 76
imp 422 76
all 423
imp 424 76
imp 425 76
all 426
imp 427 76
= 142 370
imp 429 76
all 430
imp 431 76
imp 432 365
all 433
all 434
+ 216 1
v n6
s 437
* 438 5
s 439
= 436 440
imp 441 76
all 442
imp 443 76
* 1 440
+ 445 94
= 17 446
imp 447 76
all 448
imp 449 76
imp 450 76
imp 444 451
imp 452 76
imp 453 76
imp 435 454
imp 455 76
imp 456 76
imp 340 457
imp 458 76
imp 459 76
all 460
imp 461 76
imp 462 76
all 463
imp 464 76
* 52 109
= 466 17
imp 467 76
imp 465 468
imp 469 76
imp 470 76
imp 428 471
imp 472 76
imp 473 76
imp 398 474
imp 475 76
imp 476 76
imp 323 477
imp 478 76
imp 479 76
all 480
imp 481 76
imp 482 76
all 483
imp 484 76
imp 485 76
all 486
imp 487 76
imp 488 76
all 489
imp 490 76
imp 321 491
imp 492 76
imp 316 493
imp 494 76
= 1 5
imp 495 496
all 497
all 498
imp 499 499
* 324 437
s 501
= 142 502
imp 503 76
all 504
imp 505 76
v n7
* 1 502
+ 508 17
= 507 509
imp 510 76
all 511
imp 512 76
imp 513 76
imp 506 514
imp 515 76
= 369 311
imp 517 76
all 518
imp 519 76
imp 520 156
= 317 195
imp 522 76
all 523
imp 524 76
= 322 370
v n13
= 142 527
imp 528 76
all 529
imp 530 76
imp 531 365
all 532
all 533
v n11
s 535
* 536 5
s 537
= 369 538
imp 539 76
all 540
imp 541 76
* 1 538
+ 543 195
= 17 544
imp 545 76
all 546
imp 547 76
imp 548 76
imp 542 549
imp 550 76
imp 551 76
imp 534 552
imp 553 76
imp 554 76
imp 340 555
imp 556 76
imp 557 76
all 558
imp 559 76
imp 560 76
all 561
imp 562 76
imp 563 474
imp 564 76
imp 565 76
imp 526 566
imp 567 76
imp 568 76
all 569
imp 570 76
imp 571 76
all 572
imp 573 76
imp 574 76
all 575
imp 576 76
imp 577 76
all 578
imp 579 76
imp 525 580
imp 581 76
imp 521 582
imp 583 76
= 94 52
imp 585 76
imp 584 586
imp 587 76
imp 588 76
imp 516 589
imp 590 76
imp 591 76
all 592
imp 593 76
imp 594 76
all 595
hyp
= 17 130
= 94 128
= 109 1
* 195 94
= 57 601
= 1 17
= 436 502
imp 604 76
all 605
imp 606 76
+ 508 94
= 507 608
imp 609 76
all 610
imp 611 76
imp 612 76
imp 607 613
imp 614 76
* 324 507
s 616
= 436 617
imp 618 76
all 619
imp 620 76
* 1 617
+ 622 94
= 370 623
imp 624 76
all 625
imp 626 76
imp 627 76
imp 621 628
imp 629 76
= 7 617
imp 631 76
all 632
imp 633 76
+ 622 5
= 370 635
imp 636 76
all 637
imp 638 76
imp 639 76
imp 634 640
imp 641 76
= 17 1
imp 642 643
imp 630 644
* 324 370
s 646
= 142 647
imp 648 76
all 649
imp 650 76
v n9
* 1 647
+ 653 17
= 652 654
imp 655 76
all 656
imp 657 76
imp 658 76
imp 651 659
imp 660 76
= 7 647
imp 662 76
all 663
imp 664 76
+ 653 5
= 652 666
imp 667 76
all 668
imp 669 76
imp 670 76
imp 665 671
imp 672 76
imp 673 86
imp 661 674
all 675
* 216 652
s 677
= 142 678
imp 679 76
all 680
imp 681 76
* 1 678
+ 683 17
= 341 684
imp 685 76
all 686
imp 687 76
imp 688 76
imp 682 689
imp 690 76
= 7 678
imp 692 76
all 693
imp 694 76
+ 683 5
= 341 696
imp 697 76
all 698
imp 699 76
imp 700 76
imp 695 701
imp 702 76
imp 703 86
imp 691 704
all 705
all 706
= 535 284
imp 708 76
all 709
imp 710 76
imp 711 76
imp 282 712
imp 713 76
= 535 296
imp 715 76
all 716
imp 717 76
imp 718 76
imp 295 719
imp 720 76
imp 721 86
imp 714 722
all 723
all 724
all 725
spec 309 437 597
spec 726 195 727
spec 707 311 728
spec 676 5 729
spec 645 17 730
mp 516 731 597
mp 615 732 597
refl 5
law 734
subst 603 5 17 733 735
* 94 1
= 737 601
+ 438 1
= 739 311
imp 740 76
all 741
imp 742 76
imp 743 156
= 317 437
imp 745 76
all 746
imp 747 76
= 322 652
v n14
= 142 750
imp 751 76
all 752
imp 753 76
imp 754 365
all 755
all 756
v n12
s 758
* 759 5
s 760
= 369 761
imp 762 76
all 763
imp 764 76
* 1 761
+ 766 195
= 17 767
imp 768 76
all 769
imp 770 76
imp 771 76
imp 765 772
imp 773 76
imp 774 76
imp 757 775
imp 776 76
imp 777 76
imp 340 778
imp 779 76
imp 780 76
all 781
imp 782 76
imp 783 76
all 784
imp 785 76
imp 786 474
imp 787 76
imp 788 76
imp 749 789
imp 790 76
imp 791 76
all 792
imp 793 76
imp 794 76
all 795
imp 796 76
imp 797 76
all 798
imp 799 76
imp 800 76
all 801
imp 802 76
imp 748 803
imp 804 76
imp 744 805
imp 806 76
= 1 195
imp 807 808
mp 499 597 597
spec 498 109 810
spec 809 1 811
mp 584 812 597
refl 1
law 814
subst 496 1 109 813 815
= 1 601
* 17 109
* 195 1
* 1 195
= 819 820
spec 59 109 597
spec 821 17 822
refl 128
law 824
subst 817 128 818 823 825
subst 738 109 1 816 826
subst 602 17 5 736 827
subst 600 52 128 828 597
intro 829
mp 585 597 597
intro 831
intro 832
mp 587 597 833
intro 834
dne 835
mp 585 830 836
intro 837
mp 584 597 597
intro 839
intro 840
mp 587 597 841
intro 842
dne 843
mp 584 838 844
intro 845
mp 588 597 597
intro 847
intro 848
mp 590 597 849
intro 850
dne 851
mp 588 846 852
intro 853
mp 516 597 597
intro 855
intro 856
mp 590 597 857
intro 858
dne 859
mp 516 854 860
intro 861
mp 591 862 597
mp 599 597 863
intro 864
gen 865
mp 593 597 866
intro 867
dne 868
mp 598 597 869
intro 870
gen 871
mp 596 597 872
intro 873
dne 874
intro 875
intro 876
gen 877
gen 878
gen 879
gen 880
gen 881
intro 882
intro 883
intro 597
mp 500 884 885
intro 886
* 278 1
+ 888 5
= 889 195
imp 890 76
all 891
imp 892 76
imp 893 76
imp 295 894
imp 895 76
+ 888 17
= 897 195
imp 898 76
all 899
imp 900 76
imp 901 76
imp 282 902
imp 903 76
* 193 195
s 905
= 436 906
imp 907 76
all 908
imp 909 76
* 906 1
+ 911 94
= 912 437
imp 913 76
all 914
imp 915 76
imp 916 76
imp 910 917
imp 918 76
= 7 906
imp 920 76
all 921
imp 922 76
+ 911 5
= 924 437
imp 925 76
all 926
imp 927 76
imp 928 76
imp 923 929
imp 930 76
imp 931 643
imp 919 932
* 196 437
s 934
= 142 935
imp 936 76
all 937
imp 938 76
* 935 1
+ 940 17
= 941 507
imp 942 76
all 943
imp 944 76
imp 945 76
imp 939 946
imp 947 76
= 7 935
imp 949 76
all 950
imp 951 76
+ 940 5
= 953 507
imp 954 76
all 955
imp 956 76
imp 957 76
imp 952 958
imp 959 76
imp 960 86
imp 948 961
all 962
= 222 370
imp 964 76
all 965
imp 966 76
imp 967 76
imp 220 968
imp 969 76
= 234 370
imp 971 76
all 972
imp 973 76
imp 974 76
imp 233 975
imp 976 76
imp 977 86
imp 970 978
all 979
all 980
spec 246 109 597
spec 981 248 982
spec 963 5 983
spec 933 1 984
* 1 906
+ 986 5
= 437 987
imp 988 76
all 989
imp 990 76
imp 991 76
imp 923 992
imp 993 76
imp 994 931
* 141 437
s 996
= 7 997
imp 998 76
all 999
imp 1000 76
* 1 997
+ 1002 5
= 507 1003
imp 1004 76
all 1005
imp 1006 76
imp 1007 76
imp 1001 1008
imp 1009 76
* 997 1
+ 1011 5
= 1012 507
imp 1013 76
all 1014
imp 1015 76
imp 1016 76
imp 1001 1017
imp 1018 76
imp 1010 1019
all 1020
= 370 255
imp 1022 76
all 1023
imp 1024 76
imp 1025 76
imp 253 1026
imp 1027 76
= 264 370
imp 1029 76
all 1030
imp 1031 76
imp 1032 76
imp 253 1033
imp 1034 76
imp 1028 1035
all 1036
all 1037
spec 275 109 597
spec 1038 94 1039
spec 1021 17 1040
spec 995 5 1041
mp 291 1042 597
mp 904 985 1043
spec 995 1 1041
mp 303 1045 597
mp 896 1044 1046
intro 1047
intro 1048
gen 1049
gen 1050
gen 1051
gen 1052
gen 1053
mp 310 887 1054
intro 1055
mp 253 597 597
intro 1057
intro 1058
mp 261 597 1059
intro 1060
dne 1061
mp 253 597 1062
mp 259 597 597
intro 1064
intro 1065
mp 261 597 1066
intro 1067
dne 1068
spec 899 1 597
* 278 5
+ 1071 17
= 1072 1
refl 109
law 1074
subst 808 109 255 597 1075
= 1072 42
= 888 283
spec 59 249 597
spec 1078 1 1079
refl 264
law 1081
subst 1077 263 254 1080 1082
subst 1073 255 109 1076 1083
mp 265 1070 1084
intro 1085
mp 901 597 1086
intro 1087
gen 1088
mp 258 1069 1089
intro 1090
dne 1091
mp 268 1063 1092
intro 1093
intro 1094
gen 1095
gen 1096
gen 1097
gen 1098
mp 276 1056 1099
intro 1100
imp 206 76
all 1102
= 94 17
+ 201 17
= 202 1105
+ 1 109
+ 1 94
= 1107 1108
= 109 94
imp 1109 1110
+ 1 195
= 1112 13
= 195 5
imp 1113 1114
all 1115
spec 46 94 597
spec 1116 17 1117
spec 1111 201 1118
* 196 17
+ 1120 109
= 1121 1
= 437 1
* 196 1
+ 1124 94
+ 1120 94
= 1125 1126
= 8 94
imp 1128 76
all 1129
imp 1130 76
imp 1131 643
imp 103 1132
spec 184 5 597
spec 1133 1 1134
= 436 196
imp 1136 76
all 1137
imp 1138 76
= 194 438
imp 1140 76
all 1141
imp 1142 76
* 196 5
+ 1144 94
= 1145 437
+ 1124 109
= 1147 437
imp 1148 169
imp 1146 1149
imp 1143 1150
s 507
= 369 1152
imp 1153 76
all 1154
imp 1155 76
+ 439 109
= 1157 507
* 438 1
+ 1159 195
= 1160 507
imp 1161 169
imp 1158 1162
imp 1156 1163
all 1164
= 739 371
imp 1166 76
all 1167
imp 1168 76
* 1152 5
+ 1170 195
= 1171 370
* 1152 1
+ 1173 17
= 1174 370
imp 1175 169
imp 1172 1176
imp 1169 1177
all 1178
all 1179
s 652
= 194 1181
imp 1182 76
all 1183
imp 1184 76
+ 372 94
= 1186 652
* 371 1
+ 1188 17
= 1189 652
imp 1190 169
imp 1187 1191
imp 1185 1192
all 1193
all 1194
all 1195
= 202 341
= 205 341
imp 1198 169
imp 1197 1199
imp 200 1200
all 1201
all 1202
all 1203
all 1204
spec 214 195 597
spec 1205 109 1206
spec 1196 17 1207
spec 1180 94 1208
spec 1165 1 1209
spec 1151 5 1210
mp 1139 1211 597
mp 206 1212 597
mp 203 1213 597
mp 90 1135 1214
= 369 438
imp 1216 76
all 1217
imp 1218 76
= 1121 437
= 1125 437
imp 1221 1131
imp 1220 1222
imp 1219 1223
= 739 1152
imp 1225 76
all 1226
imp 1227 76
+ 439 195
= 1229 507
+ 1159 109
= 1231 507
imp 1232 169
imp 1230 1233
imp 1228 1234
all 1235
+ 1152 1
= 1237 371
imp 1238 76
all 1239
imp 1240 76
+ 1170 437
= 1242 370
imp 1243 1176
imp 1241 1244
all 1245
all 1246
spec 1196 94 1207
spec 1247 17 1248
spec 1236 5 1249
spec 1224 1 1250
mp 200 1251 597
mp 203 1252 597
mp 206 1253 597
mp 169 1215 1254
subst 603 5 1 1255 735
subst 496 1 5 1256 815
refl 1105
law 1258
subst 1127 5 1 1257 1259
= 1 1145
refl 205
law 1262
subst 1261 205 195 597 1263
subst 1123 205 1105 1260 1264
subst 1122 195 1105 1265 597
mp 1106 1119 1266
mp 1104 597 1267
intro 1268
gen 1269
mp 1103 597 1270
intro 1271
dne 1272
mp 37 597 1273
intro 1274
gen 1275
mp 225 597 1276
intro 1277
dne 1278
intro 1279
mp 238 597 597
intro 1281
intro 1282
mp 240 597 1283
intro 1284
dne 1285
mp 238 1280 1286
intro 1287
mp 233 597 597
intro 1289
intro 1290
mp 240 597 1291
intro 1292
dne 1293
mp 233 1288 1294
intro 1295
mp 241 1296 597
intro 1297
mp 226 597 597
intro 1299
intro 1300
mp 228 597 1301
intro 1302
dne 1303
mp 226 1298 1304
intro 1305
mp 220 597 597
intro 1307
intro 1308
mp 228 597 1309
intro 1310
dne 1311
mp 220 1306 1312
intro 1313
mp 229 1314 597
intro 1315
intro 1316
gen 1317
gen 1318
gen 1319
gen 1320
mp 247 1101 1321
intro 1322
s 1121
+ 1324 1
= 1325 1121
imp 1326 76
all 1327
imp 1328 76
spec 154 202 597
+ 1145 1
= 1331 1121
imp 1332 76
all 1333
imp 1334 76
= 1325 1145
imp 1336 76
all 1337
imp 1338 76
* 438 94
+ 1340 195
s 1341
+ 1342 1
* 438 17
+ 1344 109
= 1343 1345
imp 1346 76
all 1347
imp 1348 76
+ 1345 1
= 1350 5
imp 1351 76
all 1352
imp 1353 76
= 1343 5
imp 1355 76
all 1356
imp 1357 76
imp 1354 1358
imp 1349 1359
* 1152 109
+ 1361 437
s 1362
+ 1363 1
= 1364 17
imp 1365 76
all 1366
imp 1367 76
= 1364 5
imp 1369 76
all 1370
imp 1371 76
imp 90 1372
imp 1368 1373
all 1374
s 202
spec 107 1376 597
spec 1375 205 1377
spec 1360 202 1378
+ 1120 196
+ 1380 1
= 1381 1145
imp 1382 76
all 1383
imp 1384 76
= 1325 1380
imp 1386 76
all 1387
imp 1388 76
+ 1340 438
= 1343 1390
imp 1391 76
all 1392
imp 1393 76
+ 1390 1
= 1395 5
imp 1396 76
all 1397
imp 1398 76
imp 1399 1358
imp 1394 1400
+ 201 193
spec 1375 1402 1377
spec 1401 205 1403
+ 1120 193
+ 1405 1
= 1406 1380
imp 1407 76
all 1408
imp 1409 76
= 1325 1405
imp 1411 76
all 1412
imp 1413 76
+ 1340 196
= 1343 1415
imp 1416 76
all 1417
imp 1418 76
+ 1415 1
= 1420 5
imp 1421 76
all 1422
imp 1423 76
imp 1424 1358
imp 1419 1425
+ 201 216
spec 1375 1427 1377
spec 1426 1402 1428
= 1376 1427
= 1324 1
imp 1431 1358
spec 92 1376 597
spec 1432 1427 1433
= 1 1405
addS 201 94
law 1436
refl 1427
law 1438
subst 1435 1427 1376 1437 1439
mp 1430 1434 1440
mp 1414 1429 1441
+ 1120 1
= 1443 1120
imp 1444 76
all 1445
imp 1446 76
+ 1340 1
= 1448 1340
imp 1449 76
all 1450
imp 1451 76
= 369 5
imp 1453 76
all 1454
imp 1455 76
+ 1340 5
= 1420 1457
imp 1458 76
all 1459
imp 1460 76
imp 1456 1461
imp 1452 1462
+ 1361 1
= 1464 1361
imp 1465 76
all 1466
imp 1467 76
+ 1361 17
+ 1469 1
+ 1361 5
= 1470 1471
imp 1472 76
all 1473
imp 1474 76
imp 90 1475
imp 1468 1476
all 1477
* 371 195
+ 1479 1
= 1480 94
imp 1481 76
all 1482
imp 1483 76
+ 1479 17
+ 1485 1
= 1486 117
imp 1487 76
all 1488
imp 1489 76
imp 90 1490
imp 1484 1491
all 1492
all 1493
spec 126 201 597
spec 1494 201 1495
spec 1478 216 1496
spec 1463 193 1497
spec 79 201 597
mp 1447 1498 1499
mp 200 1500 597
mp 1410 1442 1501
mp 1389 1404 1502
+ 1144 1
= 1504 1145
imp 1505 76
all 1506
imp 1507 76
= 1381 1144
imp 1509 76
all 1510
imp 1511 76
= 1395 1344
imp 1513 76
all 1514
imp 1515 76
+ 1344 1
= 1517 5
imp 1518 76
all 1519
imp 1520 76
imp 1521 1399
imp 1516 1522
+ 1361 1152
+ 1524 1
= 1525 17
imp 1526 76
all 1527
imp 1528 76
= 1525 5
imp 1530 76
all 1531
imp 1532 76
imp 90 1533
imp 1529 1534
all 1535
spec 107 1402 597
spec 1536 204 1537
spec 1523 205 1538
* 196 141
+ 1540 1
= 1541 1144
imp 1542 76
all 1543
imp 1544 76
= 1381 1540
imp 1546 76
all 1547
imp 1548 76
* 438 216
= 1395 1550
imp 1551 76
all 1552
imp 1553 76
+ 1550 1
= 1555 5
imp 1556 76
all 1557
imp 1558 76
imp 1559 1399
imp 1554 1560
* 193 6
spec 1536 1562 1537
spec 1561 204 1563
= 1402 1562
= 1380 1
imp 1566 1399
spec 92 1402 597
spec 1567 1562 1568
= 1 1540
mulS 193 5
law 1571
refl 1562
law 1573
subst 1570 1562 1402 1572 1574
mp 1565 1569 1575
mp 1549 1564 1576
= 369 196
imp 1578 76
all 1579
imp 1580 76
= 739 438
imp 1582 76
all 1583
imp 1584 76
= 436 5
imp 1586 76
all 1587
imp 1588 76
= 1555 439
imp 1590 76
all 1591
imp 1592 76
imp 1589 1593
imp 1585 1594
= 1237 1152
imp 1596 76
all 1597
imp 1598 76
* 1152 17
+ 1600 1
= 1601 1170
imp 1602 76
all 1603
imp 1604 76
imp 90 1605
imp 1599 1606
all 1607
+ 371 1
= 1609 94
imp 1610 76
all 1611
imp 1612 76
* 371 17
+ 1614 1
= 1615 130
imp 1616 76
all 1617
imp 1618 76
imp 90 1619
imp 1613 1620
all 1621
all 1622
spec 139 193 597
spec 1623 193 1624
spec 1608 6 1625
spec 1595 1 1626
spec 79 193 597
mp 1581 1627 1628
mp 177 1629 597
mp 1545 1577 1630
mp 1512 1539 1631
= 205 205
spec 1506 17 597
mp 1633 1634 1263
intro 1635
mp 1508 1632 1636
mp 1385 1503 1637
mp 1339 1379 1638
= 205 202
= 1145 1
imp 1641 1354
spec 92 205 597
spec 1642 202 1643
= 1 1121
refl 202
law 1646
subst 1645 202 195 597 1647
subst 1641 195 202 1648 597
mp 1640 1644 1649
mp 1335 1639 1650
mp 1329 1330 1651
intro 1652
imp 169 76
spec 191 1 597
spec 190 5 1655
mp 1654 1656 597
mp 177 1653 1657
intro 1658
dne 1659
intro 1660
intro 1661
intro 1662
gen 1663
gen 1664
gen 1665
gen 1666
gen 1667
gen 1668
mp 215 1323 1669
intro 1670
imp 496 76
spec 180 1 597
spec 179 5 1673
imp 103 76
imp 1675 1131
spec 171 5 597
spec 1676 1 1677
mp 165 1678 597
mp 169 1674 1679
imp 643 103
spec 92 5 597
spec 1681 1 1682
subst 496 1 5 597 815
mp 86 1683 1684
mp 90 597 1685
intro 1686
mp 1672 1680 1687
intro 1688
gen 1689
gen 1690
mp 192 1671 1691
intro 1692
= 142 17
imp 1694 76
all 1695
imp 1696 76
spec 154 5 597
= 436 17
imp 1699 76
all 1700
imp 1701 76
imp 90 1589
imp 1702 1703
= 194 17
imp 1705 76
all 1706
imp 1707 76
= 194 5
imp 1709 76
all 1710
imp 1711 76
imp 90 1712
imp 1708 1713
all 1714
spec 107 6 597
spec 1715 1 1716
spec 1704 5 1717
imp 643 76
imp 1719 1589
imp 103 1720
spec 180 5 597
spec 1721 1 1722
mp 90 1723 597
mp 173 1724 597
mp 177 1718 1725
mp 169 1726 597
mp 1697 1698 1727
intro 1728
dne 1729
intro 1730
intro 1731
gen 1732
gen 1733
mp 185 1693 1734
intro 1735
spec 163 1 597
mp 157 1737 597
= 194 94
imp 1739 76
all 1740
imp 1741 76
spec 1740 1 597
+ 193 5
= 1744 1
= 1 94
= 1 115
refl 117
law 1748
subst 1747 117 17 597 1749
refl 17
law 1751
subst 1746 17 117 1750 1752
= 1744 110
subst 603 5 158 597 735
+ 311 1108
+ 94 158
+ 109 6
= 1 1758
= 1758 1
+ 94 317
+ 311 5
+ 109 1762
= 1763 1
+ 311 95
+ 109 5
+ 311 1766
= 1767 317
= 110 1107
spec 15 94 597
spec 1769 1 1770
refl 1765
law 1772
subst 1768 95 1108 1771 1773
+ 109 317
+ 311 110
= 1775 1776
+ 195 8
+ 195 1
+ 5 1779
= 1778 1780
all 1781
spec 34 94 597
spec 1782 311 1783
spec 1777 1 1784
subst 1764 1765 1756 1774 1785
= 1758 110
= 6 1
+ 1 311
spec 15 1 597
spec 14 311 1790
+ 5 311
= 1 1792
= 1792 1
+ 1 0
s 1795
+ 5 0
s 1797
= 1798 158
add0 1
law 1800
refl 1796
law 1802
subst 1799 1795 1 1801 1803
addS 1 0
law 1805
subst 1794 1796 158 1804 1806
refl 1789
law 1808
subst 1793 1789 158 1807 1809
subst 1788 1789 317 1791 1810
refl 1757
law 1812
subst 1787 158 317 1811 1813
subst 1760 1761 1756 1786 1814
subst 1759 1757 1756 1815 1813
+ 322 1
+ 311 109
+ 1818 5
= 1819 1
+ 1818 1
= 1821 1776
+ 1762 1
+ 311 8
= 1823 1824
all 1825
spec 23 311 597
spec 1826 94 1827
spec 1822 1 1828
subst 1820 1765 1756 1774 1829
= 1744 13
= 193 1
+ 94 311
spec 1769 311 1770
+ 109 311
= 1 1835
= 1835 1
+ 94 0
s 1838
+ 109 0
s 1840
= 1841 158
add0 94
law 1843
refl 1839
law 1845
subst 1842 1838 94 1844 1846
addS 94 0
law 1848
subst 1837 1839 216 1847 1849
refl 1833
law 1851
subst 1836 1833 216 1850 1852
subst 1832 1833 322 1834 1853
refl 436
law 1855
subst 1831 216 322 1854 1856
subst 1745 1817 1756 1830 1857
subst 1745 1756 1757 1816 1858
subst 1754 158 5 1755 1859
subst 1745 117 17 1753 1860
mp 1699 1743 1861
intro 1862
mp 1742 597 1863
intro 1864
gen 1865
mp 161 1738 1866
intro 1867
dne 1868
mp 1702 597 1869
intro 1870
= 94 1
= 94 95
subst 496 1 0 597 815
= 1 1838
+ 17 0
add0 17
law 1877
refl 1876
law 1879
subst 1875 1876 17 1878 1880
subst 1873 0 1 1874 1881
subst 1872 25 5 597 1882
mp 37 597 1883
intro 1884
dne 1885
mp 1702 597 1886
intro 1887
mp 157 1871 1888
intro 1889
dne 1890
mp 1702 597 1891
intro 1892
gen 1893
mp 89 597 1894
intro 1895
dne 1896
intro 1897
intro 1898
gen 1899
gen 1900
mp 181 1736 1901
intro 1902
imp 177 76
= 8 141
imp 1905 76
all 1906
imp 1907 76
imp 1904 1908
all 1909
imp 171 1910
all 1911
imp 84 76
= 8 0
imp 1914 76
all 1915
imp 1916 76
imp 1913 1917
all 1918
ind 171
spec 84 1 597
mp 84 597 1921
intro 1922
dne 1923
intro 1924
gen 1925
mp 1919 1920 1926
= 25 216
imp 1928 76
all 1929
imp 1930 76
= 8 193
imp 1932 76
all 1933
imp 1934 76
spec 148 1 597
spec 147 17 1936
= 110 5
imp 1938 76
all 1939
imp 1940 76
imp 1941 76
= 8 109
imp 1943 76
all 1944
imp 1945 76
imp 1942 1946
spec 1947 1 597
= 194 6
imp 1949 76
all 1950
imp 1951 76
imp 1941 1952
spec 148 17 597
spec 1953 1 1954
mp 103 1955 597
subst 1712 158 5 1755 1956
mp 1702 597 1957
intro 1958
mp 1675 1948 1959
mp 1131 1937 1960
subst 1935 158 5 1755 1961
mp 1931 597 1962
intro 1963
gen 1964
mp 161 1738 1965
intro 1966
dne 1967
mp 1908 597 1968
intro 1969
= 8 216
imp 1971 76
all 1972
imp 1973 76
spec 84 6 597
subst 1974 0 1 1874 1975
mp 1908 597 1976
intro 1977
mp 157 1970 1978
intro 1979
dne 1980
intro 1981
gen 1982
intro 1983
gen 1984
mp 1912 1927 1985
mp 172 1903 1986
intro 1987
= 158 0
imp 1989 76
= 6 158
imp 1991 76
all 1992
imp 1993 76
imp 1990 1994
imp 163 1995
all 1996
= 0 0
imp 1998 76
= 0 158
imp 2000 76
all 2001
imp 2002 76
imp 1999 2003
ind 163
refl 0
law 2006
mp 1998 597 2007
intro 2008
dne 2009
intro 2010
mp 2004 2005 2011
= 158 158
spec 1992 1 597
refl 158
law 2015
mp 2013 2014 2016
intro 2017
intro 2018
intro 2019
gen 2020
mp 1997 2012 2021
mp 164 1988 2022
intro 2023
nz 1
law 2025
+ 5 158
= 2027 1797
+ 1 6
= 2029 1795
= 6 0
imp 2030 2031
+ 1 141
= 2033 13
= 141 5
imp 2034 2035
all 2036
spec 46 158 597
spec 2037 0 2038
spec 2032 5 2039
+ 17 6
= 2041 1
+ 141 5
= 2043 1
= 1 1876
add0 5
law 2046
refl 1797
law 2048
subst 2045 1797 5 2047 2049
subst 2044 5 1797 2050 597
+ 311 13
= 1 2043
+ 311 17
+ 2054 5
= 2055 1
+ 311 18
= 2057 317
= 25 42
spec 15 5 597
spec 2059 1 2060
refl 1824
law 2062
subst 2058 8 13 2061 2063
+ 2054 1
+ 311 25
= 2065 2066
spec 1826 5 1827
spec 2067 1 2068
subst 2056 1824 2052 2064 2069
= 2043 13
= 141 1
spec 2059 311 2060
+ 17 311
= 1 2074
= 2074 1
s 1876
= 2077 158
refl 1798
law 2079
subst 2078 1797 5 2047 2080
addS 5 0
law 2082
subst 2076 1798 6 2081 2083
refl 1792
law 2085
subst 2075 1792 6 2084 2086
subst 2072 1792 1762 2073 2087
refl 7
law 2089
subst 2071 6 1762 2088 2090
subst 2044 1823 2052 2070 2091
subst 2053 7 2052 2092 2090
+ 5 317
+ 17 1762
= 2095 1
+ 17 317
= 2097 2066
+ 94 8
+ 5 95
= 2099 2100
all 2101
spec 34 5 597
spec 2102 311 2103
spec 2098 1 2104
subst 2096 1824 2052 2064 2105
= 2041 25
refl 2027
law 2108
subst 2107 158 317 1811 2109
subst 2042 2094 2052 2106 2110
subst 2042 2052 7 2093 2111
subst 2042 7 1797 2051 2112
mp 2028 2040 2113
mp 1989 2026 2114
mp 76 597 2115
intro 2116
gen 2117
mp 152 597 2118
intro 2119
dne 2120
intro 2121
gen 2122
mp 155 2024 2123
intro 2124
= 436 141
imp 2126 76
all 2127
imp 2128 76
spec 2127 1 597
+ 216 5
= 2131 158
= 1 117
refl 25
law 2134
subst 2133 25 5 597 2135
subst 603 5 25 2136 735
= 2131 1
+ 311 42
s 25
s 117
= 1 2141
= 2141 1
+ 42 311
+ 5 94
+ 2145 311
= 2146 1
+ 1 2054
= 2094 1824
spec 34 1 597
spec 33 311 2150
spec 2149 17 2151
+ 1 2074
+ 5 1833
= 2154 8
= 95 1108
spec 15 17 597
spec 2156 311 2157
refl 2153
law 2159
subst 2155 2074 2054 2158 2160
+ 2145 1
= 2162 2100
spec 23 1 597
spec 22 17 2164
spec 2163 311 2165
subst 2147 2153 2148 2161 2166
subst 2147 2148 2139 2152 2167
s 42
= 1 2146
+ 42 0
s 2171
+ 2145 0
s 2173
= 2174 158
add0 42
law 2176
refl 2172
law 2178
subst 2175 2171 42 2177 2179
addS 42 0
law 2181
subst 2147 2172 2169 2180 2182
refl 2144
law 2184
subst 2170 2144 2169 2183 2185
= 2141 158
spec 2156 1 2157
refl 2140
law 2189
subst 2187 25 42 2188 2190
subst 2143 2169 2144 2186 2191
subst 2143 2144 2139 2168 2192
subst 2142 2140 2139 2193 2190
+ 322 5
= 2195 1
+ 311 117
= 2197 317
refl 2066
law 2199
subst 2198 25 42 2188 2200
= 1817 1765
spec 1826 17 1827
spec 2202 1 2203
subst 2196 2066 2139 2201 2204
= 2131 13
= 216 1
= 1 1833
= 1833 1
= 1839 158
refl 2077
law 2211
subst 2210 1876 17 1878 2212
addS 17 0
law 2214
subst 2209 2077 141 2213 2215
refl 2074
law 2217
subst 2208 2074 141 2216 2218
subst 2207 2074 2054 2158 2219
refl 142
law 2221
subst 2206 141 2054 2220 2222
subst 2138 2065 2139 2205 2223
subst 2138 2139 2140 2194 2224
subst 2132 25 5 2137 2225
mp 143 2130 2226
intro 2227
mp 2129 597 2228
intro 2229
gen 2230
mp 89 597 2231
intro 2232
dne 2233
intro 2234
gen 2235
gen 2236
mp 149 2125 2237
intro 2238
+ 601 1
= 2240 128
imp 2241 76
all 2242
imp 2243 76
* 437 109
+ 2245 1
= 2246 601
imp 2247 76
all 2248
imp 2249 76
* 5 94
* 109 1
+ 2251 2252
+ 601 2253
= 2254 128
spec 2248 2253 597
+ 818 57
+ 2245 2257
* 1 94
= 2258 2259
+ 195 5
+ 437 17
= 1 2262
refl 2261
law 2264
subst 2263 2261 109 597 2265
subst 808 109 2261 2266 1075
* 2262 5
+ 818 2268
+ 2245 2269
* 2262 1
= 2270 2271
= 1 1766
refl 95
law 2274
subst 2273 95 17 597 2275
subst 1746 17 95 2276 1752
= 2270 1
* 94 195
+ 2251 2279
+ 820 2280
+ 57 2281
* 2261 95
* 2262 1766
= 1 2284
= 2284 1
+ 5 195
* 2287 1108
+ 17 437
+ 5 109
* 2289 2290
= 2291 1
+ 57 2251
+ 820 2279
+ 2293 2294
* 5 17
+ 2296 818
* 5 437
* 109 437
+ 2298 2299
+ 2297 2300
= 2301 1
+ 2251 2294
+ 57 2303
+ 818 2300
+ 2296 2305
+ 2296 1
= 2306 2307
+ 2298 1
+ 818 2309
+ 818 1
+ 2298 2311
= 2310 2312
+ 2279 8
+ 2279 1
+ 5 2315
= 2314 2316
all 2317
spec 34 2251 597
spec 2318 820 2319
spec 2313 2279 2320
refl 2304
law 2322
subst 2308 2303 2281 2321 2323
+ 2297 1
+ 2296 2311
= 2325 2326
* 17 94
+ 2328 5
+ 2329 1
+ 2328 8
= 2330 2331
all 2332
spec 23 57 597
spec 2333 2251 2334
spec 2327 2294 2335
subst 2302 2304 2282 2324 2336
* 5 1108
* 195 1108
+ 2338 2339
* 17 2290
* 437 2290
+ 2341 2342
= 2343 1
+ 2293 2339
+ 2297 2342
= 2346 2325
= 2342 1
+ 819 601
* 437 5
+ 2350 2245
= 2351 1
+ 820 601
+ 2298 2245
= 2354 2309
* 437 1
* 1 437
= 2356 2357
spec 59 195 597
spec 2358 94 2359
refl 2353
law 2361
subst 2355 601 2279 2360 2362
+ 1 2245
= 2351 2364
spec 2358 1 2359
refl 2349
law 2367
subst 2365 819 820 2366 2368
subst 2352 2353 2294 2363 2369
* 437 8
+ 2350 2356
= 2371 2372
* 507 8
* 507 5
* 507 1
+ 2375 2376
= 2374 2377
all 2378
spec 67 195 597
spec 2379 1 2380
spec 2373 94 2381
subst 2348 2349 2294 2370 2382
refl 2345
law 2384
subst 2347 2339 2294 2383 2385
+ 1 2342
= 2343 2387
= 2341 1
+ 52 2251
+ 62 818
+ 1 818
= 2391 2392
* 1 17
= 63 2394
spec 59 5 597
spec 2395 1 2396
refl 2390
law 2398
subst 2393 52 57 2397 2399
* 94 8
+ 130 737
= 2401 2402
all 2403
spec 67 5 597
spec 2404 1 2405
spec 65 94 2406
subst 2389 2390 2293 2400 2407
refl 2340
law 2409
subst 2388 2338 2293 2408 2410
subst 2344 2345 2295 2386 2411
* 2289 1
+ 63 2356
= 2413 2414
* 117 1
+ 737 52
= 2416 2417
all 2418
spec 73 5 597
spec 2419 195 2420
spec 2415 1108 2421
subst 2292 2340 2295 2412 2422
subst 2292 2295 2282 2337 2423
* 2287 95
* 2289 1766
= 2426 2413
refl 2425
law 2428
subst 2427 95 1108 1771 2429
* 1 1766
= 2284 2431
+ 437 1
+ 1 437
= 2433 2434
spec 15 195 597
spec 2435 5 2436
refl 2283
law 2438
subst 2432 2261 2287 2437 2439
subst 2286 2425 2288 2430 2440
subst 2286 2288 2282 2424 2441
subst 2285 2283 2282 2442 2439
+ 820 2251
+ 57 2444
+ 2279 2445
+ 2298 818
+ 2296 2447
+ 2299 2448
= 2449 1
+ 2279 2444
+ 57 2451
+ 2299 2447
+ 2296 2453
= 2454 2307
= 2453 1
+ 2279 2251
+ 820 2457
+ 2299 818
+ 2298 2459
= 2460 2309
+ 2299 1
+ 1 2299
= 2462 2463
spec 15 2279 597
spec 2464 2251 2465
refl 2458
law 2467
subst 2461 2457 2280 2466 2468
+ 2299 2309
+ 2298 2462
= 2470 2471
* 195 507
+ 2473 8
+ 2473 1
+ 5 2475
= 2474 2476
all 2477
spec 34 2279 597
spec 2478 820 2479
spec 2472 2251 2480
subst 2456 2458 2281 2469 2481
refl 2452
law 2483
subst 2455 2451 2281 2482 2484
+ 2299 2307
+ 2296 2462
= 2486 2487
spec 2478 57 2479
spec 2488 2444 2489
subst 2450 2452 2282 2485 2490
* 2261 1
+ 2251 2492
+ 2279 2493
+ 2299 2269
= 2495 2462
= 2269 1
+ 57 820
+ 2251 2498
+ 2296 2298
+ 818 2500
= 2501 1
+ 2251 820
+ 57 2503
+ 818 2298
+ 2296 2505
= 2506 2307
= 2311 2392
spec 15 2251 597
spec 2508 820 2509
refl 2504
law 2511
subst 2507 2503 2444 2510 2512
+ 818 2307
= 2514 2326
spec 2318 57 2319
spec 2515 820 2516
subst 2502 2504 2445 2513 2517
= 2269 2311
= 2268 1
* 2287 1
* 2289 5
= 2522 1
+ 52 819
+ 62 2350
= 2525 1
+ 57 819
+ 2296 2350
= 2528 2307
refl 2527
law 2530
subst 2529 819 820 2366 2531
+ 1 2350
= 2525 2533
refl 2524
law 2535
subst 2534 52 57 2397 2536
subst 2526 2527 2498 2532 2537
spec 2415 1 2421
subst 2523 2524 2498 2538 2539
= 2268 57
refl 2492
law 2542
subst 2541 2261 2287 2437 2543
subst 2520 2521 2498 2540 2544
refl 2493
law 2546
subst 2519 2492 2498 2545 2547
subst 2497 2499 2445 2518 2548
refl 2494
law 2550
subst 2496 2493 2445 2549 2551
+ 1 2269
= 2270 2553
+ 601 2493
refl 2555
law 2556
subst 2554 601 2279 2360 2557
subst 2278 2494 2446 2552 2558
subst 2278 2446 2282 2491 2559
subst 2278 2282 2283 2443 2560
subst 2272 95 17 2277 2561
subst 2260 2261 109 2267 2562
mp 2255 2256 2563
intro 2564
mp 2250 597 2565
intro 2566
gen 2567
mp 98 597 2568
intro 2569
dne 2570
mp 2244 597 2571
intro 2572
gen 2573
mp 113 597 2574
intro 2575
dne 2576
intro 2577
intro 2578
gen 2579
gen 2580
gen 2581
gen 2582
mp 140 2239 2583
intro 2584
+ 195 94
+ 2586 1
= 2587 115
imp 2588 76
all 2589
imp 2590 76
+ 437 109
+ 2592 1
= 2593 2586
imp 2594 76
all 2595
imp 2596 76
+ 2586 8
= 2598 115
spec 2595 8 597
+ 2592 18
= 2601 1108
+ 2262 1
= 2601 2603
= 2601 1
+ 94 195
+ 5 2606
+ 1 2607
+ 2261 95
+ 2262 1766
= 1 2610
= 2610 1
+ 2287 1108
+ 2289 2290
= 2614 1
+ 1 2606
+ 5 2616
spec 2102 1 2103
spec 32 2606 2618
+ 195 1108
+ 5 2620
+ 437 2290
+ 17 2622
= 2623 25
= 2622 1
+ 1 2586
+ 5 2592
= 2627 8
spec 2435 94 2436
refl 2626
law 2630
subst 2628 2586 2606 2629 2631
+ 437 8
+ 5 2433
= 2633 2634
+ 507 8
+ 507 1
+ 5 2637
= 2636 2638
all 2639
spec 34 195 597
spec 2640 1 2641
spec 2635 94 2642
subst 2625 2626 2616 2632 2643
refl 2621
law 2645
subst 2624 2620 2616 2644 2646
+ 2289 1
+ 17 2433
= 2648 2649
+ 117 1
= 2651 2099
all 2652
spec 23 5 597
spec 2653 195 2654
spec 2650 1108 2655
subst 2615 2621 2617 2647 2656
subst 2615 2617 2608 2619 2657
+ 2287 95
+ 2289 1766
= 2660 2648
refl 2659
law 2662
subst 2661 95 1108 1771 2663
+ 1 1766
= 2610 2665
refl 2609
law 2667
subst 2666 2261 2287 2437 2668
subst 2612 2659 2613 2664 2669
subst 2612 2613 2608 2658 2670
subst 2611 2609 2608 2671 2668
+ 2606 13
+ 109 437
+ 5 17
+ 2674 2675
= 2676 1
+ 1 2287
+ 94 2678
+ 5 2289
+ 109 2680
= 2681 1
+ 94 2287
+ 1 2683
+ 109 2289
+ 5 2685
= 2686 8
+ 109 25
+ 17 110
= 2688 2689
spec 1782 5 1783
spec 2690 195 2691
refl 2684
law 2693
subst 2687 2683 2607 2692 2694
+ 109 8
+ 5 110
= 2696 2697
spec 1782 1 1783
spec 2698 2287 2699
subst 2682 2684 2608 2695 2700
+ 195 13
+ 94 2702
+ 437 2675
+ 109 2704
= 2705 110
= 2704 1
+ 1 2261
+ 5 2262
= 2709 8
refl 2708
law 2711
subst 2710 2261 2287 2437 2712
spec 2635 5 2642
subst 2707 2708 2678 2713 2714
refl 2703
law 2716
subst 2706 2702 2678 2715 2717
+ 2674 1
+ 109 2433
= 2719 2720
+ 2261 1
= 2722 1778
all 2723
spec 23 94 597
spec 2724 195 2725
spec 2721 13 2726
subst 2677 2703 2679 2718 2727
subst 2677 2679 2608 2701 2728
+ 2606 8
+ 2674 18
= 2731 2719
refl 2730
law 2733
subst 2732 8 13 2061 2734
+ 1 18
= 2601 2736
refl 2598
law 2738
subst 2737 2586 2606 2629 2739
subst 2605 2730 2673 2735 2740
subst 2605 2673 2608 2729 2741
subst 2605 2608 2609 2672 2742
subst 2604 95 17 2277 2743
subst 2602 2261 109 2267 2744
mp 2599 2600 2745
intro 2746
mp 2597 597 2747
intro 2748
gen 2749
mp 98 597 2750
intro 2751
dne 2752
mp 2591 597 2753
intro 2754
gen 2755
mp 113 597 2756
intro 2757
dne 2758
intro 2759
intro 2760
gen 2761
gen 2762
gen 2763
gen 2764
mp 127 2585 2765
intro 2766
= 110 17
imp 2768 76
all 2769
imp 2770 76
= 1779 94
imp 2772 76
all 2773
imp 2774 76
= 2696 17
spec 2773 8 597
+ 195 18
= 2778 1
= 2778 13
= 1 109
+ 195 17
= 1 2782
refl 1766
law 2784
subst 2783 1766 94 597 2785
refl 94
law 2787
subst 2781 94 1766 2786 2788
+ 1 2290
+ 1766 1
+ 2782 5
= 1 2792
= 2792 1
+ 2290 1
+ 17 195
+ 2796 5
= 2797 1
+ 5 1107
spec 32 109 2618
+ 17 2261
= 2801 25
= 1779 1112
spec 15 109 597
spec 2803 1 2804
refl 2697
law 2806
subst 2802 110 1107 2805 2807
+ 2796 1
+ 17 1779
= 2809 2810
spec 2653 109 2654
spec 2811 1 2812
subst 2798 2697 2799 2808 2813
subst 2798 2799 2790 2800 2814
= 2792 13
spec 2803 5 2804
refl 2791
law 2818
subst 2816 1766 2290 2817 2819
subst 2794 2795 2790 2815 2820
subst 2793 2791 2790 2821 2819
+ 109 13
+ 195 2675
= 2824 1
+ 5 2782
= 2826 8
refl 2665
law 2828
subst 2827 1766 2290 2817 2829
all 2635
spec 34 109 597
spec 2831 1 2832
spec 1781 5 2833
subst 2825 2665 2790 2830 2834
= 2778 1779
refl 2696
law 2837
subst 2836 8 13 2061 2838
subst 2779 2823 2790 2835 2839
subst 2779 2790 2791 2822 2840
subst 2780 1766 94 2789 2841
subst 2779 95 17 2277 2842
mp 2776 2777 2843
intro 2844
mp 2775 597 2845
intro 2846
gen 2847
mp 98 597 2848
intro 2849
dne 2850
mp 2771 597 2851
intro 2852
gen 2853
mp 98 597 2854
intro 2855
dne 2856
intro 2857
intro 2858
gen 2859
gen 2860
gen 2861
mp 108 2767 2862
intro 2863
= 1797 1
spec 88 0 597
= 1876 1
subst 2867 5 1 597 2047
mp 2865 2866 2868
intro 2869
intro 2870
gen 2871
gen 2872
mp 93 2864 2873
intro 2874
spec 82 1 597
spec 3 1 597
mp 3 2876 2877
intro 2878
gen 2879
mp 85 2875 2880
intro 2881
= 1795 1
spec 77 0 597
mp 2883 2884 1801
intro 2885
gen 2886
mp 80 2882 2887
intro 2888
+ 94 17
* 2890 5
= 2891 1
* 1 18
* 5 2890
= 2894 1
+ 2394 57
+ 2251 2296
= 2897 1
+ 63 57
+ 130 2296
+ 130 1
= 2900 2901
spec 59 1 597
spec 58 5 2903
refl 2899
law 2905
subst 2902 57 52 2904 2906
+ 1 2296
= 2897 2908
spec 58 17 2903
refl 2896
law 2911
subst 2909 2394 63 2910 2912
subst 2898 2899 70 2907 2913
* 5 95
+ 2251 52
= 2915 2916
spec 67 1 597
spec 66 17 2918
spec 2917 5 2919
subst 2895 2896 70 2914 2920
* 2890 1
* 1 2890
= 2922 2923
spec 59 18 597
spec 2924 1 2925
subst 2892 2893 70 2921 2926
gen 2927
gen 2928
gen 2929
mp 74 2889 2930
intro 2931
* 17 2027
* 17 158
+ 62 2934
= 2933 2935
imp 65 2936
all 2937
* 5 1795
* 5 0
+ 52 2940
= 2939 2941
ind 65
* 17 1797
= 2944 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2948 2949
* 17 0
= 1 2951
mul0 5
law 2953
refl 2940
law 2955
subst 2952 2940 0 2954 2956
refl 2947
law 2958
subst 2950 0 2940 2957 2959
= 1 2948
add0 52
law 2962
subst 2961 2947 52 2963 2959
subst 2946 2947 2941 2960 2964
= 2944 63
refl 2939
law 2967
subst 2966 1795 1 1801 2968
subst 2945 52 2941 2965 2969
mp 2942 2943 2970
* 94 2041
= 2972 1
* 17 9
s 18
* 94 2975
= 2976 1
+ 61 17
* 94 18
+ 2979 94
= 2980 1
+ 64 17
* 94 17
+ 2983 130
+ 2984 94
= 2985 1
+ 63 17
+ 62 2987
+ 130 94
+ 2983 2989
+ 2983 1
= 2990 2991
* 94 6
= 1 2993
mulS 17 1
law 2995
refl 2934
law 2997
subst 2994 2934 2987 2996 2998
refl 2988
law 3000
subst 2992 2987 2934 2999 3001
+ 2984 1
+ 2983 2901
= 3003 3004
* 109 94
+ 3006 5
+ 3007 1
+ 3006 8
= 3008 3009
all 3010
spec 23 62 597
spec 3011 63 3012
spec 3005 17 3013
subst 2986 2988 2935 3002 3014
= 2980 1108
refl 2978
law 3017
subst 3016 61 64 597 3018
subst 2981 2982 2935 3015 3019
mulS 17 8
law 3021
subst 2977 2978 2935 3020 3022
= 2972 737
addS 5 1
law 3025
refl 2933
law 3027
subst 3024 2027 9 3026 3028
subst 2973 2974 2935 3023 3029
intro 3030
gen 3031
mp 2938 2971 3032
gen 3033
gen 3034
mp 68 2932 3035
intro 3036
* 5 158
* 158 5
= 3038 3039
imp 58 3040
all 3041
* 1 0
= 3043 48
ind 58
= 2940 1
* 0 5
= 1 3047
spec 49 1 597
refl 48
law 3050
subst 3048 48 0 3049 3051
mul0 1
law 3053
subst 3046 0 48 3052 3054
mp 3044 3045 3055
* 17 6
= 3057 1
+ 52 5
+ 62 17
= 3060 1
+ 57 5
* 6 17
= 1 3063
spec 55 1 597
spec 54 5 3065
refl 3039
law 3067
subst 3064 3039 3062 3066 3068
= 3060 42
refl 3059
law 3071
subst 3070 52 57 597 3072
subst 3061 3062 3039 3069 3073
mulS 5 1
law 3075
subst 3058 3059 3039 3074 3076
intro 3077
gen 3078
mp 3042 3056 3079
gen 3080
mp 60 3037 3081
intro 3082
* 6 158
+ 3038 158
= 3084 3085
imp 54 3086
all 3087
* 158 0
+ 3043 0
= 3089 3090
ind 54
* 6 0
= 3093 1
= 0 1
+ 2940 0
= 1 3096
add0 3043
law 3098
refl 3090
law 3100
subst 3097 3090 3043 3099 3101
= 1 2940
refl 3043
law 3104
subst 3103 3043 0 3054 3105
subst 3095 3043 3090 3102 3106
mul0 158
law 3108
subst 3094 0 3090 3107 3109
mp 3091 3092 3110
* 141 6
= 3112 1
+ 51 6
+ 346 141
= 3115 1
+ 53 6
+ 62 5
+ 3118 141
= 3119 1
+ 53 5
s 3121
+ 3118 17
s 3123
= 3124 1
+ 3059 1
s 3126
+ 3060 5
s 3128
= 3129 1
+ 3059 158
+ 3060 6
= 3132 2029
= 1 3057
refl 3038
law 3135
subst 3134 3038 3059 3076 3136
refl 3131
law 3138
subst 3133 3059 3038 3137 3139
= 1 3132
addS 3059 1
law 3142
subst 3141 3131 3127 3143 3139
subst 3130 3131 3085 3140 3144
= 3124 158
+ 3118 1
+ 2949 5
= 3147 3148
+ 2983 5
+ 3150 1
+ 2991 5
= 3151 3152
all 3153
spec 29 52 597
spec 3154 1 3155
spec 3149 5 3156
refl 3122
law 3158
subst 3146 3121 3126 3157 3159
subst 3125 3127 3085 3145 3160
addS 53 5
law 3162
subst 3120 3122 3085 3161 3163
= 3115 2033
refl 3114
law 3166
subst 3165 51 53 597 3167
subst 3116 3117 3085 3164 3168
mulS 6 1
law 3170
subst 3113 3114 3085 3169 3171
intro 3172
gen 3173
mp 3088 3111 3174
gen 3175
mp 56 3083 3176
intro 3177
* 0 158
= 3179 0
imp 49 3180
all 3181
* 0 0
= 3183 0
ind 49
mul0 0
law 3186
mp 3184 3185 3187
* 0 6
= 3189 1
+ 48 0
+ 3047 0
= 3192 1
add0 48
law 3194
subst 3193 48 0 597 3195
mulS 0 1
law 3197
subst 3190 3191 0 3196 3198
intro 3199
gen 3200
mp 3182 3188 3201
mp 50 3178 3202
intro 3203
= 95 25
imp 3205 1104
= 110 8
= 109 5
imp 3207 3208
all 3209
spec 40 17 597
spec 3210 5 3211
spec 3206 1 3212
= 117 1
= 2145 1
spec 14 5 1790
subst 3215 13 8 3216 597
subst 3214 42 8 3217 2188
mp 36 3213 3218
intro 3219
gen 3220
gen 3221
gen 3222
mp 47 3204 3223
intro 3224
+ 17 158
= 3226 2027
imp 3227 37
imp 38 3228
all 3229
= 1797 1795
imp 3231 86
ind 38
subst 2867 1795 1 1801 597
subst 643 1797 1 3234 2050
intro 3235
mp 3232 3233 3236
= 2140 9
inj 25 8
law 3239
+ 94 6
= 3241 1
subst 3242 2027 9 3026 597
= 1 3241
addS 17 1
law 3245
refl 3226
law 3247
subst 3244 3226 2140 3246 3248
subst 2143 3226 9 3243 3249
mp 3238 3240 3250
mp 36 597 3251
intro 3252
intro 3253
gen 3254
mp 3230 3237 3255
gen 3256
gen 3257
mp 41 3225 3258
intro 3259
+ 94 18
= 3261 1
+ 2890 5
= 3263 1
+ 2675 1
+ 17 94
+ 3266 1
+ 17 95
= 3267 3268
spec 2653 17 2654
spec 3269 1 3270
= 3263 13
spec 2156 5 2157
refl 19
law 3274
subst 3272 18 2675 3273 3275
subst 3264 3265 31 3271 3276
= 1 3263
+ 2890 1
+ 94 25
= 3279 3280
= 2791 2696
all 3282
spec 23 17 597
spec 3283 5 3284
spec 3281 1 3285
subst 3278 19 20 3286 3275
subst 3262 19 31 3277 3287
gen 3288
gen 3289
gen 3290
mp 35 3260 3291
intro 3292
+ 17 13
+ 117 17
= 1 3295
spec 3283 1 3284
spec 2652 5 3297
refl 26
law 3299
subst 3296 26 3294 3298 3300
= 3261 95
refl 20
law 3303
subst 3302 8 13 2061 3304
subst 3262 3294 26 3301 3305
subst 3264 20 26 3306 3286
gen 3307
gen 3308
gen 3309
mp 30 3293 3310
intro 3311
+ 18 158
+ 17 2027
= 3313 3314
imp 21 3315
all 3316
+ 8 0
+ 5 1795
= 3318 3319
ind 21
+ 18 0
= 3322 1
= 18 25
= 1 1797
refl 1795
law 3326
subst 3325 1795 1 1801 3327
refl 8
law 3329
subst 3324 1 1795 3328 3330
add0 8
law 3332
subst 3323 8 3319 3331 3333
mp 3320 3321 3334
+ 2890 6
= 3336 1
s 19
s 3263
= 3339 1
s 20
s 3261
= 3342 1
+ 17 9
+ 94 2975
= 3345 95
= 1 2041
subst 3347 2027 9 3026 2109
refl 3344
law 3349
subst 3346 9 2027 3348 3350
= 1 3345
addS 17 8
law 3353
subst 3352 3344 3341 3354 3350
subst 3343 3344 3314 3351 3355
= 3339 158
refl 3338
law 3358
subst 3357 19 20 597 3359
subst 3340 3341 3314 3356 3360
addS 18 1
law 3362
subst 3337 3338 3314 3361 3363
intro 3364
gen 3365
mp 3317 3335 3366
gen 3367
gen 3368
mp 24 3312 3369
intro 3370
+ 158 5
= 2027 3372
imp 14 3373
all 3374
= 1795 2
ind 14
+ 0 5
= 1 3378
refl 2
law 3380
subst 3379 2 1 2877 3381
subst 2865 1 2 3382 1801
mp 3376 3377 3383
= 2975 1
s 13
+ 6 17
= 1 3387
spec 11 1 597
spec 10 5 3389
refl 3372
law 3391
subst 3388 3372 3386 3390 3392
= 2975 158
refl 9
law 3395
subst 3394 8 13 597 3396
subst 3385 3386 3372 3393 3397
subst 2042 9 3372 3398 3026
intro 3399
gen 3400
mp 3375 3384 3401
gen 3402
mp 16 3371 3403
intro 3404
+ 6 158
s 2027
= 3406 3407
imp 10 3408
all 3409
+ 158 0
= 3411 1796
ind 10
+ 6 0
= 3414 1
subst 1991 1 1795 3328 2016
add0 158
law 3417
subst 3415 158 1796 3416 3418
mp 3412 3413 3419
+ 141 6
= 3421 1
s 7
s 2043
= 3424 1
s 9
s 2975
= 3427 158
refl 3426
law 3429
subst 3428 9 2027 3348 3430
= 3424 158
refl 3423
law 3433
subst 3432 7 9 597 3434
subst 3425 3426 3407 3431 3435
addS 6 1
law 3437
subst 3422 3423 3407 3436 3438
intro 3439
gen 3440
mp 3410 3420 3441
gen 3442
mp 12 3405 3443
intro 3444
+ 0 158
= 3446 158
imp 3 3447
all 3448
+ 0 0
= 3450 0
ind 3
add0 0
law 3453
mp 3451 3452 3454
+ 0 6
= 3456 1
s 2
s 3378
= 3459 158
refl 3458
law 3461
subst 3460 2 1 597 3462
addS 0 1
law 3464
subst 3457 3458 158 3463 3465
intro 3466
gen 3467
mp 3449 3455 3468
mp 4 3445 3469"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((((Nat.succ 0) + n2) = n0) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ 0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * n1) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n0)))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n5)) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((((Nat.succ 0) + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ 0)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n4)) → False)) → False) → False)) → False) → (n3 = (n2 * n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ 0))) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((((Nat.succ 0) + n2) = n0) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * n1) = n3))))))))))) → (n1 = n0)))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n5)))) ∧ ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ 0))) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((((Nat.succ 0) + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ 0))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n3 = (n5 * n6)))))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n4)))) → (n3 = (n2 * n4)))))))))) :=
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
