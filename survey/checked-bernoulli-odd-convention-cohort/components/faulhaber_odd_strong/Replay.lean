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
v n8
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
v n22
* 33 74
s 75
= 57 76
imp 77 5
all 78
imp 79 5
v n23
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
+ 3 0
v n13
= 105 106
s 10
+ 108 1
= 109 14
imp 110 5
all 111
imp 112 5
+ 20 10
= 19 114
imp 115 5
all 116
imp 117 5
imp 118 5
imp 113 119
imp 120 5
v n18
= 57 122
imp 123 5
all 124
imp 125 5
* 56 0
s 127
= 50 128
imp 129 5
all 130
imp 131 5
* 1 128
+ 133 12
= 29 134
imp 135 5
all 136
imp 137 5
imp 138 5
imp 132 139
imp 140 5
* 56 12
s 142
+ 143 1
s 56
* 145 0
s 146
= 144 147
imp 148 5
all 149
imp 150 5
* 1 147
+ 152 142
= 29 153
imp 154 5
all 155
imp 156 5
imp 157 5
imp 151 158
imp 159 5
imp 141 160
imp 126 161
all 162
all 163
+ 33 1
v n16
s 166
* 167 12
s 168
= 165 169
imp 170 5
all 171
imp 172 5
* 1 169
+ 174 32
= 19 175
imp 176 5
all 177
imp 178 5
imp 179 5
imp 173 180
imp 181 5
imp 182 5
imp 164 183
imp 184 5
imp 185 5
imp 121 186
imp 187 5
imp 188 5
all 189
imp 190 5
imp 191 5
all 192
imp 193 5
= 57 106
imp 195 5
all 196
imp 197 5
imp 198 161
all 199
all 200
v n11
s 202
* 203 12
s 204
= 31 205
imp 206 5
all 207
imp 208 5
* 1 205
+ 210 29
= 19 211
imp 212 5
all 213
imp 214 5
imp 215 5
imp 209 216
imp 217 5
imp 218 5
imp 201 219
imp 220 5
imp 221 5
imp 121 222
imp 223 5
imp 224 5
all 225
imp 226 5
imp 227 5
all 228
imp 229 5
= 57 3
imp 231 5
all 232
imp 233 5
imp 234 161
all 235
all 236
+ 58 1
s 51
* 239 12
s 240
= 238 241
imp 242 5
all 243
imp 244 5
* 1 241
+ 246 0
= 19 247
imp 248 5
all 249
imp 250 5
imp 251 5
imp 245 252
imp 253 5
imp 254 5
imp 237 255
imp 256 5
imp 257 5
imp 121 258
imp 259 5
imp 260 5
all 261
imp 262 5
imp 263 5
all 264
imp 265 5
* 12 1
* 267 29
= 268 19
imp 269 5
imp 266 270
imp 271 5
imp 272 5
imp 230 273
imp 274 5
imp 275 5
imp 194 276
imp 277 5
imp 278 5
imp 107 279
imp 280 5
imp 281 5
all 282
imp 283 5
imp 284 5
all 285
imp 286 5
imp 287 5
all 288
imp 289 5
imp 290 5
all 291
imp 292 5
imp 104 293
imp 294 5
imp 99 295
imp 296 5
= 19 267
imp 298 5
imp 297 299
imp 300 5
imp 301 5
imp 90 302
imp 303 5
imp 304 5
all 305
imp 306 5
imp 307 5
all 308
imp 309 5
+ 19 12
s 311
+ 312 1
s 58
* 314 29
s 315
= 313 316
imp 317 5
all 318
imp 319 5
* 1 316
+ 321 311
= 32 322
imp 323 5
all 324
imp 325 5
imp 326 5
imp 320 327
imp 328 5
imp 329 5
imp 310 330
imp 331 5
imp 332 5
imp 73 333
imp 334 5
imp 335 5
all 336
imp 337 5
imp 338 5
all 339
imp 340 5
imp 55 341
all 342
imp 343 5
imp 48 344
imp 345 5
imp 346 5
imp 28 347
imp 348 5
imp 349 5
all 350
imp 351 5
imp 352 5
all 353
imp 354 5
= 238 35
imp 356 5
all 357
imp 358 5
+ 40 0
= 19 360
imp 361 5
all 362
imp 363 5
imp 364 5
imp 359 365
imp 366 5
v n20
* 33 368
s 369
= 57 370
imp 371 5
all 372
imp 373 5
v n21
* 1 370
+ 376 19
= 375 377
imp 378 5
all 379
imp 380 5
imp 381 5
imp 374 382
imp 383 5
imp 384 302
imp 385 5
imp 386 5
all 387
imp 388 5
imp 389 5
all 390
imp 391 5
imp 392 330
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
imp 367 406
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
* 19 51
+ 1 418
= 12 419
imp 417 420
imp 355 421
imp 8 422
all 423
all 424
all 425
* 33 122
s 427
= 57 428
imp 429 5
all 430
imp 431 5
v n19
* 1 428
+ 434 19
= 433 435
imp 436 5
all 437
imp 438 5
imp 439 5
imp 432 440
imp 441 5
imp 442 302
imp 443 5
imp 444 5
all 445
imp 446 5
imp 447 5
all 448
imp 449 5
imp 450 330
imp 451 5
imp 452 5
imp 73 453
imp 454 5
imp 455 5
all 456
imp 457 5
imp 458 5
all 459
imp 460 5
imp 55 461
all 462
imp 463 5
imp 48 464
imp 465 5
imp 466 5
imp 28 467
imp 468 5
imp 469 5
all 470
imp 471 5
imp 472 5
all 473
imp 474 5
* 33 166
s 476
= 57 477
imp 478 5
all 479
imp 480 5
v n17
* 1 477
+ 483 19
= 482 484
imp 485 5
all 486
imp 487 5
imp 488 5
imp 481 489
imp 490 5
imp 491 302
imp 492 5
imp 493 5
all 494
imp 495 5
imp 496 5
all 497
imp 498 5
imp 499 330
imp 500 5
imp 501 5
imp 73 502
imp 503 5
imp 504 5
all 505
imp 506 5
imp 507 5
all 508
imp 509 5
imp 55 510
all 511
imp 512 5
imp 367 513
imp 514 5
imp 515 5
imp 28 516
imp 517 5
imp 518 5
all 519
imp 520 5
imp 521 5
all 522
imp 523 5
= 19 10
+ 1 51
= 12 526
imp 525 527
imp 525 5
= 12 1
imp 529 530
imp 531 5
imp 528 532
imp 533 5
imp 524 534
imp 475 535
imp 8 536
all 537
all 538
all 539
v n7
= 57 541
imp 542 5
all 543
imp 544 5
* 56 91
s 546
= 50 547
imp 548 5
all 549
imp 550 5
* 1 547
+ 552 12
= 202 553
imp 554 5
all 555
imp 556 5
imp 557 5
imp 551 558
imp 559 5
* 30 166
s 561
= 57 562
imp 563 5
all 564
imp 565 5
* 1 562
+ 567 19
= 482 568
imp 569 5
all 570
imp 571 5
imp 572 5
imp 566 573
imp 574 5
v n14
* 30 576
s 577
= 50 578
imp 579 5
all 580
imp 581 5
v n15
* 1 578
+ 584 12
= 583 585
imp 586 5
all 587
imp 588 5
imp 589 5
imp 582 590
imp 591 5
+ 1 1
= 29 593
imp 594 5
all 595
imp 596 5
= 19 12
imp 597 598
imp 597 5
= 19 1
imp 600 601
imp 602 5
imp 599 603
imp 604 5
imp 605 5
imp 592 606
imp 607 5
imp 608 5
imp 575 609
imp 610 5
imp 611 5
all 612
imp 613 5
imp 614 5
all 615
imp 616 5
imp 560 617
imp 545 618
all 619
all 620
* 56 3
s 622
= 50 623
imp 624 5
all 625
imp 626 5
v n9
* 1 623
+ 629 12
= 628 630
imp 631 5
all 632
imp 633 5
imp 634 5
imp 627 635
imp 636 5
= 57 578
imp 638 5
all 639
imp 640 5
+ 584 19
= 583 642
imp 643 5
all 644
imp 645 5
imp 646 5
imp 641 647
imp 648 5
= 50 562
imp 650 5
all 651
imp 652 5
+ 567 12
= 482 654
imp 655 5
all 656
imp 657 5
imp 658 5
imp 653 659
imp 660 5
imp 661 606
imp 662 5
imp 663 5
imp 649 664
imp 665 5
imp 666 5
all 667
imp 668 5
imp 669 5
all 670
imp 671 5
imp 637 672
imp 545 673
all 674
all 675
= 238 32
imp 677 5
all 678
imp 679 5
= 2 32
imp 681 5
all 682
imp 683 5
= 11 32
imp 685 5
all 686
imp 687 5
= 109 32
imp 689 5
all 690
imp 691 5
= 109 0
imp 693 5
all 694
imp 695 5
= 0 593
imp 697 5
all 698
imp 699 5
imp 700 5
= 238 51
imp 702 5
all 703
imp 704 5
* 58 583
s 706
= 57 707
imp 708 5
all 709
imp 710 5
* 1 707
+ 712 19
= 166 713
imp 714 5
all 715
imp 716 5
imp 717 5
imp 711 718
imp 719 5
* 58 106
s 721
= 50 722
imp 723 5
all 724
imp 725 5
* 1 722
+ 727 12
= 576 728
imp 729 5
all 730
imp 731 5
imp 732 5
imp 726 733
imp 734 5
imp 735 530
imp 720 736
imp 701 737
imp 696 738
imp 705 739
all 740
all 741
all 742
v n12
* 58 744
s 745
= 57 746
imp 747 5
all 748
imp 749 5
* 1 746
+ 751 19
= 106 752
imp 753 5
all 754
imp 755 5
imp 756 5
imp 750 757
imp 758 5
* 58 91
s 760
= 50 761
imp 762 5
all 763
imp 764 5
* 1 761
+ 766 12
= 202 767
imp 768 5
all 769
imp 770 5
imp 771 5
imp 765 772
imp 773 5
imp 774 530
imp 759 775
imp 743 776
imp 701 777
imp 696 778
imp 692 779
imp 688 780
imp 684 781
imp 680 782
imp 676 783
imp 621 784
imp 540 785
imp 426 786
all 787
all 788
all 789
all 790
all 791
all 792
all 793
all 794
all 795
all 796
all 797
all 798
all 799
* 33 433
s 801
= 57 802
imp 803 5
all 804
imp 805 5
* 1 802
+ 807 19
= 368 808
imp 809 5
all 810
imp 811 5
imp 812 5
imp 806 813
imp 814 5
imp 815 302
imp 816 5
imp 817 5
all 818
imp 819 5
imp 820 5
all 821
imp 822 5
imp 823 330
imp 824 5
imp 825 5
imp 73 826
imp 827 5
imp 828 5
all 829
imp 830 5
imp 831 5
all 832
imp 833 5
imp 55 834
all 835
imp 836 5
imp 48 837
imp 838 5
imp 839 5
imp 28 840
imp 841 5
imp 842 5
all 843
imp 844 5
imp 845 5
all 846
imp 847 5
* 33 482
s 849
= 57 850
imp 851 5
all 852
imp 853 5
* 1 850
+ 855 19
= 122 856
imp 857 5
all 858
imp 859 5
imp 860 5
imp 854 861
imp 862 5
imp 863 302
imp 864 5
imp 865 5
all 866
imp 867 5
imp 868 5
all 869
imp 870 5
imp 871 330
imp 872 5
imp 873 5
imp 73 874
imp 875 5
imp 876 5
all 877
imp 878 5
imp 879 5
all 880
imp 881 5
imp 55 882
all 883
imp 884 5
imp 367 885
imp 886 5
imp 887 5
imp 28 888
imp 889 5
imp 890 5
all 891
imp 892 5
imp 893 5
all 894
imp 895 5
* 19 0
+ 1 897
= 12 898
imp 896 899
imp 848 900
imp 684 901
all 902
all 903
all 904
* 33 583
s 906
= 57 907
imp 908 5
all 909
imp 910 5
* 1 907
+ 912 19
= 166 913
imp 914 5
all 915
imp 916 5
imp 917 5
imp 911 918
imp 919 5
imp 920 302
imp 921 5
imp 922 5
all 923
imp 924 5
imp 925 5
all 926
imp 927 5
imp 928 330
imp 929 5
imp 930 5
imp 73 931
imp 932 5
imp 933 5
all 934
imp 935 5
imp 936 5
all 937
imp 938 5
imp 55 939
all 940
imp 941 5
imp 48 942
imp 943 5
imp 944 5
imp 28 945
imp 946 5
imp 947 5
all 948
imp 949 5
imp 950 5
all 951
imp 952 5
* 33 106
s 954
= 57 955
imp 956 5
all 957
imp 958 5
* 1 955
+ 960 19
= 576 961
imp 962 5
all 963
imp 964 5
imp 965 5
imp 959 966
imp 967 5
imp 968 302
imp 969 5
imp 970 5
all 971
imp 972 5
imp 973 5
all 974
imp 975 5
imp 976 330
imp 977 5
imp 978 5
imp 73 979
imp 980 5
imp 981 5
all 982
imp 983 5
imp 984 5
all 985
imp 986 5
imp 55 987
all 988
imp 989 5
imp 367 990
imp 991 5
imp 992 5
imp 28 993
imp 994 5
imp 995 5
all 996
imp 997 5
imp 998 5
all 999
imp 1000 5
+ 1 0
= 12 1002
imp 525 1003
imp 1004 532
imp 1005 5
imp 1001 1006
imp 953 1007
imp 684 1008
all 1009
all 1010
all 1011
= 57 29
imp 1013 5
all 1014
imp 1015 5
* 56 541
s 1017
= 50 1018
imp 1019 5
all 1020
imp 1021 5
* 1 1018
+ 1023 12
= 3 1024
imp 1025 5
all 1026
imp 1027 5
imp 1028 5
imp 1022 1029
imp 1030 5
* 30 106
s 1032
= 57 1033
imp 1034 5
all 1035
imp 1036 5
* 1 1033
+ 1038 19
= 576 1039
imp 1040 5
all 1041
imp 1042 5
imp 1043 5
imp 1037 1044
imp 1045 5
* 30 202
s 1047
= 50 1048
imp 1049 5
all 1050
imp 1051 5
* 1 1048
+ 1053 12
= 744 1054
imp 1055 5
all 1056
imp 1057 5
imp 1058 5
imp 1052 1059
imp 1060 5
imp 1061 606
imp 1062 5
imp 1063 5
imp 1046 1064
imp 1065 5
imp 1066 5
all 1067
imp 1068 5
imp 1069 5
all 1070
imp 1071 5
imp 1031 1072
imp 1016 1073
all 1074
all 1075
* 56 32
s 1077
= 50 1078
imp 1079 5
all 1080
imp 1081 5
* 1 1078
+ 1083 12
= 51 1084
imp 1085 5
all 1086
imp 1087 5
imp 1088 5
imp 1082 1089
imp 1090 5
= 57 1048
imp 1092 5
all 1093
imp 1094 5
+ 1053 19
= 744 1096
imp 1097 5
all 1098
imp 1099 5
imp 1100 5
imp 1095 1101
imp 1102 5
= 50 1033
imp 1104 5
all 1105
imp 1106 5
+ 1038 12
= 576 1108
imp 1109 5
all 1110
imp 1111 5
imp 1112 5
imp 1107 1113
imp 1114 5
imp 1115 606
imp 1116 5
imp 1117 5
imp 1103 1118
imp 1119 5
imp 1120 5
all 1121
imp 1122 5
imp 1123 5
all 1124
imp 1125 5
imp 1091 1126
imp 1016 1127
all 1128
all 1129
= 238 29
imp 1131 5
all 1132
imp 1133 5
= 57 722
imp 1135 5
all 1136
imp 1137 5
+ 727 19
= 576 1139
imp 1140 5
all 1141
imp 1142 5
imp 1143 5
imp 1138 1144
imp 1145 5
* 58 202
s 1147
= 50 1148
imp 1149 5
all 1150
imp 1151 5
* 1 1148
+ 1153 12
= 744 1154
imp 1155 5
all 1156
imp 1157 5
imp 1158 5
imp 1152 1159
imp 1160 5
imp 1161 530
imp 1146 1162
imp 701 1163
imp 696 1164
imp 705 1165
imp 1134 1166
all 1167
all 1168
all 1169
all 1170
imp 1130 1171
imp 1076 1172
imp 1012 1173
imp 905 1174
all 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
all 1182
all 1183
all 1184
imp 800 1185"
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
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 8 6
imp 49 44
all 50
imp 51 44
all 52
= 5 1
= 25 5
imp 55 44
all 56
imp 57 44
imp 54 58
all 59
all 60
v n3
+ 62 1
= 63 17
imp 64 44
all 65
imp 66 44
= 63 5
imp 68 44
all 69
imp 70 44
imp 58 71
imp 67 72
all 73
all 74
all 75
+ 62 5
+ 77 1
= 78 18
imp 79 44
all 80
imp 81 44
imp 82 67
all 83
all 84
all 85
= 7 5
imp 87 44
all 88
imp 89 44
imp 90 44
all 91
= 1 0
imp 93 44
s 1
= 5 95
imp 96 44
all 97
imp 98 44
imp 94 99
all 100
imp 54 44
s 17
+ 103 1
= 104 5
imp 105 44
all 106
imp 107 44
imp 102 108
imp 58 109
all 110
all 111
= 104 6
imp 113 44
all 114
imp 115 44
imp 116 58
all 117
all 118
v n8
= 63 120
imp 121 44
all 122
imp 123 44
s 0
+ 125 1
* 125 5
s 127
= 126 128
imp 129 44
all 130
imp 131 44
* 1 128
+ 133 0
= 17 134
imp 135 44
all 136
imp 137 44
imp 138 44
imp 132 139
imp 140 44
v n4
s 142
+ 143 1
v n5
s 145
* 146 5
s 147
= 144 148
imp 149 44
all 150
imp 151 44
* 1 148
+ 153 142
= 17 154
imp 155 44
all 156
imp 157 44
imp 158 44
imp 152 159
imp 160 44
v n6
= 7 162
imp 163 44
all 164
imp 165 44
s 62
* 167 142
s 168
= 104 169
imp 170 44
all 171
imp 172 44
* 1 169
+ 174 17
= 145 175
imp 176 44
all 177
imp 178 44
imp 179 44
imp 173 180
imp 181 44
v n22
* 146 183
s 184
= 104 185
imp 186 44
all 187
imp 188 44
v n23
* 1 185
+ 191 17
= 190 192
imp 193 44
all 194
imp 195 44
imp 196 44
imp 189 197
imp 198 44
v n10
s 200
+ 201 1
= 202 145
imp 203 44
all 204
imp 205 44
imp 206 93
+ 145 1
= 208 200
imp 209 44
all 210
imp 211 44
+ 120 62
v n13
= 213 214
s 125
+ 216 1
= 217 128
imp 218 44
all 219
imp 220 44
+ 133 125
= 17 222
imp 223 44
all 224
imp 225 44
imp 226 44
imp 221 227
imp 228 44
v n18
= 104 230
imp 231 44
all 232
imp 233 44
* 103 62
s 235
= 7 236
imp 237 44
all 238
imp 239 44
* 1 236
+ 241 5
= 142 242
imp 243 44
all 244
imp 245 44
imp 246 44
imp 240 247
imp 248 44
* 103 5
s 250
+ 251 1
s 103
* 253 62
s 254
= 252 255
imp 256 44
all 257
imp 258 44
* 1 255
+ 260 250
= 142 261
imp 262 44
all 263
imp 264 44
imp 265 44
imp 259 266
imp 267 44
imp 249 268
imp 234 269
all 270
all 271
+ 146 1
v n16
s 274
* 275 5
s 276
= 273 277
imp 278 44
all 279
imp 280 44
* 1 277
+ 282 145
= 17 283
imp 284 44
all 285
imp 286 44
imp 287 44
imp 281 288
imp 289 44
imp 290 44
imp 272 291
imp 292 44
imp 293 44
imp 229 294
imp 295 44
imp 296 44
all 297
imp 298 44
imp 299 44
all 300
imp 301 44
= 104 214
imp 303 44
all 304
imp 305 44
imp 306 269
all 307
all 308
v n11
s 310
* 311 5
s 312
= 144 313
imp 314 44
all 315
imp 316 44
* 1 313
+ 318 142
= 17 319
imp 320 44
all 321
imp 322 44
imp 323 44
imp 317 324
imp 325 44
imp 326 44
imp 309 327
imp 328 44
imp 329 44
imp 229 330
imp 331 44
imp 332 44
all 333
imp 334 44
imp 335 44
all 336
imp 337 44
= 104 120
imp 339 44
all 340
imp 341 44
imp 342 269
all 343
all 344
+ 167 1
s 162
* 347 5
s 348
= 346 349
imp 350 44
all 351
imp 352 44
* 1 349
+ 354 62
= 17 355
imp 356 44
all 357
imp 358 44
imp 359 44
imp 353 360
imp 361 44
imp 362 44
imp 345 363
imp 364 44
imp 365 44
imp 229 366
imp 367 44
imp 368 44
all 369
imp 370 44
imp 371 44
all 372
imp 373 44
* 5 1
* 375 142
= 376 17
imp 377 44
imp 374 378
imp 379 44
imp 380 44
imp 338 381
imp 382 44
imp 383 44
imp 302 384
imp 385 44
imp 386 44
imp 215 387
imp 388 44
imp 389 44
all 390
imp 391 44
imp 392 44
all 393
imp 394 44
imp 395 44
all 396
imp 397 44
imp 398 44
all 399
imp 400 44
imp 212 401
imp 402 44
imp 207 403
imp 404 44
= 17 375
imp 406 44
imp 405 407
imp 408 44
imp 409 44
imp 199 410
imp 411 44
imp 412 44
all 413
imp 414 44
imp 415 44
all 416
imp 417 44
s 18
+ 419 1
s 167
* 421 142
s 422
= 420 423
imp 424 44
all 425
imp 426 44
* 1 423
+ 428 18
= 145 429
imp 430 44
all 431
imp 432 44
imp 433 44
imp 427 434
imp 435 44
imp 436 44
imp 418 437
imp 438 44
imp 439 44
imp 182 440
imp 441 44
imp 442 44
all 443
imp 444 44
imp 445 44
all 446
imp 447 44
imp 166 448
all 449
imp 450 44
imp 161 451
imp 452 44
imp 453 44
imp 141 454
imp 455 44
imp 456 44
all 457
imp 458 44
imp 459 44
all 460
imp 461 44
= 346 148
imp 463 44
all 464
imp 465 44
+ 153 62
= 17 467
imp 468 44
all 469
imp 470 44
imp 471 44
imp 466 472
imp 473 44
v n20
* 146 475
s 476
= 104 477
imp 478 44
all 479
imp 480 44
v n21
* 1 477
+ 483 17
= 482 484
imp 485 44
all 486
imp 487 44
imp 488 44
imp 481 489
imp 490 44
imp 491 410
imp 492 44
imp 493 44
all 494
imp 495 44
imp 496 44
all 497
imp 498 44
imp 499 437
imp 500 44
imp 501 44
imp 182 502
imp 503 44
imp 504 44
all 505
imp 506 44
imp 507 44
all 508
imp 509 44
imp 166 510
all 511
imp 512 44
imp 474 513
imp 514 44
imp 515 44
imp 141 516
imp 517 44
imp 518 44
all 519
imp 520 44
imp 521 44
all 522
imp 523 44
* 17 162
+ 1 525
= 5 526
imp 524 527
imp 462 528
imp 124 529
all 530
all 531
all 532
* 146 230
s 534
= 104 535
imp 536 44
all 537
imp 538 44
v n19
* 1 535
+ 541 17
= 540 542
imp 543 44
all 544
imp 545 44
imp 546 44
imp 539 547
imp 548 44
imp 549 410
imp 550 44
imp 551 44
all 552
imp 553 44
imp 554 44
all 555
imp 556 44
imp 557 437
imp 558 44
imp 559 44
imp 182 560
imp 561 44
imp 562 44
all 563
imp 564 44
imp 565 44
all 566
imp 567 44
imp 166 568
all 569
imp 570 44
imp 161 571
imp 572 44
imp 573 44
imp 141 574
imp 575 44
imp 576 44
all 577
imp 578 44
imp 579 44
all 580
imp 581 44
* 146 274
s 583
= 104 584
imp 585 44
all 586
imp 587 44
v n17
* 1 584
+ 590 17
= 589 591
imp 592 44
all 593
imp 594 44
imp 595 44
imp 588 596
imp 597 44
imp 598 410
imp 599 44
imp 600 44
all 601
imp 602 44
imp 603 44
all 604
imp 605 44
imp 606 437
imp 607 44
imp 608 44
imp 182 609
imp 610 44
imp 611 44
all 612
imp 613 44
imp 614 44
all 615
imp 616 44
imp 166 617
all 618
imp 619 44
imp 474 620
imp 621 44
imp 622 44
imp 141 623
imp 624 44
imp 625 44
all 626
imp 627 44
imp 628 44
all 629
imp 630 44
= 17 125
+ 1 162
= 5 633
imp 632 634
imp 632 44
imp 636 54
imp 637 44
imp 635 638
imp 639 44
imp 631 640
imp 582 641
imp 124 642
all 643
all 644
all 645
v n7
= 104 647
imp 648 44
all 649
imp 650 44
* 103 200
s 652
= 7 653
imp 654 44
all 655
imp 656 44
* 1 653
+ 658 5
= 310 659
imp 660 44
all 661
imp 662 44
imp 663 44
imp 657 664
imp 665 44
* 143 274
s 667
= 104 668
imp 669 44
all 670
imp 671 44
* 1 668
+ 673 17
= 589 674
imp 675 44
all 676
imp 677 44
imp 678 44
imp 672 679
imp 680 44
v n14
* 143 682
s 683
= 7 684
imp 685 44
all 686
imp 687 44
v n15
* 1 684
+ 690 5
= 689 691
imp 692 44
all 693
imp 694 44
imp 695 44
imp 688 696
imp 697 44
+ 1 1
= 142 699
imp 700 44
all 701
imp 702 44
imp 703 32
imp 703 44
= 17 1
imp 705 706
imp 707 44
imp 704 708
imp 709 44
imp 710 44
imp 698 711
imp 712 44
imp 713 44
imp 681 714
imp 715 44
imp 716 44
all 717
imp 718 44
imp 719 44
all 720
imp 721 44
imp 666 722
imp 651 723
all 724
all 725
* 103 120
s 727
= 7 728
imp 729 44
all 730
imp 731 44
v n9
* 1 728
+ 734 5
= 733 735
imp 736 44
all 737
imp 738 44
imp 739 44
imp 732 740
imp 741 44
= 104 684
imp 743 44
all 744
imp 745 44
+ 690 17
= 689 747
imp 748 44
all 749
imp 750 44
imp 751 44
imp 746 752
imp 753 44
= 7 668
imp 755 44
all 756
imp 757 44
+ 673 5
= 589 759
imp 760 44
all 761
imp 762 44
imp 763 44
imp 758 764
imp 765 44
imp 766 711
imp 767 44
imp 768 44
imp 754 769
imp 770 44
imp 771 44
all 772
imp 773 44
imp 774 44
all 775
imp 776 44
imp 742 777
imp 651 778
all 779
all 780
= 346 145
imp 782 44
all 783
imp 784 44
= 63 145
imp 786 44
all 787
imp 788 44
= 126 145
imp 790 44
all 791
imp 792 44
= 217 145
imp 794 44
all 795
imp 796 44
= 217 62
imp 798 44
all 799
imp 800 44
= 62 699
imp 802 44
all 803
imp 804 44
imp 805 44
= 346 162
imp 807 44
all 808
imp 809 44
* 167 689
s 811
= 104 812
imp 813 44
all 814
imp 815 44
* 1 812
+ 817 17
= 274 818
imp 819 44
all 820
imp 821 44
imp 822 44
imp 816 823
imp 824 44
* 167 214
s 826
= 7 827
imp 828 44
all 829
imp 830 44
* 1 827
+ 832 5
= 682 833
imp 834 44
all 835
imp 836 44
imp 837 44
imp 831 838
imp 839 44
imp 840 54
imp 825 841
imp 806 842
imp 801 843
imp 810 844
all 845
all 846
all 847
v n12
* 167 849
s 850
= 104 851
imp 852 44
all 853
imp 854 44
* 1 851
+ 856 17
= 214 857
imp 858 44
all 859
imp 860 44
imp 861 44
imp 855 862
imp 863 44
* 167 200
s 865
= 7 866
imp 867 44
all 868
imp 869 44
* 1 866
+ 871 5
= 310 872
imp 873 44
all 874
imp 875 44
imp 876 44
imp 870 877
imp 878 44
imp 879 54
imp 864 880
imp 848 881
imp 806 882
imp 801 883
imp 797 884
imp 793 885
imp 789 886
imp 785 887
imp 781 888
imp 726 889
imp 646 890
imp 533 891
all 892
all 893
all 894
all 895
all 896
all 897
all 898
all 899
all 900
all 901
all 902
all 903
all 904
imp 905 905
= 346 142
imp 907 44
all 908
imp 909 44
= 104 827
imp 911 44
all 912
imp 913 44
+ 832 17
= 682 915
imp 916 44
all 917
imp 918 44
imp 919 44
imp 914 920
imp 921 44
* 167 310
s 923
= 7 924
imp 925 44
all 926
imp 927 44
* 1 924
+ 929 5
= 849 930
imp 931 44
all 932
imp 933 44
imp 934 44
imp 928 935
imp 936 44
imp 937 54
imp 922 938
imp 806 939
imp 801 940
imp 810 941
imp 910 942
all 943
all 944
all 945
= 346 143
imp 947 44
all 948
imp 949 44
imp 950 942
all 951
all 952
all 953
imp 946 954
all 955
= 346 0
imp 957 44
all 958
imp 959 44
imp 806 881
imp 801 961
imp 785 962
imp 960 963
all 964
all 965
all 966
ind 946
= 346 62
imp 969 44
all 970
imp 971 44
hyp
spec 91 17 973
= 2 62
imp 975 44
all 976
imp 977 44
= 144 0
imp 979 44
all 980
imp 981 44
= 144 5
imp 983 44
all 984
imp 985 44
imp 47 986
imp 982 987
= 273 17
imp 989 44
all 990
imp 991 44
= 273 5
imp 993 44
all 994
imp 995 44
imp 58 996
imp 992 997
all 998
spec 75 103 973
spec 999 0 1000
spec 988 17 1001
mp 960 1002 973
spec 47 17 973
mp 978 1003 1004
mp 972 974 1005
intro 1006
dne 1007
intro 1008
intro 1009
intro 1010
intro 1011
intro 1012
intro 1013
gen 1014
gen 1015
gen 1016
mp 967 968 1017
= 17 62
imp 1019 44
= 144 145
imp 1021 44
all 1022
imp 1023 44
= 144 647
imp 1025 44
all 1026
imp 1027 44
= 217 142
imp 1029 44
all 1030
imp 1031 44
= 346 684
imp 1033 44
all 1034
imp 1035 44
+ 690 62
= 689 1037
imp 1038 44
all 1039
imp 1040 44
imp 1041 44
imp 1036 1042
imp 1043 44
* 143 849
s 1045
= 7 1046
imp 1047 44
all 1048
imp 1049 44
* 1 1046
+ 1051 5
= 214 1052
imp 1053 44
all 1054
imp 1055 44
imp 1056 44
imp 1050 1057
imp 1058 44
imp 1059 706
imp 1044 1060
imp 705 1061
imp 1032 1062
imp 1028 1063
imp 1024 1064
= 273 162
imp 1066 44
all 1067
imp 1068 44
= 273 120
imp 1070 44
all 1071
imp 1072 44
= 145 699
imp 1074 44
all 1075
imp 1076 44
imp 1077 44
* 146 689
s 1079
= 104 1080
imp 1081 44
all 1082
imp 1083 44
* 1 1080
+ 1085 17
= 274 1086
imp 1087 44
all 1088
imp 1089 44
imp 1090 44
imp 1084 1091
imp 1092 44
* 146 214
s 1094
= 7 1095
imp 1096 44
all 1097
imp 1098 44
* 1 1095
+ 1100 5
= 682 1101
imp 1102 44
all 1103
imp 1104 44
imp 1105 44
imp 1099 1106
imp 1107 44
imp 1108 54
imp 1093 1109
imp 1078 1110
imp 797 1111
imp 1073 1112
imp 1069 1113
all 1114
= 346 647
imp 1116 44
all 1117
imp 1118 44
= 346 733
imp 1120 44
all 1121
imp 1122 44
* 167 274
s 1124
= 104 1125
imp 1126 44
all 1127
imp 1128 44
* 1 1125
+ 1130 17
= 589 1131
imp 1132 44
all 1133
imp 1134 44
imp 1135 44
imp 1129 1136
imp 1137 44
* 167 682
s 1139
= 7 1140
imp 1141 44
all 1142
imp 1143 44
* 1 1140
+ 1145 5
= 689 1146
imp 1147 44
all 1148
imp 1149 44
imp 1150 44
imp 1144 1151
imp 1152 44
imp 1153 54
imp 1138 1154
imp 806 1155
imp 801 1156
imp 1123 1157
imp 1119 1158
all 1159
all 1160
spec 1161 17 973
spec 1115 5 1162
spec 1065 1 1163
= 63 142
imp 1165 44
all 1166
imp 1167 44
+ 142 1
= 1169 5
imp 1170 44
all 1171
imp 1172 44
= 62 1
imp 1174 44
imp 1175 986
imp 1173 1176
spec 111 17 973
spec 1177 62 1178
= 144 6
imp 1180 44
all 1181
imp 1182 44
imp 1183 1173
spec 118 17 973
spec 1184 62 1185
mp 950 1186 973
mp 1168 1179 1187
mp 1020 1188 973
mp 910 1164 1189
mp 810 1190 973
mp 801 1191 973
mp 806 1192 973
mp 922 1193 973
mp 937 1194 973
mp 54 973 1195
intro 1196
imp 1119 1157
all 1198
all 1199
all 1200
imp 810 1157
all 1202
all 1203
all 1204
= 217 162
imp 1206 44
all 1207
imp 1208 44
= 126 162
imp 1210 44
all 1211
imp 1212 44
= 63 162
imp 1214 44
all 1215
imp 1216 44
* 103 733
s 1218
= 7 1219
imp 1220 44
all 1221
imp 1222 44
* 1 1219
+ 1224 5
= 200 1225
imp 1226 44
all 1227
imp 1228 44
imp 1229 44
imp 1223 1230
imp 1231 44
* 143 689
s 1233
= 104 1234
imp 1235 44
all 1236
imp 1237 44
* 1 1234
+ 1239 17
= 274 1240
imp 1241 44
all 1242
imp 1243 44
imp 1244 44
imp 1238 1245
imp 1246 44
* 143 589
s 1248
= 7 1249
imp 1250 44
all 1251
imp 1252 44
* 1 1249
+ 1254 5
= 230 1255
imp 1256 44
all 1257
imp 1258 44
imp 1259 44
imp 1253 1260
imp 1261 44
imp 1262 711
imp 1263 44
imp 1264 44
imp 1247 1265
imp 1266 44
imp 1267 44
all 1268
imp 1269 44
imp 1270 44
all 1271
imp 1272 44
imp 1232 1273
imp 342 1274
all 1275
all 1276
* 103 310
s 1278
= 7 1279
imp 1280 44
all 1281
imp 1282 44
* 1 1279
+ 1284 5
= 849 1285
imp 1286 44
all 1287
imp 1288 44
imp 1289 44
imp 1283 1290
imp 1291 44
= 104 1249
imp 1293 44
all 1294
imp 1295 44
+ 1254 17
= 230 1297
imp 1298 44
all 1299
imp 1300 44
imp 1301 44
imp 1296 1302
imp 1303 44
= 7 1234
imp 1305 44
all 1306
imp 1307 44
+ 1239 5
= 274 1309
imp 1310 44
all 1311
imp 1312 44
imp 1313 44
imp 1308 1314
imp 1315 44
imp 1316 711
imp 1317 44
imp 1318 44
imp 1304 1319
imp 1320 44
imp 1321 44
all 1322
imp 1323 44
imp 1324 44
all 1325
imp 1326 44
imp 1292 1327
imp 342 1328
all 1329
all 1330
= 63 733
imp 1332 44
all 1333
imp 1334 44
* 146 540
s 1336
= 104 1337
imp 1338 44
all 1339
imp 1340 44
* 1 1337
+ 1342 17
= 475 1343
imp 1344 44
all 1345
imp 1346 44
imp 1347 44
imp 1341 1348
imp 1349 44
imp 1350 410
imp 1351 44
imp 1352 44
all 1353
imp 1354 44
imp 1355 44
all 1356
imp 1357 44
imp 1358 437
imp 1359 44
imp 1360 44
imp 182 1361
imp 1362 44
imp 1363 44
all 1364
imp 1365 44
imp 1366 44
all 1367
imp 1368 44
imp 166 1369
all 1370
imp 1371 44
imp 161 1372
imp 1373 44
imp 1374 44
imp 141 1375
imp 1376 44
imp 1377 44
all 1378
imp 1379 44
imp 1380 44
all 1381
imp 1382 44
* 146 589
s 1384
= 104 1385
imp 1386 44
all 1387
imp 1388 44
* 1 1385
+ 1390 17
= 230 1391
imp 1392 44
all 1393
imp 1394 44
imp 1395 44
imp 1389 1396
imp 1397 44
imp 1398 410
imp 1399 44
imp 1400 44
all 1401
imp 1402 44
imp 1403 44
all 1404
imp 1405 44
imp 1406 437
imp 1407 44
imp 1408 44
imp 182 1409
imp 1410 44
imp 1411 44
all 1412
imp 1413 44
imp 1414 44
all 1415
imp 1416 44
imp 166 1417
all 1418
imp 1419 44
imp 474 1420
imp 1421 44
imp 1422 44
imp 141 1423
imp 1424 44
imp 1425 44
all 1426
imp 1427 44
imp 1428 44
all 1429
imp 1430 44
+ 1 647
= 5 1432
imp 632 1433
imp 1434 638
imp 1435 44
imp 1431 1436
imp 1383 1437
imp 1335 1438
all 1439
all 1440
all 1441
* 146 190
s 1443
= 104 1444
imp 1445 44
all 1446
imp 1447 44
v n24
* 1 1444
+ 1450 17
= 1449 1451
imp 1452 44
all 1453
imp 1454 44
imp 1455 44
imp 1448 1456
imp 1457 44
imp 1458 410
imp 1459 44
imp 1460 44
all 1461
imp 1462 44
imp 1463 44
all 1464
imp 1465 44
imp 1466 437
imp 1467 44
imp 1468 44
imp 182 1469
imp 1470 44
imp 1471 44
all 1472
imp 1473 44
imp 1474 44
all 1475
imp 1476 44
imp 166 1477
all 1478
imp 1479 44
imp 161 1480
imp 1481 44
imp 1482 44
imp 141 1483
imp 1484 44
imp 1485 44
all 1486
imp 1487 44
imp 1488 44
all 1489
imp 1490 44
* 146 482
s 1492
= 104 1493
imp 1494 44
all 1495
imp 1496 44
* 1 1493
+ 1498 17
= 183 1499
imp 1500 44
all 1501
imp 1502 44
imp 1503 44
imp 1497 1504
imp 1505 44
imp 1506 410
imp 1507 44
imp 1508 44
all 1509
imp 1510 44
imp 1511 44
all 1512
imp 1513 44
imp 1514 437
imp 1515 44
imp 1516 44
imp 182 1517
imp 1518 44
imp 1519 44
all 1520
imp 1521 44
imp 1522 44
all 1523
imp 1524 44
imp 166 1525
all 1526
imp 1527 44
imp 474 1528
imp 1529 44
imp 1530 44
imp 141 1531
imp 1532 44
imp 1533 44
all 1534
imp 1535 44
imp 1536 44
all 1537
imp 1538 44
* 17 647
+ 1 1540
= 5 1541
imp 1539 1542
imp 1491 1543
imp 1335 1544
all 1545
all 1546
all 1547
= 63 200
imp 1549 44
all 1550
imp 1551 44
* 146 1449
s 1553
= 104 1554
imp 1555 44
all 1556
imp 1557 44
v n25
* 1 1554
+ 1560 17
= 1559 1561
imp 1562 44
all 1563
imp 1564 44
imp 1565 44
imp 1558 1566
imp 1567 44
imp 1568 410
imp 1569 44
imp 1570 44
all 1571
imp 1572 44
imp 1573 44
all 1574
imp 1575 44
imp 1576 437
imp 1577 44
imp 1578 44
imp 182 1579
imp 1580 44
imp 1581 44
all 1582
imp 1583 44
imp 1584 44
all 1585
imp 1586 44
imp 166 1587
all 1588
imp 1589 44
imp 161 1590
imp 1591 44
imp 1592 44
imp 141 1593
imp 1594 44
imp 1595 44
all 1596
imp 1597 44
imp 1598 44
all 1599
imp 1600 44
imp 474 451
imp 1602 44
imp 1603 44
imp 141 1604
imp 1605 44
imp 1606 44
all 1607
imp 1608 44
imp 1609 44
all 1610
imp 1611 44
* 17 120
+ 1 1613
= 5 1614
imp 1612 1615
imp 1601 1616
imp 1552 1617
all 1618
all 1619
all 1620
imp 161 513
imp 1622 44
imp 1623 44
imp 141 1624
imp 1625 44
imp 1626 44
all 1627
imp 1628 44
imp 1629 44
all 1630
imp 1631 44
imp 474 571
imp 1633 44
imp 1634 44
imp 141 1635
imp 1636 44
imp 1637 44
all 1638
imp 1639 44
imp 1640 44
all 1641
imp 1642 44
+ 1 120
= 5 1644
imp 632 1645
imp 1646 638
imp 1647 44
imp 1643 1648
imp 1632 1649
imp 1552 1650
all 1651
all 1652
all 1653
= 104 733
imp 1655 44
all 1656
imp 1657 44
* 103 849
s 1659
= 7 1660
imp 1661 44
all 1662
imp 1663 44
* 1 1660
+ 1665 5
= 214 1666
imp 1667 44
all 1668
imp 1669 44
imp 1670 44
imp 1664 1671
imp 1672 44
* 143 230
s 1674
= 104 1675
imp 1676 44
all 1677
imp 1678 44
* 1 1675
+ 1680 17
= 540 1681
imp 1682 44
all 1683
imp 1684 44
imp 1685 44
imp 1679 1686
imp 1687 44
imp 1688 769
imp 1689 44
imp 1690 44
all 1691
imp 1692 44
imp 1693 44
all 1694
imp 1695 44
imp 1673 1696
imp 1658 1697
all 1698
all 1699
= 7 1675
imp 1701 44
all 1702
imp 1703 44
+ 1680 5
= 540 1705
imp 1706 44
all 1707
imp 1708 44
imp 1709 44
imp 1704 1710
imp 1711 44
imp 1712 711
imp 1713 44
imp 1714 44
imp 681 1715
imp 1716 44
imp 1717 44
all 1718
imp 1719 44
imp 1720 44
all 1721
imp 1722 44
imp 666 1723
imp 1658 1724
all 1725
all 1726
= 1169 647
imp 1728 44
all 1729
imp 1730 44
= 126 647
imp 1732 44
all 1733
imp 1734 44
= 217 647
imp 1736 44
all 1737
imp 1738 44
* 167 589
s 1740
= 104 1741
imp 1742 44
all 1743
imp 1744 44
* 1 1741
+ 1746 17
= 230 1747
imp 1748 44
all 1749
imp 1750 44
imp 1751 44
imp 1745 1752
imp 1753 44
= 7 812
imp 1755 44
all 1756
imp 1757 44
+ 817 5
= 274 1759
imp 1760 44
all 1761
imp 1762 44
imp 1763 44
imp 1758 1764
imp 1765 44
imp 1766 54
imp 1754 1767
imp 806 1768
imp 801 1769
imp 1119 1770
all 1771
all 1772
all 1773
imp 1774 1061
imp 705 1775
imp 1032 1776
imp 1739 1777
imp 1735 1778
imp 1731 1779
imp 1028 1780
imp 1727 1781
imp 1700 1782
imp 1654 1783
imp 1621 1784
= 63 310
imp 1786 44
all 1787
imp 1788 44
* 146 1559
s 1790
= 104 1791
imp 1792 44
all 1793
imp 1794 44
v n26
* 1 1791
+ 1797 17
= 1796 1798
imp 1799 44
all 1800
imp 1801 44
imp 1802 44
imp 1795 1803
imp 1804 44
imp 1805 410
imp 1806 44
imp 1807 44
all 1808
imp 1809 44
imp 1810 44
all 1811
imp 1812 44
imp 1813 437
imp 1814 44
imp 1815 44
imp 182 1816
imp 1817 44
imp 1818 44
all 1819
imp 1820 44
imp 1821 44
all 1822
imp 1823 44
imp 166 1824
all 1825
imp 1826 44
imp 161 1827
imp 1828 44
imp 1829 44
imp 141 1830
imp 1831 44
imp 1832 44
all 1833
imp 1834 44
imp 1835 44
all 1836
imp 1837 44
imp 474 1480
imp 1839 44
imp 1840 44
imp 141 1841
imp 1842 44
imp 1843 44
all 1844
imp 1845 44
imp 1846 44
all 1847
imp 1848 44
* 17 733
+ 1 1850
= 5 1851
imp 1849 1852
imp 1838 1853
imp 1789 1854
all 1855
all 1856
all 1857
imp 161 1528
imp 1859 44
imp 1860 44
imp 141 1861
imp 1862 44
imp 1863 44
all 1864
imp 1865 44
imp 1866 44
all 1867
imp 1868 44
imp 474 1372
imp 1870 44
imp 1871 44
imp 141 1872
imp 1873 44
imp 1874 44
all 1875
imp 1876 44
imp 1877 44
all 1878
imp 1879 44
+ 1 733
= 5 1881
imp 632 1882
imp 1883 638
imp 1884 44
imp 1880 1885
imp 1869 1886
imp 1789 1887
all 1888
all 1889
all 1890
= 104 200
imp 1892 44
all 1893
imp 1894 44
* 103 214
s 1896
= 7 1897
imp 1898 44
all 1899
imp 1900 44
* 1 1897
+ 1902 5
= 682 1903
imp 1904 44
all 1905
imp 1906 44
imp 1907 44
imp 1901 1908
imp 1909 44
* 143 540
s 1911
= 104 1912
imp 1913 44
all 1914
imp 1915 44
* 1 1912
+ 1917 17
= 475 1918
imp 1919 44
all 1920
imp 1921 44
imp 1922 44
imp 1916 1923
imp 1924 44
imp 1925 1265
imp 1926 44
imp 1927 44
all 1928
imp 1929 44
imp 1930 44
all 1931
imp 1932 44
imp 1910 1933
imp 1895 1934
all 1935
all 1936
= 7 1912
imp 1938 44
all 1939
imp 1940 44
+ 1917 5
= 475 1942
imp 1943 44
all 1944
imp 1945 44
imp 1946 44
imp 1941 1947
imp 1948 44
imp 1949 711
imp 1950 44
imp 1951 44
imp 1304 1952
imp 1953 44
imp 1954 44
all 1955
imp 1956 44
imp 1957 44
all 1958
imp 1959 44
imp 1292 1960
imp 1895 1961
all 1962
all 1963
= 208 120
imp 1965 44
all 1966
imp 1967 44
= 126 120
imp 1969 44
all 1970
imp 1971 44
= 217 120
imp 1973 44
all 1974
imp 1975 44
= 346 120
imp 1977 44
all 1978
imp 1979 44
* 167 230
s 1981
= 104 1982
imp 1983 44
all 1984
imp 1985 44
* 1 1982
+ 1987 17
= 540 1988
imp 1989 44
all 1990
imp 1991 44
imp 1992 44
imp 1986 1993
imp 1994 44
= 7 1125
imp 1996 44
all 1997
imp 1998 44
+ 1130 5
= 589 2000
imp 2001 44
all 2002
imp 2003 44
imp 2004 44
imp 1999 2005
imp 2006 44
imp 2007 54
imp 1995 2008
imp 806 2009
imp 801 2010
imp 1980 2011
all 2012
all 2013
all 2014
imp 2015 1110
imp 1078 2016
imp 797 2017
imp 1976 2018
imp 1972 2019
imp 1968 2020
imp 1073 2021
imp 1964 2022
imp 1937 2023
imp 1891 2024
imp 1858 2025
all 2026
= 63 849
imp 2028 44
all 2029
imp 2030 44
* 146 1796
s 2032
= 104 2033
imp 2034 44
all 2035
imp 2036 44
v n27
* 1 2033
+ 2039 17
= 2038 2040
imp 2041 44
all 2042
imp 2043 44
imp 2044 44
imp 2037 2045
imp 2046 44
imp 2047 410
imp 2048 44
imp 2049 44
all 2050
imp 2051 44
imp 2052 44
all 2053
imp 2054 44
imp 2055 437
imp 2056 44
imp 2057 44
imp 182 2058
imp 2059 44
imp 2060 44
all 2061
imp 2062 44
imp 2063 44
all 2064
imp 2065 44
imp 166 2066
all 2067
imp 2068 44
imp 161 2069
imp 2070 44
imp 2071 44
imp 141 2072
imp 2073 44
imp 2074 44
all 2075
imp 2076 44
imp 2077 44
all 2078
imp 2079 44
imp 474 1590
imp 2081 44
imp 2082 44
imp 141 2083
imp 2084 44
imp 2085 44
all 2086
imp 2087 44
imp 2088 44
all 2089
imp 2090 44
* 17 200
+ 1 2092
= 5 2093
imp 2091 2094
imp 2080 2095
imp 2031 2096
all 2097
all 2098
all 2099
+ 1 200
= 5 2101
imp 632 2102
imp 2103 638
imp 2104 44
imp 524 2105
imp 462 2106
imp 2031 2107
all 2108
all 2109
all 2110
= 104 310
imp 2112 44
all 2113
imp 2114 44
* 103 682
s 2116
= 7 2117
imp 2118 44
all 2119
imp 2120 44
* 1 2117
+ 2122 5
= 689 2123
imp 2124 44
all 2125
imp 2126 44
imp 2127 44
imp 2121 2128
imp 2129 44
* 143 475
s 2131
= 104 2132
imp 2133 44
all 2134
imp 2135 44
* 1 2132
+ 2137 17
= 482 2138
imp 2139 44
all 2140
imp 2141 44
imp 2142 44
imp 2136 2143
imp 2144 44
imp 2145 1715
imp 2146 44
imp 2147 44
all 2148
imp 2149 44
imp 2150 44
all 2151
imp 2152 44
imp 2130 2153
imp 2115 2154
all 2155
all 2156
= 7 2132
imp 2158 44
all 2159
imp 2160 44
+ 2137 5
= 482 2162
imp 2163 44
all 2164
imp 2165 44
imp 2166 44
imp 2161 2167
imp 2168 44
imp 2169 711
imp 2170 44
imp 2171 44
imp 1688 2172
imp 2173 44
imp 2174 44
all 2175
imp 2176 44
imp 2177 44
all 2178
imp 2179 44
imp 1673 2180
imp 2115 2181
all 2182
all 2183
= 126 733
imp 2185 44
all 2186
imp 2187 44
= 217 733
imp 2189 44
all 2190
imp 2191 44
* 167 540
s 2193
= 104 2194
imp 2195 44
all 2196
imp 2197 44
* 1 2194
+ 2199 17
= 475 2200
imp 2201 44
all 2202
imp 2203 44
imp 2204 44
imp 2198 2205
imp 2206 44
= 7 1741
imp 2208 44
all 2209
imp 2210 44
+ 1746 5
= 230 2212
imp 2213 44
all 2214
imp 2215 44
imp 2216 44
imp 2211 2217
imp 2218 44
imp 2219 54
imp 2207 2220
imp 806 2221
imp 801 2222
imp 810 2223
all 2224
all 2225
all 2226
imp 2227 1155
imp 806 2228
imp 801 2229
imp 2192 2230
imp 2188 2231
imp 1335 2232
imp 1123 2233
imp 2184 2234
imp 2157 2235
imp 2111 2236
imp 2100 2237
all 2238
all 2239
= 63 214
imp 2241 44
all 2242
imp 2243 44
* 146 2038
s 2245
= 104 2246
imp 2247 44
all 2248
imp 2249 44
v n28
* 1 2246
+ 2252 17
= 2251 2253
imp 2254 44
all 2255
imp 2256 44
imp 2257 44
imp 2250 2258
imp 2259 44
imp 2260 410
imp 2261 44
imp 2262 44
all 2263
imp 2264 44
imp 2265 44
all 2266
imp 2267 44
imp 2268 437
imp 2269 44
imp 2270 44
imp 182 2271
imp 2272 44
imp 2273 44
all 2274
imp 2275 44
imp 2276 44
all 2277
imp 2278 44
imp 166 2279
all 2280
imp 2281 44
imp 161 2282
imp 2283 44
imp 2284 44
imp 141 2285
imp 2286 44
imp 2287 44
all 2288
imp 2289 44
imp 2290 44
all 2291
imp 2292 44
imp 474 1827
imp 2294 44
imp 2295 44
imp 141 2296
imp 2297 44
imp 2298 44
all 2299
imp 2300 44
imp 2301 44
all 2302
imp 2303 44
imp 2304 527
imp 2293 2305
imp 2244 2306
all 2307
all 2308
all 2309
imp 1539 640
imp 1491 2311
imp 2244 2312
all 2313
all 2314
all 2315
= 104 849
imp 2317 44
all 2318
imp 2319 44
* 103 689
s 2321
= 7 2322
imp 2323 44
all 2324
imp 2325 44
* 1 2322
+ 2327 5
= 274 2328
imp 2329 44
all 2330
imp 2331 44
imp 2332 44
imp 2326 2333
imp 2334 44
* 143 482
s 2336
= 104 2337
imp 2338 44
all 2339
imp 2340 44
* 1 2337
+ 2342 17
= 183 2343
imp 2344 44
all 2345
imp 2346 44
imp 2347 44
imp 2341 2348
imp 2349 44
imp 2350 1952
imp 2351 44
imp 2352 44
all 2353
imp 2354 44
imp 2355 44
all 2356
imp 2357 44
imp 2335 2358
imp 2320 2359
all 2360
all 2361
= 7 2337
imp 2363 44
all 2364
imp 2365 44
+ 2342 5
= 183 2367
imp 2368 44
all 2369
imp 2370 44
imp 2371 44
imp 2366 2372
imp 2373 44
imp 2374 711
imp 2375 44
imp 2376 44
imp 1925 2377
imp 2378 44
imp 2379 44
all 2380
imp 2381 44
imp 2382 44
all 2383
imp 2384 44
imp 1910 2385
imp 2320 2386
all 2387
all 2388
= 346 200
imp 2390 44
all 2391
imp 2392 44
= 126 200
imp 2394 44
all 2395
imp 2396 44
= 217 200
imp 2398 44
all 2399
imp 2400 44
* 167 475
s 2402
= 104 2403
imp 2404 44
all 2405
imp 2406 44
* 1 2403
+ 2408 17
= 482 2409
imp 2410 44
all 2411
imp 2412 44
imp 2413 44
imp 2407 2414
imp 2415 44
= 7 1982
imp 2417 44
all 2418
imp 2419 44
+ 1987 5
= 540 2421
imp 2422 44
all 2423
imp 2424 44
imp 2425 44
imp 2420 2426
imp 2427 44
imp 2428 54
imp 2416 2429
imp 806 2430
imp 801 2431
imp 810 2432
all 2433
all 2434
all 2435
imp 2436 1768
imp 806 2437
imp 801 2438
imp 2401 2439
imp 2397 2440
imp 1552 2441
imp 2393 2442
imp 2389 2443
imp 2362 2444
imp 2316 2445
imp 2310 2446
all 2447
all 2448
all 2449
* 146 2251
s 2451
= 104 2452
imp 2453 44
all 2454
imp 2455 44
v n29
* 1 2452
+ 2458 17
= 2457 2459
imp 2460 44
all 2461
imp 2462 44
imp 2463 44
imp 2456 2464
imp 2465 44
imp 2466 410
imp 2467 44
imp 2468 44
all 2469
imp 2470 44
imp 2471 44
all 2472
imp 2473 44
imp 2474 437
imp 2475 44
imp 2476 44
imp 182 2477
imp 2478 44
imp 2479 44
all 2480
imp 2481 44
imp 2482 44
all 2483
imp 2484 44
imp 166 2485
all 2486
imp 2487 44
imp 161 2488
imp 2489 44
imp 2490 44
imp 141 2491
imp 2492 44
imp 2493 44
all 2494
imp 2495 44
imp 2496 44
all 2497
imp 2498 44
imp 474 2069
imp 2500 44
imp 2501 44
imp 141 2502
imp 2503 44
imp 2504 44
all 2505
imp 2506 44
imp 2507 44
all 2508
imp 2509 44
imp 2510 527
imp 2499 2511
imp 124 2512
all 2513
all 2514
all 2515
imp 1612 640
imp 1601 2517
imp 124 2518
all 2519
all 2520
all 2521
* 103 274
s 2523
= 7 2524
imp 2525 44
all 2526
imp 2527 44
* 1 2524
+ 2529 5
= 589 2530
imp 2531 44
all 2532
imp 2533 44
imp 2534 44
imp 2528 2535
imp 2536 44
* 143 183
s 2538
= 104 2539
imp 2540 44
all 2541
imp 2542 44
* 1 2539
+ 2544 17
= 190 2545
imp 2546 44
all 2547
imp 2548 44
imp 2549 44
imp 2543 2550
imp 2551 44
imp 2552 2172
imp 2553 44
imp 2554 44
all 2555
imp 2556 44
imp 2557 44
all 2558
imp 2559 44
imp 2537 2560
imp 651 2561
all 2562
all 2563
= 7 2539
imp 2565 44
all 2566
imp 2567 44
+ 2544 5
= 190 2569
imp 2570 44
all 2571
imp 2572 44
imp 2573 44
imp 2568 2574
imp 2575 44
imp 2576 711
imp 2577 44
imp 2578 44
imp 2145 2579
imp 2580 44
imp 2581 44
all 2582
imp 2583 44
imp 2584 44
all 2585
imp 2586 44
imp 2130 2587
imp 651 2588
all 2589
all 2590
* 167 482
s 2592
= 104 2593
imp 2594 44
all 2595
imp 2596 44
* 1 2593
+ 2598 17
= 183 2599
imp 2600 44
all 2601
imp 2602 44
imp 2603 44
imp 2597 2604
imp 2605 44
= 7 2194
imp 2607 44
all 2608
imp 2609 44
+ 2199 5
= 475 2611
imp 2612 44
all 2613
imp 2614 44
imp 2615 44
imp 2610 2616
imp 2617 44
imp 2618 54
imp 2606 2619
imp 806 2620
imp 801 2621
imp 810 2622
all 2623
all 2624
all 2625
imp 2626 2009
imp 806 2627
imp 801 2628
imp 797 2629
imp 793 2630
imp 789 2631
imp 785 2632
imp 2591 2633
imp 2564 2634
imp 2522 2635
imp 2516 2636
all 2637
all 2638
all 2639
all 2640
* 146 2457
s 2642
= 104 2643
imp 2644 44
all 2645
imp 2646 44
v n30
* 1 2643
+ 2649 17
= 2648 2650
imp 2651 44
all 2652
imp 2653 44
imp 2654 44
imp 2647 2655
imp 2656 44
imp 2657 410
imp 2658 44
imp 2659 44
all 2660
imp 2661 44
imp 2662 44
all 2663
imp 2664 44
imp 2665 437
imp 2666 44
imp 2667 44
imp 182 2668
imp 2669 44
imp 2670 44
all 2671
imp 2672 44
imp 2673 44
all 2674
imp 2675 44
imp 166 2676
all 2677
imp 2678 44
imp 161 2679
imp 2680 44
imp 2681 44
imp 141 2682
imp 2683 44
imp 2684 44
all 2685
imp 2686 44
imp 2687 44
all 2688
imp 2689 44
imp 474 2282
imp 2691 44
imp 2692 44
imp 141 2693
imp 2694 44
imp 2695 44
all 2696
imp 2697 44
imp 2698 44
all 2699
imp 2700 44
imp 2701 527
imp 2690 2702
imp 124 2703
all 2704
all 2705
all 2706
= 1449 591
imp 2708 44
all 2709
imp 2710 44
imp 2711 44
imp 588 2712
imp 2713 44
imp 2714 410
imp 2715 44
imp 2716 44
all 2717
imp 2718 44
imp 2719 44
all 2720
imp 2721 44
imp 2722 437
imp 2723 44
imp 2724 44
imp 182 2725
imp 2726 44
imp 2727 44
all 2728
imp 2729 44
imp 2730 44
all 2731
imp 2732 44
imp 166 2733
all 2734
imp 2735 44
imp 474 2736
imp 2737 44
imp 2738 44
imp 141 2739
imp 2740 44
imp 2741 44
all 2742
imp 2743 44
imp 2744 44
all 2745
imp 2746 44
imp 2747 640
imp 1838 2748
imp 124 2749
all 2750
all 2751
all 2752
* 103 589
s 2754
= 7 2755
imp 2756 44
all 2757
imp 2758 44
* 1 2755
+ 2760 5
= 230 2761
imp 2762 44
all 2763
imp 2764 44
imp 2765 44
imp 2759 2766
imp 2767 44
* 143 190
s 2769
= 104 2770
imp 2771 44
all 2772
imp 2773 44
* 1 2770
+ 2775 17
= 1449 2776
imp 2777 44
all 2778
imp 2779 44
imp 2780 44
imp 2774 2781
imp 2782 44
imp 2783 2377
imp 2784 44
imp 2785 44
all 2786
imp 2787 44
imp 2788 44
all 2789
imp 2790 44
imp 2768 2791
imp 651 2792
all 2793
all 2794
= 274 735
imp 2796 44
all 2797
imp 2798 44
imp 2799 44
imp 732 2800
imp 2801 44
= 7 2770
imp 2803 44
all 2804
imp 2805 44
+ 2775 5
= 1449 2807
imp 2808 44
all 2809
imp 2810 44
imp 2811 44
imp 2806 2812
imp 2813 44
imp 2814 711
imp 2815 44
imp 2816 44
imp 2350 2817
imp 2818 44
imp 2819 44
all 2820
imp 2821 44
imp 2822 44
all 2823
imp 2824 44
imp 2802 2825
imp 651 2826
all 2827
all 2828
* 167 183
s 2830
= 104 2831
imp 2832 44
all 2833
imp 2834 44
* 1 2831
+ 2836 17
= 190 2837
imp 2838 44
all 2839
imp 2840 44
imp 2841 44
imp 2835 2842
imp 2843 44
= 7 2403
imp 2845 44
all 2846
imp 2847 44
+ 2408 5
= 482 2849
imp 2850 44
all 2851
imp 2852 44
imp 2853 44
imp 2848 2854
imp 2855 44
imp 2856 54
imp 2844 2857
imp 806 2858
imp 801 2859
imp 810 2860
all 2861
all 2862
all 2863
imp 2864 2221
imp 806 2865
imp 801 2866
imp 797 2867
imp 793 2868
imp 789 2869
imp 785 2870
imp 2829 2871
imp 2795 2872
imp 2753 2873
imp 2707 2874
all 2875
all 2876
all 2877
all 2878
all 2879
* 146 2648
s 2881
= 104 2882
imp 2883 44
all 2884
imp 2885 44
v n31
* 1 2882
+ 2888 17
= 2887 2889
imp 2890 44
all 2891
imp 2892 44
imp 2893 44
imp 2886 2894
imp 2895 44
imp 2896 410
imp 2897 44
imp 2898 44
all 2899
imp 2900 44
imp 2901 44
all 2902
imp 2903 44
imp 2904 437
imp 2905 44
imp 2906 44
imp 182 2907
imp 2908 44
imp 2909 44
all 2910
imp 2911 44
imp 2912 44
all 2913
imp 2914 44
imp 166 2915
all 2916
imp 2917 44
imp 161 2918
imp 2919 44
imp 2920 44
imp 141 2921
imp 2922 44
imp 2923 44
all 2924
imp 2925 44
imp 2926 44
all 2927
imp 2928 44
imp 474 2488
imp 2930 44
imp 2931 44
imp 141 2932
imp 2933 44
imp 2934 44
all 2935
imp 2936 44
imp 2937 44
all 2938
imp 2939 44
imp 2940 527
imp 2929 2941
imp 124 2942
all 2943
all 2944
all 2945
imp 2080 641
imp 124 2947
all 2948
all 2949
all 2950
* 103 230
s 2952
= 7 2953
imp 2954 44
all 2955
imp 2956 44
* 1 2953
+ 2958 5
= 540 2959
imp 2960 44
all 2961
imp 2962 44
imp 2963 44
imp 2957 2964
imp 2965 44
* 143 1449
s 2967
= 104 2968
imp 2969 44
all 2970
imp 2971 44
* 1 2968
+ 2973 17
= 1559 2974
imp 2975 44
all 2976
imp 2977 44
imp 2978 44
imp 2972 2979
imp 2980 44
imp 2981 2579
imp 2982 44
imp 2983 44
all 2984
imp 2985 44
imp 2986 44
all 2987
imp 2988 44
imp 2966 2989
imp 651 2990
all 2991
all 2992
= 7 2968
imp 2994 44
all 2995
imp 2996 44
+ 2973 5
= 1559 2998
imp 2999 44
all 3000
imp 3001 44
imp 3002 44
imp 2997 3003
imp 3004 44
imp 3005 711
imp 3006 44
imp 3007 44
imp 2552 3008
imp 3009 44
imp 3010 44
all 3011
imp 3012 44
imp 3013 44
all 3014
imp 3015 44
imp 742 3016
imp 651 3017
all 3018
all 3019
* 167 190
s 3021
= 104 3022
imp 3023 44
all 3024
imp 3025 44
* 1 3022
+ 3027 17
= 1449 3028
imp 3029 44
all 3030
imp 3031 44
imp 3032 44
imp 3026 3033
imp 3034 44
= 7 2593
imp 3036 44
all 3037
imp 3038 44
+ 2598 5
= 183 3040
imp 3041 44
all 3042
imp 3043 44
imp 3044 44
imp 3039 3045
imp 3046 44
imp 3047 54
imp 3035 3048
imp 806 3049
imp 801 3050
imp 810 3051
all 3052
all 3053
all 3054
imp 3055 2430
imp 806 3056
imp 801 3057
imp 797 3058
imp 793 3059
imp 789 3060
imp 785 3061
imp 3020 3062
imp 2993 3063
imp 2951 3064
imp 2946 3065
all 3066
all 3067
all 3068
all 3069
all 3070
all 3071
* 146 2887
s 3073
= 104 3074
imp 3075 44
all 3076
imp 3077 44
v n32
* 1 3074
+ 3080 17
= 3079 3081
imp 3082 44
all 3083
imp 3084 44
imp 3085 44
imp 3078 3086
imp 3087 44
imp 3088 410
imp 3089 44
imp 3090 44
all 3091
imp 3092 44
imp 3093 44
all 3094
imp 3095 44
imp 3096 437
imp 3097 44
imp 3098 44
imp 182 3099
imp 3100 44
imp 3101 44
all 3102
imp 3103 44
imp 3104 44
all 3105
imp 3106 44
imp 166 3107
all 3108
imp 3109 44
imp 161 3110
imp 3111 44
imp 3112 44
imp 141 3113
imp 3114 44
imp 3115 44
all 3116
imp 3117 44
imp 3118 44
all 3119
imp 3120 44
imp 474 2679
imp 3122 44
imp 3123 44
imp 141 3124
imp 3125 44
imp 3126 44
all 3127
imp 3128 44
imp 3129 44
all 3130
imp 3131 44
imp 3132 527
imp 3121 3133
imp 124 3134
all 3135
all 3136
all 3137
= 2251 542
imp 3139 44
all 3140
imp 3141 44
imp 3142 44
imp 539 3143
imp 3144 44
imp 3145 410
imp 3146 44
imp 3147 44
all 3148
imp 3149 44
imp 3150 44
all 3151
imp 3152 44
imp 3153 437
imp 3154 44
imp 3155 44
imp 182 3156
imp 3157 44
imp 3158 44
all 3159
imp 3160 44
imp 3161 44
all 3162
imp 3163 44
imp 166 3164
all 3165
imp 3166 44
imp 161 3167
imp 3168 44
imp 3169 44
imp 141 3170
imp 3171 44
imp 3172 44
all 3173
imp 3174 44
imp 3175 44
all 3176
imp 3177 44
imp 3178 641
imp 124 3179
all 3180
all 3181
all 3182
= 475 659
imp 3184 44
all 3185
imp 3186 44
imp 3187 44
imp 657 3188
imp 3189 44
* 143 1559
s 3191
= 104 3192
imp 3193 44
all 3194
imp 3195 44
* 1 3192
+ 3197 17
= 1796 3198
imp 3199 44
all 3200
imp 3201 44
imp 3202 44
imp 3196 3203
imp 3204 44
imp 3205 2817
imp 3206 44
imp 3207 44
all 3208
imp 3209 44
imp 3210 44
all 3211
imp 3212 44
imp 3190 3213
imp 651 3214
all 3215
all 3216
= 7 3192
imp 3218 44
all 3219
imp 3220 44
+ 3197 5
= 1796 3222
imp 3223 44
all 3224
imp 3225 44
imp 3226 44
imp 3221 3227
imp 3228 44
imp 3229 711
imp 3230 44
imp 3231 44
imp 2783 3232
imp 3233 44
imp 3234 44
all 3235
imp 3236 44
imp 3237 44
all 3238
imp 3239 44
imp 742 3240
imp 651 3241
all 3242
all 3243
* 167 1449
s 3245
= 104 3246
imp 3247 44
all 3248
imp 3249 44
* 1 3246
+ 3251 17
= 1559 3252
imp 3253 44
all 3254
imp 3255 44
imp 3256 44
imp 3250 3257
imp 3258 44
= 7 2831
imp 3260 44
all 3261
imp 3262 44
+ 2836 5
= 190 3264
imp 3265 44
all 3266
imp 3267 44
imp 3268 44
imp 3263 3269
imp 3270 44
imp 3271 54
imp 3259 3272
imp 806 3273
imp 801 3274
imp 810 3275
all 3276
all 3277
all 3278
imp 3279 2620
imp 806 3280
imp 801 3281
imp 797 3282
imp 793 3283
imp 789 3284
imp 785 3285
imp 3244 3286
imp 3217 3287
imp 3183 3288
imp 3138 3289
all 3290
all 3291
all 3292
all 3293
all 3294
all 3295
all 3296
* 146 3079
s 3298
= 104 3299
imp 3300 44
all 3301
imp 3302 44
v n33
* 1 3299
+ 3305 17
= 3304 3306
imp 3307 44
all 3308
imp 3309 44
imp 3310 44
imp 3303 3311
imp 3312 44
imp 3313 410
imp 3314 44
imp 3315 44
all 3316
imp 3317 44
imp 3318 44
all 3319
imp 3320 44
imp 3321 437
imp 3322 44
imp 3323 44
imp 182 3324
imp 3325 44
imp 3326 44
all 3327
imp 3328 44
imp 3329 44
all 3330
imp 3331 44
imp 166 3332
all 3333
imp 3334 44
imp 161 3335
imp 3336 44
imp 3337 44
imp 141 3338
imp 3339 44
imp 3340 44
all 3341
imp 3342 44
imp 3343 44
all 3344
imp 3345 44
imp 474 2918
imp 3347 44
imp 3348 44
imp 141 3349
imp 3350 44
imp 3351 44
all 3352
imp 3353 44
imp 3354 44
all 3355
imp 3356 44
imp 3357 527
imp 3346 3358
imp 124 3359
all 3360
all 3361
all 3362
* 143 1796
s 3364
= 104 3365
imp 3366 44
all 3367
imp 3368 44
* 1 3365
+ 3370 17
= 2038 3371
imp 3372 44
all 3373
imp 3374 44
imp 3375 44
imp 3369 3376
imp 3377 44
imp 3378 3008
imp 3379 44
imp 3380 44
all 3381
imp 3382 44
imp 3383 44
all 3384
imp 3385 44
imp 666 3386
imp 651 3387
all 3388
all 3389
= 7 3365
imp 3391 44
all 3392
imp 3393 44
+ 3370 5
= 2038 3395
imp 3396 44
all 3397
imp 3398 44
imp 3399 44
imp 3394 3400
imp 3401 44
imp 3402 711
imp 3403 44
imp 3404 44
imp 2981 3405
imp 3406 44
imp 3407 44
all 3408
imp 3409 44
imp 3410 44
all 3411
imp 3412 44
imp 742 3413
imp 651 3414
all 3415
all 3416
* 167 1559
s 3418
= 104 3419
imp 3420 44
all 3421
imp 3422 44
* 1 3419
+ 3424 17
= 1796 3425
imp 3426 44
all 3427
imp 3428 44
imp 3429 44
imp 3423 3430
imp 3431 44
= 7 3022
imp 3433 44
all 3434
imp 3435 44
+ 3027 5
= 1449 3437
imp 3438 44
all 3439
imp 3440 44
imp 3441 44
imp 3436 3442
imp 3443 44
imp 3444 54
imp 3432 3445
imp 806 3446
imp 801 3447
imp 810 3448
all 3449
all 3450
all 3451
imp 3452 2858
imp 806 3453
imp 801 3454
imp 797 3455
imp 793 3456
imp 789 3457
imp 785 3458
imp 3417 3459
imp 3390 3460
imp 646 3461
imp 3363 3462
all 3463
all 3464
all 3465
all 3466
all 3467
all 3468
all 3469
all 3470
* 146 3304
s 3472
= 104 3473
imp 3474 44
all 3475
imp 3476 44
v n34
* 1 3473
+ 3479 17
= 3478 3480
imp 3481 44
all 3482
imp 3483 44
imp 3484 44
imp 3477 3485
imp 3486 44
imp 3487 410
imp 3488 44
imp 3489 44
all 3490
imp 3491 44
imp 3492 44
all 3493
imp 3494 44
imp 3495 437
imp 3496 44
imp 3497 44
imp 182 3498
imp 3499 44
imp 3500 44
all 3501
imp 3502 44
imp 3503 44
all 3504
imp 3505 44
imp 166 3506
all 3507
imp 3508 44
imp 161 3509
imp 3510 44
imp 3511 44
imp 141 3512
imp 3513 44
imp 3514 44
all 3515
imp 3516 44
imp 3517 44
all 3518
imp 3519 44
= 3079 484
imp 3521 44
all 3522
imp 3523 44
imp 3524 44
imp 481 3525
imp 3526 44
imp 3527 410
imp 3528 44
imp 3529 44
all 3530
imp 3531 44
imp 3532 44
all 3533
imp 3534 44
imp 3535 437
imp 3536 44
imp 3537 44
imp 182 3538
imp 3539 44
imp 3540 44
all 3541
imp 3542 44
imp 3543 44
all 3544
imp 3545 44
imp 166 3546
all 3547
imp 3548 44
imp 474 3549
imp 3550 44
imp 3551 44
imp 141 3552
imp 3553 44
imp 3554 44
all 3555
imp 3556 44
imp 3557 44
all 3558
imp 3559 44
imp 3560 527
imp 3520 3561
imp 124 3562
all 3563
all 3564
all 3565
* 143 2038
s 3567
= 104 3568
imp 3569 44
all 3570
imp 3571 44
* 1 3568
+ 3573 17
= 2251 3574
imp 3575 44
all 3576
imp 3577 44
imp 3578 44
imp 3572 3579
imp 3580 44
= 1796 691
imp 3582 44
all 3583
imp 3584 44
imp 3585 44
imp 688 3586
imp 3587 44
imp 3588 711
imp 3589 44
imp 3590 44
imp 3581 3591
imp 3592 44
imp 3593 44
all 3594
imp 3595 44
imp 3596 44
all 3597
imp 3598 44
imp 666 3599
imp 651 3600
all 3601
all 3602
= 1796 747
imp 3604 44
all 3605
imp 3606 44
imp 3607 44
imp 746 3608
imp 3609 44
= 7 3568
imp 3611 44
all 3612
imp 3613 44
+ 3573 5
= 2251 3615
imp 3616 44
all 3617
imp 3618 44
imp 3619 44
imp 3614 3620
imp 3621 44
imp 3622 711
imp 3623 44
imp 3624 44
imp 3610 3625
imp 3626 44
imp 3627 44
all 3628
imp 3629 44
imp 3630 44
all 3631
imp 3632 44
imp 742 3633
imp 651 3634
all 3635
all 3636
* 167 1796
s 3638
= 104 3639
imp 3640 44
all 3641
imp 3642 44
* 1 3639
+ 3644 17
= 2038 3645
imp 3646 44
all 3647
imp 3648 44
imp 3649 44
imp 3643 3650
imp 3651 44
= 1559 833
imp 3653 44
all 3654
imp 3655 44
imp 3656 44
imp 831 3657
imp 3658 44
imp 3659 54
imp 3652 3660
imp 806 3661
imp 801 3662
imp 810 3663
all 3664
all 3665
all 3666
= 183 872
imp 3668 44
all 3669
imp 3670 44
imp 3671 44
imp 870 3672
imp 3673 44
imp 3674 54
imp 3035 3675
imp 3667 3676
imp 806 3677
imp 801 3678
imp 797 3679
imp 793 3680
imp 789 3681
imp 785 3682
imp 3637 3683
imp 3603 3684
imp 646 3685
imp 3566 3686
all 3687
all 3688
all 3689
all 3690
all 3691
all 3692
all 3693
all 3694
all 3695
* 146 3478
s 3697
= 104 3698
imp 3699 44
all 3700
imp 3701 44
v n35
* 1 3698
+ 3704 17
= 3703 3705
imp 3706 44
all 3707
imp 3708 44
imp 3709 44
imp 3702 3710
imp 3711 44
imp 3712 410
imp 3713 44
imp 3714 44
all 3715
imp 3716 44
imp 3717 44
all 3718
imp 3719 44
imp 3720 437
imp 3721 44
imp 3722 44
imp 182 3723
imp 3724 44
imp 3725 44
all 3726
imp 3727 44
imp 3728 44
all 3729
imp 3730 44
imp 166 3731
all 3732
imp 3733 44
imp 161 3734
imp 3735 44
imp 3736 44
imp 141 3737
imp 3738 44
imp 3739 44
all 3740
imp 3741 44
imp 3742 44
all 3743
imp 3744 44
imp 3745 528
imp 124 3746
all 3747
all 3748
all 3749
* 143 2251
s 3751
= 104 3752
imp 3753 44
all 3754
imp 3755 44
* 1 3752
+ 3757 17
= 2457 3758
imp 3759 44
all 3760
imp 3761 44
imp 3762 44
imp 3756 3763
imp 3764 44
imp 3765 714
imp 3766 44
imp 3767 44
all 3768
imp 3769 44
imp 3770 44
all 3771
imp 3772 44
imp 666 3773
imp 651 3774
all 3775
all 3776
= 7 3752
imp 3778 44
all 3779
imp 3780 44
+ 3757 5
= 2457 3782
imp 3783 44
all 3784
imp 3785 44
imp 3786 44
imp 3781 3787
imp 3788 44
imp 3789 711
imp 3790 44
imp 3791 44
imp 754 3792
imp 3793 44
imp 3794 44
all 3795
imp 3796 44
imp 3797 44
all 3798
imp 3799 44
imp 742 3800
imp 651 3801
all 3802
all 3803
* 167 2038
s 3805
= 104 3806
imp 3807 44
all 3808
imp 3809 44
* 1 3806
+ 3811 17
= 2251 3812
imp 3813 44
all 3814
imp 3815 44
imp 3816 44
imp 3810 3817
imp 3818 44
imp 3819 841
imp 806 3820
imp 801 3821
imp 810 3822
all 3823
all 3824
all 3825
imp 3259 880
imp 3826 3827
imp 806 3828
imp 801 3829
imp 797 3830
imp 793 3831
imp 789 3832
imp 785 3833
imp 3804 3834
imp 3777 3835
imp 646 3836
imp 3750 3837
all 3838
all 3839
all 3840
all 3841
all 3842
all 3843
all 3844
all 3845
all 3846
all 3847
v n36
= 3849 192
imp 3850 44
all 3851
imp 3852 44
imp 3853 44
imp 189 3854
imp 3855 44
imp 3856 410
imp 3857 44
imp 3858 44
all 3859
imp 3860 44
imp 3861 44
all 3862
imp 3863 44
imp 3864 437
imp 3865 44
imp 3866 44
imp 182 3867
imp 3868 44
imp 3869 44
all 3870
imp 3871 44
imp 3872 44
all 3873
imp 3874 44
imp 166 3875
all 3876
imp 3877 44
imp 161 3878
imp 3879 44
imp 3880 44
imp 141 3881
imp 3882 44
imp 3883 44
all 3884
imp 3885 44
imp 3886 44
all 3887
imp 3888 44
imp 3889 528
imp 124 3890
all 3891
all 3892
all 3893
= 2648 674
imp 3895 44
all 3896
imp 3897 44
imp 3898 44
imp 672 3899
imp 3900 44
imp 3901 714
imp 3902 44
imp 3903 44
all 3904
imp 3905 44
imp 3906 44
all 3907
imp 3908 44
imp 666 3909
imp 651 3910
all 3911
all 3912
= 2648 759
imp 3914 44
all 3915
imp 3916 44
imp 3917 44
imp 758 3918
imp 3919 44
imp 3920 711
imp 3921 44
imp 3922 44
imp 754 3923
imp 3924 44
imp 3925 44
all 3926
imp 3927 44
imp 3928 44
all 3929
imp 3930 44
imp 742 3931
imp 651 3932
all 3933
all 3934
= 2457 818
imp 3936 44
all 3937
imp 3938 44
imp 3939 44
imp 816 3940
imp 3941 44
imp 3942 841
imp 806 3943
imp 801 3944
imp 810 3945
all 3946
all 3947
all 3948
= 1796 857
imp 3950 44
all 3951
imp 3952 44
imp 3953 44
imp 855 3954
imp 3955 44
imp 3956 880
imp 3949 3957
imp 806 3958
imp 801 3959
imp 797 3960
imp 793 3961
imp 789 3962
imp 785 3963
imp 3935 3964
imp 3913 3965
imp 646 3966
imp 3894 3967
all 3968
all 3969
all 3970
all 3971
all 3972
all 3973
all 3974
all 3975
all 3976
all 3977
all 3978
mp 905 973 973
spec 904 214 3980
spec 3979 849 3981
spec 3848 310 3982
spec 3696 200 3983
spec 3471 733 3984
spec 3297 120 3985
spec 3072 647 3986
spec 2880 162 3987
spec 2641 145 3988
spec 2450 142 3989
spec 2240 17 3990
spec 2027 5 3991
spec 1785 1 3992
mp 1548 3993 973
mp 1442 3994 973
mp 1331 3995 973
mp 1277 3996 973
mp 810 3997 973
= 63 167
imp 3999 44
all 4000
imp 4001 44
= 1169 143
imp 4003 44
all 4004
imp 4005 44
imp 986 1173
imp 4006 4007
= 208 17
imp 4009 44
all 4010
imp 4011 44
= 208 5
imp 4013 44
all 4014
imp 4015 44
imp 58 4016
imp 4012 4017
all 4018
spec 75 17 973
spec 4019 103 4020
spec 4008 145 4021
spec 52 17 973
mp 4002 4022 4023
mp 810 4024 973
mp 1217 3998 4025
= 126 62
imp 4027 44
all 4028
imp 4029 44
= 126 142
imp 4031 44
all 4032
imp 4033 44
= 126 5
imp 4035 44
all 4036
imp 4037 44
imp 1173 4038
imp 4034 4039
= 126 17
imp 4041 44
all 4042
imp 4043 44
imp 58 4038
imp 4044 4045
all 4046
spec 75 125 973
spec 4047 17 4048
spec 4040 145 4049
= 126 216
imp 4051 44
all 4052
imp 4053 44
= 217 5
imp 4055 44
all 4056
imp 4057 44
imp 4058 4038
imp 4054 4059
spec 4047 216 4048
spec 4060 17 4061
spec 52 125 973
mp 4054 4062 4063
mp 801 4064 973
mp 4030 4050 4065
mp 1217 4066 4025
mp 1213 4026 4067
imp 1173 4058
imp 1032 4069
= 217 17
imp 4071 44
all 4072
imp 4073 44
imp 58 4058
imp 4074 4075
all 4076
spec 75 216 973
spec 4077 17 4078
spec 4070 145 4079
mp 801 4080 973
mp 1217 4081 4025
mp 1209 4068 4082
mp 801 4083 973
mp 806 4084 973
mp 1205 4085 973
mp 922 4086 973
mp 937 4087 973
intro 4088
imp 910 1770
all 4090
all 4091
all 4092
= 1 62
refl 17
law 4095
subst 4094 17 62 973 4096
subst 4093 62 17 4097 973
mp 1205 4089 4098
intro 4099
= 144 120
imp 4101 44
all 4102
imp 4103 44
= 144 200
imp 4105 44
all 4106
imp 4107 44
= 346 1249
imp 4109 44
all 4110
imp 4111 44
+ 1254 62
= 230 4113
imp 4114 44
all 4115
imp 4116 44
imp 4117 44
imp 4112 4118
imp 4119 44
imp 1316 706
imp 4120 4121
imp 705 4122
imp 1032 4123
imp 4108 4124
imp 4104 4125
= 273 733
imp 4127 44
all 4128
imp 4129 44
= 273 310
imp 4131 44
all 4132
imp 4133 44
= 7 584
imp 4135 44
all 4136
imp 4137 44
+ 590 5
= 589 4139
imp 4140 44
all 4141
imp 4142 44
imp 4143 44
imp 4138 4144
imp 4145 44
imp 4146 54
imp 549 4147
imp 1078 4148
imp 797 4149
imp 4134 4150
imp 4130 4151
all 4152
= 346 849
imp 4154 44
all 4155
imp 4156 44
imp 4157 2223
imp 2393 4158
all 4159
all 4160
spec 4161 17 973
spec 4153 5 4162
spec 4126 1 4163
mp 1119 4164 973
+ 647 1
= 4166 733
imp 4167 44
all 4168
imp 4169 44
+ 120 1
= 4171 5
imp 4172 44
all 4173
imp 4174 44
imp 4175 986
imp 4104 4176
spec 999 162 1000
spec 4177 120 4178
mp 1119 4179 973
= 8 200
imp 4181 44
all 4182
imp 4183 44
+ 347 1
= 4185 733
imp 4186 44
all 4187
imp 4188 44
+ 162 1
= 4190 347
imp 4191 44
all 4192
imp 4193 44
s 647
= 4166 4195
imp 4196 44
all 4197
imp 4198 44
+ 4195 1
= 4200 5
imp 4201 44
all 4202
imp 4203 44
= 4166 5
imp 4205 44
all 4206
imp 4207 44
imp 4204 4208
imp 4199 4209
= 4171 17
imp 4211 44
all 4212
imp 4213 44
imp 58 4175
imp 4214 4215
all 4216
spec 75 145 973
spec 4217 146 4218
spec 4210 120 4219
spec 52 145 973
mp 4194 4220 4221
mp 4189 4222 973
subst 4184 145 162 973 4223
mp 4170 4180 4224
mp 1123 4165 4225
mp 801 4226 973
mp 806 4227 973
mp 1138 4228 973
mp 1153 4229 973
intro 4230
intro 4231
intro 4232
intro 4233
intro 4234
gen 4235
gen 4236
gen 4237
mp 1201 4100 4238
mp 54 973 4239
intro 4240
mp 1020 1197 4241
intro 4242
dne 4243
intro 4244
intro 4245
intro 4246
intro 4247
intro 4248
intro 4249
gen 4250
gen 4251
gen 4252
intro 4253
gen 4254
mp 956 1018 4255
intro 4256
intro 4257
intro 4258
intro 4259
gen 4260
gen 4261
gen 4262
gen 4263
gen 4264
gen 4265
gen 4266
gen 4267
gen 4268
gen 4269
intro 4270
intro 4271
intro 973
mp 906 4272 4273
intro 4274
+ 17 125
+ 4276 1
+ 5 125
= 4277 4278
imp 4279 44
all 4280
imp 4281 44
+ 142 5
+ 4283 1
= 4284 18
imp 4285 44
all 4286
imp 4287 44
= 1169 17
imp 4289 44
all 4290
imp 4291 44
imp 4288 4292
all 4293
spec 85 5 973
spec 4294 1 4295
spec 83 125 4296
= 104 4278
imp 4298 44
all 4299
imp 4300 44
= 4277 103
imp 4302 44
all 4303
imp 4304 44
+ 62 125
+ 4306 1
= 4307 167
imp 4308 44
all 4309
imp 4310 44
= 346 5
imp 4312 44
all 4313
imp 4314 44
= 4307 5
imp 4316 44
all 4317
imp 4318 44
imp 4315 4319
imp 4311 4320
+ 1 125
+ 142 125
+ 4323 1
= 4324 17
imp 4325 44
all 4326
imp 4327 44
= 4324 5
imp 4329 44
all 4330
imp 4331 44
imp 58 4332
imp 4328 4333
all 4334
spec 75 4278 973
spec 4335 6 4336
spec 4321 4322 4337
= 4278 6
= 4276 1
imp 4340 4319
spec 60 4278 973
spec 4341 6 4342
+ 125 5
= 1 103
= 103 1
= 25 37
spec 15 5 973
spec 4347 125 4348
= 1 4276
+ 5 0
s 4351
+ 17 0
s 4353
= 4354 95
add0 5
law 4356
refl 4352
law 4358
subst 4355 4351 5 4357 4359
addS 5 0
law 4361
subst 4340 4352 6 4360 4362
refl 4278
law 4364
subst 4350 4278 6 4363 4365
subst 4346 4278 4344 4349 4366
refl 6
law 4368
subst 4345 6 4344 4367 4369
subst 4340 4344 6 4370 4349
mp 4339 4343 4371
mp 4305 4338 4372
= 7 4278
imp 4374 44
all 4375
imp 4376 44
= 346 103
imp 4378 44
all 4379
imp 4380 44
imp 108 4315
imp 4381 4382
= 144 17
imp 4384 44
all 4385
imp 4386 44
imp 58 986
imp 4387 4388
all 4389
spec 75 6 973
spec 4390 95 4391
spec 4383 4322 4392
mp 116 4393 973
= 95 4322
= 6 1
imp 4396 108
spec 60 95 973
spec 4397 4322 4398
= 1 4278
spec 15 1 973
spec 14 125 4401
refl 4322
law 4403
subst 4400 4322 126 4402 4404
= 4278 1
+ 1 0
s 4407
= 4352 95
add0 1
law 4410
refl 4408
law 4412
subst 4409 4407 1 4411 4413
addS 1 0
law 4415
subst 4406 4408 95 4414 4416
subst 4400 4322 95 4417 4404
subst 4396 4322 126 4402 4418
subst 4396 126 4322 4405 4419
mp 4395 4399 4420
mp 4377 4394 4421
mp 4301 4373 4422
mp 4282 4297 4423
intro 4424
gen 4425
gen 4426
mp 119 4275 4427
intro 4428
= 346 17
imp 4430 44
all 4431
imp 4432 44
spec 100 1 973
mp 94 4434 973
= 144 62
imp 4436 44
all 4437
imp 4438 44
spec 4437 1 973
+ 143 5
= 4441 1
+ 142 17
= 1 4443
refl 77
law 4445
subst 4444 77 17 973 4446
subst 4094 17 77 4447 4096
= 4441 1169
= 1 17
refl 5
law 4451
subst 4450 5 95 973 4452
+ 1 62
+ 125 4454
+ 62 95
+ 142 6
= 1 4457
= 4457 1
+ 62 126
+ 142 4344
= 4461 1
+ 125 63
+ 125 4283
= 4464 126
+ 1 142
= 1169 4466
spec 15 62 973
spec 4467 1 4468
refl 4463
law 4470
subst 4465 63 4454 4469 4471
+ 142 126
+ 125 1169
= 4473 4474
+ 145 8
+ 5 208
= 4476 4477
all 4478
spec 29 62 973
spec 4479 125 4480
spec 4475 1 4481
subst 4462 4463 4455 4472 4482
= 4457 1169
refl 4456
law 4485
subst 4484 95 126 4419 4486
subst 4459 4460 4455 4483 4487
subst 4458 4456 4455 4488 4486
+ 125 62
+ 4490 1
+ 125 142
+ 4492 5
= 4493 1
+ 4492 1
= 4495 4474
+ 4344 1
+ 125 8
= 4497 4498
all 4499
spec 23 125 973
spec 4500 62 4501
spec 4496 1 4502
subst 4494 4463 4455 4472 4503
= 4441 13
= 143 1
spec 4467 125 4468
= 1 4323
= 4323 1
+ 62 0
s 4510
+ 142 0
s 4512
= 4513 95
add0 62
law 4515
refl 4511
law 4517
subst 4514 4510 62 4516 4518
addS 62 0
law 4520
subst 4509 4511 167 4519 4521
refl 4306
law 4523
subst 4508 4306 167 4522 4524
subst 4506 4306 4490 4507 4525
refl 346
law 4527
subst 4505 167 4490 4526 4528
subst 4442 4491 4455 4504 4529
subst 4442 4455 4456 4489 4530
subst 4449 95 5 4453 4531
subst 4442 77 17 4448 4532
mp 4430 4440 4533
intro 4534
mp 4439 973 4535
intro 4536
gen 4537
mp 98 4435 4538
intro 4539
dne 4540
mp 4433 973 4541
intro 4542
= 62 63
= 1 5
refl 1
law 4546
subst 4545 1 0 973 4547
= 1 4510
add0 17
law 4550
refl 4353
law 4552
subst 4549 4353 17 4551 4553
subst 4544 0 1 4548 4554
subst 1174 25 5 973 4555
mp 32 973 4556
intro 4557
dne 4558
mp 4433 973 4559
intro 4560
mp 94 4543 4561
intro 4562
dne 4563
mp 4433 973 4564
intro 4565
gen 4566
mp 57 973 4567
intro 4568
dne 4569
intro 4570
intro 4571
gen 4572
gen 4573
mp 112 4429 4574
intro 4575
= 95 0
imp 4577 44
= 6 95
imp 4579 44
all 4580
imp 4581 44
imp 4578 4582
imp 100 4583
all 4584
= 0 0
imp 4586 44
= 0 95
imp 4588 44
all 4589
imp 4590 44
imp 4587 4591
ind 100
refl 0
law 4594
mp 4586 973 4595
intro 4596
dne 4597
intro 4598
mp 4592 4593 4599
= 95 95
spec 4580 1 973
refl 95
law 4603
mp 4601 4602 4604
intro 4605
intro 4606
intro 4607
gen 4608
mp 4585 4600 4609
mp 101 4576 4610
intro 4611
nz 1
law 4613
+ 5 95
= 4615 4351
+ 1 6
= 4617 4407
= 6 0
imp 4618 4619
+ 1 103
= 4621 13
= 103 5
imp 4622 4623
all 4624
spec 41 95 973
spec 4625 0 4626
spec 4620 5 4627
+ 17 6
= 4629 1
+ 103 5
= 4631 1
= 1 4353
refl 4351
law 4634
subst 4633 4351 5 4357 4635
subst 4632 5 4351 4636 973
+ 125 13
= 1 4631
+ 125 17
+ 4640 5
= 4641 1
+ 125 18
= 4643 126
spec 4347 1 4348
refl 4498
law 4646
subst 4644 8 13 4645 4647
+ 4640 1
+ 125 25
= 4649 4650
spec 4500 5 4501
spec 4651 1 4652
subst 4642 4498 4638 4648 4653
= 4631 13
refl 7
law 4656
subst 4655 6 4344 4367 4657
subst 4632 4497 4638 4654 4658
subst 4639 7 4638 4659 4657
+ 5 126
+ 17 4344
= 4662 1
+ 17 126
= 4664 4650
+ 62 8
+ 5 63
= 4666 4667
all 4668
spec 29 5 973
spec 4669 125 4670
spec 4665 1 4671
subst 4663 4498 4638 4648 4672
= 4629 25
refl 4615
law 4675
subst 4674 95 126 4419 4676
subst 4630 4661 4638 4673 4677
subst 4630 4638 7 4660 4678
subst 4630 7 4351 4637 4679
mp 4616 4628 4680
mp 4577 4614 4681
mp 44 973 4682
intro 4683
gen 4684
mp 89 973 4685
intro 4686
dne 4687
intro 4688
gen 4689
mp 92 4612 4690
intro 4691
= 1169 62
imp 4693 44
all 4694
imp 4695 44
spec 4694 1 973
+ 63 5
= 4698 18
= 4284 63
= 4283 62
imp 4700 4701
+ 145 17
+ 4703 1
= 4704 8
= 4703 5
imp 4705 4706
all 4707
spec 35 63 973
spec 4708 17 4709
spec 4702 5 4710
+ 4283 17
= 4712 1
+ 5 62
+ 1 4714
+ 4443 5
= 1 4716
= 4716 1
+ 4714 1
+ 17 142
+ 4720 5
= 4721 1
+ 5 4454
spec 4669 1 4670
spec 27 62 4724
+ 17 4283
= 4726 25
refl 4667
law 4728
subst 4727 63 4454 4469 4729
+ 4720 1
+ 17 1169
= 4731 4732
= 78 4666
all 4734
spec 23 5 973
spec 4735 62 4736
spec 4733 1 4737
subst 4722 4667 4723 4730 4738
subst 4722 4723 4715 4725 4739
= 4716 13
spec 4467 5 4468
refl 78
law 4743
subst 4741 77 4714 4742 4744
subst 4718 4719 4715 4740 4745
subst 4717 78 4715 4746 4744
+ 4454 5
+ 5 142
+ 4749 17
= 4750 1
+ 1 77
+ 5 4443
= 4753 8
refl 4752
law 4755
subst 4754 77 4714 4742 4756
+ 4749 1
+ 5 1169
= 4758 4759
spec 23 1 973
spec 22 62 4761
spec 4760 5 4762
subst 4751 4752 4715 4757 4763
= 4712 37
refl 4698
law 4766
subst 4765 63 4454 4469 4767
subst 4713 4748 4715 4764 4768
subst 4713 4715 78 4747 4769
subst 4713 78 18 973 4770
mp 4699 4711 4771
mp 64 4697 4772
intro 4773
mp 4696 973 4774
intro 4775
gen 4776
mp 81 973 4777
intro 4778
dne 4779
intro 4780
gen 4781
gen 4782
gen 4783
mp 86 4692 4784
intro 4785
= 208 62
imp 4787 44
all 4788
imp 4789 44
+ 142 8
= 4791 17
spec 4788 8 973
+ 145 18
= 4794 1
= 1 4283
refl 63
law 4797
subst 4796 63 17 973 4798
subst 4094 17 63 4799 4096
= 4794 13
= 1 142
= 1 4703
refl 4283
law 4804
subst 4803 4283 62 973 4805
refl 62
law 4807
subst 4802 62 4283 4806 4808
+ 1 4749
+ 4703 5
= 1 4811
= 4811 1
+ 17 145
+ 4814 5
= 4815 1
+ 5 4466
spec 27 142 4724
+ 145 5
+ 17 4819
= 4820 25
+ 1 145
= 208 4822
spec 15 142 973
spec 4823 1 4824
refl 4759
law 4826
subst 4821 1169 4466 4825 4827
+ 4814 1
+ 17 208
= 4829 4830
spec 4735 142 4736
spec 4831 1 4832
subst 4816 4759 4817 4828 4833
subst 4816 4817 4810 4818 4834
= 4811 13
spec 4823 5 4824
refl 4284
law 4838
subst 4836 4283 4749 4837 4839
subst 4813 4758 4810 4835 4840
subst 4812 4284 4810 4841 4839
+ 142 13
+ 5 17
+ 145 4844
= 4845 1
+ 1 4283
+ 5 4703
= 4848 8
refl 4847
law 4850
subst 4849 4283 4749 4837 4851
+ 162 8
+ 5 4190
= 4853 4854
all 4855
spec 29 142 973
spec 4856 1 4857
spec 4478 5 4858
subst 4846 4847 4810 4852 4859
= 4794 208
refl 4791
law 4862
subst 4861 8 13 4645 4863
subst 4795 4843 4810 4860 4864
subst 4795 4810 4284 4842 4865
subst 4801 4283 62 4809 4866
subst 4795 63 17 4800 4867
mp 4792 4793 4868
intro 4869
mp 4790 973 4870
intro 4871
gen 4872
mp 66 973 4873
intro 4874
dne 4875
mp 4292 973 4876
intro 4877
gen 4878
mp 66 973 4879
intro 4880
dne 4881
intro 4882
intro 4883
gen 4884
gen 4885
gen 4886
mp 76 4786 4887
intro 4888
= 4351 1
spec 56 0 973
= 4353 1
subst 4892 5 1 973 4357
mp 4890 4891 4893
intro 4894
intro 4895
gen 4896
gen 4897
mp 61 4889 4898
intro 4899
= 4322 95
spec 50 125 973
= 1 6
subst 4903 95 126 4419 4604
subst 4406 126 95 4904 4402
mp 4901 4902 4905
intro 4906
gen 4907
mp 53 4900 4908
intro 4909
spec 45 1 973
spec 3 1 973
mp 3 4911 4912
intro 4913
gen 4914
mp 48 4910 4915
intro 4916
= 63 25
= 62 17
imp 4918 4919
= 1169 8
= 142 5
imp 4921 4922
all 4923
spec 35 17 973
spec 4924 5 4925
spec 4920 1 4926
= 77 1
= 4714 1
spec 14 5 4401
subst 4929 13 8 4930 973
= 63 4454
spec 15 17 973
spec 4932 1 4933
subst 4928 37 8 4931 4934
mp 31 4927 4935
intro 4936
gen 4937
gen 4938
gen 4939
mp 42 4917 4940
intro 4941
+ 17 95
= 4943 4615
imp 4944 32
imp 33 4945
all 4946
= 4351 4407
imp 4948 54
ind 33
subst 4892 4407 1 4411 973
subst 706 4351 1 4951 4636
intro 4952
mp 4949 4950 4953
s 25
= 4955 9
inj 25 8
law 4957
s 77
= 4959 1
+ 62 6
= 4961 1
addS 5 1
law 4963
subst 4962 4615 9 4964 973
= 1 4961
addS 17 1
law 4967
refl 4943
law 4969
subst 4966 4943 4955 4968 4970
subst 4960 4943 9 4965 4971
mp 4956 4958 4972
mp 31 973 4973
intro 4974
intro 4975
gen 4976
mp 4947 4954 4977
gen 4978
gen 4979
mp 36 4942 4980
intro 4981
+ 62 18
= 4983 1
+ 62 17
+ 4985 5
= 4986 1
+ 4844 1
+ 17 62
+ 4989 1
+ 17 63
= 4990 4991
spec 4735 17 4736
spec 4992 1 4993
= 4986 13
spec 4932 5 4933
refl 19
law 4997
subst 4995 18 4844 4996 4998
subst 4987 4988 26 4994 4999
= 1 4986
+ 4985 1
+ 62 25
= 5002 5003
= 4284 4791
all 5005
spec 23 17 973
spec 5006 5 5007
spec 5004 1 5008
subst 5001 19 20 5009 4998
subst 4984 19 26 5000 5010
gen 5011
gen 5012
gen 5013
mp 30 4982 5014
intro 5015
+ 18 95
+ 17 4615
= 5017 5018
imp 21 5019
all 5020
+ 8 0
+ 5 4407
= 5022 5023
ind 21
+ 18 0
= 5026 1
= 18 25
= 1 4351
refl 4407
law 5030
subst 5029 4407 1 4411 5031
refl 8
law 5033
subst 5028 1 4407 5032 5034
add0 8
law 5036
subst 5027 8 5023 5035 5037
mp 5024 5025 5038
+ 4985 6
= 5040 1
s 19
s 4986
= 5043 1
s 20
s 4983
= 5046 1
+ 17 9
+ 62 419
= 5049 63
= 1 4629
subst 5051 4615 9 4964 4676
refl 5048
law 5053
subst 5050 9 4615 5052 5054
= 1 5049
addS 17 8
law 5057
subst 5056 5048 5045 5058 5054
subst 5047 5048 5018 5055 5059
= 5043 95
refl 5042
law 5062
subst 5061 19 20 973 5063
subst 5044 5045 5018 5060 5064
addS 18 1
law 5066
subst 5041 5042 5018 5065 5067
intro 5068
gen 5069
mp 5021 5039 5070
gen 5071
gen 5072
mp 24 5016 5073
intro 5074
+ 95 5
= 4615 5076
imp 14 5077
all 5078
= 4407 2
ind 14
+ 0 5
= 1 5082
refl 2
law 5084
subst 5083 2 1 4912 5085
subst 4890 1 2 5086 4411
mp 5080 5081 5087
= 419 1
s 13
+ 6 17
= 1 5091
spec 11 1 973
spec 10 5 5093
refl 5076
law 5095
subst 5092 5076 5090 5094 5096
= 419 95
refl 9
law 5099
subst 5098 8 13 973 5100
subst 5089 5090 5076 5097 5101
subst 4630 9 5076 5102 4964
intro 5103
gen 5104
mp 5079 5088 5105
gen 5106
mp 16 5075 5107
intro 5108
+ 6 95
s 4615
= 5110 5111
imp 10 5112
all 5113
+ 95 0
= 5115 4408
ind 10
+ 6 0
= 5118 1
subst 4579 1 4407 5032 4604
add0 95
law 5121
subst 5119 95 4408 5120 5122
mp 5116 5117 5123
+ 103 6
= 5125 1
s 7
s 4631
= 5128 1
s 9
s 419
= 5131 95
refl 5130
law 5133
subst 5132 9 4615 5052 5134
= 5128 95
refl 5127
law 5137
subst 5136 7 9 973 5138
subst 5129 5130 5111 5135 5139
addS 6 1
law 5141
subst 5126 5127 5111 5140 5142
intro 5143
gen 5144
mp 5114 5124 5145
gen 5146
mp 12 5109 5147
intro 5148
+ 0 95
= 5150 95
imp 3 5151
all 5152
+ 0 0
= 5154 0
ind 3
add0 0
law 5157
mp 5155 5156 5158
+ 0 6
= 5160 1
s 2
s 5082
= 5163 95
refl 5162
law 5165
subst 5164 2 1 973 5166
addS 0 1
law 5168
subst 5161 5162 95 5167 5169
intro 5170
gen 5171
mp 5153 5159 5172
mp 4 5149 5173"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((n13 + n16) = n8) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n13) * n17))) + n14)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n13) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n1))) → False)) → False) → (((∀ n23 : Nat, ((n0 = ((n23 * (Nat.succ ((Nat.succ n18) * n1))) + n21)) → False)) → False) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ n13) + n23) = n18) → False)) → False) → (n22 = 0)) → ((((∀ n23 : Nat, (((n18 + n23) = n13) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n18 + n23) = n13) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n13) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n13) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n13) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n18) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n18) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n22) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n20 = (n21 * n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n13) * n17))) + n15)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n13) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n3))) → False)) → False) → (((∀ n23 : Nat, ((n2 = ((n23 * (Nat.succ ((Nat.succ n18) * n3))) + n21)) → False)) → False) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ n13) + n23) = n18) → False)) → False) → (n22 = 0)) → ((((∀ n23 : Nat, (((n18 + n23) = n13) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n18 + n23) = n13) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n13) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n13) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n13) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n18) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n18) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n22) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n20 = (n21 * n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n14 = (n15 + (n13 * n9))))))))) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((n13 + n16) = n8) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n13) * n17))) + n14)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n13) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n5))) → False)) → False) → (((∀ n23 : Nat, ((n4 = ((n23 * (Nat.succ ((Nat.succ n18) * n5))) + n21)) → False)) → False) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ n13) + n23) = n18) → False)) → False) → (n22 = 0)) → ((((∀ n23 : Nat, (((n18 + n23) = n13) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n18 + n23) = n13) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n13) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n13) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n13) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n18) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n18) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n22) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n20 = (n21 * n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n13) * n17))) + n15)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n13) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n7))) → False)) → False) → (((∀ n23 : Nat, ((n6 = ((n23 * (Nat.succ ((Nat.succ n18) * n7))) + n21)) → False)) → False) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ n13) + n23) = n18) → False)) → False) → (n22 = 0)) → ((((∀ n23 : Nat, (((n18 + n23) = n13) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n18 + n23) = n13) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n13) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n13) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n13) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n18) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n18) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n22) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n20 = (n21 * n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 = (Nat.succ 0)) → (n14 = (n15 + n9))) → ((((n13 = (Nat.succ 0)) → False) → (n14 = n15)) → False)) → False))))))) → ((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n13) * n5))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ n13) * n3))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → (n14 = n15)) → (((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → False) → (n14 = n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n13) * n7))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ n13) * n3))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → (n14 = n15)) → (((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → False) → (n14 = n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n8) → False)) → False) → (((∀ n13 : Nat, (((n10 + n13) = n8) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n8) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = n8) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = n10) → False)) → False) → ((((∀ n13 : Nat, ((n10 = (n13 + n13)) → False)) → False) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n10) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = n13) → False)) → False) → ((((∀ n16 : Nat, ((n13 = (n16 + n16)) → False)) → False) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n13) * n1))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n13) * n3))) + n15)) → False)) → False) → False)) → False) → (n14 = n15))))))))) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n12)) → False)) → False) → False)) → False) → (n11 = n12))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((n10 + n13) = n8) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n11)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n10) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n1))) → False)) → False) → (((∀ n20 : Nat, ((n0 = ((n20 * (Nat.succ ((Nat.succ n15) * n1))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ n10) + n20) = n15) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n15 + n20) = n10) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n15 + n20) = n10) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n10) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n15) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n18 * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n12)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n10) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n3))) → False)) → False) → (((∀ n20 : Nat, ((n2 = ((n20 * (Nat.succ ((Nat.succ n15) * n3))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ n10) + n20) = n15) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n15 + n20) = n10) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n15 + n20) = n10) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n10) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n15) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n18 * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n11 = (n12 + (n10 * n9))))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((n10 + n13) = n8) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n11)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n10) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n5))) → False)) → False) → (((∀ n20 : Nat, ((n4 = ((n20 * (Nat.succ ((Nat.succ n15) * n5))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ n10) + n20) = n15) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n15 + n20) = n10) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n15 + n20) = n10) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n10) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n15) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n18 * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n12)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n10) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n7))) → False)) → False) → (((∀ n20 : Nat, ((n6 = ((n20 * (Nat.succ ((Nat.succ n15) * n7))) + n18)) → False)) → False) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ n10) + n20) = n15) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n15 + n20) = n10) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n15 + n20) = n10) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n10) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n15) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n18 * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 = (Nat.succ 0)) → (n11 = (n12 + n9))) → ((((n10 = (Nat.succ 0)) → False) → (n11 = n12)) → False)) → False))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → (n11 = n12)) → (((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → False) → (n11 = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → (n11 = n12)) → (((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → False) → (n11 = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n10) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = n11) → False)) → False) → ((((∀ n14 : Nat, ((n11 = (n14 + n14)) → False)) → False) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (n12 = n13)))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, ((n13 + n16) = n8)) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n13) * n17))) + n14)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n13)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n1)))) ∧ (∃ n23 : Nat, (n0 = ((n23 * (Nat.succ ((Nat.succ n18) * n1))) + n21)))) ∧ ((((∃ n23 : Nat, (((Nat.succ n13) + n23) = n18)) → (n22 = 0)) ∧ ((∃ n23 : Nat, ((n18 + n23) = n13)) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n18 + n23) = n13) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n13)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n13) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n13) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n18)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n18) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n22) = n24))))))))))) ∧ (n20 = (n21 * n22)))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))))))))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n13) * n17))) + n15)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n13)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n3)))) ∧ (∃ n23 : Nat, (n2 = ((n23 * (Nat.succ ((Nat.succ n18) * n3))) + n21)))) ∧ ((((∃ n23 : Nat, (((Nat.succ n13) + n23) = n18)) → (n22 = 0)) ∧ ((∃ n23 : Nat, ((n18 + n23) = n13)) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n18 + n23) = n13) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n13)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n13) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n13) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n18)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n18) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n22) = n24))))))))))) ∧ (n20 = (n21 * n22)))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))))))))))))))) → (n14 = (n15 + (n13 * n9))))))))) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, ((n13 + n16) = n8)) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n13) * n17))) + n14)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n13)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n5)))) ∧ (∃ n23 : Nat, (n4 = ((n23 * (Nat.succ ((Nat.succ n18) * n5))) + n21)))) ∧ ((((∃ n23 : Nat, (((Nat.succ n13) + n23) = n18)) → (n22 = 0)) ∧ ((∃ n23 : Nat, ((n18 + n23) = n13)) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n18 + n23) = n13) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n13)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n13) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n13) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n18)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n18) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n22) = n24))))))))))) ∧ (n20 = (n21 * n22)))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))))))))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n13) * n17))) + n15)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n13)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n7)))) ∧ (∃ n23 : Nat, (n6 = ((n23 * (Nat.succ ((Nat.succ n18) * n7))) + n21)))) ∧ ((((∃ n23 : Nat, (((Nat.succ n13) + n23) = n18)) → (n22 = 0)) ∧ ((∃ n23 : Nat, ((n18 + n23) = n13)) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n18 + n23) = n13) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n13)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n13) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n13) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n18)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n18) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n22) = n24))))))))))) ∧ (n20 = (n21 * n22)))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))))))))))))))) → (((n13 = (Nat.succ 0)) → (n14 = (n15 + n9))) ∧ (((n13 = (Nat.succ 0)) → False) → (n14 = n15))))))))) → ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n13) * n5))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ n13) * n3))) + n16)))) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → (n14 = n15)) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → False) → (n14 = n16))))))))))) → ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n13) * n7))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ n13) * n3))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + n16)))) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → (n14 = n15)) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → False) → (n14 = n16))))))))))) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n8)) → ((∃ n13 : Nat, ((n10 + n13) = n8)) → ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n8)) → ((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = n8)) → ((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = n10)) → (((∃ n13 : Nat, (n10 = (n13 + n13))) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n10)) → ((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = n13)) → (((∃ n16 : Nat, (n13 = (n16 + n16))) → False) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n13) * n1))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n13) * n3))) + n15)))) → (n14 = n15))))))))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n12)))) → (n11 = n12))))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, ((n10 + n13) = n8)) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n11)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n10)) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n1)))) ∧ (∃ n20 : Nat, (n0 = ((n20 * (Nat.succ ((Nat.succ n15) * n1))) + n18)))) ∧ ((((∃ n20 : Nat, (((Nat.succ n10) + n20) = n15)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n15 + n20) = n10)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n15 + n20) = n10) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n10)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n15)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ (n17 = (n18 * n19)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n12)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n10)) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n3)))) ∧ (∃ n20 : Nat, (n2 = ((n20 * (Nat.succ ((Nat.succ n15) * n3))) + n18)))) ∧ ((((∃ n20 : Nat, (((Nat.succ n10) + n20) = n15)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n15 + n20) = n10)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n15 + n20) = n10) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n10)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n15)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ (n17 = (n18 * n19)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) → (n11 = (n12 + (n10 * n9))))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, ((n10 + n13) = n8)) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n11)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n10)) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n5)))) ∧ (∃ n20 : Nat, (n4 = ((n20 * (Nat.succ ((Nat.succ n15) * n5))) + n18)))) ∧ ((((∃ n20 : Nat, (((Nat.succ n10) + n20) = n15)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n15 + n20) = n10)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n15 + n20) = n10) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n10)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n15)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ (n17 = (n18 * n19)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n12)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n10)) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n15) * n7)))) ∧ (∃ n20 : Nat, (n6 = ((n20 * (Nat.succ ((Nat.succ n15) * n7))) + n18)))) ∧ ((((∃ n20 : Nat, (((Nat.succ n10) + n20) = n15)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n15 + n20) = n10)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n15 + n20) = n10) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n10)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n10) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n10) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n15)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n15) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n15) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ (n17 = (n18 * n19)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) → (((n10 = (Nat.succ 0)) → (n11 = (n12 + n9))) ∧ (((n10 = (Nat.succ 0)) → False) → (n11 = n12))))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → (n11 = n12)) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → False) → (n11 = n13))))))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n13)))) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → (n11 = n12)) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → False) → (n11 = n13))))))))))) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n10)) → ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → ((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = n11)) → (((∃ n14 : Nat, (n11 = (n14 + n14))) → False) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (n12 = n13)))))))))))))))))))))))))) :=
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
