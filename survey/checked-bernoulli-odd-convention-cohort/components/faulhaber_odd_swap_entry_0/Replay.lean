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
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n8
= 12 13
imp 14 6
all 15
imp 16 6
v n1
s 18
+ 19 2
* 11 4
s 21
= 20 22
imp 23 6
all 24
imp 25 6
v n7
* 2 22
+ 28 18
= 27 29
imp 30 6
all 31
imp 32 6
imp 33 6
imp 26 34
imp 35 6
v n4
s 37
v n13
* 38 39
s 40
= 12 41
imp 42 6
all 43
imp 44 6
v n14
* 2 41
+ 47 10
= 46 48
imp 49 6
all 50
imp 51 6
imp 52 6
imp 45 53
imp 54 6
v n11
* 38 56
s 57
= 20 58
imp 59 6
all 60
imp 61 6
v n12
* 2 58
+ 64 18
= 63 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 62 70
imp 71 6
+ 2 2
= 37 73
imp 74 6
all 75
imp 76 6
= 10 18
imp 77 78
imp 77 6
= 10 2
imp 80 81
imp 82 6
imp 79 83
imp 84 6
imp 85 6
imp 72 86
imp 87 6
imp 88 6
imp 55 89
imp 90 6
imp 91 6
all 92
imp 93 6
imp 94 6
all 95
imp 96 6
imp 36 97
imp 17 98
all 99
all 100
* 1 37
s 102
= 12 103
imp 104 6
all 105
imp 106 6
v n5
* 2 103
+ 109 10
= 108 110
imp 111 6
all 112
imp 113 6
imp 114 6
imp 107 115
imp 116 6
v n9
* 1 118
s 119
= 20 120
imp 121 6
all 122
imp 123 6
v n10
* 2 120
+ 126 18
= 125 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 124 132
imp 133 6
= 0 73
imp 135 6
all 136
imp 137 6
= 18 2
imp 138 139
imp 134 140
imp 117 141
imp 101 142
imp 9 143
all 144
all 145
all 146
all 147
all 148
all 149
all 150
all 151
all 152
all 153"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
v n11
* 209 324
s 325
= 155 326
imp 327 89
all 328
imp 329 89
v n12
* 1 326
+ 332 17
= 331 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 330 338
imp 339 89
v n9
* 209 341
s 342
= 7 343
imp 344 89
all 345
imp 346 89
v n10
* 1 343
+ 349 5
= 348 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 347 355
imp 356 89
+ 1 1
= 208 358
imp 359 89
all 360
imp 361 89
= 107 5
imp 362 363
imp 362 89
= 107 1
imp 365 366
imp 367 89
imp 364 368
imp 369 89
imp 370 89
imp 357 371
imp 372 89
imp 373 89
imp 340 374
imp 375 89
imp 376 89
all 377
imp 378 89
imp 379 89
all 380
+ 229 1
v n6
= 382 383
imp 384 89
all 385
imp 386 89
v n7
= 207 388
imp 389 89
all 390
imp 391 89
* 206 208
s 393
= 7 394
imp 395 89
all 396
imp 397 89
* 1 394
+ 399 5
= 383 400
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
s 383
* 408 331
s 409
= 155 410
imp 411 89
all 412
imp 413 89
v n13
* 1 410
+ 416 17
= 415 417
imp 418 89
all 419
imp 420 89
imp 421 89
imp 414 422
imp 423 89
* 408 348
s 425
= 7 426
imp 427 89
all 428
imp 429 89
* 1 426
+ 431 5
= 324 432
imp 433 89
all 434
imp 435 89
imp 436 89
imp 430 437
imp 438 89
= 383 358
imp 440 89
all 441
imp 442 89
imp 443 37
imp 443 89
= 17 1
imp 445 446
imp 447 89
imp 444 448
imp 449 89
imp 450 89
imp 439 451
imp 452 89
imp 453 89
imp 424 454
imp 455 89
imp 456 89
all 457
imp 458 89
imp 459 89
all 460
imp 461 89
imp 407 462
imp 392 463
v n8
= 155 465
imp 466 89
all 467
imp 468 89
* 154 383
s 470
= 7 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 5
= 388 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
* 206 415
s 485
= 155 486
imp 487 89
all 488
imp 489 89
v n14
* 1 486
+ 492 17
= 491 493
imp 494 89
all 495
imp 496 89
imp 497 89
imp 490 498
imp 499 89
* 206 324
s 501
= 7 502
imp 503 89
all 504
imp 505 89
* 1 502
+ 507 5
= 331 508
imp 509 89
all 510
imp 511 89
imp 512 89
imp 506 513
imp 514 89
= 122 358
imp 516 89
all 517
imp 518 89
imp 519 37
imp 519 89
imp 521 446
imp 522 89
imp 520 523
imp 524 89
imp 525 89
imp 515 526
imp 527 89
imp 528 89
imp 500 529
imp 530 89
imp 531 89
all 532
imp 533 89
imp 534 89
all 535
imp 536 89
imp 484 537
imp 469 538
all 539
hyp
spec 540 17 541
spec 464 5 542
mp 387 543 541
mp 304 544 541
= 107 17
= 122 1
= 382 326
imp 548 89
all 549
imp 550 89
+ 332 107
= 331 552
imp 553 89
all 554
imp 555 89
imp 556 89
imp 551 557
imp 558 89
= 382 410
imp 560 89
all 561
imp 562 89
+ 416 107
= 415 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
= 7 410
imp 572 89
all 573
imp 574 89
+ 416 5
= 415 576
imp 577 89
all 578
imp 579 89
imp 580 89
imp 575 581
imp 582 89
imp 583 446
imp 571 584
s 388
* 586 415
s 587
= 155 588
imp 589 89
all 590
imp 591 89
* 1 588
+ 593 17
= 491 594
imp 595 89
all 596
imp 597 89
imp 598 89
imp 592 599
imp 600 89
= 7 588
imp 602 89
all 603
imp 604 89
+ 593 5
= 491 606
imp 607 89
all 608
imp 609 89
imp 610 89
imp 605 611
imp 612 89
imp 613 99
imp 601 614
all 615
* 229 491
s 617
= 155 618
imp 619 89
all 620
imp 621 89
v n15
* 1 618
+ 624 17
= 623 625
imp 626 89
all 627
imp 628 89
imp 629 89
imp 622 630
imp 631 89
= 7 618
imp 633 89
all 634
imp 635 89
+ 624 5
= 623 637
imp 638 89
all 639
imp 640 89
imp 641 89
imp 636 642
imp 643 89
imp 644 99
imp 632 645
all 646
all 647
v n16
= 649 297
imp 650 89
all 651
imp 652 89
imp 653 89
imp 295 654
imp 655 89
= 649 309
imp 657 89
all 658
imp 659 89
imp 660 89
imp 308 661
imp 662 89
imp 663 99
imp 656 664
all 665
all 666
all 667
spec 322 324 541
spec 668 348 669
spec 648 122 670
spec 616 5 671
spec 585 17 672
mp 340 673 541
mp 559 674 541
mp 362 541 541
subst 547 5 17 675 676
intro 677
mp 367 541 541
intro 679
intro 680
mp 369 541 681
intro 682
dne 683
mp 367 678 684
intro 685
mp 364 541 541
intro 687
intro 688
mp 369 541 689
intro 690
dne 691
mp 364 686 692
intro 693
mp 370 541 541
intro 695
intro 696
mp 372 541 697
intro 698
dne 699
mp 370 694 700
intro 701
mp 357 541 541
intro 703
intro 704
mp 372 541 705
intro 706
dne 707
mp 357 702 708
intro 709
mp 373 541 541
intro 711
intro 712
mp 375 541 713
intro 714
dne 715
mp 373 710 716
intro 717
mp 340 541 541
intro 719
intro 720
mp 375 541 721
intro 722
dne 723
mp 340 718 724
intro 725
mp 376 726 541
mp 546 541 727
intro 728
gen 729
mp 378 541 730
intro 731
dne 732
mp 37 541 733
intro 734
gen 735
mp 381 545 736
intro 737
dne 738
intro 739
intro 740
intro 741
intro 742
intro 743
gen 744
gen 745
gen 746
gen 747
gen 748
gen 749
gen 750
gen 751
gen 752
gen 753
intro 754
* 291 1
+ 756 5
= 757 208
imp 758 89
all 759
imp 760 89
imp 761 89
imp 308 762
imp 763 89
+ 756 17
= 765 208
imp 766 89
all 767
imp 768 89
imp 769 89
imp 295 770
imp 771 89
= 382 394
imp 773 89
all 774
imp 775 89
* 394 1
+ 777 107
= 778 383
imp 779 89
all 780
imp 781 89
imp 782 89
imp 776 783
imp 784 89
+ 777 5
= 786 383
imp 787 89
all 788
imp 789 89
imp 790 89
imp 398 791
imp 792 89
imp 793 446
imp 785 794
* 209 383
s 796
= 155 797
imp 798 89
all 799
imp 800 89
* 797 1
+ 802 17
= 803 388
imp 804 89
all 805
imp 806 89
imp 807 89
imp 801 808
imp 809 89
= 7 797
imp 811 89
all 812
imp 813 89
+ 802 5
= 815 388
imp 816 89
all 817
imp 818 89
imp 819 89
imp 814 820
imp 821 89
imp 822 99
imp 810 823
all 824
= 235 465
imp 826 89
all 827
imp 828 89
imp 829 89
imp 233 830
imp 831 89
= 247 465
imp 833 89
all 834
imp 835 89
imp 836 89
imp 246 837
imp 838 89
imp 839 99
imp 832 840
all 841
all 842
spec 259 122 541
spec 843 261 844
spec 825 5 845
spec 795 1 846
imp 407 793
* 471 1
+ 849 5
= 850 388
imp 851 89
all 852
imp 853 89
imp 854 89
imp 475 855
imp 856 89
imp 484 857
all 858
= 465 268
imp 860 89
all 861
imp 862 89
imp 863 89
imp 266 864
imp 865 89
= 277 465
imp 867 89
all 868
imp 869 89
imp 870 89
imp 266 871
imp 872 89
imp 866 873
all 874
all 875
spec 288 122 541
spec 876 107 877
spec 859 17 878
spec 848 5 879
mp 304 880 541
mp 772 847 881
spec 848 1 879
mp 316 883 541
mp 764 882 884
intro 885
intro 886
gen 887
gen 888
gen 889
gen 890
gen 891
mp 323 755 892
intro 893
mp 266 541 541
intro 895
intro 896
mp 274 541 897
intro 898
dne 899
mp 266 541 900
mp 272 541 541
intro 902
intro 903
mp 274 541 904
intro 905
dne 906
spec 767 1 541
* 291 5
+ 909 17
= 910 1
= 1 208
refl 122
law 913
subst 912 122 268 541 914
= 910 42
= 756 296
spec 66 262 541
spec 917 1 918
refl 277
law 920
subst 916 276 267 919 921
subst 911 268 122 915 922
mp 278 908 923
intro 924
mp 769 541 925
intro 926
gen 927
mp 271 907 928
intro 929
dne 930
mp 281 901 931
intro 932
intro 933
gen 934
gen 935
gen 936
gen 937
mp 289 894 938
intro 939
imp 219 89
all 941
+ 214 17
= 215 943
+ 1 122
+ 1 107
= 945 946
= 122 107
imp 947 948
+ 1 208
= 950 13
= 208 5
imp 951 952
all 953
spec 46 107 541
spec 954 17 955
spec 949 214 956
* 209 17
+ 958 122
= 959 1
= 383 1
* 209 1
+ 962 107
+ 958 107
= 963 964
= 1 5
= 1 17
= 8 107
imp 968 89
all 969
imp 970 89
imp 971 446
imp 116 972
spec 197 5 541
spec 973 1 974
= 382 209
imp 976 89
all 977
imp 978 89
= 207 408
imp 980 89
all 981
imp 982 89
* 209 5
+ 984 107
= 985 383
+ 962 122
= 987 383
imp 988 182
imp 986 989
imp 983 990
+ 209 1
= 992 586
imp 993 89
all 994
imp 995 89
* 408 5
+ 997 122
= 998 388
* 408 1
+ 1000 208
= 1001 388
imp 1002 182
imp 999 1003
imp 996 1004
all 1005
+ 408 1
s 465
= 1007 1008
imp 1009 89
all 1010
imp 1011 89
* 586 5
+ 1013 208
= 1014 465
* 586 1
+ 1016 17
= 1017 465
imp 1018 182
imp 1015 1019
imp 1012 1020
all 1021
all 1022
s 341
= 207 1024
imp 1025 89
all 1026
imp 1027 89
* 1008 5
+ 1029 107
= 1030 341
* 1008 1
+ 1032 17
= 1033 341
imp 1034 182
imp 1031 1035
imp 1028 1036
all 1037
all 1038
all 1039
= 215 348
= 218 348
imp 1042 182
imp 1041 1043
imp 213 1044
all 1045
all 1046
all 1047
all 1048
spec 227 208 541
spec 1049 122 1050
spec 1040 17 1051
spec 1023 107 1052
spec 1006 1 1053
spec 991 5 1054
mp 979 1055 541
mp 219 1056 541
mp 216 1057 541
mp 103 975 1058
= 992 408
imp 1060 89
all 1061
imp 1062 89
= 959 383
= 963 383
imp 1065 971
imp 1064 1066
imp 1063 1067
= 1007 586
imp 1069 89
all 1070
imp 1071 89
+ 997 208
= 1073 388
+ 1000 122
= 1075 388
imp 1076 182
imp 1074 1077
imp 1072 1078
all 1079
+ 586 1
= 1081 1008
imp 1082 89
all 1083
imp 1084 89
+ 1013 383
= 1086 465
imp 1087 1019
imp 1085 1088
all 1089
all 1090
spec 1040 107 1051
spec 1091 17 1092
spec 1080 5 1093
spec 1068 1 1094
mp 213 1095 541
mp 216 1096 541
mp 219 1097 541
mp 182 1059 1098
refl 5
law 1100
subst 967 5 1 1099 1101
refl 1
law 1103
subst 966 1 5 1102 1104
refl 943
law 1106
subst 965 5 1 1105 1107
= 1 985
refl 218
law 1110
subst 1109 218 208 541 1111
subst 961 218 943 1108 1112
subst 960 208 943 1113 541
mp 944 957 1114
mp 546 541 1115
intro 1116
gen 1117
mp 942 541 1118
intro 1119
dne 1120
mp 37 541 1121
intro 1122
gen 1123
mp 238 541 1124
intro 1125
dne 1126
intro 1127
mp 251 541 541
intro 1129
intro 1130
mp 253 541 1131
intro 1132
dne 1133
mp 251 1128 1134
intro 1135
mp 246 541 541
intro 1137
intro 1138
mp 253 541 1139
intro 1140
dne 1141
mp 246 1136 1142
intro 1143
mp 254 1144 541
intro 1145
mp 239 541 541
intro 1147
intro 1148
mp 241 541 1149
intro 1150
dne 1151
mp 239 1146 1152
intro 1153
mp 233 541 541
intro 1155
intro 1156
mp 241 541 1157
intro 1158
dne 1159
mp 233 1154 1160
intro 1161
mp 242 1162 541
intro 1163
intro 1164
gen 1165
gen 1166
gen 1167
gen 1168
mp 260 940 1169
intro 1170
s 959
+ 1172 1
= 1173 959
imp 1174 89
all 1175
imp 1176 89
spec 167 215 541
+ 985 1
= 1179 959
imp 1180 89
all 1181
imp 1182 89
= 1173 985
imp 1184 89
all 1185
imp 1186 89
* 408 107
+ 1188 208
s 1189
+ 1190 1
* 408 17
+ 1192 122
= 1191 1193
imp 1194 89
all 1195
imp 1196 89
+ 1193 1
= 1198 5
imp 1199 89
all 1200
imp 1201 89
= 1191 5
imp 1203 89
all 1204
imp 1205 89
imp 1202 1206
imp 1197 1207
* 586 122
+ 1209 383
s 1210
+ 1211 1
= 1212 17
imp 1213 89
all 1214
imp 1215 89
= 1212 5
imp 1217 89
all 1218
imp 1219 89
imp 103 1220
imp 1216 1221
all 1222
s 215
spec 120 1224 541
spec 1223 218 1225
spec 1208 215 1226
+ 958 209
+ 1228 1
= 1229 985
imp 1230 89
all 1231
imp 1232 89
= 1173 1228
imp 1234 89
all 1235
imp 1236 89
+ 1188 408
= 1191 1238
imp 1239 89
all 1240
imp 1241 89
+ 1238 1
= 1243 5
imp 1244 89
all 1245
imp 1246 89
imp 1247 1206
imp 1242 1248
+ 214 206
spec 1223 1250 1225
spec 1249 218 1251
+ 958 206
+ 1253 1
= 1254 1228
imp 1255 89
all 1256
imp 1257 89
= 1173 1253
imp 1259 89
all 1260
imp 1261 89
+ 1188 209
= 1191 1263
imp 1264 89
all 1265
imp 1266 89
+ 1263 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
imp 1272 1206
imp 1267 1273
+ 214 229
spec 1223 1275 1225
spec 1274 1250 1276
= 1224 1275
= 1172 1
imp 1279 1206
spec 105 1224 541
spec 1280 1275 1281
= 1 1253
addS 214 107
law 1284
refl 1275
law 1286
subst 1283 1275 1224 1285 1287
mp 1278 1282 1288
mp 1262 1277 1289
+ 958 1
= 1291 958
imp 1292 89
all 1293
imp 1294 89
+ 1188 1
= 1296 1188
imp 1297 89
all 1298
imp 1299 89
= 992 5
imp 1301 89
all 1302
imp 1303 89
+ 1188 5
= 1268 1305
imp 1306 89
all 1307
imp 1308 89
imp 1304 1309
imp 1300 1310
+ 1209 1
= 1312 1209
imp 1313 89
all 1314
imp 1315 89
+ 1209 17
+ 1317 1
+ 1209 5
= 1318 1319
imp 1320 89
all 1321
imp 1322 89
imp 103 1323
imp 1316 1324
all 1325
* 1008 208
+ 1327 1
= 1328 107
imp 1329 89
all 1330
imp 1331 89
+ 1327 17
+ 1333 1
= 1334 130
imp 1335 89
all 1336
imp 1337 89
imp 103 1338
imp 1332 1339
all 1340
all 1341
spec 139 214 541
spec 1342 214 1343
spec 1326 229 1344
spec 1311 206 1345
spec 92 214 541
mp 1295 1346 1347
mp 213 1348 541
mp 1258 1290 1349
mp 1237 1252 1350
+ 984 1
= 1352 985
imp 1353 89
all 1354
imp 1355 89
= 1229 984
imp 1357 89
all 1358
imp 1359 89
= 1243 1192
imp 1361 89
all 1362
imp 1363 89
+ 1192 1
= 1365 5
imp 1366 89
all 1367
imp 1368 89
imp 1369 1247
imp 1364 1370
+ 1209 586
+ 1372 1
= 1373 17
imp 1374 89
all 1375
imp 1376 89
= 1373 5
imp 1378 89
all 1379
imp 1380 89
imp 103 1381
imp 1377 1382
all 1383
spec 120 1250 541
spec 1384 217 1385
spec 1371 218 1386
* 209 154
+ 1388 1
= 1389 984
imp 1390 89
all 1391
imp 1392 89
= 1229 1388
imp 1394 89
all 1395
imp 1396 89
* 408 229
= 1243 1398
imp 1399 89
all 1400
imp 1401 89
+ 1398 1
= 1403 5
imp 1404 89
all 1405
imp 1406 89
imp 1407 1247
imp 1402 1408
* 206 6
spec 1384 1410 1385
spec 1409 217 1411
= 1250 1410
= 1228 1
imp 1414 1247
spec 105 1250 541
spec 1415 1410 1416
= 1 1388
mulS 206 5
law 1419
refl 1410
law 1421
subst 1418 1410 1250 1420 1422
mp 1413 1417 1423
mp 1397 1412 1424
= 992 209
imp 1426 89
all 1427
imp 1428 89
= 1007 408
imp 1430 89
all 1431
imp 1432 89
= 382 5
imp 1434 89
all 1435
imp 1436 89
= 1403 997
imp 1438 89
all 1439
imp 1440 89
imp 1437 1441
imp 1433 1442
= 1081 586
imp 1444 89
all 1445
imp 1446 89
* 586 17
+ 1448 1
= 1449 1013
imp 1450 89
all 1451
imp 1452 89
imp 103 1453
imp 1447 1454
all 1455
+ 1008 1
= 1457 107
imp 1458 89
all 1459
imp 1460 89
* 1008 17
+ 1462 1
= 1463 143
imp 1464 89
all 1465
imp 1466 89
imp 103 1467
imp 1461 1468
all 1469
all 1470
spec 152 206 541
spec 1471 206 1472
spec 1456 6 1473
spec 1443 1 1474
spec 92 206 541
mp 1429 1475 1476
mp 190 1477 541
mp 1393 1425 1478
mp 1360 1387 1479
= 218 218
spec 1354 17 541
mp 1481 1482 1111
intro 1483
mp 1356 1480 1484
mp 1233 1351 1485
mp 1187 1227 1486
= 218 215
= 985 1
imp 1489 1202
spec 105 218 541
spec 1490 215 1491
= 1 959
refl 215
law 1494
subst 1493 215 208 541 1495
subst 1489 208 215 1496 541
mp 1488 1492 1497
mp 1183 1487 1498
mp 1177 1178 1499
intro 1500
imp 182 89
spec 204 1 541
spec 203 5 1503
mp 1502 1504 541
mp 190 1501 1505
intro 1506
dne 1507
intro 1508
intro 1509
intro 1510
gen 1511
gen 1512
gen 1513
gen 1514
gen 1515
gen 1516
mp 228 1171 1517
intro 1518
imp 966 89
spec 193 1 541
spec 192 5 1521
imp 116 89
imp 1523 971
spec 184 5 541
spec 1524 1 1525
mp 178 1526 541
mp 182 1522 1527
imp 446 116
spec 105 5 541
spec 1529 1 1530
subst 966 1 5 541 1104
mp 99 1531 1532
mp 103 541 1533
intro 1534
mp 1520 1528 1535
intro 1536
gen 1537
gen 1538
mp 205 1519 1539
intro 1540
= 155 17
imp 1542 89
all 1543
imp 1544 89
spec 167 5 541
= 382 17
imp 1547 89
all 1548
imp 1549 89
imp 103 1437
imp 1550 1551
= 207 17
imp 1553 89
all 1554
imp 1555 89
= 207 5
imp 1557 89
all 1558
imp 1559 89
imp 103 1560
imp 1556 1561
all 1562
spec 120 6 541
spec 1563 1 1564
spec 1552 5 1565
imp 446 89
imp 1567 1437
imp 116 1568
spec 193 5 541
spec 1569 1 1570
mp 103 1571 541
mp 186 1572 541
mp 190 1566 1573
mp 182 1574 541
mp 1545 1546 1575
intro 1576
dne 1577
intro 1578
intro 1579
gen 1580
gen 1581
mp 198 1541 1582
intro 1583
spec 176 1 541
mp 170 1585 541
= 207 107
imp 1587 89
all 1588
imp 1589 89
spec 1588 1 541
+ 206 5
= 1592 1
= 1 107
= 1 128
refl 130
law 1596
subst 1595 130 17 541 1597
refl 17
law 1599
subst 1594 17 130 1598 1600
= 1592 123
subst 967 5 171 541 1101
+ 51 946
+ 107 171
+ 122 6
= 1 1606
= 1606 1
+ 51 1
+ 107 1609
+ 51 5
+ 122 1611
= 1612 1
+ 51 108
+ 122 5
+ 51 1615
= 1616 1609
= 123 945
spec 15 107 541
spec 1618 1 1619
refl 1614
law 1621
subst 1617 108 946 1620 1622
+ 122 1609
+ 51 123
= 1624 1625
+ 208 8
+ 208 1
+ 5 1628
= 1627 1629
all 1630
spec 34 107 541
spec 1631 51 1632
spec 1626 1 1633
subst 1613 1614 1604 1623 1634
= 1606 123
= 6 1
+ 1 51
spec 15 1 541
spec 14 51 1639
+ 5 51
= 1 1641
= 1641 1
+ 1 0
s 1644
+ 5 0
s 1646
= 1647 171
add0 1
law 1649
refl 1645
law 1651
subst 1648 1644 1 1650 1652
addS 1 0
law 1654
subst 1643 1645 171 1653 1655
refl 1638
law 1657
subst 1642 1638 171 1656 1658
subst 1637 1638 1609 1640 1659
refl 1605
law 1661
subst 1636 171 1609 1660 1662
subst 1608 1610 1604 1635 1663
subst 1607 1605 1604 1664 1662
+ 51 107
+ 1666 1
+ 51 122
+ 1668 5
= 1669 1
+ 1668 1
= 1671 1625
+ 1611 1
+ 51 8
= 1673 1674
all 1675
spec 23 51 541
spec 1676 107 1677
spec 1672 1 1678
subst 1670 1614 1604 1623 1679
= 1592 13
= 206 1
+ 107 51
spec 1618 51 1619
+ 122 51
= 1 1685
= 1685 1
+ 107 0
s 1688
+ 122 0
s 1690
= 1691 171
add0 107
law 1693
refl 1689
law 1695
subst 1692 1688 107 1694 1696
addS 107 0
law 1698
subst 1687 1689 229 1697 1699
refl 1683
law 1701
subst 1686 1683 229 1700 1702
subst 1682 1683 1666 1684 1703
refl 382
law 1705
subst 1681 229 1666 1704 1706
subst 1593 1667 1604 1680 1707
subst 1593 1604 1605 1665 1708
subst 1602 171 5 1603 1709
subst 1593 130 17 1601 1710
mp 1547 1591 1711
intro 1712
mp 1590 541 1713
intro 1714
gen 1715
mp 174 1586 1716
intro 1717
dne 1718
mp 1550 541 1719
intro 1720
= 107 108
subst 966 1 0 541 1104
= 1 1688
+ 17 0
add0 17
law 1726
refl 1725
law 1728
subst 1724 1725 17 1727 1729
subst 1722 0 1 1723 1730
subst 366 25 5 541 1731
mp 37 541 1732
intro 1733
dne 1734
mp 1550 541 1735
intro 1736
mp 170 1721 1737
intro 1738
dne 1739
mp 1550 541 1740
intro 1741
gen 1742
mp 102 541 1743
intro 1744
dne 1745
intro 1746
intro 1747
gen 1748
gen 1749
mp 194 1584 1750
intro 1751
imp 190 89
= 8 154
imp 1754 89
all 1755
imp 1756 89
imp 1753 1757
all 1758
imp 184 1759
all 1760
imp 97 89
= 8 0
imp 1763 89
all 1764
imp 1765 89
imp 1762 1766
all 1767
ind 184
spec 97 1 541
mp 97 541 1770
intro 1771
dne 1772
intro 1773
gen 1774
mp 1768 1769 1775
= 25 229
imp 1777 89
all 1778
imp 1779 89
= 8 206
imp 1781 89
all 1782
imp 1783 89
spec 161 1 541
spec 160 17 1785
= 123 5
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
= 8 122
imp 1792 89
all 1793
imp 1794 89
imp 1791 1795
spec 1796 1 541
= 207 6
imp 1798 89
all 1799
imp 1800 89
imp 1790 1801
spec 161 17 541
spec 1802 1 1803
mp 116 1804 541
subst 1560 171 5 1603 1805
mp 1550 541 1806
intro 1807
mp 1523 1797 1808
mp 971 1786 1809
subst 1784 171 5 1603 1810
mp 1780 541 1811
intro 1812
gen 1813
mp 174 1586 1814
intro 1815
dne 1816
mp 1757 541 1817
intro 1818
= 8 229
imp 1820 89
all 1821
imp 1822 89
spec 97 6 541
subst 1823 0 1 1723 1824
mp 1757 541 1825
intro 1826
mp 170 1819 1827
intro 1828
dne 1829
intro 1830
gen 1831
intro 1832
gen 1833
mp 1761 1776 1834
mp 185 1752 1835
intro 1836
= 171 0
imp 1838 89
= 6 171
imp 1840 89
all 1841
imp 1842 89
imp 1839 1843
imp 176 1844
all 1845
= 0 0
imp 1847 89
= 0 171
imp 1849 89
all 1850
imp 1851 89
imp 1848 1852
ind 176
refl 0
law 1855
mp 1847 541 1856
intro 1857
dne 1858
intro 1859
mp 1853 1854 1860
= 171 171
spec 1841 1 541
refl 171
law 1864
mp 1862 1863 1865
intro 1866
intro 1867
intro 1868
gen 1869
mp 1846 1861 1870
mp 177 1837 1871
intro 1872
nz 1
law 1874
+ 5 171
= 1876 1646
+ 1 6
= 1878 1644
= 6 0
imp 1879 1880
+ 1 154
= 1882 13
= 154 5
imp 1883 1884
all 1885
spec 46 171 541
spec 1886 0 1887
spec 1881 5 1888
+ 17 6
= 1890 1
+ 154 5
= 1892 1
= 1 1725
add0 5
law 1895
refl 1646
law 1897
subst 1894 1646 5 1896 1898
subst 1893 5 1646 1899 541
+ 51 13
= 1 1892
+ 51 17
+ 1903 5
= 1904 1
+ 51 18
= 1906 1609
= 25 42
spec 15 5 541
spec 1908 1 1909
refl 1674
law 1911
subst 1907 8 13 1910 1912
+ 1903 1
+ 51 25
= 1914 1915
spec 1676 5 1677
spec 1916 1 1917
subst 1905 1674 1901 1913 1918
= 1892 13
= 154 1
spec 1908 51 1909
+ 17 51
= 1 1923
= 1923 1
s 1725
= 1926 171
refl 1647
law 1928
subst 1927 1646 5 1896 1929
addS 5 0
law 1931
subst 1925 1647 6 1930 1932
refl 1641
law 1934
subst 1924 1641 6 1933 1935
subst 1921 1641 1611 1922 1936
refl 7
law 1938
subst 1920 6 1611 1937 1939
subst 1893 1673 1901 1919 1940
subst 1902 7 1901 1941 1939
+ 5 1609
+ 17 1611
= 1944 1
+ 17 1609
= 1946 1915
+ 107 8
+ 5 108
= 1948 1949
all 1950
spec 34 5 541
spec 1951 51 1952
spec 1947 1 1953
subst 1945 1674 1901 1913 1954
= 1890 25
refl 1876
law 1957
subst 1956 171 1609 1660 1958
subst 1891 1943 1901 1955 1959
subst 1891 1901 7 1942 1960
subst 1891 7 1646 1900 1961
mp 1877 1889 1962
mp 1838 1875 1963
mp 89 541 1964
intro 1965
gen 1966
mp 165 541 1967
intro 1968
dne 1969
intro 1970
gen 1971
mp 168 1873 1972
intro 1973
= 382 154
imp 1975 89
all 1976
imp 1977 89
spec 1976 1 541
+ 229 5
= 1980 171
= 1 130
refl 25
law 1983
subst 1982 25 5 541 1984
subst 967 5 25 1985 1101
= 1980 1
+ 51 42
s 25
s 130
= 1 1990
= 1990 1
+ 42 51
+ 5 107
+ 1994 51
= 1995 1
+ 1 1903
= 1943 1674
spec 34 1 541
spec 33 51 1999
spec 1998 17 2000
+ 1 1923
+ 5 1683
= 2003 8
= 108 946
spec 15 17 541
spec 2005 51 2006
refl 2002
law 2008
subst 2004 1923 1903 2007 2009
+ 1994 1
= 2011 1949
spec 23 1 541
spec 22 17 2013
spec 2012 51 2014
subst 1996 2002 1997 2010 2015
subst 1996 1997 1988 2001 2016
s 42
= 1 1995
+ 42 0
s 2020
+ 1994 0
s 2022
= 2023 171
add0 42
law 2025
refl 2021
law 2027
subst 2024 2020 42 2026 2028
addS 42 0
law 2030
subst 1996 2021 2018 2029 2031
refl 1993
law 2033
subst 2019 1993 2018 2032 2034
= 1990 171
spec 2005 1 2006
refl 1989
law 2038
subst 2036 25 42 2037 2039
subst 1992 2018 1993 2035 2040
subst 1992 1993 1988 2017 2041
subst 1991 1989 1988 2042 2039
+ 1666 5
= 2044 1
+ 51 130
= 2046 1609
refl 1915
law 2048
subst 2047 25 42 2037 2049
= 1667 1614
spec 1676 17 1677
spec 2051 1 2052
subst 2045 1915 1988 2050 2053
= 1980 13
= 229 1
= 1 1683
= 1683 1
= 1689 171
refl 1926
law 2060
subst 2059 1725 17 1727 2061
addS 17 0
law 2063
subst 2058 1926 154 2062 2064
refl 1923
law 2066
subst 2057 1923 154 2065 2067
subst 2056 1923 1903 2007 2068
refl 155
law 2070
subst 2055 154 1903 2069 2071
subst 1987 1914 1988 2054 2072
subst 1987 1988 1989 2043 2073
subst 1981 25 5 1986 2074
mp 156 1979 2075
intro 2076
mp 1978 541 2077
intro 2078
gen 2079
mp 102 541 2080
intro 2081
dne 2082
intro 2083
gen 2084
gen 2085
mp 162 1974 2086
intro 2087
* 208 107
+ 2089 1
= 2090 141
imp 2091 89
all 2092
imp 2093 89
* 383 122
+ 2095 1
= 2096 2089
imp 2097 89
all 2098
imp 2099 89
* 5 107
* 122 1
+ 2101 2102
+ 2089 2103
= 2104 141
spec 2098 2103 541
* 17 122
+ 2107 64
+ 2095 2108
* 1 107
= 2109 2110
+ 208 5
+ 383 17
= 1 2113
refl 2112
law 2115
subst 2114 2112 122 541 2116
subst 912 122 2112 2117 914
* 2113 5
+ 2107 2119
+ 2095 2120
* 2113 1
= 2121 2122
= 1 1615
refl 108
law 2125
subst 2124 108 17 541 2126
subst 1594 17 108 2127 1600
= 2121 1
* 1 208
* 107 208
+ 2101 2131
+ 2130 2132
+ 64 2133
* 2112 108
* 2113 1615
= 1 2136
= 2136 1
+ 5 208
* 2139 946
+ 17 383
+ 5 122
* 2141 2142
= 2143 1
+ 64 2101
+ 2130 2131
+ 2145 2146
* 5 17
+ 2148 2107
* 5 383
* 122 383
+ 2150 2151
+ 2149 2152
= 2153 1
+ 2101 2146
+ 64 2155
+ 2107 2152
+ 2148 2157
+ 2148 1
= 2158 2159
+ 2150 1
+ 2107 2161
+ 2107 1
+ 2150 2163
= 2162 2164
+ 2131 8
+ 2131 1
+ 5 2167
= 2166 2168
all 2169
spec 34 2101 541
spec 2170 2130 2171
spec 2165 2131 2172
refl 2156
law 2174
subst 2160 2155 2133 2173 2175
+ 2149 1
+ 2148 2163
= 2177 2178
* 17 107
+ 2180 5
+ 2181 1
+ 2180 8
= 2182 2183
all 2184
spec 23 64 541
spec 2185 2101 2186
spec 2179 2146 2187
subst 2154 2156 2134 2176 2188
* 5 946
* 208 946
+ 2190 2191
* 17 2142
* 383 2142
+ 2193 2194
= 2195 1
+ 2145 2191
+ 2149 2194
= 2198 2177
= 2194 1
* 208 1
+ 2201 2089
* 383 5
+ 2203 2095
= 2204 1
+ 2130 2089
+ 2150 2095
= 2207 2161
* 383 1
* 1 383
= 2209 2210
spec 66 208 541
spec 2211 107 2212
refl 2206
law 2214
subst 2208 2089 2131 2213 2215
+ 1 2095
= 2204 2217
spec 2211 1 2212
refl 2202
law 2220
subst 2218 2201 2130 2219 2221
subst 2205 2206 2146 2216 2222
* 383 8
+ 2203 2209
= 2224 2225
* 388 8
* 388 5
* 388 1
+ 2228 2229
= 2227 2230
all 2231
spec 74 208 541
spec 2232 1 2233
spec 2226 107 2234
subst 2200 2202 2146 2223 2235
refl 2197
law 2237
subst 2199 2191 2146 2236 2238
+ 1 2194
= 2195 2240
= 2193 1
+ 59 2101
+ 69 2107
+ 1 2107
= 2244 2245
* 1 17
= 70 2247
spec 66 5 541
spec 2248 1 2249
refl 2243
law 2251
subst 2246 59 64 2250 2252
* 107 8
* 107 1
+ 143 2255
= 2254 2256
all 2257
spec 74 5 541
spec 2258 1 2259
spec 72 107 2260
subst 2242 2243 2145 2253 2261
refl 2192
law 2263
subst 2241 2190 2145 2262 2264
subst 2196 2197 2147 2239 2265
* 2141 1
+ 70 2209
= 2267 2268
* 130 1
+ 2255 59
= 2270 2271
all 2272
spec 80 5 541
spec 2273 208 2274
spec 2269 946 2275
subst 2144 2192 2147 2266 2276
subst 2144 2147 2134 2189 2277
* 2139 108
* 2141 1615
= 2280 2267
refl 2279
law 2282
subst 2281 108 946 1620 2283
* 1 1615
= 2136 2285
+ 383 1
+ 1 383
= 2287 2288
spec 15 208 541
spec 2289 5 2290
refl 2135
law 2292
subst 2286 2112 2139 2291 2293
subst 2138 2279 2140 2284 2294
subst 2138 2140 2134 2278 2295
subst 2137 2135 2134 2296 2293
+ 2130 2101
+ 64 2298
+ 2131 2299
+ 2150 2107
+ 2148 2301
+ 2151 2302
= 2303 1
+ 2131 2298
+ 64 2305
+ 2151 2301
+ 2148 2307
= 2308 2159
= 2307 1
+ 2131 2101
+ 2130 2311
+ 2151 2107
+ 2150 2313
= 2314 2161
+ 2151 1
+ 1 2151
= 2316 2317
spec 15 2131 541
spec 2318 2101 2319
refl 2312
law 2321
subst 2315 2311 2132 2320 2322
+ 2151 2161
+ 2150 2316
= 2324 2325
* 208 388
+ 2327 8
+ 2327 1
+ 5 2329
= 2328 2330
all 2331
spec 34 2131 541
spec 2332 2130 2333
spec 2326 2101 2334
subst 2310 2312 2133 2323 2335
refl 2306
law 2337
subst 2309 2305 2133 2336 2338
+ 2151 2159
+ 2148 2316
= 2340 2341
spec 2332 64 2333
spec 2342 2298 2343
subst 2304 2306 2134 2339 2344
* 2112 1
+ 2101 2346
+ 2131 2347
+ 2151 2120
= 2349 2316
= 2120 1
+ 64 2130
+ 2101 2352
+ 2148 2150
+ 2107 2354
= 2355 1
+ 2101 2130
+ 64 2357
+ 2107 2150
+ 2148 2359
= 2360 2159
= 2163 2245
spec 15 2101 541
spec 2362 2130 2363
refl 2358
law 2365
subst 2361 2357 2298 2364 2366
+ 2107 2159
= 2368 2178
spec 2170 64 2171
spec 2369 2130 2370
subst 2356 2358 2299 2367 2371
= 2120 2163
= 2119 1
* 2139 1
* 2141 5
= 2376 1
+ 59 2201
+ 69 2203
= 2379 1
+ 64 2201
+ 2148 2203
= 2382 2159
refl 2381
law 2384
subst 2383 2201 2130 2219 2385
+ 1 2203
= 2379 2387
refl 2378
law 2389
subst 2388 59 64 2250 2390
subst 2380 2381 2352 2386 2391
spec 2269 1 2275
subst 2377 2378 2352 2392 2393
= 2119 64
refl 2346
law 2396
subst 2395 2112 2139 2291 2397
subst 2374 2375 2352 2394 2398
refl 2347
law 2400
subst 2373 2346 2352 2399 2401
subst 2351 2353 2299 2372 2402
refl 2348
law 2404
subst 2350 2347 2299 2403 2405
+ 1 2120
= 2121 2407
+ 2089 2347
refl 2409
law 2410
subst 2408 2089 2131 2213 2411
subst 2129 2348 2300 2406 2412
subst 2129 2300 2134 2345 2413
subst 2129 2134 2135 2297 2414
subst 2123 108 17 2128 2415
subst 2111 2112 122 2118 2416
mp 2105 2106 2417
intro 2418
mp 2100 541 2419
intro 2420
gen 2421
mp 111 541 2422
intro 2423
dne 2424
mp 2094 541 2425
intro 2426
gen 2427
mp 126 541 2428
intro 2429
dne 2430
intro 2431
intro 2432
gen 2433
gen 2434
gen 2435
gen 2436
mp 153 2088 2437
intro 2438
+ 208 107
+ 2440 1
= 2441 128
imp 2442 89
all 2443
imp 2444 89
+ 383 122
+ 2446 1
= 2447 2440
imp 2448 89
all 2449
imp 2450 89
+ 2440 8
= 2452 128
spec 2449 8 541
+ 2446 18
= 2455 946
+ 2113 1
= 2455 2457
= 2455 1
+ 107 208
+ 5 2460
+ 1 2461
+ 2112 108
+ 2113 1615
= 1 2464
= 2464 1
+ 2139 946
+ 2141 2142
= 2468 1
+ 1 2460
+ 5 2470
spec 1951 1 1952
spec 32 2460 2472
+ 208 946
+ 5 2474
+ 383 2142
+ 17 2476
= 2477 25
= 2476 1
+ 1 2440
+ 5 2446
= 2481 8
spec 2289 107 2290
refl 2480
law 2484
subst 2482 2440 2460 2483 2485
+ 383 8
+ 5 2287
= 2487 2488
+ 388 8
+ 388 1
+ 5 2491
= 2490 2492
all 2493
spec 34 208 541
spec 2494 1 2495
spec 2489 107 2496
subst 2479 2480 2470 2486 2497
refl 2475
law 2499
subst 2478 2474 2470 2498 2500
+ 2141 1
+ 17 2287
= 2502 2503
+ 130 1
= 2505 1948
all 2506
spec 23 5 541
spec 2507 208 2508
spec 2504 946 2509
subst 2469 2475 2471 2501 2510
subst 2469 2471 2462 2473 2511
+ 2139 108
+ 2141 1615
= 2514 2502
refl 2513
law 2516
subst 2515 108 946 1620 2517
+ 1 1615
= 2464 2519
refl 2463
law 2521
subst 2520 2112 2139 2291 2522
subst 2466 2513 2467 2518 2523
subst 2466 2467 2462 2512 2524
subst 2465 2463 2462 2525 2522
+ 2460 13
+ 122 383
+ 5 17
+ 2528 2529
= 2530 1
+ 1 2139
+ 107 2532
+ 5 2141
+ 122 2534
= 2535 1
+ 107 2139
+ 1 2537
+ 122 2141
+ 5 2539
= 2540 8
+ 122 25
+ 17 123
= 2542 2543
spec 1631 5 1632
spec 2544 208 2545
refl 2538
law 2547
subst 2541 2537 2461 2546 2548
+ 122 8
+ 5 123
= 2550 2551
spec 1631 1 1632
spec 2552 2139 2553
subst 2536 2538 2462 2549 2554
+ 208 13
+ 107 2556
+ 383 2529
+ 122 2558
= 2559 123
= 2558 1
+ 1 2112
+ 5 2113
= 2563 8
refl 2562
law 2565
subst 2564 2112 2139 2291 2566
spec 2489 5 2496
subst 2561 2562 2532 2567 2568
refl 2557
law 2570
subst 2560 2556 2532 2569 2571
+ 2528 1
+ 122 2287
= 2573 2574
+ 2112 1
= 2576 1627
all 2577
spec 23 107 541
spec 2578 208 2579
spec 2575 13 2580
subst 2531 2557 2533 2572 2581
subst 2531 2533 2462 2555 2582
+ 2460 8
+ 2528 18
= 2585 2573
refl 2584
law 2587
subst 2586 8 13 1910 2588
+ 1 18
= 2455 2590
refl 2452
law 2592
subst 2591 2440 2460 2483 2593
subst 2459 2584 2527 2589 2594
subst 2459 2527 2462 2583 2595
subst 2459 2462 2463 2526 2596
subst 2458 108 17 2128 2597
subst 2456 2112 122 2118 2598
mp 2453 2454 2599
intro 2600
mp 2451 541 2601
intro 2602
gen 2603
mp 111 541 2604
intro 2605
dne 2606
mp 2445 541 2607
intro 2608
gen 2609
mp 126 541 2610
intro 2611
dne 2612
intro 2613
intro 2614
gen 2615
gen 2616
gen 2617
gen 2618
mp 140 2439 2619
intro 2620
= 123 17
imp 2622 89
all 2623
imp 2624 89
= 1628 107
imp 2626 89
all 2627
imp 2628 89
= 2550 17
spec 2627 8 541
+ 208 18
= 2632 1
= 2632 13
= 1 122
+ 208 17
= 1 2636
refl 1615
law 2638
subst 2637 1615 107 541 2639
refl 107
law 2641
subst 2635 107 1615 2640 2642
+ 1 2142
+ 1615 1
+ 2636 5
= 1 2646
= 2646 1
+ 2142 1
+ 17 208
+ 2650 5
= 2651 1
+ 5 945
spec 32 122 2472
+ 17 2112
= 2655 25
= 1628 950
spec 15 122 541
spec 2657 1 2658
refl 2551
law 2660
subst 2656 123 945 2659 2661
+ 2650 1
+ 17 1628
= 2663 2664
spec 2507 122 2508
spec 2665 1 2666
subst 2652 2551 2653 2662 2667
subst 2652 2653 2644 2654 2668
= 2646 13
spec 2657 5 2658
refl 2645
law 2672
subst 2670 1615 2142 2671 2673
subst 2648 2649 2644 2669 2674
subst 2647 2645 2644 2675 2673
+ 122 13
+ 208 2529
= 2678 1
+ 5 2636
= 2680 8
refl 2519
law 2682
subst 2681 1615 2142 2671 2683
all 2489
spec 34 122 541
spec 2685 1 2686
spec 1630 5 2687
subst 2679 2519 2644 2684 2688
= 2632 1628
refl 2550
law 2691
subst 2690 8 13 1910 2692
subst 2633 2677 2644 2689 2693
subst 2633 2644 2645 2676 2694
subst 2634 1615 107 2643 2695
subst 2633 108 17 2128 2696
mp 2630 2631 2697
intro 2698
mp 2629 541 2699
intro 2700
gen 2701
mp 111 541 2702
intro 2703
dne 2704
mp 2625 541 2705
intro 2706
gen 2707
mp 111 541 2708
intro 2709
dne 2710
intro 2711
intro 2712
gen 2713
gen 2714
gen 2715
mp 121 2621 2716
intro 2717
= 1646 1
spec 101 0 541
= 1725 1
subst 2721 5 1 541 1896
mp 2719 2720 2722
intro 2723
intro 2724
gen 2725
gen 2726
mp 106 2718 2727
intro 2728
spec 95 1 541
spec 3 1 541
mp 3 2730 2731
intro 2732
gen 2733
mp 98 2729 2734
intro 2735
= 1644 1
spec 90 0 541
mp 2737 2738 1650
intro 2739
gen 2740
mp 93 2736 2741
intro 2742
* 69 171
* 5 171
* 17 2745
= 2744 2746
imp 84 2747
all 2748
* 59 0
* 1 0
* 5 2751
= 2750 2752
ind 84
* 69 0
= 2755 1
= 0 1
* 5 0
* 17 0
= 2759 70
= 1 2758
mul0 1
law 2762
refl 2751
law 2764
subst 2761 2751 0 2763 2765
refl 2758
law 2767
subst 2760 0 2751 2766 2768
= 1 2759
mul0 5
law 2771
subst 2770 2758 0 2772 2768
subst 2757 2758 2752 2769 2773
mul0 59
law 2775
subst 2756 0 2752 2774 2776
mp 2753 2754 2777
* 107 17
* 2779 6
= 2780 1
+ 82 69
* 2779 5
+ 2783 2779
= 2784 1
+ 83 69
* 107 69
+ 2787 2779
= 2788 1
+ 59 5
* 17 2790
+ 69 17
* 107 2792
= 2793 2255
* 17 6
= 1 2795
mulS 5 1
law 2797
refl 2745
law 2799
subst 2796 2745 2790 2798 2800
refl 2791
law 2802
subst 2794 2790 2745 2801 2803
= 1 2793
+ 69 1
* 107 2806
+ 2787 2255
= 2807 2808
* 122 8
* 122 5
+ 2811 2102
= 2810 2812
all 2813
spec 74 17 541
spec 2814 59 2815
spec 2809 5 2816
subst 2805 2791 2786 2817 2803
subst 2789 2791 2746 2804 2818
+ 1 2779
= 2784 2820
refl 2782
law 2822
subst 2821 82 83 541 2823
subst 2785 2786 2746 2819 2824
mulS 69 1
law 2826
subst 2781 2782 2746 2825 2827
intro 2828
gen 2829
mp 2749 2778 2830
gen 2831
gen 2832
mp 87 2743 2833
intro 2834
+ 107 17
* 2836 5
= 2837 1
* 1 18
* 5 2836
= 2840 1
+ 2247 64
+ 2101 2148
= 2843 1
+ 70 64
+ 143 2148
+ 143 1
= 2846 2847
spec 66 1 541
spec 65 5 2849
refl 2845
law 2851
subst 2848 64 59 2850 2852
+ 1 2148
= 2843 2854
spec 65 17 2849
refl 2842
law 2857
subst 2855 2247 70 2856 2858
subst 2844 2845 77 2853 2859
* 5 108
+ 2101 59
= 2861 2862
spec 74 1 541
spec 73 17 2864
spec 2863 5 2865
subst 2841 2842 77 2860 2866
* 2836 1
* 1 2836
= 2868 2869
spec 66 18 541
spec 2870 1 2871
subst 2838 2839 77 2867 2872
gen 2873
gen 2874
gen 2875
mp 81 2835 2876
intro 2877
* 17 1876
* 17 171
+ 69 2880
= 2879 2881
imp 72 2882
all 2883
* 5 1644
+ 59 2758
= 2885 2886
ind 72
* 17 1646
= 2889 1
= 69 1
+ 59 0
+ 69 0
= 2893 2806
refl 2892
law 2895
subst 2894 0 2758 2773 2896
= 1 2893
add0 59
law 2899
subst 2898 2892 59 2900 2896
subst 2891 2892 2886 2897 2901
= 2889 70
refl 2885
law 2904
subst 2903 1644 1 1650 2905
subst 2890 59 2886 2902 2906
mp 2887 2888 2907
* 107 1890
= 2909 1
* 17 9
s 18
* 107 2912
= 2913 1
+ 68 17
* 107 18
+ 2916 107
= 2917 1
+ 71 17
+ 2779 143
+ 2920 107
= 2921 1
+ 70 17
+ 69 2923
+ 143 107
+ 2779 2925
+ 2779 1
= 2926 2927
* 107 6
= 1 2929
mulS 17 1
law 2931
refl 2880
law 2933
subst 2930 2880 2923 2932 2934
refl 2924
law 2936
subst 2928 2923 2880 2935 2937
+ 2920 1
+ 2779 2847
= 2939 2940
* 122 107
+ 2942 5
+ 2943 1
+ 2942 8
= 2944 2945
all 2946
spec 23 69 541
spec 2947 70 2948
spec 2941 17 2949
subst 2922 2924 2881 2938 2950
= 2917 946
refl 2915
law 2953
subst 2952 68 71 541 2954
subst 2918 2919 2881 2951 2955
mulS 17 8
law 2957
subst 2914 2915 2881 2956 2958
= 2909 2255
addS 5 1
law 2961
refl 2879
law 2963
subst 2960 1876 9 2962 2964
subst 2910 2911 2881 2959 2965
intro 2966
gen 2967
mp 2884 2908 2968
gen 2969
gen 2970
mp 75 2878 2971
intro 2972
* 171 5
= 2745 2974
imp 65 2975
all 2976
= 2751 48
ind 65
= 2758 1
* 0 5
= 1 2981
spec 49 1 541
refl 48
law 2984
subst 2982 48 0 2983 2985
subst 2980 0 48 2986 2763
mp 2978 2979 2987
= 2795 1
= 2792 1
+ 64 5
* 6 17
= 1 2992
spec 62 1 541
spec 61 5 2994
refl 2974
law 2996
subst 2993 2974 2991 2995 2997
= 2792 42
refl 2790
law 3000
subst 2999 59 64 541 3001
subst 2990 2991 2974 2998 3002
subst 2989 2790 2974 3003 2798
intro 3004
gen 3005
mp 2977 2988 3006
gen 3007
mp 67 2973 3008
intro 3009
* 6 171
+ 2745 171
= 3011 3012
imp 61 3013
all 3014
* 171 0
+ 2751 0
= 3016 3017
ind 61
* 6 0
= 3020 1
+ 2758 0
= 1 3022
add0 2751
law 3024
refl 3017
law 3026
subst 3023 3017 2751 3025 3027
subst 2757 2751 3017 3028 2766
mul0 171
law 3030
subst 3021 0 3017 3029 3031
mp 3018 3019 3032
* 154 6
= 3034 1
+ 58 6
* 154 5
+ 3037 154
= 3038 1
+ 60 6
+ 69 5
+ 3041 154
= 3042 1
+ 60 5
s 3044
+ 3041 17
s 3046
= 3047 1
+ 2790 1
s 3049
+ 2792 5
s 3051
= 3052 1
+ 2790 171
+ 2792 6
= 3055 1878
refl 3054
law 3057
subst 3056 2790 2745 2801 3058
= 1 3055
addS 2790 1
law 3061
subst 3060 3054 3050 3062 3058
subst 3053 3054 3012 3059 3063
= 3047 171
+ 3041 1
+ 2806 5
= 3066 3067
+ 2779 5
+ 3069 1
+ 2927 5
= 3070 3071
all 3072
spec 29 59 541
spec 3073 1 3074
spec 3068 5 3075
refl 3045
law 3077
subst 3065 3044 3049 3076 3078
subst 3048 3050 3012 3064 3079
addS 60 5
law 3081
subst 3043 3045 3012 3080 3082
= 3038 1882
refl 3036
law 3085
subst 3084 58 60 541 3086
subst 3039 3040 3012 3083 3087
mulS 6 1
law 3089
subst 3035 3036 3012 3088 3090
intro 3091
gen 3092
mp 3015 3033 3093
gen 3094
mp 63 3010 3095
intro 3096
* 51 171
= 3098 171
imp 56 3099
all 3100
* 51 0
= 3102 0
ind 56
mul0 51
law 3105
mp 3103 3104 3106
* 51 6
= 3108 1
+ 55 51
* 51 5
+ 3111 51
= 3112 1
+ 55 0
s 3114
+ 3111 0
s 3116
= 3117 1
s 55
s 3111
= 3120 171
refl 3119
law 3122
subst 3121 55 1 541 3123
= 3117 171
add0 55
law 3126
refl 3115
law 3128
subst 3125 3114 55 3127 3129
subst 3118 3119 171 3124 3130
addS 55 0
law 3132
subst 3113 3115 171 3131 3133
mulS 51 1
law 3135
subst 3109 3110 171 3134 3136
intro 3137
gen 3138
mp 3101 3107 3139
mp 57 3097 3140
intro 3141
* 5 51
= 3143 1
+ 2751 1
+ 2758 5
= 3146 1
= 3146 13
refl 3145
law 3149
subst 3148 2751 0 2763 3150
subst 3147 2 1 2731 3151
mulS 1 0
law 3153
subst 3144 3145 1 3152 3154
gen 3155
mp 54 3142 3156
intro 3157
* 0 171
= 3159 0
imp 49 3160
all 3161
* 0 0
= 3163 0
ind 49
mul0 0
law 3166
mp 3164 3165 3167
* 0 6
= 3169 1
+ 48 0
+ 2981 0
= 3172 1
add0 48
law 3174
subst 3173 48 0 541 3175
mulS 0 1
law 3177
subst 3170 3171 0 3176 3178
intro 3179
gen 3180
mp 3162 3168 3181
mp 50 3158 3182
intro 3183
= 108 25
imp 3185 546
= 123 8
= 122 5
imp 3187 3188
all 3189
spec 40 17 541
spec 3190 5 3191
spec 3186 1 3192
= 130 1
= 1994 1
spec 14 5 1639
subst 3195 13 8 3196 541
subst 3194 42 8 3197 2037
mp 36 3193 3198
intro 3199
gen 3200
gen 3201
gen 3202
mp 47 3184 3203
intro 3204
+ 17 171
= 3206 1876
imp 3207 37
imp 38 3208
all 3209
= 1646 1644
imp 3211 99
ind 38
subst 2721 1644 1 1650 541
subst 446 1646 1 3214 1899
intro 3215
mp 3212 3213 3216
= 1989 9
inj 25 8
law 3219
+ 107 6
= 3221 1
subst 3222 1876 9 2962 541
= 1 3221
addS 17 1
law 3225
refl 3206
law 3227
subst 3224 3206 1989 3226 3228
subst 1992 3206 9 3223 3229
mp 3218 3220 3230
mp 36 541 3231
intro 3232
intro 3233
gen 3234
mp 3210 3217 3235
gen 3236
gen 3237
mp 41 3205 3238
intro 3239
+ 107 18
= 3241 1
+ 2836 5
= 3243 1
+ 2529 1
+ 17 107
+ 3246 1
+ 17 108
= 3247 3248
spec 2507 17 2508
spec 3249 1 3250
= 3243 13
spec 2005 5 2006
refl 19
law 3254
subst 3252 18 2529 3253 3255
subst 3244 3245 31 3251 3256
= 1 3243
+ 2836 1
+ 107 25
= 3259 3260
= 2645 2550
all 3262
spec 23 17 541
spec 3263 5 3264
spec 3261 1 3265
subst 3258 19 20 3266 3255
subst 3242 19 31 3257 3267
gen 3268
gen 3269
gen 3270
mp 35 3240 3271
intro 3272
+ 17 13
+ 130 17
= 1 3275
spec 3263 1 3264
spec 2506 5 3277
refl 26
law 3279
subst 3276 26 3274 3278 3280
= 3241 108
refl 20
law 3283
subst 3282 8 13 1910 3284
subst 3242 3274 26 3281 3285
subst 3244 20 26 3286 3266
gen 3287
gen 3288
gen 3289
mp 30 3273 3290
intro 3291
+ 18 171
+ 17 1876
= 3293 3294
imp 21 3295
all 3296
+ 8 0
+ 5 1644
= 3298 3299
ind 21
+ 18 0
= 3302 1
= 18 25
= 1 1646
refl 1644
law 3306
subst 3305 1644 1 1650 3307
refl 8
law 3309
subst 3304 1 1644 3308 3310
add0 8
law 3312
subst 3303 8 3299 3311 3313
mp 3300 3301 3314
+ 2836 6
= 3316 1
s 19
s 3243
= 3319 1
s 20
s 3241
= 3322 1
+ 17 9
+ 107 2912
= 3325 108
= 1 1890
subst 3327 1876 9 2962 1958
refl 3324
law 3329
subst 3326 9 1876 3328 3330
= 1 3325
addS 17 8
law 3333
subst 3332 3324 3321 3334 3330
subst 3323 3324 3294 3331 3335
= 3319 171
refl 3318
law 3338
subst 3337 19 20 541 3339
subst 3320 3321 3294 3336 3340
addS 18 1
law 3342
subst 3317 3318 3294 3341 3343
intro 3344
gen 3345
mp 3297 3315 3346
gen 3347
gen 3348
mp 24 3292 3349
intro 3350
+ 171 5
= 1876 3352
imp 14 3353
all 3354
= 1644 2
ind 14
+ 0 5
= 1 3358
refl 2
law 3360
subst 3359 2 1 2731 3361
subst 2719 1 2 3362 1650
mp 3356 3357 3363
= 2912 1
s 13
+ 6 17
= 1 3367
spec 11 1 541
spec 10 5 3369
refl 3352
law 3371
subst 3368 3352 3366 3370 3372
= 2912 171
refl 9
law 3375
subst 3374 8 13 541 3376
subst 3365 3366 3352 3373 3377
subst 1891 9 3352 3378 2962
intro 3379
gen 3380
mp 3355 3364 3381
gen 3382
mp 16 3351 3383
intro 3384
+ 6 171
s 1876
= 3386 3387
imp 10 3388
all 3389
+ 171 0
= 3391 1645
ind 10
+ 6 0
= 3394 1
subst 1840 1 1644 3308 1865
add0 171
law 3397
subst 3395 171 1645 3396 3398
mp 3392 3393 3399
+ 154 6
= 3401 1
s 7
s 1892
= 3404 1
s 9
s 2912
= 3407 171
refl 3406
law 3409
subst 3408 9 1876 3328 3410
= 3404 171
refl 3403
law 3413
subst 3412 7 9 541 3414
subst 3405 3406 3387 3411 3415
addS 6 1
law 3417
subst 3402 3403 3387 3416 3418
intro 3419
gen 3420
mp 3390 3400 3421
gen 3422
mp 12 3385 3423
intro 3424
+ 0 171
= 3426 171
imp 3 3427
all 3428
+ 0 0
= 3430 0
ind 3
add0 0
law 3433
mp 3431 3432 3434
+ 0 6
= 3436 1
s 2
s 3358
= 3439 171
refl 3438
law 3441
subst 3440 2 1 541 3442
addS 0 1
law 3444
subst 3437 3438 171 3443 3445
intro 3446
gen 3447
mp 3429 3435 3448
mp 4 3425 3449"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → (n11 = n12)) → (((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → False) → (n11 = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((n7 = (n10 + n10)) → False)) → False) → (n8 = n9)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → (n11 = n12)) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → False) → (n11 = n13))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → ((∃ n10 : Nat, (n7 = (n10 + n10))) → (n8 = n9)))))))))))))))) :=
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
