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
* 1 27
s 118
= 20 119
imp 120 6
all 121
imp 122 6
* 2 119
+ 124 18
= 13 125
imp 126 6
all 127
imp 128 6
imp 129 6
imp 123 130
imp 131 6
= 0 73
imp 133 6
all 134
imp 135 6
imp 136 6
= 18 2
imp 137 138
imp 132 139
imp 117 140
imp 101 141
imp 9 142
all 143
all 144
all 145
all 146
all 147
all 148
all 149
all 150
all 151
all 152"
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
= 382 343
imp 548 89
all 549
imp 550 89
+ 349 107
= 348 552
imp 553 89
all 554
imp 555 89
imp 556 89
imp 551 557
imp 558 89
= 155 426
imp 560 89
all 561
imp 562 89
+ 431 17
= 324 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 439 99
imp 571 572
s 388
* 574 324
s 575
= 155 576
imp 577 89
all 578
imp 579 89
* 1 576
+ 581 17
= 331 582
imp 583 89
all 584
imp 585 89
imp 586 89
imp 580 587
imp 588 89
= 7 576
imp 590 89
all 591
imp 592 89
+ 581 5
= 331 594
imp 595 89
all 596
imp 597 89
imp 598 89
imp 593 599
imp 600 89
imp 601 99
imp 589 602
all 603
* 229 331
s 605
= 155 606
imp 607 89
all 608
imp 609 89
* 1 606
+ 611 17
= 415 612
imp 613 89
all 614
imp 615 89
imp 616 89
imp 610 617
imp 618 89
= 7 606
imp 620 89
all 621
imp 622 89
+ 611 5
= 415 624
imp 625 89
all 626
imp 627 89
imp 628 89
imp 623 629
imp 630 89
imp 631 99
imp 619 632
all 633
all 634
= 491 297
imp 636 89
all 637
imp 638 89
imp 639 89
imp 295 640
imp 641 89
= 491 309
imp 643 89
all 644
imp 645 89
imp 646 89
imp 308 647
imp 648 89
imp 649 99
imp 642 650
all 651
all 652
all 653
spec 322 341 541
spec 654 465 655
spec 635 122 656
spec 604 1 657
spec 573 17 658
mp 357 659 541
mp 559 660 541
mp 365 541 541
subst 547 1 17 661 662
intro 663
mp 367 541 541
intro 665
intro 666
mp 369 541 667
intro 668
dne 669
mp 367 664 670
intro 671
mp 364 541 541
intro 673
intro 674
mp 369 541 675
intro 676
dne 677
mp 364 672 678
intro 679
mp 370 541 541
intro 681
intro 682
mp 372 541 683
intro 684
dne 685
mp 370 680 686
intro 687
mp 357 541 541
intro 689
intro 690
mp 372 541 691
intro 692
dne 693
mp 357 688 694
intro 695
mp 373 541 541
intro 697
intro 698
mp 375 541 699
intro 700
dne 701
mp 373 696 702
intro 703
mp 340 541 541
intro 705
intro 706
mp 375 541 707
intro 708
dne 709
mp 340 704 710
intro 711
mp 376 712 541
mp 546 541 713
intro 714
gen 715
mp 378 541 716
intro 717
dne 718
mp 37 541 719
intro 720
gen 721
mp 381 545 722
intro 723
dne 724
intro 725
intro 726
intro 727
intro 728
intro 729
gen 730
gen 731
gen 732
gen 733
gen 734
gen 735
gen 736
gen 737
gen 738
gen 739
intro 740
* 291 1
+ 742 5
= 743 208
imp 744 89
all 745
imp 746 89
imp 747 89
imp 308 748
imp 749 89
+ 742 17
= 751 208
imp 752 89
all 753
imp 754 89
imp 755 89
imp 295 756
imp 757 89
= 382 394
imp 759 89
all 760
imp 761 89
* 394 1
+ 763 107
= 764 383
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
+ 763 5
= 772 383
imp 773 89
all 774
imp 775 89
imp 776 89
imp 398 777
imp 778 89
imp 779 446
imp 771 780
* 209 383
s 782
= 155 783
imp 784 89
all 785
imp 786 89
* 783 1
+ 788 17
= 789 388
imp 790 89
all 791
imp 792 89
imp 793 89
imp 787 794
imp 795 89
= 7 783
imp 797 89
all 798
imp 799 89
+ 788 5
= 801 388
imp 802 89
all 803
imp 804 89
imp 805 89
imp 800 806
imp 807 89
imp 808 99
imp 796 809
all 810
= 235 465
imp 812 89
all 813
imp 814 89
imp 815 89
imp 233 816
imp 817 89
= 247 465
imp 819 89
all 820
imp 821 89
imp 822 89
imp 246 823
imp 824 89
imp 825 99
imp 818 826
all 827
all 828
spec 259 122 541
spec 829 261 830
spec 811 5 831
spec 781 1 832
imp 407 779
* 471 1
+ 835 5
= 836 388
imp 837 89
all 838
imp 839 89
imp 840 89
imp 475 841
imp 842 89
imp 484 843
all 844
= 465 268
imp 846 89
all 847
imp 848 89
imp 849 89
imp 266 850
imp 851 89
= 277 465
imp 853 89
all 854
imp 855 89
imp 856 89
imp 266 857
imp 858 89
imp 852 859
all 860
all 861
spec 288 122 541
spec 862 107 863
spec 845 17 864
spec 834 5 865
mp 304 866 541
mp 758 833 867
spec 834 1 865
mp 316 869 541
mp 750 868 870
intro 871
intro 872
gen 873
gen 874
gen 875
gen 876
gen 877
mp 323 741 878
intro 879
mp 266 541 541
intro 881
intro 882
mp 274 541 883
intro 884
dne 885
mp 266 541 886
mp 272 541 541
intro 888
intro 889
mp 274 541 890
intro 891
dne 892
spec 753 1 541
* 291 5
+ 895 17
= 896 1
= 1 208
refl 122
law 899
subst 898 122 268 541 900
= 896 42
= 742 296
spec 66 262 541
spec 903 1 904
refl 277
law 906
subst 902 276 267 905 907
subst 897 268 122 901 908
mp 278 894 909
intro 910
mp 755 541 911
intro 912
gen 913
mp 271 893 914
intro 915
dne 916
mp 281 887 917
intro 918
intro 919
gen 920
gen 921
gen 922
gen 923
mp 289 880 924
intro 925
imp 219 89
all 927
+ 214 17
= 215 929
+ 1 122
+ 1 107
= 931 932
= 122 107
imp 933 934
+ 1 208
= 936 13
= 208 5
imp 937 938
all 939
spec 46 107 541
spec 940 17 941
spec 935 214 942
* 209 17
+ 944 122
= 945 1
= 383 1
* 209 1
+ 948 107
+ 944 107
= 949 950
= 1 5
= 1 17
= 8 107
imp 954 89
all 955
imp 956 89
imp 957 446
imp 116 958
spec 197 5 541
spec 959 1 960
= 382 209
imp 962 89
all 963
imp 964 89
= 207 408
imp 966 89
all 967
imp 968 89
* 209 5
+ 970 107
= 971 383
+ 948 122
= 973 383
imp 974 182
imp 972 975
imp 969 976
+ 209 1
= 978 574
imp 979 89
all 980
imp 981 89
* 408 5
+ 983 122
= 984 388
* 408 1
+ 986 208
= 987 388
imp 988 182
imp 985 989
imp 982 990
all 991
+ 408 1
s 465
= 993 994
imp 995 89
all 996
imp 997 89
* 574 5
+ 999 208
= 1000 465
* 574 1
+ 1002 17
= 1003 465
imp 1004 182
imp 1001 1005
imp 998 1006
all 1007
all 1008
s 341
= 207 1010
imp 1011 89
all 1012
imp 1013 89
* 994 5
+ 1015 107
= 1016 341
* 994 1
+ 1018 17
= 1019 341
imp 1020 182
imp 1017 1021
imp 1014 1022
all 1023
all 1024
all 1025
= 215 348
= 218 348
imp 1028 182
imp 1027 1029
imp 213 1030
all 1031
all 1032
all 1033
all 1034
spec 227 208 541
spec 1035 122 1036
spec 1026 17 1037
spec 1009 107 1038
spec 992 1 1039
spec 977 5 1040
mp 965 1041 541
mp 219 1042 541
mp 216 1043 541
mp 103 961 1044
= 978 408
imp 1046 89
all 1047
imp 1048 89
= 945 383
= 949 383
imp 1051 957
imp 1050 1052
imp 1049 1053
= 993 574
imp 1055 89
all 1056
imp 1057 89
+ 983 208
= 1059 388
+ 986 122
= 1061 388
imp 1062 182
imp 1060 1063
imp 1058 1064
all 1065
+ 574 1
= 1067 994
imp 1068 89
all 1069
imp 1070 89
+ 999 383
= 1072 465
imp 1073 1005
imp 1071 1074
all 1075
all 1076
spec 1026 107 1037
spec 1077 17 1078
spec 1066 5 1079
spec 1054 1 1080
mp 213 1081 541
mp 216 1082 541
mp 219 1083 541
mp 182 1045 1084
refl 5
law 1086
subst 953 5 1 1085 1087
refl 1
law 1089
subst 952 1 5 1088 1090
refl 929
law 1092
subst 951 5 1 1091 1093
= 1 971
refl 218
law 1096
subst 1095 218 208 541 1097
subst 947 218 929 1094 1098
subst 946 208 929 1099 541
mp 930 943 1100
mp 546 541 1101
intro 1102
gen 1103
mp 928 541 1104
intro 1105
dne 1106
mp 37 541 1107
intro 1108
gen 1109
mp 238 541 1110
intro 1111
dne 1112
intro 1113
mp 251 541 541
intro 1115
intro 1116
mp 253 541 1117
intro 1118
dne 1119
mp 251 1114 1120
intro 1121
mp 246 541 541
intro 1123
intro 1124
mp 253 541 1125
intro 1126
dne 1127
mp 246 1122 1128
intro 1129
mp 254 1130 541
intro 1131
mp 239 541 541
intro 1133
intro 1134
mp 241 541 1135
intro 1136
dne 1137
mp 239 1132 1138
intro 1139
mp 233 541 541
intro 1141
intro 1142
mp 241 541 1143
intro 1144
dne 1145
mp 233 1140 1146
intro 1147
mp 242 1148 541
intro 1149
intro 1150
gen 1151
gen 1152
gen 1153
gen 1154
mp 260 926 1155
intro 1156
s 945
+ 1158 1
= 1159 945
imp 1160 89
all 1161
imp 1162 89
spec 167 215 541
+ 971 1
= 1165 945
imp 1166 89
all 1167
imp 1168 89
= 1159 971
imp 1170 89
all 1171
imp 1172 89
* 408 107
+ 1174 208
s 1175
+ 1176 1
* 408 17
+ 1178 122
= 1177 1179
imp 1180 89
all 1181
imp 1182 89
+ 1179 1
= 1184 5
imp 1185 89
all 1186
imp 1187 89
= 1177 5
imp 1189 89
all 1190
imp 1191 89
imp 1188 1192
imp 1183 1193
* 574 122
+ 1195 383
s 1196
+ 1197 1
= 1198 17
imp 1199 89
all 1200
imp 1201 89
= 1198 5
imp 1203 89
all 1204
imp 1205 89
imp 103 1206
imp 1202 1207
all 1208
s 215
spec 120 1210 541
spec 1209 218 1211
spec 1194 215 1212
+ 944 209
+ 1214 1
= 1215 971
imp 1216 89
all 1217
imp 1218 89
= 1159 1214
imp 1220 89
all 1221
imp 1222 89
+ 1174 408
= 1177 1224
imp 1225 89
all 1226
imp 1227 89
+ 1224 1
= 1229 5
imp 1230 89
all 1231
imp 1232 89
imp 1233 1192
imp 1228 1234
+ 214 206
spec 1209 1236 1211
spec 1235 218 1237
+ 944 206
+ 1239 1
= 1240 1214
imp 1241 89
all 1242
imp 1243 89
= 1159 1239
imp 1245 89
all 1246
imp 1247 89
+ 1174 209
= 1177 1249
imp 1250 89
all 1251
imp 1252 89
+ 1249 1
= 1254 5
imp 1255 89
all 1256
imp 1257 89
imp 1258 1192
imp 1253 1259
+ 214 229
spec 1209 1261 1211
spec 1260 1236 1262
= 1210 1261
= 1158 1
imp 1265 1192
spec 105 1210 541
spec 1266 1261 1267
= 1 1239
addS 214 107
law 1270
refl 1261
law 1272
subst 1269 1261 1210 1271 1273
mp 1264 1268 1274
mp 1248 1263 1275
+ 944 1
= 1277 944
imp 1278 89
all 1279
imp 1280 89
+ 1174 1
= 1282 1174
imp 1283 89
all 1284
imp 1285 89
= 978 5
imp 1287 89
all 1288
imp 1289 89
+ 1174 5
= 1254 1291
imp 1292 89
all 1293
imp 1294 89
imp 1290 1295
imp 1286 1296
+ 1195 1
= 1298 1195
imp 1299 89
all 1300
imp 1301 89
+ 1195 17
+ 1303 1
+ 1195 5
= 1304 1305
imp 1306 89
all 1307
imp 1308 89
imp 103 1309
imp 1302 1310
all 1311
* 994 208
+ 1313 1
= 1314 107
imp 1315 89
all 1316
imp 1317 89
+ 1313 17
+ 1319 1
= 1320 130
imp 1321 89
all 1322
imp 1323 89
imp 103 1324
imp 1318 1325
all 1326
all 1327
spec 139 214 541
spec 1328 214 1329
spec 1312 229 1330
spec 1297 206 1331
spec 92 214 541
mp 1281 1332 1333
mp 213 1334 541
mp 1244 1276 1335
mp 1223 1238 1336
+ 970 1
= 1338 971
imp 1339 89
all 1340
imp 1341 89
= 1215 970
imp 1343 89
all 1344
imp 1345 89
= 1229 1178
imp 1347 89
all 1348
imp 1349 89
+ 1178 1
= 1351 5
imp 1352 89
all 1353
imp 1354 89
imp 1355 1233
imp 1350 1356
+ 1195 574
+ 1358 1
= 1359 17
imp 1360 89
all 1361
imp 1362 89
= 1359 5
imp 1364 89
all 1365
imp 1366 89
imp 103 1367
imp 1363 1368
all 1369
spec 120 1236 541
spec 1370 217 1371
spec 1357 218 1372
* 209 154
+ 1374 1
= 1375 970
imp 1376 89
all 1377
imp 1378 89
= 1215 1374
imp 1380 89
all 1381
imp 1382 89
* 408 229
= 1229 1384
imp 1385 89
all 1386
imp 1387 89
+ 1384 1
= 1389 5
imp 1390 89
all 1391
imp 1392 89
imp 1393 1233
imp 1388 1394
* 206 6
spec 1370 1396 1371
spec 1395 217 1397
= 1236 1396
= 1214 1
imp 1400 1233
spec 105 1236 541
spec 1401 1396 1402
= 1 1374
mulS 206 5
law 1405
refl 1396
law 1407
subst 1404 1396 1236 1406 1408
mp 1399 1403 1409
mp 1383 1398 1410
= 978 209
imp 1412 89
all 1413
imp 1414 89
= 993 408
imp 1416 89
all 1417
imp 1418 89
= 382 5
imp 1420 89
all 1421
imp 1422 89
= 1389 983
imp 1424 89
all 1425
imp 1426 89
imp 1423 1427
imp 1419 1428
= 1067 574
imp 1430 89
all 1431
imp 1432 89
* 574 17
+ 1434 1
= 1435 999
imp 1436 89
all 1437
imp 1438 89
imp 103 1439
imp 1433 1440
all 1441
+ 994 1
= 1443 107
imp 1444 89
all 1445
imp 1446 89
* 994 17
+ 1448 1
= 1449 143
imp 1450 89
all 1451
imp 1452 89
imp 103 1453
imp 1447 1454
all 1455
all 1456
spec 152 206 541
spec 1457 206 1458
spec 1442 6 1459
spec 1429 1 1460
spec 92 206 541
mp 1415 1461 1462
mp 190 1463 541
mp 1379 1411 1464
mp 1346 1373 1465
= 218 218
spec 1340 17 541
mp 1467 1468 1097
intro 1469
mp 1342 1466 1470
mp 1219 1337 1471
mp 1173 1213 1472
= 218 215
= 971 1
imp 1475 1188
spec 105 218 541
spec 1476 215 1477
= 1 945
refl 215
law 1480
subst 1479 215 208 541 1481
subst 1475 208 215 1482 541
mp 1474 1478 1483
mp 1169 1473 1484
mp 1163 1164 1485
intro 1486
imp 182 89
spec 204 1 541
spec 203 5 1489
mp 1488 1490 541
mp 190 1487 1491
intro 1492
dne 1493
intro 1494
intro 1495
intro 1496
gen 1497
gen 1498
gen 1499
gen 1500
gen 1501
gen 1502
mp 228 1157 1503
intro 1504
imp 952 89
spec 193 1 541
spec 192 5 1507
imp 116 89
imp 1509 957
spec 184 5 541
spec 1510 1 1511
mp 178 1512 541
mp 182 1508 1513
imp 446 116
spec 105 5 541
spec 1515 1 1516
subst 952 1 5 541 1090
mp 99 1517 1518
mp 103 541 1519
intro 1520
mp 1506 1514 1521
intro 1522
gen 1523
gen 1524
mp 205 1505 1525
intro 1526
= 155 17
imp 1528 89
all 1529
imp 1530 89
spec 167 5 541
= 382 17
imp 1533 89
all 1534
imp 1535 89
imp 103 1423
imp 1536 1537
= 207 17
imp 1539 89
all 1540
imp 1541 89
= 207 5
imp 1543 89
all 1544
imp 1545 89
imp 103 1546
imp 1542 1547
all 1548
spec 120 6 541
spec 1549 1 1550
spec 1538 5 1551
imp 446 89
imp 1553 1423
imp 116 1554
spec 193 5 541
spec 1555 1 1556
mp 103 1557 541
mp 186 1558 541
mp 190 1552 1559
mp 182 1560 541
mp 1531 1532 1561
intro 1562
dne 1563
intro 1564
intro 1565
gen 1566
gen 1567
mp 198 1527 1568
intro 1569
spec 176 1 541
mp 170 1571 541
= 207 107
imp 1573 89
all 1574
imp 1575 89
spec 1574 1 541
+ 206 5
= 1578 1
= 1 107
= 1 128
refl 130
law 1582
subst 1581 130 17 541 1583
refl 17
law 1585
subst 1580 17 130 1584 1586
= 1578 123
subst 953 5 171 541 1087
+ 51 932
+ 107 171
+ 122 6
= 1 1592
= 1592 1
+ 51 1
+ 107 1595
+ 51 5
+ 122 1597
= 1598 1
+ 51 108
+ 122 5
+ 51 1601
= 1602 1595
= 123 931
spec 15 107 541
spec 1604 1 1605
refl 1600
law 1607
subst 1603 108 932 1606 1608
+ 122 1595
+ 51 123
= 1610 1611
+ 208 8
+ 208 1
+ 5 1614
= 1613 1615
all 1616
spec 34 107 541
spec 1617 51 1618
spec 1612 1 1619
subst 1599 1600 1590 1609 1620
= 1592 123
= 6 1
+ 1 51
spec 15 1 541
spec 14 51 1625
+ 5 51
= 1 1627
= 1627 1
+ 1 0
s 1630
+ 5 0
s 1632
= 1633 171
add0 1
law 1635
refl 1631
law 1637
subst 1634 1630 1 1636 1638
addS 1 0
law 1640
subst 1629 1631 171 1639 1641
refl 1624
law 1643
subst 1628 1624 171 1642 1644
subst 1623 1624 1595 1626 1645
refl 1591
law 1647
subst 1622 171 1595 1646 1648
subst 1594 1596 1590 1621 1649
subst 1593 1591 1590 1650 1648
+ 51 107
+ 1652 1
+ 51 122
+ 1654 5
= 1655 1
+ 1654 1
= 1657 1611
+ 1597 1
+ 51 8
= 1659 1660
all 1661
spec 23 51 541
spec 1662 107 1663
spec 1658 1 1664
subst 1656 1600 1590 1609 1665
= 1578 13
= 206 1
+ 107 51
spec 1604 51 1605
+ 122 51
= 1 1671
= 1671 1
+ 107 0
s 1674
+ 122 0
s 1676
= 1677 171
add0 107
law 1679
refl 1675
law 1681
subst 1678 1674 107 1680 1682
addS 107 0
law 1684
subst 1673 1675 229 1683 1685
refl 1669
law 1687
subst 1672 1669 229 1686 1688
subst 1668 1669 1652 1670 1689
refl 382
law 1691
subst 1667 229 1652 1690 1692
subst 1579 1653 1590 1666 1693
subst 1579 1590 1591 1651 1694
subst 1588 171 5 1589 1695
subst 1579 130 17 1587 1696
mp 1533 1577 1697
intro 1698
mp 1576 541 1699
intro 1700
gen 1701
mp 174 1572 1702
intro 1703
dne 1704
mp 1536 541 1705
intro 1706
= 107 108
subst 952 1 0 541 1090
= 1 1674
+ 17 0
add0 17
law 1712
refl 1711
law 1714
subst 1710 1711 17 1713 1715
subst 1708 0 1 1709 1716
subst 366 25 5 541 1717
mp 37 541 1718
intro 1719
dne 1720
mp 1536 541 1721
intro 1722
mp 170 1707 1723
intro 1724
dne 1725
mp 1536 541 1726
intro 1727
gen 1728
mp 102 541 1729
intro 1730
dne 1731
intro 1732
intro 1733
gen 1734
gen 1735
mp 194 1570 1736
intro 1737
imp 190 89
= 8 154
imp 1740 89
all 1741
imp 1742 89
imp 1739 1743
all 1744
imp 184 1745
all 1746
imp 97 89
= 8 0
imp 1749 89
all 1750
imp 1751 89
imp 1748 1752
all 1753
ind 184
spec 97 1 541
mp 97 541 1756
intro 1757
dne 1758
intro 1759
gen 1760
mp 1754 1755 1761
= 25 229
imp 1763 89
all 1764
imp 1765 89
= 8 206
imp 1767 89
all 1768
imp 1769 89
spec 161 1 541
spec 160 17 1771
= 123 5
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
= 8 122
imp 1778 89
all 1779
imp 1780 89
imp 1777 1781
spec 1782 1 541
= 207 6
imp 1784 89
all 1785
imp 1786 89
imp 1776 1787
spec 161 17 541
spec 1788 1 1789
mp 116 1790 541
subst 1546 171 5 1589 1791
mp 1536 541 1792
intro 1793
mp 1509 1783 1794
mp 957 1772 1795
subst 1770 171 5 1589 1796
mp 1766 541 1797
intro 1798
gen 1799
mp 174 1572 1800
intro 1801
dne 1802
mp 1743 541 1803
intro 1804
= 8 229
imp 1806 89
all 1807
imp 1808 89
spec 97 6 541
subst 1809 0 1 1709 1810
mp 1743 541 1811
intro 1812
mp 170 1805 1813
intro 1814
dne 1815
intro 1816
gen 1817
intro 1818
gen 1819
mp 1747 1762 1820
mp 185 1738 1821
intro 1822
= 171 0
imp 1824 89
= 6 171
imp 1826 89
all 1827
imp 1828 89
imp 1825 1829
imp 176 1830
all 1831
= 0 0
imp 1833 89
= 0 171
imp 1835 89
all 1836
imp 1837 89
imp 1834 1838
ind 176
refl 0
law 1841
mp 1833 541 1842
intro 1843
dne 1844
intro 1845
mp 1839 1840 1846
= 171 171
spec 1827 1 541
refl 171
law 1850
mp 1848 1849 1851
intro 1852
intro 1853
intro 1854
gen 1855
mp 1832 1847 1856
mp 177 1823 1857
intro 1858
nz 1
law 1860
+ 5 171
= 1862 1632
+ 1 6
= 1864 1630
= 6 0
imp 1865 1866
+ 1 154
= 1868 13
= 154 5
imp 1869 1870
all 1871
spec 46 171 541
spec 1872 0 1873
spec 1867 5 1874
+ 17 6
= 1876 1
+ 154 5
= 1878 1
= 1 1711
add0 5
law 1881
refl 1632
law 1883
subst 1880 1632 5 1882 1884
subst 1879 5 1632 1885 541
+ 51 13
= 1 1878
+ 51 17
+ 1889 5
= 1890 1
+ 51 18
= 1892 1595
= 25 42
spec 15 5 541
spec 1894 1 1895
refl 1660
law 1897
subst 1893 8 13 1896 1898
+ 1889 1
+ 51 25
= 1900 1901
spec 1662 5 1663
spec 1902 1 1903
subst 1891 1660 1887 1899 1904
= 1878 13
= 154 1
spec 1894 51 1895
+ 17 51
= 1 1909
= 1909 1
s 1711
= 1912 171
refl 1633
law 1914
subst 1913 1632 5 1882 1915
addS 5 0
law 1917
subst 1911 1633 6 1916 1918
refl 1627
law 1920
subst 1910 1627 6 1919 1921
subst 1907 1627 1597 1908 1922
refl 7
law 1924
subst 1906 6 1597 1923 1925
subst 1879 1659 1887 1905 1926
subst 1888 7 1887 1927 1925
+ 5 1595
+ 17 1597
= 1930 1
+ 17 1595
= 1932 1901
+ 107 8
+ 5 108
= 1934 1935
all 1936
spec 34 5 541
spec 1937 51 1938
spec 1933 1 1939
subst 1931 1660 1887 1899 1940
= 1876 25
refl 1862
law 1943
subst 1942 171 1595 1646 1944
subst 1877 1929 1887 1941 1945
subst 1877 1887 7 1928 1946
subst 1877 7 1632 1886 1947
mp 1863 1875 1948
mp 1824 1861 1949
mp 89 541 1950
intro 1951
gen 1952
mp 165 541 1953
intro 1954
dne 1955
intro 1956
gen 1957
mp 168 1859 1958
intro 1959
= 382 154
imp 1961 89
all 1962
imp 1963 89
spec 1962 1 541
+ 229 5
= 1966 171
= 1 130
refl 25
law 1969
subst 1968 25 5 541 1970
subst 953 5 25 1971 1087
= 1966 1
+ 51 42
s 25
s 130
= 1 1976
= 1976 1
+ 42 51
+ 5 107
+ 1980 51
= 1981 1
+ 1 1889
= 1929 1660
spec 34 1 541
spec 33 51 1985
spec 1984 17 1986
+ 1 1909
+ 5 1669
= 1989 8
= 108 932
spec 15 17 541
spec 1991 51 1992
refl 1988
law 1994
subst 1990 1909 1889 1993 1995
+ 1980 1
= 1997 1935
spec 23 1 541
spec 22 17 1999
spec 1998 51 2000
subst 1982 1988 1983 1996 2001
subst 1982 1983 1974 1987 2002
s 42
= 1 1981
+ 42 0
s 2006
+ 1980 0
s 2008
= 2009 171
add0 42
law 2011
refl 2007
law 2013
subst 2010 2006 42 2012 2014
addS 42 0
law 2016
subst 1982 2007 2004 2015 2017
refl 1979
law 2019
subst 2005 1979 2004 2018 2020
= 1976 171
spec 1991 1 1992
refl 1975
law 2024
subst 2022 25 42 2023 2025
subst 1978 2004 1979 2021 2026
subst 1978 1979 1974 2003 2027
subst 1977 1975 1974 2028 2025
+ 1652 5
= 2030 1
+ 51 130
= 2032 1595
refl 1901
law 2034
subst 2033 25 42 2023 2035
= 1653 1600
spec 1662 17 1663
spec 2037 1 2038
subst 2031 1901 1974 2036 2039
= 1966 13
= 229 1
= 1 1669
= 1669 1
= 1675 171
refl 1912
law 2046
subst 2045 1711 17 1713 2047
addS 17 0
law 2049
subst 2044 1912 154 2048 2050
refl 1909
law 2052
subst 2043 1909 154 2051 2053
subst 2042 1909 1889 1993 2054
refl 155
law 2056
subst 2041 154 1889 2055 2057
subst 1973 1900 1974 2040 2058
subst 1973 1974 1975 2029 2059
subst 1967 25 5 1972 2060
mp 156 1965 2061
intro 2062
mp 1964 541 2063
intro 2064
gen 2065
mp 102 541 2066
intro 2067
dne 2068
intro 2069
gen 2070
gen 2071
mp 162 1960 2072
intro 2073
* 208 107
+ 2075 1
= 2076 141
imp 2077 89
all 2078
imp 2079 89
* 383 122
+ 2081 1
= 2082 2075
imp 2083 89
all 2084
imp 2085 89
* 5 107
* 122 1
+ 2087 2088
+ 2075 2089
= 2090 141
spec 2084 2089 541
* 17 122
+ 2093 64
+ 2081 2094
* 1 107
= 2095 2096
+ 208 5
+ 383 17
= 1 2099
refl 2098
law 2101
subst 2100 2098 122 541 2102
subst 898 122 2098 2103 900
* 2099 5
+ 2093 2105
+ 2081 2106
* 2099 1
= 2107 2108
= 1 1601
refl 108
law 2111
subst 2110 108 17 541 2112
subst 1580 17 108 2113 1586
= 2107 1
* 1 208
* 107 208
+ 2087 2117
+ 2116 2118
+ 64 2119
* 2098 108
* 2099 1601
= 1 2122
= 2122 1
+ 5 208
* 2125 932
+ 17 383
+ 5 122
* 2127 2128
= 2129 1
+ 64 2087
+ 2116 2117
+ 2131 2132
* 5 17
+ 2134 2093
* 5 383
* 122 383
+ 2136 2137
+ 2135 2138
= 2139 1
+ 2087 2132
+ 64 2141
+ 2093 2138
+ 2134 2143
+ 2134 1
= 2144 2145
+ 2136 1
+ 2093 2147
+ 2093 1
+ 2136 2149
= 2148 2150
+ 2117 8
+ 2117 1
+ 5 2153
= 2152 2154
all 2155
spec 34 2087 541
spec 2156 2116 2157
spec 2151 2117 2158
refl 2142
law 2160
subst 2146 2141 2119 2159 2161
+ 2135 1
+ 2134 2149
= 2163 2164
* 17 107
+ 2166 5
+ 2167 1
+ 2166 8
= 2168 2169
all 2170
spec 23 64 541
spec 2171 2087 2172
spec 2165 2132 2173
subst 2140 2142 2120 2162 2174
* 5 932
* 208 932
+ 2176 2177
* 17 2128
* 383 2128
+ 2179 2180
= 2181 1
+ 2131 2177
+ 2135 2180
= 2184 2163
= 2180 1
* 208 1
+ 2187 2075
* 383 5
+ 2189 2081
= 2190 1
+ 2116 2075
+ 2136 2081
= 2193 2147
* 383 1
* 1 383
= 2195 2196
spec 66 208 541
spec 2197 107 2198
refl 2192
law 2200
subst 2194 2075 2117 2199 2201
+ 1 2081
= 2190 2203
spec 2197 1 2198
refl 2188
law 2206
subst 2204 2187 2116 2205 2207
subst 2191 2192 2132 2202 2208
* 383 8
+ 2189 2195
= 2210 2211
* 388 8
* 388 5
* 388 1
+ 2214 2215
= 2213 2216
all 2217
spec 74 208 541
spec 2218 1 2219
spec 2212 107 2220
subst 2186 2188 2132 2209 2221
refl 2183
law 2223
subst 2185 2177 2132 2222 2224
+ 1 2180
= 2181 2226
= 2179 1
+ 59 2087
+ 69 2093
+ 1 2093
= 2230 2231
* 1 17
= 70 2233
spec 66 5 541
spec 2234 1 2235
refl 2229
law 2237
subst 2232 59 64 2236 2238
* 107 8
* 107 1
+ 143 2241
= 2240 2242
all 2243
spec 74 5 541
spec 2244 1 2245
spec 72 107 2246
subst 2228 2229 2131 2239 2247
refl 2178
law 2249
subst 2227 2176 2131 2248 2250
subst 2182 2183 2133 2225 2251
* 2127 1
+ 70 2195
= 2253 2254
* 130 1
+ 2241 59
= 2256 2257
all 2258
spec 80 5 541
spec 2259 208 2260
spec 2255 932 2261
subst 2130 2178 2133 2252 2262
subst 2130 2133 2120 2175 2263
* 2125 108
* 2127 1601
= 2266 2253
refl 2265
law 2268
subst 2267 108 932 1606 2269
* 1 1601
= 2122 2271
+ 383 1
+ 1 383
= 2273 2274
spec 15 208 541
spec 2275 5 2276
refl 2121
law 2278
subst 2272 2098 2125 2277 2279
subst 2124 2265 2126 2270 2280
subst 2124 2126 2120 2264 2281
subst 2123 2121 2120 2282 2279
+ 2116 2087
+ 64 2284
+ 2117 2285
+ 2136 2093
+ 2134 2287
+ 2137 2288
= 2289 1
+ 2117 2284
+ 64 2291
+ 2137 2287
+ 2134 2293
= 2294 2145
= 2293 1
+ 2117 2087
+ 2116 2297
+ 2137 2093
+ 2136 2299
= 2300 2147
+ 2137 1
+ 1 2137
= 2302 2303
spec 15 2117 541
spec 2304 2087 2305
refl 2298
law 2307
subst 2301 2297 2118 2306 2308
+ 2137 2147
+ 2136 2302
= 2310 2311
* 208 388
+ 2313 8
+ 2313 1
+ 5 2315
= 2314 2316
all 2317
spec 34 2117 541
spec 2318 2116 2319
spec 2312 2087 2320
subst 2296 2298 2119 2309 2321
refl 2292
law 2323
subst 2295 2291 2119 2322 2324
+ 2137 2145
+ 2134 2302
= 2326 2327
spec 2318 64 2319
spec 2328 2284 2329
subst 2290 2292 2120 2325 2330
* 2098 1
+ 2087 2332
+ 2117 2333
+ 2137 2106
= 2335 2302
= 2106 1
+ 64 2116
+ 2087 2338
+ 2134 2136
+ 2093 2340
= 2341 1
+ 2087 2116
+ 64 2343
+ 2093 2136
+ 2134 2345
= 2346 2145
= 2149 2231
spec 15 2087 541
spec 2348 2116 2349
refl 2344
law 2351
subst 2347 2343 2284 2350 2352
+ 2093 2145
= 2354 2164
spec 2156 64 2157
spec 2355 2116 2356
subst 2342 2344 2285 2353 2357
= 2106 2149
= 2105 1
* 2125 1
* 2127 5
= 2362 1
+ 59 2187
+ 69 2189
= 2365 1
+ 64 2187
+ 2134 2189
= 2368 2145
refl 2367
law 2370
subst 2369 2187 2116 2205 2371
+ 1 2189
= 2365 2373
refl 2364
law 2375
subst 2374 59 64 2236 2376
subst 2366 2367 2338 2372 2377
spec 2255 1 2261
subst 2363 2364 2338 2378 2379
= 2105 64
refl 2332
law 2382
subst 2381 2098 2125 2277 2383
subst 2360 2361 2338 2380 2384
refl 2333
law 2386
subst 2359 2332 2338 2385 2387
subst 2337 2339 2285 2358 2388
refl 2334
law 2390
subst 2336 2333 2285 2389 2391
+ 1 2106
= 2107 2393
+ 2075 2333
refl 2395
law 2396
subst 2394 2075 2117 2199 2397
subst 2115 2334 2286 2392 2398
subst 2115 2286 2120 2331 2399
subst 2115 2120 2121 2283 2400
subst 2109 108 17 2114 2401
subst 2097 2098 122 2104 2402
mp 2091 2092 2403
intro 2404
mp 2086 541 2405
intro 2406
gen 2407
mp 111 541 2408
intro 2409
dne 2410
mp 2080 541 2411
intro 2412
gen 2413
mp 126 541 2414
intro 2415
dne 2416
intro 2417
intro 2418
gen 2419
gen 2420
gen 2421
gen 2422
mp 153 2074 2423
intro 2424
+ 208 107
+ 2426 1
= 2427 128
imp 2428 89
all 2429
imp 2430 89
+ 383 122
+ 2432 1
= 2433 2426
imp 2434 89
all 2435
imp 2436 89
+ 2426 8
= 2438 128
spec 2435 8 541
+ 2432 18
= 2441 932
+ 2099 1
= 2441 2443
= 2441 1
+ 107 208
+ 5 2446
+ 1 2447
+ 2098 108
+ 2099 1601
= 1 2450
= 2450 1
+ 2125 932
+ 2127 2128
= 2454 1
+ 1 2446
+ 5 2456
spec 1937 1 1938
spec 32 2446 2458
+ 208 932
+ 5 2460
+ 383 2128
+ 17 2462
= 2463 25
= 2462 1
+ 1 2426
+ 5 2432
= 2467 8
spec 2275 107 2276
refl 2466
law 2470
subst 2468 2426 2446 2469 2471
+ 383 8
+ 5 2273
= 2473 2474
+ 388 8
+ 388 1
+ 5 2477
= 2476 2478
all 2479
spec 34 208 541
spec 2480 1 2481
spec 2475 107 2482
subst 2465 2466 2456 2472 2483
refl 2461
law 2485
subst 2464 2460 2456 2484 2486
+ 2127 1
+ 17 2273
= 2488 2489
+ 130 1
= 2491 1934
all 2492
spec 23 5 541
spec 2493 208 2494
spec 2490 932 2495
subst 2455 2461 2457 2487 2496
subst 2455 2457 2448 2459 2497
+ 2125 108
+ 2127 1601
= 2500 2488
refl 2499
law 2502
subst 2501 108 932 1606 2503
+ 1 1601
= 2450 2505
refl 2449
law 2507
subst 2506 2098 2125 2277 2508
subst 2452 2499 2453 2504 2509
subst 2452 2453 2448 2498 2510
subst 2451 2449 2448 2511 2508
+ 2446 13
+ 122 383
+ 5 17
+ 2514 2515
= 2516 1
+ 1 2125
+ 107 2518
+ 5 2127
+ 122 2520
= 2521 1
+ 107 2125
+ 1 2523
+ 122 2127
+ 5 2525
= 2526 8
+ 122 25
+ 17 123
= 2528 2529
spec 1617 5 1618
spec 2530 208 2531
refl 2524
law 2533
subst 2527 2523 2447 2532 2534
+ 122 8
+ 5 123
= 2536 2537
spec 1617 1 1618
spec 2538 2125 2539
subst 2522 2524 2448 2535 2540
+ 208 13
+ 107 2542
+ 383 2515
+ 122 2544
= 2545 123
= 2544 1
+ 1 2098
+ 5 2099
= 2549 8
refl 2548
law 2551
subst 2550 2098 2125 2277 2552
spec 2475 5 2482
subst 2547 2548 2518 2553 2554
refl 2543
law 2556
subst 2546 2542 2518 2555 2557
+ 2514 1
+ 122 2273
= 2559 2560
+ 2098 1
= 2562 1613
all 2563
spec 23 107 541
spec 2564 208 2565
spec 2561 13 2566
subst 2517 2543 2519 2558 2567
subst 2517 2519 2448 2541 2568
+ 2446 8
+ 2514 18
= 2571 2559
refl 2570
law 2573
subst 2572 8 13 1896 2574
+ 1 18
= 2441 2576
refl 2438
law 2578
subst 2577 2426 2446 2469 2579
subst 2445 2570 2513 2575 2580
subst 2445 2513 2448 2569 2581
subst 2445 2448 2449 2512 2582
subst 2444 108 17 2114 2583
subst 2442 2098 122 2104 2584
mp 2439 2440 2585
intro 2586
mp 2437 541 2587
intro 2588
gen 2589
mp 111 541 2590
intro 2591
dne 2592
mp 2431 541 2593
intro 2594
gen 2595
mp 126 541 2596
intro 2597
dne 2598
intro 2599
intro 2600
gen 2601
gen 2602
gen 2603
gen 2604
mp 140 2425 2605
intro 2606
= 123 17
imp 2608 89
all 2609
imp 2610 89
= 1614 107
imp 2612 89
all 2613
imp 2614 89
= 2536 17
spec 2613 8 541
+ 208 18
= 2618 1
= 2618 13
= 1 122
+ 208 17
= 1 2622
refl 1601
law 2624
subst 2623 1601 107 541 2625
refl 107
law 2627
subst 2621 107 1601 2626 2628
+ 1 2128
+ 1601 1
+ 2622 5
= 1 2632
= 2632 1
+ 2128 1
+ 17 208
+ 2636 5
= 2637 1
+ 5 931
spec 32 122 2458
+ 17 2098
= 2641 25
= 1614 936
spec 15 122 541
spec 2643 1 2644
refl 2537
law 2646
subst 2642 123 931 2645 2647
+ 2636 1
+ 17 1614
= 2649 2650
spec 2493 122 2494
spec 2651 1 2652
subst 2638 2537 2639 2648 2653
subst 2638 2639 2630 2640 2654
= 2632 13
spec 2643 5 2644
refl 2631
law 2658
subst 2656 1601 2128 2657 2659
subst 2634 2635 2630 2655 2660
subst 2633 2631 2630 2661 2659
+ 122 13
+ 208 2515
= 2664 1
+ 5 2622
= 2666 8
refl 2505
law 2668
subst 2667 1601 2128 2657 2669
all 2475
spec 34 122 541
spec 2671 1 2672
spec 1616 5 2673
subst 2665 2505 2630 2670 2674
= 2618 1614
refl 2536
law 2677
subst 2676 8 13 1896 2678
subst 2619 2663 2630 2675 2679
subst 2619 2630 2631 2662 2680
subst 2620 1601 107 2629 2681
subst 2619 108 17 2114 2682
mp 2616 2617 2683
intro 2684
mp 2615 541 2685
intro 2686
gen 2687
mp 111 541 2688
intro 2689
dne 2690
mp 2611 541 2691
intro 2692
gen 2693
mp 111 541 2694
intro 2695
dne 2696
intro 2697
intro 2698
gen 2699
gen 2700
gen 2701
mp 121 2607 2702
intro 2703
= 1632 1
spec 101 0 541
= 1711 1
subst 2707 5 1 541 1882
mp 2705 2706 2708
intro 2709
intro 2710
gen 2711
gen 2712
mp 106 2704 2713
intro 2714
spec 95 1 541
spec 3 1 541
mp 3 2716 2717
intro 2718
gen 2719
mp 98 2715 2720
intro 2721
= 1630 1
spec 90 0 541
mp 2723 2724 1636
intro 2725
gen 2726
mp 93 2722 2727
intro 2728
* 69 171
* 5 171
* 17 2731
= 2730 2732
imp 84 2733
all 2734
* 59 0
* 1 0
* 5 2737
= 2736 2738
ind 84
* 69 0
= 2741 1
= 0 1
* 5 0
* 17 0
= 2745 70
= 1 2744
mul0 1
law 2748
refl 2737
law 2750
subst 2747 2737 0 2749 2751
refl 2744
law 2753
subst 2746 0 2737 2752 2754
= 1 2745
mul0 5
law 2757
subst 2756 2744 0 2758 2754
subst 2743 2744 2738 2755 2759
mul0 59
law 2761
subst 2742 0 2738 2760 2762
mp 2739 2740 2763
* 107 17
* 2765 6
= 2766 1
+ 82 69
* 2765 5
+ 2769 2765
= 2770 1
+ 83 69
* 107 69
+ 2773 2765
= 2774 1
+ 59 5
* 17 2776
+ 69 17
* 107 2778
= 2779 2241
* 17 6
= 1 2781
mulS 5 1
law 2783
refl 2731
law 2785
subst 2782 2731 2776 2784 2786
refl 2777
law 2788
subst 2780 2776 2731 2787 2789
= 1 2779
+ 69 1
* 107 2792
+ 2773 2241
= 2793 2794
* 122 8
* 122 5
+ 2797 2088
= 2796 2798
all 2799
spec 74 17 541
spec 2800 59 2801
spec 2795 5 2802
subst 2791 2777 2772 2803 2789
subst 2775 2777 2732 2790 2804
+ 1 2765
= 2770 2806
refl 2768
law 2808
subst 2807 82 83 541 2809
subst 2771 2772 2732 2805 2810
mulS 69 1
law 2812
subst 2767 2768 2732 2811 2813
intro 2814
gen 2815
mp 2735 2764 2816
gen 2817
gen 2818
mp 87 2729 2819
intro 2820
+ 107 17
* 2822 5
= 2823 1
* 1 18
* 5 2822
= 2826 1
+ 2233 64
+ 2087 2134
= 2829 1
+ 70 64
+ 143 2134
+ 143 1
= 2832 2833
spec 66 1 541
spec 65 5 2835
refl 2831
law 2837
subst 2834 64 59 2836 2838
+ 1 2134
= 2829 2840
spec 65 17 2835
refl 2828
law 2843
subst 2841 2233 70 2842 2844
subst 2830 2831 77 2839 2845
* 5 108
+ 2087 59
= 2847 2848
spec 74 1 541
spec 73 17 2850
spec 2849 5 2851
subst 2827 2828 77 2846 2852
* 2822 1
* 1 2822
= 2854 2855
spec 66 18 541
spec 2856 1 2857
subst 2824 2825 77 2853 2858
gen 2859
gen 2860
gen 2861
mp 81 2821 2862
intro 2863
* 17 1862
* 17 171
+ 69 2866
= 2865 2867
imp 72 2868
all 2869
* 5 1630
+ 59 2744
= 2871 2872
ind 72
* 17 1632
= 2875 1
= 69 1
+ 59 0
+ 69 0
= 2879 2792
refl 2878
law 2881
subst 2880 0 2744 2759 2882
= 1 2879
add0 59
law 2885
subst 2884 2878 59 2886 2882
subst 2877 2878 2872 2883 2887
= 2875 70
refl 2871
law 2890
subst 2889 1630 1 1636 2891
subst 2876 59 2872 2888 2892
mp 2873 2874 2893
* 107 1876
= 2895 1
* 17 9
s 18
* 107 2898
= 2899 1
+ 68 17
* 107 18
+ 2902 107
= 2903 1
+ 71 17
+ 2765 143
+ 2906 107
= 2907 1
+ 70 17
+ 69 2909
+ 143 107
+ 2765 2911
+ 2765 1
= 2912 2913
* 107 6
= 1 2915
mulS 17 1
law 2917
refl 2866
law 2919
subst 2916 2866 2909 2918 2920
refl 2910
law 2922
subst 2914 2909 2866 2921 2923
+ 2906 1
+ 2765 2833
= 2925 2926
* 122 107
+ 2928 5
+ 2929 1
+ 2928 8
= 2930 2931
all 2932
spec 23 69 541
spec 2933 70 2934
spec 2927 17 2935
subst 2908 2910 2867 2924 2936
= 2903 932
refl 2901
law 2939
subst 2938 68 71 541 2940
subst 2904 2905 2867 2937 2941
mulS 17 8
law 2943
subst 2900 2901 2867 2942 2944
= 2895 2241
addS 5 1
law 2947
refl 2865
law 2949
subst 2946 1862 9 2948 2950
subst 2896 2897 2867 2945 2951
intro 2952
gen 2953
mp 2870 2894 2954
gen 2955
gen 2956
mp 75 2864 2957
intro 2958
* 171 5
= 2731 2960
imp 65 2961
all 2962
= 2737 48
ind 65
= 2744 1
* 0 5
= 1 2967
spec 49 1 541
refl 48
law 2970
subst 2968 48 0 2969 2971
subst 2966 0 48 2972 2749
mp 2964 2965 2973
= 2781 1
= 2778 1
+ 64 5
* 6 17
= 1 2978
spec 62 1 541
spec 61 5 2980
refl 2960
law 2982
subst 2979 2960 2977 2981 2983
= 2778 42
refl 2776
law 2986
subst 2985 59 64 541 2987
subst 2976 2977 2960 2984 2988
subst 2975 2776 2960 2989 2784
intro 2990
gen 2991
mp 2963 2974 2992
gen 2993
mp 67 2959 2994
intro 2995
* 6 171
+ 2731 171
= 2997 2998
imp 61 2999
all 3000
* 171 0
+ 2737 0
= 3002 3003
ind 61
* 6 0
= 3006 1
+ 2744 0
= 1 3008
add0 2737
law 3010
refl 3003
law 3012
subst 3009 3003 2737 3011 3013
subst 2743 2737 3003 3014 2752
mul0 171
law 3016
subst 3007 0 3003 3015 3017
mp 3004 3005 3018
* 154 6
= 3020 1
+ 58 6
* 154 5
+ 3023 154
= 3024 1
+ 60 6
+ 69 5
+ 3027 154
= 3028 1
+ 60 5
s 3030
+ 3027 17
s 3032
= 3033 1
+ 2776 1
s 3035
+ 2778 5
s 3037
= 3038 1
+ 2776 171
+ 2778 6
= 3041 1864
refl 3040
law 3043
subst 3042 2776 2731 2787 3044
= 1 3041
addS 2776 1
law 3047
subst 3046 3040 3036 3048 3044
subst 3039 3040 2998 3045 3049
= 3033 171
+ 3027 1
+ 2792 5
= 3052 3053
+ 2765 5
+ 3055 1
+ 2913 5
= 3056 3057
all 3058
spec 29 59 541
spec 3059 1 3060
spec 3054 5 3061
refl 3031
law 3063
subst 3051 3030 3035 3062 3064
subst 3034 3036 2998 3050 3065
addS 60 5
law 3067
subst 3029 3031 2998 3066 3068
= 3024 1868
refl 3022
law 3071
subst 3070 58 60 541 3072
subst 3025 3026 2998 3069 3073
mulS 6 1
law 3075
subst 3021 3022 2998 3074 3076
intro 3077
gen 3078
mp 3001 3019 3079
gen 3080
mp 63 2996 3081
intro 3082
* 51 171
= 3084 171
imp 56 3085
all 3086
* 51 0
= 3088 0
ind 56
mul0 51
law 3091
mp 3089 3090 3092
* 51 6
= 3094 1
+ 55 51
* 51 5
+ 3097 51
= 3098 1
+ 55 0
s 3100
+ 3097 0
s 3102
= 3103 1
s 55
s 3097
= 3106 171
refl 3105
law 3108
subst 3107 55 1 541 3109
= 3103 171
add0 55
law 3112
refl 3101
law 3114
subst 3111 3100 55 3113 3115
subst 3104 3105 171 3110 3116
addS 55 0
law 3118
subst 3099 3101 171 3117 3119
mulS 51 1
law 3121
subst 3095 3096 171 3120 3122
intro 3123
gen 3124
mp 3087 3093 3125
mp 57 3083 3126
intro 3127
* 5 51
= 3129 1
+ 2737 1
+ 2744 5
= 3132 1
= 3132 13
refl 3131
law 3135
subst 3134 2737 0 2749 3136
subst 3133 2 1 2717 3137
mulS 1 0
law 3139
subst 3130 3131 1 3138 3140
gen 3141
mp 54 3128 3142
intro 3143
* 0 171
= 3145 0
imp 49 3146
all 3147
* 0 0
= 3149 0
ind 49
mul0 0
law 3152
mp 3150 3151 3153
* 0 6
= 3155 1
+ 48 0
+ 2967 0
= 3158 1
add0 48
law 3160
subst 3159 48 0 541 3161
mulS 0 1
law 3163
subst 3156 3157 0 3162 3164
intro 3165
gen 3166
mp 3148 3154 3167
mp 50 3144 3168
intro 3169
= 108 25
imp 3171 546
= 123 8
= 122 5
imp 3173 3174
all 3175
spec 40 17 541
spec 3176 5 3177
spec 3172 1 3178
= 130 1
= 1980 1
spec 14 5 1625
subst 3181 13 8 3182 541
subst 3180 42 8 3183 2023
mp 36 3179 3184
intro 3185
gen 3186
gen 3187
gen 3188
mp 47 3170 3189
intro 3190
+ 17 171
= 3192 1862
imp 3193 37
imp 38 3194
all 3195
= 1632 1630
imp 3197 99
ind 38
subst 2707 1630 1 1636 541
subst 446 1632 1 3200 1885
intro 3201
mp 3198 3199 3202
= 1975 9
inj 25 8
law 3205
+ 107 6
= 3207 1
subst 3208 1862 9 2948 541
= 1 3207
addS 17 1
law 3211
refl 3192
law 3213
subst 3210 3192 1975 3212 3214
subst 1978 3192 9 3209 3215
mp 3204 3206 3216
mp 36 541 3217
intro 3218
intro 3219
gen 3220
mp 3196 3203 3221
gen 3222
gen 3223
mp 41 3191 3224
intro 3225
+ 107 18
= 3227 1
+ 2822 5
= 3229 1
+ 2515 1
+ 17 107
+ 3232 1
+ 17 108
= 3233 3234
spec 2493 17 2494
spec 3235 1 3236
= 3229 13
spec 1991 5 1992
refl 19
law 3240
subst 3238 18 2515 3239 3241
subst 3230 3231 31 3237 3242
= 1 3229
+ 2822 1
+ 107 25
= 3245 3246
= 2631 2536
all 3248
spec 23 17 541
spec 3249 5 3250
spec 3247 1 3251
subst 3244 19 20 3252 3241
subst 3228 19 31 3243 3253
gen 3254
gen 3255
gen 3256
mp 35 3226 3257
intro 3258
+ 17 13
+ 130 17
= 1 3261
spec 3249 1 3250
spec 2492 5 3263
refl 26
law 3265
subst 3262 26 3260 3264 3266
= 3227 108
refl 20
law 3269
subst 3268 8 13 1896 3270
subst 3228 3260 26 3267 3271
subst 3230 20 26 3272 3252
gen 3273
gen 3274
gen 3275
mp 30 3259 3276
intro 3277
+ 18 171
+ 17 1862
= 3279 3280
imp 21 3281
all 3282
+ 8 0
+ 5 1630
= 3284 3285
ind 21
+ 18 0
= 3288 1
= 18 25
= 1 1632
refl 1630
law 3292
subst 3291 1630 1 1636 3293
refl 8
law 3295
subst 3290 1 1630 3294 3296
add0 8
law 3298
subst 3289 8 3285 3297 3299
mp 3286 3287 3300
+ 2822 6
= 3302 1
s 19
s 3229
= 3305 1
s 20
s 3227
= 3308 1
+ 17 9
+ 107 2898
= 3311 108
= 1 1876
subst 3313 1862 9 2948 1944
refl 3310
law 3315
subst 3312 9 1862 3314 3316
= 1 3311
addS 17 8
law 3319
subst 3318 3310 3307 3320 3316
subst 3309 3310 3280 3317 3321
= 3305 171
refl 3304
law 3324
subst 3323 19 20 541 3325
subst 3306 3307 3280 3322 3326
addS 18 1
law 3328
subst 3303 3304 3280 3327 3329
intro 3330
gen 3331
mp 3283 3301 3332
gen 3333
gen 3334
mp 24 3278 3335
intro 3336
+ 171 5
= 1862 3338
imp 14 3339
all 3340
= 1630 2
ind 14
+ 0 5
= 1 3344
refl 2
law 3346
subst 3345 2 1 2717 3347
subst 2705 1 2 3348 1636
mp 3342 3343 3349
= 2898 1
s 13
+ 6 17
= 1 3353
spec 11 1 541
spec 10 5 3355
refl 3338
law 3357
subst 3354 3338 3352 3356 3358
= 2898 171
refl 9
law 3361
subst 3360 8 13 541 3362
subst 3351 3352 3338 3359 3363
subst 1877 9 3338 3364 2948
intro 3365
gen 3366
mp 3341 3350 3367
gen 3368
mp 16 3337 3369
intro 3370
+ 6 171
s 1862
= 3372 3373
imp 10 3374
all 3375
+ 171 0
= 3377 1631
ind 10
+ 6 0
= 3380 1
subst 1826 1 1630 3294 1851
add0 171
law 3383
subst 3381 171 1631 3382 3384
mp 3378 3379 3385
+ 154 6
= 3387 1
s 7
s 1878
= 3390 1
s 9
s 2898
= 3393 171
refl 3392
law 3395
subst 3394 9 1862 3314 3396
= 3390 171
refl 3389
law 3399
subst 3398 7 9 541 3400
subst 3391 3392 3373 3397 3401
addS 6 1
law 3403
subst 3388 3389 3373 3402 3404
intro 3405
gen 3406
mp 3376 3386 3407
gen 3408
mp 12 3371 3409
intro 3410
+ 0 171
= 3412 171
imp 3 3413
all 3414
+ 0 0
= 3416 0
ind 3
add0 0
law 3419
mp 3417 3418 3420
+ 0 6
= 3422 1
s 2
s 3344
= 3425 171
refl 3424
law 3427
subst 3426 2 1 541 3428
addS 0 1
law 3430
subst 3423 3424 171 3429 3431
intro 3432
gen 3433
mp 3415 3421 3434
mp 4 3411 3435"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → (n11 = n12)) → (((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → False) → (n11 = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((n7 = (n10 + n10)) → False)) → False) → False) → (n8 = n9)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → (n11 = n12)) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → False) → (n11 = n13))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n10 : Nat, (n7 = (n10 + n10))) → False) → (n8 = n9)))))))))))))))) :=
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
