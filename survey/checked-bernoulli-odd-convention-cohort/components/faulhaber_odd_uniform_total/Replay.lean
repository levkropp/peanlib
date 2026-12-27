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
v n17
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n4
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n5
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
s 71
= 12 72
imp 73 6
all 74
imp 75 6
* 11 0
s 77
= 32 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 30
= 33 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 33 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 76 111
all 112
all 113
s 40
+ 115 2
v n8
s 117
s 118
* 119 30
s 120
= 116 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 40
= 10 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 114 135
imp 136 6
imp 137 6
imp 70 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
+ 53 2
= 147 57
imp 148 6
all 149
imp 150 6
+ 62 51
= 10 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 151 157
imp 158 6
s 33
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 33
= 10 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
v n9
= 32 177
imp 178 6
all 179
imp 180 6
= 12 35
imp 182 6
all 183
imp 184 6
+ 41 10
= 40 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 185 191
imp 192 6
v n16
* 115 194
s 195
= 12 196
imp 197 6
all 198
imp 199 6
* 2 196
+ 201 10
= 4 202
imp 203 6
all 204
imp 205 6
imp 206 6
imp 200 207
imp 208 6
v n21
= 12 210
imp 211 6
all 212
imp 213 6
imp 214 111
all 215
all 216
s 13
+ 218 2
v n19
s 220
* 221 30
s 222
= 219 223
imp 224 6
all 225
imp 226 6
* 2 223
+ 228 13
= 10 229
imp 230 6
all 231
imp 232 6
imp 233 6
imp 227 234
imp 235 6
imp 236 6
imp 217 237
imp 238 6
imp 239 6
imp 70 240
imp 241 6
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
v n13
s 249
= 12 250
imp 251 6
all 252
imp 253 6
imp 254 111
all 255
all 256
v n11
s 258
s 259
* 260 30
s 261
= 116 262
imp 263 6
all 264
imp 265 6
* 2 262
+ 267 40
= 10 268
imp 269 6
all 270
imp 271 6
imp 272 6
imp 266 273
imp 274 6
imp 275 6
imp 257 276
imp 277 6
imp 278 6
imp 70 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
= 10 51
= 30 51
imp 288 289
= 147 0
imp 291 6
all 292
imp 293 6
= 32 33
imp 295 6
all 296
imp 297 6
* 0 10
+ 299 2
= 300 33
imp 301 6
imp 298 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 294 307
imp 308 6
imp 290 309
imp 310 6
s 4
s 312
+ 313 2
= 314 177
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 177 2
= 321 312
imp 322 6
all 323
imp 324 6
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 12 332
imp 333 6
all 334
imp 335 6
imp 336 111
all 337
all 338
v n23
s 340
s 341
* 342 30
s 343
= 116 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 40
= 10 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
imp 357 6
imp 339 358
imp 359 6
imp 360 6
imp 70 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 12 4
imp 370 6
all 371
imp 372 6
imp 373 111
all 374
all 375
v n15
s 377
* 378 30
s 379
= 161 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 33
= 10 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 70 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
= 12 117
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 218 30
s 413
= 3 414
imp 415 6
all 416
imp 417 6
* 2 414
+ 419 0
= 10 420
imp 421 6
all 422
imp 423 6
imp 424 6
imp 418 425
imp 426 6
imp 427 6
imp 412 428
imp 429 6
imp 430 6
imp 70 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
* 50 33
= 440 10
imp 441 6
imp 439 442
imp 443 6
imp 444 6
imp 405 445
imp 446 6
imp 447 6
imp 369 448
imp 449 6
imp 450 6
imp 330 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 325 465
imp 466 6
imp 320 467
imp 468 6
= 33 50
imp 470 6
imp 469 471
imp 472 6
imp 473 6
imp 311 474
imp 475 6
imp 476 6
imp 287 477
imp 478 6
imp 479 6
imp 248 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 2 30
= 10 495
imp 496 6
imp 494 497
imp 498 6
imp 499 6
imp 209 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
+ 10 30
s 509
+ 510 2
s 1
* 512 33
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 40 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 193 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 181 539
all 540
imp 541 6
imp 176 542
imp 543 6
imp 544 6
imp 159 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 163
imp 554 6
all 555
imp 556 6
+ 168 0
= 10 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 557 563
imp 564 6
v n14
* 115 566
s 567
= 12 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 10
= 377 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
imp 581 500
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 528
imp 590 6
imp 591 6
imp 193 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 181 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 159 606
imp 607 6
imp 608 6
all 609
imp 610 6
imp 611 6
all 612
imp 613 6
+ 33 30
+ 10 2
+ 0 616
= 615 617
imp 618 6
imp 614 619
imp 620 6
imp 621 6
imp 553 622
imp 623 6
imp 624 6
imp 146 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
imp 633 6
all 634
imp 635 6
imp 636 6
imp 52 637
imp 638 6
imp 49 639
imp 29 640
imp 9 641
all 642
all 643
all 644
= 12 194
imp 646 6
all 647
imp 648 6
* 11 177
s 650
= 32 651
imp 652 6
all 653
imp 654 6
* 2 651
+ 656 30
= 71 657
imp 658 6
all 659
imp 660 6
imp 661 6
imp 655 662
imp 663 6
= 12 331
imp 665 6
all 666
imp 667 6
imp 668 111
all 669
all 670
s 20
+ 672 2
* 341 30
s 674
= 673 675
imp 676 6
all 677
imp 678 6
* 2 675
+ 680 20
= 10 681
imp 682 6
all 683
imp 684 6
imp 685 6
imp 679 686
imp 687 6
imp 688 6
imp 671 689
imp 690 6
imp 691 6
imp 70 692
imp 693 6
imp 694 6
all 695
imp 696 6
imp 697 6
all 698
imp 699 6
= 12 259
imp 701 6
all 702
imp 703 6
imp 704 111
all 705
all 706
s 177
s 708
* 709 30
s 710
= 219 711
imp 712 6
all 713
imp 714 6
* 2 711
+ 716 13
= 10 717
imp 718 6
all 719
imp 720 6
imp 721 6
imp 715 722
imp 723 6
imp 724 6
imp 707 725
imp 726 6
imp 727 6
imp 70 728
imp 729 6
imp 730 6
all 731
imp 732 6
imp 733 6
all 734
imp 735 6
= 0 51
imp 737 288
= 147 33
imp 739 6
all 740
imp 741 6
= 32 40
imp 743 6
all 744
imp 745 6
* 33 0
+ 747 2
= 748 40
imp 749 6
imp 746 750
imp 751 6
imp 752 6
all 753
imp 754 6
imp 742 755
imp 756 6
imp 738 757
imp 758 6
= 673 20
imp 760 6
all 761
imp 762 6
imp 763 289
+ 20 2
= 765 20
imp 766 6
all 767
imp 768 6
+ 71 0
= 770 71
= 12 377
imp 772 6
all 773
imp 774 6
imp 775 111
all 776
all 777
* 250 30
s 779
= 116 780
imp 781 6
all 782
imp 783 6
* 2 780
+ 785 40
= 10 786
imp 787 6
all 788
imp 789 6
imp 790 6
imp 784 791
imp 792 6
imp 793 6
imp 778 794
imp 795 6
imp 796 6
imp 70 797
imp 798 6
imp 799 6
all 800
imp 801 6
imp 802 6
all 803
imp 804 6
= 161 780
imp 806 6
all 807
imp 808 6
+ 785 33
= 10 810
imp 811 6
all 812
imp 813 6
imp 814 6
imp 809 815
imp 816 6
imp 817 6
imp 778 818
imp 819 6
imp 820 6
imp 70 821
imp 822 6
imp 823 6
all 824
imp 825 6
imp 826 6
all 827
imp 828 6
* 50 40
= 830 10
imp 831 6
imp 439 832
imp 833 6
imp 834 6
imp 829 835
imp 836 6
imp 837 6
imp 805 838
imp 839 6
imp 840 6
imp 771 841
imp 842 6
imp 843 6
all 844
imp 845 6
imp 846 6
all 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 852 6
all 853
imp 854 6
imp 769 855
imp 856 6
imp 764 857
imp 858 6
* 672 71
s 860
= 32 861
imp 862 6
all 863
imp 864 6
* 2 861
+ 866 30
= 258 867
imp 868 6
all 869
imp 870 6
imp 871 6
imp 865 872
imp 873 6
* 10 30
* 875 2
= 40 876
imp 877 6
imp 874 878
imp 879 6
imp 880 6
imp 859 881
imp 882 6
imp 883 6
imp 759 884
imp 885 6
imp 886 6
imp 736 887
imp 888 6
imp 889 6
imp 700 890
imp 891 6
imp 892 6
all 893
imp 894 6
imp 895 6
all 896
imp 897 6
imp 898 6
all 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 904 6
all 905
imp 906 6
imp 664 907
imp 649 908
all 909
all 910
* 11 20
s 912
= 32 913
imp 914 6
all 915
imp 916 6
* 2 913
+ 918 30
= 117 919
imp 920 6
all 921
imp 922 6
imp 923 6
imp 917 924
imp 925 6
* 672 117
s 927
= 32 928
imp 929 6
all 930
imp 931 6
* 2 928
+ 933 30
= 177 934
imp 935 6
all 936
imp 937 6
imp 938 6
imp 932 939
imp 940 6
imp 941 878
imp 942 6
imp 943 6
imp 859 944
imp 945 6
imp 946 6
imp 759 947
imp 948 6
imp 949 6
imp 736 950
imp 951 6
imp 952 6
imp 700 953
imp 954 6
imp 955 6
all 956
imp 957 6
imp 958 6
all 959
imp 960 6
imp 961 6
all 962
imp 963 6
imp 964 6
all 965
imp 966 6
imp 967 6
all 968
imp 969 6
imp 926 970
imp 649 971
all 972
all 973
v n18
= 12 975
imp 976 6
all 977
imp 978 6
imp 979 111
all 980
all 981
+ 378 2
s 194
* 984 30
s 985
= 983 986
imp 987 6
all 988
imp 989 6
* 2 986
+ 991 377
= 10 992
imp 993 6
all 994
imp 995 6
imp 996 6
imp 990 997
imp 998 6
imp 999 6
imp 982 1000
imp 1001 6
imp 1002 6
imp 70 1003
imp 1004 6
imp 1005 6
all 1006
imp 1007 6
imp 1008 6
all 1009
imp 1010 6
+ 0 2
= 1012 4
imp 1013 6
all 1014
imp 1015 6
* 115 30
s 1017
= 161 1018
imp 1019 6
all 1020
imp 1021 6
* 2 1018
+ 1023 33
= 10 1024
imp 1025 6
all 1026
imp 1027 6
imp 1028 6
imp 1022 1029
imp 1030 6
= 32 13
imp 1032 6
all 1033
imp 1034 6
* 115 4
s 1036
= 12 1037
imp 1038 6
all 1039
imp 1040 6
* 2 1037
+ 1042 10
= 975 1043
imp 1044 6
all 1045
imp 1046 6
imp 1047 6
imp 1041 1048
imp 1049 6
+ 72 2
= 1051 40
imp 1052 6
all 1053
imp 1054 6
imp 1055 319
+ 40 2
= 1057 71
imp 1058 6
all 1059
imp 1060 6
+ 117 0
= 1062 249
= 116 986
imp 1064 6
all 1065
imp 1066 6
+ 991 40
= 10 1068
imp 1069 6
all 1070
imp 1071 6
imp 1072 6
imp 1067 1073
imp 1074 6
imp 1075 6
imp 982 1076
imp 1077 6
imp 1078 6
imp 70 1079
imp 1080 6
imp 1081 6
all 1082
imp 1083 6
imp 1084 6
all 1085
imp 1086 6
= 12 249
imp 1088 6
all 1089
imp 1090 6
imp 1091 111
all 1092
all 1093
* 259 30
s 1095
= 161 1096
imp 1097 6
all 1098
imp 1099 6
* 2 1096
+ 1101 33
= 10 1102
imp 1103 6
all 1104
imp 1105 6
imp 1106 6
imp 1100 1107
imp 1108 6
imp 1109 6
imp 1094 1110
imp 1111 6
imp 1112 6
imp 70 1113
imp 1114 6
imp 1115 6
all 1116
imp 1117 6
imp 1118 6
all 1119
imp 1120 6
imp 1121 445
imp 1122 6
imp 1123 6
imp 1087 1124
imp 1125 6
imp 1126 6
imp 1063 1127
imp 1128 6
imp 1129 6
all 1130
imp 1131 6
imp 1132 6
all 1133
imp 1134 6
imp 1135 6
all 1136
imp 1137 6
imp 1138 6
all 1139
imp 1140 6
imp 1061 1141
imp 1142 6
imp 1056 1143
imp 1144 6
= 10 50
imp 1146 6
imp 1145 1147
imp 1148 6
imp 1149 6
imp 1050 1150
imp 1151 6
imp 1152 6
all 1153
imp 1154 6
imp 1155 6
all 1156
imp 1157 6
imp 1158 528
imp 1159 6
imp 1160 6
imp 193 1161
imp 1162 6
imp 1163 6
all 1164
imp 1165 6
imp 1166 6
all 1167
imp 1168 6
imp 1035 1169
all 1170
imp 1171 6
imp 1031 1172
imp 1173 6
imp 1174 6
imp 159 1175
imp 1176 6
imp 1177 6
all 1178
imp 1179 6
imp 1180 6
all 1181
imp 1182 6
= 3 1018
imp 1184 6
all 1185
imp 1186 6
+ 1023 0
= 10 1188
imp 1189 6
all 1190
imp 1191 6
imp 1192 6
imp 1187 1193
imp 1194 6
* 115 377
s 1196
= 12 1197
imp 1198 6
all 1199
imp 1200 6
* 2 1197
+ 1202 10
= 194 1203
imp 1204 6
all 1205
imp 1206 6
imp 1207 6
imp 1201 1208
imp 1209 6
imp 1210 1150
imp 1211 6
imp 1212 6
all 1213
imp 1214 6
imp 1215 6
all 1216
imp 1217 6
imp 1218 528
imp 1219 6
imp 1220 6
imp 193 1221
imp 1222 6
imp 1223 6
all 1224
imp 1225 6
imp 1226 6
all 1227
imp 1228 6
imp 1035 1229
all 1230
imp 1231 6
imp 1195 1232
imp 1233 6
imp 1234 6
imp 159 1235
imp 1236 6
imp 1237 6
all 1238
imp 1239 6
imp 1240 6
all 1241
imp 1242 6
* 10 377
+ 2 1244
= 30 1245
imp 1243 1246
imp 1183 1247
imp 1016 1248
all 1249
all 1250
all 1251
imp 1252 6
imp 1011 1253
imp 1254 6
imp 1255 6
imp 974 1256
imp 1257 6
imp 1258 6
imp 911 1259
imp 1260 6
imp 1261 6
imp 645 1262
imp 1263 6
imp 1264 6
all 1265
imp 1266 6
imp 1267 6
all 1268
imp 1269 6
imp 1270 6
all 1271
imp 1272 6
imp 1273 6
all 1274
imp 1275 6
= 12 326
imp 1277 6
all 1278
imp 1279 6
* 160 20
s 1281
= 12 1282
imp 1283 6
all 1284
imp 1285 6
* 2 1282
+ 1287 10
= 117 1288
imp 1289 6
all 1290
imp 1291 6
imp 1292 6
imp 1286 1293
imp 1294 6
* 160 40
s 1296
= 32 1297
imp 1298 6
all 1299
imp 1300 6
* 2 1297
+ 1302 30
= 13 1303
imp 1304 6
all 1305
imp 1306 6
imp 1307 6
imp 1301 1308
imp 1309 6
+ 2 2
= 33 1311
imp 1312 6
all 1313
imp 1314 6
= 10 30
imp 1315 1316
imp 1315 6
= 10 2
imp 1318 1319
imp 1320 6
imp 1317 1321
imp 1322 6
imp 1323 6
imp 1310 1324
imp 1325 6
imp 1326 6
imp 1295 1327
imp 1328 6
imp 1329 6
all 1330
imp 1331 6
imp 1332 6
all 1333
imp 1334 6
imp 664 1335
imp 1280 1336
all 1337
all 1338
= 12 1297
imp 1340 6
all 1341
imp 1342 6
+ 1302 10
= 13 1344
imp 1345 6
all 1346
imp 1347 6
imp 1348 6
imp 1343 1349
imp 1350 6
= 32 1282
imp 1352 6
all 1353
imp 1354 6
+ 1287 30
= 117 1356
imp 1357 6
all 1358
imp 1359 6
imp 1360 6
imp 1355 1361
imp 1362 6
imp 1363 1324
imp 1364 6
imp 1365 6
imp 1351 1366
imp 1367 6
imp 1368 6
all 1369
imp 1370 6
imp 1371 6
all 1372
imp 1373 6
imp 926 1374
imp 1280 1375
all 1376
all 1377
= 1012 249
imp 1379 6
all 1380
imp 1381 6
= 10 53
+ 2 258
= 30 1384
imp 1383 1385
imp 1383 6
= 30 2
imp 1387 1388
imp 1389 6
imp 1386 1390
imp 1391 6
imp 1243 1392
imp 1183 1393
imp 1382 1394
all 1395
all 1396
all 1397
imp 1398 6
imp 1378 1399
imp 1400 6
imp 1401 6
imp 1339 1402
imp 1403 6
imp 1404 6
imp 1276 1405
imp 1406 6
imp 1407 6
all 1408
imp 1409 6
imp 1410 6
all 1411
imp 1412 6
imp 1413 6
all 1414
imp 1415 6
imp 1416 6
all 1417
imp 1418 6
imp 1419 6
all 1420
imp 1421 6
imp 1422 6
all 1423
imp 1424 6
imp 1425 6
all 1426
imp 1427 6
imp 1428 6
all 1429
imp 1430 6
imp 1431 6
all 1432
imp 1433 6
all 1434
= 1012 40
imp 1436 6
all 1437
imp 1438 6
* 115 220
s 1440
= 12 1441
imp 1442 6
all 1443
imp 1444 6
* 2 1441
+ 1446 10
= 328 1447
imp 1448 6
all 1449
imp 1450 6
imp 1451 6
imp 1445 1452
imp 1453 6
imp 1454 1150
imp 1455 6
imp 1456 6
all 1457
imp 1458 6
imp 1459 6
all 1460
imp 1461 6
imp 1462 528
imp 1463 6
imp 1464 6
imp 193 1465
imp 1466 6
imp 1467 6
all 1468
imp 1469 6
imp 1470 6
all 1471
imp 1472 6
imp 1035 1473
all 1474
imp 1475 6
imp 1031 1476
imp 1477 6
imp 1478 6
imp 159 1479
imp 1480 6
imp 1481 6
all 1482
imp 1483 6
imp 1484 6
all 1485
imp 1486 6
imp 1195 1172
imp 1488 6
imp 1489 6
imp 159 1490
imp 1491 6
imp 1492 6
all 1493
imp 1494 6
imp 1495 6
all 1496
imp 1497 6
* 10 0
+ 2 1499
= 30 1500
imp 1498 1501
imp 1487 1502
imp 1439 1503
all 1504
all 1505
all 1506
imp 1031 1232
imp 1508 6
imp 1509 6
imp 159 1510
imp 1511 6
imp 1512 6
all 1513
imp 1514 6
imp 1515 6
all 1516
imp 1517 6
* 115 249
s 1519
= 12 1520
imp 1521 6
all 1522
imp 1523 6
* 2 1520
+ 1525 10
= 566 1526
imp 1527 6
all 1528
imp 1529 6
imp 1530 6
imp 1524 1531
imp 1532 6
imp 1533 1150
imp 1534 6
imp 1535 6
all 1536
imp 1537 6
imp 1538 6
all 1539
imp 1540 6
imp 1541 528
imp 1542 6
imp 1543 6
imp 193 1544
imp 1545 6
imp 1546 6
all 1547
imp 1548 6
imp 1549 6
all 1550
imp 1551 6
imp 1035 1552
all 1553
imp 1554 6
imp 1195 1555
imp 1556 6
imp 1557 6
imp 159 1558
imp 1559 6
imp 1560 6
all 1561
imp 1562 6
imp 1563 6
all 1564
imp 1565 6
+ 2 0
= 30 1567
imp 1383 1568
imp 1569 1390
imp 1570 6
imp 1566 1571
imp 1518 1572
imp 1439 1573
all 1574
all 1575
all 1576
= 12 33
imp 1578 6
all 1579
imp 1580 6
* 160 249
s 1582
= 12 1583
imp 1584 6
all 1585
imp 1586 6
* 2 1583
+ 1588 10
= 566 1589
imp 1590 6
all 1591
imp 1592 6
imp 1593 6
imp 1587 1594
imp 1595 6
* 160 258
s 1597
= 32 1598
imp 1599 6
all 1600
imp 1601 6
* 2 1598
+ 1603 30
= 326 1604
imp 1605 6
all 1606
imp 1607 6
imp 1608 6
imp 1602 1609
imp 1610 6
imp 1611 1324
imp 1612 6
imp 1613 6
imp 1596 1614
imp 1615 6
imp 1616 6
all 1617
imp 1618 6
imp 1619 6
all 1620
imp 1621 6
imp 926 1622
imp 1581 1623
all 1624
all 1625
* 11 40
s 1627
= 32 1628
imp 1629 6
all 1630
imp 1631 6
* 2 1628
+ 1633 30
= 13 1634
imp 1635 6
all 1636
imp 1637 6
imp 1638 6
imp 1632 1639
imp 1640 6
= 12 1598
imp 1642 6
all 1643
imp 1644 6
+ 1603 10
= 326 1646
imp 1647 6
all 1648
imp 1649 6
imp 1650 6
imp 1645 1651
imp 1652 6
= 32 1583
imp 1654 6
all 1655
imp 1656 6
+ 1588 30
= 566 1658
imp 1659 6
all 1660
imp 1661 6
imp 1662 6
imp 1657 1663
imp 1664 6
imp 1665 1324
imp 1666 6
imp 1667 6
imp 1653 1668
imp 1669 6
imp 1670 6
all 1671
imp 1672 6
imp 1673 6
all 1674
imp 1675 6
imp 1641 1676
imp 1581 1677
all 1678
all 1679
= 3 33
imp 1681 6
all 1682
imp 1683 6
= 3 13
imp 1685 6
all 1686
imp 1687 6
= 55 0
imp 1689 6
all 1690
imp 1691 6
= 0 1311
imp 1693 6
all 1694
imp 1695 6
imp 1696 6
* 1 249
s 1698
= 12 1699
imp 1700 6
all 1701
imp 1702 6
* 2 1699
+ 1704 10
= 566 1705
imp 1706 6
all 1707
imp 1708 6
imp 1709 6
imp 1703 1710
imp 1711 6
* 1 258
s 1713
= 32 1714
imp 1715 6
all 1716
imp 1717 6
* 2 1714
+ 1719 30
= 326 1720
imp 1721 6
all 1722
imp 1723 6
imp 1724 6
imp 1718 1725
imp 1726 6
imp 1727 1388
imp 1712 1728
imp 1697 1729
imp 1692 1730
imp 1688 1731
imp 1684 1732
all 1733
all 1734
all 1735
all 1736
imp 1680 1737
imp 1626 1738
imp 1577 1739
imp 1507 1740
all 1741
all 1742
all 1743
all 1744
all 1745
all 1746
all 1747
all 1748
all 1749
all 1750
= 3 249
imp 1752 6
all 1753
imp 1754 6
imp 1755 641
all 1756
all 1757
all 1758
= 673 223
imp 1760 6
all 1761
imp 1762 6
+ 228 20
= 10 1764
imp 1765 6
all 1766
imp 1767 6
imp 1768 6
imp 1763 1769
imp 1770 6
imp 1771 6
imp 217 1772
imp 1773 6
imp 1774 6
imp 70 1775
imp 1776 6
imp 1777 6
all 1778
imp 1779 6
imp 1780 6
all 1781
imp 1782 6
imp 1783 890
imp 1784 6
imp 1785 6
all 1786
imp 1787 6
imp 1788 6
all 1789
imp 1790 6
imp 1791 6
all 1792
imp 1793 6
imp 1794 6
all 1795
imp 1796 6
imp 1797 6
all 1798
imp 1799 6
imp 664 1800
imp 1280 1801
all 1802
all 1803
imp 1783 953
imp 1805 6
imp 1806 6
all 1807
imp 1808 6
imp 1809 6
all 1810
imp 1811 6
imp 1812 6
all 1813
imp 1814 6
imp 1815 6
all 1816
imp 1817 6
imp 1818 6
all 1819
imp 1820 6
imp 926 1821
imp 1280 1822
all 1823
all 1824
= 12 566
imp 1826 6
all 1827
imp 1828 6
imp 1829 111
all 1830
all 1831
+ 259 2
s 326
* 1834 30
s 1835
= 1833 1836
imp 1837 6
all 1838
imp 1839 6
* 2 1836
+ 1841 258
= 10 1842
imp 1843 6
all 1844
imp 1845 6
imp 1846 6
imp 1840 1847
imp 1848 6
imp 1849 6
imp 1832 1850
imp 1851 6
imp 1852 6
imp 70 1853
imp 1854 6
imp 1855 6
all 1856
imp 1857 6
imp 1858 6
all 1859
imp 1860 6
* 10 258
+ 2 1862
= 30 1863
imp 1243 1864
imp 1183 1865
imp 1382 1866
all 1867
all 1868
all 1869
imp 1870 6
imp 1861 1871
imp 1872 6
imp 1873 6
imp 1825 1874
imp 1875 6
imp 1876 6
imp 1804 1877
imp 1878 6
imp 1879 6
imp 1759 1880
imp 1881 6
imp 1882 6
all 1883
imp 1884 6
imp 1885 6
all 1886
imp 1887 6
imp 1888 6
all 1889
imp 1890 6
imp 1891 6
all 1892
imp 1893 6
= 1012 177
imp 1895 6
all 1896
imp 1897 6
imp 1031 1555
imp 1899 6
imp 1900 6
imp 159 1901
imp 1902 6
imp 1903 6
all 1904
imp 1905 6
imp 1906 6
all 1907
imp 1908 6
* 115 258
s 1910
= 12 1911
imp 1912 6
all 1913
imp 1914 6
* 2 1911
+ 1916 10
= 326 1917
imp 1918 6
all 1919
imp 1920 6
imp 1921 6
imp 1915 1922
imp 1923 6
imp 1924 1150
imp 1925 6
imp 1926 6
all 1927
imp 1928 6
imp 1929 6
all 1930
imp 1931 6
imp 1932 528
imp 1933 6
imp 1934 6
imp 193 1935
imp 1936 6
imp 1937 6
all 1938
imp 1939 6
imp 1940 6
all 1941
imp 1942 6
imp 1035 1943
all 1944
imp 1945 6
imp 1195 1946
imp 1947 6
imp 1948 6
imp 159 1949
imp 1950 6
imp 1951 6
all 1952
imp 1953 6
imp 1954 6
all 1955
imp 1956 6
* 10 20
+ 2 1958
= 30 1959
imp 1957 1960
imp 1909 1961
imp 1898 1962
all 1963
all 1964
all 1965
imp 1894 1966
all 1967
all 1968
all 1969
all 1970
all 1971
all 1972
= 3 177
imp 1974 6
all 1975
imp 1976 6
imp 49 1388
imp 29 1978
imp 1697 1979
imp 1692 1980
imp 1977 1981
all 1982
all 1983
all 1984
imp 1985 6
imp 1894 1986
imp 1987 6
imp 1988 6
all 1989
imp 1990 6
imp 1991 6
all 1992
imp 1993 6
imp 1994 6
all 1995
imp 1996 6
imp 1997 6
all 1998
imp 1999 6
imp 2000 6
all 2001
imp 2002 6
all 2003
imp 1973 2004
imp 1751 2005
imp 1435 2006"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n17
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n4
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n5
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
s 71
= 12 72
imp 73 6
all 74
imp 75 6
* 11 0
s 77
= 32 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 30
= 33 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 33 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 76 111
all 112
all 113
s 40
+ 115 2
v n8
s 117
s 118
* 119 30
s 120
= 116 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 40
= 10 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 114 135
imp 136 6
imp 137 6
imp 70 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
+ 53 2
= 147 57
imp 148 6
all 149
imp 150 6
+ 62 51
= 10 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 151 157
imp 158 6
s 33
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 33
= 10 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
v n9
= 32 177
imp 178 6
all 179
imp 180 6
= 12 35
imp 182 6
all 183
imp 184 6
+ 41 10
= 40 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 185 191
imp 192 6
v n16
* 115 194
s 195
= 12 196
imp 197 6
all 198
imp 199 6
* 2 196
+ 201 10
= 4 202
imp 203 6
all 204
imp 205 6
imp 206 6
imp 200 207
imp 208 6
v n21
= 12 210
imp 211 6
all 212
imp 213 6
imp 214 111
all 215
all 216
s 13
+ 218 2
v n19
s 220
* 221 30
s 222
= 219 223
imp 224 6
all 225
imp 226 6
* 2 223
+ 228 13
= 10 229
imp 230 6
all 231
imp 232 6
imp 233 6
imp 227 234
imp 235 6
imp 236 6
imp 217 237
imp 238 6
imp 239 6
imp 70 240
imp 241 6
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
v n13
s 249
= 12 250
imp 251 6
all 252
imp 253 6
imp 254 111
all 255
all 256
v n11
s 258
s 259
* 260 30
s 261
= 116 262
imp 263 6
all 264
imp 265 6
* 2 262
+ 267 40
= 10 268
imp 269 6
all 270
imp 271 6
imp 272 6
imp 266 273
imp 274 6
imp 275 6
imp 257 276
imp 277 6
imp 278 6
imp 70 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
= 10 51
= 30 51
imp 288 289
= 147 0
imp 291 6
all 292
imp 293 6
= 32 33
imp 295 6
all 296
imp 297 6
* 0 10
+ 299 2
= 300 33
imp 301 6
imp 298 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 294 307
imp 308 6
imp 290 309
imp 310 6
s 4
s 312
+ 313 2
= 314 177
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 177 2
= 321 312
imp 322 6
all 323
imp 324 6
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 12 332
imp 333 6
all 334
imp 335 6
imp 336 111
all 337
all 338
v n23
s 340
s 341
* 342 30
s 343
= 116 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 40
= 10 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
imp 357 6
imp 339 358
imp 359 6
imp 360 6
imp 70 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 12 4
imp 370 6
all 371
imp 372 6
imp 373 111
all 374
all 375
v n15
s 377
* 378 30
s 379
= 161 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 33
= 10 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 70 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
= 12 117
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 218 30
s 413
= 3 414
imp 415 6
all 416
imp 417 6
* 2 414
+ 419 0
= 10 420
imp 421 6
all 422
imp 423 6
imp 424 6
imp 418 425
imp 426 6
imp 427 6
imp 412 428
imp 429 6
imp 430 6
imp 70 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
* 50 33
= 440 10
imp 441 6
imp 439 442
imp 443 6
imp 444 6
imp 405 445
imp 446 6
imp 447 6
imp 369 448
imp 449 6
imp 450 6
imp 330 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 325 465
imp 466 6
imp 320 467
imp 468 6
= 33 50
imp 470 6
imp 469 471
imp 472 6
imp 473 6
imp 311 474
imp 475 6
imp 476 6
imp 287 477
imp 478 6
imp 479 6
imp 248 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 2 30
= 10 495
imp 496 6
imp 494 497
imp 498 6
imp 499 6
imp 209 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
+ 10 30
s 509
+ 510 2
s 1
* 512 33
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 40 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 193 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 181 539
all 540
imp 541 6
imp 176 542
imp 543 6
imp 544 6
imp 159 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 163
imp 554 6
all 555
imp 556 6
+ 168 0
= 10 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 557 563
imp 564 6
v n14
* 115 566
s 567
= 12 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 10
= 377 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
imp 581 500
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 528
imp 590 6
imp 591 6
imp 193 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 181 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 159 606
imp 607 6
imp 608 6
all 609
imp 610 6
imp 611 6
all 612
imp 613 6
+ 33 30
+ 10 2
+ 0 616
= 615 617
imp 618 6
imp 614 619
imp 620 6
imp 621 6
imp 553 622
imp 623 6
imp 624 6
imp 146 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
imp 633 6
all 634
imp 635 6
imp 636 6
imp 52 637
imp 638 6
imp 49 639
imp 29 640
imp 9 641
all 642
all 643
all 644
= 12 194
imp 646 6
all 647
imp 648 6
* 11 177
s 650
= 32 651
imp 652 6
all 653
imp 654 6
* 2 651
+ 656 30
= 71 657
imp 658 6
all 659
imp 660 6
imp 661 6
imp 655 662
imp 663 6
= 12 331
imp 665 6
all 666
imp 667 6
imp 668 111
all 669
all 670
s 20
+ 672 2
* 341 30
s 674
= 673 675
imp 676 6
all 677
imp 678 6
* 2 675
+ 680 20
= 10 681
imp 682 6
all 683
imp 684 6
imp 685 6
imp 679 686
imp 687 6
imp 688 6
imp 671 689
imp 690 6
imp 691 6
imp 70 692
imp 693 6
imp 694 6
all 695
imp 696 6
imp 697 6
all 698
imp 699 6
= 12 259
imp 701 6
all 702
imp 703 6
imp 704 111
all 705
all 706
s 177
s 708
* 709 30
s 710
= 219 711
imp 712 6
all 713
imp 714 6
* 2 711
+ 716 13
= 10 717
imp 718 6
all 719
imp 720 6
imp 721 6
imp 715 722
imp 723 6
imp 724 6
imp 707 725
imp 726 6
imp 727 6
imp 70 728
imp 729 6
imp 730 6
all 731
imp 732 6
imp 733 6
all 734
imp 735 6
= 0 51
imp 737 288
= 147 33
imp 739 6
all 740
imp 741 6
= 32 40
imp 743 6
all 744
imp 745 6
* 33 0
+ 747 2
= 748 40
imp 749 6
imp 746 750
imp 751 6
imp 752 6
all 753
imp 754 6
imp 742 755
imp 756 6
imp 738 757
imp 758 6
= 673 20
imp 760 6
all 761
imp 762 6
imp 763 289
+ 20 2
= 765 20
imp 766 6
all 767
imp 768 6
+ 71 0
= 770 71
= 12 377
imp 772 6
all 773
imp 774 6
imp 775 111
all 776
all 777
* 250 30
s 779
= 116 780
imp 781 6
all 782
imp 783 6
* 2 780
+ 785 40
= 10 786
imp 787 6
all 788
imp 789 6
imp 790 6
imp 784 791
imp 792 6
imp 793 6
imp 778 794
imp 795 6
imp 796 6
imp 70 797
imp 798 6
imp 799 6
all 800
imp 801 6
imp 802 6
all 803
imp 804 6
= 161 780
imp 806 6
all 807
imp 808 6
+ 785 33
= 10 810
imp 811 6
all 812
imp 813 6
imp 814 6
imp 809 815
imp 816 6
imp 817 6
imp 778 818
imp 819 6
imp 820 6
imp 70 821
imp 822 6
imp 823 6
all 824
imp 825 6
imp 826 6
all 827
imp 828 6
* 50 40
= 830 10
imp 831 6
imp 439 832
imp 833 6
imp 834 6
imp 829 835
imp 836 6
imp 837 6
imp 805 838
imp 839 6
imp 840 6
imp 771 841
imp 842 6
imp 843 6
all 844
imp 845 6
imp 846 6
all 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 852 6
all 853
imp 854 6
imp 769 855
imp 856 6
imp 764 857
imp 858 6
* 672 71
s 860
= 32 861
imp 862 6
all 863
imp 864 6
* 2 861
+ 866 30
= 258 867
imp 868 6
all 869
imp 870 6
imp 871 6
imp 865 872
imp 873 6
* 10 30
* 875 2
= 40 876
imp 877 6
imp 874 878
imp 879 6
imp 880 6
imp 859 881
imp 882 6
imp 883 6
imp 759 884
imp 885 6
imp 886 6
imp 736 887
imp 888 6
imp 889 6
imp 700 890
imp 891 6
imp 892 6
all 893
imp 894 6
imp 895 6
all 896
imp 897 6
imp 898 6
all 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 904 6
all 905
imp 906 6
imp 664 907
imp 649 908
all 909
all 910
* 11 20
s 912
= 32 913
imp 914 6
all 915
imp 916 6
* 2 913
+ 918 30
= 117 919
imp 920 6
all 921
imp 922 6
imp 923 6
imp 917 924
imp 925 6
* 672 117
s 927
= 32 928
imp 929 6
all 930
imp 931 6
* 2 928
+ 933 30
= 177 934
imp 935 6
all 936
imp 937 6
imp 938 6
imp 932 939
imp 940 6
imp 941 878
imp 942 6
imp 943 6
imp 859 944
imp 945 6
imp 946 6
imp 759 947
imp 948 6
imp 949 6
imp 736 950
imp 951 6
imp 952 6
imp 700 953
imp 954 6
imp 955 6
all 956
imp 957 6
imp 958 6
all 959
imp 960 6
imp 961 6
all 962
imp 963 6
imp 964 6
all 965
imp 966 6
imp 967 6
all 968
imp 969 6
imp 926 970
imp 649 971
all 972
all 973
v n18
= 12 975
imp 976 6
all 977
imp 978 6
imp 979 111
all 980
all 981
+ 378 2
s 194
* 984 30
s 985
= 983 986
imp 987 6
all 988
imp 989 6
* 2 986
+ 991 377
= 10 992
imp 993 6
all 994
imp 995 6
imp 996 6
imp 990 997
imp 998 6
imp 999 6
imp 982 1000
imp 1001 6
imp 1002 6
imp 70 1003
imp 1004 6
imp 1005 6
all 1006
imp 1007 6
imp 1008 6
all 1009
imp 1010 6
+ 0 2
= 1012 4
imp 1013 6
all 1014
imp 1015 6
* 115 30
s 1017
= 161 1018
imp 1019 6
all 1020
imp 1021 6
* 2 1018
+ 1023 33
= 10 1024
imp 1025 6
all 1026
imp 1027 6
imp 1028 6
imp 1022 1029
imp 1030 6
= 32 13
imp 1032 6
all 1033
imp 1034 6
* 115 4
s 1036
= 12 1037
imp 1038 6
all 1039
imp 1040 6
* 2 1037
+ 1042 10
= 975 1043
imp 1044 6
all 1045
imp 1046 6
imp 1047 6
imp 1041 1048
imp 1049 6
+ 72 2
= 1051 40
imp 1052 6
all 1053
imp 1054 6
imp 1055 319
+ 40 2
= 1057 71
imp 1058 6
all 1059
imp 1060 6
+ 117 0
= 1062 249
= 116 986
imp 1064 6
all 1065
imp 1066 6
+ 991 40
= 10 1068
imp 1069 6
all 1070
imp 1071 6
imp 1072 6
imp 1067 1073
imp 1074 6
imp 1075 6
imp 982 1076
imp 1077 6
imp 1078 6
imp 70 1079
imp 1080 6
imp 1081 6
all 1082
imp 1083 6
imp 1084 6
all 1085
imp 1086 6
= 12 249
imp 1088 6
all 1089
imp 1090 6
imp 1091 111
all 1092
all 1093
* 259 30
s 1095
= 161 1096
imp 1097 6
all 1098
imp 1099 6
* 2 1096
+ 1101 33
= 10 1102
imp 1103 6
all 1104
imp 1105 6
imp 1106 6
imp 1100 1107
imp 1108 6
imp 1109 6
imp 1094 1110
imp 1111 6
imp 1112 6
imp 70 1113
imp 1114 6
imp 1115 6
all 1116
imp 1117 6
imp 1118 6
all 1119
imp 1120 6
imp 1121 445
imp 1122 6
imp 1123 6
imp 1087 1124
imp 1125 6
imp 1126 6
imp 1063 1127
imp 1128 6
imp 1129 6
all 1130
imp 1131 6
imp 1132 6
all 1133
imp 1134 6
imp 1135 6
all 1136
imp 1137 6
imp 1138 6
all 1139
imp 1140 6
imp 1061 1141
imp 1142 6
imp 1056 1143
imp 1144 6
= 10 50
imp 1146 6
imp 1145 1147
imp 1148 6
imp 1149 6
imp 1050 1150
imp 1151 6
imp 1152 6
all 1153
imp 1154 6
imp 1155 6
all 1156
imp 1157 6
imp 1158 528
imp 1159 6
imp 1160 6
imp 193 1161
imp 1162 6
imp 1163 6
all 1164
imp 1165 6
imp 1166 6
all 1167
imp 1168 6
imp 1035 1169
all 1170
imp 1171 6
imp 1031 1172
imp 1173 6
imp 1174 6
imp 159 1175
imp 1176 6
imp 1177 6
all 1178
imp 1179 6
imp 1180 6
all 1181
imp 1182 6
= 3 1018
imp 1184 6
all 1185
imp 1186 6
+ 1023 0
= 10 1188
imp 1189 6
all 1190
imp 1191 6
imp 1192 6
imp 1187 1193
imp 1194 6
* 115 377
s 1196
= 12 1197
imp 1198 6
all 1199
imp 1200 6
* 2 1197
+ 1202 10
= 194 1203
imp 1204 6
all 1205
imp 1206 6
imp 1207 6
imp 1201 1208
imp 1209 6
imp 1210 1150
imp 1211 6
imp 1212 6
all 1213
imp 1214 6
imp 1215 6
all 1216
imp 1217 6
imp 1218 528
imp 1219 6
imp 1220 6
imp 193 1221
imp 1222 6
imp 1223 6
all 1224
imp 1225 6
imp 1226 6
all 1227
imp 1228 6
imp 1035 1229
all 1230
imp 1231 6
imp 1195 1232
imp 1233 6
imp 1234 6
imp 159 1235
imp 1236 6
imp 1237 6
all 1238
imp 1239 6
imp 1240 6
all 1241
imp 1242 6
* 10 377
+ 2 1244
= 30 1245
imp 1243 1246
imp 1183 1247
imp 1016 1248
all 1249
all 1250
all 1251
imp 1252 6
imp 1011 1253
imp 1254 6
imp 1255 6
imp 974 1256
imp 1257 6
imp 1258 6
imp 911 1259
imp 1260 6
imp 1261 6
imp 645 1262
imp 1263 6
imp 1264 6
all 1265
imp 1266 6
imp 1267 6
all 1268
imp 1269 6
imp 1270 6
all 1271
imp 1272 6
imp 1273 6
all 1274
imp 1275 6
= 12 326
imp 1277 6
all 1278
imp 1279 6
* 160 20
s 1281
= 12 1282
imp 1283 6
all 1284
imp 1285 6
* 2 1282
+ 1287 10
= 117 1288
imp 1289 6
all 1290
imp 1291 6
imp 1292 6
imp 1286 1293
imp 1294 6
* 160 40
s 1296
= 32 1297
imp 1298 6
all 1299
imp 1300 6
* 2 1297
+ 1302 30
= 13 1303
imp 1304 6
all 1305
imp 1306 6
imp 1307 6
imp 1301 1308
imp 1309 6
+ 2 2
= 33 1311
imp 1312 6
all 1313
imp 1314 6
= 10 30
imp 1315 1316
imp 1315 6
= 10 2
imp 1318 1319
imp 1320 6
imp 1317 1321
imp 1322 6
imp 1323 6
imp 1310 1324
imp 1325 6
imp 1326 6
imp 1295 1327
imp 1328 6
imp 1329 6
all 1330
imp 1331 6
imp 1332 6
all 1333
imp 1334 6
imp 664 1335
imp 1280 1336
all 1337
all 1338
= 12 1297
imp 1340 6
all 1341
imp 1342 6
+ 1302 10
= 13 1344
imp 1345 6
all 1346
imp 1347 6
imp 1348 6
imp 1343 1349
imp 1350 6
= 32 1282
imp 1352 6
all 1353
imp 1354 6
+ 1287 30
= 117 1356
imp 1357 6
all 1358
imp 1359 6
imp 1360 6
imp 1355 1361
imp 1362 6
imp 1363 1324
imp 1364 6
imp 1365 6
imp 1351 1366
imp 1367 6
imp 1368 6
all 1369
imp 1370 6
imp 1371 6
all 1372
imp 1373 6
imp 926 1374
imp 1280 1375
all 1376
all 1377
= 1012 249
imp 1379 6
all 1380
imp 1381 6
= 10 53
+ 2 258
= 30 1384
imp 1383 1385
imp 1383 6
= 30 2
imp 1387 1388
imp 1389 6
imp 1386 1390
imp 1391 6
imp 1243 1392
imp 1183 1393
imp 1382 1394
all 1395
all 1396
all 1397
imp 1398 6
imp 1378 1399
imp 1400 6
imp 1401 6
imp 1339 1402
imp 1403 6
imp 1404 6
imp 1276 1405
imp 1406 6
imp 1407 6
all 1408
imp 1409 6
imp 1410 6
all 1411
imp 1412 6
imp 1413 6
all 1414
imp 1415 6
imp 1416 6
all 1417
imp 1418 6
imp 1419 6
all 1420
imp 1421 6
imp 1422 6
all 1423
imp 1424 6
imp 1425 6
all 1426
imp 1427 6
imp 1428 6
all 1429
imp 1430 6
imp 1431 6
all 1432
imp 1433 6
all 1434
imp 1435 1435
= 1012 40
imp 1437 6
all 1438
imp 1439 6
* 115 220
s 1441
= 12 1442
imp 1443 6
all 1444
imp 1445 6
* 2 1442
+ 1447 10
= 328 1448
imp 1449 6
all 1450
imp 1451 6
imp 1452 6
imp 1446 1453
imp 1454 6
imp 1455 1150
imp 1456 6
imp 1457 6
all 1458
imp 1459 6
imp 1460 6
all 1461
imp 1462 6
imp 1463 528
imp 1464 6
imp 1465 6
imp 193 1466
imp 1467 6
imp 1468 6
all 1469
imp 1470 6
imp 1471 6
all 1472
imp 1473 6
imp 1035 1474
all 1475
imp 1476 6
imp 1031 1477
imp 1478 6
imp 1479 6
imp 159 1480
imp 1481 6
imp 1482 6
all 1483
imp 1484 6
imp 1485 6
all 1486
imp 1487 6
imp 1195 1172
imp 1489 6
imp 1490 6
imp 159 1491
imp 1492 6
imp 1493 6
all 1494
imp 1495 6
imp 1496 6
all 1497
imp 1498 6
* 10 0
+ 2 1500
= 30 1501
imp 1499 1502
imp 1488 1503
imp 1440 1504
all 1505
all 1506
all 1507
imp 1031 1232
imp 1509 6
imp 1510 6
imp 159 1511
imp 1512 6
imp 1513 6
all 1514
imp 1515 6
imp 1516 6
all 1517
imp 1518 6
* 115 249
s 1520
= 12 1521
imp 1522 6
all 1523
imp 1524 6
* 2 1521
+ 1526 10
= 566 1527
imp 1528 6
all 1529
imp 1530 6
imp 1531 6
imp 1525 1532
imp 1533 6
imp 1534 1150
imp 1535 6
imp 1536 6
all 1537
imp 1538 6
imp 1539 6
all 1540
imp 1541 6
imp 1542 528
imp 1543 6
imp 1544 6
imp 193 1545
imp 1546 6
imp 1547 6
all 1548
imp 1549 6
imp 1550 6
all 1551
imp 1552 6
imp 1035 1553
all 1554
imp 1555 6
imp 1195 1556
imp 1557 6
imp 1558 6
imp 159 1559
imp 1560 6
imp 1561 6
all 1562
imp 1563 6
imp 1564 6
all 1565
imp 1566 6
+ 2 0
= 30 1568
imp 1383 1569
imp 1570 1390
imp 1571 6
imp 1567 1572
imp 1519 1573
imp 1440 1574
all 1575
all 1576
all 1577
= 12 33
imp 1579 6
all 1580
imp 1581 6
* 160 249
s 1583
= 12 1584
imp 1585 6
all 1586
imp 1587 6
* 2 1584
+ 1589 10
= 566 1590
imp 1591 6
all 1592
imp 1593 6
imp 1594 6
imp 1588 1595
imp 1596 6
* 160 258
s 1598
= 32 1599
imp 1600 6
all 1601
imp 1602 6
* 2 1599
+ 1604 30
= 326 1605
imp 1606 6
all 1607
imp 1608 6
imp 1609 6
imp 1603 1610
imp 1611 6
imp 1612 1324
imp 1613 6
imp 1614 6
imp 1597 1615
imp 1616 6
imp 1617 6
all 1618
imp 1619 6
imp 1620 6
all 1621
imp 1622 6
imp 926 1623
imp 1582 1624
all 1625
all 1626
* 11 40
s 1628
= 32 1629
imp 1630 6
all 1631
imp 1632 6
* 2 1629
+ 1634 30
= 13 1635
imp 1636 6
all 1637
imp 1638 6
imp 1639 6
imp 1633 1640
imp 1641 6
= 12 1599
imp 1643 6
all 1644
imp 1645 6
+ 1604 10
= 326 1647
imp 1648 6
all 1649
imp 1650 6
imp 1651 6
imp 1646 1652
imp 1653 6
= 32 1584
imp 1655 6
all 1656
imp 1657 6
+ 1589 30
= 566 1659
imp 1660 6
all 1661
imp 1662 6
imp 1663 6
imp 1658 1664
imp 1665 6
imp 1666 1324
imp 1667 6
imp 1668 6
imp 1654 1669
imp 1670 6
imp 1671 6
all 1672
imp 1673 6
imp 1674 6
all 1675
imp 1676 6
imp 1642 1677
imp 1582 1678
all 1679
all 1680
= 3 33
imp 1682 6
all 1683
imp 1684 6
= 3 13
imp 1686 6
all 1687
imp 1688 6
= 55 0
imp 1690 6
all 1691
imp 1692 6
= 0 1311
imp 1694 6
all 1695
imp 1696 6
imp 1697 6
* 1 249
s 1699
= 12 1700
imp 1701 6
all 1702
imp 1703 6
* 2 1700
+ 1705 10
= 566 1706
imp 1707 6
all 1708
imp 1709 6
imp 1710 6
imp 1704 1711
imp 1712 6
* 1 258
s 1714
= 32 1715
imp 1716 6
all 1717
imp 1718 6
* 2 1715
+ 1720 30
= 326 1721
imp 1722 6
all 1723
imp 1724 6
imp 1725 6
imp 1719 1726
imp 1727 6
imp 1728 1388
imp 1713 1729
imp 1698 1730
imp 1693 1731
imp 1689 1732
imp 1685 1733
all 1734
all 1735
all 1736
all 1737
imp 1681 1738
imp 1627 1739
imp 1578 1740
imp 1508 1741
all 1742
all 1743
all 1744
all 1745
all 1746
all 1747
all 1748
all 1749
all 1750
all 1751
imp 1752 1752
= 3 249
imp 1754 6
all 1755
imp 1756 6
imp 1757 641
all 1758
all 1759
all 1760
= 673 223
imp 1762 6
all 1763
imp 1764 6
+ 228 20
= 10 1766
imp 1767 6
all 1768
imp 1769 6
imp 1770 6
imp 1765 1771
imp 1772 6
imp 1773 6
imp 217 1774
imp 1775 6
imp 1776 6
imp 70 1777
imp 1778 6
imp 1779 6
all 1780
imp 1781 6
imp 1782 6
all 1783
imp 1784 6
imp 1785 890
imp 1786 6
imp 1787 6
all 1788
imp 1789 6
imp 1790 6
all 1791
imp 1792 6
imp 1793 6
all 1794
imp 1795 6
imp 1796 6
all 1797
imp 1798 6
imp 1799 6
all 1800
imp 1801 6
imp 664 1802
imp 1280 1803
all 1804
all 1805
imp 1785 953
imp 1807 6
imp 1808 6
all 1809
imp 1810 6
imp 1811 6
all 1812
imp 1813 6
imp 1814 6
all 1815
imp 1816 6
imp 1817 6
all 1818
imp 1819 6
imp 1820 6
all 1821
imp 1822 6
imp 926 1823
imp 1280 1824
all 1825
all 1826
= 12 566
imp 1828 6
all 1829
imp 1830 6
imp 1831 111
all 1832
all 1833
+ 259 2
s 326
* 1836 30
s 1837
= 1835 1838
imp 1839 6
all 1840
imp 1841 6
* 2 1838
+ 1843 258
= 10 1844
imp 1845 6
all 1846
imp 1847 6
imp 1848 6
imp 1842 1849
imp 1850 6
imp 1851 6
imp 1834 1852
imp 1853 6
imp 1854 6
imp 70 1855
imp 1856 6
imp 1857 6
all 1858
imp 1859 6
imp 1860 6
all 1861
imp 1862 6
* 10 258
+ 2 1864
= 30 1865
imp 1243 1866
imp 1183 1867
imp 1382 1868
all 1869
all 1870
all 1871
imp 1872 6
imp 1863 1873
imp 1874 6
imp 1875 6
imp 1827 1876
imp 1877 6
imp 1878 6
imp 1806 1879
imp 1880 6
imp 1881 6
imp 1761 1882
imp 1883 6
imp 1884 6
all 1885
imp 1886 6
imp 1887 6
all 1888
imp 1889 6
imp 1890 6
all 1891
imp 1892 6
imp 1893 6
all 1894
imp 1895 6
= 1012 177
imp 1897 6
all 1898
imp 1899 6
imp 1031 1556
imp 1901 6
imp 1902 6
imp 159 1903
imp 1904 6
imp 1905 6
all 1906
imp 1907 6
imp 1908 6
all 1909
imp 1910 6
* 115 258
s 1912
= 12 1913
imp 1914 6
all 1915
imp 1916 6
* 2 1913
+ 1918 10
= 326 1919
imp 1920 6
all 1921
imp 1922 6
imp 1923 6
imp 1917 1924
imp 1925 6
imp 1926 1150
imp 1927 6
imp 1928 6
all 1929
imp 1930 6
imp 1931 6
all 1932
imp 1933 6
imp 1934 528
imp 1935 6
imp 1936 6
imp 193 1937
imp 1938 6
imp 1939 6
all 1940
imp 1941 6
imp 1942 6
all 1943
imp 1944 6
imp 1035 1945
all 1946
imp 1947 6
imp 1195 1948
imp 1949 6
imp 1950 6
imp 159 1951
imp 1952 6
imp 1953 6
all 1954
imp 1955 6
imp 1956 6
all 1957
imp 1958 6
* 10 20
+ 2 1960
= 30 1961
imp 1959 1962
imp 1911 1963
imp 1900 1964
all 1965
all 1966
all 1967
imp 1896 1968
all 1969
all 1970
all 1971
all 1972
all 1973
all 1974
imp 1975 1975
hyp
mp 1435 1977 1977
spec 1434 2 1978
= 3 566
imp 1980 6
all 1981
imp 1982 6
imp 1983 641
all 1984
all 1985
all 1986
v n22
= 12 1988
imp 1989 6
all 1990
imp 1991 6
imp 1992 111
all 1993
all 1994
* 329 30
s 1996
= 673 1997
imp 1998 6
all 1999
imp 2000 6
* 2 1997
+ 2002 20
= 10 2003
imp 2004 6
all 2005
imp 2006 6
imp 2007 6
imp 2001 2008
imp 2009 6
imp 2010 6
imp 1995 2011
imp 2012 6
imp 2013 6
imp 70 2014
imp 2015 6
imp 2016 6
all 2017
imp 2018 6
imp 2019 6
all 2020
imp 2021 6
imp 2022 890
imp 2023 6
imp 2024 6
all 2025
imp 2026 6
imp 2027 6
all 2028
imp 2029 6
imp 2030 6
all 2031
imp 2032 6
imp 2033 6
all 2034
imp 2035 6
imp 2036 6
all 2037
imp 2038 6
imp 664 2039
imp 1091 2040
all 2041
all 2042
imp 2022 953
imp 2044 6
imp 2045 6
all 2046
imp 2047 6
imp 2048 6
all 2049
imp 2050 6
imp 2051 6
all 2052
imp 2053 6
imp 2054 6
all 2055
imp 2056 6
imp 2057 6
all 2058
imp 2059 6
imp 926 2060
imp 1091 2061
all 2062
all 2063
= 1835 780
imp 2065 6
all 2066
imp 2067 6
+ 785 258
= 10 2069
imp 2070 6
all 2071
imp 2072 6
imp 2073 6
imp 2068 2074
imp 2075 6
imp 2076 6
imp 778 2077
imp 2078 6
imp 2079 6
imp 70 2080
imp 2081 6
imp 2082 6
all 2083
imp 2084 6
imp 2085 6
all 2086
imp 2087 6
= 1012 566
imp 2089 6
all 2090
imp 2091 6
imp 2092 1868
all 2093
all 2094
all 2095
imp 2096 6
imp 2088 2097
imp 2098 6
imp 2099 6
imp 2064 2100
imp 2101 6
imp 2102 6
imp 2043 2103
imp 2104 6
imp 2105 6
imp 1987 2106
imp 2107 6
imp 2108 6
all 2109
imp 2110 6
imp 2111 6
all 2112
imp 2113 6
imp 2114 6
all 2115
imp 2116 6
imp 2117 6
all 2118
imp 2119 6
= 3 71
imp 2121 6
all 2122
imp 2123 6
imp 49 1388
imp 29 2125
imp 1698 2126
imp 1693 2127
imp 2124 2128
all 2129
all 2130
all 2131
imp 2132 6
imp 2120 2133
imp 2134 6
imp 2135 6
all 2136
imp 2137 6
imp 2138 6
all 2139
imp 2140 6
imp 2141 6
all 2142
imp 2143 6
imp 2144 6
all 2145
imp 2146 6
imp 2147 6
all 2148
imp 2149 6
= 3 377
imp 2151 6
all 2152
imp 2153 6
imp 2154 641
all 2155
all 2156
all 2157
= 12 340
imp 2159 6
all 2160
imp 2161 6
imp 2162 111
all 2163
all 2164
s 210
* 2166 30
s 2167
= 673 2168
imp 2169 6
all 2170
imp 2171 6
* 2 2168
+ 2173 20
= 10 2174
imp 2175 6
all 2176
imp 2177 6
imp 2178 6
imp 2172 2179
imp 2180 6
imp 2181 6
imp 2165 2182
imp 2183 6
imp 2184 6
imp 70 2185
imp 2186 6
imp 2187 6
all 2188
imp 2189 6
imp 2190 6
all 2191
imp 2192 6
imp 2193 890
imp 2194 6
imp 2195 6
all 2196
imp 2197 6
imp 2198 6
all 2199
imp 2200 6
imp 2201 6
all 2202
imp 2203 6
imp 2204 6
all 2205
imp 2206 6
imp 2207 6
all 2208
imp 2209 6
imp 664 2210
imp 1831 2211
all 2212
all 2213
imp 2193 953
imp 2215 6
imp 2216 6
all 2217
imp 2218 6
imp 2219 6
all 2220
imp 2221 6
imp 2222 6
all 2223
imp 2224 6
imp 2225 6
all 2226
imp 2227 6
imp 2228 6
all 2229
imp 2230 6
imp 926 2231
imp 1831 2232
all 2233
all 2234
imp 649 111
all 2236
all 2237
s 566
* 2239 30
s 2240
= 1835 2241
imp 2242 6
all 2243
imp 2244 6
* 2 2241
+ 2246 258
= 10 2247
imp 2248 6
all 2249
imp 2250 6
imp 2251 6
imp 2245 2252
imp 2253 6
imp 2254 6
imp 2238 2255
imp 2256 6
imp 2257 6
imp 70 2258
imp 2259 6
imp 2260 6
all 2261
imp 2262 6
imp 2263 6
all 2264
imp 2265 6
= 1012 377
imp 2267 6
all 2268
imp 2269 6
imp 2270 1868
all 2271
all 2272
all 2273
imp 2274 6
imp 2266 2275
imp 2276 6
imp 2277 6
imp 2235 2278
imp 2279 6
imp 2280 6
imp 2214 2281
imp 2282 6
imp 2283 6
imp 2158 2284
imp 2285 6
imp 2286 6
all 2287
imp 2288 6
imp 2289 6
all 2290
imp 2291 6
imp 2292 6
all 2293
imp 2294 6
imp 2295 6
all 2296
imp 2297 6
= 3 258
imp 2299 6
all 2300
imp 2301 6
imp 2302 2128
all 2303
all 2304
all 2305
imp 2306 6
imp 2298 2307
imp 2308 6
imp 2309 6
all 2310
imp 2311 6
imp 2312 6
all 2313
imp 2314 6
imp 2315 6
all 2316
imp 2317 6
imp 2318 6
all 2319
imp 2320 6
imp 2321 6
all 2322
imp 2323 6
= 3 194
imp 2325 6
all 2326
imp 2327 6
imp 2328 641
all 2329
all 2330
all 2331
v n24
= 12 2333
imp 2334 6
all 2335
imp 2336 6
imp 2337 111
all 2338
all 2339
s 1988
* 2341 30
s 2342
= 673 2343
imp 2344 6
all 2345
imp 2346 6
* 2 2343
+ 2348 20
= 10 2349
imp 2350 6
all 2351
imp 2352 6
imp 2353 6
imp 2347 2354
imp 2355 6
imp 2356 6
imp 2340 2357
imp 2358 6
imp 2359 6
imp 70 2360
imp 2361 6
imp 2362 6
all 2363
imp 2364 6
imp 2365 6
all 2366
imp 2367 6
imp 2368 890
imp 2369 6
imp 2370 6
all 2371
imp 2372 6
imp 2373 6
all 2374
imp 2375 6
imp 2376 6
all 2377
imp 2378 6
imp 2379 6
all 2380
imp 2381 6
imp 2382 6
all 2383
imp 2384 6
imp 664 2385
imp 775 2386
all 2387
all 2388
imp 2368 953
imp 2390 6
imp 2391 6
all 2392
imp 2393 6
imp 2394 6
all 2395
imp 2396 6
imp 2397 6
all 2398
imp 2399 6
imp 2400 6
all 2401
imp 2402 6
imp 2403 6
all 2404
imp 2405 6
imp 926 2406
imp 775 2407
all 2408
all 2409
= 1835 380
imp 2411 6
all 2412
imp 2413 6
+ 385 258
= 10 2415
imp 2416 6
all 2417
imp 2418 6
imp 2419 6
imp 2414 2420
imp 2421 6
imp 2422 6
imp 376 2423
imp 2424 6
imp 2425 6
imp 70 2426
imp 2427 6
imp 2428 6
all 2429
imp 2430 6
imp 2431 6
all 2432
imp 2433 6
= 1012 194
imp 2435 6
all 2436
imp 2437 6
imp 2438 1868
all 2439
all 2440
all 2441
imp 2442 6
imp 2434 2443
imp 2444 6
imp 2445 6
imp 2410 2446
imp 2447 6
imp 2448 6
imp 2389 2449
imp 2450 6
imp 2451 6
imp 2332 2452
imp 2453 6
imp 2454 6
all 2455
imp 2456 6
imp 2457 6
all 2458
imp 2459 6
imp 2460 6
all 2461
imp 2462 6
imp 2463 6
all 2464
imp 2465 6
= 3 326
imp 2467 6
all 2468
imp 2469 6
imp 2470 2128
all 2471
all 2472
all 2473
imp 2474 6
imp 2466 2475
imp 2476 6
imp 2477 6
all 2478
imp 2479 6
imp 2480 6
all 2481
imp 2482 6
imp 2483 6
all 2484
imp 2485 6
imp 2486 6
all 2487
imp 2488 6
imp 2489 6
all 2490
imp 2491 6
= 1835 986
imp 2493 6
all 2494
imp 2495 6
+ 991 258
= 10 2497
imp 2498 6
all 2499
imp 2500 6
imp 2501 6
imp 2496 2502
imp 2503 6
imp 2504 6
imp 982 2505
imp 2506 6
imp 2507 6
imp 70 2508
imp 2509 6
imp 2510 6
all 2511
imp 2512 6
imp 2513 6
all 2514
imp 2515 6
imp 1016 1868
all 2517
all 2518
all 2519
imp 2520 6
imp 2516 2521
imp 2522 6
imp 2523 6
imp 974 2524
imp 2525 6
imp 2526 6
imp 911 2527
imp 2528 6
imp 2529 6
imp 645 2530
imp 2531 6
imp 2532 6
all 2533
imp 2534 6
imp 2535 6
all 2536
imp 2537 6
imp 2538 6
all 2539
imp 2540 6
imp 2541 6
all 2542
imp 2543 6
imp 1757 2128
all 2545
all 2546
all 2547
imp 2548 6
imp 2544 2549
imp 2550 6
imp 2551 6
all 2552
imp 2553 6
imp 2554 6
all 2555
imp 2556 6
imp 2557 6
all 2558
imp 2559 6
imp 2560 6
all 2561
imp 2562 6
imp 2563 6
all 2564
imp 2565 6
= 3 975
imp 2567 6
all 2568
imp 2569 6
imp 2570 641
all 2571
all 2572
all 2573
v n26
= 12 2575
imp 2576 6
all 2577
imp 2578 6
imp 2579 111
all 2580
all 2581
s 2333
* 2583 30
s 2584
= 673 2585
imp 2586 6
all 2587
imp 2588 6
* 2 2585
+ 2590 20
= 10 2591
imp 2592 6
all 2593
imp 2594 6
imp 2595 6
imp 2589 2596
imp 2597 6
imp 2598 6
imp 2582 2599
imp 2600 6
imp 2601 6
imp 70 2602
imp 2603 6
imp 2604 6
all 2605
imp 2606 6
imp 2607 6
all 2608
imp 2609 6
imp 2610 890
imp 2611 6
imp 2612 6
all 2613
imp 2614 6
imp 2615 6
all 2616
imp 2617 6
imp 2618 6
all 2619
imp 2620 6
imp 2621 6
all 2622
imp 2623 6
imp 2624 6
all 2625
imp 2626 6
imp 664 2627
imp 373 2628
all 2629
all 2630
imp 2610 953
imp 2632 6
imp 2633 6
all 2634
imp 2635 6
imp 2636 6
all 2637
imp 2638 6
imp 2639 6
all 2640
imp 2641 6
imp 2642 6
all 2643
imp 2644 6
imp 2645 6
all 2646
imp 2647 6
imp 926 2648
imp 373 2649
all 2650
all 2651
= 12 220
imp 2653 6
all 2654
imp 2655 6
imp 2656 111
all 2657
all 2658
* 312 30
s 2660
= 1835 2661
imp 2662 6
all 2663
imp 2664 6
* 2 2661
+ 2666 258
= 10 2667
imp 2668 6
all 2669
imp 2670 6
imp 2671 6
imp 2665 2672
imp 2673 6
imp 2674 6
imp 2659 2675
imp 2676 6
imp 2677 6
imp 70 2678
imp 2679 6
imp 2680 6
all 2681
imp 2682 6
imp 2683 6
all 2684
imp 2685 6
= 1012 975
imp 2687 6
all 2688
imp 2689 6
imp 2690 1868
all 2691
all 2692
all 2693
imp 2694 6
imp 2686 2695
imp 2696 6
imp 2697 6
imp 2652 2698
imp 2699 6
imp 2700 6
imp 2631 2701
imp 2702 6
imp 2703 6
imp 2574 2704
imp 2705 6
imp 2706 6
all 2707
imp 2708 6
imp 2709 6
all 2710
imp 2711 6
imp 2712 6
all 2713
imp 2714 6
imp 2715 6
all 2716
imp 2717 6
imp 1983 2128
all 2719
all 2720
all 2721
imp 2722 6
imp 2718 2723
imp 2724 6
imp 2725 6
all 2726
imp 2727 6
imp 2728 6
all 2729
imp 2730 6
imp 2731 6
all 2732
imp 2733 6
imp 2734 6
all 2735
imp 2736 6
imp 2737 6
all 2738
imp 2739 6
= 3 220
imp 2741 6
all 2742
imp 2743 6
imp 2744 641
all 2745
all 2746
all 2747
v n27
= 12 2749
imp 2750 6
all 2751
imp 2752 6
imp 2753 111
all 2754
all 2755
* 332 30
s 2757
= 673 2758
imp 2759 6
all 2760
imp 2761 6
* 2 2758
+ 2763 20
= 10 2764
imp 2765 6
all 2766
imp 2767 6
imp 2768 6
imp 2762 2769
imp 2770 6
imp 2771 6
imp 2756 2772
imp 2773 6
imp 2774 6
imp 70 2775
imp 2776 6
imp 2777 6
all 2778
imp 2779 6
imp 2780 6
all 2781
imp 2782 6
imp 2783 890
imp 2784 6
imp 2785 6
all 2786
imp 2787 6
imp 2788 6
all 2789
imp 2790 6
imp 2791 6
all 2792
imp 2793 6
imp 2794 6
all 2795
imp 2796 6
imp 2797 6
all 2798
imp 2799 6
imp 664 2800
imp 979 2801
all 2802
all 2803
imp 2783 953
imp 2805 6
imp 2806 6
all 2807
imp 2808 6
imp 2809 6
all 2810
imp 2811 6
imp 2812 6
all 2813
imp 2814 6
imp 2815 6
all 2816
imp 2817 6
imp 2818 6
all 2819
imp 2820 6
imp 926 2821
imp 979 2822
all 2823
all 2824
= 12 328
imp 2826 6
all 2827
imp 2828 6
imp 2829 111
all 2830
all 2831
s 975
* 2833 30
s 2834
= 1835 2835
imp 2836 6
all 2837
imp 2838 6
* 2 2835
+ 2840 258
= 10 2841
imp 2842 6
all 2843
imp 2844 6
imp 2845 6
imp 2839 2846
imp 2847 6
imp 2848 6
imp 2832 2849
imp 2850 6
imp 2851 6
imp 70 2852
imp 2853 6
imp 2854 6
all 2855
imp 2856 6
imp 2857 6
all 2858
imp 2859 6
= 1012 220
imp 2861 6
all 2862
imp 2863 6
imp 2864 1868
all 2865
all 2866
all 2867
imp 2868 6
imp 2860 2869
imp 2870 6
imp 2871 6
imp 2825 2872
imp 2873 6
imp 2874 6
imp 2804 2875
imp 2876 6
imp 2877 6
imp 2748 2878
imp 2879 6
imp 2880 6
all 2881
imp 2882 6
imp 2883 6
all 2884
imp 2885 6
imp 2886 6
all 2887
imp 2888 6
imp 2889 6
all 2890
imp 2891 6
imp 2154 2128
all 2893
all 2894
all 2895
imp 2896 6
imp 2892 2897
imp 2898 6
imp 2899 6
all 2900
imp 2901 6
imp 2902 6
all 2903
imp 2904 6
imp 2905 6
all 2906
imp 2907 6
imp 2908 6
all 2909
imp 2910 6
imp 2911 6
all 2912
imp 2913 6
= 3 328
imp 2915 6
all 2916
imp 2917 6
imp 2918 641
all 2919
all 2920
all 2921
v n28
= 12 2923
imp 2924 6
all 2925
imp 2926 6
imp 2927 111
all 2928
all 2929
s 2575
* 2931 30
s 2932
= 673 2933
imp 2934 6
all 2935
imp 2936 6
* 2 2933
+ 2938 20
= 10 2939
imp 2940 6
all 2941
imp 2942 6
imp 2943 6
imp 2937 2944
imp 2945 6
imp 2946 6
imp 2930 2947
imp 2948 6
imp 2949 6
imp 70 2950
imp 2951 6
imp 2952 6
all 2953
imp 2954 6
imp 2955 6
all 2956
imp 2957 6
imp 2958 890
imp 2959 6
imp 2960 6
all 2961
imp 2962 6
imp 2963 6
all 2964
imp 2965 6
imp 2966 6
all 2967
imp 2968 6
imp 2969 6
all 2970
imp 2971 6
imp 2972 6
all 2973
imp 2974 6
imp 664 2975
imp 2656 2976
all 2977
all 2978
imp 2958 953
imp 2980 6
imp 2981 6
all 2982
imp 2983 6
imp 2984 6
all 2985
imp 2986 6
imp 2987 6
all 2988
imp 2989 6
imp 2990 6
all 2991
imp 2992 6
imp 2993 6
all 2994
imp 2995 6
imp 926 2996
imp 2656 2997
all 2998
all 2999
= 1835 223
imp 3001 6
all 3002
imp 3003 6
+ 228 258
= 10 3005
imp 3006 6
all 3007
imp 3008 6
imp 3009 6
imp 3004 3010
imp 3011 6
imp 3012 6
imp 217 3013
imp 3014 6
imp 3015 6
imp 70 3016
imp 3017 6
imp 3018 6
all 3019
imp 3020 6
imp 3021 6
all 3022
imp 3023 6
= 1012 328
imp 3025 6
all 3026
imp 3027 6
imp 3028 1868
all 3029
all 3030
all 3031
imp 3032 6
imp 3024 3033
imp 3034 6
imp 3035 6
imp 3000 3036
imp 3037 6
imp 3038 6
imp 2979 3039
imp 3040 6
imp 3041 6
imp 2922 3042
imp 3043 6
imp 3044 6
all 3045
imp 3046 6
imp 3047 6
all 3048
imp 3049 6
imp 3050 6
all 3051
imp 3052 6
imp 3053 6
all 3054
imp 3055 6
imp 2328 2128
all 3057
all 3058
all 3059
imp 3060 6
imp 3056 3061
imp 3062 6
imp 3063 6
all 3064
imp 3065 6
imp 3066 6
all 3067
imp 3068 6
imp 3069 6
all 3070
imp 3071 6
imp 3072 6
all 3073
imp 3074 6
imp 3075 6
all 3076
imp 3077 6
= 3 210
imp 3079 6
all 3080
imp 3081 6
imp 3082 641
all 3083
all 3084
all 3085
v n29
= 12 3087
imp 3088 6
all 3089
imp 3090 6
imp 3091 111
all 3092
all 3093
s 2749
* 3095 30
s 3096
= 673 3097
imp 3098 6
all 3099
imp 3100 6
* 2 3097
+ 3102 20
= 10 3103
imp 3104 6
all 3105
imp 3106 6
imp 3107 6
imp 3101 3108
imp 3109 6
imp 3110 6
imp 3094 3111
imp 3112 6
imp 3113 6
imp 70 3114
imp 3115 6
imp 3116 6
all 3117
imp 3118 6
imp 3119 6
all 3120
imp 3121 6
imp 3122 890
imp 3123 6
imp 3124 6
all 3125
imp 3126 6
imp 3127 6
all 3128
imp 3129 6
imp 3130 6
all 3131
imp 3132 6
imp 3133 6
all 3134
imp 3135 6
imp 3136 6
all 3137
imp 3138 6
imp 664 3139
imp 2829 3140
all 3141
all 3142
imp 3122 953
imp 3144 6
imp 3145 6
all 3146
imp 3147 6
imp 3148 6
all 3149
imp 3150 6
imp 3151 6
all 3152
imp 3153 6
imp 3154 6
all 3155
imp 3156 6
imp 3157 6
all 3158
imp 3159 6
imp 926 3160
imp 2829 3161
all 3162
all 3163
= 1835 1997
imp 3165 6
all 3166
imp 3167 6
+ 2002 258
= 10 3169
imp 3170 6
all 3171
imp 3172 6
imp 3173 6
imp 3168 3174
imp 3175 6
imp 3176 6
imp 1995 3177
imp 3178 6
imp 3179 6
imp 70 3180
imp 3181 6
imp 3182 6
all 3183
imp 3184 6
imp 3185 6
all 3186
imp 3187 6
= 1012 210
imp 3189 6
all 3190
imp 3191 6
imp 3192 1868
all 3193
all 3194
all 3195
imp 3196 6
imp 3188 3197
imp 3198 6
imp 3199 6
imp 3164 3200
imp 3201 6
imp 3202 6
imp 3143 3203
imp 3204 6
imp 3205 6
imp 3086 3206
imp 3207 6
imp 3208 6
all 3209
imp 3210 6
imp 3211 6
all 3212
imp 3213 6
imp 3214 6
all 3215
imp 3216 6
imp 3217 6
all 3218
imp 3219 6
imp 9 2128
all 3221
all 3222
all 3223
imp 3224 6
imp 3220 3225
imp 3226 6
imp 3227 6
all 3228
imp 3229 6
imp 3230 6
all 3231
imp 3232 6
imp 3233 6
all 3234
imp 3235 6
imp 3236 6
all 3237
imp 3238 6
imp 3239 6
all 3240
imp 3241 6
= 3 1988
imp 3243 6
all 3244
imp 3245 6
imp 3246 641
all 3247
all 3248
all 3249
v n30
= 12 3251
imp 3252 6
all 3253
imp 3254 6
imp 3255 111
all 3256
all 3257
s 2923
* 3259 30
s 3260
= 673 3261
imp 3262 6
all 3263
imp 3264 6
* 2 3261
+ 3266 20
= 10 3267
imp 3268 6
all 3269
imp 3270 6
imp 3271 6
imp 3265 3272
imp 3273 6
imp 3274 6
imp 3258 3275
imp 3276 6
imp 3277 6
imp 70 3278
imp 3279 6
imp 3280 6
all 3281
imp 3282 6
imp 3283 6
all 3284
imp 3285 6
imp 3286 890
imp 3287 6
imp 3288 6
all 3289
imp 3290 6
imp 3291 6
all 3292
imp 3293 6
imp 3294 6
all 3295
imp 3296 6
imp 3297 6
all 3298
imp 3299 6
imp 3300 6
all 3301
imp 3302 6
imp 664 3303
imp 214 3304
all 3305
all 3306
imp 3286 953
imp 3308 6
imp 3309 6
all 3310
imp 3311 6
imp 3312 6
all 3313
imp 3314 6
imp 3315 6
all 3316
imp 3317 6
imp 3318 6
all 3319
imp 3320 6
imp 3321 6
all 3322
imp 3323 6
imp 926 3324
imp 214 3325
all 3326
all 3327
= 1835 2168
imp 3329 6
all 3330
imp 3331 6
+ 2173 258
= 10 3333
imp 3334 6
all 3335
imp 3336 6
imp 3337 6
imp 3332 3338
imp 3339 6
imp 3340 6
imp 2165 3341
imp 3342 6
imp 3343 6
imp 70 3344
imp 3345 6
imp 3346 6
all 3347
imp 3348 6
imp 3349 6
all 3350
imp 3351 6
= 1012 1988
imp 3353 6
all 3354
imp 3355 6
imp 3356 1868
all 3357
all 3358
all 3359
imp 3360 6
imp 3352 3361
imp 3362 6
imp 3363 6
imp 3328 3364
imp 3365 6
imp 3366 6
imp 3307 3367
imp 3368 6
imp 3369 6
imp 3250 3370
imp 3371 6
imp 3372 6
all 3373
imp 3374 6
imp 3375 6
all 3376
imp 3377 6
imp 3378 6
all 3379
imp 3380 6
imp 3381 6
all 3382
imp 3383 6
imp 2570 2128
all 3385
all 3386
all 3387
imp 3388 6
imp 3384 3389
imp 3390 6
imp 3391 6
all 3392
imp 3393 6
imp 3394 6
all 3395
imp 3396 6
imp 3397 6
all 3398
imp 3399 6
imp 3400 6
all 3401
imp 3402 6
imp 3403 6
all 3404
imp 3405 6
+ 221 2
= 3407 1997
imp 3408 6
all 3409
imp 3410 6
+ 2002 220
= 10 3412
imp 3413 6
all 3414
imp 3415 6
imp 3416 6
imp 3411 3417
imp 3418 6
imp 3419 6
imp 1995 3420
imp 3421 6
imp 3422 6
imp 70 3423
imp 3424 6
imp 3425 6
all 3426
imp 3427 6
imp 3428 6
all 3429
imp 3430 6
* 10 220
+ 2 3432
= 30 3433
imp 1243 3434
imp 1183 3435
imp 3192 3436
all 3437
all 3438
all 3439
imp 3440 6
imp 3431 3441
imp 3442 6
imp 3443 6
imp 3164 3444
imp 3445 6
imp 3446 6
imp 3143 3447
imp 3448 6
imp 3449 6
imp 3086 3450
imp 3451 6
imp 3452 6
all 3453
imp 3454 6
imp 3455 6
all 3456
imp 3457 6
imp 3458 6
all 3459
imp 3460 6
imp 3461 6
all 3462
imp 3463 6
imp 3464 3225
imp 3465 6
imp 3466 6
all 3467
imp 3468 6
imp 3469 6
all 3470
imp 3471 6
imp 3472 6
all 3473
imp 3474 6
imp 3475 6
all 3476
imp 3477 6
spec 3404 117 1977
= 249 657
imp 3480 6
all 3481
imp 3482 6
imp 3483 6
imp 655 3484
imp 3485 6
imp 3486 2975
imp 2656 3487
all 3488
all 3489
+ 2833 2
= 3491 223
imp 3492 6
all 3493
imp 3494 6
+ 228 975
= 10 3496
imp 3497 6
all 3498
imp 3499 6
imp 3500 6
imp 3495 3501
imp 3502 6
imp 3503 6
imp 217 3504
imp 3505 6
imp 3506 6
imp 70 3507
imp 3508 6
imp 3509 6
all 3510
imp 3511 6
imp 3512 6
all 3513
imp 3514 6
= 210 1043
imp 3516 6
all 3517
imp 3518 6
imp 3519 6
imp 1041 3520
imp 3521 6
imp 3522 1150
imp 3523 6
imp 3524 6
all 3525
imp 3526 6
imp 3527 6
all 3528
imp 3529 6
imp 3530 528
imp 3531 6
imp 3532 6
imp 193 3533
imp 3534 6
imp 3535 6
all 3536
imp 3537 6
imp 3538 6
all 3539
imp 3540 6
imp 1035 3541
all 3542
imp 3543 6
imp 1031 3544
imp 3545 6
imp 3546 6
imp 159 3547
imp 3548 6
imp 3549 6
all 3550
imp 3551 6
imp 3552 6
all 3553
imp 3554 6
* 10 975
+ 2 3556
= 30 3557
imp 1243 3558
imp 3555 3559
imp 3028 3560
all 3561
all 3562
all 3563
imp 3564 6
imp 3515 3565
imp 3566 6
imp 3567 6
imp 3000 3568
imp 3569 6
imp 3570 6
imp 3490 3571
imp 3572 6
imp 3573 6
imp 2922 3574
imp 3575 6
imp 3576 6
all 3577
imp 3578 6
imp 3579 6
all 3580
imp 3581 6
imp 3582 6
all 3583
imp 3584 6
imp 3585 6
all 3586
imp 3587 6
= 71 22
imp 3589 6
all 3590
imp 3591 6
imp 3592 6
imp 19 3593
imp 3594 6
imp 3595 2125
imp 1698 3596
imp 1693 3597
imp 2328 3598
all 3599
all 3600
all 3601
imp 3602 6
imp 3588 3603
imp 3604 6
imp 3605 6
all 3606
imp 3607 6
imp 3608 6
all 3609
imp 3610 6
imp 3611 6
all 3612
imp 3613 6
spec 3476 0 1977
* 11 258
s 3616
= 32 3617
imp 3618 6
all 3619
imp 3620 6
* 2 3617
+ 3622 30
= 326 3623
imp 3624 6
all 3625
imp 3626 6
imp 3627 6
imp 3621 3628
imp 3629 6
imp 3630 2800
imp 979 3631
all 3632
all 3633
+ 312 2
= 3635 2835
imp 3636 6
all 3637
imp 3638 6
+ 2840 4
= 10 3640
imp 3641 6
all 3642
imp 3643 6
imp 3644 6
imp 3639 3645
imp 3646 6
imp 3647 6
imp 2832 3648
imp 3649 6
imp 3650 6
imp 70 3651
imp 3652 6
imp 3653 6
all 3654
imp 3655 6
imp 3656 6
all 3657
imp 3658 6
* 10 4
+ 2 3660
= 30 3661
imp 1243 3662
imp 1488 3663
imp 2864 3664
all 3665
all 3666
all 3667
imp 3668 6
imp 3659 3669
imp 3670 6
imp 3671 6
imp 2825 3672
imp 3673 6
imp 3674 6
imp 3634 3675
imp 3676 6
imp 3677 6
imp 2748 3678
imp 3679 6
imp 3680 6
all 3681
imp 3682 6
imp 3683 6
all 3684
imp 3685 6
imp 3686 6
all 3687
imp 3688 6
imp 3689 6
all 3690
imp 3691 6
* 1 117
s 3693
= 12 3694
imp 3695 6
all 3696
imp 3697 6
* 2 3694
+ 3699 10
= 177 3700
imp 3701 6
all 3702
imp 3703 6
imp 3704 6
imp 3698 3705
imp 3706 6
imp 3707 2125
imp 1698 3708
imp 1693 3709
imp 2154 3710
all 3711
all 3712
all 3713
imp 3714 6
imp 3692 3715
imp 3716 6
imp 3717 6
all 3718
imp 3719 6
imp 3720 6
all 3721
imp 3722 6
spec 3612 10 1977
* 11 71
s 3725
= 32 3726
imp 3727 6
all 3728
imp 3729 6
* 2 3726
+ 3731 30
= 258 3732
imp 3733 6
all 3734
imp 3735 6
imp 3736 6
imp 3730 3737
imp 3738 6
imp 3739 2627
imp 373 3740
all 3741
all 3742
= 177 919
imp 3744 6
all 3745
imp 3746 6
imp 3747 6
imp 917 3748
imp 3749 6
imp 3750 2648
imp 373 3751
all 3752
all 3753
+ 984 2
= 3755 2661
imp 3756 6
all 3757
imp 3758 6
+ 2666 194
= 10 3760
imp 3761 6
all 3762
imp 3763 6
imp 3764 6
imp 3759 3765
imp 3766 6
imp 3767 6
imp 2659 3768
imp 3769 6
imp 3770 6
imp 70 3771
imp 3772 6
imp 3773 6
all 3774
imp 3775 6
imp 3776 6
all 3777
imp 3778 6
* 115 975
s 3780
= 12 3781
imp 3782 6
all 3783
imp 3784 6
* 2 3781
+ 3786 10
= 220 3787
imp 3788 6
all 3789
imp 3790 6
imp 3791 6
imp 3785 3792
imp 3793 6
imp 3794 1150
imp 3795 6
imp 3796 6
all 3797
imp 3798 6
imp 3799 6
all 3800
imp 3801 6
imp 3802 528
imp 3803 6
imp 3804 6
imp 193 3805
imp 3806 6
imp 3807 6
all 3808
imp 3809 6
imp 3810 6
all 3811
imp 3812 6
imp 1035 3813
all 3814
imp 3815 6
imp 1031 3816
imp 3817 6
imp 3818 6
imp 159 3819
imp 3820 6
imp 3821 6
all 3822
imp 3823 6
imp 3824 6
all 3825
imp 3826 6
= 4 1203
imp 3828 6
all 3829
imp 3830 6
imp 3831 6
imp 1201 3832
imp 3833 6
imp 3834 1150
imp 3835 6
imp 3836 6
all 3837
imp 3838 6
imp 3839 6
all 3840
imp 3841 6
imp 3842 528
imp 3843 6
imp 3844 6
imp 193 3845
imp 3846 6
imp 3847 6
all 3848
imp 3849 6
imp 3850 6
all 3851
imp 3852 6
imp 1035 3853
all 3854
imp 3855 6
imp 1195 3856
imp 3857 6
imp 3858 6
imp 159 3859
imp 3860 6
imp 3861 6
all 3862
imp 3863 6
imp 3864 6
all 3865
imp 3866 6
* 10 194
+ 2 3868
= 30 3869
imp 3867 3870
imp 3827 3871
imp 2690 3872
all 3873
all 3874
all 3875
imp 3876 6
imp 3779 3877
imp 3878 6
imp 3879 6
imp 3754 3880
imp 3881 6
imp 3882 6
imp 3743 3883
imp 3884 6
imp 3885 6
imp 2574 3886
imp 3887 6
imp 3888 6
all 3889
imp 3890 6
imp 3891 6
all 3892
imp 3893 6
imp 3894 6
all 3895
imp 3896 6
imp 3897 6
all 3898
imp 3899 6
* 1 20
s 3901
= 12 3902
imp 3903 6
all 3904
imp 3905 6
* 2 3902
+ 3907 10
= 117 3908
imp 3909 6
all 3910
imp 3911 6
imp 3912 6
imp 3906 3913
imp 3914 6
= 13 42
imp 3916 6
all 3917
imp 3918 6
imp 3919 6
imp 39 3920
imp 3921 6
imp 3922 1388
imp 3915 3923
imp 1698 3924
imp 1693 3925
imp 1983 3926
all 3927
all 3928
all 3929
imp 3930 6
imp 3900 3931
imp 3932 6
imp 3933 6
all 3934
imp 3935 6
spec 3721 30 1977
imp 1276 2549
imp 3938 6
spec 3934 2 1977
mp 1276 1977 1977
= 161 566
imp 3942 6
all 3943
imp 3944 6
= 55 33
imp 3946 6
all 3947
imp 3948 6
= 3 1282
imp 3950 6
all 3951
imp 3952 6
+ 1287 0
= 117 3954
imp 3955 6
all 3956
imp 3957 6
imp 3958 6
imp 3953 3959
imp 3960 6
imp 1310 1319
imp 3961 3962
imp 1318 3963
imp 3949 3964
imp 3945 3965
imp 3945 3966
= 116 377
imp 3968 6
all 3969
imp 3970 6
= 55 40
imp 3972 6
all 3973
imp 3974 6
= 40 1311
imp 3976 6
all 3977
imp 3978 6
imp 3979 6
* 115 117
s 3981
= 12 3982
imp 3983 6
all 3984
imp 3985 6
* 2 3982
+ 3987 10
= 177 3988
imp 3989 6
all 3990
imp 3991 6
imp 3992 6
imp 3986 3993
imp 3994 6
* 115 13
s 3996
= 32 3997
imp 3998 6
all 3999
imp 4000 6
* 2 3997
+ 4002 30
= 20 4003
imp 4004 6
all 4005
imp 4006 6
imp 4007 6
imp 4001 4008
imp 4009 6
imp 4010 1388
imp 3995 4011
imp 3980 4012
imp 3975 4013
imp 3971 4014
imp 3971 4015
all 4016
* 1 177
s 4018
= 12 4019
imp 4020 6
all 4021
imp 4022 6
* 2 4019
+ 4024 10
= 71 4025
imp 4026 6
all 4027
imp 4028 6
imp 4029 6
imp 4023 4030
imp 4031 6
= 32 3902
imp 4033 6
all 4034
imp 4035 6
+ 3907 30
= 117 4037
imp 4038 6
all 4039
imp 4040 6
imp 4041 6
imp 4036 4042
imp 4043 6
imp 4044 1388
imp 4032 4045
imp 1698 4046
imp 1693 4047
imp 2328 4048
imp 2328 4049
all 4050
all 4051
* 1 71
s 4053
= 12 4054
imp 4055 6
all 4056
imp 4057 6
* 2 4054
+ 4059 10
= 258 4060
imp 4061 6
all 4062
imp 4063 6
imp 4064 6
imp 4058 4065
imp 4066 6
= 32 3694
imp 4068 6
all 4069
imp 4070 6
+ 3699 30
= 177 4072
imp 4073 6
all 4074
imp 4075 6
imp 4076 6
imp 4071 4077
imp 4078 6
imp 4079 1388
imp 4067 4080
imp 1698 4081
imp 1693 4082
imp 9 4083
imp 1685 4084
all 4085
all 4086
all 4087
* 160 117
s 4089
= 12 4090
imp 4091 6
all 4092
imp 4093 6
* 2 4090
+ 4095 10
= 177 4096
imp 4097 6
all 4098
imp 4099 6
imp 4100 6
imp 4094 4101
imp 4102 6
* 160 71
s 4104
= 32 4105
imp 4106 6
all 4107
imp 4108 6
* 2 4105
+ 4110 30
= 258 4111
imp 4112 6
all 4113
imp 4114 6
imp 4115 6
imp 4109 4116
imp 4117 6
imp 4118 1324
imp 4119 6
imp 4120 6
imp 4103 4121
imp 4122 6
imp 4123 6
all 4124
imp 4125 6
imp 4126 6
all 4127
imp 4128 6
imp 3739 4129
imp 775 4130
all 4131
all 4132
* 11 326
s 4134
= 32 4135
imp 4136 6
all 4137
imp 4138 6
* 2 4135
+ 4140 30
= 249 4141
imp 4142 6
all 4143
imp 4144 6
imp 4145 6
imp 4139 4146
imp 4147 6
= 12 4105
imp 4149 6
all 4150
imp 4151 6
+ 4110 10
= 258 4153
imp 4154 6
all 4155
imp 4156 6
imp 4157 6
imp 4152 4158
imp 4159 6
= 32 4090
imp 4161 6
all 4162
imp 4163 6
+ 4095 30
= 177 4165
imp 4166 6
all 4167
imp 4168 6
imp 4169 6
imp 4164 4170
imp 4171 6
imp 4172 1324
imp 4173 6
imp 4174 6
imp 4160 4175
imp 4176 6
imp 4177 6
all 4178
imp 4179 6
imp 4180 6
all 4181
imp 4182 6
imp 4148 4183
imp 775 4184
all 4185
all 4186
* 115 328
s 4188
= 12 4189
imp 4190 6
all 4191
imp 4192 6
* 2 4189
+ 4194 10
= 210 4195
imp 4196 6
all 4197
imp 4198 6
imp 4199 6
imp 4193 4200
imp 4201 6
imp 4202 1150
imp 4203 6
imp 4204 6
all 4205
imp 4206 6
imp 4207 6
all 4208
imp 4209 6
imp 4210 528
imp 4211 6
imp 4212 6
imp 193 4213
imp 4214 6
imp 4215 6
all 4216
imp 4217 6
imp 4218 6
all 4219
imp 4220 6
imp 1035 4221
all 4222
imp 4223 6
imp 1031 4224
imp 4225 6
imp 4226 6
imp 159 4227
imp 4228 6
imp 4229 6
all 4230
imp 4231 6
imp 4232 6
all 4233
imp 4234 6
imp 1195 3816
imp 4236 6
imp 4237 6
imp 159 4238
imp 4239 6
imp 4240 6
all 4241
imp 4242 6
imp 4243 6
all 4244
imp 4245 6
+ 2 566
= 30 4247
imp 1383 4248
imp 4249 1390
imp 4250 6
imp 4246 4251
imp 4235 4252
imp 2438 4253
all 4254
all 4255
all 4256
imp 209 1150
imp 4258 6
imp 4259 6
all 4260
imp 4261 6
imp 4262 6
all 4263
imp 4264 6
imp 4265 528
imp 4266 6
imp 4267 6
imp 193 4268
imp 4269 6
imp 4270 6
all 4271
imp 4272 6
imp 4273 6
all 4274
imp 4275 6
imp 1035 4276
all 4277
imp 4278 6
imp 1031 4279
imp 4280 6
imp 4281 6
imp 159 4282
imp 4283 6
imp 4284 6
all 4285
imp 4286 6
imp 4287 6
all 4288
imp 4289 6
imp 581 1150
imp 4291 6
imp 4292 6
all 4293
imp 4294 6
imp 4295 6
all 4296
imp 4297 6
imp 4298 528
imp 4299 6
imp 4300 6
imp 193 4301
imp 4302 6
imp 4303 6
all 4304
imp 4305 6
imp 4306 6
all 4307
imp 4308 6
imp 1035 4309
all 4310
imp 4311 6
imp 1195 4312
imp 4313 6
imp 4314 6
imp 159 4315
imp 4316 6
imp 4317 6
all 4318
imp 4319 6
imp 4320 6
all 4321
imp 4322 6
* 10 566
+ 2 4324
= 30 4325
imp 4323 4326
imp 4290 4327
imp 2438 4328
all 4329
all 4330
all 4331
imp 1243 1502
imp 1183 4333
imp 1016 4334
all 4335
all 4336
all 4337
* 115 210
s 4339
= 12 4340
imp 4341 6
all 4342
imp 4343 6
* 2 4340
+ 4345 10
= 1988 4346
imp 4347 6
all 4348
imp 4349 6
imp 4350 6
imp 4344 4351
imp 4352 6
imp 4353 1150
imp 4354 6
imp 4355 6
all 4356
imp 4357 6
imp 4358 6
all 4359
imp 4360 6
imp 4361 528
imp 4362 6
imp 4363 6
imp 193 4364
imp 4365 6
imp 4366 6
all 4367
imp 4368 6
imp 4369 6
all 4370
imp 4371 6
imp 1035 4372
all 4373
imp 4374 6
imp 1031 4375
imp 4376 6
imp 4377 6
imp 159 4378
imp 4379 6
imp 4380 6
all 4381
imp 4382 6
imp 4383 6
all 4384
imp 4385 6
imp 1195 1477
imp 4387 6
imp 4388 6
imp 159 4389
imp 4390 6
imp 4391 6
all 4392
imp 4393 6
imp 4394 6
all 4395
imp 4396 6
imp 4397 1572
imp 4386 4398
imp 1016 4399
all 4400
all 4401
all 4402
* 11 249
s 4404
= 32 4405
imp 4406 6
all 4407
imp 4408 6
* 2 4405
+ 4410 30
= 566 4411
imp 4412 6
all 4413
imp 4414 6
imp 4415 6
imp 4409 4416
imp 4417 6
* 160 177
s 4419
= 32 4420
imp 4421 6
all 4422
imp 4423 6
* 2 4420
+ 4425 30
= 71 4426
imp 4427 6
all 4428
imp 4429 6
imp 4430 6
imp 4424 4431
imp 4432 6
imp 4433 1324
imp 4434 6
imp 4435 6
imp 1654 4436
imp 4437 6
imp 4438 6
all 4439
imp 4440 6
imp 4441 6
all 4442
imp 4443 6
imp 4418 4444
imp 649 4445
all 4446
all 4447
= 12 4420
imp 4449 6
all 4450
imp 4451 6
+ 4425 10
= 71 4453
imp 4454 6
all 4455
imp 4456 6
imp 4457 6
imp 4452 4458
imp 4459 6
imp 4460 1615
imp 4461 6
imp 4462 6
all 4463
imp 4464 6
imp 4465 6
all 4466
imp 4467 6
imp 3630 4468
imp 649 4469
all 4470
all 4471
= 12 1715
imp 4473 6
all 4474
imp 4475 6
+ 1720 10
= 326 4477
imp 4478 6
all 4479
imp 4480 6
imp 4481 6
imp 4476 4482
imp 4483 6
= 32 4019
imp 4485 6
all 4486
imp 4487 6
+ 4024 30
= 71 4489
imp 4490 6
all 4491
imp 4492 6
imp 4493 6
imp 4488 4494
imp 4495 6
imp 4496 1388
imp 4484 4497
imp 1698 4498
imp 1693 4499
imp 2570 4500
imp 1685 4501
all 4502
all 4503
all 4504
all 4505
imp 4472 4506
imp 4448 4507
imp 4403 4508
imp 4338 4509
imp 1195 4279
imp 4511 6
imp 4512 6
imp 159 4513
imp 4514 6
imp 4515 6
all 4516
imp 4517 6
imp 4518 6
all 4519
imp 4520 6
imp 4521 1502
imp 3827 4522
imp 1440 4523
all 4524
all 4525
all 4526
* 115 1988
s 4528
= 12 4529
imp 4530 6
all 4531
imp 4532 6
* 2 4529
+ 4534 10
= 340 4535
imp 4536 6
all 4537
imp 4538 6
imp 4539 6
imp 4533 4540
imp 4541 6
imp 4542 1150
imp 4543 6
imp 4544 6
all 4545
imp 4546 6
imp 4547 6
all 4548
imp 4549 6
imp 4550 528
imp 4551 6
imp 4552 6
imp 193 4553
imp 4554 6
imp 4555 6
all 4556
imp 4557 6
imp 4558 6
all 4559
imp 4560 6
imp 1035 4561
all 4562
imp 4563 6
imp 1031 4564
imp 4565 6
imp 4566 6
imp 159 4567
imp 4568 6
imp 4569 6
all 4570
imp 4571 6
imp 4572 6
all 4573
imp 4574 6
imp 1195 4224
imp 4576 6
imp 4577 6
imp 159 4578
imp 4579 6
imp 4580 6
all 4581
imp 4582 6
imp 4583 6
all 4584
imp 4585 6
imp 4586 1572
imp 4575 4587
imp 1440 4588
all 4589
all 4590
all 4591
* 11 566
s 4593
= 32 4594
imp 4595 6
all 4596
imp 4597 6
* 2 4594
+ 4599 30
= 377 4600
imp 4601 6
all 4602
imp 4603 6
imp 4604 6
imp 4598 4605
imp 4606 6
* 160 326
s 4608
= 12 4609
imp 4610 6
all 4611
imp 4612 6
* 2 4609
+ 4614 10
= 249 4615
imp 4616 6
all 4617
imp 4618 6
imp 4619 6
imp 4613 4620
imp 4621 6
imp 4622 4121
imp 4623 6
imp 4624 6
all 4625
imp 4626 6
imp 4627 6
all 4628
imp 4629 6
imp 4607 4630
imp 1582 4631
all 4632
all 4633
= 32 4609
imp 4635 6
all 4636
imp 4637 6
+ 4614 30
= 249 4639
imp 4640 6
all 4641
imp 4642 6
imp 4643 6
imp 4638 4644
imp 4645 6
imp 4646 1324
imp 4647 6
imp 4648 6
imp 4160 4649
imp 4650 6
imp 4651 6
all 4652
imp 4653 6
imp 4654 6
all 4655
imp 4656 6
imp 4148 4657
imp 1582 4658
all 4659
all 4660
* 1 326
s 4662
= 12 4663
imp 4664 6
all 4665
imp 4666 6
* 2 4663
+ 4668 10
= 249 4669
imp 4670 6
all 4671
imp 4672 6
imp 4673 6
imp 4667 4674
imp 4675 6
= 32 4054
imp 4677 6
all 4678
imp 4679 6
+ 4059 30
= 258 4681
imp 4682 6
all 4683
imp 4684 6
imp 4685 6
imp 4680 4686
imp 4687 6
imp 4688 1388
imp 4676 4689
imp 1698 4690
imp 1693 4691
imp 1689 4692
imp 1685 4693
all 4694
all 4695
all 4696
all 4697
imp 4661 4698
imp 4634 4699
imp 4592 4700
imp 4527 4701
all 4702
* 115 340
s 4704
= 12 4705
imp 4706 6
all 4707
imp 4708 6
* 2 4705
+ 4710 10
= 2333 4711
imp 4712 6
all 4713
imp 4714 6
imp 4715 6
imp 4709 4716
imp 4717 6
imp 4718 1150
imp 4719 6
imp 4720 6
all 4721
imp 4722 6
imp 4723 6
all 4724
imp 4725 6
imp 4726 528
imp 4727 6
imp 4728 6
imp 193 4729
imp 4730 6
imp 4731 6
all 4732
imp 4733 6
imp 4734 6
all 4735
imp 4736 6
imp 1035 4737
all 4738
imp 4739 6
imp 1031 4740
imp 4741 6
imp 4742 6
imp 159 4743
imp 4744 6
imp 4745 6
all 4746
imp 4747 6
imp 4748 6
all 4749
imp 4750 6
= 1988 1527
imp 4752 6
all 4753
imp 4754 6
imp 4755 6
imp 1525 4756
imp 4757 6
imp 4758 1150
imp 4759 6
imp 4760 6
all 4761
imp 4762 6
imp 4763 6
all 4764
imp 4765 6
imp 4766 528
imp 4767 6
imp 4768 6
imp 193 4769
imp 4770 6
imp 4771 6
all 4772
imp 4773 6
imp 4774 6
all 4775
imp 4776 6
imp 1035 4777
all 4778
imp 4779 6
imp 1195 4780
imp 4781 6
imp 4782 6
imp 159 4783
imp 4784 6
imp 4785 6
all 4786
imp 4787 6
imp 4788 6
all 4789
imp 4790 6
imp 4791 1572
imp 4751 4792
imp 1440 4793
all 4794
all 4795
all 4796
* 11 377
s 4798
= 32 4799
imp 4800 6
all 4801
imp 4802 6
* 2 4799
+ 4804 30
= 194 4805
imp 4806 6
all 4807
imp 4808 6
imp 4809 6
imp 4803 4810
imp 4811 6
imp 4812 1623
imp 1582 4813
all 4814
all 4815
= 566 1635
imp 4817 6
all 4818
imp 4819 6
imp 4820 6
imp 1633 4821
imp 4822 6
imp 4823 1677
imp 1582 4824
all 4825
all 4826
imp 4827 1738
imp 4816 4828
imp 4797 4829
imp 1508 4830
all 4831
all 4832
imp 4246 1502
imp 4235 4834
imp 1440 4835
all 4836
all 4837
all 4838
* 115 2333
s 4840
= 12 4841
imp 4842 6
all 4843
imp 4844 6
* 2 4841
+ 4846 10
= 331 4847
imp 4848 6
all 4849
imp 4850 6
imp 4851 6
imp 4845 4852
imp 4853 6
imp 4854 1150
imp 4855 6
imp 4856 6
all 4857
imp 4858 6
imp 4859 6
all 4860
imp 4861 6
imp 4862 528
imp 4863 6
imp 4864 6
imp 193 4865
imp 4866 6
imp 4867 6
all 4868
imp 4869 6
imp 4870 6
all 4871
imp 4872 6
imp 1035 4873
all 4874
imp 4875 6
imp 1031 4876
imp 4877 6
imp 4878 6
imp 159 4879
imp 4880 6
imp 4881 6
all 4882
imp 4883 6
imp 4884 6
all 4885
imp 4886 6
imp 4887 1573
imp 1440 4888
all 4889
all 4890
all 4891
* 11 194
s 4893
= 32 4894
imp 4895 6
all 4896
imp 4897 6
* 2 4894
+ 4899 30
= 4 4900
imp 4901 6
all 4902
imp 4903 6
imp 4904 6
imp 4898 4905
imp 4906 6
* 160 566
s 4908
= 12 4909
imp 4910 6
all 4911
imp 4912 6
* 2 4909
+ 4914 10
= 377 4915
imp 4916 6
all 4917
imp 4918 6
imp 4919 6
imp 4913 4920
imp 4921 6
imp 4922 4649
imp 4923 6
imp 4924 6
all 4925
imp 4926 6
imp 4927 6
all 4928
imp 4929 6
imp 4907 4930
imp 1582 4931
all 4932
all 4933
= 32 4909
imp 4935 6
all 4936
imp 4937 6
+ 4914 30
= 377 4939
imp 4940 6
all 4941
imp 4942 6
imp 4943 6
imp 4938 4944
imp 4945 6
imp 4946 1324
imp 4947 6
imp 4948 6
imp 4622 4949
imp 4950 6
imp 4951 6
all 4952
imp 4953 6
imp 4954 6
all 4955
imp 4956 6
imp 1642 4957
imp 1582 4958
all 4959
all 4960
* 1 566
s 4962
= 12 4963
imp 4964 6
all 4965
imp 4966 6
* 2 4963
+ 4968 10
= 377 4969
imp 4970 6
all 4971
imp 4972 6
imp 4973 6
imp 4967 4974
imp 4975 6
= 32 4663
imp 4977 6
all 4978
imp 4979 6
+ 4668 30
= 249 4981
imp 4982 6
all 4983
imp 4984 6
imp 4985 6
imp 4980 4986
imp 4987 6
imp 4988 1388
imp 4976 4989
imp 1698 4990
imp 1693 4991
imp 1689 4992
imp 1685 4993
all 4994
all 4995
all 4996
all 4997
imp 4961 4998
imp 4934 4999
imp 4892 5000
imp 4839 5001
all 5002
all 5003
all 5004
imp 4397 1502
imp 4386 5006
imp 1440 5007
all 5008
all 5009
all 5010
= 2575 1203
imp 5012 6
all 5013
imp 5014 6
imp 5015 6
imp 1201 5016
imp 5017 6
imp 5018 1150
imp 5019 6
imp 5020 6
all 5021
imp 5022 6
imp 5023 6
all 5024
imp 5025 6
imp 5026 528
imp 5027 6
imp 5028 6
imp 193 5029
imp 5030 6
imp 5031 6
all 5032
imp 5033 6
imp 5034 6
all 5035
imp 5036 6
imp 1035 5037
all 5038
imp 5039 6
imp 1031 5040
imp 5041 6
imp 5042 6
imp 159 5043
imp 5044 6
imp 5045 6
all 5046
imp 5047 6
imp 5048 6
all 5049
imp 5050 6
imp 5051 1573
imp 1440 5052
all 5053
all 5054
all 5055
= 975 919
imp 5057 6
all 5058
imp 5059 6
imp 5060 6
imp 917 5061
imp 5062 6
* 160 377
s 5064
= 12 5065
imp 5066 6
all 5067
imp 5068 6
* 2 5065
+ 5070 10
= 194 5071
imp 5072 6
all 5073
imp 5074 6
imp 5075 6
imp 5069 5076
imp 5077 6
imp 5078 1669
imp 5079 6
imp 5080 6
all 5081
imp 5082 6
imp 5083 6
all 5084
imp 5085 6
imp 5063 5086
imp 1582 5087
all 5088
all 5089
= 32 5065
imp 5091 6
all 5092
imp 5093 6
+ 5070 30
= 194 5095
imp 5096 6
all 5097
imp 5098 6
imp 5099 6
imp 5094 5100
imp 5101 6
imp 5102 1324
imp 5103 6
imp 5104 6
imp 1597 5105
imp 5106 6
imp 5107 6
all 5108
imp 5109 6
imp 5110 6
all 5111
imp 5112 6
imp 1642 5113
imp 1582 5114
all 5115
all 5116
* 1 377
s 5118
= 12 5119
imp 5120 6
all 5121
imp 5122 6
* 2 5119
+ 5124 10
= 194 5125
imp 5126 6
all 5127
imp 5128 6
imp 5129 6
imp 5123 5130
imp 5131 6
= 32 1700
imp 5133 6
all 5134
imp 5135 6
+ 1705 30
= 566 5137
imp 5138 6
all 5139
imp 5140 6
imp 5141 6
imp 5136 5142
imp 5143 6
imp 5144 1388
imp 5132 5145
imp 1698 5146
imp 1693 5147
imp 1689 5148
imp 1685 5149
all 5150
all 5151
all 5152
all 5153
imp 5117 5154
imp 5090 5155
imp 5056 5156
imp 5011 5157
all 5158
all 5159
all 5160
all 5161
imp 4586 1502
imp 4575 5163
imp 1440 5164
all 5165
all 5166
all 5167
* 160 194
s 5169
= 12 5170
imp 5171 6
all 5172
imp 5173 6
* 2 5170
+ 5175 10
= 4 5176
imp 5177 6
all 5178
imp 5179 6
imp 5180 6
imp 5174 5181
imp 5182 6
imp 5183 4949
imp 5184 6
imp 5185 6
all 5186
imp 5187 6
imp 5188 6
all 5189
imp 5190 6
imp 926 5191
imp 1582 5192
all 5193
all 5194
= 32 5170
imp 5196 6
all 5197
imp 5198 6
+ 5175 30
= 4 5200
imp 5201 6
all 5202
imp 5203 6
imp 5204 6
imp 5199 5205
imp 5206 6
imp 5207 1324
imp 5208 6
imp 5209 6
imp 4922 5210
imp 5211 6
imp 5212 6
all 5213
imp 5214 6
imp 5215 6
all 5216
imp 5217 6
imp 1642 5218
imp 1582 5219
all 5220
all 5221
* 1 194
s 5223
= 12 5224
imp 5225 6
all 5226
imp 5227 6
* 2 5224
+ 5229 10
= 4 5230
imp 5231 6
all 5232
imp 5233 6
imp 5234 6
imp 5228 5235
imp 5236 6
= 32 4963
imp 5238 6
all 5239
imp 5240 6
+ 4968 30
= 377 5242
imp 5243 6
all 5244
imp 5245 6
imp 5246 6
imp 5241 5247
imp 5248 6
imp 5249 1388
imp 5237 5250
imp 1698 5251
imp 1693 5252
imp 1689 5253
imp 1685 5254
all 5255
all 5256
all 5257
all 5258
imp 5222 5259
imp 5195 5260
imp 1578 5261
imp 5168 5262
all 5263
all 5264
all 5265
all 5266
all 5267
= 1988 1043
imp 5269 6
all 5270
imp 5271 6
imp 5272 6
imp 1041 5273
imp 5274 6
imp 5275 1150
imp 5276 6
imp 5277 6
all 5278
imp 5279 6
imp 5280 6
all 5281
imp 5282 6
imp 5283 528
imp 5284 6
imp 5285 6
imp 193 5286
imp 5287 6
imp 5288 6
all 5289
imp 5290 6
imp 5291 6
all 5292
imp 5293 6
imp 1035 5294
all 5295
imp 5296 6
imp 1195 5297
imp 5298 6
imp 5299 6
imp 159 5300
imp 5301 6
imp 5302 6
all 5303
imp 5304 6
imp 5305 6
all 5306
imp 5307 6
imp 5308 1502
imp 4751 5309
imp 1440 5310
all 5311
all 5312
all 5313
* 160 4
s 5315
= 12 5316
imp 5317 6
all 5318
imp 5319 6
* 2 5316
+ 5321 10
= 975 5322
imp 5323 6
all 5324
imp 5325 6
imp 5326 6
imp 5320 5327
imp 5328 6
= 194 1605
imp 5330 6
all 5331
imp 5332 6
imp 5333 6
imp 1603 5334
imp 5335 6
imp 5336 1324
imp 5337 6
imp 5338 6
imp 5329 5339
imp 5340 6
imp 5341 6
all 5342
imp 5343 6
imp 5344 6
all 5345
imp 5346 6
imp 926 5347
imp 1582 5348
all 5349
all 5350
= 194 1647
imp 5352 6
all 5353
imp 5354 6
imp 5355 6
imp 1646 5356
imp 5357 6
= 32 5316
imp 5359 6
all 5360
imp 5361 6
+ 5321 30
= 975 5363
imp 5364 6
all 5365
imp 5366 6
imp 5367 6
imp 5362 5368
imp 5369 6
imp 5370 1324
imp 5371 6
imp 5372 6
imp 5358 5373
imp 5374 6
imp 5375 6
all 5376
imp 5377 6
imp 5378 6
all 5379
imp 5380 6
imp 1642 5381
imp 1582 5382
all 5383
all 5384
* 1 4
s 5386
= 12 5387
imp 5388 6
all 5389
imp 5390 6
* 2 5387
+ 5392 10
= 975 5393
imp 5394 6
all 5395
imp 5396 6
imp 5397 6
imp 5391 5398
imp 5399 6
= 194 1721
imp 5401 6
all 5402
imp 5403 6
imp 5404 6
imp 1719 5405
imp 5406 6
imp 5407 1388
imp 5400 5408
imp 1698 5409
imp 1693 5410
imp 1689 5411
imp 1685 5412
all 5413
all 5414
all 5415
all 5416
imp 5385 5417
imp 5351 5418
imp 1578 5419
imp 5314 5420
all 5421
all 5422
all 5423
all 5424
all 5425
all 5426
imp 4887 1503
imp 1440 5428
all 5429
all 5430
all 5431
* 160 975
s 5433
= 12 5434
imp 5435 6
all 5436
imp 5437 6
* 2 5434
+ 5439 10
= 220 5440
imp 5441 6
all 5442
imp 5443 6
imp 5444 6
imp 5438 5445
imp 5446 6
imp 5447 1615
imp 5448 6
imp 5449 6
all 5450
imp 5451 6
imp 5452 6
all 5453
imp 5454 6
imp 926 5455
imp 1582 5456
all 5457
all 5458
= 32 5434
imp 5460 6
all 5461
imp 5462 6
+ 5439 30
= 220 5464
imp 5465 6
all 5466
imp 5467 6
imp 5468 6
imp 5463 5469
imp 5470 6
imp 5471 1324
imp 5472 6
imp 5473 6
imp 1654 5474
imp 5475 6
imp 5476 6
all 5477
imp 5478 6
imp 5479 6
all 5480
imp 5481 6
imp 1642 5482
imp 1582 5483
all 5484
all 5485
* 1 975
s 5487
= 12 5488
imp 5489 6
all 5490
imp 5491 6
* 2 5488
+ 5493 10
= 220 5494
imp 5495 6
all 5496
imp 5497 6
imp 5498 6
imp 5492 5499
imp 5500 6
imp 5501 1729
imp 1698 5502
imp 1693 5503
imp 1689 5504
imp 1685 5505
all 5506
all 5507
all 5508
all 5509
imp 5486 5510
imp 5459 5511
imp 1578 5512
imp 5432 5513
all 5514
all 5515
all 5516
all 5517
all 5518
all 5519
all 5520
= 2575 1448
imp 5522 6
all 5523
imp 5524 6
imp 5525 6
imp 1446 5526
imp 5527 6
imp 5528 1150
imp 5529 6
imp 5530 6
all 5531
imp 5532 6
imp 5533 6
all 5534
imp 5535 6
imp 5536 528
imp 5537 6
imp 5538 6
imp 193 5539
imp 5540 6
imp 5541 6
all 5542
imp 5543 6
imp 5544 6
all 5545
imp 5546 6
imp 1035 5547
all 5548
imp 5549 6
imp 1031 5550
imp 5551 6
imp 5552 6
imp 159 5553
imp 5554 6
imp 5555 6
all 5556
imp 5557 6
imp 5558 6
all 5559
imp 5560 6
imp 5561 1503
imp 1440 5562
all 5563
all 5564
all 5565
= 328 1590
imp 5567 6
all 5568
imp 5569 6
imp 5570 6
imp 1588 5571
imp 5572 6
imp 5573 1615
imp 5574 6
imp 5575 6
all 5576
imp 5577 6
imp 5578 6
all 5579
imp 5580 6
imp 926 5581
imp 1582 5582
all 5583
all 5584
= 328 1659
imp 5586 6
all 5587
imp 5588 6
imp 5589 6
imp 1658 5590
imp 5591 6
imp 5592 1324
imp 5593 6
imp 5594 6
imp 1654 5595
imp 5596 6
imp 5597 6
all 5598
imp 5599 6
imp 5600 6
all 5601
imp 5602 6
imp 1642 5603
imp 1582 5604
all 5605
all 5606
= 328 1706
imp 5608 6
all 5609
imp 5610 6
imp 5611 6
imp 1704 5612
imp 5613 6
imp 5614 1729
imp 1698 5615
imp 1693 5616
imp 1689 5617
imp 1685 5618
all 5619
all 5620
all 5621
all 5622
imp 5607 5623
imp 5585 5624
imp 1578 5625
imp 5566 5626
all 5627
all 5628
all 5629
all 5630
all 5631
all 5632
all 5633
all 5634
mp 1752 1977 1977
spec 1751 13 5636
spec 5635 40 5637
spec 5521 33 5638
spec 5427 0 5639
spec 5268 71 5640
spec 5162 177 5641
spec 5005 117 5642
spec 4833 20 5643
spec 4703 326 5644
spec 4510 258 5645
imp 4148 2975
imp 2656 5647
all 5648
all 5649
imp 3739 2996
imp 2656 5651
all 5652
all 5653
imp 4246 3558
imp 4235 5655
imp 3028 5656
all 5657
all 5658
all 5659
imp 5660 6
imp 3515 5661
imp 5662 6
imp 5663 6
imp 5654 5664
imp 5665 6
imp 5666 6
imp 5650 5667
imp 5668 6
imp 5669 6
imp 2922 5670
imp 5671 6
imp 5672 6
all 5673
imp 5674 6
imp 5675 6
all 5676
imp 5677 6
imp 5678 6
all 5679
imp 5680 6
imp 5681 6
all 5682
imp 5683 6
imp 4418 3139
imp 2829 5685
all 5686
all 5687
= 326 919
imp 5689 6
all 5690
imp 5691 6
imp 5692 6
imp 917 5693
imp 5694 6
imp 5695 3160
imp 2829 5696
all 5697
all 5698
= 328 1203
imp 5700 6
all 5701
imp 5702 6
imp 5703 6
imp 1201 5704
imp 5705 6
imp 5706 1150
imp 5707 6
imp 5708 6
all 5709
imp 5710 6
imp 5711 6
all 5712
imp 5713 6
imp 5714 528
imp 5715 6
imp 5716 6
imp 193 5717
imp 5718 6
imp 5719 6
all 5720
imp 5721 6
imp 5722 6
all 5723
imp 5724 6
imp 1035 5725
all 5726
imp 5727 6
imp 1195 5728
imp 5729 6
imp 5730 6
imp 159 5731
imp 5732 6
imp 5733 6
all 5734
imp 5735 6
imp 5736 6
all 5737
imp 5738 6
imp 5739 3434
imp 4386 5740
imp 3192 5741
all 5742
all 5743
all 5744
imp 5745 6
imp 3431 5746
imp 5747 6
imp 5748 6
imp 5699 5749
imp 5750 6
imp 5751 6
imp 5688 5752
imp 5753 6
imp 5754 6
imp 3086 5755
imp 5756 6
imp 5757 6
all 5758
imp 5759 6
imp 5760 6
all 5761
imp 5762 6
imp 5763 6
all 5764
imp 5765 6
imp 5766 6
all 5767
imp 5768 6
= 194 1919
imp 5770 6
all 5771
imp 5772 6
imp 5773 6
imp 1917 5774
imp 5775 6
imp 5776 1150
imp 5777 6
imp 5778 6
all 5779
imp 5780 6
imp 5781 6
all 5782
imp 5783 6
imp 5784 528
imp 5785 6
imp 5786 6
imp 193 5787
imp 5788 6
imp 5789 6
all 5790
imp 5791 6
imp 5792 6
all 5793
imp 5794 6
imp 1035 5795
all 5796
imp 5797 6
imp 1195 5798
imp 5799 6
imp 5800 6
imp 159 5801
imp 5802 6
imp 5803 6
all 5804
imp 5805 6
imp 5806 6
all 5807
imp 5808 6
imp 5809 1246
imp 1183 5810
imp 1016 5811
all 5812
all 5813
all 5814
imp 5769 5815
imp 4607 3303
imp 214 5817
all 5818
all 5819
+ 329 2
= 5821 2168
imp 5822 6
all 5823
imp 5824 6
+ 2173 328
= 10 5826
imp 5827 6
all 5828
imp 5829 6
imp 5830 6
imp 5825 5831
imp 5832 6
imp 5833 6
imp 2165 5834
imp 5835 6
imp 5836 6
imp 70 5837
imp 5838 6
imp 5839 6
all 5840
imp 5841 6
imp 5842 6
all 5843
imp 5844 6
* 10 328
+ 2 5846
= 30 5847
imp 1243 5848
imp 4575 5849
imp 3356 5850
all 5851
all 5852
all 5853
imp 5854 6
imp 5845 5855
imp 5856 6
imp 5857 6
imp 3328 5858
imp 5859 6
imp 5860 6
imp 5820 5861
imp 5862 6
imp 5863 6
imp 3250 5864
imp 5865 6
imp 5866 6
all 5867
imp 5868 6
imp 5869 6
all 5870
imp 5871 6
imp 5872 6
all 5873
imp 5874 6
imp 5875 6
all 5876
imp 5877 6
imp 1959 3870
imp 3827 5879
imp 2690 5880
all 5881
all 5882
all 5883
imp 5878 5884
all 5885
= 3 340
imp 5887 6
all 5888
imp 5889 6
imp 5890 641
all 5891
all 5892
all 5893
= 194 657
imp 5895 6
all 5896
imp 5897 6
imp 5898 6
imp 655 5899
imp 5900 6
v n31
= 12 5902
imp 5903 6
all 5904
imp 5905 6
imp 5906 111
all 5907
all 5908
s 3087
* 5910 30
s 5911
= 673 5912
imp 5913 6
all 5914
imp 5915 6
* 2 5912
+ 5917 20
= 10 5918
imp 5919 6
all 5920
imp 5921 6
imp 5922 6
imp 5916 5923
imp 5924 6
imp 5925 6
imp 5909 5926
imp 5927 6
imp 5928 6
imp 70 5929
imp 5930 6
imp 5931 6
all 5932
imp 5933 6
imp 5934 6
all 5935
imp 5936 6
imp 5937 890
imp 5938 6
imp 5939 6
all 5940
imp 5941 6
imp 5942 6
all 5943
imp 5944 6
imp 5945 6
all 5946
imp 5947 6
imp 5948 6
all 5949
imp 5950 6
imp 5951 6
all 5952
imp 5953 6
imp 5901 5954
imp 1992 5955
all 5956
all 5957
imp 5937 953
imp 5959 6
imp 5960 6
all 5961
imp 5962 6
imp 5963 6
all 5964
imp 5965 6
imp 5966 6
all 5967
imp 5968 6
imp 5969 6
all 5970
imp 5971 6
imp 5972 6
all 5973
imp 5974 6
imp 926 5975
imp 1992 5976
all 5977
all 5978
+ 2166 2
= 5980 2343
imp 5981 6
all 5982
imp 5983 6
+ 2348 210
= 10 5985
imp 5986 6
all 5987
imp 5988 6
imp 5989 6
imp 5984 5990
imp 5991 6
imp 5992 6
imp 2340 5993
imp 5994 6
imp 5995 6
imp 70 5996
imp 5997 6
imp 5998 6
all 5999
imp 6000 6
imp 6001 6
all 6002
imp 6003 6
= 1012 340
imp 6005 6
all 6006
imp 6007 6
= 2333 1043
imp 6009 6
all 6010
imp 6011 6
imp 6012 6
imp 1041 6013
imp 6014 6
imp 6015 1150
imp 6016 6
imp 6017 6
all 6018
imp 6019 6
imp 6020 6
all 6021
imp 6022 6
imp 6023 528
imp 6024 6
imp 6025 6
imp 193 6026
imp 6027 6
imp 6028 6
all 6029
imp 6030 6
imp 6031 6
all 6032
imp 6033 6
imp 1035 6034
all 6035
imp 6036 6
imp 1031 6037
imp 6038 6
imp 6039 6
imp 159 6040
imp 6041 6
imp 6042 6
all 6043
imp 6044 6
imp 6045 6
all 6046
imp 6047 6
* 10 210
+ 2 6049
= 30 6050
imp 1243 6051
imp 6048 6052
imp 6008 6053
all 6054
all 6055
all 6056
imp 6057 6
imp 6004 6058
imp 6059 6
imp 6060 6
imp 5979 6061
imp 6062 6
imp 6063 6
imp 5958 6064
imp 6065 6
imp 6066 6
imp 5894 6067
imp 6068 6
imp 6069 6
all 6070
imp 6071 6
imp 6072 6
all 6073
imp 6074 6
imp 6075 6
all 6076
imp 6077 6
imp 6078 6
all 6079
imp 6080 6
= 328 1527
imp 6082 6
all 6083
imp 6084 6
imp 6085 6
imp 1525 6086
imp 6087 6
imp 6088 1150
imp 6089 6
imp 6090 6
all 6091
imp 6092 6
imp 6093 6
all 6094
imp 6095 6
imp 6096 528
imp 6097 6
imp 6098 6
imp 193 6099
imp 6100 6
imp 6101 6
all 6102
imp 6103 6
imp 6104 6
all 6105
imp 6106 6
imp 1035 6107
all 6108
imp 6109 6
imp 1031 6110
imp 6111 6
imp 6112 6
imp 159 6113
imp 6114 6
imp 6115 6
all 6116
imp 6117 6
imp 6118 6
all 6119
imp 6120 6
imp 1959 3662
imp 6121 6122
imp 2864 6123
all 6124
all 6125
all 6126
imp 6081 6127
all 6128
all 6129
= 3 2333
imp 6131 6
all 6132
imp 6133 6
imp 6134 641
all 6135
all 6136
all 6137
v n32
= 12 6139
imp 6140 6
all 6141
imp 6142 6
imp 6143 111
all 6144
all 6145
s 3251
* 6147 30
s 6148
= 673 6149
imp 6150 6
all 6151
imp 6152 6
* 2 6149
+ 6154 20
= 10 6155
imp 6156 6
all 6157
imp 6158 6
imp 6159 6
imp 6153 6160
imp 6161 6
imp 6162 6
imp 6146 6163
imp 6164 6
imp 6165 6
imp 70 6166
imp 6167 6
imp 6168 6
all 6169
imp 6170 6
imp 6171 6
all 6172
imp 6173 6
imp 6174 890
imp 6175 6
imp 6176 6
all 6177
imp 6178 6
imp 6179 6
all 6180
imp 6181 6
imp 6182 6
all 6183
imp 6184 6
imp 6185 6
all 6186
imp 6187 6
imp 6188 6
all 6189
imp 6190 6
imp 664 6191
imp 2162 6192
all 6193
all 6194
imp 6174 953
imp 6196 6
imp 6197 6
all 6198
imp 6199 6
imp 6200 6
all 6201
imp 6202 6
imp 6203 6
all 6204
imp 6205 6
imp 6206 6
all 6207
imp 6208 6
imp 6209 6
all 6210
imp 6211 6
imp 926 6212
imp 2162 6213
all 6214
all 6215
+ 2341 2
= 6217 675
imp 6218 6
all 6219
imp 6220 6
+ 680 1988
= 10 6222
imp 6223 6
all 6224
imp 6225 6
imp 6226 6
imp 6221 6227
imp 6228 6
imp 6229 6
imp 671 6230
imp 6231 6
imp 6232 6
imp 70 6233
imp 6234 6
imp 6235 6
all 6236
imp 6237 6
imp 6238 6
all 6239
imp 6240 6
= 1012 2333
imp 6242 6
all 6243
imp 6244 6
* 10 1988
+ 2 6246
= 30 6247
imp 1243 6248
imp 1183 6249
imp 6245 6250
all 6251
all 6252
all 6253
imp 6254 6
imp 6241 6255
imp 6256 6
imp 6257 6
imp 6216 6258
imp 6259 6
imp 6260 6
imp 6195 6261
imp 6262 6
imp 6263 6
imp 6138 6264
imp 6265 6
imp 6266 6
all 6267
imp 6268 6
imp 6269 6
all 6270
imp 6271 6
imp 6272 6
all 6273
imp 6274 6
imp 6275 6
all 6276
imp 6277 6
imp 1959 3558
imp 1911 6279
imp 3028 6280
all 6281
all 6282
all 6283
imp 6278 6284
all 6285
all 6286
all 6287
= 3 331
imp 6289 6
all 6290
imp 6291 6
imp 6292 641
all 6293
all 6294
all 6295
v n33
= 12 6297
imp 6298 6
all 6299
imp 6300 6
imp 6301 111
all 6302
all 6303
s 5902
* 6305 30
s 6306
= 673 6307
imp 6308 6
all 6309
imp 6310 6
* 2 6307
+ 6312 20
= 10 6313
imp 6314 6
all 6315
imp 6316 6
imp 6317 6
imp 6311 6318
imp 6319 6
imp 6320 6
imp 6304 6321
imp 6322 6
imp 6323 6
imp 70 6324
imp 6325 6
imp 6326 6
all 6327
imp 6328 6
imp 6329 6
all 6330
imp 6331 6
imp 6332 890
imp 6333 6
imp 6334 6
all 6335
imp 6336 6
imp 6337 6
all 6338
imp 6339 6
imp 6340 6
all 6341
imp 6342 6
imp 6343 6
all 6344
imp 6345 6
imp 6346 6
all 6347
imp 6348 6
imp 664 6349
imp 2337 6350
all 6351
all 6352
imp 6332 953
imp 6354 6
imp 6355 6
all 6356
imp 6357 6
imp 6358 6
all 6359
imp 6360 6
imp 6361 6
all 6362
imp 6363 6
imp 6364 6
all 6365
imp 6366 6
imp 6367 6
all 6368
imp 6369 6
imp 926 6370
imp 2337 6371
all 6372
all 6373
= 1835 2585
imp 6375 6
all 6376
imp 6377 6
+ 2590 258
= 10 6379
imp 6380 6
all 6381
imp 6382 6
imp 6383 6
imp 6378 6384
imp 6385 6
imp 6386 6
imp 2582 6387
imp 6388 6
imp 6389 6
imp 70 6390
imp 6391 6
imp 6392 6
all 6393
imp 6394 6
imp 6395 6
all 6396
imp 6397 6
= 1012 331
imp 6399 6
all 6400
imp 6401 6
imp 6402 1868
all 6403
all 6404
all 6405
imp 6406 6
imp 6398 6407
imp 6408 6
imp 6409 6
imp 6374 6410
imp 6411 6
imp 6412 6
imp 6353 6413
imp 6414 6
imp 6415 6
imp 6296 6416
imp 6417 6
imp 6418 6
all 6419
imp 6420 6
imp 6421 6
all 6422
imp 6423 6
imp 6424 6
all 6425
imp 6426 6
imp 6427 6
all 6428
imp 6429 6
imp 3192 1964
all 6431
all 6432
all 6433
imp 6430 6434
all 6435
all 6436
all 6437
all 6438
mp 1975 1977 1977
spec 1974 326 6440
spec 6439 258 6441
spec 6288 13 6442
spec 6130 40 6443
spec 5886 33 6444
spec 5816 0 6445
mp 5684 6446 1977
mp 4332 5646 6447
mp 4257 6448 1977
mp 4187 6449 1977
mp 4133 6450 1977
spec 4088 326 6451
spec 4052 10 6452
spec 4017 30 6453
spec 3967 2 6454
mp 1757 6455 1977
mp 1757 6456 1977
mp 1693 6457 1977
mp 1698 6458 1977
mp 29 6459 1977
mp 49 6460 1977
intro 6461
intro 6462
intro 6463
intro 6464
intro 6465
gen 6466
gen 6467
gen 6468
mp 2548 3941 6469
intro 6470
mp 3939 3940 6471
intro 6472
mp 3936 3937 6473
intro 6474
mp 3723 3724 6475
intro 6476
mp 3614 3615 6477
intro 6478
mp 3478 3479 6479
intro 6480
intro 6481
mp 1398 1977 1977
intro 6483
intro 6484
mp 1400 1977 6485
intro 6486
dne 6487
mp 1398 6482 6488
intro 6489
mp 1378 1977 1977
intro 6491
intro 6492
mp 1400 1977 6493
intro 6494
dne 6495
mp 1378 6490 6496
intro 6497
mp 1401 1977 1977
intro 6499
intro 6500
mp 1403 1977 6501
intro 6502
dne 6503
mp 1401 6498 6504
intro 6505
mp 1339 1977 1977
intro 6507
intro 6508
mp 1403 1977 6509
intro 6510
dne 6511
mp 1339 6506 6512
intro 6513
mp 1404 1977 1977
intro 6515
intro 6516
mp 1406 1977 6517
intro 6518
dne 6519
mp 1404 6514 6520
intro 6521
intro 3941
intro 6523
mp 1406 1977 6524
intro 6525
dne 6526
mp 1276 6522 6527
intro 6528
mp 1407 6529 1977
mp 3406 1977 6530
intro 6531
gen 6532
mp 1409 1977 6533
intro 6534
dne 6535
mp 3242 1977 6536
intro 6537
gen 6538
mp 1412 1977 6539
intro 6540
dne 6541
mp 3078 1977 6542
intro 6543
gen 6544
mp 1415 1977 6545
intro 6546
dne 6547
mp 2914 1977 6548
intro 6549
gen 6550
mp 1418 1977 6551
intro 6552
dne 6553
mp 2740 1977 6554
intro 6555
gen 6556
mp 1421 1977 6557
intro 6558
dne 6559
mp 2566 1977 6560
intro 6561
gen 6562
mp 1424 1977 6563
intro 6564
dne 6565
mp 2492 1977 6566
intro 6567
gen 6568
mp 1427 1977 6569
intro 6570
dne 6571
mp 2324 1977 6572
intro 6573
gen 6574
mp 1430 1977 6575
intro 6576
dne 6577
mp 2150 1977 6578
intro 6579
gen 6580
mp 1433 1979 6581
intro 6582
dne 6583
gen 6584
intro 6585
intro 6586
intro 6587
intro 6588
intro 1977
mp 1976 6589 6590
intro 6591
mp 1753 6592 6590
intro 6593
mp 1436 6594 6590"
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
