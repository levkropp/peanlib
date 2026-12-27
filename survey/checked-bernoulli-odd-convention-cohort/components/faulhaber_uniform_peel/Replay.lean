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
all 642"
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
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
+ 51 1
* 51 5
s 330
= 329 331
imp 332 89
all 333
imp 334 89
* 1 331
+ 336 0
= 17 337
imp 338 89
all 339
imp 340 89
imp 341 89
imp 335 342
imp 343 89
+ 234 1
s 211
* 346 5
s 347
= 345 348
imp 349 89
all 350
imp 351 89
* 1 348
+ 353 112
= 17 354
imp 355 89
all 356
imp 357 89
imp 358 89
imp 352 359
imp 360 89
= 7 214
imp 362 89
all 363
imp 364 89
v n11
* 214 366
s 367
= 160 368
imp 369 89
all 370
imp 371 89
v n12
* 1 368
+ 374 17
= 373 375
imp 376 89
all 377
imp 378 89
imp 379 89
imp 372 380
imp 381 89
v n10
s 383
+ 384 1
= 385 213
imp 386 89
all 387
imp 388 89
imp 389 174
+ 213 1
= 391 383
imp 392 89
all 393
imp 394 89
v n8
+ 396 112
v n13
= 397 398
s 51
+ 400 1
= 401 331
imp 402 89
all 403
imp 404 89
+ 336 51
= 17 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 405 411
imp 412 89
v n18
= 160 414
imp 415 89
all 416
imp 417 89
* 159 5
s 419
+ 420 1
s 159
* 422 112
s 423
= 421 424
imp 425 89
all 426
imp 427 89
* 1 424
+ 429 419
= 127 430
imp 431 89
all 432
imp 433 89
imp 434 89
imp 428 435
imp 436 89
imp 280 437
imp 418 438
all 439
all 440
+ 214 1
v n16
s 443
* 444 5
s 445
= 442 446
imp 447 89
all 448
imp 449 89
* 1 446
+ 451 213
= 17 452
imp 453 89
all 454
imp 455 89
imp 456 89
imp 450 457
imp 458 89
imp 459 89
imp 441 460
imp 461 89
imp 462 89
imp 413 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
= 160 398
imp 472 89
all 473
imp 474 89
imp 475 438
all 476
all 477
s 366
* 479 5
s 480
= 212 481
imp 482 89
all 483
imp 484 89
* 1 481
+ 486 127
= 17 487
imp 488 89
all 489
imp 490 89
imp 491 89
imp 485 492
imp 493 89
imp 494 89
imp 478 495
imp 496 89
imp 497 89
imp 413 498
imp 499 89
imp 500 89
all 501
imp 502 89
imp 503 89
all 504
imp 505 89
= 160 396
imp 507 89
all 508
imp 509 89
imp 510 438
all 511
all 512
v n6
s 514
* 515 5
s 516
= 345 517
imp 518 89
all 519
imp 520 89
* 1 517
+ 522 112
= 17 523
imp 524 89
all 525
imp 526 89
imp 527 89
imp 521 528
imp 529 89
imp 530 89
imp 513 531
imp 532 89
imp 533 89
imp 413 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 539 89
all 540
imp 541 89
* 59 127
= 543 17
imp 544 89
imp 542 545
imp 546 89
imp 547 89
imp 506 548
imp 549 89
imp 550 89
imp 471 551
imp 552 89
imp 553 89
imp 399 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 559 89
all 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 565 89
all 566
imp 567 89
imp 395 568
imp 569 89
imp 390 570
imp 571 89
= 17 59
imp 573 89
imp 572 574
imp 575 89
imp 576 89
imp 382 577
imp 578 89
imp 579 89
all 580
imp 581 89
imp 582 89
all 583
imp 584 89
s 18
+ 586 1
s 234
* 588 127
s 589
= 587 590
imp 591 89
all 592
imp 593 89
* 1 590
+ 595 18
= 213 596
imp 597 89
all 598
imp 599 89
imp 600 89
imp 594 601
imp 602 89
imp 603 89
imp 585 604
imp 605 89
imp 606 89
imp 309 607
imp 608 89
imp 609 89
all 610
imp 611 89
imp 612 89
all 613
imp 614 89
imp 365 615
all 616
imp 617 89
imp 361 618
imp 619 89
imp 620 89
imp 344 621
imp 622 89
imp 623 89
all 624
imp 625 89
imp 626 89
all 627
hyp
v n7
s 630
* 631 5
s 632
= 212 633
imp 634 89
all 635
imp 636 89
* 1 633
+ 638 127
= 17 639
imp 640 89
all 641
imp 642 89
imp 643 89
imp 637 644
imp 645 89
= 7 396
imp 647 89
all 648
imp 649 89
v n14
* 214 651
s 652
= 160 653
imp 654 89
all 655
imp 656 89
v n15
* 1 653
+ 659 17
= 658 660
imp 661 89
all 662
imp 663 89
imp 664 89
imp 657 665
imp 666 89
s 398
+ 668 1
= 669 213
imp 670 89
all 671
imp 672 89
imp 673 174
= 391 398
imp 675 89
all 676
imp 677 89
= 397 443
v n21
= 160 680
imp 681 89
all 682
imp 683 89
imp 684 438
all 685
all 686
v n19
s 688
* 689 5
s 690
= 442 691
imp 692 89
all 693
imp 694 89
* 1 691
+ 696 213
= 17 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 695 702
imp 703 89
imp 704 89
imp 687 705
imp 706 89
imp 707 89
imp 413 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
imp 716 551
imp 717 89
imp 718 89
imp 679 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 730 89
all 731
imp 732 89
imp 678 733
imp 734 89
imp 674 735
imp 736 89
imp 737 574
imp 738 89
imp 739 89
imp 667 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 89
all 746
imp 747 89
imp 748 604
imp 749 89
imp 750 89
imp 309 751
imp 752 89
imp 753 89
all 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 650 759
all 760
imp 761 89
imp 646 762
imp 763 89
imp 764 89
imp 344 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 770 89
all 771
imp 772 89
v n9
* 631 774
s 775
= 160 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 17
= 383 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
s 396
+ 790 1
= 791 630
imp 792 89
all 793
imp 794 89
imp 795 174
+ 630 1
= 797 396
imp 798 89
all 799
imp 800 89
+ 383 112
= 802 366
= 160 443
imp 804 89
all 805
imp 806 89
imp 807 438
all 808
all 809
s 651
* 811 5
s 812
= 442 813
imp 814 89
all 815
imp 816 89
* 1 813
+ 818 213
= 17 819
imp 820 89
all 821
imp 822 89
imp 823 89
imp 817 824
imp 825 89
imp 826 89
imp 810 827
imp 828 89
imp 829 89
imp 413 830
imp 831 89
imp 832 89
all 833
imp 834 89
imp 835 89
all 836
imp 837 89
= 160 658
imp 839 89
all 840
imp 841 89
imp 842 438
all 843
all 844
* 668 5
s 846
= 212 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 127
= 17 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
imp 860 89
imp 845 861
imp 862 89
imp 863 89
imp 413 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 548
imp 873 89
imp 874 89
imp 838 875
imp 876 89
imp 877 89
imp 803 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 801 892
imp 893 89
imp 796 894
imp 895 89
imp 896 574
imp 897 89
imp 898 89
imp 789 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 904 89
all 905
imp 906 89
= 112 8
imp 908 89
imp 907 909
imp 910 89
imp 911 89
imp 773 912
imp 913 89
imp 914 89
all 915
imp 916 89
imp 917 89
all 918
imp 919 89
* 790 5
s 921
= 212 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 127
= 17 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
= 7 774
imp 936 89
all 937
imp 938 89
* 214 658
s 940
= 160 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 17
= 443 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
+ 811 1
= 955 213
imp 956 89
all 957
imp 958 89
imp 959 174
= 391 651
imp 961 89
all 962
imp 963 89
v n17
= 397 965
v n22
= 160 967
imp 968 89
all 969
imp 970 89
imp 971 438
all 972
all 973
v n20
s 975
* 976 5
s 977
= 442 978
imp 979 89
all 980
imp 981 89
* 1 978
+ 983 213
= 17 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 982 989
imp 990 89
imp 991 89
imp 974 992
imp 993 89
imp 994 89
imp 413 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 1003 551
imp 1004 89
imp 1005 89
imp 966 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 964 1020
imp 1021 89
imp 960 1022
imp 1023 89
imp 1024 574
imp 1025 89
imp 1026 89
imp 954 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1035 604
imp 1036 89
imp 1037 89
imp 309 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 939 1046
all 1047
imp 1048 89
imp 935 1049
imp 1050 89
imp 1051 89
imp 344 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
* 790 383
s 1061
= 160 1062
imp 1063 89
all 1064
imp 1065 89
* 1 1062
+ 1067 17
= 366 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1066 1073
imp 1074 89
s 774
+ 1076 1
= 1077 396
imp 1078 89
all 1079
imp 1080 89
imp 1081 174
+ 396 1
= 1083 774
imp 1084 89
all 1085
imp 1086 89
+ 366 112
= 1088 373
= 160 965
imp 1090 89
all 1091
imp 1092 89
imp 1093 438
all 1094
all 1095
s 658
* 1097 5
s 1098
= 442 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 213
= 17 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
imp 1112 89
imp 1096 1113
imp 1114 89
imp 1115 89
imp 413 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
= 212 813
imp 1125 89
all 1126
imp 1127 89
+ 818 127
= 17 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 1136 89
imp 810 1137
imp 1138 89
imp 1139 89
imp 413 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 548
imp 1149 89
imp 1150 89
imp 1124 1151
imp 1152 89
imp 1153 89
imp 1089 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1087 1168
imp 1169 89
imp 1082 1170
imp 1171 89
imp 1172 574
imp 1173 89
imp 1174 89
imp 1075 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
= 127 8
imp 1184 89
imp 1183 1185
imp 1186 89
imp 1187 89
imp 1060 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
* 515 112
s 1197
= 160 1198
imp 1199 89
all 1200
imp 1201 89
* 1 1198
+ 1203 17
= 127 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
s 515
* 1212 112
s 1213
= 587 1214
imp 1215 89
all 1216
imp 1217 89
* 1 1214
+ 1219 18
= 127 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1218 1225
imp 1226 89
imp 1227 89
imp 1183 1228
imp 1229 89
imp 1230 89
imp 1211 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
= 212 211
imp 1239 89
all 1240
imp 1241 89
spec 616 112 629
spec 92 234 629
mp 1242 1243 1244
* 1076 5
s 1246
= 212 1247
imp 1248 89
all 1249
imp 1250 89
* 1 1247
+ 1252 127
= 17 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
imp 1251 1258
imp 1259 89
= 7 383
imp 1261 89
all 1262
imp 1263 89
* 214 443
s 1265
= 160 1266
imp 1267 89
all 1268
imp 1269 89
* 1 1266
+ 1271 17
= 965 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1270 1277
imp 1278 89
+ 1097 1
= 1280 213
imp 1281 89
all 1282
imp 1283 89
imp 1284 174
= 391 658
imp 1286 89
all 1287
imp 1288 89
= 397 414
v n23
= 160 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 438
all 1296
all 1297
s 680
* 1299 5
s 1300
= 442 1301
imp 1302 89
all 1303
imp 1304 89
* 1 1301
+ 1306 213
= 17 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1305 1312
imp 1313 89
imp 1314 89
imp 1298 1315
imp 1316 89
imp 1317 89
imp 413 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 551
imp 1327 89
imp 1328 89
imp 1290 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1289 1343
imp 1344 89
imp 1285 1345
imp 1346 89
imp 1347 574
imp 1348 89
imp 1349 89
imp 1279 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1358 604
imp 1359 89
imp 1360 89
imp 309 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1264 1369
all 1370
imp 1371 89
imp 1260 1372
imp 1373 89
imp 1374 89
imp 344 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
* 1076 366
s 1384
= 160 1385
imp 1386 89
all 1387
imp 1388 89
* 1 1385
+ 1390 17
= 373 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1389 1396
imp 1397 89
= 385 774
imp 1399 89
all 1400
imp 1401 89
imp 1402 174
+ 774 1
= 1404 383
imp 1405 89
all 1406
imp 1407 89
+ 373 112
= 1409 398
= 212 1099
imp 1411 89
all 1412
imp 1413 89
+ 1104 127
= 17 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1414 1420
imp 1421 89
imp 1422 89
imp 1096 1423
imp 1424 89
imp 1425 89
imp 413 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 548
imp 1435 89
imp 1436 89
imp 471 1437
imp 1438 89
imp 1439 89
imp 1410 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1408 1454
imp 1455 89
imp 1403 1456
imp 1457 89
imp 1458 574
imp 1459 89
imp 1460 89
imp 1398 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
= 213 8
imp 1470 89
imp 1469 1471
imp 1472 89
imp 1473 89
imp 1383 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
* 384 5
s 1483
= 212 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 127
= 17 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
= 7 366
imp 1498 89
all 1499
imp 1500 89
* 214 965
s 1502
= 160 1503
imp 1504 89
all 1505
imp 1506 89
* 1 1503
+ 1508 17
= 414 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1507 1514
imp 1515 89
+ 444 1
= 1517 213
imp 1518 89
all 1519
imp 1520 89
imp 1521 174
= 391 443
imp 1523 89
all 1524
imp 1525 89
= 397 688
v n24
= 160 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 438
all 1533
all 1534
s 967
* 1536 5
s 1537
= 442 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 213
= 17 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
imp 1551 89
imp 1535 1552
imp 1553 89
imp 1554 89
imp 413 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 551
imp 1564 89
imp 1565 89
imp 1527 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1526 1580
imp 1581 89
imp 1522 1582
imp 1583 89
imp 1584 574
imp 1585 89
imp 1586 89
imp 1516 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 604
imp 1596 89
imp 1597 89
imp 309 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1501 1606
all 1607
imp 1608 89
imp 1497 1609
imp 1610 89
imp 1611 89
imp 344 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
* 384 373
s 1621
= 160 1622
imp 1623 89
all 1624
imp 1625 89
* 1 1622
+ 1627 17
= 398 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
+ 479 1
= 1636 383
imp 1637 89
all 1638
imp 1639 89
imp 1640 174
+ 383 1
= 1642 366
imp 1643 89
all 1644
imp 1645 89
+ 398 112
= 1647 651
= 160 688
imp 1649 89
all 1650
imp 1651 89
imp 1652 438
all 1653
all 1654
s 965
* 1656 5
s 1657
= 442 1658
imp 1659 89
all 1660
imp 1661 89
* 1 1658
+ 1663 213
= 17 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1662 1669
imp 1670 89
imp 1671 89
imp 1655 1672
imp 1673 89
imp 1674 89
imp 413 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
= 212 446
imp 1684 89
all 1685
imp 1686 89
+ 451 127
= 17 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1687 1693
imp 1694 89
imp 1695 89
imp 441 1696
imp 1697 89
imp 1698 89
imp 413 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 548
imp 1708 89
imp 1709 89
imp 1683 1710
imp 1711 89
imp 1712 89
imp 1648 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1646 1727
imp 1728 89
imp 1641 1729
imp 1730 89
imp 1731 574
imp 1732 89
imp 1733 89
imp 1635 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
= 514 8
imp 1743 89
imp 1742 1744
imp 1745 89
imp 1746 89
imp 1620 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
= 442 1247
imp 1756 89
all 1757
imp 1758 89
+ 1252 213
= 17 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1759 1765
imp 1766 89
imp 1767 1372
imp 1768 89
imp 1769 89
imp 344 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
= 213 25
imp 1779 89
imp 1469 1780
imp 1781 89
imp 1782 89
imp 1778 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
spec 1753 5 629
spec 1786 1 629
= 213 337
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
imp 335 1795
imp 1796 89
= 345 633
imp 1798 89
all 1799
imp 1800 89
+ 638 112
= 213 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1801 1807
imp 1808 89
= 396 302
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 300 1814
imp 1815 89
= 396 596
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 594 1821
imp 1822 89
imp 1823 89
imp 748 1824
imp 1825 89
imp 1826 89
imp 1816 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 650 1835
all 1836
imp 1837 89
imp 1809 1838
imp 1839 89
imp 1840 89
imp 1797 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
spec 1058 112 629
* 51 112
s 1848
= 329 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 0
= 127 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
= 7 630
imp 1863 89
all 1864
imp 1865 89
* 234 514
s 1867
= 160 1868
imp 1869 89
all 1870
imp 1871 89
* 1 1868
+ 1873 17
= 630 1874
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
imp 1872 1879
imp 1880 89
* 214 398
s 1882
= 160 1883
imp 1884 89
all 1885
imp 1886 89
* 1 1883
+ 1888 17
= 651 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1887 1894
imp 1895 89
s 373
+ 1897 1
= 1898 213
imp 1899 89
all 1900
imp 1901 89
imp 1902 174
= 391 373
imp 1904 89
all 1905
imp 1906 89
= 397 658
= 160 975
imp 1909 89
all 1910
imp 1911 89
imp 1912 438
all 1913
all 1914
s 414
* 1916 5
s 1917
= 442 1918
imp 1919 89
all 1920
imp 1921 89
* 1 1918
+ 1923 213
= 17 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1922 1929
imp 1930 89
imp 1931 89
imp 1915 1932
imp 1933 89
imp 1934 89
imp 413 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 551
imp 1944 89
imp 1945 89
imp 1908 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1907 1960
imp 1961 89
imp 1903 1962
imp 1963 89
imp 1964 574
imp 1965 89
imp 1966 89
imp 1896 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
* 588 514
s 1976
= 587 1977
imp 1978 89
all 1979
imp 1980 89
* 1 1977
+ 1982 18
= 630 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1981 1988
imp 1989 89
imp 1990 89
imp 1975 1991
imp 1992 89
imp 1993 89
imp 1881 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 1866 2002
all 2003
imp 2004 89
imp 1211 2005
imp 2006 89
imp 2007 89
imp 1862 2008
imp 2009 89
spec 1844 17 629
mp 1862 629 629
mp 1211 629 629
= 7 631
imp 2014 89
all 2015
imp 2016 89
= 7 790
imp 2018 89
all 2019
imp 2020 89
* 234 630
s 2022
= 160 2023
imp 2024 89
all 2025
imp 2026 89
* 1 2023
+ 2028 17
= 396 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
* 588 630
s 2037
= 587 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 18
= 396 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
imp 2051 89
imp 748 2052
imp 2053 89
imp 2054 89
imp 2036 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2021 2063
spec 2064 1 629
= 797 631
imp 2066 89
all 2067
imp 2068 89
= 1083 5
imp 2070 89
all 2071
imp 2072 89
imp 2073 195
imp 510 2074
= 345 17
imp 2076 89
all 2077
imp 2078 89
= 345 5
imp 2080 89
all 2081
imp 2082 89
imp 108 2083
imp 2079 2084
all 2085
spec 125 176 629
spec 2086 514 2087
spec 2075 515 2088
mp 1866 2089 629
spec 102 514 629
mp 2069 2090 2091
mp 2017 2065 2092
intro 2093
gen 2094
mp 2004 2013 2095
intro 2096
mp 2007 2012 2097
intro 2098
mp 2010 2011 2099
intro 2100
mp 1846 1847 2101
intro 2102
mp 1060 629 2103
mp 1183 629 629
= 442 1214
imp 2106 89
all 2107
imp 2108 89
+ 1219 213
= 127 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2109 2115
imp 2116 89
+ 515 1
s 631
* 2119 127
s 2120
= 2118 2121
imp 2122 89
all 2123
imp 2124 89
* 1 2121
+ 2126 514
= 213 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2125 2132
imp 2133 89
= 7 2121
imp 2135 89
all 2136
imp 2137 89
+ 2126 5
= 213 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
= 213 1
imp 2146 2147
imp 2134 2148
s 790
* 2150 213
s 2151
= 160 2152
imp 2153 89
all 2154
imp 2155 89
* 1 2152
+ 2157 17
= 514 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2156 2163
imp 2164 89
= 7 2152
imp 2166 89
all 2167
imp 2168 89
+ 2157 5
= 514 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2169 2175
imp 2176 89
imp 2177 104
imp 2165 2178
all 2179
= 7 1868
imp 2181 89
all 2182
imp 2183 89
+ 1873 5
= 630 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
imp 2192 104
imp 1881 2193
all 2194
all 2195
= 396 314
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 313 2201
imp 2202 89
imp 2203 104
imp 1816 2204
all 2205
all 2206
all 2207
spec 327 112 629
spec 2208 17 2209
spec 2196 214 2210
spec 2180 127 2211
spec 2149 8 2212
mp 2117 2213 629
mp 1227 2214 629
mp 1184 2105 2215
intro 2216
mp 1187 2104 2217
intro 2218
mp 1190 1790 2219
intro 2220
mp 1788 1789 2221
intro 2222
intro 2223
mp 1227 629 629
intro 2225
intro 2226
mp 1229 629 2227
intro 2228
dne 2229
mp 1227 2224 2230
intro 2231
intro 2105
intro 2233
mp 1229 629 2234
intro 2235
dne 2236
mp 1183 2232 2237
intro 2238
mp 1230 629 629
intro 2240
intro 2241
mp 1232 629 2242
intro 2243
dne 2244
mp 1230 2239 2245
intro 2246
intro 2013
intro 2248
mp 1232 629 2249
intro 2250
dne 2251
mp 1211 2247 2252
intro 2253
mp 1233 2254 629
mp 1755 629 2255
intro 2256
gen 2257
mp 1235 629 2258
intro 2259
dne 2260
mp 1482 629 2261
intro 2262
gen 2263
mp 1238 1245 2264
intro 2265
dne 2266
intro 2267
mp 617 629 629
intro 2269
intro 2270
mp 619 629 2271
intro 2272
dne 2273
mp 617 2268 2274
intro 2275
mp 361 629 629
intro 2277
intro 2278
mp 619 629 2279
intro 2280
dne 2281
mp 361 2276 2282
intro 2283
mp 620 629 629
intro 2285
intro 2286
mp 622 629 2287
intro 2288
dne 2289
mp 620 2284 2290
intro 2291
mp 344 629 629
intro 2293
intro 2294
mp 622 629 2295
intro 2296
dne 2297
mp 344 2292 2298
intro 2299
mp 623 2300 629
mp 1196 629 2301
intro 2302
gen 2303
mp 625 629 2304
intro 2305
dne 2306
mp 920 629 2307
intro 2308
gen 2309
mp 628 629 2310
intro 2311
dne 2312
intro 2313
gen 2314
gen 2315
gen 2316
gen 2317
gen 2318
intro 2319
* 296 1
+ 2321 5
= 2322 213
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 313 2327
imp 2328 89
+ 2321 17
= 2330 213
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 300 2335
imp 2336 89
* 211 213
s 2338
= 345 2339
imp 2340 89
all 2341
imp 2342 89
* 2339 1
+ 2344 112
= 2345 514
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2343 2350
imp 2351 89
= 7 2339
imp 2353 89
all 2354
imp 2355 89
+ 2344 5
= 2357 514
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2356 2362
imp 2363 89
= 17 1
imp 2364 2365
imp 2352 2366
* 214 514
s 2368
= 160 2369
imp 2370 89
all 2371
imp 2372 89
* 2369 1
+ 2374 17
= 2375 630
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2373 2380
imp 2381 89
= 7 2369
imp 2383 89
all 2384
imp 2385 89
+ 2374 5
= 2387 630
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2386 2392
imp 2393 89
imp 2394 104
imp 2382 2395
all 2396
= 240 396
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 238 2402
imp 2403 89
= 252 396
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 251 2409
imp 2410 89
imp 2411 104
imp 2404 2412
all 2413
all 2414
spec 264 127 629
spec 2415 266 2416
spec 2397 5 2417
spec 2367 1 2418
* 1 2339
+ 2420 5
= 514 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2356 2426
imp 2427 89
imp 2428 2364
* 159 514
s 2430
= 7 2431
imp 2432 89
all 2433
imp 2434 89
* 1 2431
+ 2436 5
= 630 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2435 2442
imp 2443 89
* 2431 1
+ 2445 5
= 2446 630
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2435 2451
imp 2452 89
imp 2444 2453
all 2454
= 396 273
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 271 2460
imp 2461 89
= 282 396
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 271 2467
imp 2468 89
imp 2462 2469
all 2470
all 2471
spec 293 127 629
spec 2472 112 2473
spec 2455 17 2474
spec 2429 5 2475
mp 309 2476 629
mp 2337 2419 2477
spec 2429 1 2475
mp 321 2479 629
mp 2329 2478 2480
intro 2481
intro 2482
gen 2483
gen 2484
gen 2485
gen 2486
gen 2487
mp 328 2320 2488
intro 2489
mp 271 629 629
intro 2491
intro 2492
mp 279 629 2493
intro 2494
dne 2495
mp 271 629 2496
mp 277 629 629
intro 2498
intro 2499
mp 279 629 2500
intro 2501
dne 2502
spec 2332 1 629
* 296 5
+ 2505 17
= 2506 1
= 1 213
refl 127
law 2509
subst 2508 127 273 629 2510
= 2506 42
= 2321 301
spec 66 267 629
spec 2513 1 2514
refl 282
law 2516
subst 2512 281 272 2515 2517
subst 2507 273 127 2511 2518
mp 283 2504 2519
intro 2520
mp 2334 629 2521
intro 2522
gen 2523
mp 276 2503 2524
intro 2525
dne 2526
mp 286 2497 2527
intro 2528
intro 2529
gen 2530
gen 2531
gen 2532
gen 2533
mp 294 2490 2534
intro 2535
imp 224 89
all 2537
= 112 17
+ 219 17
= 220 2540
+ 1 127
+ 1 112
= 2542 2543
= 127 112
imp 2544 2545
+ 1 213
= 2547 13
= 213 5
imp 2548 2549
all 2550
spec 46 112 629
spec 2551 17 2552
spec 2546 219 2553
* 214 17
+ 2555 127
= 2556 1
= 514 1
* 214 1
+ 2559 112
+ 2555 112
= 2560 2561
= 1 5
= 1 17
= 8 112
imp 2565 89
all 2566
imp 2567 89
imp 2568 2365
imp 121 2569
spec 202 5 629
spec 2570 1 2571
= 345 214
imp 2573 89
all 2574
imp 2575 89
= 212 515
imp 2577 89
all 2578
imp 2579 89
* 214 5
+ 2581 112
= 2582 514
+ 2559 127
= 2584 514
imp 2585 187
imp 2583 2586
imp 2580 2587
= 442 631
imp 2589 89
all 2590
imp 2591 89
+ 516 127
= 2593 630
* 515 1
+ 2595 213
= 2596 630
imp 2597 187
imp 2594 2598
imp 2592 2599
all 2600
= 2118 790
imp 2602 89
all 2603
imp 2604 89
+ 632 213
= 2606 396
* 631 1
+ 2608 17
= 2609 396
imp 2610 187
imp 2607 2611
imp 2605 2612
all 2613
all 2614
= 212 1076
imp 2616 89
all 2617
imp 2618 89
+ 921 112
= 2620 774
* 790 1
+ 2622 17
= 2623 774
imp 2624 187
imp 2621 2625
imp 2619 2626
all 2627
all 2628
all 2629
= 220 383
= 223 383
imp 2632 187
imp 2631 2633
imp 218 2634
all 2635
all 2636
all 2637
all 2638
spec 232 213 629
spec 2639 127 2640
spec 2630 17 2641
spec 2615 112 2642
spec 2601 1 2643
spec 2588 5 2644
mp 2576 2645 629
mp 224 2646 629
mp 221 2647 629
mp 108 2572 2648
= 442 515
imp 2650 89
all 2651
imp 2652 89
= 2556 514
= 2560 514
imp 2655 2568
imp 2654 2656
imp 2653 2657
= 2118 631
imp 2659 89
all 2660
imp 2661 89
+ 516 213
= 2663 630
+ 2595 127
= 2665 630
imp 2666 187
imp 2664 2667
imp 2662 2668
all 2669
+ 631 1
= 2671 790
imp 2672 89
all 2673
imp 2674 89
+ 632 514
= 2676 396
imp 2677 2611
imp 2675 2678
all 2679
all 2680
spec 2630 112 2641
spec 2681 17 2682
spec 2670 5 2683
spec 2658 1 2684
mp 218 2685 629
mp 221 2686 629
mp 224 2687 629
mp 187 2649 2688
refl 5
law 2690
subst 2564 5 1 2689 2691
refl 1
law 2693
subst 2563 1 5 2692 2694
refl 2540
law 2696
subst 2562 5 1 2695 2697
= 1 2582
refl 223
law 2700
subst 2699 223 213 629 2701
subst 2558 223 2540 2698 2702
subst 2557 213 2540 2703 629
mp 2541 2554 2704
mp 2539 629 2705
intro 2706
gen 2707
mp 2538 629 2708
intro 2709
dne 2710
mp 37 629 2711
intro 2712
gen 2713
mp 243 629 2714
intro 2715
dne 2716
intro 2717
mp 256 629 629
intro 2719
intro 2720
mp 258 629 2721
intro 2722
dne 2723
mp 256 2718 2724
intro 2725
mp 251 629 629
intro 2727
intro 2728
mp 258 629 2729
intro 2730
dne 2731
mp 251 2726 2732
intro 2733
mp 259 2734 629
intro 2735
mp 244 629 629
intro 2737
intro 2738
mp 246 629 2739
intro 2740
dne 2741
mp 244 2736 2742
intro 2743
mp 238 629 629
intro 2745
intro 2746
mp 246 629 2747
intro 2748
dne 2749
mp 238 2744 2750
intro 2751
mp 247 2752 629
intro 2753
intro 2754
gen 2755
gen 2756
gen 2757
gen 2758
mp 265 2536 2759
intro 2760
s 2556
+ 2762 1
= 2763 2556
imp 2764 89
all 2765
imp 2766 89
spec 172 220 629
+ 2582 1
= 2769 2556
imp 2770 89
all 2771
imp 2772 89
= 2763 2582
imp 2774 89
all 2775
imp 2776 89
+ 1197 213
s 2778
+ 2779 1
* 515 17
+ 2781 127
= 2780 2782
imp 2783 89
all 2784
imp 2785 89
+ 2782 1
= 2787 5
imp 2788 89
all 2789
imp 2790 89
= 2780 5
imp 2792 89
all 2793
imp 2794 89
imp 2791 2795
imp 2786 2796
* 631 127
+ 2798 514
s 2799
+ 2800 1
= 2801 17
imp 2802 89
all 2803
imp 2804 89
= 2801 5
imp 2806 89
all 2807
imp 2808 89
imp 108 2809
imp 2805 2810
all 2811
s 220
spec 125 2813 629
spec 2812 223 2814
spec 2797 220 2815
+ 2555 214
+ 2817 1
= 2818 2582
imp 2819 89
all 2820
imp 2821 89
= 2763 2817
imp 2823 89
all 2824
imp 2825 89
+ 1197 515
= 2780 2827
imp 2828 89
all 2829
imp 2830 89
+ 2827 1
= 2832 5
imp 2833 89
all 2834
imp 2835 89
imp 2836 2795
imp 2831 2837
+ 219 211
spec 2812 2839 2814
spec 2838 223 2840
+ 2555 211
+ 2842 1
= 2843 2817
imp 2844 89
all 2845
imp 2846 89
= 2763 2842
imp 2848 89
all 2849
imp 2850 89
+ 1197 214
= 2780 2852
imp 2853 89
all 2854
imp 2855 89
+ 2852 1
= 2857 5
imp 2858 89
all 2859
imp 2860 89
imp 2861 2795
imp 2856 2862
+ 219 234
spec 2812 2864 2814
spec 2863 2839 2865
= 2813 2864
= 2762 1
imp 2868 2795
spec 110 2813 629
spec 2869 2864 2870
= 1 2842
addS 219 112
law 2873
refl 2864
law 2875
subst 2872 2864 2813 2874 2876
mp 2867 2871 2877
mp 2851 2866 2878
+ 2555 1
= 2880 2555
imp 2881 89
all 2882
imp 2883 89
+ 1197 1
= 2885 1197
imp 2886 89
all 2887
imp 2888 89
= 442 5
imp 2890 89
all 2891
imp 2892 89
+ 1197 5
= 2857 2894
imp 2895 89
all 2896
imp 2897 89
imp 2893 2898
imp 2889 2899
+ 2798 1
= 2901 2798
imp 2902 89
all 2903
imp 2904 89
+ 2798 17
+ 2906 1
+ 2798 5
= 2907 2908
imp 2909 89
all 2910
imp 2911 89
imp 108 2912
imp 2905 2913
all 2914
* 790 213
+ 2916 1
= 2917 112
imp 2918 89
all 2919
imp 2920 89
+ 2916 17
+ 2922 1
= 2923 135
imp 2924 89
all 2925
imp 2926 89
imp 108 2927
imp 2921 2928
all 2929
all 2930
spec 144 219 629
spec 2931 219 2932
spec 2915 234 2933
spec 2900 211 2934
spec 92 219 629
mp 2884 2935 2936
mp 218 2937 629
mp 2847 2879 2938
mp 2826 2841 2939
+ 2581 1
= 2941 2582
imp 2942 89
all 2943
imp 2944 89
= 2818 2581
imp 2946 89
all 2947
imp 2948 89
= 2832 2781
imp 2950 89
all 2951
imp 2952 89
+ 2781 1
= 2954 5
imp 2955 89
all 2956
imp 2957 89
imp 2958 2836
imp 2953 2959
+ 2798 631
+ 2961 1
= 2962 17
imp 2963 89
all 2964
imp 2965 89
= 2962 5
imp 2967 89
all 2968
imp 2969 89
imp 108 2970
imp 2966 2971
all 2972
spec 125 2839 629
spec 2973 222 2974
spec 2960 223 2975
* 214 159
+ 2977 1
= 2978 2581
imp 2979 89
all 2980
imp 2981 89
= 2818 2977
imp 2983 89
all 2984
imp 2985 89
* 515 234
= 2832 2987
imp 2988 89
all 2989
imp 2990 89
+ 2987 1
= 2992 5
imp 2993 89
all 2994
imp 2995 89
imp 2996 2836
imp 2991 2997
* 211 6
spec 2973 2999 2974
spec 2998 222 3000
= 2839 2999
= 2817 1
imp 3003 2836
spec 110 2839 629
spec 3004 2999 3005
= 1 2977
mulS 211 5
law 3008
refl 2999
law 3010
subst 3007 2999 2839 3009 3011
mp 3002 3006 3012
mp 2986 3001 3013
= 442 214
imp 3015 89
all 3016
imp 3017 89
= 2118 515
imp 3019 89
all 3020
imp 3021 89
= 2992 516
imp 3023 89
all 3024
imp 3025 89
imp 2083 3026
imp 3022 3027
= 2671 631
imp 3029 89
all 3030
imp 3031 89
* 631 17
+ 3033 1
= 3034 632
imp 3035 89
all 3036
imp 3037 89
imp 108 3038
imp 3032 3039
all 3040
= 791 112
imp 3042 89
all 3043
imp 3044 89
* 790 17
+ 3046 1
= 3047 148
imp 3048 89
all 3049
imp 3050 89
imp 108 3051
imp 3045 3052
all 3053
all 3054
spec 157 211 629
spec 3055 211 3056
spec 3041 6 3057
spec 3028 1 3058
spec 92 211 629
mp 3018 3059 3060
mp 195 3061 629
mp 2982 3014 3062
mp 2949 2976 3063
= 223 223
spec 2943 17 629
mp 3065 3066 2701
intro 3067
mp 2945 3064 3068
mp 2822 2940 3069
mp 2777 2816 3070
= 223 220
= 2582 1
imp 3073 2791
spec 110 223 629
spec 3074 220 3075
= 1 2556
refl 220
law 3078
subst 3077 220 213 629 3079
subst 3073 213 220 3080 629
mp 3072 3076 3081
mp 2773 3071 3082
mp 2767 2768 3083
intro 3084
imp 187 89
spec 209 1 629
spec 208 5 3087
mp 3086 3088 629
mp 195 3085 3089
intro 3090
dne 3091
intro 3092
intro 3093
intro 3094
gen 3095
gen 3096
gen 3097
gen 3098
gen 3099
gen 3100
mp 233 2761 3101
intro 3102
imp 2563 89
spec 198 1 629
spec 197 5 3105
imp 121 89
imp 3107 2568
spec 189 5 629
spec 3108 1 3109
mp 183 3110 629
mp 187 3106 3111
imp 2365 121
spec 110 5 629
spec 3113 1 3114
subst 2563 1 5 629 2694
mp 104 3115 3116
mp 108 629 3117
intro 3118
mp 3104 3112 3119
intro 3120
gen 3121
gen 3122
mp 210 3103 3123
intro 3124
= 160 17
imp 3126 89
all 3127
imp 3128 89
spec 172 5 629
= 212 17
imp 3131 89
all 3132
imp 3133 89
= 212 5
imp 3135 89
all 3136
imp 3137 89
imp 108 3138
imp 3134 3139
all 3140
spec 125 6 629
spec 3141 1 3142
spec 2085 5 3143
imp 2365 89
imp 3145 2083
imp 121 3146
spec 198 5 629
spec 3147 1 3148
mp 108 3149 629
mp 191 3150 629
mp 195 3144 3151
mp 187 3152 629
mp 3129 3130 3153
intro 3154
dne 3155
intro 3156
intro 3157
gen 3158
gen 3159
mp 203 3125 3160
intro 3161
spec 181 1 629
mp 175 3163 629
= 212 112
imp 3165 89
all 3166
imp 3167 89
spec 3166 1 629
+ 211 5
= 3170 1
= 1 112
= 1 133
refl 135
law 3174
subst 3173 135 17 629 3175
refl 17
law 3177
subst 3172 17 135 3176 3178
= 3170 128
subst 2564 5 176 629 2691
+ 51 2543
+ 112 176
+ 127 6
= 1 3184
= 3184 1
+ 112 329
+ 51 5
+ 127 3188
= 3189 1
+ 51 113
+ 127 5
+ 51 3192
= 3193 329
= 128 2542
spec 15 112 629
spec 3195 1 3196
refl 3191
law 3198
subst 3194 113 2543 3197 3199
+ 127 329
+ 51 128
= 3201 3202
+ 213 8
+ 5 391
= 3204 3205
all 3206
spec 34 112 629
spec 3207 51 3208
spec 3203 1 3209
subst 3190 3191 3182 3200 3210
= 3184 128
= 6 1
+ 1 51
spec 15 1 629
spec 14 51 3215
+ 5 51
= 1 3217
= 3217 1
+ 1 0
s 3220
+ 5 0
s 3222
= 3223 176
add0 1
law 3225
refl 3221
law 3227
subst 3224 3220 1 3226 3228
addS 1 0
law 3230
subst 3219 3221 176 3229 3231
refl 3214
law 3233
subst 3218 3214 176 3232 3234
subst 3213 3214 329 3216 3235
refl 3183
law 3237
subst 3212 176 329 3236 3238
subst 3186 3187 3182 3211 3239
subst 3185 3183 3182 3240 3238
+ 51 112
+ 3242 1
+ 51 127
+ 3244 5
= 3245 1
+ 3244 1
= 3247 3202
+ 3188 1
+ 51 8
= 3249 3250
all 3251
spec 23 51 629
spec 3252 112 3253
spec 3248 1 3254
subst 3246 3191 3182 3200 3255
= 3170 13
= 211 1
+ 112 51
spec 3195 51 3196
+ 127 51
= 1 3261
= 3261 1
+ 112 0
s 3264
+ 127 0
s 3266
= 3267 176
add0 112
law 3269
refl 3265
law 3271
subst 3268 3264 112 3270 3272
addS 112 0
law 3274
subst 3263 3265 234 3273 3275
refl 3259
law 3277
subst 3262 3259 234 3276 3278
subst 3258 3259 3242 3260 3279
refl 345
law 3281
subst 3257 234 3242 3280 3282
subst 3171 3243 3182 3256 3283
subst 3171 3182 3183 3241 3284
subst 3180 176 5 3181 3285
subst 3171 135 17 3179 3286
mp 2076 3169 3287
intro 3288
mp 3168 629 3289
intro 3290
gen 3291
mp 179 3164 3292
intro 3293
dne 3294
mp 2079 629 3295
intro 3296
= 112 1
= 112 113
subst 2563 1 0 629 2694
= 1 3264
+ 17 0
add0 17
law 3303
refl 3302
law 3305
subst 3301 3302 17 3304 3306
subst 3299 0 1 3300 3307
subst 3298 25 5 629 3308
mp 37 629 3309
intro 3310
dne 3311
mp 2079 629 3312
intro 3313
mp 175 3297 3314
intro 3315
dne 3316
mp 2079 629 3317
intro 3318
gen 3319
mp 107 629 3320
intro 3321
dne 3322
intro 3323
intro 3324
gen 3325
gen 3326
mp 199 3162 3327
intro 3328
imp 195 89
= 8 159
imp 3331 89
all 3332
imp 3333 89
imp 3330 3334
all 3335
imp 189 3336
all 3337
imp 97 89
= 8 0
imp 3340 89
all 3341
imp 3342 89
imp 3339 3343
all 3344
ind 189
spec 97 1 629
mp 97 629 3347
intro 3348
dne 3349
intro 3350
gen 3351
mp 3345 3346 3352
= 25 234
imp 3354 89
all 3355
imp 3356 89
= 8 211
imp 3358 89
all 3359
imp 3360 89
spec 166 1 629
spec 165 17 3362
= 128 5
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
= 8 127
imp 3369 89
all 3370
imp 3371 89
imp 3368 3372
spec 3373 1 629
= 212 6
imp 3375 89
all 3376
imp 3377 89
imp 3367 3378
spec 166 17 629
spec 3379 1 3380
mp 121 3381 629
subst 3138 176 5 3181 3382
mp 2079 629 3383
intro 3384
mp 3107 3374 3385
mp 2568 3363 3386
subst 3361 176 5 3181 3387
mp 3357 629 3388
intro 3389
gen 3390
mp 179 3164 3391
intro 3392
dne 3393
mp 3334 629 3394
intro 3395
= 8 234
imp 3397 89
all 3398
imp 3399 89
spec 97 6 629
subst 3400 0 1 3300 3401
mp 3334 629 3402
intro 3403
mp 175 3396 3404
intro 3405
dne 3406
intro 3407
gen 3408
intro 3409
gen 3410
mp 3338 3353 3411
mp 190 3329 3412
intro 3413
= 176 0
imp 3415 89
= 6 176
imp 3417 89
all 3418
imp 3419 89
imp 3416 3420
imp 181 3421
all 3422
= 0 0
imp 3424 89
= 0 176
imp 3426 89
all 3427
imp 3428 89
imp 3425 3429
ind 181
refl 0
law 3432
mp 3424 629 3433
intro 3434
dne 3435
intro 3436
mp 3430 3431 3437
= 176 176
spec 3418 1 629
refl 176
law 3441
mp 3439 3440 3442
intro 3443
intro 3444
intro 3445
gen 3446
mp 3423 3438 3447
mp 182 3414 3448
intro 3449
nz 1
law 3451
+ 5 176
= 3453 3222
+ 1 6
= 3455 3220
= 6 0
imp 3456 3457
+ 1 159
= 3459 13
= 159 5
imp 3460 3461
all 3462
spec 46 176 629
spec 3463 0 3464
spec 3458 5 3465
+ 17 6
= 3467 1
+ 159 5
= 3469 1
= 1 3302
add0 5
law 3472
refl 3222
law 3474
subst 3471 3222 5 3473 3475
subst 3470 5 3222 3476 629
+ 51 13
= 1 3469
+ 51 17
+ 3480 5
= 3481 1
+ 51 18
= 3483 329
= 25 42
spec 15 5 629
spec 3485 1 3486
refl 3250
law 3488
subst 3484 8 13 3487 3489
+ 3480 1
+ 51 25
= 3491 3492
spec 3252 5 3253
spec 3493 1 3494
subst 3482 3250 3478 3490 3495
= 3469 13
= 159 1
spec 3485 51 3486
+ 17 51
= 1 3500
= 3500 1
s 3302
= 3503 176
refl 3223
law 3505
subst 3504 3222 5 3473 3506
addS 5 0
law 3508
subst 3502 3223 6 3507 3509
refl 3217
law 3511
subst 3501 3217 6 3510 3512
subst 3498 3217 3188 3499 3513
refl 7
law 3515
subst 3497 6 3188 3514 3516
subst 3470 3249 3478 3496 3517
subst 3479 7 3478 3518 3516
+ 5 329
+ 17 3188
= 3521 1
+ 17 329
= 3523 3492
+ 112 8
+ 5 113
= 3525 3526
all 3527
spec 34 5 629
spec 3528 51 3529
spec 3524 1 3530
subst 3522 3250 3478 3490 3531
= 3467 25
refl 3453
law 3534
subst 3533 176 329 3236 3535
subst 3468 3520 3478 3532 3536
subst 3468 3478 7 3519 3537
subst 3468 7 3222 3477 3538
mp 3454 3466 3539
mp 3415 3452 3540
mp 89 629 3541
intro 3542
gen 3543
mp 170 629 3544
intro 3545
dne 3546
intro 3547
gen 3548
mp 173 3450 3549
intro 3550
= 345 159
imp 3552 89
all 3553
imp 3554 89
spec 3553 1 629
+ 234 5
= 3557 176
= 1 135
refl 25
law 3560
subst 3559 25 5 629 3561
subst 2564 5 25 3562 2691
= 3557 1
+ 51 42
s 25
s 135
= 1 3567
= 3567 1
+ 42 51
+ 5 112
+ 3571 51
= 3572 1
+ 1 3480
= 3520 3250
spec 34 1 629
spec 33 51 3576
spec 3575 17 3577
+ 1 3500
+ 5 3259
= 3580 8
= 113 2543
spec 15 17 629
spec 3582 51 3583
refl 3579
law 3585
subst 3581 3500 3480 3584 3586
+ 3571 1
= 3588 3526
spec 23 1 629
spec 22 17 3590
spec 3589 51 3591
subst 3573 3579 3574 3587 3592
subst 3573 3574 3565 3578 3593
s 42
= 1 3572
+ 42 0
s 3597
+ 3571 0
s 3599
= 3600 176
add0 42
law 3602
refl 3598
law 3604
subst 3601 3597 42 3603 3605
addS 42 0
law 3607
subst 3573 3598 3595 3606 3608
refl 3570
law 3610
subst 3596 3570 3595 3609 3611
= 3567 176
spec 3582 1 3583
refl 3566
law 3615
subst 3613 25 42 3614 3616
subst 3569 3595 3570 3612 3617
subst 3569 3570 3565 3594 3618
subst 3568 3566 3565 3619 3616
+ 3242 5
= 3621 1
+ 51 135
= 3623 329
refl 3492
law 3625
subst 3624 25 42 3614 3626
= 3243 3191
spec 3252 17 3253
spec 3628 1 3629
subst 3622 3492 3565 3627 3630
= 3557 13
= 234 1
= 1 3259
= 3259 1
= 3265 176
refl 3503
law 3637
subst 3636 3302 17 3304 3638
addS 17 0
law 3640
subst 3635 3503 159 3639 3641
refl 3500
law 3643
subst 3634 3500 159 3642 3644
subst 3633 3500 3480 3584 3645
refl 160
law 3647
subst 3632 159 3480 3646 3648
subst 3564 3491 3565 3631 3649
subst 3564 3565 3566 3620 3650
subst 3558 25 5 3563 3651
mp 161 3556 3652
intro 3653
mp 3555 629 3654
intro 3655
gen 3656
mp 107 629 3657
intro 3658
dne 3659
intro 3660
gen 3661
gen 3662
mp 167 3551 3663
intro 3664
* 213 112
+ 3666 1
= 3667 146
imp 3668 89
all 3669
imp 3670 89
* 514 127
+ 3672 1
= 3673 3666
imp 3674 89
all 3675
imp 3676 89
* 5 112
* 127 1
+ 3678 3679
+ 3666 3680
= 3681 146
spec 3675 3680 629
* 17 127
+ 3684 64
+ 3672 3685
* 1 112
= 3686 3687
+ 213 5
+ 514 17
= 1 3690
refl 3689
law 3692
subst 3691 3689 127 629 3693
subst 2508 127 3689 3694 2510
* 3690 5
+ 3684 3696
+ 3672 3697
* 3690 1
= 3698 3699
= 1 3192
refl 113
law 3702
subst 3701 113 17 629 3703
subst 3172 17 113 3704 3178
= 3698 1
* 1 213
* 112 213
+ 3678 3708
+ 3707 3709
+ 64 3710
* 3689 113
* 3690 3192
= 1 3713
= 3713 1
+ 5 213
* 3716 2543
+ 17 514
+ 5 127
* 3718 3719
= 3720 1
+ 64 3678
+ 3707 3708
+ 3722 3723
* 5 17
+ 3725 3684
* 5 514
* 127 514
+ 3727 3728
+ 3726 3729
= 3730 1
+ 3678 3723
+ 64 3732
+ 3684 3729
+ 3725 3734
+ 3725 1
= 3735 3736
+ 3727 1
+ 3684 3738
+ 3684 1
+ 3727 3740
= 3739 3741
+ 3708 8
+ 3708 1
+ 5 3744
= 3743 3745
all 3746
spec 34 3678 629
spec 3747 3707 3748
spec 3742 3708 3749
refl 3733
law 3751
subst 3737 3732 3710 3750 3752
+ 3726 1
+ 3725 3740
= 3754 3755
* 17 112
+ 3757 5
+ 3758 1
+ 3757 8
= 3759 3760
all 3761
spec 23 64 629
spec 3762 3678 3763
spec 3756 3723 3764
subst 3731 3733 3711 3753 3765
* 5 2543
* 213 2543
+ 3767 3768
* 17 3719
* 514 3719
+ 3770 3771
= 3772 1
+ 3722 3768
+ 3726 3771
= 3775 3754
= 3771 1
* 213 1
+ 3778 3666
* 514 5
+ 3780 3672
= 3781 1
+ 3707 3666
+ 3727 3672
= 3784 3738
* 514 1
* 1 514
= 3786 3787
spec 66 213 629
spec 3788 112 3789
refl 3783
law 3791
subst 3785 3666 3708 3790 3792
+ 1 3672
= 3781 3794
spec 3788 1 3789
refl 3779
law 3797
subst 3795 3778 3707 3796 3798
subst 3782 3783 3723 3793 3799
* 514 8
+ 3780 3786
= 3801 3802
* 630 8
* 630 5
* 630 1
+ 3805 3806
= 3804 3807
all 3808
spec 74 213 629
spec 3809 1 3810
spec 3803 112 3811
subst 3777 3779 3723 3800 3812
refl 3774
law 3814
subst 3776 3768 3723 3813 3815
+ 1 3771
= 3772 3817
= 3770 1
+ 59 3678
+ 69 3684
+ 1 3684
= 3821 3822
* 1 17
= 70 3824
spec 66 5 629
spec 3825 1 3826
refl 3820
law 3828
subst 3823 59 64 3827 3829
* 112 8
* 112 1
+ 148 3832
= 3831 3833
all 3834
spec 74 5 629
spec 3835 1 3836
spec 72 112 3837
subst 3819 3820 3722 3830 3838
refl 3769
law 3840
subst 3818 3767 3722 3839 3841
subst 3773 3774 3724 3816 3842
* 3718 1
+ 70 3786
= 3844 3845
* 135 1
+ 3832 59
= 3847 3848
all 3849
spec 80 5 629
spec 3850 213 3851
spec 3846 2543 3852
subst 3721 3769 3724 3843 3853
subst 3721 3724 3711 3766 3854
* 3716 113
* 3718 3192
= 3857 3844
refl 3856
law 3859
subst 3858 113 2543 3197 3860
* 1 3192
= 3713 3862
+ 514 1
+ 1 514
= 3864 3865
spec 15 213 629
spec 3866 5 3867
refl 3712
law 3869
subst 3863 3689 3716 3868 3870
subst 3715 3856 3717 3861 3871
subst 3715 3717 3711 3855 3872
subst 3714 3712 3711 3873 3870
+ 3707 3678
+ 64 3875
+ 3708 3876
+ 3727 3684
+ 3725 3878
+ 3728 3879
= 3880 1
+ 3708 3875
+ 64 3882
+ 3728 3878
+ 3725 3884
= 3885 3736
= 3884 1
+ 3708 3678
+ 3707 3888
+ 3728 3684
+ 3727 3890
= 3891 3738
+ 3728 1
+ 1 3728
= 3893 3894
spec 15 3708 629
spec 3895 3678 3896
refl 3889
law 3898
subst 3892 3888 3709 3897 3899
+ 3728 3738
+ 3727 3893
= 3901 3902
* 213 630
+ 3904 8
+ 3904 1
+ 5 3906
= 3905 3907
all 3908
spec 34 3708 629
spec 3909 3707 3910
spec 3903 3678 3911
subst 3887 3889 3710 3900 3912
refl 3883
law 3914
subst 3886 3882 3710 3913 3915
+ 3728 3736
+ 3725 3893
= 3917 3918
spec 3909 64 3910
spec 3919 3875 3920
subst 3881 3883 3711 3916 3921
* 3689 1
+ 3678 3923
+ 3708 3924
+ 3728 3697
= 3926 3893
= 3697 1
+ 64 3707
+ 3678 3929
+ 3725 3727
+ 3684 3931
= 3932 1
+ 3678 3707
+ 64 3934
+ 3684 3727
+ 3725 3936
= 3937 3736
= 3740 3822
spec 15 3678 629
spec 3939 3707 3940
refl 3935
law 3942
subst 3938 3934 3875 3941 3943
+ 3684 3736
= 3945 3755
spec 3747 64 3748
spec 3946 3707 3947
subst 3933 3935 3876 3944 3948
= 3697 3740
= 3696 1
* 3716 1
* 3718 5
= 3953 1
+ 59 3778
+ 69 3780
= 3956 1
+ 64 3778
+ 3725 3780
= 3959 3736
refl 3958
law 3961
subst 3960 3778 3707 3796 3962
+ 1 3780
= 3956 3964
refl 3955
law 3966
subst 3965 59 64 3827 3967
subst 3957 3958 3929 3963 3968
spec 3846 1 3852
subst 3954 3955 3929 3969 3970
= 3696 64
refl 3923
law 3973
subst 3972 3689 3716 3868 3974
subst 3951 3952 3929 3971 3975
refl 3924
law 3977
subst 3950 3923 3929 3976 3978
subst 3928 3930 3876 3949 3979
refl 3925
law 3981
subst 3927 3924 3876 3980 3982
+ 1 3697
= 3698 3984
+ 3666 3924
refl 3986
law 3987
subst 3985 3666 3708 3790 3988
subst 3706 3925 3877 3983 3989
subst 3706 3877 3711 3922 3990
subst 3706 3711 3712 3874 3991
subst 3700 113 17 3705 3992
subst 3688 3689 127 3695 3993
mp 3682 3683 3994
intro 3995
mp 3677 629 3996
intro 3997
gen 3998
mp 116 629 3999
intro 4000
dne 4001
mp 3671 629 4002
intro 4003
gen 4004
mp 131 629 4005
intro 4006
dne 4007
intro 4008
intro 4009
gen 4010
gen 4011
gen 4012
gen 4013
mp 158 3665 4014
intro 4015
+ 213 112
+ 4017 1
= 4018 133
imp 4019 89
all 4020
imp 4021 89
+ 514 127
+ 4023 1
= 4024 4017
imp 4025 89
all 4026
imp 4027 89
+ 4017 8
= 4029 133
spec 4026 8 629
+ 4023 18
= 4032 2543
+ 3690 1
= 4032 4034
= 4032 1
+ 112 213
+ 5 4037
+ 1 4038
+ 3689 113
+ 3690 3192
= 1 4041
= 4041 1
+ 3716 2543
+ 3718 3719
= 4045 1
+ 1 4037
+ 5 4047
spec 3528 1 3529
spec 32 4037 4049
+ 213 2543
+ 5 4051
+ 514 3719
+ 17 4053
= 4054 25
= 4053 1
+ 1 4017
+ 5 4023
= 4058 8
spec 3866 112 3867
refl 4057
law 4061
subst 4059 4017 4037 4060 4062
+ 514 8
+ 5 3864
= 4064 4065
+ 630 8
+ 5 797
= 4067 4068
all 4069
spec 34 213 629
spec 4070 1 4071
spec 4066 112 4072
subst 4056 4057 4047 4063 4073
refl 4052
law 4075
subst 4055 4051 4047 4074 4076
+ 3718 1
+ 17 3864
= 4078 4079
+ 135 1
= 4081 3525
all 4082
spec 23 5 629
spec 4083 213 4084
spec 4080 2543 4085
subst 4046 4052 4048 4077 4086
subst 4046 4048 4039 4050 4087
+ 3716 113
+ 3718 3192
= 4090 4078
refl 4089
law 4092
subst 4091 113 2543 3197 4093
+ 1 3192
= 4041 4095
refl 4040
law 4097
subst 4096 3689 3716 3868 4098
subst 4043 4089 4044 4094 4099
subst 4043 4044 4039 4088 4100
subst 4042 4040 4039 4101 4098
+ 4037 13
+ 127 514
+ 5 17
+ 4104 4105
= 4106 1
+ 1 3716
+ 112 4108
+ 5 3718
+ 127 4110
= 4111 1
+ 112 3716
+ 1 4113
+ 127 3718
+ 5 4115
= 4116 8
+ 127 25
+ 17 128
= 4118 4119
spec 3207 5 3208
spec 4120 213 4121
refl 4114
law 4123
subst 4117 4113 4038 4122 4124
+ 127 8
+ 5 128
= 4126 4127
spec 3207 1 3208
spec 4128 3716 4129
subst 4112 4114 4039 4125 4130
+ 213 13
+ 112 4132
+ 514 4105
+ 127 4134
= 4135 128
= 4134 1
+ 1 3689
+ 5 3690
= 4139 8
refl 4138
law 4141
subst 4140 3689 3716 3868 4142
spec 4066 5 4072
subst 4137 4138 4108 4143 4144
refl 4133
law 4146
subst 4136 4132 4108 4145 4147
+ 4104 1
+ 127 3864
= 4149 4150
+ 3689 1
= 4152 3204
all 4153
spec 23 112 629
spec 4154 213 4155
spec 4151 13 4156
subst 4107 4133 4109 4148 4157
subst 4107 4109 4039 4131 4158
+ 4037 8
+ 4104 18
= 4161 4149
refl 4160
law 4163
subst 4162 8 13 3487 4164
+ 1 18
= 4032 4166
refl 4029
law 4168
subst 4167 4017 4037 4060 4169
subst 4036 4160 4103 4165 4170
subst 4036 4103 4039 4159 4171
subst 4036 4039 4040 4102 4172
subst 4035 113 17 3705 4173
subst 4033 3689 127 3695 4174
mp 4030 4031 4175
intro 4176
mp 4028 629 4177
intro 4178
gen 4179
mp 116 629 4180
intro 4181
dne 4182
mp 4022 629 4183
intro 4184
gen 4185
mp 131 629 4186
intro 4187
dne 4188
intro 4189
intro 4190
gen 4191
gen 4192
gen 4193
gen 4194
mp 145 4016 4195
intro 4196
= 128 17
imp 4198 89
all 4199
imp 4200 89
= 391 112
imp 4202 89
all 4203
imp 4204 89
= 4126 17
spec 4203 8 629
+ 213 18
= 4208 1
= 4208 13
= 1 127
+ 213 17
= 1 4212
refl 3192
law 4214
subst 4213 3192 112 629 4215
refl 112
law 4217
subst 4211 112 3192 4216 4218
+ 1 3719
+ 3192 1
+ 4212 5
= 1 4222
= 4222 1
+ 3719 1
+ 17 213
+ 4226 5
= 4227 1
+ 5 2542
spec 32 127 4049
+ 17 3689
= 4231 25
= 391 2547
spec 15 127 629
spec 4233 1 4234
refl 4127
law 4236
subst 4232 128 2542 4235 4237
+ 4226 1
+ 17 391
= 4239 4240
spec 4083 127 4084
spec 4241 1 4242
subst 4228 4127 4229 4238 4243
subst 4228 4229 4220 4230 4244
= 4222 13
spec 4233 5 4234
refl 4221
law 4248
subst 4246 3192 3719 4247 4249
subst 4224 4225 4220 4245 4250
subst 4223 4221 4220 4251 4249
+ 127 13
+ 213 4105
= 4254 1
+ 5 4212
= 4256 8
refl 4095
law 4258
subst 4257 3192 3719 4247 4259
all 4066
spec 34 127 629
spec 4261 1 4262
spec 3206 5 4263
subst 4255 4095 4220 4260 4264
= 4208 391
refl 4126
law 4267
subst 4266 8 13 3487 4268
subst 4209 4253 4220 4265 4269
subst 4209 4220 4221 4252 4270
subst 4210 3192 112 4219 4271
subst 4209 113 17 3705 4272
mp 4206 4207 4273
intro 4274
mp 4205 629 4275
intro 4276
gen 4277
mp 116 629 4278
intro 4279
dne 4280
mp 4201 629 4281
intro 4282
gen 4283
mp 116 629 4284
intro 4285
dne 4286
intro 4287
intro 4288
gen 4289
gen 4290
gen 4291
mp 126 4197 4292
intro 4293
= 3222 1
spec 106 0 629
= 3302 1
subst 4297 5 1 629 3473
mp 4295 4296 4298
intro 4299
intro 4300
gen 4301
gen 4302
mp 111 4294 4303
intro 4304
= 3214 176
spec 100 51 629
= 1 6
subst 4308 176 329 3236 3442
subst 3219 329 176 4309 3216
mp 4306 4307 4310
intro 4311
gen 4312
mp 103 4305 4313
intro 4314
spec 95 1 629
spec 3 1 629
mp 3 4316 4317
intro 4318
gen 4319
mp 98 4315 4320
intro 4321
= 3220 1
spec 90 0 629
mp 4323 4324 3226
intro 4325
gen 4326
mp 93 4322 4327
intro 4328
* 69 176
* 5 176
* 17 4331
= 4330 4332
imp 84 4333
all 4334
* 59 0
* 1 0
* 5 4337
= 4336 4338
ind 84
* 69 0
= 4341 1
= 0 1
* 5 0
* 17 0
= 4345 70
= 1 4344
mul0 1
law 4348
refl 4337
law 4350
subst 4347 4337 0 4349 4351
refl 4344
law 4353
subst 4346 0 4337 4352 4354
= 1 4345
mul0 5
law 4357
subst 4356 4344 0 4358 4354
subst 4343 4344 4338 4355 4359
mul0 59
law 4361
subst 4342 0 4338 4360 4362
mp 4339 4340 4363
* 112 17
* 4365 6
= 4366 1
+ 82 69
* 4365 5
+ 4369 4365
= 4370 1
+ 83 69
* 112 69
+ 4373 4365
= 4374 1
+ 59 5
* 17 4376
+ 69 17
* 112 4378
= 4379 3832
* 17 6
= 1 4381
mulS 5 1
law 4383
refl 4331
law 4385
subst 4382 4331 4376 4384 4386
refl 4377
law 4388
subst 4380 4376 4331 4387 4389
= 1 4379
+ 69 1
* 112 4392
+ 4373 3832
= 4393 4394
* 127 8
* 127 5
+ 4397 3679
= 4396 4398
all 4399
spec 74 17 629
spec 4400 59 4401
spec 4395 5 4402
subst 4391 4377 4372 4403 4389
subst 4375 4377 4332 4390 4404
+ 1 4365
= 4370 4406
refl 4368
law 4408
subst 4407 82 83 629 4409
subst 4371 4372 4332 4405 4410
mulS 69 1
law 4412
subst 4367 4368 4332 4411 4413
intro 4414
gen 4415
mp 4335 4364 4416
gen 4417
gen 4418
mp 87 4329 4419
intro 4420
+ 112 17
* 4422 5
= 4423 1
* 1 18
* 5 4422
= 4426 1
+ 3824 64
+ 3678 3725
= 4429 1
+ 70 64
+ 148 3725
+ 148 1
= 4432 4433
spec 66 1 629
spec 65 5 4435
refl 4431
law 4437
subst 4434 64 59 4436 4438
+ 1 3725
= 4429 4440
spec 65 17 4435
refl 4428
law 4443
subst 4441 3824 70 4442 4444
subst 4430 4431 77 4439 4445
* 5 113
+ 3678 59
= 4447 4448
spec 74 1 629
spec 73 17 4450
spec 4449 5 4451
subst 4427 4428 77 4446 4452
* 4422 1
* 1 4422
= 4454 4455
spec 66 18 629
spec 4456 1 4457
subst 4424 4425 77 4453 4458
gen 4459
gen 4460
gen 4461
mp 81 4421 4462
intro 4463
* 17 3453
* 17 176
+ 69 4466
= 4465 4467
imp 72 4468
all 4469
* 5 3220
+ 59 4344
= 4471 4472
ind 72
* 17 3222
= 4475 1
= 69 1
+ 59 0
+ 69 0
= 4479 4392
refl 4478
law 4481
subst 4480 0 4344 4359 4482
= 1 4479
add0 59
law 4485
subst 4484 4478 59 4486 4482
subst 4477 4478 4472 4483 4487
= 4475 70
refl 4471
law 4490
subst 4489 3220 1 3226 4491
subst 4476 59 4472 4488 4492
mp 4473 4474 4493
* 112 3467
= 4495 1
* 17 9
* 112 586
= 4498 1
+ 68 17
* 112 18
+ 4501 112
= 4502 1
+ 71 17
+ 4365 148
+ 4505 112
= 4506 1
+ 70 17
+ 69 4508
+ 148 112
+ 4365 4510
+ 4365 1
= 4511 4512
* 112 6
= 1 4514
mulS 17 1
law 4516
refl 4466
law 4518
subst 4515 4466 4508 4517 4519
refl 4509
law 4521
subst 4513 4508 4466 4520 4522
+ 4505 1
+ 4365 4433
= 4524 4525
* 127 112
+ 4527 5
+ 4528 1
+ 4527 8
= 4529 4530
all 4531
spec 23 69 629
spec 4532 70 4533
spec 4526 17 4534
subst 4507 4509 4467 4523 4535
= 4502 2543
refl 4500
law 4538
subst 4537 68 71 629 4539
subst 4503 4504 4467 4536 4540
mulS 17 8
law 4542
subst 4499 4500 4467 4541 4543
= 4495 3832
addS 5 1
law 4546
refl 4465
law 4548
subst 4545 3453 9 4547 4549
subst 4496 4497 4467 4544 4550
intro 4551
gen 4552
mp 4470 4494 4553
gen 4554
gen 4555
mp 75 4464 4556
intro 4557
* 176 5
= 4331 4559
imp 65 4560
all 4561
= 4337 48
ind 65
= 4344 1
* 0 5
= 1 4566
spec 49 1 629
refl 48
law 4569
subst 4567 48 0 4568 4570
subst 4565 0 48 4571 4349
mp 4563 4564 4572
= 4381 1
= 4378 1
+ 64 5
* 6 17
= 1 4577
spec 62 1 629
spec 61 5 4579
refl 4559
law 4581
subst 4578 4559 4576 4580 4582
= 4378 42
refl 4376
law 4585
subst 4584 59 64 629 4586
subst 4575 4576 4559 4583 4587
subst 4574 4376 4559 4588 4384
intro 4589
gen 4590
mp 4562 4573 4591
gen 4592
mp 67 4558 4593
intro 4594
* 6 176
+ 4331 176
= 4596 4597
imp 61 4598
all 4599
* 176 0
+ 4337 0
= 4601 4602
ind 61
* 6 0
= 4605 1
+ 4344 0
= 1 4607
add0 4337
law 4609
refl 4602
law 4611
subst 4608 4602 4337 4610 4612
subst 4343 4337 4602 4613 4352
mul0 176
law 4615
subst 4606 0 4602 4614 4616
mp 4603 4604 4617
* 159 6
= 4619 1
+ 58 6
+ 419 159
= 4622 1
+ 60 6
+ 69 5
+ 4625 159
= 4626 1
+ 60 5
s 4628
+ 4625 17
s 4630
= 4631 1
+ 4376 1
s 4633
+ 4378 5
s 4635
= 4636 1
+ 4376 176
+ 4378 6
= 4639 3455
refl 4638
law 4641
subst 4640 4376 4331 4387 4642
= 1 4639
addS 4376 1
law 4645
subst 4644 4638 4634 4646 4642
subst 4637 4638 4597 4643 4647
= 4631 176
+ 4625 1
+ 4392 5
= 4650 4651
+ 4365 5
+ 4653 1
+ 4512 5
= 4654 4655
all 4656
spec 29 59 629
spec 4657 1 4658
spec 4652 5 4659
refl 4629
law 4661
subst 4649 4628 4633 4660 4662
subst 4632 4634 4597 4648 4663
addS 60 5
law 4665
subst 4627 4629 4597 4664 4666
= 4622 3459
refl 4621
law 4669
subst 4668 58 60 629 4670
subst 4623 4624 4597 4667 4671
mulS 6 1
law 4673
subst 4620 4621 4597 4672 4674
intro 4675
gen 4676
mp 4600 4618 4677
gen 4678
mp 63 4595 4679
intro 4680
* 51 176
= 4682 176
imp 56 4683
all 4684
* 51 0
= 4686 0
ind 56
mul0 51
law 4689
mp 4687 4688 4690
* 51 6
= 4692 1
+ 55 51
+ 330 51
= 4695 1
+ 55 0
s 4697
+ 330 0
s 4699
= 4700 1
s 55
= 331 176
refl 4702
law 4704
subst 4703 55 1 629 4705
= 4700 176
add0 55
law 4708
refl 4698
law 4710
subst 4707 4697 55 4709 4711
subst 4701 4702 176 4706 4712
addS 55 0
law 4714
subst 4696 4698 176 4713 4715
mulS 51 1
law 4717
subst 4693 4694 176 4716 4718
intro 4719
gen 4720
mp 4685 4691 4721
mp 57 4681 4722
intro 4723
* 5 51
= 4725 1
+ 4337 1
+ 4344 5
= 4728 1
= 4728 13
refl 4727
law 4731
subst 4730 4337 0 4349 4732
subst 4729 2 1 4317 4733
mulS 1 0
law 4735
subst 4726 4727 1 4734 4736
gen 4737
mp 54 4724 4738
intro 4739
* 0 176
= 4741 0
imp 49 4742
all 4743
* 0 0
= 4745 0
ind 49
mul0 0
law 4748
mp 4746 4747 4749
* 0 6
= 4751 1
+ 48 0
+ 4566 0
= 4754 1
add0 48
law 4756
subst 4755 48 0 629 4757
mulS 0 1
law 4759
subst 4752 4753 0 4758 4760
intro 4761
gen 4762
mp 4744 4750 4763
mp 50 4740 4764
intro 4765
= 113 25
imp 4767 2539
= 128 8
= 127 5
imp 4769 4770
all 4771
spec 40 17 629
spec 4772 5 4773
spec 4768 1 4774
= 135 1
= 3571 1
spec 14 5 3215
subst 4777 13 8 4778 629
subst 4776 42 8 4779 3614
mp 36 4775 4780
intro 4781
gen 4782
gen 4783
gen 4784
mp 47 4766 4785
intro 4786
+ 17 176
= 4788 3453
imp 4789 37
imp 38 4790
all 4791
= 3222 3220
imp 4793 104
ind 38
subst 4297 3220 1 3226 629
subst 2365 3222 1 4796 3476
intro 4797
mp 4794 4795 4798
= 3566 9
inj 25 8
law 4801
+ 112 6
= 4803 1
subst 4804 3453 9 4547 629
= 1 4803
addS 17 1
law 4807
refl 4788
law 4809
subst 4806 4788 3566 4808 4810
subst 3569 4788 9 4805 4811
mp 4800 4802 4812
mp 36 629 4813
intro 4814
intro 4815
gen 4816
mp 4792 4799 4817
gen 4818
gen 4819
mp 41 4787 4820
intro 4821
+ 112 18
= 4823 1
+ 4422 5
= 4825 1
+ 4105 1
+ 17 112
+ 4828 1
+ 17 113
= 4829 4830
spec 4083 17 4084
spec 4831 1 4832
= 4825 13
spec 3582 5 3583
refl 19
law 4836
subst 4834 18 4105 4835 4837
subst 4826 4827 31 4833 4838
= 1 4825
+ 4422 1
+ 112 25
= 4841 4842
= 4221 4126
all 4844
spec 23 17 629
spec 4845 5 4846
spec 4843 1 4847
subst 4840 19 20 4848 4837
subst 4824 19 31 4839 4849
gen 4850
gen 4851
gen 4852
mp 35 4822 4853
intro 4854
+ 17 13
+ 135 17
= 1 4857
spec 4845 1 4846
spec 4082 5 4859
refl 26
law 4861
subst 4858 26 4856 4860 4862
= 4823 113
refl 20
law 4865
subst 4864 8 13 3487 4866
subst 4824 4856 26 4863 4867
subst 4826 20 26 4868 4848
gen 4869
gen 4870
gen 4871
mp 30 4855 4872
intro 4873
+ 18 176
+ 17 3453
= 4875 4876
imp 21 4877
all 4878
+ 8 0
+ 5 3220
= 4880 4881
ind 21
+ 18 0
= 4884 1
= 18 25
= 1 3222
refl 3220
law 4888
subst 4887 3220 1 3226 4889
refl 8
law 4891
subst 4886 1 3220 4890 4892
add0 8
law 4894
subst 4885 8 4881 4893 4895
mp 4882 4883 4896
+ 4422 6
= 4898 1
s 19
s 4825
= 4901 1
s 20
s 4823
= 4904 1
+ 17 9
+ 112 586
= 4907 113
= 1 3467
subst 4909 3453 9 4547 3535
refl 4906
law 4911
subst 4908 9 3453 4910 4912
= 1 4907
addS 17 8
law 4915
subst 4914 4906 4903 4916 4912
subst 4905 4906 4876 4913 4917
= 4901 176
refl 4900
law 4920
subst 4919 19 20 629 4921
subst 4902 4903 4876 4918 4922
addS 18 1
law 4924
subst 4899 4900 4876 4923 4925
intro 4926
gen 4927
mp 4879 4897 4928
gen 4929
gen 4930
mp 24 4874 4931
intro 4932
+ 176 5
= 3453 4934
imp 14 4935
all 4936
= 3220 2
ind 14
+ 0 5
= 1 4940
refl 2
law 4942
subst 4941 2 1 4317 4943
subst 4295 1 2 4944 3226
mp 4938 4939 4945
= 586 1
s 13
+ 6 17
= 1 4949
spec 11 1 629
spec 10 5 4951
refl 4934
law 4953
subst 4950 4934 4948 4952 4954
= 586 176
refl 9
law 4957
subst 4956 8 13 629 4958
subst 4947 4948 4934 4955 4959
subst 3468 9 4934 4960 4547
intro 4961
gen 4962
mp 4937 4946 4963
gen 4964
mp 16 4933 4965
intro 4966
+ 6 176
s 3453
= 4968 4969
imp 10 4970
all 4971
+ 176 0
= 4973 3221
ind 10
+ 6 0
= 4976 1
subst 3417 1 3220 4890 3442
add0 176
law 4979
subst 4977 176 3221 4978 4980
mp 4974 4975 4981
+ 159 6
= 4983 1
s 7
s 3469
= 4986 1
s 9
s 586
= 4989 176
refl 4988
law 4991
subst 4990 9 3453 4910 4992
= 4986 176
refl 4985
law 4995
subst 4994 7 9 629 4996
subst 4987 4988 4969 4993 4997
addS 6 1
law 4999
subst 4984 4985 4969 4998 5000
intro 5001
gen 5002
mp 4972 4982 5003
gen 5004
mp 12 4967 5005
intro 5006
+ 0 176
= 5008 176
imp 3 5009
all 5010
+ 0 0
= 5012 0
ind 3
add0 0
law 5015
mp 5013 5014 5016
+ 0 6
= 5018 1
s 2
s 4940
= 5021 176
refl 5020
law 5023
subst 5022 2 1 629 5024
addS 0 1
law 5026
subst 5019 5020 176 5025 5027
intro 5028
gen 5029
mp 5011 5017 5030
mp 4 5007 5031"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n3)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n6 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n3))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n6 = (n7 * n8)))))) ∧ (n4 = (n5 + n6)))))))))))) :=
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
