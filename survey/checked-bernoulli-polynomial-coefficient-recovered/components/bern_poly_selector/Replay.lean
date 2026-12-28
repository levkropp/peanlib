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
v n4
s 4
v n6
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n7
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
v n5
s 24
+ 25 2
= 26 4
imp 27 10
all 28
imp 29 10
z
= 2 31
imp 30 32
+ 4 2
= 34 24
imp 35 10
all 36
imp 37 10
v n3
+ 14 39
v n8
= 40 41
s 31
s 43
+ 44 2
v n1
* 43 46
s 47
= 45 48
imp 49 10
all 50
imp 51 10
* 2 48
+ 53 43
= 0 54
imp 55 10
all 56
imp 57 10
imp 58 10
imp 52 59
imp 60 10
v n13
= 3 62
imp 63 10
all 64
imp 65 10
s 46
+ 67 2
* 1 39
s 69
= 68 70
imp 71 10
all 72
imp 73 10
* 2 70
+ 75 46
= 4 76
imp 77 10
all 78
imp 79 10
imp 80 10
imp 74 81
imp 82 10
* 1 46
s 84
+ 85 2
s 1
* 87 39
s 88
= 86 89
imp 90 10
all 91
imp 92 10
* 2 89
+ 94 84
= 4 95
imp 96 10
all 97
imp 98 10
imp 99 10
imp 93 100
imp 101 10
imp 83 102
imp 66 103
all 104
all 105
v n11
s 107
* 108 46
s 109
= 26 110
imp 111 10
all 112
imp 113 10
* 2 110
+ 115 24
= 0 116
imp 117 10
all 118
imp 119 10
imp 120 10
imp 114 121
imp 122 10
imp 123 10
imp 106 124
imp 125 10
imp 126 10
imp 61 127
imp 128 10
imp 129 10
all 130
imp 131 10
imp 132 10
all 133
imp 134 10
v n12
= 3 136
imp 137 10
all 138
imp 139 10
imp 140 103
all 141
all 142
+ 5 2
v n10
s 145
* 146 46
s 147
= 144 148
imp 149 10
all 150
imp 151 10
* 2 148
+ 153 4
= 0 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 152 159
imp 160 10
imp 161 10
imp 143 162
imp 163 10
imp 164 10
imp 61 165
imp 166 10
imp 167 10
all 168
imp 169 10
imp 170 10
all 171
imp 172 10
= 3 41
imp 174 10
all 175
imp 176 10
imp 177 103
all 178
all 179
s 39
+ 181 2
s 6
* 183 46
s 184
= 182 185
imp 186 10
all 187
imp 188 10
* 2 185
+ 190 39
= 0 191
imp 192 10
all 193
imp 194 10
imp 195 10
imp 189 196
imp 197 10
imp 198 10
imp 180 199
imp 200 10
imp 201 10
imp 61 202
imp 203 10
imp 204 10
all 205
imp 206 10
imp 207 10
all 208
imp 209 10
* 46 2
* 211 4
= 212 0
imp 213 10
imp 210 214
imp 215 10
imp 216 10
imp 173 217
imp 218 10
imp 219 10
imp 135 220
imp 221 10
imp 222 10
imp 42 223
imp 224 10
imp 225 10
all 226
imp 227 10
imp 228 10
all 229
imp 230 10
imp 231 10
all 232
imp 233 10
imp 234 10
all 235
imp 236 10
imp 38 237
imp 238 10
imp 33 239
imp 240 10
= 0 211
imp 242 10
imp 241 243
imp 244 10
imp 245 10
imp 23 246
imp 247 10
imp 248 10
all 249
imp 250 10
imp 251 10
all 252
imp 253 10
+ 43 2
= 255 48
imp 256 10
all 257
imp 258 10
+ 53 31
= 0 260
imp 261 10
all 262
imp 263 10
imp 264 10
imp 259 265
imp 266 10
* 5 46
s 268
= 182 269
imp 270 10
all 271
imp 272 10
* 2 269
+ 274 39
= 0 275
imp 276 10
all 277
imp 278 10
imp 279 10
imp 273 280
imp 281 10
= 68 24
imp 283 10
all 284
imp 285 10
* 181 4
s 287
= 3 288
imp 289 10
all 290
imp 291 10
* 2 288
+ 293 0
= 24 294
imp 295 10
all 296
imp 297 10
imp 298 10
imp 292 299
imp 300 10
= 0 41
* 25 62
s 303
= 3 304
imp 305 10
all 306
imp 307 10
v n14
* 2 304
+ 310 0
= 309 311
imp 312 10
all 313
imp 314 10
imp 315 10
imp 308 316
imp 317 10
s 136
+ 319 2
= 320 24
imp 321 10
all 322
imp 323 10
imp 324 32
+ 24 2
= 326 136
imp 327 10
all 328
imp 329 10
+ 41 39
v n15
= 331 332
v n20
= 3 334
imp 335 10
all 336
imp 337 10
imp 338 103
all 339
all 340
v n18
s 342
* 343 46
s 344
= 26 345
imp 346 10
all 347
imp 348 10
* 2 345
+ 350 24
= 0 351
imp 352 10
all 353
imp 354 10
imp 355 10
imp 349 356
imp 357 10
imp 358 10
imp 341 359
imp 360 10
imp 361 10
imp 61 362
imp 363 10
imp 364 10
all 365
imp 366 10
imp 367 10
all 368
imp 369 10
= 144 110
imp 371 10
all 372
imp 373 10
+ 115 4
= 0 375
imp 376 10
all 377
imp 378 10
imp 379 10
imp 374 380
imp 381 10
imp 382 10
imp 106 383
imp 384 10
imp 385 10
imp 61 386
imp 387 10
imp 388 10
all 389
imp 390 10
imp 391 10
all 392
imp 393 10
imp 394 217
imp 395 10
imp 396 10
imp 370 397
imp 398 10
imp 399 10
imp 333 400
imp 401 10
imp 402 10
all 403
imp 404 10
imp 405 10
all 406
imp 407 10
imp 408 10
all 409
imp 410 10
imp 411 10
all 412
imp 413 10
imp 330 414
imp 415 10
imp 325 416
imp 417 10
imp 418 243
imp 419 10
imp 420 10
imp 318 421
imp 422 10
imp 423 10
all 424
imp 425 10
imp 426 10
all 427
imp 428 10
imp 302 429
imp 302 10
imp 431 32
imp 432 10
imp 430 433
imp 434 10
+ 0 46
s 436
+ 437 2
s 181
* 439 4
s 440
= 438 441
imp 442 10
all 443
imp 444 10
* 2 441
+ 446 436
= 24 447
imp 448 10
all 449
imp 450 10
imp 451 10
imp 445 452
imp 453 10
imp 454 10
imp 435 455
imp 456 10
imp 457 10
imp 301 458
imp 459 10
imp 460 10
all 461
imp 462 10
imp 463 10
all 464
imp 465 10
imp 286 466
all 467
imp 468 10
imp 282 469
imp 470 10
imp 471 10
imp 267 472
imp 473 10
imp 474 10
all 475
imp 476 10
imp 477 10
all 478
imp 479 10
= 144 0
imp 481 10
all 482
imp 483 10
= 2 0
imp 484 485
+ 0 2
= 487 4
imp 488 10
all 489
imp 490 10
imp 491 32
imp 492 10
imp 486 493
imp 494 10
imp 480 495
all 496
all 497
imp 254 498
all 499
all 500
all 501
all 502
all 503"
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
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
+ 51 1
* 51 5
s 357
= 356 358
imp 359 89
all 360
imp 361 89
* 1 358
+ 363 0
= 17 364
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
+ 261 1
= 372 358
imp 373 89
all 374
imp 375 89
+ 363 112
= 17 377
imp 378 89
all 379
imp 380 89
imp 381 89
imp 376 382
imp 383 89
= 7 0
imp 385 89
all 386
imp 387 89
v n6
= 17 389
v n11
* 241 391
s 392
= 169 393
imp 394 89
all 395
imp 396 89
v n12
* 1 393
+ 399 17
= 398 400
imp 401 89
all 402
imp 403 89
imp 404 89
imp 397 405
imp 406 89
v n10
s 408
+ 409 1
= 410 240
imp 411 89
all 412
imp 413 89
imp 414 191
+ 240 1
= 416 408
imp 417 89
all 418
imp 419 89
v n8
+ 421 112
v n13
= 422 423
s 51
+ 425 1
= 426 358
imp 427 89
all 428
imp 429 89
+ 363 51
= 17 431
imp 432 89
all 433
imp 434 89
imp 435 89
imp 430 436
imp 437 89
v n18
= 169 439
imp 440 89
all 441
imp 442 89
* 168 5
s 444
+ 445 1
s 168
* 447 112
s 448
= 446 449
imp 450 89
all 451
imp 452 89
* 1 449
+ 454 444
= 127 455
imp 456 89
all 457
imp 458 89
imp 459 89
imp 453 460
imp 461 89
imp 307 462
imp 443 463
all 464
all 465
+ 241 1
v n16
s 468
* 469 5
s 470
= 467 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 240
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 466 485
imp 486 89
imp 487 89
imp 438 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 423
imp 497 89
all 498
imp 499 89
imp 500 463
all 501
all 502
s 391
* 504 5
s 505
= 239 506
imp 507 89
all 508
imp 509 89
* 1 506
+ 511 127
= 17 512
imp 513 89
all 514
imp 515 89
imp 516 89
imp 510 517
imp 518 89
imp 519 89
imp 503 520
imp 521 89
imp 522 89
imp 438 523
imp 524 89
imp 525 89
all 526
imp 527 89
imp 528 89
all 529
imp 530 89
= 169 421
imp 532 89
all 533
imp 534 89
imp 535 463
all 536
all 537
s 389
* 539 5
s 540
= 372 541
imp 542 89
all 543
imp 544 89
* 1 541
+ 546 112
= 17 547
imp 548 89
all 549
imp 550 89
imp 551 89
imp 545 552
imp 553 89
imp 554 89
imp 538 555
imp 556 89
imp 557 89
imp 438 558
imp 559 89
imp 560 89
all 561
imp 562 89
imp 563 89
all 564
imp 565 89
* 59 127
= 567 17
imp 568 89
imp 566 569
imp 570 89
imp 571 89
imp 531 572
imp 573 89
imp 574 89
imp 496 575
imp 576 89
imp 577 89
imp 424 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 583 89
all 584
imp 585 89
imp 586 89
all 587
imp 588 89
imp 589 89
all 590
imp 591 89
imp 420 592
imp 593 89
imp 415 594
imp 595 89
= 17 59
imp 597 89
imp 596 598
imp 599 89
imp 600 89
imp 407 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 606 89
all 607
imp 608 89
imp 390 609
imp 390 89
imp 611 191
imp 612 89
imp 610 613
imp 614 89
s 18
+ 616 1
s 261
* 618 127
s 619
= 617 620
imp 621 89
all 622
imp 623 89
* 1 620
+ 625 18
= 240 626
imp 627 89
all 628
imp 629 89
imp 630 89
imp 624 631
imp 632 89
imp 633 89
imp 615 634
imp 635 89
imp 636 89
imp 336 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 642 89
all 643
imp 644 89
imp 388 645
all 646
imp 647 89
imp 384 648
imp 649 89
imp 650 89
imp 371 651
imp 652 89
imp 653 89
all 654
imp 655 89
imp 656 89
all 657
imp 658 89
imp 659 191
all 660
all 661
all 662
all 663
all 664
s 238
* 666 5
s 667
= 372 668
imp 669 89
all 670
imp 671 89
* 1 668
+ 673 112
= 17 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 672 679
imp 680 89
= 7 241
imp 682 89
all 683
imp 684 89
v n7
= 17 686
* 241 398
s 688
= 169 689
imp 690 89
all 691
imp 692 89
* 1 689
+ 694 17
= 423 695
imp 696 89
all 697
imp 698 89
imp 699 89
imp 693 700
imp 701 89
+ 504 1
= 703 240
imp 704 89
all 705
imp 706 89
imp 707 191
= 416 391
imp 709 89
all 710
imp 711 89
v n14
= 422 713
v n19
= 169 715
imp 716 89
all 717
imp 718 89
imp 719 463
all 720
all 721
v n17
s 723
* 724 5
s 725
= 467 726
imp 727 89
all 728
imp 729 89
* 1 726
+ 731 240
= 17 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 730 737
imp 738 89
imp 739 89
imp 722 740
imp 741 89
imp 742 89
imp 438 743
imp 744 89
imp 745 89
all 746
imp 747 89
imp 748 89
all 749
imp 750 89
imp 751 575
imp 752 89
imp 753 89
imp 714 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 759 89
all 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
imp 712 768
imp 769 89
imp 708 770
imp 771 89
imp 772 598
imp 773 89
imp 774 89
imp 702 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 687 783
imp 687 89
imp 785 191
imp 786 89
imp 784 787
imp 788 89
imp 789 634
imp 790 89
imp 791 89
imp 336 792
imp 793 89
imp 794 89
all 795
imp 796 89
imp 797 89
all 798
imp 799 89
imp 685 800
all 801
imp 802 89
imp 681 803
imp 804 89
imp 805 89
imp 371 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
= 239 541
imp 815 89
all 816
imp 817 89
+ 546 127
= 17 819
imp 820 89
all 821
imp 822 89
imp 823 89
imp 818 824
imp 825 89
= 7 686
imp 827 89
all 828
imp 829 89
v n9
= 17 831
* 241 713
s 833
= 169 834
imp 835 89
all 836
imp 837 89
v n15
* 1 834
+ 840 17
= 839 841
imp 842 89
all 843
imp 844 89
imp 845 89
imp 838 846
imp 847 89
s 423
+ 849 1
= 850 240
imp 851 89
all 852
imp 853 89
imp 854 191
= 416 423
imp 856 89
all 857
imp 858 89
= 422 468
v n21
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 463
all 866
all 867
s 715
* 869 5
s 870
= 467 871
imp 872 89
all 873
imp 874 89
* 1 871
+ 876 240
= 17 877
imp 878 89
all 879
imp 880 89
imp 881 89
imp 875 882
imp 883 89
imp 884 89
imp 868 885
imp 886 89
imp 887 89
imp 438 888
imp 889 89
imp 890 89
all 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 575
imp 897 89
imp 898 89
imp 860 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 904 89
all 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 859 913
imp 914 89
imp 855 915
imp 916 89
imp 917 598
imp 918 89
imp 919 89
imp 848 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 832 928
imp 832 89
imp 930 191
imp 931 89
imp 929 932
imp 933 89
imp 934 634
imp 935 89
imp 936 89
imp 336 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 830 945
all 946
imp 947 89
imp 826 948
imp 949 89
imp 950 89
imp 371 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
= 112 127
* 539 831
s 961
= 169 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 17
= 408 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
s 421
+ 976 1
= 977 389
imp 978 89
all 979
imp 980 89
imp 981 191
+ 389 1
= 983 421
imp 984 89
all 985
imp 986 89
+ 831 112
= 988 391
= 169 468
imp 990 89
all 991
imp 992 89
imp 993 463
all 994
all 995
s 713
* 997 5
s 998
= 467 999
imp 1000 89
all 1001
imp 1002 89
* 1 999
+ 1004 240
= 17 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1003 1010
imp 1011 89
imp 1012 89
imp 996 1013
imp 1014 89
imp 1015 89
imp 438 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
= 169 713
imp 1025 89
all 1026
imp 1027 89
imp 1028 463
all 1029
all 1030
s 398
* 1032 5
s 1033
= 239 1034
imp 1035 89
all 1036
imp 1037 89
* 1 1034
+ 1039 127
= 17 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1038 1045
imp 1046 89
imp 1047 89
imp 1031 1048
imp 1049 89
imp 1050 89
imp 438 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 572
imp 1060 89
imp 1061 89
imp 1024 1062
imp 1063 89
imp 1064 89
imp 989 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 987 1079
imp 1080 89
imp 982 1081
imp 1082 89
imp 1083 598
imp 1084 89
imp 1085 89
imp 975 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 960 1094
imp 960 89
imp 1096 191
imp 1097 89
imp 1095 1098
imp 1099 89
= 17 8
imp 1101 89
imp 1100 1102
imp 1103 89
imp 1104 89
imp 959 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 814 1113
all 1114
all 1115
all 1116
all 1117
all 1118
all 1119
imp 186 89
imp 1121 204
all 1122
all 1123
= 169 0
imp 1125 89
all 1126
imp 1127 89
imp 1128 463
all 1129
all 1130
imp 438 89
imp 1131 1132
imp 1133 89
imp 1134 89
imp 438 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
= 356 6
imp 1144 89
all 1145
imp 1146 89
all 1147
= 356 17
imp 1149 89
all 1150
imp 1151 89
= 356 5
imp 1153 89
all 1154
imp 1155 89
= 356 69
imp 1157 89
all 1158
imp 1159 89
imp 1156 1160
imp 1152 1161
all 1162
all 1163
* 112 1
= 1165 17
imp 1166 89
all 1167
imp 1168 89
= 1165 69
imp 1170 89
all 1171
imp 1172 89
imp 1169 1173
all 1174
all 1175
all 1176
imp 173 108
all 1178
all 1179
= 25 69
imp 1181 89
all 1182
imp 1183 89
imp 1156 1184
all 1185
all 1186
= 8 112
imp 1188 89
all 1189
imp 1190 89
= 59 17
imp 1192 89
all 1193
imp 1194 89
imp 1191 1195
imp 1156 1196
all 1197
imp 121 89
imp 1198 1199
imp 1200 89
imp 1201 89
imp 1156 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
all 1207
all 1208
= 279 17
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 278 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
all 1219
all 1220
imp 316 307
all 1222
all 1223
all 1224
all 1225
imp 307 89
all 1227
imp 1228 89
all 1229
all 1230
all 1231
imp 1156 197
all 1233
* 5 5
* 5 1235
s 1236
= 58 1237
imp 1238 89
all 1239
imp 1240 89
imp 1156 1241
all 1242
* 112 17
* 1244 59
* 148 70
= 1245 1246
all 1247
all 1248
all 1249
all 1250
= 356 127
imp 1252 89
all 1253
imp 1254 89
= 8 127
imp 1256 89
all 1257
imp 1258 89
= 59 240
imp 1260 89
all 1261
imp 1262 89
imp 1259 1263
imp 1156 1264
all 1265
= 25 112
imp 1267 89
all 1268
imp 1269 89
* 168 240
s 1271
* 1272 5
* 261 240
s 1274
* 1275 1
s 1276
= 1273 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 234 1284
imp 1270 1285
imp 1266 1286
imp 1255 1287
all 1288
all 1289
all 1290
all 1291
s 70
* 5 1293
+ 1294 1
* 17 1295
s 1296
s 69
* 1298 1293
= 1297 1299
all 1300
all 1301
all 1302
= 59 112
imp 1304 89
all 1305
imp 1306 89
imp 204 1307
imp 1156 1308
all 1309
= 7 112
imp 1311 89
all 1312
imp 1313 89
* 6 127
s 1315
* 1316 1
* 323 17
s 1318
= 1317 1319
imp 1320 89
all 1321
imp 1322 89
imp 1314 1323
all 1324
imp 1325 89
all 1326
imp 1327 89
imp 1310 1328
imp 1152 1329
all 1330
all 1331
s 266
+ 1244 5
* 1333 1334
+ 17 1335
* 1 1334
+ 1337 17
* 1338 261
+ 1339 5
= 1336 1340
all 1341
all 1342
all 1343
all 1344
* 323 1
= 1346 5
imp 1347 89
all 1348
imp 1349 89
+ 240 5
= 1351 329
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 327 1356
imp 1357 89
imp 1350 1358
imp 336 1359
all 1360
all 1361
all 1362
all 1363
all 1364
= 356 112
imp 1366 89
all 1367
imp 1368 89
= 59 127
imp 1370 89
all 1371
imp 1372 89
imp 1191 1373
imp 1156 1374
all 1375
= 5 329
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 327 1381
imp 1382 89
= 169 240
imp 1384 89
all 1385
imp 1386 89
* 168 389
s 1388
= 7 1389
imp 1390 89
all 1391
imp 1392 89
* 1 1389
+ 1394 5
= 686 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1393 1400
imp 1401 89
= 112 1395
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1393 1407
imp 1408 89
imp 1402 1409
imp 1387 1410
all 1411
all 1412
imp 1413 89
imp 1383 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1191 1419
imp 1376 1420
imp 1369 1421
all 1422
all 1423
all 1424
all 1425
imp 307 1259
all 1427
all 1428
all 1429
all 1430
= 128 5
imp 1432 89
all 1433
imp 1434 89
* 168 127
s 1436
= 7 1437
imp 1438 89
all 1439
imp 1440 89
* 1 1437
+ 1442 5
= 112 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1441 1448
imp 1449 89
imp 1402 1450
imp 1387 1451
all 1452
all 1453
imp 1454 89
all 1455
imp 1456 89
imp 1435 1457
imp 1198 1458
imp 1156 1459
all 1460
all 1461
all 1462
all 1463
s 246
= 372 1465
imp 1466 89
all 1467
imp 1468 89
* 1 1465
+ 1470 112
= 17 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1469 1476
imp 1477 89
= 169 389
imp 1479 89
all 1480
imp 1481 89
* 168 686
s 1483
= 7 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 5
= 421 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 307
imp 1482 1498
all 1499
all 1500
imp 1501 89
imp 1478 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
all 1510
all 1511
all 1512
all 1513
* 168 421
s 1515
= 7 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 5
= 831 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
imp 1529 1402
imp 1387 1530
all 1531
all 1532
= 169 112
imp 1534 89
all 1535
imp 1536 89
= 240 1443
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1441 1542
imp 1543 89
imp 1544 1402
imp 1537 1545
imp 1533 1546
all 1547
all 1548
all 1549
all 1550
all 1551
all 1552
all 1553
imp 1482 463
all 1555
all 1556
imp 1478 89
imp 1557 1558
imp 1559 89
imp 1560 89
imp 438 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
= 169 539
imp 1570 89
all 1571
imp 1572 89
imp 1573 463
all 1574
all 1575
* 238 112
s 1577
+ 1578 1
= 1579 668
imp 1580 89
all 1581
imp 1582 89
+ 673 1577
= 17 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1583 1589
imp 1590 89
imp 1591 89
imp 1576 1592
imp 1593 89
imp 1594 89
imp 438 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1569 1603
all 1604
all 1605
imp 1569 89
all 1607
imp 1608 89
all 1609
imp 384 89
imp 1131 1611
imp 1612 89
imp 1613 89
imp 438 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
= 1 51
imp 1622 1623
all 1624
imp 681 89
imp 1576 1626
imp 1627 89
imp 1628 89
imp 438 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
= 169 686
imp 1638 89
all 1639
imp 1640 89
imp 1641 463
all 1642
all 1643
* 241 5
s 1645
= 372 1646
imp 1647 89
all 1648
imp 1649 89
* 1 1646
+ 1651 112
= 17 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1650 1657
imp 1658 89
imp 1659 89
imp 1644 1660
imp 1661 89
imp 1662 89
imp 438 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
* 168 1
= 5 1672
imp 1673 89
imp 1671 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1637 1679
all 1680
all 1681
imp 1569 1156
all 1683
all 1684
= 239 1646
imp 1686 89
all 1687
imp 1688 89
+ 1651 127
= 17 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1689 1695
imp 1696 89
imp 1697 89
imp 1644 1698
imp 1699 89
imp 1700 89
imp 438 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1671 104
imp 1709 1710
all 1711
all 1712
all 1713
s 686
+ 1715 1
= 1716 389
imp 1717 89
all 1718
imp 1719 89
= 127 0
imp 1720 1721
= 983 686
imp 1723 89
all 1724
imp 1725 89
= 988 408
= 169 839
imp 1728 89
all 1729
imp 1730 89
imp 1731 463
all 1732
all 1733
* 849 5
s 1735
= 467 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 240
= 17 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
imp 1749 89
imp 1734 1750
imp 1751 89
imp 1752 89
imp 438 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
* 59 421
= 1762 17
imp 1763 89
imp 566 1764
imp 1765 89
imp 1766 89
imp 1059 1767
imp 1768 89
imp 1769 89
imp 1761 1770
imp 1771 89
imp 1772 89
imp 1727 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1726 1787
imp 1788 89
imp 1722 1789
imp 1790 89
+ 240 112
= 1792 389
= 169 391
imp 1794 89
all 1795
imp 1796 89
imp 1797 463
all 1798
all 1799
s 831
* 1801 5
s 1802
= 467 1803
imp 1804 89
all 1805
imp 1806 89
* 1 1803
+ 1808 240
= 17 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1807 1814
imp 1815 89
imp 1816 89
imp 1800 1817
imp 1818 89
imp 1819 89
imp 438 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
= 169 408
imp 1829 89
all 1830
imp 1831 89
imp 1832 463
all 1833
all 1834
* 976 5
s 1836
= 239 1837
imp 1838 89
all 1839
imp 1840 89
* 1 1837
+ 1842 127
= 17 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1841 1848
imp 1849 89
imp 1850 89
imp 1835 1851
imp 1852 89
imp 1853 89
imp 438 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 566 568
imp 1862 1863
imp 1828 1864
imp 1793 1865
imp 1791 1866
all 1867
all 1868
all 1869
all 1870
all 1871
all 1872
all 1873
= 372 17
imp 1875 89
all 1876
imp 1877 89
imp 1878 191
imp 1862 572
imp 1880 89
imp 1881 89
imp 1828 1882
imp 1883 89
imp 1884 89
imp 1793 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1270 1899
imp 1900 89
imp 1879 1901
imp 1902 89
imp 1903 191
imp 1878 1904
all 1905
all 1906
all 1907
= 239 112
imp 1909 89
all 1910
imp 1911 89
= 5 0
imp 1912 1913
= 113 127
imp 1915 89
all 1916
imp 1917 89
+ 389 112
= 1919 686
= 169 398
imp 1921 89
all 1922
imp 1923 89
imp 1924 463
all 1925
all 1926
* 409 5
s 1928
= 467 1929
imp 1930 89
all 1931
imp 1932 89
* 1 1929
+ 1934 240
= 17 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1933 1940
imp 1941 89
imp 1942 89
imp 1927 1943
imp 1944 89
imp 1945 89
imp 438 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
= 239 1803
imp 1955 89
all 1956
imp 1957 89
+ 1808 127
= 17 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1958 1964
imp 1965 89
imp 1966 89
imp 1800 1967
imp 1968 89
imp 1969 89
imp 438 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
* 59 240
= 1979 17
imp 1980 89
imp 566 1981
imp 1982 89
imp 1983 89
imp 1978 1984
imp 1985 89
imp 1986 89
imp 1954 1987
imp 1988 89
imp 1989 89
imp 1920 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 1918 2004
imp 2005 89
imp 1914 2006
imp 2007 89
imp 1912 191
imp 1978 572
imp 2010 89
imp 2011 89
imp 1954 2012
imp 2013 89
imp 2014 89
imp 1920 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 1918 2029
imp 2030 89
imp 2009 2031
imp 2032 89
imp 2033 104
imp 2008 2034
all 2035
all 2036
all 2037
all 2038
* 241 686
s 2040
= 169 2041
imp 2042 89
all 2043
imp 2044 89
* 1 2041
+ 2046 17
= 421 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2045 2052
imp 2053 89
+ 539 1
= 2055 240
imp 2056 89
all 2057
imp 2058 89
imp 2059 191
= 416 389
imp 2061 89
all 2062
imp 2063 89
= 422 831
= 467 1034
imp 2066 89
all 2067
imp 2068 89
+ 1039 240
= 17 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2069 2075
imp 2076 89
imp 2077 89
imp 1031 2078
imp 2079 89
imp 2080 89
imp 438 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 575
imp 2090 89
imp 2091 89
imp 2065 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2064 2106
imp 2107 89
imp 2060 2108
imp 2109 89
= 112 59
imp 2111 89
imp 2110 2112
imp 2113 89
imp 2114 89
imp 2054 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2110 598
imp 2124 89
imp 2125 89
imp 2054 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 104
imp 2123 2135
all 2136
all 2137
all 2138
all 2139
all 2140
all 2141
= 7 240
imp 2143 89
all 2144
imp 2145 89
= 17 421
* 241 423
s 2148
= 169 2149
imp 2150 89
all 2151
imp 2152 89
* 1 2149
+ 2154 17
= 713 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2153 2160
imp 2161 89
+ 1032 1
= 2163 240
imp 2164 89
all 2165
imp 2166 89
imp 2167 191
= 416 398
imp 2169 89
all 2170
imp 2171 89
= 422 839
v n20
= 169 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 463
all 2179
all 2180
s 439
* 2182 5
s 2183
= 467 2184
imp 2185 89
all 2186
imp 2187 89
* 1 2184
+ 2189 240
= 17 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2188 2195
imp 2196 89
imp 2197 89
imp 2181 2198
imp 2199 89
imp 2200 89
imp 438 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 575
imp 2210 89
imp 2211 89
imp 2173 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2172 2226
imp 2227 89
imp 2168 2228
imp 2229 89
imp 2230 598
imp 2231 89
imp 2232 89
imp 2162 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2147 2241
imp 2147 89
imp 2243 191
imp 2244 89
imp 2242 2245
imp 2246 89
imp 2247 634
imp 2248 89
imp 2249 89
imp 336 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2146 2258
all 2259
imp 2260 89
imp 1478 2261
imp 2262 89
imp 2263 89
imp 371 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
= 239 17
imp 2273 89
all 2274
imp 2275 89
= 1 17
imp 2276 2277
= 25 127
imp 2279 89
all 2280
imp 2281 89
imp 2282 191
imp 2283 89
imp 2278 2284
imp 2285 89
imp 2272 2286
all 2287
imp 685 2258
all 2289
imp 2290 89
imp 681 2291
imp 2292 89
imp 2293 89
imp 371 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
= 239 168
imp 2303 89
all 2304
imp 2305 89
imp 2306 2277
= 169 127
imp 2308 89
all 2309
imp 2310 89
imp 2311 191
imp 2312 89
imp 2307 2313
imp 2314 89
imp 2302 2315
all 2316
imp 2288 2317
all 2318
imp 388 800
all 2320
imp 2321 89
imp 384 2322
imp 2323 89
imp 2324 89
imp 371 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
= 372 0
imp 2334 89
all 2335
imp 2336 89
= 1 5
imp 2337 2338
= 2 112
imp 2340 89
all 2341
imp 2342 89
imp 2343 191
imp 2344 89
imp 2339 2345
imp 2346 89
imp 2333 2347
all 2348
ind 2288
hyp
= 372 112
imp 2352 89
all 2353
imp 2354 89
spec 181 17 2351
= 239 0
imp 2357 89
all 2358
imp 2359 89
= 239 5
imp 2361 89
all 2362
imp 2363 89
imp 97 2364
imp 2360 2365
= 467 17
imp 2367 89
all 2368
imp 2369 89
= 467 5
imp 2371 89
all 2372
imp 2373 89
imp 108 2374
imp 2370 2375
all 2376
spec 125 168 2351
spec 2377 0 2378
spec 2366 17 2379
mp 2337 2380 2351
spec 97 17 2351
mp 2343 2381 2382
mp 2355 2356 2383
intro 2384
dne 2385
intro 2386
mp 2339 2351 2387
imp 388 2258
all 2389
imp 2390 89
imp 384 2391
imp 2392 89
imp 2393 89
imp 371 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 191
imp 390 928
imp 2404 613
imp 2405 89
imp 2406 634
imp 2407 89
imp 2408 89
imp 336 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 388 2417
all 2418
imp 2419 89
imp 384 2420
imp 2421 89
imp 2422 89
imp 371 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 191
all 2432
* 241 839
s 2434
= 169 2435
imp 2436 89
all 2437
imp 2438 89
* 1 2435
+ 2440 17
= 468 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2439 2446
imp 2447 89
imp 2448 601
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 390 2456
imp 2457 613
imp 2458 89
imp 2459 634
imp 2460 89
imp 2461 89
imp 336 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 388 2470
all 2471
imp 2472 89
imp 384 2473
imp 2474 89
imp 2475 89
imp 371 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 191
all 2485
all 2486
= 723 400
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 397 2492
imp 2493 89
imp 2494 601
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 390 2502
imp 2503 613
imp 2504 89
imp 2505 634
imp 2506 89
imp 2507 89
imp 336 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 388 2516
all 2517
imp 2518 89
imp 384 2519
imp 2520 89
imp 2521 89
imp 371 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 191
all 2531
all 2532
all 2533
spec 664 240 2351
spec 2534 127 2535
spec 2487 112 2536
spec 2433 17 2537
spec 2403 1 2538
mp 2333 2539 2351
intro 2540
mp 2344 2388 2541
intro 2542
intro 2543
gen 2544
mp 2349 2350 2545
= 17 408
+ 997 1
= 2548 240
imp 2549 89
all 2550
imp 2551 89
imp 2552 191
= 416 713
imp 2554 89
all 2555
imp 2556 89
= 422 723
v n22
= 169 2559
imp 2560 89
all 2561
imp 2562 89
imp 2563 463
all 2564
all 2565
s 2174
* 2567 5
s 2568
= 467 2569
imp 2570 89
all 2571
imp 2572 89
* 1 2569
+ 2574 240
= 17 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2573 2580
imp 2581 89
imp 2582 89
imp 2566 2583
imp 2584 89
imp 2585 89
imp 438 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 575
imp 2595 89
imp 2596 89
imp 2558 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2557 2611
imp 2612 89
imp 2553 2613
imp 2614 89
imp 2615 598
imp 2616 89
imp 2617 89
imp 2448 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2547 2626
imp 2547 89
imp 2628 191
imp 2629 89
imp 2627 2630
imp 2631 89
imp 2632 634
imp 2633 89
imp 2634 89
imp 336 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 830 2643
all 2644
imp 2645 89
imp 826 2646
imp 2647 89
imp 2648 89
imp 371 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
= 112 240
* 539 408
s 2659
= 169 2660
imp 2661 89
all 2662
imp 2663 89
* 1 2660
+ 2665 17
= 391 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2664 2671
imp 2672 89
+ 1801 1
= 2674 389
imp 2675 89
all 2676
imp 2677 89
imp 2678 191
= 983 831
imp 2680 89
all 2681
imp 2682 89
= 988 398
= 169 723
imp 2685 89
all 2686
imp 2687 89
imp 2688 463
all 2689
all 2690
s 839
* 2692 5
s 2693
= 467 2694
imp 2695 89
all 2696
imp 2697 89
* 1 2694
+ 2699 240
= 17 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2698 2705
imp 2706 89
imp 2707 89
imp 2691 2708
imp 2709 89
imp 2710 89
imp 438 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 1062
imp 2720 89
imp 2721 89
imp 2684 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2683 2736
imp 2737 89
imp 2679 2738
imp 2739 89
imp 2740 598
imp 2741 89
imp 2742 89
imp 2673 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2658 2751
imp 2658 89
imp 2753 191
imp 2754 89
imp 2752 2755
imp 2756 89
imp 2757 1102
imp 2758 89
imp 2759 89
imp 2657 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
s 241
* 2768 5
s 2769
= 372 2770
imp 2771 89
all 2772
imp 2773 89
* 1 2770
+ 2775 112
= 17 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2774 2781
imp 2782 89
= 7 539
imp 2784 89
all 2785
imp 2786 89
imp 2787 945
all 2788
imp 2789 89
imp 2783 2790
imp 2791 89
imp 2792 89
imp 371 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
* 1715 5
s 2802
= 239 2803
imp 2804 89
all 2805
imp 2806 89
* 1 2803
+ 2808 127
= 17 2809
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 2807 2814
imp 2815 89
= 7 421
imp 2817 89
all 2818
imp 2819 89
= 17 391
* 241 468
s 2822
= 169 2823
imp 2824 89
all 2825
imp 2826 89
* 1 2823
+ 2828 17
= 723 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 2827 2834
imp 2835 89
+ 2692 1
= 2837 240
imp 2838 89
all 2839
imp 2840 89
imp 2841 191
= 416 839
imp 2843 89
all 2844
imp 2845 89
= 422 439
v n23
= 169 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 463
all 2853
all 2854
s 861
* 2856 5
s 2857
= 467 2858
imp 2859 89
all 2860
imp 2861 89
* 1 2858
+ 2863 240
= 17 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2862 2869
imp 2870 89
imp 2871 89
imp 2855 2872
imp 2873 89
imp 2874 89
imp 438 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 575
imp 2884 89
imp 2885 89
imp 2847 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2846 2900
imp 2901 89
imp 2842 2902
imp 2903 89
imp 2904 598
imp 2905 89
imp 2906 89
imp 2836 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2821 2915
imp 2821 89
imp 2917 191
imp 2918 89
imp 2916 2919
imp 2920 89
imp 2921 634
imp 2922 89
imp 2923 89
imp 336 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2820 2932
all 2933
imp 2934 89
imp 2816 2935
imp 2936 89
imp 2937 89
imp 371 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
= 127 389
* 1715 391
s 2948
= 169 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 17
= 398 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
= 410 686
imp 2963 89
all 2964
imp 2965 89
imp 2966 191
+ 686 1
= 2968 408
imp 2969 89
all 2970
imp 2971 89
+ 408 112
= 2973 423
= 239 1736
imp 2975 89
all 2976
imp 2977 89
+ 1741 127
= 17 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2978 2984
imp 2985 89
imp 2986 89
imp 1734 2987
imp 2988 89
imp 2989 89
imp 438 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 572
imp 2999 89
imp 3000 89
imp 496 3001
imp 3002 89
imp 3003 89
imp 2974 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 2972 3018
imp 3019 89
imp 2967 3020
imp 3021 89
imp 3022 598
imp 3023 89
imp 3024 89
imp 2962 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 2947 3033
imp 2947 89
imp 3035 191
imp 3036 89
imp 3034 3037
imp 3038 89
imp 3039 1102
imp 3040 89
imp 3041 89
imp 2946 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 2801 3050
imp 685 2643
all 3052
imp 3053 89
imp 681 3054
imp 3055 89
imp 3056 89
imp 371 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
= 17 398
* 241 723
s 3067
= 169 3068
imp 3069 89
all 3070
imp 3071 89
* 1 3068
+ 3073 17
= 439 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3072 3079
imp 3080 89
+ 469 1
= 3082 240
imp 3083 89
all 3084
imp 3085 89
imp 3086 191
= 416 468
imp 3088 89
all 3089
imp 3090 89
= 422 715
v n24
= 169 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 463
all 3098
all 3099
s 2559
* 3101 5
s 3102
= 467 3103
imp 3104 89
all 3105
imp 3106 89
* 1 3103
+ 3108 240
= 17 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3107 3114
imp 3115 89
imp 3116 89
imp 3100 3117
imp 3118 89
imp 3119 89
imp 438 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 575
imp 3129 89
imp 3130 89
imp 3092 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3091 3145
imp 3146 89
imp 3087 3147
imp 3148 89
imp 3149 598
imp 3150 89
imp 3151 89
imp 3081 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3066 3160
imp 3066 89
imp 3162 191
imp 3163 89
imp 3161 3164
imp 3165 89
imp 3166 634
imp 3167 89
imp 3168 89
imp 336 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 830 3177
all 3178
imp 3179 89
imp 826 3180
imp 3181 89
imp 3182 89
imp 371 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
= 112 686
* 539 398
s 3193
= 169 3194
imp 3195 89
all 3196
imp 3197 89
* 1 3194
+ 3199 17
= 423 3200
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3198 3205
imp 3206 89
= 703 389
imp 3208 89
all 3209
imp 3210 89
imp 3211 191
= 983 391
imp 3213 89
all 3214
imp 3215 89
= 988 713
imp 751 1062
imp 3218 89
imp 3219 89
imp 3217 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3216 3234
imp 3235 89
imp 3212 3236
imp 3237 89
imp 3238 598
imp 3239 89
imp 3240 89
imp 3207 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3192 3249
imp 3192 89
imp 3251 191
imp 3252 89
imp 3250 3253
imp 3254 89
imp 3255 1102
imp 3256 89
imp 3257 89
imp 3191 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3065 3266
all 3267
imp 687 2915
imp 3269 787
imp 3270 89
imp 3271 634
imp 3272 89
imp 3273 89
imp 336 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 685 3282
all 3283
imp 3284 89
imp 681 3285
imp 3286 89
imp 3287 89
imp 371 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
* 241 439
s 3297
= 169 3298
imp 3299 89
all 3300
imp 3301 89
* 1 3298
+ 3303 17
= 715 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3302 3309
imp 3310 89
+ 724 1
= 3312 240
imp 3313 89
all 3314
imp 3315 89
imp 3316 191
= 416 723
imp 3318 89
all 3319
imp 3320 89
= 422 2174
v n25
= 169 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 463
all 3328
all 3329
s 2848
* 3331 5
s 3332
= 467 3333
imp 3334 89
all 3335
imp 3336 89
* 1 3333
+ 3338 240
= 17 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 3337 3344
imp 3345 89
imp 3346 89
imp 3330 3347
imp 3348 89
imp 3349 89
imp 438 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 575
imp 3359 89
imp 3360 89
imp 3322 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3321 3375
imp 3376 89
imp 3317 3377
imp 3378 89
imp 3379 598
imp 3380 89
imp 3381 89
imp 3311 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 832 3390
imp 3391 932
imp 3392 89
imp 3393 634
imp 3394 89
imp 3395 89
imp 336 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 830 3404
all 3405
imp 3406 89
imp 826 3407
imp 3408 89
imp 3409 89
imp 371 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
* 539 423
s 3419
= 169 3420
imp 3421 89
all 3422
imp 3423 89
* 1 3420
+ 3425 17
= 713 3426
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 3424 3431
imp 3432 89
= 2163 389
imp 3434 89
all 3435
imp 3436 89
imp 3437 191
= 983 398
imp 3439 89
all 3440
imp 3441 89
= 988 839
imp 2209 1062
imp 3444 89
imp 3445 89
imp 3443 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3442 3460
imp 3461 89
imp 3438 3462
imp 3463 89
imp 3464 598
imp 3465 89
imp 3466 89
imp 3433 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 960 3475
imp 3476 1098
imp 3477 89
imp 3478 1102
imp 3479 89
imp 3480 89
imp 3418 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3296 3489
all 3490
all 3491
imp 3081 775
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 687 3500
imp 3501 787
imp 3502 89
imp 3503 634
imp 3504 89
imp 3505 89
imp 336 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 685 3514
all 3515
imp 3516 89
imp 681 3517
imp 3518 89
imp 3519 89
imp 371 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
* 241 715
s 3529
= 169 3530
imp 3531 89
all 3532
imp 3533 89
* 1 3530
+ 3535 17
= 2174 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3534 3541
imp 3542 89
imp 3543 920
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 832 3551
imp 3552 932
imp 3553 89
imp 3554 634
imp 3555 89
imp 3556 89
imp 336 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 830 3565
all 3566
imp 3567 89
imp 826 3568
imp 3569 89
imp 3570 89
imp 371 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
* 539 713
s 3580
= 169 3581
imp 3582 89
all 3583
imp 3584 89
* 1 3581
+ 3586 17
= 839 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 3585 3592
imp 3593 89
imp 3594 1086
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 960 3602
imp 3603 1098
imp 3604 89
imp 3605 1102
imp 3606 89
imp 3607 89
imp 3579 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3528 3616
all 3617
all 3618
all 3619
= 715 695
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 693 3625
imp 3626 89
imp 3627 775
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 687 3635
imp 3636 787
imp 3637 89
imp 3638 634
imp 3639 89
imp 3640 89
imp 336 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 685 3649
all 3650
imp 3651 89
imp 681 3652
imp 3653 89
imp 3654 89
imp 371 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
= 861 841
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
imp 838 3668
imp 3669 89
imp 3670 920
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 832 3678
imp 3679 932
imp 3680 89
imp 3681 634
imp 3682 89
imp 3683 89
imp 336 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 830 3692
all 3693
imp 3694 89
imp 826 3695
imp 3696 89
imp 3697 89
imp 371 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
= 468 968
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 966 3711
imp 3712 89
imp 3713 1086
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 960 3721
imp 3722 1098
imp 3723 89
imp 3724 1102
imp 3725 89
imp 3726 89
imp 3706 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3663 3735
all 3736
all 3737
all 3738
all 3739
spec 1119 389 2351
spec 3740 240 3741
spec 3620 127 3742
spec 3492 112 3743
spec 3268 5 3744
spec 3051 1 3745
mp 2302 3746 2351
= 467 261
imp 3748 89
all 3749
imp 3750 89
= 5 112
imp 3751 3752
= 372 240
imp 3754 89
all 3755
imp 3756 89
imp 3757 1913
imp 3758 89
imp 3753 3759
imp 3760 89
= 2055 238
imp 3762 89
all 3763
imp 3764 89
= 17 127
imp 3765 3766
= 239 389
imp 3768 89
all 3769
imp 3770 89
= 17 0
imp 3771 3772
imp 3773 89
imp 3767 3774
imp 3775 89
= 2055 127
imp 3777 89
all 3778
imp 3779 89
= 5 127
imp 3780 3781
= 128 389
imp 3783 89
all 3784
imp 3785 89
imp 3786 1913
imp 3787 89
imp 3782 3788
imp 3789 89
imp 3780 89
= 240 112
imp 3792 89
= 2055 389
imp 3794 89
all 3795
imp 3796 89
spec 181 240 2351
= 1716 241
imp 3799 89
all 3800
imp 3801 89
= 1716 5
imp 3803 89
all 3804
imp 3805 89
imp 2374 3806
imp 3802 3807
= 977 17
imp 3809 89
all 3810
imp 3811 89
= 977 5
imp 3813 89
all 3814
imp 3815 89
imp 108 3816
imp 3812 3817
all 3818
spec 125 241 2351
spec 3819 261 3820
spec 3808 240 3821
mp 3765 3822 2351
mp 3771 3823 2351
mp 3797 3798 3824
intro 3825
dne 3826
intro 3827
mp 3767 2351 3828
= 112 1
= 13 0
refl 5
law 3832
subst 2277 5 0 2351 3833
= 2 0
refl 1
law 3836
subst 2338 1 0 2351 3837
add0 0
law 3839
subst 3835 0 1 3838 3840
subst 3831 0 5 3834 3841
subst 3830 8 0 3842 2351
intro 3843
mp 3773 3829 3844
intro 3845
intro 3846
= 127 1
imp 3848 89
imp 2374 3849
spec 189 112 2351
spec 3850 240 3851
mp 3771 3852 2351
mp 2753 2351 3853
mp 191 3847 3854
intro 3855
= 128 238
imp 3857 89
all 3858
imp 3859 89
= 416 241
imp 3861 89
all 3862
imp 3863 89
= 416 5
imp 3865 89
all 3866
imp 3867 89
imp 2374 3868
imp 3864 3869
= 983 17
imp 3871 89
all 3872
imp 3873 89
= 983 5
imp 3875 89
all 3876
imp 3877 89
imp 108 3878
imp 3874 3879
all 3880
spec 125 112 2351
spec 3881 261 3882
spec 3870 240 3883
spec 102 112 2351
mp 3860 3884 3885
mp 3771 3886 2351
mp 3786 2351 3887
mp 1913 3856 3888
intro 3889
imp 3849 2374
imp 3868 3891
spec 210 112 2351
spec 3892 240 3893
imp 3806 89
= 8 686
imp 3896 89
all 3897
imp 3898 89
imp 3895 3899
spec 1123 240 2351
spec 3900 112 3901
mp 3791 3902 2351
mp 3786 3894 3903
= 1 127
refl 112
law 3906
subst 3905 112 240 2351 3907
mp 3792 2351 3908
intro 3909
mp 2753 3904 3910
mp 3771 3890 3911
mp 3776 2351 3912
intro 3913
= 13 240
= 2 240
subst 2338 1 127 2351 3837
spec 3 127 2351
subst 3916 127 1 3917 3918
subst 3915 0 5 3834 3919
subst 3830 8 127 3920 2351
intro 3921
mp 3767 2351 3922
= 1 389
refl 240
law 3925
subst 3924 240 112 2351 3926
spec 92 261 2351
subst 685 112 240 3927 3928
mp 3765 3822 3929
mp 3771 3930 2351
mp 3797 3798 3931
intro 3932
dne 3933
intro 3934
mp 3773 3923 3935
intro 3936
intro 3937
* 976 408
s 3939
= 169 3940
imp 3941 89
all 3942
imp 3943 89
* 1 3940
+ 3945 17
= 391 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3944 3951
imp 3952 89
= 2674 421
imp 3954 89
all 3955
imp 3956 89
imp 3957 191
+ 421 1
= 3959 831
imp 3960 89
all 3961
imp 3962 89
+ 391 112
= 3964 398
= 239 999
imp 3966 89
all 3967
imp 3968 89
+ 1004 127
= 17 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 3969 3975
imp 3976 89
imp 3977 89
imp 996 3978
imp 3979 89
imp 3980 89
imp 438 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 572
imp 3990 89
imp 3991 89
imp 2719 3992
imp 3993 89
imp 3994 89
imp 3965 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 3963 4009
imp 4010 89
imp 3958 4011
imp 4012 89
= 389 59
imp 4014 89
imp 4013 4015
imp 4016 89
imp 4017 89
imp 3953 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4013 598
imp 4027 89
imp 4028 89
imp 3953 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
* 1801 391
s 4038
= 169 4039
imp 4040 89
all 4041
imp 4042 89
* 1 4039
+ 4044 17
= 398 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4043 4050
imp 4051 89
= 410 831
imp 4053 89
all 4054
imp 4055 89
imp 4056 191
+ 831 1
= 4058 408
imp 4059 89
all 4060
imp 4061 89
+ 398 112
= 4063 423
= 239 2694
imp 4065 89
all 4066
imp 4067 89
+ 2699 127
= 17 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4068 4074
imp 4075 89
imp 4076 89
imp 2691 4077
imp 4078 89
imp 4079 89
imp 438 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 572
imp 4089 89
imp 4090 89
imp 496 4091
imp 4092 89
imp 4093 89
imp 4064 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4062 4108
imp 4109 89
imp 4057 4110
imp 4111 89
imp 4112 2112
imp 4113 89
imp 4114 89
imp 4052 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4112 598
imp 4124 89
imp 4125 89
imp 4052 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 104
imp 4123 4135
* 409 398
s 4137
= 169 4138
imp 4139 89
all 4140
imp 4141 89
* 1 4138
+ 4143 17
= 423 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4142 4149
imp 4150 89
= 703 408
imp 4152 89
all 4153
imp 4154 89
imp 4155 191
+ 408 1
= 4157 391
imp 4158 89
all 4159
imp 4160 89
+ 423 112
= 4162 713
= 239 471
imp 4164 89
all 4165
imp 4166 89
+ 476 127
= 17 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4167 4173
imp 4174 89
imp 4175 89
imp 466 4176
imp 4177 89
imp 4178 89
imp 438 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 572
imp 4188 89
imp 4189 89
imp 751 4190
imp 4191 89
imp 4192 89
imp 4163 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4161 4207
imp 4208 89
imp 4156 4209
imp 4210 89
imp 4211 2112
imp 4212 89
imp 4213 89
imp 4151 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4211 598
imp 4223 89
imp 4224 89
imp 4151 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 104
imp 4222 4234
all 4235
imp 2230 2112
imp 4237 89
imp 4238 89
imp 2162 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 2241 104
imp 4247 4248
all 4249
all 4250
imp 848 2115
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 848 2126
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 104
imp 4259 4268
all 4269
all 4270
all 4271
= 468 2047
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 2045 4277
imp 4278 89
imp 4279 2115
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4279 2126
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 104
imp 4287 4296
all 4297
all 4298
all 4299
all 4300
spec 2141 421 2351
spec 4301 686 4302
spec 4272 389 4303
spec 4251 240 4304
spec 4236 1 4305
spec 4136 127 4306
* 261 391
s 4308
= 169 4309
imp 4310 89
all 4311
imp 4312 89
* 1 4309
+ 4314 17
= 398 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4313 4320
imp 4321 89
= 410 112
imp 4323 89
all 4324
imp 4325 89
imp 4326 191
= 113 408
imp 4328 89
all 4329
imp 4330 89
= 1919 423
imp 496 2012
imp 4333 89
imp 4334 89
imp 4332 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4331 4349
imp 4350 89
imp 4327 4351
imp 4352 89
imp 4353 2112
imp 4354 89
imp 4355 89
imp 4322 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
mp 2658 2351 3927
subst 4364 112 240 3927 4365
mp 4037 4307 4366
mp 4026 4367 2351
mp 3905 3938 4368
intro 4369
imp 3848 3868
spec 110 112 2351
spec 4371 240 4372
mp 2658 4373 3927
mp 3786 2351 4374
mp 1913 4370 4375
mp 3776 2351 4376
intro 4377
mp 3793 3914 4378
intro 4379
dne 4380
mp 3776 2351 4381
intro 4382
mp 3780 2351 2351
subst 2277 5 127 4384 3833
= 416 240
= 389 1
imp 4387 89
imp 3806 4388
spec 189 240 2351
spec 4389 112 4390
mp 3780 4391 2351
mp 3792 4392 3908
intro 4393
mp 2753 2351 4394
subst 2338 1 0 4395 3837
add0 127
law 4397
subst 4386 0 1 4396 4398
subst 3915 127 5 4385 4399
subst 3830 8 127 4400 2351
intro 4401
mp 3767 2351 4402
= 1716 240
imp 4404 89
all 4405
imp 4406 89
imp 3868 3806
imp 4407 4408
spec 3819 112 3820
spec 4409 261 4410
mp 3780 4411 2351
mp 3860 4412 3885
mp 3765 3822 4413
mp 3771 4414 2351
mp 3797 3798 4415
intro 4416
dne 4417
intro 4418
mp 3773 4403 4419
intro 4420
mp 3776 2351 4421
intro 4422
mp 3791 4383 4423
intro 4424
dne 4425
intro 4426
mp 2754 2351 2351
intro 4428
intro 4429
mp 2756 2351 4430
intro 4431
dne 4432
mp 2754 4427 4433
intro 4434
mp 2752 2351 2351
intro 4436
intro 4437
mp 2756 2351 4438
intro 4439
dne 4440
mp 2752 4435 4441
intro 4442
mp 2757 4443 2351
intro 4444
mp 3787 2351 2351
intro 4446
intro 4447
mp 3789 2351 4448
intro 4449
dne 4450
mp 3787 4445 4451
intro 4452
mp 3782 2351 2351
intro 4454
intro 4455
mp 3789 2351 4456
intro 4457
dne 4458
mp 3782 4453 4459
intro 4460
= 372 2803
imp 4462 89
all 4463
imp 4464 89
+ 2808 112
= 17 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4465 4471
imp 4472 89
imp 4473 2935
imp 4474 89
imp 4475 89
imp 371 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
= 1 240
imp 4407 4485
= 416 686
imp 4487 89
all 4488
imp 4489 89
imp 4490 191
imp 4491 89
imp 4486 4492
imp 4493 89
imp 4484 4494
spec 4495 5 2351
mp 2657 4496 2351
mp 3790 4461 4497
intro 4498
mp 1101 2351 2351
intro 4500
intro 4501
mp 2758 2351 4502
intro 4503
dne 4504
mp 1101 4499 4505
intro 4506
mp 2757 2351 2351
intro 4508
intro 4509
mp 2758 2351 4510
intro 4511
dne 4512
mp 2757 4507 4513
intro 4514
mp 2759 2351 2351
intro 4516
intro 4517
mp 2761 2351 4518
intro 4519
dne 4520
mp 2759 4515 4521
intro 4522
mp 2657 2351 2351
intro 4524
intro 4525
mp 2761 2351 4526
intro 4527
dne 4528
mp 2657 4523 4529
intro 4530
mp 2762 4531 2351
mp 3776 2351 4532
intro 4533
gen 4534
mp 2764 2351 4535
intro 4536
dne 4537
mp 3761 2351 4538
intro 4539
gen 4540
mp 2767 3747 4541
intro 4542
dne 4543
intro 4544
gen 4545
intro 4546
gen 4547
mp 2319 2546 4548
intro 4549
gen 4550
gen 4551
gen 4552
gen 4553
gen 4554
intro 4555
= 112 17
* 1715 831
s 4558
= 169 4559
imp 4560 89
all 4561
imp 4562 89
* 1 4559
+ 4564 17
= 408 4565
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 4563 4570
imp 4571 89
= 977 686
imp 4573 89
all 4574
imp 4575 89
imp 4576 191
= 2968 421
imp 4578 89
all 4579
imp 4580 89
= 2973 391
imp 1024 3001
imp 4583 89
imp 4584 89
imp 4582 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4581 4599
imp 4600 89
imp 4577 4601
imp 4602 89
= 127 59
imp 4604 89
imp 4603 4605
imp 4606 89
imp 4607 89
imp 4572 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
= 127 112
= 240 127
* 127 112
= 4618 1
refl 127
law 4620
subst 4485 127 59 2351 4621
* 1 112
= 4623 69
= 239 4559
imp 4625 89
all 4626
imp 4627 89
+ 4564 127
= 408 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 4628 4634
imp 4635 89
= 467 3940
imp 4637 89
all 4638
imp 4639 89
+ 3945 240
= 391 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4640 4646
imp 4647 89
= 7 3940
imp 4649 89
all 4650
imp 4651 89
+ 3945 5
= 391 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 4652 4658
imp 4659 89
imp 4660 3848
imp 4648 4661
= 7 4039
imp 4663 89
all 4664
imp 4665 89
+ 4044 5
= 398 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4666 4672
imp 4673 89
imp 4674 104
imp 4052 4675
all 4676
* 261 398
s 4678
= 169 4679
imp 4680 89
all 4681
imp 4682 89
* 1 4679
+ 4684 17
= 423 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 4683 4690
imp 4691 89
= 7 4679
imp 4693 89
all 4694
imp 4695 89
+ 4684 5
= 423 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4696 4702
imp 4703 89
imp 4704 104
imp 4692 4705
all 4706
all 4707
= 713 329
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 327 4713
imp 4714 89
= 713 341
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 340 4720
imp 4721 89
imp 4722 104
imp 4715 4723
all 4724
all 4725
all 4726
spec 354 831 2351
spec 4727 421 4728
spec 4708 389 4729
spec 4677 112 4730
spec 4662 5 4731
mp 4636 4732 2351
mp 4572 4733 2351
subst 3905 112 5 4734 3907
= 70 69
= 1 112
imp 4576 3772
* 59 389
= 4739 17
imp 4740 89
imp 566 4741
imp 4742 89
imp 4743 89
imp 2998 4744
imp 4745 89
imp 4746 89
imp 1024 4747
imp 4748 89
imp 4749 89
imp 4582 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4581 4764
imp 4765 89
imp 4738 4766
imp 4767 89
= 112 0
imp 3957 4769
* 59 686
= 4771 17
imp 4772 89
imp 566 4773
imp 4774 89
imp 4775 89
imp 3989 4776
imp 4777 89
imp 4778 89
imp 2719 4779
imp 4780 89
imp 4781 89
imp 3965 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 3963 4796
imp 4797 89
imp 4770 4798
imp 4799 89
imp 4013 3830
imp 4800 4801
imp 4056 1913
imp 4088 1984
imp 4804 89
imp 4805 89
imp 496 4806
imp 4807 89
imp 4808 89
imp 4064 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4062 4823
imp 4824 89
imp 4803 4825
imp 4826 89
imp 4112 104
imp 4827 4828
all 4829
= 703 112
imp 4831 89
all 4832
imp 4833 89
imp 4834 1913
= 113 391
imp 4836 89
all 4837
imp 4838 89
= 1919 713
imp 751 1987
imp 4841 89
imp 4842 89
imp 4840 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4839 4857
imp 4858 89
imp 4835 4859
imp 4860 89
imp 4834 191
imp 751 2012
imp 4863 89
imp 4864 89
imp 4840 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4839 4879
imp 4880 89
imp 4862 4881
imp 4882 89
imp 4883 104
imp 4861 4884
all 4885
all 4886
spec 2038 686 2351
spec 4887 389 4888
spec 4830 17 4889
spec 4802 1 4890
mp 4768 4891 2351
mp 4603 4892 2351
refl 17
law 4894
subst 4737 17 1 4893 4895
refl 59
law 4897
subst 4736 1 17 4896 4898
subst 4624 5 112 4735 4899
subst 4619 59 127 4622 4900
subst 4387 1244 127 4901 2351
intro 4902
mp 4604 2351 2351
intro 4904
intro 4905
mp 4606 2351 4906
intro 4907
dne 4908
mp 4604 4903 4909
intro 4910
mp 4603 2351 2351
intro 4912
intro 4913
mp 4606 2351 4914
intro 4915
dne 4916
mp 4603 4911 4917
intro 4918
mp 4607 2351 2351
intro 4920
intro 4921
mp 4609 2351 4922
intro 4923
dne 4924
mp 4607 4919 4925
intro 4926
mp 4572 2351 2351
intro 4928
intro 4929
mp 4609 2351 4930
intro 4931
dne 4932
mp 4572 4927 4933
intro 4934
mp 4610 4935 2351
mp 4617 2351 4936
intro 4937
gen 4938
mp 4612 2351 4939
intro 4940
dne 4941
mp 4616 2351 4942
intro 4943
gen 4944
mp 4615 2351 4945
intro 4946
dne 4947
intro 4948
mp 2111 2351 2351
intro 4950
intro 4951
mp 2113 2351 4952
intro 4953
dne 4954
mp 2111 4949 4955
intro 4956
mp 2110 2351 2351
intro 4958
intro 4959
mp 2113 2351 4960
intro 4961
dne 4962
mp 2110 4957 4963
intro 4964
mp 2114 2351 2351
intro 4966
intro 4967
mp 2116 2351 4968
intro 4969
dne 4970
mp 2114 4965 4971
intro 4972
mp 2054 2351 2351
intro 4974
intro 4975
mp 2116 2351 4976
intro 4977
dne 4978
mp 2054 4973 4979
intro 4980
mp 2117 4981 2351
mp 4557 2351 4982
intro 4983
gen 4984
mp 2119 2351 4985
intro 4986
dne 4987
mp 37 2351 4988
intro 4989
gen 4990
mp 2122 2351 4991
intro 4992
dne 4993
intro 4994
intro 4995
gen 4996
gen 4997
gen 4998
gen 4999
gen 5000
gen 5001
mp 2142 4556 5002
intro 5003
imp 1912 89
imp 2374 89
= 8 240
imp 5007 89
all 5008
imp 5009 89
imp 5006 5010
spec 1123 112 2351
spec 5011 17 5012
mp 5005 5013 2351
= 372 1837
imp 5015 89
all 5016
imp 5017 89
+ 1842 112
= 17 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5018 5024
imp 5025 89
imp 5026 89
imp 1835 5027
imp 5028 89
imp 5029 89
imp 438 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
spec 1609 127 2351
imp 566 89
all 5042
spec 1609 17 2351
= 69 193
imp 5045 89
all 5046
= 59 0
imp 5048 89
spec 198 59 2351
= 0 59
= 0 1
imp 5052 89
imp 1156 5053
spec 189 0 2351
spec 5054 59 5055
= 356 148
imp 5057 89
all 5058
imp 5059 89
imp 1156 5060
imp 1369 5061
spec 1163 5 2351
spec 5062 1 5063
= 372 1929
imp 5065 89
all 5066
imp 5067 89
+ 1934 112
= 17 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5068 5074
imp 5075 89
imp 5076 89
imp 1927 5077
imp 5078 89
imp 5079 89
imp 438 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 1156
spec 1684 389 2351
spec 5089 5 5090
mp 1978 5091 2351
mp 1152 5064 5092
= 169 831
imp 5094 89
all 5095
imp 5096 89
imp 5097 463
all 5098
all 5099
imp 4473 89
imp 5100 5101
imp 5102 89
imp 5103 89
imp 438 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 1156
spec 1684 112 2351
spec 5113 1 5114
mp 566 5115 2351
mp 1156 5093 5116
mp 1160 5056 5117
= 1 69
subst 5119 59 0 2351 4898
mp 5051 5118 5120
intro 5121
mp 5049 5050 5122
= 389 240
* 389 193
* 240 193
= 5125 5126
* 686 193
= 5128 5125
= 686 389
imp 5129 5130
* 421 193
= 5132 221
= 421 5
imp 5133 5134
all 5135
spec 229 389 2351
spec 5136 240 5137
spec 5131 1 5138
* 686 1
* 389 1
= 5140 5141
* 686 1244
= 5143 1
* 69 389
* 240 69
* 1244 686
= 5147 1
* 69 240
* 1244 389
= 5150 1
* 17 240
* 5 5152
* 389 1244
= 1 5154
= 5154 1
* 5 17
* 240 5157
* 17 112
* 389 5159
= 5160 1
* 240 17
* 5 5162
* 389 112
* 17 5164
= 5165 70
* 1 389
= 5141 5167
spec 66 240 2351
spec 5168 17 5169
refl 5163
law 5171
subst 5166 5162 5152 5170 5172
* 5 240
* 5174 17
* 17 389
* 5176 1
* 17 5141
= 5177 5178
* 148 1
* 112 59
= 5180 5181
all 5182
spec 86 5 2351
spec 5183 240 5184
spec 5179 17 5185
* 240 5
* 5187 17
* 389 17
* 5189 112
= 5190 4623
spec 5168 5 5169
refl 5188
law 5193
subst 5191 5187 5174 5192 5194
= 1 5190
* 5189 1
* 389 70
= 5197 5198
* 686 5
* 5200 1
* 686 59
= 5201 5202
all 5203
spec 86 240 2351
spec 5204 5 5205
spec 5199 17 5206
subst 5196 5188 5158 5207 5194
subst 5161 5188 5175 5195 5208
subst 5161 5175 5163 5186 5209
subst 5161 5163 5153 5173 5210
= 5154 5141
= 1165 4623
spec 66 17 2351
spec 5213 5 5214
refl 5146
law 5216
subst 5212 69 5157 5215 5217
subst 5156 5158 5153 5211 5218
subst 5155 5146 5153 5219 5217
* 5157 240
* 5159 1
* 17 1165
= 5222 5223
spec 5183 17 5184
spec 5224 240 5225
= 5150 5167
refl 5149
law 5228
subst 5227 69 5157 5215 5229
subst 5151 5221 5153 5226 5230
subst 5151 5153 5146 5220 5231
= 1 5150
imp 2816 89
imp 5100 5234
imp 5235 89
imp 5236 89
imp 438 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
= 2055 506
imp 5246 89
all 5247
imp 5248 89
+ 511 389
= 17 5250
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
imp 5249 5255
imp 5256 89
imp 5257 89
imp 503 5258
imp 5259 89
imp 5260 89
imp 438 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
+ 686 127
= 5270 421
= 240 0
imp 3957 5272
* 59 831
= 5274 17
imp 5275 89
imp 566 5276
imp 5277 89
imp 5278 89
imp 3989 5279
imp 5280 89
imp 5281 89
imp 2719 5282
imp 5283 89
imp 5284 89
imp 3965 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 3963 5299
imp 5300 89
imp 5273 5301
imp 5302 89
= 389 0
imp 4056 5304
* 59 408
= 5306 17
imp 5307 89
imp 566 5308
imp 5309 89
imp 5310 89
imp 4088 5311
imp 5312 89
imp 5313 89
imp 496 5314
imp 5315 89
imp 5316 89
imp 4064 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 4062 5331
imp 5332 89
imp 5305 5333
imp 5334 89
+ 421 240
= 5336 831
= 1716 1034
imp 5338 89
all 5339
imp 5340 89
+ 1039 686
= 17 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5341 5347
imp 5348 89
imp 5349 89
imp 1031 5350
imp 5351 89
imp 5352 89
imp 438 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
* 1165 389
= 5362 127
imp 5038 5363
imp 5269 5364
imp 5361 5365
imp 5337 5366
imp 5335 5367
= 686 0
imp 4155 5369
* 59 391
= 5371 17
imp 5372 89
imp 566 5373
imp 5374 89
imp 5375 89
imp 4187 5376
imp 5377 89
imp 5378 89
imp 751 5379
imp 5380 89
imp 5381 89
imp 4163 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 4161 5396
imp 5397 89
imp 5370 5398
imp 5399 89
+ 831 389
= 5401 408
= 977 1736
imp 5403 89
all 5404
imp 5405 89
+ 1741 421
= 17 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5406 5412
imp 5413 89
imp 5414 89
imp 1734 5415
imp 5416 89
imp 5417 89
imp 438 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
= 372 1803
imp 5427 89
all 5428
imp 5429 89
+ 1808 112
= 17 5431
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
imp 5430 5436
imp 5437 89
imp 5438 89
imp 1800 5439
imp 5440 89
imp 5441 89
imp 438 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
= 4771 240
imp 5450 5451
imp 1059 5452
imp 5426 5453
imp 5402 5454
imp 5400 5455
all 5456
= 2163 391
imp 5458 89
all 5459
imp 5460 89
= 421 0
imp 5461 5462
+ 391 1
= 5464 398
imp 5465 89
all 5466
imp 5467 89
+ 713 112
= 5469 839
= 239 726
imp 5471 89
all 5472
imp 5473 89
+ 731 127
= 17 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5474 5480
imp 5481 89
imp 5482 89
imp 722 5483
imp 5484 89
imp 5485 89
imp 438 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
* 59 398
= 5495 17
imp 5496 89
imp 566 5497
imp 5498 89
imp 5499 89
imp 5494 5500
imp 5501 89
imp 5502 89
imp 2209 5503
imp 5504 89
imp 5505 89
imp 5470 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5468 5520
imp 5521 89
imp 5463 5522
imp 5523 89
+ 408 686
= 5525 391
imp 5088 1763
imp 2998 5527
imp 1024 5528
imp 5526 5529
imp 5524 5530
all 5531
all 5532
= 850 398
imp 5534 89
all 5535
imp 5536 89
= 831 0
imp 5537 5538
+ 398 1
= 5540 423
imp 5541 89
all 5542
imp 5543 89
+ 839 112
= 5545 468
= 239 2184
imp 5547 89
all 5548
imp 5549 89
+ 2189 127
= 17 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5550 5556
imp 5557 89
imp 5558 89
imp 2181 5559
imp 5560 89
imp 5561 89
imp 438 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
* 59 423
= 5571 17
imp 5572 89
imp 566 5573
imp 5574 89
imp 5575 89
imp 5570 5576
imp 5577 89
imp 5578 89
imp 896 5579
imp 5580 89
imp 5581 89
imp 5546 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5544 5596
imp 5597 89
imp 5539 5598
imp 5599 89
imp 566 5275
imp 3989 5601
imp 2719 5602
imp 3965 5603
imp 5600 5604
all 5605
all 5606
all 5607
= 2548 423
imp 5609 89
all 5610
imp 5611 89
imp 5612 1721
+ 423 1
= 5614 713
imp 5615 89
all 5616
imp 5617 89
+ 468 112
= 5619 723
= 239 871
imp 5621 89
all 5622
imp 5623 89
+ 876 127
= 17 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 5624 5630
imp 5631 89
imp 5632 89
imp 868 5633
imp 5634 89
imp 5635 89
imp 438 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 1767
imp 5645 89
imp 5646 89
imp 2594 5647
imp 5648 89
imp 5649 89
imp 5620 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5618 5664
imp 5665 89
imp 5613 5666
imp 5667 89
imp 4088 1863
imp 496 5669
imp 4064 5670
imp 5668 5671
all 5672
all 5673
all 5674
all 5675
= 2837 389
imp 5677 89
all 5678
imp 5679 89
imp 5680 1721
= 983 839
imp 5682 89
all 5683
imp 5684 89
= 988 439
imp 2883 1770
imp 5687 89
imp 5688 89
imp 5686 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5685 5703
imp 5704 89
imp 5681 5705
imp 5706 89
= 1792 713
imp 751 1864
imp 5708 5709
imp 5707 5710
all 5711
all 5712
all 5713
all 5714
all 5715
spec 1873 421 2351
spec 5716 686 5717
spec 5676 240 5718
spec 5608 127 5719
spec 5533 112 5720
spec 5457 17 5721
spec 5368 5 5722
mp 5303 5723 2351
mp 5271 5724 2351
mp 5269 5725 2351
mp 1954 5726 2351
mp 5245 5727 2351
subst 5233 5149 112 5728 5229
subst 3848 5149 5146 5232 5729
imp 3957 5304
imp 3989 5311
imp 5732 89
imp 5733 89
imp 2719 5734
imp 5735 89
imp 5736 89
imp 3965 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 3963 5751
imp 5752 89
imp 5731 5753
imp 5754 89
imp 4056 5369
imp 4088 5376
imp 5757 89
imp 5758 89
imp 496 5759
imp 5760 89
imp 5761 89
imp 4064 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 4062 5776
imp 5777 89
imp 5756 5778
imp 5779 89
* 1165 686
= 5781 127
imp 5038 5782
imp 5269 5783
imp 5361 5784
imp 5337 5785
imp 5780 5786
imp 4155 5462
imp 4187 5500
imp 5789 89
imp 5790 89
imp 751 5791
imp 5792 89
imp 5793 89
imp 4163 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 4161 5808
imp 5809 89
imp 5788 5810
imp 5811 89
= 1762 240
imp 5450 5813
imp 1059 5814
imp 5426 5815
imp 5402 5816
imp 5812 5817
all 5818
imp 5461 5538
imp 5494 5576
imp 5821 89
imp 5822 89
imp 2209 5823
imp 5824 89
imp 5825 89
imp 5470 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5468 5840
imp 5841 89
imp 5820 5842
imp 5843 89
imp 5088 5275
imp 2998 5845
imp 1024 5846
imp 5526 5847
imp 5844 5848
all 5849
all 5850
= 408 0
imp 5537 5852
* 59 713
= 5854 17
imp 5855 89
imp 566 5856
imp 5857 89
imp 5858 89
imp 5570 5859
imp 5860 89
imp 5861 89
imp 896 5862
imp 5863 89
imp 5864 89
imp 5546 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5544 5879
imp 5880 89
imp 5853 5881
imp 5882 89
imp 566 5307
imp 3989 5884
imp 2719 5885
imp 3965 5886
imp 5883 5887
all 5888
all 5889
all 5890
spec 5676 389 5718
spec 5891 127 5892
spec 5851 112 5893
spec 5819 17 5894
spec 5787 5 5895
mp 5755 5896 2351
mp 5271 5897 2351
mp 5269 5898 2351
mp 1954 5899 2351
mp 5245 5900 2351
subst 5148 112 5146 5730 5901
* 5 5176
= 1 5147
* 5157 389
spec 5224 389 5225
* 1 686
= 5147 5907
refl 5145
law 5909
subst 5908 69 5157 5215 5910
subst 5148 5905 5903 5906 5911
subst 5904 5145 5903 5912 5910
* 389 5157
* 686 5159
= 5915 1
* 5 5189
* 686 112
* 17 5918
= 5919 70
= 5140 5907
spec 66 389 2351
spec 5921 17 5922
refl 5917
law 5924
subst 5920 5189 5176 5923 5925
* 5 389
* 5927 17
* 17 686
* 5929 1
* 17 5140
= 5930 5931
spec 5183 389 5184
spec 5932 17 5933
* 389 5
* 5935 17
* 686 17
* 5937 112
= 5938 4623
spec 5921 5 5922
refl 5936
law 5941
subst 5939 5935 5927 5940 5942
= 1 5938
* 5937 1
* 686 70
= 5945 5946
* 421 5
* 5948 1
* 421 59
= 5949 5950
all 5951
spec 86 389 2351
spec 5952 5 5953
spec 5947 17 5954
subst 5944 5936 5914 5955 5942
subst 5916 5936 5928 5943 5956
subst 5916 5928 5917 5934 5957
subst 5916 5917 5903 5926 5958
= 5143 5140
* 389 69
refl 5961
law 5962
subst 5960 69 5157 5215 5963
subst 5144 5914 5903 5959 5964
subst 5144 5903 5145 5913 5965
subst 5144 5145 5146 5902 5966
subst 5142 69 193 2351 5967
mp 5127 5139 5968
mp 5124 2351 5969
intro 5970
gen 5971
mp 5047 5123 5972
intro 5973
dne 5974
mp 4617 2351 5975
intro 5976
gen 5977
mp 5043 5044 5978
intro 5979
dne 5980
mp 4616 2351 5981
intro 5982
gen 5983
mp 5040 5041 5984
intro 5985
dne 5986
mp 4557 2351 5987
intro 5988
gen 5989
mp 5040 5041 5990
intro 5991
dne 5992
mp 37 2351 5993
intro 5994
gen 5995
mp 1917 5014 5996
intro 5997
dne 5998
mp 104 2351 5999
intro 6000
= 17 1
= 467 127
imp 6003 89
all 6004
imp 6005 89
imp 6006 191
= 128 240
imp 6008 89
all 6009
imp 6010 89
+ 686 112
= 6012 421
= 467 506
imp 6014 89
all 6015
imp 6016 89
+ 511 240
= 17 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6017 6023
imp 6024 89
imp 6025 89
imp 503 6026
imp 6027 89
imp 6028 89
imp 438 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
= 239 1929
imp 6038 89
all 6039
imp 6040 89
+ 1934 127
= 17 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 6041 6047
imp 6048 89
imp 6049 89
imp 1927 6050
imp 6051 89
imp 6052 89
imp 438 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 572
imp 6062 89
imp 6063 89
imp 6037 6064
imp 6065 89
imp 6066 89
imp 6013 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6011 6081
imp 6082 89
imp 6007 6083
imp 6084 89
imp 6085 191
imp 6006 6086
= 2055 17
imp 6088 89
all 6089
imp 6090 89
imp 6091 191
= 25 389
imp 6093 89
all 6094
imp 6095 89
= 1792 831
imp 2089 1882
imp 6098 89
imp 6099 89
imp 6097 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6096 6114
imp 6115 89
imp 6092 6116
imp 6117 89
imp 6118 191
imp 6091 6119
all 6120
spec 1907 112 2351
spec 6121 17 6122
spec 6087 1 6123
mp 1912 6124 2351
mp 2033 6125 2351
subst 2338 1 0 6126 3837
spec 6087 5 6123
mp 1912 6128 2351
mp 2008 6129 2351
subst 6002 0 1 6127 6130
mp 104 2351 6131
intro 6132
mp 5005 6001 6133
intro 6134
dne 6135
intro 6136
intro 6137
gen 6138
gen 6139
gen 6140
gen 6141
mp 2039 5004 6142
intro 6143
mp 1879 2351 2351
intro 6145
intro 6146
mp 1902 2351 6147
intro 6148
dne 6149
mp 1878 6150 2351
intro 6151
intro 6152
gen 6153
gen 6154
gen 6155
mp 1908 6144 6156
intro 6157
mp 1788 2351 2351
intro 6159
intro 6160
mp 1790 2351 6161
intro 6162
dne 6163
spec 1724 112 2351
mp 1793 6165 2351
intro 6166
mp 1726 6164 6167
= 5149 112
= 5150 127
* 4618 686
= 6171 240
* 240 127
* 6173 421
= 6174 389
* 389 240
* 6176 831
= 6177 1
= 1 686
= 2674 1736
imp 6180 89
all 6181
imp 6182 89
+ 1741 831
= 17 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6183 6189
imp 6190 89
imp 6191 89
imp 1734 6192
imp 6193 89
imp 6194 89
imp 438 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
= 410 999
imp 6204 89
all 6205
imp 6206 89
+ 1004 408
= 17 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 6207 6213
imp 6214 89
imp 6215 89
imp 996 6216
imp 6217 89
imp 6218 89
imp 438 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
= 372 999
imp 6228 89
all 6229
imp 6230 89
+ 1004 112
= 17 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6231 6237
imp 6238 89
imp 6239 89
imp 996 6240
imp 6241 89
imp 6242 89
imp 438 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
= 686 1
imp 6251 6252
imp 6227 6253
= 372 2694
imp 6255 89
all 6256
imp 6257 89
+ 2699 112
= 17 6259
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 6258 6264
imp 6265 89
imp 6266 89
imp 2691 6267
imp 6268 89
imp 6269 89
imp 438 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 104
imp 4088 6279
all 6280
spec 1713 408 2351
spec 6281 389 6282
spec 6254 17 6283
mp 6203 6284 2351
mp 1761 6285 2351
refl 389
law 6287
subst 6179 389 17 6286 6288
* 1 240
* 6290 831
= 6291 112
= 977 1034
imp 6293 89
all 6294
imp 6295 89
+ 1039 421
= 17 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6296 6302
imp 6303 89
imp 6304 89
imp 1031 6305
imp 6306 89
imp 6307 89
imp 438 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
= 372 1736
imp 6317 89
all 6318
imp 6319 89
+ 1741 112
= 17 6321
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
imp 6320 6326
imp 6327 89
imp 6328 89
imp 1734 6329
imp 6330 89
imp 6331 89
imp 438 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 4387
imp 6203 6341
imp 6251 104
imp 3989 6343
all 6344
spec 1713 831 2351
spec 6345 240 6346
spec 6342 5 6347
mp 6316 6348 2351
mp 1059 6349 2351
subst 3924 240 5 6350 3926
* 70 831
= 6352 112
= 1716 1929
imp 6354 89
all 6355
imp 6356 89
+ 1934 686
= 17 6358
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6357 6363
imp 6364 89
imp 6365 89
imp 1927 6366
imp 6367 89
imp 6368 89
imp 438 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
= 977 506
imp 6378 89
all 6379
imp 6380 89
+ 511 421
= 17 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6381 6387
imp 6388 89
imp 6389 89
imp 503 6390
imp 6391 89
imp 6392 89
imp 438 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
= 372 506
imp 6402 89
all 6403
imp 6404 89
+ 511 112
= 17 6406
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 6405 6411
imp 6412 89
imp 6413 89
imp 503 6414
imp 6415 89
imp 6416 89
imp 438 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
= 240 1
imp 6425 6426
imp 6401 6427
= 372 1034
imp 6429 89
all 6430
imp 6431 89
+ 1039 112
= 17 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6432 6438
imp 6439 89
imp 6440 89
imp 1031 6441
imp 6442 89
imp 6443 89
imp 438 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 104
imp 1059 6453
all 6454
spec 1713 686 2351
spec 6455 127 6456
spec 6428 1 6457
mp 6377 6458 2351
imp 1387 463
all 6460
all 6461
* 261 5
s 6463
= 239 6464
imp 6465 89
all 6466
imp 6467 89
* 1 6464
+ 6469 127
= 17 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6468 6475
imp 6476 89
imp 6477 89
imp 6462 6478
imp 6479 89
imp 6480 89
imp 438 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
+ 831 686
= 988 6490
+ 1 127
+ 1 421
= 6492 6493
= 127 421
imp 6494 6495
+ 1 240
= 6497 13
= 240 5
imp 6498 6499
all 6500
spec 46 112 2351
spec 6501 686 6502
spec 6496 831 6503
+ 408 127
= 6505 1
+ 408 421
= 1 6507
refl 6490
law 6509
subst 6508 6490 408 2351 6510
subst 6506 408 6490 6511 2351
mp 6491 6504 6512
subst 6489 112 686 6513 2351
mp 5088 6459 6514
subst 4485 127 1 6515 4621
subst 6353 1 127 6516 2351
subst 6292 5 240 6351 6517
subst 6178 17 389 6289 6518
intro 6519
mp 1763 2351 2351
intro 6521
intro 6522
mp 1765 2351 6523
intro 6524
dne 6525
mp 1763 6520 6526
intro 6527
mp 566 2351 2351
intro 6529
intro 6530
mp 1765 2351 6531
intro 6532
dne 6533
mp 566 6528 6534
intro 6535
mp 1766 2351 2351
intro 6537
intro 6538
mp 1768 2351 6539
intro 6540
dne 6541
mp 1766 6536 6542
intro 6543
mp 1059 2351 2351
intro 6545
intro 6546
mp 1768 2351 6547
intro 6548
dne 6549
mp 1059 6544 6550
intro 6551
mp 1769 2351 2351
intro 6553
intro 6554
mp 1771 2351 6555
intro 6556
dne 6557
mp 1769 6552 6558
intro 6559
mp 1761 2351 2351
intro 6561
intro 6562
mp 1771 2351 6563
intro 6564
dne 6565
mp 1761 6560 6566
intro 6567
mp 1772 2351 2351
intro 6569
intro 6570
mp 1774 2351 6571
intro 6572
dne 6573
mp 1772 6568 6574
intro 6575
mp 1727 2351 2351
intro 6577
intro 6578
mp 1774 2351 6579
intro 6580
dne 6581
mp 1727 6576 6582
intro 6583
mp 1775 6584 2351
mp 6175 2351 6585
intro 6586
gen 6587
mp 1777 2351 6588
intro 6589
dne 6590
mp 6172 2351 6591
intro 6592
gen 6593
mp 1780 2351 6594
intro 6595
dne 6596
mp 6170 2351 6597
intro 6598
gen 6599
mp 1783 2351 6600
intro 6601
dne 6602
mp 6169 2351 6603
intro 6604
gen 6605
mp 1786 6168 6606
intro 6607
dne 6608
intro 6609
intro 6610
intro 6611
intro 6612
intro 6613
gen 6614
gen 6615
gen 6616
gen 6617
gen 6618
gen 6619
gen 6620
mp 1874 6158 6621
intro 6622
= 169 1715
imp 6624 89
all 6625
imp 6626 89
imp 6627 463
all 6628
all 6629
= 239 2770
imp 6631 89
all 6632
imp 6633 89
+ 2775 127
= 17 6635
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
imp 6634 6640
imp 6641 89
imp 6642 89
imp 6630 6643
imp 6644 89
imp 6645 89
imp 438 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 2783 89
imp 6630 6655
imp 6656 89
imp 6657 89
imp 438 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 104
imp 6654 6667
all 6668
all 6669
imp 1713 6670
all 6671
= 239 358
imp 6673 89
all 6674
imp 6675 89
+ 363 127
= 17 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6676 6682
imp 6683 89
imp 6684 89
imp 1131 6685
imp 6686 89
imp 6687 89
imp 438 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 1622 104
imp 6696 6697
all 6698
all 6699
ind 1713
spec 1624 1 2351
mp 1622 6702 2351
subst 2338 1 51 6703 3837
spec 1624 5 2351
mp 6696 6705 2351
subst 6002 51 1 6704 6706
intro 6707
intro 6708
gen 6709
gen 6710
mp 6700 6701 6711
= 17 266
imp 6713 89
imp 566 6714
imp 6715 89
imp 6716 89
all 6717
= 169 976
imp 6719 89
all 6720
imp 6721 89
imp 6722 463
all 6723
all 6724
s 539
* 6726 5
s 6727
= 372 6728
imp 6729 89
all 6730
imp 6731 89
* 1 6728
+ 6733 112
= 17 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6732 6739
imp 6740 89
imp 6741 89
imp 6725 6742
imp 6743 89
imp 6744 89
imp 438 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
= 5 249
imp 6754 89
imp 5112 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6753 6760
spec 1681 17 2351
spec 6761 5 6762
mp 6654 6763 2351
= 17 249
imp 6765 89
imp 5112 6766
imp 6767 89
imp 6768 89
all 6769
= 239 6728
imp 6771 89
all 6772
imp 6773 89
+ 6733 127
= 17 6775
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 6774 6780
imp 6781 89
imp 6782 89
imp 6725 6783
imp 6784 89
imp 6785 89
imp 438 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
= 169 1801
imp 6795 89
all 6796
imp 6797 89
imp 6798 463
all 6799
all 6800
s 1715
* 6802 5
s 6803
= 372 6804
imp 6805 89
all 6806
imp 6807 89
* 1 6804
+ 6809 112
= 17 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6808 6815
imp 6816 89
imp 6817 89
imp 6801 6818
imp 6819 89
imp 6820 89
imp 438 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
* 241 1
= 5 6830
imp 6831 89
imp 5038 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6829 6837
spec 1681 112 2351
spec 6838 5 6839
mp 6794 6840 2351
* 241 17
= 6842 1
mp 6765 2351 2351
intro 6844
intro 6845
mp 6767 2351 6846
intro 6847
dne 6848
subst 4737 17 249 6849 4895
= 6842 6830
= 467 1837
imp 6852 89
all 6853
imp 6854 89
+ 1842 240
= 17 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6855 6861
imp 6862 89
imp 6863 89
imp 1835 6864
imp 6865 89
imp 6866 89
imp 438 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 5038 6002
imp 6875 6876
imp 5450 104
imp 1978 6878
all 6879
spec 6880 5 2351
spec 6877 1 6881
= 112 246
imp 6883 89
imp 5245 6884
mp 5245 2351 2351
intro 6886
intro 6887
mp 6885 2351 6888
intro 6889
dne 6890
mp 5245 6882 6891
mp 5112 2351 2351
intro 6893
intro 6894
mp 6767 2351 6895
intro 6896
dne 6897
mp 5112 6892 6898
refl 246
law 6900
subst 6851 5 1 6899 6901
subst 6843 249 17 6850 6902
mp 6883 2351 2351
intro 6904
intro 6905
mp 6885 2351 6906
intro 6907
dne 6908
subst 3848 246 17 6903 6909
mp 4557 2351 6910
intro 6911
gen 6912
mp 6770 6841 6913
intro 6914
dne 6915
mp 37 2351 6916
intro 6917
gen 6918
mp 6718 6764 6919
intro 6920
dne 6921
intro 6922
intro 6923
gen 6924
gen 6925
intro 6926
gen 6927
mp 6672 6712 6928
mp 1714 6623 6929
intro 6930
imp 1637 1156
all 6932
imp 1684 6933
all 6934
imp 1622 1156
all 6936
ind 1684
spec 1147 0 2351
subst 1156 51 1 6704 6939
intro 6940
gen 6941
mp 6937 6938 6942
= 5 266
imp 6944 89
imp 566 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6666 6950
spec 1681 5 2351
spec 6951 1 6952
mp 1637 6953 2351
subst 2277 5 1672 2351 3833
= 356 261
imp 6956 89
all 6957
imp 6958 89
= 356 238
imp 6960 89
all 6961
imp 6962 89
= 356 246
imp 6964 89
all 6965
imp 6966 89
imp 1156 6967
imp 6963 6968
spec 1163 168 2351
spec 6969 1 6970
spec 1147 17 2351
mp 6959 6971 6972
imp 566 1156
spec 6974 1 2351
mp 1671 6975 2351
mp 1156 6973 6976
subst 1156 1672 5 6955 6977
intro 6978
mp 1673 2351 2351
intro 6980
intro 6981
mp 1675 2351 6982
intro 6983
dne 6984
mp 1673 6979 6985
intro 6986
mp 1671 2351 2351
intro 6988
intro 6989
mp 1675 2351 6990
intro 6991
dne 6992
mp 1671 6987 6993
intro 6994
mp 1676 6995 2351
mp 1152 2351 6996
intro 6997
gen 6998
mp 1678 6954 6999
intro 7000
dne 7001
intro 7002
gen 7003
intro 7004
gen 7005
mp 6935 6943 7006
mp 1685 6931 7007
intro 7008
imp 6718 89
= 112 249
imp 7011 89
imp 5112 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
s 6842
= 7 7018
imp 7019 89
all 7020
imp 7021 89
* 1 7018
+ 7023 5
= 112 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7022 7029
imp 7030 89
imp 7031 89
all 7032
= 240 300
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 298 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
all 7043
spec 1231 5 2351
spec 7044 1 7045
spec 1229 112 7046
= 127 6830
imp 7048 89
imp 5038 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
spec 7052 1 2351
= 127 431
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 430 7060
imp 7061 89
= 389 300
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 298 7067
imp 7068 89
= 389 455
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
imp 453 7074
imp 7075 89
imp 7069 7076
imp 535 7077
all 7078
all 7079
= 169 541
imp 7081 89
all 7082
imp 7083 89
+ 546 17
= 127 7085
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 7084 7090
imp 7091 89
imp 7092 89
imp 7080 7093
imp 7094 89
imp 7095 89
imp 7062 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
spec 5110 17 2351
* 51 17
s 7103
= 426 7104
imp 7105 89
all 7106
imp 7107 89
* 1 7104
+ 7109 51
= 112 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 7108 7115
imp 7116 89
* 447 127
s 7118
= 446 7119
imp 7120 89
all 7121
imp 7122 89
* 1 7119
+ 7124 444
= 240 7125
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
imp 7123 7130
imp 7131 89
imp 1544 7132
imp 1641 7133
all 7134
all 7135
imp 7136 7032
imp 7137 89
imp 7138 89
imp 7117 7139
imp 7140 89
spec 7099 5 2351
mp 7117 2351 2351
= 372 976
imp 7144 89
all 7145
imp 7146 89
= 7 1275
imp 7148 89
all 7149
imp 7150 89
* 1 1275
+ 7152 5
= 389 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 7151 7158
imp 7159 89
+ 6464 1
* 618 240
s 7162
= 7161 7163
imp 7164 89
all 7165
imp 7166 89
* 1 7163
+ 7168 6463
= 389 7169
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 7167 7174
imp 7175 89
imp 7160 7176
imp 7147 7177
* 447 389
s 7179
= 446 7180
imp 7181 89
all 7182
imp 7183 89
* 1 7180
+ 7185 444
= 686 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 7184 7191
imp 7192 89
imp 1402 7193
imp 6798 7194
all 7195
spec 7196 5 2351
spec 7178 1 7197
= 2968 1715
imp 7199 89
all 7200
imp 7201 89
= 372 421
imp 7203 89
all 7204
imp 7205 89
= 3959 5
imp 7207 89
all 7208
imp 7209 89
= 372 5
imp 7211 89
all 7212
imp 7213 89
imp 7210 7214
imp 7206 7215
imp 108 2364
imp 2276 7217
all 7218
spec 125 6 2351
spec 7219 389 7220
spec 7216 539 7221
mp 1641 7222 2351
spec 102 389 2351
mp 7202 7223 7224
mp 6627 7198 7225
mp 1544 7226 2351
intro 7227
intro 7228
gen 7229
gen 7230
mp 7136 2351 7231
mp 7031 7232 2351
intro 7233
mp 7138 7143 7234
intro 7235
mp 7141 7142 7236
intro 7237
mp 7101 7102 7238
intro 7239
mp 5112 2351 7240
+ 1646 1
* 2768 17
s 7243
= 7242 7244
imp 7245 89
all 7246
imp 7247 89
* 1 7244
+ 7249 1645
= 112 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7248 7255
imp 7256 89
= 239 7244
imp 7258 89
all 7259
imp 7260 89
+ 7249 127
= 112 7262
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 7261 7267
imp 7268 89
* 6726 112
s 7270
= 467 7271
imp 7272 89
all 7273
imp 7274 89
* 1 7271
+ 7276 240
= 127 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7275 7282
imp 7283 89
= 7 7271
imp 7285 89
all 7286
imp 7287 89
+ 7276 5
= 127 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 7288 7294
imp 7295 89
imp 7296 3848
imp 7284 7297
* 6802 127
s 7299
= 169 7300
imp 7301 89
all 7302
imp 7303 89
* 1 7300
+ 7305 17
= 240 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7304 7311
imp 7312 89
= 7 7300
imp 7314 89
all 7315
imp 7316 89
+ 7305 5
= 240 7318
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 7317 7323
imp 7324 89
imp 7325 104
imp 7313 7326
all 7327
= 169 1275
imp 7329 89
all 7330
imp 7331 89
+ 7152 17
= 389 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7332 7338
imp 7339 89
imp 7160 104
imp 7340 7341
all 7342
all 7343
= 686 329
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
imp 327 7349
imp 7350 89
= 686 341
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 340 7356
imp 7357 89
imp 7358 104
imp 7351 7359
all 7360
all 7361
all 7362
spec 354 17 2351
spec 7363 5 7364
spec 7344 238 7365
spec 7328 112 7366
spec 7298 249 7367
mp 7269 7368 2351
= 467 241
imp 7370 89
all 7371
imp 7372 89
= 2055 539
imp 7374 89
all 7375
imp 7376 89
* 539 112
s 7378
= 7 7379
imp 7380 89
all 7381
imp 7382 89
* 1 7379
+ 7384 5
= 127 7385
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 7383 7390
imp 7391 89
+ 541 1
= 7393 7271
imp 7394 89
all 7395
imp 7396 89
+ 7276 540
= 127 7398
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 7397 7403
imp 7404 89
imp 7392 7405
imp 7377 7406
imp 6627 7133
all 7408
spec 7409 127 2351
spec 7407 1 7410
spec 92 238 2351
mp 7373 7411 7412
mp 7031 7413 2351
mp 7257 7369 7414
mp 7011 7241 7415
intro 7416
mp 7014 7055 7417
intro 7418
mp 7054 2351 7419
intro 7420
gen 7421
mp 7033 7047 7422
intro 7423
dne 7424
intro 7425
mp 681 2351 2351
intro 7427
intro 7428
mp 1627 2351 7429
intro 7430
dne 7431
mp 681 7426 7432
intro 7433
mp 1576 2351 2351
intro 7435
intro 7436
mp 1627 2351 7437
intro 7438
dne 7439
mp 1576 7434 7440
intro 7441
mp 1628 2351 2351
intro 7443
intro 7444
mp 1630 2351 7445
intro 7446
dne 7447
mp 1628 7442 7448
intro 7449
mp 438 2351 2351
intro 7451
intro 7452
mp 1630 2351 7453
intro 7454
dne 7455
mp 438 7450 7456
intro 7457
mp 1631 7458 2351
mp 7017 2351 7459
intro 7460
gen 7461
mp 1633 2351 7462
intro 7463
dne 7464
mp 7010 2351 7465
intro 7466
gen 7467
mp 1636 2351 7468
intro 7469
dne 7470
intro 7471
gen 7472
gen 7473
mp 1682 7009 7474
intro 7475
= 5 51
= 17 51
= 239 7104
imp 7479 89
all 7480
imp 7481 89
+ 7109 127
= 112 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 7482 7488
imp 7489 89
= 7 7104
imp 7491 89
all 7492
imp 7493 89
+ 7109 5
= 112 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 7494 7500
imp 7501 89
imp 7502 3830
imp 7490 7503
* 51 112
s 7505
= 169 7506
imp 7507 89
all 7508
imp 7509 89
* 1 7506
+ 7511 17
= 127 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7510 7517
imp 7518 89
= 7 7506
imp 7520 89
all 7521
imp 7522 89
+ 7511 5
= 127 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7523 7529
imp 7530 89
imp 7531 104
imp 7519 7532
all 7533
= 389 329
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
imp 327 7539
imp 7540 89
= 389 341
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 340 7546
imp 7547 89
imp 7548 104
imp 7541 7549
all 7550
all 7551
all 7552
spec 354 5 2351
spec 7553 1 7554
spec 352 0 7555
spec 7534 17 7556
spec 7504 51 7557
mp 384 7558 2351
mp 438 7559 2351
intro 7560
mp 384 2351 2351
intro 7562
intro 7563
mp 1612 2351 7564
intro 7565
dne 7566
mp 384 7561 7567
intro 7568
mp 1131 2351 2351
intro 7570
intro 7571
mp 1612 2351 7572
intro 7573
dne 7574
mp 1131 7569 7575
intro 7576
mp 1613 2351 2351
intro 7578
intro 7579
mp 1615 2351 7580
intro 7581
dne 7582
mp 1613 7577 7583
intro 7584
mp 1615 2351 7453
intro 7586
dne 7587
mp 438 7585 7588
intro 7589
mp 1616 7590 2351
mp 7478 2351 7591
intro 7592
gen 7593
mp 1618 2351 7594
intro 7595
dne 7596
mp 7477 2351 7597
intro 7598
gen 7599
mp 1621 2351 7600
intro 7601
dne 7602
intro 7603
gen 7604
mp 1625 7476 7605
intro 7606
imp 1637 89
all 7608
imp 7609 89
imp 1609 7610
all 7611
imp 1622 89
all 7613
imp 7614 89
ind 1609
spec 7613 51 2351
mp 1143 7617 2351
intro 7618
mp 7615 7616 7619
imp 6666 89
all 7621
imp 7622 89
spec 7621 58 2351
* 241 112
s 7625
+ 7626 1
= 7627 2770
imp 7628 89
all 7629
imp 7630 89
+ 2775 7625
= 17 7632
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 7631 7637
imp 7638 89
imp 7639 89
imp 6630 7640
imp 7641 89
imp 7642 89
imp 438 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 1671 7651
spec 1605 5 2351
spec 7652 1 7653
mp 1569 7654 2351
mp 1603 7624 7655
intro 7656
mp 7623 2351 7657
intro 7658
gen 7659
mp 1608 2351 7660
intro 7661
dne 7662
intro 7663
gen 7664
mp 7612 7620 7665
mp 1610 7607 7666
intro 7667
* 241 127
s 7669
+ 7670 1
= 7671 2770
imp 7672 89
all 7673
imp 7674 89
+ 2775 7669
= 17 7676
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 7675 7681
imp 7682 89
imp 7683 89
imp 6630 7684
imp 7685 89
imp 7686 89
imp 438 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
* 539 240
s 7696
+ 7697 1
= 7698 6728
imp 7699 89
all 7700
imp 7701 89
+ 6733 7696
= 17 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 7702 7708
imp 7709 89
imp 7710 89
imp 6725 7711
imp 7712 89
imp 7713 89
imp 438 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
= 7 1272
imp 7723 89
all 7724
imp 7725 89
* 1 1272
+ 7727 5
= 389 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 7726 7733
imp 7734 89
imp 7735 307
imp 6722 7736
all 7737
all 7738
imp 7739 89
imp 7710 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 1402 307
imp 6798 7748
all 7749
all 7750
imp 7751 89
imp 6817 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
* 261 17
= 831 1490
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 1488 7766
imp 7767 89
imp 7768 307
imp 1482 7769
all 7770
all 7771
imp 7772 89
imp 1478 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
all 7781
all 7782
spec 1513 5 2351
spec 7783 1 7784
spec 1511 261 7785
spec 7760 7761 7786
* 1715 389
s 7788
+ 7789 1
= 7790 6804
imp 7791 89
all 7792
imp 7793 89
+ 6809 7788
= 17 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
imp 7794 7800
imp 7801 89
imp 7802 89
imp 6801 7803
imp 7804 89
imp 7805 89
imp 438 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
= 169 409
imp 7815 89
all 7816
imp 7817 89
imp 7818 463
all 7819
all 7820
* 976 686
s 7822
+ 7823 1
s 976
* 7825 5
s 7826
= 7824 7827
imp 7828 89
all 7829
imp 7830 89
* 1 7827
+ 7832 7822
= 17 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 7831 7838
imp 7839 89
imp 7840 89
imp 7821 7841
imp 7842 89
imp 7843 89
imp 438 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
= 112 431
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
imp 430 7857
imp 7858 89
= 240 455
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 453 7864
imp 7865 89
imp 7040 7866
imp 6798 7867
all 7868
all 7869
= 112 7795
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7794 7875
imp 7876 89
imp 7877 89
imp 7870 7878
imp 7879 89
imp 7880 89
imp 7859 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
spec 7850 5 2351
spec 7884 1 2351
= 426 7506
imp 7889 89
all 7890
imp 7891 89
+ 7511 51
= 127 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 7892 7898
imp 7899 89
= 356 539
imp 7901 89
all 7902
imp 7903 89
= 356 1715
imp 7905 89
all 7906
imp 7907 89
* 51 127
s 7909
= 7 7910
imp 7911 89
all 7912
imp 7913 89
* 1 7910
+ 7915 5
= 240 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7914 7921
imp 7922 89
imp 7923 7502
imp 7908 7924
spec 7738 0 2351
spec 7925 51 7926
spec 1147 240 2351
mp 7904 7927 7928
mp 7900 7929 2351
mp 438 2351 7930
= 5 686
imp 7932 89
* 447 240
s 7934
= 446 7935
imp 7936 89
all 7937
imp 7938 89
* 1 7935
+ 7940 444
= 389 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7939 7946
imp 7947 89
+ 447 1
= 7949 976
imp 7950 89
all 7951
imp 7952 89
+ 618 1
= 7954 1801
imp 7955 89
all 7956
imp 7957 89
* 618 389
s 7959
= 7 7960
imp 7961 89
all 7962
imp 7963 89
* 1 7960
+ 7965 5
= 686 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 7964 7971
imp 7972 89
= 7 620
imp 7974 89
all 7975
imp 7976 89
+ 625 5
= 240 7978
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
imp 7977 7983
imp 7984 89
imp 7973 7985
imp 7958 7986
imp 1497 7735
imp 7818 7988
all 7989
spec 7990 6 2351
spec 7987 58 7991
= 7954 6
imp 7993 89
all 7994
imp 7995 89
imp 7214 7996
spec 175 6 2351
spec 7997 686 7998
mp 535 7999 2351
mp 7953 7992 8000
= 372 831
imp 8002 89
all 8003
imp 8004 89
* 261 389
s 8006
= 7 8007
imp 8008 89
all 8009
imp 8010 89
* 1 8007
+ 8012 5
= 686 8013
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
imp 8011 8018
imp 8019 89
= 7161 7960
imp 8021 89
all 8022
imp 8023 89
+ 7965 6463
= 686 8025
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 8024 8030
imp 8031 89
imp 8020 8032
imp 8005 8033
* 447 686
s 8035
= 446 8036
imp 8037 89
all 8038
imp 8039 89
* 1 8036
+ 8041 444
= 421 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8040 8047
imp 8048 89
imp 1497 8049
imp 1832 8050
all 8051
spec 8052 5 2351
spec 8034 1 8053
mp 535 8054 2351
all 7990
= 169 504
imp 8057 89
all 8058
imp 8059 89
imp 8060 1530
all 8061
all 8062
= 372 1801
imp 8064 89
all 8065
imp 8066 89
imp 348 8020
imp 8067 8068
imp 8063 8069
= 169 1032
imp 8071 89
all 8072
imp 8073 89
* 168 831
s 8075
= 7 8076
imp 8077 89
all 8078
imp 8079 89
* 1 8076
+ 8081 5
= 408 8082
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 8080 8087
imp 8088 89
imp 8089 1497
imp 8074 8090
all 8091
all 8092
imp 7735 1497
imp 7818 8094
imp 8093 8095
all 8096
* 168 408
s 8098
= 7 8099
imp 8100 89
all 8101
imp 8102 89
* 1 8099
+ 8104 5
= 391 8105
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 8103 8110
imp 8111 89
imp 8112 1529
imp 1387 8113
all 8114
all 8115
imp 1402 1529
imp 1537 8117
imp 8116 8118
all 8119
all 8120
* 168 391
s 8122
= 7 8123
imp 8124 89
all 8125
imp 8126 89
* 1 8123
+ 8128 5
= 398 8129
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
imp 8127 8134
imp 8135 89
= 408 1395
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 1393 8141
imp 8142 89
imp 8136 8143
imp 1387 8144
all 8145
all 8146
= 421 1443
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 1441 8152
imp 8153 89
imp 8154 8089
imp 1537 8155
imp 8147 8156
all 8157
all 8158
all 8159
* 168 398
s 8161
= 7 8162
imp 8163 89
all 8164
imp 8165 89
* 1 8162
+ 8167 5
= 423 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8166 8173
imp 8174 89
imp 8175 1402
imp 1387 8176
all 8177
all 8178
imp 1544 8112
imp 1537 8180
imp 8179 8181
all 8182
all 8183
all 8184
all 8185
= 713 1522
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 1520 8191
imp 8192 89
imp 8193 1402
imp 1387 8194
all 8195
all 8196
= 398 1395
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 1393 8202
imp 8203 89
imp 1544 8204
imp 1537 8205
imp 8197 8206
all 8207
all 8208
all 8209
all 8210
all 8211
spec 1553 240 2351
spec 8212 127 8213
spec 8186 112 8214
spec 8160 17 8215
spec 8121 1715 8216
spec 8097 5 8217
spec 8070 1 8218
mp 8056 8219 2351
mp 6722 8220 2351
mp 307 8221 2351
mp 7735 8055 8222
mp 7948 8001 8223
intro 8224
= 25 421
imp 8226 89
all 8227
imp 8228 89
imp 6002 89
imp 8230 7214
imp 121 8231
spec 210 5 2351
spec 8232 686 8233
= 372 6
imp 8235 89
all 8236
imp 8237 89
imp 8238 121
spec 1179 5 2351
spec 8239 686 8240
mp 6722 8241 2351
mp 8229 8234 8242
mp 7933 8243 2351
mp 535 8225 8244
mp 462 2351 8245
intro 8246
* 6 17
s 8248
+ 8249 1
s 6
* 8251 127
s 8252
= 8250 8253
imp 8254 89
all 8255
imp 8256 89
* 1 8253
+ 8258 8248
= 240 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
imp 8257 8264
imp 8265 89
subst 2277 5 686 2351 3833
+ 1803 1
s 1801
* 8269 127
s 8270
= 8268 8271
imp 8272 89
all 8273
imp 8274 89
* 1 8271
+ 8276 1802
= 240 8277
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 8275 8282
imp 8283 89
* 976 112
s 8285
= 7 8286
imp 8287 89
all 8288
imp 8289 89
* 1 8286
+ 8291 5
= 127 8292
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 8290 8297
imp 8298 89
= 1716 8286
imp 8300 89
all 8301
imp 8302 89
+ 8291 686
= 127 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8303 8309
imp 8310 89
* 1801 127
s 8312
= 977 8313
imp 8314 89
all 8315
imp 8316 89
* 1 8313
+ 8318 421
= 240 8319
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 8317 8324
imp 8325 89
= 7 8313
imp 8327 89
all 8328
imp 8329 89
+ 8318 5
= 240 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8330 8336
imp 8337 89
imp 8338 6252
imp 8326 8339
* 409 240
s 8341
= 169 8342
imp 8343 89
all 8344
imp 8345 89
* 1 8342
+ 8347 17
= 389 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8346 8353
imp 8354 89
= 7 8342
imp 8356 89
all 8357
imp 8358 89
+ 8347 5
= 389 8360
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 8359 8365
imp 8366 89
imp 8367 104
imp 8355 8368
all 8369
= 169 8007
imp 8371 89
all 8372
imp 8373 89
+ 8012 17
= 686 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 8374 8380
imp 8381 89
imp 8020 104
imp 8382 8383
all 8384
all 8385
= 421 329
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 327 8391
imp 8392 89
= 421 341
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 340 8398
imp 8399 89
imp 8400 104
imp 8393 8401
all 8402
all 8403
all 8404
spec 354 112 2351
spec 8405 17 8406
spec 8386 686 8407
spec 8370 389 8408
spec 8340 1 8409
* 976 240
s 8411
= 1716 8412
imp 8413 89
all 8414
imp 8415 89
* 1 8412
+ 8417 686
= 389 8418
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
imp 8416 8423
imp 8424 89
= 977 976
imp 8426 89
all 8427
imp 8428 89
= 2674 1801
imp 8430 89
all 8431
imp 8432 89
* 1801 389
s 8434
= 7 8435
imp 8436 89
all 8437
imp 8438 89
* 1 8435
+ 8440 5
= 686 8441
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8439 8446
imp 8447 89
imp 8448 8338
imp 8433 8449
spec 7990 686 2351
spec 8450 389 8451
spec 92 1715 2351
mp 8429 8452 8453
mp 8425 8454 2351
mp 8311 8410 8455
= 169 1316
imp 8457 89
all 8458
imp 8459 89
* 1 1316
+ 8461 17
= 240 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 8460 8467
imp 8468 89
subst 8469 5 686 2351 2351
mp 8299 8456 8470
subst 8284 389 1 8471 2351
subst 8266 686 5 8267 8472
mp 462 2351 8473
intro 8474
mp 7933 8247 8475
intro 8476
dne 8477
intro 8478
intro 8479
gen 8480
gen 8481
mp 6725 2351 8482
mp 7710 8483 2351
intro 8484
mp 7713 7931 8485
intro 8486
mp 7716 7888 8487
intro 8488
mp 7886 7887 8489
intro 8490
intro 8491
mp 7739 2351 2351
intro 8493
intro 8494
mp 7741 2351 8495
intro 8496
dne 8497
mp 7739 8492 8498
intro 8499
mp 7710 2351 2351
intro 8501
intro 8502
mp 7741 2351 8503
intro 8504
dne 8505
mp 7710 8500 8506
intro 8507
mp 7742 8508 2351
mp 7852 2351 8509
intro 8510
gen 8511
mp 7744 2351 8512
intro 8513
dne 8514
mp 7814 2351 8515
intro 8516
gen 8517
mp 7747 7787 8518
intro 8519
dne 8520
intro 8521
mp 1478 2351 2351
intro 8523
intro 8524
mp 1559 2351 8525
intro 8526
dne 8527
mp 1478 8522 8528
intro 8529
mp 1557 2351 2351
intro 8531
intro 8532
mp 1559 2351 8533
intro 8534
dne 8535
mp 1557 8530 8536
intro 8537
mp 1560 2351 2351
intro 8539
intro 8540
mp 1562 2351 8541
intro 8542
dne 8543
mp 1560 8538 8544
intro 8545
mp 1562 2351 7453
intro 8547
dne 8548
mp 438 8546 8549
intro 8550
mp 1563 8551 2351
mp 7722 2351 8552
intro 8553
gen 8554
mp 1565 2351 8555
intro 8556
dne 8557
mp 7695 2351 8558
intro 8559
gen 8560
mp 1568 2351 8561
intro 8562
dne 8563
intro 8564
gen 8565
gen 8566
mp 1606 7668 8567
intro 8568
* 261 686
s 8570
= 7 8571
imp 8572 89
all 8573
imp 8574 89
* 1 8571
+ 8576 5
= 421 8577
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 8575 8582
imp 8583 89
imp 8584 89
all 8585
imp 1529 89
all 8587
imp 8588 89
= 408 300
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
imp 298 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
all 8599
spec 1231 389 2351
spec 8600 240 8601
spec 8589 5 8602
= 169 8571
imp 8604 89
all 8605
imp 8606 89
+ 8576 17
= 421 8608
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
imp 8607 8613
imp 8614 89
* 238 421
s 8616
= 7 8617
imp 8618 89
all 8619
imp 8620 89
* 1 8617
+ 8622 5
= 831 8623
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 8621 8628
imp 8629 89
* 238 389
s 8631
= 169 8632
imp 8633 89
all 8634
imp 8635 89
* 1 8632
+ 8637 17
= 686 8638
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 8636 8643
imp 8644 89
= 7 8632
imp 8646 89
all 8647
imp 8648 89
+ 8637 5
= 686 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8649 8655
imp 8656 89
imp 8657 104
imp 8645 8658
= 7 2041
imp 8660 89
all 8661
imp 8662 89
+ 2046 5
= 421 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
imp 8663 8669
imp 8670 89
imp 8671 104
imp 2054 8672
all 8673
* 261 421
s 8675
= 169 8676
imp 8677 89
all 8678
imp 8679 89
* 1 8676
+ 8681 17
= 831 8682
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
imp 8680 8687
imp 8688 89
= 7 8676
imp 8690 89
all 8691
imp 8692 89
+ 8681 5
= 831 8694
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
imp 8693 8699
imp 8700 89
imp 8701 104
imp 8689 8702
all 8703
all 8704
= 408 329
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 327 8710
imp 8711 89
= 408 341
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 340 8717
imp 8718 89
imp 8719 104
imp 8712 8720
all 8721
all 8722
all 8723
spec 354 240 2351
spec 8724 127 8725
spec 8705 17 8726
spec 8674 1 8727
spec 8659 5 8728
= 372 127
imp 8730 89
all 8731
imp 8732 89
= 239 240
imp 8734 89
all 8735
imp 8736 89
imp 8630 8657
imp 8737 8738
imp 1482 8090
all 8740
spec 8741 17 2351
spec 8739 1 8742
mp 8733 8743 2351
mp 8584 8744 2351
mp 7160 8729 8745
mp 7340 8746 2351
subst 8630 1 5 8747 2351
mp 8615 2351 8748
intro 8749
gen 8750
mp 8586 8603 8751
intro 8752
dne 8753
intro 8754
intro 8755
intro 8756
gen 8757
gen 8758
gen 8759
gen 8760
gen 8761
gen 8762
gen 8763
mp 1554 8569 8764
intro 8765
imp 1259 1195
imp 1156 8767
all 8768
+ 240 17
+ 8770 1
= 8771 5
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8769 8776
imp 8777 89
imp 8778 89
imp 1156 8779
imp 8780 89
imp 8781 89
all 8782
+ 1919 1
= 8784 5
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 1198 8789
imp 8790 89
imp 8791 89
imp 1156 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
spec 1208 113 2351
spec 8797 5 8798
imp 1529 307
imp 1641 8800
all 8801
all 8802
imp 8803 89
imp 1697 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 1497 1450
imp 1482 8813
all 8814
all 8815
imp 8816 89
all 8817
imp 5010 1195
imp 1156 8819
all 8820
imp 1529 1450
imp 1641 8822
all 8823
all 8824
imp 8825 89
all 8826
imp 8827 89
imp 3878 8828
imp 8821 8829
imp 1156 8830
= 2968 5
imp 8832 89
all 8833
imp 8834 89
imp 8089 1450
imp 1387 8836
all 8837
all 8838
imp 8839 89
all 8840
imp 8841 89
imp 8835 8842
imp 1198 8843
imp 1156 8844
all 8845
= 391 1395
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
imp 1393 8851
imp 8852 89
imp 8853 1450
imp 1387 8854
all 8855
all 8856
imp 8857 89
all 8858
imp 8859 89
imp 7210 8860
imp 1198 8861
imp 1156 8862
all 8863
all 8864
spec 1463 127 2351
spec 8865 112 8866
spec 8846 17 8867
spec 8831 1 8868
mp 1156 8869 2351
mp 8769 8870 2351
= 416 8770
imp 8872 89
all 8873
imp 8874 89
= 983 1919
imp 8876 89
all 8877
imp 8878 89
imp 8788 3878
imp 8879 8880
= 2968 17
imp 8882 89
all 8883
imp 8884 89
imp 108 8835
imp 8885 8886
all 8887
+ 127 5
spec 125 127 2351
spec 8888 8889 8890
spec 8881 1 8891
= 8889 8889
spec 8873 5 2351
refl 8889
law 8895
mp 8893 8894 8896
intro 8897
mp 8875 8892 8898
mp 8775 8899 2351
mp 3868 8871 8900
= 467 541
imp 8902 89
all 8903
imp 8904 89
+ 546 240
= 17 8906
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
imp 8905 8911
imp 8912 89
imp 8089 307
imp 535 8914
all 8915
all 8916
imp 8917 89
imp 8913 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
= 239 7626
imp 8927 89
all 8928
imp 8929 89
* 1 7626
+ 8931 127
= 5 8932
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
imp 8930 8937
imp 8938 89
= 127 7728
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 7726 8944
imp 8945 89
= 112 7728
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 7726 8951
imp 8952 89
imp 8946 8953
imp 1641 8954
all 8955
all 8956
imp 8957 89
imp 8939 8958
imp 8959 89
imp 8960 89
all 8961
imp 5010 1307
imp 1156 8963
all 8964
= 8 389
imp 8966 89
all 8967
imp 8968 89
imp 8969 1373
imp 1156 8970
all 8971
* 539 127
s 8973
= 169 8974
imp 8975 89
all 8976
imp 8977 89
* 1 8974
+ 8979 17
= 5 8980
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 8978 8985
imp 8986 89
= 240 1395
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
imp 1393 8992
imp 8993 89
imp 8994 1409
imp 535 8995
all 8996
all 8997
imp 8998 89
imp 8987 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 1191 9004
imp 8972 9005
imp 1369 9006
imp 1191 1263
imp 1156 9008
all 9009
= 5 7333
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
imp 7332 9015
imp 9016 89
= 389 1490
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 1488 9022
imp 9023 89
= 112 1490
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 1488 9029
imp 9030 89
imp 9024 9031
imp 1387 9032
all 9033
all 9034
imp 9035 89
imp 9017 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 1259 9041
imp 9010 9042
imp 1255 9043
all 9044
spec 1425 1 2351
spec 1424 5 9046
spec 9045 112 9047
spec 9007 17 9048
mp 1152 9049 2351
mp 8965 9050 2351
= 8784 17
imp 9052 89
all 9053
imp 9054 89
= 113 1919
imp 9056 89
all 9057
imp 9058 89
= 128 5270
imp 9060 89
all 9061
imp 9062 89
+ 5270 1
= 9064 5
imp 9065 89
all 9066
imp 9067 89
imp 9068 1435
imp 9063 9069
= 416 17
imp 9071 89
all 9072
imp 9073 89
imp 108 3868
imp 9074 9075
all 9076
spec 125 17 2351
spec 9077 8770 9078
spec 9070 5 9079
+ 17 240
= 9081 8770
spec 9057 240 2351
+ 1 112
= 113 9084
spec 15 17 2351
spec 9085 240 9086
mp 9082 9083 9087
intro 9088
mp 9059 9080 9089
mp 9055 9090 2351
mp 117 9051 9091
= 2055 2803
imp 9093 89
all 9094
imp 9095 89
+ 2808 389
= 17 9097
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 9096 9102
imp 9103 89
imp 8112 307
imp 5097 9105
all 9106
all 9107
imp 9108 89
imp 9104 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
spec 9115 1 2351
imp 1529 8953
imp 1641 9119
all 9120
all 9121
imp 9122 89
imp 8939 9123
imp 9124 89
spec 8921 17 2351
mp 8939 2351 2351
= 240 8013
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
imp 8011 9132
imp 9133 89
= 127 8013
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
imp 8011 9139
imp 9140 89
imp 9134 9141
imp 7206 9142
= 240 1490
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
imp 1488 9148
imp 9149 89
imp 9024 9150
imp 5097 9151
all 9152
spec 9153 5 2351
spec 9143 1 9154
mp 1641 9155 2351
* 261 831
s 9157
= 7 9158
imp 9159 89
all 9160
imp 9161 89
* 1 9158
+ 9163 5
= 408 9164
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
imp 9162 9169
imp 9170 89
imp 9171 9134
imp 7206 9172
imp 8112 9024
imp 5097 9174
all 9175
spec 9176 5 2351
spec 9173 1 9177
mp 1641 9178 2351
mp 1529 9179 2351
mp 8946 9156 9180
intro 9181
intro 9182
gen 9183
gen 9184
mp 9122 9127 9185
intro 9186
mp 9125 9126 9187
intro 9188
mp 8923 9118 9189
intro 9190
intro 9191
mp 8957 2351 2351
intro 9193
intro 9194
mp 8959 2351 9195
intro 9196
dne 9197
mp 8957 9192 9198
intro 9199
intro 9127
intro 9201
mp 8959 2351 9202
intro 9203
dne 9204
mp 8939 9200 9205
intro 9206
mp 8960 9207 2351
mp 9117 2351 9208
intro 9209
gen 9210
mp 8962 9092 9211
intro 9212
dne 9213
mp 8926 2351 9214
intro 9215
gen 9216
mp 8818 8901 9217
intro 9218
dne 9219
intro 9220
mp 8775 2351 2351
intro 9222
intro 9223
mp 8777 2351 9224
intro 9225
dne 9226
mp 8775 9221 9227
intro 9228
mp 8769 2351 2351
intro 9230
intro 9231
mp 8777 2351 9232
intro 9233
dne 9234
mp 8769 9229 9235
intro 9236
mp 8778 2351 2351
intro 9238
intro 9239
mp 8780 2351 9240
intro 9241
dne 9242
mp 8778 9237 9243
intro 9244
mp 1156 2351 2351
intro 9246
intro 9247
mp 8780 2351 9248
intro 9249
dne 9250
mp 1156 9245 9251
intro 9252
mp 8781 9253 2351
mp 8812 2351 9254
intro 9255
gen 9256
mp 8783 8799 9257
intro 9258
dne 9259
gen 9260
gen 9261
gen 9262
gen 9263
mp 1514 8766 9264
intro 9265
imp 1497 8953
imp 2311 9267
all 9268
all 9269
imp 9270 89
all 9271
imp 9272 89
imp 1191 9273
all 9274
= 25 17
imp 9276 89
all 9277
imp 9278 89
spec 9274 5 2351
spec 92 5 2351
mp 9279 9280 9281
intro 9282
= 169 238
imp 9284 89
all 9285
imp 9286 89
imp 9287 9267
all 9288
all 9289
imp 9290 89
all 9291
imp 9292 89
imp 1314 9293
imp 9274 9294
all 9295
= 2 17
imp 9297 89
all 9298
imp 9299 89
imp 1128 1451
all 9301
all 9302
imp 9303 89
all 9304
imp 9305 89
imp 9300 9306
ind 9274
= 0 300
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 298 9313
imp 9314 89
imp 7735 9315
imp 1128 9316
all 9317
all 9318
spec 9304 0 2351
= 169 17
imp 9321 89
all 9322
imp 9323 89
spec 181 5 2351
imp 97 7214
imp 2337 9326
spec 7219 0 7220
spec 9327 5 9328
mp 1128 9329 2351
spec 97 5 2351
mp 9300 9330 9331
mp 9324 9325 9332
intro 9333
dne 9334
intro 9335
intro 9336
gen 9337
gen 9338
mp 9319 9320 9339
intro 9340
intro 9341
mp 9307 9308 9342
mp 1191 2351 2351
= 169 241
imp 9345 89
all 9346
imp 9347 89
imp 1529 1409
imp 9348 9349
all 9350
all 9351
imp 9352 89
all 9353
imp 9354 89
imp 8020 89
all 9356
imp 1497 89
all 9358
imp 9359 89
= 831 300
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 298 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
all 9370
spec 1231 240 2351
spec 9371 127 9372
spec 9360 5 9373
imp 8089 9031
imp 1573 9375
all 9376
all 9377
imp 9378 89
all 9379
imp 9380 89
* 238 240
s 9382
= 169 9383
imp 9384 89
all 9385
imp 9386 89
* 1 9383
+ 9388 17
= 5 9389
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
imp 9387 9394
imp 9395 89
imp 9150 9031
imp 1482 9397
all 9398
all 9399
imp 9400 89
imp 9396 9401
imp 9402 89
imp 9403 89
all 9404
= 356 240
imp 9406 89
all 9407
imp 9408 89
= 59 389
imp 9410 89
all 9411
imp 9412 89
imp 5010 9413
imp 1156 9414
all 9415
* 241 389
s 9417
= 169 9418
imp 9419 89
all 9420
imp 9421 89
* 1 9418
+ 9423 17
= 5 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 9422 9429
imp 9430 89
= 389 1522
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 1520 9436
imp 9437 89
= 112 1522
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 1520 9443
imp 9444 89
imp 9438 9445
imp 1641 9446
all 9447
all 9448
imp 9449 89
imp 9431 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 5010 9455
imp 9416 9456
imp 9409 9457
= 356 389
imp 9459 89
all 9460
imp 9461 89
= 59 686
imp 9463 89
all 9464
imp 9465 89
imp 1191 9466
imp 1156 9467
all 9468
= 5 8608
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
imp 8607 9474
imp 9475 89
= 686 8082
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 8080 9481
imp 9482 89
= 112 8082
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 8080 9488
imp 9489 89
imp 9483 9490
imp 1387 9491
all 9492
all 9493
imp 9494 89
imp 9476 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 8969 9500
imp 9469 9501
imp 9462 9502
all 9503
= 421 1395
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
imp 1393 9509
imp 9510 89
imp 9511 1409
imp 1387 9512
all 9513
all 9514
imp 9515 89
imp 1383 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 1191 9521
imp 1376 9522
imp 1369 9523
all 9524
all 9525
spec 1425 5 2351
spec 9526 112 9527
spec 9504 17 9528
spec 9458 1 9529
mp 1255 9530 2351
imp 3899 9413
imp 1156 9532
spec 9533 1 2351
mp 1156 9534 2351
= 25 240
imp 9536 89
all 9537
imp 9538 89
imp 3868 108
imp 9539 9540
spec 125 1 2351
spec 124 112 9542
spec 9541 240 9543
mp 1259 9544 2351
mp 3786 9545 2351
mp 8969 9535 9546
intro 9547
intro 9548
gen 9549
mp 1266 9531 9550
= 2968 127
imp 9552 89
all 9553
imp 9554 89
imp 7210 108
imp 8229 9556
spec 124 389 9542
spec 9557 112 9558
* 238 686
s 9560
= 7 9561
imp 9562 89
all 9563
imp 9564 89
* 1 9561
+ 9566 5
= 421 9567
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 9565 9572
imp 9573 89
= 8 421
imp 9575 89
all 9576
imp 9577 89
imp 9574 9578
= 8 831
imp 9580 89
all 9581
imp 9582 89
imp 1529 9583
all 9584
= 8 408
imp 9586 89
all 9587
imp 9588 89
imp 8596 9589
all 9590
all 9591
spec 1430 389 2351
spec 9592 240 9593
spec 9585 17 9594
spec 9579 1 9595
mp 8020 9596 2351
mp 3899 9559 9597
mp 9555 9598 2351
mp 1259 9551 9599
imp 8112 9445
imp 6627 9601
all 9602
all 9603
imp 9604 89
all 9605
imp 9606 89
spec 9605 1 2351
= 5 240
imp 9609 89
= 372 686
imp 9611 89
all 9612
imp 9613 89
= 389 8694
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
imp 8693 9619
imp 9620 89
= 127 8694
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 8693 9626
imp 9627 89
imp 9621 9628
imp 9614 9629
= 240 8082
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
imp 8080 9635
imp 9636 89
imp 9483 9637
imp 535 9638
all 9639
spec 9640 5 2351
spec 9630 1 9641
mp 1482 9642 2351
* 261 408
s 9644
= 7 9645
imp 9646 89
all 9647
imp 9648 89
* 1 9645
+ 9650 5
= 391 9651
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
imp 9649 9656
imp 9657 89
imp 9658 9621
imp 9614 9659
imp 8136 9483
imp 535 9661
all 9662
spec 9663 5 2351
spec 9660 1 9664
mp 1482 9665 2351
mp 8089 9666 2351
mp 9150 9643 9667
intro 9668
spec 8232 240 8233
spec 8239 240 8240
mp 1573 9671 2351
mp 6096 9670 9672
mp 9610 9673 2351
mp 1482 9669 9674
mp 9031 2351 9675
intro 9676
* 6 421
s 9678
= 169 9679
imp 9680 89
all 9681
imp 9682 89
* 1 9679
+ 9684 17
= 127 9685
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 9683 9690
imp 9691 89
subst 2277 5 240 2351 3833
= 7 962
imp 9694 89
all 9695
imp 9696 89
+ 967 5
= 408 9698
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 9697 9703
imp 9704 89
* 1715 421
s 9706
= 7 9707
imp 9708 89
all 9709
imp 9710 89
* 1 9707
+ 9712 5
= 127 9713
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
imp 9711 9718
imp 9719 89
= 239 962
imp 9721 89
all 9722
imp 9723 89
+ 967 127
= 408 9725
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9724 9730
imp 9731 89
* 1715 408
s 9733
= 467 9734
imp 9735 89
all 9736
imp 9737 89
* 1 9734
+ 9739 240
= 391 9740
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 9738 9745
imp 9746 89
= 7 9734
imp 9748 89
all 9749
imp 9750 89
+ 9739 5
= 391 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 9751 9757
imp 9758 89
imp 9759 3848
imp 9747 9760
* 976 391
s 9762
= 169 9763
imp 9764 89
all 9765
imp 9766 89
* 1 9763
+ 9768 17
= 398 9769
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
imp 9767 9774
imp 9775 89
= 7 9763
imp 9777 89
all 9778
imp 9779 89
+ 9768 5
= 398 9781
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 9780 9786
imp 9787 89
imp 9788 104
imp 9776 9789
all 9790
spec 4708 240 4729
spec 9791 112 9792
spec 9761 1 9793
mp 9732 9794 2351
mp 9705 9795 2351
subst 9720 112 1 9796 2351
intro 9797
* 6 408
s 9799
= 169 9800
imp 9801 89
all 9802
imp 9803 89
* 1 9800
+ 9805 17
= 391 9806
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
imp 9804 9811
imp 9812 89
subst 3924 240 5 9693 3926
subst 9813 5 240 9814 2351
mp 9705 9798 9815
subst 9692 240 5 9693 9816
mp 9031 2351 9817
intro 9818
mp 9610 9677 9819
intro 9820
dne 9821
intro 9822
intro 9823
gen 9824
gen 9825
mp 9378 9608 9826
intro 9827
intro 9828
mp 9400 2351 2351
intro 9830
intro 9831
mp 9402 2351 9832
intro 9833
dne 9834
mp 9400 9829 9835
intro 9836
mp 9396 2351 2351
intro 9838
intro 9839
mp 9402 2351 9840
intro 9841
dne 9842
mp 9396 9837 9843
intro 9844
mp 9403 9845 2351
mp 9607 2351 9846
intro 9847
gen 9848
mp 9405 9600 9849
intro 9850
dne 9851
mp 9381 2351 9852
intro 9853
gen 9854
mp 9357 9374 9855
intro 9856
dne 9857
mp 9355 2351 9858
intro 9859
gen 9860
mp 9272 9344 9861
intro 9862
dne 9863
intro 9864
= 25 168
imp 9866 89
all 9867
imp 9868 89
imp 186 108
imp 9869 9870
spec 124 193 9542
spec 9871 17 9872
spec 102 1 2351
mp 102 9873 9874
mp 1314 9875 2351
mp 1191 9865 9876
intro 9877
intro 9878
gen 9879
mp 9296 9343 9880
mp 9275 9283 9881
intro 9882
intro 9883
intro 9884
gen 9885
gen 9886
gen 9887
gen 9888
mp 1464 9266 9889
intro 9890
mp 304 2351 2351
intro 9892
intro 9893
mp 306 2351 9894
intro 9895
dne 9896
+ 5 299
= 9898 127
spec 9537 299 2351
* 5 323
+ 17 9901
= 9902 1
subst 4485 127 300 2351 4621
= 25 42
spec 15 5 2351
spec 9905 299 9906
subst 9903 300 127 9904 9907
mp 9899 9900 9908
intro 9909
mp 9539 2351 9910
intro 9911
gen 9912
mp 303 9897 9913
intro 9914
dne 9915
intro 9916
gen 9917
gen 9918
gen 9919
gen 9920
mp 1431 9891 9921
intro 9922
= 7 127
imp 9924 89
all 9925
imp 9926 89
* 6 240
s 9928
* 9929 1
* 9383 17
s 9931
= 9930 9932
imp 9933 89
all 9934
imp 9935 89
imp 9927 9936
all 9937
imp 9938 89
all 9939
imp 204 1263
imp 1156 9941
all 9942
* 6 389
s 9944
* 9945 1
* 8007 17
s 9947
= 9946 9948
imp 9949 89
all 9950
imp 9951 89
imp 1314 9952
all 9953
imp 9954 89
all 9955
imp 9956 89
imp 9943 9957
imp 1255 9958
spec 1331 17 2351
spec 9959 5 9960
mp 1369 9961 2351
mp 1376 9962 2351
= 372 9383
imp 9964 89
all 9965
imp 9966 89
+ 9388 112
= 5 9968
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
imp 9967 9973
imp 9974 89
imp 1497 9031
imp 1482 9976
all 9977
all 9978
imp 9979 89
imp 9975 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
* 323 5
s 9986
* 322 240
+ 9988 17
* 9987 9989
+ 240 9990
= 9991 329
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 327 9996
imp 9997 89
* 9418 112
s 9999
* 9417 686
+ 10001 127
* 10000 10002
+ 686 10003
= 10004 1395
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 1393 10009
imp 10010 89
imp 1402 10011
imp 1387 10012
all 10013
all 10014
imp 10015 89
imp 9998 10016
imp 10017 89
s 308
* 293 127
+ 10020 5
* 10019 10021
+ 127 10022
spec 9983 10023 2351
= 25 322
imp 10025 89
all 10026
imp 10027 89
imp 121 8238
spec 175 5 2351
spec 10029 293 10030
= 128 322
imp 10032 89
all 10033
imp 10034 89
= 113 240
imp 10036 89
all 10037
imp 10038 89
imp 3868 121
imp 10039 10040
= 128 17
imp 10042 89
all 10043
imp 10044 89
imp 108 1435
imp 10045 10046
all 10047
spec 125 5 2351
spec 10048 112 10049
spec 10041 293 10050
mp 2282 10051 2351
+ 7909 1
= 10053 322
imp 10054 89
all 10055
imp 10056 89
= 128 7909
imp 10058 89
all 10059
imp 10060 89
* 51 240
= 416 10062
imp 10063 89
all 10064
imp 10065 89
+ 10062 1
= 10067 5
imp 10068 89
all 10069
imp 10070 89
imp 10071 3868
imp 10066 10072
spec 3881 7505 3882
spec 10073 293 10074
= 112 7505
spec 4371 7505 4372
= 1 7909
spec 56 112 2351
refl 7505
law 10080
subst 10078 7505 112 10079 10081
mp 10076 10077 10082
mp 10061 10075 10083
= 128 127
imp 10085 89
all 10086
imp 10087 89
= 10067 246
imp 10089 89
all 10090
imp 10091 89
imp 3868 10092
imp 6963 10093
= 356 241
imp 10095 89
all 10096
imp 10097 89
+ 7103 1
= 10099 1645
imp 10100 89
all 10101
imp 10102 89
imp 108 10103
imp 10098 10104
all 10105
= 10099 148
imp 10107 89
all 10108
imp 10109 89
imp 108 10110
imp 1369 10111
all 10112
all 10113
spec 157 51 2351
spec 10114 168 10115
spec 10106 112 10116
spec 10094 112 10117
mp 6959 10118 6972
spec 92 112 2351
mp 10088 10119 10120
mp 10057 10084 10121
mp 10035 10052 10122
mp 10028 10031 10123
mp 327 2351 10124
* 1 10021
+ 10126 127
* 10127 294
+ 10128 5
= 10023 10129
spec 9993 10127 2351
s 1346
* 10132 9989
+ 240 10133
* 1 9989
+ 10135 240
* 10136 323
+ 10137 17
= 10134 10138
* 9383 1
s 10140
* 9382 389
+ 10142 5
* 10141 10143
+ 389 10144
* 1 10143
+ 10146 389
* 10147 9383
+ 10148 5
= 10145 10149
all 10150
* 9418 1
s 10152
* 9417 17
+ 10154 5
* 10153 10155
+ 17 10156
* 1 10155
+ 10158 17
* 10159 9418
+ 10160 5
= 10157 10161
all 10162
all 10163
spec 1344 293 2351
spec 10164 127 10165
spec 10151 5 10166
spec 10139 1 10167
mp 10130 10131 10168
intro 10169
mp 9995 10125 10170
intro 10171
mp 9998 2351 10172
* 1389 1
= 10174 10003
imp 10175 89
all 10176
imp 10177 89
* 8571 1
= 10179 5
imp 10180 89
all 10181
imp 10182 89
+ 421 5
= 10184 8608
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
imp 8607 10189
imp 10190 89
imp 10183 10191
imp 8615 10192
+ 10142 112
* 9932 10194
= 169 8617
imp 10196 89
all 10197
imp 10198 89
+ 8622 17
= 831 10200
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
imp 10199 10205
imp 10206 89
* 8617 1
= 10208 5
imp 10209 89
all 10210
imp 10211 89
+ 831 5
= 10213 10200
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
imp 10199 10218
imp 10219 89
imp 10212 10220
imp 10207 10221
all 10222
= 169 9158
imp 10224 89
all 10225
imp 10226 89
+ 9163 17
= 408 10228
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
imp 10227 10233
imp 10234 89
* 9158 1
= 10236 5
imp 10237 89
all 10238
imp 10239 89
+ 408 5
= 10241 10228
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
imp 10227 10246
imp 10247 89
imp 10240 10248
imp 10235 10249
all 10250
all 10251
= 391 329
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
imp 327 10257
imp 10258 89
+ 391 5
= 10260 329
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
imp 327 10265
imp 10266 89
imp 1350 10267
imp 10259 10268
all 10269
all 10270
all 10271
spec 1364 389 2351
spec 10272 240 10273
spec 10252 5 10274
spec 10223 1 10275
spec 10193 10195 10276
mp 1402 10277 2351
= 10174 10000
imp 10279 89
all 10280
imp 10281 89
* 539 686
s 10283
* 10284 127
s 10285
= 10179 10286
imp 10287 89
all 10288
imp 10289 89
* 10286 5
= 10179 10291
imp 10292 89
all 10293
imp 10294 89
imp 10290 10295
= 10208 17
imp 10297 89
all 10298
imp 10299 89
= 10208 69
imp 10301 89
all 10302
imp 10303 89
imp 10300 10304
all 10305
spec 1176 9929 2351
spec 10306 9932 10307
spec 10296 10194 10308
= 7 389
imp 10310 89
all 10311
imp 10312 89
* 6 686
s 10314
* 10315 1
= 10316 10286
imp 10317 89
all 10318
imp 10319 89
imp 10313 10320
spec 10321 5 2351
mp 1387 10322 2351
mp 10282 10309 10323
mp 10178 10278 10324
intro 10325
intro 10326
gen 10327
gen 10328
mp 10015 10173 10329
intro 10330
mp 10018 10024 10331
intro 10332
mp 9985 2351 10333
intro 10334
gen 10335
mp 9940 9963 10336
intro 10337
dne 10338
intro 10339
intro 10340
intro 10341
gen 10342
gen 10343
gen 10344
gen 10345
mp 1426 9923 10346
intro 10347
mp 327 2351 2351
intro 10349
intro 10350
mp 335 2351 10351
intro 10352
dne 10353
mp 327 2351 10354
mp 333 2351 2351
intro 10356
intro 10357
mp 335 2351 10358
intro 10359
dne 10360
+ 389 17
= 10362 9968
imp 10363 89
all 10364
imp 10365 89
= 10140 17
imp 10367 89
all 10368
+ 9423 127
= 6012 10370
imp 10371 89
all 10372
imp 10373 89
* 8 9383
+ 10375 112
= 10362 10376
spec 10372 8 2351
* 18 9418
+ 10379 127
= 9084 10380
* 5 9383
+ 10382 112
subst 6179 389 10383 2351 6288
* 17 9418
+ 10385 127
+ 10386 1
= 10387 10380
* 9418 5
= 1 10389
refl 10140
law 10391
subst 10390 10140 17 2351 10392
subst 4737 17 10140 10393 4895
+ 10386 10389
= 10395 1
* 127 240
* 1 10397
* 5 10397
+ 5174 112
+ 10399 10400
+ 5 10401
+ 6290 10402
+ 10398 10403
+ 1 10404
= 1 10380
= 10380 1
+ 10399 5174
+ 5 10408
+ 6290 10409
+ 10398 10410
+ 1 10411
+ 10412 112
* 240 389
* 5 10414
* 17 10414
+ 10416 5176
+ 17 10417
+ 5927 10418
+ 10415 10419
+ 5 10420
+ 10421 127
= 10422 1
+ 10411 112
+ 1 10424
+ 10420 127
+ 5 10426
= 10427 8
= 10426 1
+ 10410 112
+ 10398 10430
+ 10419 127
+ 10415 10432
+ 10415 1
= 10433 10434
= 10432 1
+ 10409 112
+ 6290 10437
+ 10418 127
+ 5927 10439
+ 5927 1
= 10440 10441
= 10439 1
+ 10408 112
+ 5 10444
+ 10417 127
+ 17 10446
= 10447 25
+ 10417 1
+ 5176 1
+ 10416 10450
= 10449 10451
* 389 686
* 112 10453
+ 10454 5
+ 10455 1
+ 10454 8
= 10456 10457
all 10458
spec 23 10399 2351
spec 10459 5174 10460
spec 10452 112 10461
refl 10445
law 10463
subst 10448 10444 10401 10462 10464
+ 10418 1
+ 17 10449
= 10466 10467
+ 112 8
= 159 10469
all 10470
spec 23 5 2351
spec 10471 10408 10472
spec 10468 112 10473
subst 10443 10445 10402 10465 10474
refl 10438
law 10476
subst 10442 10437 10402 10475 10477
+ 10419 1
+ 5927 10466
= 10479 10480
+ 5929 5
+ 10482 1
+ 5929 8
= 10483 10484
all 10485
spec 23 6290 2351
spec 10486 10409 10487
spec 10481 112 10488
subst 10436 10438 10403 10478 10489
refl 10431
law 10491
subst 10435 10430 10403 10490 10492
+ 10420 1
+ 10415 10479
= 10494 10495
* 17 10453
+ 10497 5
+ 10498 1
+ 10497 8
= 10499 10500
all 10501
spec 23 10398 2351
spec 10502 10410 10503
spec 10496 112 10504
subst 10429 10431 10404 10493 10505
refl 10425
law 10507
subst 10428 10424 10404 10506 10508
+ 10421 1
+ 5 10494
= 10510 10511
spec 23 1 2351
spec 22 10411 10513
spec 10512 112 10514
subst 10423 10425 10405 10509 10515
= 10380 6492
= 10379 1
+ 10397 240
+ 51 10519
* 13 10520
+ 5 17
+ 10414 389
+ 51 10523
* 10522 10524
= 10525 1
+ 10398 6290
+ 1 10527
+ 10528 10409
+ 10415 5927
+ 5 10530
+ 10531 10418
= 10532 1
+ 10527 10409
+ 1 10534
+ 10530 10418
+ 5 10536
= 10537 8
+ 10530 1
+ 10415 10441
= 10539 10540
spec 10502 6290 10503
spec 10541 10409 10542
refl 10535
law 10544
subst 10538 10534 10411 10543 10545
+ 10531 1
+ 5 10539
= 10547 10548
spec 22 10527 10513
spec 10549 10409 10550
subst 10533 10535 10412 10546 10551
* 1 10520
* 5 10520
+ 10553 10554
* 5 10524
* 17 10524
+ 10556 10557
= 10558 1
+ 10528 10554
+ 10531 10557
= 10561 10547
= 10557 1
* 5 51
* 5 10519
+ 10564 10565
* 17 51
* 17 10523
+ 10567 10568
= 10569 1
+ 5 10565
+ 17 10568
= 10572 25
+ 10414 1
* 17 10574
+ 10416 70
= 10575 10576
* 112 8
+ 148 1165
= 10578 10579
all 10580
spec 74 5 2351
spec 10581 10397 10582
spec 10577 240 10583
refl 10571
law 10585
subst 10573 10565 10408 10584 10586
+ 1 10568
= 10569 10588
spec 53 5 2351
refl 10566
law 10591
subst 10589 10564 5 10590 10592
subst 10570 10571 10409 10587 10593
* 17 356
+ 10567 70
= 10595 10596
spec 10581 51 10582
spec 10597 10519 10598
subst 10563 10566 10409 10594 10599
refl 10560
law 10601
subst 10562 10554 10409 10600 10602
+ 1 10557
= 10558 10604
= 10556 1
* 1 10519
+ 52 10607
* 5 10523
+ 10564 10609
= 10610 1
+ 1 10607
+ 5 10609
= 10613 8
* 5 10574
+ 10415 59
= 10615 10616
spec 74 1 2351
spec 73 10397 10618
spec 10617 240 10619
refl 10612
law 10621
subst 10614 10607 10527 10620 10622
+ 1 10609
= 10610 10624
spec 53 1 2351
refl 10608
law 10627
subst 10625 52 1 10626 10628
subst 10611 10612 10528 10623 10629
* 5 356
+ 10564 59
= 10631 10632
spec 73 51 10618
spec 10633 10519 10634
subst 10606 10608 10528 10630 10635
refl 10555
law 10637
subst 10605 10553 10528 10636 10638
subst 10559 10560 10529 10603 10639
* 10522 1
+ 59 70
= 10641 10642
spec 80 1 2351
spec 79 5 10644
spec 10643 10520 10645
subst 10526 10555 10529 10640 10646
subst 10526 10529 10412 10552 10647
* 13 9383
* 10522 9418
= 10650 10641
= 9418 1
+ 10519 51
+ 10523 51
= 10654 1
+ 51 240
+ 10397 10656
+ 10414 356
+ 51 10574
= 10658 10659
+ 10453 8
+ 10453 1
+ 5 10662
= 10661 10663
all 10664
spec 34 10397 2351
spec 10665 51 10666
spec 10660 240 10667
+ 240 51
+ 10397 10669
+ 389 51
+ 10414 10671
= 10672 10574
+ 1 389
= 983 10674
spec 15 240 2351
spec 10675 51 10676
refl 10670
law 10678
subst 10673 10669 10656 10677 10679
+ 10523 1
+ 10414 983
= 10681 10682
+ 10453 5
+ 10684 1
= 10685 10661
all 10686
spec 23 10397 2351
spec 10687 240 10688
spec 10683 51 10689
subst 10655 10670 10657 10680 10690
subst 10655 10657 10520 10668 10691
s 10519
= 1 10654
+ 10519 0
s 10695
+ 10523 0
s 10697
= 10698 193
add0 10519
law 10700
refl 10696
law 10702
subst 10699 10695 10519 10701 10703
addS 10519 0
law 10705
subst 10655 10696 10693 10704 10706
refl 10653
law 10708
subst 10694 10653 10693 10707 10709
= 9418 193
= 9417 1
+ 51 127
* 10713 240
* 10656 389
= 10715 1
+ 240 10397
spec 10675 10397 10676
+ 10062 10397
* 51 389
+ 10720 10414
+ 1 10414
= 10721 10722
spec 56 240 2351
refl 10719
law 10725
subst 10723 10062 240 10724 10726
* 10656 1
* 240 1
+ 55 10729
= 10728 10730
+ 51 5
* 10732 1
+ 55 59
= 10733 10734
all 10735
spec 80 51 2351
spec 10736 127 10737
spec 10731 240 10738
subst 10716 10719 10717 10727 10739
subst 10716 10717 10519 10718 10740
= 9417 5167
= 241 1
+ 127 51
= 416 6497
spec 15 127 2351
spec 10745 51 10746
= 1 10669
= 10669 1
+ 127 0
s 10750
+ 240 0
s 10752
= 10753 193
refl 10751
law 10755
subst 10754 10750 127 4398 10756
addS 127 0
law 10758
subst 10749 10751 238 10757 10759
refl 10744
law 10761
subst 10748 10744 238 10760 10762
subst 10743 10744 10713 10747 10763
refl 9382
law 10765
subst 10742 238 10713 10764 10766
subst 10712 10714 10519 10741 10767
refl 9383
law 10769
subst 10711 9382 10519 10768 10770
subst 10652 10693 10653 10710 10771
subst 10652 10653 10520 10692 10772
refl 10649
law 10774
subst 10651 9383 10520 10773 10775
= 10379 9423
spec 9905 1 9906
refl 10375
law 10779
subst 10777 8 13 10778 10780
subst 10518 10649 10521 10776 10781
subst 10518 10521 10412 10648 10782
refl 10376
law 10784
subst 10517 10375 10412 10783 10785
subst 10407 10413 10405 10516 10786
subst 10406 10376 10405 10787 10785
+ 10402 10528
+ 5176 127
+ 10416 10790
+ 17 10791
+ 10792 10531
= 10793 1
+ 6290 10401
+ 10398 10795
+ 1 10796
+ 5 10797
+ 5927 10791
+ 10415 10799
+ 5 10800
+ 17 10801
= 10802 1
+ 5 10796
+ 1 10804
+ 17 10800
+ 5 10806
= 10807 8
= 10806 1
+ 5 10795
+ 10398 10810
+ 17 10799
+ 10415 10812
= 10813 10434
+ 17 10441
+ 5927 25
= 10815 10816
+ 5 113
= 10469 10818
all 10819
spec 34 5 2351
spec 10820 6290 10821
spec 10817 10401 10822
refl 10811
law 10824
subst 10814 10810 10403 10823 10825
+ 17 10434
+ 10415 25
= 10827 10828
spec 10820 10398 10821
spec 10829 10795 10830
subst 10809 10811 10404 10826 10831
refl 10805
law 10833
subst 10808 10804 10404 10832 10834
spec 10820 1 10821
spec 32 10796 10836
subst 10803 10805 10405 10835 10837
+ 10401 10528
+ 5 10839
+ 10791 10531
+ 17 10841
= 10842 25
= 10841 1
+ 6290 10400
+ 10398 10845
+ 1 10846
+ 10399 10847
+ 5927 10790
+ 10415 10849
+ 5 10850
+ 10416 10851
= 10852 1
+ 10399 10846
+ 1 10854
+ 10416 10850
+ 5 10856
= 10857 8
= 10856 1
+ 10399 10845
+ 10398 10860
+ 10416 10849
+ 10415 10862
= 10863 10434
+ 10416 10441
+ 10416 1
+ 5927 10866
= 10865 10867
+ 10454 1
+ 5 10869
= 10457 10870
all 10871
spec 34 10399 2351
spec 10872 6290 10873
spec 10868 10400 10874
refl 10861
law 10876
subst 10864 10860 10795 10875 10877
+ 10416 10434
+ 10415 10866
= 10879 10880
spec 10872 10398 10873
spec 10881 10845 10882
subst 10859 10861 10796 10878 10883
refl 10855
law 10885
subst 10858 10854 10796 10884 10886
+ 10416 8
+ 5 10866
= 10888 10889
spec 10872 1 10873
spec 10890 10846 10891
subst 10853 10855 10797 10887 10892
+ 10400 10528
+ 10399 10894
+ 10790 10531
+ 10416 10896
= 10897 10866
= 10896 1
+ 6290 112
+ 10398 10900
+ 1 10901
+ 5174 10902
+ 5927 127
+ 10415 10904
+ 5 10905
+ 5176 10906
= 10907 1
+ 5174 10901
+ 1 10909
+ 5176 10905
+ 5 10911
= 10912 8
= 10911 1
+ 5174 10900
+ 10398 10915
+ 5176 10904
+ 10415 10917
= 10918 10434
+ 5176 10441
+ 5927 10450
= 10920 10921
* 112 686
+ 10923 8
+ 10923 1
+ 5 10925
= 10924 10926
all 10927
spec 34 5174 2351
spec 10928 6290 10929
spec 10922 112 10930
refl 10916
law 10932
subst 10919 10915 10845 10931 10933
+ 5176 10434
+ 10415 10450
= 10935 10936
spec 10928 10398 10929
spec 10937 10900 10938
subst 10914 10916 10846 10934 10939
refl 10910
law 10941
subst 10913 10909 10846 10940 10942
+ 5176 8
+ 5 10450
= 10944 10945
spec 10928 1 10929
spec 10946 10901 10947
subst 10908 10910 10847 10943 10948
+ 112 10528
+ 5174 10950
+ 127 10531
+ 5176 10952
= 10953 10450
= 10952 1
+ 112 10527
+ 1 10956
+ 127 10530
+ 5 10958
= 10959 8
= 10958 1
+ 112 6290
+ 10398 10962
+ 127 5927
+ 10415 10964
= 10965 10434
= 128 6492
spec 15 112 2351
spec 10967 6290 10968
refl 10963
law 10970
subst 10966 10962 10900 10969 10971
+ 127 10434
+ 10415 128
= 10973 10974
+ 240 8
+ 5 416
= 10976 10977
all 10978
spec 34 112 2351
spec 10979 10398 10980
spec 10975 6290 10981
subst 10961 10963 10901 10972 10982
refl 10957
law 10984
subst 10960 10956 10901 10983 10985
+ 127 8
+ 5 128
= 10987 10988
spec 10979 1 10980
spec 10989 10527 10990
subst 10955 10957 10902 10986 10991
refl 10951
law 10993
subst 10954 10950 10902 10992 10994
+ 10790 1
+ 5176 128
= 10996 10997
+ 10923 5
+ 10999 1
= 11000 10924
all 11001
spec 23 5174 2351
spec 11002 112 11003
spec 10998 10528 11004
subst 10899 10951 10903 10995 11005
subst 10899 10903 10847 10949 11006
refl 10895
law 11008
subst 10898 10894 10847 11007 11009
+ 10791 1
+ 10416 10996
= 11011 11012
spec 10459 10400 10460
spec 11013 10528 11014
subst 10844 10895 10848 11010 11015
subst 10844 10848 10797 10893 11016
refl 10840
law 11018
subst 10843 10839 10797 11017 11019
+ 10792 1
+ 17 11011
= 11021 11022
spec 10471 10401 10472
spec 11023 10528 11024
subst 10794 10840 10798 11020 11025
subst 10794 10798 10405 10838 11026
+ 10402 10140
+ 10792 10389
= 11029 11021
= 10389 1
* 10520 1
* 10524 5
= 11033 1
* 10519 1
+ 55 11035
* 10523 5
+ 357 11037
= 11038 1
+ 1 11035
+ 5 11037
= 11041 8
= 11037 1
* 10397 1
+ 11044 10729
* 10414 5
+ 11046 5935
= 11047 1
+ 10398 10729
+ 10415 5935
= 11050 10434
spec 5168 1 5169
refl 11049
law 11053
subst 11051 10729 6290 11052 11054
+ 1 5935
= 11047 11056
= 11046 1
* 127 6290
* 240 5927
= 11060 1
* 1 127
* 11062 240
* 5174 1
* 5 10729
= 11064 11065
spec 86 1 2351
spec 85 127 11067
spec 11066 240 11068
* 127 1
* 11070 240
* 5187 389
= 11072 5167
= 10729 6290
spec 66 127 2351
spec 11074 1 11075
refl 11071
law 11077
subst 11073 11070 11062 11076 11078
= 1 11072
* 5187 1
* 240 59
= 11081 11082
* 5935 1
* 389 59
= 11084 11085
all 11086
spec 86 127 2351
spec 11087 1 11088
spec 11083 240 11089
subst 11080 11071 11059 11090 11078
subst 11061 11071 11063 11079 11091
subst 11061 11063 10398 11069 11092
* 127 10729
* 240 5935
= 11095 10729
refl 11094
law 11097
subst 11096 10729 6290 11052 11098
* 10414 1
* 240 5141
= 11100 11101
spec 11087 240 11088
spec 11102 1 11103
subst 11058 11094 11059 11099 11104
subst 11058 11059 10398 11093 11105
refl 11045
law 11107
subst 11057 11044 10398 11106 11108
subst 11048 11049 10527 11055 11109
* 10523 1
+ 11100 5141
= 11111 11112
* 10684 1
* 10453 1
+ 11115 59
= 11114 11116
all 11117
spec 80 10397 2351
spec 11118 240 11119
spec 11113 1 11120
subst 11043 11045 10527 11110 11121
refl 11040
law 11123
subst 11042 11035 10527 11122 11124
+ 1 11037
= 11038 11126
spec 56 1 2351
refl 11036
law 11129
subst 11127 55 1 11128 11130
subst 11039 11040 10528 11125 11131
* 10524 1
+ 55 11111
= 11133 11134
spec 10736 10519 10737
spec 11135 1 11136
subst 11034 11036 10528 11132 11137
= 10389 64
subst 11139 9383 10520 10773 10392
subst 11031 11032 10528 11138 11140
refl 11028
law 11142
subst 11030 10140 10528 11141 11143
+ 1 10389
= 10395 11145
= 10386 1
= 10386 6492
= 10385 1
= 10385 70
refl 10382
law 11151
subst 11150 9383 10520 10773 11152
subst 11149 10554 10409 10600 11153
refl 10383
law 11155
subst 11148 10382 10409 11154 11156
subst 11147 10437 10402 10475 11157
+ 10383 10140
refl 11159
law 11160
subst 11146 10383 10402 11158 11161
subst 10396 11028 10789 11144 11162
subst 10396 10789 10405 11027 11163
subst 10396 10405 10376 10788 11164
subst 10388 10140 17 10394 11165
subst 10381 10383 389 10384 11166
mp 10377 10378 11167
intro 11168
mp 10374 2351 11169
intro 11170
gen 11171
mp 10369 2351 11172
intro 11173
dne 11174
mp 10366 2351 11175
intro 11176
gen 11177
mp 332 10361 11178
intro 11179
dne 11180
mp 1355 10355 11181
intro 11182
intro 11183
intro 11184
gen 11185
gen 11186
gen 11187
gen 11188
gen 11189
mp 1365 10348 11190
intro 11191
+ 4618 17
* 1465 11193
+ 112 11194
= 11195 1
* 5 112
* 1 11197
* 1 5159
* 112 112
* 17 11200
* 1 11201
+ 17 5159
+ 5 11203
+ 11202 11204
+ 11199 11205
+ 11198 11206
+ 64 11207
* 5 11193
+ 11209 112
* 11210 238
+ 11211 17
= 1 11212
= 11212 1
+ 11202 11203
+ 11199 11215
+ 11198 11216
+ 64 11217
+ 11218 5
* 17 127
* 5 11220
* 112 127
* 5 11222
* 127 127
* 112 11224
* 5 11225
+ 112 11222
+ 11226 11227
+ 11223 11228
+ 11221 11229
+ 5157 11230
+ 11231 17
= 11232 1
+ 11217 5
+ 64 11234
+ 11230 17
+ 5157 11236
+ 5157 1
= 11237 11238
= 11236 1
+ 11216 5
+ 11198 11241
+ 11229 17
+ 11221 11243
+ 11221 1
= 11244 11245
= 11243 1
+ 11215 5
+ 11199 11248
+ 11228 17
+ 11223 11250
+ 11223 1
= 11251 11252
= 11250 1
+ 11203 5
+ 11202 11255
+ 11227 17
+ 11226 11257
+ 11226 1
= 11258 11259
= 11257 1
+ 5 5159
+ 17 11262
+ 112 25
+ 17 113
= 11264 11265
all 10989
spec 34 17 2351
spec 11267 5 11268
spec 11266 5159 11269
+ 5159 5
+ 17 11271
+ 11222 17
+ 112 11273
= 11274 113
+ 11222 1
+ 1 11222
= 11276 11277
spec 15 5159 2351
spec 11278 5 11279
refl 11272
law 11281
subst 11275 11271 11262 11280 11282
+ 11227 1
+ 112 11276
= 11284 11285
+ 8889 1
= 11287 10987
all 11288
spec 23 17 2351
spec 11289 5159 11290
spec 11286 5 11291
subst 11261 11272 11263 11283 11292
subst 11261 11263 11204 11270 11293
refl 11256
law 11295
subst 11260 11255 11204 11294 11296
+ 11228 1
+ 11226 11284
= 11298 11299
* 240 240
* 127 11301
* 17 11302
+ 11303 5
+ 11304 1
+ 11303 8
= 11305 11306
all 11307
spec 23 11202 2351
spec 11308 11203 11309
spec 11300 5 11310
subst 11254 11256 11205 11297 11311
refl 11249
law 11313
subst 11253 11248 11205 11312 11314
+ 11229 1
+ 11223 11298
= 11316 11317
* 17 10397
+ 11319 5
+ 11320 1
+ 11319 8
= 11321 11322
all 11323
spec 23 11199 2351
spec 11324 11215 11325
spec 11318 5 11326
subst 11247 11249 11206 11315 11327
refl 11242
law 11329
subst 11246 11241 11206 11328 11330
+ 11230 1
+ 11221 11316
= 11332 11333
* 112 240
* 17 11335
+ 11336 5
+ 11337 1
+ 11336 8
= 11338 11339
all 11340
spec 23 11198 2351
spec 11341 11216 11342
spec 11334 5 11343
subst 11240 11242 11207 11331 11344
refl 11235
law 11346
subst 11239 11234 11207 11345 11347
+ 11231 1
+ 5157 11332
= 11349 11350
+ 11271 1
+ 5159 8
= 11352 11353
all 11354
spec 23 64 2351
spec 11355 11217 11356
spec 11351 5 11357
subst 11233 11235 11208 11348 11358
= 11212 42
= 11211 1
+ 11199 17
+ 64 11362
+ 51 112
* 11363 11364
+ 11223 112
+ 5157 11366
* 11367 10713
= 11368 1
+ 64 11198
+ 11370 11216
+ 5157 11221
+ 11372 1
+ 5157 11245
= 11373 11374
spec 11355 11198 11356
spec 11375 11216 11376
* 64 11364
* 11362 11364
+ 11378 11379
* 5157 10713
* 11366 10713
+ 11381 11382
= 11383 1
+ 11370 11379
+ 11372 11382
= 11386 11373
= 11382 1
+ 11199 11202
+ 11389 11203
+ 11223 11226
+ 11391 1
+ 11223 11259
= 11392 11393
spec 11324 11202 11325
spec 11394 11203 11395
* 11199 11364
* 17 11364
+ 11397 11398
* 11223 10713
* 112 10713
+ 11400 11401
= 11402 1
+ 11389 11398
+ 11391 11401
= 11405 11392
= 11401 1
+ 10567 5159
* 112 51
+ 11409 11222
= 11410 11277
spec 53 17 2351
refl 11408
law 11413
subst 11411 10567 17 11412 11414
* 112 356
+ 11409 1165
= 11416 11417
* 127 8
* 127 5
+ 11420 11070
= 11419 11421
all 11422
spec 74 17 2351
spec 11423 51 11424
spec 11418 112 11425
subst 11407 11408 11203 11415 11426
refl 11404
law 11428
subst 11406 11398 11203 11427 11429
+ 1 11401
= 11402 11431
= 11400 1
* 11199 51
* 11199 112
+ 11434 11435
* 11223 51
* 11223 127
+ 11437 11438
= 11439 1
+ 11199 11435
+ 11223 11438
= 11442 11252
= 11438 1
* 5159 112
* 1 11445
* 11222 127
* 5 11447
= 11448 59
* 11222 1
* 112 11070
= 11450 11451
* 11420 1
* 127 59
= 11453 11454
all 11455
spec 86 17 2351
spec 11456 112 11457
spec 11452 112 11458
refl 11446
law 11460
subst 11449 11445 11201 11459 11461
* 11223 1
* 5 11450
= 11463 11464
spec 85 5159 11067
spec 11465 112 11466
subst 11444 11446 11202 11462 11467
refl 11441
law 11469
subst 11443 11435 11202 11468 11470
+ 1 11438
= 11439 11472
spec 53 11199 2351
refl 11436
law 11475
subst 11473 11434 11199 11474 11476
subst 11440 11441 11389 11471 11477
* 11223 356
+ 11437 11463
= 11479 11480
* 11319 8
* 11319 5
* 11319 1
+ 11483 11484
= 11482 11485
all 11486
spec 74 11199 2351
spec 11487 51 11488
spec 11481 112 11489
subst 11433 11436 11389 11478 11490
refl 11399
law 11492
subst 11432 11397 11389 11491 11493
subst 11403 11404 11390 11430 11494
* 11366 1
+ 11463 1165
= 11496 11497
* 11320 1
+ 11484 59
= 11499 11500
all 11501
spec 80 11199 2351
spec 11502 17 11503
spec 11498 11364 11504
subst 11388 11399 11390 11495 11505
subst 11388 11390 11216 11396 11506
refl 11385
law 11508
subst 11387 11379 11216 11507 11509
+ 1 11382
= 11383 11511
= 11381 1
* 64 51
* 64 112
+ 11514 11515
* 5157 51
* 5157 127
+ 11517 11518
= 11519 1
+ 64 11515
+ 5157 11518
= 11522 11238
* 5157 1
* 5 70
= 11524 11525
spec 85 5 11067
spec 11526 112 11527
refl 11521
law 11529
subst 11523 11515 11198 11528 11530
+ 1 11518
= 11519 11532
spec 53 64 2351
refl 11516
law 11535
subst 11533 11514 64 11534 11536
subst 11520 11521 11370 11531 11537
* 5157 356
+ 11517 11524
= 11539 11540
* 5159 8
* 5159 5
+ 11543 5222
= 11542 11544
all 11545
spec 74 64 2351
spec 11546 51 11547
spec 11541 112 11548
subst 11513 11516 11370 11538 11549
refl 11380
law 11551
subst 11512 11378 11370 11550 11552
subst 11384 11385 11371 11510 11553
* 11367 1
+ 11524 11496
= 11555 11556
* 11271 1
+ 5222 59
= 11558 11559
all 11560
spec 80 64 2351
spec 11561 11362 11562
spec 11557 11364 11563
subst 11369 11380 11371 11554 11564
subst 11369 11371 11218 11377 11565
* 11363 261
* 11367 238
= 11568 11555
= 238 1
+ 112 51
spec 10967 51 10968
= 1 10744
= 10744 1
+ 112 0
s 11575
= 10751 193
add0 112
law 11578
refl 11576
law 11580
subst 11577 11575 112 11579 11581
addS 112 0
law 11583
subst 11574 11576 261 11582 11584
refl 11571
law 11586
subst 11573 11571 261 11585 11587
subst 11570 11571 11364 11572 11588
refl 11567
law 11590
subst 11569 261 11364 11589 11591
* 1 238
= 11211 11593
= 11210 1
+ 64 11199
+ 11596 17
+ 5157 11223
+ 11598 1
+ 5157 11252
= 11599 11600
spec 11355 11199 11356
spec 11601 17 11602
= 11210 9084
= 11209 1
* 1 11262
* 5 25
+ 5157 59
= 11607 11608
spec 73 5 10618
spec 11609 5159 11610
= 11209 59
= 11193 1
= 11193 42
= 11070 11062
spec 66 112 2351
spec 11615 17 11616
refl 1334
law 11618
subst 11614 1244 5159 11617 11619
subst 11613 11271 11262 11280 11620
refl 1337
law 11622
subst 11612 1334 11262 11621 11623
subst 11605 11606 11596 11611 11624
refl 1338
law 11626
subst 11604 1337 11596 11625 11627
subst 11595 11597 11363 11603 11628
refl 1339
law 11630
subst 11594 1338 11363 11629 11631
subst 11361 11567 11365 11592 11632
subst 11361 11365 11218 11566 11633
refl 1340
law 11635
subst 11360 1339 11218 11634 11636
subst 11214 11219 11208 11359 11637
subst 11213 1340 11208 11638 11636
+ 11202 11262
+ 11199 11640
+ 11198 11641
+ 64 11642
+ 17 11643
+ 17 11222
+ 11226 11645
+ 11223 11646
+ 11221 11647
+ 5157 11648
+ 112 11649
= 11650 1
+ 17 11642
+ 64 11652
+ 112 11648
+ 5157 11654
= 11655 11238
= 11654 1
+ 17 11641
+ 11198 11658
+ 112 11647
+ 11221 11660
= 11661 11245
= 11660 1
+ 17 11640
+ 11199 11664
+ 112 11646
+ 11223 11666
= 11667 11252
= 11666 1
+ 11202 11263
+ 112 11645
+ 11226 11671
= 11672 11259
refl 11670
law 11674
subst 11673 11263 11204 11270 11675
+ 112 11259
+ 11226 113
= 11677 11678
spec 11267 11202 11268
spec 11679 11262 11680
subst 11669 11670 11205 11676 11681
refl 11665
law 11683
subst 11668 11664 11205 11682 11684
+ 112 11252
+ 11223 113
= 11686 11687
spec 11267 11199 11268
spec 11688 11640 11689
subst 11663 11665 11206 11685 11690
refl 11659
law 11692
subst 11662 11658 11206 11691 11693
+ 112 11245
+ 11221 113
= 11695 11696
spec 11267 11198 11268
spec 11697 11641 11698
subst 11657 11659 11207 11694 11699
refl 11653
law 11701
subst 11656 11652 11207 11700 11702
+ 112 11238
+ 5157 113
= 11704 11705
spec 11267 64 11268
spec 11706 11642 11707
subst 11651 11653 11208 11703 11708
= 11195 113
= 11194 1
+ 1 4623
+ 51 11712
* 11713 11262
* 5 127
+ 5 11715
+ 51 11716
* 11717 11645
= 11718 1
+ 11198 11389
+ 64 11720
+ 11262 11721
+ 11221 11391
+ 5157 11723
+ 11645 11724
= 11725 1
+ 11202 5159
+ 11199 11727
+ 11198 11728
+ 64 11729
+ 5 11730
+ 11226 11222
+ 11223 11732
+ 11221 11733
+ 5157 11734
+ 17 11735
= 11736 1
+ 5 11729
+ 64 11738
+ 17 11734
+ 5157 11740
= 11741 11238
= 11740 1
+ 5 11728
+ 11198 11744
+ 17 11733
+ 11221 11746
= 11747 11245
= 11746 1
+ 5 11727
+ 11199 11750
+ 17 11732
+ 11223 11752
= 11753 11252
+ 17 11259
+ 11226 25
= 11755 11756
spec 10820 11202 10821
spec 11757 5159 11758
refl 11751
law 11760
subst 11754 11750 11640 11759 11761
+ 17 11252
+ 11223 25
= 11763 11764
spec 10820 11199 10821
spec 11765 11727 11766
subst 11749 11751 11641 11762 11767
refl 11745
law 11769
subst 11748 11744 11641 11768 11770
+ 17 11245
+ 11221 25
= 11772 11773
spec 10820 11198 10821
spec 11774 11728 11775
subst 11743 11745 11642 11771 11776
refl 11739
law 11778
subst 11742 11738 11642 11777 11779
+ 17 11238
+ 5157 25
= 11781 11782
spec 10820 64 10821
spec 11783 11729 11784
subst 11737 11739 11643 11780 11785
+ 5159 11721
+ 5 11787
+ 11222 11724
+ 17 11789
= 11790 25
= 11789 1
+ 5159 11720
+ 64 11793
+ 11222 11723
+ 5157 11795
= 11796 11238
= 11795 1
+ 5159 11389
+ 11198 11799
+ 11222 11391
+ 11221 11801
= 11802 11245
= 11801 1
+ 5159 11202
+ 11199 11805
+ 11222 11226
+ 11223 11807
= 11808 11252
spec 11278 11202 11279
refl 11806
law 11811
subst 11809 11805 11727 11810 11812
+ 11222 11252
+ 11223 11276
= 11814 11815
+ 10397 8
+ 10397 1
+ 5 11818
= 11817 11819
all 11820
spec 34 5159 2351
spec 11821 11199 11822
spec 11816 11202 11823
subst 11804 11806 11728 11813 11824
refl 11800
law 11826
subst 11803 11799 11728 11825 11827
+ 11222 11245
+ 11221 11276
= 11829 11830
spec 11821 11198 11822
spec 11831 11389 11832
subst 11798 11800 11729 11828 11833
refl 11794
law 11835
subst 11797 11793 11729 11834 11836
+ 11222 11238
+ 5157 11276
= 11838 11839
spec 11821 64 11822
spec 11840 11720 11841
subst 11792 11794 11730 11837 11842
refl 11788
law 11844
subst 11791 11787 11730 11843 11845
+ 11645 1
+ 17 11276
= 11847 11848
spec 10471 5159 10472
spec 11849 11721 11850
subst 11726 11788 11731 11846 11851
subst 11726 11731 11643 11786 11852
* 51 11262
* 11712 11262
+ 11854 11855
* 51 11645
* 11716 11645
+ 11857 11858
= 11859 1
+ 11262 11855
+ 11645 11858
= 11862 11847
= 11858 1
+ 11198 11202
+ 11596 11865
+ 11221 11226
+ 11598 11867
= 11868 1
+ 11199 11865
+ 64 11870
+ 11223 11867
+ 5157 11872
= 11873 11238
+ 11223 11245
+ 11221 11252
= 11875 11876
+ 11319 1
+ 5 11878
= 11322 11879
all 11880
spec 34 11199 2351
spec 11881 11198 11882
spec 11877 11202 11883
refl 11871
law 11885
subst 11874 11870 11720 11884 11886
spec 11601 11865 11602
subst 11869 11871 11721 11887 11888
* 4623 11262
+ 11606 11890
* 5 11645
* 11715 11645
+ 11892 11893
= 11894 1
+ 11596 11890
+ 11598 11893
= 11897 11599
= 11893 1
* 4623 5
* 4623 5159
+ 11900 11901
* 11715 17
* 11715 11222
+ 11903 11904
= 11905 1
+ 11198 11901
+ 11221 11904
= 11908 11245
= 11904 1
* 112 5159
* 1 11911
* 127 11222
* 5 11913
= 11914 59
= 11913 1
* 1244 112
* 4618 127
= 11918 11062
refl 11917
law 11920
subst 11919 1244 5159 11617 11921
= 1 11918
* 4618 1
* 127 1165
= 11924 11925
all 11083
spec 86 112 2351
spec 11927 17 11928
spec 11926 112 11929
subst 11923 11917 11911 11930 11921
subst 11916 11917 11445 11922 11931
subst 11916 11445 11201 11459 11932
refl 11912
law 11934
subst 11915 11911 11201 11933 11935
* 11715 1
* 5 11070
= 11937 11938
spec 85 112 11067
spec 11939 5159 11940
subst 11910 11912 11202 11936 11941
refl 11907
law 11943
subst 11909 11901 11202 11942 11944
+ 1 11904
= 11905 11946
= 11903 1
* 1 148
* 5 146
= 11950 59
spec 11615 5 11616
refl 11949
law 11953
subst 11951 148 11197 11952 11954
spec 11939 5 11940
subst 11948 11949 11198 11955 11956
refl 11902
law 11958
subst 11947 11900 11198 11957 11959
subst 11906 11907 11865 11945 11960
* 11715 25
+ 11903 11937
= 11962 11963
* 5152 8
* 5152 5
* 5152 1
+ 11966 11967
= 11965 11968
all 11969
spec 74 4623 2351
spec 11970 5 11971
spec 11964 5159 11972
subst 11899 11902 11865 11961 11973
refl 11896
law 11975
subst 11898 11890 11865 11974 11976
+ 1 11893
= 11894 11978
refl 11891
law 11980
subst 11979 11606 11596 11611 11981
subst 11895 11896 11866 11977 11982
* 11716 1
+ 59 11937
= 11984 11985
spec 79 4623 10644
spec 11986 11262 11987
subst 11864 11891 11866 11983 11988
subst 11864 11866 11721 11889 11989
refl 11861
law 11991
subst 11863 11855 11721 11990 11992
+ 1 11858
= 11859 11994
= 11857 1
* 51 5159
+ 357 11997
* 51 11222
+ 7103 11999
= 12000 1
+ 5 11997
+ 17 11999
= 12003 25
spec 56 5159 2351
refl 12002
law 12006
subst 12004 11997 5159 12005 12007
+ 1 11999
= 12000 12009
spec 56 5 2351
refl 11998
law 12012
subst 12010 357 5 12011 12013
subst 12001 12002 11262 12008 12014
* 51 25
+ 7103 55
= 12016 12017
* 51 8
+ 357 55
= 12019 12020
all 12021
spec 74 51 2351
spec 12022 5 12023
spec 12018 5159 12024
subst 11996 11998 11262 12015 12025
refl 11856
law 12027
subst 11995 11854 11262 12026 12028
subst 11860 11861 11722 11993 12029
* 11717 1
+ 55 11984
= 12031 12032
spec 10736 11712 10737
spec 12033 11262 12034
subst 11719 11856 11722 12030 12035
subst 11719 11722 11643 11853 12036
* 11713 1334
* 11717 11193
= 12039 12031
refl 12038
law 12041
subst 12040 1334 11262 11621 12042
* 1 11193
= 11194 12044
= 1465 1
+ 11712 51
+ 11716 51
= 12048 1
+ 51 4623
+ 1 12050
+ 5 356
+ 51 8
= 12052 12053
spec 34 1 2351
spec 33 51 12055
spec 12054 4623 12056
+ 4623 51
+ 1 12058
+ 11715 51
+ 5 12060
= 12061 8
+ 11715 1
+ 1 11715
= 12063 12064
spec 15 4623 2351
spec 12065 51 12066
refl 12059
law 12068
subst 12062 12058 12050 12067 12069
+ 11716 1
+ 5 12063
= 12071 12072
spec 22 4623 10513
spec 12073 51 12074
subst 12049 12059 12051 12070 12075
subst 12049 12051 11713 12057 12076
s 11712
= 1 12048
+ 11712 0
s 12080
+ 11716 0
s 12082
= 12083 193
add0 11712
law 12085
refl 12081
law 12087
subst 12084 12080 11712 12086 12088
addS 11712 0
law 12090
subst 12049 12081 12078 12089 12091
refl 12047
law 12093
subst 12079 12047 12078 12092 12094
= 1465 193
= 246 1
* 11364 1
* 10713 5
= 12099 1
+ 55 1165
+ 357 11420
= 12102 1
+ 1 1165
+ 5 11420
= 12105 8
spec 11615 1 11616
refl 12104
law 12108
subst 12106 1165 4623 12107 12109
+ 1 11420
= 12102 12111
refl 12101
law 12113
subst 12112 55 1 11128 12114
subst 12103 12104 11712 12110 12115
* 10713 1
+ 55 11070
= 12117 12118
spec 10736 112 10737
spec 12119 1 12120
subst 12100 12101 11712 12116 12121
= 246 64
refl 266
law 12124
subst 12123 261 11364 11589 12125
subst 12097 12098 11712 12122 12126
refl 1333
law 12128
subst 12096 266 11712 12127 12129
subst 12046 12078 12047 12095 12130
subst 12046 12047 11713 12077 12131
refl 1335
law 12133
subst 12045 1333 11713 12132 12134
subst 11711 12038 11714 12043 12135
subst 11711 11714 11643 12037 12136
refl 1336
law 12138
subst 11710 1335 11643 12137 12139
subst 11196 11644 11208 11709 12140
subst 11196 11208 1340 11639 12141
gen 12142
gen 12143
gen 12144
gen 12145
mp 1345 11192 12146
intro 12147
imp 1314 9936
all 12149
imp 12150 89
all 12151
imp 12152 89
imp 204 12153
all 12154
spec 12154 1 2351
spec 92 1 2351
mp 92 12156 12157
intro 12158
imp 278 9936
all 12160
imp 12161 89
all 12162
imp 12163 89
imp 234 12164
imp 12154 12165
all 12166
imp 388 1323
all 12168
imp 12169 89
all 12170
imp 12171 89
imp 97 12172
ind 12154
* 6 112
s 12175
* 12176 1
* 294 0
s 12178
= 12177 12179
imp 12180 89
all 12181
imp 12182 89
imp 388 12183
all 12184
spec 12170 0 2351
spec 181 1 2351
imp 97 186
imp 1128 12188
imp 108 7214
imp 1878 12190
all 12191
spec 125 193 2351
spec 12192 0 12193
spec 12189 1 12194
mp 388 12195 2351
spec 97 1 2351
mp 97 12196 12197
mp 180 12187 12198
intro 12199
dne 12200
intro 12201
gen 12202
mp 12185 12186 12203
intro 12204
intro 12205
mp 12173 12174 12206
spec 9871 5 9872
mp 102 12208 9874
mp 234 12209 2351
mp 204 2351 12210
= 7 238
imp 12212 89
all 12213
imp 12214 89
* 9418 17
s 12216
= 9946 12217
imp 12218 89
all 12219
imp 12220 89
imp 12215 12221
all 12222
imp 12223 89
all 12224
imp 12225 89
* 1275 5
= 12227 10141
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
all 12232
= 113 112
imp 12234 89
all 12235
imp 12236 89
* 1389 5
= 12238 10153
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
all 12243
imp 12244 89
imp 9927 12245
imp 10088 12246
imp 9416 12247
imp 9409 12248
imp 8969 9466
imp 1156 12250
all 12251
* 1484 5
s 10179
= 12253 12254
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 234 12261
imp 9539 12262
imp 12252 12263
imp 9462 12264
all 12265
= 356 686
imp 12267 89
all 12268
imp 12269 89
= 59 421
imp 12271 89
all 12272
imp 12273 89
imp 1259 12274
imp 1156 12275
all 12276
* 1516 5
* 8676 1
s 12279
= 12278 12280
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 234 12287
imp 1270 12288
imp 12277 12289
imp 12270 12290
all 12291
all 12292
spec 1291 112 2351
spec 12293 17 12294
spec 12266 17 12295
spec 12249 5 12296
mp 1255 12297 2351
mp 1266 12298 2351
spec 92 17 2351
mp 12237 12299 12300
mp 1537 12301 2351
* 10284 17
s 12303
= 10316 12304
imp 12305 89
all 12306
imp 12307 89
imp 685 12308
all 12309
imp 12310 89
all 12311
imp 12312 89
* 9679 1
* 9707 17
s 12315
= 12314 12316
imp 12317 89
all 12318
imp 12319 89
imp 2787 12320
all 12321
imp 12322 89
all 12323
imp 12324 89
* 127 12304
+ 12326 17
* 10284 12327
s 12328
= 10316 12329
imp 12330 89
all 12331
imp 12332 89
imp 685 12333
all 12334
* 17 10141
+ 12336 1
spec 12323 12337 2351
* 1516 1
= 12339 5
imp 12340 89
all 12341
imp 12342 89
s 10389
* 10000 12344
* 112 12344
+ 12346 5
* 9418 12347
s 12348
= 1 12329
* 10284 1
s 12351
* 127 12352
+ 12353 1
* 10284 12354
s 12355
* 10286 12352
= 12356 12357
* 9707 1
s 12359
* 5 12360
+ 12361 1
* 9707 12362
s 12363
* 9707 5
s 12365
* 12366 12360
= 12364 12367
all 12368
spec 1302 9418 2351
spec 12369 112 12370
spec 12358 5 12371
refl 12349
law 12373
subst 12350 12349 12345 12372 12374
imp 3905 89
* 10286 12304
= 10316 12377
imp 12378 89
all 12379
imp 12380 89
* 9707 240
s 12382
= 12339 12383
imp 12384 89
all 12385
imp 12386 89
* 12383 5
= 12339 12388
imp 12389 89
all 12390
imp 12391 89
imp 12387 12392
= 10236 17
imp 12394 89
all 12395
imp 12396 89
= 10236 69
imp 12398 89
all 12399
imp 12400 89
imp 12397 12401
all 12402
* 193 389
s 12404
spec 1176 12405 2351
spec 12403 10000 12406
spec 12393 12344 12407
= 12314 12383
imp 12409 89
all 12410
imp 12411 89
imp 10313 12412
spec 12413 1 2351
spec 210 1 2351
spec 209 127 12415
spec 1179 1 2351
spec 1178 127 12417
mp 685 12418 2351
mp 5010 12416 12419
mp 12376 12420 2351
mp 2146 12414 12421
mp 10320 12408 12422
mp 12381 2351 12423
intro 12424
* 9707 112
s 12426
* 12383 12427
= 12314 12428
imp 12429 89
all 12430
imp 12431 89
* 539 421
s 12433
* 12434 1
= 12435 5
imp 12436 89
all 12437
imp 12438 89
* 12344 10000
= 1 12377
* 10286 1
* 1 10286
= 12442 12443
spec 66 10000 2351
spec 12444 12344 12445
refl 12345
law 12447
subst 12441 12345 12440 12446 12448
* 2041 1
= 12450 12304
imp 12451 89
all 12452
imp 12453 89
= 12435 12427
imp 12455 89
all 12456
imp 12457 89
* 12427 5
= 12435 12459
imp 12460 89
all 12461
imp 12462 89
imp 12458 12463
* 4559 1
= 12465 17
imp 12466 89
all 12467
imp 12468 89
= 12465 69
imp 12470 89
all 12471
imp 12472 89
imp 12469 12473
all 12474
spec 1176 8632 2351
spec 12475 12344 12476
spec 12464 10000 12477
* 8632 17
= 12479 12344
spec 12452 17 2351
mp 12480 12481 2351
intro 12482
mp 12454 12478 12483
subst 12439 12440 12345 12449 12484
subst 12432 127 1 3917 12485
mp 12381 2351 12486
intro 12487
mp 12376 12425 12488
intro 12489
dne 12490
subst 12343 12345 12349 12375 12491
intro 12492
gen 12493
mp 12335 12338 12494
intro 12495
mp 12325 2351 12496
intro 12497
gen 12498
mp 12230 2351 12499
intro 12500
dne 12501
mp 12313 2351 12502
intro 12503
gen 12504
mp 12233 12302 12505
intro 12506
dne 12507
mp 12226 2351 12508
intro 12509
gen 12510
mp 12152 12211 12511
intro 12512
dne 12513
intro 12514
intro 12515
gen 12516
mp 12167 12207 12517
mp 12155 12159 12518
intro 12519
intro 12520
gen 12521
gen 12522
mp 1332 12148 12523
intro 12524
s 148
* 17 12526
+ 12527 5
* 112 12528
s 12529
= 12530 1
* 17 17
* 5 12532
* 1 12533
* 1 17
+ 12535 5157
+ 12534 12536
+ 51 12537
s 1244
* 12539 12526
= 1 12540
= 12540 1
+ 51 5157
+ 51 12535
* 12543 12544
+ 51 5159
+ 51 11197
* 12546 12547
= 12548 1
+ 12534 5157
+ 12544 12550
* 5 11201
+ 12552 5159
+ 12547 12553
= 12554 1
+ 12535 12550
+ 51 12556
+ 11197 12553
+ 51 12558
= 12559 356
+ 12552 1
+ 11197 12561
+ 11197 1
+ 12552 12563
= 12562 12564
+ 11220 8
+ 11220 1
+ 5 12567
= 12566 12568
all 12569
spec 34 12535 2351
spec 12570 12534 12571
spec 12565 5157 12572
refl 12557
law 12574
subst 12560 12556 12537 12573 12575
+ 12547 1
+ 51 12563
= 12577 12578
+ 10732 1
= 12580 12053
all 12581
spec 23 51 2351
spec 12582 12535 12583
spec 12579 12550 12584
subst 12555 12557 12538 12576 12585
* 51 12544
* 5157 12544
+ 12587 12588
* 51 12547
* 5159 12547
+ 12590 12591
= 12592 1
+ 12544 12588
+ 12547 12591
= 12595 12577
= 12591 1
+ 5157 12534
+ 5159 1
+ 1 5159
= 12599 12600
spec 15 5157 2351
spec 12601 12534 12602
* 5157 12535
+ 11517 12604
* 5159 51
* 5159 11197
+ 12606 12607
= 12608 1
+ 5157 12604
+ 5159 12607
= 12611 12599
= 12607 1
* 1 12532
* 5 12614
* 5 11200
* 17 12616
= 12617 1
* 64 12532
spec 11526 12532 11527
* 59 12532
* 69 11200
* 1 11200
= 12622 12623
= 70 12535
spec 66 5 2351
spec 12625 1 12626
refl 12621
law 12628
subst 12624 59 64 12627 12629
= 1 12622
spec 5183 1 5184
spec 84 12532 12632
subst 12631 12621 12615 12633 12629
subst 12618 12621 12619 12630 12634
subst 12618 12619 12534 12620 12635
* 17 12535
* 5 12637
* 112 11197
* 17 12639
= 12640 70
= 12639 1
* 12535 17
* 11197 1
* 5 1165
= 12644 12645
spec 85 17 11067
spec 12646 17 12647
* 70 17
* 148 112
= 12650 4623
spec 5213 1 5214
refl 12649
law 12653
subst 12651 70 12535 12652 12654
= 1 12650
spec 11456 1 11457
spec 5182 17 12657
subst 12656 12649 12637 12658 12654
subst 12642 12649 12643 12655 12659
subst 12642 12643 12614 12648 12660
refl 12638
law 12662
subst 12641 12637 12614 12661 12663
spec 5224 12535 5225
subst 12613 12638 12615 12664 12665
subst 12613 12615 12534 12636 12666
refl 12610
law 12668
subst 12612 12604 12534 12667 12669
+ 1 12607
= 12608 12671
spec 53 5157 2351
refl 12605
law 12674
subst 12672 11517 5157 12673 12675
subst 12609 12610 12598 12670 12676
* 5159 356
+ 12606 5222
= 12678 12679
* 11222 8
* 11222 5
+ 12682 11450
= 12681 12683
all 12684
spec 74 5157 2351
spec 12685 51 12686
spec 12680 12535 12687
subst 12597 12605 12598 12677 12688
subst 12597 12598 12550 12603 12689
refl 12594
law 12691
subst 12596 12588 12550 12690 12692
+ 1 12591
= 12592 12694
= 12590 1
* 51 51
* 51 12535
+ 12697 12698
* 51 11197
+ 12697 12700
= 12701 1
+ 51 12698
+ 51 12700
= 12704 356
spec 56 12535 2351
refl 12703
law 12707
subst 12705 12698 12535 12706 12708
+ 1 12700
= 12701 12710
spec 56 51 2351
refl 12699
law 12713
subst 12711 12697 51 12712 12714
subst 12702 12703 12544 12709 12715
* 51 356
+ 12697 55
= 12717 12718
spec 12022 51 12023
spec 12719 12535 12720
subst 12696 12699 12544 12716 12721
refl 12589
law 12723
subst 12695 12587 12544 12722 12724
subst 12593 12594 12551 12693 12725
* 12546 1
+ 55 5222
= 12727 12728
spec 10736 5157 10737
spec 12729 12544 12730
subst 12549 12589 12551 12726 12731
subst 12549 12551 12538 12586 12732
* 12543 1293
* 12546 12526
= 12735 12727
= 12526 1
+ 12535 51
+ 1 11197
= 12563 12739
spec 15 12535 2351
spec 12740 51 12741
s 12535
+ 11197 51
= 1 12744
= 12744 1
+ 12535 0
s 12747
+ 11197 0
s 12749
= 12750 193
add0 12535
law 12752
refl 12748
law 12754
subst 12751 12747 12535 12753 12755
addS 12535 0
law 12757
subst 12746 12748 12743 12756 12758
refl 12738
law 12760
subst 12745 12738 12743 12759 12761
= 12526 193
refl 1293
law 12764
subst 12763 70 12535 12652 12765
subst 12737 12743 12738 12762 12766
subst 12737 12738 12544 12742 12767
refl 12734
law 12769
subst 12736 1293 12544 12768 12770
* 1 12526
= 12540 12772
= 12539 1
+ 5157 51
spec 12601 51 12602
s 5157
+ 5159 51
= 1 12778
= 12778 1
+ 5157 0
s 12781
+ 5159 0
s 12783
= 12784 193
add0 5157
law 12786
refl 12782
law 12788
subst 12785 12781 5157 12787 12789
addS 5157 0
law 12791
subst 12780 12782 12777 12790 12792
refl 12775
law 12794
subst 12779 12775 12777 12793 12795
= 12539 193
refl 1298
law 12798
subst 12797 69 5157 5215 12799
subst 12774 12777 12775 12796 12800
subst 12774 12775 12543 12776 12801
refl 1299
law 12803
subst 12773 1298 12543 12802 12804
subst 12542 12734 12545 12771 12805
subst 12542 12545 12538 12733 12806
subst 12541 1299 12538 12807 12804
+ 12537 51
+ 11197 5159
+ 12552 12810
+ 12811 51
= 12812 1
+ 51 12536
+ 12534 12814
+ 12552 356
+ 51 12561
= 12816 12817
* 17 11225
+ 12819 8
+ 12819 1
+ 5 12821
= 12820 12822
all 12823
spec 34 12534 2351
spec 12824 51 12825
spec 12818 12536 12826
+ 12536 51
+ 12534 12828
+ 12810 51
+ 12552 12830
= 12831 12561
= 12830 1
+ 12535 12543
+ 11197 356
= 12835 12578
spec 12570 51 12571
spec 12836 5157 12837
+ 12535 12775
+ 11197 12778
= 12840 12563
refl 12839
law 12842
subst 12841 12775 12543 12776 12843
+ 12810 1
+ 11197 12599
= 12845 12846
+ 11220 5
+ 12848 1
= 12849 12566
all 12850
spec 23 12535 2351
spec 12851 5157 12852
spec 12847 51 12853
subst 12833 12839 12834 12844 12854
subst 12833 12834 12814 12838 12855
refl 12829
law 12857
subst 12832 12828 12814 12856 12858
+ 12811 1
+ 12552 12845
= 12860 12861
+ 12819 5
+ 12863 1
= 12864 12820
all 12865
spec 23 12534 2351
spec 12866 12536 12867
spec 12862 51 12868
subst 12813 12829 12815 12859 12869
subst 12813 12815 12538 12827 12870
s 12537
= 1 12812
+ 12537 0
s 12874
+ 12811 0
s 12876
= 12877 193
add0 12537
law 12879
refl 12875
law 12881
subst 12878 12874 12537 12880 12882
addS 12537 0
law 12884
subst 12813 12875 12872 12883 12885
refl 12809
law 12887
subst 12873 12809 12872 12886 12888
= 12530 193
= 12529 1
* 1 5157
+ 12892 5
+ 1 12893
* 17 12894
* 5 5159
+ 12896 17
+ 5 12897
* 112 12898
= 12899 1
* 17 12893
+ 70 12901
* 112 12897
+ 148 12903
= 12904 1
+ 12535 12901
+ 11197 12903
= 12907 12563
= 12903 1
* 17 12892
+ 12910 69
* 112 12896
+ 12912 1244
= 12913 1
+ 12534 69
+ 12552 1244
= 12916 12561
refl 12915
law 12918
subst 12917 69 5157 5215 12919
+ 1 1244
= 12913 12921
= 12912 1
* 17 5157
* 1 12924
* 5 11911
= 12926 59
= 11911 1
* 5157 17
spec 5224 17 5225
* 69 17
= 11917 4623
refl 12931
law 12933
subst 12932 69 5157 5215 12934
= 1 11917
* 1244 1
* 112 70
= 12937 12938
spec 11456 5 11457
spec 12939 17 12940
subst 12936 12931 12924 12941 12934
subst 12928 12931 12929 12935 12942
subst 12928 12929 12533 12930 12943
refl 12925
law 12945
subst 12927 12924 12533 12944 12946
* 12535 5157
spec 12646 5157 12647
* 70 5157
* 148 5159
= 12951 11199
refl 12950
law 12953
subst 12952 70 12535 12652 12954
= 1 12951
spec 5182 5157 12657
subst 12956 12950 12910 12957 12954
subst 12923 12950 12948 12955 12958
subst 12923 12948 12925 12949 12959
subst 12923 12925 12534 12947 12960
refl 12911
law 12962
subst 12922 12910 12534 12961 12963
subst 12914 12915 12550 12920 12964
+ 12896 1
* 112 12966
+ 12912 1165
= 12967 12968
spec 11423 12892 11424
spec 12969 5 12970
subst 12909 12911 12550 12965 12971
refl 12906
law 12973
subst 12908 12901 12550 12972 12974
+ 1 12903
= 12904 12976
refl 12902
law 12978
subst 12977 70 12535 12652 12979
subst 12905 12906 12556 12975 12980
spec 11423 1 11424
spec 10580 12893 12982
subst 12900 12902 12556 12981 12983
subst 12900 12556 12537 12573 12984
= 12529 1165
= 12528 1
+ 12893 1
+ 12897 5
= 12989 1
+ 12892 13
+ 12896 8
+ 5 12966
= 12992 12993
* 17 11222
+ 12995 8
+ 12995 1
+ 5 12997
= 12996 12998
all 12999
spec 34 12892 2351
spec 13000 1 13001
spec 12994 5 13002
+ 12892 8
+ 12896 18
= 13005 12966
refl 13004
law 13007
subst 13006 8 13 10778 13008
+ 12897 1
+ 12896 25
= 13010 13011
+ 12995 5
+ 13013 1
= 13014 12996
all 13015
spec 23 12892 2351
spec 13016 5 13017
spec 13012 1 13018
subst 12990 13004 12991 13009 13019
subst 12990 12991 12894 13003 13020
= 12528 13
= 12527 1
* 5 12544
* 17 12547
= 13025 1
+ 5 12892
spec 9905 12892 9906
* 5 12535
+ 10564 13029
* 17 11197
+ 10567 13031
= 13032 1
+ 5 13029
+ 17 13031
= 13035 25
= 13031 1
* 64 17
spec 11526 17 11527
* 59 17
* 69 112
= 13041 4623
refl 13040
law 13043
subst 13042 59 64 12627 13044
= 1 13041
spec 84 17 12632
subst 13046 13040 13029 13047 13044
subst 13037 13040 13038 13045 13048
subst 13037 13038 12892 13039 13049
refl 13034
law 13051
subst 13036 13029 12892 13050 13052
+ 1 13031
= 13032 13054
refl 13030
law 13056
subst 13055 10564 5 10590 13057
subst 13033 13034 13027 13053 13058
spec 10597 12535 10598
subst 13026 13030 13027 13059 13060
subst 13026 13027 12893 13028 13061
= 12527 70
refl 1294
law 13064
subst 13063 1293 12544 12768 13065
subst 13023 13024 12893 13062 13066
refl 1295
law 13068
subst 13022 1294 12893 13067 13069
subst 12987 12988 12894 13021 13070
refl 1296
law 13072
subst 12986 1295 12894 13071 13073
subst 12891 12895 12537 12985 13074
refl 1297
law 13076
subst 12890 1296 12537 13075 13077
subst 12531 12872 12809 12889 13078
subst 12531 12809 12538 12871 13079
subst 12531 12538 1299 12808 13080
gen 13081
gen 13082
gen 13083
mp 1303 12525 13084
intro 13085
* 8007 5
* 8632 1
s 13088
= 13087 13089
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
= 58 240
imp 13097 89
all 13098
spec 9415 193 2351
spec 1147 1 2351
mp 1147 13100 13101
imp 1435 186
imp 2311 13103
spec 12192 17 12193
spec 13104 112 13105
+ 193 5
= 13107 17
spec 1312 5 2351
+ 6 17
= 13110 1
+ 51 13
+ 168 5
= 1 13113
= 13113 1
+ 51 17
+ 13116 5
= 13117 1
+ 51 18
= 13119 356
refl 12053
law 13121
subst 13120 8 13 10778 13122
+ 13116 1
+ 51 25
= 13124 13125
spec 12582 5 12583
spec 13126 1 13127
subst 13118 12053 13112 13123 13128
= 13113 13
= 168 1
+ 5 51
spec 9905 51 9906
+ 17 51
= 1 13134
= 13134 1
+ 5 0
s 13137
+ 17 0
s 13139
= 13140 193
add0 5
law 13142
refl 13138
law 13144
subst 13141 13137 5 13143 13145
addS 5 0
law 13147
subst 13136 13138 6 13146 13148
refl 13132
law 13150
subst 13135 13132 6 13149 13151
subst 13131 13132 10732 13133 13152
refl 7
law 13154
subst 13130 6 10732 13153 13155
subst 13115 12580 13112 13129 13156
subst 13114 7 13112 13157 13155
+ 356 5
spec 12582 1 12583
spec 12581 5 13160
= 13110 42
= 6 1
+ 1 51
spec 15 1 2351
spec 14 51 13165
= 1 13132
= 13132 1
+ 1 0
s 13169
= 13138 193
add0 1
law 13172
refl 13170
law 13174
subst 13171 13169 1 13173 13175
addS 1 0
law 13177
subst 13168 13170 193 13176 13178
refl 13164
law 13180
subst 13167 13164 193 13179 13181
subst 13163 13164 356 13166 13182
refl 13107
law 13184
subst 13162 193 356 13183 13185
subst 13111 13159 13112 13161 13186
subst 13111 13112 7 13158 13187
subst 13111 7 17 2351 13188
mp 13108 13109 13189
intro 13190
mp 1314 13106 13191
mp 1918 13192 2351
mp 9927 13102 13193
* 9561 5
s 12450
= 13195 13196
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
all 13201
imp 13202 89
* 8007 1
* 8006 8006
* 8006 13205
s 13206
= 13204 13207
imp 13208 89
all 13209
= 356 8006
imp 13211 89
all 13212
imp 13213 89
spec 1242 1271 2351
spec 6969 240 6970
mp 6959 13216 6972
mp 9462 13217 2351
mp 13214 13215 13218
* 241 421
s 13220
* 13221 5
s 12435
= 13222 13223
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
* 238 17
* 238 9560
* 13231 13232
+ 13233 5
* 9561 13234
= 13235 13196
imp 13236 89
all 13237
imp 13238 89
* 261 8006
* 6463 13240
+ 13241 1
spec 13228 13242 2351
* 8007 13242
* 8632 13241
s 13245
= 13244 13246
spec 13237 13241 2351
= 13235 1
* 8007 13241
+ 13250 13204
* 9561 13233
+ 13252 13195
= 13253 1
+ 13250 13207
* 9560 9560
* 9560 13256
s 13257
+ 13252 13258
= 13259 1
* 1388 13241
s 13261
+ 13250 13262
* 8570 13233
s 13264
+ 13252 13265
= 13266 1
+ 8007 1388
* 13268 13241
s 13269
+ 9561 8570
* 13271 13233
s 13272
* 1 13233
s 13274
= 13273 13275
= 1 2041
= 2041 1
+ 261 168
* 13279 389
s 13280
+ 238 261
* 13282 686
s 13283
= 13284 1
+ 8006 1388
s 13286
= 1 13271
+ 9561 1
+ 9560 1
s 13290
= 13289 13291
spec 11 8006 2351
spec 13292 1388 13293
refl 13268
law 13295
subst 13288 13268 13287 13294 13296
= 13284 193
* 13282 1
+ 249 266
= 13299 13300
+ 241 5
* 13302 1
+ 6830 59
= 13303 13304
all 13305
spec 80 261 2351
spec 13306 168 13307
spec 13301 389 13308
refl 13281
law 13310
subst 13298 13280 13286 13309 13311
subst 13285 13287 13268 13297 13312
s 5907
= 2041 13314
+ 261 17
s 13316
= 1 13282
addS 261 17
law 13319
refl 13279
law 13321
subst 13318 13279 13317 13320 13322
= 241 193
+ 238 112
= 1 13325
refl 13316
law 13327
subst 13326 13316 127 2351 13328
refl 238
law 13330
subst 13324 127 13316 13329 13331
subst 10743 13317 13279 13323 13332
refl 8632
law 13334
subst 13315 238 13279 13333 13335
subst 13278 13281 13268 13313 13336
subst 13277 8632 13268 13337 13335
refl 13270
law 13339
subst 13276 13268 8632 13338 13340
+ 13250 13261
s 13342
+ 13252 13264
s 13344
= 13345 193
= 1 13272
* 13271 1
* 9561 1
* 8570 1
+ 13349 13350
= 13348 13351
+ 13221 5
* 13353 1
* 13221 1
+ 13355 59
= 13354 13356
all 13357
spec 80 8007 2351
spec 13358 1388 13359
spec 13352 13241 13360
refl 13269
law 13362
subst 13347 13269 13342 13361 13363
refl 13343
law 13365
subst 13346 13342 13269 13364 13366
addS 13250 13261
law 13368
subst 13267 13343 13270 13367 13369
subst 13267 13270 13246 13341 13370
+ 13252 193
= 13259 13372
= 1 13264
= 13264 1
* 168 6463
* 389 13240
* 13376 13377
* 686 13232
* 1 13379
= 13380 13257
* 261 13231
= 1 13382
= 13382 1
* 261 444
* 238 7761
= 13386 249
refl 13385
law 13388
subst 13387 444 389 2351 13389
+ 12896 11197
+ 5157 13391
+ 5 13392
= 1 13386
= 13386 1
+ 5 5157
* 11364 13396
* 10713 11203
= 13398 1
+ 13396 13391
+ 11203 1
+ 17 12599
= 13401 13402
spec 10471 5157 10472
spec 13403 13391 13404
* 51 13396
* 112 13396
+ 13406 13407
* 51 11203
* 127 11203
+ 13409 13410
= 13411 1
+ 13396 13407
+ 11203 13410
= 13414 13401
= 13410 1
+ 11197 12896
+ 1 11220
= 12567 13418
spec 15 11197 2351
spec 13419 12896 13420
* 112 5157
+ 148 13422
* 127 5159
+ 146 13424
= 13425 1
+ 11197 13422
+ 11220 13424
= 13428 12567
= 13424 1
* 5 1244
* 17 4618
= 13432 70
refl 13431
law 13434
subst 13433 1244 5159 11617 13435
* 11197 17
* 11220 1
* 17 11070
= 13438 13439
spec 5183 112 5184
spec 13440 17 13441
* 148 17
* 146 112
= 13444 4623
refl 13443
law 13446
subst 13445 148 11197 11952 13447
= 1 13444
* 146 1
* 127 70
= 13450 13451
spec 11927 5 11928
spec 13452 17 13453
subst 13449 13443 13422 13454 13447
subst 13430 13443 13437 13448 13455
subst 13430 13437 13431 13442 13456
subst 13430 13431 12896 13436 13457
refl 13427
law 13459
subst 13429 13422 12896 13458 13460
+ 1 13424
= 13425 13462
refl 13423
law 13464
subst 13463 148 11197 11952 13465
subst 13426 13427 13417 13461 13466
* 127 25
+ 146 11070
= 13468 13469
* 240 8
+ 5187 10729
= 13471 13472
all 13473
spec 74 112 2351
spec 13474 5 13475
spec 13470 5157 13476
subst 13416 13423 13417 13467 13477
subst 13416 13417 13391 13421 13478
refl 13413
law 13480
subst 13415 13407 13391 13479 13481
+ 1 13410
= 13411 13483
= 13409 1
* 51 5157
+ 357 13486
+ 7103 11997
= 13488 1
+ 5 13486
+ 17 11997
= 13491 25
spec 56 5157 2351
refl 13490
law 13494
subst 13492 13486 5157 13493 13495
+ 1 11997
= 13488 13497
refl 13487
law 13499
subst 13498 357 5 12011 13500
subst 13489 13490 13396 13496 13501
spec 12018 5157 12024
subst 13485 13487 13396 13502 13503
refl 13408
law 13505
subst 13484 13406 13396 13504 13506
subst 13412 13413 13400 13482 13507
spec 12119 13396 12120
subst 13399 13408 13400 13508 13509
subst 13399 13400 13393 13405 13510
* 11364 444
* 10713 7761
= 13513 12117
= 7761 1
* 13116 5
* 11364 17
= 13517 1
+ 357 69
+ 7103 1244
= 13520 1
+ 5 69
+ 17 1244
= 13523 25
refl 13522
law 13525
subst 13524 69 5157 5215 13526
= 13520 12921
refl 13519
law 13529
subst 13528 357 5 12011 13530
subst 13521 13522 13396 13527 13531
= 12098 12101
spec 10736 17 10737
spec 13533 5 13534
subst 13518 13519 13396 13532 13535
= 7761 12535
= 261 1
spec 9085 51 9086
= 1 11571
= 11571 1
= 11576 193
add0 17
law 13543
refl 13140
law 13545
subst 13542 13139 17 13544 13546
addS 17 0
law 13548
subst 13541 13140 168 13547 13549
refl 13134
law 13551
subst 13540 13134 168 13550 13552
subst 13538 13134 13116 13539 13553
refl 444
law 13555
subst 13537 168 13116 13554 13556
subst 13515 13516 13396 13536 13557
refl 13512
law 13559
subst 13514 444 13396 13558 13560
* 1 7761
= 13386 13562
subst 13563 261 11364 11589 13389
subst 13395 13512 13397 13561 13564
subst 13395 13397 13393 13511 13565
subst 13394 13385 13393 13566 13389
+ 5 11197
* 13116 13568
+ 17 11220
* 11364 13570
= 13571 1
+ 5157 12896
+ 13568 13573
+ 5159 12995
+ 13570 13575
= 13576 1
+ 11197 13573
+ 5 13578
+ 11220 13575
+ 17 13580
= 13581 25
= 13580 1
+ 5157 13417
+ 11220 12995
+ 5159 13585
= 13586 12599
refl 13584
law 13588
subst 13587 13417 13391 13421 13589
+ 11220 12599
+ 5159 12567
= 13591 13592
+ 11335 8
+ 11335 1
+ 5 13595
= 13594 13596
all 13597
spec 34 11197 2351
spec 13598 5157 13599
spec 13593 12896 13600
subst 13583 13584 13392 13590 13601
refl 13579
law 13603
subst 13582 13578 13392 13602 13604
+ 13570 1
+ 17 12567
= 13606 13607
spec 10471 11197 10472
spec 13608 13573 13609
subst 13577 13579 13393 13605 13610
* 51 13568
* 17 13568
+ 13612 13613
* 51 13570
* 112 13570
+ 13615 13616
= 13617 1
+ 13568 13613
+ 13570 13616
= 13620 13606
= 13616 1
+ 69 13031
* 112 11220
+ 1244 13624
= 13625 1
+ 5157 13031
+ 5159 13624
= 13628 12599
= 13624 1
* 5157 112
spec 5224 112 5225
* 1244 127
= 13633 11062
refl 13041
law 13635
subst 13634 69 5157 5215 13636
= 1 13633
spec 12939 112 12940
subst 13638 13041 13031 13639 13636
subst 13630 13041 13631 13637 13640
subst 13630 13631 12896 13632 13641
refl 13627
law 13643
subst 13629 13031 12896 13642 13644
+ 1 13624
= 13625 13646
refl 13623
law 13648
subst 13647 69 5157 5215 13649
subst 13626 13627 13573 13645 13650
* 112 25
+ 1244 1165
= 13652 13653
spec 11423 5 11424
spec 13654 11197 13655
subst 13622 13623 13573 13651 13656
refl 13619
law 13658
subst 13621 13613 13573 13657 13659
+ 1 13616
= 13617 13661
= 13615 1
+ 357 12700
* 51 11220
+ 7103 13665
= 13666 1
+ 5 12700
+ 17 13665
= 13669 25
spec 56 11197 2351
refl 13668
law 13672
subst 13670 12700 11197 13671 13673
+ 1 13665
= 13666 13675
refl 13664
law 13677
subst 13676 357 5 12011 13678
subst 13667 13668 13568 13674 13679
spec 12018 11197 12024
subst 13663 13664 13568 13680 13681
refl 13614
law 13683
subst 13662 13612 13568 13682 13684
subst 13618 13619 13574 13660 13685
spec 13533 13568 13534
subst 13572 13614 13574 13686 13687
subst 13572 13574 13393 13611 13688
* 13116 6463
* 11364 13231
= 13691 12098
= 13231 1
* 11364 5
* 10713 17
= 13695 1
+ 357 148
+ 7103 146
= 13698 1
+ 5 148
+ 17 146
= 13701 25
refl 13700
law 13703
subst 13702 148 11197 11952 13704
+ 1 146
= 13698 13706
refl 13697
law 13708
subst 13707 357 5 12011 13709
subst 13699 13700 13568 13705 13710
spec 12119 5 12120
subst 13696 13697 13568 13711 13712
= 13231 12535
refl 6463
law 13715
subst 13714 261 11364 11589 13716
subst 13693 13694 13568 13713 13717
refl 13690
law 13719
subst 13692 6463 13568 13718 13720
* 1 13231
= 13382 13722
refl 13376
law 13724
subst 13723 168 13116 13554 13725
subst 13384 13690 13569 13721 13726
subst 13384 13569 13393 13689 13727
subst 13384 13393 13385 13567 13728
subst 13384 13385 8006 13390 13729
subst 13383 13376 8006 13730 13725
* 9560 1
= 13732 13257
= 1 13379
= 13379 1
* 389 261
* 13736 8006
* 686 238
* 13738 9560
* 1 9560
= 13739 13740
spec 5921 261 5922
refl 13737
law 13743
subst 13741 13736 8006 13742 13744
= 1 13739
* 13738 1
* 686 249
= 13747 13748
spec 5952 261 5953
spec 13749 8006 13750
subst 13746 13737 13377 13751 13744
subst 13735 13737 13205 13745 13752
refl 13377
law 13754
subst 13734 13377 13205 13753 13755
refl 13206
law 13757
subst 13733 13205 13377 13756 13758
subst 13381 8006 13376 13731 13759
* 13231 1
* 8570 13761
* 13382 5140
= 13762 13763
* 8616 59
* 421 1
* 246 13766
= 13765 13767
all 13768
* 6842 59
* 1645 70
= 13770 13771
all 13772
all 13773
spec 1250 168 2351
spec 13774 389 13775
spec 13769 6463 13776
spec 13764 13240 13777
subst 13375 13378 13206 13760 13778
refl 13261
law 13780
subst 13374 13261 13206 13779 13781
refl 13255
law 13783
subst 13373 13206 13261 13782 13784
subst 13260 13263 13246 13371 13785
+ 13252 1
= 13253 13787
refl 13251
law 13789
subst 13788 13204 13207 2351 13790
subst 13254 13255 13246 13786 13791
+ 13233 1
* 9561 13793
+ 13252 13349
= 13794 13795
* 13221 8
+ 13222 13355
= 13797 13798
all 13799
spec 74 8007 2351
spec 13800 13241 13801
spec 13796 1 13802
subst 13249 13251 13246 13792 13803
mp 13247 13248 13804
intro 13805
mp 13239 13243 13806
intro 13807
mp 13230 2351 13808
intro 13809
gen 13810
mp 13210 13219 13811
intro 13812
dne 13813
mp 13203 2351 13814
intro 13815
gen 13816
mp 13099 13194 13817
intro 13818
dne 13819
mp 13096 2351 13820
intro 13821
gen 13822
mp 233 2351 13823
intro 13824
dne 13825
intro 13826
intro 13827
intro 13828
intro 13829
gen 13830
gen 13831
gen 13832
gen 13833
mp 1292 13086 13834
intro 13835
* 4618 69
= 13837 1
* 112 83
* 112 69
* 127 13840
= 13841 1
* 112 11525
* 146 148
= 1 13844
spec 13452 70 13453
refl 1246
law 13847
subst 13845 1246 13843 13846 13848
= 13841 11070
= 13840 1
* 17 148
= 1 13852
= 13852 1
= 13852 70
refl 11525
law 13856
subst 13855 70 12535 12652 13857
subst 13854 13029 12892 13050 13858
subst 13853 11525 12892 13859 13857
* 17 64
= 13422 1
* 1 69
= 13431 59
refl 13863
law 13865
subst 13864 69 5157 5215 13866
* 12535 5
spec 12646 5 12647
* 70 5
= 13443 12535
refl 13870
law 13872
subst 13871 70 12535 12652 13873
= 1 13443
spec 5182 5 12657
subst 13875 13870 13861 13876 13873
subst 13862 13870 13868 13874 13877
subst 13862 13868 13863 13869 13878
subst 13862 13863 12892 13867 13879
= 13840 1165
refl 83
law 13882
subst 13881 59 64 12627 13883
subst 13851 13861 12892 13880 13884
subst 13851 12892 11525 13860 13885
refl 13839
law 13887
subst 13850 83 11525 13886 13888
subst 13842 13843 1246 13849 13889
spec 11926 59 11929
subst 13838 13839 1246 13890 13891
gen 13892
gen 13893
gen 13894
gen 13895
mp 1251 13836 13896
intro 13897
spec 1233 1 2351
mp 1156 13899 2351
* 17 12532
s 13901
= 1672 13902
imp 13903 89
all 13904
imp 13905 89
s 59
* 6 13907
= 13908 1237
spec 13904 13907 2351
s 64
* 193 13911
* 1 1
* 1 13913
s 13914
= 13912 13915
subst 2277 5 193 2351 3833
* 6 5
s 13918
* 8251 13919
= 13920 1
+ 13913 13914
+ 13913 13922
+ 13913 13923
+ 1 13924
+ 1 13925
+ 1 13926
+ 51 13927
+ 51 13928
* 193 193
* 193 13930
s 13931
* 6 6
* 6 13933
s 13934
= 1 13935
= 13935 1
+ 13928 51
+ 1235 1236
+ 1235 13939
+ 1235 13940
+ 5 13941
+ 5 13942
+ 5 13943
+ 51 13944
+ 13945 51
= 13946 1
+ 13927 51
+ 51 13948
+ 13944 51
+ 51 13950
= 13951 356
= 13950 1
+ 51 13926
+ 1 13954
spec 12054 13926 12056
+ 13926 51
+ 1 13957
+ 13943 51
+ 5 13959
= 13960 8
= 13959 1
+ 51 13925
+ 1 13963
spec 12054 13925 12056
+ 13925 51
+ 1 13966
+ 13942 51
+ 5 13968
= 13969 8
= 13968 1
+ 51 13924
+ 1 13972
spec 12054 13924 12056
+ 13924 51
+ 1 13975
+ 13941 51
+ 5 13977
= 13978 8
= 13977 1
+ 51 13923
+ 13913 13981
+ 1235 356
+ 1235 1
+ 51 13984
= 13983 13985
+ 12532 8
+ 12532 1
+ 5 13988
= 13987 13989
all 13990
spec 34 13913 2351
spec 13991 51 13992
spec 13986 13923 13993
+ 13923 51
+ 13913 13995
+ 13940 51
+ 1235 13997
= 13998 13984
= 13997 1
+ 51 13922
+ 13913 14001
spec 13986 13922 13993
+ 13922 51
+ 13913 14004
+ 13939 51
+ 1235 14006
= 14007 13984
= 14006 1
+ 51 13914
+ 13913 14010
spec 13986 13914 13993
+ 13914 51
+ 13913 14013
+ 1236 51
+ 1235 14015
= 14016 13984
+ 1236 1
+ 1 1236
= 14018 14019
spec 15 13914 2351
spec 14020 51 14021
refl 14014
law 14023
subst 14017 14013 14010 14022 14024
+ 13939 1
+ 1235 14018
= 14026 14027
+ 12532 5
+ 14029 1
= 14030 13987
all 14031
spec 23 13913 2351
spec 14032 13914 14033
spec 14028 51 14034
subst 14009 14014 14011 14025 14035
subst 14009 14011 14001 14012 14036
refl 14005
law 14038
subst 14008 14004 14001 14037 14039
+ 13940 1
+ 1235 14026
= 14041 14042
spec 14032 13922 14033
spec 14043 51 14044
subst 14000 14005 14002 14040 14045
subst 14000 14002 13981 14003 14046
refl 13996
law 14048
subst 13999 13995 13981 14047 14049
+ 13941 1
+ 1235 14041
= 14051 14052
spec 14032 13923 14033
spec 14053 51 14054
subst 13980 13996 13982 14050 14055
subst 13980 13982 13972 13994 14056
refl 13976
law 14058
subst 13979 13975 13972 14057 14059
+ 13942 1
+ 5 14051
= 14061 14062
spec 22 13924 10513
spec 14063 51 14064
subst 13971 13976 13973 14060 14065
subst 13971 13973 13963 13974 14066
refl 13967
law 14068
subst 13970 13966 13963 14067 14069
+ 13943 1
+ 5 14061
= 14071 14072
spec 22 13925 10513
spec 14073 51 14074
subst 13962 13967 13964 14070 14075
subst 13962 13964 13954 13965 14076
refl 13958
law 14078
subst 13961 13957 13954 14077 14079
+ 13944 1
+ 5 14071
= 14081 14082
spec 22 13926 10513
spec 14083 51 14084
subst 13953 13958 13955 14080 14085
subst 13953 13955 13928 13956 14086
refl 13949
law 14088
subst 13952 13948 13928 14087 14089
+ 13945 1
+ 51 14081
= 14091 14092
spec 12582 13927 12583
spec 14093 51 14094
subst 13947 13949 13929 14090 14095
s 13928
= 1 13946
+ 13928 0
s 14099
+ 13945 0
s 14101
= 14102 193
add0 13928
law 14104
refl 14100
law 14106
subst 14103 14099 13928 14105 14107
addS 13928 0
law 14109
subst 13947 14100 14097 14108 14110
refl 13938
law 14112
subst 14098 13938 14097 14111 14113
= 13935 193
= 13934 1
+ 1 13913
+ 1 14117
+ 51 14118
* 356 14119
+ 5 1235
+ 5 14121
+ 51 14122
* 10732 14123
= 14124 1
+ 1 13923
+ 14119 14126
+ 5 13940
+ 14123 14128
= 14129 1
+ 14118 14126
+ 51 14131
+ 14122 14128
+ 51 14133
= 14134 356
= 14133 1
+ 14117 14126
+ 1 14137
+ 14121 14128
+ 5 14139
= 14140 8
= 14139 1
+ 13913 14126
+ 1 14143
+ 1235 14128
+ 5 14145
= 14146 8
+ 1235 8
+ 5 13984
= 14148 14149
spec 13991 1 13992
spec 14150 13923 14151
refl 14144
law 14153
subst 14147 14143 13925 14152 14154
+ 14121 1
= 14156 14149
spec 22 13913 10513
spec 14157 14126 14158
subst 14142 14144 13926 14155 14159
refl 14138
law 14161
subst 14141 14137 13926 14160 14162
+ 14122 1
+ 5 14156
= 14164 14165
spec 22 14117 10513
spec 14166 14126 14167
subst 14136 14138 13927 14163 14168
refl 14132
law 14170
subst 14135 14131 13927 14169 14171
+ 14123 1
+ 51 14164
= 14173 14174
spec 12582 14118 12583
spec 14175 14126 14176
subst 14130 14132 13928 14172 14177
* 51 14119
* 1 14119
+ 14179 14180
* 51 14123
* 5 14123
+ 14182 14183
= 14184 1
+ 14119 14180
+ 14123 14183
= 14187 14173
= 14183 1
* 1 14118
+ 52 14190
* 5 14122
+ 10564 14192
= 14193 1
+ 1 14190
+ 5 14192
= 14196 8
= 14192 1
* 1 14117
+ 13913 14199
* 5 14121
+ 1235 14201
= 14202 13984
* 5 8
+ 1235 59
= 14204 14205
spec 73 1 10618
spec 14206 13913 14207
refl 14200
law 14209
subst 14203 14199 13922 14208 14210
spec 14206 14117 14207
subst 14198 14200 13923 14211 14212
refl 14195
law 14214
subst 14197 14190 13923 14213 14215
+ 1 14192
= 14193 14217
refl 14191
law 14219
subst 14218 52 1 10626 14220
subst 14194 14195 14126 14216 14221
spec 10633 14118 10634
subst 14189 14191 14126 14222 14223
refl 14186
law 14225
subst 14188 14180 14126 14224 14226
+ 1 14183
= 14184 14228
= 14182 1
* 51 14118
+ 12697 14231
* 51 14122
+ 12697 14233
= 14234 1
+ 51 14231
+ 51 14233
= 14237 356
= 14233 1
* 51 14117
+ 55 14240
* 51 14121
+ 357 14242
= 14243 1
+ 1 14240
+ 5 14242
= 14246 8
= 14242 1
* 51 13913
+ 55 14249
* 51 1235
+ 357 14251
= 14252 1
+ 1 14249
+ 5 14251
= 14255 8
spec 56 13913 2351
refl 14254
law 14258
subst 14256 14249 13913 14257 14259
+ 1 14251
= 14252 14261
refl 14250
law 14263
subst 14262 55 1 11128 14264
subst 14253 14254 14117 14260 14265
spec 12022 1 12023
spec 12021 13913 14267
subst 14248 14250 14117 14266 14268
refl 14245
law 14270
subst 14247 14240 14117 14269 14271
+ 1 14242
= 14243 14273
refl 14241
law 14275
subst 14274 55 1 11128 14276
subst 14244 14245 14118 14272 14277
spec 12021 14117 14267
subst 14239 14241 14118 14278 14279
refl 14236
law 14281
subst 14238 14231 14118 14280 14282
+ 1 14233
= 14234 14284
refl 14232
law 14286
subst 14285 12697 51 12712 14287
subst 14235 14236 14119 14283 14288
spec 12719 14118 12720
subst 14230 14232 14119 14289 14290
refl 14181
law 14292
subst 14229 14179 14119 14291 14293
subst 14185 14186 14127 14227 14294
spec 10736 1 10737
spec 10735 14119 14296
subst 14125 14181 14127 14295 14297
subst 14125 14127 13928 14178 14298
* 356 13930
* 10732 13933
= 14301 10733
= 13933 1
* 356 356
* 10732 10732
= 14305 1
+ 356 14117
spec 12581 14117 13160
* 1 356
+ 12717 14309
* 51 10732
* 5 10732
+ 14311 14312
= 14313 1
+ 356 14309
+ 10732 14312
= 14316 12580
= 14312 1
+ 52 13913
+ 10564 1235
+ 1 1235
= 14320 14321
refl 14319
law 14323
subst 14322 52 1 10626 14324
spec 10633 1 10634
subst 14318 14319 14117 14325 14326
refl 14315
law 14328
subst 14317 14309 14117 14327 14329
+ 1 14312
= 14313 14331
= 14311 1
+ 12697 357
= 14334 1
+ 51 55
+ 51 357
= 14337 356
refl 14336
law 14339
subst 14338 55 1 11128 14340
+ 1 357
= 14334 14342
refl 12718
law 14344
subst 14343 12697 51 12712 14345
subst 14335 14336 356 14341 14346
spec 12719 1 12720
subst 14333 12718 356 14347 14348
refl 14310
law 14350
subst 14332 12717 356 14349 14351
subst 14314 14315 14307 14330 14352
spec 10735 356 14296
subst 14306 14310 14307 14353 14354
subst 14306 14307 14119 14308 14355
* 356 193
* 10732 6
= 14358 10733
refl 14357
law 14360
subst 14359 193 356 13183 14361
* 1 6
= 13933 14363
refl 13930
law 14365
subst 14364 193 356 13183 14366
subst 14303 14357 14304 14362 14367
subst 14303 14304 14119 14356 14368
refl 14300
law 14370
subst 14302 13930 14119 14369 14371
* 1 13933
= 13934 14373
refl 13931
law 14375
subst 14374 193 356 13183 14376
subst 14116 14300 14120 14372 14377
subst 14116 14120 13928 14299 14378
refl 13932
law 14380
subst 14115 13931 13928 14379 14381
subst 13937 14097 13938 14114 14382
subst 13937 13938 13929 14096 14383
subst 13936 13932 13929 14384 14381
+ 51 356
+ 51 14117
* 14386 14387
+ 51 10732
+ 51 14121
* 14389 14390
= 14391 1
+ 1 14126
+ 51 14393
+ 14387 14394
+ 5 14128
+ 51 14396
+ 14390 14397
= 14398 1
+ 14117 14394
+ 51 14400
+ 14121 14397
+ 51 14402
= 14403 356
= 14402 1
+ 13913 14394
+ 1 14406
+ 1235 14397
+ 5 14408
= 14409 8
= 14408 1
+ 13913 14393
+ 51 14412
+ 1235 14396
+ 51 14414
= 14415 356
= 14414 1
spec 14150 14126 14151
subst 14417 14144 13926 14155 14418
refl 14413
law 14420
subst 14416 14412 13926 14419 14421
spec 13986 14393 13993
subst 14411 14413 13954 14422 14423
refl 14407
law 14425
subst 14410 14406 13954 14424 14426
spec 14157 14394 14158
subst 14405 14407 13955 14427 14428
subst 14405 13955 13928 13956 14429
refl 14401
law 14431
subst 14404 14400 13928 14430 14432
+ 14390 1
+ 51 14156
= 14434 14435
spec 12582 14117 12583
spec 14436 14394 14437
subst 14399 14401 13929 14433 14438
* 51 14387
* 356 14387
+ 14440 14441
* 51 14390
* 10732 14390
+ 14443 14444
= 14445 1
+ 14387 14441
+ 14390 14444
= 14448 14434
= 14444 1
+ 1 13922
+ 14387 14451
+ 5 13939
+ 14390 14453
= 14454 1
+ 14117 14451
+ 51 14456
+ 14121 14453
+ 51 14458
= 14459 356
= 14458 1
+ 13913 14451
+ 1 14462
+ 1235 14453
+ 5 14464
= 14465 8
spec 14150 13922 14151
refl 14463
law 14468
subst 14466 14462 14126 14467 14469
spec 14157 14451 14158
subst 14461 14463 14393 14470 14471
refl 14457
law 14473
subst 14460 14456 14393 14472 14474
spec 14436 14451 14437
subst 14455 14457 14394 14475 14476
* 1 14387
+ 14440 14478
* 5 14390
+ 14443 14480
= 14481 1
+ 14387 14478
+ 14390 14480
= 14484 14434
= 14480 1
+ 52 14199
+ 10564 14201
= 14488 1
+ 1 14199
+ 5 14201
= 14491 8
refl 14490
law 14493
subst 14492 14199 13922 14208 14494
+ 1 14201
= 14488 14496
refl 14487
law 14498
subst 14497 52 1 10626 14499
subst 14489 14490 14451 14495 14500
spec 10633 14117 10634
subst 14486 14487 14451 14501 14502
refl 14483
law 14504
subst 14485 14478 14451 14503 14505
+ 1 14480
= 14481 14507
= 14443 1
+ 12697 14240
+ 12697 14242
= 14511 1
+ 51 14240
+ 51 14242
= 14514 356
refl 14513
law 14516
subst 14515 14240 14117 14269 14517
= 14511 14273
refl 14510
law 14520
subst 14519 12697 51 12712 14521
subst 14512 14513 14387 14518 14522
spec 12719 14117 12720
subst 14509 14510 14387 14523 14524
refl 14479
law 14526
subst 14508 14440 14387 14525 14527
subst 14482 14483 14452 14506 14528
spec 10735 14387 14296
subst 14450 14479 14452 14529 14530
subst 14450 14452 14394 14477 14531
refl 14447
law 14533
subst 14449 14441 14394 14532 14534
+ 1 14444
= 14445 14536
refl 14442
law 14538
subst 14537 14440 14387 14525 14539
subst 14446 14447 14395 14535 14540
* 14389 1
+ 55 10733
= 14542 14543
spec 10736 356 10737
spec 14544 14387 14545
subst 14392 14442 14395 14541 14546
subst 14392 14395 13929 14439 14547
* 193 1
s 14549
* 14386 14550
* 14389 13919
= 14552 14542
= 13919 1
+ 14117 51
+ 14121 51
= 14556 1
+ 51 13913
+ 1 14558
spec 12054 13913 12056
+ 13913 51
+ 1 14561
+ 1235 51
+ 5 14563
= 14564 8
= 13984 14321
spec 15 13913 2351
spec 14566 51 14567
refl 14562
law 14569
subst 14565 14561 14558 14568 14570
spec 14157 51 14158
subst 14557 14562 14559 14571 14572
subst 14557 14559 14387 14560 14573
s 14117
= 1 14556
+ 14117 0
s 14577
+ 14121 0
s 14579
= 14580 193
add0 14117
law 14582
refl 14578
law 14584
subst 14581 14577 14117 14583 14585
addS 14117 0
law 14587
subst 14557 14578 14575 14586 14588
refl 14555
law 14590
subst 14576 14555 14575 14589 14591
= 13919 193
= 13918 1
* 356 1
* 10732 5
= 14596 1
+ 55 13913
+ 357 1235
= 14599 14321
refl 14598
law 14601
subst 14600 55 1 11128 14602
spec 10735 1 14296
subst 14597 14598 14117 14603 14604
= 13918 64
refl 14549
law 14607
subst 14606 193 356 13183 14608
subst 14594 14595 14117 14605 14609
refl 14550
law 14611
subst 14593 14549 14117 14610 14612
subst 14554 14575 14555 14592 14613
subst 14554 14555 14387 14574 14614
refl 14551
law 14616
subst 14553 14550 14387 14615 14617
* 1 13919
= 13920 14619
s 193
= 8251 1
+ 356 51
+ 10732 51
= 14624 1
+ 51 13164
+ 51 13132
= 14627 356
refl 14626
law 14629
subst 14628 13164 356 13166 14630
spec 12581 51 13160
subst 14625 14626 14386 14631 14632
s 356
= 1 14624
+ 356 0
s 14636
+ 10732 0
s 14638
= 14639 193
add0 356
law 14641
refl 14637
law 14643
subst 14640 14636 356 14642 14644
addS 356 0
law 14646
subst 14625 14637 14634 14645 14647
refl 14623
law 14649
subst 14635 14623 14634 14648 14650
= 8251 193
refl 14621
law 14653
subst 14652 193 356 13183 14654
subst 14622 14634 14623 14651 14655
subst 14622 14623 14386 14633 14656
* 14621 14550
refl 14658
law 14659
subst 14620 14621 14386 14657 14660
subst 13921 14551 14388 14618 14661
subst 13921 14388 13929 14548 14662
subst 13921 13929 13932 14385 14663
subst 13916 193 5 13917 14664
mp 13909 13910 14665
intro 14666
mp 13906 2351 14667
intro 14668
gen 14669
mp 196 13900 14670
intro 14671
dne 14672
intro 14673
gen 14674
mp 1243 13898 14675
intro 14676
spec 198 1 2351
spec 5054 1 5055
mp 1156 14679 2351
mp 5052 14680 3838
intro 14681
mp 192 14678 14682
intro 14683
gen 14684
mp 1234 14677 14685
intro 14686
imp 316 89
all 14688
+ 1346 5
= 14690 17
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
imp 340 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
* 193 5
spec 1220 14701 2351
spec 14700 17 14702
imp 348 89
all 14704
imp 14705 89
spec 14704 1 2351
= 14690 240
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
imp 340 14712
imp 14713 89
imp 14714 348
* 1272 1
+ 14716 5
= 14717 389
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
imp 7726 14722
imp 14723 89
imp 14724 7735
all 14725
= 309 686
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
imp 298 14731
imp 14732 89
= 686 300
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
imp 298 14738
imp 14739 89
imp 14733 14740
all 14741
all 14742
spec 1225 112 2351
spec 14743 17 14744
spec 14726 5 14745
spec 14715 1 14746
mp 316 14747 2351
mp 307 14707 14748
intro 14749
mp 14706 2351 14750
intro 14751
gen 14752
mp 14689 14703 14753
intro 14754
dne 14755
gen 14756
gen 14757
gen 14758
mp 1232 14687 14759
intro 14760
mp 298 2351 2351
intro 14762
intro 14763
mp 315 2351 14764
intro 14765
dne 14766
mp 298 2351 14767
mp 313 2351 2351
intro 14769
intro 14770
mp 315 2351 14771
intro 14772
dne 14773
spec 331 1 2351
+ 9986 17
= 14776 42
= 1346 328
spec 66 294 2351
spec 14778 1 14779
refl 309
law 14781
subst 14777 308 299 14780 14782
= 1 14776
subst 14784 309 127 2351 14782
subst 6426 309 300 14783 14785
mp 301 14775 14786
intro 14787
mp 333 2351 14788
intro 14789
gen 14790
mp 312 14774 14791
intro 14792
dne 14793
mp 304 14768 14794
intro 14795
intro 14796
gen 14797
gen 14798
gen 14799
gen 14800
mp 1226 14761 14801
intro 14802
= 279 168
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
imp 278 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
imp 1219 14813
all 14814
= 7 168
imp 14816 89
all 14817
imp 14818 89
+ 1672 5
= 14820 0
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
imp 14819 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
ind 1219
+ 58 0
= 14832 0
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
imp 1147 14837
imp 14838 89
spec 14828 0 2351
mp 1147 2351 13101
* 193 0
+ 14842 0
= 14843 0
spec 14834 0 2351
* 6 0
+ 14846 0
= 14847 1
mul0 193
law 14849
add0 14842
law 14851
subst 14848 14842 0 14850 14852
mp 14844 14845 14853
intro 14854
mp 14836 14841 14855
intro 14856
mp 14839 14840 14857
intro 14858
mp 14830 14831 14859
+ 249 5
= 14861 261
imp 14862 89
all 14863
imp 14864 89
imp 14865 89
imp 12215 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
mp 1213 2351 2351
intro 14872
intro 14873
mp 1215 2351 14874
intro 14875
dne 14876
+ 6830 5
= 14878 238
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
imp 685 14883
imp 14884 89
imp 14885 89
all 14886
imp 14887 89
= 6 261
imp 14889 89
= 7949 238
imp 14891 89
all 14892
imp 14893 89
+ 249 168
= 14895 261
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
imp 14894 14900
imp 14901 89
spec 14886 6 2351
imp 13131 89
= 7954 5
imp 14905 89
all 14906
imp 14907 89
imp 14904 14908
imp 7214 14909
spec 210 6 2351
spec 14910 261 14911
mp 9287 14912 2351
mp 14890 14913 2351
mp 14894 2351 14914
+ 266 6
= 14916 168
spec 14897 1 2351
+ 246 168
= 14919 1
s 279
+ 246 17
s 14922
= 14923 193
refl 14921
law 14925
subst 14924 279 17 2351 14926
addS 266 5
law 14928
subst 14920 14921 168 14927 14929
mp 14917 14918 14930
intro 14931
mp 14899 14915 14932
intro 14933
mp 14902 14903 14934
intro 14935
mp 14888 2351 14936
intro 14937
+ 249 0
= 14939 261
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 6963 14944
imp 14945 89
spec 14886 0 2351
spec 1147 112 2351
mp 6963 2351 14948
* 261 193
+ 14950 0
= 14951 168
spec 14941 193 2351
* 238 6
+ 14954 0
= 14955 1
+ 266 261
+ 246 238
= 14958 1
+ 64 1
+ 64 168
= 14960 14961
= 1 238
= 1 168
refl 6
law 14965
subst 14964 6 261 2351 14966
refl 261
law 14968
subst 14963 261 6 14967 14969
+ 58 6
refl 14971
law 14972
subst 14962 6 261 14970 14973
subst 14959 14916 168 14930 14974
mulS 261 1
law 14976
add0 14950
law 14978
subst 14956 14950 14957 14977 14979
subst 14956 14957 168 14975 14980
mp 14952 14953 14981
intro 14982
mp 14943 14949 14983
intro 14984
mp 14946 14947 14985
intro 14986
mp 14888 2351 14987
intro 14988
mp 14890 14938 14989
intro 14990
dne 14991
mp 14888 2351 14992
intro 14993
gen 14994
mp 1212 14877 14995
intro 14996
dne 14997
intro 14998
mp 278 2351 2351
intro 15000
intro 15001
mp 1215 2351 15002
intro 15003
dne 15004
mp 278 14999 15005
mp 14871 2351 15006
intro 15007
gen 15008
mp 1218 2351 15009
intro 15010
dne 15011
intro 15012
gen 15013
mp 14815 14860 15014
gen 15015
mp 1221 14803 15016
intro 15017
= 8 261
imp 15019 89
all 15020
imp 15021 89
imp 15022 1195
imp 1156 15023
all 15024
imp 15025 1199
imp 15026 89
imp 15027 89
imp 1156 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 1207 15033
all 15034
imp 216 89
all 15036
imp 15037 89
imp 15038 1195
imp 1156 15039
all 15040
imp 15041 200
imp 15042 89
imp 15043 89
imp 1156 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
ind 1207
= 59 168
imp 15051 89
all 15052
imp 15053 89
imp 15038 15054
imp 1156 15055
all 15056
imp 102 89
imp 15057 15058
imp 15059 89
imp 15060 89
imp 1147 15061
imp 15062 89
spec 15047 193 2351
= 356 0
imp 15065 89
all 15066
imp 15067 89
spec 181 0 2351
imp 108 1156
imp 1152 15070
all 15071
spec 125 51 2351
spec 15072 1 15073
spec 15071 0 15074
mp 1156 15075 2351
mp 15038 15076 2351
mp 15068 15069 15077
intro 15078
dne 15079
intro 15080
intro 15081
gen 15082
mp 15057 2351 15083
mp 102 15084 9874
intro 15085
mp 15060 14841 15086
intro 15087
mp 15063 15064 15088
intro 15089
mp 15049 15050 15090
= 8 238
imp 15092 89
all 15093
imp 15094 89
imp 15095 1195
imp 1156 15096
all 15097
imp 1435 89
imp 15098 15099
imp 15100 89
imp 15101 89
imp 1156 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
* 5 168
= 356 15108
imp 15109 89
all 15110
imp 15111 89
* 17 261
= 59 15113
imp 15114 89
all 15115
imp 15116 89
imp 15022 15117
imp 1156 15118
all 15119
= 113 15108
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 15120 15125
imp 15126 89
imp 15127 89
imp 15112 15128
imp 15129 89
spec 15105 14363 2351
= 356 168
imp 15132 89
all 15133
imp 15134 89
spec 1163 1 2351
spec 1162 6 15136
mp 1156 15137 2351
spec 1147 5 2351
mp 15135 15138 15139
mp 15112 2351 15140
imp 14964 89
= 70 112
imp 15143 89
all 15144
imp 15145 89
= 70 148
imp 15147 89
all 15148
imp 15149 89
imp 15146 15150
spec 1176 1 2351
spec 1175 5 15152
spec 15151 168 15153
imp 1259 1307
imp 1156 15155
spec 15156 1 2351
mp 1156 15157 2351
spec 1178 17 12417
spec 209 168 12415
mp 15022 15160 2351
mp 15142 15161 2351
mp 278 15159 15162
mp 1191 15158 15163
mp 1195 15154 15164
mp 15117 2351 15165
intro 15166
= 64 15108
spec 15115 5 2351
= 12535 15113
subst 2338 1 168 2351 3837
* 1 261
= 266 15172
spec 66 168 2351
spec 15173 5 15174
subst 15170 168 1 15171 15175
mp 15168 15169 15176
intro 15177
mp 15117 2351 15178
intro 15179
mp 15142 15167 15180
intro 15181
dne 15182
intro 15183
intro 15184
gen 15185
mp 15120 2351 15186
= 8 15108
imp 15188 89
all 15189
imp 15190 89
spec 9077 1 9078
spec 10047 14363 15192
mp 121 15193 2351
spec 1186 1 2351
spec 1185 6 15195
mp 15135 15196 15139
mp 15191 15194 15197
mp 15124 15187 15198
intro 15199
mp 15127 15141 15200
intro 15201
mp 15130 15131 15202
intro 15203
intro 15204
mp 121 2351 2351
intro 15206
intro 15207
mp 1200 2351 15208
intro 15209
dne 15210
mp 121 15205 15211
intro 15212
mp 1198 2351 2351
intro 15214
intro 15215
mp 1200 2351 15216
intro 15217
dne 15218
mp 1198 15213 15219
intro 15220
mp 1201 2351 2351
intro 15222
intro 15223
mp 1203 2351 15224
intro 15225
dne 15226
mp 1201 15221 15227
intro 15228
mp 1203 2351 9248
intro 15230
dne 15231
mp 1156 15229 15232
intro 15233
mp 1204 15234 2351
mp 15107 2351 15235
intro 15236
gen 15237
mp 1206 2351 15238
intro 15239
dne 15240
intro 15241
gen 15242
mp 15035 15091 15243
gen 15244
mp 1209 15018 15245
intro 15246
+ 10567 1
= 15248 69
imp 15249 89
all 15250
imp 15251 89
= 25 10567
imp 15253 89
all 15254
imp 15255 89
= 113 11409
imp 15257 89
all 15258
imp 15259 89
+ 11409 1
= 15261 5
imp 15262 89
all 15263
imp 15264 89
imp 15265 121
imp 15260 15266
spec 10048 10564 10049
spec 15267 59 15268
= 5 10564
imp 6002 121
spec 110 5 2351
spec 15271 10564 15272
= 1 10567
refl 10564
law 15275
subst 15274 10564 5 10590 15276
mp 15270 15273 15277
mp 15256 15269 15278
= 15261 148
imp 15280 89
all 15281
imp 15282 89
imp 1156 15283
imp 12237 15284
= 147 11420
imp 15286 89
all 15287
imp 15288 89
imp 108 15289
imp 10088 15290
all 15291
= 416 112
imp 15293 89
all 15294
imp 15295 89
+ 5162 1
= 15297 148
imp 15298 89
all 15299
imp 15300 89
imp 108 15301
imp 15296 15302
all 15303
all 15304
spec 157 5 2351
spec 15305 5 15306
spec 15292 51 15307
spec 15285 1 15308
mp 9279 15309 9281
mp 1156 15310 2351
mp 15252 15279 15311
intro 15312
gen 15313
gen 15314
mp 1187 15247 15315
intro 15316
+ 13134 1
= 15318 13132
imp 15319 89
all 15320
imp 15321 89
= 11287 18
imp 15323 89
all 15324
imp 15325 89
imp 15326 10045
all 15327
spec 166 5 2351
spec 15328 1 15329
spec 164 51 15330
= 169 13132
imp 15332 89
all 15333
imp 15334 89
= 15318 168
imp 15336 89
all 15337
imp 15338 89
+ 11571 1
= 15340 261
imp 15341 89
all 15342
imp 15343 89
= 15340 5
imp 15345 89
all 15346
imp 15347 89
imp 7214 15348
imp 15344 15349
+ 10744 1
= 15351 17
imp 15352 89
all 15353
imp 15354 89
= 15351 5
imp 15356 89
all 15357
imp 15358 89
imp 108 15359
imp 15355 15360
all 15361
spec 125 13132 2351
spec 15362 6 15363
spec 15350 13164 15364
= 13132 6
imp 13136 15348
spec 110 13132 2351
spec 15367 6 15368
subst 14964 6 10732 13153 14966
subst 13136 10732 6 15370 13133
mp 15366 15369 15371
mp 15339 15365 15372
= 7 13132
imp 15374 89
all 15375
imp 15376 89
= 372 168
imp 15378 89
all 15379
imp 15380 89
imp 186 7214
imp 15381 15382
spec 7219 193 7220
spec 15383 13164 15384
mp 173 15385 2351
= 193 13164
imp 13163 186
spec 110 193 2351
spec 15388 13164 15389
subst 13167 13164 356 13166 13181
subst 13163 356 13164 15391 13183
mp 15387 15390 15392
mp 15377 15386 15393
mp 15335 15373 15394
mp 15322 15331 15395
intro 15396
gen 15397
gen 15398
mp 1180 15317 15399
intro 15400
= 11070 1244
imp 15402 89
all 15403
imp 15404 89
* 112 64
= 15406 69
spec 15403 64 2351
* 127 5157
= 15409 1
* 1165 5
* 11420 17
= 15412 12535
refl 15411
law 15414
subst 15413 1165 17 2351 15415
= 1 15412
spec 11927 1 11928
spec 11455 5 15418
subst 15417 15411 15406 15419 15415
subst 15410 15411 69 15416 15420
mp 15407 15408 15421
intro 15422
mp 15405 2351 15423
intro 15424
gen 15425
mp 1168 2351 15426
intro 15427
dne 15428
intro 15429
gen 15430
gen 15431
gen 15432
mp 1177 15401 15433
intro 15434
+ 12697 1
= 15436 69
imp 15437 89
all 15438
imp 15439 89
= 356 12697
imp 15441 89
all 15442
imp 15443 89
= 15436 5
imp 15445 89
all 15446
imp 15447 89
imp 15448 1156
imp 15444 15449
spec 15072 12697 15073
spec 15450 59 15451
= 51 12697
= 51 1
imp 15454 1156
spec 110 51 2351
spec 15455 12697 15456
= 1 12697
refl 12697
law 15459
subst 15458 12697 51 12712 15460
mp 15453 15457 15461
mp 15444 15452 15462
= 15436 148
imp 15464 89
all 15465
imp 15466 89
imp 1156 15467
imp 1369 15468
= 10099 11420
imp 15470 89
all 15471
imp 15472 89
imp 108 15473
imp 1255 15474
all 15475
spec 10114 5 10115
spec 15476 51 15477
spec 15469 1 15478
mp 1152 15479 2351
mp 1156 15480 2351
mp 15440 15463 15481
intro 15482
intro 15483
gen 15484
gen 15485
mp 1164 15435 15486
intro 15487
imp 97 1147
spec 175 0 2351
spec 15489 1 15490
mp 97 15491 12197
gen 15492
mp 1148 15488 15493
intro 15494
= 51 431
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
imp 430 15500
imp 15501 89
= 51 300
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
imp 298 15507
imp 15508 89
= 51 455
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
imp 453 15514
imp 15515 89
imp 15509 15516
imp 1128 15517
all 15518
all 15519
imp 15502 89
imp 15520 15521
imp 15522 89
imp 15523 89
imp 15502 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
spec 1141 51 2351
s 12697
= 426 15531
imp 15532 89
all 15533
imp 15534 89
* 1 15531
+ 15536 51
= 51 15537
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
imp 15535 15542
imp 15543 89
* 168 51
s 15545
= 7 15546
imp 15547 89
all 15548
imp 15549 89
* 1 15546
+ 15551 5
= 51 15552
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
imp 15550 15557
imp 15558 89
* 447 51
s 15560
= 446 15561
imp 15562 89
all 15563
imp 15564 89
* 1 15561
+ 15566 444
= 51 15567
imp 15568 89
all 15569
imp 15570 89
imp 15571 89
imp 15565 15572
imp 15573 89
imp 15559 15574
imp 1128 15575
all 15576
all 15577
imp 15544 89
imp 15578 15579
imp 15580 89
imp 15581 89
imp 15544 15582
imp 15583 89
spec 15527 51 2351
+ 425 0
= 15586 15531
spec 15533 0 2351
= 15586 1
+ 51 51
= 1 15531
= 15531 1
= 1 15590
= 15590 1
+ 51 0
s 15595
= 15596 193
add0 51
law 15598
refl 15596
law 15600
subst 15597 15595 51 15599 15601
addS 51 0
law 15603
subst 15594 15596 425 15602 15604
refl 15590
law 15606
subst 15593 15590 425 15605 15607
= 15531 193
refl 15531
law 15610
subst 15609 12697 51 12712 15611
subst 15592 425 15590 15608 15612
subst 15591 15531 15590 15613 15611
+ 15590 0
add0 15590
law 15616
= 15586 13169
refl 15586
law 15619
subst 15618 425 15590 15608 15620
subst 15589 15615 15590 15617 15621
subst 15589 15590 15531 15614 15622
mp 15587 15588 15623
intro 15624
mp 15535 2351 15625
* 0 15531
+ 15627 51
= 51 15628
spec 15539 0 2351
= 1 15628
= 15628 1
+ 0 51
spec 3 51 2351
= 15628 13164
= 15627 1
* 0 15590
spec 49 15590 2351
= 15627 48
refl 15627
law 15640
subst 15639 15531 15590 15613 15641
subst 15636 15637 0 15638 15642
refl 15628
law 15644
subst 15635 15627 0 15643 15645
subst 15632 15633 51 15634 15646
subst 15631 15628 51 15647 15645
mp 15629 15630 15648
intro 15649
mp 15541 15626 15650
intro 15651
mp 15544 2351 15652
mp 15578 2351 9339
mp 15544 15654 15652
intro 15655
mp 15581 15653 15656
intro 15657
mp 15584 15585 15658
intro 15659
mp 15529 15530 15660
intro 15661
mp 1143 15495 15662
intro 15663
imp 204 89
spec 236 1 2351
spec 235 5 15666
mp 15665 15667 2351
mp 186 2351 15668
intro 15669
dne 15670
intro 15671
gen 15672
gen 15673
mp 1124 15664 15674
intro 15675
imp 2820 2643
all 15677
imp 15678 89
imp 2816 15679
imp 15680 89
imp 15681 89
imp 371 15682
imp 15683 89
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
= 127 240
= 169 9734
imp 15692 89
all 15693
imp 15694 89
+ 9739 17
= 391 15696
imp 15697 89
all 15698
imp 15699 89
imp 15700 89
imp 15695 15701
imp 15702 89
= 2674 686
imp 15704 89
all 15705
imp 15706 89
imp 15707 191
= 2968 831
imp 15709 89
all 15710
imp 15711 89
= 2973 398
imp 2719 3001
imp 15714 89
imp 15715 89
imp 15713 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
all 15725
imp 15726 89
imp 15727 89
all 15728
imp 15729 89
imp 15712 15730
imp 15731 89
imp 15708 15732
imp 15733 89
imp 15734 598
imp 15735 89
imp 15736 89
imp 15703 15737
imp 15738 89
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
imp 15691 15745
imp 15691 89
imp 15747 191
imp 15748 89
imp 15746 15749
imp 15750 89
= 112 8
imp 15752 89
imp 15751 15753
imp 15754 89
imp 15755 89
imp 15690 15756
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
= 7 831
imp 15765 89
all 15766
imp 15767 89
imp 15768 2932
all 15769
imp 15770 89
imp 1850 15771
imp 15772 89
imp 15773 89
imp 371 15774
imp 15775 89
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
= 240 389
= 410 421
imp 15784 89
all 15785
imp 15786 89
imp 15787 191
= 3959 408
imp 15789 89
all 15790
imp 15791 89
= 3964 423
imp 496 3992
imp 15794 89
imp 15795 89
imp 15793 15796
imp 15797 89
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
imp 15792 15810
imp 15811 89
imp 15788 15812
imp 15813 89
imp 15814 598
imp 15815 89
imp 15816 89
imp 9776 15817
imp 15818 89
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
all 15823
imp 15824 89
imp 15783 15825
imp 15783 89
imp 15827 191
imp 15828 89
imp 15826 15829
imp 15830 89
= 127 8
imp 15832 89
imp 15831 15833
imp 15834 89
imp 15835 89
imp 15782 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
= 169 7379
imp 15845 89
all 15846
imp 15847 89
+ 7384 17
= 127 15849
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 15848 15854
imp 15855 89
= 617 7271
imp 15857 89
all 15858
imp 15859 89
+ 7276 18
= 127 15861
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
imp 15860 15866
imp 15867 89
imp 15868 89
imp 15831 15869
imp 15870 89
imp 15871 89
imp 15856 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
all 15878
= 239 238
imp 15880 89
all 15881
imp 15882 89
spec 801 112 2351
mp 15883 15884 3928
= 7 408
imp 15886 89
all 15887
imp 15888 89
imp 15889 3177
all 15890
imp 15891 89
imp 1966 15892
imp 15893 89
imp 15894 89
imp 371 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
all 15901
imp 15902 89
= 389 686
* 1801 398
s 15905
= 169 15906
imp 15907 89
all 15908
imp 15909 89
* 1 15906
+ 15911 17
= 423 15912
imp 15913 89
all 15914
imp 15915 89
imp 15916 89
imp 15910 15917
imp 15918 89
= 703 831
imp 15920 89
all 15921
imp 15922 89
imp 15923 191
= 4058 391
imp 15925 89
all 15926
imp 15927 89
= 4063 713
imp 751 4091
imp 15930 89
imp 15931 89
imp 15929 15932
imp 15933 89
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
imp 15928 15946
imp 15947 89
imp 15924 15948
imp 15949 89
imp 15950 598
imp 15951 89
imp 15952 89
imp 15919 15953
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 15904 15961
imp 15904 89
imp 15963 191
imp 15964 89
imp 15962 15965
imp 15966 89
= 240 8
imp 15968 89
imp 15967 15969
imp 15970 89
imp 15971 89
imp 15903 15972
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
imp 15977 89
all 15978
imp 15979 89
= 7 391
imp 15981 89
all 15982
imp 15983 89
= 17 423
imp 15985 3390
imp 15985 89
imp 15987 191
imp 15988 89
imp 15986 15989
imp 15990 89
imp 15991 634
imp 15992 89
imp 15993 89
imp 336 15994
imp 15995 89
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
all 16000
imp 16001 89
imp 15984 16002
all 16003
imp 16004 89
imp 6049 16005
imp 16006 89
imp 16007 89
imp 371 16008
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
= 686 421
* 409 423
s 16018
= 169 16019
imp 16020 89
all 16021
imp 16022 89
* 1 16019
+ 16024 17
= 713 16025
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
imp 16023 16030
imp 16031 89
= 2163 408
imp 16033 89
all 16034
imp 16035 89
imp 16036 191
= 4157 398
imp 16038 89
all 16039
imp 16040 89
= 4162 839
imp 2209 4190
imp 16043 89
imp 16044 89
imp 16042 16045
imp 16046 89
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
all 16051
imp 16052 89
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
imp 16041 16059
imp 16060 89
imp 16037 16061
imp 16062 89
imp 16063 598
imp 16064 89
imp 16065 89
imp 16032 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 16017 16074
imp 16017 89
imp 16076 191
imp 16077 89
imp 16075 16078
imp 16079 89
= 389 8
imp 16081 89
imp 16080 16082
imp 16083 89
imp 16084 89
imp 16016 16085
imp 16086 89
imp 16087 89
all 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
imp 1816 15892
imp 16094 89
imp 16095 89
imp 371 16096
imp 16097 89
imp 16098 89
all 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
= 240 25
imp 16105 89
imp 15967 16106
imp 16107 89
imp 16108 89
imp 16104 16109
imp 16110 89
imp 16111 89
all 16112
imp 16113 89
spec 16091 5 2351
spec 16112 1 2351
= 240 364
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
imp 362 16121
imp 16122 89
= 240 4466
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
imp 4465 16128
imp 16129 89
= 421 626
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
imp 624 16135
imp 16136 89
imp 16137 89
imp 2632 16138
imp 16139 89
imp 16140 89
imp 8393 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 2820 16149
all 16150
imp 16151 89
imp 16130 16152
imp 16153 89
imp 16154 89
imp 16123 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
spec 15780 112 2351
= 356 7506
imp 16162 89
all 16163
imp 16164 89
+ 7511 0
= 127 16166
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
imp 16165 16171
imp 16172 89
= 617 7960
imp 16174 89
all 16175
imp 16176 89
+ 7965 18
= 686 16178
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
imp 16177 16183
imp 16184 89
imp 16185 89
imp 934 16186
imp 16187 89
imp 16188 89
imp 8382 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
all 16195
imp 16196 89
imp 830 16197
all 16198
imp 16199 89
imp 15856 16200
imp 16201 89
imp 16202 89
imp 16173 16203
imp 16204 89
spec 16158 17 2351
mp 16173 2351 2351
mp 15856 2351 2351
= 7 1715
imp 16209 89
all 16210
imp 16211 89
= 7 976
imp 16213 89
all 16214
imp 16215 89
* 618 686
s 16217
= 617 16218
imp 16219 89
all 16220
imp 16221 89
* 1 16218
+ 16223 18
= 421 16224
imp 16225 89
all 16226
imp 16227 89
imp 16228 89
imp 16222 16229
imp 16230 89
imp 16231 89
imp 2632 16232
imp 16233 89
imp 16234 89
imp 8615 16235
imp 16236 89
imp 16237 89
all 16238
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
imp 16216 16243
spec 16244 1 2351
imp 7210 186
imp 535 16246
spec 12192 389 12193
spec 16247 539 16248
mp 830 16249 2351
mp 7202 16250 7224
mp 16212 16245 16251
intro 16252
gen 16253
mp 16199 16208 16254
intro 16255
mp 16202 16207 16256
intro 16257
mp 16205 16206 16258
intro 16259
mp 16160 16161 16260
intro 16261
mp 15782 2351 16262
mp 15831 2351 2351
= 2055 7300
imp 16265 89
all 16266
imp 16267 89
+ 7305 389
= 240 16269
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
imp 16268 16274
imp 16275 89
imp 7325 6426
imp 16276 16277
* 7825 240
s 16279
= 169 16280
imp 16281 89
all 16282
imp 16283 89
* 1 16280
+ 16285 17
= 389 16286
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
imp 16284 16291
imp 16292 89
= 7 16280
imp 16294 89
all 16295
imp 16296 89
+ 16285 5
= 389 16298
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
imp 16297 16303
imp 16304 89
imp 16305 104
imp 16293 16306
all 16307
spec 8386 241 8407
spec 16308 127 16309
spec 16278 8 16310
mp 7284 16311 2351
mp 15868 16312 2351
mp 15832 16264 16313
intro 16314
mp 15835 16263 16315
intro 16316
mp 15838 16116 16317
intro 16318
mp 16114 16115 16319
intro 16320
intro 16321
mp 15868 2351 2351
intro 16323
intro 16324
mp 15870 2351 16325
intro 16326
dne 16327
mp 15868 16322 16328
intro 16329
intro 16264
intro 16331
mp 15870 2351 16332
intro 16333
dne 16334
mp 15831 16330 16335
intro 16336
mp 15871 2351 2351
intro 16338
intro 16339
mp 15873 2351 16340
intro 16341
dne 16342
mp 15871 16337 16343
intro 16344
intro 16208
intro 16346
mp 15873 2351 16347
intro 16348
dne 16349
mp 15856 16345 16350
intro 16351
mp 15874 16352 2351
mp 16093 2351 16353
intro 16354
gen 16355
mp 15876 2351 16356
intro 16357
dne 16358
mp 15980 2351 16359
intro 16360
gen 16361
mp 15879 15885 16362
intro 16363
dne 16364
intro 16365
mp 802 2351 2351
intro 16367
intro 16368
mp 804 2351 16369
intro 16370
dne 16371
mp 802 16366 16372
intro 16373
mp 804 2351 7429
intro 16375
dne 16376
mp 681 16374 16377
intro 16378
mp 805 2351 2351
intro 16380
intro 16381
mp 807 2351 16382
intro 16383
dne 16384
mp 805 16379 16385
intro 16386
mp 371 2351 2351
intro 16388
intro 16389
mp 807 2351 16390
intro 16391
dne 16392
mp 371 16387 16393
intro 16394
mp 808 16395 2351
mp 15844 2351 16396
intro 16397
gen 16398
mp 810 2351 16399
intro 16400
dne 16401
mp 15764 2351 16402
intro 16403
gen 16404
mp 813 2351 16405
intro 16406
dne 16407
intro 16408
gen 16409
gen 16410
gen 16411
gen 16412
gen 16413
gen 16414
mp 1120 15676 16415
intro 16416
spec 7504 0 7557
mp 384 16418 2351
mp 371 16419 2351
intro 16420
mp 647 2351 2351
intro 16422
intro 16423
mp 649 2351 16424
intro 16425
dne 16426
mp 647 16421 16427
intro 16428
mp 649 2351 7564
intro 16430
dne 16431
mp 384 16429 16432
intro 16433
mp 650 2351 2351
intro 16435
intro 16436
mp 652 2351 16437
intro 16438
dne 16439
mp 650 16434 16440
intro 16441
mp 652 2351 16390
intro 16443
dne 16444
mp 371 16442 16445
intro 16446
mp 653 16447 2351
mp 3772 2351 16448
intro 16449
gen 16450
mp 655 2351 16451
intro 16452
dne 16453
mp 1913 2351 16454
intro 16455
gen 16456
mp 658 2351 16457
intro 16458
dne 16459
intro 16460
gen 16461
gen 16462
gen 16463
gen 16464
gen 16465
mp 665 16417 16466
intro 16467
+ 1346 17
= 16469 240
imp 16470 89
all 16471
imp 16472 89
imp 16473 89
imp 327 16474
imp 16475 89
+ 10140 112
= 16477 389
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
imp 9967 16482
imp 16483 89
= 7 9383
imp 16485 89
all 16486
imp 16487 89
+ 10140 5
= 16489 389
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
imp 16488 16494
imp 16495 89
imp 16496 6002
imp 16484 16497
+ 10152 17
= 16499 686
imp 16500 89
all 16501
imp 16502 89
imp 16503 89
imp 9422 16504
imp 16505 89
= 7 9418
imp 16507 89
all 16508
imp 16509 89
+ 10152 5
= 16511 686
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
imp 16510 16516
imp 16517 89
imp 16518 104
imp 16506 16519
all 16520
= 267 421
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
imp 265 16526
imp 16527 89
= 279 421
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
imp 278 16533
imp 16534 89
imp 16535 104
imp 16528 16536
all 16537
all 16538
spec 291 127 2351
spec 16539 293 16540
spec 16521 5 16541
spec 16498 1 16542
+ 9388 5
= 389 16544
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
imp 16488 16549
imp 16550 89
imp 16551 16496
+ 10174 5
= 16553 686
imp 16554 89
all 16555
imp 16556 89
imp 16557 89
imp 1393 16558
imp 16559 89
imp 1402 16560
all 16561
= 421 300
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
imp 298 16567
imp 16568 89
= 309 421
imp 16570 89
all 16571
imp 16572 89
imp 16573 89
imp 298 16574
imp 16575 89
imp 16569 16576
all 16577
all 16578
spec 320 127 2351
spec 16579 112 16580
spec 16562 17 16581
spec 16552 5 16582
mp 336 16583 2351
mp 16476 16543 16584
spec 16552 1 16582
mp 348 16586 2351
mp 14714 16585 16587
intro 16588
intro 16589
gen 16590
gen 16591
gen 16592
gen 16593
gen 16594
mp 355 16468 16595
intro 16596
mp 306 2351 14764
intro 16598
dne 16599
mp 298 2351 16600
spec 16471 1 2351
= 14776 1
subst 16603 300 127 9904 14783
mp 310 16602 16604
intro 16605
mp 16473 2351 16606
intro 16607
gen 16608
mp 303 9897 16609
intro 16610
dne 16611
mp 313 16601 16612
intro 16613
intro 16614
gen 16615
gen 16616
gen 16617
gen 16618
mp 321 16597 16619
intro 16620
imp 251 89
all 16622
= 247 14922
= 6492 9084
imp 16625 4616
spec 6501 17 6502
spec 16626 246 16627
+ 6842 127
= 16629 1
+ 6830 112
+ 6842 112
= 16631 16632
imp 1191 6002
imp 121 16634
spec 214 5 2351
spec 16635 1 16636
= 372 241
imp 16638 89
all 16639
imp 16640 89
= 239 539
imp 16642 89
all 16643
imp 16644 89
+ 1645 112
= 16646 389
+ 6830 127
= 16648 389
imp 16649 204
imp 16647 16650
imp 16645 16651
= 467 1715
imp 16653 89
all 16654
imp 16655 89
+ 540 127
= 16657 686
* 539 1
+ 16659 240
= 16660 686
imp 16661 204
imp 16658 16662
imp 16656 16663
all 16664
= 2055 976
imp 16666 89
all 16667
imp 16668 89
+ 2802 240
= 16670 421
* 1715 1
+ 16672 17
= 16673 421
imp 16674 204
imp 16671 16675
imp 16669 16676
all 16677
all 16678
= 239 1801
imp 16680 89
all 16681
imp 16682 89
+ 1836 112
= 16684 831
* 976 1
+ 16686 17
= 16687 831
imp 16688 204
imp 16685 16689
imp 16683 16690
all 16691
all 16692
all 16693
= 247 408
= 250 408
imp 16696 204
imp 16695 16697
imp 245 16698
all 16699
all 16700
all 16701
all 16702
spec 259 240 2351
spec 16703 127 16704
spec 16694 17 16705
spec 16679 112 16706
spec 16665 1 16707
spec 16652 5 16708
mp 16641 16709 2351
mp 251 16710 2351
mp 248 16711 2351
mp 108 16637 16712
= 467 539
imp 16714 89
all 16715
imp 16716 89
= 16629 389
= 16631 389
imp 16719 1191
imp 16718 16720
imp 16717 16721
= 2055 1715
imp 16723 89
all 16724
imp 16725 89
+ 540 240
= 16727 686
+ 16659 127
= 16729 686
imp 16730 204
imp 16728 16731
imp 16726 16732
all 16733
= 1716 976
imp 16735 89
all 16736
imp 16737 89
+ 2802 389
= 16739 421
imp 16740 16675
imp 16738 16741
all 16742
all 16743
spec 16694 112 16705
spec 16744 17 16745
spec 16734 5 16746
spec 16722 1 16747
mp 245 16748 2351
mp 248 16749 2351
mp 251 16750 2351
mp 204 16713 16751
subst 2277 5 1 16752 3833
subst 2338 1 5 16753 3837
refl 14922
law 16755
subst 16633 5 1 16754 16756
= 1 16646
refl 250
law 16759
subst 16758 250 240 2351 16760
subst 4387 250 14922 16757 16761
subst 16630 240 14922 16762 2351
mp 16624 16628 16763
mp 4557 2351 16764
intro 16765
gen 16766
mp 16623 2351 16767
intro 16768
dne 16769
mp 37 2351 16770
intro 16771
gen 16772
mp 270 2351 16773
intro 16774
dne 16775
intro 16776
mp 283 2351 2351
intro 16778
intro 16779
mp 285 2351 16780
intro 16781
dne 16782
mp 283 16777 16783
intro 16784
mp 285 2351 15002
intro 16786
dne 16787
mp 278 16785 16788
intro 16789
mp 286 16790 2351
intro 16791
mp 271 2351 2351
intro 16793
intro 16794
mp 273 2351 16795
intro 16796
dne 16797
mp 271 16792 16798
intro 16799
mp 265 2351 2351
intro 16801
intro 16802
mp 273 2351 16803
intro 16804
dne 16805
mp 265 16800 16806
intro 16807
mp 274 16808 2351
intro 16809
intro 16810
gen 16811
gen 16812
gen 16813
gen 16814
mp 292 16621 16815
intro 16816
s 16629
+ 16818 1
= 16819 16629
imp 16820 89
all 16821
imp 16822 89
spec 181 247 2351
+ 16646 1
= 16825 16629
imp 16826 89
all 16827
imp 16828 89
= 16819 16646
imp 16830 89
all 16831
imp 16832 89
+ 7378 240
s 16834
+ 16835 1
* 539 17
+ 16837 127
= 16836 16838
imp 16839 89
all 16840
imp 16841 89
+ 16838 1
= 16843 5
imp 16844 89
all 16845
imp 16846 89
= 16836 5
imp 16848 89
all 16849
imp 16850 89
imp 16847 16851
imp 16842 16852
* 1715 127
+ 16854 389
s 16855
+ 16856 1
= 16857 17
imp 16858 89
all 16859
imp 16860 89
= 16857 5
imp 16862 89
all 16863
imp 16864 89
imp 108 16865
imp 16861 16866
all 16867
s 247
spec 125 16869 2351
spec 16868 250 16870
spec 16853 247 16871
+ 6842 241
+ 16873 1
= 16874 16646
imp 16875 89
all 16876
imp 16877 89
= 16819 16873
imp 16879 89
all 16880
imp 16881 89
+ 7378 539
= 16836 16883
imp 16884 89
all 16885
imp 16886 89
+ 16883 1
= 16888 5
imp 16889 89
all 16890
imp 16891 89
imp 16892 16851
imp 16887 16893
spec 16868 14958 16870
spec 16894 250 16895
+ 6842 238
+ 16897 1
= 16898 16873
imp 16899 89
all 16900
imp 16901 89
= 16819 16897
imp 16903 89
all 16904
imp 16905 89
+ 7378 241
= 16836 16907
imp 16908 89
all 16909
imp 16910 89
+ 16907 1
= 16912 5
imp 16913 89
all 16914
imp 16915 89
imp 16916 16851
imp 16911 16917
+ 246 261
spec 16868 16919 16870
spec 16918 14958 16920
= 16869 16919
= 16818 1
imp 16923 16851
spec 110 16869 2351
spec 16924 16919 16925
= 1 16897
addS 246 112
law 16928
refl 16919
law 16930
subst 16927 16919 16869 16929 16931
mp 16922 16926 16932
mp 16906 16921 16933
+ 6842 1
= 16935 6842
imp 16936 89
all 16937
imp 16938 89
+ 7378 1
= 16940 7378
imp 16941 89
all 16942
imp 16943 89
+ 7378 5
= 16912 16945
imp 16946 89
all 16947
imp 16948 89
imp 2374 16949
imp 16944 16950
+ 16854 1
= 16952 16854
imp 16953 89
all 16954
imp 16955 89
+ 16854 17
+ 16957 1
+ 16854 5
= 16958 16959
imp 16960 89
all 16961
imp 16962 89
imp 108 16963
imp 16956 16964
all 16965
+ 8411 1
= 16967 112
imp 16968 89
all 16969
imp 16970 89
+ 8411 17
+ 16972 1
= 16973 135
imp 16974 89
all 16975
imp 16976 89
imp 108 16977
imp 16971 16978
all 16979
all 16980
spec 144 246 2351
spec 16981 246 16982
spec 16966 261 16983
spec 16951 238 16984
spec 92 246 2351
mp 16939 16985 16986
mp 245 16987 2351
mp 16902 16934 16988
mp 16882 16896 16989
+ 1645 1
= 16991 16646
imp 16992 89
all 16993
imp 16994 89
= 16874 1645
imp 16996 89
all 16997
imp 16998 89
= 16888 16837
imp 17000 89
all 17001
imp 17002 89
+ 16837 1
= 17004 5
imp 17005 89
all 17006
imp 17007 89
imp 17008 16892
imp 17003 17009
+ 16854 1715
+ 17011 1
= 17012 17
imp 17013 89
all 17014
imp 17015 89
= 17012 5
imp 17017 89
all 17018
imp 17019 89
imp 108 17020
imp 17016 17021
all 17022
spec 125 14958 2351
spec 17023 249 17024
spec 17010 250 17025
* 241 168
+ 17027 1
= 17028 1645
imp 17029 89
all 17030
imp 17031 89
= 16874 17027
imp 17033 89
all 17034
imp 17035 89
* 539 261
= 16888 17037
imp 17038 89
all 17039
imp 17040 89
+ 17037 1
= 17042 5
imp 17043 89
all 17044
imp 17045 89
imp 17046 16892
imp 17041 17047
spec 17023 14954 17024
spec 17048 249 17049
= 14958 14954
= 16873 1
imp 17052 16892
spec 110 14958 2351
spec 17053 14954 17054
= 1 17027
mulS 238 5
law 17057
refl 14954
law 17059
subst 17056 14954 14958 17058 17060
mp 17051 17055 17061
mp 17036 17050 17062
= 17042 540
imp 17064 89
all 17065
imp 17066 89
imp 7214 17067
imp 7377 17068
= 1716 1715
imp 17070 89
all 17071
imp 17072 89
* 1715 17
+ 17074 1
= 17075 2802
imp 17076 89
all 17077
imp 17078 89
imp 108 17079
imp 17073 17080
all 17081
= 977 112
imp 17083 89
all 17084
imp 17085 89
* 976 17
+ 17087 1
= 17088 148
imp 17089 89
all 17090
imp 17091 89
imp 108 17092
imp 17086 17093
all 17094
all 17095
spec 157 238 2351
spec 17096 238 17097
spec 17082 6 17098
spec 17069 1 17099
mp 7373 17100 7412
mp 186 17101 2351
mp 17032 17063 17102
mp 16999 17026 17103
= 250 250
spec 16993 17 2351
mp 17105 17106 16760
intro 17107
mp 16995 17104 17108
mp 16878 16990 17109
mp 16833 16872 17110
= 250 247
= 16646 1
imp 17113 16847
spec 110 250 2351
spec 17114 247 17115
= 1 16629
refl 247
law 17118
subst 17117 247 240 2351 17119
subst 17113 240 247 17120 2351
mp 17112 17116 17121
mp 16829 17111 17122
mp 16823 16824 17123
intro 17124
mp 186 17125 15668
intro 17126
dne 17127
intro 17128
intro 17129
intro 17130
gen 17131
gen 17132
gen 17133
gen 17134
gen 17135
gen 17136
mp 260 16817 17137
intro 17138
imp 2338 89
spec 209 5 12415
imp 1199 1191
spec 206 5 2351
spec 17142 1 17143
mp 200 17144 2351
mp 204 17141 17145
spec 15271 1 15272
subst 2338 1 5 2351 3837
mp 104 17147 17148
mp 108 2351 17149
intro 17150
mp 17140 17146 17151
intro 17152
gen 17153
gen 17154
mp 237 17139 17155
intro 17156
imp 117 89
= 221 220
* 112 193
= 220 17160
= 17 112
imp 17161 17162
imp 1918 17163
= 17160 221
= 112 5
imp 17165 17166
imp 10045 17167
all 17168
spec 226 5 2351
spec 17169 17 17170
spec 17164 1 17171
imp 15099 1259
spec 206 17 2351
spec 17173 5 17174
mp 17158 17175 2351
mp 1270 17172 17176
* 112 6
= 1 17178
refl 220
law 17180
subst 17179 220 221 2351 17181
mp 17159 17177 17182
subst 2277 5 17 17183 3833
mp 37 2351 17184
intro 17185
= 17160 220
imp 17187 4557
imp 132 17188
* 127 193
= 17190 221
= 127 5
imp 17191 17192
imp 9074 17193
all 17194
spec 226 17 2351
spec 17195 5 17196
spec 17189 1 17197
mp 117 17198 2351
mp 222 17199 2351
mp 37 2351 17200
intro 17201
mp 17158 17186 17202
intro 17203
dne 17204
intro 17205
gen 17206
gen 17207
gen 17208
mp 230 17157 17209
intro 17210
= 14363 0
= 127 128
= 1 10750
refl 11575
law 17215
subst 17214 11575 112 11579 17216
subst 17213 0 1 3838 17217
subst 3848 113 17 2351 17218
intro 17219
= 14960 0
= 11238 0
imp 17222 191
spec 218 64 2351
spec 17223 1 17224
+ 5157 5
= 17226 1
= 1 15108
mulS 1 5
law 17229
refl 14363
law 17231
subst 17228 14363 14960 17230 17232
subst 17227 14363 0 2351 17233
mp 17221 17225 17234
mp 191 17220 17235
intro 17236
+ 17178 14363
+ 17178 0
= 17238 17239
+ 1 15108
= 17241 13169
= 15108 0
imp 17242 17243
+ 1 15113
= 17245 13
= 15113 5
imp 17246 17247
all 17248
spec 46 14363 2351
spec 17249 0 17250
spec 17244 17178 17251
* 127 168
+ 17253 15108
= 17254 1
* 113 6
* 8889 168
= 17257 1
* 17 6
* 112 168
= 17260 1
+ 17253 0
= 1 17262
add0 17178
law 17264
refl 17239
law 17266
subst 17263 17239 17178 17265 17267
= 1 17253
refl 17178
law 17270
subst 17269 17178 17259 2351 17271
subst 17261 17178 17239 17268 17272
* 1 168
= 17257 17274
refl 17256
law 17276
subst 17275 113 17 2351 17277
subst 17258 17259 17239 17273 17278
+ 11197 112
+ 64 17280
+ 1 17281
= 1 17257
* 9084 10732
+ 5 127
* 17285 13116
= 17286 1
+ 1 64
+ 17288 17280
+ 13396 1
+ 5 11238
= 17290 17291
spec 22 64 10513
spec 17292 17280 17293
* 1 10732
* 112 10732
+ 17295 17296
* 5 13116
* 127 13116
+ 17298 17299
= 17300 1
+ 17288 17296
+ 13396 17299
= 17303 17290
= 17299 1
+ 112 11197
spec 10967 11197 10968
+ 11409 148
* 127 51
+ 17309 146
= 17310 1
+ 112 148
+ 127 146
= 17313 128
refl 17312
law 17315
subst 17314 148 11197 11952 17316
= 17310 13706
spec 53 112 2351
refl 17308
law 17320
subst 17318 11409 112 17319 17321
subst 17311 17312 17306 17317 17322
* 127 356
+ 17309 11070
= 17324 17325
spec 13474 51 13475
spec 17326 5 17327
subst 17305 17308 17306 17323 17328
subst 17305 17306 17280 17307 17329
refl 17302
law 17331
subst 17304 17296 17280 17330 17332
+ 1 17299
= 17300 17334
= 17298 1
+ 52 64
+ 10564 5157
+ 1 5157
= 17338 17339
refl 17337
law 17341
subst 17340 52 1 10626 17342
spec 10633 5 10634
subst 17336 17337 17288 17343 17344
refl 17297
law 17346
subst 17335 17295 17288 17345 17347
subst 17301 17302 17289 17333 17348
* 17285 1
+ 59 11070
= 17350 17351
spec 79 112 10644
spec 17352 10732 17353
subst 17287 17297 17289 17349 17354
subst 17287 17289 17282 17294 17355
* 9084 6
* 17285 168
= 17358 17350
refl 17357
law 17360
subst 17359 6 10732 13153 17361
spec 10967 1 10968
subst 17275 113 9084 17363 17277
subst 17258 17357 17284 17362 17364
subst 17258 17284 17282 17356 17365
subst 17283 17256 17282 17366 17277
+ 17280 17288
+ 11220 127
+ 17369 13396
= 17370 1
+ 64 112
+ 1 17372
+ 11197 17373
+ 5157 127
+ 5 17375
+ 11220 17376
= 17377 1
+ 11197 17372
+ 1 17379
+ 11220 17375
+ 5 17381
= 17382 8
+ 11220 11238
+ 5157 12567
= 17384 17385
spec 13598 64 13599
spec 17386 112 17387
refl 17380
law 17389
subst 17383 17379 17281 17388 17390
spec 13598 1 13599
spec 12569 17372 17392
subst 17378 17380 17282 17391 17393
+ 112 17288
+ 11197 17395
+ 127 13396
+ 11220 17397
= 17398 12567
= 17397 1
+ 112 64
+ 1 17401
+ 127 5157
+ 5 17403
= 17404 8
spec 10967 64 10968
refl 17402
law 17407
subst 17405 17401 17372 17406 17408
spec 10989 64 10990
subst 17400 17402 17373 17409 17410
refl 17396
law 17412
subst 17399 17395 17373 17411 17413
+ 17369 1
+ 11220 128
= 17415 17416
+ 11335 5
+ 17418 1
= 17419 13594
all 17420
spec 23 11197 2351
spec 17421 112 17422
spec 17417 17288 17423
subst 17371 17396 17374 17414 17424
subst 17371 17374 17282 17394 17425
+ 17280 14363
+ 17369 15108
= 17428 17415
= 15108 1
= 15108 59
subst 17431 6 10732 13153 17232
subst 17430 17295 17288 17345 17432
refl 17427
law 17434
subst 17429 14363 17288 17433 17435
= 17254 17241
= 17253 1
= 17253 11070
subst 17439 6 10732 13153 17271
subst 17438 17296 17280 17330 17440
refl 17238
law 17442
subst 17437 17178 17280 17441 17443
subst 17255 17427 17368 17436 17444
subst 17255 17368 17282 17426 17445
subst 17255 17282 17256 17367 17446
subst 17255 17256 17239 17279 17447
mp 17240 17252 17448
mp 17212 17237 17449
mp 4557 2351 17450
intro 17451
gen 17452
mp 116 2351 17453
intro 17454
dne 17455
intro 17456
intro 17457
gen 17458
gen 17459
gen 17460
mp 227 17211 17461
intro 17462
+ 5 193
= 17464 0
= 193 0
imp 17465 17466
imp 217 17467
all 17468
= 13169 0
= 0 0
imp 17470 17471
ind 217
refl 0
law 17474
intro 17475
mp 17472 17473 17476
= 9 0
nz 8
law 17479
= 616 1
+ 17 6
= 1 17482
addS 5 1
law 17484
refl 17464
law 17486
subst 17483 17464 9 17485 17487
subst 17481 17464 0 2351 17488
mp 17478 17480 17489
intro 17490
dne 17491
intro 17492
intro 17493
gen 17494
mp 17469 17477 17495
gen 17496
mp 219 17463 17497
intro 17498
spec 7219 1 7220
spec 12191 5 17500
spec 8232 1 8233
mp 108 17502 2351
mp 187 17503 2351
mp 186 17501 17504
mp 204 17505 2351
mp 9324 9325 17506
intro 17507
dne 17508
intro 17509
intro 17510
gen 17511
gen 17512
mp 215 17499 17513
intro 17514
mp 192 14678 2351
spec 1910 1 2351
+ 238 5
= 17518 1
= 1 133
refl 135
law 17521
subst 17520 135 17 2351 17522
subst 4737 17 135 17523 4895
= 17518 128
+ 51 9084
+ 112 193
+ 127 6
= 1 17528
= 17528 1
+ 112 356
+ 127 10732
= 17532 1
+ 51 113
+ 51 8889
= 17535 356
refl 17534
law 17537
subst 17536 113 9084 17363 17538
+ 127 356
+ 51 128
= 17540 17541
spec 10979 51 10980
spec 17542 1 17543
subst 17533 17534 17526 17539 17544
= 17528 128
refl 17527
law 17547
subst 17546 193 356 13183 17548
subst 17530 17531 17526 17545 17549
subst 17529 17527 17526 17550 17548
+ 11364 1
+ 10713 5
= 17553 1
+ 10713 1
= 17555 17541
spec 12582 112 12583
spec 17556 1 17557
subst 17554 17534 17526 17539 17558
= 17518 13
refl 372
law 17561
subst 17560 261 11364 11589 17562
subst 17519 17552 17526 17559 17563
subst 17519 17526 17527 17551 17564
subst 17525 193 5 13917 17565
subst 17519 135 17 17524 17566
mp 1875 17517 17567
intro 17568
mp 1912 2351 17569
intro 17570
gen 17571
mp 196 17516 17572
intro 17573
dne 17574
mp 1878 2351 17575
intro 17576
= 112 113
= 1 11575
refl 13139
law 17580
subst 17579 13139 17 13544 17581
subst 17578 0 1 3838 17582
subst 3830 25 5 2351 17583
mp 37 2351 17584
intro 17585
dne 17586
mp 1878 2351 17587
intro 17588
mp 192 17577 17589
intro 17590
dne 17591
mp 1878 2351 17592
intro 17593
gen 17594
mp 107 2351 17595
intro 17596
dne 17597
intro 17598
intro 17599
gen 17600
gen 17601
mp 211 17515 17602
intro 17603
= 8 168
imp 17605 89
all 17606
imp 17607 89
imp 1121 17608
all 17609
imp 206 17610
all 17611
imp 97 89
imp 17613 15038
all 17614
ind 206
mp 97 2351 12197
intro 17617
dne 17618
intro 17619
gen 17620
mp 17615 17616 17621
= 25 261
imp 17623 89
all 17624
imp 17625 89
spec 175 1 2351
spec 174 17 17627
spec 17173 1 2351
= 239 6
imp 17630 89
all 17631
imp 17632 89
imp 1435 17633
spec 175 17 2351
spec 17634 1 17635
mp 121 17636 2351
subst 2364 193 5 13917 17637
mp 1878 2351 17638
intro 17639
mp 1199 17629 17640
mp 1191 17628 17641
subst 15095 193 5 13917 17642
mp 17626 2351 17643
intro 17644
gen 17645
mp 196 17516 17646
intro 17647
dne 17648
mp 17608 2351 17649
intro 17650
spec 97 6 2351
subst 15022 0 1 3838 17652
mp 17608 2351 17653
intro 17654
mp 192 17651 17655
intro 17656
dne 17657
intro 17658
gen 17659
intro 17660
gen 17661
mp 17612 17622 17662
mp 207 17604 17663
intro 17664
imp 17466 89
= 6 193
imp 17667 89
all 17668
imp 17669 89
imp 17666 17670
imp 198 17671
all 17672
imp 17471 89
= 0 193
imp 17675 89
all 17676
imp 17677 89
imp 17674 17678
ind 198
mp 17471 2351 17475
intro 17681
dne 17682
intro 17683
mp 17679 17680 17684
= 193 193
spec 17668 1 2351
refl 193
law 17688
mp 17686 17687 17689
intro 17690
intro 17691
intro 17692
gen 17693
mp 17673 17685 17694
mp 199 17665 17695
intro 17696
mp 186 17501 2351
spec 110 1 2351
spec 109 5 17699
subst 2277 5 1 2351 3833
mp 2338 17700 17701
mp 204 17698 17702
mp 9324 9325 17703
intro 17704
intro 17705
gen 17706
gen 17707
mp 190 17697 17708
intro 17709
nz 1
law 17711
= 17464 13137
+ 1 6
= 17714 13169
= 6 0
imp 17715 17716
+ 1 168
= 17718 13
= 168 5
imp 17719 17720
all 17721
spec 46 193 2351
spec 17722 0 17723
spec 17717 5 17724
= 17482 1
= 1 13139
refl 13137
law 17728
subst 17727 13137 5 13143 17729
subst 13115 5 13137 17730 2351
+ 17 10732
= 17732 1
+ 17 356
= 17734 13125
spec 10820 51 10821
spec 17735 1 17736
subst 17733 12053 13112 13123 17737
= 17482 25
subst 17739 193 356 13183 17487
subst 17726 12052 13112 17738 17740
subst 17726 13112 7 13158 17741
subst 17726 7 13137 17731 17742
mp 17713 17725 17743
mp 17466 17712 17744
mp 89 2351 17745
intro 17746
gen 17747
mp 179 2351 17748
intro 17749
dne 17750
intro 17751
gen 17752
mp 182 17710 17753
intro 17754
spec 15379 1 2351
+ 261 5
= 17757 193
= 1 135
refl 25
law 17760
subst 17759 25 5 2351 17761
subst 2277 5 25 17762 3833
= 17757 1
+ 51 42
s 25
s 135
= 1 17767
= 17767 1
+ 42 51
+ 5 112
+ 17771 51
= 17772 1
+ 1 13116
spec 12054 17 12056
+ 1 13134
+ 5 11571
= 17777 8
refl 17776
law 17779
subst 17778 13134 13116 13539 17780
+ 17771 1
= 17782 10818
spec 22 17 10513
spec 17783 51 17784
subst 17773 17776 17774 17781 17785
subst 17773 17774 17765 17775 17786
s 42
= 1 17772
+ 42 0
s 17790
+ 17771 0
s 17792
= 17793 193
add0 42
law 17795
refl 17791
law 17797
subst 17794 17790 42 17796 17798
addS 42 0
law 17800
subst 17773 17791 17788 17799 17801
refl 17770
law 17803
subst 17789 17770 17788 17802 17804
= 17767 193
spec 9085 1 9086
refl 17766
law 17808
subst 17806 25 42 17807 17809
subst 17769 17788 17770 17805 17810
subst 17769 17770 17765 17787 17811
subst 17768 17766 17765 17812 17809
+ 11364 5
= 17814 1
+ 51 135
= 17816 356
refl 13125
law 17818
subst 17817 25 42 17807 17819
= 17552 17534
spec 12582 17 12583
spec 17821 1 17822
subst 17815 13125 17765 17820 17823
= 17757 13
refl 169
law 17826
subst 17825 168 13116 13554 17827
subst 17764 13124 17765 17824 17828
subst 17764 17765 17766 17813 17829
subst 17758 25 5 17763 17830
mp 170 17756 17831
intro 17832
mp 15381 2351 17833
intro 17834
gen 17835
mp 107 2351 17836
intro 17837
dne 17838
intro 17839
gen 17840
gen 17841
mp 176 17755 17842
intro 17843
spec 130 1 2351
+ 113 5
= 17846 18
= 11287 113
= 8889 112
imp 17848 17849
= 8771 8
= 8770 5
imp 17851 17852
all 17853
spec 40 113 2351
spec 17854 17 17855
spec 17850 5 17856
+ 8889 17
= 17858 1
+ 1 17771
+ 133 5
= 1 17861
= 17861 1
+ 17 127
+ 17864 5
= 17865 1
+ 5 9084
spec 32 112 10836
+ 17 8889
= 17869 25
refl 10818
law 17871
subst 17870 113 9084 17363 17872
+ 17864 1
+ 17 128
= 17874 17875
spec 10471 112 10472
spec 17876 1 17877
subst 17866 10818 17867 17873 17878
subst 17866 17867 17860 17868 17879
= 17861 13
spec 10967 5 10968
refl 159
law 17883
subst 17881 135 17771 17882 17884
subst 17863 17782 17860 17880 17885
subst 17862 159 17860 17886 17884
+ 9084 5
+ 17285 17
= 17889 1
+ 1 135
+ 5 133
= 17892 8
refl 17891
law 17894
subst 17893 135 17771 17882 17895
+ 17285 1
= 17897 10988
spec 22 112 10513
spec 17898 5 17899
subst 17890 17891 17860 17896 17900
= 17858 42
refl 17846
law 17903
subst 17902 113 9084 17363 17904
subst 17859 17888 17860 17901 17905
subst 17859 17860 159 17887 17906
subst 17859 159 18 2351 17907
mp 17847 17857 17908
mp 114 17845 17909
intro 17910
mp 132 2351 17911
intro 17912
gen 17913
mp 162 2351 17914
intro 17915
dne 17916
intro 17917
gen 17918
gen 17919
gen 17920
mp 167 17844 17921
intro 17922
* 240 112
+ 17924 1
= 17925 146
imp 17926 89
all 17927
imp 17928 89
* 389 127
+ 17930 1
= 17931 17924
imp 17932 89
all 17933
imp 17934 89
+ 11197 11070
+ 17924 17936
= 17937 146
spec 17933 17936 2351
+ 11220 64
+ 17930 17940
= 17941 4623
= 1 10362
refl 1351
law 17944
subst 17943 1351 127 2351 17945
subst 4485 127 1351 17946 4621
* 10362 5
+ 11220 17948
+ 17930 17949
* 10362 1
= 17950 17951
= 1 8889
refl 113
law 17954
subst 17953 113 17 2351 17955
subst 4737 17 113 17956 4895
= 17950 1
+ 11197 11335
+ 6290 17959
+ 64 17960
* 1351 113
* 10362 8889
= 1 17963
= 17963 1
+ 5 240
* 17966 9084
+ 17 389
* 17968 17285
= 17969 1
+ 64 11197
+ 6290 11335
+ 17971 17972
+ 5157 11220
* 127 389
+ 5927 17975
+ 17974 17976
= 17977 1
+ 11197 17972
+ 64 17979
+ 11220 17976
+ 5157 17981
= 17982 11238
+ 11220 10441
+ 5927 12567
= 17984 17985
spec 13598 6290 13599
spec 17986 11335 17987
refl 17980
law 17989
subst 17983 17979 17960 17988 17990
+ 17974 1
= 17992 17385
spec 11355 11197 11356
spec 17993 17972 17994
subst 17978 17980 17961 17991 17995
* 5 9084
* 240 9084
+ 17997 17998
* 17 17285
* 389 17285
+ 18000 18001
= 18002 1
+ 17971 17998
+ 17974 18001
= 18005 17992
= 18001 1
+ 10729 17924
+ 5935 17930
= 18009 1
+ 6290 17924
+ 5927 17930
= 18012 10441
spec 5168 112 5169
refl 18011
law 18015
subst 18013 17924 11335 18014 18016
+ 1 17930
= 18009 18018
refl 18008
law 18020
subst 18019 10729 6290 11052 18021
subst 18010 18011 17972 18017 18022
* 389 8
+ 5935 5141
= 18024 18025
* 686 8
+ 5200 5140
= 18027 18028
all 18029
spec 74 240 2351
spec 18030 1 18031
spec 18026 112 18032
subst 18007 18008 17972 18023 18033
refl 18004
law 18035
subst 18006 17998 17972 18034 18036
+ 1 18001
= 18002 18038
= 18000 1
+ 59 11197
+ 69 11220
= 18042 13418
refl 18041
law 18044
subst 18043 59 64 12627 18045
spec 10581 1 10582
spec 72 112 18047
subst 18040 18041 17971 18046 18048
refl 17999
law 18050
subst 18039 17997 17971 18049 18051
subst 18003 18004 17973 18037 18052
* 17968 1
+ 70 5141
= 18054 18055
* 135 1
+ 1165 59
= 18057 18058
all 18059
spec 80 5 2351
spec 18060 240 18061
spec 18056 9084 18062
subst 17970 17999 17973 18053 18063
subst 17970 17973 17961 17996 18064
* 17966 113
* 17968 8889
= 18067 18054
refl 18066
law 18069
subst 18068 113 9084 17363 18070
* 1 8889
= 17963 18072
spec 10675 5 10676
refl 17962
law 18075
subst 18073 1351 17966 18074 18076
subst 17965 18066 17967 18071 18077
subst 17965 17967 17961 18065 18078
subst 17964 17962 17961 18079 18076
+ 6290 11197
+ 64 18081
+ 11335 18082
+ 5927 11220
+ 5157 18084
+ 17975 18085
= 18086 1
+ 11335 18081
+ 64 18088
+ 17975 18084
+ 5157 18090
= 18091 11238
= 18090 1
+ 11335 11197
+ 6290 18094
+ 17975 11220
+ 5927 18096
= 18097 10441
+ 17975 1
+ 1 17975
= 18099 18100
spec 15 11335 2351
spec 18101 11197 18102
refl 18095
law 18104
subst 18098 18094 17959 18103 18105
+ 17975 10441
+ 5927 18099
= 18107 18108
* 240 686
+ 18110 8
+ 18110 1
+ 5 18112
= 18111 18113
all 18114
spec 34 11335 2351
spec 18115 6290 18116
spec 18109 11197 18117
subst 18093 18095 17960 18106 18118
refl 18089
law 18120
subst 18092 18088 17960 18119 18121
+ 17975 11238
+ 5157 18099
= 18123 18124
spec 18115 64 18116
spec 18125 18081 18126
subst 18087 18089 17961 18122 18127
* 1351 1
+ 11197 18129
+ 11335 18130
+ 17975 17949
= 18132 18099
= 17949 1
+ 64 6290
+ 11197 18135
+ 5157 5927
+ 11220 18137
= 18138 1
+ 11197 6290
+ 64 18140
+ 11220 5927
+ 5157 18142
= 18143 11238
spec 13419 6290 13420
refl 18141
law 18146
subst 18144 18140 18081 18145 18147
spec 17386 6290 17387
subst 18139 18141 18082 18148 18149
= 17949 12567
= 17948 1
* 17966 1
* 17968 5
= 18154 1
+ 59 10729
+ 69 5935
= 18157 1
+ 64 10729
+ 5157 5935
= 18160 11238
refl 18159
law 18162
subst 18161 10729 6290 11052 18163
= 18157 11056
refl 18156
law 18166
subst 18165 59 64 12627 18167
subst 18158 18159 18135 18164 18168
spec 18056 1 18062
subst 18155 18156 18135 18169 18170
= 17948 64
refl 18129
law 18173
subst 18172 1351 17966 18074 18174
subst 18152 18153 18135 18171 18175
refl 18130
law 18177
subst 18151 18129 18135 18176 18178
subst 18134 18136 18082 18150 18179
refl 18131
law 18181
subst 18133 18130 18082 18180 18182
+ 1 17949
= 17950 18184
+ 17924 18130
refl 18186
law 18187
subst 18185 17924 11335 18014 18188
subst 17958 18131 18083 18183 18189
subst 17958 18083 17961 18128 18190
subst 17958 17961 17962 18080 18191
subst 17952 113 17 17957 18192
subst 17942 1351 127 17947 18193
mp 17938 17939 18194
intro 18195
mp 17935 2351 18196
intro 18197
gen 18198
mp 116 2351 18199
intro 18200
dne 18201
mp 17929 2351 18202
intro 18203
gen 18204
mp 131 2351 18205
intro 18206
dne 18207
intro 18208
intro 18209
gen 18210
gen 18211
gen 18212
gen 18213
mp 158 17923 18214
intro 18215
+ 1792 1
= 18217 133
imp 18218 89
all 18219
imp 18220 89
+ 389 127
+ 18222 1
= 18223 1792
imp 18224 89
all 18225
imp 18226 89
+ 1792 8
= 18228 133
spec 18225 8 2351
+ 18222 18
= 18231 9084
+ 10362 1
= 18231 18233
= 18231 1
+ 112 240
+ 5 18236
+ 1 18237
+ 1351 113
+ 10362 8889
= 1 18240
= 18240 1
+ 17966 9084
+ 17968 17285
= 18244 1
+ 1 18236
+ 5 18246
spec 32 18236 10836
+ 240 9084
+ 5 18249
+ 389 17285
+ 17 18251
= 18252 25
= 18251 1
+ 1 1792
+ 5 18222
= 18256 8
spec 10675 112 10676
refl 18255
law 18259
subst 18257 1792 18236 18258 18260
+ 389 8
+ 5 983
= 18262 18263
+ 686 8
+ 5 2968
= 18265 18266
all 18267
spec 34 240 2351
spec 18268 1 18269
spec 18264 112 18270
subst 18254 18255 18246 18261 18271
refl 18250
law 18273
subst 18253 18249 18246 18272 18274
+ 17968 1
+ 17 983
= 18276 18277
spec 10471 240 10472
spec 18278 9084 18279
subst 18245 18250 18247 18275 18280
subst 18245 18247 18238 18248 18281
+ 17966 113
+ 17968 8889
= 18284 18276
refl 18283
law 18286
subst 18285 113 9084 17363 18287
+ 1 8889
= 18240 18289
refl 18239
law 18291
subst 18290 1351 17966 18074 18292
subst 18242 18283 18243 18288 18293
subst 18242 18243 18238 18282 18294
subst 18241 18239 18238 18295 18292
+ 18236 13
+ 127 389
+ 18298 10522
= 18299 1
+ 1 17966
+ 112 18301
+ 5 17968
+ 127 18303
= 18304 1
+ 112 17966
+ 1 18306
+ 127 17968
+ 5 18308
= 18309 8
+ 127 25
= 18311 17875
spec 10979 5 10980
spec 18312 240 18313
refl 18307
law 18315
subst 18310 18306 18237 18314 18316
spec 10989 17966 10990
subst 18305 18307 18238 18317 18318
+ 240 13
+ 112 18320
+ 389 10522
+ 127 18322
= 18323 128
= 18322 1
+ 1 1351
+ 5 10362
= 18327 8
refl 18326
law 18329
subst 18328 1351 17966 18074 18330
spec 18264 5 18270
subst 18325 18326 18301 18331 18332
refl 18321
law 18334
subst 18324 18320 18301 18333 18335
+ 18298 1
+ 127 983
= 18337 18338
+ 1351 1
= 18340 10976
all 18341
spec 23 112 2351
spec 18342 240 18343
spec 18339 13 18344
subst 18300 18321 18302 18336 18345
subst 18300 18302 18238 18319 18346
+ 18236 8
+ 18298 18
= 18349 18337
refl 18348
law 18351
subst 18350 8 13 10778 18352
+ 1 18
= 18231 18354
refl 18228
law 18356
subst 18355 1792 18236 18258 18357
subst 18235 18348 18297 18353 18358
subst 18235 18297 18238 18347 18359
subst 18235 18238 18239 18296 18360
subst 18234 113 17 17957 18361
subst 18232 1351 127 17947 18362
mp 18229 18230 18363
intro 18364
mp 18227 2351 18365
intro 18366
gen 18367
mp 116 2351 18368
intro 18369
dne 18370
mp 18221 2351 18371
intro 18372
gen 18373
mp 131 2351 18374
intro 18375
dne 18376
intro 18377
intro 18378
gen 18379
gen 18380
gen 18381
gen 18382
mp 145 18216 18383
intro 18384
= 10987 17
spec 15294 8 2351
+ 240 18
= 18388 1
= 18388 13
= 1 8770
subst 18391 8889 112 2351 8896
subst 3905 112 8889 18392 3907
+ 1 17285
+ 8770 5
= 1 18395
= 18395 1
+ 9081 5
= 18398 1
+ 5 6492
spec 32 127 10836
+ 17 1351
= 18402 25
spec 10745 1 10746
refl 10988
law 18405
subst 18403 128 6492 18404 18406
+ 9081 1
+ 17 416
= 18408 18409
spec 10471 127 10472
spec 18410 1 18411
subst 18399 10988 18400 18407 18412
subst 18399 18400 18394 18401 18413
= 18395 13
spec 10745 5 10746
refl 11287
law 18417
subst 18415 8889 17285 18416 18418
subst 18397 17897 18394 18414 18419
subst 18396 11287 18394 18420 18418
+ 127 13
+ 240 10522
= 18423 1
+ 5 8770
= 18425 8
refl 18289
law 18427
subst 18426 8889 17285 18416 18428
all 18264
spec 34 127 2351
spec 18430 1 18431
spec 10978 5 18432
subst 18424 18289 18394 18429 18433
= 18388 416
refl 10987
law 18436
subst 18435 8 13 10778 18437
subst 18389 18422 18394 18434 18438
subst 18389 18394 11287 18421 18439
subst 18390 8889 112 18393 18440
subst 18389 113 17 17957 18441
mp 18386 18387 18442
intro 18443
mp 15296 2351 18444
intro 18445
gen 18446
mp 116 2351 18447
intro 18448
dne 18449
mp 10045 2351 18450
intro 18451
gen 18452
mp 116 2351 18453
intro 18454
dne 18455
intro 18456
intro 18457
gen 18458
gen 18459
gen 18460
mp 126 18385 18461
intro 18462
= 13137 1
spec 106 0 2351
= 13139 1
subst 18466 5 1 2351 13143
mp 18464 18465 18467
intro 18468
intro 18469
gen 18470
gen 18471
mp 111 18463 18472
intro 18473
= 13164 193
spec 100 51 2351
= 1 6
subst 18477 193 356 13183 17689
subst 13168 356 193 18478 13166
mp 18475 18476 18479
intro 18480
gen 18481
mp 103 18474 18482
intro 18483
spec 95 1 2351
spec 3 1 2351
mp 3 18485 18486
intro 18487
gen 18488
mp 98 18484 18489
intro 18490
= 13169 1
spec 90 0 2351
mp 18492 18493 13173
intro 18494
gen 18495
mp 93 18491 18496
intro 18497
* 69 193
* 17 221
= 18499 18500
imp 84 18501
all 18502
* 59 0
* 1 0
* 5 18505
= 18504 18506
ind 84
* 69 0
= 18509 1
* 5 0
* 17 0
= 18512 70
= 1 18511
mul0 1
law 18515
refl 18505
law 18517
subst 18514 18505 0 18516 18518
refl 18511
law 18520
subst 18513 0 18505 18519 18521
= 1 18512
mul0 5
law 18524
subst 18523 18511 0 18525 18521
subst 5052 18511 18506 18522 18526
mul0 59
law 18528
subst 18510 0 18506 18527 18529
mp 18507 18508 18530
* 1244 6
= 18532 1
+ 82 69
* 1244 5
+ 18535 1244
= 18536 1
+ 83 69
+ 13840 1244
= 18539 1
+ 59 5
* 17 18541
+ 69 17
* 112 18543
= 18544 1165
= 1 17259
mulS 5 1
law 18547
refl 221
law 18549
subst 18546 221 18541 18548 18550
refl 18542
law 18552
subst 18545 18541 221 18551 18553
= 1 18544
+ 69 1
* 112 18556
+ 13840 1165
= 18557 18558
spec 11423 59 11424
spec 18559 5 18560
subst 18555 18542 18538 18561 18553
subst 18540 18542 18500 18554 18562
= 18536 12921
refl 18534
law 18565
subst 18564 82 83 2351 18566
subst 18537 18538 18500 18563 18567
mulS 69 1
law 18569
subst 18533 18534 18500 18568 18570
intro 18571
gen 18572
mp 18503 18531 18573
gen 18574
gen 18575
mp 87 18498 18576
intro 18577
+ 112 17
* 18579 5
= 18580 1
* 1 18
* 5 18579
= 18583 1
+ 12535 64
+ 11197 5157
= 18586 1
+ 70 64
+ 148 5157
+ 148 1
= 18589 18590
spec 66 1 2351
spec 65 5 18592
refl 18588
law 18594
subst 18591 64 59 18593 18595
= 18586 17339
spec 65 17 18592
refl 18585
law 18599
subst 18597 12535 70 18598 18600
subst 18587 18588 77 18596 18601
* 5 113
+ 11197 59
= 18603 18604
spec 73 17 10618
spec 18605 5 18606
subst 18584 18585 77 18602 18607
* 18579 1
* 1 18579
= 18609 18610
spec 66 18 2351
spec 18611 1 18612
subst 18581 18582 77 18608 18613
gen 18614
gen 18615
gen 18616
mp 81 18578 18617
intro 18618
* 17 17464
+ 69 220
= 18620 18621
imp 72 18622
all 18623
* 5 13169
+ 59 18511
= 18625 18626
ind 72
* 17 13137
= 18629 1
= 69 1
+ 59 0
+ 69 0
= 18633 18556
refl 18632
law 18635
subst 18634 0 18511 18526 18636
= 1 18633
add0 59
law 18639
subst 18638 18632 59 18640 18636
subst 18631 18632 18626 18637 18641
= 18629 70
refl 18625
law 18644
subst 18643 13169 1 13173 18645
subst 18630 59 18626 18642 18646
mp 18627 18628 18647
* 112 17482
= 18649 1
* 17 9
* 112 616
= 18652 1
+ 68 17
* 112 18
+ 18655 112
= 18656 1
+ 71 17
+ 1244 148
+ 18659 112
= 18660 1
+ 70 17
+ 69 18662
+ 148 112
+ 1244 18664
+ 1244 1
= 18665 18666
mulS 17 1
law 18668
subst 17179 220 18662 18669 17181
refl 18663
law 18671
subst 18667 18662 220 18670 18672
+ 18659 1
+ 1244 18590
= 18674 18675
+ 4618 5
+ 18677 1
+ 4618 8
= 18678 18679
all 18680
spec 23 69 2351
spec 18681 70 18682
spec 18676 17 18683
subst 18661 18663 18621 18673 18684
= 18656 9084
refl 18654
law 18687
subst 18686 68 71 2351 18688
subst 18657 18658 18621 18685 18689
mulS 17 8
law 18691
subst 18653 18654 18621 18690 18692
= 18649 1165
refl 18620
law 18695
subst 18694 17464 9 17485 18696
subst 18650 18651 18621 18693 18697
intro 18698
gen 18699
mp 18624 18648 18700
gen 18701
gen 18702
mp 75 18619 18703
intro 18704
= 221 14701
imp 65 18706
all 18707
= 18505 48
ind 65
= 18511 1
* 0 5
= 1 18712
spec 49 1 2351
refl 48
law 18715
subst 18713 48 0 18714 18716
subst 18711 0 48 18717 18516
mp 18709 18710 18718
= 17259 1
= 18543 1
+ 64 5
= 1 8248
spec 62 1 2351
spec 61 5 18724
refl 14701
law 18726
subst 18723 14701 18722 18725 18727
= 18543 42
refl 18541
law 18730
subst 18729 59 64 2351 18731
subst 18721 18722 14701 18728 18732
subst 18720 18541 14701 18733 18548
intro 18734
gen 18735
mp 18708 18719 18736
gen 18737
mp 67 18705 18738
intro 18739
* 6 193
+ 221 193
= 18741 18742
imp 61 18743
all 18744
+ 18505 0
= 14842 18746
ind 61
= 14846 1
+ 18511 0
= 1 18750
add0 18505
law 18752
refl 18746
law 18754
subst 18751 18746 18505 18753 18755
subst 5052 18505 18746 18756 18519
subst 18749 0 18746 18757 14850
mp 18747 18748 18758
* 168 6
= 18760 1
+ 444 168
= 18762 1
+ 60 6
+ 69 5
+ 18765 168
= 18766 1
+ 60 5
s 18768
+ 18765 17
s 18770
= 18771 1
+ 18541 1
s 18773
+ 18543 5
s 18775
= 18776 1
+ 18541 193
+ 18543 6
= 18779 17714
refl 18778
law 18781
subst 18780 18541 221 18551 18782
= 1 18779
addS 18541 1
law 18785
subst 18784 18778 18774 18786 18782
subst 18777 18778 18742 18783 18787
= 18771 193
+ 18765 1
+ 18556 5
= 18790 18791
+ 1334 1
+ 18666 5
= 18793 18794
all 18795
spec 29 59 2351
spec 18796 1 18797
spec 18792 5 18798
refl 18769
law 18800
subst 18789 18768 18773 18799 18801
subst 18772 18774 18742 18788 18802
addS 60 5
law 18804
subst 18767 18769 18742 18803 18805
= 18762 17718
subst 18807 58 60 2351 14973
subst 18763 18764 18742 18806 18808
mulS 6 1
law 18810
subst 18761 14971 18742 18809 18811
intro 18812
gen 18813
mp 18745 18759 18814
gen 18815
mp 63 18740 18816
intro 18817
* 51 193
= 18819 193
imp 56 18820
all 18821
* 51 0
= 18823 0
ind 56
mul0 51
law 18826
mp 18824 18825 18827
* 51 6
= 18829 1
+ 55 51
+ 357 51
= 18832 1
+ 55 0
s 18834
+ 357 0
s 18836
= 18837 1
s 55
= 358 193
refl 18839
law 18841
subst 18840 55 1 2351 18842
= 18837 193
add0 55
law 18845
refl 18835
law 18847
subst 18844 18834 55 18846 18848
subst 18838 18839 193 18843 18849
addS 55 0
law 18851
subst 18833 18835 193 18850 18852
mulS 51 1
law 18854
subst 18830 18831 193 18853 18855
intro 18856
gen 18857
mp 18822 18828 18858
mp 57 18818 18859
intro 18860
= 10564 1
+ 18505 1
+ 18511 5
= 18864 1
= 18864 13
refl 18863
law 18867
subst 18866 18505 0 18516 18868
subst 18865 2 1 18486 18869
mulS 1 0
law 18871
subst 18862 18863 1 18870 18872
gen 18873
mp 54 18861 18874
intro 18875
* 0 193
= 18877 0
imp 49 18878
all 18879
* 0 0
= 18881 0
ind 49
mul0 0
law 18884
mp 18882 18883 18885
* 0 6
= 18887 1
+ 48 0
+ 18712 0
= 18890 1
add0 48
law 18892
subst 18891 48 0 2351 18893
mulS 0 1
law 18895
subst 18888 18889 0 18894 18896
intro 18897
gen 18898
mp 18880 18886 18899
mp 50 18876 18900
intro 18901
= 113 25
imp 18903 4557
= 128 8
imp 18905 17192
all 18906
spec 40 17 2351
spec 18907 5 18908
spec 18904 1 18909
= 135 1
= 17771 1
spec 14 5 13165
subst 18912 13 8 18913 2351
subst 18911 42 8 18914 17807
mp 36 18910 18915
intro 18916
gen 18917
gen 18918
gen 18919
mp 47 18902 18920
intro 18921
+ 17 193
= 18923 17464
imp 18924 37
imp 38 18925
all 18926
= 13137 13169
imp 18928 104
ind 38
subst 18466 13169 1 13173 2351
subst 6002 13137 1 18931 17730
intro 18932
mp 18929 18930 18933
= 17766 9
inj 25 8
law 18936
+ 112 6
= 18938 1
subst 18939 17464 9 17485 2351
= 1 18938
addS 17 1
law 18942
refl 18923
law 18944
subst 18941 18923 17766 18943 18945
subst 17769 18923 9 18940 18946
mp 18935 18937 18947
mp 36 2351 18948
intro 18949
intro 18950
gen 18951
mp 18927 18934 18952
gen 18953
gen 18954
mp 41 18922 18955
intro 18956
+ 112 18
= 18958 1
+ 18579 5
= 18960 1
+ 10522 1
+ 17 112
+ 18963 1
= 18964 11265
spec 10471 17 10472
spec 18965 1 18966
= 18960 13
spec 9085 5 9086
refl 19
law 18970
subst 18968 18 10522 18969 18971
subst 18961 18962 31 18967 18972
= 1 18960
+ 18579 1
= 18975 11264
spec 11289 5 11290
spec 18976 1 18977
subst 18974 19 20 18978 18971
subst 18959 19 31 18973 18979
gen 18980
gen 18981
gen 18982
mp 35 18957 18983
intro 18984
+ 17 13
+ 135 17
= 1 18987
spec 11289 1 11290
spec 10470 5 18989
refl 26
law 18991
subst 18988 26 18986 18990 18992
= 18958 113
refl 20
law 18995
subst 18994 8 13 10778 18996
subst 18959 18986 26 18993 18997
subst 18961 20 26 18998 18978
gen 18999
gen 19000
gen 19001
mp 30 18985 19002
intro 19003
+ 18 193
+ 17 17464
= 19005 19006
imp 21 19007
all 19008
+ 8 0
+ 5 13169
= 19010 19011
ind 21
+ 18 0
= 19014 1
= 18 25
= 1 13137
refl 13169
law 19018
subst 19017 13169 1 13173 19019
refl 8
law 19021
subst 19016 1 13169 19020 19022
add0 8
law 19024
subst 19015 8 19011 19023 19025
mp 19012 19013 19026
+ 18579 6
= 19028 1
s 19
s 18960
= 19031 1
s 20
s 18958
= 19034 1
+ 17 9
+ 112 616
= 19037 113
refl 19036
law 19039
subst 19038 9 17464 17488 19040
= 1 19037
addS 17 8
law 19043
subst 19042 19036 19033 19044 19040
subst 19035 19036 19006 19041 19045
= 19031 193
refl 19030
law 19048
subst 19047 19 20 2351 19049
subst 19032 19033 19006 19046 19050
addS 18 1
law 19052
subst 19029 19030 19006 19051 19053
intro 19054
gen 19055
mp 19009 19027 19056
gen 19057
gen 19058
mp 24 19004 19059
intro 19060
= 17464 13107
imp 14 19062
all 19063
= 13169 2
ind 14
+ 0 5
= 1 19067
refl 2
law 19069
subst 19068 2 1 18486 19070
subst 18464 1 2 19071 13173
mp 19065 19066 19072
s 13
= 1 13110
spec 11 1 2351
spec 10 5 19076
subst 19075 13107 19074 19077 13185
= 616 193
refl 9
law 19080
subst 19079 8 13 2351 19081
subst 17481 19074 13107 19078 19082
subst 17726 9 13107 19083 17485
intro 19084
gen 19085
mp 19064 19073 19086
gen 19087
mp 16 19061 19088
intro 19089
+ 6 193
s 17464
= 19091 19092
imp 10 19093
all 19094
+ 193 0
= 19096 13170
ind 10
+ 6 0
= 19099 1
subst 17667 1 13169 19020 17689
add0 193
law 19102
subst 19100 193 13170 19101 19103
mp 19097 19098 19104
+ 168 6
= 19106 1
s 7
s 13113
= 19109 1
s 9
s 616
= 19112 193
refl 19111
law 19114
subst 19113 9 17464 17488 19115
= 19109 193
refl 19108
law 19118
subst 19117 7 9 2351 19119
subst 19110 19111 19092 19116 19120
addS 6 1
law 19122
subst 19107 19108 19092 19121 19123
intro 19124
gen 19125
mp 19095 19105 19126
gen 19127
mp 12 19090 19128
intro 19129
+ 0 193
= 19131 193
imp 3 19132
all 19133
+ 0 0
= 19135 0
ind 3
mp 19136 19137 3840
+ 0 6
= 19139 1
s 2
s 19067
= 19142 193
refl 19141
law 19144
subst 19143 2 1 2351 19145
addS 0 1
law 19147
subst 19140 19141 193 19146 19148
intro 19149
gen 19150
mp 19134 19138 19151
mp 4 19130 19152"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n3) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n3 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n3 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n5) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((((n9 = n3) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((n9 = n3) → False) → (n11 = 0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n5) → False)) → False) → (n6 = n4)) → ((((∀ n7 : Nat, (((n5 + n7) = n3) → False)) → False) → (n6 = 0)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) ∧ ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = n3)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n3 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n3 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n4 = (n5 * n6)))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n5)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((((n9 = n3) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13))))))) ∧ (((n9 = n3) → False) → (n11 = 0))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → (((∃ n7 : Nat, (((Nat.succ n3) + n7) = n5)) → (n6 = n4)) ∧ ((∃ n7 : Nat, ((n5 + n7) = n3)) → (n6 = 0)))))))))))) :=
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
