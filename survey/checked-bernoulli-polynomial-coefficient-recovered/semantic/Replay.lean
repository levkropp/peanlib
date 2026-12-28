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
v n10
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n2
s 11
+ 12 2
v n6
* 1 14
s 15
= 13 16
imp 17 7
all 18
imp 19 7
v n7
* 2 16
+ 22 11
= 21 23
imp 24 7
all 25
imp 26 7
imp 27 7
imp 20 28
imp 29 7
v n1
s 31
+ 32 2
v n4
* 1 34
s 35
= 33 36
imp 37 7
all 38
imp 39 7
v n5
* 2 36
+ 42 31
= 41 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 40 48
imp 49 7
* 31 2
z
= 51 52
s 52
s 54
+ 55 2
* 54 31
s 57
= 56 58
imp 59 7
all 60
imp 61 7
* 2 58
+ 63 54
= 11 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
= 13 5
imp 72 7
all 73
imp 74 7
* 12 0
s 76
= 33 77
imp 78 7
all 79
imp 80 7
* 2 77
+ 82 31
= 34 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 81 88
imp 89 7
* 12 31
s 91
+ 92 2
s 12
* 94 0
s 95
= 93 96
imp 97 7
all 98
imp 99 7
* 2 96
+ 101 91
= 34 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 100 107
imp 108 7
imp 90 109
imp 75 110
all 111
all 112
s 41
+ 114 2
v n8
s 116
s 117
* 118 31
s 119
= 115 120
imp 121 7
all 122
imp 123 7
* 2 120
+ 125 41
= 11 126
imp 127 7
all 128
imp 129 7
imp 130 7
imp 124 131
imp 132 7
imp 133 7
imp 113 134
imp 135 7
imp 136 7
imp 71 137
imp 138 7
imp 139 7
all 140
imp 141 7
imp 142 7
all 143
imp 144 7
+ 54 2
= 146 58
imp 147 7
all 148
imp 149 7
+ 63 52
= 11 151
imp 152 7
all 153
imp 154 7
imp 155 7
imp 150 156
imp 157 7
s 34
+ 159 2
* 117 31
s 161
= 160 162
imp 163 7
all 164
imp 165 7
* 2 162
+ 167 34
= 11 168
imp 169 7
all 170
imp 171 7
imp 172 7
imp 166 173
imp 174 7
v n9
= 33 176
imp 177 7
all 178
imp 179 7
= 13 36
imp 181 7
all 182
imp 183 7
+ 42 11
= 41 185
imp 186 7
all 187
imp 188 7
imp 189 7
imp 184 190
imp 191 7
v n16
* 114 193
s 194
= 13 195
imp 196 7
all 197
imp 198 7
v n17
* 2 195
+ 201 11
= 200 202
imp 203 7
all 204
imp 205 7
imp 206 7
imp 199 207
imp 208 7
v n21
= 13 210
imp 211 7
all 212
imp 213 7
imp 214 110
all 215
all 216
s 14
+ 218 2
v n19
s 220
* 221 31
s 222
= 219 223
imp 224 7
all 225
imp 226 7
* 2 223
+ 228 14
= 11 229
imp 230 7
all 231
imp 232 7
imp 233 7
imp 227 234
imp 235 7
imp 236 7
imp 217 237
imp 238 7
imp 239 7
imp 71 240
imp 241 7
imp 242 7
all 243
imp 244 7
imp 245 7
all 246
imp 247 7
v n13
s 249
= 13 250
imp 251 7
all 252
imp 253 7
imp 254 110
all 255
all 256
v n11
s 258
s 259
* 260 31
s 261
= 115 262
imp 263 7
all 264
imp 265 7
* 2 262
+ 267 41
= 11 268
imp 269 7
all 270
imp 271 7
imp 272 7
imp 266 273
imp 274 7
imp 275 7
imp 257 276
imp 277 7
imp 278 7
imp 71 279
imp 280 7
imp 281 7
all 282
imp 283 7
imp 284 7
all 285
imp 286 7
= 11 52
= 31 52
imp 288 289
= 146 0
imp 291 7
all 292
imp 293 7
= 33 34
imp 295 7
all 296
imp 297 7
* 0 11
+ 299 2
= 300 34
imp 301 7
imp 298 302
imp 303 7
imp 304 7
all 305
imp 306 7
imp 294 307
imp 308 7
imp 290 309
imp 310 7
s 200
s 312
+ 313 2
= 314 176
imp 315 7
all 316
imp 317 7
= 2 52
imp 318 319
+ 176 2
= 321 312
imp 322 7
all 323
imp 324 7
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 13 332
imp 333 7
all 334
imp 335 7
imp 336 110
all 337
all 338
v n23
s 340
s 341
* 342 31
s 343
= 115 344
imp 345 7
all 346
imp 347 7
* 2 344
+ 349 41
= 11 350
imp 351 7
all 352
imp 353 7
imp 354 7
imp 348 355
imp 356 7
imp 357 7
imp 339 358
imp 359 7
imp 360 7
imp 71 361
imp 362 7
imp 363 7
all 364
imp 365 7
imp 366 7
all 367
imp 368 7
= 13 200
imp 370 7
all 371
imp 372 7
imp 373 110
all 374
all 375
v n15
s 377
* 378 31
s 379
= 160 380
imp 381 7
all 382
imp 383 7
* 2 380
+ 385 34
= 11 386
imp 387 7
all 388
imp 389 7
imp 390 7
imp 384 391
imp 392 7
imp 393 7
imp 376 394
imp 395 7
imp 396 7
imp 71 397
imp 398 7
imp 399 7
all 400
imp 401 7
imp 402 7
all 403
imp 404 7
= 13 116
imp 406 7
all 407
imp 408 7
imp 409 110
all 410
all 411
* 218 31
s 413
= 3 414
imp 415 7
all 416
imp 417 7
* 2 414
+ 419 0
= 11 420
imp 421 7
all 422
imp 423 7
imp 424 7
imp 418 425
imp 426 7
imp 427 7
imp 412 428
imp 429 7
imp 430 7
imp 71 431
imp 432 7
imp 433 7
all 434
imp 435 7
imp 436 7
all 437
imp 438 7
* 51 34
= 440 11
imp 441 7
imp 439 442
imp 443 7
imp 444 7
imp 405 445
imp 446 7
imp 447 7
imp 369 448
imp 449 7
imp 450 7
imp 330 451
imp 452 7
imp 453 7
all 454
imp 455 7
imp 456 7
all 457
imp 458 7
imp 459 7
all 460
imp 461 7
imp 462 7
all 463
imp 464 7
imp 325 465
imp 466 7
imp 320 467
imp 468 7
= 34 51
imp 470 7
imp 469 471
imp 472 7
imp 473 7
imp 311 474
imp 475 7
imp 476 7
imp 287 477
imp 478 7
imp 479 7
imp 248 480
imp 481 7
imp 482 7
all 483
imp 484 7
imp 485 7
all 486
imp 487 7
imp 488 7
all 489
imp 490 7
imp 491 7
all 492
imp 493 7
* 2 31
= 11 495
imp 496 7
imp 494 497
imp 498 7
imp 499 7
imp 209 500
imp 501 7
imp 502 7
all 503
imp 504 7
imp 505 7
all 506
imp 507 7
+ 11 31
s 509
+ 510 2
s 1
* 512 34
s 513
= 511 514
imp 515 7
all 516
imp 517 7
* 2 514
+ 519 509
= 41 520
imp 521 7
all 522
imp 523 7
imp 524 7
imp 518 525
imp 526 7
imp 527 7
imp 508 528
imp 529 7
imp 530 7
imp 192 531
imp 532 7
imp 533 7
all 534
imp 535 7
imp 536 7
all 537
imp 538 7
imp 180 539
all 540
imp 541 7
imp 175 542
imp 543 7
imp 544 7
imp 158 545
imp 546 7
imp 547 7
all 548
imp 549 7
imp 550 7
all 551
imp 552 7
= 3 162
imp 554 7
all 555
imp 556 7
+ 167 0
= 11 558
imp 559 7
all 560
imp 561 7
imp 562 7
imp 557 563
imp 564 7
v n14
* 114 566
s 567
= 13 568
imp 569 7
all 570
imp 571 7
* 2 568
+ 573 11
= 377 574
imp 575 7
all 576
imp 577 7
imp 578 7
imp 572 579
imp 580 7
imp 581 500
imp 582 7
imp 583 7
all 584
imp 585 7
imp 586 7
all 587
imp 588 7
imp 589 528
imp 590 7
imp 591 7
imp 192 592
imp 593 7
imp 594 7
all 595
imp 596 7
imp 597 7
all 598
imp 599 7
imp 180 600
all 601
imp 602 7
imp 565 603
imp 604 7
imp 605 7
imp 158 606
imp 607 7
imp 608 7
all 609
imp 610 7
imp 611 7
all 612
imp 613 7
+ 34 31
+ 11 2
+ 0 616
= 615 617
imp 618 7
imp 614 619
imp 620 7
imp 621 7
imp 553 622
imp 623 7
imp 624 7
imp 145 625
imp 626 7
imp 627 7
all 628
imp 629 7
imp 630 7
all 631
imp 632 7
imp 633 7
all 634
imp 635 7
imp 636 7
imp 53 637
imp 638 7
imp 50 639
imp 30 640
imp 10 641
all 642
all 643
all 644
s 21
* 646 0
s 647
= 219 648
imp 649 7
all 650
imp 651 7
* 2 648
+ 653 14
= 34 654
imp 655 7
all 656
imp 657 7
imp 658 7
imp 652 659
imp 660 7
* 646 31
s 662
= 115 663
imp 664 7
all 665
imp 666 7
* 2 663
+ 668 41
= 11 669
imp 670 7
all 671
imp 672 7
imp 673 7
imp 667 674
imp 675 7
imp 676 7
imp 661 677
imp 678 7
imp 679 7
imp 645 680
imp 681 7
imp 682 7
all 683
imp 684 7
imp 685 7
all 686
imp 687 7
imp 688 7
all 689
imp 690 7
imp 691 7
all 692
imp 693 7
imp 694 7
all 695
imp 696 7
imp 697 7
all 698
imp 699 7
all 700
s 326
= 3 702
imp 703 7
all 704
imp 705 7
imp 706 641
all 707
all 708
all 709
+ 117 2
s 176
* 712 0
s 713
= 711 714
imp 715 7
all 716
imp 717 7
* 2 714
+ 719 116
= 34 720
imp 721 7
all 722
imp 723 7
imp 724 7
imp 718 725
imp 726 7
+ 646 2
* 712 31
s 729
= 728 730
imp 731 7
all 732
imp 733 7
* 2 730
+ 735 21
= 11 736
imp 737 7
all 738
imp 739 7
imp 740 7
imp 734 741
imp 742 7
imp 743 7
imp 727 744
imp 745 7
imp 746 7
imp 710 747
imp 748 7
imp 749 7
all 750
imp 751 7
imp 752 7
all 753
imp 754 7
imp 755 7
all 756
imp 757 7
imp 758 7
all 759
imp 760 7
= 219 714
imp 762 7
all 763
imp 764 7
+ 719 14
= 34 766
imp 767 7
all 768
imp 769 7
imp 770 7
imp 765 771
imp 772 7
= 115 730
imp 774 7
all 775
imp 776 7
+ 735 41
= 11 778
imp 779 7
all 780
imp 781 7
imp 782 7
imp 777 783
imp 784 7
imp 785 7
imp 773 786
imp 787 7
imp 788 7
imp 710 789
imp 790 7
imp 791 7
all 792
imp 793 7
imp 794 7
all 795
imp 796 7
imp 797 7
all 798
imp 799 7
imp 800 7
all 801
imp 802 7
= 0 31
= 11 2
imp 805 7
imp 804 806
imp 807 7
imp 803 808
imp 761 809
all 810
all 811
all 812
all 813
all 814
= 3 646
imp 816 7
all 817
imp 818 7
* 1 4
s 820
= 13 821
imp 822 7
all 823
imp 824 7
* 2 821
+ 826 11
= 258 827
imp 828 7
all 829
imp 830 7
imp 831 7
imp 825 832
imp 833 7
* 1 116
s 835
= 33 836
imp 837 7
all 838
imp 839 7
* 2 836
+ 841 31
= 176 842
imp 843 7
all 844
imp 845 7
imp 846 7
imp 840 847
imp 848 7
* 114 328
s 850
= 13 851
imp 852 7
all 853
imp 854 7
* 2 851
+ 856 11
= 210 857
imp 858 7
all 859
imp 860 7
imp 861 7
imp 855 862
imp 863 7
imp 864 500
imp 865 7
imp 866 7
all 867
imp 868 7
imp 869 7
all 870
imp 871 7
imp 872 528
imp 873 7
imp 874 7
imp 192 875
imp 876 7
imp 877 7
all 878
imp 879 7
imp 880 7
all 881
imp 882 7
imp 180 883
all 884
imp 885 7
imp 175 886
imp 887 7
imp 888 7
imp 158 889
imp 890 7
imp 891 7
all 892
imp 893 7
imp 894 7
all 895
imp 896 7
v n18
* 114 898
s 899
= 13 900
imp 901 7
all 902
imp 903 7
* 2 900
+ 905 11
= 220 906
imp 907 7
all 908
imp 909 7
imp 910 7
imp 904 911
imp 912 7
imp 913 500
imp 914 7
imp 915 7
all 916
imp 917 7
imp 918 7
all 919
imp 920 7
imp 921 528
imp 922 7
imp 923 7
imp 192 924
imp 925 7
imp 926 7
all 927
imp 928 7
imp 929 7
all 930
imp 931 7
imp 180 932
all 933
imp 934 7
imp 565 935
imp 936 7
imp 937 7
imp 158 938
imp 939 7
imp 940 7
all 941
imp 942 7
imp 943 7
all 944
imp 945 7
imp 946 619
imp 947 7
imp 948 7
imp 897 949
imp 950 7
imp 951 7
imp 145 952
imp 953 7
imp 954 7
all 955
imp 956 7
imp 957 7
all 958
imp 959 7
imp 960 7
all 961
imp 962 7
imp 963 7
imp 53 964
imp 965 7
imp 849 966
imp 834 967
imp 819 968
all 969
all 970
all 971
+ 0 2
= 973 34
imp 974 7
all 975
imp 976 7
* 1 21
s 978
= 13 979
imp 980 7
all 981
imp 982 7
* 2 979
+ 984 11
= 116 985
imp 986 7
all 987
imp 988 7
imp 989 7
imp 983 990
imp 991 7
* 1 41
s 993
= 33 994
imp 995 7
all 996
imp 997 7
* 2 994
+ 999 31
= 14 1000
imp 1001 7
all 1002
imp 1003 7
imp 1004 7
imp 998 1005
imp 1006 7
imp 1007 694
imp 992 1008
imp 977 1009
imp 972 1010
all 1011
all 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
= 33 11
imp 1020 7
all 1021
imp 1022 7
+ 14 41
= 1024 21
= 13 326
imp 1026 7
all 1027
imp 1028 7
imp 1029 110
all 1030
all 1031
* 5 31
s 1033
= 728 1034
imp 1035 7
all 1036
imp 1037 7
* 2 1034
+ 1039 21
= 11 1040
imp 1041 7
all 1042
imp 1043 7
imp 1044 7
imp 1038 1045
imp 1046 7
imp 1047 7
imp 1032 1048
imp 1049 7
imp 1050 7
imp 71 1051
imp 1052 7
imp 1053 7
all 1054
imp 1055 7
imp 1056 7
all 1057
imp 1058 7
= 13 259
imp 1060 7
all 1061
imp 1062 7
imp 1063 110
all 1064
all 1065
s 712
* 1067 31
s 1068
= 219 1069
imp 1070 7
all 1071
imp 1072 7
* 2 1069
+ 1074 14
= 11 1075
imp 1076 7
all 1077
imp 1078 7
imp 1079 7
imp 1073 1080
imp 1081 7
imp 1082 7
imp 1066 1083
imp 1084 7
imp 1085 7
imp 71 1086
imp 1087 7
imp 1088 7
all 1089
imp 1090 7
imp 1091 7
all 1092
imp 1093 7
= 711 21
imp 1095 7
all 1096
imp 1097 7
imp 1098 288
+ 21 2
= 1100 116
imp 1101 7
all 1102
imp 1103 7
+ 4 0
= 1105 258
= 13 193
imp 1107 7
all 1108
imp 1109 7
imp 1110 110
all 1111
all 1112
s 566
* 1114 31
s 1115
= 115 1116
imp 1117 7
all 1118
imp 1119 7
* 2 1116
+ 1121 41
= 11 1122
imp 1123 7
all 1124
imp 1125 7
imp 1126 7
imp 1120 1127
imp 1128 7
imp 1129 7
imp 1113 1130
imp 1131 7
imp 1132 7
imp 71 1133
imp 1134 7
imp 1135 7
all 1136
imp 1137 7
imp 1138 7
all 1139
imp 1140 7
= 13 377
imp 1142 7
all 1143
imp 1144 7
imp 1145 110
all 1146
all 1147
* 250 31
s 1149
= 160 1150
imp 1151 7
all 1152
imp 1153 7
* 2 1150
+ 1155 34
= 11 1156
imp 1157 7
all 1158
imp 1159 7
imp 1160 7
imp 1154 1161
imp 1162 7
imp 1163 7
imp 1148 1164
imp 1165 7
imp 1166 7
imp 71 1167
imp 1168 7
imp 1169 7
all 1170
imp 1171 7
imp 1172 7
all 1173
imp 1174 7
* 51 14
= 1176 11
imp 1177 7
imp 439 1178
imp 1179 7
imp 1180 7
imp 1175 1181
imp 1182 7
imp 1183 7
imp 1141 1184
imp 1185 7
imp 1186 7
imp 1106 1187
imp 1188 7
imp 1189 7
all 1190
imp 1191 7
imp 1192 7
all 1193
imp 1194 7
imp 1195 7
all 1196
imp 1197 7
imp 1198 7
all 1199
imp 1200 7
imp 1104 1201
imp 1202 7
imp 1099 1203
imp 1204 7
+ 118 2
= 1206 21
imp 1207 7
all 1208
imp 1209 7
imp 1210 289
= 1100 117
imp 1212 7
all 1213
imp 1214 7
= 1105 259
s 193
= 13 1217
imp 1218 7
all 1219
imp 1220 7
imp 1221 110
all 1222
all 1223
s 1114
* 1225 31
s 1226
= 115 1227
imp 1228 7
all 1229
imp 1230 7
* 2 1227
+ 1232 41
= 11 1233
imp 1234 7
all 1235
imp 1236 7
imp 1237 7
imp 1231 1238
imp 1239 7
imp 1240 7
imp 1224 1241
imp 1242 7
imp 1243 7
imp 71 1244
imp 1245 7
imp 1246 7
all 1247
imp 1248 7
imp 1249 7
all 1250
imp 1251 7
* 51 41
= 1253 11
imp 1254 7
imp 439 1255
imp 1256 7
imp 1257 7
imp 1175 1258
imp 1259 7
imp 1260 7
imp 1252 1261
imp 1262 7
imp 1263 7
imp 1216 1264
imp 1265 7
imp 1266 7
all 1267
imp 1268 7
imp 1269 7
all 1270
imp 1271 7
imp 1272 7
all 1273
imp 1274 7
imp 1275 7
all 1276
imp 1277 7
imp 1215 1278
imp 1279 7
imp 1211 1280
imp 1281 7
= 219 1116
imp 1283 7
all 1284
imp 1285 7
+ 1121 14
= 11 1287
imp 1288 7
all 1289
imp 1290 7
imp 1291 7
imp 1286 1292
imp 1293 7
imp 1294 7
imp 1113 1295
imp 1296 7
imp 1297 7
imp 71 1298
imp 1299 7
imp 1300 7
all 1301
imp 1302 7
imp 1303 7
all 1304
imp 1305 7
= 13 378
imp 1307 7
all 1308
imp 1309 7
imp 1310 110
all 1311
all 1312
s 250
* 1314 31
s 1315
= 115 1316
imp 1317 7
all 1318
imp 1319 7
* 2 1316
+ 1321 41
= 11 1322
imp 1323 7
all 1324
imp 1325 7
imp 1326 7
imp 1320 1327
imp 1328 7
imp 1329 7
imp 1313 1330
imp 1331 7
imp 1332 7
imp 71 1333
imp 1334 7
imp 1335 7
all 1336
imp 1337 7
imp 1338 7
all 1339
imp 1340 7
s 702
+ 1342 2
= 1343 258
imp 1344 7
all 1345
imp 1346 7
imp 1347 319
+ 258 2
= 1349 702
imp 1350 7
all 1351
imp 1352 7
+ 566 0
= 1354 378
= 13 329
imp 1356 7
all 1357
imp 1358 7
imp 1359 110
all 1360
all 1361
s 898
s 1363
* 1364 31
s 1365
= 115 1366
imp 1367 7
all 1368
imp 1369 7
* 2 1366
+ 1371 41
= 11 1372
imp 1373 7
all 1374
imp 1375 7
imp 1376 7
imp 1370 1377
imp 1378 7
imp 1379 7
imp 1362 1380
imp 1381 7
imp 1382 7
imp 71 1383
imp 1384 7
imp 1385 7
all 1386
imp 1387 7
imp 1388 7
all 1389
imp 1390 7
= 13 220
imp 1392 7
all 1393
imp 1394 7
imp 1395 110
all 1396
all 1397
* 312 31
s 1399
= 160 1400
imp 1401 7
all 1402
imp 1403 7
* 2 1400
+ 1405 34
= 11 1406
imp 1407 7
all 1408
imp 1409 7
imp 1410 7
imp 1404 1411
imp 1412 7
imp 1413 7
imp 1398 1414
imp 1415 7
imp 1416 7
imp 71 1417
imp 1418 7
imp 1419 7
all 1420
imp 1421 7
imp 1422 7
all 1423
imp 1424 7
imp 1425 445
imp 1426 7
imp 1427 7
imp 1391 1428
imp 1429 7
imp 1430 7
imp 1355 1431
imp 1432 7
imp 1433 7
all 1434
imp 1435 7
imp 1436 7
all 1437
imp 1438 7
imp 1439 7
all 1440
imp 1441 7
imp 1442 7
all 1443
imp 1444 7
imp 1353 1445
imp 1446 7
imp 1348 1447
imp 1448 7
imp 1449 471
imp 1450 7
imp 1451 7
imp 311 1452
imp 1453 7
imp 1454 7
imp 1341 1455
imp 1456 7
imp 1457 7
imp 1306 1458
imp 1459 7
imp 1460 7
all 1461
imp 1462 7
imp 1463 7
all 1464
imp 1465 7
imp 1466 7
all 1467
imp 1468 7
imp 1469 7
all 1470
imp 1471 7
* 2 0
* 34 31
= 1473 1474
* 114 31
* 646 11
= 1476 1477
imp 1478 7
imp 1475 1479
imp 1480 7
imp 1481 7
imp 1472 1482
imp 1483 7
imp 1484 7
imp 1282 1485
imp 1486 7
imp 1487 7
imp 1205 1488
imp 1489 7
imp 1490 7
imp 1094 1491
imp 1492 7
imp 1493 7
imp 1059 1494
imp 1495 7
imp 1496 7
imp 1025 1497
imp 1498 7
imp 1499 7
all 1500
imp 1501 7
imp 1502 7
all 1503
imp 1504 7
imp 1505 7
all 1506
imp 1507 7
imp 1508 7
all 1509
imp 1510 7
imp 1511 7
all 1512
imp 1513 7
imp 1514 7
all 1515
imp 1516 7
imp 1023 1517
all 1518
all 1519
imp 1520 7
imp 1019 1521
imp 1522 7
imp 1523 7
imp 815 1524
imp 1525 7
imp 1526 7
imp 701 1527
imp 1528 7
= 3 200
imp 1530 7
all 1531
imp 1532 7
imp 1533 641
all 1534
all 1535
all 1536
* 12 176
s 1538
= 33 1539
imp 1540 7
all 1541
imp 1542 7
* 2 1539
+ 1544 31
= 4 1545
imp 1546 7
all 1547
imp 1548 7
imp 1549 7
imp 1543 1550
imp 1551 7
= 13 331
imp 1553 7
all 1554
imp 1555 7
imp 1556 110
all 1557
all 1558
* 341 31
s 1560
= 728 1561
imp 1562 7
all 1563
imp 1564 7
* 2 1561
+ 1566 21
= 11 1567
imp 1568 7
all 1569
imp 1570 7
imp 1571 7
imp 1565 1572
imp 1573 7
imp 1574 7
imp 1559 1575
imp 1576 7
imp 1577 7
imp 71 1578
imp 1579 7
imp 1580 7
all 1581
imp 1582 7
imp 1583 7
all 1584
imp 1585 7
= 0 52
imp 1587 288
= 146 34
imp 1589 7
all 1590
imp 1591 7
= 33 41
imp 1593 7
all 1594
imp 1595 7
* 34 0
+ 1597 2
= 1598 41
imp 1599 7
imp 1596 1600
imp 1601 7
imp 1602 7
all 1603
imp 1604 7
imp 1592 1605
imp 1606 7
imp 1588 1607
imp 1608 7
= 728 21
imp 1610 7
all 1611
imp 1612 7
imp 1613 289
= 1100 21
imp 1615 7
all 1616
imp 1617 7
= 1105 4
= 115 1150
imp 1620 7
all 1621
imp 1622 7
+ 1155 41
= 11 1624
imp 1625 7
all 1626
imp 1627 7
imp 1628 7
imp 1623 1629
imp 1630 7
imp 1631 7
imp 1148 1632
imp 1633 7
imp 1634 7
imp 71 1635
imp 1636 7
imp 1637 7
all 1638
imp 1639 7
imp 1640 7
all 1641
imp 1642 7
imp 1643 1261
imp 1644 7
imp 1645 7
imp 1619 1646
imp 1647 7
imp 1648 7
all 1649
imp 1650 7
imp 1651 7
all 1652
imp 1653 7
imp 1654 7
all 1655
imp 1656 7
imp 1657 7
all 1658
imp 1659 7
imp 1618 1660
imp 1661 7
imp 1614 1662
imp 1663 7
* 646 4
s 1665
= 33 1666
imp 1667 7
all 1668
imp 1669 7
* 2 1666
+ 1671 31
= 258 1672
imp 1673 7
all 1674
imp 1675 7
imp 1676 7
imp 1670 1677
imp 1678 7
* 11 31
* 1680 2
= 41 1681
imp 1682 7
imp 1679 1683
imp 1684 7
imp 1685 7
imp 1664 1686
imp 1687 7
imp 1688 7
imp 1609 1689
imp 1690 7
imp 1691 7
imp 1094 1692
imp 1693 7
imp 1694 7
imp 1586 1695
imp 1696 7
imp 1697 7
all 1698
imp 1699 7
imp 1700 7
all 1701
imp 1702 7
imp 1703 7
all 1704
imp 1705 7
imp 1706 7
all 1707
imp 1708 7
imp 1709 7
all 1710
imp 1711 7
imp 1552 1712
imp 1110 1713
all 1714
all 1715
* 12 21
s 1717
= 33 1718
imp 1719 7
all 1720
imp 1721 7
* 2 1718
+ 1723 31
= 116 1724
imp 1725 7
all 1726
imp 1727 7
imp 1728 7
imp 1722 1729
imp 1730 7
* 646 116
s 1732
= 33 1733
imp 1734 7
all 1735
imp 1736 7
* 2 1733
+ 1738 31
= 176 1739
imp 1740 7
all 1741
imp 1742 7
imp 1743 7
imp 1737 1744
imp 1745 7
imp 1746 1683
imp 1747 7
imp 1748 7
imp 1664 1749
imp 1750 7
imp 1751 7
imp 1609 1752
imp 1753 7
imp 1754 7
imp 1094 1755
imp 1756 7
imp 1757 7
imp 1586 1758
imp 1759 7
imp 1760 7
all 1761
imp 1762 7
imp 1763 7
all 1764
imp 1765 7
imp 1766 7
all 1767
imp 1768 7
imp 1769 7
all 1770
imp 1771 7
imp 1772 7
all 1773
imp 1774 7
imp 1731 1775
imp 1110 1776
all 1777
all 1778
= 13 898
imp 1780 7
all 1781
imp 1782 7
imp 1783 110
all 1784
all 1785
+ 378 2
* 1217 31
s 1788
= 1787 1789
imp 1790 7
all 1791
imp 1792 7
* 2 1789
+ 1794 377
= 11 1795
imp 1796 7
all 1797
imp 1798 7
imp 1799 7
imp 1793 1800
imp 1801 7
imp 1802 7
imp 1786 1803
imp 1804 7
imp 1805 7
imp 71 1806
imp 1807 7
imp 1808 7
all 1809
imp 1810 7
imp 1811 7
all 1812
imp 1813 7
= 973 200
imp 1815 7
all 1816
imp 1817 7
s 1476
= 160 1819
imp 1820 7
all 1821
imp 1822 7
* 2 1819
+ 1824 34
= 11 1825
imp 1826 7
all 1827
imp 1828 7
imp 1829 7
imp 1823 1830
imp 1831 7
= 33 14
imp 1833 7
all 1834
imp 1835 7
* 114 200
s 1837
= 13 1838
imp 1839 7
all 1840
imp 1841 7
* 2 1838
+ 1843 11
= 898 1844
imp 1845 7
all 1846
imp 1847 7
imp 1848 7
imp 1842 1849
imp 1850 7
+ 5 2
= 1852 41
imp 1853 7
all 1854
imp 1855 7
imp 1856 319
+ 41 2
= 1858 4
imp 1859 7
all 1860
imp 1861 7
+ 116 0
= 1863 249
= 115 1789
imp 1865 7
all 1866
imp 1867 7
+ 1794 41
= 11 1869
imp 1870 7
all 1871
imp 1872 7
imp 1873 7
imp 1868 1874
imp 1875 7
imp 1876 7
imp 1786 1877
imp 1878 7
imp 1879 7
imp 71 1880
imp 1881 7
imp 1882 7
all 1883
imp 1884 7
imp 1885 7
all 1886
imp 1887 7
= 13 249
imp 1889 7
all 1890
imp 1891 7
imp 1892 110
all 1893
all 1894
* 259 31
s 1896
= 160 1897
imp 1898 7
all 1899
imp 1900 7
* 2 1897
+ 1902 34
= 11 1903
imp 1904 7
all 1905
imp 1906 7
imp 1907 7
imp 1901 1908
imp 1909 7
imp 1910 7
imp 1895 1911
imp 1912 7
imp 1913 7
imp 71 1914
imp 1915 7
imp 1916 7
all 1917
imp 1918 7
imp 1919 7
all 1920
imp 1921 7
imp 1922 445
imp 1923 7
imp 1924 7
imp 1888 1925
imp 1926 7
imp 1927 7
imp 1864 1928
imp 1929 7
imp 1930 7
all 1931
imp 1932 7
imp 1933 7
all 1934
imp 1935 7
imp 1936 7
all 1937
imp 1938 7
imp 1939 7
all 1940
imp 1941 7
imp 1862 1942
imp 1943 7
imp 1857 1944
imp 1945 7
= 11 51
imp 1947 7
imp 1946 1948
imp 1949 7
imp 1950 7
imp 1851 1951
imp 1952 7
imp 1953 7
all 1954
imp 1955 7
imp 1956 7
all 1957
imp 1958 7
imp 1959 528
imp 1960 7
imp 1961 7
imp 192 1962
imp 1963 7
imp 1964 7
all 1965
imp 1966 7
imp 1967 7
all 1968
imp 1969 7
imp 1836 1970
all 1971
imp 1972 7
imp 1832 1973
imp 1974 7
imp 1975 7
imp 158 1976
imp 1977 7
imp 1978 7
all 1979
imp 1980 7
imp 1981 7
all 1982
imp 1983 7
= 3 1819
imp 1985 7
all 1986
imp 1987 7
+ 1824 0
= 11 1989
imp 1990 7
all 1991
imp 1992 7
imp 1993 7
imp 1988 1994
imp 1995 7
* 114 377
s 1997
= 13 1998
imp 1999 7
all 2000
imp 2001 7
* 2 1998
+ 2003 11
= 193 2004
imp 2005 7
all 2006
imp 2007 7
imp 2008 7
imp 2002 2009
imp 2010 7
imp 2011 1951
imp 2012 7
imp 2013 7
all 2014
imp 2015 7
imp 2016 7
all 2017
imp 2018 7
imp 2019 528
imp 2020 7
imp 2021 7
imp 192 2022
imp 2023 7
imp 2024 7
all 2025
imp 2026 7
imp 2027 7
all 2028
imp 2029 7
imp 1836 2030
all 2031
imp 2032 7
imp 1996 2033
imp 2034 7
imp 2035 7
imp 158 2036
imp 2037 7
imp 2038 7
all 2039
imp 2040 7
imp 2041 7
all 2042
imp 2043 7
* 11 377
+ 2 2045
= 31 2046
imp 2044 2047
imp 1984 2048
imp 1818 2049
all 2050
all 2051
all 2052
imp 2053 7
imp 1814 2054
imp 2055 7
imp 2056 7
imp 1779 2057
imp 2058 7
imp 2059 7
imp 1716 2060
imp 2061 7
imp 2062 7
imp 1537 2063
imp 2064 7
imp 2065 7
all 2066
imp 2067 7
imp 2068 7
all 2069
imp 2070 7
imp 2071 7
all 2072
imp 2073 7
imp 2074 7
all 2075
imp 2076 7
* 159 21
s 2078
= 13 2079
imp 2080 7
all 2081
imp 2082 7
* 2 2079
+ 2084 11
= 116 2085
imp 2086 7
all 2087
imp 2088 7
imp 2089 7
imp 2083 2090
imp 2091 7
* 159 41
s 2093
= 33 2094
imp 2095 7
all 2096
imp 2097 7
* 2 2094
+ 2099 31
= 14 2100
imp 2101 7
all 2102
imp 2103 7
imp 2104 7
imp 2098 2105
imp 2106 7
+ 2 2
= 34 2108
imp 2109 7
all 2110
imp 2111 7
= 11 31
imp 2112 2113
imp 2112 7
imp 2115 805
imp 2116 7
imp 2114 2117
imp 2118 7
imp 2119 7
imp 2107 2120
imp 2121 7
imp 2122 7
imp 2092 2123
imp 2124 7
imp 2125 7
all 2126
imp 2127 7
imp 2128 7
all 2129
imp 2130 7
imp 1552 2131
imp 1029 2132
all 2133
all 2134
= 13 2094
imp 2136 7
all 2137
imp 2138 7
+ 2099 11
= 14 2140
imp 2141 7
all 2142
imp 2143 7
imp 2144 7
imp 2139 2145
imp 2146 7
= 33 2079
imp 2148 7
all 2149
imp 2150 7
+ 2084 31
= 116 2152
imp 2153 7
all 2154
imp 2155 7
imp 2156 7
imp 2151 2157
imp 2158 7
imp 2159 2120
imp 2160 7
imp 2161 7
imp 2147 2162
imp 2163 7
imp 2164 7
all 2165
imp 2166 7
imp 2167 7
all 2168
imp 2169 7
imp 1731 2170
imp 1029 2171
all 2172
all 2173
= 973 249
imp 2175 7
all 2176
imp 2177 7
= 11 54
+ 2 258
= 31 2180
imp 2179 2181
imp 2179 7
= 31 2
imp 2183 2184
imp 2185 7
imp 2182 2186
imp 2187 7
imp 2044 2188
imp 1984 2189
imp 2178 2190
all 2191
all 2192
all 2193
imp 2194 7
imp 2174 2195
imp 2196 7
imp 2197 7
imp 2135 2198
imp 2199 7
imp 2200 7
imp 2077 2201
imp 2202 7
imp 2203 7
all 2204
imp 2205 7
imp 2206 7
all 2207
imp 2208 7
imp 2209 7
all 2210
imp 2211 7
imp 2212 7
all 2213
imp 2214 7
imp 2215 7
all 2216
imp 2217 7
imp 2218 7
all 2219
imp 2220 7
imp 2221 7
all 2222
imp 2223 7
imp 2224 7
all 2225
imp 2226 7
imp 2227 7
all 2228
imp 2229 7
all 2230
+ 31 2
= 11 2232
= 115 34
imp 2234 7
all 2235
imp 2236 7
imp 2237 289
+ 34 2
= 2239 41
imp 2240 7
all 2241
imp 2242 7
+ 21 0
= 2244 116
= 115 1897
imp 2246 7
all 2247
imp 2248 7
+ 1902 41
= 11 2250
imp 2251 7
all 2252
imp 2253 7
imp 2254 7
imp 2249 2255
imp 2256 7
imp 2257 7
imp 1895 2258
imp 2259 7
imp 2260 7
imp 71 2261
imp 2262 7
imp 2263 7
all 2264
imp 2265 7
imp 2266 7
all 2267
imp 2268 7
= 160 1034
imp 2270 7
all 2271
imp 2272 7
+ 1039 34
= 11 2274
imp 2275 7
all 2276
imp 2277 7
imp 2278 7
imp 2273 2279
imp 2280 7
imp 2281 7
imp 1032 2282
imp 2283 7
imp 2284 7
imp 71 2285
imp 2286 7
imp 2287 7
all 2288
imp 2289 7
imp 2290 7
all 2291
imp 2292 7
imp 2293 1258
imp 2294 7
imp 2295 7
imp 2269 2296
imp 2297 7
imp 2298 7
imp 2245 2299
imp 2300 7
imp 2301 7
all 2302
imp 2303 7
imp 2304 7
all 2305
imp 2306 7
imp 2307 7
all 2308
imp 2309 7
imp 2310 7
all 2311
imp 2312 7
imp 2243 2313
imp 2314 7
imp 2238 2315
imp 2316 7
= 115 0
imp 2318 7
all 2319
imp 2320 7
imp 2321 319
= 973 41
imp 2323 7
all 2324
imp 2325 7
+ 14 0
= 2327 116
= 13 258
imp 2329 7
all 2330
imp 2331 7
imp 2332 110
all 2333
all 2334
= 160 730
imp 2336 7
all 2337
imp 2338 7
+ 735 34
= 11 2340
imp 2341 7
all 2342
imp 2343 7
imp 2344 7
imp 2339 2345
imp 2346 7
imp 2347 7
imp 2335 2348
imp 2349 7
imp 2350 7
imp 71 2351
imp 2352 7
imp 2353 7
all 2354
imp 2355 7
imp 2356 7
all 2357
imp 2358 7
imp 2359 445
imp 2360 7
imp 2361 7
imp 2269 2362
imp 2363 7
imp 2364 7
imp 2328 2365
imp 2366 7
imp 2367 7
all 2368
imp 2369 7
imp 2370 7
all 2371
imp 2372 7
imp 2373 7
all 2374
imp 2375 7
imp 2376 7
all 2377
imp 2378 7
imp 2326 2379
imp 2380 7
imp 2322 2381
imp 2382 7
imp 2383 2184
imp 2317 2384
all 2385
all 2386
imp 2233 2387
all 2388
all 2389
all 2390
* 159 14
s 2392
= 13 2393
imp 2394 7
all 2395
imp 2396 7
* 2 2393
+ 2398 11
= 21 2399
imp 2400 7
all 2401
imp 2402 7
imp 2403 7
imp 2397 2404
imp 2405 7
imp 2237 319
imp 2293 445
imp 2408 7
imp 2409 7
imp 2269 2410
imp 2411 7
imp 2412 7
imp 2245 2413
imp 2414 7
imp 2415 7
all 2416
imp 2417 7
imp 2418 7
all 2419
imp 2420 7
imp 2421 7
all 2422
imp 2423 7
imp 2424 7
all 2425
imp 2426 7
imp 2243 2427
imp 2428 7
imp 2407 2429
imp 2430 7
imp 2431 1948
imp 2432 7
imp 2433 7
imp 2406 2434
imp 2435 7
imp 2436 7
all 2437
imp 2438 7
imp 2439 7
all 2440
imp 2441 7
* 159 31
s 2443
= 3 2444
imp 2445 7
all 2446
imp 2447 7
* 2 2444
+ 2449 0
= 11 2450
imp 2451 7
all 2452
imp 2453 7
imp 2454 7
imp 2448 2455
imp 2456 7
= 11 116
* 114 249
s 2459
= 13 2460
imp 2461 7
all 2462
imp 2463 7
* 2 2460
+ 2465 11
= 566 2466
imp 2467 7
all 2468
imp 2469 7
imp 2470 7
imp 2464 2471
imp 2472 7
+ 702 2
= 2474 41
imp 2475 7
all 2476
imp 2477 7
imp 2478 319
= 1858 326
imp 2480 7
all 2481
imp 2482 7
= 1863 377
= 13 328
imp 2485 7
all 2486
imp 2487 7
imp 2488 110
all 2489
all 2490
* 1363 31
s 2492
= 115 2493
imp 2494 7
all 2495
imp 2496 7
* 2 2493
+ 2498 41
= 11 2499
imp 2500 7
all 2501
imp 2502 7
imp 2503 7
imp 2497 2504
imp 2505 7
imp 2506 7
imp 2491 2507
imp 2508 7
imp 2509 7
imp 71 2510
imp 2511 7
imp 2512 7
all 2513
imp 2514 7
imp 2515 7
all 2516
imp 2517 7
imp 2518 1925
imp 2519 7
imp 2520 7
imp 2484 2521
imp 2522 7
imp 2523 7
all 2524
imp 2525 7
imp 2526 7
all 2527
imp 2528 7
imp 2529 7
all 2530
imp 2531 7
imp 2532 7
all 2533
imp 2534 7
imp 2483 2535
imp 2536 7
imp 2479 2537
imp 2538 7
imp 2539 1948
imp 2540 7
imp 2541 7
imp 2473 2542
imp 2543 7
imp 2544 7
all 2545
imp 2546 7
imp 2547 7
all 2548
imp 2549 7
imp 2458 2550
imp 2458 7
imp 2552 319
imp 2553 7
imp 2551 2554
imp 2555 7
imp 2556 528
imp 2557 7
imp 2558 7
imp 192 2559
imp 2560 7
imp 2561 7
all 2562
imp 2563 7
imp 2564 7
all 2565
imp 2566 7
imp 1596 2567
all 2568
imp 2569 7
imp 2457 2570
imp 2571 7
imp 2572 7
imp 158 2573
imp 2574 7
imp 2575 7
all 2576
imp 2577 7
imp 2578 7
all 2579
imp 2580 7
= 160 11
imp 2582 7
all 2583
imp 2584 7
= 2 11
imp 2585 2586
= 616 34
imp 2588 7
all 2589
imp 2590 7
imp 2591 319
imp 2592 7
imp 2587 2593
imp 2594 7
imp 2581 2595
all 2596
all 2597
imp 2442 2598
all 2599
all 2600
all 2601
all 2602
all 2603
= 11 21
* 114 326
s 2606
= 13 2607
imp 2608 7
all 2609
imp 2610 7
* 2 2607
+ 2612 11
= 249 2613
imp 2614 7
all 2615
imp 2616 7
imp 2617 7
imp 2611 2618
imp 2619 7
+ 259 2
= 2621 41
imp 2622 7
all 2623
imp 2624 7
imp 2625 319
= 1858 258
imp 2627 7
all 2628
imp 2629 7
= 1863 566
= 115 1400
imp 2632 7
all 2633
imp 2634 7
+ 1405 41
= 11 2636
imp 2637 7
all 2638
imp 2639 7
imp 2640 7
imp 2635 2641
imp 2642 7
imp 2643 7
imp 1398 2644
imp 2645 7
imp 2646 7
imp 71 2647
imp 2648 7
imp 2649 7
all 2650
imp 2651 7
imp 2652 7
all 2653
imp 2654 7
imp 2655 1925
imp 2656 7
imp 2657 7
imp 2631 2658
imp 2659 7
imp 2660 7
all 2661
imp 2662 7
imp 2663 7
all 2664
imp 2665 7
imp 2666 7
all 2667
imp 2668 7
imp 2669 7
all 2670
imp 2671 7
imp 2630 2672
imp 2673 7
imp 2626 2674
imp 2675 7
imp 2676 1948
imp 2677 7
imp 2678 7
imp 2620 2679
imp 2680 7
imp 2681 7
all 2682
imp 2683 7
imp 2684 7
all 2685
imp 2686 7
imp 2605 2687
imp 2605 7
imp 2689 319
imp 2690 7
imp 2688 2691
imp 2692 7
imp 2693 528
imp 2694 7
imp 2695 7
imp 192 2696
imp 2697 7
imp 2698 7
all 2699
imp 2700 7
imp 2701 7
all 2702
imp 2703 7
imp 1596 2704
all 2705
imp 2706 7
imp 2457 2707
imp 2708 7
imp 2709 7
imp 158 2710
imp 2711 7
imp 2712 7
all 2713
imp 2714 7
imp 2715 7
all 2716
imp 2717 7
imp 2718 7
all 2719
imp 2720 7
all 2721
all 2722
all 2723
all 2724
all 2725
= 3 312
imp 2727 7
all 2728
imp 2729 7
imp 2730 641
all 2731
all 2732
all 2733
= 728 344
imp 2735 7
all 2736
imp 2737 7
+ 349 21
= 11 2739
imp 2740 7
all 2741
imp 2742 7
imp 2743 7
imp 2738 2744
imp 2745 7
imp 2746 7
imp 339 2747
imp 2748 7
imp 2749 7
imp 71 2750
imp 2751 7
imp 2752 7
all 2753
imp 2754 7
imp 2755 7
all 2756
imp 2757 7
imp 2758 1695
imp 2759 7
imp 2760 7
all 2761
imp 2762 7
imp 2763 7
all 2764
imp 2765 7
imp 2766 7
all 2767
imp 2768 7
imp 2769 7
all 2770
imp 2771 7
imp 2772 7
all 2773
imp 2774 7
imp 1552 2775
imp 1221 2776
all 2777
all 2778
imp 2758 1758
imp 2780 7
imp 2781 7
all 2782
imp 2783 7
imp 2784 7
all 2785
imp 2786 7
imp 2787 7
all 2788
imp 2789 7
imp 2790 7
all 2791
imp 2792 7
imp 2793 7
all 2794
imp 2795 7
imp 1731 2796
imp 1221 2797
all 2798
all 2799
= 13 1363
imp 2801 7
all 2802
imp 2803 7
imp 2804 110
all 2805
all 2806
s 1217
* 2808 31
s 2809
= 1787 2810
imp 2811 7
all 2812
imp 2813 7
* 2 2810
+ 2815 377
= 11 2816
imp 2817 7
all 2818
imp 2819 7
imp 2820 7
imp 2814 2821
imp 2822 7
imp 2823 7
imp 2807 2824
imp 2825 7
imp 2826 7
imp 71 2827
imp 2828 7
imp 2829 7
all 2830
imp 2831 7
imp 2832 7
all 2833
imp 2834 7
= 973 312
imp 2836 7
all 2837
imp 2838 7
imp 2839 2049
all 2840
all 2841
all 2842
imp 2843 7
imp 2835 2844
imp 2845 7
imp 2846 7
imp 2800 2847
imp 2848 7
imp 2849 7
imp 2779 2850
imp 2851 7
imp 2852 7
imp 2734 2853
imp 2854 7
imp 2855 7
all 2856
imp 2857 7
imp 2858 7
all 2859
imp 2860 7
imp 2861 7
all 2862
imp 2863 7
imp 2864 7
all 2865
imp 2866 7
= 13 702
imp 2868 7
all 2869
imp 2870 7
imp 2871 2132
all 2872
all 2873
imp 2871 2171
all 2875
all 2876
= 973 250
imp 2878 7
all 2879
imp 2880 7
imp 2881 2190
all 2882
all 2883
all 2884
imp 2885 7
imp 2877 2886
imp 2887 7
imp 2888 7
imp 2874 2889
imp 2890 7
imp 2891 7
imp 2867 2892
imp 2893 7
imp 2894 7
all 2895
imp 2896 7
imp 2897 7
all 2898
imp 2899 7
imp 2900 7
all 2901
imp 2902 7
imp 2903 7
all 2904
imp 2905 7
+ 14 2
= 2907 326
imp 2908 7
all 2909
imp 2910 7
+ 41 34
= 2912 258
imp 2911 2913
= 2474 14
imp 2915 7
all 2916
imp 2917 7
= 34 259
imp 2918 2919
imp 2920 7
imp 2914 2921
imp 2922 7
* 646 258
s 2924
= 13 2925
imp 2926 7
all 2927
imp 2928 7
* 2 2925
+ 2930 11
= 326 2931
imp 2932 7
all 2933
imp 2934 7
imp 2935 7
imp 2929 2936
imp 2937 7
+ 1114 2
= 2939 21
imp 2940 7
all 2941
imp 2942 7
imp 2943 319
= 1100 566
imp 2945 7
all 2946
imp 2947 7
= 1105 200
v n22
= 13 2950
imp 2951 7
all 2952
imp 2953 7
imp 2954 110
all 2955
all 2956
* 329 31
s 2958
= 115 2959
imp 2960 7
all 2961
imp 2962 7
* 2 2959
+ 2964 41
= 11 2965
imp 2966 7
all 2967
imp 2968 7
imp 2969 7
imp 2963 2970
imp 2971 7
imp 2972 7
imp 2957 2973
imp 2974 7
imp 2975 7
imp 71 2976
imp 2977 7
imp 2978 7
all 2979
imp 2980 7
imp 2981 7
all 2982
imp 2983 7
imp 1175 445
imp 2985 7
imp 2986 7
imp 2984 2987
imp 2988 7
imp 2989 7
imp 2949 2990
imp 2991 7
imp 2992 7
all 2993
imp 2994 7
imp 2995 7
all 2996
imp 2997 7
imp 2998 7
all 2999
imp 3000 7
imp 3001 7
all 3002
imp 3003 7
imp 2948 3004
imp 3005 7
imp 2944 3006
imp 3007 7
= 41 51
imp 3009 7
imp 3008 3010
imp 3011 7
imp 3012 7
imp 2938 3013
imp 3014 7
imp 3015 7
all 3016
imp 3017 7
imp 3018 7
all 3019
imp 3020 7
* 646 176
s 3022
= 13 3023
imp 3024 7
all 3025
imp 3026 7
* 2 3023
+ 3028 11
= 4 3029
imp 3030 7
all 3031
imp 3032 7
imp 3033 7
imp 3027 3034
imp 3035 7
imp 3008 471
imp 3037 7
imp 3038 7
imp 3036 3039
imp 3040 7
imp 3041 7
all 3042
imp 3043 7
imp 3044 7
all 3045
imp 3046 7
= 160 1227
imp 3048 7
all 3049
imp 3050 7
+ 1232 34
= 11 3052
imp 3053 7
all 3054
imp 3055 7
imp 3056 7
imp 3051 3057
imp 3058 7
= 33 378
imp 3060 7
all 3061
imp 3062 7
= 11 176
+ 221 2
= 3065 41
imp 3066 7
all 3067
imp 3068 7
imp 3069 319
= 1858 220
imp 3071 7
all 3072
imp 3073 7
= 1863 2950
v n27
= 13 3076
imp 3077 7
all 3078
imp 3079 7
imp 3080 110
all 3081
all 3082
* 332 31
s 3084
= 115 3085
imp 3086 7
all 3087
imp 3088 7
* 2 3085
+ 3090 41
= 11 3091
imp 3092 7
all 3093
imp 3094 7
imp 3095 7
imp 3089 3096
imp 3097 7
imp 3098 7
imp 3083 3099
imp 3100 7
imp 3101 7
imp 71 3102
imp 3103 7
imp 3104 7
all 3105
imp 3106 7
imp 3107 7
all 3108
imp 3109 7
imp 3110 1925
imp 3111 7
imp 3112 7
imp 3075 3113
imp 3114 7
imp 3115 7
all 3116
imp 3117 7
imp 3118 7
all 3119
imp 3120 7
imp 3121 7
all 3122
imp 3123 7
imp 3124 7
all 3125
imp 3126 7
imp 3074 3127
imp 3128 7
imp 3070 3129
imp 3130 7
imp 3131 1948
imp 3132 7
imp 3133 7
imp 209 3134
imp 3135 7
imp 3136 7
all 3137
imp 3138 7
imp 3139 7
all 3140
imp 3141 7
imp 3064 3142
imp 3064 7
imp 3144 319
imp 3145 7
imp 3143 3146
imp 3147 7
imp 3148 528
imp 3149 7
imp 3150 7
imp 192 3151
imp 3152 7
imp 3153 7
all 3154
imp 3155 7
imp 3156 7
all 3157
imp 3158 7
imp 3063 3159
all 3160
imp 3161 7
imp 3059 3162
imp 3163 7
imp 3164 7
imp 158 3165
imp 3166 7
imp 3167 7
all 3168
imp 3169 7
imp 3170 7
all 3171
imp 3172 7
= 3 1227
imp 3174 7
all 3175
imp 3176 7
+ 1232 0
= 11 3178
imp 3179 7
all 3180
imp 3181 7
imp 3182 7
imp 3177 3183
imp 3184 7
imp 581 3134
imp 3186 7
imp 3187 7
all 3188
imp 3189 7
imp 3190 7
all 3191
imp 3192 7
imp 3064 3193
imp 3194 3146
imp 3195 7
imp 3196 528
imp 3197 7
imp 3198 7
imp 192 3199
imp 3200 7
imp 3201 7
all 3202
imp 3203 7
imp 3204 7
all 3205
imp 3206 7
imp 3063 3207
all 3208
imp 3209 7
imp 3185 3210
imp 3211 7
imp 3212 7
imp 158 3213
imp 3214 7
imp 3215 7
all 3216
imp 3217 7
imp 3218 7
all 3219
imp 3220 7
= 31 0
= 2939 116
imp 3223 7
all 3224
imp 3225 7
imp 3226 289
+ 116 2
= 3228 566
imp 3229 7
all 3230
imp 3231 7
+ 258 0
= 3233 200
= 160 1116
imp 3235 7
all 3236
imp 3237 7
+ 1121 34
= 11 3239
imp 3240 7
all 3241
imp 3242 7
imp 3243 7
imp 3238 3244
imp 3245 7
imp 3246 7
imp 1113 3247
imp 3248 7
imp 3249 7
imp 71 3250
imp 3251 7
imp 3252 7
all 3253
imp 3254 7
imp 3255 7
all 3256
imp 3257 7
imp 3258 1258
imp 3259 7
imp 3260 7
imp 2984 3261
imp 3262 7
imp 3263 7
imp 3234 3264
imp 3265 7
imp 3266 7
all 3267
imp 3268 7
imp 3269 7
all 3270
imp 3271 7
imp 3272 7
all 3273
imp 3274 7
imp 3275 7
all 3276
imp 3277 7
imp 3232 3278
imp 3279 7
imp 3227 3280
imp 3281 7
imp 2184 7
imp 3008 3283
imp 3284 7
imp 3285 7
imp 3282 3286
imp 3287 7
imp 3288 7
all 3289
imp 3290 7
imp 3291 7
all 3292
imp 3293 7
imp 3294 7
imp 2586 3295
imp 3296 7
imp 3297 7
imp 3222 3298
imp 3299 7
imp 2911 3300
imp 319 7
imp 289 3302
imp 3303 7
imp 2918 3304
imp 3305 7
imp 3301 3306
imp 3307 7
imp 3308 7
imp 3221 3309
imp 3310 7
imp 3311 7
imp 3173 3312
imp 3313 7
imp 3314 7
imp 3047 3315
imp 3316 7
imp 3317 7
imp 3021 3318
imp 3319 7
imp 3320 7
imp 2923 3321
imp 3322 7
imp 3323 7
all 3324
imp 3325 7
imp 3326 7
all 3327
imp 3328 7
imp 3329 7
all 3330
imp 3331 7
imp 3332 7
all 3333
imp 3334 7
imp 3335 7
all 3336
imp 3337 7
all 3338
imp 3339 7
imp 2906 3340
imp 3341 7
imp 3342 7
all 3343
imp 3344 7
imp 3345 7
all 3346
imp 3347 7
imp 3348 7
all 3349
imp 3350 7
imp 3351 7
all 3352
imp 3353 7
imp 3354 7
all 3355
imp 3356 7
all 3357
imp 3358 7
imp 1529 3359
imp 3360 7
imp 2726 3361
imp 2604 3362
imp 2391 3363
imp 2231 3364
imp 1529 3365"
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
= 8 6
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
+ 114 17
+ 120 1
+ 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
* 114 17
+ 133 1
* 99 5
= 134 135
imp 136 76
all 137
imp 138 76
imp 95 139
imp 119 140
all 141
all 142
all 143
all 144
s 17
+ 146 1
= 147 6
imp 148 76
all 149
imp 150 76
imp 95 151
all 152
all 153
= 7 5
imp 155 76
all 156
imp 157 76
imp 158 76
all 159
= 1 0
imp 161 76
s 1
= 5 163
imp 164 76
all 165
imp 166 76
imp 162 167
all 168
imp 95 76
= 8 17
imp 171 76
all 172
imp 173 76
imp 170 174
all 175
all 176
imp 91 76
= 147 5
imp 179 76
all 180
imp 181 76
imp 178 182
imp 95 183
all 184
all 185
imp 174 91
imp 95 187
all 188
all 189
s 99
+ 191 1
v n10
s 193
= 192 194
imp 195 76
all 196
imp 197 76
v n6
* 191 199
s 200
= 147 201
imp 202 76
all 203
imp 204 76
v n7
* 1 201
+ 207 17
= 206 208
imp 209 76
all 210
imp 211 76
imp 212 76
imp 205 213
imp 214 76
* 191 114
s 216
= 7 217
imp 218 76
all 219
imp 220 76
v n5
* 1 217
+ 223 5
= 222 224
imp 225 76
all 226
imp 227 76
imp 228 76
imp 221 229
imp 230 76
= 52 0
s 0
s 233
+ 234 1
* 233 5
s 236
= 235 237
imp 238 76
all 239
imp 240 76
* 1 237
+ 242 233
= 17 243
imp 244 76
all 245
imp 246 76
imp 247 76
imp 241 248
imp 249 76
= 147 194
imp 251 76
all 252
imp 253 76
* 146 99
s 255
= 7 256
imp 257 76
all 258
imp 259 76
* 1 256
+ 261 5
= 114 262
imp 263 76
all 264
imp 265 76
imp 266 76
imp 260 267
imp 268 76
* 146 5
s 270
+ 271 1
s 146
* 273 99
s 274
= 272 275
imp 276 76
all 277
imp 278 76
* 1 275
+ 280 270
= 114 281
imp 282 76
all 283
imp 284 76
imp 285 76
imp 279 286
imp 287 76
imp 269 288
imp 254 289
all 290
all 291
s 222
+ 293 1
v n8
s 295
s 296
* 297 5
s 298
= 294 299
imp 300 76
all 301
imp 302 76
* 1 299
+ 304 222
= 17 305
imp 306 76
all 307
imp 308 76
imp 309 76
imp 303 310
imp 311 76
imp 312 76
imp 292 313
imp 314 76
imp 315 76
imp 250 316
imp 317 76
imp 318 76
all 319
imp 320 76
imp 321 76
all 322
imp 323 76
+ 233 1
= 325 237
imp 326 76
all 327
imp 328 76
+ 242 0
= 17 330
imp 331 76
all 332
imp 333 76
imp 334 76
imp 329 335
imp 336 76
s 114
+ 338 1
* 296 5
s 340
= 339 341
imp 342 76
all 343
imp 344 76
* 1 341
+ 346 114
= 17 347
imp 348 76
all 349
imp 350 76
imp 351 76
imp 345 352
imp 353 76
v n9
= 7 355
imp 356 76
all 357
imp 358 76
= 147 217
imp 360 76
all 361
imp 362 76
+ 223 17
= 222 364
imp 365 76
all 366
imp 367 76
imp 368 76
imp 363 369
imp 370 76
v n16
* 293 372
s 373
= 147 374
imp 375 76
all 376
imp 377 76
v n17
* 1 374
+ 380 17
= 379 381
imp 382 76
all 383
imp 384 76
imp 385 76
imp 378 386
imp 387 76
v n21
= 147 389
imp 390 76
all 391
imp 392 76
imp 393 289
all 394
all 395
s 199
+ 397 1
v n19
s 399
* 400 5
s 401
= 398 402
imp 403 76
all 404
imp 405 76
* 1 402
+ 407 199
= 17 408
imp 409 76
all 410
imp 411 76
imp 412 76
imp 406 413
imp 414 76
imp 415 76
imp 396 416
imp 417 76
imp 418 76
imp 250 419
imp 420 76
imp 421 76
all 422
imp 423 76
imp 424 76
all 425
imp 426 76
v n13
s 428
= 147 429
imp 430 76
all 431
imp 432 76
imp 433 289
all 434
all 435
v n11
s 437
s 438
* 439 5
s 440
= 294 441
imp 442 76
all 443
imp 444 76
* 1 441
+ 446 222
= 17 447
imp 448 76
all 449
imp 450 76
imp 451 76
imp 445 452
imp 453 76
imp 454 76
imp 436 455
imp 456 76
imp 457 76
imp 250 458
imp 459 76
imp 460 76
all 461
imp 462 76
imp 463 76
all 464
imp 465 76
= 17 0
= 5 0
imp 467 468
= 325 99
imp 470 76
all 471
imp 472 76
= 7 114
imp 474 76
all 475
imp 476 76
* 99 17
+ 478 1
= 479 114
imp 480 76
imp 477 481
imp 482 76
imp 483 76
all 484
imp 485 76
imp 473 486
imp 487 76
imp 469 488
imp 489 76
s 379
s 491
+ 492 1
= 493 355
imp 494 76
all 495
imp 496 76
imp 497 161
+ 355 1
= 499 491
imp 500 76
all 501
imp 502 76
v n12
+ 504 99
v n20
s 506
= 505 507
v n25
s 509
= 147 510
imp 511 76
all 512
imp 513 76
imp 514 289
all 515
all 516
v n23
s 518
s 519
* 520 5
s 521
= 294 522
imp 523 76
all 524
imp 525 76
* 1 522
+ 527 222
= 17 528
imp 529 76
all 530
imp 531 76
imp 532 76
imp 526 533
imp 534 76
imp 535 76
imp 517 536
imp 537 76
imp 538 76
imp 250 539
imp 540 76
imp 541 76
all 542
imp 543 76
imp 544 76
all 545
imp 546 76
= 147 379
imp 548 76
all 549
imp 550 76
imp 551 289
all 552
all 553
v n15
s 555
* 556 5
s 557
= 339 558
imp 559 76
all 560
imp 561 76
* 1 558
+ 563 114
= 17 564
imp 565 76
all 566
imp 567 76
imp 568 76
imp 562 569
imp 570 76
imp 571 76
imp 554 572
imp 573 76
imp 574 76
imp 250 575
imp 576 76
imp 577 76
all 578
imp 579 76
imp 580 76
all 581
imp 582 76
= 147 295
imp 584 76
all 585
imp 586 76
imp 587 289
all 588
all 589
* 397 5
s 591
= 192 592
imp 593 76
all 594
imp 595 76
* 1 592
+ 597 99
= 17 598
imp 599 76
all 600
imp 601 76
imp 602 76
imp 596 603
imp 604 76
imp 605 76
imp 590 606
imp 607 76
imp 608 76
imp 250 609
imp 610 76
imp 611 76
all 612
imp 613 76
imp 614 76
all 615
imp 616 76
* 52 114
= 618 17
imp 619 76
imp 617 620
imp 621 76
imp 622 76
imp 583 623
imp 624 76
imp 625 76
imp 547 626
imp 627 76
imp 628 76
imp 508 629
imp 630 76
imp 631 76
all 632
imp 633 76
imp 634 76
all 635
imp 636 76
imp 637 76
all 638
imp 639 76
imp 640 76
all 641
imp 642 76
imp 503 643
imp 644 76
imp 498 645
imp 646 76
= 114 52
imp 648 76
imp 647 649
imp 650 76
imp 651 76
imp 490 652
imp 653 76
imp 654 76
imp 466 655
imp 656 76
imp 657 76
imp 427 658
imp 659 76
imp 660 76
all 661
imp 662 76
imp 663 76
all 664
imp 665 76
imp 666 76
all 667
imp 668 76
imp 669 76
all 670
imp 671 76
= 17 57
imp 673 76
imp 672 674
imp 675 76
imp 676 76
imp 388 677
imp 678 76
imp 679 76
all 680
imp 681 76
imp 682 76
all 683
imp 684 76
s 18
+ 686 1
s 191
* 688 114
s 689
= 687 690
imp 691 76
all 692
imp 693 76
* 1 690
+ 695 18
= 222 696
imp 697 76
all 698
imp 699 76
imp 700 76
imp 694 701
imp 702 76
imp 703 76
imp 685 704
imp 705 76
imp 706 76
imp 371 707
imp 708 76
imp 709 76
all 710
imp 711 76
imp 712 76
all 713
imp 714 76
imp 359 715
all 716
imp 717 76
imp 354 718
imp 719 76
imp 720 76
imp 337 721
imp 722 76
imp 723 76
all 724
imp 725 76
imp 726 76
all 727
imp 728 76
= 192 341
imp 730 76
all 731
imp 732 76
+ 346 99
= 17 734
imp 735 76
all 736
imp 737 76
imp 738 76
imp 733 739
imp 740 76
v n14
* 293 742
s 743
= 147 744
imp 745 76
all 746
imp 747 76
* 1 744
+ 749 17
= 555 750
imp 751 76
all 752
imp 753 76
imp 754 76
imp 748 755
imp 756 76
imp 757 677
imp 758 76
imp 759 76
all 760
imp 761 76
imp 762 76
all 763
imp 764 76
imp 765 704
imp 766 76
imp 767 76
imp 371 768
imp 769 76
imp 770 76
all 771
imp 772 76
imp 773 76
all 774
imp 775 76
imp 359 776
all 777
imp 778 76
imp 741 779
imp 780 76
imp 781 76
imp 337 782
imp 783 76
imp 784 76
all 785
imp 786 76
imp 787 76
all 788
imp 789 76
+ 114 5
+ 99 25
= 791 792
imp 793 76
imp 790 794
imp 795 76
imp 796 76
imp 729 797
imp 798 76
imp 799 76
imp 324 800
imp 801 76
imp 802 76
all 803
imp 804 76
imp 805 76
all 806
imp 807 76
imp 808 76
all 809
imp 810 76
imp 811 76
imp 232 812
imp 813 76
imp 231 814
imp 215 815
imp 198 816
all 817
all 818
all 819
s 206
* 821 99
s 822
= 398 823
imp 824 76
all 825
imp 826 76
* 1 823
+ 828 199
= 114 829
imp 830 76
all 831
imp 832 76
imp 833 76
imp 827 834
imp 835 76
* 821 5
s 837
= 294 838
imp 839 76
all 840
imp 841 76
* 1 838
+ 843 222
= 17 844
imp 845 76
all 846
imp 847 76
imp 848 76
imp 842 849
imp 850 76
imp 851 76
imp 836 852
imp 853 76
imp 854 76
imp 820 855
imp 856 76
imp 857 76
all 858
imp 859 76
imp 860 76
all 861
imp 862 76
imp 863 76
all 864
imp 865 76
imp 866 76
all 867
imp 868 76
imp 869 76
all 870
imp 871 76
imp 872 76
all 873
imp 874 76
all 875
s 504
= 192 877
imp 878 76
all 879
imp 880 76
imp 881 816
all 882
all 883
all 884
+ 296 1
s 355
* 887 99
s 888
= 886 889
imp 890 76
all 891
imp 892 76
* 1 889
+ 894 295
= 114 895
imp 896 76
all 897
imp 898 76
imp 899 76
imp 893 900
imp 901 76
+ 821 1
* 887 5
s 904
= 903 905
imp 906 76
all 907
imp 908 76
* 1 905
+ 910 206
= 17 911
imp 912 76
all 913
imp 914 76
imp 915 76
imp 909 916
imp 917 76
imp 918 76
imp 902 919
imp 920 76
imp 921 76
imp 885 922
imp 923 76
imp 924 76
all 925
imp 926 76
imp 927 76
all 928
imp 929 76
imp 930 76
all 931
imp 932 76
imp 933 76
all 934
imp 935 76
= 398 889
imp 937 76
all 938
imp 939 76
+ 894 199
= 114 941
imp 942 76
all 943
imp 944 76
imp 945 76
imp 940 946
imp 947 76
= 294 905
imp 949 76
all 950
imp 951 76
+ 910 222
= 17 953
imp 954 76
all 955
imp 956 76
imp 957 76
imp 952 958
imp 959 76
imp 960 76
imp 948 961
imp 962 76
imp 963 76
imp 885 964
imp 965 76
imp 966 76
all 967
imp 968 76
imp 969 76
all 970
imp 971 76
imp 972 76
all 973
imp 974 76
imp 975 76
all 976
imp 977 76
= 99 5
= 17 1
imp 980 76
imp 979 981
imp 982 76
imp 978 983
imp 936 984
all 985
all 986
all 987
all 988
all 989
= 192 821
imp 991 76
all 992
imp 993 76
* 191 193
s 995
= 147 996
imp 997 76
all 998
imp 999 76
* 1 996
+ 1001 17
= 437 1002
imp 1003 76
all 1004
imp 1005 76
imp 1006 76
imp 1000 1007
imp 1008 76
* 191 295
s 1010
= 7 1011
imp 1012 76
all 1013
imp 1014 76
* 1 1011
+ 1016 5
= 355 1017
imp 1018 76
all 1019
imp 1020 76
imp 1021 76
imp 1015 1022
imp 1023 76
* 293 506
s 1025
= 147 1026
imp 1027 76
all 1028
imp 1029 76
* 1 1026
+ 1031 17
= 389 1032
imp 1033 76
all 1034
imp 1035 76
imp 1036 76
imp 1030 1037
imp 1038 76
imp 1039 677
imp 1040 76
imp 1041 76
all 1042
imp 1043 76
imp 1044 76
all 1045
imp 1046 76
imp 1047 704
imp 1048 76
imp 1049 76
imp 371 1050
imp 1051 76
imp 1052 76
all 1053
imp 1054 76
imp 1055 76
all 1056
imp 1057 76
imp 359 1058
all 1059
imp 1060 76
imp 354 1061
imp 1062 76
imp 1063 76
imp 337 1064
imp 1065 76
imp 1066 76
all 1067
imp 1068 76
imp 1069 76
all 1070
imp 1071 76
v n18
* 293 1073
s 1074
= 147 1075
imp 1076 76
all 1077
imp 1078 76
* 1 1075
+ 1080 17
= 399 1081
imp 1082 76
all 1083
imp 1084 76
imp 1085 76
imp 1079 1086
imp 1087 76
imp 1088 677
imp 1089 76
imp 1090 76
all 1091
imp 1092 76
imp 1093 76
all 1094
imp 1095 76
imp 1096 704
imp 1097 76
imp 1098 76
imp 371 1099
imp 1100 76
imp 1101 76
all 1102
imp 1103 76
imp 1104 76
all 1105
imp 1106 76
imp 359 1107
all 1108
imp 1109 76
imp 741 1110
imp 1111 76
imp 1112 76
imp 337 1113
imp 1114 76
imp 1115 76
all 1116
imp 1117 76
imp 1118 76
all 1119
imp 1120 76
imp 1121 794
imp 1122 76
imp 1123 76
imp 1072 1124
imp 1125 76
imp 1126 76
imp 324 1127
imp 1128 76
imp 1129 76
all 1130
imp 1131 76
imp 1132 76
all 1133
imp 1134 76
imp 1135 76
all 1136
imp 1137 76
imp 1138 76
imp 232 1139
imp 1140 76
imp 1024 1141
imp 1009 1142
imp 994 1143
all 1144
all 1145
all 1146
= 100 114
imp 1148 76
all 1149
imp 1150 76
* 191 206
s 1152
= 147 1153
imp 1154 76
all 1155
imp 1156 76
* 1 1153
+ 1158 17
= 295 1159
imp 1160 76
all 1161
imp 1162 76
imp 1163 76
imp 1157 1164
imp 1165 76
* 191 222
s 1167
= 7 1168
imp 1169 76
all 1170
imp 1171 76
* 1 1168
+ 1173 5
= 199 1174
imp 1175 76
all 1176
imp 1177 76
imp 1178 76
imp 1172 1179
imp 1180 76
imp 1181 869
imp 1166 1182
imp 1151 1183
imp 1147 1184
all 1185
all 1186
all 1187
all 1188
all 1189
all 1190
all 1191
all 1192
= 7 17
imp 1194 76
all 1195
imp 1196 76
+ 199 222
= 1198 206
= 147 504
imp 1200 76
all 1201
imp 1202 76
imp 1203 289
all 1204
all 1205
* 194 5
s 1207
= 903 1208
imp 1209 76
all 1210
imp 1211 76
* 1 1208
+ 1213 206
= 17 1214
imp 1215 76
all 1216
imp 1217 76
imp 1218 76
imp 1212 1219
imp 1220 76
imp 1221 76
imp 1206 1222
imp 1223 76
imp 1224 76
imp 250 1225
imp 1226 76
imp 1227 76
all 1228
imp 1229 76
imp 1230 76
all 1231
imp 1232 76
= 147 438
imp 1234 76
all 1235
imp 1236 76
imp 1237 289
all 1238
all 1239
s 887
* 1241 5
s 1242
= 398 1243
imp 1244 76
all 1245
imp 1246 76
* 1 1243
+ 1248 199
= 17 1249
imp 1250 76
all 1251
imp 1252 76
imp 1253 76
imp 1247 1254
imp 1255 76
imp 1256 76
imp 1240 1257
imp 1258 76
imp 1259 76
imp 250 1260
imp 1261 76
imp 1262 76
all 1263
imp 1264 76
imp 1265 76
all 1266
imp 1267 76
= 886 206
imp 1269 76
all 1270
imp 1271 76
imp 1272 467
+ 206 1
= 1274 295
imp 1275 76
all 1276
imp 1277 76
+ 193 99
= 1279 437
= 147 372
imp 1281 76
all 1282
imp 1283 76
imp 1284 289
all 1285
all 1286
s 742
* 1288 5
s 1289
= 294 1290
imp 1291 76
all 1292
imp 1293 76
* 1 1290
+ 1295 222
= 17 1296
imp 1297 76
all 1298
imp 1299 76
imp 1300 76
imp 1294 1301
imp 1302 76
imp 1303 76
imp 1287 1304
imp 1305 76
imp 1306 76
imp 250 1307
imp 1308 76
imp 1309 76
all 1310
imp 1311 76
imp 1312 76
all 1313
imp 1314 76
= 147 555
imp 1316 76
all 1317
imp 1318 76
imp 1319 289
all 1320
all 1321
* 429 5
s 1323
= 339 1324
imp 1325 76
all 1326
imp 1327 76
* 1 1324
+ 1329 114
= 17 1330
imp 1331 76
all 1332
imp 1333 76
imp 1334 76
imp 1328 1335
imp 1336 76
imp 1337 76
imp 1322 1338
imp 1339 76
imp 1340 76
imp 250 1341
imp 1342 76
imp 1343 76
all 1344
imp 1345 76
imp 1346 76
all 1347
imp 1348 76
* 52 199
= 1350 17
imp 1351 76
imp 617 1352
imp 1353 76
imp 1354 76
imp 1349 1355
imp 1356 76
imp 1357 76
imp 1315 1358
imp 1359 76
imp 1360 76
imp 1280 1361
imp 1362 76
imp 1363 76
all 1364
imp 1365 76
imp 1366 76
all 1367
imp 1368 76
imp 1369 76
all 1370
imp 1371 76
imp 1372 76
all 1373
imp 1374 76
imp 1278 1375
imp 1376 76
imp 1273 1377
imp 1378 76
+ 297 1
= 1380 206
imp 1381 76
all 1382
imp 1383 76
imp 1384 468
= 1274 296
imp 1386 76
all 1387
imp 1388 76
= 1279 438
s 372
= 147 1391
imp 1392 76
all 1393
imp 1394 76
imp 1395 289
all 1396
all 1397
s 1288
* 1399 5
s 1400
= 294 1401
imp 1402 76
all 1403
imp 1404 76
* 1 1401
+ 1406 222
= 17 1407
imp 1408 76
all 1409
imp 1410 76
imp 1411 76
imp 1405 1412
imp 1413 76
imp 1414 76
imp 1398 1415
imp 1416 76
imp 1417 76
imp 250 1418
imp 1419 76
imp 1420 76
all 1421
imp 1422 76
imp 1423 76
all 1424
imp 1425 76
* 52 222
= 1427 17
imp 1428 76
imp 617 1429
imp 1430 76
imp 1431 76
imp 1349 1432
imp 1433 76
imp 1434 76
imp 1426 1435
imp 1436 76
imp 1437 76
imp 1390 1438
imp 1439 76
imp 1440 76
all 1441
imp 1442 76
imp 1443 76
all 1444
imp 1445 76
imp 1446 76
all 1447
imp 1448 76
imp 1449 76
all 1450
imp 1451 76
imp 1389 1452
imp 1453 76
imp 1385 1454
imp 1455 76
= 398 1290
imp 1457 76
all 1458
imp 1459 76
+ 1295 199
= 17 1461
imp 1462 76
all 1463
imp 1464 76
imp 1465 76
imp 1460 1466
imp 1467 76
imp 1468 76
imp 1287 1469
imp 1470 76
imp 1471 76
imp 250 1472
imp 1473 76
imp 1474 76
all 1475
imp 1476 76
imp 1477 76
all 1478
imp 1479 76
= 147 556
imp 1481 76
all 1482
imp 1483 76
imp 1484 289
all 1485
all 1486
s 429
* 1488 5
s 1489
= 294 1490
imp 1491 76
all 1492
imp 1493 76
* 1 1490
+ 1495 222
= 17 1496
imp 1497 76
all 1498
imp 1499 76
imp 1500 76
imp 1494 1501
imp 1502 76
imp 1503 76
imp 1487 1504
imp 1505 76
imp 1506 76
imp 250 1507
imp 1508 76
imp 1509 76
all 1510
imp 1511 76
imp 1512 76
all 1513
imp 1514 76
s 877
+ 1516 1
= 1517 437
imp 1518 76
all 1519
imp 1520 76
imp 1521 161
+ 437 1
= 1523 877
imp 1524 76
all 1525
imp 1526 76
+ 742 99
= 1528 556
= 147 507
imp 1530 76
all 1531
imp 1532 76
imp 1533 289
all 1534
all 1535
s 1073
s 1537
* 1538 5
s 1539
= 294 1540
imp 1541 76
all 1542
imp 1543 76
* 1 1540
+ 1545 222
= 17 1546
imp 1547 76
all 1548
imp 1549 76
imp 1550 76
imp 1544 1551
imp 1552 76
imp 1553 76
imp 1536 1554
imp 1555 76
imp 1556 76
imp 250 1557
imp 1558 76
imp 1559 76
all 1560
imp 1561 76
imp 1562 76
all 1563
imp 1564 76
= 147 399
imp 1566 76
all 1567
imp 1568 76
imp 1569 289
all 1570
all 1571
* 491 5
s 1573
= 339 1574
imp 1575 76
all 1576
imp 1577 76
* 1 1574
+ 1579 114
= 17 1580
imp 1581 76
all 1582
imp 1583 76
imp 1584 76
imp 1578 1585
imp 1586 76
imp 1587 76
imp 1572 1588
imp 1589 76
imp 1590 76
imp 250 1591
imp 1592 76
imp 1593 76
all 1594
imp 1595 76
imp 1596 76
all 1597
imp 1598 76
imp 1599 623
imp 1600 76
imp 1601 76
imp 1565 1602
imp 1603 76
imp 1604 76
imp 1529 1605
imp 1606 76
imp 1607 76
all 1608
imp 1609 76
imp 1610 76
all 1611
imp 1612 76
imp 1613 76
all 1614
imp 1615 76
imp 1616 76
all 1617
imp 1618 76
imp 1527 1619
imp 1620 76
imp 1522 1621
imp 1622 76
imp 1623 649
imp 1624 76
imp 1625 76
imp 490 1626
imp 1627 76
imp 1628 76
imp 1515 1629
imp 1630 76
imp 1631 76
imp 1480 1632
imp 1633 76
imp 1634 76
all 1635
imp 1636 76
imp 1637 76
all 1638
imp 1639 76
imp 1640 76
all 1641
imp 1642 76
imp 1643 76
all 1644
imp 1645 76
* 1 99
* 114 5
= 1647 1648
* 293 5
* 821 17
= 1650 1651
imp 1652 76
imp 1649 1653
imp 1654 76
imp 1655 76
imp 1646 1656
imp 1657 76
imp 1658 76
imp 1456 1659
imp 1660 76
imp 1661 76
imp 1379 1662
imp 1663 76
imp 1664 76
imp 1268 1665
imp 1666 76
imp 1667 76
imp 1233 1668
imp 1669 76
imp 1670 76
imp 1199 1671
imp 1672 76
imp 1673 76
all 1674
imp 1675 76
imp 1676 76
all 1677
imp 1678 76
imp 1679 76
all 1680
imp 1681 76
imp 1682 76
all 1683
imp 1684 76
imp 1685 76
all 1686
imp 1687 76
imp 1688 76
all 1689
imp 1690 76
imp 1197 1691
all 1692
all 1693
imp 1694 76
imp 1193 1695
imp 1696 76
imp 1697 76
imp 990 1698
imp 1699 76
imp 1700 76
imp 876 1701
imp 1702 76
imp 1703 1703
= 192 379
imp 1705 76
all 1706
imp 1707 76
imp 1708 816
all 1709
all 1710
all 1711
* 146 355
s 1713
= 7 1714
imp 1715 76
all 1716
imp 1717 76
* 1 1714
+ 1719 5
= 193 1720
imp 1721 76
all 1722
imp 1723 76
imp 1724 76
imp 1718 1725
imp 1726 76
= 147 509
imp 1728 76
all 1729
imp 1730 76
imp 1731 289
all 1732
all 1733
* 519 5
s 1735
= 903 1736
imp 1737 76
all 1738
imp 1739 76
* 1 1736
+ 1741 206
= 17 1742
imp 1743 76
all 1744
imp 1745 76
imp 1746 76
imp 1740 1747
imp 1748 76
imp 1749 76
imp 1734 1750
imp 1751 76
imp 1752 76
imp 250 1753
imp 1754 76
imp 1755 76
all 1756
imp 1757 76
imp 1758 76
all 1759
imp 1760 76
= 99 0
imp 1762 467
= 325 114
imp 1764 76
all 1765
imp 1766 76
= 7 222
imp 1768 76
all 1769
imp 1770 76
* 114 99
+ 1772 1
= 1773 222
imp 1774 76
imp 1771 1775
imp 1776 76
imp 1777 76
all 1778
imp 1779 76
imp 1767 1780
imp 1781 76
imp 1763 1782
imp 1783 76
= 903 206
imp 1785 76
all 1786
imp 1787 76
imp 1788 468
= 1274 206
imp 1790 76
all 1791
imp 1792 76
= 1279 193
= 294 1324
imp 1795 76
all 1796
imp 1797 76
+ 1329 222
= 17 1799
imp 1800 76
all 1801
imp 1802 76
imp 1803 76
imp 1798 1804
imp 1805 76
imp 1806 76
imp 1322 1807
imp 1808 76
imp 1809 76
imp 250 1810
imp 1811 76
imp 1812 76
all 1813
imp 1814 76
imp 1815 76
all 1816
imp 1817 76
imp 1818 1435
imp 1819 76
imp 1820 76
imp 1794 1821
imp 1822 76
imp 1823 76
all 1824
imp 1825 76
imp 1826 76
all 1827
imp 1828 76
imp 1829 76
all 1830
imp 1831 76
imp 1832 76
all 1833
imp 1834 76
imp 1793 1835
imp 1836 76
imp 1789 1837
imp 1838 76
* 821 193
s 1840
= 7 1841
imp 1842 76
all 1843
imp 1844 76
* 1 1841
+ 1846 5
= 437 1847
imp 1848 76
all 1849
imp 1850 76
imp 1851 76
imp 1845 1852
imp 1853 76
* 62 1
= 222 1855
imp 1856 76
imp 1854 1857
imp 1858 76
imp 1859 76
imp 1839 1860
imp 1861 76
imp 1862 76
imp 1784 1863
imp 1864 76
imp 1865 76
imp 1268 1866
imp 1867 76
imp 1868 76
imp 1761 1869
imp 1870 76
imp 1871 76
all 1872
imp 1873 76
imp 1874 76
all 1875
imp 1876 76
imp 1877 76
all 1878
imp 1879 76
imp 1880 76
all 1881
imp 1882 76
imp 1883 76
all 1884
imp 1885 76
imp 1727 1886
imp 1284 1887
all 1888
all 1889
* 146 206
s 1891
= 7 1892
imp 1893 76
all 1894
imp 1895 76
* 1 1892
+ 1897 5
= 295 1898
imp 1899 76
all 1900
imp 1901 76
imp 1902 76
imp 1896 1903
imp 1904 76
* 821 295
s 1906
= 7 1907
imp 1908 76
all 1909
imp 1910 76
* 1 1907
+ 1912 5
= 355 1913
imp 1914 76
all 1915
imp 1916 76
imp 1917 76
imp 1911 1918
imp 1919 76
imp 1920 1857
imp 1921 76
imp 1922 76
imp 1839 1923
imp 1924 76
imp 1925 76
imp 1784 1926
imp 1927 76
imp 1928 76
imp 1268 1929
imp 1930 76
imp 1931 76
imp 1761 1932
imp 1933 76
imp 1934 76
all 1935
imp 1936 76
imp 1937 76
all 1938
imp 1939 76
imp 1940 76
all 1941
imp 1942 76
imp 1943 76
all 1944
imp 1945 76
imp 1946 76
all 1947
imp 1948 76
imp 1905 1949
imp 1284 1950
all 1951
all 1952
= 147 1073
imp 1954 76
all 1955
imp 1956 76
imp 1957 289
all 1958
all 1959
+ 556 1
* 1391 5
s 1962
= 1961 1963
imp 1964 76
all 1965
imp 1966 76
* 1 1963
+ 1968 555
= 17 1969
imp 1970 76
all 1971
imp 1972 76
imp 1973 76
imp 1967 1974
imp 1975 76
imp 1976 76
imp 1960 1977
imp 1978 76
imp 1979 76
imp 250 1980
imp 1981 76
imp 1982 76
all 1983
imp 1984 76
imp 1985 76
all 1986
imp 1987 76
= 100 379
imp 1989 76
all 1990
imp 1991 76
s 1650
= 339 1993
imp 1994 76
all 1995
imp 1996 76
* 1 1993
+ 1998 114
= 17 1999
imp 2000 76
all 2001
imp 2002 76
imp 2003 76
imp 1997 2004
imp 2005 76
= 7 199
imp 2007 76
all 2008
imp 2009 76
* 293 379
s 2011
= 147 2012
imp 2013 76
all 2014
imp 2015 76
* 1 2012
+ 2017 17
= 1073 2018
imp 2019 76
all 2020
imp 2021 76
imp 2022 76
imp 2016 2023
imp 2024 76
+ 194 1
= 2026 222
imp 2027 76
all 2028
imp 2029 76
imp 2030 161
+ 222 1
= 2032 193
imp 2033 76
all 2034
imp 2035 76
+ 295 99
= 2037 428
= 294 1963
imp 2039 76
all 2040
imp 2041 76
+ 1968 222
= 17 2043
imp 2044 76
all 2045
imp 2046 76
imp 2047 76
imp 2042 2048
imp 2049 76
imp 2050 76
imp 1960 2051
imp 2052 76
imp 2053 76
imp 250 2054
imp 2055 76
imp 2056 76
all 2057
imp 2058 76
imp 2059 76
all 2060
imp 2061 76
= 147 428
imp 2063 76
all 2064
imp 2065 76
imp 2066 289
all 2067
all 2068
* 438 5
s 2070
= 339 2071
imp 2072 76
all 2073
imp 2074 76
* 1 2071
+ 2076 114
= 17 2077
imp 2078 76
all 2079
imp 2080 76
imp 2081 76
imp 2075 2082
imp 2083 76
imp 2084 76
imp 2069 2085
imp 2086 76
imp 2087 76
imp 250 2088
imp 2089 76
imp 2090 76
all 2091
imp 2092 76
imp 2093 76
all 2094
imp 2095 76
imp 2096 623
imp 2097 76
imp 2098 76
imp 2062 2099
imp 2100 76
imp 2101 76
imp 2038 2102
imp 2103 76
imp 2104 76
all 2105
imp 2106 76
imp 2107 76
all 2108
imp 2109 76
imp 2110 76
all 2111
imp 2112 76
imp 2113 76
all 2114
imp 2115 76
imp 2036 2116
imp 2117 76
imp 2031 2118
imp 2119 76
= 17 52
imp 2121 76
imp 2120 2122
imp 2123 76
imp 2124 76
imp 2025 2125
imp 2126 76
imp 2127 76
all 2128
imp 2129 76
imp 2130 76
all 2131
imp 2132 76
imp 2133 704
imp 2134 76
imp 2135 76
imp 371 2136
imp 2137 76
imp 2138 76
all 2139
imp 2140 76
imp 2141 76
all 2142
imp 2143 76
imp 2010 2144
all 2145
imp 2146 76
imp 2006 2147
imp 2148 76
imp 2149 76
imp 337 2150
imp 2151 76
imp 2152 76
all 2153
imp 2154 76
imp 2155 76
all 2156
imp 2157 76
= 192 1993
imp 2159 76
all 2160
imp 2161 76
+ 1998 99
= 17 2163
imp 2164 76
all 2165
imp 2166 76
imp 2167 76
imp 2162 2168
imp 2169 76
* 293 555
s 2171
= 147 2172
imp 2173 76
all 2174
imp 2175 76
* 1 2172
+ 2177 17
= 372 2178
imp 2179 76
all 2180
imp 2181 76
imp 2182 76
imp 2176 2183
imp 2184 76
imp 2185 2125
imp 2186 76
imp 2187 76
all 2188
imp 2189 76
imp 2190 76
all 2191
imp 2192 76
imp 2193 704
imp 2194 76
imp 2195 76
imp 371 2196
imp 2197 76
imp 2198 76
all 2199
imp 2200 76
imp 2201 76
all 2202
imp 2203 76
imp 2010 2204
all 2205
imp 2206 76
imp 2170 2207
imp 2208 76
imp 2209 76
imp 337 2210
imp 2211 76
imp 2212 76
all 2213
imp 2214 76
imp 2215 76
all 2216
imp 2217 76
* 17 555
+ 1 2219
= 5 2220
imp 2218 2221
imp 2158 2222
imp 1992 2223
all 2224
all 2225
all 2226
imp 2227 76
imp 1988 2228
imp 2229 76
imp 2230 76
imp 1953 2231
imp 2232 76
imp 2233 76
imp 1890 2234
imp 2235 76
imp 2236 76
imp 1712 2237
imp 2238 76
imp 2239 76
all 2240
imp 2241 76
imp 2242 76
all 2243
imp 2244 76
imp 2245 76
all 2246
imp 2247 76
imp 2248 76
all 2249
imp 2250 76
* 338 206
s 2252
= 147 2253
imp 2254 76
all 2255
imp 2256 76
* 1 2253
+ 2258 17
= 295 2259
imp 2260 76
all 2261
imp 2262 76
imp 2263 76
imp 2257 2264
imp 2265 76
* 338 222
s 2267
= 7 2268
imp 2269 76
all 2270
imp 2271 76
* 1 2268
+ 2273 5
= 199 2274
imp 2275 76
all 2276
imp 2277 76
imp 2278 76
imp 2272 2279
imp 2280 76
+ 1 1
= 114 2282
imp 2283 76
all 2284
imp 2285 76
imp 2286 37
imp 2286 76
imp 2288 980
imp 2289 76
imp 2287 2290
imp 2291 76
imp 2292 76
imp 2281 2293
imp 2294 76
imp 2295 76
imp 2266 2296
imp 2297 76
imp 2298 76
all 2299
imp 2300 76
imp 2301 76
all 2302
imp 2303 76
imp 1727 2304
imp 1203 2305
all 2306
all 2307
= 147 2268
imp 2309 76
all 2310
imp 2311 76
+ 2273 17
= 199 2313
imp 2314 76
all 2315
imp 2316 76
imp 2317 76
imp 2312 2318
imp 2319 76
= 7 2253
imp 2321 76
all 2322
imp 2323 76
+ 2258 5
= 295 2325
imp 2326 76
all 2327
imp 2328 76
imp 2329 76
imp 2324 2330
imp 2331 76
imp 2332 2293
imp 2333 76
imp 2334 76
imp 2320 2335
imp 2336 76
imp 2337 76
all 2338
imp 2339 76
imp 2340 76
all 2341
imp 2342 76
imp 1905 2343
imp 1203 2344
all 2345
all 2346
= 100 428
imp 2348 76
all 2349
imp 2350 76
= 17 233
+ 1 437
= 5 2353
imp 2352 2354
imp 2352 76
imp 2356 91
imp 2357 76
imp 2355 2358
imp 2359 76
imp 2218 2360
imp 2158 2361
imp 2351 2362
all 2363
all 2364
all 2365
imp 2366 76
imp 2347 2367
imp 2368 76
imp 2369 76
imp 2308 2370
imp 2371 76
imp 2372 76
imp 2251 2373
imp 2374 76
imp 2375 76
all 2376
imp 2377 76
imp 2378 76
all 2379
imp 2380 76
imp 2381 76
all 2382
imp 2383 76
imp 2384 76
all 2385
imp 2386 76
imp 2387 76
all 2388
imp 2389 76
imp 2390 76
all 2391
imp 2392 76
imp 2393 76
all 2394
imp 2395 76
imp 2396 76
all 2397
imp 2398 76
imp 2399 76
all 2400
imp 2401 76
all 2402
imp 2403 2403
= 25 99
imp 2405 76
all 2406
imp 2407 76
imp 2408 171
= 192 17
imp 2410 76
all 2411
imp 2412 76
= 1 146
imp 2413 2414
imp 2415 76
imp 2409 2416
imp 2417 76
imp 2418 76
all 2419
imp 2420 76
all 2421
all 2422
* 338 5
s 2424
= 192 2425
imp 2426 76
all 2427
imp 2428 76
* 1 2425
+ 2430 99
= 17 2431
imp 2432 76
all 2433
imp 2434 76
imp 2435 76
imp 2429 2436
imp 2437 76
= 17 206
* 293 504
s 2440
= 147 2441
imp 2442 76
all 2443
imp 2444 76
* 1 2441
+ 2446 17
= 428 2447
imp 2448 76
all 2449
imp 2450 76
imp 2451 76
imp 2445 2452
imp 2453 76
+ 438 1
= 2455 222
imp 2456 76
all 2457
imp 2458 76
imp 2459 161
= 2032 437
imp 2461 76
all 2462
imp 2463 76
= 2037 742
= 294 1574
imp 2466 76
all 2467
imp 2468 76
+ 1579 222
= 17 2470
imp 2471 76
all 2472
imp 2473 76
imp 2474 76
imp 2469 2475
imp 2476 76
imp 2477 76
imp 1572 2478
imp 2479 76
imp 2480 76
imp 250 2481
imp 2482 76
imp 2483 76
all 2484
imp 2485 76
imp 2486 76
all 2487
imp 2488 76
imp 2489 2099
imp 2490 76
imp 2491 76
imp 2465 2492
imp 2493 76
imp 2494 76
all 2495
imp 2496 76
imp 2497 76
all 2498
imp 2499 76
imp 2500 76
all 2501
imp 2502 76
imp 2503 76
all 2504
imp 2505 76
imp 2464 2506
imp 2507 76
imp 2460 2508
imp 2509 76
imp 2510 2122
imp 2511 76
imp 2512 76
imp 2454 2513
imp 2514 76
imp 2515 76
all 2516
imp 2517 76
imp 2518 76
all 2519
imp 2520 76
imp 2439 2521
imp 2439 76
imp 2523 161
imp 2524 76
imp 2522 2525
imp 2526 76
imp 2527 704
imp 2528 76
imp 2529 76
imp 371 2530
imp 2531 76
imp 2532 76
all 2533
imp 2534 76
imp 2535 76
all 2536
imp 2537 76
imp 1771 2538
all 2539
imp 2540 76
imp 2438 2541
imp 2542 76
imp 2543 76
imp 337 2544
imp 2545 76
imp 2546 76
all 2547
imp 2548 76
imp 2549 76
all 2550
imp 2551 76
imp 2552 76
all 2553
imp 2554 76
all 2555
all 2556
all 2557
all 2558
all 2559
imp 2560 2560
imp 170 1197
all 2562
all 2563
= 339 293
imp 2565 76
all 2566
imp 2567 76
+ 2424 99
= 2569 222
* 338 1
+ 2571 17
= 2572 222
imp 2573 174
imp 2570 2574
imp 2568 2575
all 2576
all 2577
all 2578
all 2579
all 2580
all 2581
= 147 191
imp 2583 76
all 2584
imp 2585 76
* 191 1
+ 2587 17
= 2588 114
imp 2589 76
all 2590
imp 2591 76
imp 2592 76
imp 2586 2593
imp 2594 76
= 7 191
imp 2596 76
all 2597
imp 2598 76
+ 2587 5
= 2600 114
imp 2601 76
all 2602
imp 2603 76
imp 2604 76
imp 2599 2605
imp 2606 76
imp 2607 91
imp 2595 2608
all 2609
all 2610
all 2611
all 2612
* 256 1
+ 2614 5
= 2615 114
imp 2616 76
all 2617
imp 2618 76
imp 2619 76
imp 260 2620
imp 2621 76
imp 269 2622
all 2623
all 2624
all 2625
all 2626
imp 231 91
imp 371 2628
all 2629
all 2630
all 2631
all 2632
all 2633
s 338
* 2635 5
s 2636
= 192 2637
imp 2638 76
all 2639
imp 2640 76
* 1 2637
+ 2642 99
= 17 2643
imp 2644 76
all 2645
imp 2646 76
imp 2647 76
imp 2641 2648
imp 2649 76
= 7 293
imp 2651 76
all 2652
imp 2653 76
imp 2654 2538
all 2655
imp 2656 76
imp 2650 2657
imp 2658 76
imp 2659 76
imp 337 2660
imp 2661 76
imp 2662 76
all 2663
imp 2664 76
imp 2665 76
all 2666
imp 2667 76
= 339 592
imp 2669 76
all 2670
imp 2671 76
+ 597 114
= 17 2673
imp 2674 76
all 2675
imp 2676 76
imp 2677 76
imp 2672 2678
imp 2679 76
= 7 206
imp 2681 76
all 2682
imp 2683 76
= 17 355
+ 429 1
= 2686 222
imp 2687 76
all 2688
imp 2689 76
imp 2690 161
= 2032 428
imp 2692 76
all 2693
imp 2694 76
= 2037 372
= 294 402
imp 2697 76
all 2698
imp 2699 76
+ 407 222
= 17 2701
imp 2702 76
all 2703
imp 2704 76
imp 2705 76
imp 2700 2706
imp 2707 76
imp 2708 76
imp 396 2709
imp 2710 76
imp 2711 76
imp 250 2712
imp 2713 76
imp 2714 76
all 2715
imp 2716 76
imp 2717 76
all 2718
imp 2719 76
imp 2720 2099
imp 2721 76
imp 2722 76
imp 2696 2723
imp 2724 76
imp 2725 76
all 2726
imp 2727 76
imp 2728 76
all 2729
imp 2730 76
imp 2731 76
all 2732
imp 2733 76
imp 2734 76
all 2735
imp 2736 76
imp 2695 2737
imp 2738 76
imp 2691 2739
imp 2740 76
imp 2741 2122
imp 2742 76
imp 2743 76
imp 757 2744
imp 2745 76
imp 2746 76
all 2747
imp 2748 76
imp 2749 76
all 2750
imp 2751 76
imp 2685 2752
imp 2685 76
imp 2754 161
imp 2755 76
imp 2753 2756
imp 2757 76
imp 2758 704
imp 2759 76
imp 2760 76
imp 371 2761
imp 2762 76
imp 2763 76
all 2764
imp 2765 76
imp 2766 76
all 2767
imp 2768 76
imp 2684 2769
all 2770
imp 2771 76
imp 2680 2772
imp 2773 76
imp 2774 76
imp 337 2775
imp 2776 76
imp 2777 76
all 2778
imp 2779 76
imp 2780 76
all 2781
imp 2782 76
= 99 114
* 397 355
s 2785
= 147 2786
imp 2787 76
all 2788
imp 2789 76
* 1 2786
+ 2791 17
= 193 2792
imp 2793 76
all 2794
imp 2795 76
imp 2796 76
imp 2790 2797
imp 2798 76
= 886 199
imp 2800 76
all 2801
imp 2802 76
imp 2803 161
+ 199 1
= 2805 295
imp 2806 76
all 2807
imp 2808 76
+ 355 99
= 2810 437
= 147 742
imp 2812 76
all 2813
imp 2814 76
imp 2815 289
all 2816
all 2817
* 877 5
s 2819
= 339 2820
imp 2821 76
all 2822
imp 2823 76
* 1 2820
+ 2825 114
= 17 2826
imp 2827 76
all 2828
imp 2829 76
imp 2830 76
imp 2824 2831
imp 2832 76
imp 2833 76
imp 2818 2834
imp 2835 76
imp 2836 76
imp 250 2837
imp 2838 76
imp 2839 76
all 2840
imp 2841 76
imp 2842 76
all 2843
imp 2844 76
imp 2845 623
imp 2846 76
imp 2847 76
imp 1315 2848
imp 2849 76
imp 2850 76
imp 2811 2851
imp 2852 76
imp 2853 76
all 2854
imp 2855 76
imp 2856 76
all 2857
imp 2858 76
imp 2859 76
all 2860
imp 2861 76
imp 2862 76
all 2863
imp 2864 76
imp 2809 2865
imp 2866 76
imp 2804 2867
imp 2868 76
imp 2869 2122
imp 2870 76
imp 2871 76
imp 2799 2872
imp 2873 76
imp 2874 76
all 2875
imp 2876 76
imp 2877 76
all 2878
imp 2879 76
imp 2784 2880
imp 2784 76
imp 2882 161
imp 2883 76
imp 2881 2884
imp 2885 76
= 17 8
imp 2887 76
imp 2886 2888
imp 2889 76
imp 2890 76
imp 2783 2891
imp 2892 76
imp 2893 76
all 2894
imp 2895 76
imp 2896 76
all 2897
imp 2898 76
imp 2668 2899
all 2900
all 2901
all 2902
all 2903
all 2904
all 2905
* 338 199
s 2907
= 147 2908
imp 2909 76
all 2910
imp 2911 76
* 1 2908
+ 2913 17
= 206 2914
imp 2915 76
all 2916
imp 2917 76
imp 2918 76
imp 2912 2919
imp 2920 76
= 294 114
imp 2922 76
all 2923
imp 2924 76
imp 2925 161
= 115 222
imp 2927 76
all 2928
imp 2929 76
+ 206 99
= 2931 295
= 294 2071
imp 2933 76
all 2934
imp 2935 76
+ 2076 222
= 17 2937
imp 2938 76
all 2939
imp 2940 76
imp 2941 76
imp 2936 2942
imp 2943 76
imp 2944 76
imp 2069 2945
imp 2946 76
imp 2947 76
imp 250 2948
imp 2949 76
imp 2950 76
all 2951
imp 2952 76
imp 2953 76
all 2954
imp 2955 76
= 339 1208
imp 2957 76
all 2958
imp 2959 76
+ 1213 114
= 17 2961
imp 2962 76
all 2963
imp 2964 76
imp 2965 76
imp 2960 2966
imp 2967 76
imp 2968 76
imp 1206 2969
imp 2970 76
imp 2971 76
imp 250 2972
imp 2973 76
imp 2974 76
all 2975
imp 2976 76
imp 2977 76
all 2978
imp 2979 76
imp 2980 623
imp 2981 76
imp 2982 76
imp 2956 2983
imp 2984 76
imp 2985 76
imp 2932 2986
imp 2987 76
imp 2988 76
all 2989
imp 2990 76
imp 2991 76
all 2992
imp 2993 76
imp 2994 76
all 2995
imp 2996 76
imp 2997 76
all 2998
imp 2999 76
imp 2930 3000
imp 3001 76
imp 2926 3002
imp 3003 76
imp 3004 2122
imp 3005 76
imp 3006 76
imp 2921 3007
imp 3008 76
imp 3009 76
all 3010
imp 3011 76
imp 3012 76
all 3013
imp 3014 76
imp 3015 76
all 3016
imp 3017 76
all 3018
all 3019
all 3020
all 3021
imp 2560 3022
= 17 295
* 293 428
s 3025
= 147 3026
imp 3027 76
all 3028
imp 3029 76
* 1 3026
+ 3031 17
= 742 3032
imp 3033 76
all 3034
imp 3035 76
imp 3036 76
imp 3030 3037
imp 3038 76
+ 877 1
= 3040 222
imp 3041 76
all 3042
imp 3043 76
imp 3044 161
= 2032 504
imp 3046 76
all 3047
imp 3048 76
= 2037 555
= 147 506
imp 3051 76
all 3052
imp 3053 76
imp 3054 289
all 3055
all 3056
* 1537 5
s 3058
= 294 3059
imp 3060 76
all 3061
imp 3062 76
* 1 3059
+ 3064 222
= 17 3065
imp 3066 76
all 3067
imp 3068 76
imp 3069 76
imp 3063 3070
imp 3071 76
imp 3072 76
imp 3057 3073
imp 3074 76
imp 3075 76
imp 250 3076
imp 3077 76
imp 3078 76
all 3079
imp 3080 76
imp 3081 76
all 3082
imp 3083 76
imp 3084 2099
imp 3085 76
imp 3086 76
imp 3050 3087
imp 3088 76
imp 3089 76
all 3090
imp 3091 76
imp 3092 76
all 3093
imp 3094 76
imp 3095 76
all 3096
imp 3097 76
imp 3098 76
all 3099
imp 3100 76
imp 3049 3101
imp 3102 76
imp 3045 3103
imp 3104 76
imp 3105 2122
imp 3106 76
imp 3107 76
imp 3039 3108
imp 3109 76
imp 3110 76
all 3111
imp 3112 76
imp 3113 76
all 3114
imp 3115 76
imp 3024 3116
imp 3024 76
imp 3118 161
imp 3119 76
imp 3117 3120
imp 3121 76
imp 3122 704
imp 3123 76
imp 3124 76
imp 371 3125
imp 3126 76
imp 3127 76
all 3128
imp 3129 76
imp 3130 76
all 3131
imp 3132 76
imp 1771 3133
all 3134
imp 3135 76
imp 2438 3136
imp 3137 76
imp 3138 76
imp 337 3139
imp 3140 76
imp 3141 76
all 3142
imp 3143 76
imp 3144 76
all 3145
imp 3146 76
= 339 17
imp 3148 76
all 3149
imp 3150 76
= 1 17
imp 3151 3152
= 25 114
imp 3154 76
all 3155
imp 3156 76
imp 3157 161
imp 3158 76
imp 3153 3159
imp 3160 76
imp 3147 3161
all 3162
all 3163
imp 3015 3164
all 3165
all 3166
all 3167
all 3168
all 3169
imp 3170 3170
imp 2925 468
imp 2980 1432
imp 3173 76
imp 3174 76
imp 2956 3175
imp 3176 76
imp 3177 76
imp 2932 3178
imp 3179 76
imp 3180 76
all 3181
imp 3182 76
imp 3183 76
all 3184
imp 3185 76
imp 3186 76
all 3187
imp 3188 76
imp 3189 76
all 3190
imp 3191 76
imp 2930 3192
imp 3193 76
imp 3172 3194
imp 3195 76
= 294 99
imp 3197 76
all 3198
imp 3199 76
imp 3200 161
= 100 222
imp 3202 76
all 3203
imp 3204 76
+ 199 99
= 3206 295
= 147 437
imp 3208 76
all 3209
imp 3210 76
imp 3211 289
all 3212
all 3213
= 339 905
imp 3215 76
all 3216
imp 3217 76
+ 910 114
= 17 3219
imp 3220 76
all 3221
imp 3222 76
imp 3223 76
imp 3218 3224
imp 3225 76
imp 3226 76
imp 3214 3227
imp 3228 76
imp 3229 76
imp 250 3230
imp 3231 76
imp 3232 76
all 3233
imp 3234 76
imp 3235 76
all 3236
imp 3237 76
imp 3238 623
imp 3239 76
imp 3240 76
imp 2956 3241
imp 3242 76
imp 3243 76
imp 3207 3244
imp 3245 76
imp 3246 76
all 3247
imp 3248 76
imp 3249 76
all 3250
imp 3251 76
imp 3252 76
all 3253
imp 3254 76
imp 3255 76
all 3256
imp 3257 76
imp 3205 3258
imp 3259 76
imp 3201 3260
imp 3261 76
imp 3262 91
imp 3196 3263
all 3264
all 3265
imp 2887 3266
all 3267
all 3268
all 3269
imp 3270 3270
+ 193 1
= 3272 437
imp 3273 76
all 3274
imp 3275 76
+ 355 114
= 3277 193
imp 3276 3278
= 2455 193
imp 3280 76
all 3281
imp 3282 76
= 114 194
imp 3283 3284
imp 3285 76
imp 3279 3286
imp 3287 76
= 147 1841
imp 3289 76
all 3290
imp 3291 76
+ 1846 17
= 437 3293
imp 3294 76
all 3295
imp 3296 76
imp 3297 76
imp 3292 3298
imp 3299 76
= 2686 206
imp 3301 76
all 3302
imp 3303 76
imp 3304 161
= 1274 428
imp 3306 76
all 3307
imp 3308 76
= 1279 372
imp 1349 623
imp 3311 76
imp 3312 76
imp 2720 3313
imp 3314 76
imp 3315 76
imp 3310 3316
imp 3317 76
imp 3318 76
all 3319
imp 3320 76
imp 3321 76
all 3322
imp 3323 76
imp 3324 76
all 3325
imp 3326 76
imp 3327 76
all 3328
imp 3329 76
imp 3309 3330
imp 3331 76
imp 3305 3332
imp 3333 76
= 222 52
imp 3335 76
imp 3334 3336
imp 3337 76
imp 3338 76
imp 3300 3339
imp 3340 76
imp 3341 76
all 3342
imp 3343 76
imp 3344 76
all 3345
imp 3346 76
= 147 1907
imp 3348 76
all 3349
imp 3350 76
+ 1912 17
= 355 3352
imp 3353 76
all 3354
imp 3355 76
imp 3356 76
imp 3351 3357
imp 3358 76
imp 3334 649
imp 3360 76
imp 3361 76
imp 3359 3362
imp 3363 76
imp 3364 76
all 3365
imp 3366 76
imp 3367 76
all 3368
imp 3369 76
= 339 1490
imp 3371 76
all 3372
imp 3373 76
+ 1495 114
= 17 3375
imp 3376 76
all 3377
imp 3378 76
imp 3379 76
imp 3374 3380
imp 3381 76
= 7 1288
imp 3383 76
all 3384
imp 3385 76
+ 1537 1
= 3387 222
imp 3388 76
all 3389
imp 3390 76
imp 3391 161
= 2032 1073
imp 3393 76
all 3394
imp 3395 76
= 2037 389
v n26
= 147 3398
imp 3399 76
all 3400
imp 3401 76
imp 3402 289
all 3403
all 3404
v n24
s 3406
* 3407 5
s 3408
= 294 3409
imp 3410 76
all 3411
imp 3412 76
* 1 3409
+ 3414 222
= 17 3415
imp 3416 76
all 3417
imp 3418 76
imp 3419 76
imp 3413 3420
imp 3421 76
imp 3422 76
imp 3405 3423
imp 3424 76
imp 3425 76
imp 250 3426
imp 3427 76
imp 3428 76
all 3429
imp 3430 76
imp 3431 76
all 3432
imp 3433 76
imp 3434 2099
imp 3435 76
imp 3436 76
imp 3397 3437
imp 3438 76
imp 3439 76
all 3440
imp 3441 76
imp 3442 76
all 3443
imp 3444 76
imp 3445 76
all 3446
imp 3447 76
imp 3448 76
all 3449
imp 3450 76
imp 3396 3451
imp 3452 76
imp 3392 3453
imp 3454 76
imp 3455 2122
imp 3456 76
imp 3457 76
imp 2185 3458
imp 3459 76
imp 3460 76
all 3461
imp 3462 76
imp 3463 76
all 3464
imp 3465 76
imp 2685 3466
imp 3467 2756
imp 3468 76
imp 3469 704
imp 3470 76
imp 3471 76
imp 371 3472
imp 3473 76
imp 3474 76
all 3475
imp 3476 76
imp 3477 76
all 3478
imp 3479 76
imp 3386 3480
all 3481
imp 3482 76
imp 3382 3483
imp 3484 76
imp 3485 76
imp 337 3486
imp 3487 76
imp 3488 76
all 3489
imp 3490 76
imp 3491 76
all 3492
imp 3493 76
= 192 1490
imp 3495 76
all 3496
imp 3497 76
+ 1495 99
= 17 3499
imp 3500 76
all 3501
imp 3502 76
imp 3503 76
imp 3498 3504
imp 3505 76
imp 3039 3458
imp 3507 76
imp 3508 76
all 3509
imp 3510 76
imp 3511 76
all 3512
imp 3513 76
imp 2685 3514
imp 3515 2756
imp 3516 76
imp 3517 704
imp 3518 76
imp 3519 76
imp 371 3520
imp 3521 76
imp 3522 76
all 3523
imp 3524 76
imp 3525 76
all 3526
imp 3527 76
imp 3386 3528
all 3529
imp 3530 76
imp 3506 3531
imp 3532 76
imp 3533 76
imp 337 3534
imp 3535 76
imp 3536 76
all 3537
imp 3538 76
imp 3539 76
all 3540
imp 3541 76
= 5 99
= 2686 504
imp 3544 76
all 3545
imp 3546 76
imp 3547 468
+ 504 1
= 3549 428
imp 3550 76
all 3551
imp 3552 76
+ 555 99
= 3554 372
= 339 3059
imp 3556 76
all 3557
imp 3558 76
+ 3064 114
= 17 3560
imp 3561 76
all 3562
imp 3563 76
imp 3564 76
imp 3559 3565
imp 3566 76
imp 3567 76
imp 3057 3568
imp 3569 76
imp 3570 76
imp 250 3571
imp 3572 76
imp 3573 76
all 3574
imp 3575 76
imp 3576 76
all 3577
imp 3578 76
imp 3579 1432
imp 3580 76
imp 3581 76
imp 2720 3582
imp 3583 76
imp 3584 76
imp 3555 3585
imp 3586 76
imp 3587 76
all 3588
imp 3589 76
imp 3590 76
all 3591
imp 3592 76
imp 3593 76
all 3594
imp 3595 76
imp 3596 76
all 3597
imp 3598 76
imp 3553 3599
imp 3600 76
imp 3548 3601
imp 3602 76
imp 3334 178
imp 3604 76
imp 3605 76
imp 3603 3606
imp 3607 76
imp 3608 76
all 3609
imp 3610 76
imp 3611 76
all 3612
imp 3613 76
imp 3614 76
imp 3152 3615
imp 3616 76
imp 3617 76
imp 3543 3618
imp 3619 76
imp 3276 3620
imp 468 162
imp 3622 76
imp 3283 3623
imp 3624 76
imp 3621 3625
imp 3626 76
imp 3627 76
imp 3542 3628
imp 3629 76
imp 3630 76
imp 3494 3631
imp 3632 76
imp 3633 76
imp 3370 3634
imp 3635 76
imp 3636 76
imp 3347 3637
imp 3638 76
imp 3639 76
imp 3288 3640
imp 3641 76
imp 3642 76
all 3643
imp 3644 76
imp 3645 76
all 3646
imp 3647 76
imp 3648 76
all 3649
imp 3650 76
imp 3651 76
all 3652
imp 3653 76
imp 3654 76
all 3655
imp 3656 76
all 3657
all 3658
all 3659
all 3660
all 3661
all 3662
imp 2560 3663
imp 3170 3664
imp 3270 3665
= 192 491
imp 3667 76
all 3668
imp 3669 76
imp 3670 816
all 3671
all 3672
all 3673
= 903 522
imp 3675 76
all 3676
imp 3677 76
+ 527 206
= 17 3679
imp 3680 76
all 3681
imp 3682 76
imp 3683 76
imp 3678 3684
imp 3685 76
imp 3686 76
imp 517 3687
imp 3688 76
imp 3689 76
imp 250 3690
imp 3691 76
imp 3692 76
all 3693
imp 3694 76
imp 3695 76
all 3696
imp 3697 76
imp 3698 1869
imp 3699 76
imp 3700 76
all 3701
imp 3702 76
imp 3703 76
all 3704
imp 3705 76
imp 3706 76
all 3707
imp 3708 76
imp 3709 76
all 3710
imp 3711 76
imp 3712 76
all 3713
imp 3714 76
imp 1727 3715
imp 1395 3716
all 3717
all 3718
imp 3698 1932
imp 3720 76
imp 3721 76
all 3722
imp 3723 76
imp 3724 76
all 3725
imp 3726 76
imp 3727 76
all 3728
imp 3729 76
imp 3730 76
all 3731
imp 3732 76
imp 3733 76
all 3734
imp 3735 76
imp 1905 3736
imp 1395 3737
all 3738
all 3739
= 147 1537
imp 3741 76
all 3742
imp 3743 76
imp 3744 289
all 3745
all 3746
s 1391
* 3748 5
s 3749
= 1961 3750
imp 3751 76
all 3752
imp 3753 76
* 1 3750
+ 3755 555
= 17 3756
imp 3757 76
all 3758
imp 3759 76
imp 3760 76
imp 3754 3761
imp 3762 76
imp 3763 76
imp 3747 3764
imp 3765 76
imp 3766 76
imp 250 3767
imp 3768 76
imp 3769 76
all 3770
imp 3771 76
imp 3772 76
all 3773
imp 3774 76
= 100 491
imp 3776 76
all 3777
imp 3778 76
imp 3779 2223
all 3780
all 3781
all 3782
imp 3783 76
imp 3775 3784
imp 3785 76
imp 3786 76
imp 3740 3787
imp 3788 76
imp 3789 76
imp 3719 3790
imp 3791 76
imp 3792 76
imp 3674 3793
imp 3794 76
imp 3795 76
all 3796
imp 3797 76
imp 3798 76
all 3799
imp 3800 76
imp 3801 76
all 3802
imp 3803 76
imp 3804 76
all 3805
imp 3806 76
= 147 877
imp 3808 76
all 3809
imp 3810 76
imp 3811 2305
all 3812
all 3813
imp 3811 2344
all 3815
all 3816
= 100 429
imp 3818 76
all 3819
imp 3820 76
imp 3821 2362
all 3822
all 3823
all 3824
imp 3825 76
imp 3817 3826
imp 3827 76
imp 3828 76
imp 3814 3829
imp 3830 76
imp 3831 76
imp 3807 3832
imp 3833 76
imp 3834 76
all 3835
imp 3836 76
imp 3837 76
all 3838
imp 3839 76
imp 3840 76
all 3841
imp 3842 76
imp 3843 76
all 3844
imp 3845 76
= 2805 504
imp 3847 76
all 3848
imp 3849 76
+ 222 114
= 3851 437
imp 3850 3852
= 3040 199
imp 3854 76
all 3855
imp 3856 76
= 114 438
imp 3857 3858
imp 3859 76
imp 3853 3860
imp 3861 76
* 821 437
s 3863
= 147 3864
imp 3865 76
all 3866
imp 3867 76
* 1 3864
+ 3869 17
= 504 3870
imp 3871 76
all 3872
imp 3873 76
imp 3874 76
imp 3868 3875
imp 3876 76
+ 1288 1
= 3878 206
imp 3879 76
all 3880
imp 3881 76
imp 3882 161
= 1274 742
imp 3884 76
all 3885
imp 3886 76
= 1279 379
v n22
= 147 3889
imp 3890 76
all 3891
imp 3892 76
imp 3893 289
all 3894
all 3895
* 507 5
s 3897
= 294 3898
imp 3899 76
all 3900
imp 3901 76
* 1 3898
+ 3903 222
= 17 3904
imp 3905 76
all 3906
imp 3907 76
imp 3908 76
imp 3902 3909
imp 3910 76
imp 3911 76
imp 3896 3912
imp 3913 76
imp 3914 76
imp 250 3915
imp 3916 76
imp 3917 76
all 3918
imp 3919 76
imp 3920 76
all 3921
imp 3922 76
imp 3923 3313
imp 3924 76
imp 3925 76
imp 3888 3926
imp 3927 76
imp 3928 76
all 3929
imp 3930 76
imp 3931 76
all 3932
imp 3933 76
imp 3934 76
all 3935
imp 3936 76
imp 3937 76
all 3938
imp 3939 76
imp 3887 3940
imp 3941 76
imp 3883 3942
imp 3943 76
imp 3944 3336
imp 3945 76
imp 3946 76
imp 3877 3947
imp 3948 76
imp 3949 76
all 3950
imp 3951 76
imp 3952 76
all 3953
imp 3954 76
* 821 355
s 3956
= 147 3957
imp 3958 76
all 3959
imp 3960 76
* 1 3957
+ 3962 17
= 193 3963
imp 3964 76
all 3965
imp 3966 76
imp 3967 76
imp 3961 3968
imp 3969 76
imp 3944 649
imp 3971 76
imp 3972 76
imp 3970 3973
imp 3974 76
imp 3975 76
all 3976
imp 3977 76
imp 3978 76
all 3979
imp 3980 76
= 339 1401
imp 3982 76
all 3983
imp 3984 76
+ 1406 114
= 17 3986
imp 3987 76
all 3988
imp 3989 76
imp 3990 76
imp 3985 3991
imp 3992 76
= 7 556
imp 3994 76
all 3995
imp 3996 76
+ 400 1
= 3998 222
imp 3999 76
all 4000
imp 4001 76
imp 4002 161
= 2032 399
imp 4004 76
all 4005
imp 4006 76
= 2037 3889
v n27
= 147 4009
imp 4010 76
all 4011
imp 4012 76
imp 4013 289
all 4014
all 4015
* 510 5
s 4017
= 294 4018
imp 4019 76
all 4020
imp 4021 76
* 1 4018
+ 4023 222
= 17 4024
imp 4025 76
all 4026
imp 4027 76
imp 4028 76
imp 4022 4029
imp 4030 76
imp 4031 76
imp 4016 4032
imp 4033 76
imp 4034 76
imp 250 4035
imp 4036 76
imp 4037 76
all 4038
imp 4039 76
imp 4040 76
all 4041
imp 4042 76
imp 4043 2099
imp 4044 76
imp 4045 76
imp 4008 4046
imp 4047 76
imp 4048 76
all 4049
imp 4050 76
imp 4051 76
all 4052
imp 4053 76
imp 4054 76
all 4055
imp 4056 76
imp 4057 76
all 4058
imp 4059 76
imp 4007 4060
imp 4061 76
imp 4003 4062
imp 4063 76
imp 4064 2122
imp 4065 76
imp 4066 76
imp 388 4067
imp 4068 76
imp 4069 76
all 4070
imp 4071 76
imp 4072 76
all 4073
imp 4074 76
imp 2685 4075
imp 4076 2756
imp 4077 76
imp 4078 704
imp 4079 76
imp 4080 76
imp 371 4081
imp 4082 76
imp 4083 76
all 4084
imp 4085 76
imp 4086 76
all 4087
imp 4088 76
imp 3997 4089
all 4090
imp 4091 76
imp 3993 4092
imp 4093 76
imp 4094 76
imp 337 4095
imp 4096 76
imp 4097 76
all 4098
imp 4099 76
imp 4100 76
all 4101
imp 4102 76
= 192 1401
imp 4104 76
all 4105
imp 4106 76
+ 1406 99
= 17 4108
imp 4109 76
all 4110
imp 4111 76
imp 4112 76
imp 4107 4113
imp 4114 76
imp 757 4067
imp 4116 76
imp 4117 76
all 4118
imp 4119 76
imp 4120 76
all 4121
imp 4122 76
imp 2685 4123
imp 4124 2756
imp 4125 76
imp 4126 704
imp 4127 76
imp 4128 76
imp 371 4129
imp 4130 76
imp 4131 76
all 4132
imp 4133 76
imp 4134 76
all 4135
imp 4136 76
imp 3997 4137
all 4138
imp 4139 76
imp 4115 4140
imp 4141 76
imp 4142 76
imp 337 4143
imp 4144 76
imp 4145 76
all 4146
imp 4147 76
imp 4148 76
all 4149
imp 4150 76
= 3878 295
imp 4152 76
all 4153
imp 4154 76
imp 4155 468
+ 295 1
= 4157 742
imp 4158 76
all 4159
imp 4160 76
+ 437 99
= 4162 379
= 339 1290
imp 4164 76
all 4165
imp 4166 76
+ 1295 114
= 17 4168
imp 4169 76
all 4170
imp 4171 76
imp 4172 76
imp 4167 4173
imp 4174 76
imp 4175 76
imp 1287 4176
imp 4177 76
imp 4178 76
imp 250 4179
imp 4180 76
imp 4181 76
all 4182
imp 4183 76
imp 4184 76
all 4185
imp 4186 76
imp 4187 1432
imp 4188 76
imp 4189 76
imp 3923 4190
imp 4191 76
imp 4192 76
imp 4163 4193
imp 4194 76
imp 4195 76
all 4196
imp 4197 76
imp 4198 76
all 4199
imp 4200 76
imp 4201 76
all 4202
imp 4203 76
imp 4204 76
all 4205
imp 4206 76
imp 4161 4207
imp 4208 76
imp 4156 4209
imp 4210 76
imp 3944 178
imp 4212 76
imp 4213 76
imp 4211 4214
imp 4215 76
imp 4216 76
all 4217
imp 4218 76
imp 4219 76
all 4220
imp 4221 76
imp 4222 76
imp 3152 4223
imp 4224 76
imp 4225 76
imp 3543 4226
imp 4227 76
imp 3850 4228
imp 3857 3623
imp 4230 76
imp 4229 4231
imp 4232 76
imp 4233 76
imp 4151 4234
imp 4235 76
imp 4236 76
imp 4103 4237
imp 4238 76
imp 4239 76
imp 3981 4240
imp 4241 76
imp 4242 76
imp 3955 4243
imp 4244 76
imp 4245 76
imp 3862 4246
imp 4247 76
imp 4248 76
all 4249
imp 4250 76
imp 4251 76
all 4252
imp 4253 76
imp 4254 76
all 4255
imp 4256 76
imp 4257 76
all 4258
imp 4259 76
imp 4260 76
all 4261
imp 4262 76
all 4263
imp 4264 76
imp 3846 4265
imp 4266 76
imp 4267 76
all 4268
imp 4269 76
imp 4270 76
all 4271
imp 4272 76
imp 4273 76
all 4274
imp 4275 76
imp 4276 76
all 4277
imp 4278 76
imp 4279 76
all 4280
imp 4281 76
all 4282
imp 2560 4283
imp 3170 4284
imp 3270 4285
imp 2403 4286
hyp
mp 1703 4288 4288
mp 1703 4288 4289
mp 2403 4288 4288
mp 3270 4291 4288
mp 3170 4292 4288
mp 2560 4293 4288
mp 4283 4290 4294
intro 4295
intro 4296
intro 4297
intro 4298
intro 4299
intro 4300
intro 4301
imp 3846 76
all 4303
imp 4304 76
imp 4305 76
all 4306
imp 4307 76
imp 4308 76
all 4309
imp 4310 76
imp 4311 76
all 4312
imp 4313 76
imp 4314 76
all 4315
spec 2402 163 4291
= 192 1537
imp 4318 76
all 4319
imp 4320 76
imp 4321 816
all 4322
all 4323
all 4324
= 147 491
imp 4326 76
all 4327
imp 4328 76
s 3398
= 147 4330
imp 4331 76
all 4332
imp 4333 76
imp 4334 289
all 4335
all 4336
s 3407
* 4338 5
s 4339
= 903 4340
imp 4341 76
all 4342
imp 4343 76
* 1 4340
+ 4345 206
= 17 4346
imp 4347 76
all 4348
imp 4349 76
imp 4350 76
imp 4344 4351
imp 4352 76
imp 4353 76
imp 4337 4354
imp 4355 76
imp 4356 76
imp 250 4357
imp 4358 76
imp 4359 76
all 4360
imp 4361 76
imp 4362 76
all 4363
imp 4364 76
imp 4365 1869
imp 4366 76
imp 4367 76
all 4368
imp 4369 76
imp 4370 76
all 4371
imp 4372 76
imp 4373 76
all 4374
imp 4375 76
imp 4376 76
all 4377
imp 4378 76
imp 4379 76
all 4380
imp 4381 76
imp 1727 4382
imp 4329 4383
all 4384
all 4385
imp 4365 1932
imp 4387 76
imp 4388 76
all 4389
imp 4390 76
imp 4391 76
all 4392
imp 4393 76
imp 4394 76
all 4395
imp 4396 76
imp 4397 76
all 4398
imp 4399 76
imp 4400 76
all 4401
imp 4402 76
imp 1905 4403
imp 4329 4404
all 4405
all 4406
= 147 400
imp 4408 76
all 4409
imp 4410 76
imp 4411 289
all 4412
all 4413
* 492 5
s 4415
= 1961 4416
imp 4417 76
all 4418
imp 4419 76
* 1 4416
+ 4421 555
= 17 4422
imp 4423 76
all 4424
imp 4425 76
imp 4426 76
imp 4420 4427
imp 4428 76
imp 4429 76
imp 4414 4430
imp 4431 76
imp 4432 76
imp 250 4433
imp 4434 76
imp 4435 76
all 4436
imp 4437 76
imp 4438 76
all 4439
imp 4440 76
= 100 1537
imp 4442 76
all 4443
imp 4444 76
imp 4445 2223
all 4446
all 4447
all 4448
imp 4449 76
imp 4441 4450
imp 4451 76
imp 4452 76
imp 4407 4453
imp 4454 76
imp 4455 76
imp 4386 4456
imp 4457 76
imp 4458 76
imp 4325 4459
imp 4460 76
imp 4461 76
all 4462
imp 4463 76
imp 4464 76
all 4465
imp 4466 76
imp 4467 76
all 4468
imp 4469 76
imp 4470 76
all 4471
imp 4472 76
imp 433 2305
all 4474
all 4475
imp 433 2344
all 4477
all 4478
= 100 1288
imp 4480 76
all 4481
imp 4482 76
imp 4483 2362
all 4484
all 4485
all 4486
imp 4487 76
imp 4479 4488
imp 4489 76
imp 4490 76
imp 4476 4491
imp 4492 76
imp 4493 76
imp 4473 4494
imp 4495 76
imp 4496 76
all 4497
imp 4498 76
imp 4499 76
all 4500
imp 4501 76
imp 4502 76
all 4503
imp 4504 76
imp 4505 76
all 4506
imp 4507 76
= 2805 428
imp 4509 76
all 4510
imp 4511 76
= 3851 504
imp 4512 4513
= 2686 199
imp 4515 76
all 4516
imp 4517 76
= 114 877
imp 4518 4519
imp 4520 76
imp 4514 4521
imp 4522 76
= 1961 206
imp 4524 76
all 4525
imp 4526 76
imp 4527 161
= 1274 555
imp 4529 76
all 4530
imp 4531 76
= 1279 1073
= 147 518
imp 4534 76
all 4535
imp 4536 76
imp 4537 289
all 4538
all 4539
s 389
* 4541 5
s 4542
= 294 4543
imp 4544 76
all 4545
imp 4546 76
* 1 4543
+ 4548 222
= 17 4549
imp 4550 76
all 4551
imp 4552 76
imp 4553 76
imp 4547 4554
imp 4555 76
imp 4556 76
imp 4540 4557
imp 4558 76
imp 4559 76
imp 250 4560
imp 4561 76
imp 4562 76
all 4563
imp 4564 76
imp 4565 76
all 4566
imp 4567 76
imp 4568 3313
imp 4569 76
imp 4570 76
imp 4533 4571
imp 4572 76
imp 4573 76
all 4574
imp 4575 76
imp 4576 76
all 4577
imp 4578 76
imp 4579 76
all 4580
imp 4581 76
imp 4582 76
all 4583
imp 4584 76
imp 4532 4585
imp 4586 76
imp 4528 4587
imp 4588 76
imp 4589 3336
imp 4590 76
imp 4591 76
imp 3877 4592
imp 4593 76
imp 4594 76
all 4595
imp 4596 76
imp 4597 76
all 4598
imp 4599 76
imp 4589 649
imp 4601 76
imp 4602 76
imp 3970 4603
imp 4604 76
imp 4605 76
all 4606
imp 4607 76
imp 4608 76
all 4609
imp 4610 76
s 556
* 4612 5
s 4613
= 339 4614
imp 4615 76
all 4616
imp 4617 76
* 1 4614
+ 4619 114
= 17 4620
imp 4621 76
all 4622
imp 4623 76
imp 4624 76
imp 4618 4625
imp 4626 76
= 7 1391
imp 4628 76
all 4629
imp 4630 76
+ 507 1
= 4632 222
imp 4633 76
all 4634
imp 4635 76
imp 4636 161
= 2032 506
imp 4638 76
all 4639
imp 4640 76
= 2037 518
v n28
= 147 4643
imp 4644 76
all 4645
imp 4646 76
imp 4647 289
all 4648
all 4649
* 4330 5
s 4651
= 294 4652
imp 4653 76
all 4654
imp 4655 76
* 1 4652
+ 4657 222
= 17 4658
imp 4659 76
all 4660
imp 4661 76
imp 4662 76
imp 4656 4663
imp 4664 76
imp 4665 76
imp 4650 4666
imp 4667 76
imp 4668 76
imp 250 4669
imp 4670 76
imp 4671 76
all 4672
imp 4673 76
imp 4674 76
all 4675
imp 4676 76
imp 4677 2099
imp 4678 76
imp 4679 76
imp 4642 4680
imp 4681 76
imp 4682 76
all 4683
imp 4684 76
imp 4685 76
all 4686
imp 4687 76
imp 4688 76
all 4689
imp 4690 76
imp 4691 76
all 4692
imp 4693 76
imp 4641 4694
imp 4695 76
imp 4637 4696
imp 4697 76
imp 4698 2122
imp 4699 76
imp 4700 76
imp 388 4701
imp 4702 76
imp 4703 76
all 4704
imp 4705 76
imp 4706 76
all 4707
imp 4708 76
imp 2685 4709
imp 4710 2756
imp 4711 76
imp 4712 704
imp 4713 76
imp 4714 76
imp 371 4715
imp 4716 76
imp 4717 76
all 4718
imp 4719 76
imp 4720 76
all 4721
imp 4722 76
imp 4631 4723
all 4724
imp 4725 76
imp 4627 4726
imp 4727 76
imp 4728 76
imp 337 4729
imp 4730 76
imp 4731 76
all 4732
imp 4733 76
imp 4734 76
all 4735
imp 4736 76
= 192 4614
imp 4738 76
all 4739
imp 4740 76
+ 4619 99
= 17 4742
imp 4743 76
all 4744
imp 4745 76
imp 4746 76
imp 4741 4747
imp 4748 76
imp 757 4701
imp 4750 76
imp 4751 76
all 4752
imp 4753 76
imp 4754 76
all 4755
imp 4756 76
imp 2685 4757
imp 4758 2756
imp 4759 76
imp 4760 704
imp 4761 76
imp 4762 76
imp 371 4763
imp 4764 76
imp 4765 76
all 4766
imp 4767 76
imp 4768 76
all 4769
imp 4770 76
imp 4631 4771
all 4772
imp 4773 76
imp 4749 4774
imp 4775 76
imp 4776 76
imp 337 4777
imp 4778 76
imp 4779 76
all 4780
imp 4781 76
imp 4782 76
all 4783
imp 4784 76
= 1961 295
imp 4786 76
all 4787
imp 4788 76
imp 4789 468
= 4157 555
imp 4791 76
all 4792
imp 4793 76
= 4162 1073
imp 4568 4190
imp 4796 76
imp 4797 76
imp 4795 4798
imp 4799 76
imp 4800 76
all 4801
imp 4802 76
imp 4803 76
all 4804
imp 4805 76
imp 4806 76
all 4807
imp 4808 76
imp 4809 76
all 4810
imp 4811 76
imp 4794 4812
imp 4813 76
imp 4790 4814
imp 4815 76
imp 4589 178
imp 4817 76
imp 4818 76
imp 4816 4819
imp 4820 76
imp 4821 76
all 4822
imp 4823 76
imp 4824 76
all 4825
imp 4826 76
imp 4827 76
imp 3152 4828
imp 4829 76
imp 4830 76
imp 3543 4831
imp 4832 76
imp 4512 4833
imp 4518 3623
imp 4835 76
imp 4834 4836
imp 4837 76
imp 4838 76
imp 4785 4839
imp 4840 76
imp 4841 76
imp 4737 4842
imp 4843 76
imp 4844 76
imp 4611 4845
imp 4846 76
imp 4847 76
imp 4600 4848
imp 4849 76
imp 4850 76
imp 4523 4851
imp 4852 76
imp 4853 76
all 4854
imp 4855 76
imp 4856 76
all 4857
imp 4858 76
imp 4859 76
all 4860
imp 4861 76
imp 4862 76
all 4863
imp 4864 76
imp 4865 76
all 4866
imp 4867 76
all 4868
imp 4869 76
imp 4508 4870
imp 4871 76
imp 4872 76
all 4873
imp 4874 76
imp 4875 76
all 4876
imp 4877 76
imp 4878 76
all 4879
imp 4880 76
imp 4881 76
all 4882
imp 4883 76
imp 4884 76
all 4885
imp 4886 76
= 192 400
imp 4888 76
all 4889
imp 4890 76
imp 4891 816
all 4892
all 4893
all 4894
s 4009
= 147 4896
imp 4897 76
all 4898
imp 4899 76
imp 4900 289
all 4901
all 4902
s 510
* 4904 5
s 4905
= 903 4906
imp 4907 76
all 4908
imp 4909 76
* 1 4906
+ 4911 206
= 17 4912
imp 4913 76
all 4914
imp 4915 76
imp 4916 76
imp 4910 4917
imp 4918 76
imp 4919 76
imp 4903 4920
imp 4921 76
imp 4922 76
imp 250 4923
imp 4924 76
imp 4925 76
all 4926
imp 4927 76
imp 4928 76
all 4929
imp 4930 76
imp 4931 1869
imp 4932 76
imp 4933 76
all 4934
imp 4935 76
imp 4936 76
all 4937
imp 4938 76
imp 4939 76
all 4940
imp 4941 76
imp 4942 76
all 4943
imp 4944 76
imp 4945 76
all 4946
imp 4947 76
imp 1727 4948
imp 3744 4949
all 4950
all 4951
imp 4931 1932
imp 4953 76
imp 4954 76
all 4955
imp 4956 76
imp 4957 76
all 4958
imp 4959 76
imp 4960 76
all 4961
imp 4962 76
imp 4963 76
all 4964
imp 4965 76
imp 4966 76
all 4967
imp 4968 76
imp 1905 4969
imp 3744 4970
all 4971
all 4972
= 1961 1540
imp 4974 76
all 4975
imp 4976 76
+ 1545 555
= 17 4978
imp 4979 76
all 4980
imp 4981 76
imp 4982 76
imp 4977 4983
imp 4984 76
imp 4985 76
imp 1536 4986
imp 4987 76
imp 4988 76
imp 250 4989
imp 4990 76
imp 4991 76
all 4992
imp 4993 76
imp 4994 76
all 4995
imp 4996 76
= 100 400
imp 4998 76
all 4999
imp 5000 76
imp 5001 2223
all 5002
all 5003
all 5004
imp 5005 76
imp 4997 5006
imp 5007 76
imp 5008 76
imp 4973 5009
imp 5010 76
imp 5011 76
imp 4952 5012
imp 5013 76
imp 5014 76
imp 4895 5015
imp 5016 76
imp 5017 76
all 5018
imp 5019 76
imp 5020 76
all 5021
imp 5022 76
imp 5023 76
all 5024
imp 5025 76
imp 5026 76
all 5027
imp 5028 76
= 147 1288
imp 5030 76
all 5031
imp 5032 76
imp 5033 2305
all 5034
all 5035
imp 5033 2344
all 5037
all 5038
= 100 556
imp 5040 76
all 5041
imp 5042 76
imp 5043 2362
all 5044
all 5045
all 5046
imp 5047 76
imp 5039 5048
imp 5049 76
imp 5050 76
imp 5036 5051
imp 5052 76
imp 5053 76
imp 5029 5054
imp 5055 76
imp 5056 76
all 5057
imp 5058 76
imp 5059 76
all 5060
imp 5061 76
imp 5062 76
all 5063
imp 5064 76
imp 5065 76
all 5066
imp 5067 76
= 2805 742
imp 5069 76
all 5070
imp 5071 76
= 3851 428
imp 5072 5073
= 3878 199
imp 5075 76
all 5076
imp 5077 76
= 114 429
imp 5078 5079
imp 5080 76
imp 5074 5081
imp 5082 76
+ 1391 1
= 5084 206
imp 5085 76
all 5086
imp 5087 76
imp 5088 161
= 1274 372
imp 5090 76
all 5091
imp 5092 76
= 1279 399
= 147 3406
imp 5095 76
all 5096
imp 5097 76
imp 5098 289
all 5099
all 5100
s 3889
* 5102 5
s 5103
= 294 5104
imp 5105 76
all 5106
imp 5107 76
* 1 5104
+ 5109 222
= 17 5110
imp 5111 76
all 5112
imp 5113 76
imp 5114 76
imp 5108 5115
imp 5116 76
imp 5117 76
imp 5101 5118
imp 5119 76
imp 5120 76
imp 250 5121
imp 5122 76
imp 5123 76
all 5124
imp 5125 76
imp 5126 76
all 5127
imp 5128 76
imp 5129 3313
imp 5130 76
imp 5131 76
imp 5094 5132
imp 5133 76
imp 5134 76
all 5135
imp 5136 76
imp 5137 76
all 5138
imp 5139 76
imp 5140 76
all 5141
imp 5142 76
imp 5143 76
all 5144
imp 5145 76
imp 5093 5146
imp 5147 76
imp 5089 5148
imp 5149 76
imp 5150 3336
imp 5151 76
imp 5152 76
imp 3877 5153
imp 5154 76
imp 5155 76
all 5156
imp 5157 76
imp 5158 76
all 5159
imp 5160 76
imp 5150 649
imp 5162 76
imp 5163 76
imp 3970 5164
imp 5165 76
imp 5166 76
all 5167
imp 5168 76
imp 5169 76
all 5170
imp 5171 76
= 339 3750
imp 5173 76
all 5174
imp 5175 76
+ 3755 114
= 17 5177
imp 5178 76
all 5179
imp 5180 76
imp 5181 76
imp 5176 5182
imp 5183 76
= 7 491
imp 5185 76
all 5186
imp 5187 76
+ 4541 1
= 5189 222
imp 5190 76
all 5191
imp 5192 76
imp 5193 161
= 2032 389
imp 5195 76
all 5196
imp 5197 76
= 2037 3406
v n29
= 147 5200
imp 5201 76
all 5202
imp 5203 76
imp 5204 289
all 5205
all 5206
* 4896 5
s 5208
= 294 5209
imp 5210 76
all 5211
imp 5212 76
* 1 5209
+ 5214 222
= 17 5215
imp 5216 76
all 5217
imp 5218 76
imp 5219 76
imp 5213 5220
imp 5221 76
imp 5222 76
imp 5207 5223
imp 5224 76
imp 5225 76
imp 250 5226
imp 5227 76
imp 5228 76
all 5229
imp 5230 76
imp 5231 76
all 5232
imp 5233 76
imp 5234 2099
imp 5235 76
imp 5236 76
imp 5199 5237
imp 5238 76
imp 5239 76
all 5240
imp 5241 76
imp 5242 76
all 5243
imp 5244 76
imp 5245 76
all 5246
imp 5247 76
imp 5248 76
all 5249
imp 5250 76
imp 5198 5251
imp 5252 76
imp 5194 5253
imp 5254 76
imp 5255 2122
imp 5256 76
imp 5257 76
imp 388 5258
imp 5259 76
imp 5260 76
all 5261
imp 5262 76
imp 5263 76
all 5264
imp 5265 76
imp 2685 5266
imp 5267 2756
imp 5268 76
imp 5269 704
imp 5270 76
imp 5271 76
imp 371 5272
imp 5273 76
imp 5274 76
all 5275
imp 5276 76
imp 5277 76
all 5278
imp 5279 76
imp 5188 5280
all 5281
imp 5282 76
imp 5184 5283
imp 5284 76
imp 5285 76
imp 337 5286
imp 5287 76
imp 5288 76
all 5289
imp 5290 76
imp 5291 76
all 5292
imp 5293 76
= 192 3750
imp 5295 76
all 5296
imp 5297 76
+ 3755 99
= 17 5299
imp 5300 76
all 5301
imp 5302 76
imp 5303 76
imp 5298 5304
imp 5305 76
imp 757 5258
imp 5307 76
imp 5308 76
all 5309
imp 5310 76
imp 5311 76
all 5312
imp 5313 76
imp 2685 5314
imp 5315 2756
imp 5316 76
imp 5317 704
imp 5318 76
imp 5319 76
imp 371 5320
imp 5321 76
imp 5322 76
all 5323
imp 5324 76
imp 5325 76
all 5326
imp 5327 76
imp 5188 5328
all 5329
imp 5330 76
imp 5306 5331
imp 5332 76
imp 5333 76
imp 337 5334
imp 5335 76
imp 5336 76
all 5337
imp 5338 76
imp 5339 76
all 5340
imp 5341 76
= 5084 295
imp 5343 76
all 5344
imp 5345 76
imp 5346 468
= 4157 372
imp 5348 76
all 5349
imp 5350 76
= 4162 399
imp 5129 4190
imp 5353 76
imp 5354 76
imp 5352 5355
imp 5356 76
imp 5357 76
all 5358
imp 5359 76
imp 5360 76
all 5361
imp 5362 76
imp 5363 76
all 5364
imp 5365 76
imp 5366 76
all 5367
imp 5368 76
imp 5351 5369
imp 5370 76
imp 5347 5371
imp 5372 76
imp 5150 178
imp 5374 76
imp 5375 76
imp 5373 5376
imp 5377 76
imp 5378 76
all 5379
imp 5380 76
imp 5381 76
all 5382
imp 5383 76
imp 5384 76
imp 3152 5385
imp 5386 76
imp 5387 76
imp 3543 5388
imp 5389 76
imp 5072 5390
imp 5078 3623
imp 5392 76
imp 5391 5393
imp 5394 76
imp 5395 76
imp 5342 5396
imp 5397 76
imp 5398 76
imp 5294 5399
imp 5400 76
imp 5401 76
imp 5172 5402
imp 5403 76
imp 5404 76
imp 5161 5405
imp 5406 76
imp 5407 76
imp 5083 5408
imp 5409 76
imp 5410 76
all 5411
imp 5412 76
imp 5413 76
all 5414
imp 5415 76
imp 5416 76
all 5417
imp 5418 76
imp 5419 76
all 5420
imp 5421 76
imp 5422 76
all 5423
imp 5424 76
all 5425
imp 5426 76
imp 5068 5427
imp 5428 76
imp 5429 76
all 5430
imp 5431 76
imp 5432 76
all 5433
imp 5434 76
imp 5435 76
all 5436
imp 5437 76
imp 5438 76
all 5439
imp 5440 76
imp 5441 76
all 5442
imp 5443 76
= 192 507
imp 5445 76
all 5446
imp 5447 76
imp 5448 816
all 5449
all 5450
all 5451
s 4643
= 147 5453
imp 5454 76
all 5455
imp 5456 76
imp 5457 289
all 5458
all 5459
s 4330
* 5461 5
s 5462
= 903 5463
imp 5464 76
all 5465
imp 5466 76
* 1 5463
+ 5468 206
= 17 5469
imp 5470 76
all 5471
imp 5472 76
imp 5473 76
imp 5467 5474
imp 5475 76
imp 5476 76
imp 5460 5477
imp 5478 76
imp 5479 76
imp 250 5480
imp 5481 76
imp 5482 76
all 5483
imp 5484 76
imp 5485 76
all 5486
imp 5487 76
imp 5488 1869
imp 5489 76
imp 5490 76
all 5491
imp 5492 76
imp 5493 76
all 5494
imp 5495 76
imp 5496 76
all 5497
imp 5498 76
imp 5499 76
all 5500
imp 5501 76
imp 5502 76
all 5503
imp 5504 76
imp 1727 5505
imp 4411 5506
all 5507
all 5508
imp 5488 1932
imp 5510 76
imp 5511 76
all 5512
imp 5513 76
imp 5514 76
all 5515
imp 5516 76
imp 5517 76
all 5518
imp 5519 76
imp 5520 76
all 5521
imp 5522 76
imp 5523 76
all 5524
imp 5525 76
imp 1905 5526
imp 4411 5527
all 5528
all 5529
= 147 4541
imp 5531 76
all 5532
imp 5533 76
imp 5534 289
all 5535
all 5536
s 400
* 5538 5
s 5539
= 1961 5540
imp 5541 76
all 5542
imp 5543 76
* 1 5540
+ 5545 555
= 17 5546
imp 5547 76
all 5548
imp 5549 76
imp 5550 76
imp 5544 5551
imp 5552 76
imp 5553 76
imp 5537 5554
imp 5555 76
imp 5556 76
imp 250 5557
imp 5558 76
imp 5559 76
all 5560
imp 5561 76
imp 5562 76
all 5563
imp 5564 76
= 100 507
imp 5566 76
all 5567
imp 5568 76
imp 5569 2223
all 5570
all 5571
all 5572
imp 5573 76
imp 5565 5574
imp 5575 76
imp 5576 76
imp 5530 5577
imp 5578 76
imp 5579 76
imp 5509 5580
imp 5581 76
imp 5582 76
imp 5452 5583
imp 5584 76
imp 5585 76
all 5586
imp 5587 76
imp 5588 76
all 5589
imp 5590 76
imp 5591 76
all 5592
imp 5593 76
imp 5594 76
all 5595
imp 5596 76
imp 1484 2305
all 5598
all 5599
imp 1484 2344
all 5601
all 5602
= 100 1391
imp 5604 76
all 5605
imp 5606 76
imp 5607 2362
all 5608
all 5609
all 5610
imp 5611 76
imp 5603 5612
imp 5613 76
imp 5614 76
imp 5600 5615
imp 5616 76
imp 5617 76
imp 5597 5618
imp 5619 76
imp 5620 76
all 5621
imp 5622 76
imp 5623 76
all 5624
imp 5625 76
imp 5626 76
all 5627
imp 5628 76
imp 5629 76
all 5630
imp 5631 76
= 2805 555
imp 5633 76
all 5634
imp 5635 76
= 3851 742
imp 5636 5637
= 1961 199
imp 5639 76
all 5640
imp 5641 76
= 114 1288
imp 5642 5643
imp 5644 76
imp 5638 5645
imp 5646 76
+ 491 1
= 5648 206
imp 5649 76
all 5650
imp 5651 76
imp 5652 161
= 1274 379
imp 5654 76
all 5655
imp 5656 76
= 1279 506
= 294 1736
imp 5659 76
all 5660
imp 5661 76
+ 1741 222
= 17 5663
imp 5664 76
all 5665
imp 5666 76
imp 5667 76
imp 5662 5668
imp 5669 76
imp 5670 76
imp 1734 5671
imp 5672 76
imp 5673 76
imp 250 5674
imp 5675 76
imp 5676 76
all 5677
imp 5678 76
imp 5679 76
all 5680
imp 5681 76
imp 5682 3313
imp 5683 76
imp 5684 76
imp 5658 5685
imp 5686 76
imp 5687 76
all 5688
imp 5689 76
imp 5690 76
all 5691
imp 5692 76
imp 5693 76
all 5694
imp 5695 76
imp 5696 76
all 5697
imp 5698 76
imp 5657 5699
imp 5700 76
imp 5653 5701
imp 5702 76
imp 5703 3336
imp 5704 76
imp 5705 76
imp 3877 5706
imp 5707 76
imp 5708 76
all 5709
imp 5710 76
imp 5711 76
all 5712
imp 5713 76
imp 5703 649
imp 5715 76
imp 5716 76
imp 3970 5717
imp 5718 76
imp 5719 76
all 5720
imp 5721 76
imp 5722 76
all 5723
imp 5724 76
= 339 4416
imp 5726 76
all 5727
imp 5728 76
+ 4421 114
= 17 5730
imp 5731 76
all 5732
imp 5733 76
imp 5734 76
imp 5729 5735
imp 5736 76
= 7 1537
imp 5738 76
all 5739
imp 5740 76
+ 5102 1
= 5742 222
imp 5743 76
all 5744
imp 5745 76
imp 5746 161
= 2032 3889
imp 5748 76
all 5749
imp 5750 76
= 2037 509
v n30
= 147 5753
imp 5754 76
all 5755
imp 5756 76
imp 5757 289
all 5758
all 5759
* 5453 5
s 5761
= 294 5762
imp 5763 76
all 5764
imp 5765 76
* 1 5762
+ 5767 222
= 17 5768
imp 5769 76
all 5770
imp 5771 76
imp 5772 76
imp 5766 5773
imp 5774 76
imp 5775 76
imp 5760 5776
imp 5777 76
imp 5778 76
imp 250 5779
imp 5780 76
imp 5781 76
all 5782
imp 5783 76
imp 5784 76
all 5785
imp 5786 76
imp 5787 2099
imp 5788 76
imp 5789 76
imp 5752 5790
imp 5791 76
imp 5792 76
all 5793
imp 5794 76
imp 5795 76
all 5796
imp 5797 76
imp 5798 76
all 5799
imp 5800 76
imp 5801 76
all 5802
imp 5803 76
imp 5751 5804
imp 5805 76
imp 5747 5806
imp 5807 76
imp 5808 2122
imp 5809 76
imp 5810 76
imp 388 5811
imp 5812 76
imp 5813 76
all 5814
imp 5815 76
imp 5816 76
all 5817
imp 5818 76
imp 2685 5819
imp 5820 2756
imp 5821 76
imp 5822 704
imp 5823 76
imp 5824 76
imp 371 5825
imp 5826 76
imp 5827 76
all 5828
imp 5829 76
imp 5830 76
all 5831
imp 5832 76
imp 5741 5833
all 5834
imp 5835 76
imp 5737 5836
imp 5837 76
imp 5838 76
imp 337 5839
imp 5840 76
imp 5841 76
all 5842
imp 5843 76
imp 5844 76
all 5845
imp 5846 76
= 192 4416
imp 5848 76
all 5849
imp 5850 76
+ 4421 99
= 17 5852
imp 5853 76
all 5854
imp 5855 76
imp 5856 76
imp 5851 5857
imp 5858 76
imp 757 5811
imp 5860 76
imp 5861 76
all 5862
imp 5863 76
imp 5864 76
all 5865
imp 5866 76
imp 2685 5867
imp 5868 2756
imp 5869 76
imp 5870 704
imp 5871 76
imp 5872 76
imp 371 5873
imp 5874 76
imp 5875 76
all 5876
imp 5877 76
imp 5878 76
all 5879
imp 5880 76
imp 5741 5881
all 5882
imp 5883 76
imp 5859 5884
imp 5885 76
imp 5886 76
imp 337 5887
imp 5888 76
imp 5889 76
all 5890
imp 5891 76
imp 5892 76
all 5893
imp 5894 76
= 5648 295
imp 5896 76
all 5897
imp 5898 76
imp 5899 468
= 4157 379
imp 5901 76
all 5902
imp 5903 76
= 4162 506
imp 5682 4190
imp 5906 76
imp 5907 76
imp 5905 5908
imp 5909 76
imp 5910 76
all 5911
imp 5912 76
imp 5913 76
all 5914
imp 5915 76
imp 5916 76
all 5917
imp 5918 76
imp 5919 76
all 5920
imp 5921 76
imp 5904 5922
imp 5923 76
imp 5900 5924
imp 5925 76
imp 5703 178
imp 5927 76
imp 5928 76
imp 5926 5929
imp 5930 76
imp 5931 76
all 5932
imp 5933 76
imp 5934 76
all 5935
imp 5936 76
imp 5937 76
imp 3152 5938
imp 5939 76
imp 5940 76
imp 3543 5941
imp 5942 76
imp 5636 5943
imp 5642 3623
imp 5945 76
imp 5944 5946
imp 5947 76
imp 5948 76
imp 5895 5949
imp 5950 76
imp 5951 76
imp 5847 5952
imp 5953 76
imp 5954 76
imp 5725 5955
imp 5956 76
imp 5957 76
imp 5714 5958
imp 5959 76
imp 5960 76
imp 5647 5961
imp 5962 76
imp 5963 76
all 5964
imp 5965 76
imp 5966 76
all 5967
imp 5968 76
imp 5969 76
all 5970
imp 5971 76
imp 5972 76
all 5973
imp 5974 76
imp 5975 76
all 5976
imp 5977 76
all 5978
imp 5979 76
imp 5632 5980
imp 5981 76
imp 5982 76
all 5983
imp 5984 76
imp 5985 76
all 5986
imp 5987 76
imp 5988 76
all 5989
imp 5990 76
imp 5991 76
all 5992
imp 5993 76
imp 5994 76
all 5995
imp 5996 76
= 192 4541
imp 5998 76
all 5999
imp 6000 76
imp 6001 816
all 6002
all 6003
all 6004
s 5200
= 147 6006
imp 6007 76
all 6008
imp 6009 76
imp 6010 289
all 6011
all 6012
s 4896
* 6014 5
s 6015
= 903 6016
imp 6017 76
all 6018
imp 6019 76
* 1 6016
+ 6021 206
= 17 6022
imp 6023 76
all 6024
imp 6025 76
imp 6026 76
imp 6020 6027
imp 6028 76
imp 6029 76
imp 6013 6030
imp 6031 76
imp 6032 76
imp 250 6033
imp 6034 76
imp 6035 76
all 6036
imp 6037 76
imp 6038 76
all 6039
imp 6040 76
imp 6041 1869
imp 6042 76
imp 6043 76
all 6044
imp 6045 76
imp 6046 76
all 6047
imp 6048 76
imp 6049 76
all 6050
imp 6051 76
imp 6052 76
all 6053
imp 6054 76
imp 6055 76
all 6056
imp 6057 76
imp 1727 6058
imp 1533 6059
all 6060
all 6061
imp 6041 1932
imp 6063 76
imp 6064 76
all 6065
imp 6066 76
imp 6067 76
all 6068
imp 6069 76
imp 6070 76
all 6071
imp 6072 76
imp 6073 76
all 6074
imp 6075 76
imp 6076 76
all 6077
imp 6078 76
imp 1905 6079
imp 1533 6080
all 6081
all 6082
= 147 5102
imp 6084 76
all 6085
imp 6086 76
imp 6087 289
all 6088
all 6089
s 507
* 6091 5
s 6092
= 1961 6093
imp 6094 76
all 6095
imp 6096 76
* 1 6093
+ 6098 555
= 17 6099
imp 6100 76
all 6101
imp 6102 76
imp 6103 76
imp 6097 6104
imp 6105 76
imp 6106 76
imp 6090 6107
imp 6108 76
imp 6109 76
imp 250 6110
imp 6111 76
imp 6112 76
all 6113
imp 6114 76
imp 6115 76
all 6116
imp 6117 76
= 100 4541
imp 6119 76
all 6120
imp 6121 76
imp 6122 2223
all 6123
all 6124
all 6125
imp 6126 76
imp 6118 6127
imp 6128 76
imp 6129 76
imp 6083 6130
imp 6131 76
imp 6132 76
imp 6062 6133
imp 6134 76
imp 6135 76
imp 6005 6136
imp 6137 76
imp 6138 76
all 6139
imp 6140 76
imp 6141 76
all 6142
imp 6143 76
imp 6144 76
all 6145
imp 6146 76
imp 6147 76
all 6148
imp 6149 76
imp 1395 2305
all 6151
all 6152
imp 1395 2344
all 6154
all 6155
imp 3779 2362
all 6157
all 6158
all 6159
imp 6160 76
imp 6156 6161
imp 6162 76
imp 6163 76
imp 6153 6164
imp 6165 76
imp 6166 76
imp 6150 6167
imp 6168 76
imp 6169 76
all 6170
imp 6171 76
imp 6172 76
all 6173
imp 6174 76
imp 6175 76
all 6176
imp 6177 76
imp 6178 76
all 6179
imp 6180 76
= 2805 372
imp 6182 76
all 6183
imp 6184 76
= 3851 555
imp 6185 6186
= 5084 199
imp 6188 76
all 6189
imp 6190 76
= 114 556
imp 6191 6192
imp 6193 76
imp 6187 6194
imp 6195 76
= 3387 206
imp 6197 76
all 6198
imp 6199 76
imp 6200 161
= 1274 1073
imp 6202 76
all 6203
imp 6204 76
= 1279 389
imp 3434 3313
imp 6207 76
imp 6208 76
imp 6206 6209
imp 6210 76
imp 6211 76
all 6212
imp 6213 76
imp 6214 76
all 6215
imp 6216 76
imp 6217 76
all 6218
imp 6219 76
imp 6220 76
all 6221
imp 6222 76
imp 6205 6223
imp 6224 76
imp 6201 6225
imp 6226 76
imp 6227 3336
imp 6228 76
imp 6229 76
imp 3877 6230
imp 6231 76
imp 6232 76
all 6233
imp 6234 76
imp 6235 76
all 6236
imp 6237 76
imp 6227 649
imp 6239 76
imp 6240 76
imp 3970 6241
imp 6242 76
imp 6243 76
all 6244
imp 6245 76
imp 6246 76
all 6247
imp 6248 76
= 339 1540
imp 6250 76
all 6251
imp 6252 76
+ 1545 114
= 17 6254
imp 6255 76
all 6256
imp 6257 76
imp 6258 76
imp 6253 6259
imp 6260 76
= 7 400
imp 6262 76
all 6263
imp 6264 76
+ 519 1
= 6266 222
imp 6267 76
all 6268
imp 6269 76
imp 6270 161
= 2032 518
imp 6272 76
all 6273
imp 6274 76
= 2037 3398
v n31
= 147 6277
imp 6278 76
all 6279
imp 6280 76
imp 6281 289
all 6282
all 6283
* 6006 5
s 6285
= 294 6286
imp 6287 76
all 6288
imp 6289 76
* 1 6286
+ 6291 222
= 17 6292
imp 6293 76
all 6294
imp 6295 76
imp 6296 76
imp 6290 6297
imp 6298 76
imp 6299 76
imp 6284 6300
imp 6301 76
imp 6302 76
imp 250 6303
imp 6304 76
imp 6305 76
all 6306
imp 6307 76
imp 6308 76
all 6309
imp 6310 76
imp 6311 2099
imp 6312 76
imp 6313 76
imp 6276 6314
imp 6315 76
imp 6316 76
all 6317
imp 6318 76
imp 6319 76
all 6320
imp 6321 76
imp 6322 76
all 6323
imp 6324 76
imp 6325 76
all 6326
imp 6327 76
imp 6275 6328
imp 6329 76
imp 6271 6330
imp 6331 76
imp 6332 2122
imp 6333 76
imp 6334 76
imp 388 6335
imp 6336 76
imp 6337 76
all 6338
imp 6339 76
imp 6340 76
all 6341
imp 6342 76
imp 2685 6343
imp 6344 2756
imp 6345 76
imp 6346 704
imp 6347 76
imp 6348 76
imp 371 6349
imp 6350 76
imp 6351 76
all 6352
imp 6353 76
imp 6354 76
all 6355
imp 6356 76
imp 6265 6357
all 6358
imp 6359 76
imp 6261 6360
imp 6361 76
imp 6362 76
imp 337 6363
imp 6364 76
imp 6365 76
all 6366
imp 6367 76
imp 6368 76
all 6369
imp 6370 76
= 192 1540
imp 6372 76
all 6373
imp 6374 76
+ 1545 99
= 17 6376
imp 6377 76
all 6378
imp 6379 76
imp 6380 76
imp 6375 6381
imp 6382 76
imp 757 6335
imp 6384 76
imp 6385 76
all 6386
imp 6387 76
imp 6388 76
all 6389
imp 6390 76
imp 2685 6391
imp 6392 2756
imp 6393 76
imp 6394 704
imp 6395 76
imp 6396 76
imp 371 6397
imp 6398 76
imp 6399 76
all 6400
imp 6401 76
imp 6402 76
all 6403
imp 6404 76
imp 6265 6405
all 6406
imp 6407 76
imp 6383 6408
imp 6409 76
imp 6410 76
imp 337 6411
imp 6412 76
imp 6413 76
all 6414
imp 6415 76
imp 6416 76
all 6417
imp 6418 76
= 3387 295
imp 6420 76
all 6421
imp 6422 76
imp 6423 468
= 4157 1073
imp 6425 76
all 6426
imp 6427 76
= 4162 389
imp 3434 4190
imp 6430 76
imp 6431 76
imp 6429 6432
imp 6433 76
imp 6434 76
all 6435
imp 6436 76
imp 6437 76
all 6438
imp 6439 76
imp 6440 76
all 6441
imp 6442 76
imp 6443 76
all 6444
imp 6445 76
imp 6428 6446
imp 6447 76
imp 6424 6448
imp 6449 76
imp 6227 178
imp 6451 76
imp 6452 76
imp 6450 6453
imp 6454 76
imp 6455 76
all 6456
imp 6457 76
imp 6458 76
all 6459
imp 6460 76
imp 6461 76
imp 3152 6462
imp 6463 76
imp 6464 76
imp 3543 6465
imp 6466 76
imp 6185 6467
imp 6191 3623
imp 6469 76
imp 6468 6470
imp 6471 76
imp 6472 76
imp 6419 6473
imp 6474 76
imp 6475 76
imp 6371 6476
imp 6477 76
imp 6478 76
imp 6249 6479
imp 6480 76
imp 6481 76
imp 6238 6482
imp 6483 76
imp 6484 76
imp 6196 6485
imp 6486 76
imp 6487 76
all 6488
imp 6489 76
imp 6490 76
all 6491
imp 6492 76
imp 6493 76
all 6494
imp 6495 76
imp 6496 76
all 6497
imp 6498 76
imp 6499 76
all 6500
imp 6501 76
all 6502
imp 6503 76
imp 6181 6504
imp 6505 76
imp 6506 76
all 6507
imp 6508 76
imp 6509 76
all 6510
imp 6511 76
imp 6512 76
all 6513
imp 6514 76
imp 6515 76
all 6516
imp 6517 76
imp 6518 76
all 6519
imp 6520 76
= 192 5102
imp 6522 76
all 6523
imp 6524 76
imp 6525 816
all 6526
all 6527
all 6528
s 5753
= 147 6530
imp 6531 76
all 6532
imp 6533 76
imp 6534 289
all 6535
all 6536
s 5453
* 6538 5
s 6539
= 903 6540
imp 6541 76
all 6542
imp 6543 76
* 1 6540
+ 6545 206
= 17 6546
imp 6547 76
all 6548
imp 6549 76
imp 6550 76
imp 6544 6551
imp 6552 76
imp 6553 76
imp 6537 6554
imp 6555 76
imp 6556 76
imp 250 6557
imp 6558 76
imp 6559 76
all 6560
imp 6561 76
imp 6562 76
all 6563
imp 6564 76
imp 6565 1869
imp 6566 76
imp 6567 76
all 6568
imp 6569 76
imp 6570 76
all 6571
imp 6572 76
imp 6573 76
all 6574
imp 6575 76
imp 6576 76
all 6577
imp 6578 76
imp 6579 76
all 6580
imp 6581 76
imp 1727 6582
imp 5534 6583
all 6584
all 6585
imp 6565 1932
imp 6587 76
imp 6588 76
all 6589
imp 6590 76
imp 6591 76
all 6592
imp 6593 76
imp 6594 76
all 6595
imp 6596 76
imp 6597 76
all 6598
imp 6599 76
imp 6600 76
all 6601
imp 6602 76
imp 1905 6603
imp 5534 6604
all 6605
all 6606
= 147 519
imp 6608 76
all 6609
imp 6610 76
imp 6611 289
all 6612
all 6613
s 4541
* 6615 5
s 6616
= 1961 6617
imp 6618 76
all 6619
imp 6620 76
* 1 6617
+ 6622 555
= 17 6623
imp 6624 76
all 6625
imp 6626 76
imp 6627 76
imp 6621 6628
imp 6629 76
imp 6630 76
imp 6614 6631
imp 6632 76
imp 6633 76
imp 250 6634
imp 6635 76
imp 6636 76
all 6637
imp 6638 76
imp 6639 76
all 6640
imp 6641 76
= 100 5102
imp 6643 76
all 6644
imp 6645 76
imp 6646 2223
all 6647
all 6648
all 6649
imp 6650 76
imp 6642 6651
imp 6652 76
imp 6653 76
imp 6607 6654
imp 6655 76
imp 6656 76
imp 6586 6657
imp 6658 76
imp 6659 76
imp 6529 6660
imp 6661 76
imp 6662 76
all 6663
imp 6664 76
imp 6665 76
all 6666
imp 6667 76
imp 6668 76
all 6669
imp 6670 76
imp 6671 76
all 6672
imp 6673 76
imp 4329 2305
all 6675
all 6676
imp 4329 2344
all 6678
all 6679
imp 4445 2362
all 6681
all 6682
all 6683
imp 6684 76
imp 6680 6685
imp 6686 76
imp 6687 76
imp 6677 6688
imp 6689 76
imp 6690 76
imp 6674 6691
imp 6692 76
imp 6693 76
all 6694
imp 6695 76
imp 6696 76
all 6697
imp 6698 76
imp 6699 76
all 6700
imp 6701 76
imp 6702 76
all 6703
imp 6704 76
= 2805 379
imp 6706 76
all 6707
imp 6708 76
= 3851 372
imp 6709 6710
= 5648 199
imp 6712 76
all 6713
imp 6714 76
= 114 1391
imp 6715 6716
imp 6717 76
imp 6711 6718
imp 6719 76
= 3998 206
imp 6721 76
all 6722
imp 6723 76
imp 6724 161
= 1274 399
imp 6726 76
all 6727
imp 6728 76
= 1279 3889
imp 4043 3313
imp 6731 76
imp 6732 76
imp 6730 6733
imp 6734 76
imp 6735 76
all 6736
imp 6737 76
imp 6738 76
all 6739
imp 6740 76
imp 6741 76
all 6742
imp 6743 76
imp 6744 76
all 6745
imp 6746 76
imp 6729 6747
imp 6748 76
imp 6725 6749
imp 6750 76
imp 6751 3336
imp 6752 76
imp 6753 76
imp 3877 6754
imp 6755 76
imp 6756 76
all 6757
imp 6758 76
imp 6759 76
all 6760
imp 6761 76
imp 6751 649
imp 6763 76
imp 6764 76
imp 3970 6765
imp 6766 76
imp 6767 76
all 6768
imp 6769 76
imp 6770 76
all 6771
imp 6772 76
= 339 5540
imp 6774 76
all 6775
imp 6776 76
+ 5545 114
= 17 6778
imp 6779 76
all 6780
imp 6781 76
imp 6782 76
imp 6777 6783
imp 6784 76
= 7 507
imp 6786 76
all 6787
imp 6788 76
+ 3407 1
= 6790 222
imp 6791 76
all 6792
imp 6793 76
imp 6794 161
= 2032 3406
imp 6796 76
all 6797
imp 6798 76
= 2037 4009
v n32
= 147 6801
imp 6802 76
all 6803
imp 6804 76
imp 6805 289
all 6806
all 6807
* 6530 5
s 6809
= 294 6810
imp 6811 76
all 6812
imp 6813 76
* 1 6810
+ 6815 222
= 17 6816
imp 6817 76
all 6818
imp 6819 76
imp 6820 76
imp 6814 6821
imp 6822 76
imp 6823 76
imp 6808 6824
imp 6825 76
imp 6826 76
imp 250 6827
imp 6828 76
imp 6829 76
all 6830
imp 6831 76
imp 6832 76
all 6833
imp 6834 76
imp 6835 2099
imp 6836 76
imp 6837 76
imp 6800 6838
imp 6839 76
imp 6840 76
all 6841
imp 6842 76
imp 6843 76
all 6844
imp 6845 76
imp 6846 76
all 6847
imp 6848 76
imp 6849 76
all 6850
imp 6851 76
imp 6799 6852
imp 6853 76
imp 6795 6854
imp 6855 76
imp 6856 2122
imp 6857 76
imp 6858 76
imp 388 6859
imp 6860 76
imp 6861 76
all 6862
imp 6863 76
imp 6864 76
all 6865
imp 6866 76
imp 2685 6867
imp 6868 2756
imp 6869 76
imp 6870 704
imp 6871 76
imp 6872 76
imp 371 6873
imp 6874 76
imp 6875 76
all 6876
imp 6877 76
imp 6878 76
all 6879
imp 6880 76
imp 6789 6881
all 6882
imp 6883 76
imp 6785 6884
imp 6885 76
imp 6886 76
imp 337 6887
imp 6888 76
imp 6889 76
all 6890
imp 6891 76
imp 6892 76
all 6893
imp 6894 76
= 192 5540
imp 6896 76
all 6897
imp 6898 76
+ 5545 99
= 17 6900
imp 6901 76
all 6902
imp 6903 76
imp 6904 76
imp 6899 6905
imp 6906 76
imp 757 6859
imp 6908 76
imp 6909 76
all 6910
imp 6911 76
imp 6912 76
all 6913
imp 6914 76
imp 2685 6915
imp 6916 2756
imp 6917 76
imp 6918 704
imp 6919 76
imp 6920 76
imp 371 6921
imp 6922 76
imp 6923 76
all 6924
imp 6925 76
imp 6926 76
all 6927
imp 6928 76
imp 6789 6929
all 6930
imp 6931 76
imp 6907 6932
imp 6933 76
imp 6934 76
imp 337 6935
imp 6936 76
imp 6937 76
all 6938
imp 6939 76
imp 6940 76
all 6941
imp 6942 76
= 3998 295
imp 6944 76
all 6945
imp 6946 76
imp 6947 468
= 4157 399
imp 6949 76
all 6950
imp 6951 76
= 4162 3889
imp 4043 4190
imp 6954 76
imp 6955 76
imp 6953 6956
imp 6957 76
imp 6958 76
all 6959
imp 6960 76
imp 6961 76
all 6962
imp 6963 76
imp 6964 76
all 6965
imp 6966 76
imp 6967 76
all 6968
imp 6969 76
imp 6952 6970
imp 6971 76
imp 6948 6972
imp 6973 76
imp 6751 178
imp 6975 76
imp 6976 76
imp 6974 6977
imp 6978 76
imp 6979 76
all 6980
imp 6981 76
imp 6982 76
all 6983
imp 6984 76
imp 6985 76
imp 3152 6986
imp 6987 76
imp 6988 76
imp 3543 6989
imp 6990 76
imp 6709 6991
imp 6715 3623
imp 6993 76
imp 6992 6994
imp 6995 76
imp 6996 76
imp 6943 6997
imp 6998 76
imp 6999 76
imp 6895 7000
imp 7001 76
imp 7002 76
imp 6773 7003
imp 7004 76
imp 7005 76
imp 6762 7006
imp 7007 76
imp 7008 76
imp 6720 7009
imp 7010 76
imp 7011 76
all 7012
imp 7013 76
imp 7014 76
all 7015
imp 7016 76
imp 7017 76
all 7018
imp 7019 76
imp 7020 76
all 7021
imp 7022 76
imp 7023 76
all 7024
imp 7025 76
all 7026
imp 7027 76
imp 6705 7028
imp 7029 76
imp 7030 76
all 7031
imp 7032 76
imp 7033 76
all 7034
imp 7035 76
imp 7036 76
all 7037
imp 7038 76
imp 7039 76
all 7040
imp 7041 76
imp 7042 76
all 7043
imp 7044 76
= 3998 6093
imp 7046 76
all 7047
imp 7048 76
+ 6098 399
= 17 7050
imp 7051 76
all 7052
imp 7053 76
imp 7054 76
imp 7049 7055
imp 7056 76
imp 7057 76
imp 6090 7058
imp 7059 76
imp 7060 76
imp 250 7061
imp 7062 76
imp 7063 76
all 7064
imp 7065 76
imp 7066 76
all 7067
imp 7068 76
* 17 399
+ 1 7070
= 5 7071
imp 2218 7072
imp 2158 7073
imp 6122 7074
all 7075
all 7076
all 7077
imp 7078 76
imp 7069 7079
imp 7080 76
imp 7081 76
imp 6083 7082
imp 7083 76
imp 7084 76
imp 6062 7085
imp 7086 76
imp 7087 76
imp 6005 7088
imp 7089 76
imp 7090 76
all 7091
imp 7092 76
imp 7093 76
all 7094
imp 7095 76
imp 7096 76
all 7097
imp 7098 76
imp 7099 76
all 7100
imp 7101 76
+ 1 555
= 5 7103
imp 2352 7104
imp 7105 2358
imp 7106 76
imp 2218 7107
imp 2158 7108
imp 3779 7109
all 7110
all 7111
all 7112
imp 7113 76
imp 6156 7114
imp 7115 76
imp 7116 76
imp 6153 7117
imp 7118 76
imp 7119 76
imp 7102 7120
imp 7121 76
imp 7122 76
all 7123
imp 7124 76
imp 7125 76
all 7126
imp 7127 76
imp 7128 76
all 7129
imp 7130 76
imp 7131 76
all 7132
imp 7133 76
imp 7134 6504
imp 7135 76
imp 7136 76
all 7137
imp 7138 76
imp 7139 76
all 7140
imp 7141 76
imp 7142 76
all 7143
imp 7144 76
imp 7145 76
all 7146
imp 7147 76
spec 7043 114 4288
= 3387 5540
imp 7150 76
all 7151
imp 7152 76
+ 5545 1073
= 17 7154
imp 7155 76
all 7156
imp 7157 76
imp 7158 76
imp 7153 7159
imp 7160 76
imp 7161 76
imp 5537 7162
imp 7163 76
imp 7164 76
imp 250 7165
imp 7166 76
imp 7167 76
all 7168
imp 7169 76
imp 7170 76
all 7171
imp 7172 76
* 17 1073
+ 1 7174
= 5 7175
imp 2218 7176
imp 2158 7177
imp 5569 7178
all 7179
all 7180
all 7181
imp 7182 76
imp 7173 7183
imp 7184 76
imp 7185 76
imp 5530 7186
imp 7187 76
imp 7188 76
imp 5509 7189
imp 7190 76
imp 7191 76
imp 5452 7192
imp 7193 76
imp 7194 76
all 7195
imp 7196 76
imp 7197 76
all 7198
imp 7199 76
imp 7200 76
all 7201
imp 7202 76
imp 7203 76
all 7204
imp 7205 76
= 428 1720
imp 7207 76
all 7208
imp 7209 76
imp 7210 76
imp 1718 7211
imp 7212 76
imp 7213 2304
imp 1484 7214
all 7215
all 7216
= 389 2018
imp 7218 76
all 7219
imp 7220 76
imp 7221 76
imp 2016 7222
imp 7223 76
imp 7224 2125
imp 7225 76
imp 7226 76
all 7227
imp 7228 76
imp 7229 76
all 7230
imp 7231 76
imp 7232 704
imp 7233 76
imp 7234 76
imp 371 7235
imp 7236 76
imp 7237 76
all 7238
imp 7239 76
imp 7240 76
all 7241
imp 7242 76
imp 2010 7243
all 7244
imp 7245 76
imp 2006 7246
imp 7247 76
imp 7248 76
imp 337 7249
imp 7250 76
imp 7251 76
all 7252
imp 7253 76
imp 7254 76
all 7255
imp 7256 76
+ 1 742
= 5 7258
imp 2352 7259
imp 7260 2358
imp 7261 76
imp 2218 7262
imp 7257 7263
imp 5607 7264
all 7265
all 7266
all 7267
imp 7268 76
imp 5603 7269
imp 7270 76
imp 7271 76
imp 7217 7272
imp 7273 76
imp 7274 76
imp 7206 7275
imp 7276 76
imp 7277 76
all 7278
imp 7279 76
imp 7280 76
all 7281
imp 7282 76
imp 7283 76
all 7284
imp 7285 76
imp 7286 76
all 7287
imp 7288 76
= 555 3870
imp 7290 76
all 7291
imp 7292 76
imp 7293 76
imp 3868 7294
imp 7295 76
imp 7296 5706
imp 7297 76
imp 7298 76
all 7299
imp 7300 76
imp 7301 76
all 7302
imp 7303 76
= 506 381
imp 7305 76
all 7306
imp 7307 76
imp 7308 76
imp 378 7309
imp 7310 76
imp 7311 5811
imp 7312 76
imp 7313 76
all 7314
imp 7315 76
imp 7316 76
all 7317
imp 7318 76
imp 2685 7319
imp 7320 2756
imp 7321 76
imp 7322 704
imp 7323 76
imp 7324 76
imp 371 7325
imp 7326 76
imp 7327 76
all 7328
imp 7329 76
imp 7330 76
all 7331
imp 7332 76
imp 5741 7333
all 7334
imp 7335 76
imp 5737 7336
imp 7337 76
imp 7338 76
imp 337 7339
imp 7340 76
imp 7341 76
all 7342
imp 7343 76
imp 7344 76
all 7345
imp 7346 76
imp 7347 5952
imp 7348 76
imp 7349 76
imp 5725 7350
imp 7351 76
imp 7352 76
imp 7304 7353
imp 7354 76
imp 7355 76
imp 5647 7356
imp 7357 76
imp 7358 76
all 7359
imp 7360 76
imp 7361 76
all 7362
imp 7363 76
imp 7364 76
all 7365
imp 7366 76
imp 7367 76
all 7368
imp 7369 76
imp 7370 76
all 7371
imp 7372 76
all 7373
imp 7374 76
imp 7289 7375
imp 7376 76
imp 7377 76
all 7378
imp 7379 76
imp 7380 76
all 7381
imp 7382 76
imp 7383 76
all 7384
imp 7385 76
spec 7146 99 4288
= 5648 1540
imp 7388 76
all 7389
imp 7390 76
+ 1545 379
= 17 7392
imp 7393 76
all 7394
imp 7395 76
imp 7396 76
imp 7391 7397
imp 7398 76
imp 7399 76
imp 1536 7400
imp 7401 76
imp 7402 76
imp 250 7403
imp 7404 76
imp 7405 76
all 7406
imp 7407 76
imp 7408 76
all 7409
imp 7410 76
* 17 379
+ 1 7412
= 5 7413
imp 2218 7414
imp 2158 7415
imp 5001 7416
all 7417
all 7418
all 7419
imp 7420 76
imp 7411 7421
imp 7422 76
imp 7423 76
imp 4973 7424
imp 7425 76
imp 7426 76
imp 4952 7427
imp 7428 76
imp 7429 76
imp 4895 7430
imp 7431 76
imp 7432 76
all 7433
imp 7434 76
imp 7435 76
all 7436
imp 7437 76
imp 7438 76
all 7439
imp 7440 76
imp 7441 76
all 7442
imp 7443 76
* 146 437
s 7445
= 7 7446
imp 7447 76
all 7448
imp 7449 76
* 1 7446
+ 7451 5
= 504 7452
imp 7453 76
all 7454
imp 7455 76
imp 7456 76
imp 7450 7457
imp 7458 76
imp 7459 2304
imp 5033 7460
all 7461
all 7462
* 293 399
s 7464
= 147 7465
imp 7466 76
all 7467
imp 7468 76
* 1 7465
+ 7470 17
= 506 7471
imp 7472 76
all 7473
imp 7474 76
imp 7475 76
imp 7469 7476
imp 7477 76
imp 7478 2125
imp 7479 76
imp 7480 76
all 7481
imp 7482 76
imp 7483 76
all 7484
imp 7485 76
imp 7486 704
imp 7487 76
imp 7488 76
imp 371 7489
imp 7490 76
imp 7491 76
all 7492
imp 7493 76
imp 7494 76
all 7495
imp 7496 76
imp 2010 7497
all 7498
imp 7499 76
imp 2006 7500
imp 7501 76
imp 7502 76
imp 337 7503
imp 7504 76
imp 7505 76
all 7506
imp 7507 76
imp 7508 76
all 7509
imp 7510 76
+ 1 428
= 5 7512
imp 2352 7513
imp 7514 2358
imp 7515 76
imp 2218 7516
imp 7511 7517
imp 5043 7518
all 7519
all 7520
all 7521
imp 7522 76
imp 5039 7523
imp 7524 76
imp 7525 76
imp 7463 7526
imp 7527 76
imp 7528 76
imp 7444 7529
imp 7530 76
imp 7531 76
all 7532
imp 7533 76
imp 7534 76
all 7535
imp 7536 76
imp 7537 76
all 7538
imp 7539 76
imp 7540 76
all 7541
imp 7542 76
* 821 428
s 7544
= 147 7545
imp 7546 76
all 7547
imp 7548 76
* 1 7545
+ 7550 17
= 742 7551
imp 7552 76
all 7553
imp 7554 76
imp 7555 76
imp 7549 7556
imp 7557 76
imp 7558 5153
imp 7559 76
imp 7560 76
all 7561
imp 7562 76
imp 7563 76
all 7564
imp 7565 76
imp 1088 5258
imp 7567 76
imp 7568 76
all 7569
imp 7570 76
imp 7571 76
all 7572
imp 7573 76
imp 2685 7574
imp 7575 2756
imp 7576 76
imp 7577 704
imp 7578 76
imp 7579 76
imp 371 7580
imp 7581 76
imp 7582 76
all 7583
imp 7584 76
imp 7585 76
all 7586
imp 7587 76
imp 5188 7588
all 7589
imp 7590 76
imp 5184 7591
imp 7592 76
imp 7593 76
imp 337 7594
imp 7595 76
imp 7596 76
all 7597
imp 7598 76
imp 7599 76
all 7600
imp 7601 76
imp 7602 5399
imp 7603 76
imp 7604 76
imp 5172 7605
imp 7606 76
imp 7607 76
imp 7566 7608
imp 7609 76
imp 7610 76
imp 5083 7611
imp 7612 76
imp 7613 76
all 7614
imp 7615 76
imp 7616 76
all 7617
imp 7618 76
imp 7619 76
all 7620
imp 7621 76
imp 7622 76
all 7623
imp 7624 76
imp 7625 76
all 7626
imp 7627 76
all 7628
imp 7629 76
imp 7543 7630
imp 7631 76
imp 7632 76
all 7633
imp 7634 76
imp 7635 76
all 7636
imp 7637 76
spec 7384 17 4288
= 5084 4416
imp 7640 76
all 7641
imp 7642 76
+ 4421 372
= 17 7644
imp 7645 76
all 7646
imp 7647 76
imp 7648 76
imp 7643 7649
imp 7650 76
imp 7651 76
imp 4414 7652
imp 7653 76
imp 7654 76
imp 250 7655
imp 7656 76
imp 7657 76
all 7658
imp 7659 76
imp 7660 76
all 7661
imp 7662 76
* 17 372
+ 1 7664
= 5 7665
imp 2218 7666
imp 2158 7667
imp 4445 7668
all 7669
all 7670
all 7671
imp 7672 76
imp 7663 7673
imp 7674 76
imp 7675 76
imp 4407 7676
imp 7677 76
imp 7678 76
imp 4386 7679
imp 7680 76
imp 7681 76
imp 4325 7682
imp 7683 76
imp 7684 76
all 7685
imp 7686 76
imp 7687 76
all 7688
imp 7689 76
imp 7690 76
all 7691
imp 7692 76
imp 7693 76
all 7694
imp 7695 76
* 146 193
s 7697
= 7 7698
imp 7699 76
all 7700
imp 7701 76
* 1 7698
+ 7703 5
= 437 7704
imp 7705 76
all 7706
imp 7707 76
imp 7708 76
imp 7702 7709
imp 7710 76
imp 7711 2304
imp 433 7712
all 7713
all 7714
= 355 1898
imp 7716 76
all 7717
imp 7718 76
imp 7719 76
imp 1896 7720
imp 7721 76
imp 7722 2343
imp 433 7723
all 7724
all 7725
imp 1088 2125
imp 7727 76
imp 7728 76
all 7729
imp 7730 76
imp 7731 76
all 7732
imp 7733 76
imp 7734 704
imp 7735 76
imp 7736 76
imp 371 7737
imp 7738 76
imp 7739 76
all 7740
imp 7741 76
imp 7742 76
all 7743
imp 7744 76
imp 2010 7745
all 7746
imp 7747 76
imp 2006 7748
imp 7749 76
imp 7750 76
imp 337 7751
imp 7752 76
imp 7753 76
all 7754
imp 7755 76
imp 7756 76
all 7757
imp 7758 76
= 379 2178
imp 7760 76
all 7761
imp 7762 76
imp 7763 76
imp 2176 7764
imp 7765 76
imp 7766 2125
imp 7767 76
imp 7768 76
all 7769
imp 7770 76
imp 7771 76
all 7772
imp 7773 76
imp 7774 704
imp 7775 76
imp 7776 76
imp 371 7777
imp 7778 76
imp 7779 76
all 7780
imp 7781 76
imp 7782 76
all 7783
imp 7784 76
imp 2010 7785
all 7786
imp 7787 76
imp 2170 7788
imp 7789 76
imp 7790 76
imp 337 7791
imp 7792 76
imp 7793 76
all 7794
imp 7795 76
imp 7796 76
all 7797
imp 7798 76
+ 1 504
= 5 7800
imp 2352 7801
imp 7802 2358
imp 7803 76
imp 7799 7804
imp 7759 7805
imp 4483 7806
all 7807
all 7808
all 7809
imp 7810 76
imp 7726 7811
imp 7812 76
imp 7813 76
imp 7715 7814
imp 7815 76
imp 7816 76
imp 7696 7817
imp 7818 76
imp 7819 76
all 7820
imp 7821 76
imp 7822 76
all 7823
imp 7824 76
imp 7825 76
all 7826
imp 7827 76
imp 7828 76
all 7829
imp 7830 76
* 821 504
s 7832
= 147 7833
imp 7834 76
all 7835
imp 7836 76
* 1 7833
+ 7838 17
= 428 7839
imp 7840 76
all 7841
imp 7842 76
imp 7843 76
imp 7837 7844
imp 7845 76
imp 7846 4592
imp 7847 76
imp 7848 76
all 7849
imp 7850 76
imp 7851 76
all 7852
imp 7853 76
= 437 3963
imp 7855 76
all 7856
imp 7857 76
imp 7858 76
imp 3961 7859
imp 7860 76
imp 7861 4603
imp 7862 76
imp 7863 76
all 7864
imp 7865 76
imp 7866 76
all 7867
imp 7868 76
imp 2025 4701
imp 7870 76
imp 7871 76
all 7872
imp 7873 76
imp 7874 76
all 7875
imp 7876 76
imp 2685 7877
imp 7878 2756
imp 7879 76
imp 7880 704
imp 7881 76
imp 7882 76
imp 371 7883
imp 7884 76
imp 7885 76
all 7886
imp 7887 76
imp 7888 76
all 7889
imp 7890 76
imp 4631 7891
all 7892
imp 7893 76
imp 4627 7894
imp 7895 76
imp 7896 76
imp 337 7897
imp 7898 76
imp 7899 76
all 7900
imp 7901 76
imp 7902 76
all 7903
imp 7904 76
= 372 750
imp 7906 76
all 7907
imp 7908 76
imp 7909 76
imp 748 7910
imp 7911 76
imp 7912 4701
imp 7913 76
imp 7914 76
all 7915
imp 7916 76
imp 7917 76
all 7918
imp 7919 76
imp 2685 7920
imp 7921 2756
imp 7922 76
imp 7923 704
imp 7924 76
imp 7925 76
imp 371 7926
imp 7927 76
imp 7928 76
all 7929
imp 7930 76
imp 7931 76
all 7932
imp 7933 76
imp 4631 7934
all 7935
imp 7936 76
imp 4749 7937
imp 7938 76
imp 7939 76
imp 337 7940
imp 7941 76
imp 7942 76
all 7943
imp 7944 76
imp 7945 76
all 7946
imp 7947 76
imp 7948 4839
imp 7949 76
imp 7950 76
imp 7905 7951
imp 7952 76
imp 7953 76
imp 7869 7954
imp 7955 76
imp 7956 76
imp 7854 7957
imp 7958 76
imp 7959 76
imp 4523 7960
imp 7961 76
imp 7962 76
all 7963
imp 7964 76
imp 7965 76
all 7966
imp 7967 76
imp 7968 76
all 7969
imp 7970 76
imp 7971 76
all 7972
imp 7973 76
imp 7974 76
all 7975
imp 7976 76
all 7977
imp 7978 76
imp 7831 7979
imp 7980 76
imp 7981 76
all 7982
imp 7983 76
spec 7636 5 4288
spec 7982 1 4288
mp 3846 4288 4288
+ 199 114
= 7988 504
imp 3309 7989
imp 3304 4519
imp 7991 76
imp 7990 7992
imp 7993 76
= 437 3352
imp 7995 76
all 7996
imp 7997 76
imp 7998 76
imp 3351 7999
imp 8000 76
imp 8001 4603
imp 8002 76
imp 8003 76
all 8004
imp 8005 76
imp 8006 76
all 8007
imp 8008 76
= 372 3032
imp 8010 76
all 8011
imp 8012 76
imp 8013 76
imp 3030 8014
imp 8015 76
imp 8016 4701
imp 8017 76
imp 8018 76
all 8019
imp 8020 76
imp 8021 76
all 8022
imp 8023 76
imp 2685 8024
imp 8025 2756
imp 8026 76
imp 8027 704
imp 8028 76
imp 8029 76
imp 371 8030
imp 8031 76
imp 8032 76
all 8033
imp 8034 76
imp 8035 76
all 8036
imp 8037 76
imp 4631 8038
all 8039
imp 8040 76
imp 4749 8041
imp 8042 76
imp 8043 76
imp 337 8044
imp 8045 76
imp 8046 76
all 8047
imp 8048 76
imp 8049 76
all 8050
imp 8051 76
= 1961 355
imp 8053 76
all 8054
imp 8055 76
imp 8056 468
= 499 555
imp 8058 76
all 8059
imp 8060 76
= 505 1073
imp 583 1432
imp 8063 76
imp 8064 76
imp 4568 8065
imp 8066 76
imp 8067 76
imp 8062 8068
imp 8069 76
imp 8070 76
all 8071
imp 8072 76
imp 8073 76
all 8074
imp 8075 76
imp 8076 76
all 8077
imp 8078 76
imp 8079 76
all 8080
imp 8081 76
imp 8061 8082
imp 8083 76
imp 8057 8084
imp 8085 76
imp 8086 4819
imp 8087 76
imp 8088 76
all 8089
imp 8090 76
imp 8091 76
all 8092
imp 8093 76
imp 8094 76
imp 3152 8095
imp 8096 76
imp 8097 76
imp 3543 8098
imp 8099 76
imp 3309 8100
imp 3304 3623
imp 8102 76
imp 8101 8103
imp 8104 76
imp 8105 76
imp 8052 8106
imp 8107 76
imp 8108 76
imp 7905 8109
imp 8110 76
imp 8111 76
imp 8009 8112
imp 8113 76
imp 8114 76
imp 7854 8115
imp 8116 76
imp 8117 76
imp 7994 8118
imp 8119 76
imp 8120 76
all 8121
imp 8122 76
imp 8123 76
all 8124
imp 8125 76
imp 8126 76
all 8127
imp 8128 76
imp 8129 76
all 8130
imp 8131 76
imp 8132 76
all 8133
imp 8134 76
+ 206 114
= 8136 428
imp 4161 8137
imp 4155 5079
imp 8139 76
imp 8138 8140
imp 8141 76
imp 3359 5164
imp 8143 76
imp 8144 76
all 8145
imp 8146 76
imp 8147 76
all 8148
imp 8149 76
imp 3039 5258
imp 8151 76
imp 8152 76
all 8153
imp 8154 76
imp 8155 76
all 8156
imp 8157 76
imp 2685 8158
imp 8159 2756
imp 8160 76
imp 8161 704
imp 8162 76
imp 8163 76
imp 371 8164
imp 8165 76
imp 8166 76
all 8167
imp 8168 76
imp 8169 76
all 8170
imp 8171 76
imp 5188 8172
all 8173
imp 8174 76
imp 5306 8175
imp 8176 76
imp 8177 76
imp 337 8178
imp 8179 76
imp 8180 76
all 8181
imp 8182 76
imp 8183 76
all 8184
imp 8185 76
= 5084 193
imp 8187 76
all 8188
imp 8189 76
imp 8190 468
= 3272 372
imp 8192 76
all 8193
imp 8194 76
+ 428 99
= 8196 399
= 339 1963
imp 8198 76
all 8199
imp 8200 76
+ 1968 114
= 17 8202
imp 8203 76
all 8204
imp 8205 76
imp 8206 76
imp 8201 8207
imp 8208 76
imp 8209 76
imp 1960 8210
imp 8211 76
imp 8212 76
imp 250 8213
imp 8214 76
imp 8215 76
all 8216
imp 8217 76
imp 8218 76
all 8219
imp 8220 76
imp 8221 1432
imp 8222 76
imp 8223 76
imp 5129 8224
imp 8225 76
imp 8226 76
imp 8197 8227
imp 8228 76
imp 8229 76
all 8230
imp 8231 76
imp 8232 76
all 8233
imp 8234 76
imp 8235 76
all 8236
imp 8237 76
imp 8238 76
all 8239
imp 8240 76
imp 8195 8241
imp 8242 76
imp 8191 8243
imp 8244 76
imp 8245 5376
imp 8246 76
imp 8247 76
all 8248
imp 8249 76
imp 8250 76
all 8251
imp 8252 76
imp 8253 76
imp 3152 8254
imp 8255 76
imp 8256 76
imp 3543 8257
imp 8258 76
imp 4161 8259
imp 4155 3623
imp 8261 76
imp 8260 8262
imp 8263 76
imp 8264 76
imp 8186 8265
imp 8266 76
imp 8267 76
imp 7602 8268
imp 8269 76
imp 8270 76
imp 8150 8271
imp 8272 76
imp 8273 76
imp 7566 8274
imp 8275 76
imp 8276 76
imp 8142 8277
imp 8278 76
imp 8279 76
all 8280
imp 8281 76
imp 8282 76
all 8283
imp 8284 76
imp 8285 76
all 8286
imp 8287 76
imp 8288 76
all 8289
imp 8290 76
imp 8291 76
all 8292
imp 8293 76
all 8294
+ 295 114
= 8296 742
imp 8061 8297
imp 8056 5643
imp 8299 76
imp 8298 8300
imp 8301 76
= 555 3293
imp 8303 76
all 8304
imp 8305 76
imp 8306 76
imp 3292 8307
imp 8308 76
imp 8309 5706
imp 8310 76
imp 8311 76
all 8312
imp 8313 76
imp 8314 76
all 8315
imp 8316 76
imp 3359 5717
imp 8318 76
imp 8319 76
all 8320
imp 8321 76
imp 8322 76
all 8323
imp 8324 76
= 506 2178
imp 8326 76
all 8327
imp 8328 76
imp 8329 76
imp 2176 8330
imp 8331 76
imp 8332 5811
imp 8333 76
imp 8334 76
all 8335
imp 8336 76
imp 8337 76
all 8338
imp 8339 76
imp 2685 8340
imp 8341 2756
imp 8342 76
imp 8343 704
imp 8344 76
imp 8345 76
imp 371 8346
imp 8347 76
imp 8348 76
all 8349
imp 8350 76
imp 8351 76
all 8352
imp 8353 76
imp 5741 8354
all 8355
imp 8356 76
imp 5737 8357
imp 8358 76
imp 8359 76
imp 337 8360
imp 8361 76
imp 8362 76
all 8363
imp 8364 76
imp 8365 76
all 8366
imp 8367 76
imp 3039 5811
imp 8369 76
imp 8370 76
all 8371
imp 8372 76
imp 8373 76
all 8374
imp 8375 76
imp 2685 8376
imp 8377 2756
imp 8378 76
imp 8379 704
imp 8380 76
imp 8381 76
imp 371 8382
imp 8383 76
imp 8384 76
all 8385
imp 8386 76
imp 8387 76
all 8388
imp 8389 76
imp 5741 8390
all 8391
imp 8392 76
imp 5859 8393
imp 8394 76
imp 8395 76
imp 337 8396
imp 8397 76
imp 8398 76
all 8399
imp 8400 76
imp 8401 76
all 8402
imp 8403 76
= 5648 437
imp 8405 76
all 8406
imp 8407 76
imp 8408 468
= 1523 379
imp 8410 76
all 8411
imp 8412 76
= 1528 506
imp 1599 1432
imp 8415 76
imp 8416 76
imp 5682 8417
imp 8418 76
imp 8419 76
imp 8414 8420
imp 8421 76
imp 8422 76
all 8423
imp 8424 76
imp 8425 76
all 8426
imp 8427 76
imp 8428 76
all 8429
imp 8430 76
imp 8431 76
all 8432
imp 8433 76
imp 8413 8434
imp 8435 76
imp 8409 8436
imp 8437 76
imp 8438 5929
imp 8439 76
imp 8440 76
all 8441
imp 8442 76
imp 8443 76
all 8444
imp 8445 76
imp 8446 76
imp 3152 8447
imp 8448 76
imp 8449 76
imp 3543 8450
imp 8451 76
imp 8061 8452
imp 8056 3623
imp 8454 76
imp 8453 8455
imp 8456 76
imp 8457 76
imp 8404 8458
imp 8459 76
imp 8460 76
imp 8368 8461
imp 8462 76
imp 8463 76
imp 8325 8464
imp 8465 76
imp 8466 76
imp 8317 8467
imp 8468 76
imp 8469 76
imp 8302 8470
imp 8471 76
imp 8472 76
all 8473
imp 8474 76
imp 8475 76
all 8476
imp 8477 76
imp 8478 76
all 8479
imp 8480 76
imp 8481 76
all 8482
imp 8483 76
imp 8484 76
all 8485
imp 8486 76
all 8487
all 8488
= 3277 555
imp 8195 8490
imp 8190 6192
imp 8492 76
imp 8491 8493
imp 8494 76
imp 3300 6230
imp 8496 76
imp 8497 76
all 8498
imp 8499 76
imp 8500 76
all 8501
imp 8502 76
imp 3359 6241
imp 8504 76
imp 8505 76
all 8506
imp 8507 76
imp 8508 76
all 8509
imp 8510 76
imp 2185 6335
imp 8512 76
imp 8513 76
all 8514
imp 8515 76
imp 8516 76
all 8517
imp 8518 76
imp 2685 8519
imp 8520 2756
imp 8521 76
imp 8522 704
imp 8523 76
imp 8524 76
imp 371 8525
imp 8526 76
imp 8527 76
all 8528
imp 8529 76
imp 8530 76
all 8531
imp 8532 76
imp 6265 8533
all 8534
imp 8535 76
imp 6261 8536
imp 8537 76
imp 8538 76
imp 337 8539
imp 8540 76
imp 8541 76
all 8542
imp 8543 76
imp 8544 76
all 8545
imp 8546 76
imp 3039 6335
imp 8548 76
imp 8549 76
all 8550
imp 8551 76
imp 8552 76
all 8553
imp 8554 76
imp 2685 8555
imp 8556 2756
imp 8557 76
imp 8558 704
imp 8559 76
imp 8560 76
imp 371 8561
imp 8562 76
imp 8563 76
all 8564
imp 8565 76
imp 8566 76
all 8567
imp 8568 76
imp 6265 8569
all 8570
imp 8571 76
imp 6383 8572
imp 8573 76
imp 8574 76
imp 337 8575
imp 8576 76
imp 8577 76
all 8578
imp 8579 76
imp 8580 76
all 8581
imp 8582 76
= 3387 504
imp 8584 76
all 8585
imp 8586 76
imp 8587 468
= 3549 1073
imp 8589 76
all 8590
imp 8591 76
= 3554 389
imp 3434 3582
imp 8594 76
imp 8595 76
imp 8593 8596
imp 8597 76
imp 8598 76
all 8599
imp 8600 76
imp 8601 76
all 8602
imp 8603 76
imp 8604 76
all 8605
imp 8606 76
imp 8607 76
all 8608
imp 8609 76
imp 8592 8610
imp 8611 76
imp 8588 8612
imp 8613 76
imp 8614 6453
imp 8615 76
imp 8616 76
all 8617
imp 8618 76
imp 8619 76
all 8620
imp 8621 76
imp 8622 76
imp 3152 8623
imp 8624 76
imp 8625 76
imp 3543 8626
imp 8627 76
imp 8195 8628
imp 8190 3623
imp 8630 76
imp 8629 8631
imp 8632 76
imp 8633 76
imp 8583 8634
imp 8635 76
imp 8636 76
imp 8547 8637
imp 8638 76
imp 8639 76
imp 8511 8640
imp 8641 76
imp 8642 76
imp 8503 8643
imp 8644 76
imp 8645 76
imp 8495 8646
imp 8647 76
imp 8648 76
all 8649
imp 8650 76
imp 8651 76
all 8652
imp 8653 76
imp 8654 76
all 8655
imp 8656 76
imp 8657 76
all 8658
imp 8659 76
imp 8660 76
all 8661
imp 8662 76
all 8663
all 8664
all 8665
= 3272 379
imp 8667 76
all 8668
imp 8669 76
= 3277 372
imp 8670 8671
= 5648 193
imp 8673 76
all 8674
imp 8675 76
imp 8676 6716
imp 8677 76
imp 8672 8678
imp 8679 76
imp 3300 6754
imp 8681 76
imp 8682 76
all 8683
imp 8684 76
imp 8685 76
all 8686
imp 8687 76
imp 3359 6765
imp 8689 76
imp 8690 76
all 8691
imp 8692 76
imp 8693 76
all 8694
imp 8695 76
imp 2185 6859
imp 8697 76
imp 8698 76
all 8699
imp 8700 76
imp 8701 76
all 8702
imp 8703 76
imp 2685 8704
imp 8705 2756
imp 8706 76
imp 8707 704
imp 8708 76
imp 8709 76
imp 371 8710
imp 8711 76
imp 8712 76
all 8713
imp 8714 76
imp 8715 76
all 8716
imp 8717 76
imp 6789 8718
all 8719
imp 8720 76
imp 6785 8721
imp 8722 76
imp 8723 76
imp 337 8724
imp 8725 76
imp 8726 76
all 8727
imp 8728 76
imp 8729 76
all 8730
imp 8731 76
imp 3039 6859
imp 8733 76
imp 8734 76
all 8735
imp 8736 76
imp 8737 76
all 8738
imp 8739 76
imp 2685 8740
imp 8741 2756
imp 8742 76
imp 8743 704
imp 8744 76
imp 8745 76
imp 371 8746
imp 8747 76
imp 8748 76
all 8749
imp 8750 76
imp 8751 76
all 8752
imp 8753 76
imp 6789 8754
all 8755
imp 8756 76
imp 6907 8757
imp 8758 76
imp 8759 76
imp 337 8760
imp 8761 76
imp 8762 76
all 8763
imp 8764 76
imp 8765 76
all 8766
imp 8767 76
= 3998 504
imp 8769 76
all 8770
imp 8771 76
imp 8772 468
= 3549 399
imp 8774 76
all 8775
imp 8776 76
= 3554 3889
imp 4043 3582
imp 8779 76
imp 8780 76
imp 8778 8781
imp 8782 76
imp 8783 76
all 8784
imp 8785 76
imp 8786 76
all 8787
imp 8788 76
imp 8789 76
all 8790
imp 8791 76
imp 8792 76
all 8793
imp 8794 76
imp 8777 8795
imp 8796 76
imp 8773 8797
imp 8798 76
imp 8799 6977
imp 8800 76
imp 8801 76
all 8802
imp 8803 76
imp 8804 76
all 8805
imp 8806 76
imp 8807 76
imp 3152 8808
imp 8809 76
imp 8810 76
imp 3543 8811
imp 8812 76
imp 8670 8813
imp 8676 3623
imp 8815 76
imp 8814 8816
imp 8817 76
imp 8818 76
imp 8768 8819
imp 8820 76
imp 8821 76
imp 8732 8822
imp 8823 76
imp 8824 76
imp 8696 8825
imp 8826 76
imp 8827 76
imp 8688 8828
imp 8829 76
imp 8830 76
imp 8680 8831
imp 8832 76
imp 8833 76
all 8834
imp 8835 76
imp 8836 76
all 8837
imp 8838 76
imp 8839 76
all 8840
imp 8841 76
imp 8842 76
all 8843
imp 8844 76
imp 8845 76
all 8846
imp 8847 76
all 8848
all 8849
all 8850
all 8851
mp 3270 4288 4288
mp 3170 8853 4288
mp 2560 8854 4288
spec 3662 199 8855
spec 8852 1 8856
spec 8666 114 8857
spec 8489 99 8858
spec 8295 17 8859
spec 8135 5 8860
gen 8861
mp 4264 7987 8862
intro 8863
mp 4267 7986 8864
intro 8865
mp 7984 7985 8866
intro 8867
mp 7638 7639 8868
intro 8869
mp 7386 7387 8870
intro 8871
mp 7148 7149 8872
intro 8873
mp 7045 4288 8874
intro 8875
gen 8876
mp 4304 4288 8877
intro 8878
dne 8879
mp 6521 4288 8880
intro 8881
gen 8882
mp 4307 4288 8883
intro 8884
dne 8885
mp 5997 4288 8886
intro 8887
gen 8888
mp 4310 4288 8889
intro 8890
dne 8891
mp 5444 4288 8892
intro 8893
gen 8894
mp 4313 4288 8895
intro 8896
dne 8897
mp 4887 4288 8898
intro 8899
gen 8900
mp 4316 4317 8901
intro 8902
dne 8903
gen 8904
intro 8905
intro 8906
intro 8907
intro 8908
mp 4287 4302 8909
intro 8910
= 2805 206
imp 8912 76
all 8913
imp 8914 76
= 2032 199
imp 8915 8916
= 903 199
imp 8918 76
all 8919
imp 8920 76
= 1 397
imp 8921 8922
imp 8923 76
imp 8917 8924
imp 8925 76
imp 8926 76
all 8927
= 25 295
imp 8929 76
all 8930
imp 8931 76
= 8 206
imp 8932 8933
= 886 17
imp 8935 76
all 8936
imp 8937 76
= 1 821
imp 8938 8939
imp 8940 76
imp 8934 8941
imp 8942 76
imp 8943 76
all 8944
imp 8945 76
spec 2422 222 4288
spec 8946 114 8947
= 1523 504
imp 8949 76
all 8950
imp 8951 76
+ 193 114
= 8953 437
imp 8952 8954
= 3040 437
imp 8956 76
all 8957
imp 8958 76
imp 8959 3858
imp 8960 76
imp 8955 8961
imp 8962 76
= 3878 428
imp 8964 76
all 8965
imp 8966 76
imp 8967 468
+ 428 1
= 8969 742
imp 8970 76
all 8971
imp 8972 76
+ 372 99
= 8974 379
= 339 402
imp 8976 76
all 8977
imp 8978 76
+ 407 114
= 17 8980
imp 8981 76
all 8982
imp 8983 76
imp 8984 76
imp 8979 8985
imp 8986 76
imp 8987 76
imp 396 8988
imp 8989 76
imp 8990 76
imp 250 8991
imp 8992 76
imp 8993 76
all 8994
imp 8995 76
imp 8996 76
all 8997
imp 8998 76
imp 8999 1432
imp 9000 76
imp 9001 76
imp 3923 9002
imp 9003 76
imp 9004 76
imp 8975 9005
imp 9006 76
imp 9007 76
all 9008
imp 9009 76
imp 9010 76
all 9011
imp 9012 76
imp 9013 76
all 9014
imp 9015 76
imp 9016 76
all 9017
imp 9018 76
imp 8973 9019
imp 9020 76
imp 8968 9021
imp 9022 76
imp 9023 4214
imp 9024 76
imp 9025 76
all 9026
imp 9027 76
imp 9028 76
all 9029
imp 9030 76
imp 9031 76
imp 3152 9032
imp 9033 76
imp 9034 76
imp 3543 9035
imp 9036 76
imp 8952 9037
imp 8959 3623
imp 9039 76
imp 9038 9040
imp 9041 76
imp 9042 76
imp 4151 9043
imp 9044 76
imp 9045 76
imp 4103 9046
imp 9047 76
imp 9048 76
imp 3981 9049
imp 9050 76
imp 9051 76
imp 3955 9052
imp 9053 76
imp 9054 76
imp 8963 9055
imp 9056 76
imp 9057 76
all 9058
imp 9059 76
imp 9060 76
all 9061
imp 9062 76
imp 9063 76
all 9064
imp 9065 76
imp 9066 76
all 9067
imp 9068 76
imp 9069 76
all 9070
imp 9071 76
= 2026 114
imp 9073 76
all 9074
imp 9075 76
imp 9076 161
= 115 193
imp 9078 76
all 9079
imp 9080 76
= 2931 428
imp 2062 2983
imp 9083 76
imp 9084 76
imp 9082 9085
imp 9086 76
imp 9087 76
all 9088
imp 9089 76
imp 9090 76
all 9091
imp 9092 76
imp 9093 76
all 9094
imp 9095 76
imp 9096 76
all 9097
imp 9098 76
imp 9081 9099
imp 9100 76
imp 9077 9101
imp 9102 76
imp 9103 2122
imp 9104 76
imp 9105 76
imp 2266 9106
imp 9107 76
imp 9108 76
all 9109
imp 9110 76
imp 9111 76
all 9112
imp 9113 76
imp 9114 76
all 9115
* 338 295
s 9117
= 147 9118
imp 9119 76
all 9120
imp 9121 76
* 1 9118
+ 9123 17
= 355 9124
imp 9125 76
all 9126
imp 9127 76
imp 9128 76
imp 9122 9129
imp 9130 76
= 2455 114
imp 9132 76
all 9133
imp 9134 76
imp 9135 161
= 115 437
imp 9137 76
all 9138
imp 9139 76
= 2931 742
imp 2489 2983
imp 9142 76
imp 9143 76
imp 9141 9144
imp 9145 76
imp 9146 76
all 9147
imp 9148 76
imp 9149 76
all 9150
imp 9151 76
imp 9152 76
all 9153
imp 9154 76
imp 9155 76
all 9156
imp 9157 76
imp 9140 9158
imp 9159 76
imp 9136 9160
imp 9161 76
imp 9162 2122
imp 9163 76
imp 9164 76
imp 9131 9165
imp 9166 76
imp 9167 76
all 9168
imp 9169 76
imp 9170 76
all 9171
imp 9172 76
imp 9173 76
all 9174
imp 9175 76
* 338 355
s 9177
= 147 9178
imp 9179 76
all 9180
imp 9181 76
* 1 9178
+ 9183 17
= 193 9184
imp 9185 76
all 9186
imp 9187 76
imp 9188 76
imp 9182 9189
imp 9190 76
imp 9191 3007
imp 9192 76
imp 9193 76
all 9194
imp 9195 76
imp 9196 76
all 9197
imp 9198 76
imp 9199 76
all 9200
imp 9201 76
all 9202
= 437 2914
imp 9204 76
all 9205
imp 9206 76
imp 9207 76
imp 2912 9208
imp 9209 76
imp 9210 3007
imp 9211 76
imp 9212 76
all 9213
imp 9214 76
imp 9215 76
all 9216
imp 9217 76
imp 9218 76
all 9219
imp 9220 76
all 9221
all 9222
mp 2560 4288 4288
spec 3021 114 9224
spec 9223 99 9225
spec 9203 199 9226
spec 9176 1 9227
+ 437 114
= 9229 504
imp 3553 9230
imp 3547 4519
imp 9232 76
imp 9231 9233
imp 9234 76
imp 3300 4603
imp 9236 76
imp 9237 76
all 9238
imp 9239 76
imp 9240 76
all 9241
imp 9242 76
imp 2185 4701
imp 9244 76
imp 9245 76
all 9246
imp 9247 76
imp 9248 76
all 9249
imp 9250 76
imp 2685 9251
imp 9252 2756
imp 9253 76
imp 9254 704
imp 9255 76
imp 9256 76
imp 371 9257
imp 9258 76
imp 9259 76
all 9260
imp 9261 76
imp 9262 76
all 9263
imp 9264 76
imp 4631 9265
all 9266
imp 9267 76
imp 4749 9268
imp 9269 76
imp 9270 76
imp 337 9271
imp 9272 76
imp 9273 76
all 9274
imp 9275 76
imp 9276 76
all 9277
imp 9278 76
= 1961 742
imp 9280 76
all 9281
imp 9282 76
imp 9283 468
+ 742 1
= 9285 555
imp 9286 76
all 9287
imp 9288 76
+ 379 99
= 9290 1073
= 339 3898
imp 9292 76
all 9293
imp 9294 76
+ 3903 114
= 17 9296
imp 9297 76
all 9298
imp 9299 76
imp 9300 76
imp 9295 9301
imp 9302 76
imp 9303 76
imp 3896 9304
imp 9305 76
imp 9306 76
imp 250 9307
imp 9308 76
imp 9309 76
all 9310
imp 9311 76
imp 9312 76
all 9313
imp 9314 76
imp 9315 1432
imp 9316 76
imp 9317 76
imp 4568 9318
imp 9319 76
imp 9320 76
imp 9291 9321
imp 9322 76
imp 9323 76
all 9324
imp 9325 76
imp 9326 76
all 9327
imp 9328 76
imp 9329 76
all 9330
imp 9331 76
imp 9332 76
all 9333
imp 9334 76
imp 9289 9335
imp 9336 76
imp 9284 9337
imp 9338 76
imp 9339 4819
imp 9340 76
imp 9341 76
all 9342
imp 9343 76
imp 9344 76
all 9345
imp 9346 76
imp 9347 76
imp 3152 9348
imp 9349 76
imp 9350 76
imp 3543 9351
imp 9352 76
imp 3553 9353
imp 3547 3623
imp 9355 76
imp 9354 9356
imp 9357 76
imp 9358 76
imp 9279 9359
imp 9360 76
imp 9361 76
imp 7905 9362
imp 9363 76
imp 9364 76
imp 9243 9365
imp 9366 76
imp 9367 76
imp 7854 9368
imp 9369 76
imp 9370 76
imp 9235 9371
imp 9372 76
imp 9373 76
all 9374
imp 9375 76
imp 9376 76
all 9377
imp 9378 76
imp 9379 76
all 9380
imp 9381 76
imp 9382 76
all 9383
imp 9384 76
imp 9385 76
all 9386
imp 9387 76
* 293 199
s 9389
= 147 9390
imp 9391 76
all 9392
imp 9393 76
* 1 9390
+ 9395 17
= 206 9396
imp 9397 76
all 9398
imp 9399 76
imp 9400 76
imp 9394 9401
imp 9402 76
imp 9403 2513
imp 9404 76
imp 9405 76
all 9406
imp 9407 76
imp 9408 76
all 9409
imp 9410 76
imp 9411 76
all 9412
= 3040 114
imp 9414 76
all 9415
imp 9416 76
imp 9417 161
= 115 504
imp 9419 76
all 9420
imp 9421 76
= 2931 555
imp 3084 2983
imp 9424 76
imp 9425 76
imp 9423 9426
imp 9427 76
imp 9428 76
all 9429
imp 9430 76
imp 9431 76
all 9432
imp 9433 76
imp 9434 76
all 9435
imp 9436 76
imp 9437 76
all 9438
imp 9439 76
imp 9422 9440
imp 9441 76
imp 9418 9442
imp 9443 76
imp 9444 2122
imp 9445 76
imp 9446 76
imp 2266 9447
imp 9448 76
imp 9449 76
all 9450
imp 9451 76
imp 9452 76
all 9453
imp 9454 76
imp 9455 76
all 9456
imp 9457 76
imp 9131 3007
imp 9459 76
imp 9460 76
all 9461
imp 9462 76
imp 9463 76
all 9464
imp 9465 76
imp 9466 76
all 9467
imp 9468 76
all 9469
= 193 2914
imp 9471 76
all 9472
imp 9473 76
imp 9474 76
imp 2912 9475
imp 9476 76
imp 9477 3007
imp 9478 76
imp 9479 76
all 9480
imp 9481 76
imp 9482 76
all 9483
imp 9484 76
imp 9485 76
all 9486
imp 9487 76
all 9488
all 9489
spec 3021 99 9224
spec 9490 17 9491
spec 9470 206 9492
spec 9458 5 9493
+ 504 114
= 9495 428
imp 8973 9496
imp 8967 5079
imp 9498 76
imp 9497 9499
imp 9500 76
imp 3877 5164
imp 9502 76
imp 9503 76
all 9504
imp 9505 76
imp 9506 76
all 9507
imp 9508 76
imp 5306 5283
imp 9510 76
imp 9511 76
imp 337 9512
imp 9513 76
imp 9514 76
all 9515
imp 9516 76
imp 9517 76
all 9518
imp 9519 76
= 5084 555
imp 9521 76
all 9522
imp 9523 76
imp 9524 468
+ 555 1
= 9526 372
imp 9527 76
all 9528
imp 9529 76
+ 1073 99
= 9531 399
= 339 4543
imp 9533 76
all 9534
imp 9535 76
+ 4548 114
= 17 9537
imp 9538 76
all 9539
imp 9540 76
imp 9541 76
imp 9536 9542
imp 9543 76
imp 9544 76
imp 4540 9545
imp 9546 76
imp 9547 76
imp 250 9548
imp 9549 76
imp 9550 76
all 9551
imp 9552 76
imp 9553 76
all 9554
imp 9555 76
imp 9556 1432
imp 9557 76
imp 9558 76
imp 5129 9559
imp 9560 76
imp 9561 76
imp 9532 9562
imp 9563 76
imp 9564 76
all 9565
imp 9566 76
imp 9567 76
all 9568
imp 9569 76
imp 9570 76
all 9571
imp 9572 76
imp 9573 76
all 9574
imp 9575 76
imp 9530 9576
imp 9577 76
imp 9525 9578
imp 9579 76
imp 9580 5376
imp 9581 76
imp 9582 76
all 9583
imp 9584 76
imp 9585 76
all 9586
imp 9587 76
imp 9588 76
imp 3152 9589
imp 9590 76
imp 9591 76
imp 3543 9592
imp 9593 76
imp 8973 9594
imp 8967 3623
imp 9596 76
imp 9595 9597
imp 9598 76
imp 9599 76
imp 9520 9600
imp 9601 76
imp 9602 76
imp 7602 9603
imp 9604 76
imp 9605 76
imp 9509 9606
imp 9607 76
imp 9608 76
imp 7566 9609
imp 9610 76
imp 9611 76
imp 9501 9612
imp 9613 76
imp 9614 76
all 9615
imp 9616 76
imp 9617 76
all 9618
imp 9619 76
imp 9620 76
all 9621
imp 9622 76
imp 9623 76
all 9624
imp 9625 76
imp 9626 76
all 9627
imp 9628 76
* 1516 5
s 9630
= 192 9631
imp 9632 76
all 9633
imp 9634 76
* 1 9631
+ 9636 99
= 17 9637
imp 9638 76
all 9639
imp 9640 76
imp 9641 76
imp 9635 9642
imp 9643 76
= 7 429
imp 9645 76
all 9646
imp 9647 76
= 5648 222
imp 9649 76
all 9650
imp 9651 76
imp 9652 161
= 2032 379
imp 9654 76
all 9655
imp 9656 76
= 2037 506
imp 5682 2099
imp 9659 76
imp 9660 76
imp 9658 9661
imp 9662 76
imp 9663 76
all 9664
imp 9665 76
imp 9666 76
all 9667
imp 9668 76
imp 9669 76
all 9670
imp 9671 76
imp 9672 76
all 9673
imp 9674 76
imp 9657 9675
imp 9676 76
imp 9653 9677
imp 9678 76
imp 9679 2122
imp 9680 76
imp 9681 76
imp 757 9682
imp 9683 76
imp 9684 76
all 9685
imp 9686 76
imp 9687 76
all 9688
imp 9689 76
imp 3024 9690
imp 9691 3120
imp 9692 76
imp 9693 704
imp 9694 76
imp 9695 76
imp 371 9696
imp 9697 76
imp 9698 76
all 9699
imp 9700 76
imp 9701 76
all 9702
imp 9703 76
imp 9648 9704
all 9705
imp 9706 76
imp 9644 9707
imp 9708 76
imp 9709 76
imp 337 9710
imp 9711 76
imp 9712 76
all 9713
imp 9714 76
imp 9715 76
all 9716
imp 9717 76
imp 9718 76
all 9719
imp 1771 3480
all 9721
imp 9722 76
imp 2438 9723
imp 9724 76
imp 9725 76
imp 337 9726
imp 9727 76
imp 9728 76
all 9729
imp 9730 76
imp 9731 76
all 9732
imp 9733 76
imp 9734 76
all 9735
imp 9736 76
imp 2439 4075
imp 9738 2525
imp 9739 76
imp 9740 704
imp 9741 76
imp 9742 76
imp 371 9743
imp 9744 76
imp 9745 76
all 9746
imp 9747 76
imp 9748 76
all 9749
imp 9750 76
imp 1771 9751
all 9752
imp 9753 76
imp 2438 9754
imp 9755 76
imp 9756 76
imp 337 9757
imp 9758 76
imp 9759 76
all 9760
imp 9761 76
imp 9762 76
all 9763
imp 9764 76
imp 9765 76
all 9766
imp 9767 76
all 9768
imp 2025 2513
imp 9770 76
imp 9771 76
all 9772
imp 9773 76
imp 9774 76
all 9775
imp 9776 76
imp 2439 9777
imp 9778 2525
imp 9779 76
imp 9780 704
imp 9781 76
imp 9782 76
imp 371 9783
imp 9784 76
imp 9785 76
all 9786
imp 9787 76
imp 9788 76
all 9789
imp 9790 76
imp 1771 9791
all 9792
imp 9793 76
imp 2438 9794
imp 9795 76
imp 9796 76
imp 337 9797
imp 9798 76
imp 9799 76
all 9800
imp 9801 76
imp 9802 76
all 9803
imp 9804 76
imp 9805 76
all 9806
imp 9807 76
all 9808
all 9809
= 399 2447
imp 9811 76
all 9812
imp 9813 76
imp 9814 76
imp 2445 9815
imp 9816 76
imp 9817 2513
imp 9818 76
imp 9819 76
all 9820
imp 9821 76
imp 9822 76
all 9823
imp 9824 76
imp 2439 9825
imp 9826 2525
imp 9827 76
imp 9828 704
imp 9829 76
imp 9830 76
imp 371 9831
imp 9832 76
imp 9833 76
all 9834
imp 9835 76
imp 9836 76
all 9837
imp 9838 76
imp 1771 9839
all 9840
imp 9841 76
imp 2438 9842
imp 9843 76
imp 9844 76
imp 337 9845
imp 9846 76
imp 9847 76
all 9848
imp 9849 76
imp 9850 76
all 9851
imp 9852 76
imp 9853 76
all 9854
imp 9855 76
all 9856
all 9857
all 9858
spec 2559 199 9224
spec 9859 222 9860
spec 9810 295 9861
spec 9769 17 9862
spec 9737 296 9863
+ 428 114
= 9865 742
imp 9289 9866
imp 9283 5643
imp 9868 76
imp 9867 9869
imp 9870 76
* 821 742
s 9872
= 147 9873
imp 9874 76
all 9875
imp 9876 76
* 1 9873
+ 9878 17
= 555 9879
imp 9880 76
all 9881
imp 9882 76
imp 9883 76
imp 9877 9884
imp 9885 76
imp 9886 5706
imp 9887 76
imp 9888 76
all 9889
imp 9890 76
imp 9891 76
all 9892
imp 9893 76
imp 7846 5717
imp 9895 76
imp 9896 76
all 9897
imp 9898 76
imp 9899 76
all 9900
imp 9901 76
imp 7478 5811
imp 9903 76
imp 9904 76
all 9905
imp 9906 76
imp 9907 76
all 9908
imp 9909 76
imp 2685 9910
imp 9911 2756
imp 9912 76
imp 9913 704
imp 9914 76
imp 9915 76
imp 371 9916
imp 9917 76
imp 9918 76
all 9919
imp 9920 76
imp 9921 76
all 9922
imp 9923 76
imp 5741 9924
all 9925
imp 9926 76
imp 5737 9927
imp 9928 76
imp 9929 76
imp 337 9930
imp 9931 76
imp 9932 76
all 9933
imp 9934 76
imp 9935 76
all 9936
imp 9937 76
imp 2025 5811
imp 9939 76
imp 9940 76
all 9941
imp 9942 76
imp 9943 76
all 9944
imp 9945 76
imp 2685 9946
imp 9947 2756
imp 9948 76
imp 9949 704
imp 9950 76
imp 9951 76
imp 371 9952
imp 9953 76
imp 9954 76
all 9955
imp 9956 76
imp 9957 76
all 9958
imp 9959 76
imp 5741 9960
all 9961
imp 9962 76
imp 5859 9963
imp 9964 76
imp 9965 76
imp 337 9966
imp 9967 76
imp 9968 76
all 9969
imp 9970 76
imp 9971 76
all 9972
imp 9973 76
= 5648 372
imp 9975 76
all 9976
imp 9977 76
imp 9978 468
+ 372 1
= 9980 379
imp 9981 76
all 9982
imp 9983 76
+ 399 99
= 9985 506
= 339 5104
imp 9987 76
all 9988
imp 9989 76
+ 5109 114
= 17 9991
imp 9992 76
all 9993
imp 9994 76
imp 9995 76
imp 9990 9996
imp 9997 76
imp 9998 76
imp 5101 9999
imp 10000 76
imp 10001 76
imp 250 10002
imp 10003 76
imp 10004 76
all 10005
imp 10006 76
imp 10007 76
all 10008
imp 10009 76
imp 10010 1432
imp 10011 76
imp 10012 76
imp 5682 10013
imp 10014 76
imp 10015 76
imp 9986 10016
imp 10017 76
imp 10018 76
all 10019
imp 10020 76
imp 10021 76
all 10022
imp 10023 76
imp 10024 76
all 10025
imp 10026 76
imp 10027 76
all 10028
imp 10029 76
imp 9984 10030
imp 10031 76
imp 9979 10032
imp 10033 76
imp 10034 5929
imp 10035 76
imp 10036 76
all 10037
imp 10038 76
imp 10039 76
all 10040
imp 10041 76
imp 10042 76
imp 3152 10043
imp 10044 76
imp 10045 76
imp 3543 10046
imp 10047 76
imp 9289 10048
imp 9283 3623
imp 10050 76
imp 10049 10051
imp 10052 76
imp 10053 76
imp 9974 10054
imp 10055 76
imp 10056 76
imp 9938 10057
imp 10058 76
imp 10059 76
imp 9902 10060
imp 10061 76
imp 10062 76
imp 9894 10063
imp 10064 76
imp 10065 76
imp 9871 10066
imp 10067 76
imp 10068 76
all 10069
imp 10070 76
imp 10071 76
all 10072
imp 10073 76
imp 10074 76
all 10075
imp 10076 76
imp 10077 76
all 10078
imp 10079 76
imp 10080 76
all 10081
imp 10082 76
imp 3542 76
all 10084
= 17 193
imp 10086 4123
imp 10086 76
imp 10088 161
imp 10089 76
imp 10087 10090
imp 10091 76
imp 10092 704
imp 10093 76
imp 10094 76
imp 371 10095
imp 10096 76
imp 10097 76
all 10098
imp 10099 76
imp 10100 76
all 10101
imp 10102 76
imp 1771 10103
all 10104
imp 10105 76
imp 2438 10106
imp 10107 76
imp 10108 76
imp 337 10109
imp 10110 76
imp 10111 76
all 10112
imp 10113 76
imp 10114 76
all 10115
imp 10116 76
imp 10117 76
all 10118
imp 10119 76
imp 2439 9251
imp 10121 2525
imp 10122 76
imp 10123 704
imp 10124 76
imp 10125 76
imp 371 10126
imp 10127 76
imp 10128 76
all 10129
imp 10130 76
imp 10131 76
all 10132
imp 10133 76
imp 1771 10134
all 10135
imp 10136 76
imp 2438 10137
imp 10138 76
imp 10139 76
imp 337 10140
imp 10141 76
imp 10142 76
all 10143
imp 10144 76
imp 10145 76
all 10146
imp 10147 76
imp 10148 76
all 10149
imp 10150 76
all 10151
imp 388 2513
imp 10153 76
imp 10154 76
all 10155
imp 10156 76
imp 10157 76
all 10158
imp 10159 76
imp 2439 10160
imp 10161 2525
imp 10162 76
imp 10163 704
imp 10164 76
imp 10165 76
imp 371 10166
imp 10167 76
imp 10168 76
all 10169
imp 10170 76
imp 10171 76
all 10172
imp 10173 76
imp 1771 10174
all 10175
imp 10176 76
imp 2438 10177
imp 10178 76
imp 10179 76
imp 337 10180
imp 10181 76
imp 10182 76
all 10183
imp 10184 76
imp 10185 76
all 10186
imp 10187 76
imp 10188 76
all 10189
imp 10190 76
all 10191
all 10192
= 1073 2447
imp 10194 76
all 10195
imp 10196 76
imp 10197 76
imp 2445 10198
imp 10199 76
imp 10200 2513
imp 10201 76
imp 10202 76
all 10203
imp 10204 76
imp 10205 76
all 10206
imp 10207 76
imp 2439 10208
imp 10209 2525
imp 10210 76
imp 10211 704
imp 10212 76
imp 10213 76
imp 371 10214
imp 10215 76
imp 10216 76
all 10217
imp 10218 76
imp 10219 76
all 10220
imp 10221 76
imp 1771 10222
all 10223
imp 10224 76
imp 2438 10225
imp 10226 76
imp 10227 76
imp 337 10228
imp 10229 76
imp 10230 76
all 10231
imp 10232 76
imp 10233 76
all 10234
imp 10235 76
imp 10236 76
all 10237
imp 10238 76
all 10239
all 10240
all 10241
spec 2559 222 9224
spec 10242 114 10243
spec 10193 355 10244
spec 10152 99 10245
spec 10120 887 10246
+ 742 114
= 10248 555
imp 9530 10249
imp 9524 6192
imp 10251 76
imp 10250 10252
imp 10253 76
* 821 555
s 10255
= 147 10256
imp 10257 76
all 10258
imp 10259 76
* 1 10256
+ 10261 17
= 372 10262
imp 10263 76
all 10264
imp 10265 76
imp 10266 76
imp 10260 10267
imp 10268 76
imp 10269 6230
imp 10270 76
imp 10271 76
all 10272
imp 10273 76
imp 10274 76
all 10275
imp 10276 76
imp 7558 6241
imp 10278 76
imp 10279 76
all 10280
imp 10281 76
imp 10282 76
all 10283
imp 10284 76
imp 1039 6335
imp 10286 76
imp 10287 76
all 10288
imp 10289 76
imp 10290 76
all 10291
imp 10292 76
imp 2685 10293
imp 10294 2756
imp 10295 76
imp 10296 704
imp 10297 76
imp 10298 76
imp 371 10299
imp 10300 76
imp 10301 76
all 10302
imp 10303 76
imp 10304 76
all 10305
imp 10306 76
imp 6265 10307
all 10308
imp 10309 76
imp 6261 10310
imp 10311 76
imp 10312 76
imp 337 10313
imp 10314 76
imp 10315 76
all 10316
imp 10317 76
imp 10318 76
all 10319
imp 10320 76
imp 1088 6335
imp 10322 76
imp 10323 76
all 10324
imp 10325 76
imp 10326 76
all 10327
imp 10328 76
imp 2685 10329
imp 10330 2756
imp 10331 76
imp 10332 704
imp 10333 76
imp 10334 76
imp 371 10335
imp 10336 76
imp 10337 76
all 10338
imp 10339 76
imp 10340 76
all 10341
imp 10342 76
imp 6265 10343
all 10344
imp 10345 76
imp 6383 10346
imp 10347 76
imp 10348 76
imp 337 10349
imp 10350 76
imp 10351 76
all 10352
imp 10353 76
imp 10354 76
all 10355
imp 10356 76
= 3387 379
imp 10358 76
all 10359
imp 10360 76
imp 10361 468
+ 379 1
= 10363 1073
imp 10364 76
all 10365
imp 10366 76
+ 506 99
= 10368 389
= 339 1736
imp 10370 76
all 10371
imp 10372 76
+ 1741 114
= 17 10374
imp 10375 76
all 10376
imp 10377 76
imp 10378 76
imp 10373 10379
imp 10380 76
imp 10381 76
imp 1734 10382
imp 10383 76
imp 10384 76
imp 250 10385
imp 10386 76
imp 10387 76
all 10388
imp 10389 76
imp 10390 76
all 10391
imp 10392 76
imp 10393 1432
imp 10394 76
imp 10395 76
imp 3434 10396
imp 10397 76
imp 10398 76
imp 10369 10399
imp 10400 76
imp 10401 76
all 10402
imp 10403 76
imp 10404 76
all 10405
imp 10406 76
imp 10407 76
all 10408
imp 10409 76
imp 10410 76
all 10411
imp 10412 76
imp 10367 10413
imp 10414 76
imp 10362 10415
imp 10416 76
imp 10417 6453
imp 10418 76
imp 10419 76
all 10420
imp 10421 76
imp 10422 76
all 10423
imp 10424 76
imp 10425 76
imp 3152 10426
imp 10427 76
imp 10428 76
imp 3543 10429
imp 10430 76
imp 9530 10431
imp 9524 3623
imp 10433 76
imp 10432 10434
imp 10435 76
imp 10436 76
imp 10357 10437
imp 10438 76
imp 10439 76
imp 10321 10440
imp 10441 76
imp 10442 76
imp 10285 10443
imp 10444 76
imp 10445 76
imp 10277 10446
imp 10447 76
imp 10448 76
imp 10254 10449
imp 10450 76
imp 10451 76
all 10452
imp 10453 76
imp 10454 76
all 10455
imp 10456 76
imp 10457 76
all 10458
imp 10459 76
imp 10460 76
all 10461
imp 10462 76
imp 10463 76
all 10464
imp 10465 76
+ 428 295
= 10467 742
imp 9289 10468
= 295 1288
imp 9283 10470
imp 10471 76
imp 10469 10472
imp 10473 76
* 438 742
s 10475
= 147 10476
imp 10477 76
all 10478
imp 10479 76
* 1 10476
+ 10481 17
= 555 10482
imp 10483 76
all 10484
imp 10485 76
imp 10486 76
imp 10480 10487
imp 10488 76
imp 8408 161
imp 5682 1602
imp 10491 76
imp 10492 76
imp 8414 10493
imp 10494 76
imp 10495 76
all 10496
imp 10497 76
imp 10498 76
all 10499
imp 10500 76
imp 10501 76
all 10502
imp 10503 76
imp 10504 76
all 10505
imp 10506 76
imp 8413 10507
imp 10508 76
imp 10490 10509
imp 10510 76
imp 10511 3336
imp 10512 76
imp 10513 76
imp 10489 10514
imp 10515 76
imp 10516 76
all 10517
imp 10518 76
imp 10519 76
all 10520
imp 10521 76
* 438 504
s 10523
= 147 10524
imp 10525 76
all 10526
imp 10527 76
* 1 10524
+ 10529 17
= 428 10530
imp 10531 76
all 10532
imp 10533 76
imp 10534 76
imp 10528 10535
imp 10536 76
imp 10511 649
imp 10538 76
imp 10539 76
imp 10537 10540
imp 10541 76
imp 10542 76
all 10543
imp 10544 76
imp 10545 76
all 10546
imp 10547 76
= 17 428
imp 10549 9910
imp 10549 76
imp 10551 161
imp 10552 76
imp 10550 10553
imp 10554 76
imp 10555 704
imp 10556 76
imp 10557 76
imp 371 10558
imp 10559 76
imp 10560 76
all 10561
imp 10562 76
imp 10563 76
all 10564
imp 10565 76
imp 5741 10566
all 10567
imp 10568 76
imp 5737 10569
imp 10570 76
imp 10571 76
imp 337 10572
imp 10573 76
imp 10574 76
all 10575
imp 10576 76
imp 10577 76
all 10578
imp 10579 76
imp 10549 9946
imp 10581 10553
imp 10582 76
imp 10583 704
imp 10584 76
imp 10585 76
imp 371 10586
imp 10587 76
imp 10588 76
all 10589
imp 10590 76
imp 10591 76
all 10592
imp 10593 76
imp 5741 10594
all 10595
imp 10596 76
imp 5859 10597
imp 10598 76
imp 10599 76
imp 337 10600
imp 10601 76
imp 10602 76
all 10603
imp 10604 76
imp 10605 76
all 10606
imp 10607 76
imp 10511 178
imp 10609 76
imp 10610 76
imp 10034 10611
imp 10612 76
imp 10613 76
all 10614
imp 10615 76
imp 10616 76
all 10617
imp 10618 76
imp 10619 76
imp 3152 10620
imp 10621 76
imp 10622 76
imp 3543 10623
imp 10624 76
imp 9289 10625
imp 10626 10051
imp 10627 76
imp 10628 76
imp 10608 10629
imp 10630 76
imp 10631 76
imp 10580 10632
imp 10633 76
imp 10634 76
imp 10548 10635
imp 10636 76
imp 10637 76
imp 10522 10638
imp 10639 76
imp 10640 76
imp 10474 10641
imp 10642 76
imp 10643 76
all 10644
imp 10645 76
imp 10646 76
all 10647
imp 10648 76
imp 10649 76
all 10650
imp 10651 76
imp 10652 76
all 10653
imp 10654 76
spec 10464 114 4288
+ 504 206
= 10657 428
imp 8973 10658
= 206 429
imp 8967 10660
imp 10661 76
imp 10659 10662
imp 10663 76
* 194 428
s 10665
= 147 10666
imp 10667 76
all 10668
imp 10669 76
* 1 10666
+ 10671 17
= 742 10672
imp 10673 76
all 10674
imp 10675 76
imp 10676 76
imp 10670 10677
imp 10678 76
imp 8190 161
imp 8221 623
imp 10681 76
imp 10682 76
imp 5129 10683
imp 10684 76
imp 10685 76
imp 8197 10686
imp 10687 76
imp 10688 76
all 10689
imp 10690 76
imp 10691 76
all 10692
imp 10693 76
imp 10694 76
all 10695
imp 10696 76
imp 10697 76
all 10698
imp 10699 76
imp 8195 10700
imp 10701 76
imp 10680 10702
imp 10703 76
= 295 52
imp 10705 76
imp 10704 10706
imp 10707 76
imp 10708 76
imp 10679 10709
imp 10710 76
imp 10711 76
all 10712
imp 10713 76
imp 10714 76
all 10715
imp 10716 76
* 194 437
s 10718
= 147 10719
imp 10720 76
all 10721
imp 10722 76
* 1 10719
+ 10724 17
= 504 10725
imp 10726 76
all 10727
imp 10728 76
imp 10729 76
imp 10723 10730
imp 10731 76
imp 10704 649
imp 10733 76
imp 10734 76
imp 10732 10735
imp 10736 76
imp 10737 76
all 10738
imp 10739 76
imp 10740 76
all 10741
imp 10742 76
= 17 504
imp 10744 7574
imp 10744 76
imp 10746 161
imp 10747 76
imp 10745 10748
imp 10749 76
imp 10750 704
imp 10751 76
imp 10752 76
imp 371 10753
imp 10754 76
imp 10755 76
all 10756
imp 10757 76
imp 10758 76
all 10759
imp 10760 76
imp 5188 10761
all 10762
imp 10763 76
imp 5184 10764
imp 10765 76
imp 10766 76
imp 337 10767
imp 10768 76
imp 10769 76
all 10770
imp 10771 76
imp 10772 76
all 10773
imp 10774 76
imp 10744 5266
imp 10776 10748
imp 10777 76
imp 10778 704
imp 10779 76
imp 10780 76
imp 371 10781
imp 10782 76
imp 10783 76
all 10784
imp 10785 76
imp 10786 76
all 10787
imp 10788 76
imp 5188 10789
all 10790
imp 10791 76
imp 5306 10792
imp 10793 76
imp 10794 76
imp 337 10795
imp 10796 76
imp 10797 76
all 10798
imp 10799 76
imp 10800 76
all 10801
imp 10802 76
= 5 199
imp 10704 178
imp 10805 76
imp 10806 76
imp 9580 10807
imp 10808 76
imp 10809 76
all 10810
imp 10811 76
imp 10812 76
all 10813
imp 10814 76
imp 10815 76
imp 3152 10816
imp 10817 76
imp 10818 76
imp 10804 10819
imp 10820 76
imp 8973 10821
imp 10822 9597
imp 10823 76
imp 10824 76
imp 10803 10825
imp 10826 76
imp 10827 76
imp 10775 10828
imp 10829 76
imp 10830 76
imp 10743 10831
imp 10832 76
imp 10833 76
imp 10717 10834
imp 10835 76
imp 10836 76
imp 10664 10837
imp 10838 76
imp 10839 76
all 10840
imp 10841 76
imp 10842 76
all 10843
imp 10844 76
imp 10845 76
all 10846
imp 10847 76
spec 10653 99 4288
+ 437 199
= 10850 504
imp 3553 10851
= 199 877
imp 3547 10853
imp 10854 76
imp 10852 10855
imp 10856 76
* 887 504
s 10858
= 147 10859
imp 10860 76
all 10861
imp 10862 76
* 1 10859
+ 10864 17
= 428 10865
imp 10866 76
all 10867
imp 10868 76
imp 10869 76
imp 10863 10870
imp 10871 76
imp 8056 161
imp 4568 626
imp 10874 76
imp 10875 76
imp 8062 10876
imp 10877 76
imp 10878 76
all 10879
imp 10880 76
imp 10881 76
all 10882
imp 10883 76
imp 10884 76
all 10885
imp 10886 76
imp 10887 76
all 10888
imp 10889 76
imp 8061 10890
imp 10891 76
imp 10873 10892
imp 10893 76
= 206 52
imp 10895 76
imp 10894 10896
imp 10897 76
imp 10898 76
imp 10872 10899
imp 10900 76
imp 10901 76
all 10902
imp 10903 76
imp 10904 76
all 10905
imp 10906 76
* 887 193
s 10908
= 147 10909
imp 10910 76
all 10911
imp 10912 76
* 1 10909
+ 10914 17
= 437 10915
imp 10916 76
all 10917
imp 10918 76
imp 10919 76
imp 10913 10920
imp 10921 76
= 199 52
imp 10923 76
imp 10894 10924
imp 10925 76
imp 10926 76
imp 10922 10927
imp 10928 76
imp 10929 76
all 10930
imp 10931 76
imp 10932 76
all 10933
imp 10934 76
= 17 437
imp 10936 7877
imp 10936 76
imp 10938 161
imp 10939 76
imp 10937 10940
imp 10941 76
imp 10942 704
imp 10943 76
imp 10944 76
imp 371 10945
imp 10946 76
imp 10947 76
all 10948
imp 10949 76
imp 10950 76
all 10951
imp 10952 76
imp 4631 10953
all 10954
imp 10955 76
imp 4627 10956
imp 10957 76
imp 10958 76
imp 337 10959
imp 10960 76
imp 10961 76
all 10962
imp 10963 76
imp 10964 76
all 10965
imp 10966 76
imp 10936 9251
imp 10968 10940
imp 10969 76
imp 10970 704
imp 10971 76
imp 10972 76
imp 371 10973
imp 10974 76
imp 10975 76
all 10976
imp 10977 76
imp 10978 76
all 10979
imp 10980 76
imp 4631 10981
all 10982
imp 10983 76
imp 4749 10984
imp 10985 76
imp 10986 76
imp 337 10987
imp 10988 76
imp 10989 76
all 10990
imp 10991 76
imp 10992 76
all 10993
imp 10994 76
= 5 222
= 1 114
imp 10894 178
imp 10998 76
imp 10999 76
imp 9339 11000
imp 11001 76
imp 11002 76
all 11003
imp 11004 76
imp 11005 76
all 11006
imp 11007 76
imp 11008 76
imp 10997 11009
imp 11010 76
imp 11011 76
imp 10996 11012
imp 11013 76
imp 3553 11014
imp 11015 9356
imp 11016 76
imp 11017 76
imp 10995 11018
imp 11019 76
imp 11020 76
imp 10967 11021
imp 11022 76
imp 11023 76
imp 10935 11024
imp 11025 76
imp 11026 76
imp 10907 11027
imp 11028 76
imp 11029 76
imp 10857 11030
imp 11031 76
imp 11032 76
all 11033
imp 11034 76
imp 11035 76
all 11036
imp 11037 76
spec 10846 17 4288
+ 193 222
= 11040 437
imp 8952 11041
= 222 438
imp 8959 11043
imp 11044 76
imp 11042 11045
imp 11046 76
* 296 437
s 11048
= 147 11049
imp 11050 76
all 11051
imp 11052 76
* 1 11049
+ 11054 17
= 504 11055
imp 11056 76
all 11057
imp 11058 76
imp 11059 76
imp 11053 11060
imp 11061 76
imp 4155 161
imp 4187 623
imp 11064 76
imp 11065 76
imp 3923 11066
imp 11067 76
imp 11068 76
imp 4163 11069
imp 11070 76
imp 11071 76
all 11072
imp 11073 76
imp 11074 76
all 11075
imp 11076 76
imp 11077 76
all 11078
imp 11079 76
imp 11080 76
all 11081
imp 11082 76
imp 4161 11083
imp 11084 76
imp 11063 11085
imp 11086 76
imp 11087 10924
imp 11088 76
imp 11089 76
imp 11062 11090
imp 11091 76
imp 11092 76
all 11093
imp 11094 76
imp 11095 76
all 11096
imp 11097 76
* 296 355
s 11099
= 147 11100
imp 11101 76
all 11102
imp 11103 76
* 1 11100
+ 11105 17
= 193 11106
imp 11107 76
all 11108
imp 11109 76
imp 11110 76
imp 11104 11111
imp 11112 76
imp 11087 3336
imp 11114 76
imp 11115 76
imp 11113 11116
imp 11117 76
imp 11118 76
all 11119
imp 11120 76
imp 11121 76
all 11122
imp 11123 76
imp 10086 4075
imp 11125 10090
imp 11126 76
imp 11127 704
imp 11128 76
imp 11129 76
imp 371 11130
imp 11131 76
imp 11132 76
all 11133
imp 11134 76
imp 11135 76
all 11136
imp 11137 76
imp 3997 11138
all 11139
imp 11140 76
imp 1414 11141
imp 11142 76
imp 11143 76
imp 337 11144
imp 11145 76
imp 11146 76
all 11147
imp 11148 76
imp 11149 76
all 11150
imp 11151 76
imp 3997 10103
all 11153
imp 11154 76
imp 4115 11155
imp 11156 76
imp 11157 76
imp 337 11158
imp 11159 76
imp 11160 76
all 11161
imp 11162 76
imp 11163 76
all 11164
imp 11165 76
= 17 114
= 1 99
imp 11087 178
imp 11169 76
imp 11170 76
imp 9023 11171
imp 11172 76
imp 11173 76
all 11174
imp 11175 76
imp 11176 76
all 11177
imp 11178 76
imp 11179 76
imp 11168 11180
imp 11181 76
imp 11182 76
imp 11167 11183
imp 11184 76
imp 8952 11185
imp 467 162
imp 11187 76
imp 8959 11188
imp 11189 76
imp 11186 11190
imp 11191 76
imp 11192 76
imp 11166 11193
imp 11194 76
imp 11195 76
imp 11152 11196
imp 11197 76
imp 11198 76
imp 11124 11199
imp 11200 76
imp 11201 76
imp 11098 11202
imp 11203 76
imp 11204 76
imp 11047 11205
imp 11206 76
imp 11207 76
all 11208
imp 11209 76
spec 11036 5 4288
spec 11208 1 4288
mp 3288 4288 4288
mp 3347 4288 4288
mp 3370 4288 4288
mp 3494 4288 4288
mp 3542 4288 4288
= 294 438
imp 11218 76
all 11219
imp 11220 76
imp 11221 3543
imp 2459 468
imp 11223 76
imp 11222 11224
imp 11225 76
imp 11221 3152
imp 2460 76
imp 11227 11228
imp 11229 76
mp 11221 4288 4288
mp 3543 4288 11231
mp 3152 4288 11231
* 429 437
s 11234
= 147 11235
imp 11236 76
all 11237
imp 11238 76
* 1 11235
+ 11240 17
= 504 11241
imp 11242 76
all 11243
imp 11244 76
imp 11245 76
imp 11239 11246
imp 11247 76
imp 8967 161
imp 8999 623
imp 11250 76
imp 11251 76
imp 3923 11252
imp 11253 76
imp 11254 76
imp 8975 11255
imp 11256 76
imp 11257 76
all 11258
imp 11259 76
imp 11260 76
all 11261
imp 11262 76
imp 11263 76
all 11264
imp 11265 76
imp 11266 76
all 11267
imp 11268 76
imp 8973 11269
imp 11270 76
imp 11249 11271
imp 11272 76
imp 11273 2122
imp 11274 76
imp 11275 76
imp 11248 11276
imp 11277 76
imp 11278 76
all 11279
imp 11280 76
imp 11281 76
all 11282
imp 11283 76
imp 11284 76
all 11285
* 338 504
s 11287
= 147 11288
imp 11289 76
all 11290
imp 11291 76
* 1 11288
+ 11293 17
= 428 11294
imp 11295 76
all 11296
imp 11297 76
imp 11298 76
imp 11292 11299
imp 11300 76
= 1961 114
imp 11302 76
all 11303
imp 11304 76
imp 11305 161
= 115 555
imp 11307 76
all 11308
imp 11309 76
= 2931 1073
imp 4568 2983
imp 11312 76
imp 11313 76
imp 11311 11314
imp 11315 76
imp 11316 76
all 11317
imp 11318 76
imp 11319 76
all 11320
imp 11321 76
imp 11322 76
all 11323
imp 11324 76
imp 11325 76
all 11326
imp 11327 76
imp 11310 11328
imp 11329 76
imp 11306 11330
imp 11331 76
imp 11332 2122
imp 11333 76
imp 11334 76
imp 11301 11335
imp 11336 76
imp 11337 76
all 11338
imp 11339 76
imp 11340 76
all 11341
imp 11342 76
imp 11343 76
all 11344
imp 11345 76
* 338 428
s 11347
= 147 11348
imp 11349 76
all 11350
imp 11351 76
* 1 11348
+ 11353 17
= 742 11354
imp 11355 76
all 11356
imp 11357 76
imp 11358 76
imp 11352 11359
imp 11360 76
imp 11361 3007
imp 11362 76
imp 11363 76
all 11364
imp 11365 76
imp 11366 76
all 11367
imp 11368 76
imp 11369 76
all 11370
imp 11371 76
all 11372
= 555 2914
imp 11374 76
all 11375
imp 11376 76
imp 11377 76
imp 2912 11378
imp 11379 76
imp 11380 3007
imp 11381 76
imp 11382 76
all 11383
imp 11384 76
imp 11385 76
all 11386
imp 11387 76
imp 11388 76
all 11389
imp 11390 76
all 11391
all 11392
spec 3021 295 9224
spec 11393 206 11394
spec 11373 193 11395
spec 11346 355 11396
imp 10894 2122
imp 11398 76
imp 11399 76
imp 10872 11400
imp 11401 76
imp 11402 76
all 11403
imp 11404 76
imp 11405 76
all 11406
imp 11407 76
imp 11408 76
all 11409
= 5084 114
imp 11411 76
all 11412
imp 11413 76
imp 11414 161
= 115 372
imp 11416 76
all 11417
imp 11418 76
= 2931 399
imp 5129 2983
imp 11421 76
imp 11422 76
imp 11420 11423
imp 11424 76
imp 11425 76
all 11426
imp 11427 76
imp 11428 76
all 11429
imp 11430 76
imp 11431 76
all 11432
imp 11433 76
imp 11434 76
all 11435
imp 11436 76
imp 11419 11437
imp 11438 76
imp 11415 11439
imp 11440 76
imp 11441 2122
imp 11442 76
imp 11443 76
imp 11361 11444
imp 11445 76
imp 11446 76
all 11447
imp 11448 76
imp 11449 76
all 11450
imp 11451 76
imp 11452 76
all 11453
imp 11454 76
* 338 742
s 11456
= 147 11457
imp 11458 76
all 11459
imp 11460 76
* 1 11457
+ 11462 17
= 555 11463
imp 11464 76
all 11465
imp 11466 76
imp 11467 76
imp 11461 11468
imp 11469 76
imp 11470 3007
imp 11471 76
imp 11472 76
all 11473
imp 11474 76
imp 11475 76
all 11476
imp 11477 76
imp 11478 76
all 11479
imp 11480 76
all 11481
= 372 2914
imp 11483 76
all 11484
imp 11485 76
imp 11486 76
imp 2912 11487
imp 11488 76
imp 11489 3007
imp 11490 76
imp 11491 76
all 11492
imp 11493 76
imp 11494 76
all 11495
imp 11496 76
imp 11497 76
all 11498
imp 11499 76
all 11500
all 11501
spec 3021 355 9224
spec 11502 295 11503
spec 11482 437 11504
spec 11455 222 11505
* 1288 504
s 11507
= 147 11508
imp 11509 76
all 11510
imp 11511 76
* 1 11508
+ 11513 17
= 428 11514
imp 11515 76
all 11516
imp 11517 76
imp 11518 76
imp 11512 11519
imp 11520 76
imp 9283 161
imp 9315 623
imp 11523 76
imp 11524 76
imp 4568 11525
imp 11526 76
imp 11527 76
imp 9291 11528
imp 11529 76
imp 11530 76
all 11531
imp 11532 76
imp 11533 76
all 11534
imp 11535 76
imp 11536 76
all 11537
imp 11538 76
imp 11539 76
all 11540
imp 11541 76
imp 9289 11542
imp 11543 76
imp 11522 11544
imp 11545 76
= 99 52
imp 11547 76
imp 11546 11548
imp 11549 76
imp 11550 76
imp 11521 11551
imp 11552 76
imp 11553 76
all 11554
imp 11555 76
imp 11556 76
all 11557
imp 10489 10540
imp 11559 76
imp 11560 76
all 11561
imp 11562 76
imp 11563 76
all 11564
imp 8587 161
imp 3579 623
imp 11567 76
imp 11568 76
imp 3434 11569
imp 11570 76
imp 11571 76
imp 8593 11572
imp 11573 76
imp 11574 76
all 11575
imp 11576 76
imp 11577 76
all 11578
imp 11579 76
imp 11580 76
all 11581
imp 11582 76
imp 11583 76
all 11584
imp 11585 76
imp 8592 11586
imp 11587 76
imp 11566 11588
imp 11589 76
imp 11590 178
imp 11591 76
imp 11592 76
imp 10417 11593
imp 11594 76
imp 11595 76
all 11596
imp 11597 76
imp 11598 76
all 11599
imp 11600 76
= 3998 1073
imp 11602 76
all 11603
imp 11604 76
imp 11605 468
+ 1073 1
= 11607 399
imp 11608 76
all 11609
imp 11610 76
+ 389 99
= 11612 3889
= 339 3409
imp 11614 76
all 11615
imp 11616 76
+ 3414 114
= 17 11618
imp 11619 76
all 11620
imp 11621 76
imp 11622 76
imp 11617 11623
imp 11624 76
imp 11625 76
imp 3405 11626
imp 11627 76
imp 11628 76
imp 250 11629
imp 11630 76
imp 11631 76
all 11632
imp 11633 76
imp 11634 76
all 11635
imp 11636 76
imp 11637 1432
imp 11638 76
imp 11639 76
imp 4043 11640
imp 11641 76
imp 11642 76
imp 11613 11643
imp 11644 76
imp 11645 76
all 11646
imp 11647 76
imp 11648 76
all 11649
imp 11650 76
imp 11651 76
all 11652
imp 11653 76
imp 11654 76
all 11655
imp 11656 76
imp 11611 11657
imp 11658 76
imp 11606 11659
imp 11660 76
= 3998 428
imp 11662 76
all 11663
imp 11664 76
imp 11665 161
= 8969 399
imp 11667 76
all 11668
imp 11669 76
= 8974 3889
imp 4043 11252
imp 11672 76
imp 11673 76
imp 11671 11674
imp 11675 76
imp 11676 76
all 11677
imp 11678 76
imp 11679 76
all 11680
imp 11681 76
imp 11682 76
all 11683
imp 11684 76
imp 11685 76
all 11686
imp 11687 76
imp 11670 11688
imp 11689 76
imp 11666 11690
imp 11691 76
imp 11692 178
imp 11693 76
imp 11694 76
imp 11661 11695
imp 11696 76
imp 11697 76
all 11698
imp 11699 76
imp 11700 76
all 11701
imp 11702 76
imp 10361 1762
* 52 206
= 11705 17
imp 11706 76
imp 617 11707
imp 11708 76
imp 11709 76
imp 10393 11710
imp 11711 76
imp 11712 76
imp 3434 11713
imp 11714 76
imp 11715 76
imp 10369 11716
imp 11717 76
imp 11718 76
all 11719
imp 11720 76
imp 11721 76
all 11722
imp 11723 76
imp 11724 76
all 11725
imp 11726 76
imp 11727 76
all 11728
imp 11729 76
imp 10367 11730
imp 11731 76
imp 11704 11732
imp 11733 76
= 99 1
imp 11735 76
imp 11590 11736
imp 11737 76
imp 11738 76
imp 11734 11739
imp 11740 76
imp 11741 76
all 11742
imp 11743 76
spec 11701 17 4288
imp 9978 467
imp 10010 1355
imp 11747 76
imp 11748 76
imp 5682 11749
imp 11750 76
imp 11751 76
imp 9986 11752
imp 11753 76
imp 11754 76
all 11755
imp 11756 76
imp 11757 76
all 11758
imp 11759 76
imp 11760 76
all 11761
imp 11762 76
imp 11763 76
all 11764
imp 11765 76
imp 9984 11766
imp 11767 76
imp 11746 11768
imp 11769 76
imp 10511 981
imp 11771 76
imp 11772 76
imp 11770 11773
imp 11774 76
spec 11742 1 4288
mp 11770 4288 4288
mp 10511 4288 4288
imp 11590 11735
imp 11734 11779
imp 11692 91
imp 11661 11781
all 11782
+ 555 193
= 372 11784
= 379 9980
= 4632 399
imp 11787 76
all 11788
imp 11789 76
imp 11790 468
+ 399 1
= 11792 506
imp 11793 76
all 11794
imp 11795 76
+ 3889 99
= 11797 518
= 339 4018
imp 11799 76
all 11800
imp 11801 76
+ 4023 114
= 17 11803
imp 11804 76
all 11805
imp 11806 76
imp 11807 76
imp 11802 11808
imp 11809 76
imp 11810 76
imp 4016 11811
imp 11812 76
imp 11813 76
imp 250 11814
imp 11815 76
imp 11816 76
all 11817
imp 11818 76
imp 11819 76
all 11820
imp 11821 76
imp 11822 1432
imp 11823 76
imp 11824 76
imp 4677 11825
imp 11826 76
imp 11827 76
imp 11798 11828
imp 11829 76
imp 11830 76
all 11831
imp 11832 76
imp 11833 76
all 11834
imp 11835 76
imp 11836 76
all 11837
imp 11838 76
imp 11839 76
all 11840
imp 11841 76
imp 11796 11842
imp 11843 76
imp 11791 11844
imp 11845 76
= 4632 99
imp 11847 76
all 11848
imp 11849 76
imp 11850 161
= 100 506
imp 11852 76
all 11853
imp 11854 76
= 3206 518
imp 4677 3241
imp 11857 76
imp 11858 76
imp 11856 11859
imp 11860 76
imp 11861 76
all 11862
imp 11863 76
imp 11864 76
all 11865
imp 11866 76
imp 11867 76
all 11868
imp 11869 76
imp 11870 76
all 11871
imp 11872 76
imp 11855 11873
imp 11874 76
imp 11851 11875
imp 11876 76
imp 11877 91
imp 11846 11878
all 11879
all 11880
imp 11786 11881
= 1073 8
= 5189 114
imp 11884 76
all 11885
imp 11886 76
imp 11887 468
= 115 389
imp 11889 76
all 11890
imp 11891 76
= 2931 3406
imp 5234 3175
imp 11894 76
imp 11895 76
imp 11893 11896
imp 11897 76
imp 11898 76
all 11899
imp 11900 76
imp 11901 76
all 11902
imp 11903 76
imp 11904 76
all 11905
imp 11906 76
imp 11907 76
all 11908
imp 11909 76
imp 11892 11910
imp 11911 76
imp 11888 11912
imp 11913 76
= 5189 99
imp 11915 76
all 11916
imp 11917 76
imp 11918 161
= 100 389
imp 11920 76
all 11921
imp 11922 76
= 3206 3406
imp 5234 3241
imp 11925 76
imp 11926 76
imp 11924 11927
imp 11928 76
imp 11929 76
all 11930
imp 11931 76
imp 11932 76
all 11933
imp 11934 76
imp 11935 76
all 11936
imp 11937 76
imp 11938 76
all 11939
imp 11940 76
imp 11923 11941
imp 11942 76
imp 11919 11943
imp 11944 76
imp 11945 91
imp 11914 11946
all 11947
all 11948
imp 11883 11949
all 11950
spec 3269 372 8853
spec 11951 555 11952
spec 11882 193 11953
+ 372 437
= 1 11955
refl 11784
law 11957
subst 11956 11784 372 4288 11958
mp 11785 11954 11959
spec 11783 17 11960
spec 11780 1 11961
mp 11770 11962 4288
mp 10511 11963 4288
mp 980 11778 11964
intro 11965
mp 11772 11777 11966
intro 11967
mp 11775 11776 11968
intro 11969
mp 11744 11745 11970
intro 11971
intro 11972
mp 648 4288 4288
intro 11974
intro 11975
mp 10538 4288 11976
intro 11977
dne 11978
mp 648 11973 11979
intro 11980
intro 11778
intro 11982
mp 10538 4288 11983
intro 11984
dne 11985
mp 10511 11981 11986
intro 11987
mp 10539 4288 4288
intro 11989
intro 11990
mp 11559 4288 11991
intro 11992
dne 11993
mp 10539 11988 11994
intro 11995
mp 10489 4288 4288
intro 11997
intro 11998
mp 11559 4288 11999
intro 12000
dne 12001
mp 10489 11996 12002
intro 12003
mp 11560 12004 4288
mp 11703 4288 12005
intro 12006
gen 12007
mp 11562 4288 12008
intro 12009
dne 12010
mp 11601 4288 12011
intro 12012
gen 12013
mp 11565 4288 12014
intro 12015
dne 12016
intro 12017
mp 11547 4288 4288
intro 12019
intro 12020
mp 11549 4288 12021
intro 12022
dne 12023
mp 11547 12018 12024
intro 12025
mp 11546 4288 4288
intro 12027
intro 12028
mp 11549 4288 12029
intro 12030
dne 12031
mp 11546 12026 12032
intro 12033
mp 11550 4288 4288
intro 12035
intro 12036
mp 11552 4288 12037
intro 12038
dne 12039
mp 11550 12034 12040
intro 12041
mp 11521 4288 4288
intro 12043
intro 12044
mp 11552 4288 12045
intro 12046
dne 12047
mp 11521 12042 12048
intro 12049
mp 11553 12050 4288
mp 10619 4288 12051
intro 12052
gen 12053
mp 11555 4288 12054
intro 12055
dne 12056
mp 10815 4288 12057
intro 12058
gen 12059
mp 11558 4288 12060
intro 12061
dne 12062
mp 11008 4288 12063
intro 12064
gen 12065
mp 11410 11506 12066
intro 12067
dne 12068
mp 11179 4288 12069
intro 12070
gen 12071
mp 11286 11397 12072
intro 12073
dne 12074
mp 3614 11233 12075
intro 12076
mp 3617 11232 12077
intro 12078
intro 12079
= 2805 5
imp 12081 76
all 12082
imp 12083 76
= 398 6
imp 12085 76
all 12086
imp 12087 76
imp 12084 12088
spec 153 114 4288
spec 12089 193 12090
+ 0 222
+ 12092 1
= 12093 437
imp 12094 76
all 12095
imp 12096 76
= 2032 12092
imp 12098 76
all 12099
imp 12100 76
+ 0 199
= 2805 12102
imp 12103 76
all 12104
imp 12105 76
+ 12102 1
= 12107 5
imp 12108 76
all 12109
imp 12110 76
imp 12111 12084
imp 12106 12112
= 1274 17
imp 12114 76
all 12115
imp 12116 76
= 1274 5
imp 12118 76
all 12119
imp 12120 76
imp 95 12121
imp 12117 12122
all 12123
+ 0 114
spec 112 114 4288
spec 12124 12125 12126
spec 12113 193 12127
= 114 12125
= 222 1
imp 12130 12084
spec 97 114 4288
spec 12131 12125 12132
= 1 12092
spec 3 114 4288
refl 12125
law 12136
subst 12134 12125 114 12135 12137
mp 12129 12133 12138
mp 12101 12128 12139
+ 11040 1
= 12141 437
imp 12142 76
all 12143
imp 12144 76
= 12093 11040
imp 12146 76
all 12147
imp 12148 76
= 12107 10850
imp 12150 76
all 12151
imp 12152 76
+ 10850 1
= 12154 5
imp 12155 76
all 12156
imp 12157 76
imp 12158 12111
imp 12153 12159
+ 0 206
+ 12161 1
= 12162 17
imp 12163 76
all 12164
imp 12165 76
= 12162 5
imp 12167 76
all 12168
imp 12169 76
imp 95 12170
imp 12166 12171
all 12172
spec 112 12125 4288
spec 12173 3277 12174
spec 12160 193 12175
= 2032 222
imp 12177 76
all 12178
imp 12179 76
= 2 193
imp 12181 76
all 12182
imp 12183 76
= 2 437
imp 12185 76
all 12186
imp 12187 76
+ 437 5
= 12107 12189
imp 12190 76
all 12191
imp 12192 76
imp 12084 12193
imp 12188 12194
= 2 504
imp 12196 76
all 12197
imp 12198 76
+ 0 17
+ 12200 1
+ 504 5
= 12201 12202
imp 12203 76
all 12204
imp 12205 76
imp 95 12206
imp 12199 12207
all 12208
= 2 99
imp 12210 76
all 12211
imp 12212 76
= 12201 122
imp 12214 76
all 12215
imp 12216 76
imp 95 12217
imp 12213 12218
all 12219
all 12220
spec 131 0 4288
spec 12221 355 12222
spec 12209 114 12223
spec 12195 114 12224
spec 84 355 4288
mp 12184 12225 12226
spec 79 114 4288
mp 12180 12227 12228
mp 12149 12176 12229
= 11040 1
imp 12231 12158
spec 97 3277 4288
spec 12232 193 12233
mp 3278 12234 4288
mp 12145 12230 12235
mp 12097 12140 12236
mp 2464 12091 12237
mp 11221 12080 12238
intro 12239
mp 3276 4288 4288
mp 3278 12240 12241
intro 12242
mp 3621 4288 12243
mp 2459 4288 4288
mp 468 4288 12245
mp 161 12246 12245
intro 12247
intro 12248
= 194 114
= 438 1
= 3040 5
imp 12252 76
all 12253
imp 12254 76
imp 12251 12255
spec 97 194 4288
spec 12256 114 12257
= 1 222
refl 114
law 12260
subst 12259 114 194 4288 12261
mp 12250 12258 12262
mp 2459 12249 12263
intro 12264
mp 3283 4288 4288
mp 3284 12265 12266
intro 12267
mp 3624 12244 12268
intro 12269
intro 12270
mp 2460 4288 4288
intro 12272
intro 12273
mp 11229 4288 12274
intro 12275
dne 12276
mp 2460 12271 12277
intro 12278
mp 11227 4288 4288
intro 12280
intro 12281
mp 11229 4288 12282
intro 12283
dne 12284
mp 11227 12279 12285
intro 12286
= 398 877
imp 12288 76
all 12289
imp 12290 76
imp 12291 11168
imp 3857 161
imp 12293 76
imp 12292 12294
imp 12295 76
imp 11166 12296
imp 1771 10981
all 12298
imp 12299 76
imp 2438 12300
imp 12301 76
imp 12302 76
imp 337 12303
imp 12304 76
imp 12305 76
all 12306
imp 12307 76
imp 12308 76
all 12309
imp 12310 76
= 903 17
imp 12312 76
all 12313
imp 12314 76
imp 12315 10997
= 25 206
imp 12317 76
all 12318
imp 12319 76
imp 12320 161
imp 12321 76
imp 12316 12322
imp 12323 76
imp 12311 12324
all 12325
imp 11087 2122
imp 12327 76
imp 12328 76
imp 11113 12329
imp 12330 76
imp 12331 76
all 12332
imp 12333 76
imp 12334 76
all 12335
imp 12336 76
imp 1771 10789
all 12338
imp 12339 76
imp 2438 12340
imp 12341 76
imp 12342 76
imp 337 12343
imp 12344 76
imp 12345 76
all 12346
imp 12347 76
imp 12348 76
all 12349
imp 12350 76
imp 8938 3152
imp 8932 161
imp 12353 76
imp 12352 12354
imp 12355 76
imp 12351 12356
all 12357
all 12358
imp 12337 12359
* 338 193
s 12361
= 147 12362
imp 12363 76
all 12364
imp 12365 76
* 1 12362
+ 12367 17
= 437 12368
imp 12369 76
all 12370
imp 12371 76
imp 12372 76
imp 12366 12373
imp 12374 76
imp 12375 11335
imp 12376 76
imp 12377 76
all 12378
imp 12379 76
imp 12380 76
all 12381
imp 12382 76
imp 3024 9946
imp 12384 3120
imp 12385 76
imp 12386 704
imp 12387 76
imp 12388 76
imp 371 12389
imp 12390 76
imp 12391 76
all 12392
imp 12393 76
imp 12394 76
all 12395
imp 12396 76
imp 1771 12397
all 12398
imp 12399 76
imp 2438 12400
imp 12401 76
imp 12402 76
imp 337 12403
imp 12404 76
imp 12405 76
all 12406
imp 12407 76
imp 12408 76
all 12409
imp 12410 76
imp 12411 3161
all 12412
all 12413
imp 12383 12414
all 12415
* 338 437
s 12417
= 147 12418
imp 12419 76
all 12420
imp 12421 76
* 1 12418
+ 12423 17
= 504 12424
imp 12425 76
all 12426
imp 12427 76
imp 12428 76
imp 12422 12429
imp 12430 76
imp 12431 3007
imp 12432 76
imp 12433 76
all 12434
imp 12435 76
imp 12436 76
all 12437
imp 12438 76
imp 1088 3108
imp 12440 76
imp 12441 76
all 12442
imp 12443 76
imp 12444 76
all 12445
imp 12446 76
imp 3024 12447
imp 12448 3120
imp 12449 76
imp 12450 704
imp 12451 76
imp 12452 76
imp 371 12453
imp 12454 76
imp 12455 76
all 12456
imp 12457 76
imp 12458 76
all 12459
imp 12460 76
imp 1771 12461
all 12462
imp 12463 76
imp 2438 12464
imp 12465 76
imp 12466 76
imp 337 12467
imp 12468 76
imp 12469 76
all 12470
imp 12471 76
imp 12472 76
all 12473
imp 12474 76
imp 12475 3161
all 12476
all 12477
imp 12439 12478
all 12479
all 12480
= 428 2914
imp 12482 76
all 12483
imp 12484 76
imp 12485 76
imp 2912 12486
imp 12487 76
imp 12488 3007
imp 12489 76
imp 12490 76
all 12491
imp 12492 76
imp 12493 76
all 12494
imp 12495 76
= 506 3032
imp 12497 76
all 12498
imp 12499 76
imp 12500 76
imp 3030 12501
imp 12502 76
imp 12503 3108
imp 12504 76
imp 12505 76
all 12506
imp 12507 76
imp 12508 76
all 12509
imp 12510 76
imp 3024 12511
imp 12512 3120
imp 12513 76
imp 12514 704
imp 12515 76
imp 12516 76
imp 371 12517
imp 12518 76
imp 12519 76
all 12520
imp 12521 76
imp 12522 76
all 12523
imp 12524 76
imp 1771 12525
all 12526
imp 12527 76
imp 2438 12528
imp 12529 76
imp 12530 76
imp 337 12531
imp 12532 76
imp 12533 76
all 12534
imp 12535 76
imp 12536 76
all 12537
imp 12538 76
imp 12539 3161
all 12540
all 12541
imp 12496 12542
all 12543
all 12544
all 12545
mp 3170 4288 4288
spec 3169 199 12547
spec 12546 222 12548
spec 12481 193 12549
spec 12416 114 12550
spec 12360 17 12551
mp 3370 12552 4288
spec 12326 194 12553
spec 12297 1 12554
mp 3542 12555 4288
mp 11230 12287 12556
intro 12557
mp 11223 4288 4288
intro 12559
intro 12560
mp 11225 4288 12561
intro 12562
dne 12563
mp 11223 12558 12564
intro 12565
mp 11222 4288 4288
intro 12567
intro 12568
mp 11225 4288 12569
intro 12570
dne 12571
mp 11222 12566 12572
intro 12573
imp 4115 11141
imp 12575 76
imp 12576 76
imp 337 12577
imp 12578 76
imp 12579 76
all 12580
imp 12581 76
imp 12582 76
all 12583
imp 12584 76
imp 12291 10997
imp 12586 12294
imp 12587 76
imp 12585 12588
imp 1771 10953
all 12590
imp 12591 76
imp 2438 12592
imp 12593 76
imp 12594 76
imp 337 12595
imp 12596 76
imp 12597 76
all 12598
imp 12599 76
imp 12600 76
all 12601
imp 12602 76
imp 12315 12259
imp 12604 12322
imp 12605 76
imp 12603 12606
all 12607
imp 11062 12329
imp 12609 76
imp 12610 76
all 12611
imp 12612 76
imp 12613 76
all 12614
imp 12615 76
imp 1771 10761
all 12617
imp 12618 76
imp 2438 12619
imp 12620 76
imp 12621 76
imp 337 12622
imp 12623 76
imp 12624 76
all 12625
imp 12626 76
imp 12627 76
all 12628
imp 12629 76
imp 12630 12356
all 12631
all 12632
imp 12616 12633
imp 3024 9910
imp 12635 3120
imp 12636 76
imp 12637 704
imp 12638 76
imp 12639 76
imp 371 12640
imp 12641 76
imp 12642 76
all 12643
imp 12644 76
imp 12645 76
all 12646
imp 12647 76
imp 1771 12648
all 12649
imp 12650 76
imp 2438 12651
imp 12652 76
imp 12653 76
imp 337 12654
imp 12655 76
imp 12656 76
all 12657
imp 12658 76
imp 12659 76
all 12660
imp 12661 76
imp 12662 3161
all 12663
all 12664
imp 11343 12665
all 12666
imp 1039 3108
imp 12668 76
imp 12669 76
all 12670
imp 12671 76
imp 12672 76
all 12673
imp 12674 76
imp 3024 12675
imp 12676 3120
imp 12677 76
imp 12678 704
imp 12679 76
imp 12680 76
imp 371 12681
imp 12682 76
imp 12683 76
all 12684
imp 12685 76
imp 12686 76
all 12687
imp 12688 76
imp 1771 12689
all 12690
imp 12691 76
imp 2438 12692
imp 12693 76
imp 12694 76
imp 337 12695
imp 12696 76
imp 12697 76
all 12698
imp 12699 76
imp 12700 76
all 12701
imp 12702 76
imp 12703 3161
all 12704
all 12705
imp 11369 12706
all 12707
all 12708
= 3889 3032
imp 12710 76
all 12711
imp 12712 76
imp 12713 76
imp 3030 12714
imp 12715 76
imp 12716 3108
imp 12717 76
imp 12718 76
all 12719
imp 12720 76
imp 12721 76
all 12722
imp 12723 76
imp 3024 12724
imp 12725 3120
imp 12726 76
imp 12727 704
imp 12728 76
imp 12729 76
imp 371 12730
imp 12731 76
imp 12732 76
all 12733
imp 12734 76
imp 12735 76
all 12736
imp 12737 76
imp 1771 12738
all 12739
imp 12740 76
imp 2438 12741
imp 12742 76
imp 12743 76
imp 337 12744
imp 12745 76
imp 12746 76
all 12747
imp 12748 76
imp 12749 76
all 12750
imp 12751 76
imp 12752 3161
all 12753
all 12754
imp 11388 12755
all 12756
all 12757
all 12758
spec 3169 295 12547
spec 12759 206 12760
spec 12709 193 12761
spec 12667 114 12762
spec 12634 99 12763
mp 3347 12764 4288
spec 12608 194 12765
spec 12589 5 12766
mp 3494 12767 4288
mp 11226 12574 12768
intro 12769
mp 3285 4288 4288
intro 12771
intro 12772
mp 3287 4288 12773
intro 12774
dne 12775
mp 3285 12770 12776
intro 12777
mp 3279 4288 4288
intro 12779
intro 12780
mp 3287 4288 12781
intro 12782
dne 12783
mp 3279 12778 12784
intro 12785
mp 3288 12786 4288
mp 3627 11217 12787
intro 12788
mp 3630 11216 12789
intro 12790
mp 3633 11215 12791
intro 12792
mp 3636 11214 12793
intro 12794
mp 3639 11213 12795
intro 12796
mp 3642 11212 12797
intro 12798
mp 11210 11211 12799
intro 12800
mp 11038 11039 12801
intro 12802
mp 10848 10849 12803
intro 12804
mp 10655 10656 12805
intro 12806
mp 10466 4288 12807
intro 12808
gen 12809
mp 10085 10247 12810
intro 12811
dne 12812
mp 10083 4288 12813
intro 12814
gen 12815
mp 9720 9864 12816
intro 12817
dne 12818
mp 9629 4288 12819
intro 12820
gen 12821
mp 9413 9494 12822
intro 12823
dne 12824
mp 9388 4288 12825
intro 12826
gen 12827
mp 9116 9228 12828
intro 12829
dne 12830
mp 9072 4288 12831
intro 12832
gen 12833
mp 8928 8948 12834
intro 12835
dne 12836
gen 12837
gen 12838
gen 12839
gen 12840
gen 12841
gen 12842
intro 12843
intro 12844
intro 12845
mp 3666 8911 12846
intro 12847
intro 4288
mp 3271 12848 12849
intro 12850
mp 3171 12851 12849
intro 12852
= 17 199
* 293 437
s 12855
= 147 12856
imp 12857 76
all 12858
imp 12859 76
* 1 12856
+ 12861 17
= 504 12862
imp 12863 76
all 12864
imp 12865 76
imp 12866 76
imp 12860 12867
imp 12868 76
imp 12869 2125
imp 12870 76
imp 12871 76
all 12872
imp 12873 76
imp 12874 76
all 12875
imp 12876 76
imp 12854 12877
imp 12854 76
imp 12879 161
imp 12880 76
imp 12878 12881
imp 12882 76
imp 12883 704
imp 12884 76
imp 12885 76
imp 371 12886
imp 12887 76
imp 12888 76
all 12889
imp 12890 76
imp 12891 76
all 12892
imp 12893 76
imp 2654 12894
all 12895
imp 12896 76
imp 2650 12897
imp 12898 76
imp 12899 76
imp 337 12900
imp 12901 76
imp 12902 76
all 12903
imp 12904 76
imp 12905 76
all 12906
imp 12907 76
imp 12908 76
all 12909
imp 2439 3116
imp 12911 2525
imp 12912 76
imp 12913 704
imp 12914 76
imp 12915 76
imp 371 12916
imp 12917 76
imp 12918 76
all 12919
imp 12920 76
imp 12921 76
all 12922
imp 12923 76
imp 1771 12924
all 12925
imp 12926 76
imp 2438 12927
imp 12928 76
imp 12929 76
imp 337 12930
imp 12931 76
imp 12932 76
all 12933
imp 12934 76
imp 12935 76
all 12936
imp 12937 76
imp 12938 76
all 12939
imp 12940 76
all 12941
imp 757 2513
imp 12943 76
imp 12944 76
all 12945
imp 12946 76
imp 12947 76
all 12948
imp 12949 76
imp 2439 12950
imp 12951 2525
imp 12952 76
imp 12953 704
imp 12954 76
imp 12955 76
imp 371 12956
imp 12957 76
imp 12958 76
all 12959
imp 12960 76
imp 12961 76
all 12962
imp 12963 76
imp 1771 12964
all 12965
imp 12966 76
imp 2438 12967
imp 12968 76
imp 12969 76
imp 337 12970
imp 12971 76
imp 12972 76
all 12973
imp 12974 76
imp 12975 76
all 12976
imp 12977 76
imp 12978 76
all 12979
imp 12980 76
all 12981
all 12982
= 372 2447
imp 12984 76
all 12985
imp 12986 76
imp 12987 76
imp 2445 12988
imp 12989 76
imp 12990 2513
imp 12991 76
imp 12992 76
all 12993
imp 12994 76
imp 12995 76
all 12996
imp 12997 76
imp 2439 12998
imp 12999 2525
imp 13000 76
imp 13001 704
imp 13002 76
imp 13003 76
imp 371 13004
imp 13005 76
imp 13006 76
all 13007
imp 13008 76
imp 13009 76
all 13010
imp 13011 76
imp 1771 13012
all 13013
imp 13014 76
imp 2438 13015
imp 13016 76
imp 13017 76
imp 337 13018
imp 13019 76
imp 13020 76
all 13021
imp 13022 76
imp 13023 76
all 13024
imp 13025 76
imp 13026 76
all 13027
imp 13028 76
all 13029
all 13030
all 13031
spec 2559 99 9224
spec 13032 17 13033
spec 12983 5 13034
spec 12942 1 13035
spec 2555 163 13036
* 293 206
s 13038
= 147 13039
imp 13040 76
all 13041
imp 13042 76
* 1 13039
+ 13044 17
= 295 13045
imp 13046 76
all 13047
imp 13048 76
imp 13049 76
imp 13043 13050
imp 13051 76
= 398 222
imp 13053 76
all 13054
imp 13055 76
imp 13056 161
imp 8916 76
all 13058
imp 13059 76
= 2037 355
= 294 2820
imp 13062 76
all 13063
imp 13064 76
+ 2825 222
= 17 13066
imp 13067 76
all 13068
imp 13069 76
imp 13070 76
imp 13065 13071
imp 13072 76
imp 13073 76
imp 2818 13074
imp 13075 76
imp 13076 76
imp 250 13077
imp 13078 76
imp 13079 76
all 13080
imp 13081 76
imp 13082 76
all 13083
imp 13084 76
imp 13085 2099
imp 13086 76
imp 13087 76
imp 13061 13088
imp 13089 76
imp 13090 76
all 13091
imp 13092 76
imp 13093 76
all 13094
imp 13095 76
imp 13096 76
all 13097
imp 13098 76
imp 13099 76
all 13100
imp 13101 76
imp 13060 13102
imp 13103 76
imp 13057 13104
imp 13105 76
imp 13106 2122
imp 13107 76
imp 13108 76
imp 13052 13109
imp 13110 76
imp 13111 76
all 13112
imp 13113 76
imp 13114 76
all 13115
imp 13116 76
imp 13117 76
all 13118
imp 13119 76
imp 2684 3133
all 13121
imp 13122 76
imp 2680 13123
imp 13124 76
imp 13125 76
imp 337 13126
imp 13127 76
imp 13128 76
all 13129
imp 13130 76
imp 13131 76
all 13132
imp 13133 76
= 99 99
* 397 295
s 13136
= 147 13137
imp 13138 76
all 13139
imp 13140 76
* 1 13137
+ 13142 17
= 355 13143
imp 13144 76
all 13145
imp 13146 76
imp 13147 76
imp 13141 13148
imp 13149 76
imp 8921 161
= 2810 193
imp 1818 2848
imp 13153 76
imp 13154 76
imp 13152 13155
imp 13156 76
imp 13157 76
all 13158
imp 13159 76
imp 13160 76
all 13161
imp 13162 76
imp 13163 76
all 13164
imp 13165 76
imp 13166 76
all 13167
imp 13168 76
imp 8915 13169
imp 13170 76
imp 13151 13171
imp 13172 76
imp 13173 2122
imp 13174 76
imp 13175 76
imp 13150 13176
imp 13177 76
imp 13178 76
all 13179
imp 13180 76
imp 13181 76
all 13182
imp 13183 76
imp 13135 13184
imp 13135 76
imp 13186 161
imp 13187 76
imp 13185 13188
imp 13189 76
imp 13190 2888
imp 13191 76
imp 13192 76
imp 13134 13193
imp 13194 76
imp 13195 76
all 13196
imp 13197 76
imp 13198 76
all 13199
s 293
* 13201 5
s 13202
= 192 13203
imp 13204 76
all 13205
imp 13206 76
* 1 13203
+ 13208 99
= 17 13209
imp 13210 76
all 13211
imp 13212 76
imp 13213 76
imp 13207 13214
imp 13215 76
= 7 397
imp 13217 76
all 13218
imp 13219 76
imp 13220 2538
all 13221
imp 13222 76
imp 13216 13223
imp 13224 76
imp 13225 76
imp 337 13226
imp 13227 76
imp 13228 76
all 13229
imp 13230 76
imp 13231 76
all 13232
imp 13233 76
= 339 838
imp 13235 76
all 13236
imp 13237 76
+ 843 114
= 17 13239
imp 13240 76
all 13241
imp 13242 76
imp 13243 76
imp 13238 13244
imp 13245 76
= 7 295
imp 13247 76
all 13248
imp 13249 76
imp 13250 2769
all 13251
imp 13252 76
imp 13246 13253
imp 13254 76
imp 13255 76
imp 337 13256
imp 13257 76
imp 13258 76
all 13259
imp 13260 76
imp 13261 76
all 13262
imp 13263 76
= 114 114
imp 1272 161
imp 1315 3313
imp 13267 76
imp 13268 76
imp 1280 13269
imp 13270 76
imp 13271 76
all 13272
imp 13273 76
imp 13274 76
all 13275
imp 13276 76
imp 13277 76
all 13278
imp 13279 76
imp 13280 76
all 13281
imp 13282 76
imp 1278 13283
imp 13284 76
imp 13266 13285
imp 13286 76
imp 13287 2122
imp 13288 76
imp 13289 76
imp 3970 13290
imp 13291 76
imp 13292 76
all 13293
imp 13294 76
imp 13295 76
all 13296
imp 13297 76
imp 13265 13298
imp 13265 76
imp 13300 161
imp 13301 76
imp 13299 13302
imp 13303 76
imp 13304 2888
imp 13305 76
imp 13306 76
imp 13264 13307
imp 13308 76
imp 13309 76
all 13310
imp 13311 76
imp 13312 76
all 13313
imp 13314 76
imp 13234 13315
imp 2654 3133
all 13317
imp 13318 76
imp 2650 13319
imp 13320 76
imp 13321 76
imp 337 13322
imp 13323 76
imp 13324 76
all 13325
imp 13326 76
imp 13327 76
all 13328
imp 13329 76
= 3878 222
imp 13331 76
all 13332
imp 13333 76
imp 13334 161
= 2032 742
imp 13336 76
all 13337
imp 13338 76
= 2037 379
imp 3923 2099
imp 13341 76
imp 13342 76
imp 13340 13343
imp 13344 76
imp 13345 76
all 13346
imp 13347 76
imp 13348 76
all 13349
imp 13350 76
imp 13351 76
all 13352
imp 13353 76
imp 13354 76
all 13355
imp 13356 76
imp 13339 13357
imp 13358 76
imp 13335 13359
imp 13360 76
imp 13361 2122
imp 13362 76
imp 13363 76
imp 2185 13364
imp 13365 76
imp 13366 76
all 13367
imp 13368 76
imp 13369 76
all 13370
imp 13371 76
imp 10086 13372
imp 13373 10090
imp 13374 76
imp 13375 704
imp 13376 76
imp 13377 76
imp 371 13378
imp 13379 76
imp 13380 76
all 13381
imp 13382 76
imp 13383 76
all 13384
imp 13385 76
imp 2684 13386
all 13387
imp 13388 76
imp 2680 13389
imp 13390 76
imp 13391 76
imp 337 13392
imp 13393 76
imp 13394 76
all 13395
imp 13396 76
imp 13397 76
all 13398
imp 13399 76
= 99 222
* 397 193
s 13402
= 147 13403
imp 13404 76
all 13405
imp 13406 76
* 1 13403
+ 13408 17
= 437 13409
imp 13410 76
all 13411
imp 13412 76
imp 13413 76
imp 13407 13414
imp 13415 76
+ 887 1
= 13417 199
imp 13418 76
all 13419
imp 13420 76
imp 13421 161
= 2805 355
imp 13423 76
all 13424
imp 13425 76
= 2810 504
= 294 558
imp 13428 76
all 13429
imp 13430 76
+ 563 222
= 17 13432
imp 13433 76
all 13434
imp 13435 76
imp 13436 76
imp 13431 13437
imp 13438 76
imp 13439 76
imp 554 13440
imp 13441 76
imp 13442 76
imp 250 13443
imp 13444 76
imp 13445 76
all 13446
imp 13447 76
imp 13448 76
all 13449
imp 13450 76
imp 13451 2848
imp 13452 76
imp 13453 76
imp 13427 13454
imp 13455 76
imp 13456 76
all 13457
imp 13458 76
imp 13459 76
all 13460
imp 13461 76
imp 13462 76
all 13463
imp 13464 76
imp 13465 76
all 13466
imp 13467 76
imp 13426 13468
imp 13469 76
imp 13422 13470
imp 13471 76
imp 13472 2122
imp 13473 76
imp 13474 76
imp 13416 13475
imp 13476 76
imp 13477 76
all 13478
imp 13479 76
imp 13480 76
all 13481
imp 13482 76
imp 13401 13483
imp 13401 76
imp 13485 161
imp 13486 76
imp 13484 13487
imp 13488 76
imp 13489 2888
imp 13490 76
imp 13491 76
imp 13400 13492
imp 13493 76
imp 13494 76
all 13495
imp 13496 76
imp 13497 76
all 13498
imp 13499 76
imp 13330 13500
all 13501
imp 2439 2752
imp 13503 2525
imp 13504 76
imp 13505 704
imp 13506 76
imp 13507 76
imp 371 13508
imp 13509 76
imp 13510 76
all 13511
imp 13512 76
imp 13513 76
all 13514
imp 13515 76
imp 2654 13516
all 13517
imp 13518 76
imp 2650 13519
imp 13520 76
imp 13521 76
imp 337 13522
imp 13523 76
imp 13524 76
all 13525
imp 13526 76
imp 13527 76
all 13528
imp 13529 76
= 1961 222
imp 13531 76
all 13532
imp 13533 76
imp 13534 161
= 2032 555
imp 13536 76
all 13537
imp 13538 76
= 2037 1073
imp 4568 2099
imp 13541 76
imp 13542 76
imp 13540 13543
imp 13544 76
imp 13545 76
all 13546
imp 13547 76
imp 13548 76
all 13549
imp 13550 76
imp 13551 76
all 13552
imp 13553 76
imp 13554 76
all 13555
imp 13556 76
imp 13539 13557
imp 13558 76
imp 13535 13559
imp 13560 76
imp 13561 2122
imp 13562 76
imp 13563 76
imp 388 13564
imp 13565 76
imp 13566 76
all 13567
imp 13568 76
imp 13569 76
all 13570
imp 13571 76
imp 2685 13572
imp 13573 2756
imp 13574 76
imp 13575 704
imp 13576 76
imp 13577 76
imp 371 13578
imp 13579 76
imp 13580 76
all 13581
imp 13582 76
imp 13583 76
all 13584
imp 13585 76
imp 2684 13586
all 13587
imp 13588 76
imp 2680 13589
imp 13590 76
imp 13591 76
imp 337 13592
imp 13593 76
imp 13594 76
all 13595
imp 13596 76
imp 13597 76
all 13598
imp 13599 76
* 397 437
s 13601
= 147 13602
imp 13603 76
all 13604
imp 13605 76
* 1 13602
+ 13607 17
= 504 13608
imp 13609 76
all 13610
imp 13611 76
imp 13612 76
imp 13606 13613
imp 13614 76
= 2026 199
imp 13616 76
all 13617
imp 13618 76
imp 13619 161
= 2805 193
imp 13621 76
all 13622
imp 13623 76
= 2810 428
imp 2062 2848
imp 13626 76
imp 13627 76
imp 13625 13628
imp 13629 76
imp 13630 76
all 13631
imp 13632 76
imp 13633 76
all 13634
imp 13635 76
imp 13636 76
all 13637
imp 13638 76
imp 13639 76
all 13640
imp 13641 76
imp 13624 13642
imp 13643 76
imp 13620 13644
imp 13645 76
imp 13646 2122
imp 13647 76
imp 13648 76
imp 13615 13649
imp 13650 76
imp 13651 76
all 13652
imp 13653 76
imp 13654 76
all 13655
imp 13656 76
imp 2784 13657
imp 13658 2884
imp 13659 76
imp 13660 2888
imp 13661 76
imp 13662 76
imp 13600 13663
imp 13664 76
imp 13665 76
all 13666
imp 13667 76
imp 13668 76
all 13669
imp 13670 76
imp 13530 13671
all 13672
all 13673
imp 2185 2513
imp 13675 76
imp 13676 76
all 13677
imp 13678 76
imp 13679 76
all 13680
imp 13681 76
imp 2439 13682
imp 13683 2525
imp 13684 76
imp 13685 704
imp 13686 76
imp 13687 76
imp 371 13688
imp 13689 76
imp 13690 76
all 13691
imp 13692 76
imp 13693 76
all 13694
imp 13695 76
imp 2654 13696
all 13697
imp 13698 76
imp 2650 13699
imp 13700 76
imp 13701 76
imp 337 13702
imp 13703 76
imp 13704 76
all 13705
imp 13706 76
imp 13707 76
all 13708
imp 13709 76
imp 2025 2744
imp 13711 76
imp 13712 76
all 13713
imp 13714 76
imp 13715 76
all 13716
imp 13717 76
imp 2685 13718
imp 13719 2756
imp 13720 76
imp 13721 704
imp 13722 76
imp 13723 76
imp 371 13724
imp 13725 76
imp 13726 76
all 13727
imp 13728 76
imp 13729 76
all 13730
imp 13731 76
imp 2684 13732
all 13733
imp 13734 76
imp 2680 13735
imp 13736 76
imp 13737 76
imp 337 13738
imp 13739 76
imp 13740 76
all 13741
imp 13742 76
imp 13743 76
all 13744
imp 13745 76
* 397 504
s 13747
= 147 13748
imp 13749 76
all 13750
imp 13751 76
* 1 13748
+ 13753 17
= 428 13754
imp 13755 76
all 13756
imp 13757 76
imp 13758 76
imp 13752 13759
imp 13760 76
imp 13761 2872
imp 13762 76
imp 13763 76
all 13764
imp 13765 76
imp 13766 76
all 13767
imp 13768 76
imp 2784 13769
imp 13770 2884
imp 13771 76
imp 13772 2888
imp 13773 76
imp 13774 76
imp 13746 13775
imp 13776 76
imp 13777 76
all 13778
imp 13779 76
imp 13780 76
all 13781
imp 13782 76
imp 13710 13783
all 13784
all 13785
all 13786
= 379 2447
imp 13788 76
all 13789
imp 13790 76
imp 13791 76
imp 2445 13792
imp 13793 76
imp 13794 2513
imp 13795 76
imp 13796 76
all 13797
imp 13798 76
imp 13799 76
all 13800
imp 13801 76
imp 2439 13802
imp 13803 2525
imp 13804 76
imp 13805 704
imp 13806 76
imp 13807 76
imp 371 13808
imp 13809 76
imp 13810 76
all 13811
imp 13812 76
imp 13813 76
all 13814
imp 13815 76
imp 2654 13816
all 13817
imp 13818 76
imp 2650 13819
imp 13820 76
imp 13821 76
imp 337 13822
imp 13823 76
imp 13824 76
all 13825
imp 13826 76
imp 13827 76
all 13828
imp 13829 76
= 399 750
imp 13831 76
all 13832
imp 13833 76
imp 13834 76
imp 748 13835
imp 13836 76
imp 13837 2744
imp 13838 76
imp 13839 76
all 13840
imp 13841 76
imp 13842 76
all 13843
imp 13844 76
imp 2685 13845
imp 13846 2756
imp 13847 76
imp 13848 704
imp 13849 76
imp 13850 76
imp 371 13851
imp 13852 76
imp 13853 76
all 13854
imp 13855 76
imp 13856 76
all 13857
imp 13858 76
imp 2684 13859
all 13860
imp 13861 76
imp 2680 13862
imp 13863 76
imp 13864 76
imp 337 13865
imp 13866 76
imp 13867 76
all 13868
imp 13869 76
imp 13870 76
all 13871
imp 13872 76
= 742 2792
imp 13874 76
all 13875
imp 13876 76
imp 13877 76
imp 2790 13878
imp 13879 76
imp 13880 2872
imp 13881 76
imp 13882 76
all 13883
imp 13884 76
imp 13885 76
all 13886
imp 13887 76
imp 2784 13888
imp 13889 2884
imp 13890 76
imp 13891 2888
imp 13892 76
imp 13893 76
imp 13873 13894
imp 13895 76
imp 13896 76
all 13897
imp 13898 76
imp 13899 76
all 13900
imp 13901 76
imp 13830 13902
all 13903
all 13904
all 13905
all 13906
spec 2905 114 4288
spec 13907 99 13908
spec 13787 17 13909
spec 13674 5 13910
spec 13502 5 13911
spec 13316 1 13912
mp 12908 13913 4288
imp 13184 76
all 13915
imp 13916 76
imp 13298 76
all 13918
imp 13919 76
spec 13918 1 4288
mp 13185 4288 4288
intro 13922
intro 13923
mp 13189 4288 13924
intro 13925
dne 13926
refl 99
law 13928
mp 13135 13927 13929
mp 13184 13921 13930
intro 13931
intro 13932
mp 2887 4288 4288
intro 13934
intro 13935
mp 13191 4288 13936
intro 13937
dne 13938
mp 2887 13933 13939
intro 13940
mp 13190 4288 4288
intro 13942
intro 13943
mp 13191 4288 13944
intro 13945
dne 13946
mp 13190 13941 13947
intro 13948
mp 13192 4288 4288
intro 13950
intro 13951
mp 13194 4288 13952
intro 13953
dne 13954
mp 13192 13949 13955
intro 13956
mp 13134 4288 4288
intro 13958
intro 13959
mp 13194 4288 13960
intro 13961
dne 13962
mp 13134 13957 13963
intro 13964
mp 13195 13965 4288
mp 13920 4288 13966
intro 13967
gen 13968
mp 13197 4288 13969
intro 13970
dne 13971
mp 13917 4288 13972
intro 13973
gen 13974
mp 13200 13914 13975
intro 13976
dne 13977
mp 13120 4288 13978
intro 13979
gen 13980
mp 12910 13037 13981
intro 13982
dne 13983
gen 13984
gen 13985
gen 13986
gen 13987
intro 13988
mp 3023 12853 13989
intro 13990
imp 13250 13386
all 13992
imp 13993 76
imp 13246 13994
imp 13995 76
imp 13996 76
imp 337 13997
imp 13998 76
imp 13999 76
all 14000
imp 14001 76
imp 14002 76
all 14003
imp 14004 76
= 114 222
= 13417 206
imp 14007 76
all 14008
imp 14009 76
imp 14010 161
= 1274 355
imp 14012 76
all 14013
imp 14014 76
= 1279 504
imp 13451 3313
imp 14017 76
imp 14018 76
imp 14016 14019
imp 14020 76
imp 14021 76
all 14022
imp 14023 76
imp 14024 76
all 14025
imp 14026 76
imp 14027 76
all 14028
imp 14029 76
imp 14030 76
all 14031
imp 14032 76
imp 14015 14033
imp 14034 76
imp 14011 14035
imp 14036 76
imp 14037 2122
imp 14038 76
imp 14039 76
imp 3300 14040
imp 14041 76
imp 14042 76
all 14043
imp 14044 76
imp 14045 76
all 14046
imp 14047 76
imp 14006 14048
imp 14006 76
imp 14050 161
imp 14051 76
imp 14049 14052
imp 14053 76
= 99 8
imp 14055 76
imp 14054 14056
imp 14057 76
imp 14058 76
imp 14005 14059
imp 14060 76
imp 14061 76
all 14062
imp 14063 76
imp 14064 76
all 14065
imp 14066 76
imp 10936 13572
imp 14068 10940
imp 14069 76
imp 14070 704
imp 14071 76
imp 14072 76
imp 371 14073
imp 14074 76
imp 14075 76
all 14076
imp 14077 76
imp 14078 76
all 14079
imp 14080 76
imp 359 14081
all 14082
imp 14083 76
imp 354 14084
imp 14085 76
imp 14086 76
imp 337 14087
imp 14088 76
imp 14089 76
all 14090
imp 14091 76
imp 14092 76
all 14093
imp 14094 76
= 222 199
= 2026 295
imp 14097 76
all 14098
imp 14099 76
imp 14100 161
= 4157 193
imp 14102 76
all 14103
imp 14104 76
= 4162 428
imp 2062 11066
imp 14107 76
imp 14108 76
imp 14106 14109
imp 14110 76
imp 14111 76
all 14112
imp 14113 76
imp 14114 76
all 14115
imp 14116 76
imp 14117 76
all 14118
imp 14119 76
imp 14120 76
all 14121
imp 14122 76
imp 14105 14123
imp 14124 76
imp 14101 14125
imp 14126 76
imp 14127 2122
imp 14128 76
imp 14129 76
imp 11062 14130
imp 14131 76
imp 14132 76
all 14133
imp 14134 76
imp 14135 76
all 14136
imp 14137 76
imp 14096 14138
imp 14096 76
imp 14140 161
imp 14141 76
imp 14139 14142
imp 14143 76
= 114 8
imp 14145 76
imp 14144 14146
imp 14147 76
imp 14148 76
imp 14095 14149
imp 14150 76
imp 14151 76
all 14152
imp 14153 76
imp 14154 76
all 14155
imp 14156 76
* 397 99
s 14158
= 147 14159
imp 14160 76
all 14161
imp 14162 76
* 1 14159
+ 14164 17
= 114 14165
imp 14166 76
all 14167
imp 14168 76
imp 14169 76
imp 14163 14170
imp 14171 76
s 397
* 14173 99
s 14174
= 687 14175
imp 14176 76
all 14177
imp 14178 76
* 1 14175
+ 14180 18
= 114 14181
imp 14182 76
all 14183
imp 14184 76
imp 14185 76
imp 14179 14186
imp 14187 76
imp 14188 76
imp 14144 14189
imp 14190 76
imp 14191 76
imp 14172 14192
imp 14193 76
imp 14194 76
all 14195
imp 14196 76
imp 14197 76
all 14198
= 339 338
imp 14200 76
all 14201
imp 14202 76
spec 2655 99 4288
spec 79 191 4288
mp 14203 14204 14205
= 7 193
imp 14207 76
all 14208
imp 14209 76
= 5084 222
imp 14211 76
all 14212
imp 14213 76
imp 14214 161
= 2032 372
imp 14216 76
all 14217
imp 14218 76
= 2037 399
imp 5129 2099
imp 14221 76
imp 14222 76
imp 14220 14223
imp 14224 76
imp 14225 76
all 14226
imp 14227 76
imp 14228 76
all 14229
imp 14230 76
imp 14231 76
all 14232
imp 14233 76
imp 14234 76
all 14235
imp 14236 76
imp 14219 14237
imp 14238 76
imp 14215 14239
imp 14240 76
imp 14241 2122
imp 14242 76
imp 14243 76
imp 2025 14244
imp 14245 76
imp 14246 76
all 14247
imp 14248 76
imp 14249 76
all 14250
imp 14251 76
imp 10744 14252
imp 14253 10748
imp 14254 76
imp 14255 704
imp 14256 76
imp 14257 76
imp 371 14258
imp 14259 76
imp 14260 76
all 14261
imp 14262 76
imp 14263 76
all 14264
imp 14265 76
imp 14210 14266
all 14267
imp 14268 76
imp 3226 14269
imp 14270 76
imp 14271 76
imp 337 14272
imp 14273 76
imp 14274 76
all 14275
imp 14276 76
imp 14277 76
all 14278
imp 14279 76
= 199 206
= 2455 355
imp 14282 76
all 14283
imp 14284 76
imp 14285 161
= 499 437
imp 14287 76
all 14288
imp 14289 76
= 505 742
imp 2489 626
imp 14292 76
imp 14293 76
imp 14291 14294
imp 14295 76
imp 14296 76
all 14297
imp 14298 76
imp 14299 76
all 14300
imp 14301 76
imp 14302 76
all 14303
imp 14304 76
imp 14305 76
all 14306
imp 14307 76
imp 14290 14308
imp 14309 76
imp 14286 14310
imp 14311 76
imp 14312 2122
imp 14313 76
imp 14314 76
imp 10872 14315
imp 14316 76
imp 14317 76
all 14318
imp 14319 76
imp 14320 76
all 14321
imp 14322 76
imp 14281 14323
imp 14281 76
imp 14325 161
imp 14326 76
imp 14324 14327
imp 14328 76
= 222 8
imp 14330 76
imp 14329 14331
imp 14332 76
imp 14333 76
imp 14280 14334
imp 14335 76
imp 14336 76
all 14337
imp 14338 76
imp 14339 76
all 14340
imp 14341 76
= 7 437
imp 14343 76
all 14344
imp 14345 76
imp 1088 9682
imp 14347 76
imp 14348 76
all 14349
imp 14350 76
imp 14351 76
all 14352
imp 14353 76
imp 10549 14354
imp 14355 10553
imp 14356 76
imp 14357 704
imp 14358 76
imp 14359 76
imp 371 14360
imp 14361 76
imp 14362 76
all 14363
imp 14364 76
imp 14365 76
all 14366
imp 14367 76
imp 14346 14368
all 14369
imp 14370 76
imp 2968 14371
imp 14372 76
imp 14373 76
imp 337 14374
imp 14375 76
imp 14376 76
all 14377
imp 14378 76
imp 14379 76
all 14380
imp 14381 76
= 206 295
= 3040 193
imp 14384 76
all 14385
imp 14386 76
imp 14387 161
= 3272 504
imp 14389 76
all 14390
imp 14391 76
= 8196 555
imp 3084 10683
imp 14394 76
imp 14395 76
imp 14393 14396
imp 14397 76
imp 14398 76
all 14399
imp 14400 76
imp 14401 76
all 14402
imp 14403 76
imp 14404 76
all 14405
imp 14406 76
imp 14407 76
all 14408
imp 14409 76
imp 14392 14410
imp 14411 76
imp 14388 14412
imp 14413 76
imp 14414 2122
imp 14415 76
imp 14416 76
imp 10679 14417
imp 14418 76
imp 14419 76
all 14420
imp 14421 76
imp 14422 76
all 14423
imp 14424 76
imp 14383 14425
imp 14383 76
imp 14427 161
imp 14428 76
imp 14426 14429
imp 14430 76
= 199 8
imp 14432 76
imp 14431 14433
imp 14434 76
imp 14435 76
imp 14382 14436
imp 14437 76
imp 14438 76
all 14439
imp 14440 76
imp 14441 76
all 14442
imp 14443 76
imp 960 14269
imp 14445 76
imp 14446 76
imp 337 14447
imp 14448 76
imp 14449 76
all 14450
imp 14451 76
imp 14452 76
all 14453
imp 14454 76
= 222 25
imp 14456 76
imp 14329 14457
imp 14458 76
imp 14459 76
imp 14455 14460
imp 14461 76
imp 14462 76
all 14463
imp 14464 76
spec 14442 5 4288
spec 14463 1 4288
= 222 330
imp 14468 76
all 14469
imp 14470 76
imp 14471 76
imp 329 14472
imp 14473 76
= 192 838
imp 14475 76
all 14476
imp 14477 76
+ 843 99
= 222 14479
imp 14480 76
all 14481
imp 14482 76
imp 14483 76
imp 14478 14484
imp 14485 76
= 295 364
imp 14487 76
all 14488
imp 14489 76
imp 14490 76
imp 363 14491
imp 14492 76
= 295 696
imp 14494 76
all 14495
imp 14496 76
imp 14497 76
imp 694 14498
imp 14499 76
imp 14500 76
imp 13375 14501
imp 14502 76
imp 14503 76
imp 14493 14504
imp 14505 76
imp 14506 76
all 14507
imp 14508 76
imp 14509 76
all 14510
imp 14511 76
imp 13250 14512
all 14513
imp 14514 76
imp 14486 14515
imp 14516 76
imp 14517 76
imp 14474 14518
imp 14519 76
imp 14520 76
all 14521
imp 14522 76
spec 14093 99 4288
* 233 99
s 14525
= 325 14526
imp 14527 76
all 14528
imp 14529 76
* 1 14526
+ 14531 0
= 114 14532
imp 14533 76
all 14534
imp 14535 76
imp 14536 76
imp 14530 14537
imp 14538 76
* 688 199
s 14540
= 687 14541
imp 14542 76
all 14543
imp 14544 76
* 1 14541
+ 14546 18
= 206 14547
imp 14548 76
all 14549
imp 14550 76
imp 14551 76
imp 14545 14552
imp 14553 76
imp 14554 76
imp 2758 14555
imp 14556 76
imp 14557 76
imp 215 14558
imp 14559 76
imp 14560 76
all 14561
imp 14562 76
imp 14563 76
all 14564
imp 14565 76
imp 2684 14566
all 14567
imp 14568 76
imp 14172 14569
imp 14570 76
imp 14571 76
imp 14539 14572
imp 14573 76
spec 14521 17 4288
mp 14539 4288 4288
mp 14172 4288 4288
= 7 821
imp 14578 76
all 14579
imp 14580 76
= 7 296
imp 14582 76
all 14583
imp 14584 76
* 688 206
s 14586
= 687 14587
imp 14588 76
all 14589
imp 14590 76
* 1 14587
+ 14592 18
= 295 14593
imp 14594 76
all 14595
imp 14596 76
imp 14597 76
imp 14591 14598
imp 14599 76
imp 14600 76
imp 13375 14601
imp 14602 76
imp 14603 76
imp 1166 14604
imp 14605 76
imp 14606 76
all 14607
imp 14608 76
imp 14609 76
all 14610
imp 14611 76
imp 14585 14612
spec 14613 1 4288
= 1274 821
imp 14615 76
all 14616
imp 14617 76
= 4157 5
imp 14619 76
all 14620
imp 14621 76
imp 14622 182
imp 587 14623
= 192 5
imp 14625 76
all 14626
imp 14627 76
imp 95 14628
imp 2413 14629
all 14630
spec 112 163 4288
spec 14631 199 14632
spec 14624 397 14633
mp 2684 14634 4288
spec 89 199 4288
mp 14618 14635 14636
mp 14581 14614 14637
intro 14638
gen 14639
mp 14568 14577 14640
intro 14641
mp 14571 14576 14642
intro 14643
mp 14574 14575 14644
intro 14645
mp 14523 14524 14646
intro 14647
mp 14095 4288 14648
mp 14144 4288 4288
= 294 14175
imp 14651 76
all 14652
imp 14653 76
+ 14180 222
= 114 14655
imp 14656 76
all 14657
imp 14658 76
imp 14659 76
imp 14654 14660
imp 14661 76
s 821
* 14663 114
s 14664
= 398 14665
imp 14666 76
all 14667
imp 14668 76
* 1 14665
+ 14670 199
= 222 14671
imp 14672 76
all 14673
imp 14674 76
imp 14675 76
imp 14669 14676
imp 14677 76
= 7 14665
imp 14679 76
all 14680
imp 14681 76
+ 14670 5
= 222 14683
imp 14684 76
all 14685
imp 14686 76
imp 14687 76
imp 14682 14688
imp 14689 76
imp 14690 12130
imp 14678 14691
* 297 222
s 14693
= 147 14694
imp 14695 76
all 14696
imp 14697 76
* 1 14694
+ 14699 17
= 199 14700
imp 14701 76
all 14702
imp 14703 76
imp 14704 76
imp 14698 14705
imp 14706 76
= 7 14694
imp 14708 76
all 14709
imp 14710 76
+ 14699 5
= 199 14712
imp 14713 76
all 14714
imp 14715 76
imp 14716 76
imp 14711 14717
imp 14718 76
imp 14719 91
imp 14707 14720
all 14721
= 7 201
imp 14723 76
all 14724
imp 14725 76
+ 207 5
= 206 14727
imp 14728 76
all 14729
imp 14730 76
imp 14731 76
imp 14726 14732
imp 14733 76
imp 14734 91
imp 215 14735
all 14736
all 14737
= 295 224
imp 14739 76
all 14740
imp 14741 76
imp 14742 76
imp 221 14743
imp 14744 76
imp 14745 91
imp 14493 14746
all 14747
all 14748
all 14749
spec 2633 99 4288
spec 14750 17 14751
spec 14738 293 14752
spec 14722 114 14753
spec 14692 8 14754
mp 14662 14755 4288
mp 14188 14756 4288
mp 14145 14650 14757
intro 14758
mp 14148 14649 14759
intro 14760
mp 14151 14467 14761
intro 14762
mp 14465 14466 14763
intro 14764
intro 14765
mp 14188 4288 4288
intro 14767
intro 14768
mp 14190 4288 14769
intro 14770
dne 14771
mp 14188 14766 14772
intro 14773
intro 14650
intro 14775
mp 14190 4288 14776
intro 14777
dne 14778
mp 14144 14774 14779
intro 14780
mp 14191 4288 4288
intro 14782
intro 14783
mp 14193 4288 14784
intro 14785
dne 14786
mp 14191 14781 14787
intro 14788
intro 14577
intro 14790
mp 14193 4288 14791
intro 14792
dne 14793
mp 14172 14789 14794
intro 14795
mp 14194 14796 4288
mp 14444 4288 14797
intro 14798
gen 14799
mp 14196 4288 14800
intro 14801
dne 14802
mp 14342 4288 14803
intro 14804
gen 14805
mp 14199 14206 14806
intro 14807
dne 14808
intro 14809
mp 2656 4288 4288
intro 14811
intro 14812
mp 2658 4288 14813
intro 14814
dne 14815
mp 2656 14810 14816
intro 14817
mp 2650 4288 4288
intro 14819
intro 14820
mp 2658 4288 14821
intro 14822
dne 14823
mp 2650 14818 14824
intro 14825
mp 2659 4288 4288
intro 14827
intro 14828
mp 2661 4288 14829
intro 14830
dne 14831
mp 2659 14826 14832
intro 14833
mp 337 4288 4288
intro 14835
intro 14836
mp 2661 4288 14837
intro 14838
dne 14839
mp 337 14834 14840
intro 14841
mp 2662 14842 4288
mp 14157 4288 14843
intro 14844
gen 14845
mp 2664 4288 14846
intro 14847
dne 14848
mp 14067 4288 14849
intro 14850
gen 14851
mp 2667 4288 14852
intro 14853
dne 14854
intro 14855
gen 14856
gen 14857
gen 14858
gen 14859
gen 14860
gen 14861
mp 2906 13991 14862
intro 14863
* 217 1
+ 14865 5
= 14866 222
imp 14867 76
all 14868
imp 14869 76
imp 14870 76
imp 221 14871
imp 14872 76
+ 14865 17
= 14874 222
imp 14875 76
all 14876
imp 14877 76
imp 14878 76
imp 363 14879
imp 14880 76
= 192 2268
imp 14882 76
all 14883
imp 14884 76
* 2268 1
+ 14886 99
= 14887 199
imp 14888 76
all 14889
imp 14890 76
imp 14891 76
imp 14885 14892
imp 14893 76
+ 14886 5
= 14895 199
imp 14896 76
all 14897
imp 14898 76
imp 14899 76
imp 2272 14900
imp 14901 76
imp 14902 980
imp 14894 14903
* 9390 1
+ 14905 17
= 14906 206
imp 14907 76
all 14908
imp 14909 76
imp 14910 76
imp 9394 14911
imp 14912 76
= 7 9390
imp 14914 76
all 14915
imp 14916 76
+ 14905 5
= 14918 206
imp 14919 76
all 14920
imp 14921 76
imp 14922 76
imp 14917 14923
imp 14924 76
imp 14925 91
imp 14913 14926
all 14927
= 2588 295
imp 14929 76
all 14930
imp 14931 76
imp 14932 76
imp 2586 14933
imp 14934 76
= 2600 295
imp 14936 76
all 14937
imp 14938 76
imp 14939 76
imp 2599 14940
imp 14941 76
imp 14942 91
imp 14935 14943
all 14944
all 14945
spec 2612 114 4288
spec 14946 255 14947
spec 14928 5 14948
spec 14904 1 14949
imp 2281 14902
* 146 199
s 14952
= 7 14953
imp 14954 76
all 14955
imp 14956 76
* 1 14953
+ 14958 5
= 206 14959
imp 14960 76
all 14961
imp 14962 76
imp 14963 76
imp 14957 14964
imp 14965 76
* 14953 1
+ 14967 5
= 14968 206
imp 14969 76
all 14970
imp 14971 76
imp 14972 76
imp 14957 14973
imp 14974 76
imp 14966 14975
all 14976
= 295 262
imp 14978 76
all 14979
imp 14980 76
imp 14981 76
imp 260 14982
imp 14983 76
= 2615 295
imp 14985 76
all 14986
imp 14987 76
imp 14988 76
imp 260 14989
imp 14990 76
imp 14984 14991
all 14992
all 14993
spec 2626 114 4288
spec 14994 99 14995
spec 14977 17 14996
spec 14951 5 14997
mp 371 14998 4288
mp 14881 14950 14999
spec 14951 1 14997
mp 231 15001 4288
mp 14873 15000 15002
intro 15003
intro 15004
gen 15005
gen 15006
gen 15007
gen 15008
gen 15009
mp 2634 14864 15010
intro 15011
mp 260 4288 4288
intro 15013
intro 15014
mp 268 4288 15015
intro 15016
dne 15017
mp 260 4288 15018
mp 266 4288 4288
intro 15020
intro 15021
mp 268 4288 15022
intro 15023
dne 15024
spec 14876 1 4288
* 217 5
+ 15027 17
= 15028 1
subst 12259 114 262 4288 12261
= 15028 42
= 14865 223
spec 59 256 4288
spec 15032 1 15033
refl 2615
law 15035
subst 15031 2614 261 15034 15036
subst 15029 262 114 15030 15037
mp 2616 15026 15038
intro 15039
mp 14878 4288 15040
intro 15041
gen 15042
mp 265 15025 15043
intro 15044
dne 15045
mp 2619 15019 15046
intro 15047
intro 15048
gen 15049
gen 15050
gen 15051
gen 15052
mp 2627 15012 15053
intro 15054
imp 2573 76
all 15056
= 99 17
+ 2424 17
= 2569 15059
+ 1 114
+ 1 99
= 15061 15062
= 114 99
imp 15063 15064
+ 1 222
= 15066 13
= 222 5
imp 15067 15068
all 15069
spec 46 99 4288
spec 15070 17 15071
spec 15065 2424 15072
* 293 17
+ 15074 114
= 15075 1
= 199 1
* 293 1
+ 15078 99
+ 15074 99
= 15079 15080
= 1 5
= 8 99
imp 15083 76
all 15084
imp 15085 76
imp 15086 980
imp 108 15087
spec 189 5 4288
spec 15088 1 15089
= 192 293
imp 15091 76
all 15092
imp 15093 76
= 339 397
imp 15095 76
all 15096
imp 15097 76
+ 1650 99
= 15099 199
+ 15078 114
= 15101 199
imp 15102 174
imp 15100 15103
imp 15098 15104
= 294 821
imp 15106 76
all 15107
imp 15108 76
+ 591 114
= 15110 206
* 397 1
+ 15112 222
= 15113 206
imp 15114 174
imp 15111 15115
imp 15109 15116
all 15117
= 398 296
imp 15119 76
all 15120
imp 15121 76
+ 837 222
= 15123 295
* 821 1
+ 15125 17
= 15126 295
imp 15127 174
imp 15124 15128
imp 15122 15129
all 15130
all 15131
= 339 887
imp 15133 76
all 15134
imp 15135 76
+ 340 99
= 15137 355
* 296 1
+ 15139 17
= 15140 355
imp 15141 174
imp 15138 15142
imp 15136 15143
all 15144
all 15145
all 15146
= 2569 193
= 2572 193
imp 15149 174
imp 15148 15150
imp 2568 15151
all 15152
all 15153
all 15154
all 15155
spec 2581 222 4288
spec 15156 114 15157
spec 15147 17 15158
spec 15132 99 15159
spec 15118 1 15160
spec 15105 5 15161
mp 15094 15162 4288
mp 2573 15163 4288
mp 2570 15164 4288
mp 95 15090 15165
= 294 397
imp 15167 76
all 15168
imp 15169 76
= 15075 199
= 15079 199
imp 15172 15086
imp 15171 15173
imp 15170 15174
= 398 821
imp 15176 76
all 15177
imp 15178 76
+ 591 222
= 15180 206
+ 15112 114
= 15182 206
imp 15183 174
imp 15181 15184
imp 15179 15185
all 15186
= 903 296
imp 15188 76
all 15189
imp 15190 76
+ 837 199
= 15192 295
imp 15193 15128
imp 15191 15194
all 15195
all 15196
spec 15147 99 15158
spec 15197 17 15198
spec 15187 5 15199
spec 15175 1 15200
mp 2568 15201 4288
mp 2570 15202 4288
mp 2573 15203 4288
mp 174 15166 15204
refl 5
law 15206
subst 3152 5 1 15205 15207
refl 1
law 15209
subst 15082 1 5 15208 15210
refl 15059
law 15212
subst 15081 5 1 15211 15213
= 1 15099
refl 2572
law 15216
subst 15215 2572 222 4288 15217
subst 15077 2572 15059 15214 15218
subst 15076 222 15059 15219 4288
mp 15060 15073 15220
mp 15058 4288 15221
intro 15222
gen 15223
mp 15057 4288 15224
intro 15225
dne 15226
mp 37 4288 15227
intro 15228
gen 15229
mp 2591 4288 15230
intro 15231
dne 15232
intro 15233
mp 2604 4288 4288
intro 15235
intro 15236
mp 2606 4288 15237
intro 15238
dne 15239
mp 2604 15234 15240
intro 15241
mp 2599 4288 4288
intro 15243
intro 15244
mp 2606 4288 15245
intro 15246
dne 15247
mp 2599 15242 15248
intro 15249
mp 2607 15250 4288
intro 15251
mp 2592 4288 4288
intro 15253
intro 15254
mp 2594 4288 15255
intro 15256
dne 15257
mp 2592 15252 15258
intro 15259
mp 2586 4288 4288
intro 15261
intro 15262
mp 2594 4288 15263
intro 15264
dne 15265
mp 2586 15260 15266
intro 15267
mp 2595 15268 4288
intro 15269
intro 15270
gen 15271
gen 15272
gen 15273
gen 15274
mp 2613 15055 15275
intro 15276
s 15075
+ 15278 1
= 15279 15075
imp 15280 76
all 15281
imp 15282 76
spec 159 2569 4288
+ 15099 1
= 15285 15075
imp 15286 76
all 15287
imp 15288 76
= 15279 15099
imp 15290 76
all 15291
imp 15292 76
+ 14158 222
s 15294
+ 15295 1
* 397 17
+ 15297 114
= 15296 15298
imp 15299 76
all 15300
imp 15301 76
+ 15298 1
= 15303 5
imp 15304 76
all 15305
imp 15306 76
= 15296 5
imp 15308 76
all 15309
imp 15310 76
imp 15307 15311
imp 15302 15312
* 821 114
+ 15314 199
s 15315
+ 15316 1
= 15317 17
imp 15318 76
all 15319
imp 15320 76
= 15317 5
imp 15322 76
all 15323
imp 15324 76
imp 95 15325
imp 15321 15326
all 15327
s 2569
spec 112 15329 4288
spec 15328 2572 15330
spec 15313 2569 15331
+ 15074 293
+ 15333 1
= 15334 15099
imp 15335 76
all 15336
imp 15337 76
= 15279 15333
imp 15339 76
all 15340
imp 15341 76
+ 14158 397
= 15296 15343
imp 15344 76
all 15345
imp 15346 76
+ 15343 1
= 15348 5
imp 15349 76
all 15350
imp 15351 76
imp 15352 15311
imp 15347 15353
+ 2424 338
spec 15328 15355 15330
spec 15354 2572 15356
+ 15074 338
+ 15358 1
= 15359 15333
imp 15360 76
all 15361
imp 15362 76
= 15279 15358
imp 15364 76
all 15365
imp 15366 76
+ 14158 293
= 15296 15368
imp 15369 76
all 15370
imp 15371 76
+ 15368 1
= 15373 5
imp 15374 76
all 15375
imp 15376 76
imp 15377 15311
imp 15372 15378
+ 2424 191
spec 15328 15380 15330
spec 15379 15355 15381
= 15329 15380
= 15278 1
imp 15384 15311
spec 97 15329 4288
spec 15385 15380 15386
= 1 15358
addS 2424 99
law 15389
refl 15380
law 15391
subst 15388 15380 15329 15390 15392
mp 15383 15387 15393
mp 15367 15382 15394
+ 15074 1
= 15396 15074
imp 15397 76
all 15398
imp 15399 76
+ 14158 1
= 15401 14158
imp 15402 76
all 15403
imp 15404 76
= 294 5
imp 15406 76
all 15407
imp 15408 76
+ 14158 5
= 15373 15410
imp 15411 76
all 15412
imp 15413 76
imp 15409 15414
imp 15405 15415
+ 15314 1
= 15417 15314
imp 15418 76
all 15419
imp 15420 76
+ 15314 17
+ 15422 1
+ 15314 5
= 15423 15424
imp 15425 76
all 15426
imp 15427 76
imp 95 15428
imp 15421 15429
all 15430
* 296 222
+ 15432 1
= 15433 99
imp 15434 76
all 15435
imp 15436 76
+ 15432 17
+ 15438 1
= 15439 122
imp 15440 76
all 15441
imp 15442 76
imp 95 15443
imp 15437 15444
all 15445
all 15446
spec 131 2424 4288
spec 15447 2424 15448
spec 15431 191 15449
spec 15416 338 15450
spec 79 2424 4288
mp 15400 15451 15452
mp 2568 15453 4288
mp 15363 15395 15454
mp 15342 15357 15455
+ 1650 1
= 15457 15099
imp 15458 76
all 15459
imp 15460 76
= 15334 1650
imp 15462 76
all 15463
imp 15464 76
= 15348 15297
imp 15466 76
all 15467
imp 15468 76
+ 15297 1
= 15470 5
imp 15471 76
all 15472
imp 15473 76
imp 15474 15352
imp 15469 15475
+ 15314 821
+ 15477 1
= 15478 17
imp 15479 76
all 15480
imp 15481 76
= 15478 5
imp 15483 76
all 15484
imp 15485 76
imp 95 15486
imp 15482 15487
all 15488
spec 112 15355 4288
spec 15489 2571 15490
spec 15476 2572 15491
* 293 146
+ 15493 1
= 15494 1650
imp 15495 76
all 15496
imp 15497 76
= 15334 15493
imp 15499 76
all 15500
imp 15501 76
* 397 191
= 15348 15503
imp 15504 76
all 15505
imp 15506 76
+ 15503 1
= 15508 5
imp 15509 76
all 15510
imp 15511 76
imp 15512 15352
imp 15507 15513
* 338 6
spec 15489 15515 15490
spec 15514 2571 15516
= 15355 15515
= 15333 1
imp 15519 15352
spec 97 15355 4288
spec 15520 15515 15521
= 1 15493
mulS 338 5
law 15524
refl 15515
law 15526
subst 15523 15515 15355 15525 15527
mp 15518 15522 15528
mp 15502 15517 15529
= 294 293
imp 15531 76
all 15532
imp 15533 76
= 398 397
imp 15535 76
all 15536
imp 15537 76
= 15508 591
imp 15539 76
all 15540
imp 15541 76
imp 14628 15542
imp 15538 15543
= 903 821
imp 15545 76
all 15546
imp 15547 76
+ 1651 1
= 15549 837
imp 15550 76
all 15551
imp 15552 76
imp 95 15553
imp 15548 15554
all 15555
= 886 99
imp 15557 76
all 15558
imp 15559 76
* 296 17
+ 15561 1
= 15562 135
imp 15563 76
all 15564
imp 15565 76
imp 95 15566
imp 15560 15567
all 15568
all 15569
spec 144 338 4288
spec 15570 338 15571
spec 15556 6 15572
spec 15544 1 15573
spec 79 338 4288
mp 15534 15574 15575
mp 182 15576 4288
mp 15498 15530 15577
mp 15465 15492 15578
= 2572 2572
spec 15459 17 4288
mp 15580 15581 15217
intro 15582
mp 15461 15579 15583
mp 15338 15456 15584
mp 15293 15332 15585
= 2572 2569
= 15099 1
imp 15588 15307
spec 97 2572 4288
spec 15589 2569 15590
= 1 15075
refl 2569
law 15593
subst 15592 2569 222 4288 15594
subst 15588 222 2569 15595 4288
mp 15587 15591 15596
mp 15289 15586 15597
mp 15283 15284 15598
intro 15599
imp 174 76
spec 2563 1 4288
spec 2562 5 15602
mp 15601 15603 4288
mp 182 15600 15604
intro 15605
dne 15606
intro 15607
intro 15608
intro 15609
gen 15610
gen 15611
gen 15612
gen 15613
gen 15614
gen 15615
mp 2582 15277 15616
intro 15617
imp 15082 76
spec 185 1 4288
spec 184 5 15620
imp 108 76
imp 15622 15086
spec 176 5 4288
spec 15623 1 15624
mp 170 15625 4288
mp 174 15621 15626
imp 980 108
spec 97 5 4288
spec 15628 1 15629
subst 15082 1 5 4288 15210
mp 91 15630 15631
mp 95 4288 15632
intro 15633
mp 15619 15627 15634
intro 15635
gen 15636
gen 15637
mp 2564 15618 15638
intro 15639
mp 2561 15640 12849
intro 15641
+ 1 6
= 15643 5
imp 174 15644
= 6 6
imp 182 15646
imp 15647 76
imp 15645 15648
imp 15649 76
spec 2419 6 4288
mp 174 4288 4288
intro 15652
dne 15653
intro 15654
mp 15645 4288 15655
refl 6
law 15657
intro 15658
mp 15647 15656 15659
intro 15660
mp 15650 15651 15661
intro 15662
mp 2421 4288 15663
intro 15664
imp 1151 2405
= 339 99
imp 15667 76
all 15668
imp 15669 76
= 1 191
imp 15670 15671
imp 15672 76
imp 15666 15673
imp 15674 76
imp 15675 76
all 15676
imp 15677 76
spec 15676 1 4288
mp 2409 4288 12849
= 192 99
imp 15681 76
all 15682
imp 15683 76
spec 159 17 4288
= 339 5
imp 15686 76
all 15687
imp 15688 76
imp 108 15689
imp 15670 15690
= 294 17
imp 15692 76
all 15693
imp 15694 76
imp 95 15409
imp 15695 15696
all 15697
spec 112 146 4288
spec 15698 5 15699
spec 15691 17 15700
mp 2413 15701 4288
mp 2408 15702 4288
mp 15684 15685 15703
intro 15704
dne 15705
intro 15706
mp 2415 15680 15707
intro 15708
mp 2418 15679 15709
intro 15710
mp 15678 4288 15711
intro 15712
gen 15713
mp 173 4288 15714
intro 15715
dne 15716
mp 2421 4288 15717
intro 15718
mp 15601 15665 15719
intro 15720
dne 15721
gen 15722
gen 15723
mp 2423 15642 15724
intro 15725
mp 2404 15726 12849
intro 15727
mp 1704 15728 12849
intro 15729
= 147 17
imp 15731 76
all 15732
imp 15733 76
spec 159 5 4288
imp 95 15689
imp 3151 15736
all 15737
spec 112 6 4288
spec 15738 1 15739
spec 14630 5 15740
imp 981 14628
imp 108 15742
spec 185 5 4288
spec 15743 1 15744
mp 95 15745 4288
mp 178 15746 4288
mp 182 15741 15747
mp 174 15748 4288
mp 15734 15735 15749
intro 15750
dne 15751
intro 15752
intro 15753
gen 15754
gen 15755
mp 190 15730 15756
intro 15757
spec 168 1 4288
mp 162 15759 4288
spec 15668 1 4288
+ 338 5
= 15762 1
= 1 120
refl 122
law 15765
subst 15764 122 17 4288 15766
refl 17
law 15768
subst 11168 17 122 15767 15769
= 15762 115
subst 3152 5 163 4288 15207
+ 233 15062
+ 99 163
+ 114 6
= 1 15775
= 15775 1
+ 99 325
+ 233 5
+ 114 15779
= 15780 1
+ 233 100
+ 233 791
= 15783 325
= 115 15061
spec 15 99 4288
spec 15785 1 15786
refl 15782
law 15788
subst 15784 100 15062 15787 15789
+ 114 325
+ 233 115
= 15791 15792
+ 222 8
+ 5 2032
= 15794 15795
all 15796
spec 34 99 4288
spec 15797 233 15798
spec 15793 1 15799
subst 15781 15782 15773 15790 15800
= 15775 115
= 6 1
+ 1 233
spec 15 1 4288
spec 14 233 15805
+ 5 233
= 1 15807
= 15807 1
+ 1 0
s 15810
+ 5 0
s 15812
= 15813 163
add0 1
law 15815
refl 15811
law 15817
subst 15814 15810 1 15816 15818
addS 1 0
law 15820
subst 15809 15811 163 15819 15821
refl 15804
law 15823
subst 15808 15804 163 15822 15824
subst 15803 15804 325 15806 15825
refl 15774
law 15827
subst 15802 163 325 15826 15828
subst 15777 15778 15773 15801 15829
subst 15776 15774 15773 15830 15828
+ 233 99
+ 15832 1
+ 233 114
+ 15834 5
= 15835 1
+ 15834 1
= 15837 15792
+ 15779 1
+ 233 8
= 15839 15840
all 15841
spec 23 233 4288
spec 15842 99 15843
spec 15838 1 15844
subst 15836 15782 15773 15790 15845
= 15762 13
= 338 1
+ 99 233
spec 15785 233 15786
+ 114 233
= 1 15851
= 15851 1
+ 99 0
s 15854
+ 114 0
s 15856
= 15857 163
add0 99
law 15859
refl 15855
law 15861
subst 15858 15854 99 15860 15862
addS 99 0
law 15864
subst 15853 15855 191 15863 15865
refl 15849
law 15867
subst 15852 15849 191 15866 15868
subst 15848 15849 15832 15850 15869
refl 192
law 15871
subst 15847 191 15832 15870 15872
subst 15763 15833 15773 15846 15873
subst 15763 15773 15774 15831 15874
subst 15771 163 5 15772 15875
subst 15763 122 17 15770 15876
mp 2410 15761 15877
intro 15878
mp 15670 4288 15879
intro 15880
gen 15881
mp 166 15760 15882
intro 15883
dne 15884
mp 2413 4288 15885
intro 15886
= 99 100
subst 15082 1 0 4288 15210
= 1 15854
+ 17 0
add0 17
law 15892
refl 15891
law 15894
subst 15890 15891 17 15893 15895
subst 15888 0 1 15889 15896
subst 11735 25 5 4288 15897
mp 37 4288 15898
intro 15899
dne 15900
mp 2413 4288 15901
intro 15902
mp 162 15887 15903
intro 15904
dne 15905
mp 2413 4288 15906
intro 15907
gen 15908
mp 94 4288 15909
intro 15910
dne 15911
intro 15912
intro 15913
gen 15914
gen 15915
mp 186 15758 15916
intro 15917
imp 182 76
= 8 146
imp 15920 76
all 15921
imp 15922 76
imp 15919 15923
all 15924
imp 176 15925
all 15926
imp 84 76
= 8 0
imp 15929 76
all 15930
imp 15931 76
imp 15928 15932
all 15933
ind 176
spec 84 1 4288
mp 84 4288 15936
intro 15937
dne 15938
intro 15939
gen 15940
mp 15934 15935 15941
= 25 191
imp 15943 76
all 15944
imp 15945 76
= 8 338
imp 15947 76
all 15948
imp 15949 76
spec 153 1 4288
spec 152 17 15951
= 115 5
imp 15953 76
all 15954
imp 15955 76
imp 15956 76
= 8 114
imp 15958 76
all 15959
imp 15960 76
imp 15957 15961
spec 15962 1 4288
= 339 6
imp 15964 76
all 15965
imp 15966 76
imp 15956 15967
spec 153 17 4288
spec 15968 1 15969
mp 108 15970 4288
subst 15689 163 5 15772 15971
mp 2413 4288 15972
intro 15973
mp 15622 15963 15974
mp 15086 15952 15975
subst 15950 163 5 15772 15976
mp 15946 4288 15977
intro 15978
gen 15979
mp 166 15760 15980
intro 15981
dne 15982
mp 15923 4288 15983
intro 15984
= 8 191
imp 15986 76
all 15987
imp 15988 76
spec 84 6 4288
subst 15989 0 1 15889 15990
mp 15923 4288 15991
intro 15992
mp 162 15985 15993
intro 15994
dne 15995
intro 15996
gen 15997
intro 15998
gen 15999
mp 15927 15942 16000
mp 177 15918 16001
intro 16002
= 163 0
imp 16004 76
= 6 163
imp 16006 76
all 16007
imp 16008 76
imp 16005 16009
imp 168 16010
all 16011
= 0 0
imp 16013 76
= 0 163
imp 16015 76
all 16016
imp 16017 76
imp 16014 16018
ind 168
refl 0
law 16021
mp 16013 4288 16022
intro 16023
dne 16024
intro 16025
mp 16019 16020 16026
= 163 163
spec 16007 1 4288
refl 163
law 16030
mp 16028 16029 16031
intro 16032
intro 16033
intro 16034
gen 16035
mp 16012 16027 16036
mp 169 16003 16037
intro 16038
nz 1
law 16040
+ 5 163
= 16042 15812
= 15643 15810
= 6 0
imp 16044 16045
+ 1 146
= 16047 13
= 146 5
imp 16048 16049
all 16050
spec 46 163 4288
spec 16051 0 16052
spec 16046 5 16053
+ 17 6
= 16055 1
+ 146 5
= 16057 1
= 1 15891
add0 5
law 16060
refl 15812
law 16062
subst 16059 15812 5 16061 16063
subst 16058 5 15812 16064 4288
+ 233 13
= 1 16057
+ 233 17
+ 16068 5
= 16069 1
+ 233 18
= 16071 325
= 25 42
spec 15 5 4288
spec 16073 1 16074
refl 15840
law 16076
subst 16072 8 13 16075 16077
+ 16068 1
+ 233 25
= 16079 16080
spec 15842 5 15843
spec 16081 1 16082
subst 16070 15840 16066 16078 16083
= 16057 13
= 146 1
spec 16073 233 16074
+ 17 233
= 1 16088
= 16088 1
s 15891
= 16091 163
refl 15813
law 16093
subst 16092 15812 5 16061 16094
addS 5 0
law 16096
subst 16090 15813 6 16095 16097
refl 15807
law 16099
subst 16089 15807 6 16098 16100
subst 16086 15807 15779 16087 16101
refl 7
law 16103
subst 16085 6 15779 16102 16104
subst 16058 15839 16066 16084 16105
subst 16067 7 16066 16106 16104
+ 5 325
+ 17 15779
= 16109 1
+ 17 325
= 16111 16080
+ 99 8
+ 5 100
= 16113 16114
all 16115
spec 34 5 4288
spec 16116 233 16117
spec 16112 1 16118
subst 16110 15840 16066 16078 16119
= 16055 25
refl 16042
law 16122
subst 16121 163 325 15826 16123
subst 16056 16108 16066 16120 16124
subst 16056 16066 7 16107 16125
subst 16056 7 15812 16065 16126
mp 16043 16054 16127
mp 16004 16041 16128
mp 76 4288 16129
intro 16130
gen 16131
mp 157 4288 16132
intro 16133
dne 16134
intro 16135
gen 16136
mp 160 16039 16137
intro 16138
= 192 146
imp 16140 76
all 16141
imp 16142 76
spec 16141 1 4288
+ 191 5
= 16145 163
= 1 122
refl 25
law 16148
subst 16147 25 5 4288 16149
subst 3152 5 25 16150 15207
= 16145 1
+ 233 42
s 25
s 122
= 1 16155
= 16155 1
+ 42 233
+ 5 99
+ 16159 233
= 16160 1
+ 1 16068
= 16108 15840
spec 34 1 4288
spec 33 233 16164
spec 16163 17 16165
+ 1 16088
+ 5 15849
= 16168 8
= 100 15062
spec 15 17 4288
spec 16170 233 16171
refl 16167
law 16173
subst 16169 16088 16068 16172 16174
+ 16159 1
= 16176 16114
spec 23 1 4288
spec 22 17 16178
spec 16177 233 16179
subst 16161 16167 16162 16175 16180
subst 16161 16162 16153 16166 16181
s 42
= 1 16160
+ 42 0
s 16185
+ 16159 0
s 16187
= 16188 163
add0 42
law 16190
refl 16186
law 16192
subst 16189 16185 42 16191 16193
addS 42 0
law 16195
subst 16161 16186 16183 16194 16196
refl 16158
law 16198
subst 16184 16158 16183 16197 16199
= 16155 163
spec 16170 1 16171
refl 16154
law 16203
subst 16201 25 42 16202 16204
subst 16157 16183 16158 16200 16205
subst 16157 16158 16153 16182 16206
subst 16156 16154 16153 16207 16204
+ 15832 5
= 16209 1
+ 233 122
= 16211 325
refl 16080
law 16213
subst 16212 25 42 16202 16214
= 15833 15782
spec 15842 17 15843
spec 16216 1 16217
subst 16210 16080 16153 16215 16218
= 16145 13
= 191 1
= 1 15849
= 15849 1
= 15855 163
refl 16091
law 16225
subst 16224 15891 17 15893 16226
addS 17 0
law 16228
subst 16223 16091 146 16227 16229
refl 16088
law 16231
subst 16222 16088 146 16230 16232
subst 16221 16088 16068 16172 16233
refl 147
law 16235
subst 16220 146 16068 16234 16236
subst 16152 16079 16153 16219 16237
subst 16152 16153 16154 16208 16238
subst 16146 25 5 16151 16239
mp 148 16144 16240
intro 16241
mp 16143 4288 16242
intro 16243
gen 16244
mp 94 4288 16245
intro 16246
dne 16247
intro 16248
gen 16249
gen 16250
mp 154 16139 16251
intro 16252
* 222 99
+ 16254 1
= 16255 133
imp 16256 76
all 16257
imp 16258 76
* 199 114
+ 16260 1
= 16261 16254
imp 16262 76
all 16263
imp 16264 76
* 5 99
* 114 1
+ 16266 16267
+ 16254 16268
= 16269 133
spec 16263 16268 4288
* 17 114
+ 16272 57
+ 16260 16273
= 16274 1647
+ 222 5
+ 199 17
= 1 16277
refl 16276
law 16279
subst 16278 16276 114 4288 16280
subst 12259 114 16276 16281 12261
* 16277 5
+ 16272 16283
+ 16260 16284
* 16277 1
= 16285 16286
= 1 791
refl 100
law 16289
subst 16288 100 17 4288 16290
subst 11168 17 100 16291 15769
= 16285 1
* 1 222
* 99 222
+ 16266 16295
+ 16294 16296
+ 57 16297
* 16276 100
* 16277 791
= 1 16300
= 16300 1
+ 5 222
* 16303 15062
+ 17 199
+ 5 114
* 16305 16306
= 16307 1
+ 57 16266
+ 16294 16295
+ 16309 16310
* 5 17
+ 16312 16272
* 5 199
* 114 199
+ 16314 16315
+ 16313 16316
= 16317 1
+ 16266 16310
+ 57 16319
+ 16272 16316
+ 16312 16321
+ 16312 1
= 16322 16323
+ 16314 1
+ 16272 16325
+ 16272 1
+ 16314 16327
= 16326 16328
+ 16295 8
+ 16295 1
+ 5 16331
= 16330 16332
all 16333
spec 34 16266 4288
spec 16334 16294 16335
spec 16329 16295 16336
refl 16320
law 16338
subst 16324 16319 16297 16337 16339
+ 16313 1
+ 16312 16327
= 16341 16342
* 17 99
+ 16344 5
+ 16345 1
+ 16344 8
= 16346 16347
all 16348
spec 23 57 4288
spec 16349 16266 16350
spec 16343 16310 16351
subst 16318 16320 16298 16340 16352
* 5 15062
* 222 15062
+ 16354 16355
* 17 16306
* 199 16306
+ 16357 16358
= 16359 1
+ 16309 16355
+ 16313 16358
= 16362 16341
= 16358 1
* 222 1
+ 16365 16254
* 199 5
+ 16367 16260
= 16368 1
+ 16294 16254
+ 16314 16260
= 16371 16325
* 199 1
* 1 199
= 16373 16374
spec 59 222 4288
spec 16375 99 16376
refl 16370
law 16378
subst 16372 16254 16295 16377 16379
+ 1 16260
= 16368 16381
spec 16375 1 16376
refl 16366
law 16384
subst 16382 16365 16294 16383 16385
subst 16369 16370 16310 16380 16386
* 199 8
+ 16367 16373
= 16388 16389
* 206 8
* 206 5
* 206 1
+ 16392 16393
= 16391 16394
all 16395
spec 67 222 4288
spec 16396 1 16397
spec 16390 99 16398
subst 16364 16366 16310 16387 16399
refl 16361
law 16401
subst 16363 16355 16310 16400 16402
+ 1 16358
= 16359 16404
= 16357 1
+ 52 16266
+ 62 16272
+ 1 16272
= 16408 16409
* 1 17
= 63 16411
spec 59 5 4288
spec 16412 1 16413
refl 16407
law 16415
subst 16410 52 57 16414 16416
* 99 8
* 99 1
+ 135 16419
= 16418 16420
all 16421
spec 67 5 4288
spec 16422 1 16423
spec 65 99 16424
subst 16406 16407 16309 16417 16425
refl 16356
law 16427
subst 16405 16354 16309 16426 16428
subst 16360 16361 16311 16403 16429
* 16305 1
+ 63 16373
= 16431 16432
* 122 1
+ 16419 52
= 16434 16435
all 16436
spec 73 5 4288
spec 16437 222 16438
spec 16433 15062 16439
subst 16308 16356 16311 16430 16440
subst 16308 16311 16298 16353 16441
* 16303 100
* 16305 791
= 16444 16431
refl 16443
law 16446
subst 16445 100 15062 15787 16447
* 1 791
= 16300 16449
+ 1 199
= 2805 16451
spec 15 222 4288
spec 16452 5 16453
refl 16299
law 16455
subst 16450 16276 16303 16454 16456
subst 16302 16443 16304 16448 16457
subst 16302 16304 16298 16442 16458
subst 16301 16299 16298 16459 16456
+ 16294 16266
+ 57 16461
+ 16295 16462
+ 16314 16272
+ 16312 16464
+ 16315 16465
= 16466 1
+ 16295 16461
+ 57 16468
+ 16315 16464
+ 16312 16470
= 16471 16323
= 16470 1
+ 16295 16266
+ 16294 16474
+ 16315 16272
+ 16314 16476
= 16477 16325
+ 16315 1
+ 1 16315
= 16479 16480
spec 15 16295 4288
spec 16481 16266 16482
refl 16475
law 16484
subst 16478 16474 16296 16483 16485
+ 16315 16325
+ 16314 16479
= 16487 16488
* 222 206
+ 16490 8
+ 16490 1
+ 5 16492
= 16491 16493
all 16494
spec 34 16295 4288
spec 16495 16294 16496
spec 16489 16266 16497
subst 16473 16475 16297 16486 16498
refl 16469
law 16500
subst 16472 16468 16297 16499 16501
+ 16315 16323
+ 16312 16479
= 16503 16504
spec 16495 57 16496
spec 16505 16461 16506
subst 16467 16469 16298 16502 16507
* 16276 1
+ 16266 16509
+ 16295 16510
+ 16315 16284
= 16512 16479
= 16284 1
+ 57 16294
+ 16266 16515
+ 16312 16314
+ 16272 16517
= 16518 1
+ 16266 16294
+ 57 16520
+ 16272 16314
+ 16312 16522
= 16523 16323
= 16327 16409
spec 15 16266 4288
spec 16525 16294 16526
refl 16521
law 16528
subst 16524 16520 16461 16527 16529
+ 16272 16323
= 16531 16342
spec 16334 57 16335
spec 16532 16294 16533
subst 16519 16521 16462 16530 16534
= 16284 16327
= 16283 1
* 16303 1
* 16305 5
= 16539 1
+ 52 16365
+ 62 16367
= 16542 1
+ 57 16365
+ 16312 16367
= 16545 16323
refl 16544
law 16547
subst 16546 16365 16294 16383 16548
+ 1 16367
= 16542 16550
refl 16541
law 16552
subst 16551 52 57 16414 16553
subst 16543 16544 16515 16549 16554
spec 16433 1 16439
subst 16540 16541 16515 16555 16556
= 16283 57
refl 16509
law 16559
subst 16558 16276 16303 16454 16560
subst 16537 16538 16515 16557 16561
refl 16510
law 16563
subst 16536 16509 16515 16562 16564
subst 16514 16516 16462 16535 16565
refl 16511
law 16567
subst 16513 16510 16462 16566 16568
+ 1 16284
= 16285 16570
+ 16254 16510
refl 16572
law 16573
subst 16571 16254 16295 16377 16574
subst 16293 16511 16463 16569 16575
subst 16293 16463 16298 16508 16576
subst 16293 16298 16299 16460 16577
subst 16287 100 17 16292 16578
subst 16275 16276 114 16282 16579
mp 16270 16271 16580
intro 16581
mp 16265 4288 16582
intro 16583
gen 16584
mp 103 4288 16585
intro 16586
dne 16587
mp 16259 4288 16588
intro 16589
gen 16590
mp 118 4288 16591
intro 16592
dne 16593
intro 16594
intro 16595
gen 16596
gen 16597
gen 16598
gen 16599
mp 145 16253 16600
intro 16601
+ 222 99
+ 16603 1
= 16604 120
imp 16605 76
all 16606
imp 16607 76
+ 7988 1
= 16609 16603
imp 16610 76
all 16611
imp 16612 76
+ 16603 8
= 16614 120
spec 16611 8 4288
+ 7988 18
= 16617 15062
+ 16277 1
= 16617 16619
= 16617 1
+ 99 222
+ 5 16622
+ 1 16623
+ 16276 100
+ 16277 791
= 1 16626
= 16626 1
+ 16303 15062
+ 16305 16306
= 16630 1
+ 1 16622
+ 5 16632
spec 16116 1 16117
spec 32 16622 16634
+ 222 15062
+ 5 16636
+ 199 16306
+ 17 16638
= 16639 25
= 16638 1
+ 1 16603
+ 5 7988
= 16643 8
spec 16452 99 16453
refl 16642
law 16646
subst 16644 16603 16622 16645 16647
+ 199 8
+ 5 2805
= 16649 16650
+ 206 8
+ 5 1274
= 16652 16653
all 16654
spec 34 222 4288
spec 16655 1 16656
spec 16651 99 16657
subst 16641 16642 16632 16648 16658
refl 16637
law 16660
subst 16640 16636 16632 16659 16661
+ 16305 1
+ 17 2805
= 16663 16664
+ 122 1
= 16666 16113
all 16667
spec 23 5 4288
spec 16668 222 16669
spec 16665 15062 16670
subst 16631 16637 16633 16662 16671
subst 16631 16633 16624 16635 16672
+ 16303 100
+ 16305 791
= 16675 16663
refl 16674
law 16677
subst 16676 100 15062 15787 16678
+ 1 791
= 16626 16680
refl 16625
law 16682
subst 16681 16276 16303 16454 16683
subst 16628 16674 16629 16679 16684
subst 16628 16629 16624 16673 16685
subst 16627 16625 16624 16686 16683
+ 16622 13
+ 114 199
+ 5 17
+ 16689 16690
= 16691 1
+ 1 16303
+ 99 16693
+ 5 16305
+ 114 16695
= 16696 1
+ 99 16303
+ 1 16698
+ 114 16305
+ 5 16700
= 16701 8
+ 114 25
+ 17 115
= 16703 16704
spec 15797 5 15798
spec 16705 222 16706
refl 16699
law 16708
subst 16702 16698 16623 16707 16709
+ 114 8
+ 5 115
= 16711 16712
spec 15797 1 15798
spec 16713 16303 16714
subst 16697 16699 16624 16710 16715
+ 222 13
+ 99 16717
+ 199 16690
+ 114 16719
= 16720 115
= 16719 1
+ 1 16276
+ 5 16277
= 16724 8
refl 16723
law 16726
subst 16725 16276 16303 16454 16727
spec 16651 5 16657
subst 16722 16723 16693 16728 16729
refl 16718
law 16731
subst 16721 16717 16693 16730 16732
+ 16689 1
+ 114 2805
= 16734 16735
+ 16276 1
= 16737 15794
all 16738
spec 23 99 4288
spec 16739 222 16740
spec 16736 13 16741
subst 16692 16718 16694 16733 16742
subst 16692 16694 16624 16716 16743
+ 16622 8
+ 16689 18
= 16746 16734
refl 16745
law 16748
subst 16747 8 13 16075 16749
+ 1 18
= 16617 16751
refl 16614
law 16753
subst 16752 16603 16622 16645 16754
subst 16621 16745 16688 16750 16755
subst 16621 16688 16624 16744 16756
subst 16621 16624 16625 16687 16757
subst 16620 100 17 16292 16758
subst 16618 16276 114 16282 16759
mp 16615 16616 16760
intro 16761
mp 16613 4288 16762
intro 16763
gen 16764
mp 103 4288 16765
intro 16766
dne 16767
mp 16608 4288 16768
intro 16769
gen 16770
mp 118 4288 16771
intro 16772
dne 16773
intro 16774
intro 16775
gen 16776
gen 16777
gen 16778
gen 16779
mp 132 16602 16780
intro 16781
= 115 17
imp 16783 76
all 16784
imp 16785 76
= 2032 99
imp 16787 76
all 16788
imp 16789 76
= 16711 17
spec 16788 8 4288
+ 222 18
= 16793 1
= 16793 13
+ 222 17
= 1 16796
refl 791
law 16798
subst 16797 791 99 4288 16799
subst 10997 99 791 16800 13929
+ 1 16306
+ 791 1
+ 16796 5
= 1 16804
= 16804 1
+ 16306 1
+ 17 222
+ 16808 5
= 16809 1
+ 5 15061
spec 32 114 16634
+ 17 16276
= 16813 25
= 2032 15066
spec 15 114 4288
spec 16815 1 16816
refl 16712
law 16818
subst 16814 115 15061 16817 16819
+ 16808 1
+ 17 2032
= 16821 16822
spec 16668 114 16669
spec 16823 1 16824
subst 16810 16712 16811 16820 16825
subst 16810 16811 16802 16812 16826
= 16804 13
spec 16815 5 16816
refl 16803
law 16830
subst 16828 791 16306 16829 16831
subst 16806 16807 16802 16827 16832
subst 16805 16803 16802 16833 16831
+ 114 13
+ 222 16690
= 16836 1
+ 5 16796
= 16838 8
refl 16680
law 16840
subst 16839 791 16306 16829 16841
all 16651
spec 34 114 4288
spec 16843 1 16844
spec 15796 5 16845
subst 16837 16680 16802 16842 16846
= 16793 2032
refl 16711
law 16849
subst 16848 8 13 16075 16850
subst 16794 16835 16802 16847 16851
subst 16794 16802 16803 16834 16852
subst 16795 791 99 16801 16853
subst 16794 100 17 16292 16854
mp 16791 16792 16855
intro 16856
mp 16790 4288 16857
intro 16858
gen 16859
mp 103 4288 16860
intro 16861
dne 16862
mp 16786 4288 16863
intro 16864
gen 16865
mp 103 4288 16866
intro 16867
dne 16868
intro 16869
intro 16870
gen 16871
gen 16872
gen 16873
mp 113 16782 16874
intro 16875
= 15812 1
spec 93 0 4288
= 15891 1
subst 16879 5 1 4288 16061
mp 16877 16878 16880
intro 16881
intro 16882
gen 16883
gen 16884
mp 98 16876 16885
intro 16886
= 15804 163
spec 87 233 4288
= 1 6
subst 16890 163 325 15826 16031
subst 15809 325 163 16891 15806
mp 16888 16889 16892
intro 16893
gen 16894
mp 90 16887 16895
intro 16896
spec 82 1 4288
spec 3 1 4288
mp 3 16898 16899
intro 16900
gen 16901
mp 85 16897 16902
intro 16903
= 15810 1
spec 77 0 4288
mp 16905 16906 15816
intro 16907
gen 16908
mp 80 16904 16909
intro 16910
+ 99 17
* 16912 5
= 16913 1
* 1 18
* 5 16912
= 16916 1
+ 16411 57
+ 16266 16312
= 16919 1
+ 63 57
+ 135 16312
+ 135 1
= 16922 16923
spec 59 1 4288
spec 58 5 16925
refl 16921
law 16927
subst 16924 57 52 16926 16928
+ 1 16312
= 16919 16930
spec 58 17 16925
refl 16918
law 16933
subst 16931 16411 63 16932 16934
subst 16920 16921 70 16929 16935
* 5 100
+ 16266 52
= 16937 16938
spec 67 1 4288
spec 66 17 16940
spec 16939 5 16941
subst 16917 16918 70 16936 16942
* 16912 1
* 1 16912
= 16944 16945
spec 59 18 4288
spec 16946 1 16947
subst 16914 16915 70 16943 16948
gen 16949
gen 16950
gen 16951
mp 74 16911 16952
intro 16953
* 17 16042
* 17 163
+ 62 16956
= 16955 16957
imp 65 16958
all 16959
* 5 15810
* 5 0
+ 52 16962
= 16961 16963
ind 65
* 17 15812
= 16966 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 16970 16971
* 17 0
= 1 16973
mul0 5
law 16975
refl 16962
law 16977
subst 16974 16962 0 16976 16978
refl 16969
law 16980
subst 16972 0 16962 16979 16981
= 1 16970
add0 52
law 16984
subst 16983 16969 52 16985 16981
subst 16968 16969 16963 16982 16986
= 16966 63
refl 16961
law 16989
subst 16988 15810 1 15816 16990
subst 16967 52 16963 16987 16991
mp 16964 16965 16992
* 99 16055
= 16994 1
* 17 9
* 99 686
= 16997 1
+ 61 17
* 99 18
+ 17000 99
= 17001 1
+ 64 17
+ 478 135
+ 17004 99
= 17005 1
+ 63 17
+ 62 17007
+ 135 99
+ 478 17009
= 17010 479
* 99 6
= 1 17012
mulS 17 1
law 17014
refl 16956
law 17016
subst 17013 16956 17007 17015 17017
refl 17008
law 17019
subst 17011 17007 16956 17018 17020
+ 17004 1
+ 478 16923
= 17022 17023
+ 1772 5
+ 17025 1
+ 1772 8
= 17026 17027
all 17028
spec 23 62 4288
spec 17029 63 17030
spec 17024 17 17031
subst 17006 17008 16957 17021 17032
= 17001 15062
refl 16999
law 17035
subst 17034 61 64 4288 17036
subst 17002 17003 16957 17033 17037
mulS 17 8
law 17039
subst 16998 16999 16957 17038 17040
= 16994 16419
addS 5 1
law 17043
refl 16955
law 17045
subst 17042 16042 9 17044 17046
subst 16995 16996 16957 17041 17047
intro 17048
gen 17049
mp 16960 16993 17050
gen 17051
gen 17052
mp 68 16954 17053
intro 17054
* 5 163
* 163 5
= 17056 17057
imp 58 17058
all 17059
* 1 0
= 17061 48
ind 58
= 16962 1
* 0 5
= 1 17065
spec 49 1 4288
refl 48
law 17068
subst 17066 48 0 17067 17069
mul0 1
law 17071
subst 17064 0 48 17070 17072
mp 17062 17063 17073
* 17 6
= 17075 1
+ 52 5
+ 62 17
= 17078 1
+ 57 5
* 6 17
= 1 17081
spec 55 1 4288
spec 54 5 17083
refl 17057
law 17085
subst 17082 17057 17080 17084 17086
= 17078 42
refl 17077
law 17089
subst 17088 52 57 4288 17090
subst 17079 17080 17057 17087 17091
mulS 5 1
law 17093
subst 17076 17077 17057 17092 17094
intro 17095
gen 17096
mp 17060 17074 17097
gen 17098
mp 60 17055 17099
intro 17100
* 6 163
+ 17056 163
= 17102 17103
imp 54 17104
all 17105
* 163 0
+ 17061 0
= 17107 17108
ind 54
* 6 0
= 17111 1
= 0 1
+ 16962 0
= 1 17114
add0 17061
law 17116
refl 17108
law 17118
subst 17115 17108 17061 17117 17119
= 1 16962
refl 17061
law 17122
subst 17121 17061 0 17072 17123
subst 17113 17061 17108 17120 17124
mul0 163
law 17126
subst 17112 0 17108 17125 17127
mp 17109 17110 17128
* 146 6
= 17130 1
+ 51 6
+ 270 146
= 17133 1
+ 53 6
+ 62 5
+ 17136 146
= 17137 1
+ 53 5
s 17139
+ 17136 17
s 17141
= 17142 1
+ 17077 1
s 17144
+ 17078 5
s 17146
= 17147 1
+ 17077 163
+ 17078 6
= 17150 15643
= 1 17075
refl 17056
law 17153
subst 17152 17056 17077 17094 17154
refl 17149
law 17156
subst 17151 17077 17056 17155 17157
= 1 17150
addS 17077 1
law 17160
subst 17159 17149 17145 17161 17157
subst 17148 17149 17103 17158 17162
= 17142 163
+ 17136 1
+ 16971 5
= 17165 17166
+ 478 5
+ 17168 1
+ 479 5
= 17169 17170
all 17171
spec 29 52 4288
spec 17172 1 17173
spec 17167 5 17174
refl 17140
law 17176
subst 17164 17139 17144 17175 17177
subst 17143 17145 17103 17163 17178
addS 53 5
law 17180
subst 17138 17140 17103 17179 17181
= 17133 16047
refl 17132
law 17184
subst 17183 51 53 4288 17185
subst 17134 17135 17103 17182 17186
mulS 6 1
law 17188
subst 17131 17132 17103 17187 17189
intro 17190
gen 17191
mp 17106 17129 17192
gen 17193
mp 56 17101 17194
intro 17195
* 0 163
= 17197 0
imp 49 17198
all 17199
* 0 0
= 17201 0
ind 49
mul0 0
law 17204
mp 17202 17203 17205
* 0 6
= 17207 1
+ 48 0
+ 17065 0
= 17210 1
add0 48
law 17212
subst 17211 48 0 4288 17213
mulS 0 1
law 17215
subst 17208 17209 0 17214 17216
intro 17217
gen 17218
mp 17200 17206 17219
mp 50 17196 17220
intro 17221
= 100 25
imp 17223 15058
= 115 8
= 114 5
imp 17225 17226
all 17227
spec 40 17 4288
spec 17228 5 17229
spec 17224 1 17230
= 122 1
= 16159 1
spec 14 5 15805
subst 17233 13 8 17234 4288
subst 17232 42 8 17235 16202
mp 36 17231 17236
intro 17237
gen 17238
gen 17239
gen 17240
mp 47 17222 17241
intro 17242
+ 17 163
= 17244 16042
imp 17245 37
imp 38 17246
all 17247
= 15812 15810
imp 17249 91
ind 38
subst 16879 15810 1 15816 4288
subst 980 15812 1 17252 16064
intro 17253
mp 17250 17251 17254
= 16154 9
inj 25 8
law 17257
+ 99 6
= 17259 1
subst 17260 16042 9 17044 4288
= 1 17259
addS 17 1
law 17263
refl 17244
law 17265
subst 17262 17244 16154 17264 17266
subst 16157 17244 9 17261 17267
mp 17256 17258 17268
mp 36 4288 17269
intro 17270
intro 17271
gen 17272
mp 17248 17255 17273
gen 17274
gen 17275
mp 41 17243 17276
intro 17277
+ 99 18
= 17279 1
+ 16912 5
= 17281 1
+ 16690 1
+ 17 99
+ 17284 1
+ 17 100
= 17285 17286
spec 16668 17 16669
spec 17287 1 17288
= 17281 13
spec 16170 5 16171
refl 19
law 17292
subst 17290 18 16690 17291 17293
subst 17282 17283 31 17289 17294
= 1 17281
+ 16912 1
= 17297 792
= 16803 16711
all 17299
spec 23 17 4288
spec 17300 5 17301
spec 17298 1 17302
subst 17296 19 20 17303 17293
subst 17280 19 31 17295 17304
gen 17305
gen 17306
gen 17307
mp 35 17278 17308
intro 17309
+ 17 13
+ 122 17
= 1 17312
spec 17300 1 17301
spec 16667 5 17314
refl 26
law 17316
subst 17313 26 17311 17315 17317
= 17279 100
refl 20
law 17320
subst 17319 8 13 16075 17321
subst 17280 17311 26 17318 17322
subst 17282 20 26 17323 17303
gen 17324
gen 17325
gen 17326
mp 30 17310 17327
intro 17328
+ 18 163
+ 17 16042
= 17330 17331
imp 21 17332
all 17333
+ 8 0
+ 5 15810
= 17335 17336
ind 21
+ 18 0
= 17339 1
= 18 25
= 1 15812
refl 15810
law 17343
subst 17342 15810 1 15816 17344
refl 8
law 17346
subst 17341 1 15810 17345 17347
add0 8
law 17349
subst 17340 8 17336 17348 17350
mp 17337 17338 17351
+ 16912 6
= 17353 1
s 19
s 17281
= 17356 1
s 20
s 17279
= 17359 1
+ 17 9
+ 99 686
= 17362 100
= 1 16055
subst 17364 16042 9 17044 16123
refl 17361
law 17366
subst 17363 9 16042 17365 17367
= 1 17362
addS 17 8
law 17370
subst 17369 17361 17358 17371 17367
subst 17360 17361 17331 17368 17372
= 17356 163
refl 17355
law 17375
subst 17374 19 20 4288 17376
subst 17357 17358 17331 17373 17377
addS 18 1
law 17379
subst 17354 17355 17331 17378 17380
intro 17381
gen 17382
mp 17334 17352 17383
gen 17384
gen 17385
mp 24 17329 17386
intro 17387
+ 163 5
= 16042 17389
imp 14 17390
all 17391
= 15810 2
ind 14
+ 0 5
= 1 17395
refl 2
law 17397
subst 17396 2 1 16899 17398
subst 16877 1 2 17399 15816
mp 17393 17394 17400
= 686 1
s 13
+ 6 17
= 1 17404
spec 11 1 4288
spec 10 5 17406
refl 17389
law 17408
subst 17405 17389 17403 17407 17409
= 686 163
refl 9
law 17412
subst 17411 8 13 4288 17413
subst 17402 17403 17389 17410 17414
subst 16056 9 17389 17415 17044
intro 17416
gen 17417
mp 17392 17401 17418
gen 17419
mp 16 17388 17420
intro 17421
+ 6 163
s 16042
= 17423 17424
imp 10 17425
all 17426
+ 163 0
= 17428 15811
ind 10
+ 6 0
= 17431 1
subst 16006 1 15810 17345 16031
add0 163
law 17434
subst 17432 163 15811 17433 17435
mp 17429 17430 17436
+ 146 6
= 17438 1
s 7
s 16057
= 17441 1
s 9
s 686
= 17444 163
refl 17443
law 17446
subst 17445 9 16042 17365 17447
= 17441 163
refl 17440
law 17450
subst 17449 7 9 4288 17451
subst 17442 17443 17424 17448 17452
addS 6 1
law 17454
subst 17439 17440 17424 17453 17455
intro 17456
gen 17457
mp 17427 17437 17458
gen 17459
mp 12 17422 17460
intro 17461
+ 0 163
= 17463 163
imp 3 17464
all 17465
+ 0 0
= 17467 0
ind 3
add0 0
law 17470
mp 17468 17469 17471
+ 0 6
= 17473 1
s 2
s 17395
= 17476 163
refl 17475
law 17478
subst 17477 2 1 4288 17479
addS 0 1
law 17481
subst 17474 17475 163 17480 17482
intro 17483
gen 17484
mp 17466 17472 17485
mp 4 17462 17486"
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
