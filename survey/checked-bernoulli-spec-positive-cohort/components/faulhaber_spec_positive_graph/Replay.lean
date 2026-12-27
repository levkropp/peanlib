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
v n13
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
v n17
* 2 196
+ 202 10
= 201 203
imp 204 6
all 205
imp 206 6
imp 207 6
imp 200 208
imp 209 6
v n21
= 12 211
imp 212 6
all 213
imp 214 6
imp 215 111
all 216
all 217
s 13
+ 219 2
v n19
s 221
* 222 30
s 223
= 220 224
imp 225 6
all 226
imp 227 6
* 2 224
+ 229 13
= 10 230
imp 231 6
all 232
imp 233 6
imp 234 6
imp 228 235
imp 236 6
imp 237 6
imp 218 238
imp 239 6
imp 240 6
imp 70 241
imp 242 6
imp 243 6
all 244
imp 245 6
imp 246 6
all 247
imp 248 6
s 4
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
s 201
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
= 12 201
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
* 219 30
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
imp 249 480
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
imp 210 500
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
= 12 326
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
s 20
+ 665 2
= 666 224
imp 667 6
all 668
imp 669 6
+ 229 20
= 10 671
imp 672 6
all 673
imp 674 6
imp 675 6
imp 670 676
imp 677 6
imp 678 6
imp 218 679
imp 680 6
imp 681 6
imp 70 682
imp 683 6
imp 684 6
all 685
imp 686 6
imp 687 6
all 688
imp 689 6
= 12 259
imp 691 6
all 692
imp 693 6
imp 694 111
all 695
all 696
s 177
s 698
* 699 30
s 700
= 220 701
imp 702 6
all 703
imp 704 6
* 2 701
+ 706 13
= 10 707
imp 708 6
all 709
imp 710 6
imp 711 6
imp 705 712
imp 713 6
imp 714 6
imp 697 715
imp 716 6
imp 717 6
imp 70 718
imp 719 6
imp 720 6
all 721
imp 722 6
imp 723 6
all 724
imp 725 6
= 0 51
imp 727 288
= 147 33
imp 729 6
all 730
imp 731 6
= 32 40
imp 733 6
all 734
imp 735 6
* 33 0
+ 737 2
= 738 40
imp 739 6
imp 736 740
imp 741 6
imp 742 6
all 743
imp 744 6
imp 732 745
imp 746 6
imp 728 747
imp 748 6
= 666 20
imp 750 6
all 751
imp 752 6
imp 753 289
+ 20 2
= 755 20
imp 756 6
all 757
imp 758 6
+ 71 0
= 760 71
= 12 377
imp 762 6
all 763
imp 764 6
imp 765 111
all 766
all 767
* 250 30
s 769
= 116 770
imp 771 6
all 772
imp 773 6
* 2 770
+ 775 40
= 10 776
imp 777 6
all 778
imp 779 6
imp 780 6
imp 774 781
imp 782 6
imp 783 6
imp 768 784
imp 785 6
imp 786 6
imp 70 787
imp 788 6
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
= 161 770
imp 796 6
all 797
imp 798 6
+ 775 33
= 10 800
imp 801 6
all 802
imp 803 6
imp 804 6
imp 799 805
imp 806 6
imp 807 6
imp 768 808
imp 809 6
imp 810 6
imp 70 811
imp 812 6
imp 813 6
all 814
imp 815 6
imp 816 6
all 817
imp 818 6
* 50 40
= 820 10
imp 821 6
imp 439 822
imp 823 6
imp 824 6
imp 819 825
imp 826 6
imp 827 6
imp 795 828
imp 829 6
imp 830 6
imp 761 831
imp 832 6
imp 833 6
all 834
imp 835 6
imp 836 6
all 837
imp 838 6
imp 839 6
all 840
imp 841 6
imp 842 6
all 843
imp 844 6
imp 759 845
imp 846 6
imp 754 847
imp 848 6
* 665 71
s 850
= 32 851
imp 852 6
all 853
imp 854 6
* 2 851
+ 856 30
= 258 857
imp 858 6
all 859
imp 860 6
imp 861 6
imp 855 862
imp 863 6
* 10 30
* 865 2
= 40 866
imp 867 6
imp 864 868
imp 869 6
imp 870 6
imp 849 871
imp 872 6
imp 873 6
imp 749 874
imp 875 6
imp 876 6
imp 726 877
imp 878 6
imp 879 6
imp 690 880
imp 881 6
imp 882 6
all 883
imp 884 6
imp 885 6
all 886
imp 887 6
imp 888 6
all 889
imp 890 6
imp 891 6
all 892
imp 893 6
imp 894 6
all 895
imp 896 6
imp 664 897
imp 649 898
all 899
all 900
* 11 20
s 902
= 32 903
imp 904 6
all 905
imp 906 6
* 2 903
+ 908 30
= 117 909
imp 910 6
all 911
imp 912 6
imp 913 6
imp 907 914
imp 915 6
* 665 117
s 917
= 32 918
imp 919 6
all 920
imp 921 6
* 2 918
+ 923 30
= 177 924
imp 925 6
all 926
imp 927 6
imp 928 6
imp 922 929
imp 930 6
imp 931 868
imp 932 6
imp 933 6
imp 849 934
imp 935 6
imp 936 6
imp 749 937
imp 938 6
imp 939 6
imp 726 940
imp 941 6
imp 942 6
imp 690 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 951 6
all 952
imp 953 6
imp 954 6
all 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 916 960
imp 649 961
all 962
all 963
= 12 566
imp 965 6
all 966
imp 967 6
imp 968 111
all 969
all 970
+ 259 2
s 326
* 973 30
s 974
= 972 975
imp 976 6
all 977
imp 978 6
* 2 975
+ 980 258
= 10 981
imp 982 6
all 983
imp 984 6
imp 985 6
imp 979 986
imp 987 6
imp 988 6
imp 971 989
imp 990 6
imp 991 6
imp 70 992
imp 993 6
imp 994 6
all 995
imp 996 6
imp 997 6
all 998
imp 999 6
+ 0 2
= 1001 4
imp 1002 6
all 1003
imp 1004 6
* 115 30
s 1006
= 161 1007
imp 1008 6
all 1009
imp 1010 6
* 2 1007
+ 1012 33
= 10 1013
imp 1014 6
all 1015
imp 1016 6
imp 1017 6
imp 1011 1018
imp 1019 6
= 32 13
imp 1021 6
all 1022
imp 1023 6
* 115 201
s 1025
= 12 1026
imp 1027 6
all 1028
imp 1029 6
v n18
* 2 1026
+ 1032 10
= 1031 1033
imp 1034 6
all 1035
imp 1036 6
imp 1037 6
imp 1030 1038
imp 1039 6
+ 72 2
= 1041 40
imp 1042 6
all 1043
imp 1044 6
imp 1045 319
+ 40 2
= 1047 71
imp 1048 6
all 1049
imp 1050 6
+ 117 0
= 1052 4
= 12 1031
imp 1054 6
all 1055
imp 1056 6
imp 1057 111
all 1058
all 1059
s 194
* 1061 30
s 1062
= 116 1063
imp 1064 6
all 1065
imp 1066 6
* 2 1063
+ 1068 40
= 10 1069
imp 1070 6
all 1071
imp 1072 6
imp 1073 6
imp 1067 1074
imp 1075 6
imp 1076 6
imp 1060 1077
imp 1078 6
imp 1079 6
imp 70 1080
imp 1081 6
imp 1082 6
all 1083
imp 1084 6
imp 1085 6
all 1086
imp 1087 6
= 12 4
imp 1089 6
all 1090
imp 1091 6
imp 1092 111
all 1093
all 1094
* 259 30
s 1096
= 161 1097
imp 1098 6
all 1099
imp 1100 6
* 2 1097
+ 1102 33
= 10 1103
imp 1104 6
all 1105
imp 1106 6
imp 1107 6
imp 1101 1108
imp 1109 6
imp 1110 6
imp 1095 1111
imp 1112 6
imp 1113 6
imp 70 1114
imp 1115 6
imp 1116 6
all 1117
imp 1118 6
imp 1119 6
all 1120
imp 1121 6
imp 1122 445
imp 1123 6
imp 1124 6
imp 1088 1125
imp 1126 6
imp 1127 6
imp 1053 1128
imp 1129 6
imp 1130 6
all 1131
imp 1132 6
imp 1133 6
all 1134
imp 1135 6
imp 1136 6
all 1137
imp 1138 6
imp 1139 6
all 1140
imp 1141 6
imp 1051 1142
imp 1143 6
imp 1046 1144
imp 1145 6
= 10 50
imp 1147 6
imp 1146 1148
imp 1149 6
imp 1150 6
imp 1040 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
imp 1156 6
all 1157
imp 1158 6
imp 1159 528
imp 1160 6
imp 1161 6
imp 193 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 1024 1170
all 1171
imp 1172 6
imp 1020 1173
imp 1174 6
imp 1175 6
imp 159 1176
imp 1177 6
imp 1178 6
all 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
= 3 1007
imp 1185 6
all 1186
imp 1187 6
+ 1012 0
= 10 1189
imp 1190 6
all 1191
imp 1192 6
imp 1193 6
imp 1188 1194
imp 1195 6
* 115 377
s 1197
= 12 1198
imp 1199 6
all 1200
imp 1201 6
* 2 1198
+ 1203 10
= 194 1204
imp 1205 6
all 1206
imp 1207 6
imp 1208 6
imp 1202 1209
imp 1210 6
imp 1211 1151
imp 1212 6
imp 1213 6
all 1214
imp 1215 6
imp 1216 6
all 1217
imp 1218 6
imp 1219 528
imp 1220 6
imp 1221 6
imp 193 1222
imp 1223 6
imp 1224 6
all 1225
imp 1226 6
imp 1227 6
all 1228
imp 1229 6
imp 1024 1230
all 1231
imp 1232 6
imp 1196 1233
imp 1234 6
imp 1235 6
imp 159 1236
imp 1237 6
imp 1238 6
all 1239
imp 1240 6
imp 1241 6
all 1242
imp 1243 6
* 10 258
+ 2 1245
= 30 1246
imp 1244 1247
imp 1184 1248
imp 1005 1249
all 1250
all 1251
all 1252
imp 1253 6
imp 1000 1254
imp 1255 6
imp 1256 6
imp 964 1257
imp 1258 6
imp 1259 6
imp 901 1260
imp 1261 6
imp 1262 6
imp 645 1263
imp 1264 6
imp 1265 6
all 1266
imp 1267 6
imp 1268 6
all 1269
imp 1270 6
imp 1271 6
all 1272
imp 1273 6
imp 1274 6
all 1275
imp 1276 6
imp 1277 6
all 1278
imp 1279 6
imp 1280 6
all 1281
imp 1282 6
imp 1283 6
all 1284
imp 1285 6
imp 1286 6
all 1287
imp 1288 6
imp 1289 6
all 1290
imp 1291 6
all 1292
* 160 30
s 1294
= 3 1295
imp 1296 6
all 1297
imp 1298 6
* 2 1295
+ 1300 0
= 10 1301
imp 1302 6
all 1303
imp 1304 6
imp 1305 6
imp 1299 1306
imp 1307 6
* 115 258
s 1309
= 12 1310
imp 1311 6
all 1312
imp 1313 6
* 2 1310
+ 1315 10
= 326 1316
imp 1317 6
all 1318
imp 1319 6
imp 1320 6
imp 1314 1321
imp 1322 6
imp 1323 1151
imp 1324 6
imp 1325 6
all 1326
imp 1327 6
imp 1328 6
all 1329
imp 1330 6
imp 1331 528
imp 1332 6
imp 1333 6
imp 193 1334
imp 1335 6
imp 1336 6
all 1337
imp 1338 6
imp 1339 6
all 1340
imp 1341 6
imp 736 1342
all 1343
imp 1344 6
imp 1308 1345
imp 1346 6
imp 1347 6
imp 159 1348
imp 1349 6
imp 1350 6
all 1351
imp 1352 6
imp 1353 6
all 1354
imp 1355 6
imp 1356 6
all 1357
imp 1358 6
all 1359
all 1360
all 1361
all 1362
= 1001 177
imp 1364 6
all 1365
imp 1366 6
* 115 4
s 1368
= 12 1369
imp 1370 6
all 1371
imp 1372 6
* 2 1369
+ 1374 10
= 566 1375
imp 1376 6
all 1377
imp 1378 6
imp 1379 6
imp 1373 1380
imp 1381 6
imp 1382 1151
imp 1383 6
imp 1384 6
all 1385
imp 1386 6
imp 1387 6
all 1388
imp 1389 6
imp 1390 528
imp 1391 6
imp 1392 6
imp 193 1393
imp 1394 6
imp 1395 6
all 1396
imp 1397 6
imp 1398 6
all 1399
imp 1400 6
imp 1024 1401
all 1402
imp 1403 6
imp 1020 1404
imp 1405 6
imp 1406 6
imp 159 1407
imp 1408 6
imp 1409 6
all 1410
imp 1411 6
imp 1412 6
all 1413
imp 1414 6
imp 1024 1342
all 1416
imp 1417 6
imp 1196 1418
imp 1419 6
imp 1420 6
imp 159 1421
imp 1422 6
imp 1423 6
all 1424
imp 1425 6
imp 1426 6
all 1427
imp 1428 6
* 10 20
+ 2 1430
= 30 1431
imp 1429 1432
imp 1415 1433
imp 1367 1434
all 1435
all 1436
all 1437
imp 1277 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
+ 30 2
= 1446 10
imp 1447 6
all 1448
imp 1449 6
= 1047 13
imp 1451 6
all 1452
imp 1453 6
+ 33 0
= 1455 40
imp 1454 1456
+ 13 2
= 1458 40
imp 1459 6
all 1460
imp 1461 6
imp 1462 727
imp 1463 6
imp 1457 1464
imp 1465 6
= 220 40
imp 1467 6
all 1468
imp 1469 6
imp 1470 288
= 1052 177
= 116 975
imp 1473 6
all 1474
imp 1475 6
+ 980 40
= 10 1477
imp 1478 6
all 1479
imp 1480 6
imp 1481 6
imp 1476 1482
imp 1483 6
imp 1484 6
imp 971 1485
imp 1486 6
imp 1487 6
imp 70 1488
imp 1489 6
imp 1490 6
all 1491
imp 1492 6
imp 1493 6
all 1494
imp 1495 6
* 50 13
= 1497 10
imp 1498 6
imp 439 1499
imp 1500 6
imp 1501 6
imp 1122 1502
imp 1503 6
imp 1504 6
imp 1496 1505
imp 1506 6
imp 1507 6
imp 1472 1508
imp 1509 6
imp 1510 6
all 1511
imp 1512 6
imp 1513 6
all 1514
imp 1515 6
imp 1516 6
all 1517
imp 1518 6
imp 1519 6
all 1520
imp 1521 6
imp 1454 1522
imp 1523 6
imp 1471 1524
imp 1525 6
= 220 33
imp 1527 6
all 1528
imp 1529 6
imp 1530 289
+ 33 2
= 1532 13
imp 1533 6
all 1534
imp 1535 6
+ 20 0
= 1537 177
imp 649 111
all 1539
all 1540
* 72 30
s 1542
= 161 1543
imp 1544 6
all 1545
imp 1546 6
* 2 1543
+ 1548 33
= 10 1549
imp 1550 6
all 1551
imp 1552 6
imp 1553 6
imp 1547 1554
imp 1555 6
imp 1556 6
imp 1541 1557
imp 1558 6
imp 1559 6
imp 70 1560
imp 1561 6
imp 1562 6
all 1563
imp 1564 6
imp 1565 6
all 1566
imp 1567 6
imp 1568 825
imp 1569 6
imp 1570 6
imp 1496 1571
imp 1572 6
imp 1573 6
imp 1538 1574
imp 1575 6
imp 1576 6
all 1577
imp 1578 6
imp 1579 6
all 1580
imp 1581 6
imp 1582 6
all 1583
imp 1584 6
imp 1585 6
all 1586
imp 1587 6
imp 1536 1588
imp 1589 6
imp 1531 1590
imp 1591 6
s 219
+ 1593 2
= 1594 40
imp 1595 6
all 1596
imp 1597 6
imp 1598 319
= 1047 219
imp 1600 6
all 1601
imp 1602 6
= 1052 698
s 566
= 12 1605
imp 1606 6
all 1607
imp 1608 6
imp 1609 111
all 1610
all 1611
s 973
* 1613 30
s 1614
= 116 1615
imp 1616 6
all 1617
imp 1618 6
* 2 1615
+ 1620 40
= 10 1621
imp 1622 6
all 1623
imp 1624 6
imp 1625 6
imp 1619 1626
imp 1627 6
imp 1628 6
imp 1612 1629
imp 1630 6
imp 1631 6
imp 70 1632
imp 1633 6
imp 1634 6
all 1635
imp 1636 6
imp 1637 6
all 1638
imp 1639 6
imp 1640 1125
imp 1641 6
imp 1642 6
imp 1604 1643
imp 1644 6
imp 1645 6
all 1646
imp 1647 6
imp 1648 6
all 1649
imp 1650 6
imp 1651 6
all 1652
imp 1653 6
imp 1654 6
all 1655
imp 1656 6
imp 1603 1657
imp 1658 6
imp 1599 1659
imp 1660 6
* 1 2
= 1662 1006
imp 1663 6
imp 1661 1664
imp 1665 6
imp 1666 6
imp 1592 1667
imp 1668 6
imp 1669 6
imp 1526 1670
imp 1671 6
imp 1672 6
imp 1466 1673
imp 1674 6
imp 1675 6
all 1676
imp 1677 6
imp 1678 6
all 1679
imp 1680 6
imp 1681 6
all 1682
imp 1683 6
imp 1684 6
all 1685
imp 1686 6
imp 1450 1687
all 1688
all 1689
= 3 378
imp 1691 6
all 1692
imp 1693 6
imp 1694 641
all 1695
all 1696
all 1697
* 11 258
s 1699
= 32 1700
imp 1701 6
all 1702
imp 1703 6
* 2 1700
+ 1705 30
= 326 1706
imp 1707 6
all 1708
imp 1709 6
imp 1710 6
imp 1704 1711
imp 1712 6
= 12 341
imp 1714 6
all 1715
imp 1716 6
imp 1717 111
all 1718
all 1719
s 211
s 1721
* 1722 30
s 1723
= 666 1724
imp 1725 6
all 1726
imp 1727 6
* 2 1724
+ 1729 20
= 10 1730
imp 1731 6
all 1732
imp 1733 6
imp 1734 6
imp 1728 1735
imp 1736 6
imp 1737 6
imp 1720 1738
imp 1739 6
imp 1740 6
imp 70 1741
imp 1742 6
imp 1743 6
all 1744
imp 1745 6
imp 1746 6
all 1747
imp 1748 6
imp 1749 880
imp 1750 6
imp 1751 6
all 1752
imp 1753 6
imp 1754 6
all 1755
imp 1756 6
imp 1757 6
all 1758
imp 1759 6
imp 1760 6
all 1761
imp 1762 6
imp 1763 6
all 1764
imp 1765 6
imp 1713 1766
imp 1609 1767
all 1768
all 1769
imp 1749 943
imp 1771 6
imp 1772 6
all 1773
imp 1774 6
imp 1775 6
all 1776
imp 1777 6
imp 1778 6
all 1779
imp 1780 6
imp 1781 6
all 1782
imp 1783 6
imp 1784 6
all 1785
imp 1786 6
imp 664 1787
imp 1609 1788
all 1789
all 1790
= 12 1061
imp 1792 6
all 1793
imp 1794 6
imp 1795 111
all 1796
all 1797
+ 250 2
s 1605
* 1800 30
s 1801
= 1799 1802
imp 1803 6
all 1804
imp 1805 6
* 2 1802
+ 1807 4
= 10 1808
imp 1809 6
all 1810
imp 1811 6
imp 1812 6
imp 1806 1813
imp 1814 6
imp 1815 6
imp 1798 1816
imp 1817 6
imp 1818 6
imp 70 1819
imp 1820 6
imp 1821 6
all 1822
imp 1823 6
imp 1824 6
all 1825
imp 1826 6
= 1001 378
imp 1828 6
all 1829
imp 1830 6
* 115 221
s 1832
= 12 1833
imp 1834 6
all 1835
imp 1836 6
* 2 1833
+ 1838 10
= 328 1839
imp 1840 6
all 1841
imp 1842 6
imp 1843 6
imp 1837 1844
imp 1845 6
imp 1846 1151
imp 1847 6
imp 1848 6
all 1849
imp 1850 6
imp 1851 6
all 1852
imp 1853 6
imp 1854 528
imp 1855 6
imp 1856 6
imp 193 1857
imp 1858 6
imp 1859 6
all 1860
imp 1861 6
imp 1862 6
all 1863
imp 1864 6
imp 1024 1865
all 1866
imp 1867 6
imp 1020 1868
imp 1869 6
imp 1870 6
imp 159 1871
imp 1872 6
imp 1873 6
all 1874
imp 1875 6
imp 1876 6
all 1877
imp 1878 6
imp 1196 1173
imp 1880 6
imp 1881 6
imp 159 1882
imp 1883 6
imp 1884 6
all 1885
imp 1886 6
imp 1887 6
all 1888
imp 1889 6
* 10 4
+ 2 1891
= 30 1892
imp 1890 1893
imp 1879 1894
imp 1831 1895
all 1896
all 1897
all 1898
imp 1899 6
imp 1827 1900
imp 1901 6
imp 1902 6
imp 1791 1903
imp 1904 6
imp 1905 6
imp 1770 1906
imp 1907 6
imp 1908 6
imp 1698 1909
imp 1910 6
imp 1911 6
all 1912
imp 1913 6
imp 1914 6
all 1915
imp 1916 6
imp 1917 6
all 1918
imp 1919 6
imp 1920 6
all 1921
imp 1922 6
s 72
* 1924 30
s 1925
= 161 1926
imp 1927 6
all 1928
imp 1929 6
* 2 1926
+ 1931 33
= 10 1932
imp 1933 6
all 1934
imp 1935 6
imp 1936 6
imp 1930 1937
imp 1938 6
= 32 259
imp 1940 6
all 1941
imp 1942 6
* 115 326
s 1944
= 12 1945
imp 1946 6
all 1947
imp 1948 6
* 2 1945
+ 1950 10
= 4 1951
imp 1952 6
all 1953
imp 1954 6
imp 1955 6
imp 1949 1956
imp 1957 6
s 378
+ 1959 2
= 1960 40
imp 1961 6
all 1962
imp 1963 6
imp 1964 319
= 1047 378
imp 1966 6
all 1967
imp 1968 6
s 1031
= 1052 1970
= 116 1724
imp 1972 6
all 1973
imp 1974 6
+ 1729 40
= 10 1976
imp 1977 6
all 1978
imp 1979 6
imp 1980 6
imp 1975 1981
imp 1982 6
imp 1983 6
imp 1720 1984
imp 1985 6
imp 1986 6
imp 70 1987
imp 1988 6
imp 1989 6
all 1990
imp 1991 6
imp 1992 6
all 1993
imp 1994 6
imp 1995 1125
imp 1996 6
imp 1997 6
imp 1971 1998
imp 1999 6
imp 2000 6
all 2001
imp 2002 6
imp 2003 6
all 2004
imp 2005 6
imp 2006 6
all 2007
imp 2008 6
imp 2009 6
all 2010
imp 2011 6
imp 1969 2012
imp 2013 6
imp 1965 2014
imp 2015 6
imp 2016 1148
imp 2017 6
imp 2018 6
imp 1958 2019
imp 2020 6
imp 2021 6
all 2022
imp 2023 6
imp 2024 6
all 2025
imp 2026 6
imp 2027 528
imp 2028 6
imp 2029 6
imp 193 2030
imp 2031 6
imp 2032 6
all 2033
imp 2034 6
imp 2035 6
all 2036
imp 2037 6
imp 1943 2038
all 2039
imp 2040 6
imp 1939 2041
imp 2042 6
imp 2043 6
imp 159 2044
imp 2045 6
imp 2046 6
all 2047
imp 2048 6
imp 2049 6
all 2050
imp 2051 6
= 3 1926
imp 2053 6
all 2054
imp 2055 6
+ 1931 0
= 10 2057
imp 2058 6
all 2059
imp 2060 6
imp 2061 6
imp 2056 2062
imp 2063 6
* 115 71
s 2065
= 12 2066
imp 2067 6
all 2068
imp 2069 6
* 2 2066
+ 2071 10
= 258 2072
imp 2073 6
all 2074
imp 2075 6
imp 2076 6
imp 2070 2077
imp 2078 6
imp 2079 2019
imp 2080 6
imp 2081 6
all 2082
imp 2083 6
imp 2084 6
all 2085
imp 2086 6
imp 2087 528
imp 2088 6
imp 2089 6
imp 193 2090
imp 2091 6
imp 2092 6
all 2093
imp 2094 6
imp 2095 6
all 2096
imp 2097 6
imp 1943 2098
all 2099
imp 2100 6
imp 2064 2101
imp 2102 6
imp 2103 6
imp 159 2104
imp 2105 6
imp 2106 6
all 2107
imp 2108 6
imp 2109 6
all 2110
imp 2111 6
* 665 13
+ 2 2113
= 30 2114
= 1446 177
imp 2116 6
all 2117
imp 2118 6
= 1047 4
imp 2120 6
all 2121
imp 2122 6
= 1455 326
imp 2123 2124
+ 4 2
= 2126 40
imp 2127 6
all 2128
imp 2129 6
imp 2130 727
imp 2131 6
imp 2125 2132
imp 2133 6
= 1799 40
imp 2135 6
all 2136
imp 2137 6
imp 2138 288
= 1052 194
= 116 224
imp 2141 6
all 2142
imp 2143 6
+ 229 40
= 10 2145
imp 2146 6
all 2147
imp 2148 6
imp 2149 6
imp 2144 2150
imp 2151 6
imp 2152 6
imp 218 2153
imp 2154 6
imp 2155 6
imp 70 2156
imp 2157 6
imp 2158 6
all 2159
imp 2160 6
imp 2161 6
all 2162
imp 2163 6
imp 2164 1505
imp 2165 6
imp 2166 6
imp 2140 2167
imp 2168 6
imp 2169 6
all 2170
imp 2171 6
imp 2172 6
all 2173
imp 2174 6
imp 2175 6
all 2176
imp 2177 6
imp 2178 6
all 2179
imp 2180 6
imp 2123 2181
imp 2182 6
imp 2139 2183
imp 2184 6
= 1799 33
imp 2186 6
all 2187
imp 2188 6
imp 2189 289
= 1532 4
imp 2191 6
all 2192
imp 2193 6
= 1537 194
imp 2164 1571
imp 2196 6
imp 2197 6
imp 2195 2198
imp 2199 6
imp 2200 6
all 2201
imp 2202 6
imp 2203 6
all 2204
imp 2205 6
imp 2206 6
all 2207
imp 2208 6
imp 2209 6
all 2210
imp 2211 6
imp 2194 2212
imp 2213 6
imp 2190 2214
imp 2215 6
s 250
+ 2217 2
= 2218 40
imp 2219 6
all 2220
imp 2221 6
imp 2222 319
= 1047 250
imp 2224 6
all 2225
imp 2226 6
= 1052 1061
= 12 1721
imp 2229 6
all 2230
imp 2231 6
imp 2232 111
all 2233
all 2234
s 222
* 2236 30
s 2237
= 116 2238
imp 2239 6
all 2240
imp 2241 6
* 2 2238
+ 2243 40
= 10 2244
imp 2245 6
all 2246
imp 2247 6
imp 2248 6
imp 2242 2249
imp 2250 6
imp 2251 6
imp 2235 2252
imp 2253 6
imp 2254 6
imp 70 2255
imp 2256 6
imp 2257 6
all 2258
imp 2259 6
imp 2260 6
all 2261
imp 2262 6
imp 2263 1125
imp 2264 6
imp 2265 6
imp 2228 2266
imp 2267 6
imp 2268 6
all 2269
imp 2270 6
imp 2271 6
all 2272
imp 2273 6
imp 2274 6
all 2275
imp 2276 6
imp 2277 6
all 2278
imp 2279 6
imp 2227 2280
imp 2281 6
imp 2223 2282
imp 2283 6
= 1662 974
imp 2285 6
imp 2284 2286
imp 2287 6
imp 2288 6
imp 2216 2289
imp 2290 6
imp 2291 6
imp 2185 2292
imp 2293 6
imp 2294 6
imp 2134 2295
imp 2296 6
imp 2297 6
all 2298
imp 2299 6
imp 2300 6
all 2301
imp 2302 6
imp 2303 6
all 2304
imp 2305 6
imp 2306 6
all 2307
imp 2308 6
imp 2119 2309
all 2310
imp 2311 6
imp 2115 2312
imp 2313 6
imp 2314 6
imp 2112 2315
imp 2316 6
imp 2317 6
imp 2052 2318
imp 2319 6
imp 2320 6
imp 1923 2321
imp 2322 6
imp 2323 6
all 2324
imp 2325 6
imp 2326 6
all 2327
imp 2328 6
imp 2329 6
all 2330
imp 2331 6
imp 2332 6
all 2333
imp 2334 6
imp 2335 6
all 2336
imp 2337 6
imp 2338 6
all 2339
imp 2340 6
imp 2341 6
all 2342
imp 2343 6
all 2344
imp 1690 2345
imp 1445 2346
imp 1363 2347
imp 1293 2348"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n1
v n0
+ 0 1
= 2 0
bot
imp 3 4
all 5
imp 6 4
all 7
v n3
s 9
+ 10 1
v n13
= 11 12
imp 13 4
all 14
imp 15 4
v n2
s 17
+ 18 1
v n6
* 10 20
s 21
= 19 22
imp 23 4
all 24
imp 25 4
v n7
* 1 22
+ 28 17
= 27 29
imp 30 4
all 31
imp 32 4
imp 33 4
imp 26 34
imp 35 4
s 0
+ 37 1
v n4
* 10 39
s 40
= 38 41
imp 42 4
all 43
imp 44 4
v n5
* 1 41
+ 47 0
= 46 48
imp 49 4
all 50
imp 51 4
imp 52 4
imp 45 53
imp 54 4
* 0 1
z
= 56 57
s 57
s 59
+ 60 1
* 59 0
s 62
= 61 63
imp 64 4
all 65
imp 66 4
* 1 63
+ 68 59
= 17 69
imp 70 4
all 71
imp 72 4
imp 73 4
imp 67 74
imp 75 4
v n10
s 77
= 19 78
imp 79 4
all 80
imp 81 4
* 18 9
s 83
= 38 84
imp 85 4
all 86
imp 87 4
* 1 84
+ 89 0
= 39 90
imp 91 4
all 92
imp 93 4
imp 94 4
imp 88 95
imp 96 4
* 18 0
s 98
+ 99 1
s 18
* 101 9
s 102
= 100 103
imp 104 4
all 105
imp 106 4
* 1 103
+ 108 98
= 39 109
imp 110 4
all 111
imp 112 4
imp 113 4
imp 107 114
imp 115 4
imp 97 116
imp 82 117
all 118
all 119
s 46
+ 121 1
v n8
s 123
s 124
* 125 0
s 126
= 122 127
imp 128 4
all 129
imp 130 4
* 1 127
+ 132 46
= 17 133
imp 134 4
all 135
imp 136 4
imp 137 4
imp 131 138
imp 139 4
imp 140 4
imp 120 141
imp 142 4
imp 143 4
imp 76 144
imp 145 4
imp 146 4
all 147
imp 148 4
imp 149 4
all 150
imp 151 4
+ 59 1
= 153 63
imp 154 4
all 155
imp 156 4
+ 68 57
= 17 158
imp 159 4
all 160
imp 161 4
imp 162 4
imp 157 163
imp 164 4
s 39
+ 166 1
* 124 0
s 168
= 167 169
imp 170 4
all 171
imp 172 4
* 1 169
+ 174 39
= 17 175
imp 176 4
all 177
imp 178 4
imp 179 4
imp 173 180
imp 181 4
v n9
= 38 183
imp 184 4
all 185
imp 186 4
= 19 41
imp 188 4
all 189
imp 190 4
+ 47 17
= 46 192
imp 193 4
all 194
imp 195 4
imp 196 4
imp 191 197
imp 198 4
v n16
* 121 200
s 201
= 19 202
imp 203 4
all 204
imp 205 4
v n17
* 1 202
+ 208 17
= 207 209
imp 210 4
all 211
imp 212 4
imp 213 4
imp 206 214
imp 215 4
v n21
= 19 217
imp 218 4
all 219
imp 220 4
imp 221 117
all 222
all 223
s 20
+ 225 1
v n19
s 227
* 228 0
s 229
= 226 230
imp 231 4
all 232
imp 233 4
* 1 230
+ 235 20
= 17 236
imp 237 4
all 238
imp 239 4
imp 240 4
imp 234 241
imp 242 4
imp 243 4
imp 224 244
imp 245 4
imp 246 4
imp 76 247
imp 248 4
imp 249 4
all 250
imp 251 4
imp 252 4
all 253
imp 254 4
s 12
= 19 256
imp 257 4
all 258
imp 259 4
imp 260 117
all 261
all 262
v n11
s 264
s 265
* 266 0
s 267
= 122 268
imp 269 4
all 270
imp 271 4
* 1 268
+ 273 46
= 17 274
imp 275 4
all 276
imp 277 4
imp 278 4
imp 272 279
imp 280 4
imp 281 4
imp 263 282
imp 283 4
imp 284 4
imp 76 285
imp 286 4
imp 287 4
all 288
imp 289 4
imp 290 4
all 291
imp 292 4
= 17 57
= 0 57
imp 294 295
= 153 9
imp 297 4
all 298
imp 299 4
= 38 39
imp 301 4
all 302
imp 303 4
* 9 17
+ 305 1
= 306 39
imp 307 4
imp 304 308
imp 309 4
imp 310 4
all 311
imp 312 4
imp 300 313
imp 314 4
imp 296 315
imp 316 4
s 207
s 318
+ 319 1
= 320 183
imp 321 4
all 322
imp 323 4
= 1 57
imp 324 325
+ 183 1
= 327 318
imp 328 4
all 329
imp 330 4
v n12
+ 332 9
v n20
s 334
= 333 335
v n25
s 337
= 19 338
imp 339 4
all 340
imp 341 4
imp 342 117
all 343
all 344
v n23
s 346
s 347
* 348 0
s 349
= 122 350
imp 351 4
all 352
imp 353 4
* 1 350
+ 355 46
= 17 356
imp 357 4
all 358
imp 359 4
imp 360 4
imp 354 361
imp 362 4
imp 363 4
imp 345 364
imp 365 4
imp 366 4
imp 76 367
imp 368 4
imp 369 4
all 370
imp 371 4
imp 372 4
all 373
imp 374 4
= 19 207
imp 376 4
all 377
imp 378 4
imp 379 117
all 380
all 381
v n15
s 383
* 384 0
s 385
= 167 386
imp 387 4
all 388
imp 389 4
* 1 386
+ 391 39
= 17 392
imp 393 4
all 394
imp 395 4
imp 396 4
imp 390 397
imp 398 4
imp 399 4
imp 382 400
imp 401 4
imp 402 4
imp 76 403
imp 404 4
imp 405 4
all 406
imp 407 4
imp 408 4
all 409
imp 410 4
= 19 123
imp 412 4
all 413
imp 414 4
imp 415 117
all 416
all 417
* 225 0
s 419
= 11 420
imp 421 4
all 422
imp 423 4
* 1 420
+ 425 9
= 17 426
imp 427 4
all 428
imp 429 4
imp 430 4
imp 424 431
imp 432 4
imp 433 4
imp 418 434
imp 435 4
imp 436 4
imp 76 437
imp 438 4
imp 439 4
all 440
imp 441 4
imp 442 4
all 443
imp 444 4
* 56 39
= 446 17
imp 447 4
imp 445 448
imp 449 4
imp 450 4
imp 411 451
imp 452 4
imp 453 4
imp 375 454
imp 455 4
imp 456 4
imp 336 457
imp 458 4
imp 459 4
all 460
imp 461 4
imp 462 4
all 463
imp 464 4
imp 465 4
all 466
imp 467 4
imp 468 4
all 469
imp 470 4
imp 331 471
imp 472 4
imp 326 473
imp 474 4
= 39 56
imp 476 4
imp 475 477
imp 478 4
imp 479 4
imp 317 480
imp 481 4
imp 482 4
imp 293 483
imp 484 4
imp 485 4
imp 255 486
imp 487 4
imp 488 4
all 489
imp 490 4
imp 491 4
all 492
imp 493 4
imp 494 4
all 495
imp 496 4
imp 497 4
all 498
imp 499 4
* 1 0
= 17 501
imp 502 4
imp 500 503
imp 504 4
imp 505 4
imp 216 506
imp 507 4
imp 508 4
all 509
imp 510 4
imp 511 4
all 512
imp 513 4
+ 17 0
s 515
+ 516 1
s 10
* 518 39
s 519
= 517 520
imp 521 4
all 522
imp 523 4
* 1 520
+ 525 515
= 46 526
imp 527 4
all 528
imp 529 4
imp 530 4
imp 524 531
imp 532 4
imp 533 4
imp 514 534
imp 535 4
imp 536 4
imp 199 537
imp 538 4
imp 539 4
all 540
imp 541 4
imp 542 4
all 543
imp 544 4
imp 187 545
all 546
imp 547 4
imp 182 548
imp 549 4
imp 550 4
imp 165 551
imp 552 4
imp 553 4
all 554
imp 555 4
imp 556 4
all 557
imp 558 4
= 11 169
imp 560 4
all 561
imp 562 4
+ 174 9
= 17 564
imp 565 4
all 566
imp 567 4
imp 568 4
imp 563 569
imp 570 4
v n14
* 121 572
s 573
= 19 574
imp 575 4
all 576
imp 577 4
* 1 574
+ 579 17
= 383 580
imp 581 4
all 582
imp 583 4
imp 584 4
imp 578 585
imp 586 4
imp 587 506
imp 588 4
imp 589 4
all 590
imp 591 4
imp 592 4
all 593
imp 594 4
imp 595 534
imp 596 4
imp 597 4
imp 199 598
imp 599 4
imp 600 4
all 601
imp 602 4
imp 603 4
all 604
imp 605 4
imp 187 606
all 607
imp 608 4
imp 571 609
imp 610 4
imp 611 4
imp 165 612
imp 613 4
imp 614 4
all 615
imp 616 4
imp 617 4
all 618
imp 619 4
+ 39 0
+ 17 1
+ 9 622
= 621 623
imp 624 4
imp 620 625
imp 626 4
imp 627 4
imp 559 628
imp 629 4
imp 630 4
imp 152 631
imp 632 4
imp 633 4
all 634
imp 635 4
imp 636 4
all 637
imp 638 4
imp 639 4
all 640
imp 641 4
imp 642 4
imp 58 643
imp 644 4
imp 55 645
imp 36 646
imp 16 647
all 648
all 649
all 650
= 19 332
imp 652 4
all 653
imp 654 4
* 18 183
s 656
= 38 657
imp 658 4
all 659
imp 660 4
* 1 657
+ 662 0
= 77 663
imp 664 4
all 665
imp 666 4
imp 667 4
imp 661 668
imp 669 4
s 27
+ 671 1
= 672 230
imp 673 4
all 674
imp 675 4
+ 235 27
= 17 677
imp 678 4
all 679
imp 680 4
imp 681 4
imp 676 682
imp 683 4
imp 684 4
imp 224 685
imp 686 4
imp 687 4
imp 76 688
imp 689 4
imp 690 4
all 691
imp 692 4
imp 693 4
all 694
imp 695 4
= 19 265
imp 697 4
all 698
imp 699 4
imp 700 117
all 701
all 702
s 183
s 704
* 705 0
s 706
= 226 707
imp 708 4
all 709
imp 710 4
* 1 707
+ 712 20
= 17 713
imp 714 4
all 715
imp 716 4
imp 717 4
imp 711 718
imp 719 4
imp 720 4
imp 703 721
imp 722 4
imp 723 4
imp 76 724
imp 725 4
imp 726 4
all 727
imp 728 4
imp 729 4
all 730
imp 731 4
= 9 57
imp 733 294
= 153 39
imp 735 4
all 736
imp 737 4
= 38 46
imp 739 4
all 740
imp 741 4
* 39 9
+ 743 1
= 744 46
imp 745 4
imp 742 746
imp 747 4
imp 748 4
all 749
imp 750 4
imp 738 751
imp 752 4
imp 734 753
imp 754 4
= 672 27
imp 756 4
all 757
imp 758 4
imp 759 295
+ 27 1
= 761 27
imp 762 4
all 763
imp 764 4
+ 77 9
= 766 77
= 19 383
imp 768 4
all 769
imp 770 4
imp 771 117
all 772
all 773
* 256 0
s 775
= 122 776
imp 777 4
all 778
imp 779 4
* 1 776
+ 781 46
= 17 782
imp 783 4
all 784
imp 785 4
imp 786 4
imp 780 787
imp 788 4
imp 789 4
imp 774 790
imp 791 4
imp 792 4
imp 76 793
imp 794 4
imp 795 4
all 796
imp 797 4
imp 798 4
all 799
imp 800 4
= 167 776
imp 802 4
all 803
imp 804 4
+ 781 39
= 17 806
imp 807 4
all 808
imp 809 4
imp 810 4
imp 805 811
imp 812 4
imp 813 4
imp 774 814
imp 815 4
imp 816 4
imp 76 817
imp 818 4
imp 819 4
all 820
imp 821 4
imp 822 4
all 823
imp 824 4
* 56 46
= 826 17
imp 827 4
imp 445 828
imp 829 4
imp 830 4
imp 825 831
imp 832 4
imp 833 4
imp 801 834
imp 835 4
imp 836 4
imp 767 837
imp 838 4
imp 839 4
all 840
imp 841 4
imp 842 4
all 843
imp 844 4
imp 845 4
all 846
imp 847 4
imp 848 4
all 849
imp 850 4
imp 765 851
imp 852 4
imp 760 853
imp 854 4
* 671 77
s 856
= 38 857
imp 858 4
all 859
imp 860 4
* 1 857
+ 862 0
= 264 863
imp 864 4
all 865
imp 866 4
imp 867 4
imp 861 868
imp 869 4
* 17 0
* 871 1
= 46 872
imp 873 4
imp 870 874
imp 875 4
imp 876 4
imp 855 877
imp 878 4
imp 879 4
imp 755 880
imp 881 4
imp 882 4
imp 732 883
imp 884 4
imp 885 4
imp 696 886
imp 887 4
imp 888 4
all 889
imp 890 4
imp 891 4
all 892
imp 893 4
imp 894 4
all 895
imp 896 4
imp 897 4
all 898
imp 899 4
imp 900 4
all 901
imp 902 4
imp 670 903
imp 655 904
all 905
all 906
* 18 27
s 908
= 38 909
imp 910 4
all 911
imp 912 4
* 1 909
+ 914 0
= 123 915
imp 916 4
all 917
imp 918 4
imp 919 4
imp 913 920
imp 921 4
* 671 123
s 923
= 38 924
imp 925 4
all 926
imp 927 4
* 1 924
+ 929 0
= 183 930
imp 931 4
all 932
imp 933 4
imp 934 4
imp 928 935
imp 936 4
imp 937 874
imp 938 4
imp 939 4
imp 855 940
imp 941 4
imp 942 4
imp 755 943
imp 944 4
imp 945 4
imp 732 946
imp 947 4
imp 948 4
imp 696 949
imp 950 4
imp 951 4
all 952
imp 953 4
imp 954 4
all 955
imp 956 4
imp 957 4
all 958
imp 959 4
imp 960 4
all 961
imp 962 4
imp 963 4
all 964
imp 965 4
imp 922 966
imp 655 967
all 968
all 969
= 19 572
imp 971 4
all 972
imp 973 4
imp 974 117
all 975
all 976
+ 265 1
s 332
* 979 0
s 980
= 978 981
imp 982 4
all 983
imp 984 4
* 1 981
+ 986 264
= 17 987
imp 988 4
all 989
imp 990 4
imp 991 4
imp 985 992
imp 993 4
imp 994 4
imp 977 995
imp 996 4
imp 997 4
imp 76 998
imp 999 4
imp 1000 4
all 1001
imp 1002 4
imp 1003 4
all 1004
imp 1005 4
+ 9 1
= 1007 12
imp 1008 4
all 1009
imp 1010 4
* 121 0
s 1012
= 167 1013
imp 1014 4
all 1015
imp 1016 4
* 1 1013
+ 1018 39
= 17 1019
imp 1020 4
all 1021
imp 1022 4
imp 1023 4
imp 1017 1024
imp 1025 4
= 38 20
imp 1027 4
all 1028
imp 1029 4
* 121 207
s 1031
= 19 1032
imp 1033 4
all 1034
imp 1035 4
v n18
* 1 1032
+ 1038 17
= 1037 1039
imp 1040 4
all 1041
imp 1042 4
imp 1043 4
imp 1036 1044
imp 1045 4
+ 78 1
= 1047 46
imp 1048 4
all 1049
imp 1050 4
imp 1051 325
+ 46 1
= 1053 77
imp 1054 4
all 1055
imp 1056 4
+ 123 9
= 1058 12
= 19 1037
imp 1060 4
all 1061
imp 1062 4
imp 1063 117
all 1064
all 1065
s 200
* 1067 0
s 1068
= 122 1069
imp 1070 4
all 1071
imp 1072 4
* 1 1069
+ 1074 46
= 17 1075
imp 1076 4
all 1077
imp 1078 4
imp 1079 4
imp 1073 1080
imp 1081 4
imp 1082 4
imp 1066 1083
imp 1084 4
imp 1085 4
imp 76 1086
imp 1087 4
imp 1088 4
all 1089
imp 1090 4
imp 1091 4
all 1092
imp 1093 4
= 19 12
imp 1095 4
all 1096
imp 1097 4
imp 1098 117
all 1099
all 1100
* 265 0
s 1102
= 167 1103
imp 1104 4
all 1105
imp 1106 4
* 1 1103
+ 1108 39
= 17 1109
imp 1110 4
all 1111
imp 1112 4
imp 1113 4
imp 1107 1114
imp 1115 4
imp 1116 4
imp 1101 1117
imp 1118 4
imp 1119 4
imp 76 1120
imp 1121 4
imp 1122 4
all 1123
imp 1124 4
imp 1125 4
all 1126
imp 1127 4
imp 1128 451
imp 1129 4
imp 1130 4
imp 1094 1131
imp 1132 4
imp 1133 4
imp 1059 1134
imp 1135 4
imp 1136 4
all 1137
imp 1138 4
imp 1139 4
all 1140
imp 1141 4
imp 1142 4
all 1143
imp 1144 4
imp 1145 4
all 1146
imp 1147 4
imp 1057 1148
imp 1149 4
imp 1052 1150
imp 1151 4
= 17 56
imp 1153 4
imp 1152 1154
imp 1155 4
imp 1156 4
imp 1046 1157
imp 1158 4
imp 1159 4
all 1160
imp 1161 4
imp 1162 4
all 1163
imp 1164 4
imp 1165 534
imp 1166 4
imp 1167 4
imp 199 1168
imp 1169 4
imp 1170 4
all 1171
imp 1172 4
imp 1173 4
all 1174
imp 1175 4
imp 1030 1176
all 1177
imp 1178 4
imp 1026 1179
imp 1180 4
imp 1181 4
imp 165 1182
imp 1183 4
imp 1184 4
all 1185
imp 1186 4
imp 1187 4
all 1188
imp 1189 4
= 11 1013
imp 1191 4
all 1192
imp 1193 4
+ 1018 9
= 17 1195
imp 1196 4
all 1197
imp 1198 4
imp 1199 4
imp 1194 1200
imp 1201 4
* 121 383
s 1203
= 19 1204
imp 1205 4
all 1206
imp 1207 4
* 1 1204
+ 1209 17
= 200 1210
imp 1211 4
all 1212
imp 1213 4
imp 1214 4
imp 1208 1215
imp 1216 4
imp 1217 1157
imp 1218 4
imp 1219 4
all 1220
imp 1221 4
imp 1222 4
all 1223
imp 1224 4
imp 1225 534
imp 1226 4
imp 1227 4
imp 199 1228
imp 1229 4
imp 1230 4
all 1231
imp 1232 4
imp 1233 4
all 1234
imp 1235 4
imp 1030 1236
all 1237
imp 1238 4
imp 1202 1239
imp 1240 4
imp 1241 4
imp 165 1242
imp 1243 4
imp 1244 4
all 1245
imp 1246 4
imp 1247 4
all 1248
imp 1249 4
* 17 264
+ 1 1251
= 0 1252
imp 1250 1253
imp 1190 1254
imp 1011 1255
all 1256
all 1257
all 1258
imp 1259 4
imp 1006 1260
imp 1261 4
imp 1262 4
imp 970 1263
imp 1264 4
imp 1265 4
imp 907 1266
imp 1267 4
imp 1268 4
imp 651 1269
imp 1270 4
imp 1271 4
all 1272
imp 1273 4
imp 1274 4
all 1275
imp 1276 4
imp 1277 4
all 1278
imp 1279 4
imp 1280 4
all 1281
imp 1282 4
imp 1283 4
all 1284
imp 1285 4
imp 1286 4
all 1287
imp 1288 4
imp 1289 4
all 1290
imp 1291 4
imp 1292 4
all 1293
imp 1294 4
imp 1295 4
all 1296
imp 1297 4
all 1298
imp 1299 1299
* 166 0
s 1301
= 11 1302
imp 1303 4
all 1304
imp 1305 4
* 1 1302
+ 1307 9
= 17 1308
imp 1309 4
all 1310
imp 1311 4
imp 1312 4
imp 1306 1313
imp 1314 4
* 121 264
s 1316
= 19 1317
imp 1318 4
all 1319
imp 1320 4
* 1 1317
+ 1322 17
= 332 1323
imp 1324 4
all 1325
imp 1326 4
imp 1327 4
imp 1321 1328
imp 1329 4
imp 1330 1157
imp 1331 4
imp 1332 4
all 1333
imp 1334 4
imp 1335 4
all 1336
imp 1337 4
imp 1338 534
imp 1339 4
imp 1340 4
imp 199 1341
imp 1342 4
imp 1343 4
all 1344
imp 1345 4
imp 1346 4
all 1347
imp 1348 4
imp 742 1349
all 1350
imp 1351 4
imp 1315 1352
imp 1353 4
imp 1354 4
imp 165 1355
imp 1356 4
imp 1357 4
all 1358
imp 1359 4
imp 1360 4
all 1361
imp 1362 4
imp 1363 4
all 1364
imp 1365 4
all 1366
all 1367
all 1368
all 1369
imp 1370 1370
= 1007 183
imp 1372 4
all 1373
imp 1374 4
* 121 12
s 1376
= 19 1377
imp 1378 4
all 1379
imp 1380 4
* 1 1377
+ 1382 17
= 572 1383
imp 1384 4
all 1385
imp 1386 4
imp 1387 4
imp 1381 1388
imp 1389 4
imp 1390 1157
imp 1391 4
imp 1392 4
all 1393
imp 1394 4
imp 1395 4
all 1396
imp 1397 4
imp 1398 534
imp 1399 4
imp 1400 4
imp 199 1401
imp 1402 4
imp 1403 4
all 1404
imp 1405 4
imp 1406 4
all 1407
imp 1408 4
imp 1030 1409
all 1410
imp 1411 4
imp 1026 1412
imp 1413 4
imp 1414 4
imp 165 1415
imp 1416 4
imp 1417 4
all 1418
imp 1419 4
imp 1420 4
all 1421
imp 1422 4
imp 1030 1349
all 1424
imp 1425 4
imp 1202 1426
imp 1427 4
imp 1428 4
imp 165 1429
imp 1430 4
imp 1431 4
all 1432
imp 1433 4
imp 1434 4
all 1435
imp 1436 4
* 17 27
+ 1 1438
= 0 1439
imp 1437 1440
imp 1423 1441
imp 1375 1442
all 1443
all 1444
all 1445
imp 1283 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
imp 1453 1453
= 2 17
imp 1455 4
all 1456
imp 1457 4
= 1053 20
imp 1459 4
all 1460
imp 1461 4
+ 39 9
= 1463 46
imp 1462 1464
+ 20 1
= 1466 46
imp 1467 4
all 1468
imp 1469 4
imp 1470 733
imp 1471 4
imp 1465 1472
imp 1473 4
= 226 46
imp 1475 4
all 1476
imp 1477 4
imp 1478 294
= 1058 183
= 122 981
imp 1481 4
all 1482
imp 1483 4
+ 986 46
= 17 1485
imp 1486 4
all 1487
imp 1488 4
imp 1489 4
imp 1484 1490
imp 1491 4
imp 1492 4
imp 977 1493
imp 1494 4
imp 1495 4
imp 76 1496
imp 1497 4
imp 1498 4
all 1499
imp 1500 4
imp 1501 4
all 1502
imp 1503 4
* 56 20
= 1505 17
imp 1506 4
imp 445 1507
imp 1508 4
imp 1509 4
imp 1128 1510
imp 1511 4
imp 1512 4
imp 1504 1513
imp 1514 4
imp 1515 4
imp 1480 1516
imp 1517 4
imp 1518 4
all 1519
imp 1520 4
imp 1521 4
all 1522
imp 1523 4
imp 1524 4
all 1525
imp 1526 4
imp 1527 4
all 1528
imp 1529 4
imp 1462 1530
imp 1531 4
imp 1479 1532
imp 1533 4
= 226 39
imp 1535 4
all 1536
imp 1537 4
imp 1538 295
+ 39 1
= 1540 20
imp 1541 4
all 1542
imp 1543 4
+ 27 9
= 1545 183
imp 655 117
all 1547
all 1548
* 78 0
s 1550
= 167 1551
imp 1552 4
all 1553
imp 1554 4
* 1 1551
+ 1556 39
= 17 1557
imp 1558 4
all 1559
imp 1560 4
imp 1561 4
imp 1555 1562
imp 1563 4
imp 1564 4
imp 1549 1565
imp 1566 4
imp 1567 4
imp 76 1568
imp 1569 4
imp 1570 4
all 1571
imp 1572 4
imp 1573 4
all 1574
imp 1575 4
imp 1576 831
imp 1577 4
imp 1578 4
imp 1504 1579
imp 1580 4
imp 1581 4
imp 1546 1582
imp 1583 4
imp 1584 4
all 1585
imp 1586 4
imp 1587 4
all 1588
imp 1589 4
imp 1590 4
all 1591
imp 1592 4
imp 1593 4
all 1594
imp 1595 4
imp 1544 1596
imp 1597 4
imp 1539 1598
imp 1599 4
s 225
+ 1601 1
= 1602 46
imp 1603 4
all 1604
imp 1605 4
imp 1606 325
= 1053 225
imp 1608 4
all 1609
imp 1610 4
= 1058 704
s 572
= 19 1613
imp 1614 4
all 1615
imp 1616 4
imp 1617 117
all 1618
all 1619
s 979
* 1621 0
s 1622
= 122 1623
imp 1624 4
all 1625
imp 1626 4
* 1 1623
+ 1628 46
= 17 1629
imp 1630 4
all 1631
imp 1632 4
imp 1633 4
imp 1627 1634
imp 1635 4
imp 1636 4
imp 1620 1637
imp 1638 4
imp 1639 4
imp 76 1640
imp 1641 4
imp 1642 4
all 1643
imp 1644 4
imp 1645 4
all 1646
imp 1647 4
imp 1648 1131
imp 1649 4
imp 1650 4
imp 1612 1651
imp 1652 4
imp 1653 4
all 1654
imp 1655 4
imp 1656 4
all 1657
imp 1658 4
imp 1659 4
all 1660
imp 1661 4
imp 1662 4
all 1663
imp 1664 4
imp 1611 1665
imp 1666 4
imp 1607 1667
imp 1668 4
* 10 1
= 1670 1012
imp 1671 4
imp 1669 1672
imp 1673 4
imp 1674 4
imp 1600 1675
imp 1676 4
imp 1677 4
imp 1534 1678
imp 1679 4
imp 1680 4
imp 1474 1681
imp 1682 4
imp 1683 4
all 1684
imp 1685 4
imp 1686 4
all 1687
imp 1688 4
imp 1689 4
all 1690
imp 1691 4
imp 1692 4
all 1693
imp 1694 4
imp 1458 1695
all 1696
all 1697
imp 1698 1698
= 11 256
imp 1700 4
all 1701
imp 1702 4
imp 1703 647
all 1704
all 1705
all 1706
= 19 979
imp 1708 4
all 1709
imp 1710 4
s 217
= 19 1712
imp 1713 4
all 1714
imp 1715 4
imp 1716 117
all 1717
all 1718
s 228
* 1720 0
s 1721
= 672 1722
imp 1723 4
all 1724
imp 1725 4
* 1 1722
+ 1727 27
= 17 1728
imp 1729 4
all 1730
imp 1731 4
imp 1732 4
imp 1726 1733
imp 1734 4
imp 1735 4
imp 1719 1736
imp 1737 4
imp 1738 4
imp 76 1739
imp 1740 4
imp 1741 4
all 1742
imp 1743 4
imp 1744 4
all 1745
imp 1746 4
imp 1747 886
imp 1748 4
imp 1749 4
all 1750
imp 1751 4
imp 1752 4
all 1753
imp 1754 4
imp 1755 4
all 1756
imp 1757 4
imp 1758 4
all 1759
imp 1760 4
imp 1761 4
all 1762
imp 1763 4
imp 670 1764
imp 1711 1765
all 1766
all 1767
imp 1747 949
imp 1769 4
imp 1770 4
all 1771
imp 1772 4
imp 1773 4
all 1774
imp 1775 4
imp 1776 4
all 1777
imp 1778 4
imp 1779 4
all 1780
imp 1781 4
imp 1782 4
all 1783
imp 1784 4
imp 922 1785
imp 1711 1786
all 1787
all 1788
= 978 1623
imp 1790 4
all 1791
imp 1792 4
+ 1628 264
= 17 1794
imp 1795 4
all 1796
imp 1797 4
imp 1798 4
imp 1793 1799
imp 1800 4
imp 1801 4
imp 1620 1802
imp 1803 4
imp 1804 4
imp 76 1805
imp 1806 4
imp 1807 4
all 1808
imp 1809 4
imp 1810 4
all 1811
imp 1812 4
= 1007 256
imp 1814 4
all 1815
imp 1816 4
imp 1817 1255
all 1818
all 1819
all 1820
imp 1821 4
imp 1813 1822
imp 1823 4
imp 1824 4
imp 1789 1825
imp 1826 4
imp 1827 4
imp 1768 1828
imp 1829 4
imp 1830 4
imp 1707 1831
imp 1832 4
imp 1833 4
all 1834
imp 1835 4
imp 1836 4
all 1837
imp 1838 4
imp 1839 4
all 1840
imp 1841 4
imp 1842 4
all 1843
imp 1844 4
imp 1845 4
all 1846
imp 1847 4
imp 1848 4
all 1849
imp 1850 4
imp 1851 4
all 1852
imp 1853 4
imp 1854 4
all 1855
imp 1856 4
imp 1857 4
all 1858
s 1
hyp
mp 1299 1861 1861
spec 1298 1860 1862
= 11 1067
imp 1864 4
all 1865
imp 1866 4
imp 1867 647
all 1868
all 1869
all 1870
= 19 384
imp 1872 4
all 1873
imp 1874 4
* 18 264
s 1876
= 38 1877
imp 1878 4
all 1879
imp 1880 4
* 1 1877
+ 1882 0
= 332 1883
imp 1884 4
all 1885
imp 1886 4
imp 1887 4
imp 1881 1888
imp 1889 4
v n24
s 1891
= 19 1892
imp 1893 4
all 1894
imp 1895 4
imp 1896 117
all 1897
all 1898
v n22
s 1900
s 1901
* 1902 0
s 1903
= 672 1904
imp 1905 4
all 1906
imp 1907 4
* 1 1904
+ 1909 27
= 17 1910
imp 1911 4
all 1912
imp 1913 4
imp 1914 4
imp 1908 1915
imp 1916 4
imp 1917 4
imp 1899 1918
imp 1919 4
imp 1920 4
imp 76 1921
imp 1922 4
imp 1923 4
all 1924
imp 1925 4
imp 1926 4
all 1927
imp 1928 4
imp 1929 886
imp 1930 4
imp 1931 4
all 1932
imp 1933 4
imp 1934 4
all 1935
imp 1936 4
imp 1937 4
all 1938
imp 1939 4
imp 1940 4
all 1941
imp 1942 4
imp 1943 4
all 1944
imp 1945 4
imp 1890 1946
imp 1875 1947
all 1948
all 1949
imp 1929 949
imp 1951 4
imp 1952 4
all 1953
imp 1954 4
imp 1955 4
all 1956
imp 1957 4
imp 1958 4
all 1959
imp 1960 4
imp 1961 4
all 1962
imp 1963 4
imp 1964 4
all 1965
imp 1966 4
imp 670 1967
imp 1875 1968
all 1969
all 1970
= 19 318
imp 1972 4
all 1973
imp 1974 4
imp 1975 117
all 1976
all 1977
+ 256 1
s 384
* 1980 0
s 1981
= 1979 1982
imp 1983 4
all 1984
imp 1985 4
* 1 1982
+ 1987 12
= 17 1988
imp 1989 4
all 1990
imp 1991 4
imp 1992 4
imp 1986 1993
imp 1994 4
imp 1995 4
imp 1978 1996
imp 1997 4
imp 1998 4
imp 76 1999
imp 2000 4
imp 2001 4
all 2002
imp 2003 4
imp 2004 4
all 2005
imp 2006 4
= 1007 1067
imp 2008 4
all 2009
imp 2010 4
* 121 227
s 2012
= 19 2013
imp 2014 4
all 2015
imp 2016 4
* 1 2013
+ 2018 17
= 334 2019
imp 2020 4
all 2021
imp 2022 4
imp 2023 4
imp 2017 2024
imp 2025 4
imp 2026 1157
imp 2027 4
imp 2028 4
all 2029
imp 2030 4
imp 2031 4
all 2032
imp 2033 4
imp 2034 534
imp 2035 4
imp 2036 4
imp 199 2037
imp 2038 4
imp 2039 4
all 2040
imp 2041 4
imp 2042 4
all 2043
imp 2044 4
imp 1030 2045
all 2046
imp 2047 4
imp 1026 2048
imp 2049 4
imp 2050 4
imp 165 2051
imp 2052 4
imp 2053 4
all 2054
imp 2055 4
imp 2056 4
all 2057
imp 2058 4
imp 1202 1179
imp 2060 4
imp 2061 4
imp 165 2062
imp 2063 4
imp 2064 4
all 2065
imp 2066 4
imp 2067 4
all 2068
imp 2069 4
* 17 12
+ 1 2071
= 0 2072
imp 2070 2073
imp 2059 2074
imp 2011 2075
all 2076
all 2077
all 2078
imp 2079 4
imp 2007 2080
imp 2081 4
imp 2082 4
imp 1971 2083
imp 2084 4
imp 2085 4
imp 1950 2086
imp 2087 4
imp 2088 4
imp 1871 2089
imp 2090 4
imp 2091 4
all 2092
imp 2093 4
imp 2094 4
all 2095
imp 2096 4
imp 2097 4
all 2098
imp 2099 4
imp 2100 4
all 2101
imp 2102 4
= 167 268
imp 2104 4
all 2105
imp 2106 4
+ 273 39
= 17 2108
imp 2109 4
all 2110
imp 2111 4
imp 2112 4
imp 2107 2113
imp 2114 4
= 38 979
imp 2116 4
all 2117
imp 2118 4
* 121 332
s 2120
= 19 2121
imp 2122 4
all 2123
imp 2124 4
* 1 2121
+ 2126 17
= 12 2127
imp 2128 4
all 2129
imp 2130 4
imp 2131 4
imp 2125 2132
imp 2133 4
s 1067
+ 2135 1
= 2136 46
imp 2137 4
all 2138
imp 2139 4
imp 2140 325
= 1053 1067
imp 2142 4
all 2143
imp 2144 4
= 1058 228
= 122 1904
imp 2147 4
all 2148
imp 2149 4
+ 1909 46
= 17 2151
imp 2152 4
all 2153
imp 2154 4
imp 2155 4
imp 2150 2156
imp 2157 4
imp 2158 4
imp 1899 2159
imp 2160 4
imp 2161 4
imp 76 2162
imp 2163 4
imp 2164 4
all 2165
imp 2166 4
imp 2167 4
all 2168
imp 2169 4
imp 2170 1131
imp 2171 4
imp 2172 4
imp 2146 2173
imp 2174 4
imp 2175 4
all 2176
imp 2177 4
imp 2178 4
all 2179
imp 2180 4
imp 2181 4
all 2182
imp 2183 4
imp 2184 4
all 2185
imp 2186 4
imp 2145 2187
imp 2188 4
imp 2141 2189
imp 2190 4
imp 2191 1154
imp 2192 4
imp 2193 4
imp 2134 2194
imp 2195 4
imp 2196 4
all 2197
imp 2198 4
imp 2199 4
all 2200
imp 2201 4
imp 2202 534
imp 2203 4
imp 2204 4
imp 199 2205
imp 2206 4
imp 2207 4
all 2208
imp 2209 4
imp 2210 4
all 2211
imp 2212 4
imp 2119 2213
all 2214
imp 2215 4
imp 2115 2216
imp 2217 4
imp 2218 4
imp 165 2219
imp 2220 4
imp 2221 4
all 2222
imp 2223 4
imp 2224 4
all 2225
imp 2226 4
= 11 268
imp 2228 4
all 2229
imp 2230 4
+ 273 9
= 17 2232
imp 2233 4
all 2234
imp 2235 4
imp 2236 4
imp 2231 2237
imp 2238 4
* 121 77
s 2240
= 19 2241
imp 2242 4
all 2243
imp 2244 4
* 1 2241
+ 2246 17
= 264 2247
imp 2248 4
all 2249
imp 2250 4
imp 2251 4
imp 2245 2252
imp 2253 4
imp 2254 2194
imp 2255 4
imp 2256 4
all 2257
imp 2258 4
imp 2259 4
all 2260
imp 2261 4
imp 2262 534
imp 2263 4
imp 2264 4
imp 199 2265
imp 2266 4
imp 2267 4
all 2268
imp 2269 4
imp 2270 4
all 2271
imp 2272 4
imp 2119 2273
all 2274
imp 2275 4
imp 2239 2276
imp 2277 4
imp 2278 4
imp 165 2279
imp 2280 4
imp 2281 4
all 2282
imp 2283 4
imp 2284 4
all 2285
imp 2286 4
* 124 20
+ 1 2288
= 0 2289
= 2 77
imp 2291 4
all 2292
imp 2293 4
= 1053 572
imp 2295 4
all 2296
imp 2297 4
= 1463 12
imp 2298 2299
+ 572 1
= 2301 46
imp 2302 4
all 2303
imp 2304 4
imp 2305 733
imp 2306 4
imp 2300 2307
imp 2308 4
+ 1613 1
= 2310 46
imp 2311 4
all 2312
imp 2313 4
imp 2314 294
= 1058 207
= 19 1900
imp 2317 4
all 2318
imp 2319 4
imp 2320 117
all 2321
all 2322
* 335 0
s 2324
= 122 2325
imp 2326 4
all 2327
imp 2328 4
* 1 2325
+ 2330 46
= 17 2331
imp 2332 4
all 2333
imp 2334 4
imp 2335 4
imp 2329 2336
imp 2337 4
imp 2338 4
imp 2323 2339
imp 2340 4
imp 2341 4
imp 76 2342
imp 2343 4
imp 2344 4
all 2345
imp 2346 4
imp 2347 4
all 2348
imp 2349 4
imp 2350 1513
imp 2351 4
imp 2352 4
imp 2316 2353
imp 2354 4
imp 2355 4
all 2356
imp 2357 4
imp 2358 4
all 2359
imp 2360 4
imp 2361 4
all 2362
imp 2363 4
imp 2364 4
all 2365
imp 2366 4
imp 2298 2367
imp 2368 4
imp 2315 2369
imp 2370 4
= 2310 39
imp 2372 4
all 2373
imp 2374 4
imp 2375 295
= 1540 572
imp 2377 4
all 2378
imp 2379 4
= 1545 207
imp 2350 1579
imp 2382 4
imp 2383 4
imp 2381 2384
imp 2385 4
imp 2386 4
all 2387
imp 2388 4
imp 2389 4
all 2390
imp 2391 4
imp 2392 4
all 2393
imp 2394 4
imp 2395 4
all 2396
imp 2397 4
imp 2380 2398
imp 2399 4
imp 2376 2400
imp 2401 4
s 1613
+ 2403 1
= 2404 46
imp 2405 4
all 2406
imp 2407 4
imp 2408 325
= 1053 1613
imp 2410 4
all 2411
imp 2412 4
= 1058 318
= 19 1901
imp 2415 4
all 2416
imp 2417 4
imp 2418 117
all 2419
all 2420
s 335
* 2422 0
s 2423
= 122 2424
imp 2425 4
all 2426
imp 2427 4
* 1 2424
+ 2429 46
= 17 2430
imp 2431 4
all 2432
imp 2433 4
imp 2434 4
imp 2428 2435
imp 2436 4
imp 2437 4
imp 2421 2438
imp 2439 4
imp 2440 4
imp 76 2441
imp 2442 4
imp 2443 4
all 2444
imp 2445 4
imp 2446 4
all 2447
imp 2448 4
imp 2449 1131
imp 2450 4
imp 2451 4
imp 2414 2452
imp 2453 4
imp 2454 4
all 2455
imp 2456 4
imp 2457 4
all 2458
imp 2459 4
imp 2460 4
all 2461
imp 2462 4
imp 2463 4
all 2464
imp 2465 4
imp 2413 2466
imp 2467 4
imp 2409 2468
imp 2469 4
= 1670 775
imp 2471 4
imp 2470 2472
imp 2473 4
imp 2474 4
imp 2402 2475
imp 2476 4
imp 2477 4
imp 2371 2478
imp 2479 4
imp 2480 4
imp 2309 2481
imp 2482 4
imp 2483 4
all 2484
imp 2485 4
imp 2486 4
all 2487
imp 2488 4
imp 2489 4
all 2490
imp 2491 4
imp 2492 4
all 2493
imp 2494 4
imp 2294 2495
all 2496
imp 2497 4
imp 2290 2498
imp 2499 4
imp 2500 4
imp 2287 2501
imp 2502 4
imp 2503 4
imp 2227 2504
imp 2505 4
imp 2506 4
imp 2103 2507
imp 2508 4
imp 2509 4
all 2510
imp 2511 4
imp 2512 4
all 2513
imp 2514 4
imp 2515 4
all 2516
imp 2517 4
imp 2518 4
all 2519
imp 2520 4
imp 2521 4
all 2522
imp 2523 4
imp 2524 4
all 2525
imp 2526 4
imp 2527 4
all 2528
imp 2529 4
= 11 318
imp 2531 4
all 2532
imp 2533 4
imp 2534 647
all 2535
all 2536
all 2537
= 19 1067
imp 2539 4
all 2540
imp 2541 4
= 672 350
imp 2543 4
all 2544
imp 2545 4
+ 355 27
= 17 2547
imp 2548 4
all 2549
imp 2550 4
imp 2551 4
imp 2546 2552
imp 2553 4
imp 2554 4
imp 345 2555
imp 2556 4
imp 2557 4
imp 76 2558
imp 2559 4
imp 2560 4
all 2561
imp 2562 4
imp 2563 4
all 2564
imp 2565 4
imp 2566 886
imp 2567 4
imp 2568 4
all 2569
imp 2570 4
imp 2571 4
all 2572
imp 2573 4
imp 2574 4
all 2575
imp 2576 4
imp 2577 4
all 2578
imp 2579 4
imp 2580 4
all 2581
imp 2582 4
imp 1890 2583
imp 2542 2584
all 2585
all 2586
imp 2566 949
imp 2588 4
imp 2589 4
all 2590
imp 2591 4
imp 2592 4
all 2593
imp 2594 4
imp 2595 4
all 2596
imp 2597 4
imp 2598 4
all 2599
imp 2600 4
imp 2601 4
all 2602
imp 2603 4
imp 670 2604
imp 2542 2605
all 2606
all 2607
s 1037
= 19 2609
imp 2610 4
all 2611
imp 2612 4
imp 2613 117
all 2614
all 2615
* 2135 0
s 2617
= 1979 2618
imp 2619 4
all 2620
imp 2621 4
* 1 2618
+ 2623 12
= 17 2624
imp 2625 4
all 2626
imp 2627 4
imp 2628 4
imp 2622 2629
imp 2630 4
imp 2631 4
imp 2616 2632
imp 2633 4
imp 2634 4
imp 76 2635
imp 2636 4
imp 2637 4
all 2638
imp 2639 4
imp 2640 4
all 2641
imp 2642 4
= 1007 318
imp 2644 4
all 2645
imp 2646 4
imp 2647 2075
all 2648
all 2649
all 2650
imp 2651 4
imp 2643 2652
imp 2653 4
imp 2654 4
imp 2608 2655
imp 2656 4
imp 2657 4
imp 2587 2658
imp 2659 4
imp 2660 4
imp 2538 2661
imp 2662 4
imp 2663 4
all 2664
imp 2665 4
imp 2666 4
all 2667
imp 2668 4
imp 2669 4
all 2670
imp 2671 4
imp 2672 4
all 2673
imp 2674 4
= 167 1623
imp 2676 4
all 2677
imp 2678 4
+ 1628 39
= 17 2680
imp 2681 4
all 2682
imp 2683 4
imp 2684 4
imp 2679 2685
imp 2686 4
= 38 256
imp 2688 4
all 2689
imp 2690 4
= 320 46
imp 2692 4
all 2693
imp 2694 4
imp 2695 325
= 1053 318
imp 2697 4
all 2698
imp 2699 4
= 1058 335
imp 375 1131
imp 2702 4
imp 2703 4
imp 2701 2704
imp 2705 4
imp 2706 4
all 2707
imp 2708 4
imp 2709 4
all 2710
imp 2711 4
imp 2712 4
all 2713
imp 2714 4
imp 2715 4
all 2716
imp 2717 4
imp 2700 2718
imp 2719 4
imp 2696 2720
imp 2721 4
imp 2722 1154
imp 2723 4
imp 2724 4
imp 2134 2725
imp 2726 4
imp 2727 4
all 2728
imp 2729 4
imp 2730 4
all 2731
imp 2732 4
imp 2733 534
imp 2734 4
imp 2735 4
imp 199 2736
imp 2737 4
imp 2738 4
all 2739
imp 2740 4
imp 2741 4
all 2742
imp 2743 4
imp 2691 2744
all 2745
imp 2746 4
imp 2687 2747
imp 2748 4
imp 2749 4
imp 165 2750
imp 2751 4
imp 2752 4
all 2753
imp 2754 4
imp 2755 4
all 2756
imp 2757 4
= 11 1623
imp 2759 4
all 2760
imp 2761 4
+ 1628 9
= 17 2763
imp 2764 4
all 2765
imp 2766 4
imp 2767 4
imp 2762 2768
imp 2769 4
imp 2254 2725
imp 2771 4
imp 2772 4
all 2773
imp 2774 4
imp 2775 4
all 2776
imp 2777 4
imp 2778 534
imp 2779 4
imp 2780 4
imp 199 2781
imp 2782 4
imp 2783 4
all 2784
imp 2785 4
imp 2786 4
all 2787
imp 2788 4
imp 2691 2789
all 2790
imp 2791 4
imp 2770 2792
imp 2793 4
imp 2794 4
imp 165 2795
imp 2796 4
imp 2797 4
all 2798
imp 2799 4
imp 2800 4
all 2801
imp 2802 4
* 704 20
+ 1 2804
= 0 2805
= 2 264
imp 2807 4
all 2808
imp 2809 4
= 1053 383
imp 2811 4
all 2812
imp 2813 4
= 1463 572
imp 2814 2815
+ 383 1
= 2817 46
imp 2818 4
all 2819
imp 2820 4
imp 2821 733
imp 2822 4
imp 2816 2823
imp 2824 4
+ 384 1
= 2826 46
imp 2827 4
all 2828
imp 2829 4
imp 2830 294
= 1058 1037
= 19 346
imp 2833 4
all 2834
imp 2835 4
imp 2836 117
all 2837
all 2838
* 1712 0
s 2840
= 122 2841
imp 2842 4
all 2843
imp 2844 4
* 1 2841
+ 2846 46
= 17 2847
imp 2848 4
all 2849
imp 2850 4
imp 2851 4
imp 2845 2852
imp 2853 4
imp 2854 4
imp 2839 2855
imp 2856 4
imp 2857 4
imp 76 2858
imp 2859 4
imp 2860 4
all 2861
imp 2862 4
imp 2863 4
all 2864
imp 2865 4
imp 2866 1513
imp 2867 4
imp 2868 4
imp 2832 2869
imp 2870 4
imp 2871 4
all 2872
imp 2873 4
imp 2874 4
all 2875
imp 2876 4
imp 2877 4
all 2878
imp 2879 4
imp 2880 4
all 2881
imp 2882 4
imp 2814 2883
imp 2884 4
imp 2831 2885
imp 2886 4
= 2826 39
imp 2888 4
all 2889
imp 2890 4
imp 2891 295
= 1540 383
imp 2893 4
all 2894
imp 2895 4
= 1545 1037
imp 2866 1579
imp 2898 4
imp 2899 4
imp 2897 2900
imp 2901 4
imp 2902 4
all 2903
imp 2904 4
imp 2905 4
all 2906
imp 2907 4
imp 2908 4
all 2909
imp 2910 4
imp 2911 4
all 2912
imp 2913 4
imp 2896 2914
imp 2915 4
imp 2892 2916
imp 2917 4
+ 1980 1
= 2919 46
imp 2920 4
all 2921
imp 2922 4
imp 2923 325
= 1053 384
imp 2925 4
all 2926
imp 2927 4
= 1058 2609
= 19 347
imp 2930 4
all 2931
imp 2932 4
imp 2933 117
all 2934
all 2935
s 1712
* 2937 0
s 2938
= 122 2939
imp 2940 4
all 2941
imp 2942 4
* 1 2939
+ 2944 46
= 17 2945
imp 2946 4
all 2947
imp 2948 4
imp 2949 4
imp 2943 2950
imp 2951 4
imp 2952 4
imp 2936 2953
imp 2954 4
imp 2955 4
imp 76 2956
imp 2957 4
imp 2958 4
all 2959
imp 2960 4
imp 2961 4
all 2962
imp 2963 4
imp 2964 1131
imp 2965 4
imp 2966 4
imp 2929 2967
imp 2968 4
imp 2969 4
all 2970
imp 2971 4
imp 2972 4
all 2973
imp 2974 4
imp 2975 4
all 2976
imp 2977 4
imp 2978 4
all 2979
imp 2980 4
imp 2928 2981
imp 2982 4
imp 2924 2983
imp 2984 4
* 1613 0
= 1670 2986
imp 2987 4
imp 2985 2988
imp 2989 4
imp 2990 4
imp 2918 2991
imp 2992 4
imp 2993 4
imp 2887 2994
imp 2995 4
imp 2996 4
imp 2825 2997
imp 2998 4
imp 2999 4
all 3000
imp 3001 4
imp 3002 4
all 3003
imp 3004 4
imp 3005 4
all 3006
imp 3007 4
imp 3008 4
all 3009
imp 3010 4
imp 2810 3011
all 3012
imp 3013 4
imp 2806 3014
imp 3015 4
imp 3016 4
imp 2803 3017
imp 3018 4
imp 3019 4
imp 2758 3020
imp 3021 4
imp 3022 4
imp 2675 3023
imp 3024 4
imp 3025 4
all 3026
imp 3027 4
imp 3028 4
all 3029
imp 3030 4
imp 3031 4
all 3032
imp 3033 4
imp 3034 4
all 3035
imp 3036 4
imp 3037 4
all 3038
imp 3039 4
imp 3040 4
all 3041
imp 3042 4
imp 3043 4
all 3044
imp 3045 4
= 11 2609
imp 3047 4
all 3048
imp 3049 4
imp 3050 647
all 3051
all 3052
all 3053
v n26
s 3055
= 19 3056
imp 3057 4
all 3058
imp 3059 4
imp 3060 117
all 3061
all 3062
s 1892
* 3064 0
s 3065
= 672 3066
imp 3067 4
all 3068
imp 3069 4
* 1 3066
+ 3071 27
= 17 3072
imp 3073 4
all 3074
imp 3075 4
imp 3076 4
imp 3070 3077
imp 3078 4
imp 3079 4
imp 3063 3080
imp 3081 4
imp 3082 4
imp 76 3083
imp 3084 4
imp 3085 4
all 3086
imp 3087 4
imp 3088 4
all 3089
imp 3090 4
imp 3091 886
imp 3092 4
imp 3093 4
all 3094
imp 3095 4
imp 3096 4
all 3097
imp 3098 4
imp 3099 4
all 3100
imp 3101 4
imp 3102 4
all 3103
imp 3104 4
imp 3105 4
all 3106
imp 3107 4
imp 1890 3108
imp 1975 3109
all 3110
all 3111
imp 3091 949
imp 3113 4
imp 3114 4
all 3115
imp 3116 4
imp 3117 4
all 3118
imp 3119 4
imp 3120 4
all 3121
imp 3122 4
imp 3123 4
all 3124
imp 3125 4
imp 3126 4
all 3127
imp 3128 4
imp 670 3129
imp 1975 3130
all 3131
all 3132
= 19 228
imp 3134 4
all 3135
imp 3136 4
imp 3137 117
all 3138
all 3139
* 319 0
s 3141
= 1979 3142
imp 3143 4
all 3144
imp 3145 4
* 1 3142
+ 3147 12
= 17 3148
imp 3149 4
all 3150
imp 3151 4
imp 3152 4
imp 3146 3153
imp 3154 4
imp 3155 4
imp 3140 3156
imp 3157 4
imp 3158 4
imp 76 3159
imp 3160 4
imp 3161 4
all 3162
imp 3163 4
imp 3164 4
all 3165
imp 3166 4
= 1007 2609
imp 3168 4
all 3169
imp 3170 4
imp 3171 2075
all 3172
all 3173
all 3174
imp 3175 4
imp 3167 3176
imp 3177 4
imp 3178 4
imp 3133 3179
imp 3180 4
imp 3181 4
imp 3112 3182
imp 3183 4
imp 3184 4
imp 3054 3185
imp 3186 4
imp 3187 4
all 3188
imp 3189 4
imp 3190 4
all 3191
imp 3192 4
imp 3193 4
all 3194
imp 3195 4
imp 3196 4
all 3197
imp 3198 4
s 256
* 3200 0
s 3201
= 167 3202
imp 3203 4
all 3204
imp 3205 4
* 1 3202
+ 3207 39
= 17 3208
imp 3209 4
all 3210
imp 3211 4
imp 3212 4
imp 3206 3213
imp 3214 4
= 38 1613
imp 3216 4
all 3217
imp 3218 4
s 2609
+ 3220 1
= 3221 46
imp 3222 4
all 3223
imp 3224 4
imp 3225 325
= 1053 2609
imp 3227 4
all 3228
imp 3229 4
= 1058 1712
= 122 3066
imp 3232 4
all 3233
imp 3234 4
+ 3071 46
= 17 3236
imp 3237 4
all 3238
imp 3239 4
imp 3240 4
imp 3235 3241
imp 3242 4
imp 3243 4
imp 3063 3244
imp 3245 4
imp 3246 4
imp 76 3247
imp 3248 4
imp 3249 4
all 3250
imp 3251 4
imp 3252 4
all 3253
imp 3254 4
imp 3255 1131
imp 3256 4
imp 3257 4
imp 3231 3258
imp 3259 4
imp 3260 4
all 3261
imp 3262 4
imp 3263 4
all 3264
imp 3265 4
imp 3266 4
all 3267
imp 3268 4
imp 3269 4
all 3270
imp 3271 4
imp 3230 3272
imp 3273 4
imp 3226 3274
imp 3275 4
imp 3276 1154
imp 3277 4
imp 3278 4
imp 2134 3279
imp 3280 4
imp 3281 4
all 3282
imp 3283 4
imp 3284 4
all 3285
imp 3286 4
imp 3287 534
imp 3288 4
imp 3289 4
imp 199 3290
imp 3291 4
imp 3292 4
all 3293
imp 3294 4
imp 3295 4
all 3296
imp 3297 4
imp 3219 3298
all 3299
imp 3300 4
imp 3215 3301
imp 3302 4
imp 3303 4
imp 165 3304
imp 3305 4
imp 3306 4
all 3307
imp 3308 4
imp 3309 4
all 3310
imp 3311 4
= 11 3202
imp 3313 4
all 3314
imp 3315 4
+ 3207 9
= 17 3317
imp 3318 4
all 3319
imp 3320 4
imp 3321 4
imp 3316 3322
imp 3323 4
imp 2254 3279
imp 3325 4
imp 3326 4
all 3327
imp 3328 4
imp 3329 4
all 3330
imp 3331 4
imp 3332 534
imp 3333 4
imp 3334 4
imp 199 3335
imp 3336 4
imp 3337 4
all 3338
imp 3339 4
imp 3340 4
all 3341
imp 3342 4
imp 3219 3343
all 3344
imp 3345 4
imp 3324 3346
imp 3347 4
imp 3348 4
imp 165 3349
imp 3350 4
imp 3351 4
all 3352
imp 3353 4
imp 3354 4
all 3355
imp 3356 4
* 78 20
+ 1 3358
= 0 3359
= 2 332
imp 3361 4
all 3362
imp 3363 4
= 1053 200
imp 3365 4
all 3366
imp 3367 4
= 1463 383
imp 3368 3369
+ 200 1
= 3371 46
imp 3372 4
all 3373
imp 3374 4
imp 3375 733
imp 3376 4
imp 3370 3377
imp 3378 4
+ 1067 1
= 3380 46
imp 3381 4
all 3382
imp 3383 4
imp 3384 294
= 1058 227
= 19 1891
imp 3387 4
all 3388
imp 3389 4
imp 3390 117
all 3391
all 3392
* 1901 0
s 3394
= 122 3395
imp 3396 4
all 3397
imp 3398 4
* 1 3395
+ 3400 46
= 17 3401
imp 3402 4
all 3403
imp 3404 4
imp 3405 4
imp 3399 3406
imp 3407 4
imp 3408 4
imp 3393 3409
imp 3410 4
imp 3411 4
imp 76 3412
imp 3413 4
imp 3414 4
all 3415
imp 3416 4
imp 3417 4
all 3418
imp 3419 4
imp 3420 1513
imp 3421 4
imp 3422 4
imp 3386 3423
imp 3424 4
imp 3425 4
all 3426
imp 3427 4
imp 3428 4
all 3429
imp 3430 4
imp 3431 4
all 3432
imp 3433 4
imp 3434 4
all 3435
imp 3436 4
imp 3368 3437
imp 3438 4
imp 3385 3439
imp 3440 4
= 3380 39
imp 3442 4
all 3443
imp 3444 4
imp 3445 295
= 1540 200
imp 3447 4
all 3448
imp 3449 4
= 1545 227
imp 3420 1579
imp 3452 4
imp 3453 4
imp 3451 3454
imp 3455 4
imp 3456 4
all 3457
imp 3458 4
imp 3459 4
all 3460
imp 3461 4
imp 3462 4
all 3463
imp 3464 4
imp 3465 4
all 3466
imp 3467 4
imp 3450 3468
imp 3469 4
imp 3446 3470
imp 3471 4
= 1670 385
imp 3473 4
imp 2191 3474
imp 3475 4
imp 3476 4
imp 3472 3477
imp 3478 4
imp 3479 4
imp 3441 3480
imp 3481 4
imp 3482 4
imp 3379 3483
imp 3484 4
imp 3485 4
all 3486
imp 3487 4
imp 3488 4
all 3489
imp 3490 4
imp 3491 4
all 3492
imp 3493 4
imp 3494 4
all 3495
imp 3496 4
imp 3364 3497
all 3498
imp 3499 4
imp 3360 3500
imp 3501 4
imp 3502 4
imp 3357 3503
imp 3504 4
imp 3505 4
imp 3312 3506
imp 3507 4
imp 3508 4
imp 3199 3509
imp 3510 4
imp 3511 4
all 3512
imp 3513 4
imp 3514 4
all 3515
imp 3516 4
imp 3517 4
all 3518
imp 3519 4
imp 3520 4
all 3521
imp 3522 4
imp 3523 4
all 3524
imp 3525 4
imp 3526 4
all 3527
imp 3528 4
imp 3529 4
all 3530
imp 3531 4
= 11 228
imp 3533 4
all 3534
imp 3535 4
imp 3536 647
all 3537
all 3538
all 3539
v n27
s 3541
= 19 3542
imp 3543 4
all 3544
imp 3545 4
imp 3546 117
all 3547
all 3548
s 338
* 3550 0
s 3551
= 672 3552
imp 3553 4
all 3554
imp 3555 4
* 1 3552
+ 3557 27
= 17 3558
imp 3559 4
all 3560
imp 3561 4
imp 3562 4
imp 3556 3563
imp 3564 4
imp 3565 4
imp 3549 3566
imp 3567 4
imp 3568 4
imp 76 3569
imp 3570 4
imp 3571 4
all 3572
imp 3573 4
imp 3574 4
all 3575
imp 3576 4
imp 3577 886
imp 3578 4
imp 3579 4
all 3580
imp 3581 4
imp 3582 4
all 3583
imp 3584 4
imp 3585 4
all 3586
imp 3587 4
imp 3588 4
all 3589
imp 3590 4
imp 3591 4
all 3592
imp 3593 4
imp 1890 3594
imp 2613 3595
all 3596
all 3597
imp 3577 949
imp 3599 4
imp 3600 4
all 3601
imp 3602 4
imp 3603 4
all 3604
imp 3605 4
imp 3606 4
all 3607
imp 3608 4
imp 3609 4
all 3610
imp 3611 4
imp 3612 4
all 3613
imp 3614 4
imp 670 3615
imp 2613 3616
all 3617
all 3618
= 19 335
imp 3620 4
all 3621
imp 3622 4
imp 3623 117
all 3624
all 3625
* 3220 0
s 3627
= 1979 3628
imp 3629 4
all 3630
imp 3631 4
* 1 3628
+ 3633 12
= 17 3634
imp 3635 4
all 3636
imp 3637 4
imp 3638 4
imp 3632 3639
imp 3640 4
imp 3641 4
imp 3626 3642
imp 3643 4
imp 3644 4
imp 76 3645
imp 3646 4
imp 3647 4
all 3648
imp 3649 4
imp 3650 4
all 3651
imp 3652 4
= 1007 228
imp 3654 4
all 3655
imp 3656 4
imp 3657 2075
all 3658
all 3659
all 3660
imp 3661 4
imp 3653 3662
imp 3663 4
imp 3664 4
imp 3619 3665
imp 3666 4
imp 3667 4
imp 3598 3668
imp 3669 4
imp 3670 4
imp 3540 3671
imp 3672 4
imp 3673 4
all 3674
imp 3675 4
imp 3676 4
all 3677
imp 3678 4
imp 3679 4
all 3680
imp 3681 4
imp 3682 4
all 3683
imp 3684 4
* 2403 0
s 3686
= 167 3687
imp 3688 4
all 3689
imp 3690 4
* 1 3687
+ 3692 39
= 17 3693
imp 3694 4
all 3695
imp 3696 4
imp 3697 4
imp 3691 3698
imp 3699 4
= 38 384
imp 3701 4
all 3702
imp 3703 4
+ 1720 1
= 3705 46
imp 3706 4
all 3707
imp 3708 4
imp 3709 325
= 1053 228
imp 3711 4
all 3712
imp 3713 4
= 1058 1901
= 122 3552
imp 3716 4
all 3717
imp 3718 4
+ 3557 46
= 17 3720
imp 3721 4
all 3722
imp 3723 4
imp 3724 4
imp 3719 3725
imp 3726 4
imp 3727 4
imp 3549 3728
imp 3729 4
imp 3730 4
imp 76 3731
imp 3732 4
imp 3733 4
all 3734
imp 3735 4
imp 3736 4
all 3737
imp 3738 4
imp 3739 1131
imp 3740 4
imp 3741 4
imp 3715 3742
imp 3743 4
imp 3744 4
all 3745
imp 3746 4
imp 3747 4
all 3748
imp 3749 4
imp 3750 4
all 3751
imp 3752 4
imp 3753 4
all 3754
imp 3755 4
imp 3714 3756
imp 3757 4
imp 3710 3758
imp 3759 4
imp 3760 1154
imp 3761 4
imp 3762 4
imp 2134 3763
imp 3764 4
imp 3765 4
all 3766
imp 3767 4
imp 3768 4
all 3769
imp 3770 4
imp 3771 534
imp 3772 4
imp 3773 4
imp 199 3774
imp 3775 4
imp 3776 4
all 3777
imp 3778 4
imp 3779 4
all 3780
imp 3781 4
imp 3704 3782
all 3783
imp 3784 4
imp 3700 3785
imp 3786 4
imp 3787 4
imp 165 3788
imp 3789 4
imp 3790 4
all 3791
imp 3792 4
imp 3793 4
all 3794
imp 3795 4
= 11 3687
imp 3797 4
all 3798
imp 3799 4
+ 3692 9
= 17 3801
imp 3802 4
all 3803
imp 3804 4
imp 3805 4
imp 3800 3806
imp 3807 4
imp 2254 3763
imp 3809 4
imp 3810 4
all 3811
imp 3812 4
imp 3813 4
all 3814
imp 3815 4
imp 3816 534
imp 3817 4
imp 3818 4
imp 199 3819
imp 3820 4
imp 3821 4
all 3822
imp 3823 4
imp 3824 4
all 3825
imp 3826 4
imp 3704 3827
all 3828
imp 3829 4
imp 3808 3830
imp 3831 4
imp 3832 4
imp 165 3833
imp 3834 4
imp 3835 4
all 3836
imp 3837 4
imp 3838 4
all 3839
imp 3840 4
* 265 20
+ 1 3842
= 0 3843
= 2 12
imp 3845 4
all 3846
imp 3847 4
= 1053 207
imp 3849 4
all 3850
imp 3851 4
= 1463 200
imp 3852 3853
+ 207 1
= 3855 46
imp 3856 4
all 3857
imp 3858 4
imp 3859 733
imp 3860 4
imp 3854 3861
imp 3862 4
+ 318 1
= 3864 46
imp 3865 4
all 3866
imp 3867 4
imp 3868 294
= 1058 334
= 19 337
imp 3871 4
all 3872
imp 3873 4
imp 3874 117
all 3875
all 3876
* 347 0
s 3878
= 122 3879
imp 3880 4
all 3881
imp 3882 4
* 1 3879
+ 3884 46
= 17 3885
imp 3886 4
all 3887
imp 3888 4
imp 3889 4
imp 3883 3890
imp 3891 4
imp 3892 4
imp 3877 3893
imp 3894 4
imp 3895 4
imp 76 3896
imp 3897 4
imp 3898 4
all 3899
imp 3900 4
imp 3901 4
all 3902
imp 3903 4
imp 3904 1513
imp 3905 4
imp 3906 4
imp 3870 3907
imp 3908 4
imp 3909 4
all 3910
imp 3911 4
imp 3912 4
all 3913
imp 3914 4
imp 3915 4
all 3916
imp 3917 4
imp 3918 4
all 3919
imp 3920 4
imp 3852 3921
imp 3922 4
imp 3869 3923
imp 3924 4
= 3864 39
imp 3926 4
all 3927
imp 3928 4
imp 3929 295
= 1540 207
imp 3931 4
all 3932
imp 3933 4
= 1545 334
imp 3904 1579
imp 3936 4
imp 3937 4
imp 3935 3938
imp 3939 4
imp 3940 4
all 3941
imp 3942 4
imp 3943 4
all 3944
imp 3945 4
imp 3946 4
all 3947
imp 3948 4
imp 3949 4
all 3950
imp 3951 4
imp 3934 3952
imp 3953 4
imp 3930 3954
imp 3955 4
= 1670 1068
imp 3957 4
imp 2722 3958
imp 3959 4
imp 3960 4
imp 3956 3961
imp 3962 4
imp 3963 4
imp 3925 3964
imp 3965 4
imp 3966 4
imp 3863 3967
imp 3968 4
imp 3969 4
all 3970
imp 3971 4
imp 3972 4
all 3973
imp 3974 4
imp 3975 4
all 3976
imp 3977 4
imp 3978 4
all 3979
imp 3980 4
imp 3848 3981
all 3982
imp 3983 4
imp 3844 3984
imp 3985 4
imp 3986 4
imp 3841 3987
imp 3988 4
imp 3989 4
imp 3796 3990
imp 3991 4
imp 3992 4
imp 3685 3993
imp 3994 4
imp 3995 4
all 3996
imp 3997 4
imp 3998 4
all 3999
imp 4000 4
imp 4001 4
all 4002
imp 4003 4
imp 4004 4
all 4005
imp 4006 4
imp 4007 4
all 4008
imp 4009 4
imp 4010 4
all 4011
imp 4012 4
imp 4013 4
all 4014
imp 4015 4
= 11 335
imp 4017 4
all 4018
imp 4019 4
imp 4020 647
all 4021
all 4022
all 4023
v n28
s 4025
= 19 4026
imp 4027 4
all 4028
imp 4029 4
imp 4030 117
all 4031
all 4032
s 3056
* 4034 0
s 4035
= 672 4036
imp 4037 4
all 4038
imp 4039 4
* 1 4036
+ 4041 27
= 17 4042
imp 4043 4
all 4044
imp 4045 4
imp 4046 4
imp 4040 4047
imp 4048 4
imp 4049 4
imp 4033 4050
imp 4051 4
imp 4052 4
imp 76 4053
imp 4054 4
imp 4055 4
all 4056
imp 4057 4
imp 4058 4
all 4059
imp 4060 4
imp 4061 886
imp 4062 4
imp 4063 4
all 4064
imp 4065 4
imp 4066 4
all 4067
imp 4068 4
imp 4069 4
all 4070
imp 4071 4
imp 4072 4
all 4073
imp 4074 4
imp 4075 4
all 4076
imp 4077 4
imp 1890 4078
imp 3137 4079
all 4080
all 4081
imp 4061 949
imp 4083 4
imp 4084 4
all 4085
imp 4086 4
imp 4087 4
all 4088
imp 4089 4
imp 4090 4
all 4091
imp 4092 4
imp 4093 4
all 4094
imp 4095 4
imp 4096 4
all 4097
imp 4098 4
imp 670 4099
imp 3137 4100
all 4101
all 4102
= 1979 1722
imp 4104 4
all 4105
imp 4106 4
+ 1727 12
= 17 4108
imp 4109 4
all 4110
imp 4111 4
imp 4112 4
imp 4107 4113
imp 4114 4
imp 4115 4
imp 1719 4116
imp 4117 4
imp 4118 4
imp 76 4119
imp 4120 4
imp 4121 4
all 4122
imp 4123 4
imp 4124 4
all 4125
imp 4126 4
= 1007 335
imp 4128 4
all 4129
imp 4130 4
imp 4131 2075
all 4132
all 4133
all 4134
imp 4135 4
imp 4127 4136
imp 4137 4
imp 4138 4
imp 4103 4139
imp 4140 4
imp 4141 4
imp 4082 4142
imp 4143 4
imp 4144 4
imp 4024 4145
imp 4146 4
imp 4147 4
all 4148
imp 4149 4
imp 4150 4
all 4151
imp 4152 4
imp 4153 4
all 4154
imp 4155 4
imp 4156 4
all 4157
imp 4158 4
= 167 1982
imp 4160 4
all 4161
imp 4162 4
+ 1987 39
= 17 4164
imp 4165 4
all 4166
imp 4167 4
imp 4168 4
imp 4163 4169
imp 4170 4
= 38 1067
imp 4172 4
all 4173
imp 4174 4
+ 2422 1
= 4176 46
imp 4177 4
all 4178
imp 4179 4
imp 4180 325
= 1053 335
imp 4182 4
all 4183
imp 4184 4
= 1058 347
= 122 4036
imp 4187 4
all 4188
imp 4189 4
+ 4041 46
= 17 4191
imp 4192 4
all 4193
imp 4194 4
imp 4195 4
imp 4190 4196
imp 4197 4
imp 4198 4
imp 4033 4199
imp 4200 4
imp 4201 4
imp 76 4202
imp 4203 4
imp 4204 4
all 4205
imp 4206 4
imp 4207 4
all 4208
imp 4209 4
imp 4210 1131
imp 4211 4
imp 4212 4
imp 4186 4213
imp 4214 4
imp 4215 4
all 4216
imp 4217 4
imp 4218 4
all 4219
imp 4220 4
imp 4221 4
all 4222
imp 4223 4
imp 4224 4
all 4225
imp 4226 4
imp 4185 4227
imp 4228 4
imp 4181 4229
imp 4230 4
imp 4231 1154
imp 4232 4
imp 4233 4
imp 2134 4234
imp 4235 4
imp 4236 4
all 4237
imp 4238 4
imp 4239 4
all 4240
imp 4241 4
imp 4242 534
imp 4243 4
imp 4244 4
imp 199 4245
imp 4246 4
imp 4247 4
all 4248
imp 4249 4
imp 4250 4
all 4251
imp 4252 4
imp 4175 4253
all 4254
imp 4255 4
imp 4171 4256
imp 4257 4
imp 4258 4
imp 165 4259
imp 4260 4
imp 4261 4
all 4262
imp 4263 4
imp 4264 4
all 4265
imp 4266 4
= 11 1982
imp 4268 4
all 4269
imp 4270 4
+ 1987 9
= 17 4272
imp 4273 4
all 4274
imp 4275 4
imp 4276 4
imp 4271 4277
imp 4278 4
imp 2254 4234
imp 4280 4
imp 4281 4
all 4282
imp 4283 4
imp 4284 4
all 4285
imp 4286 4
imp 4287 534
imp 4288 4
imp 4289 4
imp 199 4290
imp 4291 4
imp 4292 4
all 4293
imp 4294 4
imp 4295 4
all 4296
imp 4297 4
imp 4175 4298
all 4299
imp 4300 4
imp 4279 4301
imp 4302 4
imp 4303 4
imp 165 4304
imp 4305 4
imp 4306 4
all 4307
imp 4308 4
imp 4309 4
all 4310
imp 4311 4
* 979 20
+ 1 4313
= 0 4314
= 2 572
imp 4316 4
all 4317
imp 4318 4
= 1053 1037
imp 4320 4
all 4321
imp 4322 4
= 1463 207
imp 4323 4324
+ 1037 1
= 4326 46
imp 4327 4
all 4328
imp 4329 4
imp 4330 733
imp 4331 4
imp 4325 4332
imp 4333 4
+ 2609 1
= 4335 46
imp 4336 4
all 4337
imp 4338 4
imp 4339 294
= 1058 217
= 19 3055
imp 4342 4
all 4343
imp 4344 4
imp 4345 117
all 4346
all 4347
* 1892 0
s 4349
= 122 4350
imp 4351 4
all 4352
imp 4353 4
* 1 4350
+ 4355 46
= 17 4356
imp 4357 4
all 4358
imp 4359 4
imp 4360 4
imp 4354 4361
imp 4362 4
imp 4363 4
imp 4348 4364
imp 4365 4
imp 4366 4
imp 76 4367
imp 4368 4
imp 4369 4
all 4370
imp 4371 4
imp 4372 4
all 4373
imp 4374 4
imp 4375 1513
imp 4376 4
imp 4377 4
imp 4341 4378
imp 4379 4
imp 4380 4
all 4381
imp 4382 4
imp 4383 4
all 4384
imp 4385 4
imp 4386 4
all 4387
imp 4388 4
imp 4389 4
all 4390
imp 4391 4
imp 4323 4392
imp 4393 4
imp 4340 4394
imp 4395 4
= 4335 39
imp 4397 4
all 4398
imp 4399 4
imp 4400 295
= 1540 1037
imp 4402 4
all 4403
imp 4404 4
= 1545 217
imp 4375 1579
imp 4407 4
imp 4408 4
imp 4406 4409
imp 4410 4
imp 4411 4
all 4412
imp 4413 4
imp 4414 4
all 4415
imp 4416 4
imp 4417 4
all 4418
imp 4419 4
imp 4420 4
all 4421
imp 4422 4
imp 4405 4423
imp 4424 4
imp 4401 4425
imp 4426 4
* 318 0
= 1670 4428
imp 4429 4
imp 3276 4430
imp 4431 4
imp 4432 4
imp 4427 4433
imp 4434 4
imp 4435 4
imp 4396 4436
imp 4437 4
imp 4438 4
imp 4334 4439
imp 4440 4
imp 4441 4
all 4442
imp 4443 4
imp 4444 4
all 4445
imp 4446 4
imp 4447 4
all 4448
imp 4449 4
imp 4450 4
all 4451
imp 4452 4
imp 4319 4453
all 4454
imp 4455 4
imp 4315 4456
imp 4457 4
imp 4458 4
imp 4312 4459
imp 4460 4
imp 4461 4
imp 4267 4462
imp 4463 4
imp 4464 4
imp 4159 4465
imp 4466 4
imp 4467 4
all 4468
imp 4469 4
imp 4470 4
all 4471
imp 4472 4
imp 4473 4
all 4474
imp 4475 4
imp 4476 4
all 4477
imp 4478 4
imp 4479 4
all 4480
imp 4481 4
imp 4482 4
all 4483
imp 4484 4
imp 4485 4
all 4486
imp 4487 4
= 11 707
imp 4489 4
all 4490
imp 4491 4
+ 712 9
= 17 4493
imp 4494 4
all 4495
imp 4496 4
imp 4497 4
imp 4492 4498
imp 4499 4
= 38 78
imp 4501 4
all 4502
imp 4503 4
imp 2470 1154
imp 4505 4
imp 4506 4
imp 1330 4507
imp 4508 4
imp 4509 4
all 4510
imp 4511 4
imp 4512 4
all 4513
imp 4514 4
imp 4515 534
imp 4516 4
imp 4517 4
imp 199 4518
imp 4519 4
imp 4520 4
all 4521
imp 4522 4
imp 4523 4
all 4524
imp 4525 4
imp 4504 4526
all 4527
imp 4528 4
imp 4500 4529
imp 4530 4
imp 4531 4
imp 165 4532
imp 4533 4
imp 4534 4
all 4535
imp 4536 4
imp 4537 4
all 4538
imp 4539 4
imp 4540 4
all 4541
imp 2985 1154
imp 4543 4
imp 4544 4
imp 2134 4545
imp 4546 4
imp 4547 4
all 4548
imp 4549 4
imp 4550 4
all 4551
imp 4552 4
imp 4553 534
imp 4554 4
imp 4555 4
imp 199 4556
imp 4557 4
imp 4558 4
all 4559
imp 4560 4
imp 4561 4
all 4562
imp 4563 4
imp 742 4564
all 4565
imp 4566 4
imp 1315 4567
imp 4568 4
imp 4569 4
imp 165 4570
imp 4571 4
imp 4572 4
all 4573
imp 4574 4
imp 4575 4
all 4576
imp 4577 4
imp 4578 4
all 4579
imp 4580 4
imp 742 1409
all 4582
imp 4583 4
imp 1315 4584
imp 4585 4
imp 4586 4
imp 165 4587
imp 4588 4
imp 4589 4
all 4590
imp 4591 4
imp 4592 4
all 4593
imp 4594 4
imp 4595 4
all 4596
imp 4597 4
all 4598
= 383 1323
imp 4600 4
all 4601
imp 4602 4
imp 4603 4
imp 1321 4604
imp 4605 4
imp 4606 1157
imp 4607 4
imp 4608 4
all 4609
imp 4610 4
imp 4611 4
all 4612
imp 4613 4
imp 4614 534
imp 4615 4
imp 4616 4
imp 199 4617
imp 4618 4
imp 4619 4
all 4620
imp 4621 4
imp 4622 4
all 4623
imp 4624 4
imp 742 4625
all 4626
imp 4627 4
imp 1315 4628
imp 4629 4
imp 4630 4
imp 165 4631
imp 4632 4
imp 4633 4
all 4634
imp 4635 4
imp 4636 4
all 4637
imp 4638 4
imp 4639 4
all 4640
imp 4641 4
all 4642
all 4643
mp 1370 1861 1861
spec 1369 9 4645
spec 4644 17 4646
spec 4599 121 4647
spec 4581 121 4648
= 11 1712
imp 4650 4
all 4651
imp 4652 4
imp 4653 647
all 4654
all 4655
all 4656
v n29
s 4658
= 19 4659
imp 4660 4
all 4661
imp 4662 4
imp 4663 117
all 4664
all 4665
s 3542
* 4667 0
s 4668
= 672 4669
imp 4670 4
all 4671
imp 4672 4
* 1 4669
+ 4674 27
= 17 4675
imp 4676 4
all 4677
imp 4678 4
imp 4679 4
imp 4673 4680
imp 4681 4
imp 4682 4
imp 4666 4683
imp 4684 4
imp 4685 4
imp 76 4686
imp 4687 4
imp 4688 4
all 4689
imp 4690 4
imp 4691 4
all 4692
imp 4693 4
imp 4694 886
imp 4695 4
imp 4696 4
all 4697
imp 4698 4
imp 4699 4
all 4700
imp 4701 4
imp 4702 4
all 4703
imp 4704 4
imp 4705 4
all 4706
imp 4707 4
imp 4708 4
all 4709
imp 4710 4
imp 1890 4711
imp 3623 4712
all 4713
all 4714
imp 4694 949
imp 4716 4
imp 4717 4
all 4718
imp 4719 4
imp 4720 4
all 4721
imp 4722 4
imp 4723 4
all 4724
imp 4725 4
imp 4726 4
all 4727
imp 4728 4
imp 4729 4
all 4730
imp 4731 4
imp 670 4732
imp 3623 4733
all 4734
all 4735
= 1979 2424
imp 4737 4
all 4738
imp 4739 4
+ 2429 12
= 17 4741
imp 4742 4
all 4743
imp 4744 4
imp 4745 4
imp 4740 4746
imp 4747 4
imp 4748 4
imp 2421 4749
imp 4750 4
imp 4751 4
imp 76 4752
imp 4753 4
imp 4754 4
all 4755
imp 4756 4
imp 4757 4
all 4758
imp 4759 4
= 1007 1712
imp 4761 4
all 4762
imp 4763 4
imp 4764 2075
all 4765
all 4766
all 4767
imp 4768 4
imp 4760 4769
imp 4770 4
imp 4771 4
imp 4736 4772
imp 4773 4
imp 4774 4
imp 4715 4775
imp 4776 4
imp 4777 4
imp 4657 4778
imp 4779 4
imp 4780 4
all 4781
imp 4782 4
imp 4783 4
all 4784
imp 4785 4
imp 4786 4
all 4787
imp 4788 4
imp 4789 4
all 4790
imp 4791 4
= 167 2618
imp 4793 4
all 4794
imp 4795 4
+ 2623 39
= 17 4797
imp 4798 4
all 4799
imp 4800 4
imp 4801 4
imp 4796 4802
imp 4803 4
= 38 318
imp 4805 4
all 4806
imp 4807 4
+ 2937 1
= 4809 46
imp 4810 4
all 4811
imp 4812 4
imp 4813 325
= 1053 1712
imp 4815 4
all 4816
imp 4817 4
= 1058 1892
= 122 4669
imp 4820 4
all 4821
imp 4822 4
+ 4674 46
= 17 4824
imp 4825 4
all 4826
imp 4827 4
imp 4828 4
imp 4823 4829
imp 4830 4
imp 4831 4
imp 4666 4832
imp 4833 4
imp 4834 4
imp 76 4835
imp 4836 4
imp 4837 4
all 4838
imp 4839 4
imp 4840 4
all 4841
imp 4842 4
imp 4843 1131
imp 4844 4
imp 4845 4
imp 4819 4846
imp 4847 4
imp 4848 4
all 4849
imp 4850 4
imp 4851 4
all 4852
imp 4853 4
imp 4854 4
all 4855
imp 4856 4
imp 4857 4
all 4858
imp 4859 4
imp 4818 4860
imp 4861 4
imp 4814 4862
imp 4863 4
imp 4864 1154
imp 4865 4
imp 4866 4
imp 2134 4867
imp 4868 4
imp 4869 4
all 4870
imp 4871 4
imp 4872 4
all 4873
imp 4874 4
imp 4875 534
imp 4876 4
imp 4877 4
imp 199 4878
imp 4879 4
imp 4880 4
all 4881
imp 4882 4
imp 4883 4
all 4884
imp 4885 4
imp 4808 4886
all 4887
imp 4888 4
imp 4804 4889
imp 4890 4
imp 4891 4
imp 165 4892
imp 4893 4
imp 4894 4
all 4895
imp 4896 4
imp 4897 4
all 4898
imp 4899 4
= 11 2618
imp 4901 4
all 4902
imp 4903 4
+ 2623 9
= 17 4905
imp 4906 4
all 4907
imp 4908 4
imp 4909 4
imp 4904 4910
imp 4911 4
imp 2254 4867
imp 4913 4
imp 4914 4
all 4915
imp 4916 4
imp 4917 4
all 4918
imp 4919 4
imp 4920 534
imp 4921 4
imp 4922 4
imp 199 4923
imp 4924 4
imp 4925 4
all 4926
imp 4927 4
imp 4928 4
all 4929
imp 4930 4
imp 4808 4931
all 4932
imp 4933 4
imp 4912 4934
imp 4935 4
imp 4936 4
imp 165 4937
imp 4938 4
imp 4939 4
all 4940
imp 4941 4
imp 4942 4
all 4943
imp 4944 4
* 256 20
+ 1 4946
= 0 4947
= 2 383
imp 4949 4
all 4950
imp 4951 4
= 1053 227
imp 4953 4
all 4954
imp 4955 4
= 1463 1037
imp 4956 4957
+ 227 1
= 4959 46
imp 4960 4
all 4961
imp 4962 4
imp 4963 733
imp 4964 4
imp 4958 4965
imp 4966 4
+ 228 1
= 4968 46
imp 4969 4
all 4970
imp 4971 4
imp 4972 294
= 1058 1900
= 19 3541
imp 4975 4
all 4976
imp 4977 4
imp 4978 117
all 4979
all 4980
* 338 0
s 4982
= 122 4983
imp 4984 4
all 4985
imp 4986 4
* 1 4983
+ 4988 46
= 17 4989
imp 4990 4
all 4991
imp 4992 4
imp 4993 4
imp 4987 4994
imp 4995 4
imp 4996 4
imp 4981 4997
imp 4998 4
imp 4999 4
imp 76 5000
imp 5001 4
imp 5002 4
all 5003
imp 5004 4
imp 5005 4
all 5006
imp 5007 4
imp 5008 1513
imp 5009 4
imp 5010 4
imp 4974 5011
imp 5012 4
imp 5013 4
all 5014
imp 5015 4
imp 5016 4
all 5017
imp 5018 4
imp 5019 4
all 5020
imp 5021 4
imp 5022 4
all 5023
imp 5024 4
imp 4956 5025
imp 5026 4
imp 4973 5027
imp 5028 4
= 4968 39
imp 5030 4
all 5031
imp 5032 4
imp 5033 295
= 1540 227
imp 5035 4
all 5036
imp 5037 4
= 1545 1900
imp 5008 1579
imp 5040 4
imp 5041 4
imp 5039 5042
imp 5043 4
imp 5044 4
all 5045
imp 5046 4
imp 5047 4
all 5048
imp 5049 4
imp 5050 4
all 5051
imp 5052 4
imp 5053 4
all 5054
imp 5055 4
imp 5038 5056
imp 5057 4
imp 5034 5058
imp 5059 4
* 2609 0
= 1670 5061
imp 5062 4
imp 3760 5063
imp 5064 4
imp 5065 4
imp 5060 5066
imp 5067 4
imp 5068 4
imp 5029 5069
imp 5070 4
imp 5071 4
imp 4967 5072
imp 5073 4
imp 5074 4
all 5075
imp 5076 4
imp 5077 4
all 5078
imp 5079 4
imp 5080 4
all 5081
imp 5082 4
imp 5083 4
all 5084
imp 5085 4
imp 4952 5086
all 5087
imp 5088 4
imp 4948 5089
imp 5090 4
imp 5091 4
imp 4945 5092
imp 5093 4
imp 5094 4
imp 4900 5095
imp 5096 4
imp 5097 4
imp 4792 5098
imp 5099 4
imp 5100 4
all 5101
imp 5102 4
imp 5103 4
all 5104
imp 5105 4
imp 5106 4
all 5107
imp 5108 4
imp 5109 4
all 5110
imp 5111 4
imp 5112 4
all 5113
imp 5114 4
imp 5115 4
all 5116
imp 5117 4
imp 5118 4
all 5119
imp 5120 4
s 78
* 5122 0
s 5123
= 11 5124
imp 5125 4
all 5126
imp 5127 4
* 1 5124
+ 5129 9
= 17 5130
imp 5131 4
all 5132
imp 5133 4
imp 5134 4
imp 5128 5135
imp 5136 4
= 38 265
imp 5138 4
all 5139
imp 5140 4
imp 2254 4545
imp 5142 4
imp 5143 4
all 5144
imp 5145 4
imp 5146 4
all 5147
imp 5148 4
imp 5149 534
imp 5150 4
imp 5151 4
imp 199 5152
imp 5153 4
imp 5154 4
all 5155
imp 5156 4
imp 5157 4
all 5158
imp 5159 4
imp 5141 5160
all 5161
imp 5162 4
imp 5137 5163
imp 5164 4
imp 5165 4
imp 165 5166
imp 5167 4
imp 5168 4
all 5169
imp 5170 4
imp 5171 4
all 5172
imp 5173 4
imp 5174 4
all 5175
imp 1330 2194
imp 5177 4
imp 5178 4
all 5179
imp 5180 4
imp 5181 4
all 5182
imp 5183 4
imp 5184 534
imp 5185 4
imp 5186 4
imp 199 5187
imp 5188 4
imp 5189 4
all 5190
imp 5191 4
imp 5192 4
all 5193
imp 5194 4
imp 742 5195
all 5196
imp 5197 4
imp 1315 5198
imp 5199 4
imp 5200 4
imp 165 5201
imp 5202 4
imp 5203 4
all 5204
imp 5205 4
imp 5206 4
all 5207
imp 5208 4
imp 5209 4
all 5210
imp 5211 4
imp 2134 1157
imp 5213 4
imp 5214 4
all 5215
imp 5216 4
imp 5217 4
all 5218
imp 5219 4
imp 5220 534
imp 5221 4
imp 5222 4
imp 199 5223
imp 5224 4
imp 5225 4
all 5226
imp 5227 4
imp 5228 4
all 5229
imp 5230 4
imp 742 5231
all 5232
imp 5233 4
imp 1315 5234
imp 5235 4
imp 5236 4
imp 165 5237
imp 5238 4
imp 5239 4
all 5240
imp 5241 4
imp 5242 4
all 5243
imp 5244 4
imp 5245 4
all 5246
imp 5247 4
all 5248
= 572 1323
imp 5250 4
all 5251
imp 5252 4
imp 5253 4
imp 1321 5254
imp 5255 4
imp 5256 1157
imp 5257 4
imp 5258 4
all 5259
imp 5260 4
imp 5261 4
all 5262
imp 5263 4
imp 5264 534
imp 5265 4
imp 5266 4
imp 199 5267
imp 5268 4
imp 5269 4
all 5270
imp 5271 4
imp 5272 4
all 5273
imp 5274 4
imp 742 5275
all 5276
imp 5277 4
imp 1315 5278
imp 5279 4
imp 5280 4
imp 165 5281
imp 5282 4
imp 5283 4
all 5284
imp 5285 4
imp 5286 4
all 5287
imp 5288 4
imp 5289 4
all 5290
imp 5291 4
all 5292
all 5293
spec 1369 17 4645
spec 5294 0 5295
spec 5249 225 5296
spec 5212 225 5297
= 11 1901
imp 5299 4
all 5300
imp 5301 4
imp 5302 647
all 5303
all 5304
all 5305
v n30
s 5307
= 19 5308
imp 5309 4
all 5310
imp 5311 4
imp 5312 117
all 5313
all 5314
s 4026
* 5316 0
s 5317
= 672 5318
imp 5319 4
all 5320
imp 5321 4
* 1 5318
+ 5323 27
= 17 5324
imp 5325 4
all 5326
imp 5327 4
imp 5328 4
imp 5322 5329
imp 5330 4
imp 5331 4
imp 5315 5332
imp 5333 4
imp 5334 4
imp 76 5335
imp 5336 4
imp 5337 4
all 5338
imp 5339 4
imp 5340 4
all 5341
imp 5342 4
imp 5343 886
imp 5344 4
imp 5345 4
all 5346
imp 5347 4
imp 5348 4
all 5349
imp 5350 4
imp 5351 4
all 5352
imp 5353 4
imp 5354 4
all 5355
imp 5356 4
imp 5357 4
all 5358
imp 5359 4
imp 1890 5360
imp 1716 5361
all 5362
all 5363
imp 5343 949
imp 5365 4
imp 5366 4
all 5367
imp 5368 4
imp 5369 4
all 5370
imp 5371 4
imp 5372 4
all 5373
imp 5374 4
imp 5375 4
all 5376
imp 5377 4
imp 5378 4
all 5379
imp 5380 4
imp 670 5381
imp 1716 5382
all 5383
all 5384
= 1979 2939
imp 5386 4
all 5387
imp 5388 4
+ 2944 12
= 17 5390
imp 5391 4
all 5392
imp 5393 4
imp 5394 4
imp 5389 5395
imp 5396 4
imp 5397 4
imp 2936 5398
imp 5399 4
imp 5400 4
imp 76 5401
imp 5402 4
imp 5403 4
all 5404
imp 5405 4
imp 5406 4
all 5407
imp 5408 4
= 1007 1901
imp 5410 4
all 5411
imp 5412 4
imp 5413 2075
all 5414
all 5415
all 5416
imp 5417 4
imp 5409 5418
imp 5419 4
imp 5420 4
imp 5385 5421
imp 5422 4
imp 5423 4
imp 5364 5424
imp 5425 4
imp 5426 4
imp 5306 5427
imp 5428 4
imp 5429 4
all 5430
imp 5431 4
imp 5432 4
all 5433
imp 5434 4
imp 5435 4
all 5436
imp 5437 4
imp 5438 4
all 5439
imp 5440 4
= 167 3142
imp 5442 4
all 5443
imp 5444 4
+ 3147 39
= 17 5446
imp 5447 4
all 5448
imp 5449 4
imp 5450 4
imp 5445 5451
imp 5452 4
= 38 2609
imp 5454 4
all 5455
imp 5456 4
+ 1902 1
= 5458 46
imp 5459 4
all 5460
imp 5461 4
imp 5462 325
= 1053 1901
imp 5464 4
all 5465
imp 5466 4
= 1058 338
= 122 5318
imp 5469 4
all 5470
imp 5471 4
+ 5323 46
= 17 5473
imp 5474 4
all 5475
imp 5476 4
imp 5477 4
imp 5472 5478
imp 5479 4
imp 5480 4
imp 5315 5481
imp 5482 4
imp 5483 4
imp 76 5484
imp 5485 4
imp 5486 4
all 5487
imp 5488 4
imp 5489 4
all 5490
imp 5491 4
imp 5492 1131
imp 5493 4
imp 5494 4
imp 5468 5495
imp 5496 4
imp 5497 4
all 5498
imp 5499 4
imp 5500 4
all 5501
imp 5502 4
imp 5503 4
all 5504
imp 5505 4
imp 5506 4
all 5507
imp 5508 4
imp 5467 5509
imp 5510 4
imp 5463 5511
imp 5512 4
imp 5513 1154
imp 5514 4
imp 5515 4
imp 2134 5516
imp 5517 4
imp 5518 4
all 5519
imp 5520 4
imp 5521 4
all 5522
imp 5523 4
imp 5524 534
imp 5525 4
imp 5526 4
imp 199 5527
imp 5528 4
imp 5529 4
all 5530
imp 5531 4
imp 5532 4
all 5533
imp 5534 4
imp 5457 5535
all 5536
imp 5537 4
imp 5453 5538
imp 5539 4
imp 5540 4
imp 165 5541
imp 5542 4
imp 5543 4
all 5544
imp 5545 4
imp 5546 4
all 5547
imp 5548 4
= 11 3142
imp 5550 4
all 5551
imp 5552 4
+ 3147 9
= 17 5554
imp 5555 4
all 5556
imp 5557 4
imp 5558 4
imp 5553 5559
imp 5560 4
imp 2254 5516
imp 5562 4
imp 5563 4
all 5564
imp 5565 4
imp 5566 4
all 5567
imp 5568 4
imp 5569 534
imp 5570 4
imp 5571 4
imp 199 5572
imp 5573 4
imp 5574 4
all 5575
imp 5576 4
imp 5577 4
all 5578
imp 5579 4
imp 5457 5580
all 5581
imp 5582 4
imp 5561 5583
imp 5584 4
imp 5585 4
imp 165 5586
imp 5587 4
imp 5588 4
all 5589
imp 5590 4
imp 5591 4
all 5592
imp 5593 4
* 1613 20
+ 1 5595
= 0 5596
= 2 200
imp 5598 4
all 5599
imp 5600 4
= 1053 334
imp 5602 4
all 5603
imp 5604 4
= 1463 227
imp 5605 5606
+ 334 1
= 5608 46
imp 5609 4
all 5610
imp 5611 4
imp 5612 733
imp 5613 4
imp 5607 5614
imp 5615 4
+ 335 1
= 5617 46
imp 5618 4
all 5619
imp 5620 4
imp 5621 294
= 1058 346
= 19 4025
imp 5624 4
all 5625
imp 5626 4
imp 5627 117
all 5628
all 5629
* 3056 0
s 5631
= 122 5632
imp 5633 4
all 5634
imp 5635 4
* 1 5632
+ 5637 46
= 17 5638
imp 5639 4
all 5640
imp 5641 4
imp 5642 4
imp 5636 5643
imp 5644 4
imp 5645 4
imp 5630 5646
imp 5647 4
imp 5648 4
imp 76 5649
imp 5650 4
imp 5651 4
all 5652
imp 5653 4
imp 5654 4
all 5655
imp 5656 4
imp 5657 1513
imp 5658 4
imp 5659 4
imp 5623 5660
imp 5661 4
imp 5662 4
all 5663
imp 5664 4
imp 5665 4
all 5666
imp 5667 4
imp 5668 4
all 5669
imp 5670 4
imp 5671 4
all 5672
imp 5673 4
imp 5605 5674
imp 5675 4
imp 5622 5676
imp 5677 4
= 5617 39
imp 5679 4
all 5680
imp 5681 4
imp 5682 295
= 1540 334
imp 5684 4
all 5685
imp 5686 4
= 1545 346
imp 5657 1579
imp 5689 4
imp 5690 4
imp 5688 5691
imp 5692 4
imp 5693 4
all 5694
imp 5695 4
imp 5696 4
all 5697
imp 5698 4
imp 5699 4
all 5700
imp 5701 4
imp 5702 4
all 5703
imp 5704 4
imp 5687 5705
imp 5706 4
imp 5683 5707
imp 5708 4
= 1670 229
imp 5710 4
imp 4231 5711
imp 5712 4
imp 5713 4
imp 5709 5714
imp 5715 4
imp 5716 4
imp 5678 5717
imp 5718 4
imp 5719 4
imp 5616 5720
imp 5721 4
imp 5722 4
all 5723
imp 5724 4
imp 5725 4
all 5726
imp 5727 4
imp 5728 4
all 5729
imp 5730 4
imp 5731 4
all 5732
imp 5733 4
imp 5601 5734
all 5735
imp 5736 4
imp 5597 5737
imp 5738 4
imp 5739 4
imp 5594 5740
imp 5741 4
imp 5742 4
imp 5549 5743
imp 5744 4
imp 5745 4
imp 5441 5746
imp 5747 4
imp 5748 4
all 5749
imp 5750 4
imp 5751 4
all 5752
imp 5753 4
imp 5754 4
all 5755
imp 5756 4
imp 5757 4
all 5758
imp 5759 4
imp 5760 4
all 5761
imp 5762 4
imp 5763 4
all 5764
imp 5765 4
imp 5766 4
all 5767
imp 5768 4
= 4968 2424
imp 5770 4
all 5771
imp 5772 4
+ 2429 227
= 17 5774
imp 5775 4
all 5776
imp 5777 4
imp 5778 4
imp 5773 5779
imp 5780 4
imp 5781 4
imp 2421 5782
imp 5783 4
imp 5784 4
imp 76 5785
imp 5786 4
imp 5787 4
all 5788
imp 5789 4
imp 5790 4
all 5791
imp 5792 4
* 17 227
+ 1 5794
= 0 5795
imp 2070 5796
imp 2059 5797
imp 4764 5798
all 5799
all 5800
all 5801
imp 5802 4
imp 5793 5803
imp 5804 4
imp 5805 4
imp 4736 5806
imp 5807 4
imp 5808 4
imp 4715 5809
imp 5810 4
imp 5811 4
imp 4657 5812
imp 5813 4
imp 5814 4
all 5815
imp 5816 4
imp 5817 4
all 5818
imp 5819 4
imp 5820 4
all 5821
imp 5822 4
imp 5823 4
all 5824
imp 5825 4
* 256 332
+ 1 5827
= 0 5828
imp 5829 5089
imp 5830 4
imp 5831 4
imp 4945 5832
imp 5833 4
imp 5834 4
imp 4900 5835
imp 5836 4
imp 5837 4
imp 5826 5838
imp 5839 4
imp 5840 4
all 5841
imp 5842 4
imp 5843 4
all 5844
imp 5845 4
imp 5846 4
all 5847
imp 5848 4
imp 5849 4
all 5850
imp 5851 4
imp 5852 4
all 5853
imp 5854 4
imp 5855 4
all 5856
imp 5857 4
spec 5767 20 1861
= 207 1883
imp 5860 4
all 5861
imp 5862 4
imp 5863 4
imp 1881 5864
imp 5865 4
imp 5866 4078
imp 3137 5867
all 5868
all 5869
= 4335 1722
imp 5871 4
all 5872
imp 5873 4
+ 1727 1037
= 17 5875
imp 5876 4
all 5877
imp 5878 4
imp 5879 4
imp 5874 5880
imp 5881 4
imp 5882 4
imp 1719 5883
imp 5884 4
imp 5885 4
imp 76 5886
imp 5887 4
imp 5888 4
all 5889
imp 5890 4
imp 5891 4
all 5892
imp 5893 4
= 337 2019
imp 5895 4
all 5896
imp 5897 4
imp 5898 4
imp 2017 5899
imp 5900 4
imp 5901 1157
imp 5902 4
imp 5903 4
all 5904
imp 5905 4
imp 5906 4
all 5907
imp 5908 4
imp 5909 534
imp 5910 4
imp 5911 4
imp 199 5912
imp 5913 4
imp 5914 4
all 5915
imp 5916 4
imp 5917 4
all 5918
imp 5919 4
imp 1030 5920
all 5921
imp 5922 4
imp 1026 5923
imp 5924 4
imp 5925 4
imp 165 5926
imp 5927 4
imp 5928 4
all 5929
imp 5930 4
imp 5931 4
all 5932
imp 5933 4
* 17 1037
+ 1 5935
= 0 5936
imp 2070 5937
imp 5934 5938
imp 4131 5939
all 5940
all 5941
all 5942
imp 5943 4
imp 5894 5944
imp 5945 4
imp 5946 4
imp 4103 5947
imp 5948 4
imp 5949 4
imp 5870 5950
imp 5951 4
imp 5952 4
imp 4024 5953
imp 5954 4
imp 5955 4
all 5956
imp 5957 4
imp 5958 4
all 5959
imp 5960 4
imp 5961 4
all 5962
imp 5963 4
imp 5964 4
all 5965
imp 5966 4
= 1037 2127
imp 5968 4
all 5969
imp 5970 4
imp 5971 4
imp 2125 5972
imp 5973 4
imp 5974 4234
imp 5975 4
imp 5976 4
all 5977
imp 5978 4
imp 5979 4
all 5980
imp 5981 4
imp 5982 534
imp 5983 4
imp 5984 4
imp 199 5985
imp 5986 4
imp 5987 4
all 5988
imp 5989 4
imp 5990 4
all 5991
imp 5992 4
imp 4175 5993
all 5994
imp 5995 4
imp 4171 5996
imp 5997 4
imp 5998 4
imp 165 5999
imp 6000 4
imp 6001 4
all 6002
imp 6003 4
imp 6004 4
all 6005
imp 6006 4
* 979 264
+ 1 6008
= 0 6009
imp 6010 4456
imp 6011 4
imp 6012 4
imp 4312 6013
imp 6014 4
imp 6015 4
imp 6007 6016
imp 6017 4
imp 6018 4
imp 5967 6019
imp 6020 4
imp 6021 4
all 6022
imp 6023 4
imp 6024 4
all 6025
imp 6026 4
imp 6027 4
all 6028
imp 6029 4
imp 6030 4
all 6031
imp 6032 4
imp 6033 4
all 6034
imp 6035 4
spec 5856 46 1861
* 18 383
s 6038
= 38 6039
imp 6040 4
all 6041
imp 6042 4
* 1 6039
+ 6044 0
= 200 6045
imp 6046 4
all 6047
imp 6048 4
imp 6049 4
imp 6043 6050
imp 6051 4
imp 6052 3594
imp 2613 6053
all 6054
all 6055
= 3864 3628
imp 6057 4
all 6058
imp 6059 4
+ 3633 207
= 17 6061
imp 6062 4
all 6063
imp 6064 4
imp 6065 4
imp 6060 6066
imp 6067 4
imp 6068 4
imp 3626 6069
imp 6070 4
imp 6071 4
imp 76 6072
imp 6073 4
imp 6074 4
all 6075
imp 6076 4
imp 6077 4
all 6078
imp 6079 4
* 121 346
s 6081
= 19 6082
imp 6083 4
all 6084
imp 6085 4
* 1 6082
+ 6087 17
= 1891 6088
imp 6089 4
all 6090
imp 6091 4
imp 6092 4
imp 6086 6093
imp 6094 4
imp 6095 1157
imp 6096 4
imp 6097 4
all 6098
imp 6099 4
imp 6100 4
all 6101
imp 6102 4
imp 6103 534
imp 6104 4
imp 6105 4
imp 199 6106
imp 6107 4
imp 6108 4
all 6109
imp 6110 4
imp 6111 4
all 6112
imp 6113 4
imp 1030 6114
all 6115
imp 6116 4
imp 1026 6117
imp 6118 4
imp 6119 4
imp 165 6120
imp 6121 4
imp 6122 4
all 6123
imp 6124 4
imp 6125 4
all 6126
imp 6127 4
* 17 207
+ 1 6129
= 0 6130
imp 2070 6131
imp 6128 6132
imp 3657 6133
all 6134
all 6135
all 6136
imp 6137 4
imp 6080 6138
imp 6139 4
imp 6140 4
imp 3619 6141
imp 6142 4
imp 6143 4
imp 6056 6144
imp 6145 4
imp 6146 4
imp 3540 6147
imp 6148 4
imp 6149 4
all 6150
imp 6151 4
imp 6152 4
all 6153
imp 6154 4
imp 6155 4
all 6156
imp 6157 4
imp 6158 4
all 6159
imp 6160 4
imp 216 3763
imp 6162 4
imp 6163 4
all 6164
imp 6165 4
imp 6166 4
all 6167
imp 6168 4
imp 6169 534
imp 6170 4
imp 6171 4
imp 199 6172
imp 6173 4
imp 6174 4
all 6175
imp 6176 4
imp 6177 4
all 6178
imp 6179 4
imp 3704 6180
all 6181
imp 6182 4
imp 3700 6183
imp 6184 4
imp 6185 4
imp 165 6186
imp 6187 4
imp 6188 4
all 6189
imp 6190 4
imp 6191 4
all 6192
imp 6193 4
* 265 77
+ 1 6195
= 0 6196
imp 6197 3984
imp 6198 4
imp 6199 4
imp 3841 6200
imp 6201 4
imp 6202 4
imp 6194 6203
imp 6204 4
imp 6205 4
imp 6161 6206
imp 6207 4
imp 6208 4
all 6209
imp 6210 4
imp 6211 4
all 6212
imp 6213 4
imp 6214 4
all 6215
imp 6216 4
imp 6217 4
all 6218
imp 6219 4
spec 6034 39 1861
* 18 572
s 6222
= 38 6223
imp 6224 4
all 6225
imp 6226 4
* 1 6223
+ 6228 0
= 383 6229
imp 6230 4
all 6231
imp 6232 4
imp 6233 4
imp 6227 6234
imp 6235 4
imp 6236 3108
imp 1975 6237
all 6238
all 6239
= 12 663
imp 6241 4
all 6242
imp 6243 4
imp 6244 4
imp 661 6245
imp 6246 4
imp 6247 3129
imp 1975 6248
all 6249
all 6250
= 3380 3142
imp 6252 4
all 6253
imp 6254 4
+ 3147 200
= 17 6256
imp 6257 4
all 6258
imp 6259 4
imp 6260 4
imp 6255 6261
imp 6262 4
imp 6263 4
imp 3140 6264
imp 6265 4
imp 6266 4
imp 76 6267
imp 6268 4
imp 6269 4
all 6270
imp 6271 4
imp 6272 4
all 6273
imp 6274 4
* 121 1900
s 6276
= 19 6277
imp 6278 4
all 6279
imp 6280 4
* 1 6277
+ 6282 17
= 346 6283
imp 6284 4
all 6285
imp 6286 4
imp 6287 4
imp 6281 6288
imp 6289 4
imp 6290 1157
imp 6291 4
imp 6292 4
all 6293
imp 6294 4
imp 6295 4
all 6296
imp 6297 4
imp 6298 534
imp 6299 4
imp 6300 4
imp 199 6301
imp 6302 4
imp 6303 4
all 6304
imp 6305 4
imp 6306 4
all 6307
imp 6308 4
imp 1030 6309
all 6310
imp 6311 4
imp 1026 6312
imp 6313 4
imp 6314 4
imp 165 6315
imp 6316 4
imp 6317 4
all 6318
imp 6319 4
imp 6320 4
all 6321
imp 6322 4
= 217 1039
imp 6324 4
all 6325
imp 6326 4
imp 6327 4
imp 1036 6328
imp 6329 4
imp 6330 1157
imp 6331 4
imp 6332 4
all 6333
imp 6334 4
imp 6335 4
all 6336
imp 6337 4
imp 6338 534
imp 6339 4
imp 6340 4
imp 199 6341
imp 6342 4
imp 6343 4
all 6344
imp 6345 4
imp 6346 4
all 6347
imp 6348 4
imp 1030 6349
all 6350
imp 6351 4
imp 1202 6352
imp 6353 4
imp 6354 4
imp 165 6355
imp 6356 4
imp 6357 4
all 6358
imp 6359 4
imp 6360 4
all 6361
imp 6362 4
* 17 200
+ 1 6364
= 0 6365
imp 6363 6366
imp 6323 6367
imp 3171 6368
all 6369
all 6370
all 6371
imp 6372 4
imp 6275 6373
imp 6374 4
imp 6375 4
imp 6251 6376
imp 6377 4
imp 6378 4
imp 6240 6379
imp 6380 4
imp 6381 4
imp 3054 6382
imp 6383 4
imp 6384 4
all 6385
imp 6386 4
imp 6387 4
all 6388
imp 6389 4
imp 6390 4
all 6391
imp 6392 4
imp 6393 4
all 6394
imp 6395 4
imp 1217 3279
imp 6397 4
imp 6398 4
all 6399
imp 6400 4
imp 6401 4
all 6402
imp 6403 4
imp 6404 534
imp 6405 4
imp 6406 4
imp 199 6407
imp 6408 4
imp 6409 4
all 6410
imp 6411 4
imp 6412 4
all 6413
imp 6414 4
imp 3219 6415
all 6416
imp 6417 4
imp 3215 6418
imp 6419 4
imp 6420 4
imp 165 6421
imp 6422 4
imp 6423 4
all 6424
imp 6425 4
imp 6426 4
all 6427
imp 6428 4
= 572 2247
imp 6430 4
all 6431
imp 6432 4
imp 6433 4
imp 2245 6434
imp 6435 4
imp 6436 3279
imp 6437 4
imp 6438 4
all 6439
imp 6440 4
imp 6441 4
all 6442
imp 6443 4
imp 6444 534
imp 6445 4
imp 6446 4
imp 199 6447
imp 6448 4
imp 6449 4
all 6450
imp 6451 4
imp 6452 4
all 6453
imp 6454 4
imp 3219 6455
all 6456
imp 6457 4
imp 3324 6458
imp 6459 4
imp 6460 4
imp 165 6461
imp 6462 4
imp 6463 4
all 6464
imp 6465 4
imp 6466 4
all 6467
imp 6468 4
* 78 183
+ 1 6470
= 0 6471
imp 6472 3500
imp 6473 4
imp 6474 4
imp 6469 6475
imp 6476 4
imp 6477 4
imp 6429 6478
imp 6479 4
imp 6480 4
imp 6396 6481
imp 6482 4
imp 6483 4
all 6484
imp 6485 4
imp 6486 4
all 6487
imp 6488 4
imp 6489 4
all 6490
imp 6491 4
spec 6218 9 1861
* 18 12
s 6494
= 38 6495
imp 6496 4
all 6497
imp 6498 4
* 1 6495
+ 6500 0
= 572 6501
imp 6502 4
all 6503
imp 6504 4
imp 6505 4
imp 6499 6506
imp 6507 4
imp 6508 2583
imp 2542 6509
all 6510
all 6511
imp 1890 2604
imp 2542 6513
all 6514
all 6515
= 2826 2618
imp 6517 4
all 6518
imp 6519 4
+ 2623 383
= 17 6521
imp 6522 4
all 6523
imp 6524 4
imp 6525 4
imp 6520 6526
imp 6527 4
imp 6528 4
imp 2616 6529
imp 6530 4
imp 6531 4
imp 76 6532
imp 6533 4
imp 6534 4
all 6535
imp 6536 4
imp 6537 4
all 6538
imp 6539 4
* 121 217
s 6541
= 19 6542
imp 6543 4
all 6544
imp 6545 4
* 1 6542
+ 6547 17
= 1900 6548
imp 6549 4
all 6550
imp 6551 4
imp 6552 4
imp 6546 6553
imp 6554 4
imp 6555 1157
imp 6556 4
imp 6557 4
all 6558
imp 6559 4
imp 6560 4
all 6561
imp 6562 4
imp 6563 534
imp 6564 4
imp 6565 4
imp 199 6566
imp 6567 4
imp 6568 4
all 6569
imp 6570 4
imp 6571 4
all 6572
imp 6573 4
imp 1030 6574
all 6575
imp 6576 4
imp 1026 6577
imp 6578 4
imp 6579 4
imp 165 6580
imp 6581 4
imp 6582 4
all 6583
imp 6584 4
imp 6585 4
all 6586
imp 6587 4
imp 1202 2048
imp 6589 4
imp 6590 4
imp 165 6591
imp 6592 4
imp 6593 4
all 6594
imp 6595 4
imp 6596 4
all 6597
imp 6598 4
* 17 383
+ 1 6600
= 0 6601
imp 6599 6602
imp 6588 6603
imp 2647 6604
all 6605
all 6606
all 6607
imp 6608 4
imp 6540 6609
imp 6610 4
imp 6611 4
imp 6516 6612
imp 6613 4
imp 6614 4
imp 6512 6615
imp 6616 4
imp 6617 4
imp 2538 6618
imp 6619 4
imp 6620 4
all 6621
imp 6622 4
imp 6623 4
all 6624
imp 6625 4
imp 6626 4
all 6627
imp 6628 4
imp 6629 4
all 6630
imp 6631 4
imp 587 2725
imp 6633 4
imp 6634 4
all 6635
imp 6636 4
imp 6637 4
all 6638
imp 6639 4
imp 6640 534
imp 6641 4
imp 6642 4
imp 199 6643
imp 6644 4
imp 6645 4
all 6646
imp 6647 4
imp 6648 4
all 6649
imp 6650 4
imp 2691 6651
all 6652
imp 6653 4
imp 2687 6654
imp 6655 4
imp 6656 4
imp 165 6657
imp 6658 4
imp 6659 4
all 6660
imp 6661 4
imp 6662 4
all 6663
imp 6664 4
imp 2770 2747
imp 6666 4
imp 6667 4
imp 165 6668
imp 6669 4
imp 6670 4
all 6671
imp 6672 4
imp 6673 4
all 6674
imp 6675 4
* 704 123
+ 1 6677
= 0 6678
imp 6679 3014
imp 6680 4
imp 6681 4
imp 6676 6682
imp 6683 4
imp 6684 4
imp 6665 6685
imp 6686 4
imp 6687 4
imp 6632 6688
imp 6689 4
imp 6690 4
all 6691
imp 6692 4
imp 6693 4
all 6694
imp 6695 4
spec 6490 17 1861
* 18 332
s 6698
= 38 6699
imp 6700 4
all 6701
imp 6702 4
* 1 6699
+ 6704 0
= 12 6705
imp 6706 4
all 6707
imp 6708 4
imp 6709 4
imp 6703 6710
imp 6711 4
imp 6712 1946
imp 1875 6713
all 6714
all 6715
* 18 77
s 6717
= 38 6718
imp 6719 4
all 6720
imp 6721 4
* 1 6718
+ 6723 0
= 264 6724
imp 6725 4
all 6726
imp 6727 4
imp 6728 4
imp 6722 6729
imp 6730 4
imp 6731 1967
imp 1875 6732
all 6733
all 6734
= 2310 1982
imp 6736 4
all 6737
imp 6738 4
+ 1987 572
= 17 6740
imp 6741 4
all 6742
imp 6743 4
imp 6744 4
imp 6739 6745
imp 6746 4
imp 6747 4
imp 1978 6748
imp 6749 4
imp 6750 4
imp 76 6751
imp 6752 4
imp 6753 4
all 6754
imp 6755 4
imp 6756 4
all 6757
imp 6758 4
* 121 334
s 6760
= 19 6761
imp 6762 4
all 6763
imp 6764 4
* 1 6761
+ 6766 17
= 217 6767
imp 6768 4
all 6769
imp 6770 4
imp 6771 4
imp 6765 6772
imp 6773 4
imp 6774 1157
imp 6775 4
imp 6776 4
all 6777
imp 6778 4
imp 6779 4
all 6780
imp 6781 4
imp 6782 534
imp 6783 4
imp 6784 4
imp 199 6785
imp 6786 4
imp 6787 4
all 6788
imp 6789 4
imp 6790 4
all 6791
imp 6792 4
imp 1030 6793
all 6794
imp 6795 4
imp 1026 6796
imp 6797 4
imp 6798 4
imp 165 6799
imp 6800 4
imp 6801 4
all 6802
imp 6803 4
imp 6804 4
all 6805
imp 6806 4
* 121 1037
s 6808
= 19 6809
imp 6810 4
all 6811
imp 6812 4
* 1 6809
+ 6814 17
= 227 6815
imp 6816 4
all 6817
imp 6818 4
imp 6819 4
imp 6813 6820
imp 6821 4
imp 6822 1157
imp 6823 4
imp 6824 4
all 6825
imp 6826 4
imp 6827 4
all 6828
imp 6829 4
imp 6830 534
imp 6831 4
imp 6832 4
imp 199 6833
imp 6834 4
imp 6835 4
all 6836
imp 6837 4
imp 6838 4
all 6839
imp 6840 4
imp 1030 6841
all 6842
imp 6843 4
imp 1202 6844
imp 6845 4
imp 6846 4
imp 165 6847
imp 6848 4
imp 6849 4
all 6850
imp 6851 4
imp 6852 4
all 6853
imp 6854 4
* 17 572
+ 1 6856
= 0 6857
imp 6855 6858
imp 6807 6859
imp 2011 6860
all 6861
all 6862
all 6863
imp 6864 4
imp 6759 6865
imp 6866 4
imp 6867 4
imp 6735 6868
imp 6869 4
imp 6870 4
imp 6716 6871
imp 6872 4
imp 6873 4
imp 1871 6874
imp 6875 4
imp 6876 4
all 6877
imp 6878 4
imp 6879 4
all 6880
imp 6881 4
imp 6882 4
all 6883
imp 6884 4
imp 6885 4
all 6886
imp 6887 4
imp 1390 2194
imp 6889 4
imp 6890 4
all 6891
imp 6892 4
imp 6893 4
all 6894
imp 6895 4
imp 6896 534
imp 6897 4
imp 6898 4
imp 199 6899
imp 6900 4
imp 6901 4
all 6902
imp 6903 4
imp 6904 4
all 6905
imp 6906 4
imp 2119 6907
all 6908
imp 6909 4
imp 281 6910
imp 6911 4
imp 6912 4
imp 165 6913
imp 6914 4
imp 6915 4
all 6916
imp 6917 4
imp 6918 4
all 6919
imp 6920 4
imp 2119 5195
all 6922
imp 6923 4
imp 2239 6924
imp 6925 4
imp 6926 4
imp 165 6927
imp 6928 4
imp 6929 4
all 6930
imp 6931 4
imp 6932 4
all 6933
imp 6934 4
* 124 27
+ 1 6936
= 17 6937
imp 6938 2498
imp 6939 4
imp 6940 4
imp 6935 6941
imp 6942 4
imp 6943 4
imp 6921 6944
imp 6945 4
imp 6946 4
imp 6888 6947
imp 6948 4
imp 6949 4
all 6950
imp 6951 4
spec 6694 0 1861
= 11 384
imp 6954 4
all 6955
imp 6956 4
imp 6957 647
all 6958
all 6959
all 6960
= 672 2939
imp 6962 4
all 6963
imp 6964 4
+ 2944 27
= 17 6966
imp 6967 4
all 6968
imp 6969 4
imp 6970 4
imp 6965 6971
imp 6972 4
imp 6973 4
imp 2936 6974
imp 6975 4
imp 6976 4
imp 76 6977
imp 6978 4
imp 6979 4
all 6980
imp 6981 4
imp 6982 4
all 6983
imp 6984 4
imp 6985 886
imp 6986 4
imp 6987 4
all 6988
imp 6989 4
imp 6990 4
all 6991
imp 6992 4
imp 6993 4
all 6994
imp 6995 4
imp 6996 4
all 6997
imp 6998 4
imp 6999 4
all 7000
imp 7001 4
imp 1890 7002
imp 1617 7003
all 7004
all 7005
imp 6985 949
imp 7007 4
imp 7008 4
all 7009
imp 7010 4
imp 7011 4
all 7012
imp 7013 4
imp 7014 4
all 7015
imp 7016 4
imp 7017 4
all 7018
imp 7019 4
imp 7020 4
all 7021
imp 7022 4
imp 670 7023
imp 1617 7024
all 7025
all 7026
imp 2542 117
all 7028
all 7029
= 1979 3687
imp 7031 4
all 7032
imp 7033 4
+ 3692 12
= 17 7035
imp 7036 4
all 7037
imp 7038 4
imp 7039 4
imp 7034 7040
imp 7041 4
imp 7042 4
imp 7030 7043
imp 7044 4
imp 7045 4
imp 76 7046
imp 7047 4
imp 7048 4
all 7049
imp 7050 4
imp 7051 4
all 7052
imp 7053 4
= 1007 384
imp 7055 4
all 7056
imp 7057 4
imp 7058 2075
all 7059
all 7060
all 7061
imp 7062 4
imp 7054 7063
imp 7064 4
imp 7065 4
imp 7027 7066
imp 7067 4
imp 7068 4
imp 7006 7069
imp 7070 4
imp 7071 4
imp 6961 7072
imp 7073 4
imp 7074 4
all 7075
imp 7076 4
imp 7077 4
all 7078
imp 7079 4
imp 7080 4
all 7081
imp 7082 4
imp 7083 4
all 7084
imp 7085 4
= 167 5124
imp 7087 4
all 7088
imp 7089 4
+ 5129 39
= 17 7091
imp 7092 4
all 7093
imp 7094 4
imp 7095 4
imp 7090 7096
imp 7097 4
imp 5141 4564
all 7099
imp 7100 4
imp 7098 7101
imp 7102 4
imp 7103 4
imp 165 7104
imp 7105 4
imp 7106 4
all 7107
imp 7108 4
imp 7109 4
all 7110
imp 7111 4
* 671 20
+ 1 7113
= 0 7114
= 2 183
imp 7116 4
all 7117
imp 7118 4
= 1053 12
imp 7120 4
all 7121
imp 7122 4
= 1463 332
imp 7123 7124
+ 12 1
= 7126 46
imp 7127 4
all 7128
imp 7129 4
imp 7130 733
imp 7131 4
imp 7125 7132
imp 7133 4
= 1979 46
imp 7135 4
all 7136
imp 7137 4
imp 7138 294
= 1058 200
= 122 230
imp 7141 4
all 7142
imp 7143 4
+ 235 46
= 17 7145
imp 7146 4
all 7147
imp 7148 4
imp 7149 4
imp 7144 7150
imp 7151 4
imp 7152 4
imp 224 7153
imp 7154 4
imp 7155 4
imp 76 7156
imp 7157 4
imp 7158 4
all 7159
imp 7160 4
imp 7161 4
all 7162
imp 7163 4
imp 7164 1513
imp 7165 4
imp 7166 4
imp 7140 7167
imp 7168 4
imp 7169 4
all 7170
imp 7171 4
imp 7172 4
all 7173
imp 7174 4
imp 7175 4
all 7176
imp 7177 4
imp 7178 4
all 7179
imp 7180 4
imp 7123 7181
imp 7182 4
imp 7139 7183
imp 7184 4
= 1979 39
imp 7186 4
all 7187
imp 7188 4
imp 7189 295
= 1540 12
imp 7191 4
all 7192
imp 7193 4
= 1545 200
imp 7164 1579
imp 7196 4
imp 7197 4
imp 7195 7198
imp 7199 4
imp 7200 4
all 7201
imp 7202 4
imp 7203 4
all 7204
imp 7205 4
imp 7206 4
all 7207
imp 7208 4
imp 7209 4
all 7210
imp 7211 4
imp 7194 7212
imp 7213 4
imp 7190 7214
imp 7215 4
+ 3200 1
= 7217 46
imp 7218 4
all 7219
imp 7220 4
imp 7221 325
= 1053 256
imp 7223 4
all 7224
imp 7225 4
= 1058 1067
= 122 1722
imp 7228 4
all 7229
imp 7230 4
+ 1727 46
= 17 7232
imp 7233 4
all 7234
imp 7235 4
imp 7236 4
imp 7231 7237
imp 7238 4
imp 7239 4
imp 1719 7240
imp 7241 4
imp 7242 4
imp 76 7243
imp 7244 4
imp 7245 4
all 7246
imp 7247 4
imp 7248 4
all 7249
imp 7250 4
imp 7251 1131
imp 7252 4
imp 7253 4
imp 7227 7254
imp 7255 4
imp 7256 4
all 7257
imp 7258 4
imp 7259 4
all 7260
imp 7261 4
imp 7262 4
all 7263
imp 7264 4
imp 7265 4
all 7266
imp 7267 4
imp 7226 7268
imp 7269 4
imp 7222 7270
imp 7271 4
= 1670 980
imp 7273 4
imp 7272 7274
imp 7275 4
imp 7276 4
imp 7216 7277
imp 7278 4
imp 7279 4
imp 7185 7280
imp 7281 4
imp 7282 4
imp 7134 7283
imp 7284 4
imp 7285 4
all 7286
imp 7287 4
imp 7288 4
all 7289
imp 7290 4
imp 7291 4
all 7292
imp 7293 4
imp 7294 4
all 7295
imp 7296 4
imp 7119 7297
all 7298
imp 7299 4
imp 7115 7300
imp 7301 4
imp 7302 4
imp 5174 7303
imp 7304 4
imp 7305 4
imp 7112 7306
imp 7307 4
imp 7308 4
imp 7086 7309
imp 7310 4
spec 6950 1 1861
mp 7086 1861 1861
mp 7112 1861 1861
mp 5174 1861 1861
+ 124 1
= 7316 124
imp 7317 4
all 7318
imp 7319 4
+ 704 1
= 7321 704
imp 7322 4
all 7323
imp 7324 4
imp 6935 6938
imp 6921 7326
imp 7325 7327
= 1047 78
imp 7329 4
all 7330
imp 7331 4
imp 6676 6679
imp 6665 7333
imp 7332 7334
all 7335
= 1007 265
imp 7337 4
all 7338
imp 7339 4
imp 1026 1239
imp 7341 4
imp 7342 4
imp 165 7343
imp 7344 4
imp 7345 4
all 7346
imp 7347 4
imp 7348 4
all 7349
imp 7350 4
imp 1202 1412
imp 7352 4
imp 7353 4
imp 165 7354
imp 7355 4
imp 7356 4
all 7357
imp 7358 4
imp 7359 4
all 7360
imp 7361 4
* 17 183
+ 1 7363
= 0 7364
imp 7362 7365
imp 7351 7366
imp 7340 7367
all 7368
all 7369
= 264 915
imp 7371 4
all 7372
imp 7373 4
imp 7374 4
imp 913 7375
imp 7376 4
imp 7377 1967
imp 1875 7378
all 7379
all 7380
= 227 1210
imp 7382 4
all 7383
imp 7384 4
imp 7385 4
imp 1208 7386
imp 7387 4
imp 7388 1157
imp 7389 4
imp 7390 4
all 7391
imp 7392 4
imp 7393 4
all 7394
imp 7395 4
imp 7396 534
imp 7397 4
imp 7398 4
imp 199 7399
imp 7400 4
imp 7401 4
all 7402
imp 7403 4
imp 7404 4
all 7405
imp 7406 4
imp 1030 7407
all 7408
imp 7409 4
imp 1202 7410
imp 7411 4
imp 7412 4
imp 165 7413
imp 7414 4
imp 7415 4
all 7416
imp 7417 4
imp 7418 4
all 7419
imp 7420 4
imp 7421 6858
imp 6807 7422
imp 2011 7423
all 7424
all 7425
all 7426
imp 7427 4
imp 6759 7428
imp 7429 4
imp 7430 4
imp 7381 7431
imp 7432 4
imp 7433 4
imp 6716 7434
imp 7435 4
imp 7436 4
imp 1871 7437
imp 7438 4
imp 7439 4
all 7440
imp 7441 4
imp 7442 4
all 7443
imp 7444 4
imp 7445 4
all 7446
imp 7447 4
imp 7448 4
all 7449
imp 7450 4
= 1007 979
imp 7452 4
all 7453
imp 7454 4
imp 216 1157
imp 7456 4
imp 7457 4
all 7458
imp 7459 4
imp 7460 4
all 7461
imp 7462 4
imp 7463 534
imp 7464 4
imp 7465 4
imp 199 7466
imp 7467 4
imp 7468 4
all 7469
imp 7470 4
imp 7471 4
all 7472
imp 7473 4
imp 1030 7474
all 7475
imp 7476 4
imp 1026 7477
imp 7478 4
imp 7479 4
imp 165 7480
imp 7481 4
imp 7482 4
all 7483
imp 7484 4
imp 7485 4
all 7486
imp 7487 4
imp 1030 4625
all 7489
imp 7490 4
imp 1202 7491
imp 7492 4
imp 7493 4
imp 165 7494
imp 7495 4
imp 7496 4
all 7497
imp 7498 4
imp 7499 4
all 7500
imp 7501 4
* 17 77
+ 1 7503
= 0 7504
imp 7502 7505
imp 7488 7506
imp 7455 7507
all 7508
all 7509
all 7510
imp 7451 7511
imp 922 2604
imp 2542 7513
all 7514
all 7515
imp 1250 6602
imp 6588 7517
imp 2647 7518
all 7519
all 7520
all 7521
imp 7522 4
imp 6540 7523
imp 7524 4
imp 7525 4
imp 7516 7526
imp 7527 4
imp 7528 4
imp 6512 7529
imp 7530 4
imp 7531 4
imp 2538 7532
imp 7533 4
imp 7534 4
all 7535
imp 7536 4
imp 7537 4
all 7538
imp 7539 4
imp 7540 4
all 7541
imp 7542 4
imp 7543 4
all 7544
imp 7545 4
imp 1437 1253
imp 1190 7547
imp 1817 7548
all 7549
all 7550
all 7551
imp 7546 7552
all 7553
= 383 663
imp 7555 4
all 7556
imp 7557 4
imp 7558 4
imp 661 7559
imp 7560 4
imp 7561 3108
imp 1975 7562
all 7563
all 7564
imp 922 3129
imp 1975 7566
all 7567
all 7568
= 346 1039
imp 7570 4
all 7571
imp 7572 4
imp 7573 4
imp 1036 7574
imp 7575 4
imp 7576 1157
imp 7577 4
imp 7578 4
all 7579
imp 7580 4
imp 7581 4
all 7582
imp 7583 4
imp 7584 534
imp 7585 4
imp 7586 4
imp 199 7587
imp 7588 4
imp 7589 4
all 7590
imp 7591 4
imp 7592 4
all 7593
imp 7594 4
imp 1030 7595
all 7596
imp 7597 4
imp 1026 7598
imp 7599 4
imp 7600 4
imp 165 7601
imp 7602 4
imp 7603 4
all 7604
imp 7605 4
imp 7606 4
all 7607
imp 7608 4
imp 1250 6366
imp 7609 7610
imp 3171 7611
all 7612
all 7613
all 7614
imp 7615 4
imp 6275 7616
imp 7617 4
imp 7618 4
imp 7569 7619
imp 7620 4
imp 7621 4
imp 7565 7622
imp 7623 4
imp 7624 4
imp 3054 7625
imp 7626 4
imp 7627 4
all 7628
imp 7629 4
imp 7630 4
all 7631
imp 7632 4
imp 7633 4
all 7634
imp 7635 4
imp 7636 4
all 7637
imp 7638 4
= 1007 1613
imp 7640 4
all 7641
imp 7642 4
= 227 1383
imp 7644 4
all 7645
imp 7646 4
imp 7647 4
imp 1381 7648
imp 7649 4
imp 7650 1157
imp 7651 4
imp 7652 4
all 7653
imp 7654 4
imp 7655 4
all 7656
imp 7657 4
imp 7658 534
imp 7659 4
imp 7660 4
imp 199 7661
imp 7662 4
imp 7663 4
all 7664
imp 7665 4
imp 7666 4
all 7667
imp 7668 4
imp 1030 7669
all 7670
imp 7671 4
imp 1026 7672
imp 7673 4
imp 7674 4
imp 165 7675
imp 7676 4
imp 7677 4
all 7678
imp 7679 4
imp 7680 4
all 7681
imp 7682 4
* 17 332
+ 1 7684
= 0 7685
imp 1437 7686
imp 7683 7687
imp 7643 7688
all 7689
all 7690
all 7691
imp 7639 7692
all 7693
all 7694
imp 670 3594
imp 2613 7696
all 7697
all 7698
imp 922 3615
imp 2613 7700
all 7701
all 7702
imp 1250 6131
imp 1190 7704
imp 3657 7705
all 7706
all 7707
all 7708
imp 7709 4
imp 6080 7710
imp 7711 4
imp 7712 4
imp 7703 7713
imp 7714 4
imp 7715 4
imp 7699 7716
imp 7717 4
imp 7718 4
imp 3540 7719
imp 7720 4
imp 7721 4
all 7722
imp 7723 4
imp 7724 4
all 7725
imp 7726 4
imp 7727 4
all 7728
imp 7729 4
imp 7730 4
all 7731
imp 7732 4
imp 1437 2073
imp 1423 7734
imp 7058 7735
all 7736
all 7737
all 7738
imp 7733 7739
all 7740
all 7741
all 7742
imp 670 4078
imp 3137 7744
all 7745
all 7746
imp 922 4099
imp 3137 7748
all 7749
all 7750
= 978 1722
imp 7752 4
all 7753
imp 7754 4
+ 1727 264
= 17 7756
imp 7757 4
all 7758
imp 7759 4
imp 7760 4
imp 7755 7761
imp 7762 4
imp 7763 4
imp 1719 7764
imp 7765 4
imp 7766 4
imp 76 7767
imp 7768 4
imp 7769 4
all 7770
imp 7771 4
imp 7772 4
all 7773
imp 7774 4
imp 4131 1255
all 7776
all 7777
all 7778
imp 7779 4
imp 7775 7780
imp 7781 4
imp 7782 4
imp 7751 7783
imp 7784 4
imp 7785 4
imp 7747 7786
imp 7787 4
imp 7788 4
imp 4024 7789
imp 7790 4
imp 7791 4
all 7792
imp 7793 4
imp 7794 4
all 7795
imp 7796 4
imp 7797 4
all 7798
imp 7799 4
imp 7800 4
all 7801
imp 7802 4
imp 2011 1442
all 7804
all 7805
all 7806
imp 7803 7807
all 7808
all 7809
all 7810
all 7811
mp 1453 1861 1861
spec 1452 671 7813
spec 7812 20 7814
spec 7743 46 7815
spec 7695 39 7816
spec 7554 9 7817
spec 7512 17 7818
mp 7086 7819 1861
spec 7370 671 7820
spec 7336 0 7821
spec 7328 1 7822
spec 7 671 1861
mp 7320 7823 7824
mp 7112 7825 1861
mp 5174 7826 1861
mp 7115 1861 7827
mp 1698 1861 1861
spec 1697 27 7829
mp 7299 7828 7830
intro 7831
mp 7302 7315 7832
intro 7833
mp 7305 7314 7834
intro 7835
mp 7308 7313 7836
intro 7837
mp 7311 7312 7838
intro 7839
mp 6952 6953 7840
intro 7841
mp 6696 6697 7842
intro 7843
mp 6492 6493 7844
intro 7845
mp 6220 6221 7846
intro 7847
mp 6036 6037 7848
intro 7849
mp 5858 5859 7850
intro 7851
mp 5769 1861 7852
intro 7853
gen 7854
mp 5176 5298 7855
intro 7856
dne 7857
mp 5121 1861 7858
intro 7859
gen 7860
mp 4542 4649 7861
intro 7862
dne 7863
mp 4488 1861 7864
intro 7865
gen 7866
mp 1847 1861 7867
intro 7868
dne 7869
mp 4016 1861 7870
intro 7871
gen 7872
mp 1850 1861 7873
intro 7874
dne 7875
mp 3532 1861 7876
intro 7877
gen 7878
mp 1853 1861 7879
intro 7880
dne 7881
mp 3046 1861 7882
intro 7883
gen 7884
mp 1856 1861 7885
intro 7886
dne 7887
mp 2530 1861 7888
intro 7889
gen 7890
mp 1859 1863 7891
intro 7892
dne 7893
gen 7894
intro 7895
intro 7896
intro 7897
intro 7898
intro 7899
intro 1861
mp 1699 7900 7901
intro 7902
mp 1454 7903 7901
intro 7904
mp 1371 7905 7901
intro 7906
mp 1300 7907 7901
intro 7908
+ 1 57
= 7910 1
spec 5 57 1861
add0 1
law 7913
mp 7911 7912 7914
intro 7915
gen 7916
mp 8 7909 7917"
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
