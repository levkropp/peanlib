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
v n1
v n0
+ 1 2
= 0 3
v n5
s 5
+ 6 2
v n4
= 7 8
bot
imp 9 10
all 11
imp 12 10
z
= 1 14
imp 13 15
+ 8 2
= 17 5
imp 18 10
all 19
imp 20 10
v n7
v n3
+ 22 23
v n8
= 24 25
s 14
s 27
+ 28 2
* 27 1
s 30
= 29 31
imp 32 10
all 33
imp 34 10
* 2 31
+ 36 27
= 0 37
imp 38 10
all 39
imp 40 10
imp 41 10
imp 35 42
imp 43 10
s 0
+ 45 2
v n13
= 46 47
imp 48 10
all 49
imp 50 10
s 1
+ 52 2
* 45 23
s 54
= 53 55
imp 56 10
all 57
imp 58 10
* 2 55
+ 60 1
= 8 61
imp 62 10
all 63
imp 64 10
imp 65 10
imp 59 66
imp 67 10
* 45 1
s 69
+ 70 2
s 45
* 72 23
s 73
= 71 74
imp 75 10
all 76
imp 77 10
* 2 74
+ 79 69
= 8 80
imp 81 10
all 82
imp 83 10
imp 84 10
imp 78 85
imp 86 10
imp 68 87
imp 51 88
all 89
all 90
v n11
s 92
* 93 1
s 94
= 7 95
imp 96 10
all 97
imp 98 10
* 2 95
+ 100 5
= 0 101
imp 102 10
all 103
imp 104 10
imp 105 10
imp 99 106
imp 107 10
imp 108 10
imp 91 109
imp 110 10
imp 111 10
imp 44 112
imp 113 10
imp 114 10
all 115
imp 116 10
imp 117 10
all 118
imp 119 10
v n12
= 46 121
imp 122 10
all 123
imp 124 10
imp 125 88
all 126
all 127
s 8
+ 129 2
v n10
s 131
* 132 1
s 133
= 130 134
imp 135 10
all 136
imp 137 10
* 2 134
+ 139 8
= 0 140
imp 141 10
all 142
imp 143 10
imp 144 10
imp 138 145
imp 146 10
imp 147 10
imp 128 148
imp 149 10
imp 150 10
imp 44 151
imp 152 10
imp 153 10
all 154
imp 155 10
imp 156 10
all 157
imp 158 10
= 46 25
imp 160 10
all 161
imp 162 10
imp 163 88
all 164
all 165
s 23
+ 167 2
v n6
s 169
* 170 1
s 171
= 168 172
imp 173 10
all 174
imp 175 10
* 2 172
+ 177 23
= 0 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 176 183
imp 184 10
imp 185 10
imp 166 186
imp 187 10
imp 188 10
imp 44 189
imp 190 10
imp 191 10
all 192
imp 193 10
imp 194 10
all 195
imp 196 10
* 1 2
* 198 5
= 199 0
imp 200 10
imp 197 201
imp 202 10
imp 203 10
imp 159 204
imp 205 10
imp 206 10
imp 120 207
imp 208 10
imp 209 10
imp 26 210
imp 211 10
imp 212 10
all 213
imp 214 10
imp 215 10
all 216
imp 217 10
imp 218 10
all 219
imp 220 10
imp 221 10
all 222
imp 223 10
imp 21 224
imp 225 10
imp 16 226
imp 227 10
= 7 23
imp 229 10
all 230
imp 231 10
= 2 14
imp 232 233
+ 23 2
= 235 5
imp 236 10
all 237
imp 238 10
+ 169 23
= 240 25
= 46 92
imp 242 10
all 243
imp 244 10
imp 245 88
all 246
all 247
v n9
s 249
* 250 1
s 251
= 130 252
imp 253 10
all 254
imp 255 10
* 2 252
+ 257 8
= 0 258
imp 259 10
all 260
imp 261 10
imp 262 10
imp 256 263
imp 264 10
imp 265 10
imp 248 266
imp 267 10
imp 268 10
imp 44 269
imp 270 10
imp 271 10
all 272
imp 273 10
imp 274 10
all 275
imp 276 10
* 198 8
= 278 0
imp 279 10
imp 197 280
imp 281 10
imp 282 10
imp 277 283
imp 284 10
imp 285 10
imp 120 286
imp 287 10
imp 288 10
imp 241 289
imp 290 10
imp 291 10
all 292
imp 293 10
imp 294 10
all 295
imp 296 10
imp 297 10
all 298
imp 299 10
imp 300 10
all 301
imp 302 10
imp 239 303
imp 304 10
imp 234 305
imp 306 10
= 1 2
imp 307 308
imp 228 309
all 310
all 311
imp 4 312
all 313
all 314
all 315"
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
imp 186 89
imp 238 204
all 239
all 240
s 51
+ 242 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
= 169 0
imp 259 89
all 260
imp 261 89
* 168 112
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 127 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 168 5
s 278
+ 279 1
s 168
* 281 112
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
imp 258 89
imp 300 301
imp 302 89
imp 303 89
imp 258 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 6
imp 314 89
all 315
imp 316 89
all 317
= 313 17
imp 319 89
all 320
imp 321 89
= 313 5
imp 323 89
all 324
imp 325 89
= 313 69
imp 327 89
all 328
imp 329 89
imp 326 330
imp 322 331
all 332
all 333
* 112 1
= 335 17
imp 336 89
all 337
imp 338 89
= 335 69
imp 340 89
all 341
imp 342 89
imp 339 343
all 344
all 345
all 346
imp 173 108
all 348
all 349
= 25 69
imp 351 89
all 352
imp 353 89
imp 326 354
all 355
all 356
= 8 112
imp 358 89
all 359
imp 360 89
= 59 17
imp 362 89
all 363
imp 364 89
imp 361 365
imp 326 366
all 367
imp 121 89
imp 368 369
imp 370 89
imp 371 89
imp 326 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
s 112
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 17
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
* 264 1
+ 399 5
= 400 127
imp 401 89
all 402
imp 403 89
imp 404 89
imp 268 405
imp 406 89
imp 407 277
all 408
all 409
all 410
all 411
imp 277 89
all 413
imp 414 89
all 415
all 416
all 417
imp 326 197
all 419
* 5 5
* 5 421
s 422
= 58 423
imp 424 89
all 425
imp 426 89
imp 326 427
all 428
* 112 17
* 430 59
* 148 70
= 431 432
all 433
all 434
all 435
all 436
= 313 127
imp 438 89
all 439
imp 440 89
= 8 127
imp 442 89
all 443
imp 444 89
v n5
= 59 446
imp 447 89
all 448
imp 449 89
imp 445 450
imp 326 451
all 452
= 25 112
imp 454 89
all 455
imp 456 89
* 168 446
s 458
* 459 5
* 380 446
s 461
* 462 1
s 463
= 460 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 234 471
imp 457 472
imp 453 473
imp 441 474
all 475
all 476
all 477
all 478
s 70
* 5 480
+ 481 1
* 17 482
s 483
s 69
* 485 480
= 484 486
all 487
all 488
all 489
= 59 112
imp 491 89
all 492
imp 493 89
imp 204 494
imp 326 495
all 496
= 7 112
imp 498 89
all 499
imp 500 89
* 6 127
s 502
* 503 1
* 380 127
s 505
* 506 17
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 501 512
all 513
imp 514 89
all 515
imp 516 89
imp 497 517
imp 322 518
all 519
all 520
s 385
+ 430 5
* 522 523
+ 17 524
* 1 523
+ 526 17
* 527 380
+ 528 5
= 525 529
all 530
all 531
all 532
all 533
= 169 506
imp 535 89
all 536
imp 537 89
* 1 506
+ 539 17
= 446 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 506 1
= 548 5
imp 549 89
all 550
imp 551 89
+ 446 5
= 553 540
imp 554 89
all 555
imp 556 89
imp 557 89
imp 538 558
imp 559 89
imp 552 560
imp 547 561
all 562
all 563
all 564
all 565
all 566
= 313 112
imp 568 89
all 569
imp 570 89
= 59 127
imp 572 89
all 573
imp 574 89
imp 361 575
imp 326 576
all 577
= 5 540
imp 579 89
all 580
imp 581 89
imp 582 89
imp 538 583
imp 584 89
= 169 446
imp 586 89
all 587
imp 588 89
v n6
* 168 590
s 591
= 7 592
imp 593 89
all 594
imp 595 89
v n7
* 1 592
+ 598 5
= 597 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 596 604
imp 605 89
= 112 599
imp 607 89
all 608
imp 609 89
imp 610 89
imp 596 611
imp 612 89
imp 606 613
imp 589 614
all 615
all 616
imp 617 89
imp 585 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 361 623
imp 578 624
imp 571 625
all 626
all 627
all 628
all 629
imp 277 445
all 631
all 632
all 633
all 634
s 127
+ 636 1
s 446
= 637 638
imp 639 89
all 640
imp 641 89
* 636 5
+ 643 112
= 644 446
* 636 1
+ 646 17
= 647 446
imp 648 204
imp 645 649
imp 642 650
all 651
all 652
all 653
all 654
all 655
all 656
= 169 380
imp 658 89
all 659
imp 660 89
+ 385 17
= 662 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
= 386 127
imp 670 89
all 671
imp 672 89
imp 673 89
imp 384 674
imp 675 89
imp 676 104
imp 669 677
all 678
all 679
all 680
all 681
imp 277 407
all 683
all 684
all 685
all 686
= 7 506
imp 688 89
all 689
imp 690 89
+ 539 5
= 446 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 699 104
imp 547 700
all 701
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 606 725
imp 589 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 368 733
imp 326 734
all 735
all 736
all 737
all 738
+ 380 1
s 643
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 590
imp 755 89
all 756
imp 757 89
* 168 597
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 277
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 606
imp 589 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 446 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 606
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 297
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 258 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 590
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 297
all 853
all 854
* 636 112
s 856
+ 857 1
s 636
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 258 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 740 245
imp 894 89
all 895
imp 896 89
+ 250 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 300 906
imp 907 89
imp 908 89
imp 258 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 740 861
imp 921 89
all 922
imp 923 89
+ 866 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 855 933
imp 934 89
imp 935 89
imp 258 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 597
imp 945 89
all 946
imp 947 89
imp 948 297
all 949
all 950
* 638 5
s 952
= 740 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 847 326
all 990
all 991
= 637 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 258 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 597
+ 1022 1
= 1023 590
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 590 1
= 1030 597
imp 1031 89
all 1032
imp 1033 89
+ 798 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 297
all 1043
all 1044
+ 638 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 446
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 258 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 297
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 637 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 258 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 765
imp 1113 89
all 1114
imp 1115 89
imp 1116 297
all 1117
all 1118
* 848 5
s 1120
= 740 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 258 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 765
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 446 112
= 1177 590
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 297
all 1184
all 1185
s 798
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 446
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 258 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 297
all 1219
all 1220
s 765
* 1222 5
s 1223
= 637 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 258 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 740 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 457 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 637 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 590 112
= 1312 597
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 297
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 446
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 258 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 637 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 258 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 446
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
imp 1251 1176
imp 1146 1434
imp 1249 1435
imp 1214 1436
imp 1178 1437
all 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
= 18 112
= 637 17
imp 1447 89
all 1448
imp 1449 89
imp 1450 191
= 25 127
imp 1452 89
all 1453
imp 1454 89
= 1177 597
imp 1348 1275
imp 1457 89
imp 1458 89
imp 1456 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1455 1473
imp 1474 89
imp 1451 1475
imp 1476 89
imp 1427 1477
imp 1446 1478
all 1479
all 1480
all 1481
all 1482
= 1046 112
imp 1484 89
all 1485
imp 1486 89
imp 1487 191
= 113 446
imp 1489 89
all 1490
imp 1491 89
= 1312 765
= 169 1047
imp 1494 89
all 1495
imp 1496 89
imp 1497 297
all 1498
all 1499
s 1179
* 1501 5
s 1502
= 1046 1503
imp 1504 89
all 1505
imp 1506 89
* 1 1503
+ 1508 446
= 17 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1507 1514
imp 1515 89
imp 1516 89
imp 1500 1517
imp 1518 89
imp 1519 89
imp 258 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 1406
imp 1529 89
imp 1530 89
imp 1493 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1492 1545
imp 1546 89
imp 1488 1547
imp 1548 89
imp 1487 1306
imp 1528 1381
imp 1551 89
imp 1552 89
imp 1493 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1492 1567
imp 1568 89
imp 1550 1569
imp 1570 89
+ 848 1
= 1572 127
imp 1573 89
all 1574
imp 1575 89
= 17 0
imp 1576 1577
= 128 590
imp 1579 89
all 1580
imp 1581 89
+ 597 112
= 1583 798
= 1046 1087
imp 1585 89
all 1586
imp 1587 89
+ 1092 446
= 17 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1588 1594
imp 1595 89
imp 1596 89
imp 1083 1597
imp 1598 89
imp 1599 89
imp 258 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
= 637 1323
imp 1609 89
all 1610
imp 1611 89
+ 1328 127
= 17 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1612 1618
imp 1619 89
imp 1620 89
imp 1320 1621
imp 1622 89
imp 1623 89
imp 258 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
* 59 590
= 1633 17
imp 1634 89
imp 1146 1635
imp 1636 89
imp 1637 89
imp 1632 1638
imp 1639 89
imp 1640 89
imp 1608 1641
imp 1642 89
imp 1643 89
imp 1584 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1582 1658
imp 1659 89
imp 1578 1660
imp 1661 89
imp 1576 191
imp 1632 1272
imp 1664 89
imp 1665 89
imp 1608 1666
imp 1667 89
imp 1668 89
imp 1584 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1582 1683
imp 1684 89
imp 1663 1685
imp 1686 89
= 17 1
imp 1687 1688
imp 1662 1689
= 1023 446
imp 1691 89
all 1692
imp 1693 89
imp 1694 1306
+ 446 1
= 1696 597
imp 1697 89
all 1698
imp 1699 89
+ 765 112
= 1701 1036
= 637 1503
imp 1703 89
all 1704
imp 1705 89
+ 1508 127
= 17 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1706 1712
imp 1713 89
imp 1714 89
imp 1500 1715
imp 1716 89
imp 1717 89
imp 258 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 1378
imp 1727 89
imp 1728 89
imp 1075 1729
imp 1730 89
imp 1731 89
imp 1702 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1700 1746
imp 1747 89
imp 1695 1748
imp 1749 89
imp 1694 191
imp 1726 1272
imp 1752 89
imp 1753 89
imp 1075 1754
imp 1755 89
imp 1756 89
imp 1702 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1700 1771
imp 1772 89
imp 1751 1773
imp 1774 89
imp 1775 104
imp 1750 1776
all 1777
+ 1222 1
= 1779 112
imp 1780 89
all 1781
imp 1782 89
imp 1783 1306
= 113 765
imp 1785 89
all 1786
imp 1787 89
= 1312 1179
v n16
= 169 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 297
all 1795
all 1796
s 1076
* 1798 5
s 1799
= 1046 1800
imp 1801 89
all 1802
imp 1803 89
* 1 1800
+ 1805 446
= 17 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1804 1811
imp 1812 89
imp 1813 89
imp 1797 1814
imp 1815 89
imp 1816 89
imp 258 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 1381
imp 1826 89
imp 1827 89
imp 1789 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1788 1842
imp 1843 89
imp 1784 1844
imp 1845 89
imp 1783 191
imp 1825 1406
imp 1848 89
imp 1849 89
imp 1789 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1788 1864
imp 1865 89
imp 1847 1866
imp 1867 89
imp 1868 104
imp 1846 1869
all 1870
all 1871
hyp
spec 1432 127 1873
spec 1872 17 1874
spec 1778 5 1875
spec 1690 1 1876
= 1046 127
imp 1878 89
all 1879
imp 1880 89
imp 1881 1306
= 128 446
imp 1883 89
all 1884
imp 1885 89
= 1583 765
imp 1632 1378
imp 1888 89
imp 1889 89
imp 1528 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1886 1907
imp 1908 89
imp 1882 1909
imp 1910 89
+ 112 17
= 1912 127
+ 127 112
= 1914 446
= 1572 446
imp 1916 89
all 1917
imp 1918 89
imp 1919 191
= 1696 590
imp 1921 89
all 1922
imp 1923 89
= 1701 798
imp 1608 1754
imp 1926 89
imp 1927 89
imp 1925 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1924 1942
imp 1943 89
imp 1920 1944
imp 1945 89
imp 1946 1687
imp 1915 1947
= 553 590
imp 1027 191
imp 1112 1272
imp 1951 89
imp 1952 89
imp 1075 1953
imp 1954 89
imp 1955 89
imp 1037 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1034 1970
imp 1971 89
imp 1950 1972
imp 1973 89
= 1023 17
imp 1975 89
all 1976
imp 1977 89
imp 1978 191
= 25 597
imp 1980 89
all 1981
imp 1982 89
= 1177 1036
imp 1075 1275
imp 1985 89
imp 1986 89
imp 1984 1987
imp 1988 89
imp 1989 89
all 1990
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
imp 1983 2001
imp 2002 89
imp 1979 2003
imp 2004 89
imp 1974 2005
imp 1949 2006
all 2007
= 18 597
= 1779 17
imp 2010 89
all 2011
imp 2012 89
imp 2013 191
= 25 765
imp 2015 89
all 2016
imp 2017 89
= 1177 1179
imp 1825 1275
imp 2020 89
imp 2021 89
imp 2019 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2018 2036
imp 2037 89
imp 2014 2038
imp 2039 89
imp 1868 2040
imp 2009 2041
all 2042
all 2043
spec 1482 127 1873
spec 2044 112 2045
spec 2008 17 2046
spec 1948 5 2047
= 1 446
refl 127
law 2050
subst 2049 127 1912 1873 2051
mp 1913 2048 2052
mp 1911 2053 1873
mp 1571 1877 2054
mp 1549 2055 1873
intro 2056
intro 2057
gen 2058
gen 2059
intro 2060
gen 2061
gen 2062
gen 2063
intro 2064
= 169 798
imp 2066 89
all 2067
imp 2068 89
imp 2069 297
all 2070
all 2071
* 1022 5
s 2073
= 740 2074
imp 2075 89
all 2076
imp 2077 89
* 1 2074
+ 2079 112
= 17 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2078 2085
imp 2086 89
imp 2087 89
imp 2072 2088
imp 2089 89
imp 2090 89
imp 258 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
spec 892 112 1873
= 112 0
imp 1694 2103
* 59 597
= 2105 17
imp 2106 89
imp 1146 2107
imp 2108 89
imp 2109 89
imp 1726 2110
imp 2111 89
imp 2112 89
imp 1075 2113
imp 2114 89
imp 2115 89
imp 1702 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 1700 2130
imp 2131 89
imp 2104 2132
imp 2133 89
* 64 112
= 2135 17
+ 127 446
= 2137 590
+ 446 590
= 2139 597
= 1572 1323
imp 2141 89
all 2142
imp 2143 89
+ 1328 590
= 17 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2144 2150
imp 2151 89
imp 2152 89
imp 1320 2153
imp 2154 89
imp 2155 89
imp 258 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
= 740 1189
imp 2165 89
all 2166
imp 2167 89
+ 1194 112
= 17 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2168 2174
imp 2175 89
imp 2176 89
imp 1186 2177
imp 2178 89
imp 2179 89
imp 258 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
= 1250 112
= 1779 590
imp 2190 89
all 2191
imp 2192 89
imp 2193 1028
= 1030 765
imp 2195 89
all 2196
imp 2197 89
= 1035 1179
imp 1825 1155
imp 2200 89
imp 2201 89
imp 2199 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2198 2216
imp 2217 89
imp 2194 2218
imp 2219 89
imp 2189 2220
imp 2188 2221
imp 1249 2222
imp 2164 2223
imp 2140 2224
+ 590 597
= 2226 765
= 1023 1503
imp 2228 89
all 2229
imp 2230 89
+ 1508 597
= 17 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2231 2237
imp 2238 89
imp 2239 89
imp 1500 2240
imp 2241 89
imp 2242 89
imp 258 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
= 740 1323
imp 2252 89
all 2253
imp 2254 89
+ 1328 112
= 17 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2255 2261
imp 2262 89
imp 2263 89
imp 1320 2264
imp 2265 89
imp 2266 89
imp 258 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
= 1373 127
+ 1187 1
= 2277 597
imp 2278 89
all 2279
imp 2280 89
= 446 0
imp 2281 2282
+ 597 1
= 2284 798
imp 2285 89
all 2286
imp 2287 89
+ 1036 112
= 2289 1084
v n17
= 169 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 297
all 2296
all 2297
s 1038
* 2299 5
s 2300
= 1046 2301
imp 2302 89
all 2303
imp 2304 89
* 1 2301
+ 2306 446
= 17 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2305 2312
imp 2313 89
imp 2314 89
imp 2298 2315
imp 2316 89
imp 2317 89
imp 258 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
= 637 1050
imp 2327 89
all 2328
imp 2329 89
+ 1055 127
= 17 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2330 2336
imp 2337 89
imp 2338 89
imp 1045 2339
imp 2340 89
imp 2341 89
imp 258 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
* 59 798
= 2351 17
imp 2352 89
imp 1146 2353
imp 2354 89
imp 2355 89
imp 2350 2356
imp 2357 89
imp 2358 89
imp 2326 2359
imp 2360 89
imp 2361 89
imp 2290 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2288 2376
imp 2377 89
imp 2283 2378
imp 2379 89
imp 2276 2380
imp 2275 2381
imp 1372 2382
imp 2251 2383
imp 2227 2384
all 2385
+ 597 765
= 2387 798
= 740 1503
imp 2389 89
all 2390
imp 2391 89
+ 1508 112
= 17 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2392 2398
imp 2399 89
imp 2400 89
imp 1500 2401
imp 2402 89
imp 2403 89
imp 258 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
+ 1321 1
= 2413 765
imp 2414 89
all 2415
imp 2416 89
= 590 0
imp 2417 2418
+ 765 1
= 2420 1036
imp 2421 89
all 2422
imp 2423 89
+ 1179 112
= 2425 1047
v n18
= 169 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 297
all 2432
all 2433
s 1790
* 2435 5
s 2436
= 1046 2437
imp 2438 89
all 2439
imp 2440 89
* 1 2437
+ 2442 446
= 17 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2441 2448
imp 2449 89
imp 2450 89
imp 2434 2451
imp 2452 89
imp 2453 89
imp 258 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
= 637 1800
imp 2463 89
all 2464
imp 2465 89
+ 1805 127
= 17 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2466 2472
imp 2473 89
imp 2474 89
imp 1797 2475
imp 2476 89
imp 2477 89
imp 258 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
* 59 1036
= 2487 17
imp 2488 89
imp 1146 2489
imp 2490 89
imp 2491 89
imp 2486 2492
imp 2493 89
imp 2494 89
imp 2462 2495
imp 2496 89
imp 2497 89
imp 2426 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2424 2512
imp 2513 89
imp 2419 2514
imp 2515 89
imp 1634 2516
imp 2412 2517
imp 1632 2518
imp 1608 2519
imp 2388 2520
all 2521
all 2522
+ 1501 1
= 2524 798
imp 2525 89
all 2526
imp 2527 89
= 597 0
imp 2528 2529
+ 798 1
= 2531 1179
imp 2532 89
all 2533
imp 2534 89
+ 1084 112
= 2536 1076
v n19
= 169 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 297
all 2543
all 2544
s 2291
* 2546 5
s 2547
= 1046 2548
imp 2549 89
all 2550
imp 2551 89
* 1 2548
+ 2553 446
= 17 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 2552 2559
imp 2560 89
imp 2561 89
imp 2545 2562
imp 2563 89
imp 2564 89
imp 258 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
= 637 2301
imp 2574 89
all 2575
imp 2576 89
+ 2306 127
= 17 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2577 2583
imp 2584 89
imp 2585 89
imp 2298 2586
imp 2587 89
imp 2588 89
imp 258 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
* 59 1179
= 2598 17
imp 2599 89
imp 1146 2600
imp 2601 89
imp 2602 89
imp 2597 2603
imp 2604 89
imp 2605 89
imp 2573 2606
imp 2607 89
imp 2608 89
imp 2537 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2535 2623
imp 2624 89
imp 2530 2625
imp 2626 89
imp 2106 2627
imp 1146 2628
imp 1726 2629
imp 1075 2630
imp 1702 2631
all 2632
all 2633
all 2634
+ 1085 1
= 2636 1036
imp 2637 89
all 2638
imp 2639 89
imp 2640 1028
+ 1036 1
= 2642 1084
imp 2643 89
all 2644
imp 2645 89
+ 1047 112
= 2647 1038
v n20
= 169 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 297
all 2654
all 2655
s 2427
* 2657 5
s 2658
= 1046 2659
imp 2660 89
all 2661
imp 2662 89
* 1 2659
+ 2664 446
= 17 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
imp 2672 89
imp 2656 2673
imp 2674 89
imp 2675 89
imp 258 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
= 637 2437
imp 2685 89
all 2686
imp 2687 89
+ 2442 127
= 17 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2688 2694
imp 2695 89
imp 2696 89
imp 2434 2697
imp 2698 89
imp 2699 89
imp 258 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 1152
imp 2709 89
imp 2710 89
imp 2684 2711
imp 2712 89
imp 2713 89
imp 2648 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2646 2728
imp 2729 89
imp 2641 2730
imp 2731 89
imp 1251 2732
imp 1146 2733
imp 1112 2734
imp 1825 2735
imp 2199 2736
all 2737
all 2738
all 2739
all 2740
= 1177 1084
+ 1048 1
= 2743 590
imp 2744 89
all 2745
imp 2746 89
imp 2747 1028
= 1030 1047
imp 2749 89
all 2750
imp 2751 89
= 1035 1790
v n21
= 169 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 297
all 2759
all 2760
s 2538
* 2762 5
s 2763
= 1046 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 446
= 17 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
imp 2777 89
imp 2761 2778
imp 2779 89
imp 2780 89
imp 258 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 1155
imp 2790 89
imp 2791 89
imp 2753 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2752 2806
imp 2807 89
imp 2748 2808
imp 2809 89
imp 1251 2810
imp 1146 2811
imp 1249 2812
imp 2326 2813
imp 2742 2814
all 2815
all 2816
all 2817
all 2818
all 2819
spec 1444 590 1873
spec 2820 127 2821
spec 2741 112 2822
spec 2635 446 2823
spec 2523 17 2824
spec 2386 1 2825
spec 2225 5 2826
= 2139 1
+ 446 127
+ 590 446
= 1 2830
+ 1 590
= 1030 2832
spec 15 446 1873
spec 2833 127 2834
refl 2829
law 2836
subst 2831 2829 2137 2835 2837
subst 2828 2829 590 1873 2838
mp 2138 2827 2839
mp 1214 2840 1873
mp 2099 2841 1873
mp 1249 2842 1873
* 5 17
* 2844 127
= 2845 1
* 59 112
= 2829 590
imp 1027 2103
imp 1112 2110
imp 2850 89
imp 2851 89
imp 1075 2852
imp 2853 89
imp 2854 89
imp 1037 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 1034 2869
imp 2870 89
imp 2849 2871
imp 2872 89
= 1779 597
imp 2874 89
all 2875
imp 2876 89
imp 2877 1028
= 2284 765
imp 2879 89
all 2880
imp 2881 89
= 2289 1179
imp 2350 1152
imp 2884 89
imp 2885 89
imp 1825 2886
imp 2887 89
imp 2888 89
imp 2883 2889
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
imp 2900 89
all 2901
imp 2902 89
imp 2882 2903
imp 2904 89
imp 2878 2905
imp 2906 89
= 2830 597
= 740 1224
imp 2909 89
all 2910
imp 2911 89
+ 1229 112
= 17 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2912 2918
imp 2919 89
imp 2920 89
imp 1221 2921
imp 2922 89
imp 2923 89
imp 258 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
* 70 127
= 2933 112
imp 2932 2934
imp 1214 2935
imp 2164 2936
imp 2908 2937
imp 2907 2938
= 2277 765
imp 2940 89
all 2941
imp 2942 89
imp 2943 2282
= 2420 798
imp 2945 89
all 2946
imp 2947 89
= 2425 1084
imp 2486 2356
imp 2950 89
imp 2951 89
imp 2326 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2948 2969
imp 2970 89
imp 2944 2971
imp 2972 89
+ 597 590
= 2974 765
imp 2188 2276
imp 1632 2976
imp 2251 2977
imp 2975 2978
imp 2973 2979
all 2980
= 2413 798
imp 2982 89
all 2983
imp 2984 89
imp 2985 2418
= 2531 1036
imp 2987 89
all 2988
imp 2989 89
= 2536 1047
imp 2597 2492
imp 2992 89
imp 2993 89
imp 2462 2994
imp 2995 89
imp 2996 89
imp 2991 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 2990 3011
imp 3012 89
imp 2986 3013
imp 3014 89
+ 765 597
= 3016 798
imp 2275 1634
imp 1726 3018
imp 1608 3019
imp 3017 3020
imp 3015 3021
all 3022
all 3023
= 2524 1036
imp 3025 89
all 3026
imp 3027 89
imp 3028 2529
= 2642 1179
imp 3030 89
all 3031
imp 3032 89
= 2647 1076
imp 2708 2603
imp 3035 89
imp 3036 89
imp 2573 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3033 3054
imp 3055 89
imp 3029 3056
imp 3057 89
imp 1146 2106
imp 1112 3059
imp 1075 3060
imp 1037 3061
imp 3058 3062
all 3063
all 3064
all 3065
= 2636 1179
imp 3067 89
all 3068
imp 3069 89
imp 3070 1028
+ 1179 1
= 3072 1084
imp 3073 89
all 3074
imp 3075 89
+ 1076 112
= 3077 1038
= 637 2548
imp 3079 89
all 3080
imp 3081 89
+ 2553 127
= 17 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3082 3088
imp 3089 89
imp 3090 89
imp 2545 3091
imp 3092 89
imp 3093 89
imp 258 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 1152
imp 3103 89
imp 3104 89
imp 2684 3105
imp 3106 89
imp 3107 89
imp 3078 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3076 3122
imp 3123 89
imp 3071 3124
imp 3125 89
imp 2350 1252
imp 1825 3127
imp 2883 3128
imp 3126 3129
all 3130
all 3131
all 3132
all 3133
imp 2326 1253
imp 2742 3135
imp 2810 3136
all 3137
all 3138
all 3139
all 3140
all 3141
spec 1262 590 1873
spec 3142 446 3143
spec 3134 112 3144
spec 3066 127 3145
spec 3024 17 3146
spec 2981 5 3147
spec 2939 1 3148
mp 2873 3149 1873
mp 2848 3150 1873
mp 1214 3151 1873
mp 1249 3152 1873
mp 2099 3153 1873
* 5 112
* 1 3155
* 69 127
= 1 3157
= 3157 1
* 2844 1
* 5 70
= 3160 3161
spec 86 1 1873
spec 85 5 3163
spec 3162 112 3164
* 1 127
= 3157 3166
* 1 17
= 70 3168
spec 66 5 1873
spec 3169 1 3170
refl 2847
law 3172
subst 3167 59 64 3171 3173
subst 3159 2135 3156 3165 3174
subst 3158 2847 3156 3175 3173
subst 2846 3156 2847 3176 3165
subst 2846 2847 17 3154 3177
mp 2136 2843 3178
mp 2134 1873 3179
intro 3180
gen 3181
mp 2101 2102 3182
intro 3183
dne 3184
mp 1662 1873 3185
intro 3186
gen 3187
mp 2101 2102 3188
intro 3189
dne 3190
mp 1571 1873 3191
intro 3192
gen 3193
mp 2101 2102 3194
intro 3195
dne 3196
intro 3197
intro 3198
gen 3199
gen 3200
gen 3201
gen 3202
mp 1483 2065 3203
intro 3204
= 1023 597
imp 3206 89
all 3207
imp 3208 89
spec 181 590 1873
= 2284 5
imp 3211 89
all 3212
imp 3213 89
= 1779 5
imp 3215 89
all 3216
imp 3217 89
imp 3214 3218
imp 2877 3219
= 2277 17
imp 3221 89
all 3222
imp 3223 89
= 2277 5
imp 3225 89
all 3226
imp 3227 89
imp 108 3228
imp 3224 3229
all 3230
spec 125 848 1873
spec 3231 446 3232
spec 3220 590 3233
mp 1027 3234 1873
spec 1032 112 1873
mp 1178 3236 1873
intro 3237
mp 1034 3235 3238
mp 3209 3210 3239
intro 3240
dne 3241
intro 3242
mp 1029 1873 3243
+ 765 590
= 3245 798
imp 2188 2107
imp 3247 89
imp 3248 89
imp 1726 3249
imp 3250 89
imp 3251 89
imp 1608 3252
imp 3253 89
imp 3254 89
imp 3246 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
spec 1170 112 1873
+ 597 446
= 3268 765
= 1633 127
imp 3270 89
imp 2932 3271
imp 3272 89
imp 3273 89
imp 1632 3274
imp 3275 89
imp 3276 89
imp 2251 3277
imp 3278 89
imp 3279 89
imp 3269 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
spec 3264 17 1873
+ 590 127
= 3290 597
* 70 446
= 3292 112
imp 3293 89
imp 2099 3294
imp 3295 89
imp 3296 89
imp 1214 3297
imp 3298 89
imp 3299 89
imp 2164 3300
imp 3301 89
imp 3302 89
imp 3291 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
spec 3286 5 1873
spec 3306 1 1873
mp 1178 1873 1873
mp 1214 1873 1873
mp 1249 1873 1873
mp 1146 1873 1873
mp 1251 3314 1873
intro 3315
mp 1271 3313 3316
intro 3317
mp 1274 3312 3318
intro 3319
mp 1277 3311 3320
intro 3321
mp 1280 3310 3322
intro 3323
mp 3308 3309 3324
intro 3325
mp 3288 3289 3326
intro 3327
mp 3266 3267 3328
intro 3329
intro 3330
mp 1173 3244 3331
intro 3332
intro 3333
intro 3334
intro 3335
intro 3336
intro 3337
gen 3338
gen 3339
gen 3340
gen 3341
gen 3342
gen 3343
gen 3344
mp 1445 3205 3345
intro 3346
imp 1305 89
= 1046 5
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
= 8 446
imp 3354 89
all 3355
imp 3356 89
imp 3353 3357
spec 240 112 1873
spec 3358 17 3359
mp 3348 3360 1873
imp 2932 89
all 3362
spec 892 127 1873
= 112 17
= 127 112
imp 1146 89
all 3367
spec 892 17 1873
= 446 127
= 69 193
imp 3371 89
all 3372
= 59 0
imp 3374 89
spec 198 59 1873
= 0 59
= 0 1
imp 3378 89
imp 326 3379
spec 189 0 1873
spec 3380 59 3381
= 313 148
imp 3383 89
all 3384
imp 3385 89
imp 326 3386
imp 571 3387
spec 333 5 1873
spec 3388 1 3389
imp 2275 326
spec 991 590 1873
spec 3391 5 3392
mp 1372 3393 1873
mp 322 3390 3394
imp 2099 326
spec 991 112 1873
spec 3396 1 3397
mp 1146 3398 1873
mp 326 3395 3399
mp 330 3382 3400
= 1 69
refl 59
law 3403
subst 3402 59 0 1873 3404
mp 3377 3401 3405
intro 3406
mp 3375 3376 3407
= 590 446
* 590 193
* 446 193
= 3410 3411
* 597 193
= 3413 3410
= 597 590
imp 3414 3415
* 765 193
= 3417 221
= 765 5
imp 3418 3419
all 3420
spec 229 590 1873
spec 3421 446 3422
spec 3416 1 3423
* 597 1
* 590 1
= 3425 3426
* 597 430
= 3428 1
* 69 590
* 446 69
* 430 597
= 3432 1
= 127 1
* 69 446
* 430 590
= 3436 1
* 17 446
* 5 3438
* 590 430
= 1 3440
= 3440 1
* 446 2844
* 17 112
* 590 3444
= 3445 1
* 446 17
* 5 3447
* 590 112
* 17 3449
= 3450 70
* 1 590
= 3426 3452
spec 66 446 1873
spec 3453 17 3454
refl 3448
law 3456
subst 3451 3447 3438 3455 3457
* 5 446
* 3459 17
* 17 590
* 3461 1
* 17 3426
= 3462 3463
* 148 1
* 112 59
= 3465 3466
all 3467
spec 86 5 1873
spec 3468 446 3469
spec 3464 17 3470
* 446 5
* 3472 17
* 590 17
* 3474 112
* 1 112
= 3475 3476
spec 3453 5 3454
refl 3473
law 3479
subst 3477 3472 3459 3478 3480
= 1 3475
* 3474 1
* 590 70
= 3483 3484
* 597 5
* 3486 1
* 597 59
= 3487 3488
all 3489
spec 86 446 1873
spec 3490 5 3491
spec 3485 17 3492
subst 3482 3473 3443 3493 3480
subst 3446 3473 3460 3481 3494
subst 3446 3460 3448 3471 3495
subst 3446 3448 3439 3458 3496
= 3440 3426
= 335 3476
spec 66 17 1873
spec 3499 5 3500
refl 3431
law 3502
subst 3498 69 2844 3501 3503
subst 3442 3443 3439 3497 3504
subst 3441 3431 3439 3505 3503
* 2844 446
* 3444 1
* 17 335
= 3508 3509
spec 3468 17 3469
spec 3510 446 3511
= 3436 3452
refl 3435
law 3514
subst 3513 69 2844 3501 3515
subst 3437 3507 3439 3512 3516
subst 3437 3439 3431 3506 3517
= 1 3436
= 637 2074
imp 3520 89
all 3521
imp 3522 89
+ 2079 127
= 17 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 3523 3529
imp 3530 89
imp 3531 89
imp 2072 3532
imp 3533 89
imp 3534 89
imp 258 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
= 1572 1503
imp 3544 89
all 3545
imp 3546 89
+ 1508 590
= 17 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3547 3553
imp 3554 89
imp 3555 89
imp 1500 3556
imp 3557 89
imp 3558 89
imp 258 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
+ 597 127
= 3568 765
+ 765 446
= 3570 798
= 1023 1087
imp 3572 89
all 3573
imp 3574 89
+ 1092 597
= 17 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
imp 3575 3581
imp 3582 89
imp 3583 89
imp 1083 3584
imp 3585 89
imp 3586 89
imp 258 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
* 335 590
= 3596 127
imp 2932 3597
imp 3567 3598
imp 3595 3599
imp 3571 3600
imp 3015 3601
+ 798 590
= 3603 1036
= 1779 1050
imp 3605 89
all 3606
imp 3607 89
+ 1055 765
= 17 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3608 3614
imp 3615 89
imp 3616 89
imp 1045 3617
imp 3618 89
imp 3619 89
imp 258 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
= 2105 446
imp 2188 3629
imp 1112 3630
imp 3628 3631
imp 3604 3632
imp 3058 3633
all 3634
= 765 0
imp 3070 3636
* 59 1084
= 3638 17
imp 3639 89
imp 1146 3640
imp 3641 89
imp 3642 89
imp 3102 3643
imp 3644 89
imp 3645 89
imp 2684 3646
imp 3647 89
imp 3648 89
imp 3078 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3076 3663
imp 3664 89
imp 3637 3665
imp 3666 89
+ 1036 597
= 3668 1179
imp 2275 1148
imp 2350 3670
imp 1825 3671
imp 3669 3672
imp 3667 3673
all 3674
all 3675
= 2743 1084
imp 3677 89
all 3678
imp 3679 89
= 798 0
imp 3680 3681
+ 1084 1
= 3683 1047
imp 3684 89
all 3685
imp 3686 89
+ 1038 112
= 3688 1790
= 637 2659
imp 3690 89
all 3691
imp 3692 89
+ 2664 127
= 17 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3693 3699
imp 3700 89
imp 3701 89
imp 2656 3702
imp 3703 89
imp 3704 89
imp 258 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
* 59 1047
= 3714 17
imp 3715 89
imp 1146 3716
imp 3717 89
imp 3718 89
imp 3713 3719
imp 3720 89
imp 3721 89
imp 2789 3722
imp 3723 89
imp 3724 89
imp 3689 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3687 3739
imp 3740 89
imp 3682 3741
imp 3742 89
imp 1146 2352
imp 2486 3744
imp 2326 3745
imp 2949 3746
imp 3743 3747
all 3748
all 3749
all 3750
+ 1798 1
= 3752 1047
imp 3753 89
all 3754
imp 3755 89
imp 3756 1028
+ 1047 1
= 3758 1076
imp 3759 89
all 3760
imp 3761 89
+ 1790 112
= 3763 2291
v n22
= 169 3765
imp 3766 89
all 3767
imp 3768 89
imp 3769 297
all 3770
all 3771
s 2649
* 3773 5
s 3774
= 1046 3775
imp 3776 89
all 3777
imp 3778 89
* 1 3775
+ 3780 446
= 17 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 3779 3786
imp 3787 89
imp 3788 89
imp 3772 3789
imp 3790 89
imp 3791 89
imp 258 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
= 637 2764
imp 3801 89
all 3802
imp 3803 89
+ 2769 127
= 17 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3804 3810
imp 3811 89
imp 3812 89
imp 2761 3813
imp 3814 89
imp 3815 89
imp 258 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 1152
imp 3825 89
imp 3826 89
imp 3800 3827
imp 3828 89
imp 3829 89
imp 3764 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3762 3844
imp 3845 89
imp 3757 3846
imp 3847 89
imp 2597 1252
imp 2462 3849
imp 2991 3850
imp 3848 3851
all 3852
all 3853
all 3854
all 3855
+ 2299 1
= 3857 590
imp 3858 89
all 3859
imp 3860 89
imp 3861 1028
= 1030 1038
imp 3863 89
all 3864
imp 3865 89
= 1035 2427
v n23
= 169 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 297
all 3873
all 3874
s 2754
* 3876 5
s 3877
= 1046 3878
imp 3879 89
all 3880
imp 3881 89
* 1 3878
+ 3883 446
= 17 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3882 3889
imp 3890 89
imp 3891 89
imp 3875 3892
imp 3893 89
imp 3894 89
imp 258 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 1155
imp 3904 89
imp 3905 89
imp 3867 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3866 3920
imp 3921 89
imp 3862 3922
imp 3923 89
= 1177 1076
imp 2573 1253
imp 3925 3926
imp 3924 3927
all 3928
all 3929
all 3930
all 3931
all 3932
spec 1262 765 1873
spec 3933 597 3934
spec 3856 446 3935
spec 3751 127 3936
spec 3676 112 3937
spec 3635 17 3938
spec 3602 5 3939
mp 2973 3940 1873
mp 3569 3941 1873
mp 3567 3942 1873
mp 1348 3943 1873
mp 3543 3944 1873
subst 3519 3435 112 3945 3515
subst 3434 3435 3431 3518 3946
imp 2943 2418
imp 2326 2495
imp 3949 89
imp 3950 89
imp 2949 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 2948 3965
imp 3966 89
imp 3948 3967
imp 3968 89
imp 2985 2529
imp 2462 2606
imp 3971 89
imp 3972 89
imp 2991 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 2990 3987
imp 3988 89
imp 3970 3989
imp 3990 89
* 335 597
= 3992 127
imp 2932 3993
imp 3567 3994
imp 3595 3995
imp 3571 3996
imp 3991 3997
imp 3028 3636
imp 2708 3643
imp 4000 89
imp 4001 89
imp 2573 4002
imp 4003 89
imp 4004 89
imp 3034 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 3033 4019
imp 4020 89
imp 3999 4021
imp 4022 89
= 1147 446
imp 2188 4024
imp 1112 4025
imp 3628 4026
imp 3604 4027
imp 4023 4028
all 4029
imp 3070 3681
imp 3102 3719
imp 4032 89
imp 4033 89
imp 2684 4034
imp 4035 89
imp 4036 89
imp 3078 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 3076 4051
imp 4052 89
imp 4031 4053
imp 4054 89
imp 2275 2352
imp 2350 4056
imp 1825 4057
imp 3669 4058
imp 4055 4059
all 4060
all 4061
= 1036 0
imp 3680 4063
* 59 1076
= 4065 17
imp 4066 89
imp 1146 4067
imp 4068 89
imp 4069 89
imp 3713 4070
imp 4071 89
imp 4072 89
imp 2789 4073
imp 4074 89
imp 4075 89
imp 3689 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 3687 4090
imp 4091 89
imp 4064 4092
imp 4093 89
imp 1146 2488
imp 2486 4095
imp 2326 4096
imp 2949 4097
imp 4094 4098
all 4099
all 4100
all 4101
spec 3856 590 3935
spec 4102 127 4103
spec 4062 112 4104
spec 4030 17 4105
spec 3998 5 4106
mp 3969 4107 1873
mp 3569 4108 1873
mp 3567 4109 1873
mp 1348 4110 1873
mp 3543 4111 1873
subst 3433 112 3431 3947 4112
* 5 3461
= 1 3432
* 2844 590
spec 3510 590 3511
* 1 597
= 3432 4118
refl 3430
law 4120
subst 4119 69 2844 3501 4121
subst 3433 4116 4114 4117 4122
subst 4115 3430 4114 4123 4121
* 590 2844
* 597 3444
= 4126 1
* 5 3474
* 597 112
* 17 4129
= 4130 70
= 3425 4118
spec 66 590 1873
spec 4132 17 4133
refl 4128
law 4135
subst 4131 3474 3461 4134 4136
* 5 590
* 4138 17
* 17 597
* 4140 1
* 17 3425
= 4141 4142
spec 3468 590 3469
spec 4143 17 4144
* 590 5
* 4146 17
* 597 17
* 4148 112
= 4149 3476
spec 4132 5 4133
refl 4147
law 4152
subst 4150 4146 4138 4151 4153
= 1 4149
* 4148 1
* 597 70
= 4156 4157
* 765 5
* 4159 1
* 765 59
= 4160 4161
all 4162
spec 86 590 1873
spec 4163 5 4164
spec 4158 17 4165
subst 4155 4147 4125 4166 4153
subst 4127 4147 4139 4154 4167
subst 4127 4139 4128 4145 4168
subst 4127 4128 4114 4137 4169
= 3428 3425
* 590 69
refl 4172
law 4173
subst 4171 69 2844 3501 4174
subst 3429 4125 4114 4170 4175
subst 3429 4114 3430 4124 4176
subst 3429 3430 3431 4113 4177
subst 3427 69 193 1873 4178
mp 3412 3424 4179
mp 3409 1873 4180
intro 4181
gen 4182
mp 3373 3408 4183
intro 4184
dne 4185
mp 3370 1873 4186
intro 4187
gen 4188
mp 3368 3369 4189
intro 4190
dne 4191
mp 3366 1873 4192
intro 4193
gen 4194
mp 3363 3364 4195
intro 4196
dne 4197
mp 3365 1873 4198
intro 4199
gen 4200
mp 3363 3364 4201
intro 4202
dne 4203
mp 37 1873 4204
intro 4205
gen 4206
mp 1310 3361 4207
intro 4208
dne 4209
mp 104 1873 4210
intro 4211
= 1 5
imp 1881 191
imp 1528 1666
imp 4215 89
imp 4216 89
imp 1887 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 1886 4231
imp 4232 89
imp 4214 4233
imp 4234 89
imp 4235 191
imp 1881 4236
= 1572 17
imp 4238 89
all 4239
imp 4240 89
imp 4241 191
= 25 590
imp 4243 89
all 4244
imp 4245 89
= 1177 798
imp 1608 1275
imp 4248 89
imp 4249 89
imp 4247 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4246 4264
imp 4265 89
imp 4242 4266
imp 4267 89
imp 4268 191
imp 4241 4269
all 4270
spec 1300 112 1873
spec 4271 17 4272
spec 4237 1 4273
mp 1305 4274 1873
mp 1427 4275 1873
refl 1
law 4277
subst 4213 1 0 4276 4278
spec 4237 5 4273
mp 1305 4280 1873
mp 1402 4281 1873
subst 1688 0 1 4279 4282
mp 104 1873 4283
intro 4284
mp 3348 4212 4285
intro 4286
dne 4287
intro 4288
intro 4289
gen 4290
gen 4291
gen 4292
gen 4293
mp 1433 3347 4294
intro 4295
mp 1268 1873 1873
intro 4297
intro 4298
mp 1295 1873 4299
intro 4300
dne 4301
mp 1267 4302 1873
intro 4303
intro 4304
gen 4305
gen 4306
gen 4307
mp 1301 4296 4308
intro 4309
mp 1173 1873 1873
intro 4311
intro 4312
mp 1175 1873 4313
intro 4314
dne 4315
mp 1034 4316 3238
= 3435 112
= 3436 127
* 127 112
* 4320 597
= 4321 446
* 446 127
* 4323 765
= 4324 590
* 590 446
* 4326 798
= 4327 1
= 1 597
= 2277 1050
imp 4330 89
all 4331
imp 4332 89
+ 1055 798
= 17 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 4333 4339
imp 4340 89
imp 4341 89
imp 1045 4342
imp 4343 89
imp 4344 89
imp 258 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
= 2413 1800
imp 4354 89
all 4355
imp 4356 89
+ 1805 1036
= 17 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4357 4363
imp 4364 89
imp 4365 89
imp 1797 4366
imp 4367 89
imp 4368 89
imp 258 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
= 740 1800
imp 4378 89
all 4379
imp 4380 89
+ 1805 112
= 17 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4381 4387
imp 4388 89
imp 4389 89
imp 1797 4390
imp 4391 89
imp 4392 89
imp 258 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
= 597 1
imp 4401 4402
imp 4377 4403
= 740 2301
imp 4405 89
all 4406
imp 4407 89
+ 2306 112
= 17 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 4408 4414
imp 4415 89
imp 4416 89
imp 2298 4417
imp 4418 89
imp 4419 89
imp 258 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 104
imp 2597 4429
all 4430
spec 1020 1036 1873
spec 4431 590 4432
spec 4404 17 4433
mp 4353 4434 1873
mp 1075 4435 1873
refl 590
law 4437
subst 4329 590 17 4436 4438
* 1 446
* 4440 798
= 4441 112
= 1 590
= 1779 1087
imp 4444 89
all 4445
imp 4446 89
+ 1092 765
= 17 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 4447 4453
imp 4454 89
imp 4455 89
imp 1083 4456
imp 4457 89
imp 4458 89
imp 258 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
= 740 1050
imp 4468 89
all 4469
imp 4470 89
+ 1055 112
= 17 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4471 4477
imp 4478 89
imp 4479 89
imp 1045 4480
imp 4481 89
imp 4482 89
imp 258 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
= 590 1
imp 4491 4492
imp 4353 4493
imp 4401 104
imp 2486 4495
all 4496
spec 1020 798 1873
spec 4497 446 4498
spec 4494 5 4499
mp 4467 4500 1873
mp 1112 4501 1873
refl 446
law 4503
subst 4443 446 5 4502 4504
* 70 798
= 4506 112
= 1023 1323
imp 4508 89
all 4509
imp 4510 89
+ 1328 597
= 17 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4511 4517
imp 4518 89
imp 4519 89
imp 1320 4520
imp 4521 89
imp 4522 89
imp 258 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
= 1779 1503
imp 4532 89
all 4533
imp 4534 89
+ 1508 765
= 17 4536
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 4535 4541
imp 4542 89
imp 4543 89
imp 1500 4544
imp 4545 89
imp 4546 89
imp 258 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
= 446 1
imp 2412 4556
imp 4555 4557
= 740 1087
imp 4559 89
all 4560
imp 4561 89
+ 1092 112
= 17 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 4562 4568
imp 4569 89
imp 4570 89
imp 1083 4571
imp 4572 89
imp 4573 89
imp 258 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 104
imp 1112 4583
all 4584
spec 1020 597 1873
spec 4585 127 4586
spec 4558 1 4587
mp 4531 4588 1873
imp 589 297
all 4590
all 4591
* 380 5
s 4593
= 637 4594
imp 4595 89
all 4596
imp 4597 89
* 1 4594
+ 4599 127
= 17 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4598 4605
imp 4606 89
imp 4607 89
imp 4592 4608
imp 4609 89
imp 4610 89
imp 258 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
+ 798 597
= 1035 4620
+ 1 127
+ 1 765
= 4622 4623
= 127 765
imp 4624 4625
+ 1 446
= 4627 13
= 446 5
imp 4628 4629
all 4630
spec 46 112 1873
spec 4631 597 4632
spec 4626 798 4633
+ 1036 127
= 4635 1
+ 1036 765
= 1 4637
refl 4620
law 4639
subst 4638 4620 1036 1873 4640
subst 4636 1036 4620 4641 1873
mp 4621 4634 4642
subst 4619 112 597 4643 1873
mp 2275 4589 4644
subst 2049 127 1 4645 2051
subst 4507 1 127 4646 1873
subst 4442 5 446 4505 4647
subst 4328 17 590 4439 4648
intro 4649
mp 1148 1873 1873
intro 4651
intro 4652
mp 1150 1873 4653
intro 4654
dne 4655
mp 1148 4650 4656
intro 4657
intro 3314
intro 4659
mp 1150 1873 4660
intro 4661
dne 4662
mp 1146 4658 4663
intro 4664
mp 1151 1873 1873
intro 4666
intro 4667
mp 1153 1873 4668
intro 4669
dne 4670
mp 1151 4665 4671
intro 4672
mp 1112 1873 1873
intro 4674
intro 4675
mp 1153 1873 4676
intro 4677
dne 4678
mp 1112 4673 4679
intro 4680
mp 1154 1873 1873
intro 4682
intro 4683
mp 1156 1873 4684
intro 4685
dne 4686
mp 1154 4681 4687
intro 4688
mp 1075 1873 1873
intro 4690
intro 4691
mp 1156 1873 4692
intro 4693
dne 4694
mp 1075 4689 4695
intro 4696
mp 1157 1873 1873
intro 4698
intro 4699
mp 1159 1873 4700
intro 4701
dne 4702
mp 1157 4697 4703
intro 4704
mp 1037 1873 1873
intro 4706
intro 4707
mp 1159 1873 4708
intro 4709
dne 4710
mp 1037 4705 4711
intro 4712
mp 1160 4713 1873
mp 4325 1873 4714
intro 4715
gen 4716
mp 1162 1873 4717
intro 4718
dne 4719
mp 4322 1873 4720
intro 4721
gen 4722
mp 1165 1873 4723
intro 4724
dne 4725
mp 4319 1873 4726
intro 4727
gen 4728
mp 1168 1873 4729
intro 4730
dne 4731
mp 4318 1873 4732
intro 4733
gen 4734
mp 1171 4317 4735
intro 4736
dne 4737
intro 4738
intro 4739
intro 4740
intro 4741
intro 4742
gen 4743
gen 4744
gen 4745
gen 4746
gen 4747
gen 4748
gen 4749
mp 1263 4310 4750
intro 4751
= 169 1022
imp 4753 89
all 4754
imp 4755 89
imp 4756 297
all 4757
all 4758
s 638
* 4760 5
s 4761
= 637 4762
imp 4763 89
all 4764
imp 4765 89
* 1 4762
+ 4767 127
= 17 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4766 4773
imp 4774 89
imp 4775 89
imp 4759 4776
imp 4777 89
imp 4778 89
imp 258 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
= 740 4762
imp 4788 89
all 4789
imp 4790 89
+ 4767 112
= 17 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4791 4797
imp 4798 89
imp 4799 89
imp 4759 4800
imp 4801 89
imp 4802 89
imp 258 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 104
imp 4787 4812
all 4813
all 4814
imp 1020 4815
all 4816
= 637 245
imp 4818 89
all 4819
imp 4820 89
+ 250 127
= 17 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4821 4827
imp 4828 89
imp 4829 89
imp 300 4830
imp 4831 89
imp 4832 89
imp 258 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 917 104
imp 4841 4842
all 4843
all 4844
ind 1020
spec 919 1 1873
mp 917 4847 1873
subst 4213 1 51 4848 4278
spec 919 5 1873
mp 4841 4850 1873
subst 1688 51 1 4849 4851
intro 4852
intro 4853
gen 4854
gen 4855
mp 4845 4846 4856
= 17 385
imp 4858 89
imp 1146 4859
imp 4860 89
imp 4861 89
all 4862
= 169 1222
imp 4864 89
all 4865
imp 4866 89
imp 4867 297
all 4868
all 4869
s 848
* 4871 5
s 4872
= 740 4873
imp 4874 89
all 4875
imp 4876 89
* 1 4873
+ 4878 112
= 17 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 4877 4884
imp 4885 89
imp 4886 89
imp 4870 4887
imp 4888 89
imp 4889 89
imp 258 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
= 5 646
imp 4899 89
imp 2099 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4898 4905
spec 988 17 1873
spec 4906 5 4907
mp 4787 4908 1873
= 17 646
imp 4910 89
imp 2099 4911
imp 4912 89
imp 4913 89
all 4914
= 637 4873
imp 4916 89
all 4917
imp 4918 89
+ 4878 127
= 17 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4919 4925
imp 4926 89
imp 4927 89
imp 4870 4928
imp 4929 89
imp 4930 89
imp 258 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
= 169 1187
imp 4940 89
all 4941
imp 4942 89
imp 4943 297
all 4944
all 4945
s 1022
* 4947 5
s 4948
= 740 4949
imp 4950 89
all 4951
imp 4952 89
* 1 4949
+ 4954 112
= 17 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 4953 4960
imp 4961 89
imp 4962 89
imp 4946 4963
imp 4964 89
imp 4965 89
imp 258 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
* 638 1
= 5 4975
imp 4976 89
imp 2932 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4974 4982
spec 988 112 1873
spec 4983 5 4984
mp 4939 4985 1873
* 638 17
= 4987 1
= 1 112
mp 4910 1873 1873
intro 4990
intro 4991
mp 4912 1873 4992
intro 4993
dne 4994
refl 17
law 4996
subst 4989 17 646 4995 4997
= 4987 4975
= 1046 1224
imp 5000 89
all 5001
imp 5002 89
+ 1229 446
= 17 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 5003 5009
imp 5010 89
imp 5011 89
imp 1221 5012
imp 5013 89
imp 5014 89
imp 258 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 2932 1688
imp 5023 5024
imp 2188 104
imp 1372 5026
all 5027
spec 5028 5 1873
spec 5025 1 5029
= 112 643
imp 5031 89
imp 3543 5032
mp 3543 1873 1873
intro 5034
intro 5035
mp 5033 1873 5036
intro 5037
dne 5038
mp 3543 5030 5039
mp 2099 1873 1873
intro 5041
intro 5042
mp 4912 1873 5043
intro 5044
dne 5045
mp 2099 5040 5046
refl 643
law 5048
subst 4999 5 1 5047 5049
subst 4988 646 17 4998 5050
mp 5031 1873 1873
intro 5052
intro 5053
mp 5033 1873 5054
intro 5055
dne 5056
subst 3434 643 17 5051 5057
mp 3365 1873 5058
intro 5059
gen 5060
mp 4915 4986 5061
intro 5062
dne 5063
mp 37 1873 5064
intro 5065
gen 5066
mp 4863 4909 5067
intro 5068
dne 5069
intro 5070
intro 5071
gen 5072
gen 5073
intro 5074
gen 5075
mp 4817 4857 5076
mp 1021 4752 5077
intro 5078
imp 944 326
all 5080
imp 991 5081
all 5082
imp 917 326
all 5084
ind 991
spec 317 0 1873
subst 326 51 1 4849 5087
intro 5088
gen 5089
mp 5085 5086 5090
= 5 385
imp 5092 89
imp 1146 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 4811 5098
spec 988 5 1873
spec 5099 1 5100
mp 944 5101 1873
= 1 17
refl 5
law 5104
subst 5103 5 979 1873 5105
= 313 380
imp 5107 89
all 5108
imp 5109 89
= 313 636
imp 5111 89
all 5112
imp 5113 89
= 313 643
imp 5115 89
all 5116
imp 5117 89
imp 326 5118
imp 5114 5119
spec 333 168 1873
spec 5120 1 5121
spec 317 17 1873
mp 5110 5122 5123
imp 1146 326
spec 5125 1 1873
mp 978 5126 1873
mp 326 5124 5127
subst 326 979 5 5106 5128
intro 5129
mp 980 1873 1873
intro 5131
intro 5132
mp 982 1873 5133
intro 5134
dne 5135
mp 980 5130 5136
intro 5137
mp 978 1873 1873
intro 5139
intro 5140
mp 982 1873 5141
intro 5142
dne 5143
mp 978 5138 5144
intro 5145
mp 983 5146 1873
mp 322 1873 5147
intro 5148
gen 5149
mp 985 5102 5150
intro 5151
dne 5152
intro 5153
gen 5154
intro 5155
gen 5156
mp 5083 5091 5157
mp 992 5079 5158
intro 5159
imp 4863 89
= 112 646
imp 5162 89
imp 2099 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
s 4987
= 7 5169
imp 5170 89
all 5171
imp 5172 89
* 1 5169
+ 5174 5
= 112 5175
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 5173 5180
imp 5181 89
imp 5182 89
all 5183
= 446 270
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 268 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
all 5194
spec 417 5 1873
spec 5195 1 5196
spec 415 112 5197
= 127 4975
imp 5199 89
imp 2932 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
spec 5203 1 1873
= 127 251
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 249 5211
imp 5212 89
= 590 270
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 268 5218
imp 5219 89
= 590 289
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 287 5225
imp 5226 89
imp 5220 5227
imp 1116 5228
all 5229
all 5230
= 169 1121
imp 5232 89
all 5233
imp 5234 89
+ 1126 17
= 127 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5235 5241
imp 5242 89
imp 5243 89
imp 5231 5244
imp 5245 89
imp 5246 89
imp 5213 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
spec 2097 17 1873
* 51 17
s 5254
= 243 5255
imp 5256 89
all 5257
imp 5258 89
* 1 5255
+ 5260 51
= 112 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5259 5266
imp 5267 89
* 281 127
s 5269
= 280 5270
imp 5271 89
all 5272
imp 5273 89
* 1 5270
+ 5275 278
= 446 5276
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 5274 5281
imp 5282 89
imp 822 5283
imp 948 5284
all 5285
all 5286
imp 5287 5183
imp 5288 89
imp 5289 89
imp 5268 5290
imp 5291 89
spec 5250 5 1873
mp 5268 1873 1873
= 740 1222
imp 5295 89
all 5296
imp 5297 89
= 7 462
imp 5299 89
all 5300
imp 5301 89
* 1 462
+ 5303 5
= 590 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5302 5309
imp 5310 89
+ 4594 1
s 380
* 5313 446
s 5314
= 5312 5315
imp 5316 89
all 5317
imp 5318 89
* 1 5315
+ 5320 4593
= 590 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 5319 5326
imp 5327 89
imp 5311 5328
imp 5298 5329
* 281 590
s 5331
= 280 5332
imp 5333 89
all 5334
imp 5335 89
* 1 5332
+ 5337 278
= 597 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 5336 5343
imp 5344 89
imp 606 5345
imp 4943 5346
all 5347
spec 5348 5 1873
spec 5330 1 5349
= 2284 1022
imp 5351 89
all 5352
imp 5353 89
= 740 765
imp 5355 89
all 5356
imp 5357 89
= 2420 5
imp 5359 89
all 5360
imp 5361 89
= 740 5
imp 5363 89
all 5364
imp 5365 89
imp 5362 5366
imp 5358 5367
= 637 5
imp 5369 89
all 5370
imp 5371 89
imp 108 5372
imp 1450 5373
all 5374
spec 125 6 1873
spec 5375 590 5376
spec 5368 848 5377
mp 948 5378 1873
spec 102 590 1873
mp 5354 5379 5380
mp 4756 5350 5381
mp 822 5382 1873
intro 5383
intro 5384
gen 5385
gen 5386
mp 5287 1873 5387
mp 5182 5388 1873
intro 5389
mp 5289 5294 5390
intro 5391
mp 5292 5293 5392
intro 5393
mp 5252 5253 5394
intro 5395
mp 2099 1873 5396
+ 953 1
* 4760 17
s 5399
= 5398 5400
imp 5401 89
all 5402
imp 5403 89
* 1 5400
+ 5405 952
= 112 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5404 5411
imp 5412 89
= 637 5400
imp 5414 89
all 5415
imp 5416 89
+ 5405 127
= 112 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5417 5423
imp 5424 89
* 4871 112
s 5426
= 1046 5427
imp 5428 89
all 5429
imp 5430 89
* 1 5427
+ 5432 446
= 127 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 5431 5438
imp 5439 89
= 7 5427
imp 5441 89
all 5442
imp 5443 89
+ 5432 5
= 127 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5444 5450
imp 5451 89
imp 5452 3434
imp 5440 5453
* 4947 127
s 5455
= 169 5456
imp 5457 89
all 5458
imp 5459 89
* 1 5456
+ 5461 17
= 446 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5460 5467
imp 5468 89
= 7 5456
imp 5470 89
all 5471
imp 5472 89
+ 5461 5
= 446 5474
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 5473 5479
imp 5480 89
imp 5481 104
imp 5469 5482
all 5483
= 169 462
imp 5485 89
all 5486
imp 5487 89
+ 5303 17
= 590 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5488 5494
imp 5495 89
imp 5311 104
imp 5496 5497
all 5498
all 5499
= 597 540
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 538 5505
imp 5506 89
= 597 692
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 691 5512
imp 5513 89
imp 5514 104
imp 5507 5515
all 5516
all 5517
all 5518
spec 705 17 1873
spec 5519 5 5520
spec 5500 636 5521
spec 5484 112 5522
spec 5454 646 5523
mp 5425 5524 1873
= 1046 638
imp 5526 89
all 5527
imp 5528 89
= 1572 848
imp 5530 89
all 5531
imp 5532 89
* 848 112
s 5534
= 7 5535
imp 5536 89
all 5537
imp 5538 89
* 1 5535
+ 5540 5
= 127 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5539 5546
imp 5547 89
+ 1121 1
= 5549 5427
imp 5550 89
all 5551
imp 5552 89
+ 5432 1120
= 127 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5553 5559
imp 5560 89
imp 5548 5561
imp 5533 5562
imp 4756 5284
all 5564
spec 5565 127 1873
spec 5563 1 5566
spec 92 636 1873
mp 5529 5567 5568
mp 5182 5569 1873
mp 5413 5525 5570
mp 5162 5397 5571
intro 5572
mp 5165 5206 5573
intro 5574
mp 5205 1873 5575
intro 5576
gen 5577
mp 5184 5198 5578
intro 5579
dne 5580
intro 5581
mp 932 1873 1873
intro 5583
intro 5584
mp 934 1873 5585
intro 5586
dne 5587
mp 932 5582 5588
intro 5589
mp 855 1873 1873
intro 5591
intro 5592
mp 934 1873 5593
intro 5594
dne 5595
mp 855 5590 5596
intro 5597
mp 935 1873 1873
intro 5599
intro 5600
mp 937 1873 5601
intro 5602
dne 5603
mp 935 5598 5604
intro 5605
mp 258 1873 1873
intro 5607
intro 5608
mp 937 1873 5609
intro 5610
dne 5611
mp 258 5606 5612
intro 5613
mp 938 5614 1873
mp 5168 1873 5615
intro 5616
gen 5617
mp 940 1873 5618
intro 5619
dne 5620
mp 5161 1873 5621
intro 5622
gen 5623
mp 943 1873 5624
intro 5625
dne 5626
intro 5627
gen 5628
gen 5629
mp 989 5160 5630
intro 5631
= 5 51
= 17 51
= 637 5255
imp 5635 89
all 5636
imp 5637 89
+ 5260 127
= 112 5639
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 5638 5644
imp 5645 89
= 7 5255
imp 5647 89
all 5648
imp 5649 89
+ 5260 5
= 112 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5650 5656
imp 5657 89
= 112 1
imp 5658 5659
imp 5646 5660
* 51 112
s 5662
= 169 5663
imp 5664 89
all 5665
imp 5666 89
* 1 5663
+ 5668 17
= 127 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5667 5674
imp 5675 89
= 7 5663
imp 5677 89
all 5678
imp 5679 89
+ 5668 5
= 127 5681
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
imp 5680 5686
imp 5687 89
imp 5688 104
imp 5676 5689
all 5690
= 590 540
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 538 5696
imp 5697 89
= 590 692
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 691 5703
imp 5704 89
imp 5705 104
imp 5698 5706
all 5707
all 5708
all 5709
spec 705 5 1873
spec 5710 1 5711
spec 703 0 5712
spec 5691 17 5713
spec 5661 51 5714
mp 905 5715 1873
mp 258 5716 1873
intro 5717
mp 905 1873 1873
intro 5719
intro 5720
mp 907 1873 5721
intro 5722
dne 5723
mp 905 5718 5724
intro 5725
mp 300 1873 1873
intro 5727
intro 5728
mp 907 1873 5729
intro 5730
dne 5731
mp 300 5726 5732
intro 5733
mp 908 1873 1873
intro 5735
intro 5736
mp 910 1873 5737
intro 5738
dne 5739
mp 908 5734 5740
intro 5741
mp 910 1873 5609
intro 5743
dne 5744
mp 258 5742 5745
intro 5746
mp 911 5747 1873
mp 5634 1873 5748
intro 5749
gen 5750
mp 913 1873 5751
intro 5752
dne 5753
mp 5633 1873 5754
intro 5755
gen 5756
mp 916 1873 5757
intro 5758
dne 5759
intro 5760
gen 5761
mp 920 5632 5762
intro 5763
imp 944 89
all 5765
imp 5766 89
imp 892 5767
all 5768
imp 917 89
all 5770
imp 5771 89
ind 892
spec 5770 51 1873
mp 312 5774 1873
intro 5775
mp 5772 5773 5776
imp 4811 89
all 5778
imp 5779 89
spec 5778 58 1873
* 638 112
s 5782
+ 5783 1
= 5784 4762
imp 5785 89
all 5786
imp 5787 89
+ 4767 5782
= 17 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5788 5794
imp 5795 89
imp 5796 89
imp 4759 5797
imp 5798 89
imp 5799 89
imp 258 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 978 5808
spec 888 5 1873
spec 5809 1 5810
mp 847 5811 1873
mp 886 5781 5812
intro 5813
mp 5780 1873 5814
intro 5815
gen 5816
mp 891 1873 5817
intro 5818
dne 5819
intro 5820
gen 5821
mp 5769 5777 5822
mp 893 5764 5823
intro 5824
* 638 127
s 5826
+ 5827 1
= 5828 4762
imp 5829 89
all 5830
imp 5831 89
+ 4767 5826
= 17 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5832 5838
imp 5839 89
imp 5840 89
imp 4759 5841
imp 5842 89
imp 5843 89
imp 258 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
* 848 446
s 5853
+ 5854 1
= 5855 4873
imp 5856 89
all 5857
imp 5858 89
+ 4878 5853
= 17 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 5859 5865
imp 5866 89
imp 5867 89
imp 4870 5868
imp 5869 89
imp 5870 89
imp 258 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
= 7 459
imp 5880 89
all 5881
imp 5882 89
* 1 459
+ 5884 5
= 590 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 5883 5890
imp 5891 89
imp 5892 277
imp 4867 5893
all 5894
all 5895
imp 5896 89
imp 5867 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 606 277
imp 4943 5905
all 5906
all 5907
imp 5908 89
imp 4962 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
* 380 17
= 798 767
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 764 5923
imp 5924 89
imp 5925 277
imp 758 5926
all 5927
all 5928
imp 5929 89
imp 754 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
all 5938
all 5939
spec 790 5 1873
spec 5940 1 5941
spec 788 380 5942
spec 5917 5918 5943
* 1022 590
s 5945
+ 5946 1
= 5947 4949
imp 5948 89
all 5949
imp 5950 89
+ 4954 5945
= 17 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5951 5957
imp 5958 89
imp 5959 89
imp 4946 5960
imp 5961 89
imp 5962 89
imp 258 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
= 169 1321
imp 5972 89
all 5973
imp 5974 89
imp 5975 297
all 5976
all 5977
* 1222 597
s 5979
+ 5980 1
s 1222
* 5982 5
s 5983
= 5981 5984
imp 5985 89
all 5986
imp 5987 89
* 1 5984
+ 5989 5979
= 17 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5988 5995
imp 5996 89
imp 5997 89
imp 5978 5998
imp 5999 89
imp 6000 89
imp 258 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
= 112 251
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 249 6014
imp 6015 89
= 446 289
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 287 6021
imp 6022 89
imp 5191 6023
imp 4943 6024
all 6025
all 6026
= 112 5952
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
imp 5951 6032
imp 6033 89
imp 6034 89
imp 6027 6035
imp 6036 89
imp 6037 89
imp 6016 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
spec 6007 5 1873
spec 6041 1 1873
= 243 5663
imp 6046 89
all 6047
imp 6048 89
+ 5668 51
= 127 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 6049 6055
imp 6056 89
= 313 848
imp 6058 89
all 6059
imp 6060 89
= 313 1022
imp 6062 89
all 6063
imp 6064 89
* 51 127
s 6066
= 7 6067
imp 6068 89
all 6069
imp 6070 89
* 1 6067
+ 6072 5
= 446 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6071 6078
imp 6079 89
imp 6080 5658
imp 6065 6081
spec 5895 0 1873
spec 6082 51 6083
spec 317 446 1873
mp 6061 6084 6085
mp 6057 6086 1873
mp 258 1873 6087
= 5 597
imp 6089 89
* 281 446
s 6091
= 280 6092
imp 6093 89
all 6094
imp 6095 89
* 1 6092
+ 6097 278
= 590 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 6096 6103
imp 6104 89
+ 281 1
= 6106 1222
imp 6107 89
all 6108
imp 6109 89
+ 5313 1
= 6111 1187
imp 6112 89
all 6113
imp 6114 89
* 5313 590
s 6116
= 7 6117
imp 6118 89
all 6119
imp 6120 89
* 1 6117
+ 6122 5
= 597 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6121 6128
imp 6129 89
* 5313 127
s 6131
= 7 6132
imp 6133 89
all 6134
imp 6135 89
* 1 6132
+ 6137 5
= 446 6138
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 6136 6143
imp 6144 89
imp 6130 6145
imp 6115 6146
imp 774 5892
imp 5975 6148
all 6149
spec 6150 6 1873
spec 6147 58 6151
= 6111 6
imp 6153 89
all 6154
imp 6155 89
imp 5366 6156
spec 175 6 1873
spec 6157 597 6158
mp 1116 6159 1873
mp 6110 6152 6160
= 740 798
imp 6162 89
all 6163
imp 6164 89
* 380 590
s 6166
= 7 6167
imp 6168 89
all 6169
imp 6170 89
* 1 6167
+ 6172 5
= 597 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6171 6178
imp 6179 89
= 5312 6117
imp 6181 89
all 6182
imp 6183 89
+ 6122 4593
= 597 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6184 6190
imp 6191 89
imp 6180 6192
imp 6165 6193
* 281 597
s 6195
= 280 6196
imp 6197 89
all 6198
imp 6199 89
* 1 6196
+ 6201 278
= 765 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 6200 6207
imp 6208 89
imp 774 6209
imp 1218 6210
all 6211
spec 6212 5 1873
spec 6194 1 6213
mp 1116 6214 1873
all 6150
= 169 1501
imp 6217 89
all 6218
imp 6219 89
imp 6220 808
all 6221
all 6222
= 740 1187
imp 6224 89
all 6225
imp 6226 89
imp 699 6180
imp 6227 6228
imp 6223 6229
= 169 1085
imp 6231 89
all 6232
imp 6233 89
* 168 798
s 6235
= 7 6236
imp 6237 89
all 6238
imp 6239 89
* 1 6236
+ 6241 5
= 1036 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6240 6247
imp 6248 89
imp 6249 774
imp 6234 6250
all 6251
all 6252
imp 5892 774
imp 5975 6254
imp 6253 6255
all 6256
* 168 1036
s 6258
= 7 6259
imp 6260 89
all 6261
imp 6262 89
* 1 6259
+ 6264 5
= 1179 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6263 6270
imp 6271 89
imp 6272 807
imp 589 6273
all 6274
all 6275
imp 606 807
imp 815 6277
imp 6276 6278
all 6279
all 6280
* 168 1179
s 6282
= 7 6283
imp 6284 89
all 6285
imp 6286 89
* 1 6283
+ 6288 5
= 1084 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6287 6294
imp 6295 89
= 1036 599
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 596 6301
imp 6302 89
imp 6296 6303
imp 589 6304
all 6305
all 6306
= 765 718
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 716 6312
imp 6313 89
imp 6314 6249
imp 815 6315
imp 6307 6316
all 6317
all 6318
all 6319
* 168 1084
s 6321
= 7 6322
imp 6323 89
all 6324
imp 6325 89
* 1 6322
+ 6327 5
= 1047 6328
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 6326 6333
imp 6334 89
imp 6335 606
imp 589 6336
all 6337
all 6338
imp 822 6272
imp 815 6340
imp 6339 6341
all 6342
all 6343
all 6344
all 6345
= 1076 800
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
imp 797 6351
imp 6352 89
imp 6353 606
imp 589 6354
all 6355
all 6356
= 1084 599
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
imp 596 6362
imp 6363 89
imp 822 6364
imp 815 6365
imp 6357 6366
all 6367
all 6368
all 6369
all 6370
all 6371
spec 831 446 1873
spec 6372 127 6373
spec 6346 112 6374
spec 6320 17 6375
spec 6281 1022 6376
spec 6257 5 6377
spec 6230 1 6378
mp 6216 6379 1873
mp 4867 6380 1873
mp 277 6381 1873
mp 5892 6215 6382
mp 6105 6161 6383
intro 6384
imp 1688 89
imp 6386 5366
imp 121 6387
spec 210 5 1873
spec 6388 597 6389
= 740 6
imp 6391 89
all 6392
imp 6393 89
imp 6394 121
spec 349 5 1873
spec 6395 597 6396
mp 4867 6397 1873
mp 2018 6390 6398
mp 6090 6399 1873
mp 1116 6385 6400
mp 296 1873 6401
intro 6402
* 6 17
s 6404
+ 6405 1
s 6
* 6407 127
s 6408
= 6406 6409
imp 6410 89
all 6411
imp 6412 89
* 1 6409
+ 6414 6404
= 446 6415
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 6413 6420
imp 6421 89
subst 5103 5 597 1873 5105
+ 1189 1
s 1187
* 6425 127
s 6426
= 6424 6427
imp 6428 89
all 6429
imp 6430 89
* 1 6427
+ 6432 1188
= 446 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6431 6438
imp 6439 89
* 1222 112
s 6441
= 7 6442
imp 6443 89
all 6444
imp 6445 89
* 1 6442
+ 6447 5
= 127 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6446 6453
imp 6454 89
= 1023 6442
imp 6456 89
all 6457
imp 6458 89
+ 6447 597
= 127 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6459 6465
imp 6466 89
* 1187 127
s 6468
= 1779 6469
imp 6470 89
all 6471
imp 6472 89
* 1 6469
+ 6474 765
= 446 6475
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
imp 6473 6480
imp 6481 89
= 7 6469
imp 6483 89
all 6484
imp 6485 89
+ 6474 5
= 446 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 6486 6492
imp 6493 89
imp 6494 4402
imp 6482 6495
* 1321 446
s 6497
= 169 6498
imp 6499 89
all 6500
imp 6501 89
* 1 6498
+ 6503 17
= 590 6504
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6502 6509
imp 6510 89
= 7 6498
imp 6512 89
all 6513
imp 6514 89
+ 6503 5
= 590 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6515 6521
imp 6522 89
imp 6523 104
imp 6511 6524
all 6525
= 169 6167
imp 6527 89
all 6528
imp 6529 89
+ 6172 17
= 597 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6530 6536
imp 6537 89
imp 6180 104
imp 6538 6539
all 6540
all 6541
= 765 540
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 538 6547
imp 6548 89
= 765 692
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 691 6554
imp 6555 89
imp 6556 104
imp 6549 6557
all 6558
all 6559
all 6560
spec 705 112 1873
spec 6561 17 6562
spec 6542 597 6563
spec 6526 590 6564
spec 6496 1 6565
* 1222 446
s 6567
= 1023 6568
imp 6569 89
all 6570
imp 6571 89
* 1 6568
+ 6573 597
= 590 6574
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
imp 6572 6579
imp 6580 89
= 1779 1222
imp 6582 89
all 6583
imp 6584 89
= 2277 1187
imp 6586 89
all 6587
imp 6588 89
* 1187 590
s 6590
= 7 6591
imp 6592 89
all 6593
imp 6594 89
* 1 6591
+ 6596 5
= 597 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6595 6602
imp 6603 89
imp 6604 6494
imp 6589 6605
spec 6150 597 1873
spec 6606 590 6607
spec 92 1022 1873
mp 6585 6608 6609
mp 6581 6610 1873
mp 6467 6566 6611
= 169 503
imp 6613 89
all 6614
imp 6615 89
* 1 503
+ 6617 17
= 446 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6616 6623
imp 6624 89
subst 6625 5 597 1873 1873
mp 6455 6612 6626
subst 6440 590 1 6627 1873
subst 6422 597 5 6423 6628
mp 296 1873 6629
intro 6630
mp 6090 6403 6631
intro 6632
dne 6633
intro 6634
intro 6635
gen 6636
gen 6637
mp 4870 1873 6638
mp 5867 6639 1873
intro 6640
mp 5870 6088 6641
intro 6642
mp 5873 6045 6643
intro 6644
mp 6043 6044 6645
intro 6646
intro 6647
mp 5896 1873 1873
intro 6649
intro 6650
mp 5898 1873 6651
intro 6652
dne 6653
mp 5896 6648 6654
intro 6655
mp 5867 1873 1873
intro 6657
intro 6658
mp 5898 1873 6659
intro 6660
dne 6661
mp 5867 6656 6662
intro 6663
mp 5899 6664 1873
mp 6009 1873 6665
intro 6666
gen 6667
mp 5901 1873 6668
intro 6669
dne 6670
mp 5971 1873 6671
intro 6672
gen 6673
mp 5904 5944 6674
intro 6675
dne 6676
intro 6677
mp 754 1873 1873
intro 6679
intro 6680
mp 837 1873 6681
intro 6682
dne 6683
mp 754 6678 6684
intro 6685
mp 835 1873 1873
intro 6687
intro 6688
mp 837 1873 6689
intro 6690
dne 6691
mp 835 6686 6692
intro 6693
mp 838 1873 1873
intro 6695
intro 6696
mp 840 1873 6697
intro 6698
dne 6699
mp 838 6694 6700
intro 6701
mp 840 1873 5609
intro 6703
dne 6704
mp 258 6702 6705
intro 6706
mp 841 6707 1873
mp 5879 1873 6708
intro 6709
gen 6710
mp 843 1873 6711
intro 6712
dne 6713
mp 5852 1873 6714
intro 6715
gen 6716
mp 846 1873 6717
intro 6718
dne 6719
intro 6720
gen 6721
gen 6722
mp 889 5825 6723
intro 6724
* 380 597
s 6726
= 7 6727
imp 6728 89
all 6729
imp 6730 89
* 1 6727
+ 6732 5
= 765 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6731 6738
imp 6739 89
imp 6740 89
all 6741
imp 807 89
all 6743
imp 6744 89
= 1036 270
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 268 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
all 6755
spec 417 590 1873
spec 6756 446 6757
spec 6745 5 6758
= 169 6727
imp 6760 89
all 6761
imp 6762 89
+ 6732 17
= 765 6764
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 6763 6769
imp 6770 89
* 636 765
s 6772
= 7 6773
imp 6774 89
all 6775
imp 6776 89
* 1 6773
+ 6778 5
= 798 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 6777 6784
imp 6785 89
* 636 590
s 6787
= 169 6788
imp 6789 89
all 6790
imp 6791 89
* 1 6788
+ 6793 17
= 597 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6792 6799
imp 6800 89
= 7 6788
imp 6802 89
all 6803
imp 6804 89
+ 6793 5
= 597 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6805 6811
imp 6812 89
imp 6813 104
imp 6801 6814
* 638 597
s 6816
= 169 6817
imp 6818 89
all 6819
imp 6820 89
* 1 6817
+ 6822 17
= 765 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 6821 6828
imp 6829 89
= 7 6817
imp 6831 89
all 6832
imp 6833 89
+ 6822 5
= 765 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6834 6840
imp 6841 89
imp 6842 104
imp 6830 6843
all 6844
* 380 765
s 6846
= 169 6847
imp 6848 89
all 6849
imp 6850 89
* 1 6847
+ 6852 17
= 798 6853
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 6851 6858
imp 6859 89
= 7 6847
imp 6861 89
all 6862
imp 6863 89
+ 6852 5
= 798 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 6864 6870
imp 6871 89
imp 6872 104
imp 6860 6873
all 6874
all 6875
= 1036 540
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 538 6881
imp 6882 89
= 1036 692
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 691 6888
imp 6889 89
imp 6890 104
imp 6883 6891
all 6892
all 6893
all 6894
spec 705 446 1873
spec 6895 127 6896
spec 6876 17 6897
spec 6845 1 6898
spec 6815 5 6899
= 740 127
imp 6901 89
all 6902
imp 6903 89
= 637 446
imp 6905 89
all 6906
imp 6907 89
imp 6786 6813
imp 6908 6909
imp 758 6250
all 6911
spec 6912 17 1873
spec 6910 1 6913
mp 6904 6914 1873
mp 6740 6915 1873
mp 5311 6900 6916
mp 5496 6917 1873
subst 6786 1 5 6918 1873
mp 6771 1873 6919
intro 6920
gen 6921
mp 6742 6759 6922
intro 6923
dne 6924
intro 6925
intro 6926
intro 6927
gen 6928
gen 6929
gen 6930
gen 6931
gen 6932
gen 6933
gen 6934
mp 832 6725 6935
intro 6936
imp 445 365
imp 326 6938
all 6939
+ 446 17
+ 6941 1
= 6942 5
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 6940 6947
imp 6948 89
imp 6949 89
imp 326 6950
imp 6951 89
imp 6952 89
all 6953
+ 1312 1
= 6955 5
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 368 6960
imp 6961 89
imp 6962 89
imp 326 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
spec 378 113 1873
spec 6968 5 6969
imp 807 277
imp 948 6971
all 6972
all 6973
imp 6974 89
imp 1004 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 774 725
imp 758 6984
all 6985
all 6986
imp 6987 89
all 6988
= 1696 5
imp 6990 89
all 6991
imp 6992 89
imp 3357 365
imp 326 6994
all 6995
= 1030 5
imp 6997 89
all 6998
imp 6999 89
imp 807 725
imp 948 7001
all 7002
all 7003
imp 7004 89
all 7005
imp 7006 89
imp 7000 7007
imp 6996 7008
imp 326 7009
imp 6249 725
imp 589 7011
all 7012
all 7013
imp 7014 89
all 7015
imp 7016 89
imp 3214 7017
imp 368 7018
imp 326 7019
all 7020
= 1179 599
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 596 7026
imp 7027 89
imp 7028 725
imp 589 7029
all 7030
all 7031
imp 7032 89
all 7033
imp 7034 89
imp 5362 7035
imp 368 7036
imp 326 7037
all 7038
all 7039
spec 738 127 1873
spec 7040 112 7041
spec 7021 17 7042
spec 7010 1 7043
mp 326 7044 1873
mp 6940 7045 1873
= 1696 6941
imp 7047 89
all 7048
imp 7049 89
= 1030 1312
imp 7051 89
all 7052
imp 7053 89
imp 6959 7000
imp 7054 7055
= 2284 17
imp 7057 89
all 7058
imp 7059 89
imp 108 3214
imp 7060 7061
all 7062
+ 127 5
spec 125 127 1873
spec 7063 7064 7065
spec 7056 1 7066
= 7064 7064
spec 7048 5 1873
refl 7064
law 7070
mp 7068 7069 7071
intro 7072
mp 7050 7067 7073
mp 6946 7074 1873
mp 6993 7046 7075
= 1046 1121
imp 7077 89
all 7078
imp 7079 89
+ 1126 446
= 17 7081
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 7080 7086
imp 7087 89
imp 6249 277
imp 1116 7089
all 7090
all 7091
imp 7092 89
imp 7088 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
= 637 5783
imp 7102 89
all 7103
imp 7104 89
* 1 5783
+ 7106 127
= 5 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7105 7112
imp 7113 89
= 127 5885
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 5883 7119
imp 7120 89
= 112 5885
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 5883 7126
imp 7127 89
imp 7121 7128
imp 948 7129
all 7130
all 7131
imp 7132 89
imp 7114 7133
imp 7134 89
imp 7135 89
all 7136
imp 3357 494
imp 326 7138
all 7139
= 8 590
imp 7141 89
all 7142
imp 7143 89
imp 7144 575
imp 326 7145
all 7146
* 848 127
s 7148
= 169 7149
imp 7150 89
all 7151
imp 7152 89
* 1 7149
+ 7154 17
= 5 7155
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 7153 7160
imp 7161 89
= 446 599
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 596 7167
imp 7168 89
imp 7169 613
imp 1116 7170
all 7171
all 7172
imp 7173 89
imp 7162 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 361 7179
imp 7147 7180
imp 571 7181
imp 361 450
imp 326 7183
all 7184
= 5 5489
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 5488 7190
imp 7191 89
= 590 767
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 764 7197
imp 7198 89
= 112 767
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 764 7204
imp 7205 89
imp 7199 7206
imp 589 7207
all 7208
all 7209
imp 7210 89
imp 7192 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 445 7216
imp 7185 7217
imp 441 7218
all 7219
spec 629 1 1873
spec 628 5 7221
spec 7220 112 7222
spec 7182 17 7223
mp 322 7224 1873
mp 7140 7225 1873
= 6955 17
imp 7227 89
all 7228
imp 7229 89
= 113 1312
imp 7231 89
all 7232
imp 7233 89
= 128 3568
imp 7235 89
all 7236
imp 7237 89
+ 3568 1
= 7239 5
imp 7240 89
all 7241
imp 7242 89
imp 7243 710
imp 7238 7244
= 1696 17
imp 7246 89
all 7247
imp 7248 89
imp 108 6993
imp 7249 7250
all 7251
spec 125 17 1873
spec 7252 6941 7253
spec 7245 5 7254
+ 17 446
= 7256 6941
spec 7232 446 1873
+ 1 112
= 113 7259
spec 15 17 1873
spec 7260 446 7261
mp 7257 7258 7262
intro 7263
mp 7234 7255 7264
mp 7230 7265 1873
mp 117 7226 7266
= 1572 2074
imp 7268 89
all 7269
imp 7270 89
+ 2079 590
= 17 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7271 7277
imp 7278 89
imp 6272 277
imp 2069 7280
all 7281
all 7282
imp 7283 89
imp 7279 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
spec 7290 1 1873
imp 807 7128
imp 948 7294
all 7295
all 7296
imp 7297 89
imp 7114 7298
imp 7299 89
spec 7096 17 1873
mp 7114 1873 1873
= 446 6173
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 6171 7307
imp 7308 89
= 127 6173
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 6171 7314
imp 7315 89
imp 7309 7316
imp 5358 7317
= 446 767
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 764 7323
imp 7324 89
imp 7199 7325
imp 2069 7326
all 7327
spec 7328 5 1873
spec 7318 1 7329
mp 948 7330 1873
* 380 798
s 7332
= 7 7333
imp 7334 89
all 7335
imp 7336 89
* 1 7333
+ 7338 5
= 1036 7339
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 7337 7344
imp 7345 89
imp 7346 7309
imp 5358 7347
imp 6272 7199
imp 2069 7349
all 7350
spec 7351 5 1873
spec 7348 1 7352
mp 948 7353 1873
mp 807 7354 1873
mp 7121 7331 7355
intro 7356
intro 7357
gen 7358
gen 7359
mp 7297 7302 7360
intro 7361
mp 7300 7301 7362
intro 7363
mp 7098 7293 7364
intro 7365
intro 7366
mp 7132 1873 1873
intro 7368
intro 7369
mp 7134 1873 7370
intro 7371
dne 7372
mp 7132 7367 7373
intro 7374
intro 7302
intro 7376
mp 7134 1873 7377
intro 7378
dne 7379
mp 7114 7375 7380
intro 7381
mp 7135 7382 1873
mp 7292 1873 7383
intro 7384
gen 7385
mp 7137 7267 7386
intro 7387
dne 7388
mp 7101 1873 7389
intro 7390
gen 7391
mp 6989 7076 7392
intro 7393
dne 7394
intro 7395
mp 6946 1873 1873
intro 7397
intro 7398
mp 6948 1873 7399
intro 7400
dne 7401
mp 6946 7396 7402
intro 7403
mp 6940 1873 1873
intro 7405
intro 7406
mp 6948 1873 7407
intro 7408
dne 7409
mp 6940 7404 7410
intro 7411
mp 6949 1873 1873
intro 7413
intro 7414
mp 6951 1873 7415
intro 7416
dne 7417
mp 6949 7412 7418
intro 7419
mp 326 1873 1873
intro 7421
intro 7422
mp 6951 1873 7423
intro 7424
dne 7425
mp 326 7420 7426
intro 7427
mp 6952 7428 1873
mp 6983 1873 7429
intro 7430
gen 7431
mp 6954 6970 7432
intro 7433
dne 7434
gen 7435
gen 7436
gen 7437
gen 7438
mp 791 6937 7439
intro 7440
= 169 127
imp 7442 89
all 7443
imp 7444 89
imp 774 7128
imp 7445 7446
all 7447
all 7448
imp 7449 89
all 7450
imp 7451 89
imp 361 7452
all 7453
= 25 17
imp 7455 89
all 7456
imp 7457 89
spec 7453 5 1873
spec 92 5 1873
mp 7458 7459 7460
intro 7461
= 169 636
imp 7463 89
all 7464
imp 7465 89
imp 7466 7446
all 7467
all 7468
imp 7469 89
all 7470
imp 7471 89
imp 501 7472
imp 7453 7473
all 7474
= 2 17
imp 7476 89
all 7477
imp 7478 89
imp 262 726
all 7480
all 7481
imp 7482 89
all 7483
imp 7484 89
imp 7479 7485
ind 7453
= 0 270
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
imp 268 7492
imp 7493 89
imp 5892 7494
imp 262 7495
all 7496
all 7497
spec 7483 0 1873
= 169 17
imp 7500 89
all 7501
imp 7502 89
spec 181 5 1873
= 740 0
imp 7505 89
all 7506
imp 7507 89
imp 97 5366
imp 7508 7509
spec 5375 0 5376
spec 7510 5 7511
mp 262 7512 1873
spec 97 5 1873
mp 7479 7513 7514
mp 7503 7504 7515
intro 7516
dne 7517
intro 7518
intro 7519
gen 7520
gen 7521
mp 7498 7499 7522
intro 7523
intro 7524
mp 7486 7487 7525
mp 361 1873 1873
= 169 638
imp 7528 89
all 7529
imp 7530 89
imp 807 613
imp 7531 7532
all 7533
all 7534
imp 7535 89
all 7536
imp 7537 89
imp 6180 89
all 7539
imp 774 89
all 7541
imp 7542 89
= 798 270
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 268 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
all 7553
spec 417 446 1873
spec 7554 127 7555
spec 7543 5 7556
imp 6249 7206
imp 852 7558
all 7559
all 7560
imp 7561 89
all 7562
imp 7563 89
* 636 446
s 7565
= 169 7566
imp 7567 89
all 7568
imp 7569 89
* 1 7566
+ 7571 17
= 5 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7570 7577
imp 7578 89
imp 7325 7206
imp 758 7580
all 7581
all 7582
imp 7583 89
imp 7579 7584
imp 7585 89
imp 7586 89
all 7587
= 313 446
imp 7589 89
all 7590
imp 7591 89
= 59 590
imp 7593 89
all 7594
imp 7595 89
imp 3357 7596
imp 326 7597
all 7598
* 638 590
s 7600
= 169 7601
imp 7602 89
all 7603
imp 7604 89
* 1 7601
+ 7606 17
= 5 7607
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 7605 7612
imp 7613 89
= 590 800
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 797 7619
imp 7620 89
= 112 800
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 797 7626
imp 7627 89
imp 7621 7628
imp 948 7629
all 7630
all 7631
imp 7632 89
imp 7614 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 3357 7638
imp 7599 7639
imp 7592 7640
= 313 590
imp 7642 89
all 7643
imp 7644 89
= 59 597
imp 7646 89
all 7647
imp 7648 89
imp 361 7649
imp 326 7650
all 7651
= 5 6764
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 6763 7657
imp 7658 89
= 597 6242
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 6240 7664
imp 7665 89
= 112 6242
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 6240 7671
imp 7672 89
imp 7666 7673
imp 589 7674
all 7675
all 7676
imp 7677 89
imp 7659 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7144 7683
imp 7652 7684
imp 7645 7685
all 7686
= 765 599
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 596 7692
imp 7693 89
imp 7694 613
imp 589 7695
all 7696
all 7697
imp 7698 89
imp 585 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 361 7704
imp 578 7705
imp 571 7706
all 7707
all 7708
spec 629 5 1873
spec 7709 112 7710
spec 7687 17 7711
spec 7641 1 7712
mp 441 7713 1873
= 8 597
imp 7715 89
all 7716
imp 7717 89
imp 7718 7596
imp 326 7719
spec 7720 1 1873
mp 326 7721 1873
= 25 446
imp 7723 89
all 7724
imp 7725 89
imp 6993 108
imp 7726 7727
spec 125 1 1873
spec 124 112 7729
spec 7728 446 7730
mp 445 7731 1873
mp 1582 7732 1873
mp 7144 7722 7733
intro 7734
intro 7735
gen 7736
mp 453 7714 7737
= 2284 127
imp 7739 89
all 7740
imp 7741 89
imp 5362 108
imp 2018 7743
spec 124 590 7729
spec 7744 112 7745
* 636 597
s 7747
= 7 7748
imp 7749 89
all 7750
imp 7751 89
* 1 7748
+ 7753 5
= 765 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7752 7759
imp 7760 89
= 8 765
imp 7762 89
all 7763
imp 7764 89
imp 7761 7765
= 8 798
imp 7767 89
all 7768
imp 7769 89
imp 807 7770
all 7771
= 8 1036
imp 7773 89
all 7774
imp 7775 89
imp 6752 7776
all 7777
all 7778
spec 634 590 1873
spec 7779 446 7780
spec 7772 17 7781
spec 7766 1 7782
mp 6180 7783 1873
mp 7718 7746 7784
mp 7742 7785 1873
mp 445 7738 7786
imp 6272 7628
imp 4756 7788
all 7789
all 7790
imp 7791 89
all 7792
imp 7793 89
spec 7792 1 1873
= 5 446
imp 7796 89
= 740 597
imp 7798 89
all 7799
imp 7800 89
= 590 6865
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 6864 7806
imp 7807 89
= 127 6865
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 6864 7813
imp 7814 89
imp 7808 7815
imp 7801 7816
= 446 6242
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 6240 7822
imp 7823 89
imp 7666 7824
imp 1116 7825
all 7826
spec 7827 5 1873
spec 7817 1 7828
mp 758 7829 1873
* 380 1036
s 7831
= 7 7832
imp 7833 89
all 7834
imp 7835 89
* 1 7832
+ 7837 5
= 1179 7838
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 7836 7843
imp 7844 89
imp 7845 7808
imp 7801 7846
imp 6296 7666
imp 1116 7848
all 7849
spec 7850 5 1873
spec 7847 1 7851
mp 758 7852 1873
mp 6249 7853 1873
mp 7325 7830 7854
intro 7855
spec 6388 446 6389
spec 6395 446 6396
mp 852 7858 1873
mp 4246 7857 7859
mp 7797 7860 1873
mp 758 7856 7861
mp 7206 1873 7862
intro 7863
* 6 765
s 7865
= 169 7866
imp 7867 89
all 7868
imp 7869 89
* 1 7866
+ 7871 17
= 127 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7870 7877
imp 7878 89
subst 5103 5 446 1873 5105
* 848 798
s 7881
= 7 7882
imp 7883 89
all 7884
imp 7885 89
* 1 7882
+ 7887 5
= 1036 7888
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
imp 7886 7893
imp 7894 89
* 1022 765
s 7896
= 7 7897
imp 7898 89
all 7899
imp 7900 89
* 1 7897
+ 7902 5
= 127 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7901 7908
imp 7909 89
= 637 7882
imp 7911 89
all 7912
imp 7913 89
+ 7887 127
= 1036 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7914 7920
imp 7921 89
* 1022 1036
s 7923
= 1046 7924
imp 7925 89
all 7926
imp 7927 89
* 1 7924
+ 7929 446
= 1179 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7928 7935
imp 7936 89
= 7 7924
imp 7938 89
all 7939
imp 7940 89
+ 7929 5
= 1179 7942
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 7941 7947
imp 7948 89
imp 7949 3434
imp 7937 7950
* 1222 1179
s 7952
= 169 7953
imp 7954 89
all 7955
imp 7956 89
* 1 7953
+ 7958 17
= 1084 7959
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 7957 7964
imp 7965 89
= 7 7953
imp 7967 89
all 7968
imp 7969 89
+ 7958 5
= 1084 7971
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 7970 7976
imp 7977 89
imp 7978 104
imp 7966 7979
all 7980
* 380 1084
s 7982
= 169 7983
imp 7984 89
all 7985
imp 7986 89
* 1 7983
+ 7988 17
= 1047 7989
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 7987 7994
imp 7995 89
= 7 7983
imp 7997 89
all 7998
imp 7999 89
+ 7988 5
= 1047 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
imp 8000 8006
imp 8007 89
imp 8008 104
imp 7996 8009
all 8010
all 8011
= 1076 540
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
imp 538 8017
imp 8018 89
= 1076 692
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
imp 691 8024
imp 8025 89
imp 8026 104
imp 8019 8027
all 8028
all 8029
all 8030
spec 705 798 1873
spec 8031 765 8032
spec 8012 446 8033
spec 7981 112 8034
spec 7951 1 8035
mp 7922 8036 1873
mp 7895 8037 1873
subst 7910 112 1 8038 1873
intro 8039
* 6 1036
s 8041
= 169 8042
imp 8043 89
all 8044
imp 8045 89
* 1 8042
+ 8047 17
= 1179 8048
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
imp 8046 8053
imp 8054 89
subst 4443 446 5 7880 4504
subst 8055 5 446 8056 1873
mp 7895 8040 8057
subst 7879 446 5 7880 8058
mp 7206 1873 8059
intro 8060
mp 7797 7864 8061
intro 8062
dne 8063
intro 8064
intro 8065
gen 8066
gen 8067
mp 7561 7795 8068
intro 8069
intro 8070
mp 7583 1873 1873
intro 8072
intro 8073
mp 7585 1873 8074
intro 8075
dne 8076
mp 7583 8071 8077
intro 8078
mp 7579 1873 1873
intro 8080
intro 8081
mp 7585 1873 8082
intro 8083
dne 8084
mp 7579 8079 8085
intro 8086
mp 7586 8087 1873
mp 7794 1873 8088
intro 8089
gen 8090
mp 7588 7787 8091
intro 8092
dne 8093
mp 7564 1873 8094
intro 8095
gen 8096
mp 7540 7557 8097
intro 8098
dne 8099
mp 7538 1873 8100
intro 8101
gen 8102
mp 7451 7527 8103
intro 8104
dne 8105
intro 8106
= 25 168
imp 8108 89
all 8109
imp 8110 89
imp 186 108
imp 8111 8112
spec 124 193 7729
spec 8113 17 8114
spec 102 1 1873
mp 102 8115 8116
mp 501 8117 1873
mp 361 8107 8118
intro 8119
intro 8120
gen 8121
mp 7475 7526 8122
mp 7454 7462 8123
intro 8124
intro 8125
intro 8126
gen 8127
gen 8128
gen 8129
gen 8130
mp 739 7441 8131
intro 8132
+ 548 5
= 8134 446
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
imp 691 8139
imp 8140 89
+ 548 17
= 8142 446
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
imp 538 8147
imp 8148 89
= 740 7566
imp 8150 89
all 8151
imp 8152 89
* 7566 1
+ 8154 112
= 8155 590
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 8153 8160
imp 8161 89
= 7 7566
imp 8163 89
all 8164
imp 8165 89
+ 8154 5
= 8167 590
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8166 8172
imp 8173 89
imp 8174 1688
imp 8162 8175
* 7601 1
+ 8177 17
= 8178 597
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 7605 8183
imp 8184 89
= 7 7601
imp 8186 89
all 8187
imp 8188 89
+ 8177 5
= 8190 597
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8189 8195
imp 8196 89
imp 8197 104
imp 8185 8198
all 8199
= 662 765
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
imp 661 8205
imp 8206 89
= 386 765
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 384 8212
imp 8213 89
imp 8214 104
imp 8207 8215
all 8216
all 8217
spec 681 127 1873
spec 8218 263 8219
spec 8200 5 8220
spec 8176 1 8221
+ 7571 5
= 590 8223
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 8166 8228
imp 8229 89
imp 8230 8174
* 592 1
+ 8232 5
= 8233 597
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
imp 596 8238
imp 8239 89
imp 606 8240
all 8241
= 765 270
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 268 8247
imp 8248 89
= 400 765
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 268 8254
imp 8255 89
imp 8249 8256
all 8257
all 8258
spec 686 127 1873
spec 8259 112 8260
spec 8242 17 8261
spec 8231 5 8262
mp 547 8263 1873
mp 8149 8222 8264
spec 8231 1 8262
mp 699 8266 1873
mp 8141 8265 8267
intro 8268
intro 8269
gen 8270
gen 8271
gen 8272
gen 8273
gen 8274
mp 706 8133 8275
intro 8276
mp 268 1873 1873
intro 8278
intro 8279
mp 276 1873 8280
intro 8281
dne 8282
mp 268 1873 8283
mp 274 1873 1873
intro 8285
intro 8286
mp 276 1873 8287
intro 8288
dne 8289
spec 8144 1 1873
* 506 5
+ 8292 17
= 8293 1
subst 2049 127 270 1873 2051
= 8293 42
= 548 539
spec 66 264 1873
spec 8297 1 8298
refl 400
law 8300
subst 8296 399 269 8299 8301
subst 8294 270 127 8295 8302
mp 401 8291 8303
intro 8304
mp 8146 1873 8305
intro 8306
gen 8307
mp 273 8290 8308
intro 8309
dne 8310
mp 404 8284 8311
intro 8312
intro 8313
gen 8314
gen 8315
gen 8316
gen 8317
mp 687 8277 8318
intro 8319
imp 648 89
all 8321
+ 643 17
= 644 8323
= 4622 7259
imp 8325 3366
spec 4631 17 4632
spec 8326 643 8327
+ 4987 127
= 8329 1
+ 4975 112
+ 4987 112
= 8331 8332
imp 361 1688
imp 121 8334
spec 214 5 1873
spec 8335 1 8336
= 740 638
imp 8338 89
all 8339
imp 8340 89
= 637 848
imp 8342 89
all 8343
imp 8344 89
+ 952 112
= 8346 590
+ 4975 127
= 8348 590
imp 8349 204
imp 8347 8350
imp 8345 8351
= 1046 1022
imp 8353 89
all 8354
imp 8355 89
+ 1120 127
= 8357 597
* 848 1
+ 8359 446
= 8360 597
imp 8361 204
imp 8358 8362
imp 8356 8363
all 8364
= 1572 1222
imp 8366 89
all 8367
imp 8368 89
+ 2073 446
= 8370 765
* 1022 1
+ 8372 17
= 8373 765
imp 8374 204
imp 8371 8375
imp 8369 8376
all 8377
all 8378
= 637 1187
imp 8380 89
all 8381
imp 8382 89
+ 1223 112
= 8384 798
* 1222 1
+ 8386 17
= 8387 798
imp 8388 204
imp 8385 8389
imp 8383 8390
all 8391
all 8392
all 8393
= 644 1036
= 647 1036
imp 8396 204
imp 8395 8397
imp 642 8398
all 8399
all 8400
all 8401
all 8402
spec 656 446 1873
spec 8403 127 8404
spec 8394 17 8405
spec 8379 112 8406
spec 8365 1 8407
spec 8352 5 8408
mp 8341 8409 1873
mp 648 8410 1873
mp 645 8411 1873
mp 108 8337 8412
= 1046 848
imp 8414 89
all 8415
imp 8416 89
= 8329 590
= 8331 590
imp 8419 361
imp 8418 8420
imp 8417 8421
= 1572 1022
imp 8423 89
all 8424
imp 8425 89
+ 1120 446
= 8427 597
+ 8359 127
= 8429 597
imp 8430 204
imp 8428 8431
imp 8426 8432
all 8433
= 1023 1222
imp 8435 89
all 8436
imp 8437 89
+ 2073 590
= 8439 765
imp 8440 8375
imp 8438 8441
all 8442
all 8443
spec 8394 112 8405
spec 8444 17 8445
spec 8434 5 8446
spec 8422 1 8447
mp 642 8448 1873
mp 645 8449 1873
mp 648 8450 1873
mp 204 8413 8451
subst 5103 5 1 8452 5105
subst 4213 1 5 8453 4278
refl 8323
law 8455
subst 8333 5 1 8454 8456
= 1 8346
refl 647
law 8459
subst 8458 647 446 1873 8460
subst 4492 647 8323 8457 8461
subst 8330 446 8323 8462 1873
mp 8324 8328 8463
mp 3365 1873 8464
intro 8465
gen 8466
mp 8322 1873 8467
intro 8468
dne 8469
mp 37 1873 8470
intro 8471
gen 8472
mp 665 1873 8473
intro 8474
dne 8475
intro 8476
mp 673 1873 1873
intro 8478
intro 8479
mp 675 1873 8480
intro 8481
dne 8482
mp 673 8477 8483
intro 8484
mp 384 1873 1873
intro 8486
intro 8487
mp 675 1873 8488
intro 8489
dne 8490
mp 384 8485 8491
intro 8492
mp 676 8493 1873
intro 8494
mp 666 1873 1873
intro 8496
intro 8497
mp 668 1873 8498
intro 8499
dne 8500
mp 666 8495 8501
intro 8502
mp 661 1873 1873
intro 8504
intro 8505
mp 668 1873 8506
intro 8507
dne 8508
mp 661 8503 8509
intro 8510
mp 669 8511 1873
intro 8512
intro 8513
gen 8514
gen 8515
gen 8516
gen 8517
mp 682 8320 8518
intro 8519
s 8329
+ 8521 1
= 8522 8329
imp 8523 89
all 8524
imp 8525 89
spec 181 644 1873
+ 8346 1
= 8528 8329
imp 8529 89
all 8530
imp 8531 89
= 8522 8346
imp 8533 89
all 8534
imp 8535 89
+ 5534 446
s 8537
+ 8538 1
* 848 17
+ 8540 127
= 8539 8541
imp 8542 89
all 8543
imp 8544 89
+ 8541 1
= 8546 5
imp 8547 89
all 8548
imp 8549 89
= 8539 5
imp 8551 89
all 8552
imp 8553 89
imp 8550 8554
imp 8545 8555
* 1022 127
+ 8557 590
s 8558
+ 8559 1
= 8560 17
imp 8561 89
all 8562
imp 8563 89
= 8560 5
imp 8565 89
all 8566
imp 8567 89
imp 108 8568
imp 8564 8569
all 8570
s 644
spec 125 8572 1873
spec 8571 647 8573
spec 8556 644 8574
+ 4987 638
+ 8576 1
= 8577 8346
imp 8578 89
all 8579
imp 8580 89
= 8522 8576
imp 8582 89
all 8583
imp 8584 89
+ 5534 848
= 8539 8586
imp 8587 89
all 8588
imp 8589 89
+ 8586 1
= 8591 5
imp 8592 89
all 8593
imp 8594 89
imp 8595 8554
imp 8590 8596
+ 643 636
spec 8571 8598 8573
spec 8597 647 8599
+ 4987 636
+ 8601 1
= 8602 8576
imp 8603 89
all 8604
imp 8605 89
= 8522 8601
imp 8607 89
all 8608
imp 8609 89
+ 5534 638
= 8539 8611
imp 8612 89
all 8613
imp 8614 89
+ 8611 1
= 8616 5
imp 8617 89
all 8618
imp 8619 89
imp 8620 8554
imp 8615 8621
+ 643 380
spec 8571 8623 8573
spec 8622 8598 8624
= 8572 8623
= 8521 1
imp 8627 8554
spec 110 8572 1873
spec 8628 8623 8629
= 1 8601
addS 643 112
law 8632
refl 8623
law 8634
subst 8631 8623 8572 8633 8635
mp 8626 8630 8636
mp 8610 8625 8637
+ 4987 1
= 8639 4987
imp 8640 89
all 8641
imp 8642 89
+ 5534 1
= 8644 5534
imp 8645 89
all 8646
imp 8647 89
+ 5534 5
= 8616 8649
imp 8650 89
all 8651
imp 8652 89
imp 3352 8653
imp 8648 8654
+ 8557 1
= 8656 8557
imp 8657 89
all 8658
imp 8659 89
+ 8557 17
+ 8661 1
+ 8557 5
= 8662 8663
imp 8664 89
all 8665
imp 8666 89
imp 108 8667
imp 8660 8668
all 8669
+ 6567 1
= 8671 112
imp 8672 89
all 8673
imp 8674 89
+ 6567 17
+ 8676 1
= 8677 135
imp 8678 89
all 8679
imp 8680 89
imp 108 8681
imp 8675 8682
all 8683
all 8684
spec 144 643 1873
spec 8685 643 8686
spec 8670 380 8687
spec 8655 636 8688
spec 92 643 1873
mp 8643 8689 8690
mp 642 8691 1873
mp 8606 8638 8692
mp 8585 8600 8693
+ 952 1
= 8695 8346
imp 8696 89
all 8697
imp 8698 89
= 8577 952
imp 8700 89
all 8701
imp 8702 89
= 8591 8540
imp 8704 89
all 8705
imp 8706 89
+ 8540 1
= 8708 5
imp 8709 89
all 8710
imp 8711 89
imp 8712 8595
imp 8707 8713
+ 8557 1022
+ 8715 1
= 8716 17
imp 8717 89
all 8718
imp 8719 89
= 8716 5
imp 8721 89
all 8722
imp 8723 89
imp 108 8724
imp 8720 8725
all 8726
spec 125 8598 1873
spec 8727 646 8728
spec 8714 647 8729
* 638 168
+ 8731 1
= 8732 952
imp 8733 89
all 8734
imp 8735 89
= 8577 8731
imp 8737 89
all 8738
imp 8739 89
* 848 380
= 8591 8741
imp 8742 89
all 8743
imp 8744 89
+ 8741 1
= 8746 5
imp 8747 89
all 8748
imp 8749 89
imp 8750 8595
imp 8745 8751
* 636 6
spec 8727 8753 8728
spec 8752 646 8754
= 8598 8753
= 8576 1
imp 8757 8595
spec 110 8598 1873
spec 8758 8753 8759
= 1 8731
mulS 636 5
law 8762
refl 8753
law 8764
subst 8761 8753 8598 8763 8765
mp 8756 8760 8766
mp 8740 8755 8767
= 8746 1120
imp 8769 89
all 8770
imp 8771 89
imp 5366 8772
imp 5533 8773
= 1023 1022
imp 8775 89
all 8776
imp 8777 89
* 1022 17
+ 8779 1
= 8780 2073
imp 8781 89
all 8782
imp 8783 89
imp 108 8784
imp 8778 8785
all 8786
* 1222 17
+ 8788 1
= 8789 148
imp 8790 89
all 8791
imp 8792 89
imp 108 8793
imp 1783 8794
all 8795
all 8796
spec 157 636 1873
spec 8797 636 8798
spec 8787 6 8799
spec 8774 1 8800
mp 5529 8801 5568
mp 186 8802 1873
mp 8736 8768 8803
mp 8703 8730 8804
= 647 647
spec 8697 17 1873
mp 8806 8807 8460
intro 8808
mp 8699 8805 8809
mp 8581 8694 8810
mp 8536 8575 8811
= 647 644
= 8346 1
imp 8814 8550
spec 110 647 1873
spec 8815 644 8816
= 1 8329
refl 644
law 8819
subst 8818 644 446 1873 8820
subst 8814 446 644 8821 1873
mp 8813 8817 8822
mp 8532 8812 8823
mp 8526 8527 8824
intro 8825
imp 204 89
spec 236 1 1873
spec 235 5 8828
mp 8827 8829 1873
mp 186 8826 8830
intro 8831
dne 8832
intro 8833
intro 8834
intro 8835
gen 8836
gen 8837
gen 8838
gen 8839
gen 8840
gen 8841
mp 657 8520 8842
intro 8843
+ 5 269
= 8845 127
spec 7724 269 1873
* 5 506
+ 17 8848
= 8849 1
= 25 42
spec 15 5 1873
spec 8851 269 8852
subst 8850 270 127 8295 8853
mp 8846 8847 8854
intro 8855
mp 7726 1873 8856
intro 8857
gen 8858
mp 273 8290 8859
intro 8860
dne 8861
intro 8862
gen 8863
gen 8864
gen 8865
gen 8866
mp 635 8844 8867
intro 8868
= 7 127
imp 8870 89
all 8871
imp 8872 89
* 6 446
s 8874
* 8875 1
* 7566 17
s 8877
= 8876 8878
imp 8879 89
all 8880
imp 8881 89
imp 8873 8882
all 8883
imp 8884 89
all 8885
imp 204 450
imp 326 8887
all 8888
* 6 590
s 8890
* 8891 1
* 6167 17
s 8893
= 8892 8894
imp 8895 89
all 8896
imp 8897 89
imp 501 8898
all 8899
imp 8900 89
all 8901
imp 8902 89
imp 8889 8903
imp 441 8904
spec 520 17 1873
spec 8905 5 8906
mp 571 8907 1873
mp 578 8908 1873
+ 7571 112
= 5 8910
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
imp 8153 8915
imp 8916 89
imp 774 7206
imp 758 8918
all 8919
all 8920
imp 8921 89
imp 8917 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
s 8292
* 505 446
+ 8929 17
* 8928 8930
+ 446 8931
= 8932 540
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
imp 538 8937
imp 8938 89
* 7601 112
s 8940
* 7600 597
+ 8942 127
* 8941 8943
+ 597 8944
= 8945 599
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 596 8950
imp 8951 89
imp 606 8952
imp 589 8953
all 8954
all 8955
imp 8956 89
imp 8939 8957
imp 8958 89
s 399
* 263 127
+ 8961 5
* 8960 8962
+ 127 8963
spec 8925 8964 1873
= 25 505
imp 8966 89
all 8967
imp 8968 89
imp 121 6394
spec 175 5 1873
spec 8970 263 8971
= 128 505
imp 8973 89
all 8974
imp 8975 89
imp 6993 121
imp 1492 8977
= 128 17
imp 8979 89
all 8980
imp 8981 89
imp 108 710
imp 8982 8983
all 8984
spec 125 5 1873
spec 8985 112 8986
spec 8978 263 8987
mp 1455 8988 1873
+ 6066 1
= 8990 505
imp 8991 89
all 8992
imp 8993 89
= 128 6066
imp 8995 89
all 8996
imp 8997 89
* 51 446
= 1696 8999
imp 9000 89
all 9001
imp 9002 89
+ 8999 1
= 9004 5
imp 9005 89
all 9006
imp 9007 89
imp 9008 6993
imp 9003 9009
= 1030 17
imp 9011 89
all 9012
imp 9013 89
imp 108 7000
imp 9014 9015
all 9016
spec 125 112 1873
spec 9017 5662 9018
spec 9010 263 9019
= 112 5662
imp 3434 6993
spec 110 112 1873
spec 9022 5662 9023
= 1 6066
spec 56 112 1873
refl 5662
law 9027
subst 9025 5662 112 9026 9028
mp 9021 9024 9029
mp 8998 9020 9030
= 128 127
imp 9032 89
all 9033
imp 9034 89
= 9004 643
imp 9036 89
all 9037
imp 9038 89
imp 6993 9039
imp 5114 9040
= 313 638
imp 9042 89
all 9043
imp 9044 89
+ 5254 1
= 9046 952
imp 9047 89
all 9048
imp 9049 89
imp 108 9050
imp 9045 9051
all 9052
= 9046 148
imp 9054 89
all 9055
imp 9056 89
imp 108 9057
imp 571 9058
all 9059
all 9060
spec 157 51 1873
spec 9061 168 9062
spec 9053 112 9063
spec 9041 112 9064
mp 5110 9065 5123
spec 92 112 1873
mp 9035 9066 9067
mp 8994 9031 9068
mp 8976 8989 9069
mp 8969 8972 9070
mp 538 1873 9071
* 1 8962
+ 9073 127
* 9074 264
+ 9075 5
= 8964 9076
spec 8934 9074 1873
s 548
* 9079 8930
+ 446 9080
* 1 8930
+ 9082 446
* 9083 506
+ 9084 17
= 9081 9085
s 8154
* 7565 590
+ 9088 5
* 9087 9089
+ 590 9090
* 1 9089
+ 9092 590
* 9093 7566
+ 9094 5
= 9091 9095
all 9096
s 8177
* 7600 17
+ 9099 5
* 9098 9100
+ 17 9101
* 1 9100
+ 9103 17
* 9104 7601
+ 9105 5
= 9102 9106
all 9107
all 9108
spec 533 263 1873
spec 9109 127 9110
spec 9097 5 9111
spec 9086 1 9112
mp 9077 9078 9113
intro 9114
mp 8936 9072 9115
intro 9116
mp 8939 1873 9117
= 8232 8944
imp 9119 89
all 9120
imp 9121 89
* 6727 1
= 9123 5
imp 9124 89
all 9125
imp 9126 89
+ 765 5
= 9128 6764
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 6763 9133
imp 9134 89
imp 9127 9135
imp 6771 9136
+ 9088 112
* 8878 9138
= 169 6773
imp 9140 89
all 9141
imp 9142 89
+ 6778 17
= 798 9144
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 9143 9149
imp 9150 89
* 6773 1
= 9152 5
imp 9153 89
all 9154
imp 9155 89
+ 798 5
= 9157 9144
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
imp 9143 9162
imp 9163 89
imp 9156 9164
imp 9151 9165
all 9166
= 169 7333
imp 9168 89
all 9169
imp 9170 89
+ 7338 17
= 1036 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 9171 9177
imp 9178 89
* 7333 1
= 9180 5
imp 9181 89
all 9182
imp 9183 89
+ 1036 5
= 9185 9172
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 9171 9190
imp 9191 89
imp 9184 9192
imp 9179 9193
all 9194
all 9195
= 1179 540
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 538 9201
imp 9202 89
+ 1179 5
= 9204 540
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
imp 538 9209
imp 9210 89
imp 552 9211
imp 9203 9212
all 9213
all 9214
all 9215
spec 566 590 1873
spec 9216 446 9217
spec 9196 5 9218
spec 9167 1 9219
spec 9137 9139 9220
mp 606 9221 1873
= 8232 8941
imp 9223 89
all 9224
imp 9225 89
* 848 597
s 9227
* 9228 127
s 9229
= 9123 9230
imp 9231 89
all 9232
imp 9233 89
* 9230 5
= 9123 9235
imp 9236 89
all 9237
imp 9238 89
imp 9234 9239
= 9152 17
imp 9241 89
all 9242
imp 9243 89
= 9152 69
imp 9245 89
all 9246
imp 9247 89
imp 9244 9248
all 9249
spec 346 8875 1873
spec 9250 8878 9251
spec 9240 9138 9252
= 7 590
imp 9254 89
all 9255
imp 9256 89
* 6 597
s 9258
* 9259 1
= 9260 9230
imp 9261 89
all 9262
imp 9263 89
imp 9257 9264
spec 9265 5 1873
mp 589 9266 1873
mp 9226 9253 9267
mp 9122 9222 9268
intro 9269
intro 9270
gen 9271
gen 9272
mp 8956 9118 9273
intro 9274
mp 8959 8965 9275
intro 9276
mp 8927 1873 9277
intro 9278
gen 9279
mp 8886 8909 9280
intro 9281
dne 9282
intro 9283
intro 9284
intro 9285
gen 9286
gen 9287
gen 9288
gen 9289
mp 630 8869 9290
intro 9291
mp 538 1873 1873
intro 9293
intro 9294
mp 546 1873 9295
intro 9296
dne 9297
mp 538 1873 9298
mp 544 1873 1873
intro 9300
intro 9301
mp 546 1873 9302
intro 9303
dne 9304
+ 590 17
= 9306 8910
imp 9307 89
all 9308
imp 9309 89
= 8154 17
imp 9311 89
all 9312
+ 7606 127
= 1583 9314
imp 9315 89
all 9316
imp 9317 89
* 8 7566
+ 9319 112
= 9306 9320
spec 9316 8 1873
* 18 7601
+ 9323 127
= 7259 9324
* 5 7566
+ 9326 112
subst 4329 590 9327 1873 4438
* 17 7601
+ 9329 127
+ 9330 1
= 9331 9324
* 7601 5
= 1 9333
refl 8154
law 9335
subst 9334 8154 17 1873 9336
subst 4989 17 8154 9337 4997
+ 9330 9333
= 9339 1
* 127 446
* 1 9341
* 5 9341
+ 3459 112
+ 9343 9344
+ 5 9345
+ 4440 9346
+ 9342 9347
+ 1 9348
= 1 9324
= 9324 1
+ 9343 3459
+ 5 9352
+ 4440 9353
+ 9342 9354
+ 1 9355
+ 9356 112
* 446 590
* 5 9358
* 17 9358
+ 9360 3461
+ 17 9361
+ 4138 9362
+ 9359 9363
+ 5 9364
+ 9365 127
= 9366 1
+ 9355 112
+ 1 9368
+ 9364 127
+ 5 9370
= 9371 8
= 9370 1
+ 9354 112
+ 9342 9374
+ 9363 127
+ 9359 9376
+ 9359 1
= 9377 9378
= 9376 1
+ 9353 112
+ 4440 9381
+ 9362 127
+ 4138 9383
+ 4138 1
= 9384 9385
= 9383 1
+ 9352 112
+ 5 9388
+ 9361 127
+ 17 9390
= 9391 25
+ 9361 1
+ 3461 1
+ 9360 9394
= 9393 9395
* 590 597
* 112 9397
+ 9398 5
+ 9399 1
+ 9398 8
= 9400 9401
all 9402
spec 23 9343 1873
spec 9403 3459 9404
spec 9396 112 9405
refl 9389
law 9407
subst 9392 9388 9345 9406 9408
+ 9362 1
+ 17 9393
= 9410 9411
+ 112 8
= 159 9413
all 9414
spec 23 5 1873
spec 9415 9352 9416
spec 9412 112 9417
subst 9387 9389 9346 9409 9418
refl 9382
law 9420
subst 9386 9381 9346 9419 9421
+ 9363 1
+ 4138 9410
= 9423 9424
+ 4140 5
+ 9426 1
+ 4140 8
= 9427 9428
all 9429
spec 23 4440 1873
spec 9430 9353 9431
spec 9425 112 9432
subst 9380 9382 9347 9422 9433
refl 9375
law 9435
subst 9379 9374 9347 9434 9436
+ 9364 1
+ 9359 9423
= 9438 9439
* 17 9397
+ 9441 5
+ 9442 1
+ 9441 8
= 9443 9444
all 9445
spec 23 9342 1873
spec 9446 9354 9447
spec 9440 112 9448
subst 9373 9375 9348 9437 9449
refl 9369
law 9451
subst 9372 9368 9348 9450 9452
+ 9365 1
+ 5 9438
= 9454 9455
spec 23 1 1873
spec 22 9355 9457
spec 9456 112 9458
subst 9367 9369 9349 9453 9459
= 9324 4622
= 9323 1
+ 9341 446
+ 51 9463
* 13 9464
+ 5 17
+ 9358 590
+ 51 9467
* 9466 9468
= 9469 1
+ 9342 4440
+ 1 9471
+ 9472 9353
+ 9359 4138
+ 5 9474
+ 9475 9362
= 9476 1
+ 9471 9353
+ 1 9478
+ 9474 9362
+ 5 9480
= 9481 8
+ 9474 1
+ 9359 9385
= 9483 9484
spec 9446 4440 9447
spec 9485 9353 9486
refl 9479
law 9488
subst 9482 9478 9355 9487 9489
+ 9475 1
+ 5 9483
= 9491 9492
spec 22 9471 9457
spec 9493 9353 9494
subst 9477 9479 9356 9490 9495
* 1 9464
* 5 9464
+ 9497 9498
* 5 9468
* 17 9468
+ 9500 9501
= 9502 1
+ 9472 9498
+ 9475 9501
= 9505 9491
= 9501 1
* 5 51
* 5 9463
+ 9508 9509
* 17 51
* 17 9467
+ 9511 9512
= 9513 1
+ 5 9509
+ 17 9512
= 9516 25
+ 9358 1
* 17 9518
+ 9360 70
= 9519 9520
* 112 8
+ 148 335
= 9522 9523
all 9524
spec 74 5 1873
spec 9525 9341 9526
spec 9521 446 9527
refl 9515
law 9529
subst 9517 9509 9352 9528 9530
+ 1 9512
= 9513 9532
spec 53 5 1873
refl 9510
law 9535
subst 9533 9508 5 9534 9536
subst 9514 9515 9353 9531 9537
* 17 313
+ 9511 70
= 9539 9540
spec 9525 51 9526
spec 9541 9463 9542
subst 9507 9510 9353 9538 9543
refl 9504
law 9545
subst 9506 9498 9353 9544 9546
+ 1 9501
= 9502 9548
= 9500 1
* 1 9463
+ 52 9551
* 5 9467
+ 9508 9553
= 9554 1
+ 1 9551
+ 5 9553
= 9557 8
* 5 9518
+ 9359 59
= 9559 9560
spec 74 1 1873
spec 73 9341 9562
spec 9561 446 9563
refl 9556
law 9565
subst 9558 9551 9471 9564 9566
+ 1 9553
= 9554 9568
spec 53 1 1873
refl 9552
law 9571
subst 9569 52 1 9570 9572
subst 9555 9556 9472 9567 9573
* 5 313
+ 9508 59
= 9575 9576
spec 73 51 9562
spec 9577 9463 9578
subst 9550 9552 9472 9574 9579
refl 9499
law 9581
subst 9549 9497 9472 9580 9582
subst 9503 9504 9473 9547 9583
* 9466 1
+ 59 70
= 9585 9586
spec 80 1 1873
spec 79 5 9588
spec 9587 9464 9589
subst 9470 9499 9473 9584 9590
subst 9470 9473 9356 9496 9591
* 13 7566
* 9466 7601
= 9594 9585
= 7601 1
+ 9463 51
+ 9467 51
= 9598 1
+ 51 446
+ 9341 9600
+ 9358 313
+ 51 9518
= 9602 9603
+ 9397 8
+ 9397 1
+ 5 9606
= 9605 9607
all 9608
spec 34 9341 1873
spec 9609 51 9610
spec 9604 446 9611
+ 446 51
+ 9341 9613
+ 590 51
+ 9358 9615
= 9616 9518
spec 2833 51 2834
refl 9614
law 9619
subst 9617 9613 9600 9618 9620
+ 9467 1
+ 9358 1030
= 9622 9623
+ 9397 5
+ 9625 1
= 9626 9605
all 9627
spec 23 9341 1873
spec 9628 446 9629
spec 9624 51 9630
subst 9599 9614 9601 9621 9631
subst 9599 9601 9464 9612 9632
s 9463
= 1 9598
+ 9463 0
s 9636
+ 9467 0
s 9638
= 9639 193
add0 9463
law 9641
refl 9637
law 9643
subst 9640 9636 9463 9642 9644
addS 9463 0
law 9646
subst 9599 9637 9634 9645 9647
refl 9597
law 9649
subst 9635 9597 9634 9648 9650
= 7601 193
= 7600 1
+ 51 127
* 9654 446
* 9600 590
= 9656 1
+ 446 9341
spec 2833 9341 2834
+ 8999 9341
* 51 590
+ 9661 9358
+ 1 9358
= 9662 9663
spec 56 446 1873
refl 9660
law 9666
subst 9664 8999 446 9665 9667
* 9600 1
* 446 1
+ 55 9670
= 9669 9671
+ 51 5
* 9673 1
+ 55 59
= 9674 9675
all 9676
spec 80 51 1873
spec 9677 127 9678
spec 9672 446 9679
subst 9657 9660 9658 9668 9680
subst 9657 9658 9463 9659 9681
= 7600 3452
= 638 1
+ 127 51
= 1696 4627
spec 15 127 1873
spec 9686 51 9687
= 1 9613
= 9613 1
+ 127 0
s 9691
+ 446 0
s 9693
= 9694 193
add0 127
law 9696
refl 9692
law 9698
subst 9695 9691 127 9697 9699
addS 127 0
law 9701
subst 9690 9692 636 9700 9702
refl 9685
law 9704
subst 9689 9685 636 9703 9705
subst 9684 9685 9654 9688 9706
refl 7565
law 9708
subst 9683 636 9654 9707 9709
subst 9653 9655 9463 9682 9710
refl 7566
law 9712
subst 9652 7565 9463 9711 9713
subst 9596 9634 9597 9651 9714
subst 9596 9597 9464 9633 9715
refl 9593
law 9717
subst 9595 7566 9464 9716 9718
= 9323 7606
spec 8851 1 8852
refl 9319
law 9722
subst 9720 8 13 9721 9723
subst 9462 9593 9465 9719 9724
subst 9462 9465 9356 9592 9725
refl 9320
law 9727
subst 9461 9319 9356 9726 9728
subst 9351 9357 9349 9460 9729
subst 9350 9320 9349 9730 9728
+ 9346 9472
+ 3461 127
+ 9360 9733
+ 17 9734
+ 9735 9475
= 9736 1
+ 4440 9345
+ 9342 9738
+ 1 9739
+ 5 9740
+ 4138 9734
+ 9359 9742
+ 5 9743
+ 17 9744
= 9745 1
+ 5 9739
+ 1 9747
+ 17 9743
+ 5 9749
= 9750 8
= 9749 1
+ 5 9738
+ 9342 9753
+ 17 9742
+ 9359 9755
= 9756 9378
+ 17 9385
+ 4138 25
= 9758 9759
+ 5 113
= 9413 9761
all 9762
spec 34 5 1873
spec 9763 4440 9764
spec 9760 9345 9765
refl 9754
law 9767
subst 9757 9753 9347 9766 9768
+ 17 9378
+ 9359 25
= 9770 9771
spec 9763 9342 9764
spec 9772 9738 9773
subst 9752 9754 9348 9769 9774
refl 9748
law 9776
subst 9751 9747 9348 9775 9777
spec 9763 1 9764
spec 32 9739 9779
subst 9746 9748 9349 9778 9780
+ 9345 9472
+ 5 9782
+ 9734 9475
+ 17 9784
= 9785 25
= 9784 1
+ 4440 9344
+ 9342 9788
+ 1 9789
+ 9343 9790
+ 4138 9733
+ 9359 9792
+ 5 9793
+ 9360 9794
= 9795 1
+ 9343 9789
+ 1 9797
+ 9360 9793
+ 5 9799
= 9800 8
= 9799 1
+ 9343 9788
+ 9342 9803
+ 9360 9792
+ 9359 9805
= 9806 9378
+ 9360 9385
+ 9360 1
+ 4138 9809
= 9808 9810
+ 9398 1
+ 5 9812
= 9401 9813
all 9814
spec 34 9343 1873
spec 9815 4440 9816
spec 9811 9344 9817
refl 9804
law 9819
subst 9807 9803 9738 9818 9820
+ 9360 9378
+ 9359 9809
= 9822 9823
spec 9815 9342 9816
spec 9824 9788 9825
subst 9802 9804 9739 9821 9826
refl 9798
law 9828
subst 9801 9797 9739 9827 9829
+ 9360 8
+ 5 9809
= 9831 9832
spec 9815 1 9816
spec 9833 9789 9834
subst 9796 9798 9740 9830 9835
+ 9344 9472
+ 9343 9837
+ 9733 9475
+ 9360 9839
= 9840 9809
= 9839 1
+ 4440 112
+ 9342 9843
+ 1 9844
+ 3459 9845
+ 4138 127
+ 9359 9847
+ 5 9848
+ 3461 9849
= 9850 1
+ 3459 9844
+ 1 9852
+ 3461 9848
+ 5 9854
= 9855 8
= 9854 1
+ 3459 9843
+ 9342 9858
+ 3461 9847
+ 9359 9860
= 9861 9378
+ 3461 9385
+ 4138 9394
= 9863 9864
* 112 597
+ 9866 8
+ 9866 1
+ 5 9868
= 9867 9869
all 9870
spec 34 3459 1873
spec 9871 4440 9872
spec 9865 112 9873
refl 9859
law 9875
subst 9862 9858 9788 9874 9876
+ 3461 9378
+ 9359 9394
= 9878 9879
spec 9871 9342 9872
spec 9880 9843 9881
subst 9857 9859 9789 9877 9882
refl 9853
law 9884
subst 9856 9852 9789 9883 9885
+ 3461 8
+ 5 9394
= 9887 9888
spec 9871 1 9872
spec 9889 9844 9890
subst 9851 9853 9790 9886 9891
+ 112 9472
+ 3459 9893
+ 127 9475
+ 3461 9895
= 9896 9394
= 9895 1
+ 112 9471
+ 1 9899
+ 127 9474
+ 5 9901
= 9902 8
= 9901 1
+ 112 4440
+ 9342 9905
+ 127 4138
+ 9359 9907
= 9908 9378
= 128 4622
spec 15 112 1873
spec 9910 4440 9911
refl 9906
law 9913
subst 9909 9905 9843 9912 9914
+ 127 9378
+ 9359 128
= 9916 9917
+ 446 8
+ 5 1696
= 9919 9920
all 9921
spec 34 112 1873
spec 9922 9342 9923
spec 9918 4440 9924
subst 9904 9906 9844 9915 9925
refl 9900
law 9927
subst 9903 9899 9844 9926 9928
+ 127 8
+ 5 128
= 9930 9931
spec 9922 1 9923
spec 9932 9471 9933
subst 9898 9900 9845 9929 9934
refl 9894
law 9936
subst 9897 9893 9845 9935 9937
+ 9733 1
+ 3461 128
= 9939 9940
+ 9866 5
+ 9942 1
= 9943 9867
all 9944
spec 23 3459 1873
spec 9945 112 9946
spec 9941 9472 9947
subst 9842 9894 9846 9938 9948
subst 9842 9846 9790 9892 9949
refl 9838
law 9951
subst 9841 9837 9790 9950 9952
+ 9734 1
+ 9360 9939
= 9954 9955
spec 9403 9344 9404
spec 9956 9472 9957
subst 9787 9838 9791 9953 9958
subst 9787 9791 9740 9836 9959
refl 9783
law 9961
subst 9786 9782 9740 9960 9962
+ 9735 1
+ 17 9954
= 9964 9965
spec 9415 9345 9416
spec 9966 9472 9967
subst 9737 9783 9741 9963 9968
subst 9737 9741 9349 9781 9969
+ 9346 8154
+ 9735 9333
= 9972 9964
= 9333 1
* 9464 1
* 9468 5
= 9976 1
* 9463 1
+ 55 9978
* 9467 5
+ 244 9980
= 9981 1
+ 1 9978
+ 5 9980
= 9984 8
= 9980 1
* 9341 1
+ 9987 9670
* 9358 5
+ 9989 4146
= 9990 1
+ 9342 9670
+ 9359 4146
= 9993 9378
spec 3453 1 3454
refl 9992
law 9996
subst 9994 9670 4440 9995 9997
+ 1 4146
= 9990 9999
= 9989 1
* 127 4440
* 446 4138
= 10003 1
* 3166 446
* 3459 1
* 5 9670
= 10006 10007
spec 85 127 3163
spec 10008 446 10009
* 127 1
* 10011 446
* 3472 590
= 10013 3452
= 9670 4440
spec 66 127 1873
spec 10015 1 10016
refl 10012
law 10018
subst 10014 10011 3166 10017 10019
= 1 10013
* 3472 1
* 446 59
= 10022 10023
* 4146 1
* 590 59
= 10025 10026
all 10027
spec 86 127 1873
spec 10028 1 10029
spec 10024 446 10030
subst 10021 10012 10002 10031 10019
subst 10004 10012 10005 10020 10032
subst 10004 10005 9342 10010 10033
* 127 9670
* 446 4146
= 10036 9670
refl 10035
law 10038
subst 10037 9670 4440 9995 10039
* 9358 1
* 446 3426
= 10041 10042
spec 10028 446 10029
spec 10043 1 10044
subst 10001 10035 10002 10040 10045
subst 10001 10002 9342 10034 10046
refl 9988
law 10048
subst 10000 9987 9342 10047 10049
subst 9991 9992 9471 9998 10050
* 9467 1
+ 10041 3426
= 10052 10053
* 9625 1
* 9397 1
+ 10056 59
= 10055 10057
all 10058
spec 80 9341 1873
spec 10059 446 10060
spec 10054 1 10061
subst 9986 9988 9471 10051 10062
refl 9983
law 10064
subst 9985 9978 9471 10063 10065
+ 1 9980
= 9981 10067
spec 56 1 1873
refl 9979
law 10070
subst 10068 55 1 10069 10071
subst 9982 9983 9472 10066 10072
* 9468 1
+ 55 10052
= 10074 10075
spec 9677 9463 9678
spec 10076 1 10077
subst 9977 9979 9472 10073 10078
= 9333 64
subst 10080 7566 9464 9716 9336
subst 9974 9975 9472 10079 10081
refl 9971
law 10083
subst 9973 8154 9472 10082 10084
+ 1 9333
= 9339 10086
= 9330 1
= 9330 4622
= 9329 1
= 9329 70
refl 9326
law 10092
subst 10091 7566 9464 9716 10093
subst 10090 9498 9353 9544 10094
refl 9327
law 10096
subst 10089 9326 9353 10095 10097
subst 10088 9381 9346 9419 10098
+ 9327 8154
refl 10100
law 10101
subst 10087 9327 9346 10099 10102
subst 9340 9971 9732 10085 10103
subst 9340 9732 9349 9970 10104
subst 9340 9349 9320 9731 10105
subst 9332 8154 17 9338 10106
subst 9325 9327 590 9328 10107
mp 9321 9322 10108
intro 10109
mp 9318 1873 10110
intro 10111
gen 10112
mp 9313 1873 10113
intro 10114
dne 10115
mp 9310 1873 10116
intro 10117
gen 10118
mp 543 9305 10119
intro 10120
dne 10121
mp 557 9299 10122
intro 10123
intro 10124
intro 10125
gen 10126
gen 10127
gen 10128
gen 10129
gen 10130
mp 567 9292 10131
intro 10132
+ 4320 17
* 741 10134
+ 112 10135
= 10136 1
* 1 3444
* 112 112
* 17 10139
* 1 10140
+ 17 3444
+ 5 10142
+ 10141 10143
+ 10138 10144
+ 3156 10145
+ 64 10146
* 5 10134
+ 10148 112
* 10149 636
+ 10150 17
= 1 10151
= 10151 1
+ 10141 10142
+ 10138 10154
+ 3156 10155
+ 64 10156
+ 10157 5
* 17 127
* 5 10159
* 112 127
* 5 10161
* 127 127
* 112 10163
* 5 10164
+ 112 10161
+ 10165 10166
+ 10162 10167
+ 10160 10168
+ 2844 10169
+ 10170 17
= 10171 1
+ 10156 5
+ 64 10173
+ 10169 17
+ 2844 10175
+ 2844 1
= 10176 10177
= 10175 1
+ 10155 5
+ 3156 10180
+ 10168 17
+ 10160 10182
+ 10160 1
= 10183 10184
= 10182 1
+ 10154 5
+ 10138 10187
+ 10167 17
+ 10162 10189
+ 10162 1
= 10190 10191
= 10189 1
+ 10142 5
+ 10141 10194
+ 10166 17
+ 10165 10196
+ 10165 1
= 10197 10198
= 10196 1
+ 5 3444
+ 17 10201
+ 112 25
+ 17 113
= 10203 10204
all 9932
spec 34 17 1873
spec 10206 5 10207
spec 10205 3444 10208
+ 3444 5
+ 17 10210
+ 10161 17
+ 112 10212
= 10213 113
+ 10161 1
+ 1 10161
= 10215 10216
spec 15 3444 1873
spec 10217 5 10218
refl 10211
law 10220
subst 10214 10210 10201 10219 10221
+ 10166 1
+ 112 10215
= 10223 10224
+ 7064 1
= 10226 9930
all 10227
spec 23 17 1873
spec 10228 3444 10229
spec 10225 5 10230
subst 10200 10211 10202 10222 10231
subst 10200 10202 10143 10209 10232
refl 10195
law 10234
subst 10199 10194 10143 10233 10235
+ 10167 1
+ 10165 10223
= 10237 10238
* 446 446
* 127 10240
* 17 10241
+ 10242 5
+ 10243 1
+ 10242 8
= 10244 10245
all 10246
spec 23 10141 1873
spec 10247 10142 10248
spec 10239 5 10249
subst 10193 10195 10144 10236 10250
refl 10188
law 10252
subst 10192 10187 10144 10251 10253
+ 10168 1
+ 10162 10237
= 10255 10256
* 17 9341
+ 10258 5
+ 10259 1
+ 10258 8
= 10260 10261
all 10262
spec 23 10138 1873
spec 10263 10154 10264
spec 10257 5 10265
subst 10186 10188 10145 10254 10266
refl 10181
law 10268
subst 10185 10180 10145 10267 10269
+ 10169 1
+ 10160 10255
= 10271 10272
* 112 446
* 17 10274
+ 10275 5
+ 10276 1
+ 10275 8
= 10277 10278
all 10279
spec 23 3156 1873
spec 10280 10155 10281
spec 10273 5 10282
subst 10179 10181 10146 10270 10283
refl 10174
law 10285
subst 10178 10173 10146 10284 10286
+ 10170 1
+ 2844 10271
= 10288 10289
+ 10210 1
+ 3444 8
= 10291 10292
all 10293
spec 23 64 1873
spec 10294 10156 10295
spec 10290 5 10296
subst 10172 10174 10147 10287 10297
= 10151 42
= 10150 1
+ 10138 17
+ 64 10301
+ 51 112
* 10302 10303
+ 10162 112
+ 2844 10305
* 10306 9654
= 10307 1
+ 64 3156
+ 10309 10155
+ 2844 10160
+ 10311 1
+ 2844 10184
= 10312 10313
spec 10294 3156 10295
spec 10314 10155 10315
* 64 10303
* 10301 10303
+ 10317 10318
* 2844 9654
* 10305 9654
+ 10320 10321
= 10322 1
+ 10309 10318
+ 10311 10321
= 10325 10312
= 10321 1
+ 10138 10141
+ 10328 10142
+ 10162 10165
+ 10330 1
+ 10162 10198
= 10331 10332
spec 10263 10141 10264
spec 10333 10142 10334
* 10138 10303
* 17 10303
+ 10336 10337
* 10162 9654
* 112 9654
+ 10339 10340
= 10341 1
+ 10328 10337
+ 10330 10340
= 10344 10331
= 10340 1
+ 9511 3444
* 112 51
+ 10348 10161
= 10349 10216
spec 53 17 1873
refl 10347
law 10352
subst 10350 9511 17 10351 10353
* 112 313
+ 10348 335
= 10355 10356
* 127 8
* 127 5
+ 10359 10011
= 10358 10360
all 10361
spec 74 17 1873
spec 10362 51 10363
spec 10357 112 10364
subst 10346 10347 10142 10354 10365
refl 10343
law 10367
subst 10345 10337 10142 10366 10368
+ 1 10340
= 10341 10370
= 10339 1
* 10138 51
* 10138 112
+ 10373 10374
* 10162 51
* 10162 127
+ 10376 10377
= 10378 1
+ 10138 10374
+ 10162 10377
= 10381 10191
= 10377 1
* 3444 112
* 1 10384
* 10161 127
* 5 10386
= 10387 59
* 10161 1
* 112 10011
= 10389 10390
* 10359 1
* 127 59
= 10392 10393
all 10394
spec 86 17 1873
spec 10395 112 10396
spec 10391 112 10397
refl 10385
law 10399
subst 10388 10384 10140 10398 10400
* 10162 1
* 5 10389
= 10402 10403
spec 85 3444 3163
spec 10404 112 10405
subst 10383 10385 10141 10401 10406
refl 10380
law 10408
subst 10382 10374 10141 10407 10409
+ 1 10377
= 10378 10411
spec 53 10138 1873
refl 10375
law 10414
subst 10412 10373 10138 10413 10415
subst 10379 10380 10328 10410 10416
* 10162 313
+ 10376 10402
= 10418 10419
* 10258 8
* 10258 5
* 10258 1
+ 10422 10423
= 10421 10424
all 10425
spec 74 10138 1873
spec 10426 51 10427
spec 10420 112 10428
subst 10372 10375 10328 10417 10429
refl 10338
law 10431
subst 10371 10336 10328 10430 10432
subst 10342 10343 10329 10369 10433
* 10305 1
+ 10402 335
= 10435 10436
* 10259 1
+ 10423 59
= 10438 10439
all 10440
spec 80 10138 1873
spec 10441 17 10442
spec 10437 10303 10443
subst 10327 10338 10329 10434 10444
subst 10327 10329 10155 10335 10445
refl 10324
law 10447
subst 10326 10318 10155 10446 10448
+ 1 10321
= 10322 10450
= 10320 1
* 64 51
+ 10453 2135
* 2844 51
+ 10455 2845
= 10456 1
+ 64 2135
+ 2844 2845
= 10459 10177
refl 10458
law 10461
subst 10460 2135 3156 3165 10462
+ 1 2845
= 10456 10464
spec 53 64 1873
refl 10454
law 10467
subst 10465 10453 64 10466 10468
subst 10457 10458 10309 10463 10469
* 2844 313
+ 10455 3160
= 10471 10472
* 3444 8
* 3444 5
+ 10475 3508
= 10474 10476
all 10477
spec 74 64 1873
spec 10478 51 10479
spec 10473 112 10480
subst 10452 10454 10309 10470 10481
refl 10319
law 10483
subst 10451 10317 10309 10482 10484
subst 10323 10324 10310 10449 10485
* 10306 1
+ 3160 10435
= 10487 10488
* 10210 1
+ 3508 59
= 10490 10491
all 10492
spec 80 64 1873
spec 10493 10301 10494
spec 10489 10303 10495
subst 10308 10319 10310 10486 10496
subst 10308 10310 10157 10316 10497
* 10302 380
* 10306 636
= 10500 10487
= 636 1
+ 112 51
spec 9910 51 9911
= 1 9685
= 9685 1
+ 112 0
s 10507
= 9692 193
add0 112
law 10510
refl 10508
law 10512
subst 10509 10507 112 10511 10513
addS 112 0
law 10515
subst 10506 10508 380 10514 10516
refl 10503
law 10518
subst 10505 10503 380 10517 10519
subst 10502 10503 10303 10504 10520
refl 10499
law 10522
subst 10501 380 10303 10521 10523
* 1 636
= 10150 10525
= 10149 1
+ 64 10138
+ 10528 17
+ 2844 10162
+ 10530 1
+ 2844 10191
= 10531 10532
spec 10294 10138 10295
spec 10533 17 10534
= 10149 7259
= 10148 1
* 1 10201
* 5 25
+ 2844 59
= 10539 10540
spec 73 5 9562
spec 10541 3444 10542
= 10148 59
= 10134 1
= 10134 42
= 10011 3166
spec 66 112 1873
spec 10547 17 10548
refl 523
law 10550
subst 10546 430 3444 10549 10551
subst 10545 10210 10201 10219 10552
refl 526
law 10554
subst 10544 523 10201 10553 10555
subst 10537 10538 10528 10543 10556
refl 527
law 10558
subst 10536 526 10528 10557 10559
subst 10527 10529 10302 10535 10560
refl 528
law 10562
subst 10526 527 10302 10561 10563
subst 10300 10499 10304 10524 10564
subst 10300 10304 10157 10498 10565
refl 529
law 10567
subst 10299 528 10157 10566 10568
subst 10153 10158 10147 10298 10569
subst 10152 529 10147 10570 10568
+ 10141 10201
+ 10138 10572
+ 3156 10573
+ 64 10574
+ 17 10575
+ 17 10161
+ 10165 10577
+ 10162 10578
+ 10160 10579
+ 2844 10580
+ 112 10581
= 10582 1
+ 17 10574
+ 64 10584
+ 112 10580
+ 2844 10586
= 10587 10177
= 10586 1
+ 17 10573
+ 3156 10590
+ 112 10579
+ 10160 10592
= 10593 10184
= 10592 1
+ 17 10572
+ 10138 10596
+ 112 10578
+ 10162 10598
= 10599 10191
= 10598 1
+ 10141 10202
+ 112 10577
+ 10165 10603
= 10604 10198
refl 10602
law 10606
subst 10605 10202 10143 10209 10607
+ 112 10198
+ 10165 113
= 10609 10610
spec 10206 10141 10207
spec 10611 10201 10612
subst 10601 10602 10144 10608 10613
refl 10597
law 10615
subst 10600 10596 10144 10614 10616
+ 112 10191
+ 10162 113
= 10618 10619
spec 10206 10138 10207
spec 10620 10572 10621
subst 10595 10597 10145 10617 10622
refl 10591
law 10624
subst 10594 10590 10145 10623 10625
+ 112 10184
+ 10160 113
= 10627 10628
spec 10206 3156 10207
spec 10629 10573 10630
subst 10589 10591 10146 10626 10631
refl 10585
law 10633
subst 10588 10584 10146 10632 10634
+ 112 10177
+ 2844 113
= 10636 10637
spec 10206 64 10207
spec 10638 10574 10639
subst 10583 10585 10147 10635 10640
= 10136 113
= 10135 1
+ 1 3476
+ 51 10644
* 10645 10201
* 5 127
+ 5 10647
+ 51 10648
* 10649 10577
= 10650 1
+ 3156 10328
+ 64 10652
+ 10201 10653
+ 10160 10330
+ 2844 10655
+ 10577 10656
= 10657 1
+ 10141 3444
+ 10138 10659
+ 3156 10660
+ 64 10661
+ 5 10662
+ 10165 10161
+ 10162 10664
+ 10160 10665
+ 2844 10666
+ 17 10667
= 10668 1
+ 5 10661
+ 64 10670
+ 17 10666
+ 2844 10672
= 10673 10177
= 10672 1
+ 5 10660
+ 3156 10676
+ 17 10665
+ 10160 10678
= 10679 10184
= 10678 1
+ 5 10659
+ 10138 10682
+ 17 10664
+ 10162 10684
= 10685 10191
+ 17 10198
+ 10165 25
= 10687 10688
spec 9763 10141 9764
spec 10689 3444 10690
refl 10683
law 10692
subst 10686 10682 10572 10691 10693
+ 17 10191
+ 10162 25
= 10695 10696
spec 9763 10138 9764
spec 10697 10659 10698
subst 10681 10683 10573 10694 10699
refl 10677
law 10701
subst 10680 10676 10573 10700 10702
+ 17 10184
+ 10160 25
= 10704 10705
spec 9763 3156 9764
spec 10706 10660 10707
subst 10675 10677 10574 10703 10708
refl 10671
law 10710
subst 10674 10670 10574 10709 10711
+ 17 10177
+ 2844 25
= 10713 10714
spec 9763 64 9764
spec 10715 10661 10716
subst 10669 10671 10575 10712 10717
+ 3444 10653
+ 5 10719
+ 10161 10656
+ 17 10721
= 10722 25
= 10721 1
+ 3444 10652
+ 64 10725
+ 10161 10655
+ 2844 10727
= 10728 10177
= 10727 1
+ 3444 10328
+ 3156 10731
+ 10161 10330
+ 10160 10733
= 10734 10184
= 10733 1
+ 3444 10141
+ 10138 10737
+ 10161 10165
+ 10162 10739
= 10740 10191
spec 10217 10141 10218
refl 10738
law 10743
subst 10741 10737 10659 10742 10744
+ 10161 10191
+ 10162 10215
= 10746 10747
+ 9341 8
+ 9341 1
+ 5 10750
= 10749 10751
all 10752
spec 34 3444 1873
spec 10753 10138 10754
spec 10748 10141 10755
subst 10736 10738 10660 10745 10756
refl 10732
law 10758
subst 10735 10731 10660 10757 10759
+ 10161 10184
+ 10160 10215
= 10761 10762
spec 10753 3156 10754
spec 10763 10328 10764
subst 10730 10732 10661 10760 10765
refl 10726
law 10767
subst 10729 10725 10661 10766 10768
+ 10161 10177
+ 2844 10215
= 10770 10771
spec 10753 64 10754
spec 10772 10652 10773
subst 10724 10726 10662 10769 10774
refl 10720
law 10776
subst 10723 10719 10662 10775 10777
+ 10577 1
+ 17 10215
= 10779 10780
spec 9415 3444 9416
spec 10781 10653 10782
subst 10658 10720 10663 10778 10783
subst 10658 10663 10575 10718 10784
* 51 10201
* 10644 10201
+ 10786 10787
* 51 10577
* 10648 10577
+ 10789 10790
= 10791 1
+ 10201 10787
+ 10577 10790
= 10794 10779
= 10790 1
+ 3156 10141
+ 10528 10797
+ 10160 10165
+ 10530 10799
= 10800 1
+ 10138 10797
+ 64 10802
+ 10162 10799
+ 2844 10804
= 10805 10177
+ 10162 10184
+ 10160 10191
= 10807 10808
+ 10258 1
+ 5 10810
= 10261 10811
all 10812
spec 34 10138 1873
spec 10813 3156 10814
spec 10809 10141 10815
refl 10803
law 10817
subst 10806 10802 10652 10816 10818
spec 10533 10797 10534
subst 10801 10803 10653 10819 10820
* 3476 10201
+ 10538 10822
* 5 10577
* 10647 10577
+ 10824 10825
= 10826 1
+ 10528 10822
+ 10530 10825
= 10829 10531
= 10825 1
* 3476 5
* 3476 3444
+ 10832 10833
* 10647 17
* 10647 10161
+ 10835 10836
= 10837 1
+ 3156 10833
+ 10160 10836
= 10840 10184
= 10836 1
* 112 3444
* 1 10843
* 127 10161
* 5 10845
= 10846 59
= 10845 1
* 430 112
* 4320 127
= 10850 3166
refl 10849
law 10852
subst 10851 430 3444 10549 10853
= 1 10850
* 4320 1
* 127 335
= 10856 10857
all 10024
spec 86 112 1873
spec 10859 17 10860
spec 10858 112 10861
subst 10855 10849 10843 10862 10853
subst 10848 10849 10384 10854 10863
subst 10848 10384 10140 10398 10864
refl 10844
law 10866
subst 10847 10843 10140 10865 10867
* 10647 1
* 5 10011
= 10869 10870
spec 85 112 3163
spec 10871 3444 10872
subst 10842 10844 10141 10868 10873
refl 10839
law 10875
subst 10841 10833 10141 10874 10876
+ 1 10836
= 10837 10878
= 10835 1
* 1 148
* 5 146
= 10882 59
spec 10547 5 10548
refl 10881
law 10885
subst 10883 148 3155 10884 10886
spec 10871 5 10872
subst 10880 10881 3156 10887 10888
refl 10834
law 10890
subst 10879 10832 3156 10889 10891
subst 10838 10839 10797 10877 10892
* 10647 25
+ 10835 10869
= 10894 10895
* 3438 8
* 3438 5
* 3438 1
+ 10898 10899
= 10897 10900
all 10901
spec 74 3476 1873
spec 10902 5 10903
spec 10896 3444 10904
subst 10831 10834 10797 10893 10905
refl 10828
law 10907
subst 10830 10822 10797 10906 10908
+ 1 10825
= 10826 10910
refl 10823
law 10912
subst 10911 10538 10528 10543 10913
subst 10827 10828 10798 10909 10914
* 10648 1
+ 59 10869
= 10916 10917
spec 79 3476 9588
spec 10918 10201 10919
subst 10796 10823 10798 10915 10920
subst 10796 10798 10653 10821 10921
refl 10793
law 10923
subst 10795 10787 10653 10922 10924
+ 1 10790
= 10791 10926
= 10789 1
* 51 3444
+ 244 10929
* 51 10161
+ 5254 10931
= 10932 1
+ 5 10929
+ 17 10931
= 10935 25
spec 56 3444 1873
refl 10934
law 10938
subst 10936 10929 3444 10937 10939
+ 1 10931
= 10932 10941
spec 56 5 1873
refl 10930
law 10944
subst 10942 244 5 10943 10945
subst 10933 10934 10201 10940 10946
* 51 25
+ 5254 55
= 10948 10949
* 51 8
+ 244 55
= 10951 10952
all 10953
spec 74 51 1873
spec 10954 5 10955
spec 10950 3444 10956
subst 10928 10930 10201 10947 10957
refl 10788
law 10959
subst 10927 10786 10201 10958 10960
subst 10792 10793 10654 10925 10961
* 10649 1
+ 55 10916
= 10963 10964
spec 9677 10644 9678
spec 10965 10201 10966
subst 10651 10788 10654 10962 10967
subst 10651 10654 10575 10785 10968
* 10645 523
* 10649 10134
= 10971 10963
refl 10970
law 10973
subst 10972 523 10201 10553 10974
* 1 10134
= 10135 10976
= 741 1
+ 10644 51
+ 10648 51
= 10980 1
+ 51 3476
+ 1 10982
+ 5 313
+ 51 8
= 10984 10985
spec 34 1 1873
spec 33 51 10987
spec 10986 3476 10988
+ 3476 51
+ 1 10990
+ 10647 51
+ 5 10992
= 10993 8
+ 10647 1
+ 1 10647
= 10995 10996
spec 15 3476 1873
spec 10997 51 10998
refl 10991
law 11000
subst 10994 10990 10982 10999 11001
+ 10648 1
+ 5 10995
= 11003 11004
spec 22 3476 9457
spec 11005 51 11006
subst 10981 10991 10983 11002 11007
subst 10981 10983 10645 10989 11008
s 10644
= 1 10980
+ 10644 0
s 11012
+ 10648 0
s 11014
= 11015 193
add0 10644
law 11017
refl 11013
law 11019
subst 11016 11012 10644 11018 11020
addS 10644 0
law 11022
subst 10981 11013 11010 11021 11023
refl 10979
law 11025
subst 11011 10979 11010 11024 11026
= 741 193
= 643 1
* 10303 1
* 9654 5
= 11031 1
+ 55 335
+ 244 10359
= 11034 1
+ 1 335
+ 5 10359
= 11037 8
spec 10547 1 10548
refl 11036
law 11040
subst 11038 335 3476 11039 11041
+ 1 10359
= 11034 11043
refl 11033
law 11045
subst 11044 55 1 10069 11046
subst 11035 11036 10644 11042 11047
* 9654 1
+ 55 10011
= 11049 11050
spec 9677 112 9678
spec 11051 1 11052
subst 11032 11033 10644 11048 11053
= 643 64
refl 385
law 11056
subst 11055 380 10303 10521 11057
subst 11029 11030 10644 11054 11058
refl 522
law 11060
subst 11028 385 10644 11059 11061
subst 10978 11010 10979 11027 11062
subst 10978 10979 10645 11009 11063
refl 524
law 11065
subst 10977 522 10645 11064 11066
subst 10643 10970 10646 10975 11067
subst 10643 10646 10575 10969 11068
refl 525
law 11070
subst 10642 524 10575 11069 11071
subst 10137 10576 10147 10641 11072
subst 10137 10147 529 10571 11073
gen 11074
gen 11075
gen 11076
gen 11077
mp 534 10133 11078
intro 11079
imp 501 8882
all 11081
imp 11082 89
all 11083
imp 11084 89
imp 204 11085
all 11086
spec 11086 1 1873
spec 92 1 1873
mp 92 11088 11089
intro 11090
imp 384 8882
all 11092
imp 11093 89
all 11094
imp 11095 89
imp 234 11096
imp 11086 11097
all 11098
= 7 0
imp 11100 89
all 11101
imp 11102 89
imp 11103 512
all 11104
imp 11105 89
all 11106
imp 11107 89
imp 97 11108
ind 11086
* 6 112
s 11111
* 11112 1
* 264 0
s 11114
= 11113 11115
imp 11116 89
all 11117
imp 11118 89
imp 11103 11119
all 11120
spec 11106 0 1873
spec 181 1 1873
imp 97 186
imp 262 11124
imp 108 5366
imp 1267 11126
all 11127
spec 125 193 1873
spec 11128 0 11129
spec 11125 1 11130
mp 11103 11131 1873
spec 97 1 1873
mp 97 11132 11133
mp 180 11123 11134
intro 11135
dne 11136
intro 11137
gen 11138
mp 11121 11122 11139
intro 11140
intro 11141
mp 11109 11110 11142
spec 8113 5 8114
mp 102 11144 8116
mp 234 11145 1873
mp 204 1873 11146
= 7 636
imp 11148 89
all 11149
imp 11150 89
* 7601 17
s 11152
= 8892 11153
imp 11154 89
all 11155
imp 11156 89
imp 11151 11157
all 11158
imp 11159 89
all 11160
imp 11161 89
* 462 5
= 11163 9087
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
= 113 112
imp 11170 89
all 11171
imp 11172 89
* 592 5
= 11174 9098
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 8873 11181
imp 9035 11182
imp 7599 11183
imp 7592 11184
imp 7144 7649
imp 326 11186
all 11187
* 760 5
s 9123
= 11189 11190
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 234 11197
imp 7726 11198
imp 11188 11199
imp 7645 11200
all 11201
= 313 597
imp 11203 89
all 11204
imp 11205 89
= 59 765
imp 11207 89
all 11208
imp 11209 89
imp 445 11210
imp 326 11211
all 11212
* 793 5
* 6847 1
s 11215
= 11214 11216
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
imp 234 11223
imp 457 11224
imp 11213 11225
imp 11206 11226
all 11227
all 11228
spec 478 112 1873
spec 11229 17 11230
spec 11202 17 11231
spec 11185 5 11232
mp 441 11233 1873
mp 453 11234 1873
spec 92 17 1873
mp 11173 11235 11236
mp 815 11237 1873
= 7 638
imp 11239 89
all 11240
imp 11241 89
* 9228 17
s 11243
= 9260 11244
imp 11245 89
all 11246
imp 11247 89
imp 11242 11248
all 11249
imp 11250 89
all 11251
imp 11252 89
= 7 848
imp 11254 89
all 11255
imp 11256 89
* 7866 1
* 7897 17
s 11259
= 11258 11260
imp 11261 89
all 11262
imp 11263 89
imp 11257 11264
all 11265
imp 11266 89
all 11267
imp 11268 89
* 127 11244
+ 11270 17
* 9228 11271
s 11272
= 9260 11273
imp 11274 89
all 11275
imp 11276 89
imp 11242 11277
all 11278
* 17 9087
+ 11280 1
spec 11267 11281 1873
* 793 1
= 11283 5
imp 11284 89
all 11285
imp 11286 89
s 9333
* 8941 11288
* 112 11288
+ 11290 5
* 7601 11291
s 11292
= 1 11273
* 9228 1
s 11295
* 127 11296
+ 11297 1
* 9228 11298
s 11299
* 9230 11296
= 11300 11301
* 7897 1
s 11303
* 5 11304
+ 11305 1
* 7897 11306
s 11307
* 7897 5
s 11309
* 11310 11304
= 11308 11311
all 11312
spec 489 7601 1873
spec 11313 112 11314
spec 11302 5 11315
refl 11293
law 11317
subst 11294 11293 11289 11316 11318
= 1 127
imp 11320 89
* 9230 11244
= 9260 11322
imp 11323 89
all 11324
imp 11325 89
* 7897 446
s 11327
= 11283 11328
imp 11329 89
all 11330
imp 11331 89
* 11328 5
= 11283 11333
imp 11334 89
all 11335
imp 11336 89
imp 11332 11337
= 9180 17
imp 11339 89
all 11340
imp 11341 89
= 9180 69
imp 11343 89
all 11344
imp 11345 89
imp 11342 11346
all 11347
* 193 590
s 11349
spec 346 11350 1873
spec 11348 8941 11351
spec 11338 11288 11352
= 7 446
imp 11354 89
all 11355
imp 11356 89
= 11258 11328
imp 11358 89
all 11359
imp 11360 89
imp 9257 11361
spec 11362 1 1873
spec 210 1 1873
spec 209 127 11364
spec 349 1 1873
spec 348 127 11366
mp 11242 11367 1873
mp 3357 11365 11368
mp 11321 11369 1873
mp 11357 11363 11370
mp 9264 11353 11371
mp 11326 1873 11372
intro 11373
* 7897 112
s 11375
* 11328 11376
= 11258 11377
imp 11378 89
all 11379
imp 11380 89
subst 4213 1 127 1873 4278
* 848 765
s 11383
* 11384 1
= 11385 5
imp 11386 89
all 11387
imp 11388 89
* 11288 8941
= 1 11322
* 9230 1
* 1 9230
= 11392 11393
spec 66 8941 1873
spec 11394 11288 11395
refl 11289
law 11397
subst 11391 11289 11390 11396 11398
* 6817 1
= 11400 11244
imp 11401 89
all 11402
imp 11403 89
= 11385 11376
imp 11405 89
all 11406
imp 11407 89
* 11376 5
= 11385 11409
imp 11410 89
all 11411
imp 11412 89
imp 11408 11413
* 1022 798
s 11415
* 11416 1
= 11417 17
imp 11418 89
all 11419
imp 11420 89
= 11417 69
imp 11422 89
all 11423
imp 11424 89
imp 11421 11425
all 11426
spec 346 6788 1873
spec 11427 11288 11428
spec 11414 8941 11429
* 6788 17
= 11431 11288
spec 11402 17 1873
mp 11432 11433 1873
intro 11434
mp 11404 11430 11435
subst 11389 11390 11289 11399 11436
subst 11381 127 1 11382 11437
mp 11326 1873 11438
intro 11439
mp 11321 11374 11440
intro 11441
dne 11442
subst 11287 11289 11293 11319 11443
intro 11444
gen 11445
mp 11279 11282 11446
intro 11447
mp 11269 1873 11448
intro 11449
gen 11450
mp 11166 1873 11451
intro 11452
dne 11453
mp 11253 1873 11454
intro 11455
gen 11456
mp 11169 11238 11457
intro 11458
dne 11459
mp 11162 1873 11460
intro 11461
gen 11462
mp 11084 11147 11463
intro 11464
dne 11465
intro 11466
intro 11467
gen 11468
mp 11099 11143 11469
mp 11087 11091 11470
intro 11471
intro 11472
gen 11473
gen 11474
mp 521 11080 11475
intro 11476
s 148
* 17 11478
+ 11479 5
* 112 11480
s 11481
= 11482 1
* 17 17
* 5 11484
* 1 11485
+ 3168 2844
+ 11486 11487
+ 51 11488
s 430
* 11490 11478
= 1 11491
= 11491 1
+ 51 2844
+ 51 3168
* 11494 11495
+ 51 3444
+ 51 3155
* 11497 11498
= 11499 1
+ 11486 2844
+ 11495 11501
* 5 10140
+ 11503 3444
+ 11498 11504
= 11505 1
+ 3168 11501
+ 51 11507
+ 3155 11504
+ 51 11509
= 11510 313
+ 11503 1
+ 3155 11512
+ 3155 1
+ 11503 11514
= 11513 11515
+ 10159 8
+ 10159 1
+ 5 11518
= 11517 11519
all 11520
spec 34 3168 1873
spec 11521 11486 11522
spec 11516 2844 11523
refl 11508
law 11525
subst 11511 11507 11488 11524 11526
+ 11498 1
+ 51 11514
= 11528 11529
+ 9673 1
= 11531 10985
all 11532
spec 23 51 1873
spec 11533 3168 11534
spec 11530 11501 11535
subst 11506 11508 11489 11527 11536
* 51 11495
* 2844 11495
+ 11538 11539
* 51 11498
* 3444 11498
+ 11541 11542
= 11543 1
+ 11495 11539
+ 11498 11542
= 11546 11528
= 11542 1
+ 2844 11486
+ 3444 1
+ 1 3444
= 11550 11551
spec 15 2844 1873
spec 11552 11486 11553
* 2844 3168
+ 10455 11555
* 3444 51
* 3444 3155
+ 11557 11558
= 11559 1
+ 2844 11555
+ 3444 11558
= 11562 11550
= 11558 1
* 1 11484
* 5 11565
* 5 10139
* 17 11567
= 11568 1
* 64 11484
spec 3162 11484 3164
* 59 11484
* 69 10139
* 1 10139
= 11573 11574
refl 11572
law 11576
subst 11575 59 64 3171 11577
= 1 11573
spec 3468 1 3469
spec 84 11484 11580
subst 11579 11572 11566 11581 11577
subst 11569 11572 11570 11578 11582
subst 11569 11570 11486 11571 11583
* 17 3168
* 5 11585
* 112 3155
* 17 11587
= 11588 70
= 11587 1
* 3168 17
* 3155 1
* 5 335
= 11592 11593
spec 85 17 3163
spec 11594 17 11595
* 70 17
* 148 112
= 11598 3476
spec 3499 1 3500
refl 11597
law 11601
subst 11599 70 3168 11600 11602
= 1 11598
spec 10395 1 10396
spec 3467 17 11605
subst 11604 11597 11585 11606 11602
subst 11590 11597 11591 11603 11607
subst 11590 11591 11565 11596 11608
refl 11586
law 11610
subst 11589 11585 11565 11609 11611
spec 3510 3168 3511
subst 11564 11586 11566 11612 11613
subst 11564 11566 11486 11584 11614
refl 11561
law 11616
subst 11563 11555 11486 11615 11617
+ 1 11558
= 11559 11619
spec 53 2844 1873
refl 11556
law 11622
subst 11620 10455 2844 11621 11623
subst 11560 11561 11549 11618 11624
* 3444 313
+ 11557 3508
= 11626 11627
* 10161 8
* 10161 5
+ 11630 10389
= 11629 11631
all 11632
spec 74 2844 1873
spec 11633 51 11634
spec 11628 3168 11635
subst 11548 11556 11549 11625 11636
subst 11548 11549 11501 11554 11637
refl 11545
law 11639
subst 11547 11539 11501 11638 11640
+ 1 11542
= 11543 11642
= 11541 1
* 51 51
* 51 3168
+ 11645 11646
* 51 3155
+ 11645 11648
= 11649 1
+ 51 11646
+ 51 11648
= 11652 313
spec 56 3168 1873
refl 11651
law 11655
subst 11653 11646 3168 11654 11656
+ 1 11648
= 11649 11658
spec 56 51 1873
refl 11647
law 11661
subst 11659 11645 51 11660 11662
subst 11650 11651 11495 11657 11663
* 51 313
+ 11645 55
= 11665 11666
spec 10954 51 10955
spec 11667 3168 11668
subst 11644 11647 11495 11664 11669
refl 11540
law 11671
subst 11643 11538 11495 11670 11672
subst 11544 11545 11502 11641 11673
* 11497 1
+ 55 3508
= 11675 11676
spec 9677 2844 9678
spec 11677 11495 11678
subst 11500 11540 11502 11674 11679
subst 11500 11502 11489 11537 11680
* 11494 480
* 11497 11478
= 11683 11675
= 11478 1
+ 3168 51
+ 1 3155
= 11514 11687
spec 15 3168 1873
spec 11688 51 11689
s 3168
+ 3155 51
= 1 11692
= 11692 1
+ 3168 0
s 11695
+ 3155 0
s 11697
= 11698 193
add0 3168
law 11700
refl 11696
law 11702
subst 11699 11695 3168 11701 11703
addS 3168 0
law 11705
subst 11694 11696 11691 11704 11706
refl 11686
law 11708
subst 11693 11686 11691 11707 11709
= 11478 193
refl 480
law 11712
subst 11711 70 3168 11600 11713
subst 11685 11691 11686 11710 11714
subst 11685 11686 11495 11690 11715
refl 11682
law 11717
subst 11684 480 11495 11716 11718
* 1 11478
= 11491 11720
= 11490 1
+ 2844 51
spec 11552 51 11553
s 2844
+ 3444 51
= 1 11726
= 11726 1
+ 2844 0
s 11729
+ 3444 0
s 11731
= 11732 193
add0 2844
law 11734
refl 11730
law 11736
subst 11733 11729 2844 11735 11737
addS 2844 0
law 11739
subst 11728 11730 11725 11738 11740
refl 11723
law 11742
subst 11727 11723 11725 11741 11743
= 11490 193
refl 485
law 11746
subst 11745 69 2844 3501 11747
subst 11722 11725 11723 11744 11748
subst 11722 11723 11494 11724 11749
refl 486
law 11751
subst 11721 485 11494 11750 11752
subst 11493 11682 11496 11719 11753
subst 11493 11496 11489 11681 11754
subst 11492 486 11489 11755 11752
+ 11488 51
+ 3155 3444
+ 11503 11758
+ 11759 51
= 11760 1
+ 51 11487
+ 11486 11762
+ 11503 313
+ 51 11512
= 11764 11765
* 17 10164
+ 11767 8
+ 11767 1
+ 5 11769
= 11768 11770
all 11771
spec 34 11486 1873
spec 11772 51 11773
spec 11766 11487 11774
+ 11487 51
+ 11486 11776
+ 11758 51
+ 11503 11778
= 11779 11512
= 11778 1
+ 3168 11494
+ 3155 313
= 11783 11529
spec 11521 51 11522
spec 11784 2844 11785
+ 3168 11723
+ 3155 11726
= 11788 11514
refl 11787
law 11790
subst 11789 11723 11494 11724 11791
+ 11758 1
+ 3155 11550
= 11793 11794
+ 10159 5
+ 11796 1
= 11797 11517
all 11798
spec 23 3168 1873
spec 11799 2844 11800
spec 11795 51 11801
subst 11781 11787 11782 11792 11802
subst 11781 11782 11762 11786 11803
refl 11777
law 11805
subst 11780 11776 11762 11804 11806
+ 11759 1
+ 11503 11793
= 11808 11809
+ 11767 5
+ 11811 1
= 11812 11768
all 11813
spec 23 11486 1873
spec 11814 11487 11815
spec 11810 51 11816
subst 11761 11777 11763 11807 11817
subst 11761 11763 11489 11775 11818
s 11488
= 1 11760
+ 11488 0
s 11822
+ 11759 0
s 11824
= 11825 193
add0 11488
law 11827
refl 11823
law 11829
subst 11826 11822 11488 11828 11830
addS 11488 0
law 11832
subst 11761 11823 11820 11831 11833
refl 11757
law 11835
subst 11821 11757 11820 11834 11836
= 11482 193
= 11481 1
* 1 2844
+ 11840 5
+ 1 11841
* 17 11842
* 5 3444
+ 11844 17
+ 5 11845
* 112 11846
= 11847 1
* 17 11841
+ 70 11849
* 112 11845
+ 148 11851
= 11852 1
+ 3168 11849
+ 3155 11851
= 11855 11514
= 11851 1
* 17 11840
+ 11858 69
* 112 11844
+ 11860 430
= 11861 1
+ 11486 69
+ 11503 430
= 11864 11512
refl 11863
law 11866
subst 11865 69 2844 3501 11867
+ 1 430
= 11861 11869
= 11860 1
* 17 2844
* 1 11872
* 5 10843
= 11874 59
= 10843 1
* 2844 17
spec 3510 17 3511
* 69 17
= 10849 3476
refl 11879
law 11881
subst 11880 69 2844 3501 11882
= 1 10849
* 430 1
* 112 70
= 11885 11886
spec 10395 5 10396
spec 11887 17 11888
subst 11884 11879 11872 11889 11882
subst 11876 11879 11877 11883 11890
subst 11876 11877 11485 11878 11891
refl 11873
law 11893
subst 11875 11872 11485 11892 11894
* 3168 2844
spec 11594 2844 11595
* 70 2844
* 148 3444
= 11899 10138
refl 11898
law 11901
subst 11900 70 3168 11600 11902
= 1 11899
spec 3467 2844 11605
subst 11904 11898 11858 11905 11902
subst 11871 11898 11896 11903 11906
subst 11871 11896 11873 11897 11907
subst 11871 11873 11486 11895 11908
refl 11859
law 11910
subst 11870 11858 11486 11909 11911
subst 11862 11863 11501 11868 11912
+ 11844 1
* 112 11914
+ 11860 335
= 11915 11916
spec 10362 11840 10363
spec 11917 5 11918
subst 11857 11859 11501 11913 11919
refl 11854
law 11921
subst 11856 11849 11501 11920 11922
+ 1 11851
= 11852 11924
refl 11850
law 11926
subst 11925 70 3168 11600 11927
subst 11853 11854 11507 11923 11928
spec 10362 1 10363
spec 9524 11841 11930
subst 11848 11850 11507 11929 11931
subst 11848 11507 11488 11524 11932
= 11481 335
= 11480 1
+ 11841 1
+ 11845 5
= 11937 1
+ 11840 13
+ 11844 8
+ 5 11914
= 11940 11941
* 17 10161
+ 11943 8
+ 11943 1
+ 5 11945
= 11944 11946
all 11947
spec 34 11840 1873
spec 11948 1 11949
spec 11942 5 11950
+ 11840 8
+ 11844 18
= 11953 11914
refl 11952
law 11955
subst 11954 8 13 9721 11956
+ 11845 1
+ 11844 25
= 11958 11959
+ 11943 5
+ 11961 1
= 11962 11944
all 11963
spec 23 11840 1873
spec 11964 5 11965
spec 11960 1 11966
subst 11938 11952 11939 11957 11967
subst 11938 11939 11842 11951 11968
= 11480 13
= 11479 1
* 5 11495
* 17 11498
= 11973 1
+ 5 11840
spec 8851 11840 8852
* 5 3168
+ 9508 11977
* 17 3155
+ 9511 11979
= 11980 1
+ 5 11977
+ 17 11979
= 11983 25
= 11979 1
* 64 17
spec 3162 17 3164
* 59 17
* 69 112
= 11989 3476
refl 11988
law 11991
subst 11990 59 64 3171 11992
= 1 11989
spec 84 17 11580
subst 11994 11988 11977 11995 11992
subst 11985 11988 11986 11993 11996
subst 11985 11986 11840 11987 11997
refl 11982
law 11999
subst 11984 11977 11840 11998 12000
+ 1 11979
= 11980 12002
refl 11978
law 12004
subst 12003 9508 5 9534 12005
subst 11981 11982 11975 12001 12006
spec 9541 3168 9542
subst 11974 11978 11975 12007 12008
subst 11974 11975 11841 11976 12009
= 11479 70
refl 481
law 12012
subst 12011 480 11495 11716 12013
subst 11971 11972 11841 12010 12014
refl 482
law 12016
subst 11970 481 11841 12015 12017
subst 11935 11936 11842 11969 12018
refl 483
law 12020
subst 11934 482 11842 12019 12021
subst 11839 11843 11488 11933 12022
refl 484
law 12024
subst 11838 483 11488 12023 12025
subst 11483 11820 11757 11837 12026
subst 11483 11757 11489 11819 12027
subst 11483 11489 486 11756 12028
gen 12029
gen 12030
gen 12031
mp 490 11477 12032
intro 12033
* 6167 5
* 6788 1
s 12036
= 12035 12037
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
= 58 446
imp 12045 89
all 12046
spec 7598 193 1873
spec 317 1 1873
mp 317 12048 12049
imp 710 186
imp 7445 12051
spec 11128 17 11129
spec 12052 112 12053
+ 193 5
= 12055 17
spec 499 5 1873
+ 6 17
= 12058 1
+ 51 13
+ 168 5
= 1 12061
= 12061 1
+ 51 17
+ 12064 5
= 12065 1
+ 51 18
= 12067 313
refl 10985
law 12069
subst 12068 8 13 9721 12070
+ 12064 1
+ 51 25
= 12072 12073
spec 11533 5 11534
spec 12074 1 12075
subst 12066 10985 12060 12071 12076
= 12061 13
= 168 1
+ 5 51
spec 8851 51 8852
+ 17 51
= 1 12082
= 12082 1
+ 5 0
s 12085
+ 17 0
s 12087
= 12088 193
add0 5
law 12090
refl 12086
law 12092
subst 12089 12085 5 12091 12093
addS 5 0
law 12095
subst 12084 12086 6 12094 12096
refl 12080
law 12098
subst 12083 12080 6 12097 12099
subst 12079 12080 9673 12081 12100
refl 7
law 12102
subst 12078 6 9673 12101 12103
subst 12063 11531 12060 12077 12104
subst 12062 7 12060 12105 12103
+ 313 5
spec 11533 1 11534
spec 11532 5 12108
= 12058 42
= 6 1
+ 1 51
spec 15 1 1873
spec 14 51 12113
= 1 12080
= 12080 1
+ 1 0
s 12117
= 12086 193
add0 1
law 12120
refl 12118
law 12122
subst 12119 12117 1 12121 12123
addS 1 0
law 12125
subst 12116 12118 193 12124 12126
refl 12112
law 12128
subst 12115 12112 193 12127 12129
subst 12111 12112 313 12114 12130
refl 12055
law 12132
subst 12110 193 313 12131 12133
subst 12059 12107 12060 12109 12134
subst 12059 12060 7 12106 12135
subst 12059 7 17 1873 12136
mp 12056 12057 12137
intro 12138
mp 501 12054 12139
mp 1311 12140 1873
mp 8873 12050 12141
* 7748 5
s 11400
= 12143 12144
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
* 6167 1
* 6166 6166
* 6166 12153
s 12154
= 12152 12155
imp 12156 89
all 12157
= 313 6166
imp 12159 89
all 12160
imp 12161 89
spec 428 458 1873
spec 5120 446 5121
mp 5110 12164 5123
mp 7645 12165 1873
mp 12162 12163 12166
* 638 765
s 12168
* 12169 5
s 11385
= 12170 12171
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
* 636 17
* 636 7747
* 12179 12180
+ 12181 5
* 7748 12182
= 12183 12144
imp 12184 89
all 12185
imp 12186 89
* 380 6166
* 4593 12188
+ 12189 1
spec 12176 12190 1873
* 6167 12190
* 6788 12189
s 12193
= 12192 12194
spec 12185 12189 1873
= 12183 1
* 6167 12189
+ 12198 12152
* 7748 12181
+ 12200 12143
= 12201 1
+ 12198 12155
* 7747 7747
* 7747 12204
s 12205
+ 12200 12206
= 12207 1
* 591 12189
s 12209
+ 12198 12210
* 6726 12181
s 12212
+ 12200 12213
= 12214 1
+ 6167 591
* 12216 12189
s 12217
+ 7748 6726
* 12219 12181
s 12220
* 1 12181
s 12222
= 12221 12223
= 1 6817
= 6817 1
+ 380 168
* 12227 590
s 12228
+ 636 380
* 12230 597
s 12231
= 12232 1
+ 6166 591
s 12234
= 1 12219
+ 7748 1
+ 7747 1
s 12238
= 12237 12239
spec 11 6166 1873
spec 12240 591 12241
refl 12216
law 12243
subst 12236 12216 12235 12242 12244
= 12232 193
* 12230 1
+ 646 385
= 12247 12248
+ 638 5
* 12250 1
+ 4975 59
= 12251 12252
all 12253
spec 80 380 1873
spec 12254 168 12255
spec 12249 590 12256
refl 12229
law 12258
subst 12246 12228 12234 12257 12259
subst 12233 12235 12216 12245 12260
s 4118
= 6817 12262
+ 380 17
s 12264
= 1 12230
addS 380 17
law 12267
refl 12227
law 12269
subst 12266 12227 12265 12268 12270
= 638 193
+ 636 112
= 1 12273
refl 12264
law 12275
subst 12274 12264 127 1873 12276
refl 636
law 12278
subst 12272 127 12264 12277 12279
subst 9684 12265 12227 12271 12280
refl 6788
law 12282
subst 12263 636 12227 12281 12283
subst 12226 12229 12216 12261 12284
subst 12225 6788 12216 12285 12283
refl 12218
law 12287
subst 12224 12216 6788 12286 12288
+ 12198 12209
s 12290
+ 12200 12212
s 12292
= 12293 193
= 1 12220
* 12219 1
* 7748 1
* 6726 1
+ 12297 12298
= 12296 12299
+ 12169 5
* 12301 1
* 12169 1
+ 12303 59
= 12302 12304
all 12305
spec 80 6167 1873
spec 12306 591 12307
spec 12300 12189 12308
refl 12217
law 12310
subst 12295 12217 12290 12309 12311
refl 12291
law 12313
subst 12294 12290 12217 12312 12314
addS 12198 12209
law 12316
subst 12215 12291 12218 12315 12317
subst 12215 12218 12194 12289 12318
+ 12200 193
= 12207 12320
= 1 12212
= 12212 1
* 168 4593
* 590 12188
* 12324 12325
* 597 12180
* 1 12327
= 12328 12205
* 380 12179
= 1 12330
= 12330 1
* 380 278
* 636 5918
= 12334 646
refl 12333
law 12336
subst 12335 278 590 1873 12337
+ 11844 3155
+ 2844 12339
+ 5 12340
= 1 12334
= 12334 1
+ 5 2844
* 10303 12344
* 9654 10142
= 12346 1
+ 12344 12339
+ 10142 1
+ 17 11550
= 12349 12350
spec 9415 2844 9416
spec 12351 12339 12352
* 51 12344
* 112 12344
+ 12354 12355
* 51 10142
* 127 10142
+ 12357 12358
= 12359 1
+ 12344 12355
+ 10142 12358
= 12362 12349
= 12358 1
+ 3155 11844
+ 1 10159
= 11518 12366
spec 15 3155 1873
spec 12367 11844 12368
* 112 2844
+ 148 12370
* 127 3444
+ 146 12372
= 12373 1
+ 3155 12370
+ 10159 12372
= 12376 11518
= 12372 1
* 5 430
* 17 4320
= 12380 70
refl 12379
law 12382
subst 12381 430 3444 10549 12383
* 3155 17
* 10159 1
* 17 10011
= 12386 12387
spec 3468 112 3469
spec 12388 17 12389
* 148 17
* 146 112
= 12392 3476
refl 12391
law 12394
subst 12393 148 3155 10884 12395
= 1 12392
* 146 1
* 127 70
= 12398 12399
spec 10859 5 10860
spec 12400 17 12401
subst 12397 12391 12370 12402 12395
subst 12378 12391 12385 12396 12403
subst 12378 12385 12379 12390 12404
subst 12378 12379 11844 12384 12405
refl 12375
law 12407
subst 12377 12370 11844 12406 12408
+ 1 12372
= 12373 12410
refl 12371
law 12412
subst 12411 148 3155 10884 12413
subst 12374 12375 12365 12409 12414
* 127 25
+ 146 10011
= 12416 12417
* 446 8
+ 3472 9670
= 12419 12420
all 12421
spec 74 112 1873
spec 12422 5 12423
spec 12418 2844 12424
subst 12364 12371 12365 12415 12425
subst 12364 12365 12339 12369 12426
refl 12361
law 12428
subst 12363 12355 12339 12427 12429
+ 1 12358
= 12359 12431
= 12357 1
* 51 2844
+ 244 12434
+ 5254 10929
= 12436 1
+ 5 12434
+ 17 10929
= 12439 25
spec 56 2844 1873
refl 12438
law 12442
subst 12440 12434 2844 12441 12443
+ 1 10929
= 12436 12445
refl 12435
law 12447
subst 12446 244 5 10943 12448
subst 12437 12438 12344 12444 12449
spec 10950 2844 10956
subst 12433 12435 12344 12450 12451
refl 12356
law 12453
subst 12432 12354 12344 12452 12454
subst 12360 12361 12348 12430 12455
spec 11051 12344 11052
subst 12347 12356 12348 12456 12457
subst 12347 12348 12341 12353 12458
* 10303 278
* 9654 5918
= 12461 11049
= 5918 1
* 12064 5
* 10303 17
= 12465 1
+ 244 69
+ 5254 430
= 12468 1
+ 5 69
+ 17 430
= 12471 25
refl 12470
law 12473
subst 12472 69 2844 3501 12474
= 12468 11869
refl 12467
law 12477
subst 12476 244 5 10943 12478
subst 12469 12470 12344 12475 12479
= 11030 11033
spec 9677 17 9678
spec 12481 5 12482
subst 12466 12467 12344 12480 12483
= 5918 3168
= 380 1
spec 7260 51 7261
= 1 10503
= 10503 1
= 10508 193
add0 17
law 12491
refl 12088
law 12493
subst 12490 12087 17 12492 12494
addS 17 0
law 12496
subst 12489 12088 168 12495 12497
refl 12082
law 12499
subst 12488 12082 168 12498 12500
subst 12486 12082 12064 12487 12501
refl 278
law 12503
subst 12485 168 12064 12502 12504
subst 12463 12464 12344 12484 12505
refl 12460
law 12507
subst 12462 278 12344 12506 12508
* 1 5918
= 12334 12510
subst 12511 380 10303 10521 12337
subst 12343 12460 12345 12509 12512
subst 12343 12345 12341 12459 12513
subst 12342 12333 12341 12514 12337
+ 5 3155
* 12064 12516
+ 17 10159
* 10303 12518
= 12519 1
+ 2844 11844
+ 12516 12521
+ 3444 11943
+ 12518 12523
= 12524 1
+ 3155 12521
+ 5 12526
+ 10159 12523
+ 17 12528
= 12529 25
= 12528 1
+ 2844 12365
+ 10159 11943
+ 3444 12533
= 12534 11550
refl 12532
law 12536
subst 12535 12365 12339 12369 12537
+ 10159 11550
+ 3444 11518
= 12539 12540
+ 10274 8
+ 10274 1
+ 5 12543
= 12542 12544
all 12545
spec 34 3155 1873
spec 12546 2844 12547
spec 12541 11844 12548
subst 12531 12532 12340 12538 12549
refl 12527
law 12551
subst 12530 12526 12340 12550 12552
+ 12518 1
+ 17 11518
= 12554 12555
spec 9415 3155 9416
spec 12556 12521 12557
subst 12525 12527 12341 12553 12558
* 51 12516
* 17 12516
+ 12560 12561
* 51 12518
* 112 12518
+ 12563 12564
= 12565 1
+ 12516 12561
+ 12518 12564
= 12568 12554
= 12564 1
+ 69 11979
* 112 10159
+ 430 12572
= 12573 1
+ 2844 11979
+ 3444 12572
= 12576 11550
= 12572 1
* 2844 112
spec 3510 112 3511
* 430 127
= 12581 3166
refl 11989
law 12583
subst 12582 69 2844 3501 12584
= 1 12581
spec 11887 112 11888
subst 12586 11989 11979 12587 12584
subst 12578 11989 12579 12585 12588
subst 12578 12579 11844 12580 12589
refl 12575
law 12591
subst 12577 11979 11844 12590 12592
+ 1 12572
= 12573 12594
refl 12571
law 12596
subst 12595 69 2844 3501 12597
subst 12574 12575 12521 12593 12598
* 112 25
+ 430 335
= 12600 12601
spec 10362 5 10363
spec 12602 3155 12603
subst 12570 12571 12521 12599 12604
refl 12567
law 12606
subst 12569 12561 12521 12605 12607
+ 1 12564
= 12565 12609
= 12563 1
+ 244 11648
* 51 10159
+ 5254 12613
= 12614 1
+ 5 11648
+ 17 12613
= 12617 25
spec 56 3155 1873
refl 12616
law 12620
subst 12618 11648 3155 12619 12621
+ 1 12613
= 12614 12623
refl 12612
law 12625
subst 12624 244 5 10943 12626
subst 12615 12616 12516 12622 12627
spec 10950 3155 10956
subst 12611 12612 12516 12628 12629
refl 12562
law 12631
subst 12610 12560 12516 12630 12632
subst 12566 12567 12522 12608 12633
spec 12481 12516 12482
subst 12520 12562 12522 12634 12635
subst 12520 12522 12341 12559 12636
* 12064 4593
* 10303 12179
= 12639 11030
= 12179 1
* 10303 5
* 9654 17
= 12643 1
+ 244 148
+ 5254 146
= 12646 1
+ 5 148
+ 17 146
= 12649 25
refl 12648
law 12651
subst 12650 148 3155 10884 12652
+ 1 146
= 12646 12654
refl 12645
law 12656
subst 12655 244 5 10943 12657
subst 12647 12648 12516 12653 12658
spec 11051 5 11052
subst 12644 12645 12516 12659 12660
= 12179 3168
refl 4593
law 12663
subst 12662 380 10303 10521 12664
subst 12641 12642 12516 12661 12665
refl 12638
law 12667
subst 12640 4593 12516 12666 12668
* 1 12179
= 12330 12670
refl 12324
law 12672
subst 12671 168 12064 12502 12673
subst 12332 12638 12517 12669 12674
subst 12332 12517 12341 12637 12675
subst 12332 12341 12333 12515 12676
subst 12332 12333 6166 12338 12677
subst 12331 12324 6166 12678 12673
* 7747 1
= 12680 12205
= 1 12327
= 12327 1
* 590 380
* 12684 6166
* 597 636
* 12686 7747
* 1 7747
= 12687 12688
spec 4132 380 4133
refl 12685
law 12691
subst 12689 12684 6166 12690 12692
= 1 12687
* 12686 1
* 597 646
= 12695 12696
spec 4163 380 4164
spec 12697 6166 12698
subst 12694 12685 12325 12699 12692
subst 12683 12685 12153 12693 12700
refl 12325
law 12702
subst 12682 12325 12153 12701 12703
refl 12154
law 12705
subst 12681 12153 12325 12704 12706
subst 12329 6166 12324 12679 12707
* 12179 1
* 6726 12709
* 12330 3425
= 12710 12711
* 6772 59
* 765 1
* 643 12714
= 12713 12715
all 12716
* 4987 59
* 952 70
= 12718 12719
all 12720
all 12721
spec 436 168 1873
spec 12722 590 12723
spec 12717 4593 12724
spec 12712 12188 12725
subst 12323 12326 12154 12708 12726
refl 12209
law 12728
subst 12322 12209 12154 12727 12729
refl 12203
law 12731
subst 12321 12154 12209 12730 12732
subst 12208 12211 12194 12319 12733
+ 12200 1
= 12201 12735
refl 12199
law 12737
subst 12736 12152 12155 1873 12738
subst 12202 12203 12194 12734 12739
+ 12181 1
* 7748 12741
+ 12200 12297
= 12742 12743
* 12169 8
+ 12170 12303
= 12745 12746
all 12747
spec 74 6167 1873
spec 12748 12189 12749
spec 12744 1 12750
subst 12197 12199 12194 12740 12751
mp 12195 12196 12752
intro 12753
mp 12187 12191 12754
intro 12755
mp 12178 1873 12756
intro 12757
gen 12758
mp 12158 12167 12759
intro 12760
dne 12761
mp 12151 1873 12762
intro 12763
gen 12764
mp 12047 12142 12765
intro 12766
dne 12767
mp 12044 1873 12768
intro 12769
gen 12770
mp 233 1873 12771
intro 12772
dne 12773
intro 12774
intro 12775
intro 12776
intro 12777
gen 12778
gen 12779
gen 12780
gen 12781
mp 479 12034 12782
intro 12783
* 4320 69
= 12785 1
* 112 83
* 112 69
* 127 12788
= 12789 1
* 112 3161
* 146 148
= 1 12792
spec 12400 70 12401
refl 432
law 12795
subst 12793 432 12791 12794 12796
= 12789 10011
= 12788 1
* 17 148
= 1 12800
= 12800 1
= 12800 70
refl 3161
law 12804
subst 12803 70 3168 11600 12805
subst 12802 11977 11840 11998 12806
subst 12801 3161 11840 12807 12805
* 17 64
= 12370 1
* 1 69
= 12379 59
refl 12811
law 12813
subst 12812 69 2844 3501 12814
* 3168 5
spec 11594 5 11595
* 70 5
= 12391 3168
refl 12818
law 12820
subst 12819 70 3168 11600 12821
= 1 12391
spec 3467 5 11605
subst 12823 12818 12809 12824 12821
subst 12810 12818 12816 12822 12825
subst 12810 12816 12811 12817 12826
subst 12810 12811 11840 12815 12827
= 12788 335
refl 83
law 12830
subst 12829 59 64 3171 12831
subst 12799 12809 11840 12828 12832
subst 12799 11840 3161 12808 12833
refl 12787
law 12835
subst 12798 83 3161 12834 12836
subst 12790 12791 432 12797 12837
spec 10858 59 10861
subst 12786 12787 432 12838 12839
gen 12840
gen 12841
gen 12842
gen 12843
mp 437 12784 12844
intro 12845
spec 419 1 1873
mp 326 12847 1873
* 17 11484
s 12849
= 979 12850
imp 12851 89
all 12852
imp 12853 89
s 59
* 6 12855
= 12856 423
spec 12852 12855 1873
s 64
* 193 12859
* 1 1
* 1 12861
s 12862
= 12860 12863
subst 5103 5 193 1873 5105
* 6 5
s 12866
* 6407 12867
= 12868 1
+ 12861 12862
+ 12861 12870
+ 12861 12871
+ 1 12872
+ 1 12873
+ 1 12874
+ 51 12875
+ 51 12876
* 193 193
* 193 12878
s 12879
* 6 6
* 6 12881
s 12882
= 1 12883
= 12883 1
+ 12876 51
+ 421 422
+ 421 12887
+ 421 12888
+ 5 12889
+ 5 12890
+ 5 12891
+ 51 12892
+ 12893 51
= 12894 1
+ 12875 51
+ 51 12896
+ 12892 51
+ 51 12898
= 12899 313
= 12898 1
+ 51 12874
+ 1 12902
spec 10986 12874 10988
+ 12874 51
+ 1 12905
+ 12891 51
+ 5 12907
= 12908 8
= 12907 1
+ 51 12873
+ 1 12911
spec 10986 12873 10988
+ 12873 51
+ 1 12914
+ 12890 51
+ 5 12916
= 12917 8
= 12916 1
+ 51 12872
+ 1 12920
spec 10986 12872 10988
+ 12872 51
+ 1 12923
+ 12889 51
+ 5 12925
= 12926 8
= 12925 1
+ 51 12871
+ 12861 12929
+ 421 313
+ 421 1
+ 51 12932
= 12931 12933
+ 11484 8
+ 11484 1
+ 5 12936
= 12935 12937
all 12938
spec 34 12861 1873
spec 12939 51 12940
spec 12934 12871 12941
+ 12871 51
+ 12861 12943
+ 12888 51
+ 421 12945
= 12946 12932
= 12945 1
+ 51 12870
+ 12861 12949
spec 12934 12870 12941
+ 12870 51
+ 12861 12952
+ 12887 51
+ 421 12954
= 12955 12932
= 12954 1
+ 51 12862
+ 12861 12958
spec 12934 12862 12941
+ 12862 51
+ 12861 12961
+ 422 51
+ 421 12963
= 12964 12932
+ 422 1
+ 1 422
= 12966 12967
spec 15 12862 1873
spec 12968 51 12969
refl 12962
law 12971
subst 12965 12961 12958 12970 12972
+ 12887 1
+ 421 12966
= 12974 12975
+ 11484 5
+ 12977 1
= 12978 12935
all 12979
spec 23 12861 1873
spec 12980 12862 12981
spec 12976 51 12982
subst 12957 12962 12959 12973 12983
subst 12957 12959 12949 12960 12984
refl 12953
law 12986
subst 12956 12952 12949 12985 12987
+ 12888 1
+ 421 12974
= 12989 12990
spec 12980 12870 12981
spec 12991 51 12992
subst 12948 12953 12950 12988 12993
subst 12948 12950 12929 12951 12994
refl 12944
law 12996
subst 12947 12943 12929 12995 12997
+ 12889 1
+ 421 12989
= 12999 13000
spec 12980 12871 12981
spec 13001 51 13002
subst 12928 12944 12930 12998 13003
subst 12928 12930 12920 12942 13004
refl 12924
law 13006
subst 12927 12923 12920 13005 13007
+ 12890 1
+ 5 12999
= 13009 13010
spec 22 12872 9457
spec 13011 51 13012
subst 12919 12924 12921 13008 13013
subst 12919 12921 12911 12922 13014
refl 12915
law 13016
subst 12918 12914 12911 13015 13017
+ 12891 1
+ 5 13009
= 13019 13020
spec 22 12873 9457
spec 13021 51 13022
subst 12910 12915 12912 13018 13023
subst 12910 12912 12902 12913 13024
refl 12906
law 13026
subst 12909 12905 12902 13025 13027
+ 12892 1
+ 5 13019
= 13029 13030
spec 22 12874 9457
spec 13031 51 13032
subst 12901 12906 12903 13028 13033
subst 12901 12903 12876 12904 13034
refl 12897
law 13036
subst 12900 12896 12876 13035 13037
+ 12893 1
+ 51 13029
= 13039 13040
spec 11533 12875 11534
spec 13041 51 13042
subst 12895 12897 12877 13038 13043
s 12876
= 1 12894
+ 12876 0
s 13047
+ 12893 0
s 13049
= 13050 193
add0 12876
law 13052
refl 13048
law 13054
subst 13051 13047 12876 13053 13055
addS 12876 0
law 13057
subst 12895 13048 13045 13056 13058
refl 12886
law 13060
subst 13046 12886 13045 13059 13061
= 12883 193
= 12882 1
+ 1 12861
+ 1 13065
+ 51 13066
* 313 13067
+ 5 421
+ 5 13069
+ 51 13070
* 9673 13071
= 13072 1
+ 1 12871
+ 13067 13074
+ 5 12888
+ 13071 13076
= 13077 1
+ 13066 13074
+ 51 13079
+ 13070 13076
+ 51 13081
= 13082 313
= 13081 1
+ 13065 13074
+ 1 13085
+ 13069 13076
+ 5 13087
= 13088 8
= 13087 1
+ 12861 13074
+ 1 13091
+ 421 13076
+ 5 13093
= 13094 8
+ 421 8
+ 5 12932
= 13096 13097
spec 12939 1 12940
spec 13098 12871 13099
refl 13092
law 13101
subst 13095 13091 12873 13100 13102
+ 13069 1
= 13104 13097
spec 22 12861 9457
spec 13105 13074 13106
subst 13090 13092 12874 13103 13107
refl 13086
law 13109
subst 13089 13085 12874 13108 13110
+ 13070 1
+ 5 13104
= 13112 13113
spec 22 13065 9457
spec 13114 13074 13115
subst 13084 13086 12875 13111 13116
refl 13080
law 13118
subst 13083 13079 12875 13117 13119
+ 13071 1
+ 51 13112
= 13121 13122
spec 11533 13066 11534
spec 13123 13074 13124
subst 13078 13080 12876 13120 13125
* 51 13067
* 1 13067
+ 13127 13128
* 51 13071
* 5 13071
+ 13130 13131
= 13132 1
+ 13067 13128
+ 13071 13131
= 13135 13121
= 13131 1
* 1 13066
+ 52 13138
* 5 13070
+ 9508 13140
= 13141 1
+ 1 13138
+ 5 13140
= 13144 8
= 13140 1
* 1 13065
+ 12861 13147
* 5 13069
+ 421 13149
= 13150 12932
* 5 8
+ 421 59
= 13152 13153
spec 73 1 9562
spec 13154 12861 13155
refl 13148
law 13157
subst 13151 13147 12870 13156 13158
spec 13154 13065 13155
subst 13146 13148 12871 13159 13160
refl 13143
law 13162
subst 13145 13138 12871 13161 13163
+ 1 13140
= 13141 13165
refl 13139
law 13167
subst 13166 52 1 9570 13168
subst 13142 13143 13074 13164 13169
spec 9577 13066 9578
subst 13137 13139 13074 13170 13171
refl 13134
law 13173
subst 13136 13128 13074 13172 13174
+ 1 13131
= 13132 13176
= 13130 1
* 51 13066
+ 11645 13179
* 51 13070
+ 11645 13181
= 13182 1
+ 51 13179
+ 51 13181
= 13185 313
= 13181 1
* 51 13065
+ 55 13188
* 51 13069
+ 244 13190
= 13191 1
+ 1 13188
+ 5 13190
= 13194 8
= 13190 1
* 51 12861
+ 55 13197
* 51 421
+ 244 13199
= 13200 1
+ 1 13197
+ 5 13199
= 13203 8
spec 56 12861 1873
refl 13202
law 13206
subst 13204 13197 12861 13205 13207
+ 1 13199
= 13200 13209
refl 13198
law 13211
subst 13210 55 1 10069 13212
subst 13201 13202 13065 13208 13213
spec 10954 1 10955
spec 10953 12861 13215
subst 13196 13198 13065 13214 13216
refl 13193
law 13218
subst 13195 13188 13065 13217 13219
+ 1 13190
= 13191 13221
refl 13189
law 13223
subst 13222 55 1 10069 13224
subst 13192 13193 13066 13220 13225
spec 10953 13065 13215
subst 13187 13189 13066 13226 13227
refl 13184
law 13229
subst 13186 13179 13066 13228 13230
+ 1 13181
= 13182 13232
refl 13180
law 13234
subst 13233 11645 51 11660 13235
subst 13183 13184 13067 13231 13236
spec 11667 13066 11668
subst 13178 13180 13067 13237 13238
refl 13129
law 13240
subst 13177 13127 13067 13239 13241
subst 13133 13134 13075 13175 13242
spec 9677 1 9678
spec 9676 13067 13244
subst 13073 13129 13075 13243 13245
subst 13073 13075 12876 13126 13246
* 313 12878
* 9673 12881
= 13249 9674
= 12881 1
* 313 313
* 9673 9673
= 13253 1
+ 313 13065
spec 11532 13065 12108
* 1 313
+ 11665 13257
* 51 9673
* 5 9673
+ 13259 13260
= 13261 1
+ 313 13257
+ 9673 13260
= 13264 11531
= 13260 1
+ 52 12861
+ 9508 421
+ 1 421
= 13268 13269
refl 13267
law 13271
subst 13270 52 1 9570 13272
spec 9577 1 9578
subst 13266 13267 13065 13273 13274
refl 13263
law 13276
subst 13265 13257 13065 13275 13277
+ 1 13260
= 13261 13279
= 13259 1
+ 11645 244
= 13282 1
+ 51 55
+ 51 244
= 13285 313
refl 13284
law 13287
subst 13286 55 1 10069 13288
+ 1 244
= 13282 13290
refl 11666
law 13292
subst 13291 11645 51 11660 13293
subst 13283 13284 313 13289 13294
spec 11667 1 11668
subst 13281 11666 313 13295 13296
refl 13258
law 13298
subst 13280 11665 313 13297 13299
subst 13262 13263 13255 13278 13300
spec 9676 313 13244
subst 13254 13258 13255 13301 13302
subst 13254 13255 13067 13256 13303
* 313 193
* 9673 6
= 13306 9674
refl 13305
law 13308
subst 13307 193 313 12131 13309
* 1 6
= 12881 13311
refl 12878
law 13313
subst 13312 193 313 12131 13314
subst 13251 13305 13252 13310 13315
subst 13251 13252 13067 13304 13316
refl 13248
law 13318
subst 13250 12878 13067 13317 13319
* 1 12881
= 12882 13321
refl 12879
law 13323
subst 13322 193 313 12131 13324
subst 13064 13248 13068 13320 13325
subst 13064 13068 12876 13247 13326
refl 12880
law 13328
subst 13063 12879 12876 13327 13329
subst 12885 13045 12886 13062 13330
subst 12885 12886 12877 13044 13331
subst 12884 12880 12877 13332 13329
+ 51 313
+ 51 13065
* 13334 13335
+ 51 9673
+ 51 13069
* 13337 13338
= 13339 1
+ 1 13074
+ 51 13341
+ 13335 13342
+ 5 13076
+ 51 13344
+ 13338 13345
= 13346 1
+ 13065 13342
+ 51 13348
+ 13069 13345
+ 51 13350
= 13351 313
= 13350 1
+ 12861 13342
+ 1 13354
+ 421 13345
+ 5 13356
= 13357 8
= 13356 1
+ 12861 13341
+ 51 13360
+ 421 13344
+ 51 13362
= 13363 313
= 13362 1
spec 13098 13074 13099
subst 13365 13092 12874 13103 13366
refl 13361
law 13368
subst 13364 13360 12874 13367 13369
spec 12934 13341 12941
subst 13359 13361 12902 13370 13371
refl 13355
law 13373
subst 13358 13354 12902 13372 13374
spec 13105 13342 13106
subst 13353 13355 12903 13375 13376
subst 13353 12903 12876 12904 13377
refl 13349
law 13379
subst 13352 13348 12876 13378 13380
+ 13338 1
+ 51 13104
= 13382 13383
spec 11533 13065 11534
spec 13384 13342 13385
subst 13347 13349 12877 13381 13386
* 51 13335
* 313 13335
+ 13388 13389
* 51 13338
* 9673 13338
+ 13391 13392
= 13393 1
+ 13335 13389
+ 13338 13392
= 13396 13382
= 13392 1
+ 1 12870
+ 13335 13399
+ 5 12887
+ 13338 13401
= 13402 1
+ 13065 13399
+ 51 13404
+ 13069 13401
+ 51 13406
= 13407 313
= 13406 1
+ 12861 13399
+ 1 13410
+ 421 13401
+ 5 13412
= 13413 8
spec 13098 12870 13099
refl 13411
law 13416
subst 13414 13410 13074 13415 13417
spec 13105 13399 13106
subst 13409 13411 13341 13418 13419
refl 13405
law 13421
subst 13408 13404 13341 13420 13422
spec 13384 13399 13385
subst 13403 13405 13342 13423 13424
* 1 13335
+ 13388 13426
* 5 13338
+ 13391 13428
= 13429 1
+ 13335 13426
+ 13338 13428
= 13432 13382
= 13428 1
+ 52 13147
+ 9508 13149
= 13436 1
+ 1 13147
+ 5 13149
= 13439 8
refl 13438
law 13441
subst 13440 13147 12870 13156 13442
+ 1 13149
= 13436 13444
refl 13435
law 13446
subst 13445 52 1 9570 13447
subst 13437 13438 13399 13443 13448
spec 9577 13065 9578
subst 13434 13435 13399 13449 13450
refl 13431
law 13452
subst 13433 13426 13399 13451 13453
+ 1 13428
= 13429 13455
= 13391 1
+ 11645 13188
+ 11645 13190
= 13459 1
+ 51 13188
+ 51 13190
= 13462 313
refl 13461
law 13464
subst 13463 13188 13065 13217 13465
= 13459 13221
refl 13458
law 13468
subst 13467 11645 51 11660 13469
subst 13460 13461 13335 13466 13470
spec 11667 13065 11668
subst 13457 13458 13335 13471 13472
refl 13427
law 13474
subst 13456 13388 13335 13473 13475
subst 13430 13431 13400 13454 13476
spec 9676 13335 13244
subst 13398 13427 13400 13477 13478
subst 13398 13400 13342 13425 13479
refl 13395
law 13481
subst 13397 13389 13342 13480 13482
+ 1 13392
= 13393 13484
refl 13390
law 13486
subst 13485 13388 13335 13473 13487
subst 13394 13395 13343 13483 13488
* 13337 1
+ 55 9674
= 13490 13491
spec 9677 313 9678
spec 13492 13335 13493
subst 13340 13390 13343 13489 13494
subst 13340 13343 12877 13387 13495
* 193 1
s 13497
* 13334 13498
* 13337 12867
= 13500 13490
= 12867 1
+ 13065 51
+ 13069 51
= 13504 1
+ 51 12861
+ 1 13506
spec 10986 12861 10988
+ 12861 51
+ 1 13509
+ 421 51
+ 5 13511
= 13512 8
= 12932 13269
spec 15 12861 1873
spec 13514 51 13515
refl 13510
law 13517
subst 13513 13509 13506 13516 13518
spec 13105 51 13106
subst 13505 13510 13507 13519 13520
subst 13505 13507 13335 13508 13521
s 13065
= 1 13504
+ 13065 0
s 13525
+ 13069 0
s 13527
= 13528 193
add0 13065
law 13530
refl 13526
law 13532
subst 13529 13525 13065 13531 13533
addS 13065 0
law 13535
subst 13505 13526 13523 13534 13536
refl 13503
law 13538
subst 13524 13503 13523 13537 13539
= 12867 193
= 12866 1
* 313 1
* 9673 5
= 13544 1
+ 55 12861
+ 244 421
= 13547 13269
refl 13546
law 13549
subst 13548 55 1 10069 13550
spec 9676 1 13244
subst 13545 13546 13065 13551 13552
= 12866 64
refl 13497
law 13555
subst 13554 193 313 12131 13556
subst 13542 13543 13065 13553 13557
refl 13498
law 13559
subst 13541 13497 13065 13558 13560
subst 13502 13523 13503 13540 13561
subst 13502 13503 13335 13522 13562
refl 13499
law 13564
subst 13501 13498 13335 13563 13565
* 1 12867
= 12868 13567
s 193
= 6407 1
+ 313 51
+ 9673 51
= 13572 1
+ 51 12112
+ 51 12080
= 13575 313
refl 13574
law 13577
subst 13576 12112 313 12114 13578
spec 11532 51 12108
subst 13573 13574 13334 13579 13580
s 313
= 1 13572
+ 313 0
s 13584
+ 9673 0
s 13586
= 13587 193
add0 313
law 13589
refl 13585
law 13591
subst 13588 13584 313 13590 13592
addS 313 0
law 13594
subst 13573 13585 13582 13593 13595
refl 13571
law 13597
subst 13583 13571 13582 13596 13598
= 6407 193
refl 13569
law 13601
subst 13600 193 313 12131 13602
subst 13570 13582 13571 13599 13603
subst 13570 13571 13334 13581 13604
* 13569 13498
refl 13606
law 13607
subst 13568 13569 13334 13605 13608
subst 12869 13499 13336 13566 13609
subst 12869 13336 12877 13496 13610
subst 12869 12877 12880 13333 13611
subst 12864 193 5 12865 13612
mp 12857 12858 13613
intro 13614
mp 12854 1873 13615
intro 13616
gen 13617
mp 196 12848 13618
intro 13619
dne 13620
intro 13621
gen 13622
mp 429 12846 13623
intro 13624
spec 198 1 1873
spec 3380 1 3381
mp 326 13627 1873
subst 4213 1 0 1873 4278
mp 3378 13628 13629
intro 13630
mp 192 13626 13631
intro 13632
gen 13633
mp 420 13625 13634
intro 13635
imp 407 89
all 13637
= 8134 17
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
imp 691 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
* 193 5
spec 397 13649 1873
spec 13648 17 13650
imp 699 89
all 13652
imp 13653 89
spec 13652 1 1873
imp 8141 699
* 459 1
+ 13657 5
= 13658 590
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 5883 13663
imp 13664 89
imp 13665 5892
all 13666
= 400 597
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
imp 268 13672
imp 13673 89
= 597 270
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
imp 268 13679
imp 13680 89
imp 13674 13681
all 13682
all 13683
spec 411 112 1873
spec 13684 17 13685
spec 13667 5 13686
spec 13656 1 13687
mp 407 13688 1873
mp 277 13655 13689
intro 13690
mp 13654 1873 13691
intro 13692
gen 13693
mp 13638 13651 13694
intro 13695
dne 13696
gen 13697
gen 13698
gen 13699
mp 418 13636 13700
intro 13701
mp 406 1873 8280
intro 13703
dne 13704
mp 268 1873 13705
mp 404 1873 1873
intro 13707
intro 13708
mp 406 1873 13709
intro 13710
dne 13711
spec 542 1 1873
= 1 8293
subst 13714 400 127 1873 8301
subst 4556 400 270 8302 13715
mp 271 13713 13716
intro 13717
mp 544 1873 13718
intro 13719
gen 13720
mp 403 13712 13721
intro 13722
dne 13723
mp 274 13706 13724
intro 13725
intro 13726
gen 13727
gen 13728
gen 13729
gen 13730
mp 412 13702 13731
intro 13732
= 386 168
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
imp 384 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 396 13743
all 13744
= 7 168
imp 13746 89
all 13747
imp 13748 89
+ 979 5
= 13750 0
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
imp 13749 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
ind 396
+ 58 0
= 13762 0
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 317 13767
imp 13768 89
spec 13758 0 1873
mp 317 1873 12049
* 193 0
+ 13772 0
= 13773 0
spec 13764 0 1873
* 6 0
+ 13776 0
= 13777 1
mul0 193
law 13779
add0 13772
law 13781
subst 13778 13772 0 13780 13782
mp 13774 13775 13783
intro 13784
mp 13766 13771 13785
intro 13786
mp 13769 13770 13787
intro 13788
mp 13760 13761 13789
+ 646 5
= 13791 380
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
imp 11151 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
mp 390 1873 1873
intro 13802
intro 13803
mp 392 1873 13804
intro 13805
dne 13806
+ 4975 5
= 13808 636
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
imp 11242 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
= 6 380
imp 13819 89
= 6106 636
imp 13821 89
all 13822
imp 13823 89
+ 646 168
= 13825 380
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 13824 13830
imp 13831 89
spec 13816 6 1873
imp 12079 89
= 6111 5
imp 13835 89
all 13836
imp 13837 89
imp 13834 13838
imp 5366 13839
spec 210 6 1873
spec 13840 380 13841
mp 7466 13842 1873
mp 13820 13843 1873
mp 13824 1873 13844
+ 385 6
= 13846 168
spec 13827 1 1873
+ 643 168
= 13849 1
s 386
s 8323
= 13852 193
refl 13851
law 13854
subst 13853 386 17 1873 13855
addS 385 5
law 13857
subst 13850 13851 168 13856 13858
mp 13847 13848 13859
intro 13860
mp 13829 13845 13861
intro 13862
mp 13832 13833 13863
intro 13864
mp 13818 1873 13865
intro 13866
+ 646 0
= 13868 380
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
imp 5114 13873
imp 13874 89
spec 13816 0 1873
spec 317 112 1873
mp 5114 1873 13877
* 380 193
+ 13879 0
= 13880 168
spec 13870 193 1873
+ 8753 0
= 13883 1
+ 385 380
= 8598 1
+ 64 1
+ 64 168
= 13887 13888
= 1 636
= 1 168
refl 6
law 13892
subst 13891 6 380 1873 13893
refl 380
law 13895
subst 13890 380 6 13894 13896
+ 58 6
refl 13898
law 13899
subst 13889 6 380 13897 13900
subst 13886 13846 168 13859 13901
mulS 380 1
law 13903
add0 13879
law 13905
subst 13884 13879 13885 13904 13906
subst 13884 13885 168 13902 13907
mp 13881 13882 13908
intro 13909
mp 13872 13878 13910
intro 13911
mp 13875 13876 13912
intro 13913
mp 13818 1873 13914
intro 13915
mp 13820 13867 13916
intro 13917
dne 13918
mp 13818 1873 13919
intro 13920
gen 13921
mp 389 13807 13922
intro 13923
dne 13924
intro 13925
mp 392 1873 8488
intro 13927
dne 13928
mp 384 13926 13929
mp 13801 1873 13930
intro 13931
gen 13932
mp 395 1873 13933
intro 13934
dne 13935
intro 13936
gen 13937
mp 13745 13790 13938
gen 13939
mp 398 13733 13940
intro 13941
= 8 380
imp 13943 89
all 13944
imp 13945 89
imp 13946 365
imp 326 13947
all 13948
imp 13949 369
imp 13950 89
imp 13951 89
imp 326 13952
imp 13953 89
imp 13954 89
all 13955
imp 13956 89
imp 377 13957
all 13958
imp 216 89
all 13960
imp 13961 89
imp 13962 365
imp 326 13963
all 13964
imp 13965 200
imp 13966 89
imp 13967 89
imp 326 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
ind 377
= 59 168
imp 13975 89
all 13976
imp 13977 89
imp 13962 13978
imp 326 13979
all 13980
imp 102 89
imp 13981 13982
imp 13983 89
imp 13984 89
imp 317 13985
imp 13986 89
spec 13971 193 1873
= 313 0
imp 13989 89
all 13990
imp 13991 89
spec 181 0 1873
imp 108 326
imp 322 13994
all 13995
spec 125 51 1873
spec 13996 1 13997
spec 13995 0 13998
mp 326 13999 1873
mp 13962 14000 1873
mp 13992 13993 14001
intro 14002
dne 14003
intro 14004
intro 14005
gen 14006
mp 13981 1873 14007
mp 102 14008 8116
intro 14009
mp 13984 13771 14010
intro 14011
mp 13987 13988 14012
intro 14013
mp 13973 13974 14014
= 8 636
imp 14016 89
all 14017
imp 14018 89
imp 14019 365
imp 326 14020
all 14021
imp 710 89
imp 14022 14023
imp 14024 89
imp 14025 89
imp 326 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
* 5 168
= 313 14032
imp 14033 89
all 14034
imp 14035 89
* 17 380
= 59 14037
imp 14038 89
all 14039
imp 14040 89
imp 13946 14041
imp 326 14042
all 14043
= 113 14032
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
imp 14044 14049
imp 14050 89
imp 14051 89
imp 14036 14052
imp 14053 89
spec 14029 13311 1873
= 313 168
imp 14056 89
all 14057
imp 14058 89
spec 333 1 1873
spec 332 6 14060
mp 326 14061 1873
spec 317 5 1873
mp 14059 14062 14063
mp 14036 1873 14064
imp 13891 89
= 70 112
imp 14067 89
all 14068
imp 14069 89
= 70 148
imp 14071 89
all 14072
imp 14073 89
imp 14070 14074
spec 346 1 1873
spec 345 5 14076
spec 14075 168 14077
imp 445 494
imp 326 14079
spec 14080 1 1873
mp 326 14081 1873
spec 348 17 11366
spec 209 168 11364
mp 13946 14084 1873
mp 14066 14085 1873
mp 384 14083 14086
mp 361 14082 14087
mp 365 14078 14088
mp 14041 1873 14089
intro 14090
= 64 14032
spec 14039 5 1873
= 3168 14037
subst 4213 1 168 1873 4278
* 1 380
= 385 14096
spec 66 168 1873
spec 14097 5 14098
subst 14094 168 1 14095 14099
mp 14092 14093 14100
intro 14101
mp 14041 1873 14102
intro 14103
mp 14066 14091 14104
intro 14105
dne 14106
intro 14107
intro 14108
gen 14109
mp 14044 1873 14110
= 8 14032
imp 14112 89
all 14113
imp 14114 89
spec 7252 1 7253
spec 8984 13311 14116
mp 121 14117 1873
spec 356 1 1873
spec 355 6 14119
mp 14059 14120 14063
mp 14115 14118 14121
mp 14048 14111 14122
intro 14123
mp 14051 14065 14124
intro 14125
mp 14054 14055 14126
intro 14127
intro 14128
mp 121 1873 1873
intro 14130
intro 14131
mp 370 1873 14132
intro 14133
dne 14134
mp 121 14129 14135
intro 14136
mp 368 1873 1873
intro 14138
intro 14139
mp 370 1873 14140
intro 14141
dne 14142
mp 368 14137 14143
intro 14144
mp 371 1873 1873
intro 14146
intro 14147
mp 373 1873 14148
intro 14149
dne 14150
mp 371 14145 14151
intro 14152
mp 373 1873 7423
intro 14154
dne 14155
mp 326 14153 14156
intro 14157
mp 374 14158 1873
mp 14031 1873 14159
intro 14160
gen 14161
mp 376 1873 14162
intro 14163
dne 14164
intro 14165
gen 14166
mp 13959 14015 14167
gen 14168
mp 379 13942 14169
intro 14170
+ 9511 1
= 14172 69
imp 14173 89
all 14174
imp 14175 89
= 25 9511
imp 14177 89
all 14178
imp 14179 89
= 113 10348
imp 14181 89
all 14182
imp 14183 89
+ 10348 1
= 14185 5
imp 14186 89
all 14187
imp 14188 89
imp 14189 121
imp 14184 14190
spec 8985 9508 8986
spec 14191 59 14192
= 5 9508
imp 1688 121
spec 110 5 1873
spec 14195 9508 14196
= 1 9511
refl 9508
law 14199
subst 14198 9508 5 9534 14200
mp 14194 14197 14201
mp 14180 14193 14202
= 14185 148
imp 14204 89
all 14205
imp 14206 89
imp 326 14207
imp 11173 14208
= 147 10359
imp 14210 89
all 14211
imp 14212 89
imp 108 14213
imp 9035 14214
all 14215
= 1696 112
imp 14217 89
all 14218
imp 14219 89
+ 3447 1
= 14221 148
imp 14222 89
all 14223
imp 14224 89
imp 108 14225
imp 14220 14226
all 14227
all 14228
spec 157 5 1873
spec 14229 5 14230
spec 14216 51 14231
spec 14209 1 14232
mp 7458 14233 7460
mp 326 14234 1873
mp 14176 14203 14235
intro 14236
gen 14237
gen 14238
mp 357 14171 14239
intro 14240
+ 12082 1
= 14242 12080
imp 14243 89
all 14244
imp 14245 89
= 10226 18
imp 14247 89
all 14248
imp 14249 89
imp 14250 8982
all 14251
spec 166 5 1873
spec 14252 1 14253
spec 164 51 14254
= 169 12080
imp 14256 89
all 14257
imp 14258 89
= 14242 168
imp 14260 89
all 14261
imp 14262 89
+ 10503 1
= 14264 380
imp 14265 89
all 14266
imp 14267 89
= 14264 5
imp 14269 89
all 14270
imp 14271 89
imp 5366 14272
imp 14268 14273
+ 9685 1
= 14275 17
imp 14276 89
all 14277
imp 14278 89
= 14275 5
imp 14280 89
all 14281
imp 14282 89
imp 108 14283
imp 14279 14284
all 14285
spec 125 12080 1873
spec 14286 6 14287
spec 14274 12112 14288
= 12080 6
imp 12084 14272
spec 110 12080 1873
spec 14291 6 14292
subst 13891 6 9673 12101 13893
subst 12084 9673 6 14294 12081
mp 14290 14293 14295
mp 14263 14289 14296
= 7 12080
imp 14298 89
all 14299
imp 14300 89
= 740 168
imp 14302 89
all 14303
imp 14304 89
imp 186 5366
imp 14305 14306
spec 5375 193 5376
spec 14307 12112 14308
mp 173 14309 1873
= 193 12112
imp 12111 186
spec 110 193 1873
spec 14312 12112 14313
subst 12115 12112 313 12114 12129
subst 12111 313 12112 14315 12131
mp 14311 14314 14316
mp 14301 14310 14317
mp 14259 14297 14318
mp 14246 14255 14319
intro 14320
gen 14321
gen 14322
mp 350 14241 14323
intro 14324
= 10011 430
imp 14326 89
all 14327
imp 14328 89
* 112 64
= 14330 69
spec 14327 64 1873
* 127 2844
= 14333 1
* 335 5
* 10359 17
= 14336 3168
refl 14335
law 14338
subst 14337 335 17 1873 14339
= 1 14336
spec 10859 1 10860
spec 10394 5 14342
subst 14341 14335 14330 14343 14339
subst 14334 14335 69 14340 14344
mp 14331 14332 14345
intro 14346
mp 14329 1873 14347
intro 14348
gen 14349
mp 338 1873 14350
intro 14351
dne 14352
intro 14353
gen 14354
gen 14355
gen 14356
mp 347 14325 14357
intro 14358
+ 11645 1
= 14360 69
imp 14361 89
all 14362
imp 14363 89
= 313 11645
imp 14365 89
all 14366
imp 14367 89
= 14360 5
imp 14369 89
all 14370
imp 14371 89
imp 14372 326
imp 14368 14373
spec 13996 11645 13997
spec 14374 59 14375
= 51 11645
= 51 1
imp 14378 326
spec 110 51 1873
spec 14379 11645 14380
= 1 11645
refl 11645
law 14383
subst 14382 11645 51 11660 14384
mp 14377 14381 14385
mp 14368 14376 14386
= 14360 148
imp 14388 89
all 14389
imp 14390 89
imp 326 14391
imp 571 14392
= 9046 10359
imp 14394 89
all 14395
imp 14396 89
imp 108 14397
imp 441 14398
all 14399
spec 9061 5 9062
spec 14400 51 14401
spec 14393 1 14402
mp 322 14403 1873
mp 326 14404 1873
mp 14364 14387 14405
intro 14406
intro 14407
gen 14408
gen 14409
mp 334 14359 14410
intro 14411
imp 97 317
spec 175 0 1873
spec 14413 1 14414
mp 97 14415 11133
gen 14416
mp 318 14412 14417
intro 14418
= 51 251
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
imp 249 14424
imp 14425 89
= 51 270
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 268 14431
imp 14432 89
= 51 289
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 287 14438
imp 14439 89
imp 14433 14440
imp 262 14441
all 14442
all 14443
imp 14426 89
imp 14444 14445
imp 14446 89
imp 14447 89
imp 14426 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
spec 310 51 1873
s 11645
= 243 14455
imp 14456 89
all 14457
imp 14458 89
* 1 14455
+ 14460 51
= 51 14461
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
imp 14459 14466
imp 14467 89
* 168 51
s 14469
= 7 14470
imp 14471 89
all 14472
imp 14473 89
* 1 14470
+ 14475 5
= 51 14476
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 14474 14481
imp 14482 89
* 281 51
s 14484
= 280 14485
imp 14486 89
all 14487
imp 14488 89
* 1 14485
+ 14490 278
= 51 14491
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
imp 14489 14496
imp 14497 89
imp 14483 14498
imp 262 14499
all 14500
all 14501
imp 14468 89
imp 14502 14503
imp 14504 89
imp 14505 89
imp 14468 14506
imp 14507 89
spec 14451 51 1873
+ 242 0
= 14510 14455
spec 14457 0 1873
= 14510 1
+ 51 51
= 1 14455
= 14455 1
= 1 14514
= 14514 1
+ 51 0
s 14519
= 14520 193
add0 51
law 14522
refl 14520
law 14524
subst 14521 14519 51 14523 14525
addS 51 0
law 14527
subst 14518 14520 242 14526 14528
refl 14514
law 14530
subst 14517 14514 242 14529 14531
= 14455 193
refl 14455
law 14534
subst 14533 11645 51 11660 14535
subst 14516 242 14514 14532 14536
subst 14515 14455 14514 14537 14535
+ 14514 0
add0 14514
law 14540
= 14510 12117
refl 14510
law 14543
subst 14542 242 14514 14532 14544
subst 14513 14539 14514 14541 14545
subst 14513 14514 14455 14538 14546
mp 14511 14512 14547
intro 14548
mp 14459 1873 14549
* 0 14455
+ 14551 51
= 51 14552
spec 14463 0 1873
= 1 14552
= 14552 1
+ 0 51
spec 3 51 1873
= 14552 12112
= 14551 1
* 0 14514
spec 49 14514 1873
= 14551 48
refl 14551
law 14564
subst 14563 14455 14514 14537 14565
subst 14560 14561 0 14562 14566
refl 14552
law 14568
subst 14559 14551 0 14567 14569
subst 14556 14557 51 14558 14570
subst 14555 14552 51 14571 14569
mp 14553 14554 14572
intro 14573
mp 14465 14550 14574
intro 14575
mp 14468 1873 14576
mp 14502 1873 7522
mp 14468 14578 14576
intro 14579
mp 14505 14577 14580
intro 14581
mp 14508 14509 14582
intro 14583
mp 14453 14454 14584
intro 14585
mp 312 14419 14586
intro 14587
mp 186 1873 8830
intro 14589
dne 14590
intro 14591
gen 14592
gen 14593
mp 241 14588 14594
intro 14595
imp 4213 89
spec 209 5 11364
imp 369 361
spec 206 5 1873
spec 14599 1 14600
mp 200 14601 1873
mp 204 14598 14602
spec 14195 1 14196
subst 4213 1 5 1873 4278
mp 104 14604 14605
mp 108 1873 14606
intro 14607
mp 14597 14603 14608
intro 14609
gen 14610
gen 14611
mp 237 14596 14612
intro 14613
imp 117 89
= 221 220
* 112 193
= 220 14617
= 17 112
imp 14618 14619
imp 1311 14620
= 14617 221
= 112 5
imp 14622 14623
imp 8982 14624
all 14625
spec 226 5 1873
spec 14626 17 14627
spec 14621 1 14628
imp 14023 445
spec 206 17 1873
spec 14630 5 14631
mp 14615 14632 1873
mp 457 14629 14633
* 112 6
= 1 14635
refl 220
law 14637
subst 14636 220 221 1873 14638
mp 14616 14634 14639
subst 5103 5 17 14640 5105
mp 37 1873 14641
intro 14642
= 14617 220
imp 14644 3365
imp 132 14645
* 127 193
= 14647 221
= 127 5
imp 14648 14649
imp 7249 14650
all 14651
spec 226 17 1873
spec 14652 5 14653
spec 14646 1 14654
mp 117 14655 1873
mp 222 14656 1873
mp 37 1873 14657
intro 14658
mp 14615 14643 14659
intro 14660
dne 14661
intro 14662
gen 14663
gen 14664
gen 14665
mp 230 14614 14666
intro 14667
= 13311 0
= 127 128
= 1 9691
refl 10507
law 14672
subst 14671 10507 112 10511 14673
subst 14670 0 1 13629 14674
subst 3434 113 17 1873 14675
intro 14676
= 13887 0
= 10177 0
imp 14679 191
spec 218 64 1873
spec 14680 1 14681
+ 2844 5
= 14683 1
= 1 14032
mulS 1 5
law 14686
refl 13311
law 14688
subst 14685 13311 13887 14687 14689
subst 14684 13311 0 1873 14690
mp 14678 14682 14691
mp 191 14677 14692
intro 14693
+ 14635 13311
+ 14635 0
= 14695 14696
+ 1 14032
= 14698 12117
= 14032 0
imp 14699 14700
+ 1 14037
= 14702 13
= 14037 5
imp 14703 14704
all 14705
spec 46 13311 1873
spec 14706 0 14707
spec 14701 14635 14708
* 127 168
+ 14710 14032
= 14711 1
* 113 6
* 7064 168
= 14714 1
* 17 6
* 112 168
= 14717 1
+ 14710 0
= 1 14719
add0 14635
law 14721
refl 14696
law 14723
subst 14720 14696 14635 14722 14724
= 1 14710
refl 14635
law 14727
subst 14726 14635 14716 1873 14728
subst 14718 14635 14696 14725 14729
* 1 168
= 14714 14731
refl 14713
law 14733
subst 14732 113 17 1873 14734
subst 14715 14716 14696 14730 14735
+ 3155 112
+ 64 14737
+ 1 14738
= 1 14714
* 7259 9673
+ 5 127
* 14742 12064
= 14743 1
+ 1 64
+ 14745 14737
+ 12344 1
+ 5 10177
= 14747 14748
spec 22 64 9457
spec 14749 14737 14750
* 1 9673
* 112 9673
+ 14752 14753
* 5 12064
* 127 12064
+ 14755 14756
= 14757 1
+ 14745 14753
+ 12344 14756
= 14760 14747
= 14756 1
+ 112 3155
spec 9910 3155 9911
+ 10348 148
* 127 51
+ 14766 146
= 14767 1
+ 112 148
+ 127 146
= 14770 128
refl 14769
law 14772
subst 14771 148 3155 10884 14773
= 14767 12654
spec 53 112 1873
refl 14765
law 14777
subst 14775 10348 112 14776 14778
subst 14768 14769 14763 14774 14779
* 127 313
+ 14766 10011
= 14781 14782
spec 12422 51 12423
spec 14783 5 14784
subst 14762 14765 14763 14780 14785
subst 14762 14763 14737 14764 14786
refl 14759
law 14788
subst 14761 14753 14737 14787 14789
+ 1 14756
= 14757 14791
= 14755 1
+ 52 64
+ 9508 2844
+ 1 2844
= 14795 14796
refl 14794
law 14798
subst 14797 52 1 9570 14799
spec 9577 5 9578
subst 14793 14794 14745 14800 14801
refl 14754
law 14803
subst 14792 14752 14745 14802 14804
subst 14758 14759 14746 14790 14805
* 14742 1
+ 59 10011
= 14807 14808
spec 79 112 9588
spec 14809 9673 14810
subst 14744 14754 14746 14806 14811
subst 14744 14746 14739 14751 14812
* 7259 6
* 14742 168
= 14815 14807
refl 14814
law 14817
subst 14816 6 9673 12101 14818
spec 9910 1 9911
subst 14732 113 7259 14820 14734
subst 14715 14814 14741 14819 14821
subst 14715 14741 14739 14813 14822
subst 14740 14713 14739 14823 14734
+ 14737 14745
+ 10159 127
+ 14826 12344
= 14827 1
+ 64 112
+ 1 14829
+ 3155 14830
+ 2844 127
+ 5 14832
+ 10159 14833
= 14834 1
+ 3155 14829
+ 1 14836
+ 10159 14832
+ 5 14838
= 14839 8
+ 10159 10177
+ 2844 11518
= 14841 14842
spec 12546 64 12547
spec 14843 112 14844
refl 14837
law 14846
subst 14840 14836 14738 14845 14847
spec 12546 1 12547
spec 11520 14829 14849
subst 14835 14837 14739 14848 14850
+ 112 14745
+ 3155 14852
+ 127 12344
+ 10159 14854
= 14855 11518
= 14854 1
+ 112 64
+ 1 14858
+ 127 2844
+ 5 14860
= 14861 8
spec 9910 64 9911
refl 14859
law 14864
subst 14862 14858 14829 14863 14865
spec 9932 64 9933
subst 14857 14859 14830 14866 14867
refl 14853
law 14869
subst 14856 14852 14830 14868 14870
+ 14826 1
+ 10159 128
= 14872 14873
+ 10274 5
+ 14875 1
= 14876 12542
all 14877
spec 23 3155 1873
spec 14878 112 14879
spec 14874 14745 14880
subst 14828 14853 14831 14871 14881
subst 14828 14831 14739 14851 14882
+ 14737 13311
+ 14826 14032
= 14885 14872
= 14032 1
= 14032 59
subst 14888 6 9673 12101 14689
subst 14887 14752 14745 14802 14889
refl 14884
law 14891
subst 14886 13311 14745 14890 14892
= 14711 14698
= 14710 1
= 14710 10011
subst 14896 6 9673 12101 14728
subst 14895 14753 14737 14787 14897
refl 14695
law 14899
subst 14894 14635 14737 14898 14900
subst 14712 14884 14825 14893 14901
subst 14712 14825 14739 14883 14902
subst 14712 14739 14713 14824 14903
subst 14712 14713 14696 14736 14904
mp 14697 14709 14905
mp 14669 14694 14906
mp 3365 1873 14907
intro 14908
gen 14909
mp 116 1873 14910
intro 14911
dne 14912
intro 14913
intro 14914
gen 14915
gen 14916
gen 14917
mp 227 14668 14918
intro 14919
+ 5 193
= 14921 0
= 193 0
imp 14922 14923
imp 217 14924
all 14925
= 12117 0
= 0 0
imp 14927 14928
ind 217
refl 0
law 14931
intro 14932
mp 14929 14930 14933
= 9 0
nz 8
law 14936
s 18
= 14938 1
+ 17 6
= 1 14940
addS 5 1
law 14942
refl 14921
law 14944
subst 14941 14921 9 14943 14945
subst 14939 14921 0 1873 14946
mp 14935 14937 14947
intro 14948
dne 14949
intro 14950
intro 14951
gen 14952
mp 14926 14934 14953
gen 14954
mp 219 14920 14955
intro 14956
spec 5375 1 5376
spec 11127 5 14958
spec 6388 1 6389
mp 108 14960 1873
mp 187 14961 1873
mp 186 14959 14962
mp 204 14963 1873
mp 7503 7504 14964
intro 14965
dne 14966
intro 14967
intro 14968
gen 14969
gen 14970
mp 215 14957 14971
intro 14972
mp 192 13626 1873
spec 1303 1 1873
+ 636 5
= 14976 1
= 1 133
refl 135
law 14979
subst 14978 135 17 1873 14980
subst 4989 17 135 14981 4997
= 14976 128
+ 51 7259
+ 112 193
+ 127 6
= 1 14986
= 14986 1
+ 112 313
+ 127 9673
= 14990 1
+ 51 113
+ 51 7064
= 14993 313
refl 14992
law 14995
subst 14994 113 7259 14820 14996
+ 127 313
+ 51 128
= 14998 14999
spec 9922 51 9923
spec 15000 1 15001
subst 14991 14992 14984 14997 15002
= 14986 128
refl 14985
law 15005
subst 15004 193 313 12131 15006
subst 14988 14989 14984 15003 15007
subst 14987 14985 14984 15008 15006
+ 10303 1
+ 9654 5
= 15011 1
+ 9654 1
= 15013 14999
spec 11533 112 11534
spec 15014 1 15015
subst 15012 14992 14984 14997 15016
= 14976 13
refl 740
law 15019
subst 15018 380 10303 10521 15020
subst 14977 15010 14984 15017 15021
subst 14977 14984 14985 15009 15022
subst 14983 193 5 12865 15023
subst 14977 135 17 14982 15024
mp 1264 14975 15025
intro 15026
mp 1305 1873 15027
intro 15028
gen 15029
mp 196 14974 15030
intro 15031
dne 15032
mp 1267 1873 15033
intro 15034
= 112 113
= 1 10507
refl 12087
law 15038
subst 15037 12087 17 12492 15039
subst 15036 0 1 13629 15040
subst 5659 25 5 1873 15041
mp 37 1873 15042
intro 15043
dne 15044
mp 1267 1873 15045
intro 15046
mp 192 15035 15047
intro 15048
dne 15049
mp 1267 1873 15050
intro 15051
gen 15052
mp 107 1873 15053
intro 15054
dne 15055
intro 15056
intro 15057
gen 15058
gen 15059
mp 211 14973 15060
intro 15061
= 8 168
imp 15063 89
all 15064
imp 15065 89
imp 238 15066
all 15067
imp 206 15068
all 15069
imp 97 89
imp 15071 13962
all 15072
ind 206
mp 97 1873 11133
intro 15075
dne 15076
intro 15077
gen 15078
mp 15073 15074 15079
= 25 380
imp 15081 89
all 15082
imp 15083 89
spec 175 1 1873
spec 174 17 15085
spec 14630 1 1873
= 637 6
imp 15088 89
all 15089
imp 15090 89
imp 710 15091
spec 175 17 1873
spec 15092 1 15093
mp 121 15094 1873
subst 5372 193 5 12865 15095
mp 1267 1873 15096
intro 15097
mp 369 15087 15098
mp 361 15086 15099
subst 14019 193 5 12865 15100
mp 15084 1873 15101
intro 15102
gen 15103
mp 196 14974 15104
intro 15105
dne 15106
mp 15066 1873 15107
intro 15108
spec 97 6 1873
subst 13946 0 1 13629 15110
mp 15066 1873 15111
intro 15112
mp 192 15109 15113
intro 15114
dne 15115
intro 15116
gen 15117
intro 15118
gen 15119
mp 15070 15080 15120
mp 207 15062 15121
intro 15122
imp 14923 89
= 6 193
imp 15125 89
all 15126
imp 15127 89
imp 15124 15128
imp 198 15129
all 15130
imp 14928 89
= 0 193
imp 15133 89
all 15134
imp 15135 89
imp 15132 15136
ind 198
mp 14928 1873 14932
intro 15139
dne 15140
intro 15141
mp 15137 15138 15142
= 193 193
spec 15126 1 1873
refl 193
law 15146
mp 15144 15145 15147
intro 15148
intro 15149
intro 15150
gen 15151
mp 15131 15143 15152
mp 199 15123 15153
intro 15154
mp 186 14959 1873
spec 110 1 1873
spec 109 5 15157
subst 5103 5 1 1873 5105
mp 4213 15158 15159
mp 204 15156 15160
mp 7503 7504 15161
intro 15162
intro 15163
gen 15164
gen 15165
mp 190 15155 15166
intro 15167
nz 1
law 15169
= 14921 12085
+ 1 6
= 15172 12117
= 6 0
imp 15173 15174
+ 1 168
= 15176 13
= 168 5
imp 15177 15178
all 15179
spec 46 193 1873
spec 15180 0 15181
spec 15175 5 15182
= 14940 1
= 1 12087
refl 12085
law 15186
subst 15185 12085 5 12091 15187
subst 12063 5 12085 15188 1873
+ 17 9673
= 15190 1
+ 17 313
= 15192 12073
spec 9763 51 9764
spec 15193 1 15194
subst 15191 10985 12060 12071 15195
= 14940 25
subst 15197 193 313 12131 14945
subst 15184 10984 12060 15196 15198
subst 15184 12060 7 12106 15199
subst 15184 7 12085 15189 15200
mp 15171 15183 15201
mp 14923 15170 15202
mp 89 1873 15203
intro 15204
gen 15205
mp 179 1873 15206
intro 15207
dne 15208
intro 15209
gen 15210
mp 182 15168 15211
intro 15212
spec 14303 1 1873
+ 380 5
= 15215 193
= 1 135
refl 25
law 15218
subst 15217 25 5 1873 15219
subst 5103 5 25 15220 5105
= 15215 1
+ 51 42
s 25
s 135
= 1 15225
= 15225 1
+ 42 51
+ 5 112
+ 15229 51
= 15230 1
+ 1 12064
spec 10986 17 10988
+ 1 12082
+ 5 10503
= 15235 8
refl 15234
law 15237
subst 15236 12082 12064 12487 15238
+ 15229 1
= 15240 9761
spec 22 17 9457
spec 15241 51 15242
subst 15231 15234 15232 15239 15243
subst 15231 15232 15223 15233 15244
s 42
= 1 15230
+ 42 0
s 15248
+ 15229 0
s 15250
= 15251 193
add0 42
law 15253
refl 15249
law 15255
subst 15252 15248 42 15254 15256
addS 42 0
law 15258
subst 15231 15249 15246 15257 15259
refl 15228
law 15261
subst 15247 15228 15246 15260 15262
= 15225 193
spec 7260 1 7261
refl 15224
law 15266
subst 15264 25 42 15265 15267
subst 15227 15246 15228 15263 15268
subst 15227 15228 15223 15245 15269
subst 15226 15224 15223 15270 15267
+ 10303 5
= 15272 1
+ 51 135
= 15274 313
refl 12073
law 15276
subst 15275 25 42 15265 15277
= 15010 14992
spec 11533 17 11534
spec 15279 1 15280
subst 15273 12073 15223 15278 15281
= 15215 13
refl 169
law 15284
subst 15283 168 12064 12502 15285
subst 15222 12072 15223 15282 15286
subst 15222 15223 15224 15271 15287
subst 15216 25 5 15221 15288
mp 170 15214 15289
intro 15290
mp 14305 1873 15291
intro 15292
gen 15293
mp 107 1873 15294
intro 15295
dne 15296
intro 15297
gen 15298
gen 15299
mp 176 15213 15300
intro 15301
spec 130 1 1873
+ 113 5
= 15304 18
= 10226 113
= 7064 112
imp 15306 15307
= 6942 8
= 6941 5
imp 15309 15310
all 15311
spec 40 113 1873
spec 15312 17 15313
spec 15308 5 15314
+ 7064 17
= 15316 1
+ 1 15229
+ 133 5
= 1 15319
= 15319 1
+ 17 127
+ 15322 5
= 15323 1
+ 5 7259
spec 32 112 9779
+ 17 7064
= 15327 25
refl 9761
law 15329
subst 15328 113 7259 14820 15330
+ 15322 1
+ 17 128
= 15332 15333
spec 9415 112 9416
spec 15334 1 15335
subst 15324 9761 15325 15331 15336
subst 15324 15325 15318 15326 15337
= 15319 13
spec 9910 5 9911
refl 159
law 15341
subst 15339 135 15229 15340 15342
subst 15321 15240 15318 15338 15343
subst 15320 159 15318 15344 15342
+ 7259 5
+ 14742 17
= 15347 1
+ 1 135
+ 5 133
= 15350 8
refl 15349
law 15352
subst 15351 135 15229 15340 15353
+ 14742 1
= 15355 9931
spec 22 112 9457
spec 15356 5 15357
subst 15348 15349 15318 15354 15358
= 15316 42
refl 15304
law 15361
subst 15360 113 7259 14820 15362
subst 15317 15346 15318 15359 15363
subst 15317 15318 159 15345 15364
subst 15317 159 18 1873 15365
mp 15305 15315 15366
mp 114 15303 15367
intro 15368
mp 132 1873 15369
intro 15370
gen 15371
mp 162 1873 15372
intro 15373
dne 15374
intro 15375
gen 15376
gen 15377
gen 15378
mp 167 15302 15379
intro 15380
* 446 112
+ 15382 1
= 15383 146
imp 15384 89
all 15385
imp 15386 89
* 590 127
+ 15388 1
= 15389 15382
imp 15390 89
all 15391
imp 15392 89
+ 3155 10011
+ 15382 15394
= 15395 146
spec 15391 15394 1873
+ 10159 64
+ 15388 15398
= 15399 3476
= 1 9306
refl 553
law 15402
subst 15401 553 127 1873 15403
subst 2049 127 553 15404 2051
* 9306 5
+ 10159 15406
+ 15388 15407
* 9306 1
= 15408 15409
= 1 7064
refl 113
law 15412
subst 15411 113 17 1873 15413
subst 4989 17 113 15414 4997
= 15408 1
+ 3155 10274
+ 4440 15417
+ 64 15418
* 553 113
* 9306 7064
= 1 15421
= 15421 1
+ 5 446
* 15424 7259
+ 17 590
* 15426 14742
= 15427 1
+ 64 3155
+ 4440 10274
+ 15429 15430
+ 2844 10159
* 127 590
+ 4138 15433
+ 15432 15434
= 15435 1
+ 3155 15430
+ 64 15437
+ 10159 15434
+ 2844 15439
= 15440 10177
+ 10159 9385
+ 4138 11518
= 15442 15443
spec 12546 4440 12547
spec 15444 10274 15445
refl 15438
law 15447
subst 15441 15437 15418 15446 15448
+ 15432 1
= 15450 14842
spec 10294 3155 10295
spec 15451 15430 15452
subst 15436 15438 15419 15449 15453
* 5 7259
* 446 7259
+ 15455 15456
* 17 14742
* 590 14742
+ 15458 15459
= 15460 1
+ 15429 15456
+ 15432 15459
= 15463 15450
= 15459 1
+ 9670 15382
+ 4146 15388
= 15467 1
+ 4440 15382
+ 4138 15388
= 15470 9385
spec 3453 112 3454
refl 15469
law 15473
subst 15471 15382 10274 15472 15474
+ 1 15388
= 15467 15476
refl 15466
law 15478
subst 15477 9670 4440 9995 15479
subst 15468 15469 15430 15475 15480
* 590 8
+ 4146 3426
= 15482 15483
* 597 8
+ 3486 3425
= 15485 15486
all 15487
spec 74 446 1873
spec 15488 1 15489
spec 15484 112 15490
subst 15465 15466 15430 15481 15491
refl 15462
law 15493
subst 15464 15456 15430 15492 15494
+ 1 15459
= 15460 15496
= 15458 1
+ 59 3155
+ 69 10159
= 15500 12366
refl 15499
law 15502
subst 15501 59 64 3171 15503
spec 9525 1 9526
spec 72 112 15505
subst 15498 15499 15429 15504 15506
refl 15457
law 15508
subst 15497 15455 15429 15507 15509
subst 15461 15462 15431 15495 15510
* 15426 1
+ 70 3426
= 15512 15513
* 135 1
+ 335 59
= 15515 15516
all 15517
spec 80 5 1873
spec 15518 446 15519
spec 15514 7259 15520
subst 15428 15457 15431 15511 15521
subst 15428 15431 15419 15454 15522
* 15424 113
* 15426 7064
= 15525 15512
refl 15524
law 15527
subst 15526 113 7259 14820 15528
* 1 7064
= 15421 15530
spec 2833 5 2834
refl 15420
law 15533
subst 15531 553 15424 15532 15534
subst 15423 15524 15425 15529 15535
subst 15423 15425 15419 15523 15536
subst 15422 15420 15419 15537 15534
+ 4440 3155
+ 64 15539
+ 10274 15540
+ 4138 10159
+ 2844 15542
+ 15433 15543
= 15544 1
+ 10274 15539
+ 64 15546
+ 15433 15542
+ 2844 15548
= 15549 10177
= 15548 1
+ 10274 3155
+ 4440 15552
+ 15433 10159
+ 4138 15554
= 15555 9385
+ 15433 1
+ 1 15433
= 15557 15558
spec 15 10274 1873
spec 15559 3155 15560
refl 15553
law 15562
subst 15556 15552 15417 15561 15563
+ 15433 9385
+ 4138 15557
= 15565 15566
* 446 597
+ 15568 8
+ 15568 1
+ 5 15570
= 15569 15571
all 15572
spec 34 10274 1873
spec 15573 4440 15574
spec 15567 3155 15575
subst 15551 15553 15418 15564 15576
refl 15547
law 15578
subst 15550 15546 15418 15577 15579
+ 15433 10177
+ 2844 15557
= 15581 15582
spec 15573 64 15574
spec 15583 15539 15584
subst 15545 15547 15419 15580 15585
* 553 1
+ 3155 15587
+ 10274 15588
+ 15433 15407
= 15590 15557
= 15407 1
+ 64 4440
+ 3155 15593
+ 2844 4138
+ 10159 15595
= 15596 1
+ 3155 4440
+ 64 15598
+ 10159 4138
+ 2844 15600
= 15601 10177
spec 12367 4440 12368
refl 15599
law 15604
subst 15602 15598 15539 15603 15605
spec 14843 4440 14844
subst 15597 15599 15540 15606 15607
= 15407 11518
= 15406 1
* 15424 1
* 15426 5
= 15612 1
+ 59 9670
+ 69 4146
= 15615 1
+ 64 9670
+ 2844 4146
= 15618 10177
refl 15617
law 15620
subst 15619 9670 4440 9995 15621
= 15615 9999
refl 15614
law 15624
subst 15623 59 64 3171 15625
subst 15616 15617 15593 15622 15626
spec 15514 1 15520
subst 15613 15614 15593 15627 15628
= 15406 64
refl 15587
law 15631
subst 15630 553 15424 15532 15632
subst 15610 15611 15593 15629 15633
refl 15588
law 15635
subst 15609 15587 15593 15634 15636
subst 15592 15594 15540 15608 15637
refl 15589
law 15639
subst 15591 15588 15540 15638 15640
+ 1 15407
= 15408 15642
+ 15382 15588
refl 15644
law 15645
subst 15643 15382 10274 15472 15646
subst 15416 15589 15541 15641 15647
subst 15416 15541 15419 15586 15648
subst 15416 15419 15420 15538 15649
subst 15410 113 17 15415 15650
subst 15400 553 127 15405 15651
mp 15396 15397 15652
intro 15653
mp 15393 1873 15654
intro 15655
gen 15656
mp 116 1873 15657
intro 15658
dne 15659
mp 15387 1873 15660
intro 15661
gen 15662
mp 131 1873 15663
intro 15664
dne 15665
intro 15666
intro 15667
gen 15668
gen 15669
gen 15670
gen 15671
mp 158 15381 15672
intro 15673
+ 1177 1
= 15675 133
imp 15676 89
all 15677
imp 15678 89
+ 3290 1
= 15680 1177
imp 15681 89
all 15682
imp 15683 89
+ 1177 8
= 15685 133
spec 15682 8 1873
+ 3290 18
= 15688 7259
+ 9306 1
= 15688 15690
= 15688 1
+ 112 446
+ 5 15693
+ 1 15694
+ 553 113
+ 9306 7064
= 1 15697
= 15697 1
+ 15424 7259
+ 15426 14742
= 15701 1
+ 1 15693
+ 5 15703
spec 32 15693 9779
+ 446 7259
+ 5 15706
+ 590 14742
+ 17 15708
= 15709 25
= 15708 1
+ 1 1177
+ 5 3290
= 15713 8
spec 2833 112 2834
refl 15712
law 15716
subst 15714 1177 15693 15715 15717
+ 590 8
+ 5 1030
= 15719 15720
+ 597 8
+ 5 2284
= 15722 15723
all 15724
spec 34 446 1873
spec 15725 1 15726
spec 15721 112 15727
subst 15711 15712 15703 15718 15728
refl 15707
law 15730
subst 15710 15706 15703 15729 15731
+ 15426 1
+ 17 1030
= 15733 15734
spec 9415 446 9416
spec 15735 7259 15736
subst 15702 15707 15704 15732 15737
subst 15702 15704 15695 15705 15738
+ 15424 113
+ 15426 7064
= 15741 15733
refl 15740
law 15743
subst 15742 113 7259 14820 15744
+ 1 7064
= 15697 15746
refl 15696
law 15748
subst 15747 553 15424 15532 15749
subst 15699 15740 15700 15745 15750
subst 15699 15700 15695 15739 15751
subst 15698 15696 15695 15752 15749
+ 15693 13
+ 127 590
+ 15755 9466
= 15756 1
+ 1 15424
+ 112 15758
+ 5 15426
+ 127 15760
= 15761 1
+ 112 15424
+ 1 15763
+ 127 15426
+ 5 15765
= 15766 8
+ 127 25
= 15768 15333
spec 9922 5 9923
spec 15769 446 15770
refl 15764
law 15772
subst 15767 15763 15694 15771 15773
spec 9932 15424 9933
subst 15762 15764 15695 15774 15775
+ 446 13
+ 112 15777
+ 590 9466
+ 127 15779
= 15780 128
= 15779 1
+ 1 553
+ 5 9306
= 15784 8
refl 15783
law 15786
subst 15785 553 15424 15532 15787
spec 15721 5 15727
subst 15782 15783 15758 15788 15789
refl 15778
law 15791
subst 15781 15777 15758 15790 15792
+ 15755 1
+ 127 1030
= 15794 15795
+ 553 1
= 15797 9919
all 15798
spec 23 112 1873
spec 15799 446 15800
spec 15796 13 15801
subst 15757 15778 15759 15793 15802
subst 15757 15759 15695 15776 15803
+ 15693 8
+ 15755 18
= 15806 15794
refl 15805
law 15808
subst 15807 8 13 9721 15809
+ 1 18
= 15688 15811
refl 15685
law 15813
subst 15812 1177 15693 15715 15814
subst 15692 15805 15754 15810 15815
subst 15692 15754 15695 15804 15816
subst 15692 15695 15696 15753 15817
subst 15691 113 17 15415 15818
subst 15689 553 127 15405 15819
mp 15686 15687 15820
intro 15821
mp 15684 1873 15822
intro 15823
gen 15824
mp 116 1873 15825
intro 15826
dne 15827
mp 15679 1873 15828
intro 15829
gen 15830
mp 131 1873 15831
intro 15832
dne 15833
intro 15834
intro 15835
gen 15836
gen 15837
gen 15838
gen 15839
mp 145 15674 15840
intro 15841
= 9930 17
spec 14218 8 1873
+ 446 18
= 15845 1
= 15845 13
= 1 6941
subst 15848 7064 112 1873 7071
refl 112
law 15850
subst 11320 112 7064 15849 15851
+ 1 14742
+ 6941 5
= 1 15854
= 15854 1
+ 7256 5
= 15857 1
+ 5 4622
spec 32 127 9779
+ 17 553
= 15861 25
spec 9686 1 9687
refl 9931
law 15864
subst 15862 128 4622 15863 15865
+ 7256 1
+ 17 1696
= 15867 15868
spec 9415 127 9416
spec 15869 1 15870
subst 15858 9931 15859 15866 15871
subst 15858 15859 15853 15860 15872
= 15854 13
spec 9686 5 9687
refl 10226
law 15876
subst 15874 7064 14742 15875 15877
subst 15856 15355 15853 15873 15878
subst 15855 10226 15853 15879 15877
+ 127 13
+ 446 9466
= 15882 1
+ 5 6941
= 15884 8
refl 15746
law 15886
subst 15885 7064 14742 15875 15887
all 15721
spec 34 127 1873
spec 15889 1 15890
spec 9921 5 15891
subst 15883 15746 15853 15888 15892
= 15845 1696
refl 9930
law 15895
subst 15894 8 13 9721 15896
subst 15846 15881 15853 15893 15897
subst 15846 15853 10226 15880 15898
subst 15847 7064 112 15852 15899
subst 15846 113 17 15415 15900
mp 15843 15844 15901
intro 15902
mp 14220 1873 15903
intro 15904
gen 15905
mp 116 1873 15906
intro 15907
dne 15908
mp 8982 1873 15909
intro 15910
gen 15911
mp 116 1873 15912
intro 15913
dne 15914
intro 15915
intro 15916
gen 15917
gen 15918
gen 15919
mp 126 15842 15920
intro 15921
= 12085 1
spec 106 0 1873
= 12087 1
subst 15925 5 1 1873 12091
mp 15923 15924 15926
intro 15927
intro 15928
gen 15929
gen 15930
mp 111 15922 15931
intro 15932
= 12112 193
spec 100 51 1873
= 1 6
subst 15936 193 313 12131 15147
subst 12116 313 193 15937 12114
mp 15934 15935 15938
intro 15939
gen 15940
mp 103 15933 15941
intro 15942
spec 95 1 1873
spec 3 1 1873
mp 3 15944 15945
intro 15946
gen 15947
mp 98 15943 15948
intro 15949
= 12117 1
spec 90 0 1873
mp 15951 15952 12121
intro 15953
gen 15954
mp 93 15950 15955
intro 15956
* 69 193
* 17 221
= 15958 15959
imp 84 15960
all 15961
* 59 0
* 1 0
* 5 15964
= 15963 15965
ind 84
* 69 0
= 15968 1
* 5 0
* 17 0
= 15971 70
= 1 15970
mul0 1
law 15974
refl 15964
law 15976
subst 15973 15964 0 15975 15977
refl 15970
law 15979
subst 15972 0 15964 15978 15980
= 1 15971
mul0 5
law 15983
subst 15982 15970 0 15984 15980
subst 3378 15970 15965 15981 15985
mul0 59
law 15987
subst 15969 0 15965 15986 15988
mp 15966 15967 15989
* 430 6
= 15991 1
+ 82 69
* 430 5
+ 15994 430
= 15995 1
+ 83 69
+ 12788 430
= 15998 1
+ 59 5
* 17 16000
+ 69 17
* 112 16002
= 16003 335
= 1 14716
mulS 5 1
law 16006
refl 221
law 16008
subst 16005 221 16000 16007 16009
refl 16001
law 16011
subst 16004 16000 221 16010 16012
= 1 16003
+ 69 1
* 112 16015
+ 12788 335
= 16016 16017
spec 10362 59 10363
spec 16018 5 16019
subst 16014 16001 15997 16020 16012
subst 15999 16001 15959 16013 16021
= 15995 11869
refl 15993
law 16024
subst 16023 82 83 1873 16025
subst 15996 15997 15959 16022 16026
mulS 69 1
law 16028
subst 15992 15993 15959 16027 16029
intro 16030
gen 16031
mp 15962 15990 16032
gen 16033
gen 16034
mp 87 15957 16035
intro 16036
* 1912 5
= 16038 1
* 1 18
* 5 1912
= 16041 1
+ 3168 64
+ 3155 2844
= 16044 1
+ 70 64
+ 148 2844
+ 148 1
= 16047 16048
spec 66 1 1873
spec 65 5 16050
refl 16046
law 16052
subst 16049 64 59 16051 16053
= 16044 14796
spec 65 17 16050
refl 16043
law 16057
subst 16055 3168 70 16056 16058
subst 16045 16046 77 16054 16059
* 5 113
+ 3155 59
= 16061 16062
spec 73 17 9562
spec 16063 5 16064
subst 16042 16043 77 16060 16065
* 1912 1
* 1 1912
= 16067 16068
spec 66 18 1873
spec 16069 1 16070
subst 16039 16040 77 16066 16071
gen 16072
gen 16073
gen 16074
mp 81 16037 16075
intro 16076
* 17 14921
+ 69 220
= 16078 16079
imp 72 16080
all 16081
* 5 12117
+ 59 15970
= 16083 16084
ind 72
* 17 12085
= 16087 1
= 69 1
+ 59 0
+ 69 0
= 16091 16015
refl 16090
law 16093
subst 16092 0 15970 15985 16094
= 1 16091
add0 59
law 16097
subst 16096 16090 59 16098 16094
subst 16089 16090 16084 16095 16099
= 16087 70
refl 16083
law 16102
subst 16101 12117 1 12121 16103
subst 16088 59 16084 16100 16104
mp 16085 16086 16105
* 112 14940
= 16107 1
* 17 9
* 112 14938
= 16110 1
+ 68 17
* 112 18
+ 16113 112
= 16114 1
+ 71 17
+ 430 148
+ 16117 112
= 16118 1
+ 70 17
+ 69 16120
+ 148 112
+ 430 16122
+ 430 1
= 16123 16124
mulS 17 1
law 16126
subst 14636 220 16120 16127 14638
refl 16121
law 16129
subst 16125 16120 220 16128 16130
+ 16117 1
+ 430 16048
= 16132 16133
+ 4320 5
+ 16135 1
+ 4320 8
= 16136 16137
all 16138
spec 23 69 1873
spec 16139 70 16140
spec 16134 17 16141
subst 16119 16121 16079 16131 16142
= 16114 7259
refl 16112
law 16145
subst 16144 68 71 1873 16146
subst 16115 16116 16079 16143 16147
mulS 17 8
law 16149
subst 16111 16112 16079 16148 16150
= 16107 335
refl 16078
law 16153
subst 16152 14921 9 14943 16154
subst 16108 16109 16079 16151 16155
intro 16156
gen 16157
mp 16082 16106 16158
gen 16159
gen 16160
mp 75 16077 16161
intro 16162
= 221 13649
imp 65 16164
all 16165
= 15964 48
ind 65
= 15970 1
* 0 5
= 1 16170
spec 49 1 1873
refl 48
law 16173
subst 16171 48 0 16172 16174
subst 16169 0 48 16175 15975
mp 16167 16168 16176
= 14716 1
= 16002 1
+ 64 5
= 1 6404
spec 62 1 1873
spec 61 5 16182
refl 13649
law 16184
subst 16181 13649 16180 16183 16185
= 16002 42
refl 16000
law 16188
subst 16187 59 64 1873 16189
subst 16179 16180 13649 16186 16190
subst 16178 16000 13649 16191 16007
intro 16192
gen 16193
mp 16166 16177 16194
gen 16195
mp 67 16163 16196
intro 16197
* 6 193
+ 221 193
= 16199 16200
imp 61 16201
all 16202
+ 15964 0
= 13772 16204
ind 61
= 13776 1
+ 15970 0
= 1 16208
add0 15964
law 16210
refl 16204
law 16212
subst 16209 16204 15964 16211 16213
subst 3378 15964 16204 16214 15978
subst 16207 0 16204 16215 13780
mp 16205 16206 16216
* 168 6
= 16218 1
+ 278 168
= 16220 1
+ 60 6
+ 69 5
+ 16223 168
= 16224 1
+ 60 5
s 16226
+ 16223 17
s 16228
= 16229 1
+ 16000 1
s 16231
+ 16002 5
s 16233
= 16234 1
+ 16000 193
+ 16002 6
= 16237 15172
refl 16236
law 16239
subst 16238 16000 221 16010 16240
= 1 16237
addS 16000 1
law 16243
subst 16242 16236 16232 16244 16240
subst 16235 16236 16200 16241 16245
= 16229 193
+ 16223 1
+ 16015 5
= 16248 16249
+ 523 1
+ 16124 5
= 16251 16252
all 16253
spec 29 59 1873
spec 16254 1 16255
spec 16250 5 16256
refl 16227
law 16258
subst 16247 16226 16231 16257 16259
subst 16230 16232 16200 16246 16260
addS 60 5
law 16262
subst 16225 16227 16200 16261 16263
= 16220 15176
subst 16265 58 60 1873 13900
subst 16221 16222 16200 16264 16266
mulS 6 1
law 16268
subst 16219 13898 16200 16267 16269
intro 16270
gen 16271
mp 16203 16217 16272
gen 16273
mp 63 16198 16274
intro 16275
* 51 193
= 16277 193
imp 56 16278
all 16279
* 51 0
= 16281 0
ind 56
mul0 51
law 16284
mp 16282 16283 16285
* 51 6
= 16287 1
+ 55 51
+ 244 51
= 16290 1
+ 55 0
s 16292
+ 244 0
s 16294
= 16295 1
s 55
= 245 193
refl 16297
law 16299
subst 16298 55 1 1873 16300
= 16295 193
add0 55
law 16303
refl 16293
law 16305
subst 16302 16292 55 16304 16306
subst 16296 16297 193 16301 16307
addS 55 0
law 16309
subst 16291 16293 193 16308 16310
mulS 51 1
law 16312
subst 16288 16289 193 16311 16313
intro 16314
gen 16315
mp 16280 16286 16316
mp 57 16276 16317
intro 16318
= 9508 1
+ 15964 1
+ 15970 5
= 16322 1
= 16322 13
refl 16321
law 16325
subst 16324 15964 0 15975 16326
subst 16323 2 1 15945 16327
mulS 1 0
law 16329
subst 16320 16321 1 16328 16330
gen 16331
mp 54 16319 16332
intro 16333
* 0 193
= 16335 0
imp 49 16336
all 16337
* 0 0
= 16339 0
ind 49
mul0 0
law 16342
mp 16340 16341 16343
* 0 6
= 16345 1
+ 48 0
+ 16170 0
= 16348 1
add0 48
law 16350
subst 16349 48 0 1873 16351
mulS 0 1
law 16353
subst 16346 16347 0 16352 16354
intro 16355
gen 16356
mp 16338 16344 16357
mp 50 16334 16358
intro 16359
= 113 25
imp 16361 3365
= 128 8
imp 16363 14649
all 16364
spec 40 17 1873
spec 16365 5 16366
spec 16362 1 16367
= 135 1
= 15229 1
spec 14 5 12113
subst 16370 13 8 16371 1873
subst 16369 42 8 16372 15265
mp 36 16368 16373
intro 16374
gen 16375
gen 16376
gen 16377
mp 47 16360 16378
intro 16379
+ 17 193
= 16381 14921
imp 16382 37
imp 38 16383
all 16384
= 12085 12117
imp 16386 104
ind 38
subst 15925 12117 1 12121 1873
subst 1688 12085 1 16389 15188
intro 16390
mp 16387 16388 16391
= 15224 9
inj 25 8
law 16394
+ 112 6
= 16396 1
subst 16397 14921 9 14943 1873
= 1 16396
addS 17 1
law 16400
refl 16381
law 16402
subst 16399 16381 15224 16401 16403
subst 15227 16381 9 16398 16404
mp 16393 16395 16405
mp 36 1873 16406
intro 16407
intro 16408
gen 16409
mp 16385 16392 16410
gen 16411
gen 16412
mp 41 16380 16413
intro 16414
+ 112 18
= 16416 1
+ 1912 5
= 16418 1
+ 9466 1
+ 17 112
+ 16421 1
= 16422 10204
spec 9415 17 9416
spec 16423 1 16424
= 16418 13
spec 7260 5 7261
refl 19
law 16428
subst 16426 18 9466 16427 16429
subst 16419 16420 31 16425 16430
= 1 16418
+ 1912 1
= 16433 10203
spec 10228 5 10229
spec 16434 1 16435
subst 16432 19 20 16436 16429
subst 16417 19 31 16431 16437
gen 16438
gen 16439
gen 16440
mp 35 16415 16441
intro 16442
+ 17 13
+ 135 17
= 1 16445
spec 10228 1 10229
spec 9414 5 16447
refl 26
law 16449
subst 16446 26 16444 16448 16450
= 16416 113
refl 20
law 16453
subst 16452 8 13 9721 16454
subst 16417 16444 26 16451 16455
subst 16419 20 26 16456 16436
gen 16457
gen 16458
gen 16459
mp 30 16443 16460
intro 16461
+ 18 193
+ 17 14921
= 16463 16464
imp 21 16465
all 16466
+ 8 0
+ 5 12117
= 16468 16469
ind 21
+ 18 0
= 16472 1
= 18 25
= 1 12085
refl 12117
law 16476
subst 16475 12117 1 12121 16477
refl 8
law 16479
subst 16474 1 12117 16478 16480
add0 8
law 16482
subst 16473 8 16469 16481 16483
mp 16470 16471 16484
+ 1912 6
= 16486 1
s 19
s 16418
= 16489 1
s 20
s 16416
= 16492 1
+ 17 9
+ 112 14938
= 16495 113
refl 16494
law 16497
subst 16496 9 14921 14946 16498
= 1 16495
addS 17 8
law 16501
subst 16500 16494 16491 16502 16498
subst 16493 16494 16464 16499 16503
= 16489 193
refl 16488
law 16506
subst 16505 19 20 1873 16507
subst 16490 16491 16464 16504 16508
addS 18 1
law 16510
subst 16487 16488 16464 16509 16511
intro 16512
gen 16513
mp 16467 16485 16514
gen 16515
gen 16516
mp 24 16462 16517
intro 16518
= 14921 12055
imp 14 16520
all 16521
= 12117 2
ind 14
+ 0 5
= 1 16525
refl 2
law 16527
subst 16526 2 1 15945 16528
subst 15923 1 2 16529 12121
mp 16523 16524 16530
s 13
= 1 12058
spec 11 1 1873
spec 10 5 16534
subst 16533 12055 16532 16535 12133
= 14938 193
refl 9
law 16538
subst 16537 8 13 1873 16539
subst 14939 16532 12055 16536 16540
subst 15184 9 12055 16541 14943
intro 16542
gen 16543
mp 16522 16531 16544
gen 16545
mp 16 16519 16546
intro 16547
+ 6 193
s 14921
= 16549 16550
imp 10 16551
all 16552
+ 193 0
= 16554 12118
ind 10
+ 6 0
= 16557 1
subst 15125 1 12117 16478 15147
add0 193
law 16560
subst 16558 193 12118 16559 16561
mp 16555 16556 16562
+ 168 6
= 16564 1
s 7
s 12061
= 16567 1
s 9
s 14938
= 16570 193
refl 16569
law 16572
subst 16571 9 14921 14946 16573
= 16567 193
refl 16566
law 16576
subst 16575 7 9 1873 16577
subst 16568 16569 16550 16574 16578
addS 6 1
law 16580
subst 16565 16566 16550 16579 16581
intro 16582
gen 16583
mp 16553 16563 16584
gen 16585
mp 12 16548 16586
intro 16587
+ 0 193
= 16589 193
imp 3 16590
all 16591
+ 0 0
= 16593 0
ind 3
add0 0
law 16596
mp 16594 16595 16597
+ 0 6
= 16599 1
s 2
s 16525
= 16602 193
refl 16601
law 16604
subst 16603 2 1 1873 16605
addS 0 1
law 16607
subst 16600 16601 193 16606 16608
intro 16609
gen 16610
mp 16592 16598 16611
mp 4 16588 16612"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (n1 + n2)) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n2) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n2 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n4))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (n1 + n2)) → (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n2)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n2 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (n3 = n4))))))))) :=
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
