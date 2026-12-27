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
* 160 30
s 1436
= 3 1437
imp 1438 6
all 1439
imp 1440 6
* 2 1437
+ 1442 0
= 10 1443
imp 1444 6
all 1445
imp 1446 6
imp 1447 6
imp 1441 1448
imp 1449 6
* 115 258
s 1451
= 12 1452
imp 1453 6
all 1454
imp 1455 6
* 2 1452
+ 1457 10
= 326 1458
imp 1459 6
all 1460
imp 1461 6
imp 1462 6
imp 1456 1463
imp 1464 6
imp 1465 1150
imp 1466 6
imp 1467 6
all 1468
imp 1469 6
imp 1470 6
all 1471
imp 1472 6
imp 1473 528
imp 1474 6
imp 1475 6
imp 193 1476
imp 1477 6
imp 1478 6
all 1479
imp 1480 6
imp 1481 6
all 1482
imp 1483 6
imp 746 1484
all 1485
imp 1486 6
imp 1450 1487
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
imp 1498 6
all 1499
imp 1500 6
all 1501
all 1502
all 1503
all 1504
= 1012 177
imp 1506 6
all 1507
imp 1508 6
* 115 249
s 1510
= 12 1511
imp 1512 6
all 1513
imp 1514 6
* 2 1511
+ 1516 10
= 566 1517
imp 1518 6
all 1519
imp 1520 6
imp 1521 6
imp 1515 1522
imp 1523 6
imp 1524 1150
imp 1525 6
imp 1526 6
all 1527
imp 1528 6
imp 1529 6
all 1530
imp 1531 6
imp 1532 528
imp 1533 6
imp 1534 6
imp 193 1535
imp 1536 6
imp 1537 6
all 1538
imp 1539 6
imp 1540 6
all 1541
imp 1542 6
imp 1035 1543
all 1544
imp 1545 6
imp 1031 1546
imp 1547 6
imp 1548 6
imp 159 1549
imp 1550 6
imp 1551 6
all 1552
imp 1553 6
imp 1554 6
all 1555
imp 1556 6
imp 1035 1484
all 1558
imp 1559 6
imp 1195 1560
imp 1561 6
imp 1562 6
imp 159 1563
imp 1564 6
imp 1565 6
all 1566
imp 1567 6
imp 1568 6
all 1569
imp 1570 6
+ 2 20
= 30 1572
imp 1383 1573
imp 1574 1390
imp 1575 6
imp 1571 1576
imp 1557 1577
imp 1509 1578
all 1579
all 1580
all 1581
imp 1419 1582
all 1583
all 1584
all 1585
all 1586
all 1587
all 1588
+ 30 2
= 1590 10
imp 1591 6
all 1592
imp 1593 6
= 1057 13
imp 1595 6
all 1596
imp 1597 6
+ 33 0
= 1599 40
imp 1598 1600
+ 13 2
= 1602 40
imp 1603 6
all 1604
imp 1605 6
imp 1606 737
imp 1607 6
imp 1601 1608
imp 1609 6
= 219 40
imp 1611 6
all 1612
imp 1613 6
imp 1614 288
= 1062 177
= 12 566
imp 1617 6
all 1618
imp 1619 6
imp 1620 111
all 1621
all 1622
s 326
* 1624 30
s 1625
= 116 1626
imp 1627 6
all 1628
imp 1629 6
* 2 1626
+ 1631 40
= 10 1632
imp 1633 6
all 1634
imp 1635 6
imp 1636 6
imp 1630 1637
imp 1638 6
imp 1639 6
imp 1623 1640
imp 1641 6
imp 1642 6
imp 70 1643
imp 1644 6
imp 1645 6
all 1646
imp 1647 6
imp 1648 6
all 1649
imp 1650 6
* 50 13
= 1652 10
imp 1653 6
imp 439 1654
imp 1655 6
imp 1656 6
imp 1121 1657
imp 1658 6
imp 1659 6
imp 1651 1660
imp 1661 6
imp 1662 6
imp 1616 1663
imp 1664 6
imp 1665 6
all 1666
imp 1667 6
imp 1668 6
all 1669
imp 1670 6
imp 1671 6
all 1672
imp 1673 6
imp 1674 6
all 1675
imp 1676 6
imp 1598 1677
imp 1678 6
imp 1615 1679
imp 1680 6
= 219 33
imp 1682 6
all 1683
imp 1684 6
imp 1685 289
+ 33 2
= 1687 13
imp 1688 6
all 1689
imp 1690 6
+ 20 0
= 1692 177
imp 1280 111
all 1694
all 1695
* 72 30
s 1697
= 161 1698
imp 1699 6
all 1700
imp 1701 6
* 2 1698
+ 1703 33
= 10 1704
imp 1705 6
all 1706
imp 1707 6
imp 1708 6
imp 1702 1709
imp 1710 6
imp 1711 6
imp 1696 1712
imp 1713 6
imp 1714 6
imp 70 1715
imp 1716 6
imp 1717 6
all 1718
imp 1719 6
imp 1720 6
all 1721
imp 1722 6
imp 1723 835
imp 1724 6
imp 1725 6
imp 1651 1726
imp 1727 6
imp 1728 6
imp 1693 1729
imp 1730 6
imp 1731 6
all 1732
imp 1733 6
imp 1734 6
all 1735
imp 1736 6
imp 1737 6
all 1738
imp 1739 6
imp 1740 6
all 1741
imp 1742 6
imp 1691 1743
imp 1744 6
imp 1686 1745
imp 1746 6
s 218
+ 1748 2
= 1749 40
imp 1750 6
all 1751
imp 1752 6
imp 1753 319
= 1057 218
imp 1755 6
all 1756
imp 1757 6
= 1062 708
s 566
= 12 1760
imp 1761 6
all 1762
imp 1763 6
imp 1764 111
all 1765
all 1766
s 1624
* 1768 30
s 1769
= 116 1770
imp 1771 6
all 1772
imp 1773 6
* 2 1770
+ 1775 40
= 10 1776
imp 1777 6
all 1778
imp 1779 6
imp 1780 6
imp 1774 1781
imp 1782 6
imp 1783 6
imp 1767 1784
imp 1785 6
imp 1786 6
imp 70 1787
imp 1788 6
imp 1789 6
all 1790
imp 1791 6
imp 1792 6
all 1793
imp 1794 6
imp 1795 1124
imp 1796 6
imp 1797 6
imp 1759 1798
imp 1799 6
imp 1800 6
all 1801
imp 1802 6
imp 1803 6
all 1804
imp 1805 6
imp 1806 6
all 1807
imp 1808 6
imp 1809 6
all 1810
imp 1811 6
imp 1758 1812
imp 1813 6
imp 1754 1814
imp 1815 6
* 1 2
= 1817 1017
imp 1818 6
imp 1816 1819
imp 1820 6
imp 1821 6
imp 1747 1822
imp 1823 6
imp 1824 6
imp 1681 1825
imp 1826 6
imp 1827 6
imp 1610 1828
imp 1829 6
imp 1830 6
all 1831
imp 1832 6
imp 1833 6
all 1834
imp 1835 6
imp 1836 6
all 1837
imp 1838 6
imp 1839 6
all 1840
imp 1841 6
imp 1594 1842
all 1843
all 1844
= 3 221
imp 1846 6
all 1847
imp 1848 6
imp 1849 641
all 1850
all 1851
all 1852
s 975
= 12 1854
imp 1855 6
all 1856
imp 1857 6
v n27
s 1859
= 12 1860
imp 1861 6
all 1862
imp 1863 6
imp 1864 111
all 1865
all 1866
s 332
* 1868 30
s 1869
= 673 1870
imp 1871 6
all 1872
imp 1873 6
* 2 1870
+ 1875 20
= 10 1876
imp 1877 6
all 1878
imp 1879 6
imp 1880 6
imp 1874 1881
imp 1882 6
imp 1883 6
imp 1867 1884
imp 1885 6
imp 1886 6
imp 70 1887
imp 1888 6
imp 1889 6
all 1890
imp 1891 6
imp 1892 6
all 1893
imp 1894 6
imp 1895 890
imp 1896 6
imp 1897 6
all 1898
imp 1899 6
imp 1900 6
all 1901
imp 1902 6
imp 1903 6
all 1904
imp 1905 6
imp 1906 6
all 1907
imp 1908 6
imp 1909 6
all 1910
imp 1911 6
imp 664 1912
imp 1858 1913
all 1914
all 1915
imp 1895 953
imp 1917 6
imp 1918 6
all 1919
imp 1920 6
imp 1921 6
all 1922
imp 1923 6
imp 1924 6
all 1925
imp 1926 6
imp 1927 6
all 1928
imp 1929 6
imp 1930 6
all 1931
imp 1932 6
imp 926 1933
imp 1858 1934
all 1935
all 1936
= 12 329
imp 1938 6
all 1939
imp 1940 6
imp 1941 111
all 1942
all 1943
+ 312 2
s 1854
* 1946 30
s 1947
= 1945 1948
imp 1949 6
all 1950
imp 1951 6
* 2 1948
+ 1953 4
= 10 1954
imp 1955 6
all 1956
imp 1957 6
imp 1958 6
imp 1952 1959
imp 1960 6
imp 1961 6
imp 1944 1962
imp 1963 6
imp 1964 6
imp 70 1965
imp 1966 6
imp 1967 6
all 1968
imp 1969 6
imp 1970 6
all 1971
imp 1972 6
= 1012 221
imp 1974 6
all 1975
imp 1976 6
* 10 4
+ 2 1978
= 30 1979
imp 1243 1980
imp 1183 1981
imp 1977 1982
all 1983
all 1984
all 1985
imp 1986 6
imp 1973 1987
imp 1988 6
imp 1989 6
imp 1937 1990
imp 1991 6
imp 1992 6
imp 1916 1993
imp 1994 6
imp 1995 6
imp 1853 1996
imp 1997 6
imp 1998 6
all 1999
imp 2000 6
imp 2001 6
all 2002
imp 2003 6
imp 2004 6
all 2005
imp 2006 6
imp 2007 6
all 2008
imp 2009 6
* 11 258
s 2011
= 32 2012
imp 2013 6
all 2014
imp 2015 6
* 2 2012
+ 2017 30
= 326 2018
imp 2019 6
all 2020
imp 2021 6
imp 2022 6
imp 2016 2023
imp 2024 6
imp 2025 1335
imp 1764 2026
all 2027
all 2028
imp 664 1374
imp 1764 2030
all 2031
all 2032
= 1012 378
imp 2034 6
all 2035
imp 2036 6
* 115 220
s 2038
= 12 2039
imp 2040 6
all 2041
imp 2042 6
* 2 2039
+ 2044 10
= 328 2045
imp 2046 6
all 2047
imp 2048 6
imp 2049 6
imp 2043 2050
imp 2051 6
imp 2052 1150
imp 2053 6
imp 2054 6
all 2055
imp 2056 6
imp 2057 6
all 2058
imp 2059 6
imp 2060 528
imp 2061 6
imp 2062 6
imp 193 2063
imp 2064 6
imp 2065 6
all 2066
imp 2067 6
imp 2068 6
all 2069
imp 2070 6
imp 1035 2071
all 2072
imp 2073 6
imp 1031 2074
imp 2075 6
imp 2076 6
imp 159 2077
imp 2078 6
imp 2079 6
all 2080
imp 2081 6
imp 2082 6
all 2083
imp 2084 6
imp 1195 1172
imp 2086 6
imp 2087 6
imp 159 2088
imp 2089 6
imp 2090 6
all 2091
imp 2092 6
imp 2093 6
all 2094
imp 2095 6
+ 2 249
= 30 2097
imp 1383 2098
imp 2099 1390
imp 2100 6
imp 2096 2101
imp 2085 2102
imp 2037 2103
all 2104
all 2105
all 2106
imp 2107 6
imp 2033 2108
imp 2109 6
imp 2110 6
imp 2029 2111
imp 2112 6
imp 2113 6
imp 2010 2114
imp 2115 6
imp 2116 6
all 2117
imp 2118 6
imp 2119 6
all 2120
imp 2121 6
imp 2122 6
all 2123
imp 2124 6
imp 2125 6
all 2126
imp 2127 6
s 72
* 2129 30
s 2130
= 161 2131
imp 2132 6
all 2133
imp 2134 6
* 2 2131
+ 2136 33
= 10 2137
imp 2138 6
all 2139
imp 2140 6
imp 2141 6
imp 2135 2142
imp 2143 6
= 32 259
imp 2145 6
all 2146
imp 2147 6
* 115 326
s 2149
= 12 2150
imp 2151 6
all 2152
imp 2153 6
* 2 2150
+ 2155 10
= 249 2156
imp 2157 6
all 2158
imp 2159 6
imp 2160 6
imp 2154 2161
imp 2162 6
s 378
+ 2164 2
= 2165 40
imp 2166 6
all 2167
imp 2168 6
imp 2169 319
= 1057 378
imp 2171 6
all 2172
imp 2173 6
= 1062 1854
= 12 341
imp 2176 6
all 2177
imp 2178 6
imp 2179 111
all 2180
all 2181
s 210
s 2183
* 2184 30
s 2185
= 116 2186
imp 2187 6
all 2188
imp 2189 6
* 2 2186
+ 2191 40
= 10 2192
imp 2193 6
all 2194
imp 2195 6
imp 2196 6
imp 2190 2197
imp 2198 6
imp 2199 6
imp 2182 2200
imp 2201 6
imp 2202 6
imp 70 2203
imp 2204 6
imp 2205 6
all 2206
imp 2207 6
imp 2208 6
all 2209
imp 2210 6
imp 2211 1124
imp 2212 6
imp 2213 6
imp 2175 2214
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
imp 2174 2228
imp 2229 6
imp 2170 2230
imp 2231 6
imp 2232 1147
imp 2233 6
imp 2234 6
imp 2163 2235
imp 2236 6
imp 2237 6
all 2238
imp 2239 6
imp 2240 6
all 2241
imp 2242 6
imp 2243 528
imp 2244 6
imp 2245 6
imp 193 2246
imp 2247 6
imp 2248 6
all 2249
imp 2250 6
imp 2251 6
all 2252
imp 2253 6
imp 2148 2254
all 2255
imp 2256 6
imp 2144 2257
imp 2258 6
imp 2259 6
imp 159 2260
imp 2261 6
imp 2262 6
all 2263
imp 2264 6
imp 2265 6
all 2266
imp 2267 6
= 3 2131
imp 2269 6
all 2270
imp 2271 6
+ 2136 0
= 10 2273
imp 2274 6
all 2275
imp 2276 6
imp 2277 6
imp 2272 2278
imp 2279 6
* 115 71
s 2281
= 12 2282
imp 2283 6
all 2284
imp 2285 6
* 2 2282
+ 2287 10
= 258 2288
imp 2289 6
all 2290
imp 2291 6
imp 2292 6
imp 2286 2293
imp 2294 6
imp 2295 2235
imp 2296 6
imp 2297 6
all 2298
imp 2299 6
imp 2300 6
all 2301
imp 2302 6
imp 2303 528
imp 2304 6
imp 2305 6
imp 193 2306
imp 2307 6
imp 2308 6
all 2309
imp 2310 6
imp 2311 6
all 2312
imp 2313 6
imp 2148 2314
all 2315
imp 2316 6
imp 2280 2317
imp 2318 6
imp 2319 6
imp 159 2320
imp 2321 6
imp 2322 6
all 2323
imp 2324 6
imp 2325 6
all 2326
imp 2327 6
= 672 53
+ 2 13
= 30 2330
imp 2329 2331
imp 2329 6
imp 2333 1388
imp 2334 6
imp 2332 2335
imp 2336 6
= 1590 177
imp 2338 6
all 2339
imp 2340 6
= 1057 249
imp 2342 6
all 2343
imp 2344 6
= 1599 326
imp 2345 2346
+ 249 2
= 2348 40
imp 2349 6
all 2350
imp 2351 6
imp 2352 737
imp 2353 6
imp 2347 2354
imp 2355 6
+ 250 2
= 2357 40
imp 2358 6
all 2359
imp 2360 6
imp 2361 288
= 1062 194
= 116 223
imp 2364 6
all 2365
imp 2366 6
+ 228 40
= 10 2368
imp 2369 6
all 2370
imp 2371 6
imp 2372 6
imp 2367 2373
imp 2374 6
imp 2375 6
imp 217 2376
imp 2377 6
imp 2378 6
imp 70 2379
imp 2380 6
imp 2381 6
all 2382
imp 2383 6
imp 2384 6
all 2385
imp 2386 6
imp 2387 1660
imp 2388 6
imp 2389 6
imp 2363 2390
imp 2391 6
imp 2392 6
all 2393
imp 2394 6
imp 2395 6
all 2396
imp 2397 6
imp 2398 6
all 2399
imp 2400 6
imp 2401 6
all 2402
imp 2403 6
imp 2345 2404
imp 2405 6
imp 2362 2406
imp 2407 6
= 2357 33
imp 2409 6
all 2410
imp 2411 6
imp 2412 289
= 1687 249
imp 2414 6
all 2415
imp 2416 6
= 1692 194
imp 2387 1726
imp 2419 6
imp 2420 6
imp 2418 2421
imp 2422 6
imp 2423 6
all 2424
imp 2425 6
imp 2426 6
all 2427
imp 2428 6
imp 2429 6
all 2430
imp 2431 6
imp 2432 6
all 2433
imp 2434 6
imp 2417 2435
imp 2436 6
imp 2413 2437
imp 2438 6
s 250
+ 2440 2
= 2441 40
imp 2442 6
all 2443
imp 2444 6
imp 2445 319
= 1057 250
imp 2447 6
all 2448
imp 2449 6
= 1062 984
= 12 2183
imp 2452 6
all 2453
imp 2454 6
imp 2455 111
all 2456
all 2457
s 221
* 2459 30
s 2460
= 116 2461
imp 2462 6
all 2463
imp 2464 6
* 2 2461
+ 2466 40
= 10 2467
imp 2468 6
all 2469
imp 2470 6
imp 2471 6
imp 2465 2472
imp 2473 6
imp 2474 6
imp 2458 2475
imp 2476 6
imp 2477 6
imp 70 2478
imp 2479 6
imp 2480 6
all 2481
imp 2482 6
imp 2483 6
all 2484
imp 2485 6
imp 2486 1124
imp 2487 6
imp 2488 6
imp 2451 2489
imp 2490 6
imp 2491 6
all 2492
imp 2493 6
imp 2494 6
all 2495
imp 2496 6
imp 2497 6
all 2498
imp 2499 6
imp 2500 6
all 2501
imp 2502 6
imp 2450 2503
imp 2504 6
imp 2446 2505
imp 2506 6
= 1817 1625
imp 2508 6
imp 2507 2509
imp 2510 6
imp 2511 6
imp 2439 2512
imp 2513 6
imp 2514 6
imp 2408 2515
imp 2516 6
imp 2517 6
imp 2356 2518
imp 2519 6
imp 2520 6
all 2521
imp 2522 6
imp 2523 6
all 2524
imp 2525 6
imp 2526 6
all 2527
imp 2528 6
imp 2529 6
all 2530
imp 2531 6
imp 2341 2532
all 2533
imp 2534 6
imp 2337 2535
imp 2536 6
imp 2537 6
imp 2328 2538
imp 2539 6
imp 2540 6
imp 2268 2541
imp 2542 6
imp 2543 6
imp 2128 2544
imp 2545 6
imp 2546 6
all 2547
imp 2548 6
imp 2549 6
all 2550
imp 2551 6
imp 2552 6
all 2553
imp 2554 6
imp 2555 6
all 2556
imp 2557 6
imp 2558 6
all 2559
imp 2560 6
imp 2561 6
all 2562
imp 2563 6
imp 2564 6
all 2565
imp 2566 6
all 2567
imp 1845 2568
imp 1589 2569
imp 1505 2570
imp 1435 2571"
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
v n17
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
* 1 202
+ 207 17
= 12 208
imp 209 4
all 210
imp 211 4
imp 212 4
imp 206 213
imp 214 4
v n21
= 19 216
imp 217 4
all 218
imp 219 4
imp 220 117
all 221
all 222
s 20
+ 224 1
v n19
s 226
* 227 0
s 228
= 225 229
imp 230 4
all 231
imp 232 4
* 1 229
+ 234 20
= 17 235
imp 236 4
all 237
imp 238 4
imp 239 4
imp 233 240
imp 241 4
imp 242 4
imp 223 243
imp 244 4
imp 245 4
imp 76 246
imp 247 4
imp 248 4
all 249
imp 250 4
imp 251 4
all 252
imp 253 4
v n13
s 255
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
s 12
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
= 19 12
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
* 224 0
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
imp 254 486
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
imp 215 506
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
= 19 200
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
= 19 337
imp 671 4
all 672
imp 673 4
imp 674 117
all 675
all 676
s 27
+ 678 1
* 347 0
s 680
= 679 681
imp 682 4
all 683
imp 684 4
* 1 681
+ 686 27
= 17 687
imp 688 4
all 689
imp 690 4
imp 691 4
imp 685 692
imp 693 4
imp 694 4
imp 677 695
imp 696 4
imp 697 4
imp 76 698
imp 699 4
imp 700 4
all 701
imp 702 4
imp 703 4
all 704
imp 705 4
= 19 265
imp 707 4
all 708
imp 709 4
imp 710 117
all 711
all 712
s 183
s 714
* 715 0
s 716
= 225 717
imp 718 4
all 719
imp 720 4
* 1 717
+ 722 20
= 17 723
imp 724 4
all 725
imp 726 4
imp 727 4
imp 721 728
imp 729 4
imp 730 4
imp 713 731
imp 732 4
imp 733 4
imp 76 734
imp 735 4
imp 736 4
all 737
imp 738 4
imp 739 4
all 740
imp 741 4
= 9 57
imp 743 294
= 153 39
imp 745 4
all 746
imp 747 4
= 38 46
imp 749 4
all 750
imp 751 4
* 39 9
+ 753 1
= 754 46
imp 755 4
imp 752 756
imp 757 4
imp 758 4
all 759
imp 760 4
imp 748 761
imp 762 4
imp 744 763
imp 764 4
= 679 27
imp 766 4
all 767
imp 768 4
imp 769 295
+ 27 1
= 771 27
imp 772 4
all 773
imp 774 4
+ 77 9
= 776 77
= 19 383
imp 778 4
all 779
imp 780 4
imp 781 117
all 782
all 783
* 256 0
s 785
= 122 786
imp 787 4
all 788
imp 789 4
* 1 786
+ 791 46
= 17 792
imp 793 4
all 794
imp 795 4
imp 796 4
imp 790 797
imp 798 4
imp 799 4
imp 784 800
imp 801 4
imp 802 4
imp 76 803
imp 804 4
imp 805 4
all 806
imp 807 4
imp 808 4
all 809
imp 810 4
= 167 786
imp 812 4
all 813
imp 814 4
+ 791 39
= 17 816
imp 817 4
all 818
imp 819 4
imp 820 4
imp 815 821
imp 822 4
imp 823 4
imp 784 824
imp 825 4
imp 826 4
imp 76 827
imp 828 4
imp 829 4
all 830
imp 831 4
imp 832 4
all 833
imp 834 4
* 56 46
= 836 17
imp 837 4
imp 445 838
imp 839 4
imp 840 4
imp 835 841
imp 842 4
imp 843 4
imp 811 844
imp 845 4
imp 846 4
imp 777 847
imp 848 4
imp 849 4
all 850
imp 851 4
imp 852 4
all 853
imp 854 4
imp 855 4
all 856
imp 857 4
imp 858 4
all 859
imp 860 4
imp 775 861
imp 862 4
imp 770 863
imp 864 4
* 678 77
s 866
= 38 867
imp 868 4
all 869
imp 870 4
* 1 867
+ 872 0
= 264 873
imp 874 4
all 875
imp 876 4
imp 877 4
imp 871 878
imp 879 4
* 17 0
* 881 1
= 46 882
imp 883 4
imp 880 884
imp 885 4
imp 886 4
imp 865 887
imp 888 4
imp 889 4
imp 765 890
imp 891 4
imp 892 4
imp 742 893
imp 894 4
imp 895 4
imp 706 896
imp 897 4
imp 898 4
all 899
imp 900 4
imp 901 4
all 902
imp 903 4
imp 904 4
all 905
imp 906 4
imp 907 4
all 908
imp 909 4
imp 910 4
all 911
imp 912 4
imp 670 913
imp 655 914
all 915
all 916
* 18 27
s 918
= 38 919
imp 920 4
all 921
imp 922 4
* 1 919
+ 924 0
= 123 925
imp 926 4
all 927
imp 928 4
imp 929 4
imp 923 930
imp 931 4
* 678 123
s 933
= 38 934
imp 935 4
all 936
imp 937 4
* 1 934
+ 939 0
= 183 940
imp 941 4
all 942
imp 943 4
imp 944 4
imp 938 945
imp 946 4
imp 947 884
imp 948 4
imp 949 4
imp 865 950
imp 951 4
imp 952 4
imp 765 953
imp 954 4
imp 955 4
imp 742 956
imp 957 4
imp 958 4
imp 706 959
imp 960 4
imp 961 4
all 962
imp 963 4
imp 964 4
all 965
imp 966 4
imp 967 4
all 968
imp 969 4
imp 970 4
all 971
imp 972 4
imp 973 4
all 974
imp 975 4
imp 932 976
imp 655 977
all 978
all 979
v n18
= 19 981
imp 982 4
all 983
imp 984 4
imp 985 117
all 986
all 987
+ 384 1
s 200
* 990 0
s 991
= 989 992
imp 993 4
all 994
imp 995 4
* 1 992
+ 997 383
= 17 998
imp 999 4
all 1000
imp 1001 4
imp 1002 4
imp 996 1003
imp 1004 4
imp 1005 4
imp 988 1006
imp 1007 4
imp 1008 4
imp 76 1009
imp 1010 4
imp 1011 4
all 1012
imp 1013 4
imp 1014 4
all 1015
imp 1016 4
+ 9 1
= 1018 12
imp 1019 4
all 1020
imp 1021 4
* 121 0
s 1023
= 167 1024
imp 1025 4
all 1026
imp 1027 4
* 1 1024
+ 1029 39
= 17 1030
imp 1031 4
all 1032
imp 1033 4
imp 1034 4
imp 1028 1035
imp 1036 4
= 38 20
imp 1038 4
all 1039
imp 1040 4
* 121 12
s 1042
= 19 1043
imp 1044 4
all 1045
imp 1046 4
* 1 1043
+ 1048 17
= 981 1049
imp 1050 4
all 1051
imp 1052 4
imp 1053 4
imp 1047 1054
imp 1055 4
+ 78 1
= 1057 46
imp 1058 4
all 1059
imp 1060 4
imp 1061 325
+ 46 1
= 1063 77
imp 1064 4
all 1065
imp 1066 4
+ 123 9
= 1068 255
= 122 992
imp 1070 4
all 1071
imp 1072 4
+ 997 46
= 17 1074
imp 1075 4
all 1076
imp 1077 4
imp 1078 4
imp 1073 1079
imp 1080 4
imp 1081 4
imp 988 1082
imp 1083 4
imp 1084 4
imp 76 1085
imp 1086 4
imp 1087 4
all 1088
imp 1089 4
imp 1090 4
all 1091
imp 1092 4
= 19 255
imp 1094 4
all 1095
imp 1096 4
imp 1097 117
all 1098
all 1099
* 265 0
s 1101
= 167 1102
imp 1103 4
all 1104
imp 1105 4
* 1 1102
+ 1107 39
= 17 1108
imp 1109 4
all 1110
imp 1111 4
imp 1112 4
imp 1106 1113
imp 1114 4
imp 1115 4
imp 1100 1116
imp 1117 4
imp 1118 4
imp 76 1119
imp 1120 4
imp 1121 4
all 1122
imp 1123 4
imp 1124 4
all 1125
imp 1126 4
imp 1127 451
imp 1128 4
imp 1129 4
imp 1093 1130
imp 1131 4
imp 1132 4
imp 1069 1133
imp 1134 4
imp 1135 4
all 1136
imp 1137 4
imp 1138 4
all 1139
imp 1140 4
imp 1141 4
all 1142
imp 1143 4
imp 1144 4
all 1145
imp 1146 4
imp 1067 1147
imp 1148 4
imp 1062 1149
imp 1150 4
= 17 56
imp 1152 4
imp 1151 1153
imp 1154 4
imp 1155 4
imp 1056 1156
imp 1157 4
imp 1158 4
all 1159
imp 1160 4
imp 1161 4
all 1162
imp 1163 4
imp 1164 534
imp 1165 4
imp 1166 4
imp 199 1167
imp 1168 4
imp 1169 4
all 1170
imp 1171 4
imp 1172 4
all 1173
imp 1174 4
imp 1041 1175
all 1176
imp 1177 4
imp 1037 1178
imp 1179 4
imp 1180 4
imp 165 1181
imp 1182 4
imp 1183 4
all 1184
imp 1185 4
imp 1186 4
all 1187
imp 1188 4
= 11 1024
imp 1190 4
all 1191
imp 1192 4
+ 1029 9
= 17 1194
imp 1195 4
all 1196
imp 1197 4
imp 1198 4
imp 1193 1199
imp 1200 4
* 121 383
s 1202
= 19 1203
imp 1204 4
all 1205
imp 1206 4
* 1 1203
+ 1208 17
= 200 1209
imp 1210 4
all 1211
imp 1212 4
imp 1213 4
imp 1207 1214
imp 1215 4
imp 1216 1156
imp 1217 4
imp 1218 4
all 1219
imp 1220 4
imp 1221 4
all 1222
imp 1223 4
imp 1224 534
imp 1225 4
imp 1226 4
imp 199 1227
imp 1228 4
imp 1229 4
all 1230
imp 1231 4
imp 1232 4
all 1233
imp 1234 4
imp 1041 1235
all 1236
imp 1237 4
imp 1201 1238
imp 1239 4
imp 1240 4
imp 165 1241
imp 1242 4
imp 1243 4
all 1244
imp 1245 4
imp 1246 4
all 1247
imp 1248 4
* 17 383
+ 1 1250
= 0 1251
imp 1249 1252
imp 1189 1253
imp 1022 1254
all 1255
all 1256
all 1257
imp 1258 4
imp 1017 1259
imp 1260 4
imp 1261 4
imp 980 1262
imp 1263 4
imp 1264 4
imp 917 1265
imp 1266 4
imp 1267 4
imp 651 1268
imp 1269 4
imp 1270 4
all 1271
imp 1272 4
imp 1273 4
all 1274
imp 1275 4
imp 1276 4
all 1277
imp 1278 4
imp 1279 4
all 1280
imp 1281 4
= 19 332
imp 1283 4
all 1284
imp 1285 4
* 166 27
s 1287
= 19 1288
imp 1289 4
all 1290
imp 1291 4
* 1 1288
+ 1293 17
= 123 1294
imp 1295 4
all 1296
imp 1297 4
imp 1298 4
imp 1292 1299
imp 1300 4
* 166 46
s 1302
= 38 1303
imp 1304 4
all 1305
imp 1306 4
* 1 1303
+ 1308 0
= 20 1309
imp 1310 4
all 1311
imp 1312 4
imp 1313 4
imp 1307 1314
imp 1315 4
+ 1 1
= 39 1317
imp 1318 4
all 1319
imp 1320 4
= 17 0
imp 1321 1322
imp 1321 4
= 17 1
imp 1324 1325
imp 1326 4
imp 1323 1327
imp 1328 4
imp 1329 4
imp 1316 1330
imp 1331 4
imp 1332 4
imp 1301 1333
imp 1334 4
imp 1335 4
all 1336
imp 1337 4
imp 1338 4
all 1339
imp 1340 4
imp 670 1341
imp 1286 1342
all 1343
all 1344
= 19 1303
imp 1346 4
all 1347
imp 1348 4
+ 1308 17
= 20 1350
imp 1351 4
all 1352
imp 1353 4
imp 1354 4
imp 1349 1355
imp 1356 4
= 38 1288
imp 1358 4
all 1359
imp 1360 4
+ 1293 0
= 123 1362
imp 1363 4
all 1364
imp 1365 4
imp 1366 4
imp 1361 1367
imp 1368 4
imp 1369 1330
imp 1370 4
imp 1371 4
imp 1357 1372
imp 1373 4
imp 1374 4
all 1375
imp 1376 4
imp 1377 4
all 1378
imp 1379 4
imp 932 1380
imp 1286 1381
all 1382
all 1383
= 1018 255
imp 1385 4
all 1386
imp 1387 4
= 17 59
+ 1 264
= 0 1390
imp 1389 1391
imp 1389 4
= 0 1
imp 1393 1394
imp 1395 4
imp 1392 1396
imp 1397 4
imp 1249 1398
imp 1189 1399
imp 1388 1400
all 1401
all 1402
all 1403
imp 1404 4
imp 1384 1405
imp 1406 4
imp 1407 4
imp 1345 1408
imp 1409 4
imp 1410 4
imp 1282 1411
imp 1412 4
imp 1413 4
all 1414
imp 1415 4
imp 1416 4
all 1417
imp 1418 4
imp 1419 4
all 1420
imp 1421 4
imp 1422 4
all 1423
imp 1424 4
imp 1425 4
all 1426
imp 1427 4
imp 1428 4
all 1429
imp 1430 4
imp 1431 4
all 1432
imp 1433 4
imp 1434 4
all 1435
imp 1436 4
imp 1437 4
all 1438
imp 1439 4
all 1440
imp 1441 1441
* 166 0
s 1443
= 11 1444
imp 1445 4
all 1446
imp 1447 4
* 1 1444
+ 1449 9
= 17 1450
imp 1451 4
all 1452
imp 1453 4
imp 1454 4
imp 1448 1455
imp 1456 4
* 121 264
s 1458
= 19 1459
imp 1460 4
all 1461
imp 1462 4
* 1 1459
+ 1464 17
= 332 1465
imp 1466 4
all 1467
imp 1468 4
imp 1469 4
imp 1463 1470
imp 1471 4
imp 1472 1156
imp 1473 4
imp 1474 4
all 1475
imp 1476 4
imp 1477 4
all 1478
imp 1479 4
imp 1480 534
imp 1481 4
imp 1482 4
imp 199 1483
imp 1484 4
imp 1485 4
all 1486
imp 1487 4
imp 1488 4
all 1489
imp 1490 4
imp 752 1491
all 1492
imp 1493 4
imp 1457 1494
imp 1495 4
imp 1496 4
imp 165 1497
imp 1498 4
imp 1499 4
all 1500
imp 1501 4
imp 1502 4
all 1503
imp 1504 4
imp 1505 4
all 1506
imp 1507 4
all 1508
all 1509
all 1510
all 1511
imp 1512 1512
= 1018 183
imp 1514 4
all 1515
imp 1516 4
* 121 255
s 1518
= 19 1519
imp 1520 4
all 1521
imp 1522 4
* 1 1519
+ 1524 17
= 572 1525
imp 1526 4
all 1527
imp 1528 4
imp 1529 4
imp 1523 1530
imp 1531 4
imp 1532 1156
imp 1533 4
imp 1534 4
all 1535
imp 1536 4
imp 1537 4
all 1538
imp 1539 4
imp 1540 534
imp 1541 4
imp 1542 4
imp 199 1543
imp 1544 4
imp 1545 4
all 1546
imp 1547 4
imp 1548 4
all 1549
imp 1550 4
imp 1041 1551
all 1552
imp 1553 4
imp 1037 1554
imp 1555 4
imp 1556 4
imp 165 1557
imp 1558 4
imp 1559 4
all 1560
imp 1561 4
imp 1562 4
all 1563
imp 1564 4
imp 1041 1491
all 1566
imp 1567 4
imp 1201 1568
imp 1569 4
imp 1570 4
imp 165 1571
imp 1572 4
imp 1573 4
all 1574
imp 1575 4
imp 1576 4
all 1577
imp 1578 4
+ 1 27
= 0 1580
imp 1389 1581
imp 1582 1396
imp 1583 4
imp 1579 1584
imp 1565 1585
imp 1517 1586
all 1587
all 1588
all 1589
imp 1425 1590
all 1591
all 1592
all 1593
all 1594
all 1595
all 1596
imp 1597 1597
= 2 17
imp 1599 4
all 1600
imp 1601 4
= 1063 20
imp 1603 4
all 1604
imp 1605 4
+ 39 9
= 1607 46
imp 1606 1608
+ 20 1
= 1610 46
imp 1611 4
all 1612
imp 1613 4
imp 1614 743
imp 1615 4
imp 1609 1616
imp 1617 4
= 225 46
imp 1619 4
all 1620
imp 1621 4
imp 1622 294
= 1068 183
= 19 572
imp 1625 4
all 1626
imp 1627 4
imp 1628 117
all 1629
all 1630
s 332
* 1632 0
s 1633
= 122 1634
imp 1635 4
all 1636
imp 1637 4
* 1 1634
+ 1639 46
= 17 1640
imp 1641 4
all 1642
imp 1643 4
imp 1644 4
imp 1638 1645
imp 1646 4
imp 1647 4
imp 1631 1648
imp 1649 4
imp 1650 4
imp 76 1651
imp 1652 4
imp 1653 4
all 1654
imp 1655 4
imp 1656 4
all 1657
imp 1658 4
* 56 20
= 1660 17
imp 1661 4
imp 445 1662
imp 1663 4
imp 1664 4
imp 1127 1665
imp 1666 4
imp 1667 4
imp 1659 1668
imp 1669 4
imp 1670 4
imp 1624 1671
imp 1672 4
imp 1673 4
all 1674
imp 1675 4
imp 1676 4
all 1677
imp 1678 4
imp 1679 4
all 1680
imp 1681 4
imp 1682 4
all 1683
imp 1684 4
imp 1606 1685
imp 1686 4
imp 1623 1687
imp 1688 4
= 225 39
imp 1690 4
all 1691
imp 1692 4
imp 1693 295
+ 39 1
= 1695 20
imp 1696 4
all 1697
imp 1698 4
+ 27 9
= 1700 183
imp 1286 117
all 1702
all 1703
* 78 0
s 1705
= 167 1706
imp 1707 4
all 1708
imp 1709 4
* 1 1706
+ 1711 39
= 17 1712
imp 1713 4
all 1714
imp 1715 4
imp 1716 4
imp 1710 1717
imp 1718 4
imp 1719 4
imp 1704 1720
imp 1721 4
imp 1722 4
imp 76 1723
imp 1724 4
imp 1725 4
all 1726
imp 1727 4
imp 1728 4
all 1729
imp 1730 4
imp 1731 841
imp 1732 4
imp 1733 4
imp 1659 1734
imp 1735 4
imp 1736 4
imp 1701 1737
imp 1738 4
imp 1739 4
all 1740
imp 1741 4
imp 1742 4
all 1743
imp 1744 4
imp 1745 4
all 1746
imp 1747 4
imp 1748 4
all 1749
imp 1750 4
imp 1699 1751
imp 1752 4
imp 1694 1753
imp 1754 4
s 224
+ 1756 1
= 1757 46
imp 1758 4
all 1759
imp 1760 4
imp 1761 325
= 1063 224
imp 1763 4
all 1764
imp 1765 4
= 1068 714
s 572
= 19 1768
imp 1769 4
all 1770
imp 1771 4
imp 1772 117
all 1773
all 1774
s 1632
* 1776 0
s 1777
= 122 1778
imp 1779 4
all 1780
imp 1781 4
* 1 1778
+ 1783 46
= 17 1784
imp 1785 4
all 1786
imp 1787 4
imp 1788 4
imp 1782 1789
imp 1790 4
imp 1791 4
imp 1775 1792
imp 1793 4
imp 1794 4
imp 76 1795
imp 1796 4
imp 1797 4
all 1798
imp 1799 4
imp 1800 4
all 1801
imp 1802 4
imp 1803 1130
imp 1804 4
imp 1805 4
imp 1767 1806
imp 1807 4
imp 1808 4
all 1809
imp 1810 4
imp 1811 4
all 1812
imp 1813 4
imp 1814 4
all 1815
imp 1816 4
imp 1817 4
all 1818
imp 1819 4
imp 1766 1820
imp 1821 4
imp 1762 1822
imp 1823 4
* 10 1
= 1825 1023
imp 1826 4
imp 1824 1827
imp 1828 4
imp 1829 4
imp 1755 1830
imp 1831 4
imp 1832 4
imp 1689 1833
imp 1834 4
imp 1835 4
imp 1618 1836
imp 1837 4
imp 1838 4
all 1839
imp 1840 4
imp 1841 4
all 1842
imp 1843 4
imp 1844 4
all 1845
imp 1846 4
imp 1847 4
all 1848
imp 1849 4
imp 1602 1850
all 1851
all 1852
imp 1853 1853
= 11 318
imp 1855 4
all 1856
imp 1857 4
imp 1858 647
all 1859
all 1860
all 1861
= 19 990
imp 1863 4
all 1864
imp 1865 4
= 679 350
imp 1867 4
all 1868
imp 1869 4
+ 355 27
= 17 1871
imp 1872 4
all 1873
imp 1874 4
imp 1875 4
imp 1870 1876
imp 1877 4
imp 1878 4
imp 345 1879
imp 1880 4
imp 1881 4
imp 76 1882
imp 1883 4
imp 1884 4
all 1885
imp 1886 4
imp 1887 4
all 1888
imp 1889 4
imp 1890 896
imp 1891 4
imp 1892 4
all 1893
imp 1894 4
imp 1895 4
all 1896
imp 1897 4
imp 1898 4
all 1899
imp 1900 4
imp 1901 4
all 1902
imp 1903 4
imp 1904 4
all 1905
imp 1906 4
imp 670 1907
imp 1866 1908
all 1909
all 1910
imp 1890 959
imp 1912 4
imp 1913 4
all 1914
imp 1915 4
imp 1916 4
all 1917
imp 1918 4
imp 1919 4
all 1920
imp 1921 4
imp 1922 4
all 1923
imp 1924 4
imp 1925 4
all 1926
imp 1927 4
imp 932 1928
imp 1866 1929
all 1930
all 1931
s 981
= 19 1933
imp 1934 4
all 1935
imp 1936 4
imp 1937 117
all 1938
all 1939
s 990
* 1941 0
s 1942
= 989 1943
imp 1944 4
all 1945
imp 1946 4
* 1 1943
+ 1948 383
= 17 1949
imp 1950 4
all 1951
imp 1952 4
imp 1953 4
imp 1947 1954
imp 1955 4
imp 1956 4
imp 1940 1957
imp 1958 4
imp 1959 4
imp 76 1960
imp 1961 4
imp 1962 4
all 1963
imp 1964 4
imp 1965 4
all 1966
imp 1967 4
= 1018 318
imp 1969 4
all 1970
imp 1971 4
imp 1972 1254
all 1973
all 1974
all 1975
imp 1976 4
imp 1968 1977
imp 1978 4
imp 1979 4
imp 1932 1980
imp 1981 4
imp 1982 4
imp 1911 1983
imp 1984 4
imp 1985 4
imp 1862 1986
imp 1987 4
imp 1988 4
all 1989
imp 1990 4
imp 1991 4
all 1992
imp 1993 4
imp 1994 4
all 1995
imp 1996 4
imp 1997 4
all 1998
imp 1999 4
= 19 1632
imp 2001 4
all 2002
imp 2003 4
imp 2004 1342
all 2005
all 2006
imp 2004 1381
all 2008
all 2009
= 1018 256
imp 2011 4
all 2012
imp 2013 4
imp 2014 1400
all 2015
all 2016
all 2017
imp 2018 4
imp 2010 2019
imp 2020 4
imp 2021 4
imp 2007 2022
imp 2023 4
imp 2024 4
imp 2000 2025
imp 2026 4
imp 2027 4
all 2028
imp 2029 4
imp 2030 4
all 2031
imp 2032 4
imp 2033 4
all 2034
imp 2035 4
imp 2036 4
all 2037
imp 2038 4
imp 2039 4
all 2040
imp 2041 4
imp 2042 4
all 2043
imp 2044 4
imp 2045 4
all 2046
imp 2047 4
imp 2048 4
all 2049
imp 2050 4
imp 2051 4
all 2052
s 1
hyp
mp 1441 2055 2055
spec 1440 2054 2056
= 11 335
imp 2058 4
all 2059
imp 2060 4
imp 2061 647
all 2062
all 2063
all 2064
= 19 227
imp 2066 4
all 2067
imp 2068 4
v n28
s 2070
= 19 2071
imp 2072 4
all 2073
imp 2074 4
imp 2075 117
all 2076
all 2077
v n26
s 2079
s 2080
* 2081 0
s 2082
= 679 2083
imp 2084 4
all 2085
imp 2086 4
* 1 2083
+ 2088 27
= 17 2089
imp 2090 4
all 2091
imp 2092 4
imp 2093 4
imp 2087 2094
imp 2095 4
imp 2096 4
imp 2078 2097
imp 2098 4
imp 2099 4
imp 76 2100
imp 2101 4
imp 2102 4
all 2103
imp 2104 4
imp 2105 4
all 2106
imp 2107 4
imp 2108 896
imp 2109 4
imp 2110 4
all 2111
imp 2112 4
imp 2113 4
all 2114
imp 2115 4
imp 2116 4
all 2117
imp 2118 4
imp 2119 4
all 2120
imp 2121 4
imp 2122 4
all 2123
imp 2124 4
imp 670 2125
imp 2069 2126
all 2127
all 2128
imp 2108 959
imp 2130 4
imp 2131 4
all 2132
imp 2133 4
imp 2134 4
all 2135
imp 2136 4
imp 2137 4
all 2138
imp 2139 4
imp 2140 4
all 2141
imp 2142 4
imp 2143 4
all 2144
imp 2145 4
imp 932 2146
imp 2069 2147
all 2148
all 2149
s 216
= 19 2151
imp 2152 4
all 2153
imp 2154 4
imp 2155 117
all 2156
all 2157
+ 318 1
s 227
* 2160 0
s 2161
= 2159 2162
imp 2163 4
all 2164
imp 2165 4
* 1 2162
+ 2167 12
= 17 2168
imp 2169 4
all 2170
imp 2171 4
imp 2172 4
imp 2166 2173
imp 2174 4
imp 2175 4
imp 2158 2176
imp 2177 4
imp 2178 4
imp 76 2179
imp 2180 4
imp 2181 4
all 2182
imp 2183 4
imp 2184 4
all 2185
imp 2186 4
= 1018 335
imp 2188 4
all 2189
imp 2190 4
* 17 12
+ 1 2192
= 0 2193
imp 1249 2194
imp 1189 2195
imp 2191 2196
all 2197
all 2198
all 2199
imp 2200 4
imp 2187 2201
imp 2202 4
imp 2203 4
imp 2150 2204
imp 2205 4
imp 2206 4
imp 2129 2207
imp 2208 4
imp 2209 4
imp 2065 2210
imp 2211 4
imp 2212 4
all 2213
imp 2214 4
imp 2215 4
all 2216
imp 2217 4
imp 2218 4
all 2219
imp 2220 4
imp 2221 4
all 2222
imp 2223 4
= 19 384
imp 2225 4
all 2226
imp 2227 4
* 18 264
s 2229
= 38 2230
imp 2231 4
all 2232
imp 2233 4
* 1 2230
+ 2235 0
= 332 2236
imp 2237 4
all 2238
imp 2239 4
imp 2240 4
imp 2234 2241
imp 2242 4
imp 2243 1341
imp 2228 2244
all 2245
all 2246
imp 670 1380
imp 2228 2248
all 2249
all 2250
= 1018 990
imp 2252 4
all 2253
imp 2254 4
* 121 226
s 2256
= 19 2257
imp 2258 4
all 2259
imp 2260 4
* 1 2257
+ 2262 17
= 334 2263
imp 2264 4
all 2265
imp 2266 4
imp 2267 4
imp 2261 2268
imp 2269 4
imp 2270 1156
imp 2271 4
imp 2272 4
all 2273
imp 2274 4
imp 2275 4
all 2276
imp 2277 4
imp 2278 534
imp 2279 4
imp 2280 4
imp 199 2281
imp 2282 4
imp 2283 4
all 2284
imp 2285 4
imp 2286 4
all 2287
imp 2288 4
imp 1041 2289
all 2290
imp 2291 4
imp 1037 2292
imp 2293 4
imp 2294 4
imp 165 2295
imp 2296 4
imp 2297 4
all 2298
imp 2299 4
imp 2300 4
all 2301
imp 2302 4
imp 1201 1178
imp 2304 4
imp 2305 4
imp 165 2306
imp 2307 4
imp 2308 4
all 2309
imp 2310 4
imp 2311 4
all 2312
imp 2313 4
+ 1 255
= 0 2315
imp 1389 2316
imp 2317 1396
imp 2318 4
imp 2314 2319
imp 2303 2320
imp 2255 2321
all 2322
all 2323
all 2324
imp 2325 4
imp 2251 2326
imp 2327 4
imp 2328 4
imp 2247 2329
imp 2330 4
imp 2331 4
imp 2224 2332
imp 2333 4
imp 2334 4
all 2335
imp 2336 4
imp 2337 4
all 2338
imp 2339 4
imp 2340 4
all 2341
imp 2342 4
imp 2343 4
all 2344
imp 2345 4
= 167 268
imp 2347 4
all 2348
imp 2349 4
+ 273 39
= 17 2351
imp 2352 4
all 2353
imp 2354 4
imp 2355 4
imp 2350 2356
imp 2357 4
= 38 1632
imp 2359 4
all 2360
imp 2361 4
* 121 332
s 2363
= 19 2364
imp 2365 4
all 2366
imp 2367 4
* 1 2364
+ 2369 17
= 255 2370
imp 2371 4
all 2372
imp 2373 4
imp 2374 4
imp 2368 2375
imp 2376 4
+ 1941 1
= 2378 46
imp 2379 4
all 2380
imp 2381 4
imp 2382 325
= 1063 990
imp 2384 4
all 2385
imp 2386 4
= 1068 227
v n24
s 2389
= 19 2390
imp 2391 4
all 2392
imp 2393 4
imp 2394 117
all 2395
all 2396
v n22
s 2398
s 2399
* 2400 0
s 2401
= 122 2402
imp 2403 4
all 2404
imp 2405 4
* 1 2402
+ 2407 46
= 17 2408
imp 2409 4
all 2410
imp 2411 4
imp 2412 4
imp 2406 2413
imp 2414 4
imp 2415 4
imp 2397 2416
imp 2417 4
imp 2418 4
imp 76 2419
imp 2420 4
imp 2421 4
all 2422
imp 2423 4
imp 2424 4
all 2425
imp 2426 4
imp 2427 1130
imp 2428 4
imp 2429 4
imp 2388 2430
imp 2431 4
imp 2432 4
all 2433
imp 2434 4
imp 2435 4
all 2436
imp 2437 4
imp 2438 4
all 2439
imp 2440 4
imp 2441 4
all 2442
imp 2443 4
imp 2387 2444
imp 2445 4
imp 2383 2446
imp 2447 4
imp 2448 1153
imp 2449 4
imp 2450 4
imp 2377 2451
imp 2452 4
imp 2453 4
all 2454
imp 2455 4
imp 2456 4
all 2457
imp 2458 4
imp 2459 534
imp 2460 4
imp 2461 4
imp 199 2462
imp 2463 4
imp 2464 4
all 2465
imp 2466 4
imp 2467 4
all 2468
imp 2469 4
imp 2362 2470
all 2471
imp 2472 4
imp 2358 2473
imp 2474 4
imp 2475 4
imp 165 2476
imp 2477 4
imp 2478 4
all 2479
imp 2480 4
imp 2481 4
all 2482
imp 2483 4
= 11 268
imp 2485 4
all 2486
imp 2487 4
+ 273 9
= 17 2489
imp 2490 4
all 2491
imp 2492 4
imp 2493 4
imp 2488 2494
imp 2495 4
* 121 77
s 2497
= 19 2498
imp 2499 4
all 2500
imp 2501 4
* 1 2498
+ 2503 17
= 264 2504
imp 2505 4
all 2506
imp 2507 4
imp 2508 4
imp 2502 2509
imp 2510 4
imp 2511 2451
imp 2512 4
imp 2513 4
all 2514
imp 2515 4
imp 2516 4
all 2517
imp 2518 4
imp 2519 534
imp 2520 4
imp 2521 4
imp 199 2522
imp 2523 4
imp 2524 4
all 2525
imp 2526 4
imp 2527 4
all 2528
imp 2529 4
imp 2362 2530
all 2531
imp 2532 4
imp 2496 2533
imp 2534 4
imp 2535 4
imp 165 2536
imp 2537 4
imp 2538 4
all 2539
imp 2540 4
imp 2541 4
all 2542
imp 2543 4
= 124 59
+ 1 20
= 0 2546
imp 2545 2547
imp 2545 4
imp 2549 1394
imp 2550 4
imp 2548 2551
imp 2552 4
= 2 77
imp 2554 4
all 2555
imp 2556 4
= 1063 572
imp 2558 4
all 2559
imp 2560 4
= 1607 255
imp 2561 2562
+ 572 1
= 2564 46
imp 2565 4
all 2566
imp 2567 4
imp 2568 743
imp 2569 4
imp 2563 2570
imp 2571 4
+ 1768 1
= 2573 46
imp 2574 4
all 2575
imp 2576 4
imp 2577 294
= 1068 12
= 19 2398
imp 2580 4
all 2581
imp 2582 4
imp 2583 117
all 2584
all 2585
* 335 0
s 2587
= 122 2588
imp 2589 4
all 2590
imp 2591 4
* 1 2588
+ 2593 46
= 17 2594
imp 2595 4
all 2596
imp 2597 4
imp 2598 4
imp 2592 2599
imp 2600 4
imp 2601 4
imp 2586 2602
imp 2603 4
imp 2604 4
imp 76 2605
imp 2606 4
imp 2607 4
all 2608
imp 2609 4
imp 2610 4
all 2611
imp 2612 4
imp 2613 1668
imp 2614 4
imp 2615 4
imp 2579 2616
imp 2617 4
imp 2618 4
all 2619
imp 2620 4
imp 2621 4
all 2622
imp 2623 4
imp 2624 4
all 2625
imp 2626 4
imp 2627 4
all 2628
imp 2629 4
imp 2561 2630
imp 2631 4
imp 2578 2632
imp 2633 4
= 2573 39
imp 2635 4
all 2636
imp 2637 4
imp 2638 295
= 1695 572
imp 2640 4
all 2641
imp 2642 4
= 1700 12
imp 2613 1734
imp 2645 4
imp 2646 4
imp 2644 2647
imp 2648 4
imp 2649 4
all 2650
imp 2651 4
imp 2652 4
all 2653
imp 2654 4
imp 2655 4
all 2656
imp 2657 4
imp 2658 4
all 2659
imp 2660 4
imp 2643 2661
imp 2662 4
imp 2639 2663
imp 2664 4
s 1768
+ 2666 1
= 2667 46
imp 2668 4
all 2669
imp 2670 4
imp 2671 325
= 1063 1768
imp 2673 4
all 2674
imp 2675 4
= 1068 318
= 19 2399
imp 2678 4
all 2679
imp 2680 4
imp 2681 117
all 2682
all 2683
s 335
* 2685 0
s 2686
= 122 2687
imp 2688 4
all 2689
imp 2690 4
* 1 2687
+ 2692 46
= 17 2693
imp 2694 4
all 2695
imp 2696 4
imp 2697 4
imp 2691 2698
imp 2699 4
imp 2700 4
imp 2684 2701
imp 2702 4
imp 2703 4
imp 76 2704
imp 2705 4
imp 2706 4
all 2707
imp 2708 4
imp 2709 4
all 2710
imp 2711 4
imp 2712 1130
imp 2713 4
imp 2714 4
imp 2677 2715
imp 2716 4
imp 2717 4
all 2718
imp 2719 4
imp 2720 4
all 2721
imp 2722 4
imp 2723 4
all 2724
imp 2725 4
imp 2726 4
all 2727
imp 2728 4
imp 2676 2729
imp 2730 4
imp 2672 2731
imp 2732 4
= 1825 785
imp 2734 4
imp 2733 2735
imp 2736 4
imp 2737 4
imp 2665 2738
imp 2739 4
imp 2740 4
imp 2634 2741
imp 2742 4
imp 2743 4
imp 2572 2744
imp 2745 4
imp 2746 4
all 2747
imp 2748 4
imp 2749 4
all 2750
imp 2751 4
imp 2752 4
all 2753
imp 2754 4
imp 2755 4
all 2756
imp 2757 4
imp 2557 2758
all 2759
imp 2760 4
imp 2553 2761
imp 2762 4
imp 2763 4
imp 2544 2764
imp 2765 4
imp 2766 4
imp 2484 2767
imp 2768 4
imp 2769 4
imp 2346 2770
imp 2771 4
imp 2772 4
all 2773
imp 2774 4
imp 2775 4
all 2776
imp 2777 4
imp 2778 4
all 2779
imp 2780 4
imp 2781 4
all 2782
imp 2783 4
imp 2784 4
all 2785
imp 2786 4
imp 2787 4
all 2788
imp 2789 4
imp 2790 4
all 2791
imp 2792 4
= 11 2151
imp 2794 4
all 2795
imp 2796 4
imp 2797 647
all 2798
all 2799
all 2800
= 19 335
imp 2802 4
all 2803
imp 2804 4
v n29
s 2806
= 19 2807
imp 2808 4
all 2809
imp 2810 4
imp 2811 117
all 2812
all 2813
v n27
s 2815
s 2816
* 2817 0
s 2818
= 679 2819
imp 2820 4
all 2821
imp 2822 4
* 1 2819
+ 2824 27
= 17 2825
imp 2826 4
all 2827
imp 2828 4
imp 2829 4
imp 2823 2830
imp 2831 4
imp 2832 4
imp 2814 2833
imp 2834 4
imp 2835 4
imp 76 2836
imp 2837 4
imp 2838 4
all 2839
imp 2840 4
imp 2841 4
all 2842
imp 2843 4
imp 2844 896
imp 2845 4
imp 2846 4
all 2847
imp 2848 4
imp 2849 4
all 2850
imp 2851 4
imp 2852 4
all 2853
imp 2854 4
imp 2855 4
all 2856
imp 2857 4
imp 2858 4
all 2859
imp 2860 4
imp 670 2861
imp 2805 2862
all 2863
all 2864
imp 2844 959
imp 2866 4
imp 2867 4
all 2868
imp 2869 4
imp 2870 4
all 2871
imp 2872 4
imp 2873 4
all 2874
imp 2875 4
imp 2876 4
all 2877
imp 2878 4
imp 2879 4
all 2880
imp 2881 4
imp 932 2882
imp 2805 2883
all 2884
all 2885
= 2159 2687
imp 2887 4
all 2888
imp 2889 4
+ 2692 12
= 17 2891
imp 2892 4
all 2893
imp 2894 4
imp 2895 4
imp 2890 2896
imp 2897 4
imp 2898 4
imp 2684 2899
imp 2900 4
imp 2901 4
imp 76 2902
imp 2903 4
imp 2904 4
all 2905
imp 2906 4
imp 2907 4
all 2908
imp 2909 4
= 1018 2151
imp 2911 4
all 2912
imp 2913 4
imp 2914 2196
all 2915
all 2916
all 2917
imp 2918 4
imp 2910 2919
imp 2920 4
imp 2921 4
imp 2886 2922
imp 2923 4
imp 2924 4
imp 2865 2925
imp 2926 4
imp 2927 4
imp 2801 2928
imp 2929 4
imp 2930 4
all 2931
imp 2932 4
imp 2933 4
all 2934
imp 2935 4
imp 2936 4
all 2937
imp 2938 4
imp 2939 4
all 2940
imp 2941 4
imp 1866 2244
all 2943
all 2944
imp 1866 2248
all 2946
all 2947
imp 1972 2321
all 2949
all 2950
all 2951
imp 2952 4
imp 2948 2953
imp 2954 4
imp 2955 4
imp 2945 2956
imp 2957 4
imp 2958 4
imp 2942 2959
imp 2960 4
imp 2961 4
all 2962
imp 2963 4
imp 2964 4
all 2965
imp 2966 4
imp 2967 4
all 2968
imp 2969 4
imp 2970 4
all 2971
imp 2972 4
= 167 1778
imp 2974 4
all 2975
imp 2976 4
+ 1783 39
= 17 2978
imp 2979 4
all 2980
imp 2981 4
imp 2982 4
imp 2977 2983
imp 2984 4
= 38 256
imp 2986 4
all 2987
imp 2988 4
= 320 46
imp 2990 4
all 2991
imp 2992 4
imp 2993 325
= 1063 318
imp 2995 4
all 2996
imp 2997 4
= 1068 335
imp 375 1130
imp 3000 4
imp 3001 4
imp 2999 3002
imp 3003 4
imp 3004 4
all 3005
imp 3006 4
imp 3007 4
all 3008
imp 3009 4
imp 3010 4
all 3011
imp 3012 4
imp 3013 4
all 3014
imp 3015 4
imp 2998 3016
imp 3017 4
imp 2994 3018
imp 3019 4
imp 3020 1153
imp 3021 4
imp 3022 4
imp 2377 3023
imp 3024 4
imp 3025 4
all 3026
imp 3027 4
imp 3028 4
all 3029
imp 3030 4
imp 3031 534
imp 3032 4
imp 3033 4
imp 199 3034
imp 3035 4
imp 3036 4
all 3037
imp 3038 4
imp 3039 4
all 3040
imp 3041 4
imp 2989 3042
all 3043
imp 3044 4
imp 2985 3045
imp 3046 4
imp 3047 4
imp 165 3048
imp 3049 4
imp 3050 4
all 3051
imp 3052 4
imp 3053 4
all 3054
imp 3055 4
= 11 1778
imp 3057 4
all 3058
imp 3059 4
+ 1783 9
= 17 3061
imp 3062 4
all 3063
imp 3064 4
imp 3065 4
imp 3060 3066
imp 3067 4
imp 2511 3023
imp 3069 4
imp 3070 4
all 3071
imp 3072 4
imp 3073 4
all 3074
imp 3075 4
imp 3076 534
imp 3077 4
imp 3078 4
imp 199 3079
imp 3080 4
imp 3081 4
all 3082
imp 3083 4
imp 3084 4
all 3085
imp 3086 4
imp 2989 3087
all 3088
imp 3089 4
imp 3068 3090
imp 3091 4
imp 3092 4
imp 165 3093
imp 3094 4
imp 3095 4
all 3096
imp 3097 4
imp 3098 4
all 3099
imp 3100 4
= 714 59
imp 3102 2547
imp 3102 4
imp 3104 1394
imp 3105 4
imp 3103 3106
imp 3107 4
= 2 264
imp 3109 4
all 3110
imp 3111 4
= 1063 383
imp 3113 4
all 3114
imp 3115 4
= 1607 572
imp 3116 3117
+ 383 1
= 3119 46
imp 3120 4
all 3121
imp 3122 4
imp 3123 743
imp 3124 4
imp 3118 3125
imp 3126 4
= 989 46
imp 3128 4
all 3129
imp 3130 4
imp 3131 294
= 1068 981
= 19 346
imp 3134 4
all 3135
imp 3136 4
imp 3137 117
all 3138
all 3139
* 2151 0
s 3141
= 122 3142
imp 3143 4
all 3144
imp 3145 4
* 1 3142
+ 3147 46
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
imp 3167 1668
imp 3168 4
imp 3169 4
imp 3133 3170
imp 3171 4
imp 3172 4
all 3173
imp 3174 4
imp 3175 4
all 3176
imp 3177 4
imp 3178 4
all 3179
imp 3180 4
imp 3181 4
all 3182
imp 3183 4
imp 3116 3184
imp 3185 4
imp 3132 3186
imp 3187 4
= 989 39
imp 3189 4
all 3190
imp 3191 4
imp 3192 295
= 1695 383
imp 3194 4
all 3195
imp 3196 4
= 1700 981
imp 3167 1734
imp 3199 4
imp 3200 4
imp 3198 3201
imp 3202 4
imp 3203 4
all 3204
imp 3205 4
imp 3206 4
all 3207
imp 3208 4
imp 3209 4
all 3210
imp 3211 4
imp 3212 4
all 3213
imp 3214 4
imp 3197 3215
imp 3216 4
imp 3193 3217
imp 3218 4
s 384
+ 3220 1
= 3221 46
imp 3222 4
all 3223
imp 3224 4
imp 3225 325
= 1063 384
imp 3227 4
all 3228
imp 3229 4
= 1068 1933
= 19 347
imp 3232 4
all 3233
imp 3234 4
imp 3235 117
all 3236
all 3237
s 2151
* 3239 0
s 3240
= 122 3241
imp 3242 4
all 3243
imp 3244 4
* 1 3241
+ 3246 46
= 17 3247
imp 3248 4
all 3249
imp 3250 4
imp 3251 4
imp 3245 3252
imp 3253 4
imp 3254 4
imp 3238 3255
imp 3256 4
imp 3257 4
imp 76 3258
imp 3259 4
imp 3260 4
all 3261
imp 3262 4
imp 3263 4
all 3264
imp 3265 4
imp 3266 1130
imp 3267 4
imp 3268 4
imp 3231 3269
imp 3270 4
imp 3271 4
all 3272
imp 3273 4
imp 3274 4
all 3275
imp 3276 4
imp 3277 4
all 3278
imp 3279 4
imp 3280 4
all 3281
imp 3282 4
imp 3230 3283
imp 3284 4
imp 3226 3285
imp 3286 4
* 1768 0
= 1825 3288
imp 3289 4
imp 3287 3290
imp 3291 4
imp 3292 4
imp 3219 3293
imp 3294 4
imp 3295 4
imp 3188 3296
imp 3297 4
imp 3298 4
imp 3127 3299
imp 3300 4
imp 3301 4
all 3302
imp 3303 4
imp 3304 4
all 3305
imp 3306 4
imp 3307 4
all 3308
imp 3309 4
imp 3310 4
all 3311
imp 3312 4
imp 3112 3313
all 3314
imp 3315 4
imp 3108 3316
imp 3317 4
imp 3318 4
imp 3101 3319
imp 3320 4
imp 3321 4
imp 3056 3322
imp 3323 4
imp 3324 4
imp 2973 3325
imp 3326 4
imp 3327 4
all 3328
imp 3329 4
imp 3330 4
all 3331
imp 3332 4
imp 3333 4
all 3334
imp 3335 4
imp 3336 4
all 3337
imp 3338 4
imp 3339 4
all 3340
imp 3341 4
imp 3342 4
all 3343
imp 3344 4
imp 3345 4
all 3346
imp 3347 4
= 11 2399
imp 3349 4
all 3350
imp 3351 4
imp 3352 647
all 3353
all 3354
all 3355
v n30
s 3357
= 19 3358
imp 3359 4
all 3360
imp 3361 4
imp 3362 117
all 3363
all 3364
s 2071
* 3366 0
s 3367
= 679 3368
imp 3369 4
all 3370
imp 3371 4
* 1 3368
+ 3373 27
= 17 3374
imp 3375 4
all 3376
imp 3377 4
imp 3378 4
imp 3372 3379
imp 3380 4
imp 3381 4
imp 3365 3382
imp 3383 4
imp 3384 4
imp 76 3385
imp 3386 4
imp 3387 4
all 3388
imp 3389 4
imp 3390 4
all 3391
imp 3392 4
imp 3393 896
imp 3394 4
imp 3395 4
all 3396
imp 3397 4
imp 3398 4
all 3399
imp 3400 4
imp 3401 4
all 3402
imp 3403 4
imp 3404 4
all 3405
imp 3406 4
imp 3407 4
all 3408
imp 3409 4
imp 670 3410
imp 2155 3411
all 3412
all 3413
imp 3393 959
imp 3415 4
imp 3416 4
all 3417
imp 3418 4
imp 3419 4
all 3420
imp 3421 4
imp 3422 4
all 3423
imp 3424 4
imp 3425 4
all 3426
imp 3427 4
imp 3428 4
all 3429
imp 3430 4
imp 932 3431
imp 2155 3432
all 3433
all 3434
= 2159 3241
imp 3436 4
all 3437
imp 3438 4
+ 3246 12
= 17 3440
imp 3441 4
all 3442
imp 3443 4
imp 3444 4
imp 3439 3445
imp 3446 4
imp 3447 4
imp 3238 3448
imp 3449 4
imp 3450 4
imp 76 3451
imp 3452 4
imp 3453 4
all 3454
imp 3455 4
imp 3456 4
all 3457
imp 3458 4
= 1018 2399
imp 3460 4
all 3461
imp 3462 4
imp 3463 2196
all 3464
all 3465
all 3466
imp 3467 4
imp 3459 3468
imp 3469 4
imp 3470 4
imp 3435 3471
imp 3472 4
imp 3473 4
imp 3414 3474
imp 3475 4
imp 3476 4
imp 3356 3477
imp 3478 4
imp 3479 4
all 3480
imp 3481 4
imp 3482 4
all 3483
imp 3484 4
imp 3485 4
all 3486
imp 3487 4
imp 3488 4
all 3489
imp 3490 4
= 19 318
imp 3492 4
all 3493
imp 3494 4
imp 3495 2244
all 3496
all 3497
imp 3495 2248
all 3499
all 3500
= 1018 1933
imp 3502 4
all 3503
imp 3504 4
imp 3505 2321
all 3506
all 3507
all 3508
imp 3509 4
imp 3501 3510
imp 3511 4
imp 3512 4
imp 3498 3513
imp 3514 4
imp 3515 4
imp 3491 3516
imp 3517 4
imp 3518 4
all 3519
imp 3520 4
imp 3521 4
all 3522
imp 3523 4
imp 3524 4
all 3525
imp 3526 4
imp 3527 4
all 3528
imp 3529 4
s 256
* 3531 0
s 3532
= 167 3533
imp 3534 4
all 3535
imp 3536 4
* 1 3533
+ 3538 39
= 17 3539
imp 3540 4
all 3541
imp 3542 4
imp 3543 4
imp 3537 3544
imp 3545 4
= 38 1768
imp 3547 4
all 3548
imp 3549 4
s 1933
+ 3551 1
= 3552 46
imp 3553 4
all 3554
imp 3555 4
imp 3556 325
= 1063 1933
imp 3558 4
all 3559
imp 3560 4
= 1068 2151
= 19 2080
imp 3563 4
all 3564
imp 3565 4
imp 3566 117
all 3567
all 3568
s 2390
* 3570 0
s 3571
= 122 3572
imp 3573 4
all 3574
imp 3575 4
* 1 3572
+ 3577 46
= 17 3578
imp 3579 4
all 3580
imp 3581 4
imp 3582 4
imp 3576 3583
imp 3584 4
imp 3585 4
imp 3569 3586
imp 3587 4
imp 3588 4
imp 76 3589
imp 3590 4
imp 3591 4
all 3592
imp 3593 4
imp 3594 4
all 3595
imp 3596 4
imp 3597 1130
imp 3598 4
imp 3599 4
imp 3562 3600
imp 3601 4
imp 3602 4
all 3603
imp 3604 4
imp 3605 4
all 3606
imp 3607 4
imp 3608 4
all 3609
imp 3610 4
imp 3611 4
all 3612
imp 3613 4
imp 3561 3614
imp 3615 4
imp 3557 3616
imp 3617 4
imp 3618 1153
imp 3619 4
imp 3620 4
imp 2377 3621
imp 3622 4
imp 3623 4
all 3624
imp 3625 4
imp 3626 4
all 3627
imp 3628 4
imp 3629 534
imp 3630 4
imp 3631 4
imp 199 3632
imp 3633 4
imp 3634 4
all 3635
imp 3636 4
imp 3637 4
all 3638
imp 3639 4
imp 3550 3640
all 3641
imp 3642 4
imp 3546 3643
imp 3644 4
imp 3645 4
imp 165 3646
imp 3647 4
imp 3648 4
all 3649
imp 3650 4
imp 3651 4
all 3652
imp 3653 4
= 11 3533
imp 3655 4
all 3656
imp 3657 4
+ 3538 9
= 17 3659
imp 3660 4
all 3661
imp 3662 4
imp 3663 4
imp 3658 3664
imp 3665 4
imp 2511 3621
imp 3667 4
imp 3668 4
all 3669
imp 3670 4
imp 3671 4
all 3672
imp 3673 4
imp 3674 534
imp 3675 4
imp 3676 4
imp 199 3677
imp 3678 4
imp 3679 4
all 3680
imp 3681 4
imp 3682 4
all 3683
imp 3684 4
imp 3550 3685
all 3686
imp 3687 4
imp 3666 3688
imp 3689 4
imp 3690 4
imp 165 3691
imp 3692 4
imp 3693 4
all 3694
imp 3695 4
imp 3696 4
all 3697
imp 3698 4
= 78 59
imp 3700 2547
imp 3700 4
imp 3702 1394
imp 3703 4
imp 3701 3704
imp 3705 4
= 2 332
imp 3707 4
all 3708
imp 3709 4
= 1063 200
imp 3711 4
all 3712
imp 3713 4
= 1607 383
imp 3714 3715
+ 200 1
= 3717 46
imp 3718 4
all 3719
imp 3720 4
imp 3721 743
imp 3722 4
imp 3716 3723
imp 3724 4
+ 990 1
= 3726 46
imp 3727 4
all 3728
imp 3729 4
imp 3730 294
= 1068 226
= 19 2389
imp 3733 4
all 3734
imp 3735 4
imp 3736 117
all 3737
all 3738
* 2399 0
s 3740
= 122 3741
imp 3742 4
all 3743
imp 3744 4
* 1 3741
+ 3746 46
= 17 3747
imp 3748 4
all 3749
imp 3750 4
imp 3751 4
imp 3745 3752
imp 3753 4
imp 3754 4
imp 3739 3755
imp 3756 4
imp 3757 4
imp 76 3758
imp 3759 4
imp 3760 4
all 3761
imp 3762 4
imp 3763 4
all 3764
imp 3765 4
imp 3766 1668
imp 3767 4
imp 3768 4
imp 3732 3769
imp 3770 4
imp 3771 4
all 3772
imp 3773 4
imp 3774 4
all 3775
imp 3776 4
imp 3777 4
all 3778
imp 3779 4
imp 3780 4
all 3781
imp 3782 4
imp 3714 3783
imp 3784 4
imp 3731 3785
imp 3786 4
= 3726 39
imp 3788 4
all 3789
imp 3790 4
imp 3791 295
= 1695 200
imp 3793 4
all 3794
imp 3795 4
= 1700 226
imp 3766 1734
imp 3798 4
imp 3799 4
imp 3797 3800
imp 3801 4
imp 3802 4
all 3803
imp 3804 4
imp 3805 4
all 3806
imp 3807 4
imp 3808 4
all 3809
imp 3810 4
imp 3811 4
all 3812
imp 3813 4
imp 3796 3814
imp 3815 4
imp 3792 3816
imp 3817 4
= 1825 385
imp 3819 4
imp 2448 3820
imp 3821 4
imp 3822 4
imp 3818 3823
imp 3824 4
imp 3825 4
imp 3787 3826
imp 3827 4
imp 3828 4
imp 3725 3829
imp 3830 4
imp 3831 4
all 3832
imp 3833 4
imp 3834 4
all 3835
imp 3836 4
imp 3837 4
all 3838
imp 3839 4
imp 3840 4
all 3841
imp 3842 4
imp 3710 3843
all 3844
imp 3845 4
imp 3706 3846
imp 3847 4
imp 3848 4
imp 3699 3849
imp 3850 4
imp 3851 4
imp 3654 3852
imp 3853 4
imp 3854 4
imp 3530 3855
imp 3856 4
imp 3857 4
all 3858
imp 3859 4
imp 3860 4
all 3861
imp 3862 4
imp 3863 4
all 3864
imp 3865 4
imp 3866 4
all 3867
imp 3868 4
imp 3869 4
all 3870
imp 3871 4
imp 3872 4
all 3873
imp 3874 4
imp 3875 4
all 3876
imp 3877 4
= 11 347
imp 3879 4
all 3880
imp 3881 4
imp 3882 647
all 3883
all 3884
all 3885
v n31
s 3887
= 19 3888
imp 3889 4
all 3890
imp 3891 4
imp 3892 117
all 3893
all 3894
s 2807
* 3896 0
s 3897
= 679 3898
imp 3899 4
all 3900
imp 3901 4
* 1 3898
+ 3903 27
= 17 3904
imp 3905 4
all 3906
imp 3907 4
imp 3908 4
imp 3902 3909
imp 3910 4
imp 3911 4
imp 3895 3912
imp 3913 4
imp 3914 4
imp 76 3915
imp 3916 4
imp 3917 4
all 3918
imp 3919 4
imp 3920 4
all 3921
imp 3922 4
imp 3923 896
imp 3924 4
imp 3925 4
all 3926
imp 3927 4
imp 3928 4
all 3929
imp 3930 4
imp 3931 4
all 3932
imp 3933 4
imp 3934 4
all 3935
imp 3936 4
imp 3937 4
all 3938
imp 3939 4
imp 670 3940
imp 2681 3941
all 3942
all 3943
imp 3923 959
imp 3945 4
imp 3946 4
all 3947
imp 3948 4
imp 3949 4
all 3950
imp 3951 4
imp 3952 4
all 3953
imp 3954 4
imp 3955 4
all 3956
imp 3957 4
imp 3958 4
all 3959
imp 3960 4
imp 932 3961
imp 2681 3962
all 3963
all 3964
= 2159 2402
imp 3966 4
all 3967
imp 3968 4
+ 2407 12
= 17 3970
imp 3971 4
all 3972
imp 3973 4
imp 3974 4
imp 3969 3975
imp 3976 4
imp 3977 4
imp 2397 3978
imp 3979 4
imp 3980 4
imp 76 3981
imp 3982 4
imp 3983 4
all 3984
imp 3985 4
imp 3986 4
all 3987
imp 3988 4
= 1018 347
imp 3990 4
all 3991
imp 3992 4
imp 3993 2196
all 3994
all 3995
all 3996
imp 3997 4
imp 3989 3998
imp 3999 4
imp 4000 4
imp 3965 4001
imp 4002 4
imp 4003 4
imp 3944 4004
imp 4005 4
imp 4006 4
imp 3886 4007
imp 4008 4
imp 4009 4
all 4010
imp 4011 4
imp 4012 4
all 4013
imp 4014 4
imp 4015 4
all 4016
imp 4017 4
imp 4018 4
all 4019
imp 4020 4
imp 1937 2244
all 4022
all 4023
imp 1937 2248
all 4025
all 4026
= 1018 227
imp 4028 4
all 4029
imp 4030 4
imp 4031 2321
all 4032
all 4033
all 4034
imp 4035 4
imp 4027 4036
imp 4037 4
imp 4038 4
imp 4024 4039
imp 4040 4
imp 4041 4
imp 4021 4042
imp 4043 4
imp 4044 4
all 4045
imp 4046 4
imp 4047 4
all 4048
imp 4049 4
imp 4050 4
all 4051
imp 4052 4
imp 4053 4
all 4054
imp 4055 4
* 2666 0
s 4057
= 167 4058
imp 4059 4
all 4060
imp 4061 4
* 1 4058
+ 4063 39
= 17 4064
imp 4065 4
all 4066
imp 4067 4
imp 4068 4
imp 4062 4069
imp 4070 4
= 38 384
imp 4072 4
all 4073
imp 4074 4
+ 2160 1
= 4076 46
imp 4077 4
all 4078
imp 4079 4
imp 4080 325
= 1063 227
imp 4082 4
all 4083
imp 4084 4
= 1068 2399
= 19 2816
imp 4087 4
all 4088
imp 4089 4
imp 4090 117
all 4091
all 4092
s 338
* 4094 0
s 4095
= 122 4096
imp 4097 4
all 4098
imp 4099 4
* 1 4096
+ 4101 46
= 17 4102
imp 4103 4
all 4104
imp 4105 4
imp 4106 4
imp 4100 4107
imp 4108 4
imp 4109 4
imp 4093 4110
imp 4111 4
imp 4112 4
imp 76 4113
imp 4114 4
imp 4115 4
all 4116
imp 4117 4
imp 4118 4
all 4119
imp 4120 4
imp 4121 1130
imp 4122 4
imp 4123 4
imp 4086 4124
imp 4125 4
imp 4126 4
all 4127
imp 4128 4
imp 4129 4
all 4130
imp 4131 4
imp 4132 4
all 4133
imp 4134 4
imp 4135 4
all 4136
imp 4137 4
imp 4085 4138
imp 4139 4
imp 4081 4140
imp 4141 4
imp 4142 1153
imp 4143 4
imp 4144 4
imp 2377 4145
imp 4146 4
imp 4147 4
all 4148
imp 4149 4
imp 4150 4
all 4151
imp 4152 4
imp 4153 534
imp 4154 4
imp 4155 4
imp 199 4156
imp 4157 4
imp 4158 4
all 4159
imp 4160 4
imp 4161 4
all 4162
imp 4163 4
imp 4075 4164
all 4165
imp 4166 4
imp 4071 4167
imp 4168 4
imp 4169 4
imp 165 4170
imp 4171 4
imp 4172 4
all 4173
imp 4174 4
imp 4175 4
all 4176
imp 4177 4
= 11 4058
imp 4179 4
all 4180
imp 4181 4
+ 4063 9
= 17 4183
imp 4184 4
all 4185
imp 4186 4
imp 4187 4
imp 4182 4188
imp 4189 4
imp 2511 4145
imp 4191 4
imp 4192 4
all 4193
imp 4194 4
imp 4195 4
all 4196
imp 4197 4
imp 4198 534
imp 4199 4
imp 4200 4
imp 199 4201
imp 4202 4
imp 4203 4
all 4204
imp 4205 4
imp 4206 4
all 4207
imp 4208 4
imp 4075 4209
all 4210
imp 4211 4
imp 4190 4212
imp 4213 4
imp 4214 4
imp 165 4215
imp 4216 4
imp 4217 4
all 4218
imp 4219 4
imp 4220 4
all 4221
imp 4222 4
= 265 59
imp 4224 2547
imp 4224 4
imp 4226 1394
imp 4227 4
imp 4225 4228
imp 4229 4
= 2 255
imp 4231 4
all 4232
imp 4233 4
= 1063 12
imp 4235 4
all 4236
imp 4237 4
= 1607 200
imp 4238 4239
+ 12 1
= 4241 46
imp 4242 4
all 4243
imp 4244 4
imp 4245 743
imp 4246 4
imp 4240 4247
imp 4248 4
= 2159 46
imp 4250 4
all 4251
imp 4252 4
imp 4253 294
= 1068 334
= 122 681
imp 4256 4
all 4257
imp 4258 4
+ 686 46
= 17 4260
imp 4261 4
all 4262
imp 4263 4
imp 4264 4
imp 4259 4265
imp 4266 4
imp 4267 4
imp 677 4268
imp 4269 4
imp 4270 4
imp 76 4271
imp 4272 4
imp 4273 4
all 4274
imp 4275 4
imp 4276 4
all 4277
imp 4278 4
imp 4279 1668
imp 4280 4
imp 4281 4
imp 4255 4282
imp 4283 4
imp 4284 4
all 4285
imp 4286 4
imp 4287 4
all 4288
imp 4289 4
imp 4290 4
all 4291
imp 4292 4
imp 4293 4
all 4294
imp 4295 4
imp 4238 4296
imp 4297 4
imp 4254 4298
imp 4299 4
= 2159 39
imp 4301 4
all 4302
imp 4303 4
imp 4304 295
= 1695 12
imp 4306 4
all 4307
imp 4308 4
= 1700 334
imp 4279 1734
imp 4311 4
imp 4312 4
imp 4310 4313
imp 4314 4
imp 4315 4
all 4316
imp 4317 4
imp 4318 4
all 4319
imp 4320 4
imp 4321 4
all 4322
imp 4323 4
imp 4324 4
all 4325
imp 4326 4
imp 4309 4327
imp 4328 4
imp 4305 4329
imp 4330 4
= 1825 991
imp 4332 4
imp 3020 4333
imp 4334 4
imp 4335 4
imp 4331 4336
imp 4337 4
imp 4338 4
imp 4300 4339
imp 4340 4
imp 4341 4
imp 4249 4342
imp 4343 4
imp 4344 4
all 4345
imp 4346 4
imp 4347 4
all 4348
imp 4349 4
imp 4350 4
all 4351
imp 4352 4
imp 4353 4
all 4354
imp 4355 4
imp 4234 4356
all 4357
imp 4358 4
imp 4230 4359
imp 4360 4
imp 4361 4
imp 4223 4362
imp 4363 4
imp 4364 4
imp 4178 4365
imp 4366 4
imp 4367 4
imp 4056 4368
imp 4369 4
imp 4370 4
all 4371
imp 4372 4
imp 4373 4
all 4374
imp 4375 4
imp 4376 4
all 4377
imp 4378 4
imp 4379 4
all 4380
imp 4381 4
imp 4382 4
all 4383
imp 4384 4
imp 4385 4
all 4386
imp 4387 4
imp 4388 4
all 4389
imp 4390 4
= 11 2390
imp 4392 4
all 4393
imp 4394 4
imp 4395 647
all 4396
all 4397
all 4398
v n32
s 4400
= 19 4401
imp 4402 4
all 4403
imp 4404 4
imp 4405 117
all 4406
all 4407
s 3358
* 4409 0
s 4410
= 679 4411
imp 4412 4
all 4413
imp 4414 4
* 1 4411
+ 4416 27
= 17 4417
imp 4418 4
all 4419
imp 4420 4
imp 4421 4
imp 4415 4422
imp 4423 4
imp 4424 4
imp 4408 4425
imp 4426 4
imp 4427 4
imp 76 4428
imp 4429 4
imp 4430 4
all 4431
imp 4432 4
imp 4433 4
all 4434
imp 4435 4
imp 4436 896
imp 4437 4
imp 4438 4
all 4439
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
imp 670 4453
imp 3235 4454
all 4455
all 4456
imp 4436 959
imp 4458 4
imp 4459 4
all 4460
imp 4461 4
imp 4462 4
all 4463
imp 4464 4
imp 4465 4
all 4466
imp 4467 4
imp 4468 4
all 4469
imp 4470 4
imp 4471 4
all 4472
imp 4473 4
imp 932 4474
imp 3235 4475
all 4476
all 4477
= 2159 350
imp 4479 4
all 4480
imp 4481 4
+ 355 12
= 17 4483
imp 4484 4
all 4485
imp 4486 4
imp 4487 4
imp 4482 4488
imp 4489 4
imp 4490 4
imp 345 4491
imp 4492 4
imp 4493 4
imp 76 4494
imp 4495 4
imp 4496 4
all 4497
imp 4498 4
imp 4499 4
all 4500
imp 4501 4
= 1018 2390
imp 4503 4
all 4504
imp 4505 4
imp 4506 2196
all 4507
all 4508
all 4509
imp 4510 4
imp 4502 4511
imp 4512 4
imp 4513 4
imp 4478 4514
imp 4515 4
imp 4516 4
imp 4457 4517
imp 4518 4
imp 4519 4
imp 4399 4520
imp 4521 4
imp 4522 4
all 4523
imp 4524 4
imp 4525 4
all 4526
imp 4527 4
imp 4528 4
all 4529
imp 4530 4
imp 4531 4
all 4532
imp 4533 4
imp 2069 2244
all 4535
all 4536
imp 2069 2248
all 4538
all 4539
imp 2191 2321
all 4541
all 4542
all 4543
imp 4544 4
imp 4540 4545
imp 4546 4
imp 4547 4
imp 4537 4548
imp 4549 4
imp 4550 4
imp 4534 4551
imp 4552 4
imp 4553 4
all 4554
imp 4555 4
imp 4556 4
all 4557
imp 4558 4
imp 4559 4
all 4560
imp 4561 4
imp 4562 4
all 4563
imp 4564 4
* 3220 0
s 4566
= 167 4567
imp 4568 4
all 4569
imp 4570 4
* 1 4567
+ 4572 39
= 17 4573
imp 4574 4
all 4575
imp 4576 4
imp 4577 4
imp 4571 4578
imp 4579 4
= 38 990
imp 4581 4
all 4582
imp 4583 4
+ 2685 1
= 4585 46
imp 4586 4
all 4587
imp 4588 4
imp 4589 325
= 1063 335
imp 4591 4
all 4592
imp 4593 4
= 1068 347
= 122 2083
imp 4596 4
all 4597
imp 4598 4
+ 2088 46
= 17 4600
imp 4601 4
all 4602
imp 4603 4
imp 4604 4
imp 4599 4605
imp 4606 4
imp 4607 4
imp 2078 4608
imp 4609 4
imp 4610 4
imp 76 4611
imp 4612 4
imp 4613 4
all 4614
imp 4615 4
imp 4616 4
all 4617
imp 4618 4
imp 4619 1130
imp 4620 4
imp 4621 4
imp 4595 4622
imp 4623 4
imp 4624 4
all 4625
imp 4626 4
imp 4627 4
all 4628
imp 4629 4
imp 4630 4
all 4631
imp 4632 4
imp 4633 4
all 4634
imp 4635 4
imp 4594 4636
imp 4637 4
imp 4590 4638
imp 4639 4
imp 4640 1153
imp 4641 4
imp 4642 4
imp 2377 4643
imp 4644 4
imp 4645 4
all 4646
imp 4647 4
imp 4648 4
all 4649
imp 4650 4
imp 4651 534
imp 4652 4
imp 4653 4
imp 199 4654
imp 4655 4
imp 4656 4
all 4657
imp 4658 4
imp 4659 4
all 4660
imp 4661 4
imp 4584 4662
all 4663
imp 4664 4
imp 4580 4665
imp 4666 4
imp 4667 4
imp 165 4668
imp 4669 4
imp 4670 4
all 4671
imp 4672 4
imp 4673 4
all 4674
imp 4675 4
= 11 4567
imp 4677 4
all 4678
imp 4679 4
+ 4572 9
= 17 4681
imp 4682 4
all 4683
imp 4684 4
imp 4685 4
imp 4680 4686
imp 4687 4
imp 2511 4643
imp 4689 4
imp 4690 4
all 4691
imp 4692 4
imp 4693 4
all 4694
imp 4695 4
imp 4696 534
imp 4697 4
imp 4698 4
imp 199 4699
imp 4700 4
imp 4701 4
all 4702
imp 4703 4
imp 4704 4
all 4705
imp 4706 4
imp 4584 4707
all 4708
imp 4709 4
imp 4688 4710
imp 4711 4
imp 4712 4
imp 165 4713
imp 4714 4
imp 4715 4
all 4716
imp 4717 4
imp 4718 4
all 4719
imp 4720 4
= 1632 59
imp 4722 2547
imp 4722 4
imp 4724 1394
imp 4725 4
imp 4723 4726
imp 4727 4
= 2 572
imp 4729 4
all 4730
imp 4731 4
= 1063 981
imp 4733 4
all 4734
imp 4735 4
= 1607 12
imp 4736 4737
+ 981 1
= 4739 46
imp 4740 4
all 4741
imp 4742 4
imp 4743 743
imp 4744 4
imp 4738 4745
imp 4746 4
+ 1933 1
= 4748 46
imp 4749 4
all 4750
imp 4751 4
imp 4752 294
= 1068 216
= 19 2079
imp 4755 4
all 4756
imp 4757 4
imp 4758 117
all 4759
all 4760
* 2390 0
s 4762
= 122 4763
imp 4764 4
all 4765
imp 4766 4
* 1 4763
+ 4768 46
= 17 4769
imp 4770 4
all 4771
imp 4772 4
imp 4773 4
imp 4767 4774
imp 4775 4
imp 4776 4
imp 4761 4777
imp 4778 4
imp 4779 4
imp 76 4780
imp 4781 4
imp 4782 4
all 4783
imp 4784 4
imp 4785 4
all 4786
imp 4787 4
imp 4788 1668
imp 4789 4
imp 4790 4
imp 4754 4791
imp 4792 4
imp 4793 4
all 4794
imp 4795 4
imp 4796 4
all 4797
imp 4798 4
imp 4799 4
all 4800
imp 4801 4
imp 4802 4
all 4803
imp 4804 4
imp 4736 4805
imp 4806 4
imp 4753 4807
imp 4808 4
= 4748 39
imp 4810 4
all 4811
imp 4812 4
imp 4813 295
= 1695 981
imp 4815 4
all 4816
imp 4817 4
= 1700 216
imp 4788 1734
imp 4820 4
imp 4821 4
imp 4819 4822
imp 4823 4
imp 4824 4
all 4825
imp 4826 4
imp 4827 4
all 4828
imp 4829 4
imp 4830 4
all 4831
imp 4832 4
imp 4833 4
all 4834
imp 4835 4
imp 4818 4836
imp 4837 4
imp 4814 4838
imp 4839 4
* 318 0
= 1825 4841
imp 4842 4
imp 3618 4843
imp 4844 4
imp 4845 4
imp 4840 4846
imp 4847 4
imp 4848 4
imp 4809 4849
imp 4850 4
imp 4851 4
imp 4747 4852
imp 4853 4
imp 4854 4
all 4855
imp 4856 4
imp 4857 4
all 4858
imp 4859 4
imp 4860 4
all 4861
imp 4862 4
imp 4863 4
all 4864
imp 4865 4
imp 4732 4866
all 4867
imp 4868 4
imp 4728 4869
imp 4870 4
imp 4871 4
imp 4721 4872
imp 4873 4
imp 4874 4
imp 4676 4875
imp 4876 4
imp 4877 4
imp 4565 4878
imp 4879 4
imp 4880 4
all 4881
imp 4882 4
imp 4883 4
all 4884
imp 4885 4
imp 4886 4
all 4887
imp 4888 4
imp 4889 4
all 4890
imp 4891 4
imp 4892 4
all 4893
imp 4894 4
imp 4895 4
all 4896
imp 4897 4
imp 4898 4
all 4899
imp 4900 4
= 11 717
imp 4902 4
all 4903
imp 4904 4
+ 722 9
= 17 4906
imp 4907 4
all 4908
imp 4909 4
imp 4910 4
imp 4905 4911
imp 4912 4
= 38 78
imp 4914 4
all 4915
imp 4916 4
imp 2733 1153
imp 4918 4
imp 4919 4
imp 1472 4920
imp 4921 4
imp 4922 4
all 4923
imp 4924 4
imp 4925 4
all 4926
imp 4927 4
imp 4928 534
imp 4929 4
imp 4930 4
imp 199 4931
imp 4932 4
imp 4933 4
all 4934
imp 4935 4
imp 4936 4
all 4937
imp 4938 4
imp 4917 4939
all 4940
imp 4941 4
imp 4913 4942
imp 4943 4
imp 4944 4
imp 165 4945
imp 4946 4
imp 4947 4
all 4948
imp 4949 4
imp 4950 4
all 4951
imp 4952 4
imp 4953 4
all 4954
imp 3287 1153
imp 4956 4
imp 4957 4
imp 2377 4958
imp 4959 4
imp 4960 4
all 4961
imp 4962 4
imp 4963 4
all 4964
imp 4965 4
imp 4966 534
imp 4967 4
imp 4968 4
imp 199 4969
imp 4970 4
imp 4971 4
all 4972
imp 4973 4
imp 4974 4
all 4975
imp 4976 4
imp 752 4977
all 4978
imp 4979 4
imp 1457 4980
imp 4981 4
imp 4982 4
imp 165 4983
imp 4984 4
imp 4985 4
all 4986
imp 4987 4
imp 4988 4
all 4989
imp 4990 4
imp 4991 4
all 4992
imp 4993 4
imp 752 1551
all 4995
imp 4996 4
imp 1457 4997
imp 4998 4
imp 4999 4
imp 165 5000
imp 5001 4
imp 5002 4
all 5003
imp 5004 4
imp 5005 4
all 5006
imp 5007 4
imp 5008 4
all 5009
imp 5010 4
all 5011
= 383 1465
imp 5013 4
all 5014
imp 5015 4
imp 5016 4
imp 1463 5017
imp 5018 4
imp 5019 1156
imp 5020 4
imp 5021 4
all 5022
imp 5023 4
imp 5024 4
all 5025
imp 5026 4
imp 5027 534
imp 5028 4
imp 5029 4
imp 199 5030
imp 5031 4
imp 5032 4
all 5033
imp 5034 4
imp 5035 4
all 5036
imp 5037 4
imp 752 5038
all 5039
imp 5040 4
imp 1457 5041
imp 5042 4
imp 5043 4
imp 165 5044
imp 5045 4
imp 5046 4
all 5047
imp 5048 4
imp 5049 4
all 5050
imp 5051 4
imp 5052 4
all 5053
imp 5054 4
all 5055
all 5056
mp 1512 2055 2055
spec 1511 9 5058
spec 5057 17 5059
spec 5012 121 5060
spec 4994 121 5061
= 11 338
imp 5063 4
all 5064
imp 5065 4
imp 5066 647
all 5067
all 5068
all 5069
v n33
s 5071
= 19 5072
imp 5073 4
all 5074
imp 5075 4
imp 5076 117
all 5077
all 5078
s 3888
* 5080 0
s 5081
= 679 5082
imp 5083 4
all 5084
imp 5085 4
* 1 5082
+ 5087 27
= 17 5088
imp 5089 4
all 5090
imp 5091 4
imp 5092 4
imp 5086 5093
imp 5094 4
imp 5095 4
imp 5079 5096
imp 5097 4
imp 5098 4
imp 76 5099
imp 5100 4
imp 5101 4
all 5102
imp 5103 4
imp 5104 4
all 5105
imp 5106 4
imp 5107 896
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
imp 5121 4
all 5122
imp 5123 4
imp 670 5124
imp 2394 5125
all 5126
all 5127
imp 5107 959
imp 5129 4
imp 5130 4
all 5131
imp 5132 4
imp 5133 4
all 5134
imp 5135 4
imp 5136 4
all 5137
imp 5138 4
imp 5139 4
all 5140
imp 5141 4
imp 5142 4
all 5143
imp 5144 4
imp 932 5145
imp 2394 5146
all 5147
all 5148
= 2159 3572
imp 5150 4
all 5151
imp 5152 4
+ 3577 12
= 17 5154
imp 5155 4
all 5156
imp 5157 4
imp 5158 4
imp 5153 5159
imp 5160 4
imp 5161 4
imp 3569 5162
imp 5163 4
imp 5164 4
imp 76 5165
imp 5166 4
imp 5167 4
all 5168
imp 5169 4
imp 5170 4
all 5171
imp 5172 4
= 1018 338
imp 5174 4
all 5175
imp 5176 4
imp 5177 2196
all 5178
all 5179
all 5180
imp 5181 4
imp 5173 5182
imp 5183 4
imp 5184 4
imp 5149 5185
imp 5186 4
imp 5187 4
imp 5128 5188
imp 5189 4
imp 5190 4
imp 5070 5191
imp 5192 4
imp 5193 4
all 5194
imp 5195 4
imp 5196 4
all 5197
imp 5198 4
imp 5199 4
all 5200
imp 5201 4
imp 5202 4
all 5203
imp 5204 4
imp 2805 2244
all 5206
all 5207
imp 2805 2248
all 5209
all 5210
imp 2914 2321
all 5212
all 5213
all 5214
imp 5215 4
imp 5211 5216
imp 5217 4
imp 5218 4
imp 5208 5219
imp 5220 4
imp 5221 4
imp 5205 5222
imp 5223 4
imp 5224 4
all 5225
imp 5226 4
imp 5227 4
all 5228
imp 5229 4
imp 5230 4
all 5231
imp 5232 4
imp 5233 4
all 5234
imp 5235 4
= 167 1943
imp 5237 4
all 5238
imp 5239 4
+ 1948 39
= 17 5241
imp 5242 4
all 5243
imp 5244 4
imp 5245 4
imp 5240 5246
imp 5247 4
= 38 318
imp 5249 4
all 5250
imp 5251 4
+ 3239 1
= 5253 46
imp 5254 4
all 5255
imp 5256 4
imp 5257 325
= 1063 2151
imp 5259 4
all 5260
imp 5261 4
= 1068 2390
= 122 2819
imp 5264 4
all 5265
imp 5266 4
+ 2824 46
= 17 5268
imp 5269 4
all 5270
imp 5271 4
imp 5272 4
imp 5267 5273
imp 5274 4
imp 5275 4
imp 2814 5276
imp 5277 4
imp 5278 4
imp 76 5279
imp 5280 4
imp 5281 4
all 5282
imp 5283 4
imp 5284 4
all 5285
imp 5286 4
imp 5287 1130
imp 5288 4
imp 5289 4
imp 5263 5290
imp 5291 4
imp 5292 4
all 5293
imp 5294 4
imp 5295 4
all 5296
imp 5297 4
imp 5298 4
all 5299
imp 5300 4
imp 5301 4
all 5302
imp 5303 4
imp 5262 5304
imp 5305 4
imp 5258 5306
imp 5307 4
imp 5308 1153
imp 5309 4
imp 5310 4
imp 2377 5311
imp 5312 4
imp 5313 4
all 5314
imp 5315 4
imp 5316 4
all 5317
imp 5318 4
imp 5319 534
imp 5320 4
imp 5321 4
imp 199 5322
imp 5323 4
imp 5324 4
all 5325
imp 5326 4
imp 5327 4
all 5328
imp 5329 4
imp 5252 5330
all 5331
imp 5332 4
imp 5248 5333
imp 5334 4
imp 5335 4
imp 165 5336
imp 5337 4
imp 5338 4
all 5339
imp 5340 4
imp 5341 4
all 5342
imp 5343 4
= 11 1943
imp 5345 4
all 5346
imp 5347 4
+ 1948 9
= 17 5349
imp 5350 4
all 5351
imp 5352 4
imp 5353 4
imp 5348 5354
imp 5355 4
imp 2511 5311
imp 5357 4
imp 5358 4
all 5359
imp 5360 4
imp 5361 4
all 5362
imp 5363 4
imp 5364 534
imp 5365 4
imp 5366 4
imp 199 5367
imp 5368 4
imp 5369 4
all 5370
imp 5371 4
imp 5372 4
all 5373
imp 5374 4
imp 5252 5375
all 5376
imp 5377 4
imp 5356 5378
imp 5379 4
imp 5380 4
imp 165 5381
imp 5382 4
imp 5383 4
all 5384
imp 5385 4
imp 5386 4
all 5387
imp 5388 4
= 256 59
imp 5390 2547
imp 5390 4
imp 5392 1394
imp 5393 4
imp 5391 5394
imp 5395 4
= 2 383
imp 5397 4
all 5398
imp 5399 4
= 1063 226
imp 5401 4
all 5402
imp 5403 4
= 1607 981
imp 5404 5405
+ 226 1
= 5407 46
imp 5408 4
all 5409
imp 5410 4
imp 5411 743
imp 5412 4
imp 5406 5413
imp 5414 4
+ 227 1
= 5416 46
imp 5417 4
all 5418
imp 5419 4
imp 5420 294
= 1068 2398
= 19 2815
imp 5423 4
all 5424
imp 5425 4
imp 5426 117
all 5427
all 5428
* 338 0
s 5430
= 122 5431
imp 5432 4
all 5433
imp 5434 4
* 1 5431
+ 5436 46
= 17 5437
imp 5438 4
all 5439
imp 5440 4
imp 5441 4
imp 5435 5442
imp 5443 4
imp 5444 4
imp 5429 5445
imp 5446 4
imp 5447 4
imp 76 5448
imp 5449 4
imp 5450 4
all 5451
imp 5452 4
imp 5453 4
all 5454
imp 5455 4
imp 5456 1668
imp 5457 4
imp 5458 4
imp 5422 5459
imp 5460 4
imp 5461 4
all 5462
imp 5463 4
imp 5464 4
all 5465
imp 5466 4
imp 5467 4
all 5468
imp 5469 4
imp 5470 4
all 5471
imp 5472 4
imp 5404 5473
imp 5474 4
imp 5421 5475
imp 5476 4
= 5416 39
imp 5478 4
all 5479
imp 5480 4
imp 5481 295
= 1695 226
imp 5483 4
all 5484
imp 5485 4
= 1700 2398
imp 5456 1734
imp 5488 4
imp 5489 4
imp 5487 5490
imp 5491 4
imp 5492 4
all 5493
imp 5494 4
imp 5495 4
all 5496
imp 5497 4
imp 5498 4
all 5499
imp 5500 4
imp 5501 4
all 5502
imp 5503 4
imp 5486 5504
imp 5505 4
imp 5482 5506
imp 5507 4
* 1933 0
= 1825 5509
imp 5510 4
imp 4142 5511
imp 5512 4
imp 5513 4
imp 5508 5514
imp 5515 4
imp 5516 4
imp 5477 5517
imp 5518 4
imp 5519 4
imp 5415 5520
imp 5521 4
imp 5522 4
all 5523
imp 5524 4
imp 5525 4
all 5526
imp 5527 4
imp 5528 4
all 5529
imp 5530 4
imp 5531 4
all 5532
imp 5533 4
imp 5400 5534
all 5535
imp 5536 4
imp 5396 5537
imp 5538 4
imp 5539 4
imp 5389 5540
imp 5541 4
imp 5542 4
imp 5344 5543
imp 5544 4
imp 5545 4
imp 5236 5546
imp 5547 4
imp 5548 4
all 5549
imp 5550 4
imp 5551 4
all 5552
imp 5553 4
imp 5554 4
all 5555
imp 5556 4
imp 5557 4
all 5558
imp 5559 4
imp 5560 4
all 5561
imp 5562 4
imp 5563 4
all 5564
imp 5565 4
imp 5566 4
all 5567
imp 5568 4
s 78
* 5570 0
s 5571
= 11 5572
imp 5573 4
all 5574
imp 5575 4
* 1 5572
+ 5577 9
= 17 5578
imp 5579 4
all 5580
imp 5581 4
imp 5582 4
imp 5576 5583
imp 5584 4
= 38 265
imp 5586 4
all 5587
imp 5588 4
imp 2511 4958
imp 5590 4
imp 5591 4
all 5592
imp 5593 4
imp 5594 4
all 5595
imp 5596 4
imp 5597 534
imp 5598 4
imp 5599 4
imp 199 5600
imp 5601 4
imp 5602 4
all 5603
imp 5604 4
imp 5605 4
all 5606
imp 5607 4
imp 5589 5608
all 5609
imp 5610 4
imp 5585 5611
imp 5612 4
imp 5613 4
imp 165 5614
imp 5615 4
imp 5616 4
all 5617
imp 5618 4
imp 5619 4
all 5620
imp 5621 4
imp 5622 4
all 5623
imp 1472 2451
imp 5625 4
imp 5626 4
all 5627
imp 5628 4
imp 5629 4
all 5630
imp 5631 4
imp 5632 534
imp 5633 4
imp 5634 4
imp 199 5635
imp 5636 4
imp 5637 4
all 5638
imp 5639 4
imp 5640 4
all 5641
imp 5642 4
imp 752 5643
all 5644
imp 5645 4
imp 1457 5646
imp 5647 4
imp 5648 4
imp 165 5649
imp 5650 4
imp 5651 4
all 5652
imp 5653 4
imp 5654 4
all 5655
imp 5656 4
imp 5657 4
all 5658
imp 5659 4
imp 2377 1156
imp 5661 4
imp 5662 4
all 5663
imp 5664 4
imp 5665 4
all 5666
imp 5667 4
imp 5668 534
imp 5669 4
imp 5670 4
imp 199 5671
imp 5672 4
imp 5673 4
all 5674
imp 5675 4
imp 5676 4
all 5677
imp 5678 4
imp 752 5679
all 5680
imp 5681 4
imp 1457 5682
imp 5683 4
imp 5684 4
imp 165 5685
imp 5686 4
imp 5687 4
all 5688
imp 5689 4
imp 5690 4
all 5691
imp 5692 4
imp 5693 4
all 5694
imp 5695 4
all 5696
= 572 1465
imp 5698 4
all 5699
imp 5700 4
imp 5701 4
imp 1463 5702
imp 5703 4
imp 5704 1156
imp 5705 4
imp 5706 4
all 5707
imp 5708 4
imp 5709 4
all 5710
imp 5711 4
imp 5712 534
imp 5713 4
imp 5714 4
imp 199 5715
imp 5716 4
imp 5717 4
all 5718
imp 5719 4
imp 5720 4
all 5721
imp 5722 4
imp 752 5723
all 5724
imp 5725 4
imp 1457 5726
imp 5727 4
imp 5728 4
imp 165 5729
imp 5730 4
imp 5731 4
all 5732
imp 5733 4
imp 5734 4
all 5735
imp 5736 4
imp 5737 4
all 5738
imp 5739 4
all 5740
all 5741
spec 1511 17 5058
spec 5742 0 5743
spec 5697 224 5744
spec 5660 224 5745
= 11 2080
imp 5747 4
all 5748
imp 5749 4
imp 5750 647
all 5751
all 5752
all 5753
v n34
s 5755
= 19 5756
imp 5757 4
all 5758
imp 5759 4
imp 5760 117
all 5761
all 5762
s 4401
* 5764 0
s 5765
= 679 5766
imp 5767 4
all 5768
imp 5769 4
* 1 5766
+ 5771 27
= 17 5772
imp 5773 4
all 5774
imp 5775 4
imp 5776 4
imp 5770 5777
imp 5778 4
imp 5779 4
imp 5763 5780
imp 5781 4
imp 5782 4
imp 76 5783
imp 5784 4
imp 5785 4
all 5786
imp 5787 4
imp 5788 4
all 5789
imp 5790 4
imp 5791 896
imp 5792 4
imp 5793 4
all 5794
imp 5795 4
imp 5796 4
all 5797
imp 5798 4
imp 5799 4
all 5800
imp 5801 4
imp 5802 4
all 5803
imp 5804 4
imp 5805 4
all 5806
imp 5807 4
imp 670 5808
imp 342 5809
all 5810
all 5811
imp 5791 959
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
imp 5826 4
all 5827
imp 5828 4
imp 932 5829
imp 342 5830
all 5831
all 5832
= 2159 4096
imp 5834 4
all 5835
imp 5836 4
+ 4101 12
= 17 5838
imp 5839 4
all 5840
imp 5841 4
imp 5842 4
imp 5837 5843
imp 5844 4
imp 5845 4
imp 4093 5846
imp 5847 4
imp 5848 4
imp 76 5849
imp 5850 4
imp 5851 4
all 5852
imp 5853 4
imp 5854 4
all 5855
imp 5856 4
= 1018 2080
imp 5858 4
all 5859
imp 5860 4
imp 5861 2196
all 5862
all 5863
all 5864
imp 5865 4
imp 5857 5866
imp 5867 4
imp 5868 4
imp 5833 5869
imp 5870 4
imp 5871 4
imp 5812 5872
imp 5873 4
imp 5874 4
imp 5754 5875
imp 5876 4
imp 5877 4
all 5878
imp 5879 4
imp 5880 4
all 5881
imp 5882 4
imp 5883 4
all 5884
imp 5885 4
imp 5886 4
all 5887
imp 5888 4
imp 2155 2244
all 5890
all 5891
imp 2155 2248
all 5893
all 5894
imp 3463 2321
all 5896
all 5897
all 5898
imp 5899 4
imp 5895 5900
imp 5901 4
imp 5902 4
imp 5892 5903
imp 5904 4
imp 5905 4
imp 5889 5906
imp 5907 4
imp 5908 4
all 5909
imp 5910 4
imp 5911 4
all 5912
imp 5913 4
imp 5914 4
all 5915
imp 5916 4
imp 5917 4
all 5918
imp 5919 4
* 319 0
s 5921
= 167 5922
imp 5923 4
all 5924
imp 5925 4
* 1 5922
+ 5927 39
= 17 5928
imp 5929 4
all 5930
imp 5931 4
imp 5932 4
imp 5926 5933
imp 5934 4
= 38 1933
imp 5936 4
all 5937
imp 5938 4
+ 2400 1
= 5940 46
imp 5941 4
all 5942
imp 5943 4
imp 5944 325
= 1063 2399
imp 5946 4
all 5947
imp 5948 4
= 1068 338
= 122 3368
imp 5951 4
all 5952
imp 5953 4
+ 3373 46
= 17 5955
imp 5956 4
all 5957
imp 5958 4
imp 5959 4
imp 5954 5960
imp 5961 4
imp 5962 4
imp 3365 5963
imp 5964 4
imp 5965 4
imp 76 5966
imp 5967 4
imp 5968 4
all 5969
imp 5970 4
imp 5971 4
all 5972
imp 5973 4
imp 5974 1130
imp 5975 4
imp 5976 4
imp 5950 5977
imp 5978 4
imp 5979 4
all 5980
imp 5981 4
imp 5982 4
all 5983
imp 5984 4
imp 5985 4
all 5986
imp 5987 4
imp 5988 4
all 5989
imp 5990 4
imp 5949 5991
imp 5992 4
imp 5945 5993
imp 5994 4
imp 5995 1153
imp 5996 4
imp 5997 4
imp 2377 5998
imp 5999 4
imp 6000 4
all 6001
imp 6002 4
imp 6003 4
all 6004
imp 6005 4
imp 6006 534
imp 6007 4
imp 6008 4
imp 199 6009
imp 6010 4
imp 6011 4
all 6012
imp 6013 4
imp 6014 4
all 6015
imp 6016 4
imp 5939 6017
all 6018
imp 6019 4
imp 5935 6020
imp 6021 4
imp 6022 4
imp 165 6023
imp 6024 4
imp 6025 4
all 6026
imp 6027 4
imp 6028 4
all 6029
imp 6030 4
= 11 5922
imp 6032 4
all 6033
imp 6034 4
+ 5927 9
= 17 6036
imp 6037 4
all 6038
imp 6039 4
imp 6040 4
imp 6035 6041
imp 6042 4
imp 2511 5998
imp 6044 4
imp 6045 4
all 6046
imp 6047 4
imp 6048 4
all 6049
imp 6050 4
imp 6051 534
imp 6052 4
imp 6053 4
imp 199 6054
imp 6055 4
imp 6056 4
all 6057
imp 6058 4
imp 6059 4
all 6060
imp 6061 4
imp 5939 6062
all 6063
imp 6064 4
imp 6043 6065
imp 6066 4
imp 6067 4
imp 165 6068
imp 6069 4
imp 6070 4
all 6071
imp 6072 4
imp 6073 4
all 6074
imp 6075 4
= 1768 59
imp 6077 2547
imp 6077 4
imp 6079 1394
imp 6080 4
imp 6078 6081
imp 6082 4
= 2 200
imp 6084 4
all 6085
imp 6086 4
= 1063 334
imp 6088 4
all 6089
imp 6090 4
= 1607 226
imp 6091 6092
+ 334 1
= 6094 46
imp 6095 4
all 6096
imp 6097 4
imp 6098 743
imp 6099 4
imp 6093 6100
imp 6101 4
+ 335 1
= 6103 46
imp 6104 4
all 6105
imp 6106 4
imp 6107 294
= 1068 346
= 19 2070
imp 6110 4
all 6111
imp 6112 4
imp 6113 117
all 6114
all 6115
* 2080 0
s 6117
= 122 6118
imp 6119 4
all 6120
imp 6121 4
* 1 6118
+ 6123 46
= 17 6124
imp 6125 4
all 6126
imp 6127 4
imp 6128 4
imp 6122 6129
imp 6130 4
imp 6131 4
imp 6116 6132
imp 6133 4
imp 6134 4
imp 76 6135
imp 6136 4
imp 6137 4
all 6138
imp 6139 4
imp 6140 4
all 6141
imp 6142 4
imp 6143 1668
imp 6144 4
imp 6145 4
imp 6109 6146
imp 6147 4
imp 6148 4
all 6149
imp 6150 4
imp 6151 4
all 6152
imp 6153 4
imp 6154 4
all 6155
imp 6156 4
imp 6157 4
all 6158
imp 6159 4
imp 6091 6160
imp 6161 4
imp 6108 6162
imp 6163 4
= 6103 39
imp 6165 4
all 6166
imp 6167 4
imp 6168 295
= 1695 334
imp 6170 4
all 6171
imp 6172 4
= 1700 346
imp 6143 1734
imp 6175 4
imp 6176 4
imp 6174 6177
imp 6178 4
imp 6179 4
all 6180
imp 6181 4
imp 6182 4
all 6183
imp 6184 4
imp 6185 4
all 6186
imp 6187 4
imp 6188 4
all 6189
imp 6190 4
imp 6173 6191
imp 6192 4
imp 6169 6193
imp 6194 4
= 1825 228
imp 6196 4
imp 4640 6197
imp 6198 4
imp 6199 4
imp 6195 6200
imp 6201 4
imp 6202 4
imp 6164 6203
imp 6204 4
imp 6205 4
imp 6102 6206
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
imp 6087 6220
all 6221
imp 6222 4
imp 6083 6223
imp 6224 4
imp 6225 4
imp 6076 6226
imp 6227 4
imp 6228 4
imp 6031 6229
imp 6230 4
imp 6231 4
imp 5920 6232
imp 6233 4
imp 6234 4
all 6235
imp 6236 4
imp 6237 4
all 6238
imp 6239 4
imp 6240 4
all 6241
imp 6242 4
imp 6243 4
all 6244
imp 6245 4
imp 6246 4
all 6247
imp 6248 4
imp 6249 4
all 6250
imp 6251 4
imp 6252 4
all 6253
imp 6254 4
+ 347 1
= 6256 3572
imp 6257 4
all 6258
imp 6259 4
+ 3577 346
= 17 6261
imp 6262 4
all 6263
imp 6264 4
imp 6265 4
imp 6260 6266
imp 6267 4
imp 6268 4
imp 3569 6269
imp 6270 4
imp 6271 4
imp 76 6272
imp 6273 4
imp 6274 4
all 6275
imp 6276 4
imp 6277 4
all 6278
imp 6279 4
* 17 346
+ 1 6281
= 0 6282
imp 1249 6283
imp 1189 6284
imp 5177 6285
all 6286
all 6287
all 6288
imp 6289 4
imp 6280 6290
imp 6291 4
imp 6292 4
imp 5149 6293
imp 6294 4
imp 6295 4
imp 5128 6296
imp 6297 4
imp 6298 4
imp 5070 6299
imp 6300 4
imp 6301 4
all 6302
imp 6303 4
imp 6304 4
all 6305
imp 6306 4
imp 6307 4
all 6308
imp 6309 4
imp 6310 4
all 6311
imp 6312 4
+ 1 226
= 0 6314
imp 1389 6315
imp 6316 1396
imp 6317 4
imp 2314 6318
imp 2303 6319
imp 2914 6320
all 6321
all 6322
all 6323
imp 6324 4
imp 5211 6325
imp 6326 4
imp 6327 4
imp 5208 6328
imp 6329 4
imp 6330 4
imp 6313 6331
imp 6332 4
imp 6333 4
all 6334
imp 6335 4
imp 6336 4
all 6337
imp 6338 4
imp 6339 4
all 6340
imp 6341 4
imp 6342 4
all 6343
imp 6344 4
+ 1 332
= 0 6346
imp 5390 6347
imp 6348 5394
imp 6349 4
imp 6350 5537
imp 6351 4
imp 6352 4
imp 5389 6353
imp 6354 4
imp 6355 4
imp 5344 6356
imp 6357 4
imp 6358 4
imp 6345 6359
imp 6360 4
imp 6361 4
all 6362
imp 6363 4
imp 6364 4
all 6365
imp 6366 4
imp 6367 4
all 6368
imp 6369 4
imp 6370 4
all 6371
imp 6372 4
imp 6373 4
all 6374
imp 6375 4
imp 6376 4
all 6377
imp 6378 4
spec 6253 20 2055
+ 2399 1
= 6381 350
imp 6382 4
all 6383
imp 6384 4
+ 355 2398
= 17 6386
imp 6387 4
all 6388
imp 6389 4
imp 6390 4
imp 6385 6391
imp 6392 4
imp 6393 4
imp 345 6394
imp 6395 4
imp 6396 4
imp 76 6397
imp 6398 4
imp 6399 4
all 6400
imp 6401 4
imp 6402 4
all 6403
imp 6404 4
* 17 2398
+ 1 6406
= 0 6407
imp 1249 6408
imp 1189 6409
imp 4506 6410
all 6411
all 6412
all 6413
imp 6414 4
imp 6405 6415
imp 6416 4
imp 6417 4
imp 4478 6418
imp 6419 4
imp 6420 4
imp 4457 6421
imp 6422 4
imp 6423 4
imp 4399 6424
imp 6425 4
imp 6426 4
all 6427
imp 6428 4
imp 6429 4
all 6430
imp 6431 4
imp 6432 4
all 6433
imp 6434 4
imp 6435 4
all 6436
imp 6437 4
= 12 2236
imp 6439 4
all 6440
imp 6441 4
imp 6442 4
imp 2234 6443
imp 6444 4
imp 6445 1341
imp 2069 6446
all 6447
all 6448
= 337 2263
imp 6450 4
all 6451
imp 6452 4
imp 6453 4
imp 2261 6454
imp 6455 4
imp 6456 1156
imp 6457 4
imp 6458 4
all 6459
imp 6460 4
imp 6461 4
all 6462
imp 6463 4
imp 6464 534
imp 6465 4
imp 6466 4
imp 199 6467
imp 6468 4
imp 6469 4
all 6470
imp 6471 4
imp 6472 4
all 6473
imp 6474 4
imp 1041 6475
all 6476
imp 6477 4
imp 1037 6478
imp 6479 4
imp 6480 4
imp 165 6481
imp 6482 4
imp 6483 4
all 6484
imp 6485 4
imp 6486 4
all 6487
imp 6488 4
+ 1 981
= 0 6490
imp 1389 6491
imp 6492 1396
imp 6493 4
imp 2314 6494
imp 6489 6495
imp 2191 6496
all 6497
all 6498
all 6499
imp 6500 4
imp 4540 6501
imp 6502 4
imp 6503 4
imp 6449 6504
imp 6505 4
imp 6506 4
imp 6438 6507
imp 6508 4
imp 6509 4
all 6510
imp 6511 4
imp 6512 4
all 6513
imp 6514 4
imp 6515 4
all 6516
imp 6517 4
imp 6518 4
all 6519
imp 6520 4
= 981 2370
imp 6522 4
all 6523
imp 6524 4
imp 6525 4
imp 2368 6526
imp 6527 4
imp 6528 4643
imp 6529 4
imp 6530 4
all 6531
imp 6532 4
imp 6533 4
all 6534
imp 6535 4
imp 6536 534
imp 6537 4
imp 6538 4
imp 199 6539
imp 6540 4
imp 6541 4
all 6542
imp 6543 4
imp 6544 4
all 6545
imp 6546 4
imp 4584 6547
all 6548
imp 6549 4
imp 4580 6550
imp 6551 4
imp 6552 4
imp 165 6553
imp 6554 4
imp 6555 4
all 6556
imp 6557 4
imp 6558 4
all 6559
imp 6560 4
imp 4722 1391
imp 6562 4726
imp 6563 4
imp 6564 4869
imp 6565 4
imp 6566 4
imp 4721 6567
imp 6568 4
imp 6569 4
imp 6561 6570
imp 6571 4
imp 6572 4
imp 6521 6573
imp 6574 4
imp 6575 4
all 6576
imp 6577 4
imp 6578 4
all 6579
imp 6580 4
imp 6581 4
all 6582
imp 6583 4
imp 6584 4
all 6585
imp 6586 4
imp 6587 4
all 6588
imp 6589 4
spec 6377 46 2055
+ 2151 1
= 6592 2402
imp 6593 4
all 6594
imp 6595 4
+ 2407 216
= 17 6597
imp 6598 4
all 6599
imp 6600 4
imp 6601 4
imp 6596 6602
imp 6603 4
imp 6604 4
imp 2397 6605
imp 6606 4
imp 6607 4
imp 76 6608
imp 6609 4
imp 6610 4
all 6611
imp 6612 4
imp 6613 4
all 6614
imp 6615 4
* 17 216
+ 1 6617
= 0 6618
imp 1249 6619
imp 1189 6620
imp 3993 6621
all 6622
all 6623
all 6624
imp 6625 4
imp 6616 6626
imp 6627 4
imp 6628 4
imp 3965 6629
imp 6630 4
imp 6631 4
imp 3944 6632
imp 6633 4
imp 6634 4
imp 3886 6635
imp 6636 4
imp 6637 4
all 6638
imp 6639 4
imp 6640 4
all 6641
imp 6642 4
imp 6643 4
all 6644
imp 6645 4
imp 6646 4
all 6647
imp 6648 4
* 18 383
s 6650
= 38 6651
imp 6652 4
all 6653
imp 6654 4
* 1 6651
+ 6656 0
= 200 6657
imp 6658 4
all 6659
imp 6660 4
imp 6661 4
imp 6655 6662
imp 6663 4
imp 6664 1341
imp 1937 6665
all 6666
all 6667
* 121 346
s 6669
= 19 6670
imp 6671 4
all 6672
imp 6673 4
* 1 6670
+ 6675 17
= 2389 6676
imp 6677 4
all 6678
imp 6679 4
imp 6680 4
imp 6674 6681
imp 6682 4
imp 6683 1156
imp 6684 4
imp 6685 4
all 6686
imp 6687 4
imp 6688 4
all 6689
imp 6690 4
imp 6691 534
imp 6692 4
imp 6693 4
imp 199 6694
imp 6695 4
imp 6696 4
all 6697
imp 6698 4
imp 6699 4
all 6700
imp 6701 4
imp 1041 6702
all 6703
imp 6704 4
imp 1037 6705
imp 6706 4
imp 6707 4
imp 165 6708
imp 6709 4
imp 6710 4
all 6711
imp 6712 4
imp 6713 4
all 6714
imp 6715 4
+ 1 12
= 0 6717
imp 1389 6718
imp 6719 1396
imp 6720 4
imp 2314 6721
imp 6716 6722
imp 4031 6723
all 6724
all 6725
all 6726
imp 6727 4
imp 4027 6728
imp 6729 4
imp 6730 4
imp 6668 6731
imp 6732 4
imp 6733 4
imp 6649 6734
imp 6735 4
imp 6736 4
all 6737
imp 6738 4
imp 6739 4
all 6740
imp 6741 4
imp 6742 4
all 6743
imp 6744 4
imp 6745 4
all 6746
imp 6747 4
imp 215 4145
imp 6749 4
imp 6750 4
all 6751
imp 6752 4
imp 6753 4
all 6754
imp 6755 4
imp 6756 534
imp 6757 4
imp 6758 4
imp 199 6759
imp 6760 4
imp 6761 4
all 6762
imp 6763 4
imp 6764 4
all 6765
imp 6766 4
imp 4075 6767
all 6768
imp 6769 4
imp 4071 6770
imp 6771 4
imp 6772 4
imp 165 6773
imp 6774 4
imp 6775 4
all 6776
imp 6777 4
imp 6778 4
all 6779
imp 6780 4
+ 1 77
= 0 6782
imp 4224 6783
imp 6784 4228
imp 6785 4
imp 6786 4359
imp 6787 4
imp 6788 4
imp 4223 6789
imp 6790 4
imp 6791 4
imp 6781 6792
imp 6793 4
imp 6794 4
imp 6748 6795
imp 6796 4
imp 6797 4
all 6798
imp 6799 4
imp 6800 4
all 6801
imp 6802 4
imp 6803 4
all 6804
imp 6805 4
imp 6806 4
all 6807
imp 6808 4
spec 6588 39 2055
= 6103 3241
imp 6811 4
all 6812
imp 6813 4
+ 3246 334
= 17 6815
imp 6816 4
all 6817
imp 6818 4
imp 6819 4
imp 6814 6820
imp 6821 4
imp 6822 4
imp 3238 6823
imp 6824 4
imp 6825 4
imp 76 6826
imp 6827 4
imp 6828 4
all 6829
imp 6830 4
imp 6831 4
all 6832
imp 6833 4
* 17 334
+ 1 6835
= 0 6836
imp 1249 6837
imp 1189 6838
imp 3463 6839
all 6840
all 6841
all 6842
imp 6843 4
imp 6834 6844
imp 6845 4
imp 6846 4
imp 3435 6847
imp 6848 4
imp 6849 4
imp 3414 6850
imp 6851 4
imp 6852 4
imp 3356 6853
imp 6854 4
imp 6855 4
all 6856
imp 6857 4
imp 6858 4
all 6859
imp 6860 4
imp 6861 4
all 6862
imp 6863 4
imp 6864 4
all 6865
imp 6866 4
* 18 572
s 6868
= 38 6869
imp 6870 4
all 6871
imp 6872 4
* 1 6869
+ 6874 0
= 383 6875
imp 6876 4
all 6877
imp 6878 4
imp 6879 4
imp 6873 6880
imp 6881 4
imp 6882 1341
imp 3495 6883
all 6884
all 6885
= 255 663
imp 6887 4
all 6888
imp 6889 4
imp 6890 4
imp 661 6891
imp 6892 4
imp 6893 1380
imp 3495 6894
all 6895
all 6896
* 121 2398
s 6898
= 19 6899
imp 6900 4
all 6901
imp 6902 4
* 1 6899
+ 6904 17
= 346 6905
imp 6906 4
all 6907
imp 6908 4
imp 6909 4
imp 6903 6910
imp 6911 4
imp 6912 1156
imp 6913 4
imp 6914 4
all 6915
imp 6916 4
imp 6917 4
all 6918
imp 6919 4
imp 6920 534
imp 6921 4
imp 6922 4
imp 199 6923
imp 6924 4
imp 6925 4
all 6926
imp 6927 4
imp 6928 4
all 6929
imp 6930 4
imp 1041 6931
all 6932
imp 6933 4
imp 1037 6934
imp 6935 4
imp 6936 4
imp 165 6937
imp 6938 4
imp 6939 4
all 6940
imp 6941 4
imp 6942 4
all 6943
imp 6944 4
= 216 1049
imp 6946 4
all 6947
imp 6948 4
imp 6949 4
imp 1047 6950
imp 6951 4
imp 6952 1156
imp 6953 4
imp 6954 4
all 6955
imp 6956 4
imp 6957 4
all 6958
imp 6959 4
imp 6960 534
imp 6961 4
imp 6962 4
imp 199 6963
imp 6964 4
imp 6965 4
all 6966
imp 6967 4
imp 6968 4
all 6969
imp 6970 4
imp 1041 6971
all 6972
imp 6973 4
imp 1201 6974
imp 6975 4
imp 6976 4
imp 165 6977
imp 6978 4
imp 6979 4
all 6980
imp 6981 4
imp 6982 4
all 6983
imp 6984 4
+ 1 200
= 0 6986
imp 1389 6987
imp 6988 1396
imp 6989 4
imp 6985 6990
imp 6945 6991
imp 3505 6992
all 6993
all 6994
all 6995
imp 6996 4
imp 6897 6997
imp 6998 4
imp 6999 4
imp 6886 7000
imp 7001 4
imp 7002 4
imp 6867 7003
imp 7004 4
imp 7005 4
all 7006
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
imp 1216 3621
imp 7018 4
imp 7019 4
all 7020
imp 7021 4
imp 7022 4
all 7023
imp 7024 4
imp 7025 534
imp 7026 4
imp 7027 4
imp 199 7028
imp 7029 4
imp 7030 4
all 7031
imp 7032 4
imp 7033 4
all 7034
imp 7035 4
imp 3550 7036
all 7037
imp 7038 4
imp 3546 7039
imp 7040 4
imp 7041 4
imp 165 7042
imp 7043 4
imp 7044 4
all 7045
imp 7046 4
imp 7047 4
all 7048
imp 7049 4
= 572 2504
imp 7051 4
all 7052
imp 7053 4
imp 7054 4
imp 2502 7055
imp 7056 4
imp 7057 3621
imp 7058 4
imp 7059 4
all 7060
imp 7061 4
imp 7062 4
all 7063
imp 7064 4
imp 7065 534
imp 7066 4
imp 7067 4
imp 199 7068
imp 7069 4
imp 7070 4
all 7071
imp 7072 4
imp 7073 4
all 7074
imp 7075 4
imp 3550 7076
all 7077
imp 7078 4
imp 3666 7079
imp 7080 4
imp 7081 4
imp 165 7082
imp 7083 4
imp 7084 4
all 7085
imp 7086 4
imp 7087 4
all 7088
imp 7089 4
+ 1 183
= 0 7091
imp 3700 7092
imp 7093 3704
imp 7094 4
imp 7095 3846
imp 7096 4
imp 7097 4
imp 7090 7098
imp 7099 4
imp 7100 4
imp 7050 7101
imp 7102 4
imp 7103 4
imp 7017 7104
imp 7105 4
imp 7106 4
all 7107
imp 7108 4
imp 7109 4
all 7110
imp 7111 4
imp 7112 4
all 7113
imp 7114 4
spec 6807 9 2055
= 5416 2687
imp 7117 4
all 7118
imp 7119 4
+ 2692 226
= 17 7121
imp 7122 4
all 7123
imp 7124 4
imp 7125 4
imp 7120 7126
imp 7127 4
imp 7128 4
imp 2684 7129
imp 7130 4
imp 7131 4
imp 76 7132
imp 7133 4
imp 7134 4
all 7135
imp 7136 4
imp 7137 4
all 7138
imp 7139 4
* 17 226
+ 1 7141
= 0 7142
imp 1249 7143
imp 1189 7144
imp 2914 7145
all 7146
all 7147
all 7148
imp 7149 4
imp 7140 7150
imp 7151 4
imp 7152 4
imp 2886 7153
imp 7154 4
imp 7155 4
imp 2865 7156
imp 7157 4
imp 7158 4
imp 2801 7159
imp 7160 4
imp 7161 4
all 7162
imp 7163 4
imp 7164 4
all 7165
imp 7166 4
imp 7167 4
all 7168
imp 7169 4
imp 7170 4
all 7171
imp 7172 4
* 18 255
s 7174
= 38 7175
imp 7176 4
all 7177
imp 7178 4
* 1 7175
+ 7180 0
= 572 7181
imp 7182 4
all 7183
imp 7184 4
imp 7185 4
imp 7179 7186
imp 7187 4
imp 7188 1341
imp 1866 7189
all 7190
all 7191
imp 2243 1380
imp 1866 7193
all 7194
all 7195
* 121 216
s 7197
= 19 7198
imp 7199 4
all 7200
imp 7201 4
* 1 7198
+ 7203 17
= 2398 7204
imp 7205 4
all 7206
imp 7207 4
imp 7208 4
imp 7202 7209
imp 7210 4
imp 7211 1156
imp 7212 4
imp 7213 4
all 7214
imp 7215 4
imp 7216 4
all 7217
imp 7218 4
imp 7219 534
imp 7220 4
imp 7221 4
imp 199 7222
imp 7223 4
imp 7224 4
all 7225
imp 7226 4
imp 7227 4
all 7228
imp 7229 4
imp 1041 7230
all 7231
imp 7232 4
imp 1037 7233
imp 7234 4
imp 7235 4
imp 165 7236
imp 7237 4
imp 7238 4
all 7239
imp 7240 4
imp 7241 4
all 7242
imp 7243 4
imp 1201 2292
imp 7245 4
imp 7246 4
imp 165 7247
imp 7248 4
imp 7249 4
all 7250
imp 7251 4
imp 7252 4
all 7253
imp 7254 4
+ 1 383
= 0 7256
imp 1389 7257
imp 7258 1396
imp 7259 4
imp 7255 7260
imp 7244 7261
imp 1972 7262
all 7263
all 7264
all 7265
imp 7266 4
imp 7196 7267
imp 7268 4
imp 7269 4
imp 7192 7270
imp 7271 4
imp 7272 4
imp 7173 7273
imp 7274 4
imp 7275 4
all 7276
imp 7277 4
imp 7278 4
all 7279
imp 7280 4
imp 7281 4
all 7282
imp 7283 4
imp 7284 4
all 7285
imp 7286 4
imp 587 3023
imp 7288 4
imp 7289 4
all 7290
imp 7291 4
imp 7292 4
all 7293
imp 7294 4
imp 7295 534
imp 7296 4
imp 7297 4
imp 199 7298
imp 7299 4
imp 7300 4
all 7301
imp 7302 4
imp 7303 4
all 7304
imp 7305 4
imp 2989 7306
all 7307
imp 7308 4
imp 2985 7309
imp 7310 4
imp 7311 4
imp 165 7312
imp 7313 4
imp 7314 4
all 7315
imp 7316 4
imp 7317 4
all 7318
imp 7319 4
imp 3068 3045
imp 7321 4
imp 7322 4
imp 165 7323
imp 7324 4
imp 7325 4
all 7326
imp 7327 4
imp 7328 4
all 7329
imp 7330 4
+ 1 123
= 0 7332
imp 3102 7333
imp 7334 3106
imp 7335 4
imp 7336 3316
imp 7337 4
imp 7338 4
imp 7331 7339
imp 7340 4
imp 7341 4
imp 7320 7342
imp 7343 4
imp 7344 4
imp 7287 7345
imp 7346 4
imp 7347 4
all 7348
imp 7349 4
imp 7350 4
all 7351
imp 7352 4
spec 7113 17 2055
= 4748 2162
imp 7355 4
all 7356
imp 7357 4
+ 2167 981
= 17 7359
imp 7360 4
all 7361
imp 7362 4
imp 7363 4
imp 7358 7364
imp 7365 4
imp 7366 4
imp 2158 7367
imp 7368 4
imp 7369 4
imp 76 7370
imp 7371 4
imp 7372 4
all 7373
imp 7374 4
imp 7375 4
all 7376
imp 7377 4
* 17 981
+ 1 7379
= 0 7380
imp 1249 7381
imp 1189 7382
imp 2191 7383
all 7384
all 7385
all 7386
imp 7387 4
imp 7378 7388
imp 7389 4
imp 7390 4
imp 2150 7391
imp 7392 4
imp 7393 4
imp 2129 7394
imp 7395 4
imp 7396 4
imp 2065 7397
imp 7398 4
imp 7399 4
all 7400
imp 7401 4
imp 7402 4
all 7403
imp 7404 4
imp 7405 4
all 7406
imp 7407 4
imp 7408 4
all 7409
imp 7410 4
* 18 332
s 7412
= 38 7413
imp 7414 4
all 7415
imp 7416 4
* 1 7413
+ 7418 0
= 255 7419
imp 7420 4
all 7421
imp 7422 4
imp 7423 4
imp 7417 7424
imp 7425 4
imp 7426 1341
imp 2228 7427
all 7428
all 7429
* 18 77
s 7431
= 38 7432
imp 7433 4
all 7434
imp 7435 4
* 1 7432
+ 7437 0
= 264 7438
imp 7439 4
all 7440
imp 7441 4
imp 7442 4
imp 7436 7443
imp 7444 4
imp 7445 1380
imp 2228 7446
all 7447
all 7448
* 121 334
s 7450
= 19 7451
imp 7452 4
all 7453
imp 7454 4
* 1 7451
+ 7456 17
= 216 7457
imp 7458 4
all 7459
imp 7460 4
imp 7461 4
imp 7455 7462
imp 7463 4
imp 7464 1156
imp 7465 4
imp 7466 4
all 7467
imp 7468 4
imp 7469 4
all 7470
imp 7471 4
imp 7472 534
imp 7473 4
imp 7474 4
imp 199 7475
imp 7476 4
imp 7477 4
all 7478
imp 7479 4
imp 7480 4
all 7481
imp 7482 4
imp 1041 7483
all 7484
imp 7485 4
imp 1037 7486
imp 7487 4
imp 7488 4
imp 165 7489
imp 7490 4
imp 7491 4
all 7492
imp 7493 4
imp 7494 4
all 7495
imp 7496 4
* 121 981
s 7498
= 19 7499
imp 7500 4
all 7501
imp 7502 4
* 1 7499
+ 7504 17
= 226 7505
imp 7506 4
all 7507
imp 7508 4
imp 7509 4
imp 7503 7510
imp 7511 4
imp 7512 1156
imp 7513 4
imp 7514 4
all 7515
imp 7516 4
imp 7517 4
all 7518
imp 7519 4
imp 7520 534
imp 7521 4
imp 7522 4
imp 199 7523
imp 7524 4
imp 7525 4
all 7526
imp 7527 4
imp 7528 4
all 7529
imp 7530 4
imp 1041 7531
all 7532
imp 7533 4
imp 1201 7534
imp 7535 4
imp 7536 4
imp 165 7537
imp 7538 4
imp 7539 4
all 7540
imp 7541 4
imp 7542 4
all 7543
imp 7544 4
+ 1 572
= 0 7546
imp 1389 7547
imp 7548 1396
imp 7549 4
imp 7545 7550
imp 7497 7551
imp 2255 7552
all 7553
all 7554
all 7555
imp 7556 4
imp 7449 7557
imp 7558 4
imp 7559 4
imp 7430 7560
imp 7561 4
imp 7562 4
imp 7411 7563
imp 7564 4
imp 7565 4
all 7566
imp 7567 4
imp 7568 4
all 7569
imp 7570 4
imp 7571 4
all 7572
imp 7573 4
imp 7574 4
all 7575
imp 7576 4
imp 1532 2451
imp 7578 4
imp 7579 4
all 7580
imp 7581 4
imp 7582 4
all 7583
imp 7584 4
imp 7585 534
imp 7586 4
imp 7587 4
imp 199 7588
imp 7589 4
imp 7590 4
all 7591
imp 7592 4
imp 7593 4
all 7594
imp 7595 4
imp 2362 7596
all 7597
imp 7598 4
imp 281 7599
imp 7600 4
imp 7601 4
imp 165 7602
imp 7603 4
imp 7604 4
all 7605
imp 7606 4
imp 7607 4
all 7608
imp 7609 4
imp 2362 5643
all 7611
imp 7612 4
imp 2496 7613
imp 7614 4
imp 7615 4
imp 165 7616
imp 7617 4
imp 7618 4
all 7619
imp 7620 4
imp 7621 4
all 7622
imp 7623 4
= 17 1580
imp 2545 7625
imp 2549 1325
imp 7627 4
imp 7626 7628
imp 7629 4
imp 7630 2761
imp 7631 4
imp 7632 4
imp 7624 7633
imp 7634 4
imp 7635 4
imp 7610 7636
imp 7637 4
imp 7638 4
imp 7577 7639
imp 7640 4
imp 7641 4
all 7642
imp 7643 4
spec 7351 0 2055
= 11 227
imp 7646 4
all 7647
imp 7648 4
imp 7649 647
all 7650
all 7651
all 7652
= 679 4096
imp 7654 4
all 7655
imp 7656 4
+ 4101 27
= 17 7658
imp 7659 4
all 7660
imp 7661 4
imp 7662 4
imp 7657 7663
imp 7664 4
imp 7665 4
imp 4093 7666
imp 7667 4
imp 7668 4
imp 76 7669
imp 7670 4
imp 7671 4
all 7672
imp 7673 4
imp 7674 4
all 7675
imp 7676 4
imp 7677 896
imp 7678 4
imp 7679 4
all 7680
imp 7681 4
imp 7682 4
all 7683
imp 7684 4
imp 7685 4
all 7686
imp 7687 4
imp 7688 4
all 7689
imp 7690 4
imp 7691 4
all 7692
imp 7693 4
imp 670 7694
imp 1937 7695
all 7696
all 7697
imp 7677 959
imp 7699 4
imp 7700 4
all 7701
imp 7702 4
imp 7703 4
all 7704
imp 7705 4
imp 7706 4
all 7707
imp 7708 4
imp 7709 4
all 7710
imp 7711 4
imp 7712 4
all 7713
imp 7714 4
imp 932 7715
imp 1937 7716
all 7717
all 7718
imp 2805 117
all 7720
all 7721
* 3551 0
s 7723
= 2159 7724
imp 7725 4
all 7726
imp 7727 4
* 1 7724
+ 7729 12
= 17 7730
imp 7731 4
all 7732
imp 7733 4
imp 7734 4
imp 7728 7735
imp 7736 4
imp 7737 4
imp 7722 7738
imp 7739 4
imp 7740 4
imp 76 7741
imp 7742 4
imp 7743 4
all 7744
imp 7745 4
imp 7746 4
all 7747
imp 7748 4
imp 4031 2196
all 7750
all 7751
all 7752
imp 7753 4
imp 7749 7754
imp 7755 4
imp 7756 4
imp 7719 7757
imp 7758 4
imp 7759 4
imp 7698 7760
imp 7761 4
imp 7762 4
imp 7653 7763
imp 7764 4
imp 7765 4
all 7766
imp 7767 4
imp 7768 4
all 7769
imp 7770 4
imp 7771 4
all 7772
imp 7773 4
imp 7774 4
all 7775
imp 7776 4
imp 1772 2244
all 7778
all 7779
imp 1772 2248
all 7781
all 7782
= 1018 384
imp 7784 4
all 7785
imp 7786 4
imp 7787 2321
all 7788
all 7789
all 7790
imp 7791 4
imp 7783 7792
imp 7793 4
imp 7794 4
imp 7780 7795
imp 7796 4
imp 7797 4
imp 7777 7798
imp 7799 4
imp 7800 4
all 7801
imp 7802 4
imp 7803 4
all 7804
imp 7805 4
imp 7806 4
all 7807
imp 7808 4
imp 7809 4
all 7810
imp 7811 4
= 167 5572
imp 7813 4
all 7814
imp 7815 4
+ 5577 39
= 17 7817
imp 7818 4
all 7819
imp 7820 4
imp 7821 4
imp 7816 7822
imp 7823 4
imp 5589 4977
all 7825
imp 7826 4
imp 7824 7827
imp 7828 4
imp 7829 4
imp 165 7830
imp 7831 4
imp 7832 4
all 7833
imp 7834 4
imp 7835 4
all 7836
imp 7837 4
= 678 59
imp 7839 2547
imp 7839 4
imp 7841 1394
imp 7842 4
imp 7840 7843
imp 7844 4
= 2 183
imp 7846 4
all 7847
imp 7848 4
= 1063 255
imp 7850 4
all 7851
imp 7852 4
= 1607 332
imp 7853 7854
+ 255 1
= 7856 46
imp 7857 4
all 7858
imp 7859 4
imp 7860 743
imp 7861 4
imp 7855 7862
imp 7863 4
+ 256 1
= 7865 46
imp 7866 4
all 7867
imp 7868 4
imp 7869 294
= 1068 200
= 122 229
imp 7872 4
all 7873
imp 7874 4
+ 234 46
= 17 7876
imp 7877 4
all 7878
imp 7879 4
imp 7880 4
imp 7875 7881
imp 7882 4
imp 7883 4
imp 223 7884
imp 7885 4
imp 7886 4
imp 76 7887
imp 7888 4
imp 7889 4
all 7890
imp 7891 4
imp 7892 4
all 7893
imp 7894 4
imp 7895 1668
imp 7896 4
imp 7897 4
imp 7871 7898
imp 7899 4
imp 7900 4
all 7901
imp 7902 4
imp 7903 4
all 7904
imp 7905 4
imp 7906 4
all 7907
imp 7908 4
imp 7909 4
all 7910
imp 7911 4
imp 7853 7912
imp 7913 4
imp 7870 7914
imp 7915 4
= 7865 39
imp 7917 4
all 7918
imp 7919 4
imp 7920 295
= 1695 255
imp 7922 4
all 7923
imp 7924 4
= 1700 200
imp 7895 1734
imp 7927 4
imp 7928 4
imp 7926 7929
imp 7930 4
imp 7931 4
all 7932
imp 7933 4
imp 7934 4
all 7935
imp 7936 4
imp 7937 4
all 7938
imp 7939 4
imp 7940 4
all 7941
imp 7942 4
imp 7925 7943
imp 7944 4
imp 7921 7945
imp 7946 4
+ 3531 1
= 7948 46
imp 7949 4
all 7950
imp 7951 4
imp 7952 325
= 1063 256
imp 7954 4
all 7955
imp 7956 4
= 1068 990
= 122 2162
imp 7959 4
all 7960
imp 7961 4
+ 2167 46
= 17 7963
imp 7964 4
all 7965
imp 7966 4
imp 7967 4
imp 7962 7968
imp 7969 4
imp 7970 4
imp 2158 7971
imp 7972 4
imp 7973 4
imp 76 7974
imp 7975 4
imp 7976 4
all 7977
imp 7978 4
imp 7979 4
all 7980
imp 7981 4
imp 7982 1130
imp 7983 4
imp 7984 4
imp 7958 7985
imp 7986 4
imp 7987 4
all 7988
imp 7989 4
imp 7990 4
all 7991
imp 7992 4
imp 7993 4
all 7994
imp 7995 4
imp 7996 4
all 7997
imp 7998 4
imp 7957 7999
imp 8000 4
imp 7953 8001
imp 8002 4
= 1825 1633
imp 8004 4
imp 8003 8005
imp 8006 4
imp 8007 4
imp 7947 8008
imp 8009 4
imp 8010 4
imp 7916 8011
imp 8012 4
imp 8013 4
imp 7864 8014
imp 8015 4
imp 8016 4
all 8017
imp 8018 4
imp 8019 4
all 8020
imp 8021 4
imp 8022 4
all 8023
imp 8024 4
imp 8025 4
all 8026
imp 8027 4
imp 7849 8028
all 8029
imp 8030 4
imp 7845 8031
imp 8032 4
imp 8033 4
imp 5622 8034
imp 8035 4
imp 8036 4
imp 7838 8037
imp 8038 4
imp 8039 4
imp 7812 8040
imp 8041 4
spec 7642 1 2055
mp 7812 2055 2055
mp 7838 2055 2055
mp 5622 2055 2055
+ 124 1
= 8047 124
imp 8048 4
all 8049
imp 8050 4
+ 714 1
= 8052 714
imp 8053 4
all 8054
imp 8055 4
imp 7624 7630
imp 7610 8057
imp 8056 8058
= 1057 78
imp 8060 4
all 8061
imp 8062 4
imp 7331 7336
imp 7320 8064
imp 8063 8065
all 8066
= 1018 265
imp 8068 4
all 8069
imp 8070 4
imp 1037 1238
imp 8072 4
imp 8073 4
imp 165 8074
imp 8075 4
imp 8076 4
all 8077
imp 8078 4
imp 8079 4
all 8080
imp 8081 4
imp 1201 1554
imp 8083 4
imp 8084 4
imp 165 8085
imp 8086 4
imp 8087 4
all 8088
imp 8089 4
imp 8090 4
all 8091
imp 8092 4
imp 1389 7092
imp 8094 1396
imp 8095 4
imp 8093 8096
imp 8082 8097
imp 8071 8098
all 8099
all 8100
= 264 925
imp 8102 4
all 8103
imp 8104 4
imp 8105 4
imp 923 8106
imp 8107 4
imp 8108 1380
imp 2228 8109
all 8110
all 8111
= 226 1209
imp 8113 4
all 8114
imp 8115 4
imp 8116 4
imp 1207 8117
imp 8118 4
imp 8119 1156
imp 8120 4
imp 8121 4
all 8122
imp 8123 4
imp 8124 4
all 8125
imp 8126 4
imp 8127 534
imp 8128 4
imp 8129 4
imp 199 8130
imp 8131 4
imp 8132 4
all 8133
imp 8134 4
imp 8135 4
all 8136
imp 8137 4
imp 1041 8138
all 8139
imp 8140 4
imp 1201 8141
imp 8142 4
imp 8143 4
imp 165 8144
imp 8145 4
imp 8146 4
all 8147
imp 8148 4
imp 8149 4
all 8150
imp 8151 4
imp 8152 7550
imp 7497 8153
imp 2255 8154
all 8155
all 8156
all 8157
imp 8158 4
imp 8112 8159
imp 8160 4
imp 8161 4
imp 7430 8162
imp 8163 4
imp 8164 4
imp 7411 8165
imp 8166 4
imp 8167 4
all 8168
imp 8169 4
imp 8170 4
all 8171
imp 8172 4
imp 8173 4
all 8174
imp 8175 4
imp 8176 4
all 8177
imp 8178 4
= 1018 1632
imp 8180 4
all 8181
imp 8182 4
imp 215 1156
imp 8184 4
imp 8185 4
all 8186
imp 8187 4
imp 8188 4
all 8189
imp 8190 4
imp 8191 534
imp 8192 4
imp 8193 4
imp 199 8194
imp 8195 4
imp 8196 4
all 8197
imp 8198 4
imp 8199 4
all 8200
imp 8201 4
imp 1041 8202
all 8203
imp 8204 4
imp 1037 8205
imp 8206 4
imp 8207 4
imp 165 8208
imp 8209 4
imp 8210 4
all 8211
imp 8212 4
imp 8213 4
all 8214
imp 8215 4
imp 1041 5038
all 8217
imp 8218 4
imp 1201 8219
imp 8220 4
imp 8221 4
imp 165 8222
imp 8223 4
imp 8224 4
all 8225
imp 8226 4
imp 8227 4
all 8228
imp 8229 4
imp 1389 6783
imp 8231 1396
imp 8232 4
imp 8230 8233
imp 8216 8234
imp 8183 8235
all 8236
all 8237
all 8238
imp 8179 8239
imp 1866 1381
all 8241
all 8242
imp 1249 7260
imp 7244 8244
imp 1972 8245
all 8246
all 8247
all 8248
imp 8249 4
imp 8243 8250
imp 8251 4
imp 8252 4
imp 7192 8253
imp 8254 4
imp 8255 4
imp 7173 8256
imp 8257 4
imp 8258 4
all 8259
imp 8260 4
imp 8261 4
all 8262
imp 8263 4
imp 8264 4
all 8265
imp 8266 4
imp 8267 4
all 8268
imp 8269 4
imp 1579 1398
imp 1189 8271
imp 2014 8272
all 8273
all 8274
all 8275
imp 8270 8276
all 8277
= 383 663
imp 8279 4
all 8280
imp 8281 4
imp 8282 4
imp 661 8283
imp 8284 4
imp 8285 1341
imp 3495 8286
all 8287
all 8288
imp 3495 1381
all 8290
all 8291
= 346 1049
imp 8293 4
all 8294
imp 8295 4
imp 8296 4
imp 1047 8297
imp 8298 4
imp 8299 1156
imp 8300 4
imp 8301 4
all 8302
imp 8303 4
imp 8304 4
all 8305
imp 8306 4
imp 8307 534
imp 8308 4
imp 8309 4
imp 199 8310
imp 8311 4
imp 8312 4
all 8313
imp 8314 4
imp 8315 4
all 8316
imp 8317 4
imp 1041 8318
all 8319
imp 8320 4
imp 1037 8321
imp 8322 4
imp 8323 4
imp 165 8324
imp 8325 4
imp 8326 4
all 8327
imp 8328 4
imp 8329 4
all 8330
imp 8331 4
imp 1249 6990
imp 8332 8333
imp 3505 8334
all 8335
all 8336
all 8337
imp 8338 4
imp 8292 8339
imp 8340 4
imp 8341 4
imp 8289 8342
imp 8343 4
imp 8344 4
imp 6867 8345
imp 8346 4
imp 8347 4
all 8348
imp 8349 4
imp 8350 4
all 8351
imp 8352 4
imp 8353 4
all 8354
imp 8355 4
imp 8356 4
all 8357
imp 8358 4
= 1018 1768
imp 8360 4
all 8361
imp 8362 4
= 226 1525
imp 8364 4
all 8365
imp 8366 4
imp 8367 4
imp 1523 8368
imp 8369 4
imp 8370 1156
imp 8371 4
imp 8372 4
all 8373
imp 8374 4
imp 8375 4
all 8376
imp 8377 4
imp 8378 534
imp 8379 4
imp 8380 4
imp 199 8381
imp 8382 4
imp 8383 4
all 8384
imp 8385 4
imp 8386 4
all 8387
imp 8388 4
imp 1041 8389
all 8390
imp 8391 4
imp 1037 8392
imp 8393 4
imp 8394 4
imp 165 8395
imp 8396 4
imp 8397 4
all 8398
imp 8399 4
imp 8400 4
all 8401
imp 8402 4
imp 1389 6347
imp 8404 1396
imp 8405 4
imp 1579 8406
imp 8403 8407
imp 8363 8408
all 8409
all 8410
all 8411
imp 8359 8412
all 8413
all 8414
imp 1937 1342
all 8416
all 8417
imp 1937 1381
all 8419
all 8420
imp 1249 6721
imp 1189 8422
imp 4031 8423
all 8424
all 8425
all 8426
imp 8427 4
imp 8421 8428
imp 8429 4
imp 8430 4
imp 8418 8431
imp 8432 4
imp 8433 4
imp 6649 8434
imp 8435 4
imp 8436 4
all 8437
imp 8438 4
imp 8439 4
all 8440
imp 8441 4
imp 8442 4
all 8443
imp 8444 4
imp 8445 4
all 8446
imp 8447 4
imp 1579 2319
imp 1565 8449
imp 7787 8450
all 8451
all 8452
all 8453
imp 8448 8454
all 8455
all 8456
all 8457
= 989 350
imp 8459 4
all 8460
imp 8461 4
+ 355 383
= 17 8463
imp 8464 4
all 8465
imp 8466 4
imp 8467 4
imp 8462 8468
imp 8469 4
imp 8470 4
imp 345 8471
imp 8472 4
imp 8473 4
imp 76 8474
imp 8475 4
imp 8476 4
all 8477
imp 8478 4
imp 8479 4
all 8480
imp 8481 4
imp 4506 1254
all 8483
all 8484
all 8485
imp 8486 4
imp 8482 8487
imp 8488 4
imp 8489 4
imp 4478 8490
imp 8491 4
imp 8492 4
imp 4457 8493
imp 8494 4
imp 8495 4
imp 4399 8496
imp 8497 4
imp 8498 4
all 8499
imp 8500 4
imp 8501 4
all 8502
imp 8503 4
imp 8504 4
all 8505
imp 8506 4
imp 8507 4
all 8508
imp 8509 4
imp 2069 1342
all 8511
all 8512
imp 2069 1381
all 8514
all 8515
imp 2191 1400
all 8517
all 8518
all 8519
imp 8520 4
imp 8516 8521
imp 8522 4
imp 8523 4
imp 8513 8524
imp 8525 4
imp 8526 4
imp 8510 8527
imp 8528 4
imp 8529 4
all 8530
imp 8531 4
imp 8532 4
all 8533
imp 8534 4
imp 8535 4
all 8536
imp 8537 4
imp 8538 4
all 8539
imp 8540 4
imp 2255 1586
all 8542
all 8543
all 8544
imp 8541 8545
all 8546
all 8547
all 8548
all 8549
mp 1597 2055 2055
spec 1596 678 8551
spec 8550 20 8552
spec 8458 46 8553
spec 8415 39 8554
spec 8278 9 8555
spec 8240 17 8556
mp 7812 8557 2055
spec 8101 678 8558
spec 8067 0 8559
spec 8059 1 8560
spec 7 678 2055
mp 8051 8561 8562
mp 7838 8563 2055
mp 5622 8564 2055
mp 7845 2055 8565
mp 1853 2055 2055
spec 1852 27 8567
mp 8030 8566 8568
intro 8569
mp 8033 8046 8570
intro 8571
mp 8036 8045 8572
intro 8573
mp 8039 8044 8574
intro 8575
mp 8042 8043 8576
intro 8577
mp 7644 7645 8578
intro 8579
mp 7353 7354 8580
intro 8581
mp 7115 7116 8582
intro 8583
mp 6809 6810 8584
intro 8585
mp 6590 6591 8586
intro 8587
mp 6379 6380 8588
intro 8589
mp 6255 2055 8590
intro 8591
gen 8592
mp 5624 5746 8593
intro 8594
dne 8595
mp 5569 2055 8596
intro 8597
gen 8598
mp 4955 5062 8599
intro 8600
dne 8601
mp 4901 2055 8602
intro 8603
gen 8604
mp 2041 2055 8605
intro 8606
dne 8607
mp 4391 2055 8608
intro 8609
gen 8610
mp 2044 2055 8611
intro 8612
dne 8613
mp 3878 2055 8614
intro 8615
gen 8616
mp 2047 2055 8617
intro 8618
dne 8619
mp 3348 2055 8620
intro 8621
gen 8622
mp 2050 2055 8623
intro 8624
dne 8625
mp 2793 2055 8626
intro 8627
gen 8628
mp 2053 2057 8629
intro 8630
dne 8631
gen 8632
intro 8633
intro 8634
intro 8635
intro 8636
intro 8637
intro 2055
mp 1854 8638 8639
intro 8640
mp 1598 8641 8639
intro 8642
mp 1513 8643 8639
intro 8644
mp 1442 8645 8639
intro 8646
+ 1 57
= 8648 1
spec 5 57 2055
add0 1
law 8651
mp 8649 8650 8652
intro 8653
gen 8654
mp 8 8647 8655"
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
