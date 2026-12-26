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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
+ 10 2
z
s 12
= 11 13
imp 14 6
all 15
imp 16 6
v n1
+ 18 2
= 19 13
imp 20 6
all 21
imp 22 6
+ 0 0
+ 24 10
s 25
+ 26 2
+ 4 4
+ 28 18
= 27 29
imp 30 6
all 31
imp 32 6
imp 23 33
imp 17 34
imp 9 35
all 36
all 37
all 38
all 39
= 4 10
s 10
+ 42 2
= 43 18
imp 44 6
all 45
imp 46 6
imp 47 33
imp 41 48
all 49
all 50
all 51
all 52
+ 13 2
= 54 10
imp 55 6
all 56
imp 57 6
s 13
+ 59 2
+ 10 10
+ 61 18
= 60 62
imp 63 6
all 64
imp 65 6
imp 58 66
all 67
all 68
s 18
+ 70 2
= 71 10
imp 72 6
all 73
imp 74 6
imp 75 6
imp 47 76
all 77
all 78
= 18 2
imp 80 6
imp 47 81
all 82
all 83
= 11 18
imp 85 6
all 86
imp 87 6
imp 88 76
imp 76 88
imp 90 6
imp 89 91
imp 92 6
all 93
all 94
imp 95 6
imp 84 96
imp 97 6
imp 98 6
imp 79 99
imp 100 6
imp 101 6
imp 69 102
imp 103 6
imp 104 6
imp 53 105
imp 106 6
imp 107 6
imp 40 108
imp 109 6"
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
= 8 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 2 5
imp 49 44
all 50
imp 51 44
all 52
= 8 6
imp 54 44
all 55
imp 56 44
all 57
= 5 1
= 25 5
imp 60 44
all 61
imp 62 44
imp 59 63
all 64
all 65
v n3
+ 67 1
= 68 17
imp 69 44
all 70
imp 71 44
= 68 5
imp 73 44
all 74
imp 75 44
imp 63 76
imp 72 77
all 78
all 79
all 80
v n4
+ 82 1
= 83 67
imp 84 44
all 85
imp 86 44
+ 82 17
+ 88 1
+ 67 5
= 89 90
imp 91 44
all 92
imp 93 44
imp 63 94
imp 87 95
all 96
all 97
all 98
all 99
s 17
+ 101 1
= 102 6
imp 103 44
all 104
imp 105 44
imp 63 106
all 107
all 108
= 7 5
imp 110 44
all 111
imp 112 44
imp 113 44
all 114
= 102 5
imp 116 44
all 117
imp 118 44
imp 59 44
imp 119 120
all 121
all 122
= 1 0
imp 124 44
s 1
= 5 126
imp 127 44
all 128
imp 129 44
imp 125 130
all 131
imp 63 44
= 8 17
imp 134 44
all 135
imp 136 44
imp 133 137
all 138
all 139
imp 120 119
imp 63 141
all 142
all 143
s 82
+ 145 1
= 146 67
imp 147 44
all 148
imp 149 44
s 0
= 25 151
imp 152 44
all 153
imp 154 44
= 8 151
imp 156 44
all 157
imp 158 44
+ 82 82
+ 160 17
s 161
+ 162 1
+ 67 67
+ 164 5
= 163 165
imp 166 44
all 167
imp 168 44
imp 159 169
imp 155 170
imp 150 171
all 172
all 173
all 174
all 175
s 88
+ 177 1
= 178 90
imp 179 44
all 180
imp 181 44
imp 63 182
imp 150 183
all 184
all 185
all 186
all 187
= 67 17
imp 119 169
imp 189 190
all 191
all 192
all 193
all 194
+ 151 1
= 196 17
imp 197 44
all 198
imp 199 44
s 151
+ 201 1
+ 17 17
+ 203 5
= 202 204
imp 205 44
all 206
imp 207 44
imp 200 208
all 209
all 210
= 7 17
imp 212 44
all 213
imp 214 44
imp 215 44
imp 119 216
all 217
all 218
imp 133 215
all 220
all 221
imp 119 44
imp 223 137
all 224
all 225
imp 63 216
imp 216 63
imp 228 44
imp 227 229
imp 230 44
all 231
all 232
imp 233 44
imp 123 234
imp 235 44
imp 236 44
imp 219 237
imp 238 44
imp 239 44
imp 211 240
imp 241 44
imp 242 44
imp 195 243
imp 244 44
hyp
mp 176 246 246
mp 195 246 246
mp 211 246 246
mp 219 246 246
mp 123 246 246
mp 233 251 246
intro 252
mp 236 250 253
intro 254
mp 239 249 255
intro 256
mp 242 248 257
intro 258
mp 245 247 259
intro 260
intro 261
spec 114 1 246
= 102 67
imp 264 44
all 265
imp 266 44
imp 76 119
imp 267 268
s 67
+ 270 1
= 271 17
imp 272 44
all 273
imp 274 44
= 271 5
imp 276 44
all 277
imp 278 44
imp 63 279
imp 275 280
all 281
spec 80 126 246
spec 282 5 283
spec 269 1 284
mp 215 285 246
mp 63 286 246
mp 113 263 287
intro 288
intro 289
mp 227 246 290
spec 225 1 246
spec 224 5 292
mp 216 293 246
intro 294
mp 228 291 295
intro 296
gen 297
gen 298
mp 233 262 299
intro 300
imp 137 44
spec 221 1 246
spec 220 5 303
mp 302 304 246
mp 119 246 305
intro 306
dne 307
intro 308
gen 309
gen 310
mp 226 301 311
intro 312
= 1 5
imp 314 44
spec 143 1 246
spec 142 5 316
imp 76 44
= 8 67
imp 319 44
all 320
imp 321 44
imp 318 322
spec 139 5 246
spec 323 1 324
mp 133 325 246
mp 137 317 326
= 17 1
imp 328 76
spec 65 5 246
spec 329 1 330
refl 1
law 332
subst 314 1 5 246 333
mp 59 331 334
mp 63 246 335
intro 336
mp 315 327 337
intro 338
gen 339
gen 340
mp 222 313 341
intro 342
imp 328 44
imp 279 344
spec 122 5 246
spec 345 1 346
mp 119 347 246
intro 348
gen 349
gen 350
mp 123 343 351
intro 352
= 102 17
imp 354 44
all 355
imp 356 44
spec 114 5 246
= 146 17
imp 359 44
all 360
imp 361 44
= 146 5
imp 363 44
all 364
imp 365 44
imp 63 366
imp 362 367
all 368
spec 80 6 246
spec 369 1 370
spec 281 5 371
mp 119 372 246
= 25 101
imp 374 44
all 375
imp 376 44
imp 119 63
imp 377 378
spec 80 1 246
spec 79 126 380
spec 379 5 381
spec 57 1 246
mp 57 382 383
mp 215 384 246
mp 137 373 385
mp 357 358 386
intro 387
intro 388
gen 389
gen 390
mp 219 353 391
intro 392
+ 203 1
= 394 204
imp 395 44
all 396
imp 397 44
= 202 203
imp 399 44
all 400
imp 401 44
= 202 164
imp 403 44
all 404
imp 405 44
+ 164 1
= 407 5
imp 408 44
all 409
imp 410 44
= 202 5
imp 412 44
all 413
imp 414 44
imp 411 415
imp 406 416
+ 5 5
+ 418 1
= 202 17
imp 420 44
all 421
imp 422 44
imp 63 415
imp 423 424
all 425
spec 80 201 246
spec 426 418 427
spec 417 419 428
+ 151 151
+ 430 1
= 431 203
imp 432 44
all 433
imp 434 44
= 202 430
imp 436 44
all 437
imp 438 44
= 431 5
imp 440 44
all 441
imp 442 44
imp 443 415
imp 439 444
spec 426 430 427
spec 445 418 446
= 201 430
= 201 1
imp 449 415
spec 65 201 246
spec 450 430 451
= 1 430
= 430 1
+ 151 0
s 455
= 456 126
add0 151
law 458
refl 456
law 460
subst 457 455 151 459 461
addS 151 0
law 463
subst 454 456 201 462 464
refl 430
law 466
subst 453 430 201 465 467
mp 448 452 468
mp 439 447 469
= 394 203
imp 471 44
all 472
imp 473 44
= 431 164
imp 475 44
all 476
imp 477 44
imp 411 443
imp 478 479
= 431 17
imp 481 44
all 482
imp 483 44
imp 63 443
imp 484 485
all 486
spec 80 430 246
spec 487 418 488
spec 480 418 489
= 196 67
imp 491 44
all 492
imp 493 44
= 196 5
imp 495 44
all 496
imp 497 44
= 431 90
imp 499 44
all 500
imp 501 44
imp 498 502
imp 494 503
= 196 82
imp 505 44
all 506
imp 507 44
+ 151 17
+ 509 1
+ 82 5
= 510 511
imp 512 44
all 513
imp 514 44
imp 63 515
imp 508 516
all 517
= 510 90
imp 519 44
all 520
imp 521 44
imp 63 522
imp 494 523
all 524
all 525
spec 99 151 246
spec 526 5 527
spec 518 151 528
spec 504 5 529
mp 200 530 246
mp 200 531 246
mp 435 490 532
= 418 418
= 203 1
imp 535 411
spec 65 418 246
spec 536 418 537
refl 418
law 539
mp 534 538 540
mp 474 533 541
mp 435 470 542
mp 402 429 543
= 419 419
spec 396 1 246
refl 419
law 547
mp 545 546 548
intro 549
mp 398 544 550
intro 551
gen 552
gen 553
mp 211 393 554
intro 555
v n5
+ 557 557
+ 558 67
s 559
+ 560 1
+ 418 17
= 561 562
imp 563 44
all 564
imp 565 44
+ 558 17
= 7 567
imp 568 44
all 569
imp 570 44
+ 5 164
= 1 161
= 161 1
+ 5 67
+ 67 575
+ 82 25
+ 17 83
= 577 578
+ 557 8
+ 557 1
+ 5 581
= 580 582
all 583
spec 29 67 246
spec 584 5 585
spec 579 67 586
+ 67 90
+ 82 88
= 589 83
+ 1 82
= 83 591
spec 15 67 246
spec 592 5 593
refl 588
law 595
subst 590 90 575 594 596
+ 160 1
+ 82 83
= 598 599
+ 557 5
+ 601 1
= 602 580
all 603
spec 23 67 246
spec 604 67 605
spec 600 5 606
subst 574 588 576 597 607
subst 574 576 572 587 608
refl 165
law 610
subst 573 165 572 609 611
+ 67 558
s 613
+ 614 1
= 615 5
imp 616 44
all 617
imp 618 44
+ 1 164
+ 160 5
= 1 621
= 621 1
+ 1 67
+ 67 624
+ 82 8
+ 5 83
= 626 627
spec 584 1 585
spec 628 67 629
+ 67 68
+ 82 511
= 632 83
spec 592 1 593
refl 631
law 635
subst 633 68 624 634 636
spec 600 1 606
subst 623 631 625 637 638
subst 623 625 620 630 639
refl 407
law 641
subst 622 407 620 640 642
= 598 160
imp 644 44
all 645
imp 646 44
+ 558 1
= 648 5
imp 649 44
all 650
imp 651 44
= 615 18
imp 653 44
all 654
imp 655 44
imp 652 656
imp 275 657
s 557
+ 659 1
= 660 67
imp 661 44
all 662
imp 663 44
+ 557 17
s 665
+ 666 1
= 667 90
imp 668 44
all 669
imp 670 44
imp 63 671
imp 664 672
all 673
all 674
spec 187 5 246
spec 675 1 676
spec 185 164 677
spec 658 164 678
mp 119 679 246
spec 47 164 246
mp 647 680 681
subst 619 620 407 643 682
subst 571 572 165 612 683
subst 566 67 17 246 684
intro 685
intro 686
gen 687
gen 688
gen 689
gen 690
mp 195 556 691
intro 692
+ 145 17
+ 694 1
= 695 90
imp 696 44
all 697
imp 698 44
= 178 694
imp 700 44
all 701
imp 702 44
+ 557 67
s 704
+ 705 1
+ 659 67
= 706 707
imp 708 44
all 709
imp 710 44
+ 707 1
= 712 5
imp 713 44
all 714
imp 715 44
= 706 5
imp 717 44
all 718
imp 719 44
imp 716 720
imp 711 721
v n6
+ 723 82
s 724
+ 725 1
= 726 17
imp 727 44
all 728
imp 729 44
= 726 5
imp 731 44
all 732
imp 733 44
imp 63 734
imp 730 735
all 736
+ 270 5
s 90
spec 80 739 246
spec 737 738 740
spec 722 25 741
= 739 738
= 177 1
imp 744 720
spec 65 739 246
spec 745 738 746
= 1 694
s 83
= 146 749
spec 11 67 246
spec 750 5 751
refl 738
law 753
subst 748 738 739 752 754
mp 743 747 755
mp 703 742 756
= 660 82
imp 758 44
all 759
imp 760 44
= 712 511
imp 762 44
all 763
imp 764 44
imp 76 765
imp 761 766
s 723
+ 768 1
= 769 557
imp 770 44
all 771
imp 772 44
+ 768 17
+ 774 1
= 775 601
imp 776 44
all 777
imp 778 44
imp 63 779
imp 773 780
all 781
v n7
s 783
+ 784 1
= 785 67
imp 786 44
all 787
imp 788 44
+ 784 17
+ 790 1
= 791 90
imp 792 44
all 793
imp 794 44
imp 63 795
imp 789 796
all 797
all 798
spec 99 270 246
spec 799 17 800
spec 782 5 801
spec 767 1 802
mp 150 803 246
mp 63 804 246
mp 699 757 805
intro 806
intro 807
gen 808
gen 809
gen 810
gen 811
mp 188 693 812
intro 813
+ 145 145
+ 815 1
= 816 165
imp 817 44
all 818
imp 819 44
= 163 815
imp 821 44
all 822
imp 823 44
+ 659 659
= 561 825
imp 826 44
all 827
imp 828 44
+ 825 1
= 830 5
imp 831 44
all 832
imp 833 44
= 561 5
imp 835 44
all 836
imp 837 44
imp 834 838
imp 829 839
+ 723 723
+ 841 82
s 842
+ 843 1
= 844 17
imp 845 44
all 846
imp 847 44
= 844 5
imp 849 44
all 850
imp 851 44
imp 63 852
imp 848 853
all 854
+ 270 270
s 165
spec 80 857 246
spec 855 856 858
spec 840 394 859
+ 160 101
+ 861 1
= 862 815
imp 863 44
all 864
imp 865 44
= 163 861
imp 867 44
all 868
imp 869 44
+ 558 270
= 561 871
imp 872 44
all 873
imp 874 44
+ 871 1
= 876 5
imp 877 44
all 878
imp 879 44
imp 880 838
imp 875 881
+ 164 6
spec 855 883 858
spec 882 856 884
= 857 883
= 162 1
imp 887 838
spec 65 857 246
spec 888 883 889
+ 151 572
= 1 861
= 861 1
+ 151 5
+ 164 894
+ 160 509
= 896 1
+ 151 575
+ 67 898
+ 17 82
+ 151 900
+ 82 901
= 902 1
+ 151 576
+ 82 900
+ 151 905
= 906 196
refl 904
law 908
subst 907 576 572 587 909
+ 82 196
+ 151 83
= 911 912
spec 584 151 585
spec 913 575 914
subst 903 904 891 910 915
+ 67 894
+ 67 917
+ 82 509
+ 82 919
= 920 83
= 919 1
+ 151 90
+ 151 88
= 924 196
refl 923
law 926
subst 925 90 575 594 927
spec 913 5 914
subst 922 923 898 928 929
refl 918
law 931
subst 921 917 898 930 932
spec 600 894 606
subst 897 918 899 933 934
subst 897 899 891 916 935
= 861 598
= 101 1
+ 5 151
= 25 37
spec 15 5 246
spec 940 151 941
+ 17 151
= 1 943
= 943 1
+ 5 0
s 946
+ 17 0
s 948
= 949 126
add0 5
law 951
refl 947
law 953
subst 950 946 5 952 954
addS 5 0
law 956
subst 945 947 6 955 957
refl 939
law 959
subst 944 939 6 958 960
subst 938 939 894 942 961
refl 883
law 963
subst 937 6 894 962 964
subst 893 895 891 936 965
subst 892 883 891 966 964
+ 572 151
+ 17 160
+ 969 151
= 970 1
+ 151 164
+ 5 972
+ 17 196
+ 151 25
= 974 975
+ 67 8
+ 5 68
= 977 978
all 979
spec 29 5 246
spec 980 151 981
spec 976 164 982
+ 164 151
+ 5 984
+ 160 151
+ 17 986
= 987 25
= 986 1
+ 151 67
+ 67 990
spec 913 67 914
+ 67 151
+ 67 993
+ 82 151
+ 82 995
= 996 83
spec 592 151 593
refl 994
law 999
subst 997 993 990 998 1000
spec 600 151 606
subst 989 994 991 1001 1002
subst 989 991 972 992 1003
refl 985
law 1005
subst 988 984 972 1004 1006
+ 969 1
+ 17 598
= 1008 1009
+ 90 1
= 1011 977
all 1012
spec 23 5 246
spec 1013 164 1014
spec 1010 151 1015
subst 971 985 973 1007 1016
subst 971 973 891 983 1017
s 572
= 1 970
+ 572 0
s 1021
+ 969 0
s 1023
= 1024 126
add0 572
law 1026
refl 1022
law 1028
subst 1025 1021 572 1027 1029
addS 572 0
law 1031
subst 971 1022 1019 1030 1032
refl 968
law 1034
subst 1020 968 1019 1033 1035
= 162 126
refl 857
law 1038
subst 1037 165 572 609 1039
subst 887 1019 968 1036 1040
subst 887 968 891 1018 1041
subst 887 891 883 967 1042
mp 886 890 1043
mp 870 885 1044
+ 160 201
+ 1046 1
= 1047 815
imp 1048 44
all 1049
imp 1050 44
= 862 1046
imp 1052 44
all 1053
imp 1054 44
+ 558 201
= 876 1056
imp 1057 44
all 1058
imp 1059 44
+ 1056 1
= 1061 5
imp 1062 44
all 1063
imp 1064 44
imp 1065 880
imp 1060 1066
+ 841 145
+ 1068 1
= 1069 17
imp 1070 44
all 1071
imp 1072 44
= 1069 5
imp 1074 44
all 1075
imp 1076 44
imp 63 1077
imp 1073 1078
all 1079
+ 164 201
spec 80 883 246
spec 1080 1081 1082
spec 1067 856 1083
= 102 201
imp 1085 44
all 1086
imp 1087 44
= 648 558
imp 1089 44
all 1090
imp 1091 44
+ 558 5
= 876 1093
imp 1094 44
all 1095
imp 1096 44
imp 279 1097
imp 1092 1098
+ 841 1
= 1100 841
imp 1101 44
all 1102
imp 1103 44
+ 841 17
+ 1105 1
+ 841 5
= 1106 1107
imp 1108 44
all 1109
imp 1110 44
imp 63 1111
imp 1104 1112
all 1113
+ 783 783
+ 1115 1
= 1116 67
imp 1117 44
all 1118
imp 1119 44
+ 1115 17
+ 1121 1
= 1122 90
imp 1123 44
all 1124
imp 1125 44
imp 63 1126
imp 1120 1127
all 1128
all 1129
spec 99 164 246
spec 1130 164 1131
spec 1114 6 1132
spec 1099 201 1133
mp 647 1134 681
= 271 6
imp 1136 44
all 1137
imp 1138 44
imp 76 1139
spec 108 5 246
spec 1140 151 1141
mp 155 1142 246
mp 1088 1135 1143
mp 1055 1084 1144
= 1081 856
= 1046 1
imp 1147 1065
spec 65 1081 246
spec 1148 856 1149
+ 151 972
= 1 815
= 815 1
+ 990 990
+ 151 82
+ 1155 1155
= 1156 1
+ 151 991
+ 82 1155
+ 151 1159
= 1160 196
refl 1158
law 1162
subst 1161 991 972 992 1163
+ 1155 1
= 1165 912
+ 894 1
+ 151 8
= 1167 1168
all 1169
spec 23 151 246
spec 1170 67 1171
spec 1166 990 1172
subst 1157 1158 1151 1164 1173
+ 990 270
+ 1155 145
= 1176 1165
= 145 1
= 1 995
= 995 1
+ 67 0
s 1181
+ 82 0
s 1183
= 1184 126
add0 67
law 1186
refl 1182
law 1188
subst 1185 1181 67 1187 1189
addS 67 0
law 1191
subst 1180 1182 270 1190 1192
refl 993
law 1194
subst 1179 993 270 1193 1195
subst 1178 993 990 998 1196
refl 1175
law 1198
subst 1177 270 990 1197 1199
+ 1 145
= 815 1201
refl 856
law 1203
subst 1202 270 990 1197 1204
subst 1153 1175 1154 1200 1205
subst 1153 1154 1151 1174 1206
subst 1152 856 1151 1207 1204
+ 164 430
+ 160 430
= 1210 1
+ 151 990
+ 67 1212
+ 151 1155
+ 82 1214
= 1215 1
spec 913 990 914
subst 1216 1158 1151 1164 1217
+ 67 430
+ 67 1219
+ 82 430
+ 82 1221
= 1222 83
= 1221 1
+ 151 993
+ 151 995
= 1226 196
refl 1225
law 1228
subst 1227 993 990 998 1229
spec 913 151 914
subst 1224 1225 1212 1230 1231
refl 1220
law 1233
subst 1223 1219 1212 1232 1234
spec 600 430 606
subst 1211 1220 1213 1235 1236
subst 1211 1213 1151 1218 1237
= 1046 598
refl 1081
law 1240
subst 1239 201 430 468 1241
subst 1147 1209 1151 1238 1242
subst 1147 1151 856 1208 1243
mp 1146 1150 1244
mp 1051 1145 1245
mp 866 1045 1246
mp 824 860 1247
= 407 165
imp 1249 44
all 1250
imp 1251 44
= 816 164
imp 1253 44
all 1254
imp 1255 44
= 830 160
imp 1257 44
all 1258
imp 1259 44
= 598 5
imp 1261 44
all 1262
imp 1263 44
imp 1264 834
imp 1260 1265
+ 768 768
+ 1267 1
= 1268 17
imp 1269 44
all 1270
imp 1271 44
= 1268 5
imp 1273 44
all 1274
imp 1275 44
imp 63 1276
imp 1272 1277
all 1278
spec 80 856 246
spec 1279 203 1280
spec 1266 394 1281
= 660 5
imp 1283 44
all 1284
imp 1285 44
= 830 511
imp 1287 44
all 1288
imp 1289 44
imp 1286 1290
imp 761 1291
spec 782 270 801
spec 1292 17 1293
mp 150 1294 246
mp 150 1295 246
mp 1256 1282 1296
= 394 394
spec 1250 1 246
refl 394
law 1300
mp 1298 1299 1301
intro 1302
mp 1252 1297 1303
mp 820 1248 1304
intro 1305
intro 1306
intro 1307
gen 1308
gen 1309
gen 1310
gen 1311
mp 176 814 1312
intro 1313
spec 131 1 246
mp 125 1315 246
spec 148 1 246
+ 145 5
= 1318 1
= 1 67
= 1 88
refl 90
law 1322
subst 1321 90 17 246 1323
refl 17
law 1325
subst 1320 17 90 1324 1326
= 1318 83
= 1 17
refl 5
law 1330
subst 1329 5 126 246 1331
+ 151 624
+ 67 126
+ 82 6
= 1 1335
= 1335 1
+ 67 196
+ 82 894
= 1339 1
+ 151 68
+ 151 511
= 1342 196
refl 1341
law 1344
subst 1343 68 624 634 1345
spec 913 1 914
subst 1340 1341 1333 1346 1347
= 1335 83
= 6 1
+ 1 151
spec 15 1 246
spec 14 151 1352
= 1 939
= 939 1
+ 1 0
s 1356
= 947 126
add0 1
law 1359
refl 1357
law 1361
subst 1358 1356 1 1360 1362
addS 1 0
law 1364
subst 1355 1357 126 1363 1365
refl 1351
law 1367
subst 1354 1351 126 1366 1368
subst 1350 1351 196 1353 1369
refl 1334
law 1371
subst 1349 126 196 1370 1372
subst 1337 1338 1333 1348 1373
subst 1336 1334 1333 1374 1372
+ 990 1
+ 1155 5
= 1377 1
spec 1166 1 1172
subst 1378 1341 1333 1346 1379
= 1318 13
refl 271
law 1382
subst 1381 270 990 1197 1383
subst 1319 1376 1333 1380 1384
subst 1319 1333 1334 1375 1385
subst 1328 126 5 1332 1386
subst 1319 90 17 1327 1387
mp 272 1317 1388
intro 1389
mp 150 246 1390
intro 1391
gen 1392
mp 129 1316 1393
intro 1394
dne 1395
mp 275 246 1396
intro 1397
= 67 1
= 67 68
subst 314 1 0 246 333
= 1 1181
add0 17
law 1403
refl 948
law 1405
subst 1402 948 17 1404 1406
subst 1400 0 1 1401 1407
subst 1399 25 5 246 1408
mp 32 246 1409
intro 1410
dne 1411
mp 275 246 1412
intro 1413
mp 125 1398 1414
intro 1415
dne 1416
mp 275 246 1417
intro 1418
gen 1419
mp 62 246 1420
intro 1421
dne 1422
intro 1423
intro 1424
gen 1425
gen 1426
mp 144 1314 1427
intro 1428
= 8 101
imp 1430 44
all 1431
imp 1432 44
imp 223 1433
all 1434
imp 139 1435
all 1436
imp 52 44
= 8 0
imp 1439 44
all 1440
imp 1441 44
imp 1438 1442
all 1443
ind 139
spec 52 1 246
mp 52 246 1446
intro 1447
dne 1448
intro 1449
gen 1450
mp 1444 1445 1451
= 25 270
imp 1453 44
all 1454
imp 1455 44
= 8 145
imp 1457 44
all 1458
imp 1459 44
spec 108 1 246
spec 107 17 1461
= 83 5
imp 1463 44
all 1464
imp 1465 44
imp 1466 44
= 8 82
imp 1468 44
all 1469
imp 1470 44
imp 1467 1471
spec 1472 1 246
= 146 6
imp 1474 44
all 1475
imp 1476 44
imp 1466 1477
spec 108 17 246
spec 1478 1 1479
mp 76 1480 246
subst 366 126 5 1332 1481
mp 275 246 1482
intro 1483
mp 318 1473 1484
mp 322 1462 1485
subst 1460 126 5 1332 1486
mp 1456 246 1487
intro 1488
gen 1489
mp 129 1316 1490
intro 1491
dne 1492
mp 1433 246 1493
intro 1494
= 8 270
imp 1496 44
all 1497
imp 1498 44
spec 52 6 246
subst 1499 0 1 1401 1500
mp 1433 246 1501
intro 1502
mp 125 1495 1503
intro 1504
dne 1505
intro 1506
gen 1507
intro 1508
gen 1509
mp 1437 1452 1510
mp 140 1429 1511
intro 1512
= 126 0
imp 1514 44
= 6 126
imp 1516 44
all 1517
imp 1518 44
imp 1515 1519
imp 131 1520
all 1521
= 0 0
imp 1523 44
= 0 126
imp 1525 44
all 1526
imp 1527 44
imp 1524 1528
ind 131
refl 0
law 1531
mp 1523 246 1532
intro 1533
dne 1534
intro 1535
mp 1529 1530 1536
= 126 126
spec 1517 1 246
refl 126
law 1540
mp 1538 1539 1541
intro 1542
intro 1543
intro 1544
gen 1545
mp 1522 1537 1546
mp 132 1513 1547
intro 1548
spec 65 1 246
spec 64 5 1550
subst 1329 5 1 246 1331
mp 314 1551 1552
mp 137 373 1553
mp 357 358 1554
intro 1555
intro 1556
gen 1557
gen 1558
mp 123 1549 1559
intro 1560
nz 1
law 1562
+ 5 126
= 1564 946
+ 1 6
= 1566 1356
= 6 0
imp 1567 1568
+ 1 101
= 1570 13
= 101 5
imp 1571 1572
all 1573
spec 41 126 246
spec 1574 0 1575
spec 1569 5 1576
+ 17 6
= 1578 1
+ 101 5
= 1580 1
= 1 948
refl 946
law 1583
subst 1582 946 5 952 1584
subst 1581 5 946 1585 246
+ 151 13
= 1 1580
+ 509 5
= 1589 1
+ 151 18
= 1591 196
spec 940 1 941
refl 1168
law 1594
subst 1592 8 13 1593 1595
= 510 975
spec 1170 5 1171
spec 1597 1 1598
subst 1590 1168 1587 1596 1599
= 1580 13
refl 7
law 1602
subst 1601 6 894 962 1603
subst 1581 1167 1587 1600 1604
subst 1588 7 1587 1605 1603
+ 5 196
+ 17 894
= 1608 1
spec 976 1 982
subst 1609 1168 1587 1596 1610
= 1578 25
refl 1564
law 1613
subst 1612 126 196 1370 1614
subst 1579 1607 1587 1611 1615
subst 1579 1587 7 1606 1616
subst 1579 7 946 1586 1617
mp 1565 1577 1618
mp 1514 1563 1619
mp 44 246 1620
intro 1621
gen 1622
mp 112 246 1623
intro 1624
dne 1625
intro 1626
gen 1627
mp 115 1561 1628
intro 1629
= 271 101
imp 1631 44
all 1632
imp 1633 44
spec 1632 1 246
= 738 126
= 1 90
refl 25
law 1638
subst 1637 25 5 246 1639
subst 1329 5 25 1640 1331
= 738 1
+ 151 37
s 25
= 1 739
= 739 1
+ 37 151
+ 575 151
= 1648 1
+ 1 509
= 1607 1168
spec 29 1 246
spec 28 151 1652
spec 1651 17 1653
+ 1 943
+ 5 993
= 1656 8
= 68 624
spec 15 17 246
spec 1658 151 1659
refl 1655
law 1661
subst 1657 943 509 1660 1662
+ 575 1
= 1664 978
spec 23 1 246
spec 22 17 1666
spec 1665 151 1667
subst 1649 1655 1650 1663 1668
subst 1649 1650 1643 1654 1669
s 37
= 1 1648
+ 37 0
s 1673
+ 575 0
s 1675
= 1676 126
add0 37
law 1678
refl 1674
law 1680
subst 1677 1673 37 1679 1681
addS 37 0
law 1683
subst 1649 1674 1671 1682 1684
refl 1647
law 1686
subst 1672 1647 1671 1685 1687
= 739 126
spec 1658 1 1659
refl 1644
law 1691
subst 1689 25 37 1690 1692
subst 1646 1671 1647 1688 1693
subst 1646 1647 1643 1670 1694
subst 1645 1644 1643 1695 1692
+ 990 5
= 1697 1
= 923 196
refl 975
law 1700
subst 1699 25 37 1690 1701
= 1376 1341
spec 1170 17 1171
spec 1703 1 1704
subst 1698 975 1643 1702 1705
= 738 13
= 270 1
= 1 993
= 993 1
= 1182 126
refl 949
law 1712
subst 1711 948 17 1404 1713
addS 17 0
law 1715
subst 1710 949 101 1714 1716
refl 943
law 1718
subst 1709 943 101 1717 1719
subst 1708 943 509 1660 1720
refl 102
law 1722
subst 1707 101 509 1721 1723
subst 1642 510 1643 1706 1724
subst 1642 1643 1644 1696 1725
subst 1636 25 5 1641 1726
mp 103 1635 1727
intro 1728
mp 1634 246 1729
intro 1730
gen 1731
mp 62 246 1732
intro 1733
dne 1734
intro 1735
gen 1736
gen 1737
mp 109 1630 1738
intro 1739
+ 704 1
= 1741 88
imp 1742 44
all 1743
imp 1744 44
+ 724 1
= 1746 704
imp 1747 44
all 1748
imp 1749 44
+ 704 8
= 1751 88
spec 1748 8 246
+ 724 18
= 1754 624
= 1 557
+ 723 17
= 1 1757
refl 601
law 1759
subst 1758 601 82 246 1760
refl 82
law 1762
subst 1756 82 601 1761 1763
+ 1757 1
= 1754 1765
= 1 511
refl 68
law 1768
subst 1767 68 17 246 1769
subst 1320 17 68 1770 1326
= 1754 1
+ 67 557
+ 5 1773
+ 1 1774
+ 601 68
+ 1757 511
= 1 1777
= 1777 1
+ 5 557
+ 1780 624
+ 17 723
+ 5 82
+ 1782 1783
= 1784 1
+ 1 1773
+ 5 1786
spec 980 1 981
spec 27 1773 1788
+ 557 624
+ 5 1790
+ 723 1783
+ 17 1792
= 1793 25
= 1792 1
+ 1 704
+ 5 724
= 1797 8
+ 723 1
+ 1 723
= 1799 1800
spec 15 557 246
spec 1801 67 1802
refl 1796
law 1804
subst 1798 704 1773 1803 1805
+ 723 8
+ 5 1799
= 1807 1808
+ 783 8
+ 783 1
+ 5 1811
= 1810 1812
all 1813
spec 29 557 246
spec 1814 1 1815
spec 1809 67 1816
subst 1795 1796 1786 1806 1817
refl 1791
law 1819
subst 1794 1790 1786 1818 1820
+ 1782 1
+ 17 1799
= 1822 1823
spec 1013 557 1014
spec 1824 624 1825
subst 1785 1791 1787 1821 1826
subst 1785 1787 1775 1789 1827
+ 1780 68
+ 1782 511
= 1830 1822
refl 1829
law 1832
subst 1831 68 624 634 1833
+ 1 511
= 1777 1835
spec 1801 5 1802
refl 1776
law 1838
subst 1836 601 1780 1837 1839
subst 1779 1829 1781 1834 1840
subst 1779 1781 1775 1828 1841
subst 1778 1776 1775 1842 1839
+ 1773 13
+ 82 723
+ 5 17
+ 1845 1846
= 1847 1
+ 1 1780
+ 67 1849
+ 5 1782
+ 82 1851
= 1852 1
+ 67 1780
+ 1 1854
+ 82 1782
+ 5 1856
= 1857 8
spec 579 557 586
refl 1855
law 1860
subst 1858 1854 1774 1859 1861
spec 628 1780 629
subst 1853 1855 1775 1862 1863
+ 557 13
+ 67 1865
+ 723 1846
+ 82 1867
= 1868 83
= 1867 1
+ 1 601
+ 5 1757
= 1872 8
refl 1871
law 1874
subst 1873 601 1780 1837 1875
spec 1809 5 1816
subst 1870 1871 1849 1876 1877
refl 1866
law 1879
subst 1869 1865 1849 1878 1880
+ 1845 1
+ 82 1799
= 1882 1883
spec 604 557 605
spec 1884 13 1885
subst 1848 1866 1850 1881 1886
subst 1848 1850 1775 1864 1887
+ 1773 8
+ 1845 18
= 1890 1882
refl 1889
law 1892
subst 1891 8 13 1593 1893
+ 1 18
= 1754 1895
refl 1751
law 1897
subst 1896 704 1773 1803 1898
subst 1772 1889 1844 1894 1899
subst 1772 1844 1775 1888 1900
subst 1772 1775 1776 1843 1901
subst 1766 68 17 1771 1902
subst 1755 601 82 1764 1903
mp 1752 1753 1904
intro 1905
mp 1750 246 1906
intro 1907
gen 1908
mp 71 246 1909
intro 1910
dne 1911
mp 1745 246 1912
intro 1913
gen 1914
mp 86 246 1915
intro 1916
dne 1917
intro 1918
intro 1919
gen 1920
gen 1921
gen 1922
gen 1923
mp 100 1740 1924
intro 1925
= 83 17
imp 1927 44
all 1928
imp 1929 44
= 581 67
imp 1931 44
all 1932
imp 1933 44
= 626 17
spec 1932 8 246
+ 557 18
= 1937 1
= 1937 13
= 1 82
= 1 665
refl 511
law 1942
subst 1941 511 67 246 1943
refl 67
law 1945
subst 1940 67 511 1944 1946
+ 1 1783
+ 511 1
+ 665 5
= 1 1950
= 1950 1
+ 1783 1
+ 17 557
+ 1954 5
= 1955 1
+ 5 591
spec 27 82 1788
+ 17 601
= 1959 25
+ 1 557
= 581 1961
spec 15 82 246
spec 1962 1 1963
refl 627
law 1965
subst 1960 83 591 1964 1966
+ 1954 1
+ 17 581
= 1968 1969
spec 1013 82 1014
spec 1970 1 1971
subst 1956 627 1957 1967 1972
subst 1956 1957 1948 1958 1973
= 1950 13
spec 1962 5 1963
refl 1949
law 1977
subst 1975 511 1783 1976 1978
subst 1952 1953 1948 1974 1979
subst 1951 1949 1948 1980 1978
+ 82 13
+ 557 1846
= 1983 1
+ 5 665
= 1985 8
refl 1835
law 1987
subst 1986 511 1783 1976 1988
all 1809
spec 29 82 246
spec 1990 1 1991
spec 583 5 1992
subst 1984 1835 1948 1989 1993
= 1937 581
refl 626
law 1996
subst 1995 8 13 1593 1997
subst 1938 1982 1948 1994 1998
subst 1938 1948 1949 1981 1999
subst 1939 511 67 1947 2000
subst 1938 68 17 1771 2001
mp 1935 1936 2002
intro 2003
mp 1934 246 2004
intro 2005
gen 2006
mp 71 246 2007
intro 2008
dne 2009
mp 1930 246 2010
intro 2011
gen 2012
mp 71 246 2013
intro 2014
dne 2015
intro 2016
intro 2017
gen 2018
gen 2019
gen 2020
mp 81 1926 2021
intro 2022
= 946 1
spec 61 0 246
= 948 1
subst 2026 5 1 246 952
mp 2024 2025 2027
intro 2028
intro 2029
gen 2030
gen 2031
mp 66 2023 2032
intro 2033
= 1351 126
spec 55 151 246
= 1 6
subst 2037 126 196 1370 1541
subst 1355 196 126 2038 1353
mp 2035 2036 2039
intro 2040
gen 2041
mp 58 2034 2042
intro 2043
spec 50 1 246
spec 3 1 246
mp 3 2045 2046
intro 2047
gen 2048
mp 53 2044 2049
intro 2050
= 1356 1
spec 45 0 246
mp 2052 2053 1360
intro 2054
gen 2055
mp 48 2051 2056
intro 2057
= 68 25
imp 2059 189
= 83 8
= 82 5
imp 2061 2062
all 2063
spec 35 17 246
spec 2064 5 2065
spec 2060 1 2066
= 90 1
= 575 1
spec 14 5 1352
subst 2069 13 8 2070 246
subst 2068 37 8 2071 1690
mp 31 2067 2072
intro 2073
gen 2074
gen 2075
gen 2076
mp 42 2058 2077
intro 2078
+ 17 126
= 2080 1564
imp 2081 32
imp 33 2082
all 2083
= 946 1356
imp 2085 59
ind 33
subst 2026 1356 1 1360 246
subst 328 946 1 2088 1585
intro 2089
mp 2086 2087 2090
= 1644 9
inj 25 8
law 2093
+ 67 6
= 2095 1
addS 5 1
law 2097
subst 2096 1564 9 2098 246
= 1 2095
addS 17 1
law 2101
refl 2080
law 2103
subst 2100 2080 1644 2102 2104
subst 1646 2080 9 2099 2105
mp 2092 2094 2106
mp 31 246 2107
intro 2108
intro 2109
gen 2110
mp 2084 2091 2111
gen 2112
gen 2113
mp 36 2079 2114
intro 2115
+ 67 18
= 2117 1
+ 67 17
+ 2119 5
= 2120 1
+ 1846 1
+ 17 67
+ 2123 1
+ 17 68
= 2124 2125
spec 1013 17 1014
spec 2126 1 2127
= 2120 13
spec 1658 5 1659
refl 19
law 2131
subst 2129 18 1846 2130 2132
subst 2121 2122 26 2128 2133
= 1 2120
+ 2119 1
+ 67 25
= 2136 2137
= 1949 626
all 2139
spec 23 17 246
spec 2140 5 2141
spec 2138 1 2142
subst 2135 19 20 2143 2132
subst 2118 19 26 2134 2144
gen 2145
gen 2146
gen 2147
mp 30 2116 2148
intro 2149
+ 18 126
+ 17 1564
= 2151 2152
imp 21 2153
all 2154
+ 8 0
+ 5 1356
= 2156 2157
ind 21
+ 18 0
= 2160 1
= 18 25
= 1 946
refl 1356
law 2164
subst 2163 1356 1 1360 2165
refl 8
law 2167
subst 2162 1 1356 2166 2168
add0 8
law 2170
subst 2161 8 2157 2169 2171
mp 2158 2159 2172
+ 2119 6
= 2174 1
s 19
s 2120
= 2177 1
s 20
s 2117
= 2180 1
+ 17 9
s 18
+ 67 2183
= 2184 68
= 1 1578
subst 2186 1564 9 2098 1614
refl 2182
law 2188
subst 2185 9 1564 2187 2189
= 1 2184
addS 17 8
law 2192
subst 2191 2182 2179 2193 2189
subst 2181 2182 2152 2190 2194
= 2177 126
refl 2176
law 2197
subst 2196 19 20 246 2198
subst 2178 2179 2152 2195 2199
addS 18 1
law 2201
subst 2175 2176 2152 2200 2202
intro 2203
gen 2204
mp 2155 2173 2205
gen 2206
gen 2207
mp 24 2150 2208
intro 2209
+ 126 5
= 1564 2211
imp 14 2212
all 2213
= 1356 2
ind 14
+ 0 5
= 1 2217
refl 2
law 2219
subst 2218 2 1 2046 2220
subst 2024 1 2 2221 1360
mp 2215 2216 2222
= 2183 1
s 13
+ 6 17
= 1 2226
spec 11 1 246
spec 10 5 2228
refl 2211
law 2230
subst 2227 2211 2225 2229 2231
= 2183 126
refl 9
law 2234
subst 2233 8 13 246 2235
subst 2224 2225 2211 2232 2236
subst 1579 9 2211 2237 2098
intro 2238
gen 2239
mp 2214 2223 2240
gen 2241
mp 16 2210 2242
intro 2243
+ 6 126
s 1564
= 2245 2246
imp 10 2247
all 2248
+ 126 0
= 2250 1357
ind 10
+ 6 0
= 2253 1
subst 1516 1 1356 2166 1541
add0 126
law 2256
subst 2254 126 1357 2255 2257
mp 2251 2252 2258
+ 101 6
= 2260 1
s 7
s 1580
= 2263 1
s 9
s 2183
= 2266 126
refl 2265
law 2268
subst 2267 9 1564 2187 2269
= 2263 126
refl 2262
law 2272
subst 2271 7 9 246 2273
subst 2264 2265 2246 2270 2274
addS 6 1
law 2276
subst 2261 2262 2246 2275 2277
intro 2278
gen 2279
mp 2249 2259 2280
gen 2281
mp 12 2244 2282
intro 2283
+ 0 126
= 2285 126
imp 3 2286
all 2287
+ 0 0
= 2289 0
ind 3
add0 0
law 2292
mp 2290 2291 2293
+ 0 6
= 2295 1
s 2
s 2217
= 2298 126
refl 2297
law 2300
subst 2299 2 1 246 2301
addS 0 1
law 2303
subst 2296 2297 126 2302 2304
intro 2305
gen 2306
mp 2288 2294 2307
mp 4 2284 2308"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = (Nat.succ 0)) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = (Nat.succ 0)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ ((n0 + n0) + n2)) + n4) = ((n1 + n1) + n3)) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = n1) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ ((n0 + n0) + n2)) + n4) = ((n1 + n1) + n3)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = ((n0 + n0) + n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((n0 = n1) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False)) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((∃ n4 : Nat, ((n2 + n4) = (Nat.succ 0))) → ((∃ n4 : Nat, ((n3 + n4) = (Nat.succ 0))) → (∃ n4 : Nat, (((Nat.succ ((n0 + n0) + n2)) + n4) = ((n1 + n1) + n3)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = n1) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ ((n0 + n0) + n2)) + n4) = ((n1 + n1) + n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = ((n0 + n0) + n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → ((n0 = n1) → False)))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False)) ∧ (((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1))))))))))) :=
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
