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
  peanis_table% "v n7
v n4
+ 0 1
v n6
v n5
+ 3 4
= 2 5
+ 4 4
v n3
+ 7 8
v n0
+ 9 10
+ 1 1
v n2
+ 12 13
v n1
+ 14 15
= 11 16
+ 0 0
+ 18 8
+ 19 10
+ 3 3
+ 21 13
+ 22 15
= 20 23
imp 17 24
imp 6 25
all 26
all 27
all 28
all 29
all 30
all 31
all 32
all 33
+ 15 10
= 35 13
+ 13 10
= 37 8
bot
imp 38 39
all 40
imp 41 39
imp 42 36
+ 8 10
= 44 13
imp 45 39
all 46
imp 47 39
z
= 10 49
imp 48 50
imp 51 39
imp 43 52
imp 53 39
imp 36 54
all 55
all 56
all 57
= 37 15
+ 15 49
= 60 13
imp 42 61
= 49 49
imp 48 63
imp 64 39
imp 62 65
imp 66 39
imp 59 67
all 68
all 69
all 70
+ 15 15
* 13 72
+ 10 73
= 74 8
s 15
+ 76 10
= 77 8
imp 78 39
all 79
imp 80 39
+ 73 10
= 82 8
imp 83 39
imp 81 84
imp 85 39
imp 81 86
imp 75 87
all 88
all 89
all 90
all 91
+ 13 13
* 8 93
+ 15 94
= 95 1
s 13
+ 97 10
s 49
s 99
* 100 1
= 98 101
imp 102 39
all 103
imp 104 39
= 44 15
= 77 1
imp 107 39
all 108
imp 109 39
s 93
* 8 111
+ 112 10
= 113 1
imp 114 39
imp 110 115
imp 116 39
imp 106 117
imp 105 118
imp 96 119
all 120
all 121
all 122
all 123
all 124
= 98 1
imp 126 39
all 127
imp 128 39
* 8 13
+ 130 15
= 131 1
= 35 99
imp 133 39
all 134
imp 135 39
+ 12 10
+ 72 10
+ 138 94
= 137 139
+ 93 15
s 141
+ 142 10
= 143 101
imp 144 39
all 145
imp 146 39
imp 147 39
imp 140 148
imp 149 39
imp 136 150
imp 132 151
imp 129 152
all 153
all 154
all 155
all 156
all 157
+ 99 10
= 159 15
imp 160 39
all 161
imp 162 39
* 13 15
+ 164 10
= 165 8
imp 166 39
imp 81 167
imp 168 39
imp 169 39
all 170
imp 171 39
imp 172 39
all 173
imp 174 39
imp 163 175
all 176
all 177
s 8
+ 179 10
= 180 4
imp 181 39
all 182
imp 183 39
* 1 8
+ 185 13
= 186 4
imp 187 39
imp 184 188
imp 189 39
= 77 4
imp 191 39
all 192
imp 193 39
* 1 15
+ 195 10
= 196 4
imp 197 39
imp 194 198
imp 199 39
= 8 15
= 13 10
imp 202 39
imp 201 203
imp 204 39
imp 200 205
imp 190 206
all 207
all 208
all 209
all 210
all 211
all 212
+ 15 99
+ 10 99
= 214 215
= 15 10
imp 216 217
all 218
all 219
* 8 15
+ 13 221
* 8 10
+ 49 223
= 222 224
imp 225 39
all 226
imp 227 39
imp 228 39
all 229
imp 230 39
* 13 10
= 232 15
imp 233 39
all 234
imp 235 39
imp 231 236
imp 236 231
imp 238 39
imp 237 239
imp 240 39
all 241
all 242
imp 63 63
= 159 49
imp 245 39
all 246
imp 247 39
= 77 49
imp 249 39
all 250
imp 251 39
* 49 49
+ 253 10
= 254 15
imp 255 39
imp 252 256
imp 257 39
imp 258 39
all 259
imp 260 39
imp 248 261
imp 262 39
imp 244 263
imp 264 39
all 265
= 10 10
imp 63 267
* 49 10
+ 269 15
= 270 15
imp 271 39
all 272
imp 273 39
imp 274 39
imp 252 275
imp 276 39
imp 248 277
imp 278 39
imp 268 279
imp 280 39
all 281
= 159 13
imp 283 39
all 284
imp 285 39
imp 286 160
= 37 99
imp 288 39
all 289
imp 290 39
imp 291 50
imp 292 39
imp 287 293
imp 294 39
= 215 15
imp 286 296
imp 295 297
all 298
all 299
imp 300 39
imp 282 301
imp 302 39
imp 303 39
imp 266 304
imp 305 39
imp 306 39
imp 243 307
imp 308 39
imp 309 39
imp 220 310
imp 311 39
imp 312 39
imp 213 313
imp 314 39
imp 315 39
imp 178 316
imp 317 39
imp 318 39
imp 158 319
imp 320 39
imp 321 39
imp 125 322
imp 323 39
imp 324 39
imp 92 325
imp 326 39
imp 327 39
imp 71 328
imp 329 39
imp 330 39
imp 58 331
imp 332 39
imp 333 39
imp 34 334
imp 335 39"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
+ 129 1
= 153 18
imp 154 83
all 155
imp 156 83
imp 157 111
all 158
all 159
all 160
s 17
+ 162 1
= 163 6
imp 164 83
all 165
imp 166 83
imp 102 167
all 168
all 169
= 7 5
imp 171 83
all 172
imp 173 83
imp 174 83
all 175
= 163 5
imp 177 83
all 178
imp 179 83
imp 98 83
imp 180 181
all 182
all 183
= 1 0
imp 185 83
s 1
= 5 187
imp 188 83
all 189
imp 190 83
imp 186 191
all 192
imp 102 83
= 8 17
imp 195 83
all 196
imp 197 83
imp 194 198
all 199
all 200
imp 181 180
imp 102 202
all 203
all 204
imp 198 98
imp 102 206
all 207
all 208
v n7
+ 210 121
v n6
v n5
+ 212 213
= 211 214
+ 213 213
+ 216 106
+ 217 1
+ 121 121
+ 219 17
+ 220 5
= 218 221
+ 210 210
+ 223 106
+ 224 1
+ 212 212
+ 226 17
+ 227 5
= 225 228
imp 222 229
imp 215 230
all 231
all 232
all 233
all 234
all 235
all 236
all 237
all 238
= 8 0
imp 240 83
all 241
imp 242 83
imp 243 185
all 244
= 25 106
imp 246 83
all 247
imp 248 83
imp 249 195
imp 111 185
imp 251 83
imp 250 252
imp 253 83
imp 195 254
all 255
all 256
all 257
+ 5 0
= 259 17
imp 249 260
= 0 0
imp 111 262
imp 263 83
imp 261 264
imp 265 83
imp 99 266
all 267
all 268
all 269
+ 5 5
* 17 271
+ 1 272
= 273 106
= 7 106
imp 275 83
all 276
imp 277 83
+ 272 1
= 279 106
imp 280 83
imp 278 281
imp 282 83
imp 278 283
imp 274 284
all 285
all 286
all 287
all 288
s 129
+ 290 1
= 291 18
imp 292 83
all 293
imp 294 83
s 106
+ 296 1
= 297 17
imp 298 83
all 299
imp 300 83
imp 295 301
all 302
all 303
all 304
+ 17 17
* 106 306
+ 5 307
= 308 121
s 51
* 310 121
= 163 311
imp 312 83
all 313
imp 314 83
= 7 121
imp 316 83
all 317
imp 318 83
s 306
* 106 320
+ 321 1
= 322 121
imp 323 83
imp 319 324
imp 325 83
imp 112 326
imp 315 327
imp 309 328
all 329
all 330
all 331
all 332
all 333
= 163 121
imp 335 83
all 336
imp 337 83
* 106 17
+ 339 5
= 340 121
= 8 51
imp 342 83
all 343
imp 344 83
+ 219 1
+ 271 1
+ 347 307
= 346 348
+ 306 5
s 350
+ 351 1
= 352 311
imp 353 83
all 354
imp 355 83
imp 356 83
imp 349 357
imp 358 83
imp 345 359
imp 341 360
imp 338 361
all 362
all 363
all 364
all 365
all 366
+ 51 1
= 368 5
imp 369 83
all 370
imp 371 83
imp 372 191
all 373
= 368 6
imp 375 83
all 376
imp 377 83
all 378
= 7 296
imp 380 83
all 381
imp 382 83
* 296 1
+ 384 5
= 385 17
imp 386 83
all 387
imp 388 83
imp 389 83
imp 383 390
imp 391 83
imp 392 83
all 393
imp 394 83
all 395
all 396
+ 69 1
= 398 106
imp 399 83
imp 278 400
imp 401 83
imp 402 83
all 403
imp 404 83
imp 405 83
all 406
imp 407 83
imp 372 408
all 409
all 410
= 7 17
imp 412 83
all 413
imp 414 83
imp 194 415
all 416
all 417
s 121
+ 419 1
s 213
= 420 421
imp 422 83
all 423
imp 424 83
* 419 5
+ 426 106
= 427 213
* 419 1
+ 429 17
= 430 213
imp 431 198
imp 428 432
imp 425 433
all 434
all 435
all 436
all 437
all 438
all 439
= 297 213
imp 441 83
all 442
imp 443 83
* 121 106
+ 445 17
= 446 213
imp 447 83
imp 444 448
imp 449 83
= 7 213
imp 451 83
all 452
imp 453 83
* 121 5
+ 455 1
= 456 213
imp 457 83
imp 454 458
imp 459 83
= 106 5
= 17 1
imp 462 83
imp 461 463
imp 464 83
imp 460 465
imp 450 466
all 467
all 468
all 469
all 470
all 471
all 472
+ 5 51
+ 1 51
= 474 475
imp 476 98
all 477
all 478
* 106 1
= 480 17
imp 481 83
all 482
imp 483 83
= 480 18
imp 485 83
all 486
imp 487 83
= 480 5
imp 489 83
all 490
imp 491 83
imp 488 492
imp 484 493
all 494
all 495
all 496
imp 488 484
imp 492 498
all 499
all 500
all 501
+ 17 142
+ 0 480
= 503 504
imp 505 83
all 506
imp 507 83
imp 508 83
all 509
imp 510 83
= 70 5
imp 512 83
all 513
imp 514 83
imp 511 515
all 516
all 517
imp 515 511
all 519
all 520
imp 519 83
imp 516 522
imp 523 83
all 524
all 525
imp 262 262
= 368 0
imp 528 83
all 529
imp 530 83
= 7 0
imp 532 83
all 533
imp 534 83
* 0 0
+ 536 1
= 537 5
imp 538 83
imp 535 539
imp 540 83
imp 541 83
all 542
imp 543 83
imp 531 544
imp 545 83
imp 527 546
imp 547 83
all 548
= 1 1
imp 262 550
+ 48 5
= 552 5
imp 553 83
all 554
imp 555 83
imp 556 83
imp 535 557
imp 558 83
imp 531 559
imp 560 83
imp 551 561
imp 562 83
all 563
= 368 17
imp 565 83
all 566
imp 567 83
imp 568 369
= 25 51
imp 570 83
all 571
imp 572 83
imp 573 185
imp 574 83
imp 569 575
imp 576 83
= 475 5
imp 568 578
imp 577 579
all 580
all 581
imp 582 83
imp 564 583
imp 584 83
imp 585 83
imp 549 586
imp 587 83
imp 588 83
imp 526 589
imp 590 83
imp 591 83
imp 479 592
imp 593 83
imp 594 83
imp 473 595
imp 596 83
imp 597 83
imp 411 598
imp 599 83
imp 600 83
imp 367 601
imp 602 83
imp 603 83
imp 334 604
imp 605 83
imp 606 83
imp 289 607
imp 608 83
imp 609 83
imp 270 610
imp 611 83
imp 612 83
imp 258 613
imp 614 83
hyp
mp 239 616 616
mp 258 616 616
mp 270 616 616
mp 289 616 616
mp 334 616 616
mp 367 616 616
mp 411 616 616
mp 473 616 616
mp 479 616 616
mp 526 616 616
mp 549 616 616
mp 564 616 616
mp 582 628 616
intro 629
mp 585 627 630
intro 631
mp 588 626 632
intro 633
mp 591 625 634
intro 635
mp 594 624 636
intro 637
mp 597 623 638
intro 639
mp 600 622 640
intro 641
mp 603 621 642
intro 643
mp 606 620 644
intro 645
mp 609 619 646
intro 647
mp 612 618 648
intro 649
mp 615 617 650
intro 651
intro 652
= 474 1
mp 569 616 616
intro 655
intro 656
mp 576 616 657
intro 658
dne 659
mp 568 660 616
spec 15 1 616
spec 14 51 662
subst 654 368 5 661 663
intro 664
intro 665
gen 666
gen 667
mp 582 653 668
intro 669
refl 1
law 671
intro 672
mp 551 616 673
spec 175 0 616
= 2 0
imp 676 83
all 677
imp 678 83
imp 96 372
imp 531 680
imp 102 372
imp 568 682
all 683
spec 119 51 616
spec 684 0 685
spec 681 0 686
mp 531 687 616
spec 91 0 616
mp 679 688 689
mp 531 675 690
intro 691
dne 692
intro 693
mp 560 674 694
intro 695
gen 696
mp 564 670 697
intro 698
intro 616
mp 527 616 700
mp 545 701 694
intro 702
gen 703
mp 549 699 704
intro 705
+ 17 455
* 121 1
+ 0 708
= 707 709
imp 710 83
all 711
imp 712 83
imp 713 83
all 714
imp 715 83
imp 716 492
spec 517 5 616
spec 717 1 718
mp 516 616 719
imp 492 716
spec 520 5 616
spec 721 1 722
mp 519 720 723
intro 724
gen 725
gen 726
mp 526 706 727
intro 728
+ 106 455
= 730 709
imp 731 83
all 732
imp 733 83
imp 734 83
all 735
imp 736 83
* 106 0
+ 17 738
= 739 504
imp 740 83
all 741
imp 742 83
spec 735 0 616
* 17 0
+ 5 745
+ 0 70
= 746 747
spec 741 1 616
= 739 1
= 142 1
* 1 17
+ 0 142
= 1 753
= 753 1
+ 0 752
spec 3 752 616
= 753 2
* 1 106
= 480 759
spec 66 17 616
spec 760 1 761
refl 747
law 763
subst 758 70 752 762 764
subst 755 756 752 757 765
subst 754 747 752 766 764
subst 751 752 747 767 762
= 1 142
refl 70
law 770
subst 769 70 5 616 771
subst 462 70 747 768 772
add0 5
law 774
= 739 25
mul0 17
law 777
refl 746
law 779
subst 776 745 0 778 780
subst 750 259 5 775 781
subst 750 5 747 773 782
mp 748 749 783
intro 784
mp 743 744 785
intro 786
mp 737 616 787
intro 788
gen 789
mp 514 616 790
intro 791
dne 792
intro 793
gen 794
gen 795
mp 521 729 796
intro 797
= 708 106
imp 799 83
all 800
imp 801 83
+ 106 140
= 708 803
imp 804 83
all 805
imp 806 83
= 708 140
imp 808 83
all 809
imp 810 83
* 213 1
= 812 5
imp 813 83
all 814
imp 815 83
+ 121 5
= 812 817
imp 818 83
all 819
imp 820 83
= 812 121
imp 822 83
all 823
imp 824 83
imp 821 825
imp 816 826
* 212 1
= 828 5
imp 829 83
all 830
imp 831 83
= 828 18
imp 833 83
all 834
imp 835 83
= 828 17
imp 837 83
all 838
imp 839 83
imp 836 840
imp 832 841
all 842
spec 501 106 616
spec 843 17 844
spec 827 142 845
= 142 142
spec 809 5 616
refl 142
law 849
mp 847 848 850
intro 851
mp 811 846 852
= 480 503
spec 805 1 616
= 455 1
= 1 803
refl 503
law 858
subst 857 503 504 616 859
+ 0 455
= 1 861
= 861 1
+ 0 759
spec 3 759 616
= 861 2
* 1 121
= 708 867
spec 66 106 616
spec 868 1 869
refl 504
law 871
subst 866 480 759 870 872
subst 863 864 759 865 873
subst 862 504 759 874 872
subst 856 759 504 875 870
subst 856 504 503 860 876
mp 854 855 877
intro 878
mp 807 853 879
mp 802 616 880
intro 881
gen 882
mp 507 616 883
intro 884
dne 885
mp 484 616 886
intro 887
gen 888
mp 510 616 889
intro 890
dne 891
intro 892
gen 893
gen 894
mp 518 798 895
intro 896
+ 5 17
= 480 898
imp 899 83
all 900
imp 901 83
= 708 17
imp 903 83
all 904
imp 905 83
= 708 18
imp 907 83
all 908
imp 909 83
= 708 5
imp 911 83
all 912
imp 913 83
imp 910 914
imp 906 915
= 812 17
imp 917 83
all 918
imp 919 83
= 812 18
imp 921 83
all 922
imp 923 83
imp 924 816
imp 920 925
all 926
spec 496 17 616
spec 927 1 928
spec 916 5 929
mp 492 930 616
= 25 42
spec 15 5 616
spec 932 1 933
subst 914 8 13 934 616
mp 902 931 935
intro 936
intro 937
gen 938
gen 939
gen 940
mp 502 897 941
intro 942
+ 106 17
= 708 944
imp 945 83
all 946
= 812 106
imp 948 83
all 949
imp 950 83
+ 121 106
+ 952 1
= 953 121
imp 954 83
all 955
imp 956 83
= 17 0
= 1 106
refl 17
law 960
subst 959 17 0 616 961
spec 86 121 616
subst 832 0 17 962 963
intro 964
= 107 0
imp 966 83
all 967
imp 968 83
spec 244 17 616
+ 106 121
+ 971 1
+ 0 121
= 972 973
imp 974 83
all 975
imp 976 83
+ 817 1
+ 0 5
= 978 979
imp 980 83
all 981
imp 982 83
= 122 0
imp 984 83
all 985
imp 986 83
imp 983 987
+ 213 5
+ 989 1
= 990 18
imp 991 83
all 992
imp 993 83
+ 213 1
= 995 17
imp 996 83
all 997
imp 998 83
imp 994 999
all 1000
spec 160 17 616
spec 1001 0 1002
spec 988 106 1003
= 953 973
imp 1005 83
all 1006
imp 1007 83
= 972 952
imp 1009 83
all 1010
imp 1011 83
+ 121 213
+ 1013 1
+ 213 121
= 1014 1015
imp 1016 83
all 1017
imp 1018 83
+ 1015 1
= 1020 5
imp 1021 83
all 1022
imp 1023 83
= 1014 5
imp 1025 83
all 1026
imp 1027 83
imp 1024 1028
imp 1019 1029
+ 0 106
+ 213 212
+ 1032 1
= 1033 17
imp 1034 83
all 1035
imp 1036 83
= 1033 5
imp 1038 83
all 1039
imp 1040 83
imp 102 1041
imp 1037 1042
all 1043
+ 17 106
spec 119 1045 616
spec 1044 944 1046
spec 1030 1031 1047
= 1045 944
= 971 1
imp 1050 1028
spec 104 1045 616
spec 1051 944 1052
= 1 952
+ 1 121
= 122 1055
spec 15 106 616
spec 1056 17 1057
refl 944
law 1059
subst 1054 944 1045 1058 1060
mp 1049 1053 1061
mp 1012 1048 1062
= 122 973
imp 1064 83
all 1065
imp 1066 83
= 1020 213
imp 1068 83
all 1069
imp 1070 83
= 995 5
imp 1072 83
all 1073
imp 1074 83
imp 1075 1024
imp 1071 1076
+ 214 1
= 1078 17
imp 1079 83
all 1080
imp 1081 83
= 1078 5
imp 1083 83
all 1084
imp 1085 83
imp 102 1086
imp 1082 1087
all 1088
spec 119 944 616
spec 1089 106 1090
spec 1077 1031 1091
mp 957 1092 616
= 106 1031
= 121 1
imp 1095 1075
spec 104 106 616
spec 1096 1031 1097
= 1 973
spec 3 106 616
refl 1031
law 1101
subst 1099 1031 106 1100 1102
mp 1094 1098 1103
mp 1067 1093 1104
mp 1008 1063 1105
mp 977 1004 1106
mp 969 970 1107
mp 958 965 1108
intro 1109
* 213 5
+ 1111 1
= 1112 121
imp 1113 83
all 1114
imp 1115 83
= 953 1111
imp 1117 83
all 1118
imp 1119 83
* 212 17
= 1020 1121
imp 1122 83
all 1123
imp 1124 83
+ 1121 1
= 1126 5
imp 1127 83
all 1128
imp 1129 83
imp 1130 1024
imp 1125 1131
spec 1089 708 1090
spec 1132 106 1133
= 944 708
= 952 1
imp 1136 1024
spec 104 944 616
spec 1137 708 1138
= 1 1111
refl 708
law 1141
subst 1140 708 944 616 1142
mp 1135 1139 1143
mp 1120 1134 1144
* 213 17
+ 1146 1
= 1147 121
imp 1148 83
all 1149
imp 1150 83
= 1112 1146
imp 1152 83
all 1153
imp 1154 83
* 212 106
= 1126 1156
imp 1157 83
all 1158
imp 1159 83
+ 1156 1
= 1161 5
imp 1162 83
all 1163
imp 1164 83
imp 1165 1130
imp 1160 1166
* 210 106
+ 1168 1
= 1169 17
imp 1170 83
all 1171
imp 1172 83
= 1169 5
imp 1174 83
all 1175
imp 1176 83
imp 102 1177
imp 1173 1178
all 1179
spec 119 708 616
spec 1180 455 1181
spec 1167 106 1182
= 995 213
imp 1184 83
all 1185
imp 1186 83
+ 212 1
= 1188 212
imp 1189 83
all 1190
imp 1191 83
* 212 5
= 1126 1193
imp 1194 83
all 1195
imp 1196 83
imp 102 1197
imp 1192 1198
+ 210 1
= 1200 210
imp 1201 83
all 1202
imp 1203 83
* 210 17
+ 1205 1
* 210 5
= 1206 1207
imp 1208 83
all 1209
imp 1210 83
imp 102 1211
imp 1204 1212
all 1213
v n8
+ 1215 1
= 1216 106
imp 1217 83
all 1218
imp 1219 83
* 1215 17
+ 1221 1
= 1222 142
imp 1223 83
all 1224
imp 1225 83
imp 102 1226
imp 1220 1227
all 1228
all 1229
spec 151 121 616
spec 1230 121 1231
spec 1214 1 1232
spec 1199 5 1233
spec 91 121 616
mp 1187 1234 1235
imp 115 83
= 8 106
imp 1238 83
all 1239
imp 1240 83
imp 1237 1241
spec 200 5 616
spec 1242 1 1243
mp 194 1244 616
mp 198 1236 1245
mp 1155 1183 1246
= 455 106
= 1146 1
imp 1249 1165
spec 104 455 616
spec 1250 106 1251
mp 1248 1252 616
mp 1151 1247 1253
mp 1116 1145 1254
mp 957 1110 1255
mp 951 616 1256
intro 1257
= 828 121
imp 1259 83
all 1260
imp 1261 83
spec 1260 1 616
+ 121 812
= 1264 952
+ 1 1193
= 1266 1055
= 1193 121
imp 1267 1268
+ 1 1205
= 1270 13
= 1205 5
imp 1271 1272
all 1273
spec 46 812 616
spec 1274 106 1275
spec 1269 121 1276
+ 213 1193
= 1278 1
+ 1146 812
+ 1156 1193
= 1281 1
* 213 25
* 212 129
= 1284 1
= 1284 828
refl 1283
law 1287
subst 1286 25 5 616 1288
subst 1285 1111 952 616 1289
= 1 1284
* 212 107
+ 1156 828
= 1292 1293
* 210 8
* 210 1
+ 1207 1296
= 1295 1297
all 1298
spec 74 213 616
spec 1299 17 1300
spec 1294 1 1301
subst 1291 1283 1280 1302 1288
subst 1282 1283 952 1290 1303
= 1278 1266
= 1 1156
refl 1146
law 1307
subst 1306 1146 121 616 1308
refl 1264
law 1310
subst 1305 121 1146 1309 1311
subst 1279 1280 952 1304 1312
mp 1265 1277 1313
mp 948 1263 1314
intro 1315
mp 1262 616 1316
intro 1317
gen 1318
mp 101 616 1319
intro 1320
dne 1321
mp 951 616 1322
intro 1323
mp 194 1258 1324
intro 1325
dne 1326
mp 951 616 1327
intro 1328
gen 1329
mp 947 616 1330
intro 1331
dne 1332
mp 906 616 1333
intro 1334
gen 1335
mp 483 616 1336
intro 1337
dne 1338
intro 1339
intro 1340
gen 1341
gen 1342
gen 1343
mp 497 943 1344
intro 1345
= 107 8
imp 1347 461
all 1348
spec 40 5 616
spec 1349 1 1350
spec 38 51 1351
mp 476 1352 616
intro 1353
gen 1354
gen 1355
mp 479 1346 1356
intro 1357
= 213 187
imp 1359 83
all 1360
= 368 213
imp 1362 83
all 1363
imp 1364 83
spec 373 121 616
= 368 296
imp 1367 83
all 1368
imp 1369 83
= 368 419
imp 1371 83
all 1372
imp 1373 83
= 420 5
imp 1375 83
all 1376
imp 1377 83
imp 1378 372
imp 1374 1379
spec 684 162 685
spec 1380 121 1381
= 2 106
imp 1383 83
all 1384
imp 1385 83
imp 96 378
spec 169 0 616
spec 1387 17 1388
spec 96 17 616
mp 1386 1389 1390
mp 1370 1382 1391
mp 444 616 616
intro 1393
intro 1394
mp 449 616 1395
intro 1396
dne 1397
mp 444 1392 1398
mp 1365 1366 1399
= 121 17
imp 461 83
imp 1401 1402
imp 1403 83
= 420 6
imp 1405 83
all 1406
imp 1407 83
* 187 121
+ 1409 106
= 1410 212
imp 1411 83
imp 1408 1412
imp 1413 83
* 187 17
+ 1415 5
= 1416 212
imp 1417 83
imp 167 1418
imp 1419 83
= 107 213
imp 1421 83
all 1422
imp 1423 83
= 995 106
imp 1425 83
all 1426
imp 1427 83
= 1188 5
imp 1429 83
all 1430
imp 1431 83
= 8 212
imp 1433 83
all 1434
imp 1435 83
= 213 1
imp 1436 1437
imp 1432 1438
spec 208 121 616
spec 1439 17 1440
= 297 162
imp 1442 83
all 1443
imp 1444 83
* 6 106
+ 1446 17
= 1447 210
+ 58 121
= 1449 210
= 8 121
imp 1451 83
all 1452
imp 1453 83
imp 1450 1454
imp 1448 1455
imp 1445 1456
= 420 296
imp 1458 83
all 1459
imp 1460 83
* 162 5
+ 1462 106
= 1463 1215
* 162 1
+ 1465 213
= 1466 1215
imp 1467 198
imp 1464 1468
imp 1461 1469
all 1470
+ 421 1
= 1472 419
imp 1473 83
all 1474
imp 1475 83
* 296 5
+ 1477 121
v n9
= 1478 1479
+ 384 17
= 1481 1479
imp 1482 198
imp 1480 1483
imp 1476 1484
all 1485
all 1486
v n10
= 427 1488
= 430 1488
imp 1490 198
imp 1489 1491
imp 425 1492
all 1493
all 1494
all 1495
v n11
= 427 1497
= 430 1497
imp 1499 198
imp 1498 1500
imp 425 1501
all 1502
all 1503
all 1504
all 1505
spec 439 212 616
spec 1506 1 1507
spec 1496 5 1508
spec 1487 106 1509
spec 1471 17 1510
spec 1457 121 1511
mp 167 1512 616
mp 1417 1513 616
mp 1411 1514 616
mp 1428 1441 1515
= 1472 162
imp 1517 83
all 1518
imp 1519 83
* 6 213
+ 1521 121
= 1522 210
+ 58 17
= 1524 210
imp 1525 1436
imp 1523 1526
imp 1520 1527
s 212
+ 1529 1
= 1530 296
imp 1531 83
all 1532
imp 1533 83
+ 1462 213
= 1535 1215
+ 1465 106
= 1537 1215
imp 1538 198
imp 1536 1539
imp 1534 1540
all 1541
s 210
+ 1543 1
= 1544 419
imp 1545 83
all 1546
imp 1547 83
+ 1477 212
= 1549 1479
imp 1550 1483
imp 1548 1551
all 1552
all 1553
spec 1496 106 1508
spec 1554 5 1555
spec 1542 121 1556
spec 1528 17 1557
mp 1408 1558 616
mp 1411 1559 616
mp 1417 1560 616
mp 1424 1516 1561
mp 1401 616 1562
+ 1409 5
= 1410 1564
= 1055 42
imp 1566 1401
+ 1 213
= 1568 13
= 213 5
imp 1569 1570
all 1571
spec 46 106 616
spec 1572 5 1573
spec 1567 1409 1574
= 1522 1
= 210 1
= 1447 1524
= 1 213
refl 121
law 1580
subst 1579 121 17 1562 1581
refl 1416
law 1583
subst 1578 17 121 1582 1584
= 1 1447
subst 1586 1416 212 616 1584
subst 1577 1416 1564 1585 1587
subst 1576 212 1564 1588 616
mp 1565 1575 1589
mp 461 1563 1590
intro 1591
intro 1592
mp 1417 616 616
intro 1594
intro 1595
mp 1419 616 1596
intro 1597
dne 1598
mp 1417 1593 1599
intro 1600
mp 167 616 616
intro 1602
intro 1603
mp 1419 616 1604
intro 1605
dne 1606
mp 167 1601 1607
intro 1608
= 297 5
imp 1610 83
all 1611
imp 1612 83
+ 759 17
= 1614 210
imp 1615 83
imp 1613 1616
imp 1617 83
subst 1618 213 187 616 616
mp 1420 1609 1619
intro 1620
mp 1411 616 616
intro 1622
intro 1623
mp 1413 616 1624
intro 1625
dne 1626
mp 1411 1621 1627
intro 1628
mp 1408 616 616
intro 1630
intro 1631
mp 1413 616 1632
intro 1633
dne 1634
mp 1408 1629 1635
intro 1636
= 1472 5
imp 1638 83
all 1639
imp 1640 83
* 1 213
+ 1642 121
= 1643 210
imp 1644 83
imp 1641 1645
imp 1646 83
subst 1647 213 187 616 616
mp 1414 1637 1648
mp 1404 616 1649
intro 1650
gen 1651
mp 1361 1400 1652
intro 1653
dne 1654
intro 1655
intro 1656
gen 1657
gen 1658
gen 1659
gen 1660
gen 1661
gen 1662
mp 473 1358 1663
intro 1664
* 421 17
+ 1666 121
s 1667
+ 1668 1
= 1669 1667
imp 1670 83
all 1671
imp 1672 83
spec 175 427 616
* 421 5
+ 1675 106
+ 1676 1
= 1677 1667
imp 1678 83
all 1679
imp 1680 83
= 1669 1676
imp 1682 83
all 1683
imp 1684 83
* 1529 106
+ 1686 213
s 1687
+ 1688 1
* 1529 17
+ 1690 121
= 1689 1691
imp 1692 83
all 1693
imp 1694 83
+ 1691 1
= 1696 5
imp 1697 83
all 1698
imp 1699 83
= 1689 5
imp 1701 83
all 1702
imp 1703 83
imp 1700 1704
imp 1695 1705
* 1543 121
+ 1707 212
s 1708
+ 1709 1
= 1710 17
imp 1711 83
all 1712
imp 1713 83
= 1710 5
imp 1715 83
all 1716
imp 1717 83
imp 102 1718
imp 1714 1719
all 1720
s 427
spec 119 1722 616
spec 1721 430 1723
spec 1706 427 1724
+ 1666 421
+ 1726 1
= 1727 1676
imp 1728 83
all 1729
imp 1730 83
= 1669 1726
imp 1732 83
all 1733
imp 1734 83
+ 1686 1529
= 1689 1736
imp 1737 83
all 1738
imp 1739 83
+ 1736 1
= 1741 5
imp 1742 83
all 1743
imp 1744 83
imp 1745 1704
imp 1740 1746
+ 426 419
spec 1721 1748 1723
spec 1747 430 1749
+ 1666 419
+ 1751 1
= 1752 1726
imp 1753 83
all 1754
imp 1755 83
= 1669 1751
imp 1757 83
all 1758
imp 1759 83
+ 1686 421
= 1689 1761
imp 1762 83
all 1763
imp 1764 83
+ 1761 1
= 1766 5
imp 1767 83
all 1768
imp 1769 83
imp 1770 1704
imp 1765 1771
+ 426 296
spec 1721 1773 1723
spec 1772 1748 1774
= 1722 1773
= 1668 1
imp 1777 1704
spec 104 1722 616
spec 1778 1773 1779
= 1 1751
addS 426 106
law 1782
refl 1773
law 1784
subst 1781 1773 1722 1783 1785
mp 1776 1780 1786
mp 1760 1775 1787
+ 1666 1
= 1789 1666
imp 1790 83
all 1791
imp 1792 83
+ 1686 1
= 1794 1686
imp 1795 83
all 1796
imp 1797 83
+ 1686 5
= 1766 1799
imp 1800 83
all 1801
imp 1802 83
imp 1641 1803
imp 1798 1804
+ 1707 1
= 1806 1707
imp 1807 83
all 1808
imp 1809 83
+ 1707 17
+ 1811 1
+ 1707 5
= 1812 1813
imp 1814 83
all 1815
imp 1816 83
imp 102 1817
imp 1810 1818
all 1819
s 1215
* 1821 213
+ 1822 1
= 1823 106
imp 1824 83
all 1825
imp 1826 83
+ 1822 17
+ 1828 1
= 1829 129
imp 1830 83
all 1831
imp 1832 83
imp 102 1833
imp 1827 1834
all 1835
all 1836
spec 138 426 616
spec 1837 426 1838
spec 1820 296 1839
spec 1805 419 1840
spec 91 426 616
mp 1793 1841 1842
mp 425 1843 616
mp 1756 1788 1844
mp 1735 1750 1845
+ 1675 1
= 1847 1676
imp 1848 83
all 1849
imp 1850 83
= 1727 1675
imp 1852 83
all 1853
imp 1854 83
= 1741 1690
imp 1856 83
all 1857
imp 1858 83
+ 1690 1
= 1860 5
imp 1861 83
all 1862
imp 1863 83
imp 1864 1745
imp 1859 1865
+ 1707 1543
+ 1867 1
= 1868 17
imp 1869 83
all 1870
imp 1871 83
= 1868 5
imp 1873 83
all 1874
imp 1875 83
imp 102 1876
imp 1872 1877
all 1878
spec 119 1748 616
spec 1879 429 1880
spec 1866 430 1881
* 421 162
+ 1883 1
= 1884 1675
imp 1885 83
all 1886
imp 1887 83
= 1727 1883
imp 1889 83
all 1890
imp 1891 83
* 1529 296
= 1741 1893
imp 1894 83
all 1895
imp 1896 83
+ 1893 1
= 1898 5
imp 1899 83
all 1900
imp 1901 83
imp 1902 1745
imp 1897 1903
* 419 6
spec 1879 1905 1880
spec 1904 429 1906
= 1748 1905
= 1726 1
imp 1909 1745
spec 104 1748 616
spec 1910 1905 1911
= 1 1883
mulS 419 5
law 1914
refl 1905
law 1916
subst 1913 1905 1748 1915 1917
mp 1908 1912 1918
mp 1892 1907 1919
= 1472 421
imp 1921 83
all 1922
imp 1923 83
= 1530 1529
imp 1925 83
all 1926
imp 1927 83
* 1529 5
= 1898 1929
imp 1930 83
all 1931
imp 1932 83
imp 1613 1933
imp 1928 1934
= 1544 1543
imp 1936 83
all 1937
imp 1938 83
* 1543 17
+ 1940 1
* 1543 5
= 1941 1942
imp 1943 83
all 1944
imp 1945 83
imp 102 1946
imp 1939 1947
all 1948
+ 1821 1
= 1950 106
imp 1951 83
all 1952
imp 1953 83
* 1821 17
+ 1955 1
= 1956 142
imp 1957 83
all 1958
imp 1959 83
imp 102 1960
imp 1954 1961
all 1962
all 1963
spec 151 419 616
spec 1964 419 1965
spec 1949 6 1966
spec 1935 1 1967
spec 91 419 616
mp 1924 1968 1969
mp 180 1970 616
mp 1888 1920 1971
mp 1855 1882 1972
= 430 430
spec 1849 17 616
refl 430
law 1976
mp 1974 1975 1977
intro 1978
mp 1851 1973 1979
mp 1731 1846 1980
mp 1685 1725 1981
= 430 427
= 1676 1
imp 1984 1700
spec 104 430 616
spec 1985 427 1986
= 1 1667
refl 427
law 1989
subst 1988 427 213 616 1990
subst 1984 213 427 1991 616
mp 1983 1987 1992
mp 1681 1982 1993
mp 1673 1674 1994
intro 1995
imp 198 83
spec 417 1 616
spec 416 5 1998
mp 1997 1999 616
mp 180 1996 2000
intro 2001
dne 2002
intro 2003
intro 2004
intro 2005
gen 2006
gen 2007
gen 2008
gen 2009
gen 2010
gen 2011
mp 440 1665 2012
intro 2013
= 1 5
imp 2015 83
spec 204 1 616
spec 203 5 2017
mp 198 2018 1245
imp 462 115
spec 104 5 616
spec 2020 1 2021
subst 2015 1 5 616 672
mp 98 2022 2023
mp 102 616 2024
intro 2025
mp 2016 2019 2026
intro 2027
gen 2028
gen 2029
mp 418 2014 2030
intro 2031
spec 373 1 616
mp 372 2033 616
+ 142 1
= 2035 121
imp 2036 83
imp 319 2037
imp 2038 83
imp 2039 83
all 2040
imp 2041 83
imp 2042 83
all 2043
imp 2044 83
= 398 213
imp 2046 83
imp 278 2047
imp 2048 83
imp 2049 83
all 2050
imp 2051 83
imp 2052 83
all 2053
imp 2054 83
= 1 17
refl 5
law 2057
subst 2056 5 187 616 2058
= 7 162
imp 2060 83
all 2061
imp 2062 83
+ 1465 5
= 2064 121
imp 2065 83
all 2066
imp 2067 83
imp 2068 83
imp 2063 2069
imp 2070 83
imp 2071 83
all 2072
spec 396 1 616
spec 395 17 2074
= 7 419
imp 2076 83
all 2077
imp 2078 83
+ 1477 1
= 2080 213
imp 2081 83
imp 2079 2082
imp 2083 83
imp 2084 83
all 2085
imp 2086 83
imp 2087 83
all 2088
imp 2089 83
= 7 421
imp 2091 83
all 2092
imp 2093 83
+ 426 1
= 2095 212
imp 2096 83
imp 2094 2097
imp 2098 83
imp 2099 83
all 2100
imp 2101 83
imp 2102 83
all 2103
imp 2104 83
spec 2103 1 616
= 163 296
imp 2107 83
all 2108
imp 2109 83
imp 2110 2066
imp 2111 83
spec 2085 5 616
mp 2110 616 616
mp 2065 2114 616
intro 2115
mp 2112 2113 2116
intro 2117
mp 2087 2106 2118
intro 2119
mp 2105 616 2120
intro 2121
gen 2122
mp 2067 616 2123
intro 2124
dne 2125
intro 2126
mp 2068 616 616
intro 2128
intro 2129
mp 2070 616 2130
intro 2131
dne 2132
mp 2068 2127 2133
intro 2134
mp 2063 616 616
intro 2136
intro 2137
mp 2070 616 2138
intro 2139
dne 2140
mp 2063 2135 2141
intro 2142
mp 2071 2143 616
mp 2090 616 2144
intro 2145
gen 2146
mp 2073 2075 2147
intro 2148
dne 2149
subst 2055 187 5 2059 2150
mp 2045 616 2151
intro 2152
gen 2153
mp 190 2034 2154
intro 2155
dne 2156
intro 2157
gen 2158
gen 2159
mp 411 2032 2160
intro 2161
= 385 162
imp 2163 83
all 2164
imp 2165 83
imp 2166 83
imp 383 2167
imp 2168 83
imp 2169 83
all 2170
imp 2171 83
imp 395 2172
all 2173
= 2064 0
imp 2175 83
all 2176
imp 2177 83
imp 2178 83
imp 2063 2179
imp 2180 83
imp 2181 83
all 2182
imp 2183 83
ind 395
+ 58 0
= 2186 0
imp 2187 83
all 2188
imp 2189 83
imp 2190 83
imp 378 2191
imp 2192 83
spec 2182 0 616
spec 378 1 616
mp 378 616 2195
* 187 0
+ 2197 0
= 2198 0
spec 2188 0 616
* 6 0
+ 2201 0
= 2202 1
mul0 187
law 2204
add0 2197
law 2206
subst 2203 2197 0 2205 2207
mp 2199 2200 2208
intro 2209
mp 2190 2196 2210
intro 2211
mp 2193 2194 2212
intro 2213
mp 2184 2185 2214
+ 429 5
= 2216 296
imp 2217 83
all 2218
imp 2219 83
imp 2220 83
imp 2079 2221
imp 2222 83
imp 2223 83
all 2224
imp 2225 83
mp 389 616 616
intro 2227
intro 2228
mp 391 616 2229
intro 2230
dne 2231
* 421 1
+ 2233 5
= 2234 419
imp 2235 83
all 2236
imp 2237 83
imp 2238 83
imp 2094 2239
imp 2240 83
imp 2241 83
all 2242
imp 2243 83
= 6 296
imp 2245 83
s 162
+ 2247 1
= 2248 419
imp 2249 83
all 2250
imp 2251 83
+ 429 162
= 2253 296
imp 2254 83
all 2255
imp 2256 83
imp 2257 83
imp 2252 2258
imp 2259 83
spec 2242 6 616
= 163 419
imp 2262 83
all 2263
imp 2264 83
= 162 1
imp 2266 83
s 296
+ 2268 1
= 2269 5
imp 2270 83
all 2271
imp 2272 83
imp 2267 2273
imp 1613 2274
spec 204 6 616
spec 2275 296 2276
mp 2265 2277 616
mp 2246 2278 616
mp 2252 616 2279
+ 384 6
= 2281 162
spec 2255 1 616
+ 426 162
= 2284 1
s 385
+ 426 17
s 2287
= 2288 187
refl 2286
law 2290
subst 2289 385 17 616 2291
addS 384 5
law 2293
subst 2285 2286 162 2292 2294
mp 2282 2283 2295
intro 2296
mp 2257 2280 2297
intro 2298
mp 2260 2261 2299
intro 2300
mp 2244 616 2301
intro 2302
+ 429 0
= 2304 296
imp 2305 83
all 2306
imp 2307 83
imp 2308 83
imp 1374 2309
imp 2310 83
spec 2242 0 616
spec 378 106 616
mp 1374 616 2313
* 296 187
+ 2315 0
= 2316 162
spec 2306 187 616
+ 1905 0
= 2319 1
+ 384 296
= 1748 1
+ 64 1
+ 64 162
= 2323 2324
= 1 419
= 1 162
refl 6
law 2328
subst 2327 6 296 616 2329
refl 296
law 2331
subst 2326 296 6 2330 2332
+ 58 6
refl 2334
law 2335
subst 2325 6 296 2333 2336
subst 2322 2281 162 2295 2337
mulS 296 1
law 2339
add0 2315
law 2341
subst 2320 2315 2321 2340 2342
subst 2320 2321 162 2338 2343
mp 2317 2318 2344
intro 2345
mp 2308 2314 2346
intro 2347
mp 2311 2312 2348
intro 2349
mp 2244 616 2350
intro 2351
mp 2246 2303 2352
intro 2353
dne 2354
mp 2244 616 2355
intro 2356
gen 2357
mp 388 2232 2358
intro 2359
dne 2360
intro 2361
mp 383 616 616
intro 2363
intro 2364
mp 391 616 2365
intro 2366
dne 2367
mp 383 2362 2368
mp 2226 616 2369
intro 2370
gen 2371
mp 394 616 2372
intro 2373
dne 2374
intro 2375
gen 2376
mp 2174 2215 2377
gen 2378
mp 397 2162 2379
intro 2380
spec 1387 1 1388
spec 96 1 616
mp 96 2382 2383
gen 2384
mp 379 2381 2385
intro 2386
spec 192 1 616
= 0 1
imp 2389 83
imp 372 2390
spec 183 0 616
spec 2391 1 2392
mp 372 2393 616
subst 2015 1 0 616 672
mp 2389 2394 2395
intro 2396
mp 186 2388 2397
intro 2398
gen 2399
mp 374 2387 2400
intro 2401
+ 216 5
= 2403 1
+ 340 340
+ 2405 1
+ 446 446
+ 2407 5
= 2408 1
* 17 106
+ 2410 2410
+ 5 2411
+ 5 2412
+ 1 2413
+ 106 106
* 121 2415
+ 350 2416
= 1 2417
= 2417 1
+ 1 271
+ 2420 2411
+ 5 306
* 106 121
+ 2423 2423
+ 2422 2424
= 2425 1
+ 271 2411
+ 1 2427
+ 306 2424
+ 5 2429
= 2430 8
+ 306 1
+ 17 25
= 2432 2433
+ 106 8
= 153 2435
all 2436
spec 23 5 616
spec 2437 5 2438
spec 2434 2411 2439
refl 2428
law 2441
subst 2431 2427 2413 2440 2442
+ 2422 1
+ 5 2432
= 2444 2445
spec 23 1 616
spec 22 271 2447
spec 2446 2411 2448
subst 2426 2428 2414 2443 2449
+ 2420 307
+ 2422 2416
= 2452 2444
= 2416 1
+ 339 339
+ 445 445
= 2456 1
+ 2410 339
+ 2423 445
+ 2423 1
= 2459 2460
spec 868 17 869
refl 2458
law 2463
subst 2461 339 2410 2462 2464
+ 1 445
= 2456 2466
refl 2455
law 2468
subst 2467 339 2410 2462 2469
subst 2457 2458 2411 2465 2470
* 121 107
+ 445 708
= 2472 2473
* 213 8
+ 1111 812
= 2475 2476
all 2477
spec 74 106 616
spec 2478 17 2479
spec 2474 17 2480
subst 2454 2455 2411 2471 2481
refl 2451
law 2483
subst 2453 307 2411 2482 2484
+ 1 2416
= 2417 2486
= 350 1
+ 5 13
+ 5 107
= 2435 2490
all 2491
spec 34 5 616
spec 2492 1 2493
spec 32 5 2494
+ 5 8
+ 17 18
= 2497 25
refl 2496
law 2499
subst 2498 8 13 934 2500
spec 2434 1 2439
subst 2488 2496 2489 2501 2502
subst 2488 2489 2420 2495 2503
refl 348
law 2505
subst 2487 347 2420 2504 2506
subst 2419 2451 2421 2485 2507
subst 2419 2421 2414 2450 2508
subst 2418 348 2414 2509 2506
+ 2413 1
+ 17 2424
+ 17 2512
+ 2513 5
= 2514 1
+ 1 2412
+ 5 2516
spec 32 2412 2494
+ 2412 1
+ 5 2519
+ 2512 5
+ 17 2521
= 2522 25
= 2521 1
+ 1 2411
+ 5 2525
spec 32 2411 2494
+ 2411 1
+ 5 2528
+ 2424 5
+ 17 2530
= 2531 25
= 2530 1
+ 1 2410
+ 2410 2534
+ 2423 8
+ 5 2460
= 2536 2537
* 121 213
+ 2539 8
+ 2539 1
+ 5 2541
= 2540 2542
all 2543
spec 34 2410 616
spec 2544 1 2545
spec 2538 2410 2546
+ 2410 1
+ 2410 2548
+ 2423 5
+ 2423 2550
= 2551 2460
+ 1 2423
= 2460 2553
spec 15 2410 616
spec 2554 1 2555
refl 2549
law 2557
subst 2552 2548 2534 2556 2558
+ 2424 1
+ 2423 2460
= 2560 2561
+ 2539 5
+ 2563 1
= 2564 2540
all 2565
spec 23 2410 616
spec 2566 2410 2567
spec 2562 1 2568
subst 2533 2549 2535 2559 2569
subst 2533 2535 2525 2547 2570
refl 2529
law 2572
subst 2532 2528 2525 2571 2573
+ 2512 1
+ 17 2560
= 2575 2576
spec 2437 2411 2438
spec 2577 1 2578
subst 2524 2529 2526 2574 2579
subst 2524 2526 2516 2527 2580
refl 2520
law 2582
subst 2523 2519 2516 2581 2583
+ 2513 1
+ 17 2575
= 2585 2586
spec 2437 2412 2438
spec 2587 1 2588
subst 2515 2520 2517 2584 2589
subst 2515 2517 2414 2518 2590
= 2408 13
= 2407 1
+ 5 2410
+ 2594 2594
+ 17 2423
+ 2596 2596
= 2597 1
+ 2410 2594
+ 5 2599
+ 2423 2596
+ 17 2601
= 2602 25
+ 2423 25
+ 17 2460
= 2604 2605
spec 2544 5 2545
spec 2606 2410 2607
refl 2600
law 2609
subst 2603 2599 2412 2608 2610
+ 2596 1
= 2612 2605
spec 2437 2410 2438
spec 2613 2594 2614
subst 2598 2600 2413 2611 2615
+ 2594 340
+ 2596 446
= 2618 2612
= 446 1
+ 2410 5
spec 2554 5 2555
= 446 42
refl 340
law 2624
subst 2623 339 2410 2462 2625
subst 2620 2621 2594 2622 2626
refl 2617
law 2628
subst 2619 340 2594 2627 2629
+ 1 446
= 2407 2631
refl 2405
law 2633
subst 2632 340 2594 2627 2634
subst 2593 2617 2595 2630 2635
subst 2593 2595 2413 2616 2636
refl 2406
law 2638
subst 2592 2405 2413 2637 2639
subst 2409 2511 2414 2591 2640
subst 2409 2414 348 2510 2641
+ 1 1
+ 2643 5
= 2644 2408
= 1 446
subst 2646 340 121 616 2625
subst 1579 121 340 2647 1581
subst 2645 340 121 2648 2639
subst 2404 2406 348 2642 2649
mp 349 616 2650
+ 162 162
+ 2652 1
= 2653 311
imp 2654 83
all 2655
imp 2656 83
= 352 2652
imp 2658 83
all 2659
imp 2660 83
+ 2415 17
s 2662
+ 2663 1
+ 296 296
= 2664 2665
imp 2666 83
all 2667
imp 2668 83
+ 2665 1
= 2670 5
imp 2671 83
all 2672
imp 2673 83
= 2664 5
imp 2675 83
all 2676
imp 2677 83
imp 2674 2678
imp 2669 2679
* 310 106
+ 219 106
s 2682
+ 2683 1
= 2684 17
imp 2685 83
all 2686
imp 2687 83
= 2684 5
imp 2689 83
all 2690
imp 2691 83
imp 102 2692
imp 2688 2693
all 2694
+ 6 6
s 347
spec 119 2697 616
spec 2695 2696 2698
spec 2680 2681 2699
+ 306 6
+ 2701 1
= 2702 2652
imp 2703 83
all 2704
imp 2705 83
= 352 2701
imp 2707 83
all 2708
imp 2709 83
+ 2415 162
= 2664 2711
imp 2712 83
all 2713
imp 2714 83
+ 2711 1
= 2716 5
imp 2717 83
all 2718
imp 2719 83
imp 2720 2678
imp 2715 2721
+ 271 187
spec 2695 2723 2698
spec 2722 2696 2724
= 2697 2723
= 351 1
imp 2727 2678
spec 104 2697 616
spec 2728 2723 2729
+ 51 2420
= 1 2701
= 2701 1
+ 271 368
+ 51 5
+ 306 2735
= 2736 1
+ 51 13
+ 5 2738
+ 51 898
+ 17 2740
= 2741 1
+ 51 2489
+ 17 898
+ 51 2744
= 2745 368
refl 2743
law 2747
subst 2746 2489 2420 2495 2748
+ 17 368
+ 51 25
= 2750 2751
spec 2492 51 2493
spec 2752 13 2753
subst 2742 2743 2731 2749 2754
+ 5 368
+ 5 2756
+ 17 2735
+ 17 2758
= 2759 25
= 2758 1
+ 51 8
+ 51 18
= 2763 368
refl 2762
law 2765
subst 2764 8 13 934 2766
spec 2752 1 2753
subst 2761 2762 2738 2767 2768
refl 2757
law 2770
subst 2760 2756 2738 2769 2771
spec 2434 368 2439
subst 2737 2757 2739 2772 2773
subst 2737 2739 2731 2755 2774
= 2701 2432
= 6 1
= 1 474
+ 1 0
s 2779
s 259
= 2781 187
add0 1
law 2783
refl 2780
law 2785
subst 2782 2779 1 2784 2786
addS 1 0
law 2788
subst 654 2780 187 2787 2789
refl 475
law 2791
subst 2778 475 187 2790 2792
subst 2777 475 368 663 2793
refl 2723
law 2795
subst 2776 187 368 2794 2796
subst 2733 2734 2731 2775 2797
subst 2732 2723 2731 2798 2796
+ 2420 51
+ 2422 51
= 2801 1
+ 51 271
+ 1 2803
= 2756 2762
spec 34 1 616
spec 33 51 2806
spec 2805 271 2807
+ 271 51
+ 1 2809
+ 306 51
+ 5 2811
= 2812 8
= 2811 1
+ 5 2735
spec 2752 5 2753
+ 5 474
+ 17 51
+ 17 2818
= 2819 25
spec 932 51 933
refl 2817
law 2822
subst 2820 474 2735 2821 2823
spec 2434 51 2439
subst 2814 2817 2815 2824 2825
subst 2814 2815 2803 2816 2826
refl 2810
law 2828
subst 2813 2809 2803 2827 2829
spec 2446 51 2448
subst 2802 2810 2804 2830 2831
subst 2802 2804 2731 2808 2832
s 2420
= 1 2801
+ 2420 0
s 2836
+ 2422 0
s 2838
= 2839 187
add0 2420
law 2841
refl 2837
law 2843
subst 2840 2836 2420 2842 2844
addS 2420 0
law 2846
subst 2802 2837 2834 2845 2847
refl 2800
law 2849
subst 2835 2800 2834 2848 2850
= 351 187
refl 2697
law 2853
subst 2852 347 2420 2504 2854
subst 2727 2834 2800 2851 2855
subst 2727 2800 2731 2833 2856
subst 2727 2731 2723 2799 2857
mp 2726 2730 2858
mp 2710 2725 2859
+ 306 310
+ 2861 1
= 2862 2652
imp 2863 83
all 2864
imp 2865 83
= 2702 2861
imp 2867 83
all 2868
imp 2869 83
+ 2415 310
= 2716 2871
imp 2872 83
all 2873
imp 2874 83
+ 2871 1
= 2876 5
imp 2877 83
all 2878
imp 2879 83
imp 2880 2720
imp 2875 2881
+ 219 296
+ 2883 1
= 2884 17
imp 2885 83
all 2886
imp 2887 83
= 2884 5
imp 2889 83
all 2890
imp 2891 83
imp 102 2892
imp 2888 2893
all 2894
+ 271 310
spec 119 2723 616
spec 2895 2896 2897
spec 2882 2696 2898
= 7 310
imp 2900 83
all 2901
imp 2902 83
= 2432 306
imp 2904 83
all 2905
imp 2906 83
+ 2415 1
= 2908 2415
imp 2909 83
all 2910
imp 2911 83
+ 2415 5
= 2716 2913
imp 2914 83
all 2915
imp 2916 83
imp 180 2917
imp 2912 2918
= 346 219
imp 2920 83
all 2921
imp 2922 83
+ 220 1
+ 219 5
= 2924 2925
imp 2926 83
all 2927
imp 2928 83
imp 102 2929
imp 2923 2930
all 2931
+ 216 1
= 2933 106
imp 2934 83
all 2935
imp 2936 83
+ 216 17
+ 2938 1
= 2939 129
imp 2940 83
all 2941
imp 2942 83
imp 102 2943
imp 2937 2944
all 2945
all 2946
spec 138 271 616
spec 2947 271 2948
spec 2932 187 2949
spec 2919 310 2950
spec 91 271 616
mp 2907 2951 2952
spec 169 1 616
spec 168 51 2954
mp 345 2955 616
mp 2903 2953 2956
mp 2870 2899 2957
= 2896 2696
= 2861 1
imp 2960 2880
spec 104 2896 616
spec 2961 2696 2962
+ 51 2803
= 1 2652
= 2652 1
+ 2735 2735
+ 51 17
+ 2968 2968
= 2969 1
+ 51 2815
+ 17 2968
+ 51 2972
= 2973 368
refl 2971
law 2975
subst 2974 2815 2803 2816 2976
+ 2968 1
= 2978 2751
+ 2735 1
= 2980 2762
all 2981
spec 23 51 616
spec 2982 5 2983
spec 2979 2735 2984
subst 2970 2971 2964 2977 2985
+ 2735 6
+ 2968 162
= 2988 2978
= 1 2818
= 2818 1
+ 17 0
s 2992
= 2993 187
refl 2781
law 2995
subst 2994 259 5 775 2996
addS 5 0
law 2998
subst 2991 2781 6 2997 2999
refl 474
law 3001
subst 2990 474 6 3000 3002
subst 2266 474 2735 2821 3003
refl 2987
law 3005
subst 2989 6 2735 3004 3006
+ 1 162
= 2652 3008
refl 2696
law 3010
subst 3009 6 2735 3004 3011
subst 2966 2987 2967 3007 3012
subst 2966 2967 2964 2986 3013
subst 2965 2696 2964 3014 3011
+ 51 51
+ 271 3016
+ 306 3016
= 3018 1
+ 51 2735
+ 5 3020
+ 51 2968
+ 17 3022
= 3023 1
spec 2752 2735 2753
subst 3024 2971 2964 2977 3025
+ 5 3016
+ 5 3027
+ 17 3016
+ 17 3029
= 3030 25
= 3029 1
+ 51 474
+ 51 2818
= 3034 368
refl 3033
law 3036
subst 3035 474 2735 2821 3037
spec 2752 51 2753
subst 3032 3033 3020 3038 3039
refl 3028
law 3041
subst 3031 3027 3020 3040 3042
spec 2434 3016 2439
subst 3019 3028 3021 3043 3044
subst 3019 3021 2964 3026 3045
= 2861 2432
= 1 3016
= 3016 1
+ 51 0
s 3050
= 3051 187
add0 51
law 3053
refl 3051
law 3055
subst 3052 3050 51 3054 3056
addS 51 0
law 3058
subst 3049 3051 310 3057 3059
refl 3016
law 3061
subst 3048 3016 310 3060 3062
refl 2896
law 3064
subst 3047 310 3016 3063 3065
subst 2960 3017 2964 3046 3066
subst 2960 2964 2696 3015 3067
mp 2959 2963 3068
mp 2866 2958 3069
mp 2706 2860 3070
mp 2661 2700 3071
= 2653 2652
imp 3073 83
all 3074
imp 3075 83
= 2670 2665
imp 3077 83
all 3078
imp 3079 83
imp 2674 2674
imp 3080 3081
+ 419 419
+ 3083 1
= 3084 17
imp 3085 83
all 3086
imp 3087 83
= 3084 5
imp 3089 83
all 3090
imp 3091 83
imp 102 3092
imp 3088 3093
all 3094
spec 119 2696 616
spec 3095 2696 3096
spec 3082 2681 3097
= 2696 2696
imp 2966 2674
spec 104 2696 616
spec 3100 2696 3101
mp 3099 3102 3011
mp 3076 3098 3103
= 346 311
imp 3105 83
all 3106
imp 3107 83
= 2653 219
imp 3109 83
all 3110
imp 3111 83
= 2670 216
imp 3113 83
all 3114
imp 3115 83
= 2933 5
imp 3117 83
all 3118
imp 3119 83
imp 3120 2674
imp 3116 3121
spec 3095 2415 3096
spec 3122 2681 3123
= 2670 989
imp 3125 83
all 3126
imp 3127 83
imp 1613 3128
imp 444 3129
= 420 212
imp 3131 83
all 3132
imp 3133 83
+ 419 17
+ 3135 1
+ 212 5
= 3136 3137
imp 3138 83
all 3139
imp 3140 83
imp 102 3141
imp 3134 3142
all 3143
= 1472 106
imp 3145 83
all 3146
imp 3147 83
+ 421 17
+ 3149 1
= 3150 129
imp 3151 83
all 3152
imp 3153 83
imp 102 3154
imp 3148 3155
all 3156
all 3157
spec 138 6 616
spec 3158 106 3159
spec 3144 6 3160
spec 3130 106 3161
mp 338 3162 616
mp 338 3163 616
mp 3112 3124 3164
= 2415 2681
= 219 1
imp 3167 3120
spec 104 2415 616
spec 3168 2681 3169
= 1 311
= 311 1
* 3016 106
* 3016 121
= 3174 1
* 51 106
+ 3176 3176
* 51 121
+ 3178 3178
= 3179 1
+ 106 3176
+ 121 3178
= 3182 122
spec 56 106 616
refl 3181
law 3185
subst 3183 3176 106 3184 3186
+ 1 3178
= 3179 3188
refl 3177
law 3190
subst 3189 3176 106 3184 3191
subst 3180 3181 2415 3187 3192
* 3016 1
+ 55 55
= 3194 3195
* 2735 1
+ 55 59
= 3197 3198
all 3199
spec 80 51 616
spec 3200 51 3201
spec 3196 106 3202
subst 3175 3177 2415 3193 3203
= 311 867
refl 2681
law 3206
subst 3205 310 3016 3063 3207
subst 3172 3173 2415 3204 3208
subst 3171 2681 2415 3209 3207
mp 3166 3170 3210
mp 3108 3165 3211
mp 2657 3104 3212
mp 2657 3072 3213
mp 356 2651 3214
intro 3215
intro 3216
intro 3217
intro 3218
gen 3219
gen 3220
gen 3221
gen 3222
gen 3223
mp 367 2402 3224
intro 3225
+ 5 121
s 3227
+ 3228 1
= 3229 219
imp 3230 83
all 3231
imp 3232 83
s 18
+ 3234 1
= 3235 989
imp 3236 83
all 3237
imp 3238 83
= 163 213
imp 3240 83
all 3241
imp 3242 83
imp 3239 3243
spec 304 1 616
spec 303 106 3245
spec 3244 106 3246
= 7 216
imp 3248 83
all 3249
imp 3250 83
+ 1 106
spec 1056 1 1057
= 1 817
refl 107
law 3255
subst 3254 107 5 616 3256
subst 462 107 3252 3253 3257
subst 1613 2681 2415 3209 616
subst 3251 5 3252 3258 3259
mp 3233 3247 3260
mp 319 616 3261
s 2415
* 121 3263
+ 3264 5
= 3265 1
+ 107 307
+ 817 2416
= 3268 1
+ 17 2416
= 2486 3270
refl 308
law 3272
subst 3271 5 107 3257 3273
subst 3269 308 121 616 3274
+ 2410 106
+ 2410 3276
+ 1 3277
= 1 3268
+ 3252 2411
+ 3227 2424
= 3281 1
+ 106 2411
+ 1 3283
+ 121 2424
+ 5 3285
= 3286 8
= 3285 1
+ 106 2410
+ 2410 3289
+ 121 2423
+ 2423 3291
= 3292 2460
spec 1056 2410 1057
refl 3290
law 3295
subst 3293 3289 3276 3294 3296
+ 121 2460
+ 2423 122
= 3298 3299
+ 213 8
+ 5 995
= 3301 3302
all 3303
spec 34 106 616
spec 3304 2410 3305
spec 3300 2410 3306
subst 3288 3290 3277 3297 3307
refl 3284
law 3309
subst 3287 3283 3277 3308 3310
+ 3227 1
+ 5 122
= 3312 3313
spec 22 106 2447
spec 3314 2411 3315
subst 3282 3284 3278 3311 3316
+ 3252 307
+ 3227 2416
= 3319 3312
refl 3318
law 3321
subst 3320 307 2411 2482 3322
= 3268 2486
refl 3267
law 3325
subst 3324 107 3252 3253 3326
subst 3269 3318 3280 3323 3327
subst 3269 3280 3278 3317 3328
subst 3279 3267 3278 3329 3326
+ 3277 1
+ 2423 121
+ 2423 3332
+ 3333 5
= 3334 1
+ 1 3276
+ 2410 3336
spec 2538 3276 2546
+ 3276 1
+ 2410 3339
+ 3332 5
+ 2423 3341
= 3342 2460
= 3341 1
+ 2410 3252
spec 2538 106 2546
+ 2410 107
+ 2423 817
= 3348 2460
refl 3347
law 3350
subst 3349 107 3252 3253 3351
+ 3332 1
= 3353 3299
spec 2566 106 2567
spec 3354 1 3355
subst 3344 3347 3345 3352 3356
subst 3344 3345 3336 3346 3357
refl 3340
law 3359
subst 3343 3339 3336 3358 3360
+ 3333 1
+ 2423 3353
= 3362 3363
spec 2566 3276 2567
spec 3364 1 3365
subst 3335 3340 3337 3361 3366
subst 3335 3337 3278 3338 3367
= 3265 13
= 3264 1
+ 51 306
* 106 3371
+ 51 2415
* 121 3373
= 3374 1
* 106 51
+ 3376 307
* 121 51
+ 3378 2416
= 3379 1
+ 106 307
+ 121 2416
= 3382 122
refl 3381
law 3384
subst 3383 307 2411 2482 3385
= 3379 2486
spec 53 106 616
refl 3377
law 3389
subst 3387 3376 106 3388 3390
subst 3380 3381 3283 3386 3391
* 121 368
+ 3378 708
= 3393 3394
spec 2478 51 2479
spec 3395 306 3396
subst 3375 3377 3283 3392 3397
subst 3375 3283 3277 3308 3398
= 3264 708
= 3263 1
+ 2415 51
= 3402 1
+ 106 368
+ 51 107
= 3404 3405
+ 121 8
= 3407 3313
all 3408
spec 34 17 616
spec 3409 51 3410
spec 3406 17 3411
+ 106 51
+ 106 3413
= 3414 107
= 107 3252
spec 15 17 616
spec 3416 51 3417
refl 2819
law 3419
subst 3415 2818 2968 3418 3420
+ 106 107
= 2908 3422
= 978 3407
all 3424
spec 23 17 616
spec 3425 17 3426
spec 3423 51 3427
subst 3403 2819 2972 3421 3428
subst 3403 2972 3371 3412 3429
= 1 3402
+ 306 0
s 3432
+ 2415 0
s 3434
= 3435 187
add0 306
law 3437
refl 3433
law 3439
subst 3436 3432 306 3438 3440
addS 306 0
law 3442
subst 3403 3433 320 3441 3443
refl 2811
law 3445
subst 3431 2811 320 3444 3446
subst 3401 2811 3371 3430 3447
refl 321
law 3449
subst 3400 320 3371 3448 3450
subst 3370 3372 3277 3399 3451
refl 322
law 3453
subst 3369 321 3277 3452 3454
subst 3266 3331 3278 3368 3455
subst 3266 3278 3267 3330 3456
subst 3266 3267 121 3275 3457
mp 323 3262 3458
intro 3459
intro 3460
intro 3461
intro 3462
gen 3463
gen 3464
gen 3465
gen 3466
gen 3467
mp 334 3226 3468
intro 3469
+ 296 5
+ 3471 1
= 3472 18
imp 3473 83
all 3474
imp 3475 83
+ 419 5
+ 3477 1
= 3478 129
imp 3479 83
all 3480
imp 3481 83
= 420 106
imp 3483 83
all 3484
imp 3485 83
imp 3482 3486
+ 421 5
+ 3488 1
= 3489 18
imp 3490 83
all 3491
imp 3492 83
= 1472 17
imp 3494 83
all 3495
imp 3496 83
imp 3493 3497
all 3498
spec 160 162 616
spec 3499 5 3500
spec 3487 1 3501
= 3472 290
imp 3503 83
all 3504
imp 3505 83
s 127
= 3136 3507
imp 3508 83
all 3509
imp 3510 83
+ 3507 1
= 3512 5
imp 3513 83
all 3514
imp 3515 83
= 3136 5
imp 3517 83
all 3518
imp 3519 83
imp 3516 3520
imp 3511 3521
+ 421 106
+ 3523 1
= 3524 17
imp 3525 83
all 3526
imp 3527 83
= 3524 5
imp 3529 83
all 3530
imp 3531 83
imp 102 3532
imp 3528 3533
all 3534
s 25
spec 119 163 616
spec 3535 3536 3537
spec 3522 8 3538
= 163 3536
= 3471 1
imp 3541 3520
spec 104 163 616
spec 3542 3536 3543
s 107
= 297 3545
spec 11 17 616
spec 3546 1 3547
mp 3540 3544 3548
mp 3506 3539 3549
mp 295 3550 616
mp 3476 3502 3551
intro 3552
gen 3553
gen 3554
gen 3555
mp 305 3470 3556
intro 3557
mp 278 616 616
+ 307 5
= 3560 1
* 5 17
+ 3562 3562
+ 1 3563
= 1 308
= 308 8
= 307 1
+ 69 69
= 2455 1
+ 3562 69
= 2458 2548
spec 760 5 761
refl 3570
law 3573
subst 3571 69 3562 3572 3574
+ 1 339
= 2455 3576
refl 3568
law 3578
subst 3577 69 3562 3572 3579
subst 3569 3570 3563 3575 3580
* 106 25
+ 339 480
= 3582 3583
* 121 8
+ 455 708
= 3585 3586
all 3587
spec 74 17 616
spec 3588 5 3589
spec 3584 5 3590
subst 3567 3568 3563 3581 3591
refl 273
law 3593
subst 3566 272 3563 3592 3594
subst 3565 273 3564 3595 3594
+ 3563 1
+ 2411 5
= 3598 1
+ 1 3562
+ 3562 3600
+ 2410 8
+ 5 2548
= 3602 3603
all 2538
spec 34 3562 616
spec 3605 1 3606
spec 3604 3562 3607
+ 3562 1
+ 3562 3609
+ 2410 2621
= 3611 2548
= 2548 2534
spec 15 3562 616
spec 3613 1 3614
refl 3610
law 3616
subst 3612 3609 3600 3615 3617
= 2528 2549
+ 2550 1
= 3620 2536
all 3621
spec 23 3562 616
spec 3622 3562 3623
spec 3619 1 3624
subst 3599 3610 3601 3618 3625
subst 3599 3601 3564 3608 3626
= 3560 13
refl 279
law 3629
subst 3628 272 3563 3592 3630
subst 3561 3597 3564 3627 3631
subst 3561 3564 273 3596 3632
subst 3561 273 106 616 3633
mp 280 3559 3634
intro 3635
intro 3636
intro 3637
gen 3638
gen 3639
gen 3640
gen 3641
mp 289 3558 3642
intro 3643
= 2992 1
= 122 5
imp 3646 83
all 3647
imp 3648 83
= 106 1
imp 1454 3650
imp 3649 3651
spec 208 17 616
spec 3652 5 3653
spec 109 1 616
mp 99 3655 616
intro 3656
mp 111 3654 3657
mp 249 3658 616
subst 959 17 5 3659 961
subst 3645 5 17 3660 775
intro 3661
mp 261 616 3662
refl 0
law 3664
intro 3665
mp 263 3663 3666
intro 3667
intro 3668
gen 3669
gen 3670
gen 3671
mp 270 3644 3672
intro 3673
mp 250 616 700
spec 244 1 616
+ 898 1
+ 0 17
= 3677 3678
imp 3679 83
all 3680
imp 3681 83
= 19 979
imp 3683 83
all 3684
imp 3685 83
= 25 0
imp 3687 83
all 3688
imp 3689 83
imp 3686 3690
spec 160 1 616
spec 159 0 3692
spec 3691 5 3693
= 107 3678
imp 3695 83
all 3696
imp 3697 83
= 3677 106
imp 3699 83
all 3700
imp 3701 83
+ 1045 1
= 3703 121
imp 3704 83
all 3705
imp 3706 83
= 3703 5
imp 3708 83
all 3709
imp 3710 83
imp 3649 3711
imp 3707 3712
= 972 17
imp 3714 83
all 3715
imp 3716 83
= 972 5
imp 3718 83
all 3719
imp 3720 83
imp 102 3721
imp 3717 3722
all 3723
spec 119 13 616
spec 3724 17 3725
spec 3713 979 3726
= 13 17
= 898 1
imp 3729 3711
spec 104 13 616
spec 3730 17 3731
= 1 18
refl 8
law 3734
subst 3733 8 13 934 3735
subst 3729 8 17 616 3736
mp 3728 3732 3737
mp 3702 3727 3738
= 25 3678
imp 3740 83
all 3741
imp 3742 83
imp 115 3649
imp 126 3744
imp 102 1075
imp 999 3746
all 3747
spec 119 17 616
spec 3748 5 3749
spec 3745 979 3750
mp 111 3751 616
= 5 979
spec 2020 979 2021
= 1 3678
spec 3 5 616
refl 979
law 3757
subst 3755 979 5 3756 3758
mp 3753 3754 3759
mp 3743 3752 3760
mp 3698 3739 3761
mp 3682 3694 3762
mp 243 3676 3763
intro 3764
mp 251 3675 3765
intro 3766
intro 3767
gen 3768
gen 3769
gen 3770
mp 258 3674 3771
intro 3772
spec 208 1 616
spec 207 0 3774
mp 243 3775 616
mp 96 3776 2383
intro 3777
gen 3778
mp 245 3773 3779
intro 3780
+ 225 219
+ 228 219
= 3782 3783
+ 1215 1215
+ 3785 121
+ 3786 5
+ 3787 1
+ 224 17
+ 3789 1
= 3788 3790
= 3787 3789
imp 3791 3792
+ 1479 1479
+ 3794 213
+ 3795 17
+ 3796 1
= 3797 8
= 3796 5
imp 3798 3799
all 3800
spec 40 225 616
spec 3801 228 3802
spec 3793 219 3803
+ 3787 216
= 3805 1
+ 211 211
+ 3807 106
+ 3808 1
+ 1215 213
+ 3810 3810
+ 3811 121
+ 3812 5
= 3813 1
+ 214 214
+ 3815 106
+ 3816 1
+ 210 212
+ 3818 3818
+ 3819 121
+ 3820 5
= 3821 1
+ 226 218
+ 226 121
+ 3824 5
+ 223 3825
= 3826 1
+ 226 221
+ 217 17
+ 223 3829
= 3830 1
+ 121 226
+ 121 3832
+ 17 3833
+ 5 3834
+ 3789 216
= 1 3836
= 3836 1
+ 17 226
+ 5 3839
+ 3840 219
+ 106 223
+ 17 3842
+ 3843 216
= 3844 1
+ 3839 219
+ 5 3846
+ 3842 216
+ 17 3848
= 3849 25
= 3848 1
+ 226 219
+ 17 3852
+ 223 216
+ 106 3854
= 3855 107
= 3854 1
+ 121 212
+ 121 3858
+ 212 3859
+ 213 210
+ 213 3861
+ 210 3862
= 3863 1
+ 212 3858
+ 121 3865
+ 210 3861
+ 213 3867
= 3868 995
+ 210 995
+ 213 1200
= 3870 3871
+ 1215 8
+ 5 1216
= 3873 3874
all 3875
spec 34 212 616
spec 3876 121 3877
spec 3872 212 3878
refl 3866
law 3880
subst 3869 3865 3832 3879 3881
spec 3872 3858 3878
subst 3864 3866 3833 3882 3883
+ 212 219
+ 212 3885
+ 210 216
+ 210 3887
= 3888 1200
= 3887 1
+ 212 121
+ 121 3891
+ 210 213
+ 213 3893
= 3894 995
+ 1 210
= 1200 3896
spec 15 212 616
spec 3897 121 3898
refl 3892
law 3900
subst 3895 3891 3858 3899 3901
spec 3872 121 3878
subst 3890 3892 3859 3902 3903
refl 3886
law 3905
subst 3889 3885 3859 3904 3906
+ 223 1
+ 210 1200
= 3908 3909
+ 1215 5
+ 3911 1
= 3912 3873
all 3913
spec 23 212 616
spec 3914 212 3915
spec 3910 219 3916
subst 3857 3886 3860 3907 3917
subst 3857 3860 3833 3884 3918
refl 3853
law 3920
subst 3856 3852 3833 3919 3921
+ 3842 1
+ 106 3908
= 3923 3924
spec 3425 226 3426
spec 3925 219 3926
subst 3851 3853 3834 3922 3927
refl 3847
law 3929
subst 3850 3846 3834 3928 3930
+ 3843 1
+ 17 3923
= 3932 3933
spec 2437 3839 2438
spec 3934 219 3935
subst 3845 3847 3835 3931 3936
+ 1 216
= 3836 3938
= 3789 1
+ 3839 5
+ 3842 17
= 3942 1
+ 5 226
+ 17 3944
+ 106 25
+ 17 107
= 3946 3947
spec 3409 5 3410
spec 3948 226 3949
+ 226 5
+ 17 3951
+ 223 17
+ 106 3953
= 3954 107
= 3953 1
+ 5 212
+ 212 3957
+ 210 25
+ 17 1200
= 3959 3960
spec 3876 5 3877
spec 3961 212 3962
+ 212 3137
+ 210 17
+ 210 3965
= 3966 1200
spec 3897 5 3898
refl 3964
law 3969
subst 3967 3137 3957 3968 3970
spec 3910 5 3916
subst 3956 3964 3958 3971 3972
subst 3956 3958 3944 3963 3973
refl 3952
law 3975
subst 3955 3951 3944 3974 3976
spec 3925 5 3926
subst 3943 3952 3945 3977 3978
subst 3943 3945 3840 3950 3979
= 3789 42
= 224 1
+ 17 212
+ 212 3983
+ 210 107
+ 106 1200
= 3985 3986
spec 3876 17 3877
spec 3987 212 3988
+ 212 17
+ 212 3990
+ 210 106
+ 210 3992
= 3993 1200
spec 3897 17 3898
refl 3991
law 3996
subst 3994 3990 3983 3995 3997
spec 3910 17 3916
subst 3982 3991 3984 3998 3999
subst 3982 3984 3839 3989 4000
refl 228
law 4002
subst 3981 227 3839 4001 4003
subst 3940 3941 3840 3980 4004
refl 3783
law 4006
subst 3939 228 3840 4005 4007
subst 3838 3841 3835 3937 4008
subst 3837 3783 3835 4009 4007
+ 17 219
+ 5 4011
+ 226 4012
+ 106 216
+ 17 4014
+ 223 4015
= 4016 1
+ 17 3859
+ 5 4018
+ 212 4019
+ 106 3862
+ 17 4021
+ 210 4022
= 4023 1
+ 212 4018
+ 5 4025
+ 210 4021
+ 17 4027
= 4028 25
= 4027 1
+ 17 3860
+ 106 3863
= 4032 107
refl 4031
law 4034
subst 4033 3860 3833 3884 4035
spec 3987 3859 3988
subst 4030 4031 3834 4036 4037
refl 4026
law 4039
subst 4029 4025 3834 4038 4040
spec 3961 4018 3962
subst 4024 4026 3835 4041 4042
+ 212 4012
+ 212 4044
+ 210 4015
+ 210 4046
= 4047 1200
= 4046 1
+ 212 4011
+ 5 4050
+ 210 4014
+ 17 4052
= 4053 25
= 4052 1
+ 17 3885
+ 106 3887
= 4057 107
refl 4056
law 4059
subst 4058 3885 3859 3904 4060
spec 3987 219 3988
subst 4055 4056 4018 4061 4062
refl 4051
law 4064
subst 4054 4050 4018 4063 4065
spec 3961 4011 3962
subst 4049 4051 4019 4066 4067
refl 4045
law 4069
subst 4048 4044 4019 4068 4070
spec 3910 4012 3916
subst 4017 4045 4020 4071 4072
subst 4017 4020 3835 4043 4073
= 3830 3908
= 3829 1
+ 4011 5
+ 4014 17
= 4078 1
+ 5 219
+ 17 4080
spec 3948 219 3949
+ 17 2925
+ 106 2938
= 4084 107
= 2938 1
+ 121 3227
+ 213 25
+ 17 995
= 4088 4089
+ 212 8
+ 5 1188
= 4091 4092
all 4093
spec 34 121 616
spec 4094 5 4095
spec 4090 121 4096
+ 121 817
+ 213 17
+ 213 4099
= 4100 995
= 995 1568
spec 15 121 616
spec 4102 5 4103
refl 4098
law 4105
subst 4101 817 3227 4104 4106
+ 213 995
= 2933 4108
+ 3137 1
= 4110 4091
all 4111
spec 23 121 616
spec 4112 121 4113
spec 4109 5 4114
subst 4086 4098 4087 4107 4115
subst 4086 4087 4080 4097 4116
refl 4083
law 4118
subst 4085 2925 4080 4117 4119
+ 4014 1
+ 106 2933
= 4121 4122
spec 3425 219 3426
spec 4123 5 4124
subst 4079 4083 4081 4120 4125
subst 4079 4081 4012 4082 4126
= 3829 42
= 217 1
+ 17 121
+ 121 4130
+ 213 107
+ 106 995
= 4132 4133
spec 4094 17 4095
spec 4134 121 4135
+ 121 127
+ 213 106
+ 213 4138
= 4139 995
spec 4102 17 4103
refl 4137
law 4142
subst 4140 127 4130 4141 4143
spec 4109 17 4114
subst 4129 4137 4131 4144 4145
subst 4129 4131 4011 4136 4146
refl 221
law 4148
subst 4128 220 4011 4147 4149
subst 4076 4077 4012 4127 4150
refl 3828
law 4152
subst 4075 221 4012 4151 4153
subst 3831 4013 3835 4074 4154
subst 3831 3835 3783 4010 4155
= 3908 3830
= 1 3825
refl 218
law 4159
subst 4158 218 221 616 4160
subst 4157 221 218 4161 4153
subst 3827 3828 3783 4156 4162
+ 213 226
+ 213 4164
+ 106 4165
+ 1 4166
= 1 3826
+ 1 4014
+ 226 4169
+ 5 3832
+ 223 4171
= 4172 1
+ 213 1032
+ 106 4174
+ 1 4175
+ 212 4176
+ 212 210
+ 212 4178
+ 121 4179
+ 5 4180
+ 210 4181
= 4182 1
+ 212 4175
+ 1 4184
+ 210 4180
+ 5 4186
= 4187 8
= 4186 1
+ 212 4174
+ 106 4190
+ 210 4179
+ 121 4192
= 4193 122
= 4192 1
+ 212 1032
+ 213 4196
+ 210 4178
+ 212 4198
= 4199 1188
+ 210 1188
+ 212 1200
= 4201 4202
spec 3876 213 3877
spec 4203 212 4204
refl 4197
law 4206
subst 4200 4196 4164 4205 4207
spec 4203 1032 4204
subst 4195 4197 4165 4208 4209
refl 4191
law 4211
subst 4194 4190 4165 4210 4212
+ 210 122
+ 121 1200
= 4214 4215
spec 3876 106 3877
spec 4216 4174 4217
subst 4189 4191 4166 4213 4218
refl 4185
law 4220
subst 4188 4184 4166 4219 4221
+ 210 8
+ 5 1200
= 4223 4224
spec 3876 1 3877
spec 4225 4175 4226
subst 4183 4185 4167 4222 4227
+ 212 4169
+ 212 4229
+ 210 4171
+ 210 4231
= 4232 1200
= 4231 1
+ 212 4014
+ 1 4235
+ 210 3832
+ 5 4237
= 4238 8
= 4237 1
+ 212 216
+ 106 4241
+ 210 226
+ 121 4243
= 4244 122
= 4243 1
+ 213 214
+ 212 3818
= 4248 1188
spec 3897 213 3898
refl 4247
law 4251
subst 4249 214 1032 4250 4252
spec 4203 213 4204
subst 4246 4247 4174 4253 4254
refl 4242
law 4256
subst 4245 4241 4174 4255 4257
spec 4216 216 4217
subst 4240 4242 4175 4258 4259
refl 4236
law 4261
subst 4239 4235 4175 4260 4262
spec 4225 4014 4226
subst 4234 4236 4176 4263 4264
refl 4230
law 4266
subst 4233 4229 4176 4265 4267
spec 3910 4169 3916
subst 4173 4230 4177 4268 4269
subst 4173 4177 4167 4228 4270
= 3826 3908
= 3825 1
+ 3832 5
= 4274 1
+ 106 3938
spec 3304 1 3305
spec 3408 216 4277
+ 121 3951
= 4279 122
= 3951 1
+ 213 1568
all 4225
spec 34 213 616
spec 4283 1 4284
spec 4093 213 4285
= 3964 1188
+ 1 212
= 1188 4288
spec 15 213 616
spec 4289 1 4290
refl 4108
law 4292
subst 4287 995 1568 4291 4293
+ 226 1
+ 212 1188
= 4295 4296
+ 210 5
+ 4298 1
= 4299 4223
all 4300
spec 23 213 616
spec 4301 213 4302
spec 4297 1 4303
subst 4281 4108 4282 4294 4304
subst 4281 4282 3938 4286 4305
refl 4122
law 4307
subst 4280 2933 3938 4306 4308
+ 3832 1
+ 121 4295
= 4310 4311
= 990 3301
all 4313
spec 23 106 616
spec 4314 216 4315
spec 4312 1 4316
subst 4275 4122 4276 4309 4317
subst 4275 4276 4169 4278 4318
= 3825 13
= 3824 1
+ 106 213
+ 213 4322
+ 212 122
+ 121 1188
= 4324 4325
spec 4283 106 4284
spec 4326 213 4327
+ 212 3891
= 4329 1188
spec 4289 106 4290
refl 4139
law 4332
subst 4330 4138 4322 4331 4333
spec 4297 106 4303
subst 4321 4139 4323 4334 4335
subst 4321 4323 4014 4328 4336
subst 4320 217 4014 4337 4160
subst 4273 4121 4169 4319 4338
refl 3823
law 4340
subst 4272 218 4169 4339 4341
subst 3827 4170 4167 4271 4342
subst 4168 3823 4167 4343 4341
+ 4166 1
+ 212 223
+ 212 4346
+ 121 4347
+ 4348 5
= 4349 1
+ 1 4165
+ 106 4351
spec 3408 4165 4277
+ 4165 1
+ 106 4354
+ 4347 5
+ 121 4356
= 4357 122
= 4356 1
+ 1 4164
+ 213 4360
spec 4093 4164 4285
+ 4164 1
+ 213 4363
+ 4346 5
+ 212 4365
= 4366 1188
= 4365 1
+ 1 226
+ 213 4369
spec 4093 226 4285
+ 213 4295
+ 223 5
+ 212 4373
= 4374 1188
= 4373 1
+ 212 4288
spec 4225 212 4226
+ 210 4298
= 4379 1200
spec 3897 1 3898
refl 4296
law 4382
subst 4380 1188 4288 4381 4383
spec 3910 1 3916
subst 4376 4296 4377 4384 4385
subst 4376 4377 4369 4378 4386
refl 4372
law 4388
subst 4375 4295 4369 4387 4389
+ 4346 1
+ 212 3908
= 4391 4392
spec 4301 226 4302
spec 4393 1 4394
subst 4368 4372 4370 4390 4395
subst 4368 4370 4360 4371 4396
refl 4364
law 4398
subst 4367 4363 4360 4397 4399
+ 4347 1
+ 212 4391
= 4401 4402
spec 4301 4164 4302
spec 4403 1 4404
subst 4359 4364 4361 4400 4405
subst 4359 4361 4351 4362 4406
refl 4355
law 4408
subst 4358 4354 4351 4407 4409
+ 4348 1
+ 121 4401
= 4411 4412
spec 4314 4165 4315
spec 4413 1 4414
subst 4350 4355 4352 4410 4415
subst 4350 4352 4167 4353 4416
= 3821 13
= 3820 1
+ 4165 106
+ 4347 121
= 4421 1
+ 106 4164
+ 213 4423
spec 4326 4164 4327
+ 4164 106
+ 213 4426
+ 4346 121
+ 212 4428
= 4429 1188
= 4428 1
+ 106 226
+ 213 4432
spec 4326 226 4327
+ 226 106
+ 213 4435
+ 223 121
+ 212 4437
= 4438 1188
= 4437 1
+ 106 212
+ 212 4441
spec 4216 212 4217
+ 212 106
+ 212 4444
+ 210 211
= 4446 1200
spec 3897 106 3898
refl 4445
law 4449
subst 4447 4444 4441 4448 4450
spec 3910 106 3916
subst 4440 4445 4442 4451 4452
subst 4440 4442 4432 4443 4453
refl 4436
law 4455
subst 4439 4435 4432 4454 4456
spec 4393 106 4394
subst 4431 4436 4433 4457 4458
subst 4431 4433 4423 4434 4459
refl 4427
law 4461
subst 4430 4426 4423 4460 4462
spec 4403 106 4404
subst 4422 4427 4424 4463 4464
subst 4422 4424 4166 4425 4465
= 3820 1055
= 3819 1
+ 1032 1032
+ 4178 4178
= 4470 1
+ 4178 1
= 4472 4202
spec 4301 212 4302
spec 4473 1032 4474
subst 4471 4197 4165 4208 4475
+ 1032 214
+ 4178 3818
= 4478 4472
refl 4477
law 4480
subst 4479 214 1032 4250 4481
+ 1 3818
= 3819 4483
refl 3815
law 4485
subst 4484 214 1032 4250 4486
subst 4468 4477 4469 4482 4487
subst 4468 4469 4165 4476 4488
refl 3816
law 4490
subst 4467 3815 4165 4489 4491
subst 4419 4420 4166 4466 4492
refl 3817
law 4494
subst 4418 3816 4166 4493 4495
subst 3822 4345 4167 4417 4496
subst 3822 4167 3823 4344 4497
subst 3822 3823 3783 4163 4498
+ 2643 121
+ 4500 5
= 4501 3821
= 1 3810
refl 211
law 4504
subst 4503 211 214 616 4505
subst 4502 214 211 4506 4495
subst 3814 3817 3783 4499 4507
+ 121 223
+ 121 4509
+ 106 4510
+ 1 4511
= 1 3813
+ 4511 1
+ 213 3785
+ 213 4515
+ 121 4516
+ 4517 5
= 4518 1
+ 1 4510
+ 106 4520
spec 3408 4510 4277
+ 4510 1
+ 106 4523
+ 4516 5
+ 121 4525
= 4526 122
= 4525 1
+ 1 4509
+ 121 4529
spec 4094 1 4095
spec 3303 4509 4531
+ 4509 1
+ 121 4533
+ 4515 5
+ 213 4535
= 4536 995
= 4535 1
+ 1 223
+ 121 4539
spec 3303 223 4531
+ 121 3908
+ 3785 5
+ 213 4543
= 4544 995
= 4543 1
+ 210 3896
+ 1479 8
+ 1479 1
+ 5 4549
= 4548 4550
all 4551
spec 34 210 616
spec 4552 1 4553
spec 3875 210 4554
+ 1215 3911
= 4556 1216
+ 1 1215
= 1216 4558
spec 15 210 616
spec 4559 1 4560
refl 3909
law 4562
subst 4557 1200 3896 4561 4563
+ 3785 1
+ 1215 1216
= 4565 4566
+ 1479 5
+ 4568 1
= 4569 4548
all 4570
spec 23 210 616
spec 4571 210 4572
spec 4567 1 4573
subst 4546 3909 4547 4564 4574
subst 4546 4547 4539 4555 4575
refl 4542
law 4577
subst 4545 3908 4539 4576 4578
+ 4515 1
+ 213 4565
= 4580 4581
spec 4112 223 4113
spec 4582 1 4583
subst 4538 4542 4540 4579 4584
subst 4538 4540 4529 4541 4585
refl 4534
law 4587
subst 4537 4533 4529 4586 4588
+ 4516 1
+ 213 4580
= 4590 4591
spec 4112 4509 4113
spec 4592 1 4593
subst 4528 4534 4530 4589 4594
subst 4528 4530 4520 4532 4595
refl 4524
law 4597
subst 4527 4523 4520 4596 4598
+ 4517 1
+ 121 4590
= 4600 4601
spec 4314 4510 4315
spec 4602 1 4603
subst 4519 4524 4521 4599 4604
subst 4519 4521 4512 4522 4605
= 3813 13
= 3812 1
+ 4510 106
+ 4516 121
= 4610 1
+ 106 4509
+ 121 4612
+ 213 122
+ 121 995
= 4614 4615
spec 4094 106 4095
spec 4616 4509 4617
+ 4509 106
+ 121 4619
+ 4515 121
+ 213 4621
= 4622 995
= 4621 1
+ 121 3842
spec 4616 223 4617
+ 121 224
+ 213 3786
= 4628 995
= 3786 1
+ 106 210
+ 210 4631
+ 1215 122
+ 121 1216
= 4633 4634
spec 4552 106 4553
spec 4635 210 4636
+ 1215 121
+ 1215 4638
= 4639 1216
spec 4559 106 4560
refl 3993
law 4642
subst 4640 3992 4631 4641 4643
spec 4567 106 4573
subst 4630 3993 4632 4644 4645
subst 4630 4632 3842 4637 4646
refl 4627
law 4648
subst 4629 224 3842 4647 4649
spec 4582 106 4583
subst 4624 4627 4625 4650 4651
subst 4624 4625 4612 4626 4652
refl 4620
law 4654
subst 4623 4619 4612 4653 4655
spec 4592 106 4593
subst 4611 4620 4613 4656 4657
subst 4611 4613 4511 4618 4658
= 3812 1055
= 3811 1
+ 121 210
+ 4662 4662
+ 213 1215
+ 4664 4664
= 4665 1
+ 210 4662
+ 121 4667
+ 1215 4664
+ 213 4669
= 4670 995
+ 1215 995
+ 213 1216
= 4672 4673
spec 4552 121 4553
spec 4674 210 4675
refl 4668
law 4677
subst 4671 4667 4509 4676 4678
+ 4664 1
= 4680 4673
spec 4112 210 4113
spec 4681 4662 4682
subst 4666 4668 4510 4679 4683
+ 4662 211
+ 4664 3810
= 4686 4680
spec 4559 121 4560
refl 4685
law 4689
subst 4687 211 4662 4688 4690
+ 1 3810
= 3811 4692
refl 3807
law 4694
subst 4693 211 4662 4688 4695
subst 4661 4685 4663 4691 4696
subst 4661 4663 4510 4684 4697
refl 3808
law 4699
subst 4660 3807 4510 4698 4700
subst 4608 4609 4511 4659 4701
refl 3809
law 4703
subst 4607 3808 4511 4702 4704
subst 3814 4514 4512 4606 4705
subst 4513 3809 4512 4706 4704
+ 1 3842
+ 4708 219
+ 121 3785
+ 5 4710
+ 4711 216
= 4712 1
+ 3842 219
+ 1 4714
+ 4710 216
+ 5 4716
= 4717 8
= 4716 1
+ 223 219
+ 106 4720
+ 3785 216
+ 121 4722
= 4723 122
= 4722 1
+ 121 4662
+ 210 4726
+ 213 4664
+ 1215 4728
= 4729 1
spec 4674 4662 4675
subst 4730 4668 4510 4679 4731
+ 210 219
+ 210 4733
+ 1215 216
+ 1215 4735
= 4736 1216
= 4735 1
+ 121 211
+ 213 3810
= 4740 995
refl 4739
law 4742
subst 4741 211 4662 4688 4743
spec 4674 121 4675
subst 4738 4739 4726 4744 4745
refl 4734
law 4747
subst 4737 4733 4726 4746 4748
spec 4567 219 4573
subst 4725 4734 4727 4749 4750
subst 4725 4727 4510 4732 4751
refl 4721
law 4753
subst 4724 4720 4510 4752 4754
+ 4710 1
+ 121 4565
= 4756 4757
spec 4314 223 4315
spec 4758 219 4759
subst 4719 4721 4511 4755 4760
refl 4715
law 4762
subst 4718 4714 4511 4761 4763
+ 4711 1
+ 5 4756
= 4765 4766
spec 22 3842 2447
spec 4767 219 4768
subst 4713 4715 4512 4764 4769
= 3805 3938
= 3787 1
+ 4710 5
= 4773 1
+ 106 4539
spec 3408 223 4277
+ 121 4543
= 4777 122
refl 3924
law 4779
subst 4778 3908 4539 4576 4780
spec 4758 1 4759
subst 4774 3924 4775 4781 4782
subst 4774 4775 4708 4776 4783
= 3787 13
refl 225
law 4786
subst 4785 224 3842 4647 4787
subst 4772 3923 4708 4784 4788
refl 3782
law 4790
subst 4771 225 4708 4789 4791
subst 3806 4709 4512 4770 4792
subst 3806 4512 3809 4707 4793
subst 3806 3809 3783 4508 4794
mp 3784 3804 4795
intro 4796
intro 4797
gen 4798
gen 4799
gen 4800
gen 4801
gen 4802
gen 4803
gen 4804
gen 4805
mp 239 3781 4806
intro 4807
= 163 17
imp 4809 83
all 4810
imp 4811 83
spec 175 5 616
imp 102 1613
imp 301 4814
= 420 17
imp 4816 83
all 4817
imp 4818 83
imp 102 1378
imp 4819 4820
all 4821
spec 119 6 616
spec 4822 1 4823
spec 4815 5 4824
imp 463 1613
imp 115 4826
spec 204 5 616
spec 4827 1 4828
mp 102 4829 616
mp 181 4830 616
mp 180 4825 4831
mp 198 4832 616
mp 4812 4813 4833
intro 4834
dne 4835
intro 4836
intro 4837
gen 4838
gen 4839
mp 209 4808 4840
intro 4841
mp 186 2388 616
spec 3484 1 616
= 3477 1
= 1 127
refl 129
law 4847
subst 4846 129 17 616 4848
subst 959 17 129 4849 961
= 3477 122
+ 51 3252
+ 106 187
+ 121 6
= 1 4854
= 4854 1
+ 121 2735
= 4857 1
+ 51 817
= 4859 368
refl 3405
law 4861
subst 4860 107 3252 3253 4862
+ 121 368
+ 51 122
= 4864 4865
spec 3304 51 3305
spec 4866 1 4867
subst 4858 3405 4852 4863 4868
= 4854 122
refl 4853
law 4871
subst 4870 187 368 2794 4872
subst 4856 3404 4852 4869 4873
subst 4855 4853 4852 4874 4872
+ 51 106
+ 4876 1
+ 51 121
+ 4878 5
= 4879 1
+ 4878 1
= 4881 4865
spec 2982 106 2983
spec 4882 1 4883
subst 4880 3405 4852 4863 4884
= 3477 13
= 419 1
spec 1056 51 1057
+ 121 51
= 1 4889
= 4889 1
+ 106 0
s 4892
+ 121 0
s 4894
= 4895 187
add0 106
law 4897
refl 4893
law 4899
subst 4896 4892 106 4898 4900
addS 106 0
law 4902
subst 4891 4893 296 4901 4903
refl 3413
law 4905
subst 4890 3413 296 4904 4906
subst 4887 3413 4876 4888 4907
refl 297
law 4909
subst 4886 296 4876 4908 4910
subst 4845 4877 4852 4885 4911
subst 4845 4852 4853 4875 4912
subst 4851 187 5 2059 4913
subst 4845 129 17 4850 4914
mp 298 4844 4915
intro 4916
mp 3486 616 4917
intro 4918
gen 4919
mp 190 4843 4920
intro 4921
dne 4922
mp 301 616 4923
intro 4924
= 106 107
= 1 4892
add0 17
law 4928
refl 2992
law 4930
subst 4927 2992 17 4929 4931
subst 4926 0 1 2395 4932
subst 3650 25 5 616 4933
mp 37 616 4934
intro 4935
dne 4936
mp 301 616 4937
intro 4938
mp 186 4925 4939
intro 4940
dne 4941
mp 301 616 4942
intro 4943
gen 4944
mp 101 616 4945
intro 4946
dne 4947
intro 4948
intro 4949
gen 4950
gen 4951
mp 205 4842 4952
intro 4953
imp 180 83
= 8 162
imp 4956 83
all 4957
imp 4958 83
imp 4955 4959
all 4960
imp 200 4961
all 4962
imp 96 83
imp 4964 243
all 4965
ind 200
mp 96 616 2383
intro 4968
dne 4969
intro 4970
gen 4971
mp 4966 4967 4972
= 25 296
imp 4974 83
all 4975
imp 4976 83
= 8 419
imp 4978 83
all 4979
imp 4980 83
spec 168 17 2954
imp 3649 83
imp 4983 1454
spec 4984 1 616
imp 3649 1408
spec 169 17 616
spec 4986 1 4987
mp 115 4988 616
subst 1378 187 5 2059 4989
mp 301 616 4990
intro 4991
mp 1237 4985 4992
mp 1241 4982 4993
subst 4981 187 5 2059 4994
mp 4977 616 4995
intro 4996
gen 4997
mp 190 4843 4998
intro 4999
dne 5000
mp 4959 616 5001
intro 5002
= 8 296
imp 5004 83
all 5005
imp 5006 83
spec 96 6 616
subst 5007 0 1 2395 5008
mp 4959 616 5009
intro 5010
mp 186 5003 5011
intro 5012
dne 5013
intro 5014
gen 5015
intro 5016
gen 5017
mp 4963 4973 5018
mp 201 4954 5019
intro 5020
= 187 0
imp 5022 83
= 6 187
imp 5024 83
all 5025
imp 5026 83
imp 5023 5027
imp 192 5028
all 5029
imp 262 83
= 0 187
imp 5032 83
all 5033
imp 5034 83
imp 5031 5035
ind 192
mp 262 616 3665
intro 5038
dne 5039
intro 5040
mp 5036 5037 5041
= 187 187
spec 5025 1 616
refl 187
law 5045
mp 5043 5044 5046
intro 5047
intro 5048
intro 5049
gen 5050
mp 5030 5042 5051
mp 193 5021 5052
intro 5053
mp 180 4825 616
spec 104 1 616
spec 103 5 5056
subst 2056 5 1 616 2058
mp 2015 5057 5058
mp 198 5055 5059
mp 4812 4813 5060
intro 5061
intro 5062
gen 5063
gen 5064
mp 184 5054 5065
intro 5066
nz 1
law 5068
+ 5 187
= 5070 259
+ 1 6
= 5072 2779
= 6 0
imp 5073 5074
= 3008 13
= 162 5
imp 5076 5077
all 5078
spec 46 187 616
spec 5079 0 5080
spec 5075 5 5081
+ 17 6
= 5083 1
+ 162 5
= 5085 1
= 1 2992
refl 259
law 5088
subst 5087 259 5 775 5089
subst 5086 5 259 5090 616
= 1 5085
+ 2968 5
= 5093 1
spec 2979 1 2984
subst 5094 2762 2738 2767 5095
= 5085 13
refl 7
law 5098
subst 5097 6 2735 3004 5099
subst 5086 2980 2738 5096 5100
subst 5092 7 2738 5101 5099
= 5083 25
refl 5070
law 5104
subst 5103 187 368 2794 5105
subst 5084 2756 2738 2769 5106
subst 5084 2738 7 5102 5107
subst 5084 7 259 5091 5108
mp 5071 5082 5109
mp 5022 5069 5110
mp 83 616 5111
intro 5112
gen 5113
mp 173 616 5114
intro 5115
dne 5116
intro 5117
gen 5118
mp 176 5067 5119
intro 5120
spec 1443 1 616
= 3471 187
= 1 129
refl 25
law 5125
subst 5124 25 5 616 5126
subst 2056 5 25 5127 2058
+ 51 42
= 1 290
= 290 1
+ 42 51
+ 5 106
+ 5133 51
= 5134 1
+ 1 2968
spec 2805 17 2807
+ 1 2818
+ 5 3413
= 5139 8
refl 5138
law 5141
subst 5140 2818 2968 3418 5142
+ 5133 1
= 5144 2490
spec 22 17 2447
spec 5145 51 5146
subst 5135 5138 5136 5143 5147
subst 5135 5136 5129 5137 5148
s 42
= 1 5134
+ 42 0
s 5152
+ 5133 0
s 5154
= 5155 187
add0 42
law 5157
refl 5153
law 5159
subst 5156 5152 42 5158 5160
addS 42 0
law 5162
subst 5135 5153 5150 5161 5163
refl 5132
law 5165
subst 5151 5132 5150 5164 5166
= 290 187
spec 3416 1 3417
refl 3536
law 5170
subst 5168 25 42 5169 5171
subst 5131 5150 5132 5167 5172
subst 5131 5132 5129 5149 5173
subst 5130 3536 5129 5174 5171
+ 4876 5
= 5176 1
+ 51 129
= 5178 368
refl 2751
law 5180
subst 5179 25 42 5169 5181
= 4877 3405
spec 2982 17 2983
spec 5183 1 5184
subst 5177 2751 5129 5182 5185
= 3471 13
= 296 1
= 1 3413
= 3413 1
= 4893 187
refl 2993
law 5192
subst 5191 2992 17 4929 5193
addS 17 0
law 5195
subst 5190 2993 162 5194 5196
refl 2818
law 5198
subst 5189 2818 162 5197 5199
subst 5188 2818 2968 3418 5200
refl 163
law 5202
subst 5187 162 2968 5201 5203
subst 3541 2978 5129 5186 5204
subst 3541 5129 3536 5175 5205
subst 5123 25 5 5128 5206
mp 164 5122 5207
intro 5208
mp 1445 616 5209
intro 5210
gen 5211
mp 101 616 5212
intro 5213
dne 5214
intro 5215
gen 5216
gen 5217
mp 170 5121 5218
intro 5219
spec 124 1 616
+ 107 5
= 5222 18
= 978 107
= 817 106
imp 5224 5225
+ 4099 1
= 5227 8
= 4099 5
imp 5228 5229
all 5230
spec 40 107 616
spec 5231 17 5232
spec 5226 5 5233
+ 817 17
= 5235 1
+ 1 5133
+ 127 5
= 1 5238
= 5238 1
+ 4130 5
= 5241 1
+ 5 3252
spec 32 106 2494
+ 17 817
= 5245 25
refl 2490
law 5247
subst 5246 107 3252 3253 5248
+ 4130 1
+ 17 122
= 5250 5251
spec 2437 106 2438
spec 5252 1 5253
subst 5242 2490 5243 5249 5254
subst 5242 5243 5237 5244 5255
= 5238 13
spec 1056 5 1057
refl 153
law 5259
subst 5257 129 5133 5258 5260
subst 5240 5144 5237 5256 5261
subst 5239 153 5237 5262 5260
+ 3252 5
+ 3227 17
= 5265 1
+ 1 129
+ 5 127
= 5268 8
refl 5267
law 5270
subst 5269 129 5133 5258 5271
spec 3314 5 3315
subst 5266 5267 5237 5272 5273
= 5235 42
refl 5222
law 5276
subst 5275 107 3252 3253 5277
subst 5236 5264 5237 5274 5278
subst 5236 5237 153 5263 5279
subst 5236 153 18 616 5280
mp 5223 5234 5281
mp 108 5221 5282
intro 5283
mp 126 616 5284
intro 5285
gen 5286
mp 156 616 5287
intro 5288
dne 5289
intro 5290
gen 5291
gen 5292
gen 5293
mp 161 5220 5294
intro 5295
* 213 106
+ 5297 1
= 5298 140
imp 5299 83
all 5300
imp 5301 83
* 212 121
+ 5303 1
= 5304 5297
imp 5305 83
all 5306
imp 5307 83
* 5 106
+ 5309 708
+ 5297 5310
= 5311 140
spec 5306 5310 616
* 17 121
+ 5314 64
+ 5303 5315
= 5316 759
= 1 3990
refl 989
law 5319
subst 5318 989 121 616 5320
subst 1579 121 989 5321 1581
* 3990 5
+ 5314 5323
+ 5303 5324
* 3990 1
= 5325 5326
subst 3254 107 17 616 3256
subst 959 17 107 5328 961
= 5325 1
* 106 213
+ 5309 5331
+ 1642 5332
+ 64 5333
* 989 107
* 3990 817
= 1 5336
= 5336 1
+ 5 213
* 5339 3252
* 3983 3227
= 5341 1
+ 64 5309
+ 1642 5331
+ 5343 5344
+ 3562 5314
* 5 212
* 121 212
+ 5347 5348
+ 5346 5349
= 5350 1
+ 5309 5344
+ 64 5352
+ 5314 5349
+ 3562 5354
= 5355 3609
+ 5347 1
+ 5314 5357
+ 5314 1
+ 5347 5359
= 5358 5360
+ 5331 8
+ 5331 1
+ 5 5363
= 5362 5364
all 5365
spec 34 5309 616
spec 5366 1642 5367
spec 5361 5331 5368
refl 5353
law 5370
subst 5356 5352 5333 5369 5371
+ 5346 1
+ 3562 5359
= 5373 5374
+ 2621 1
= 5376 3602
all 5377
spec 23 64 616
spec 5378 5309 5379
spec 5375 5344 5380
subst 5351 5353 5334 5372 5381
* 5 3252
* 213 3252
+ 5383 5384
* 17 3227
* 212 3227
+ 5386 5387
= 5388 1
+ 5343 5384
+ 5346 5387
= 5391 5373
= 5387 1
+ 812 5297
+ 1193 5303
= 5395 1
+ 1642 5297
+ 5347 5303
= 5398 5357
* 1 212
= 828 5400
spec 66 213 616
spec 5401 106 5402
refl 5397
law 5404
subst 5399 5297 5331 5403 5405
+ 1 5303
= 5395 5407
spec 5401 1 5402
refl 5394
law 5410
subst 5408 812 1642 5409 5411
subst 5396 5397 5344 5406 5412
* 212 8
+ 1193 828
= 5414 5415
spec 1299 1 1300
spec 5416 106 5417
subst 5393 5394 5344 5413 5418
refl 5390
law 5420
subst 5392 5384 5344 5419 5421
+ 1 5387
= 5388 5423
= 5386 1
+ 59 5309
+ 69 5314
+ 1 5314
= 5427 5428
= 70 752
spec 66 5 616
spec 5430 1 5431
refl 5426
law 5433
subst 5429 59 64 5432 5434
* 106 8
+ 142 480
= 5436 5437
all 5438
spec 74 5 616
spec 5439 1 5440
spec 72 106 5441
subst 5425 5426 5343 5435 5442
refl 5385
law 5444
subst 5424 5383 5343 5443 5445
subst 5389 5390 5345 5422 5446
* 3983 1
+ 70 828
= 5448 5449
* 129 1
+ 480 59
= 5451 5452
all 5453
spec 80 5 616
spec 5454 213 5455
spec 5450 3252 5456
subst 5342 5385 5345 5447 5457
subst 5342 5345 5334 5382 5458
* 5339 107
* 3983 817
= 5461 5448
refl 5460
law 5463
subst 5462 107 3252 3253 5464
* 1 817
= 5336 5466
spec 4289 5 4290
refl 5335
law 5469
subst 5467 989 5339 5468 5470
subst 5338 5460 5340 5465 5471
subst 5338 5340 5334 5459 5472
subst 5337 5335 5334 5473 5470
+ 1642 5309
+ 64 5475
+ 5331 5476
+ 5347 5314
+ 3562 5478
+ 5348 5479
= 5480 1
+ 5331 5475
+ 64 5482
+ 5348 5478
+ 3562 5484
= 5485 3609
= 5484 1
+ 5331 5309
+ 1642 5488
+ 5348 5314
+ 5347 5490
= 5491 5357
+ 5348 1
+ 1 5348
= 5493 5494
spec 15 5331 616
spec 5495 5309 5496
refl 5489
law 5498
subst 5492 5488 5332 5497 5499
+ 5348 5357
+ 5347 5493
= 5501 5502
* 213 210
+ 5504 8
+ 5504 1
+ 5 5506
= 5505 5507
all 5508
spec 34 5331 616
spec 5509 1642 5510
spec 5503 5309 5511
subst 5487 5489 5333 5500 5512
refl 5483
law 5514
subst 5486 5482 5333 5513 5515
+ 5348 3609
+ 3562 5493
= 5517 5518
spec 5509 64 5510
spec 5519 5475 5520
subst 5481 5483 5334 5516 5521
* 989 1
+ 5309 5523
+ 5331 5524
+ 5348 5324
= 5526 5493
= 5324 1
+ 64 1642
+ 5309 5529
+ 3562 5347
+ 5314 5531
= 5532 1
+ 5309 1642
+ 64 5534
+ 5314 5347
+ 3562 5536
= 5537 3609
= 5359 5428
spec 15 5309 616
spec 5539 1642 5540
refl 5535
law 5542
subst 5538 5534 5475 5541 5543
+ 5314 3609
= 5545 5374
spec 5366 64 5367
spec 5546 1642 5547
subst 5533 5535 5476 5544 5548
= 5324 5359
= 5323 1
* 5339 1
* 3983 5
= 5553 1
+ 59 812
+ 69 1193
= 5556 1
+ 64 812
+ 3562 1193
= 5559 3609
refl 5558
law 5561
subst 5560 812 1642 5409 5562
= 5556 1266
refl 5555
law 5565
subst 5564 59 64 5432 5566
subst 5557 5558 5529 5563 5567
spec 5450 1 5456
subst 5554 5555 5529 5568 5569
= 5323 64
refl 5523
law 5572
subst 5571 989 5339 5468 5573
subst 5551 5552 5529 5570 5574
refl 5524
law 5576
subst 5550 5523 5529 5575 5577
subst 5528 5530 5476 5549 5578
refl 5525
law 5580
subst 5527 5524 5476 5579 5581
+ 1 5324
= 5325 5583
+ 5297 5524
refl 5585
law 5586
subst 5584 5297 5331 5403 5587
subst 5330 5525 5477 5582 5588
subst 5330 5477 5334 5522 5589
subst 5330 5334 5335 5474 5590
subst 5327 107 17 5329 5591
subst 5317 989 121 5322 5592
mp 5312 5313 5593
intro 5594
mp 5308 616 5595
intro 5596
gen 5597
mp 110 616 5598
intro 5599
dne 5600
mp 5302 616 5601
intro 5602
gen 5603
mp 125 616 5604
intro 5605
dne 5606
intro 5607
intro 5608
gen 5609
gen 5610
gen 5611
gen 5612
mp 152 5296 5613
intro 5614
+ 4138 1
= 5616 127
imp 5617 83
all 5618
imp 5619 83
+ 3891 1
= 5621 4138
imp 5622 83
all 5623
imp 5624 83
+ 4138 8
= 5626 127
spec 5623 8 616
+ 3891 18
= 5629 3252
+ 3990 1
= 5629 5631
= 5629 1
+ 5 4322
+ 1 5634
+ 989 107
+ 3990 817
= 1 5637
= 5637 1
+ 5339 3252
+ 3983 3227
= 5641 1
+ 1 4322
+ 5 5643
spec 32 4322 2494
+ 213 3252
+ 5 5646
+ 212 3227
+ 17 5648
= 5649 25
= 5648 1
+ 1 4138
+ 5 3891
= 5653 8
refl 5652
law 5655
subst 5654 4138 4322 4331 5656
spec 4093 106 4285
subst 5651 5652 5643 5657 5658
refl 5647
law 5660
subst 5650 5646 5643 5659 5661
+ 3983 1
+ 17 1188
= 5663 5664
spec 2437 213 2438
spec 5665 3252 5666
subst 5642 5647 5644 5662 5667
subst 5642 5644 5635 5645 5668
+ 5339 107
+ 3983 817
= 5671 5663
refl 5670
law 5673
subst 5672 107 3252 3253 5674
+ 1 817
= 5637 5676
refl 5636
law 5678
subst 5677 989 5339 5468 5679
subst 5639 5670 5640 5675 5680
subst 5639 5640 5635 5669 5681
subst 5638 5636 5635 5682 5679
+ 4322 13
+ 3858 898
= 5685 1
+ 1 5339
+ 106 5687
+ 5 3983
+ 121 5689
= 5690 1
+ 106 5339
+ 1 5692
+ 121 3983
+ 5 5694
= 5695 8
+ 121 25
= 5697 5251
spec 3304 5 3305
spec 5698 213 5699
refl 5693
law 5701
subst 5696 5692 5634 5700 5702
spec 3408 5339 4277
subst 5691 5693 5635 5703 5704
+ 213 13
+ 106 5706
+ 212 898
+ 121 5708
= 5709 122
= 5708 1
+ 1 989
+ 5 3990
= 5713 8
refl 5712
law 5715
subst 5714 989 5339 5468 5716
spec 4093 5 4285
subst 5711 5712 5687 5717 5718
refl 5707
law 5720
subst 5710 5706 5687 5719 5721
+ 3858 1
= 5723 4325
spec 4314 213 4315
spec 5724 13 5725
subst 5686 5707 5688 5722 5726
subst 5686 5688 5635 5705 5727
+ 4322 8
+ 3858 18
= 5730 5723
refl 5729
law 5732
subst 5731 8 13 934 5733
+ 1 18
= 5629 5735
refl 5626
law 5737
subst 5736 4138 4322 4331 5738
subst 5633 5729 5684 5734 5739
subst 5633 5684 5635 5728 5740
subst 5633 5635 5636 5683 5741
subst 5632 107 17 5329 5742
subst 5630 989 121 5322 5743
mp 5627 5628 5744
intro 5745
mp 5625 616 5746
intro 5747
gen 5748
mp 110 616 5749
intro 5750
dne 5751
mp 5620 616 5752
intro 5753
gen 5754
mp 125 616 5755
intro 5756
dne 5757
intro 5758
intro 5759
gen 5760
gen 5761
gen 5762
gen 5763
mp 139 5615 5764
intro 5765
= 122 17
imp 5767 83
all 5768
imp 5769 83
= 3407 17
spec 1426 8 616
+ 213 18
= 5773 1
= 5773 13
= 1 121
= 1 4099
refl 817
law 5778
subst 5777 817 106 616 5779
refl 106
law 5781
subst 5776 106 817 5780 5782
+ 1 3227
+ 4099 5
= 1 5785
= 5785 1
+ 17 213
+ 5788 5
= 5789 1
+ 5 1055
spec 32 121 2494
+ 17 989
= 5793 25
spec 4102 1 4103
refl 3313
law 5796
subst 5794 122 1055 5795 5797
+ 5788 1
= 5799 4089
spec 2437 121 2438
spec 5800 1 5801
subst 5790 3313 5791 5798 5802
subst 5790 5791 5784 5792 5803
= 5785 13
refl 978
law 5806
subst 5805 817 3227 4104 5807
subst 5787 3312 5784 5804 5808
subst 5786 978 5784 5809 5807
+ 121 13
+ 213 898
= 5812 1
+ 5 4099
= 5814 8
refl 5676
law 5816
subst 5815 817 3227 4104 5817
spec 3303 5 4531
subst 5813 5676 5784 5818 5819
= 5773 995
refl 3407
law 5822
subst 5821 8 13 934 5823
subst 5774 5811 5784 5820 5824
subst 5774 5784 978 5810 5825
subst 5775 817 106 5783 5826
subst 5774 107 17 5329 5827
mp 5771 5772 5828
intro 5829
mp 1428 616 5830
intro 5831
gen 5832
mp 110 616 5833
intro 5834
dne 5835
mp 5770 616 5836
intro 5837
gen 5838
mp 110 616 5839
intro 5840
dne 5841
intro 5842
intro 5843
gen 5844
gen 5845
gen 5846
mp 120 5766 5847
intro 5848
= 259 1
spec 100 0 616
subst 3645 5 1 616 775
mp 5850 5851 5852
intro 5853
intro 5854
gen 5855
gen 5856
mp 105 5849 5857
intro 5858
spec 94 1 616
spec 3 1 616
mp 3 5860 5861
intro 5862
gen 5863
mp 97 5859 5864
intro 5865
= 2779 1
spec 89 0 616
mp 5867 5868 2784
intro 5869
gen 5870
mp 92 5866 5871
intro 5872
* 1 0
= 5874 0
spec 84 0 616
mul0 1
law 5877
mp 5875 5876 5878
intro 5879
gen 5880
mp 87 5873 5881
intro 5882
* 944 5
= 5884 1
* 1 18
* 5 944
= 5887 1
+ 752 64
+ 5309 3562
= 5890 1
+ 70 64
+ 142 3562
= 5893 2035
spec 66 1 616
spec 65 5 5895
refl 5892
law 5897
subst 5894 64 59 5896 5898
= 5890 3600
spec 65 17 5895
refl 5889
law 5902
subst 5900 752 70 5901 5903
subst 5891 5892 77 5899 5904
* 5 107
+ 5309 59
= 5906 5907
spec 74 1 616
spec 73 17 5909
spec 5908 5 5910
subst 5888 5889 77 5905 5911
* 944 1
* 1 944
= 5913 5914
spec 66 18 616
spec 5915 1 5916
subst 5885 5886 77 5912 5917
gen 5918
gen 5919
gen 5920
mp 81 5883 5921
intro 5922
* 17 5070
* 17 187
+ 69 5925
= 5924 5926
imp 72 5927
all 5928
* 5 2779
* 5 0
+ 59 5931
= 5930 5932
ind 72
* 17 259
= 5935 1
= 69 1
+ 59 0
+ 69 0
= 5939 398
= 1 745
mul0 5
law 5942
refl 5931
law 5944
subst 5941 5931 0 5943 5945
refl 5938
law 5947
subst 5940 0 5931 5946 5948
= 1 5939
add0 59
law 5951
subst 5950 5938 59 5952 5948
subst 5937 5938 5932 5949 5953
= 5935 70
refl 5930
law 5956
subst 5955 2779 1 2784 5957
subst 5936 59 5932 5954 5958
mp 5933 5934 5959
* 106 5083
= 5961 1
* 17 9
* 106 3234
= 5964 1
+ 68 17
* 106 18
+ 5967 106
= 5968 1
+ 71 17
+ 339 142
+ 5971 106
= 5972 1
+ 70 17
+ 69 5974
+ 142 106
+ 339 5976
+ 339 1
= 5977 5978
* 106 6
= 1 5980
mulS 17 1
law 5982
refl 5925
law 5984
subst 5981 5925 5974 5983 5985
refl 5975
law 5987
subst 5979 5974 5925 5986 5988
+ 5971 1
+ 339 2035
= 5990 5991
+ 445 5
+ 5993 1
+ 445 8
= 5994 5995
all 5996
spec 23 69 616
spec 5997 70 5998
spec 5992 17 5999
subst 5973 5975 5926 5989 6000
= 5968 3252
refl 5966
law 6003
subst 6002 68 71 616 6004
subst 5969 5970 5926 6001 6005
mulS 17 8
law 6007
subst 5965 5966 5926 6006 6008
= 5961 480
addS 5 1
law 6011
refl 5924
law 6013
subst 6010 5070 9 6012 6014
subst 5962 5963 5926 6009 6015
intro 6016
gen 6017
mp 5929 5960 6018
gen 6019
gen 6020
mp 75 5923 6021
intro 6022
* 5 187
* 187 5
= 6024 6025
imp 65 6026
all 6027
= 5874 48
ind 65
= 5931 1
* 0 5
= 1 6032
spec 49 1 616
refl 48
law 6035
subst 6033 48 0 6034 6036
subst 6031 0 48 6037 5878
mp 6029 6030 6038
* 17 6
= 6040 1
+ 59 5
+ 69 17
= 6043 1
+ 64 5
* 6 17
= 1 6046
spec 62 1 616
spec 61 5 6048
refl 6025
law 6050
subst 6047 6025 6045 6049 6051
= 6043 42
refl 6042
law 6054
subst 6053 59 64 616 6055
subst 6044 6045 6025 6052 6056
mulS 5 1
law 6058
subst 6041 6042 6025 6057 6059
intro 6060
gen 6061
mp 6028 6039 6062
gen 6063
mp 67 6023 6064
intro 6065
* 6 187
+ 6024 187
= 6067 6068
imp 61 6069
all 6070
+ 5874 0
= 2197 6072
ind 61
= 2201 1
+ 5931 0
= 1 6076
add0 5874
law 6078
refl 6072
law 6080
subst 6077 6072 5874 6079 6081
= 1 5931
refl 5874
law 6084
subst 6083 5874 0 5878 6085
subst 2389 5874 6072 6082 6086
subst 6075 0 6072 6087 2205
mp 6073 6074 6088
* 162 6
= 6090 1
+ 1462 162
= 6092 1
+ 60 6
+ 69 5
+ 6095 162
= 6096 1
+ 60 5
s 6098
+ 6095 17
s 6100
= 6101 1
+ 6042 1
s 6103
+ 6043 5
s 6105
= 6106 1
+ 6042 187
+ 6043 6
= 6109 5072
= 1 6040
refl 6024
law 6112
subst 6111 6024 6042 6059 6113
refl 6108
law 6115
subst 6110 6042 6024 6114 6116
= 1 6109
addS 6042 1
law 6119
subst 6118 6108 6104 6120 6116
subst 6107 6108 6068 6117 6121
= 6101 187
+ 6095 1
+ 398 5
= 6124 6125
+ 340 1
+ 5978 5
= 6127 6128
all 6129
spec 29 59 616
spec 6130 1 6131
spec 6126 5 6132
refl 6099
law 6134
subst 6123 6098 6103 6133 6135
subst 6102 6104 6068 6122 6136
addS 60 5
law 6138
subst 6097 6099 6068 6137 6139
= 6092 3008
subst 6141 58 60 616 2336
subst 6093 6094 6068 6140 6142
mulS 6 1
law 6144
subst 6091 2334 6068 6143 6145
intro 6146
gen 6147
mp 6071 6089 6148
gen 6149
mp 63 6066 6150
intro 6151
* 51 187
= 6153 187
imp 56 6154
all 6155
* 51 0
= 6157 0
ind 56
mul0 51
law 6160
mp 6158 6159 6161
* 51 6
= 6163 1
+ 55 51
* 51 5
+ 6166 51
= 6167 1
+ 55 0
s 6169
+ 6166 0
s 6171
= 6172 1
s 55
s 6166
= 6175 187
refl 6174
law 6177
subst 6176 55 1 616 6178
= 6172 187
add0 55
law 6181
refl 6170
law 6183
subst 6180 6169 55 6182 6184
subst 6173 6174 187 6179 6185
addS 55 0
law 6187
subst 6168 6170 187 6186 6188
mulS 51 1
law 6190
subst 6164 6165 187 6189 6191
intro 6192
gen 6193
mp 6156 6162 6194
mp 57 6152 6195
intro 6196
* 5 51
= 6198 1
+ 5874 1
+ 5931 5
= 6201 1
= 6201 13
refl 6200
law 6204
subst 6203 5874 0 5878 6205
subst 6202 2 1 5861 6206
mulS 1 0
law 6208
subst 6199 6200 1 6207 6209
gen 6210
mp 54 6197 6211
intro 6212
* 0 187
= 6214 0
imp 49 6215
all 6216
= 536 0
ind 49
mul0 0
law 6220
mp 6218 6219 6221
* 0 6
= 6223 1
+ 48 0
+ 6032 0
= 6226 1
add0 48
law 6228
subst 6227 48 0 616 6229
mulS 0 1
law 6231
subst 6224 6225 0 6230 6232
intro 6233
gen 6234
mp 6217 6222 6235
mp 50 6213 6236
intro 6237
= 107 25
= 106 17
imp 6239 6240
= 122 8
= 121 5
imp 6242 6243
all 6244
spec 40 17 616
spec 6245 5 6246
spec 6241 1 6247
= 129 1
= 5133 1
spec 14 5 662
subst 6250 13 8 6251 616
subst 6249 42 8 6252 5169
mp 36 6248 6253
intro 6254
gen 6255
gen 6256
gen 6257
mp 47 6238 6258
intro 6259
+ 17 187
= 6261 5070
imp 6262 37
imp 38 6263
all 6264
= 259 2779
imp 6266 98
ind 38
subst 3645 2779 1 2784 616
subst 462 259 1 6269 5090
intro 6270
mp 6267 6268 6271
= 3536 9
inj 25 8
law 6274
+ 106 6
= 6276 1
subst 6277 5070 9 6012 616
= 1 6276
addS 17 1
law 6280
refl 6261
law 6282
subst 6279 6261 3536 6281 6283
subst 5131 6261 9 6278 6284
mp 6273 6275 6285
mp 36 616 6286
intro 6287
intro 6288
gen 6289
mp 6265 6272 6290
gen 6291
gen 6292
mp 41 6260 6293
intro 6294
+ 106 18
= 6296 1
+ 944 5
= 6298 1
= 3703 3947
spec 2437 17 2438
spec 6300 1 6301
= 6298 13
spec 3416 5 3417
refl 19
law 6305
subst 6303 18 898 6304 6306
subst 6299 3677 31 6302 6307
= 1 6298
+ 944 1
= 6310 3946
spec 3425 5 3426
spec 6311 1 6312
subst 6309 19 20 6313 6306
subst 6297 19 31 6308 6314
gen 6315
gen 6316
gen 6317
mp 35 6295 6318
intro 6319
+ 17 13
+ 129 17
= 1 6322
spec 3425 1 3426
spec 2436 5 6324
refl 26
law 6326
subst 6323 26 6321 6325 6327
= 6296 107
refl 20
law 6330
subst 6329 8 13 934 6331
subst 6297 6321 26 6328 6332
subst 6299 20 26 6333 6313
gen 6334
gen 6335
gen 6336
mp 30 6320 6337
intro 6338
+ 18 187
+ 17 5070
= 6340 6341
imp 21 6342
all 6343
+ 8 0
+ 5 2779
= 6345 6346
ind 21
+ 18 0
= 6349 1
= 18 25
= 1 259
refl 2779
law 6353
subst 6352 2779 1 2784 6354
subst 6351 1 2779 6355 3735
add0 8
law 6357
subst 6350 8 6346 6356 6358
mp 6347 6348 6359
+ 944 6
= 6361 1
s 19
s 6298
= 6364 1
s 20
s 6296
= 6367 1
+ 17 9
+ 106 3234
= 6370 107
= 1 5083
subst 6372 5070 9 6012 5105
refl 6369
law 6374
subst 6371 9 5070 6373 6375
= 1 6370
addS 17 8
law 6378
subst 6377 6369 6366 6379 6375
subst 6368 6369 6341 6376 6380
= 6364 187
refl 6363
law 6383
subst 6382 19 20 616 6384
subst 6365 6366 6341 6381 6385
addS 18 1
law 6387
subst 6362 6363 6341 6386 6388
intro 6389
gen 6390
mp 6344 6360 6391
gen 6392
gen 6393
mp 24 6339 6394
intro 6395
+ 187 5
= 5070 6397
imp 14 6398
all 6399
= 2779 2
ind 14
= 1 979
refl 2
law 6404
subst 6403 2 1 5861 6405
subst 5850 1 2 6406 2784
mp 6401 6402 6407
= 3234 1
s 13
+ 6 17
= 1 6411
spec 11 1 616
spec 10 5 6413
refl 6397
law 6415
subst 6412 6397 6410 6414 6416
= 3234 187
refl 9
law 6419
subst 6418 8 13 616 6420
subst 6409 6410 6397 6417 6421
subst 5084 9 6397 6422 6012
intro 6423
gen 6424
mp 6400 6408 6425
gen 6426
mp 16 6396 6427
intro 6428
+ 6 187
s 5070
= 6430 6431
imp 10 6432
all 6433
+ 187 0
= 6435 2780
ind 10
+ 6 0
= 6438 1
subst 5024 1 2779 6355 5046
add0 187
law 6441
subst 6439 187 2780 6440 6442
mp 6436 6437 6443
+ 162 6
= 6445 1
s 7
s 5085
= 6448 1
s 9
s 3234
= 6451 187
refl 6450
law 6453
subst 6452 9 5070 6373 6454
= 6448 187
refl 6447
law 6457
subst 6456 7 9 616 6458
subst 6449 6450 6431 6455 6459
addS 6 1
law 6461
subst 6446 6447 6431 6460 6462
intro 6463
gen 6464
mp 6434 6444 6465
gen 6466
mp 12 6429 6467
intro 6468
+ 0 187
= 6470 187
imp 3 6471
all 6472
+ 0 0
= 6474 0
ind 3
add0 0
law 6477
mp 6475 6476 6478
+ 0 6
= 6480 1
s 2
s 979
= 6483 187
refl 6482
law 6485
subst 6484 2 1 616 6486
addS 0 1
law 6488
subst 6481 6482 187 6487 6489
intro 6490
gen 6491
mp 6473 6479 6492
mp 4 6469 6493"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 + n3) = (n1 + n2)) → (((((n2 + n2) + n4) + n7) = (((n3 + n3) + n5) + n6)) → ((((n0 + n0) + n4) + n7) = (((n1 + n1) + n5) + n6)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n2) = n1) → (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + 0) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (0 = 0)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 + (n1 * (n2 + n2))) = n0) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * (n2 + n2)) + n3) = n0) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n3 + (n1 * (n2 + n2))) = n0) → (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → (((n1 + n4) = n3) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * (Nat.succ (n2 + n2))) + n4) = n0) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → (((∀ n5 : Nat, (((n4 + n5) = (Nat.succ 0)) → False)) → False) → (((((n0 + n0) + n4) = (((n3 + n3) + n4) + (n1 * (n2 + n2)))) → (((∀ n5 : Nat, ((((Nat.succ ((n3 + n3) + n4)) + n5) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((((n1 * n4) + n5) = n0) → False)) → False) → (((n2 = n4) → ((n3 = n5) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + (Nat.succ 0)) = (n1 + (Nat.succ 0))) → (n0 = n1)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + (n0 * n2)) = (0 + (n0 * n3))) → False)) → False) → False)) → False)) → False)) → False))) → ((((∀ n0 : Nat, ((((0 = 0) → (0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = 0) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = 0) → False)) → False) → ((((0 * 0) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n0 : Nat, ((((0 = 0) → (n0 = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = 0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = 0) → False)) → False) → (((∀ n1 : Nat, ((((0 * n1) + n0) = n0) → False)) → False) → False)) → False)) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((n1 + (Nat.succ 0)) = n0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 + n3) = (n1 + n2)) → (((((n2 + n2) + n4) + n7) = (((n3 + n3) + n5) + n6)) → ((((n0 + n0) + n4) + n7) = (((n1 + n1) + n5) + n6)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n2) = n1) → (((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + 0) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (0 = 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 + (n1 * (n2 + n2))) = n0) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * (n2 + n2)) + n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n3 + (n1 * (n2 + n2))) = n0) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n1))) → (((n1 + n4) = n3) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * (Nat.succ (n2 + n2))) + n4) = n0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n1)) → ((((n1 * n2) + n3) = n0) → ((∃ n5 : Nat, ((n4 + n5) = (Nat.succ 0))) → ((((n0 + n0) + n4) = (((n3 + n3) + n4) + (n1 * (n2 + n2)))) ∧ (∃ n5 : Nat, (((Nat.succ ((n3 + n3) + n4)) + n5) = ((Nat.succ (Nat.succ 0)) * n1)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = n1)) ∧ (((n1 * n2) + n3) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (((n1 * n4) + n5) = n0)) → ((n2 = n4) ∧ (n3 = n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + (Nat.succ 0)) = (n1 + (Nat.succ 0))) → (n0 = n1)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (∃ n3 : Nat, ((n1 + (n0 * n2)) = (0 + (n0 * n3))))) → (∃ n2 : Nat, ((n0 * n2) = n1))) ∧ ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, ((n1 + (n0 * n2)) = (0 + (n0 * n3))))))))) ∧ ((∀ n0 : Nat, (((0 = 0) → (0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = 0)) → (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = 0)) ∧ (((0 * 0) + n1) = n0)))))) ∧ ((∀ n0 : Nat, (((0 = 0) → (n0 = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = 0)) → ((∃ n1 : Nat, (((Nat.succ n0) + n1) = 0)) ∧ (∃ n1 : Nat, (((0 * n1) + n0) = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (n1 = 0))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((n1 + (Nat.succ 0)) = n0))))))))))))))))) :=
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
